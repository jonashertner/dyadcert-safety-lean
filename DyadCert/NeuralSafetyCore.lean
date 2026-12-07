module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import DyadCert.Core

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DyadCert.NeuralSafetyCore: Verified IBP & Symbolic Forward-CROWN (`AffineForm`) Engine

Formalizes exact multi-layer `ReLU` and smooth `Real.tanh` feed-forward neural networks
(`NNLayer`, `evalNN : (Fin n → ℝ) → (Fin m → ℝ)`) over `ℝ`, and implements TWO sound
pure-kernel verifiers:
1. **Interval Bound Propagation (`IBP`):** `evalNNIBP` + `evalNNIBP_sound` + `ibpVerify_sound`.
2. **Symbolic Linear Relaxation / Forward-CROWN (`AffineForm` / Zonotope over `DInt`):**
   tracks shared input perturbation symbols `e_0, ..., e_{n-1} ∈ [-1, 1]` through exact
   affine layers, optimal DeepZ/CROWN triangle `ReLU` relaxations, and MVT derivative-slope
   `Real.tanh` relaxations (with automatic monotone fallback), proving exact `L_inf` safety:
   `crownVerify_sound`.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace DyadCert.NeuralSafety

/-! ### Part 1: Feed-Forward Neural Network Semantics over `ℝ` -/

/-- Supported neural network activation functions. -/
inductive Act where
  | id
  | relu
  | tanh
  deriving DecidableEq, Repr

/-- Exact real semantics of activations (`id`, `max 0 x`, `Real.tanh x`). -/
noncomputable def Act.evalReal : Act → ℝ → ℝ
  | .id, x => x
  | .relu, x => Max.max 0 x
  | .tanh, x => Real.tanh x

/-- Sound `DInt` interval evaluation of activations. -/
def Act.evalDInt : Act → DInt → DInt
  | .id, I => I
  | .relu, I => I.relu
  | .tanh, I => I.tanh

lemma Act.evalDInt_prec (a : Act) (I : DInt) : (a.evalDInt I).prec = I.prec := by
  cases a with
  | id => rfl
  | relu => rfl
  | tanh => exact DInt.tanh_prec I

lemma Act.evalDInt_mem (a : Act) {x : ℝ} {I : DInt} (hI : I.mem x) :
    (a.evalDInt I).mem (a.evalReal x) := by
  cases a with
  | id => exact hI
  | relu => exact DInt.relu_mem hI
  | tanh => exact DInt.tanh_mem hI

/-- Exact quantized dyadic feed-forward layer:
`y_j = act (b_j / 2^wPrec + sum_k (W_{j,k} / 2^wPrec) * x_k)`. -/
structure NNLayer where
  /-- Weight matrix rows (each entry scaled by `2^wPrec`). -/
  weights : List (List ℤ)
  /-- Bias vector (each entry scaled by `2^wPrec`). -/
  biases : List ℤ
  /-- Binary precision exponent of weights and biases. -/
  wPrec : ℕ
  /-- Layer activation function. -/
  act : Act
  deriving DecidableEq, Repr

/-- Exact real dot product with dyadic-scaled integer weights `sum_k (w_k / 2^wPrec) * x_k`. -/
noncomputable def realDyadDot (wPrec : ℕ) : List ℤ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, x :: xs => ((w : ℝ) / (2 : ℝ) ^ wPrec) * x + realDyadDot wPrec ws xs

/-- Exact real evaluation of a single neural network layer on a list of reals. -/
noncomputable def evalLayerReal (L : NNLayer) (xs : List ℝ) : List ℝ :=
  List.zipWith (fun (row : List ℤ) (b : ℤ) =>
    L.act.evalReal ((b : ℝ) / (2 : ℝ) ^ L.wPrec + realDyadDot L.wPrec row xs))
    L.weights L.biases

/-- Exact real evaluation of a multi-layer neural network on a list of reals. -/
noncomputable def evalNNList : List NNLayer → List ℝ → List ℝ
  | [], xs => xs
  | L :: Ls, xs => evalNNList Ls (evalLayerReal L xs)

/-- Canonical `Fin`-indexed neural network evaluation `evalNN : (Fin n → ℝ) → (Fin m → ℝ)`. -/
noncomputable def evalNN (net : List NNLayer) {n m : ℕ} (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j => (evalNNList net (List.ofFn x)).getD j.1 0

/-! ### Part 2: Rounding & Calculus Helpers -/

lemma abs_sub_fdiv_le_one {a b : ℤ} (hb : 0 < b) :
    |(a : ℝ) / (b : ℝ) - ((fdiv a b : ℤ) : ℝ)| ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have h1 : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := fdiv_le_real hb
  have hrem : a % b < b := Int.emod_lt_of_pos a hb
  have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have hlt : a ≤ (a / b + 1) * b := by nlinarith
  have h2 : (a : ℝ) / (b : ℝ) ≤ ((fdiv a b : ℤ) : ℝ) + 1 := by
    rw [div_le_iff₀ hbR]
    have hR : (a : ℝ) ≤ (((a / b + 1) * b : ℤ) : ℝ) := Int.cast_le.mpr hlt
    push_cast at hR
    simpa [fdiv] using hR
  rw [abs_le]
  constructor <;> linarith

lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh x) ^ 2) x := by
  have hfun : Real.tanh = fun t => Real.sinh t / Real.cosh t := by
    funext t; exact Real.tanh_eq_sinh_div_cosh t
  have hsinh : HasDerivAt Real.sinh (Real.cosh x) x := by
    have h : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := by
      funext t; exact Real.sinh_eq t
    rw [h]
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
      have hn : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
      convert hn.exp using 1; ring
    convert (h1.fun_sub h2).div_const 2 using 1
    rw [Real.cosh_eq]; ring
  have hcosh : HasDerivAt Real.cosh (Real.sinh x) x := by
    have h : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := by
      funext t; exact Real.cosh_eq t
    rw [h]
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
      have hn : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
      convert hn.exp using 1; ring
    convert (h1.fun_add h2).div_const 2 using 1
    rw [Real.sinh_eq]; ring
  rw [hfun]
  have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hdiv := hsinh.div hcosh hc_pos.ne'
  convert hdiv using 1
  have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc_pos.ne']

/-- Listwise membership of `xs : List ℝ` in `Is : List DInt`. -/
structure ListDIntMem (xs : List ℝ) (Is : List DInt) : Prop where
  len : xs.length = Is.length
  mem : ∀ (i : ℕ) (h : i < xs.length), (Is[i]'(len ▸ h)).mem (xs[i])

/-- Concrete non-degenerate witness for `ListDIntMem`. -/
theorem listDIntMem_witness :
    ListDIntMem [(1 / 2 : ℝ), (-1 / 4 : ℝ)] [⟨0, 16, 4⟩, ⟨-8, 0, 4⟩] := by
  refine ⟨rfl, fun i hi => ?_⟩
  match i with
  | 0 => unfold DInt.mem; norm_num
  | 1 => unfold DInt.mem; norm_num
  | i + 2 => simp at hi

/-! ### Part 3: Interval Bound Propagation (`IBP`) -/

/-- Exact integer-scaled weighted sum `(loSum, hiSum)` at scale `2^(wPrec + prec)`. -/
def ibpDotAux : List ℤ → List DInt → ℤ × ℤ
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | w :: ws, I :: Is =>
    let (lo, hi) := ibpDotAux ws Is
    if 0 ≤ w then (w * I.lo + lo, w * I.hi + hi)
    else (w * I.hi + lo, w * I.lo + hi)

lemma ibpDotAux_sound (wPrec prec : ℕ) :
    ∀ (ws : List ℤ) (xs : List ℝ) (Is : List DInt),
      (∀ I ∈ Is, I.prec = prec) →
      ListDIntMem xs Is →
      let (lo, hi) := ibpDotAux ws Is
      (lo : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) ≤ realDyadDot wPrec ws xs ∧
      realDyadDot wPrec ws xs ≤ (hi : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec)
  | [], _, _, _, _ => by simp [ibpDotAux, realDyadDot]
  | _ :: _, [], [], _, _ => by simp [ibpDotAux, realDyadDot]
  | _ :: _, [], _ :: _, _, hmem => by cases hmem.1
  | _ :: _, _ :: _, [], _, hmem => by cases hmem.1
  | w :: ws, x :: xs, I :: Is, hprec, hmem => by
    have hI_prec : I.prec = prec := hprec I (List.mem_cons_self ..)
    have hIs_prec : ∀ J ∈ Is, J.prec = prec := fun J hJ => hprec J (List.mem_cons_of_mem I hJ)
    have hI_mem : I.mem x := hmem.2 0 (by simp)
    have hIs_mem : ListDIntMem xs Is := by
      refine ⟨by simpa using hmem.1, fun i hi => ?_⟩
      exact hmem.2 (i + 1) (by simpa using hi)
    have ih := ibpDotAux_sound wPrec prec ws xs Is hIs_prec hIs_mem
    have hW : 0 < (2 : ℝ) ^ wPrec := pow2R_pos wPrec
    unfold DInt.mem at hI_mem
    rw [hI_prec] at hI_mem
    simp only [ibpDotAux, realDyadDot]
    split_ifs with hw
    · have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      have h1 : (w : ℝ) * (I.lo : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) ≤
          (w : ℝ) / (2 : ℝ) ^ wPrec * x := by
        calc
          (w : ℝ) * (I.lo : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec)
              = (w : ℝ) / (2 : ℝ) ^ wPrec * ((I.lo : ℝ) / (2 : ℝ) ^ prec) := by ring
          _ ≤ (w : ℝ) / (2 : ℝ) ^ wPrec * x :=
              mul_le_mul_of_nonneg_left hI_mem.1 (div_nonneg hwR hW.le)
      have h2 : (w : ℝ) / (2 : ℝ) ^ wPrec * x ≤
          (w : ℝ) * (I.hi : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) := by
        calc
          (w : ℝ) / (2 : ℝ) ^ wPrec * x
              ≤ (w : ℝ) / (2 : ℝ) ^ wPrec * ((I.hi : ℝ) / (2 : ℝ) ^ prec) :=
              mul_le_mul_of_nonneg_left hI_mem.2 (div_nonneg hwR hW.le)
          _ = (w : ℝ) * (I.hi : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) := by ring
      push_cast
      rw [add_div, add_div]
      exact ⟨add_le_add h1 ih.1, add_le_add h2 ih.2⟩
    · have hwR : (w : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hw)
      have hwn : (w : ℝ) / (2 : ℝ) ^ wPrec ≤ 0 := div_nonpos_of_nonpos_of_nonneg hwR hW.le
      have h1 : (w : ℝ) * (I.hi : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) ≤
          (w : ℝ) / (2 : ℝ) ^ wPrec * x := by
        calc
          (w : ℝ) * (I.hi : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec)
              = (w : ℝ) / (2 : ℝ) ^ wPrec * ((I.hi : ℝ) / (2 : ℝ) ^ prec) := by ring
          _ ≤ (w : ℝ) / (2 : ℝ) ^ wPrec * x := mul_le_mul_of_nonpos_left hI_mem.2 hwn
      have h2 : (w : ℝ) / (2 : ℝ) ^ wPrec * x ≤
          (w : ℝ) * (I.lo : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) := by
        calc
          (w : ℝ) / (2 : ℝ) ^ wPrec * x
              ≤ (w : ℝ) / (2 : ℝ) ^ wPrec * ((I.lo : ℝ) / (2 : ℝ) ^ prec) :=
              mul_le_mul_of_nonpos_left hI_mem.1 hwn
          _ = (w : ℝ) * (I.lo : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) := by ring
      push_cast
      rw [add_div, add_div]
      exact ⟨add_le_add h1 ih.1, add_le_add h2 ih.2⟩

/-- Pure-kernel IBP evaluation of a single neural network layer at precision `prec`. -/
def evalLayerIBP (prec : ℕ) (L : NNLayer) (Is : List DInt) : List DInt :=
  let W := pow2Z L.wPrec
  let S := pow2Z prec
  List.zipWith (fun row b =>
    let (lo, hi) := ibpDotAux row Is
    let z : DInt := ⟨fdiv (b * S + lo) W, cdiv (b * S + hi) W, prec⟩
    L.act.evalDInt z)
    L.weights L.biases

/-- Pure-kernel IBP evaluation of an entire multi-layer neural network. -/
def evalNNIBP (prec : ℕ) : List NNLayer → List DInt → List DInt
  | [], Is => Is
  | L :: Ls, Is => evalNNIBP prec Ls (evalLayerIBP prec L Is)

lemma evalLayerIBP_prec (prec : ℕ) (L : NNLayer) (Is : List DInt) :
    ∀ J ∈ evalLayerIBP prec L Is, J.prec = prec := by
  intro J hJ
  unfold evalLayerIBP at hJ
  rw [List.mem_iff_getElem] at hJ
  obtain ⟨i, hi, rfl⟩ := hJ
  simp [Act.evalDInt_prec]

lemma evalLayerIBP_sound (prec : ℕ) (L : NNLayer) {xs : List ℝ} {Is : List DInt}
    (hprec : ∀ I ∈ Is, I.prec = prec) (hmem : ListDIntMem xs Is) :
    ListDIntMem (evalLayerReal L xs) (evalLayerIBP prec L Is) := by
  have hlen : (evalLayerReal L xs).length = (evalLayerIBP prec L Is).length := by
    simp [evalLayerReal, evalLayerIBP]
  refine ⟨hlen, fun i hi => ?_⟩
  have hi_rb : i < L.weights.length ∧ i < L.biases.length := by
    simp only [evalLayerReal, List.length_zipWith, Nat.lt_min] at hi
    exact hi
  simp only [evalLayerReal, evalLayerIBP, List.getElem_zipWith]
  set row := L.weights[i]'(hi_rb.1)
  set b := L.biases[i]'(hi_rb.2)
  have hdot := ibpDotAux_sound L.wPrec prec row xs Is hprec hmem
  set lo := (ibpDotAux row Is).1
  set hi_v := (ibpDotAux row Is).2
  have hW : (0 : ℤ) < pow2Z L.wPrec := pow2Z_pos L.wPrec
  have hWR : (0 : ℝ) < (2 : ℝ) ^ L.wPrec := pow2R_pos L.wPrec
  have hSR : (0 : ℝ) < (2 : ℝ) ^ prec := pow2R_pos prec
  have hfd := fdiv_le_real (a := b * pow2Z prec + lo) hW
  have hcd := real_le_cdiv (a := b * pow2Z prec + hi_v) hW
  rw [pow2Z_eq_pow] at hfd hcd
  have hz : (⟨fdiv (b * pow2Z prec + lo) (pow2Z L.wPrec),
      cdiv (b * pow2Z prec + hi_v) (pow2Z L.wPrec), prec⟩ : DInt).mem
      ((b : ℝ) / (2 : ℝ) ^ L.wPrec + realDyadDot L.wPrec row xs) := by
    unfold DInt.mem
    constructor
    · calc
        ((fdiv (b * pow2Z prec + lo) (pow2Z L.wPrec) : ℤ) : ℝ) / (2 : ℝ) ^ prec
            ≤ (((b * pow2Z prec + lo : ℤ) : ℝ) / (2 : ℝ) ^ L.wPrec) / (2 : ℝ) ^ prec :=
              div_le_div_of_nonneg_right hfd hSR.le
        _ = (b : ℝ) / (2 : ℝ) ^ L.wPrec + (lo : ℝ) / ((2 : ℝ) ^ L.wPrec * (2 : ℝ) ^ prec) := by
              push_cast; rw [pow2Z_eq_pow]; field_simp [hWR.ne', hSR.ne']
        _ ≤ (b : ℝ) / (2 : ℝ) ^ L.wPrec + realDyadDot L.wPrec row xs := add_le_add le_rfl hdot.1
    · calc
        (b : ℝ) / (2 : ℝ) ^ L.wPrec + realDyadDot L.wPrec row xs
            ≤ (b : ℝ) / (2 : ℝ) ^ L.wPrec + (hi_v : ℝ) / ((2 : ℝ) ^ L.wPrec * (2 : ℝ) ^ prec) :=
              add_le_add le_rfl hdot.2
        _ = (((b * pow2Z prec + hi_v : ℤ) : ℝ) / (2 : ℝ) ^ L.wPrec) / (2 : ℝ) ^ prec := by
              push_cast; rw [pow2Z_eq_pow]; field_simp [hWR.ne', hSR.ne']
        _ ≤ ((cdiv (b * pow2Z prec + hi_v) (pow2Z L.wPrec) : ℤ) : ℝ) / (2 : ℝ) ^ prec :=
              div_le_div_of_nonneg_right hcd hSR.le
  exact Act.evalDInt_mem L.act hz

lemma evalNNIBP_prec (prec : ℕ) : ∀ (net : List NNLayer) (Is : List DInt),
    (∀ I ∈ Is, I.prec = prec) →
    ∀ J ∈ evalNNIBP prec net Is, J.prec = prec
  | [], _, hprec => hprec
  | L :: Ls, Is, _ => evalNNIBP_prec prec Ls _ (evalLayerIBP_prec prec L Is)

theorem evalNNIBP_sound (prec : ℕ) : ∀ (net : List NNLayer) {xs : List ℝ} {Is : List DInt},
    (∀ I ∈ Is, I.prec = prec) →
    ListDIntMem xs Is →
    ListDIntMem (evalNNList net xs) (evalNNIBP prec net Is)
  | [], _, _, _, hmem => hmem
  | L :: Ls, _, _, hprec, hmem =>
    evalNNIBP_sound prec Ls (evalLayerIBP_prec prec L _) (evalLayerIBP_sound prec L hprec hmem)

/-- Pure-kernel IBP safety margin checker: verifies `y_0 - y_1 > margin / 2^prec`. -/
def checkIBPMargin (prec : ℕ) (net : List NNLayer) (x0 : List ℤ) (eps margin : ℤ) : Bool :=
  let init := x0.map (fun c => (⟨c - eps, c + eps, prec⟩ : DInt))
  match evalNNIBP prec net init with
  | y0 :: y1 :: _ => decide (margin < y0.lo - y1.hi)
  | _ => false

theorem ibpVerify_sound (prec : ℕ) (net : List NNLayer) {n m : ℕ} (hm : 2 ≤ m)
    (x0 : List ℤ) (eps margin : ℤ) (hx0 : x0.length = n)
    (hchk : checkIBPMargin prec net x0 eps margin = true) :
    ∀ (x : Fin n → ℝ),
      (∀ i : Fin n,
        |x i - ((x0.getD i.1 0 : ℤ) : ℝ) / (2 : ℝ) ^ prec| ≤ (eps : ℝ) / (2 : ℝ) ^ prec) →
      (margin : ℝ) / (2 : ℝ) ^ prec <
        evalNN net (m := m) x ⟨0, by omega⟩ - evalNN net (m := m) x ⟨1, by omega⟩ := by
  intro x hx
  let init := x0.map (fun c => (⟨c - eps, c + eps, prec⟩ : DInt))
  have hinit_prec : ∀ I ∈ init, I.prec = prec := by
    intro I hI
    simp only [init, List.mem_map] at hI
    obtain ⟨_, _, rfl⟩ := hI; rfl
  have hinit_mem : ListDIntMem (List.ofFn x) init := by
    refine ⟨by simp [init, hx0], fun i hi => ?_⟩
    have hi_n : i < n := by simpa using hi
    have hi_x0 : i < x0.length := by omega
    have hxi := abs_le.mp (hx ⟨i, hi_n⟩)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_x0, Option.getD_some] at hxi
    simp only [init, List.getElem_map, List.getElem_ofFn]
    unfold DInt.mem
    push_cast
    rw [sub_div, add_div]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hout := evalNNIBP_sound prec net hinit_prec hinit_mem
  have hout_prec := evalNNIBP_prec prec net init hinit_prec
  unfold checkIBPMargin at hchk
  change (match evalNNIBP prec net init with
    | y0 :: y1 :: _ => decide (margin < y0.lo - y1.hi)
    | _ => false) = true at hchk
  cases hres : evalNNIBP prec net init with
  | nil => rw [hres] at hchk; simp at hchk
  | cons y0 rest =>
    cases rest with
    | nil => rw [hres] at hchk; simp at hchk
    | cons y1 tail =>
      rw [hres] at hchk hout hout_prec
      have hgt : margin < y0.lo - y1.hi := of_decide_eq_true hchk
      have hlen2 : 2 ≤ (evalNNList net (List.ofFn x)).length := by rw [hout.1]; simp
      have hy0_p : y0.prec = prec := hout_prec y0 (by simp)
      have hy1_p : y1.prec = prec := hout_prec y1 (by simp)
      have hy0 := hout.2 0 (by omega)
      have hy1 := hout.2 1 (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hy0 hy1
      unfold DInt.mem at hy0 hy1
      rw [hy0_p] at hy0; rw [hy1_p] at hy1
      have hgtR : (margin : ℝ) < (y0.lo : ℝ) - (y1.hi : ℝ) := by exact_mod_cast hgt
      have hdiv : (margin : ℝ) / (2 : ℝ) ^ prec <
          (y0.lo : ℝ) / (2 : ℝ) ^ prec - (y1.hi : ℝ) / (2 : ℝ) ^ prec := by
        rw [← sub_div]
        exact div_lt_div_of_pos_right hgtR (pow2R_pos prec)
      unfold evalNN
      have h0 : (evalNNList net (List.ofFn x)).getD 0 0 = (evalNNList net (List.ofFn x))[0] := by
        simp [List.getD_eq_getElem?_getD, show 0 < (evalNNList net (List.ofFn x)).length by omega]
      have h1 : (evalNNList net (List.ofFn x)).getD 1 0 = (evalNNList net (List.ofFn x))[1] := by
        simp [List.getD_eq_getElem?_getD, show 1 < (evalNNList net (List.ofFn x)).length by omega]
      rw [h0, h1]
      linarith [hy0.1, hy1.2]

/-! ### Part 4: Symbolic Linear Relaxation / Forward-CROWN (`AffineForm` / Zonotope) -/

/-- Symbolic affine form (zonotope) over shared unit noise symbols `e_0, ..., e_{n-1} ∈ [-1, 1]`,
representing `|z - (center / 2^prec + sum_i (gens[i] / 2^prec) * e_i)| <= rad / 2^prec`. -/
structure AffineForm where
  center : ℤ
  gens : List ℤ
  rad : ℤ
  prec : ℕ
  deriving DecidableEq, Repr

/-- Unit hypercube condition on shared symbolic perturbation vector `e ∈ [-1, 1]^n`. -/
def UnitNoise (n : ℕ) (e : List ℝ) : Prop :=
  e.length = n ∧ ∀ (i : ℕ) (hi : i < e.length), |e[i]| ≤ 1

/-- Concrete non-degenerate witness for `UnitNoise`. -/
theorem unitNoise_witness : UnitNoise 2 [(1 / 2 : ℝ), (-3 / 4 : ℝ)] := by
  refine ⟨rfl, fun i hi => ?_⟩
  match i with
  | 0 => norm_num
  | 1 => norm_num
  | i + 2 => simp at hi

/-- Real evaluation of generator linear combination `sum_i (g_i / 2^prec) * e_i`. -/
noncomputable def evalGensReal (prec : ℕ) : List ℤ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | g :: gs, e :: es => ((g : ℝ) / (2 : ℝ) ^ prec) * e + evalGensReal prec gs es

/-- Exact membership semantics of `AffineForm`:
`0 <= rad` and `|z - (center / 2^prec + sum_i (g_i / 2^prec) * e_i)| <= rad / 2^prec`. -/
def AffineForm.mem (e : List ℝ) (z : ℝ) (A : AffineForm) : Prop :=
  0 ≤ A.rad ∧
  |z - ((A.center : ℝ) / (2 : ℝ) ^ A.prec + evalGensReal A.prec A.gens e)| ≤
    (A.rad : ℝ) / (2 : ℝ) ^ A.prec

/-- Concrete non-degenerate witness for `AffineForm.mem`. -/
theorem affineForm_mem_witness :
    AffineForm.mem [(1 / 2 : ℝ), (-1 / 2 : ℝ)] (5 / 8 : ℝ) ⟨8, [4, 0], 1, 4⟩ := by
  simp only [AffineForm.mem, evalGensReal]
  norm_num

/-- Sum of absolute values of integer generators `sum_i |g_i|`. -/
def sumAbsInt : List ℤ → ℤ
  | [] => 0
  | g :: gs => (g.natAbs : ℤ) + sumAbsInt gs

lemma sumAbsInt_nonneg : ∀ gs : List ℤ, 0 ≤ sumAbsInt gs
  | [] => le_rfl
  | g :: gs => by
    unfold sumAbsInt
    have h1 : (0 : ℤ) ≤ (g.natAbs : ℤ) := Int.natCast_nonneg _
    have h2 := sumAbsInt_nonneg gs
    omega

lemma abs_evalGensReal_le (prec : ℕ) : ∀ (gs : List ℤ) (e : List ℝ),
    (∀ (i : ℕ) (hi : i < e.length), |e[i]| ≤ 1) →
    |evalGensReal prec gs e| ≤ (sumAbsInt gs : ℝ) / (2 : ℝ) ^ prec
  | [], _, _ => by simp [evalGensReal, sumAbsInt]
  | g :: gs, [], _ => by
    simp only [evalGensReal, abs_zero]
    have hnn : (0 : ℤ) ≤ sumAbsInt (g :: gs) := sumAbsInt_nonneg _
    have hnnR : (0 : ℝ) ≤ (sumAbsInt (g :: gs) : ℝ) := by exact_mod_cast hnn
    exact div_nonneg hnnR (pow2R_pos prec).le
  | g :: gs, e0 :: es, he => by
    have he0 : |e0| ≤ 1 := he 0 (by simp)
    have hes : ∀ (i : ℕ) (hi : i < es.length), |es[i]| ≤ 1 := fun i hi =>
      he (i + 1) (by simpa using hi)
    have ih := abs_evalGensReal_le prec gs es hes
    simp only [evalGensReal, sumAbsInt]
    have hterm : |((g : ℝ) / (2 : ℝ) ^ prec) * e0| ≤ ((g.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ prec := by
      rw [abs_mul, abs_div, abs_of_pos (pow2R_pos prec)]
      have hg : |(g : ℝ)| = ((g.natAbs : ℤ) : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
      rw [hg]
      have hnn : (0 : ℝ) ≤ ((g.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ prec :=
        div_nonneg (by exact_mod_cast Int.natCast_nonneg g.natAbs) (pow2R_pos prec).le
      calc
        ((g.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ prec * |e0|
            ≤ ((g.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ prec * 1 := mul_le_mul_of_nonneg_left he0 hnn
        _ = ((g.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ prec := mul_one _
    rw [Int.cast_add, add_div]
    exact (abs_add_le _ _).trans (add_le_add hterm ih)

/-- Sound concretization of an `AffineForm` to a `DInt` interval. -/
def AffineForm.toDInt (A : AffineForm) : DInt :=
  let r := A.rad + sumAbsInt A.gens
  ⟨A.center - r, A.center + r, A.prec⟩

@[simp] lemma AffineForm.toDInt_prec (A : AffineForm) : A.toDInt.prec = A.prec := rfl

lemma AffineForm.toDInt_mem {n : ℕ} {e : List ℝ} {z : ℝ} {A : AffineForm}
    (he : UnitNoise n e) (hA : A.mem e z) : A.toDInt.mem z := by
  have hg := abs_evalGensReal_le A.prec A.gens e he.2
  have h1 := abs_le.mp hA.2
  have h2 := abs_le.mp hg
  unfold DInt.mem AffineForm.toDInt
  push_cast
  rw [sub_div, add_div, add_div, add_div]
  constructor <;> linarith

/-- Symbolic subtraction `A - B` preserving shared generator cancellations. -/
def AffineForm.sub (A B : AffineForm) : AffineForm :=
  ⟨A.center - B.center, List.zipWith (· - ·) A.gens B.gens, A.rad + B.rad, A.prec⟩

lemma evalGensReal_sub (prec : ℕ) : ∀ (g1 g2 : List ℤ) (e : List ℝ),
    g1.length = e.length → g2.length = e.length →
    evalGensReal prec (List.zipWith (· - ·) g1 g2) e =
    evalGensReal prec g1 e - evalGensReal prec g2 e
  | [], [], [], _, _ => by simp [evalGensReal]
  | a :: as, b :: bs, e0 :: es, h1, h2 => by
    simp only [List.zipWith_cons_cons, evalGensReal]
    rw [evalGensReal_sub prec as bs es (by simpa using h1) (by simpa using h2)]
    push_cast
    ring
  | [], _, _ :: _, h1, _ => by simp at h1
  | _ :: _, [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _, [], h1, _ => by simp at h1
  | [], _ :: _, [], _, h2 => by simp at h2

lemma AffineForm.sub_mem {e : List ℝ} {z1 z2 : ℝ} {A B : AffineForm}
    (hp : B.prec = A.prec) (hg1 : A.gens.length = e.length) (hg2 : B.gens.length = e.length)
    (hA : A.mem e z1) (hB : B.mem e z2) :
    (A.sub B).mem e (z1 - z2) := by
  unfold AffineForm.mem AffineForm.sub at *
  rw [hp] at hB
  refine ⟨add_nonneg hA.1 hB.1, ?_⟩
  rw [evalGensReal_sub A.prec A.gens B.gens e hg1 hg2]
  have heq :
      z1 - z2 - (((A.center - B.center : ℤ) : ℝ) / (2 : ℝ) ^ A.prec +
        (evalGensReal A.prec A.gens e - evalGensReal A.prec B.gens e)) =
      (z1 - ((A.center : ℝ) / (2 : ℝ) ^ A.prec + evalGensReal A.prec A.gens e)) -
      (z2 - ((B.center : ℝ) / (2 : ℝ) ^ A.prec + evalGensReal A.prec B.gens e)) := by
    push_cast; ring
  rw [heq]
  push_cast
  rw [add_div]
  exact (abs_sub _ _).trans (add_le_add hA.2 hB.2)

/-! ### Part 5: General Rounding & Linear Transform Lemma for `AffineForm` -/

lemma evalGensReal_replicate_zero (prec : ℕ) : ∀ (n : ℕ) (e : List ℝ),
    evalGensReal prec (List.replicate n 0) e = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: es => by
    simp [List.replicate_succ, evalGensReal, evalGensReal_replicate_zero prec n es]

lemma evalGensReal_scale (prec : ℕ) (lam : ℤ) : ∀ (gs : List ℤ) (e : List ℝ),
    evalGensReal prec (gs.map (fun g => lam * g)) e = (lam : ℝ) * evalGensReal prec gs e
  | [], _ => by simp [evalGensReal]
  | _ :: _, [] => by simp [evalGensReal]
  | g :: gs, e0 :: es => by
    simp only [List.map_cons, evalGensReal]
    rw [evalGensReal_scale prec lam gs es]
    push_cast; ring

lemma evalGensReal_fdiv_err (prec : ℕ) (D : ℤ) (hD : 0 < D) :
    ∀ (gs : List ℤ) (e : List ℝ),
      gs.length = e.length →
      (∀ (i : ℕ) (hi : i < e.length), |e[i]| ≤ 1) →
      |evalGensReal prec gs e / (D : ℝ) - evalGensReal prec (gs.map (fun g => fdiv g D)) e| ≤
        (gs.length : ℝ) / (2 : ℝ) ^ prec
  | [], [], _, _ => by simp [evalGensReal]
  | g :: gs, e0 :: es, hlen, he => by
    have he0 : |e0| ≤ 1 := he 0 (by simp)
    have hes : ∀ (i : ℕ) (hi : i < es.length), |es[i]| ≤ 1 :=
      fun i hi => he (i + 1) (by simpa using hi)
    have ih := evalGensReal_fdiv_err prec D hD gs es (by simpa using hlen) hes
    simp only [List.map_cons, evalGensReal, List.length_cons]
    have hsplit :
        ((g : ℝ) / (2 : ℝ) ^ prec * e0 + evalGensReal prec gs es) / (D : ℝ) -
          (((fdiv g D : ℤ) : ℝ) / (2 : ℝ) ^ prec * e0 +
            evalGensReal prec (gs.map (fun g => fdiv g D)) es) =
        (((g : ℝ) / (D : ℝ) - ((fdiv g D : ℤ) : ℝ)) / (2 : ℝ) ^ prec) * e0 +
          (evalGensReal prec gs es / (D : ℝ) -
            evalGensReal prec (gs.map (fun g => fdiv g D)) es) := by ring
    rw [hsplit]
    have hterm : |(((g : ℝ) / (D : ℝ) - ((fdiv g D : ℤ) : ℝ)) / (2 : ℝ) ^ prec) * e0| ≤
        1 / (2 : ℝ) ^ prec := by
      rw [abs_mul, abs_div, abs_of_pos (pow2R_pos prec)]
      have hf := abs_sub_fdiv_le_one (a := g) hD
      calc
        |(g : ℝ) / (D : ℝ) - ((fdiv g D : ℤ) : ℝ)| / (2 : ℝ) ^ prec * |e0|
            ≤ (1 / (2 : ℝ) ^ prec) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hf (pow2R_pos prec).le) he0
                (abs_nonneg _) (by positivity)
        _ = 1 / (2 : ℝ) ^ prec := mul_one _
    calc
      |(((g : ℝ) / (D : ℝ) - ((fdiv g D : ℤ) : ℝ)) / (2 : ℝ) ^ prec) * e0 +
          (evalGensReal prec gs es / (D : ℝ) -
            evalGensReal prec (gs.map (fun g => fdiv g D)) es)|
          ≤ 1 / (2 : ℝ) ^ prec + (gs.length : ℝ) / (2 : ℝ) ^ prec :=
            (abs_add_le _ _).trans (add_le_add hterm ih)
      _ = ((gs.length + 1 : ℕ) : ℝ) / (2 : ℝ) ^ prec := by push_cast; ring
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Sound affine transformation `y ≈ (lam / 2^p) * z + cOff / 2^p` with error `<= errRad / 2^p`. -/
def affineLinearTransform (lam cOff errRad : ℤ) (A : AffineForm) : AffineForm :=
  let S := pow2Z A.prec
  let n : ℤ := (A.gens.length : ℤ)
  ⟨fdiv (lam * A.center) S + cOff,
   A.gens.map (fun g => fdiv (lam * g) S),
   cdiv ((lam.natAbs : ℤ) * A.rad) S + errRad + 1 + n,
   A.prec⟩

lemma affineLinearTransform_mem {n : ℕ} {e : List ℝ} {z y : ℝ} {A : AffineForm}
    {lam cOff errRad : ℤ}
    (he : UnitNoise n e) (hg : A.gens.length = n) (hA : A.mem e z) (herr_nn : 0 ≤ errRad)
    (happrox : |y - (((lam : ℝ) / (2 : ℝ) ^ A.prec) * z + (cOff : ℝ) / (2 : ℝ) ^ A.prec)| ≤
      (errRad : ℝ) / (2 : ℝ) ^ A.prec) :
    (affineLinearTransform lam cOff errRad A).mem e y := by
  set p := A.prec
  set S := pow2Z p
  have hS_posZ : (0 : ℤ) < S := pow2Z_pos p
  have hSR : (0 : ℝ) < (2 : ℝ) ^ p := pow2R_pos p
  have hS_cast : (S : ℝ) = (2 : ℝ) ^ p := pow2Z_eq_pow p
  have hrad_nn : 0 ≤ (lam.natAbs : ℤ) * A.rad := mul_nonneg (Int.natCast_nonneg _) hA.1
  have hcdiv_nn : 0 ≤ cdiv ((lam.natAbs : ℤ) * A.rad) S := by
    have h := real_le_cdiv (a := (lam.natAbs : ℤ) * A.rad) hS_posZ
    have h0 : (0 : ℝ) ≤ (((lam.natAbs : ℤ) * A.rad : ℤ) : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast hrad_nn) (Int.cast_pos.mpr hS_posZ).le
    have hR : (0 : ℝ) ≤ ((cdiv ((lam.natAbs : ℤ) * A.rad) S : ℤ) : ℝ) := h0.trans h
    exact_mod_cast hR
  unfold AffineForm.mem affineLinearTransform
  dsimp only
  refine ⟨by
    change 0 ≤ cdiv ((lam.natAbs : ℤ) * A.rad) S + errRad + 1 + (A.gens.length : ℤ)
    have hgn : (0 : ℤ) ≤ (A.gens.length : ℤ) := Int.natCast_nonneg _
    omega, ?_⟩
  have hmap_eq : A.gens.map (fun g => fdiv (lam * g) S) =
      (A.gens.map (fun g => lam * g)).map (fun g => fdiv g S) := by
    rw [List.map_map]; rfl
  have hgerr := evalGensReal_fdiv_err p S hS_posZ (A.gens.map (fun g => lam * g)) e
    (by simp [hg, he.1]) he.2
  rw [← hmap_eq, evalGensReal_scale p lam A.gens e, hS_cast, List.length_map] at hgerr
  have hcerr : |((lam * A.center : ℤ) : ℝ) / (2 : ℝ) ^ p - ((fdiv (lam * A.center) S : ℤ) : ℝ)| ≤ 1 := by
    simpa [hS_cast] using abs_sub_fdiv_le_one (a := lam * A.center) hS_posZ
  have hsplit :
      y - (((fdiv (lam * A.center) S + cOff : ℤ) : ℝ) / (2 : ℝ) ^ p +
            evalGensReal p (A.gens.map (fun g => fdiv (lam * g) S)) e) =
      (y - (((lam : ℝ) / (2 : ℝ) ^ p) * z + (cOff : ℝ) / (2 : ℝ) ^ p)) +
      (((lam : ℝ) / (2 : ℝ) ^ p) *
        (z - ((A.center : ℝ) / (2 : ℝ) ^ p + evalGensReal p A.gens e))) +
      ((((lam * A.center : ℤ) : ℝ) / (2 : ℝ) ^ p - ((fdiv (lam * A.center) S : ℤ) : ℝ)) /
        (2 : ℝ) ^ p) +
      ((lam : ℝ) * evalGensReal p A.gens e / (2 : ℝ) ^ p -
        evalGensReal p (A.gens.map (fun g => fdiv (lam * g) S)) e) := by
    push_cast; ring
  change |y - (((fdiv (lam * A.center) S + cOff : ℤ) : ℝ) / (2 : ℝ) ^ p +
            evalGensReal p (A.gens.map (fun g => fdiv (lam * g) S)) e)| ≤
      (((cdiv ((lam.natAbs : ℤ) * A.rad) S + errRad + 1 + (A.gens.length : ℤ) : ℤ) : ℝ)) /
        (2 : ℝ) ^ p
  rw [hsplit]
  have hlam_term :
      |((lam : ℝ) / (2 : ℝ) ^ p) *
        (z - ((A.center : ℝ) / (2 : ℝ) ^ p + evalGensReal p A.gens e))| ≤
      ((cdiv ((lam.natAbs : ℤ) * A.rad) S : ℤ) : ℝ) / (2 : ℝ) ^ p := by
    rw [abs_mul, abs_div, abs_of_pos hSR]
    have hlabs : |(lam : ℝ)| = ((lam.natAbs : ℤ) : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
    rw [hlabs]
    have hcd := real_le_cdiv (a := (lam.natAbs : ℤ) * A.rad) hS_posZ
    rw [hS_cast] at hcd
    calc
      ((lam.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ p *
          |z - ((A.center : ℝ) / (2 : ℝ) ^ p + evalGensReal p A.gens e)|
          ≤ ((lam.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ p * ((A.rad : ℝ) / (2 : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left hA.2
              (div_nonneg (by exact_mod_cast Int.natCast_nonneg lam.natAbs) hSR.le)
      _ = ((((lam.natAbs : ℤ) * A.rad : ℤ) : ℝ) / (2 : ℝ) ^ p) / (2 : ℝ) ^ p := by
            push_cast; ring
      _ ≤ ((cdiv ((lam.natAbs : ℤ) * A.rad) S : ℤ) : ℝ) / (2 : ℝ) ^ p :=
            div_le_div_of_nonneg_right hcd hSR.le
  have hcerr_div :
      |(((lam * A.center : ℤ) : ℝ) / (2 : ℝ) ^ p - ((fdiv (lam * A.center) S : ℤ) : ℝ)) /
        (2 : ℝ) ^ p| ≤ 1 / (2 : ℝ) ^ p := by
    rw [abs_div, abs_of_pos hSR]
    exact div_le_div_of_nonneg_right hcerr hSR.le
  have htri :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add happrox hlam_term))
        hcerr_div))
      hgerr)
  refine htri.trans ?_
  have hrhs :
      (((cdiv ((lam.natAbs : ℤ) * A.rad) S + errRad + 1 + (A.gens.length : ℤ) : ℤ) : ℝ)) /
        (2 : ℝ) ^ p =
      (errRad : ℝ) / (2 : ℝ) ^ p +
        ((cdiv ((lam.natAbs : ℤ) * A.rad) S : ℤ) : ℝ) / (2 : ℝ) ^ p +
        1 / (2 : ℝ) ^ p + (A.gens.length : ℝ) / (2 : ℝ) ^ p := by
    push_cast; ring
  rw [hrhs]

/-! ### Part 6: Optimal DeepZ/CROWN `ReLU` and MVT `Real.tanh` Relaxations -/

/-- Optimal DeepZ / Forward-CROWN triangle linear relaxation of `ReLU` on `AffineForm`. -/
def affineRelu (A : AffineForm) : AffineForm :=
  let I := A.toDInt
  let p := A.prec
  let n := A.gens.length
  if 0 ≤ I.lo then A
  else if I.hi ≤ 0 then ⟨0, List.replicate n 0, 0, p⟩
  else
    let S := pow2Z p
    let lam := fdiv (I.hi * S) (I.hi - I.lo)
    let M := Max.max (lam * (-I.lo)) ((S - lam) * I.hi)
    let half := fdiv M (2 * S)
    let err := cdiv M S - half
    affineLinearTransform lam half err A

lemma affineRelu_wf (A : AffineForm) :
    (affineRelu A).prec = A.prec ∧ (affineRelu A).gens.length = A.gens.length := by
  unfold affineRelu
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · simp
  · simp [affineLinearTransform]

lemma affineRelu_mem {n : ℕ} {e : List ℝ} {z : ℝ} {A : AffineForm}
    (he : UnitNoise n e) (hg : A.gens.length = n) (hA : A.mem e z) :
    (affineRelu A).mem e (Max.max 0 z) := by
  have hI : A.toDInt.mem z := AffineForm.toDInt_mem he hA
  set I := A.toDInt
  set p := A.prec
  have hp : I.prec = p := rfl
  have hSR : (0 : ℝ) < (2 : ℝ) ^ p := pow2R_pos p
  unfold affineRelu
  dsimp only
  split_ifs with hpos hneg
  · have hz0 : 0 ≤ z := (div_nonneg (by exact_mod_cast hpos) hSR.le).trans hI.1
    rw [max_eq_right hz0]
    exact hA
  · have hz0 : z ≤ 0 := hI.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) hSR.le)
    rw [max_eq_left hz0]
    unfold AffineForm.mem
    simp [evalGensReal_replicate_zero]
  · have hlo_neg : I.lo < 0 := by dsimp only [I] at *; omega
    have hhi_pos : 0 < I.hi := by dsimp only [I] at *; omega
    set S := pow2Z p
    have hS_posZ : (0 : ℤ) < S := pow2Z_pos p
    have hS_cast : (S : ℝ) = (2 : ℝ) ^ p := pow2Z_eq_pow p
    have hden_pos : (0 : ℤ) < I.hi - I.lo := by omega
    set lam := fdiv (I.hi * S) (I.hi - I.lo)
    have hlam_ge0 : 0 ≤ lam := Int.ediv_nonneg (mul_nonneg hhi_pos.le hS_posZ.le) hden_pos.le
    have hlam_leS : lam ≤ S := by
      have h1 : I.hi * S ≤ S * (I.hi - I.lo) := by nlinarith
      have h2 := fdiv_le_real (a := I.hi * S) hden_pos
      have h3 : ((I.hi * S : ℤ) : ℝ) / ((I.hi - I.lo : ℤ) : ℝ) ≤ (S : ℝ) := by
        rw [div_le_iff₀ (Int.cast_pos.mpr hden_pos)]
        exact_mod_cast h1
      have h4 : (lam : ℝ) ≤ (S : ℝ) := h2.trans h3
      exact_mod_cast h4
    set M := Max.max (lam * (-I.lo)) ((S - lam) * I.hi)
    have hM_nn : 0 ≤ M := le_trans (mul_nonneg hlam_ge0 (by omega)) (le_max_left _ _)
    set half := fdiv M (2 * S)
    set err := cdiv M S - half
    have h2S_pos : (0 : ℤ) < 2 * S := by omega
    have hhalf_le : ((half : ℤ) : ℝ) ≤ (M : ℝ) / (2 * (S : ℝ)) := by
      simpa [Int.cast_mul, Int.cast_ofNat] using fdiv_le_real (a := M) h2S_pos
    have hcdiv_ge : (M : ℝ) / (S : ℝ) ≤ ((cdiv M S : ℤ) : ℝ) := real_le_cdiv hS_posZ
    have hhalf_le_err : (half : ℝ) ≤ (err : ℝ) := by
      dsimp only [err]
      have hdiv2 : (M : ℝ) / (2 * (S : ℝ)) = ((M : ℝ) / (S : ℝ)) / 2 := by ring
      push_cast
      linarith
    have herr_nn : 0 ≤ err := by
      have hhalf_nn : (0 : ℤ) ≤ half := Int.ediv_nonneg hM_nn h2S_pos.le
      have hhalfR : (0 : ℝ) ≤ (half : ℝ) := by exact_mod_cast hhalf_nn
      exact_mod_cast (hhalfR.trans hhalf_le_err)
    have hlamR0 : (0 : ℝ) ≤ (lam : ℝ) / (2 : ℝ) ^ p :=
      div_nonneg (by exact_mod_cast hlam_ge0) hSR.le
    have hlamR1 : (lam : ℝ) / (2 : ℝ) ^ p ≤ 1 := by
      rw [div_le_one hSR, ← hS_cast]; exact_mod_cast hlam_leS
    have hdiff_bounds : 0 ≤ Max.max 0 z - ((lam : ℝ) / (2 : ℝ) ^ p) * z ∧
        Max.max 0 z - ((lam : ℝ) / (2 : ℝ) ^ p) * z ≤ ((cdiv M S : ℤ) : ℝ) / (2 : ℝ) ^ p := by
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [max_eq_right hz0]
        constructor
        · nlinarith
        · have h1 : (1 - (lam : ℝ) / (2 : ℝ) ^ p) * z ≤
              (1 - (lam : ℝ) / (2 : ℝ) ^ p) * ((I.hi : ℝ) / (2 : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left (by simpa [hp] using hI.2) (by linarith)
          have h2 : (1 - (lam : ℝ) / (2 : ℝ) ^ p) * ((I.hi : ℝ) / (2 : ℝ) ^ p) =
              (((S - lam) * I.hi : ℤ) : ℝ) / (2 : ℝ) ^ p / (2 : ℝ) ^ p := by
            push_cast; rw [hS_cast]; field_simp [hSR.ne']
          have h3 : (((S - lam) * I.hi : ℤ) : ℝ) ≤ (M : ℝ) :=
            Int.cast_le.mpr (le_max_right _ _)
          calc
            z - (lam : ℝ) / (2 : ℝ) ^ p * z = (1 - (lam : ℝ) / (2 : ℝ) ^ p) * z := by ring
            _ ≤ (((S - lam) * I.hi : ℤ) : ℝ) / (2 : ℝ) ^ p / (2 : ℝ) ^ p := by rw [← h2]; exact h1
            _ ≤ ((M : ℝ) / (S : ℝ)) / (2 : ℝ) ^ p := by
                  rw [hS_cast]
                  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3 hSR.le) hSR.le
            _ ≤ ((cdiv M S : ℤ) : ℝ) / (2 : ℝ) ^ p :=
                  div_le_div_of_nonneg_right hcdiv_ge hSR.le
      · rw [max_eq_left hz0.le]
        constructor
        · nlinarith
        · have h1 : -((lam : ℝ) / (2 : ℝ) ^ p * z) ≤
              ((lam : ℝ) / (2 : ℝ) ^ p) * (-((I.lo : ℝ) / (2 : ℝ) ^ p)) := by
            have hI1 : (I.lo : ℝ) / (2 : ℝ) ^ p ≤ z := by simpa [hp] using hI.1
            have := mul_le_mul_of_nonneg_left (neg_le_neg hI1) hlamR0
            linarith
          have h2 : ((lam : ℝ) / (2 : ℝ) ^ p) * (-((I.lo : ℝ) / (2 : ℝ) ^ p)) =
              ((lam * (-I.lo) : ℤ) : ℝ) / (2 : ℝ) ^ p / (2 : ℝ) ^ p := by
            push_cast; ring
          have h3 : ((lam * (-I.lo) : ℤ) : ℝ) ≤ (M : ℝ) :=
            Int.cast_le.mpr (le_max_left _ _)
          calc
            0 - (lam : ℝ) / (2 : ℝ) ^ p * z = -((lam : ℝ) / (2 : ℝ) ^ p * z) := by ring
            _ ≤ ((lam * (-I.lo) : ℤ) : ℝ) / (2 : ℝ) ^ p / (2 : ℝ) ^ p := by rw [← h2]; exact h1
            _ ≤ ((M : ℝ) / (S : ℝ)) / (2 : ℝ) ^ p := by
                  rw [hS_cast]
                  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3 hSR.le) hSR.le
            _ ≤ ((cdiv M S : ℤ) : ℝ) / (2 : ℝ) ^ p :=
                  div_le_div_of_nonneg_right hcdiv_ge hSR.le
    have happrox : |Max.max 0 z - (((lam : ℝ) / (2 : ℝ) ^ p) * z + (half : ℝ) / (2 : ℝ) ^ p)| ≤
        (err : ℝ) / (2 : ℝ) ^ p := by
      rw [abs_le]
      have hhe : (half : ℝ) / (2 : ℝ) ^ p ≤ (err : ℝ) / (2 : ℝ) ^ p :=
        div_le_div_of_nonneg_right hhalf_le_err hSR.le
      have herr_eq : (err : ℝ) / (2 : ℝ) ^ p =
          ((cdiv M S : ℤ) : ℝ) / (2 : ℝ) ^ p - (half : ℝ) / (2 : ℝ) ^ p := by
        dsimp only [err]; push_cast; rw [sub_div]
      constructor <;> linarith [hdiff_bounds.1, hdiff_bounds.2]
    exact affineLinearTransform_mem he hg hA herr_nn happrox

/-- Sound MVT derivative-slope linear relaxation of `Real.tanh` on `AffineForm`, with
automatic fallback to tight monotone interval `I.tanh` when error exceeds interval half-width. -/
def affineTanh (A : AffineForm) : AffineForm :=
  let I := A.toDInt
  let p := A.prec
  let n := A.gens.length
  let S := pow2Z p
  let tI := I.tanh
  let tI_mid := fdiv (tI.lo + tI.hi) 2
  let tI_rad := Max.max (tI_mid - tI.lo) (tI.hi - tI_mid)
  let dI := DInt.sub (DInt.one p) tI.sq
  let lam := fdiv (dI.lo + dI.hi) 2
  let dSlope := Max.max (lam - dI.lo) (dI.hi - lam)
  let mid := fdiv (I.lo + I.hi) 2
  let radI := Max.max (mid - I.lo) (I.hi - mid)
  let tMid := (DInt.ofDyad mid p).tanh
  let tmC := fdiv (tMid.lo + tMid.hi) 2
  let tmE := Max.max (tmC - tMid.lo) (tMid.hi - tmC)
  let errRad := tmE + cdiv (dSlope * radI) S
  let Ashift : AffineForm := ⟨A.center - mid, A.gens, A.rad, p⟩
  let linForm := affineLinearTransform lam tmC errRad Ashift
  if linForm.rad < tI_rad then linForm
  else ⟨tI_mid, List.replicate n 0, tI_rad, p⟩

lemma affineTanh_wf (A : AffineForm) :
    (affineTanh A).prec = A.prec ∧ (affineTanh A).gens.length = A.gens.length := by
  unfold affineTanh
  dsimp only
  split_ifs
  · simp [affineLinearTransform]
  · simp

lemma mid_rad_mem {I : DInt} {x : ℝ} (hI : I.mem x) :
    let mid := fdiv (I.lo + I.hi) 2
    let rad := Max.max (mid - I.lo) (I.hi - mid)
    0 ≤ rad ∧ |x - (mid : ℝ) / (2 : ℝ) ^ I.prec| ≤ (rad : ℝ) / (2 : ℝ) ^ I.prec := by
  have hle : I.lo ≤ I.hi := DInt.valid_of_mem hI
  set mid := fdiv (I.lo + I.hi) 2
  set rad := Max.max (mid - I.lo) (I.hi - mid)
  have hrad_nn : 0 ≤ rad := by
    have h2 : (mid - I.lo) + (I.hi - mid) = I.hi - I.lo := by omega
    have hge : 0 ≤ I.hi - I.lo := by omega
    by_cases hc : 0 ≤ mid - I.lo
    · exact hc.trans (le_max_left _ _)
    · have : 0 ≤ I.hi - mid := by omega
      exact this.trans (le_max_right _ _)
  refine ⟨hrad_nn, ?_⟩
  rw [abs_le]
  have h1 : -((rad : ℝ) / (2 : ℝ) ^ I.prec) ≤ (I.lo : ℝ) / (2 : ℝ) ^ I.prec - (mid : ℝ) / (2 : ℝ) ^ I.prec := by
    rw [← neg_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (pow2R_pos I.prec).le
    have h : (mid - I.lo : ℤ) ≤ rad := le_max_left _ _
    have hR : ((mid - I.lo : ℤ) : ℝ) ≤ (rad : ℝ) := Int.cast_le.mpr h
    push_cast at hR; linarith
  have h2 : (I.hi : ℝ) / (2 : ℝ) ^ I.prec - (mid : ℝ) / (2 : ℝ) ^ I.prec ≤ (rad : ℝ) / (2 : ℝ) ^ I.prec := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (pow2R_pos I.prec).le
    have h : (I.hi - mid : ℤ) ≤ rad := le_max_right _ _
    have hR : ((I.hi - mid : ℤ) : ℝ) ≤ (rad : ℝ) := Int.cast_le.mpr h
    push_cast at hR; linarith
  exact ⟨by linarith [hI.1], by linarith [hI.2]⟩

lemma affineTanh_mem {n : ℕ} {e : List ℝ} {z : ℝ} {A : AffineForm}
    (he : UnitNoise n e) (hg : A.gens.length = n) (hA : A.mem e z) :
    (affineTanh A).mem e (Real.tanh z) := by
  have hI : A.toDInt.mem z := AffineForm.toDInt_mem he hA
  set I := A.toDInt
  set p := A.prec
  set S := pow2Z p
  have hS_posZ : (0 : ℤ) < S := pow2Z_pos p
  have hSR : (0 : ℝ) < (2 : ℝ) ^ p := pow2R_pos p
  have hS_cast : (S : ℝ) = (2 : ℝ) ^ p := pow2Z_eq_pow p
  set tI := I.tanh
  have htI_z : tI.mem (Real.tanh z) := DInt.tanh_mem hI
  have htI_mr := mid_rad_mem htI_z
  unfold affineTanh
  dsimp only
  split_ifs with hlt
  · -- Linear MVT relaxation branch
    set dI := DInt.sub (DInt.one p) tI.sq
    have hdI_prec : dI.prec = p := by simp [dI, tI, I, p]
    set lam := fdiv (dI.lo + dI.hi) 2
    set dSlope := Max.max (lam - dI.lo) (dI.hi - lam)
    set mid := fdiv (I.lo + I.hi) 2
    set radI := Max.max (mid - I.lo) (I.hi - mid)
    set tMid := (DInt.ofDyad mid p).tanh
    set tmC := fdiv (tMid.lo + tMid.hi) 2
    set tmE := Max.max (tmC - tMid.lo) (tMid.hi - tmC)
    set c : ℝ := (mid : ℝ) / (2 : ℝ) ^ p
    have hI_mr := mid_rad_mem hI
    have htm_mem : tMid.mem (Real.tanh c) := DInt.tanh_mem (DInt.ofDyad_mem mid p)
    have htm_mr := mid_rad_mem htm_mem
    have hmid_in_I : I.mem c := by
      have hle : I.lo ≤ I.hi := DInt.valid_of_mem hI
      have h1 : I.lo ≤ mid := by dsimp only [mid, fdiv]; omega
      have h2 : mid ≤ I.hi := by dsimp only [mid, fdiv]; omega
      unfold DInt.mem
      exact ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr h1) hSR.le,
             div_le_div_of_nonneg_right (Int.cast_le.mpr h2) hSR.le⟩
    have hdI_valid : ∀ t, I.mem t → dI.mem (1 - (Real.tanh t) ^ 2) := fun t ht =>
      DInt.sub_mem (DInt.one_mem p) (DInt.sq_mem (DInt.tanh_mem ht))
    have hdI_mr_at : ∀ t, I.mem t →
        |1 - (Real.tanh t) ^ 2 - (lam : ℝ) / (2 : ℝ) ^ p| ≤ (dSlope : ℝ) / (2 : ℝ) ^ p := by
      intro t ht
      have hm := (mid_rad_mem (hdI_valid t ht)).2
      rw [hdI_prec] at hm
      exact hm
    have hdSlope_nn : 0 ≤ dSlope := (mid_rad_mem (hdI_valid z hI)).1
    -- MVT on g(t) = tanh(t) - (lam / 2^p) * t over [I.lo/2^p, I.hi/2^p]
    let g : ℝ → ℝ := fun t => Real.tanh t - ((lam : ℝ) / (2 : ℝ) ^ p) * t
    let g' : ℝ → ℝ := fun t => 1 - (Real.tanh t) ^ 2 - (lam : ℝ) / (2 : ℝ) ^ p
    have hgd : ∀ t, HasDerivAt g (g' t) t := fun t => by
      have h1 := hasDerivAt_real_tanh t
      have h2 : HasDerivAt (fun s => ((lam : ℝ) / (2 : ℝ) ^ p) * s) ((lam : ℝ) / (2 : ℝ) ^ p) t := by
        simpa using (hasDerivAt_id' t).const_mul ((lam : ℝ) / (2 : ℝ) ^ p)
      exact h1.fun_sub h2
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g')
      (s := Set.Icc ((I.lo : ℝ) / (2 : ℝ) ^ p) ((I.hi : ℝ) / (2 : ℝ) ^ p))
      (C := (dSlope : ℝ) / (2 : ℝ) ^ p)
      (fun t _ => (hgd t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hdI_mr_at t ht)
      (convex_Icc _ _) hmid_in_I hI
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hgdiff : g z - g c = Real.tanh z - Real.tanh c - ((lam : ℝ) / (2 : ℝ) ^ p) * (z - c) := by
      dsimp only [g]; ring
    rw [hgdiff] at hmvt
    have hmvt_bd : |Real.tanh z - Real.tanh c - ((lam : ℝ) / (2 : ℝ) ^ p) * (z - c)| ≤
        ((cdiv (dSlope * radI) S : ℤ) : ℝ) / (2 : ℝ) ^ p := by
      have hdSlopeR : (0 : ℝ) ≤ (dSlope : ℝ) := by exact_mod_cast hdSlope_nn
      have hprod := mul_le_mul_of_nonneg_left hI_mr.2 (div_nonneg hdSlopeR hSR.le)
      have hcd := real_le_cdiv (a := dSlope * radI) hS_posZ
      rw [hS_cast] at hcd
      calc
        |Real.tanh z - Real.tanh c - ((lam : ℝ) / (2 : ℝ) ^ p) * (z - c)|
            ≤ (dSlope : ℝ) / (2 : ℝ) ^ p * |z - c| := hmvt
        _ ≤ (dSlope : ℝ) / (2 : ℝ) ^ p * ((radI : ℝ) / (2 : ℝ) ^ p) := hprod
        _ = (((dSlope * radI : ℤ) : ℝ) / (2 : ℝ) ^ p) / (2 : ℝ) ^ p := by push_cast; ring
        _ ≤ ((cdiv (dSlope * radI) S : ℤ) : ℝ) / (2 : ℝ) ^ p :=
            div_le_div_of_nonneg_right hcd hSR.le
    have hcd_nn : 0 ≤ cdiv (dSlope * radI) S := by
      have hnn : 0 ≤ dSlope * radI := mul_nonneg hdSlope_nn hI_mr.1
      have h0 : (0 : ℝ) ≤ ((dSlope * radI : ℤ) : ℝ) / (S : ℝ) :=
        div_nonneg (by exact_mod_cast hnn) (Int.cast_pos.mpr hS_posZ).le
      exact_mod_cast (h0.trans (real_le_cdiv hS_posZ))
    have hshift_mem : (AffineForm.mk (A.center - mid) A.gens A.rad p).mem e (z - c) := by
      unfold AffineForm.mem at hA ⊢
      refine ⟨hA.1, ?_⟩
      have heq : z - c - (((A.center - mid : ℤ) : ℝ) / (2 : ℝ) ^ p + evalGensReal p A.gens e) =
          z - ((A.center : ℝ) / (2 : ℝ) ^ p + evalGensReal p A.gens e) := by
        dsimp only [c]; push_cast; ring
      rw [heq]; exact hA.2
    have happrox : |Real.tanh z - (((lam : ℝ) / (2 : ℝ) ^ p) * (z - c) + (tmC : ℝ) / (2 : ℝ) ^ p)| ≤
        ((tmE + cdiv (dSlope * radI) S : ℤ) : ℝ) / (2 : ℝ) ^ p := by
      have hsp :
          Real.tanh z - (((lam : ℝ) / (2 : ℝ) ^ p) * (z - c) + (tmC : ℝ) / (2 : ℝ) ^ p) =
          (Real.tanh c - (tmC : ℝ) / (2 : ℝ) ^ p) +
          (Real.tanh z - Real.tanh c - ((lam : ℝ) / (2 : ℝ) ^ p) * (z - c)) := by ring
      rw [hsp]
      push_cast; rw [add_div]
      have htm_e : |Real.tanh c - (tmC : ℝ) / (2 : ℝ) ^ p| ≤ (tmE : ℝ) / (2 : ℝ) ^ p := by
        have h := htm_mr.2
        have hp_tm : tMid.prec = p := by simp [tMid]
        rw [hp_tm] at h
        exact h
      exact (abs_add_le _ _).trans (add_le_add htm_e hmvt_bd)
    exact affineLinearTransform_mem he hg hshift_mem (add_nonneg htm_mr.1 hcd_nn) happrox
  · -- Fallback to tight monotone interval `tI = I.tanh`
    unfold AffineForm.mem
    rw [evalGensReal_replicate_zero, add_zero]
    exact ⟨htI_mr.1, by simpa [tI, I] using htI_mr.2⟩

/-! ### Part 7: Exact Multi-Layer Symbolic Forward-CROWN Propagator & Soundness -/

/-- Exact integer accumulation of `sum_k w_k * A_k` across centers, generators, and radii. -/
def affineAccAux (n : ℕ) : List ℤ → List AffineForm → ℤ × List ℤ × ℤ
  | [], _ => (0, List.replicate n 0, 0)
  | _, [] => (0, List.replicate n 0, 0)
  | w :: ws, A :: As =>
    let (cAcc, gAcc, rAcc) := affineAccAux n ws As
    let cNew := w * A.center + cAcc
    let gNew := List.zipWith (fun g ga => w * g + ga) A.gens gAcc
    let rNew := (w.natAbs : ℤ) * A.rad + rAcc
    (cNew, gNew, rNew)

lemma affineAccAux_gens_len (n : ℕ) : ∀ (ws : List ℤ) (As : List AffineForm),
    (∀ A ∈ As, A.gens.length = n) →
    (affineAccAux n ws As).2.1.length = n
  | [], _, _ => by simp [affineAccAux]
  | _ :: _, [], _ => by simp [affineAccAux]
  | w :: ws, A :: As, hlen => by
    have hA : A.gens.length = n := hlen A (List.mem_cons_self ..)
    have hAs : (affineAccAux n ws As).2.1.length = n :=
      affineAccAux_gens_len n ws As (fun B hB => hlen B (List.mem_cons_of_mem A hB))
    simp [affineAccAux, hA, hAs]

lemma evalGensReal_lincomb (wPrec prec : ℕ) (w : ℤ) :
    ∀ (gs gAcc : List ℤ) (e : List ℝ),
      gs.length = e.length → gAcc.length = e.length →
      evalGensReal prec (List.zipWith (fun g ga => w * g + ga) gs gAcc) e / (2 : ℝ) ^ wPrec =
      ((w : ℝ) / (2 : ℝ) ^ wPrec) * evalGensReal prec gs e +
        evalGensReal prec gAcc e / (2 : ℝ) ^ wPrec
  | [], [], [], _, _ => by simp [evalGensReal]
  | g :: gs, ga :: gas, e0 :: es, h1, h2 => by
    simp only [List.zipWith_cons_cons, evalGensReal]
    rw [add_div, evalGensReal_lincomb wPrec prec w gs gas es (by simpa using h1) (by simpa using h2)]
    push_cast
    ring
  | [], _, _ :: _, h1, _ => by simp at h1
  | _ :: _, [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _, [], h1, _ => by simp at h1
  | [], _ :: _, [], _, h2 => by simp at h2

/-- Listwise membership of `xs : List ℝ` in `As : List AffineForm`. -/
structure ListAffineMem (e : List ℝ) (xs : List ℝ) (As : List AffineForm) : Prop where
  len : xs.length = As.length
  mem : ∀ (i : ℕ) (h : i < xs.length), (As[i]'(len ▸ h)).mem e (xs[i])

lemma affineAccAux_sound (n wPrec prec : ℕ) (e : List ℝ) (he_len : e.length = n) :
    ∀ (ws : List ℤ) (xs : List ℝ) (As : List AffineForm),
      (∀ A ∈ As, A.prec = prec ∧ A.gens.length = n) →
      ListAffineMem e xs As →
      let (cAcc, gAcc, rAcc) := affineAccAux n ws As
      0 ≤ rAcc ∧
      |realDyadDot wPrec ws xs -
        ((cAcc : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) +
          evalGensReal prec gAcc e / (2 : ℝ) ^ wPrec)| ≤
        (rAcc : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec)
  | [], _, _, _, _ => by
    simp [affineAccAux, realDyadDot, evalGensReal_replicate_zero]
  | _ :: _, [], [], _, _ => by
    simp [affineAccAux, realDyadDot, evalGensReal_replicate_zero]
  | _ :: _, [], _ :: _, _, hmem => by cases hmem.1
  | _ :: _, _ :: _, [], _, hmem => by cases hmem.1
  | w :: ws, x :: xs, A :: As, hwf, hmem => by
    have hA_wf := hwf A (List.mem_cons_self ..)
    have hAs_wf : ∀ B ∈ As, B.prec = prec ∧ B.gens.length = n :=
      fun B hB => hwf B (List.mem_cons_of_mem A hB)
    have hA_mem : A.mem e x := hmem.2 0 (by simp)
    have hAs_mem : ListAffineMem e xs As :=
      ⟨by simpa using hmem.1, fun i hi => hmem.2 (i + 1) (by simpa using hi)⟩
    have ih := affineAccAux_sound n wPrec prec e he_len ws xs As hAs_wf hAs_mem
    have hgAcc_len : (affineAccAux n ws As).2.1.length = n :=
      affineAccAux_gens_len n ws As (fun B hB => (hAs_wf B hB).2)
    have hA_rad : 0 ≤ A.rad := hA_mem.1
    have hA_err := hA_mem.2
    rw [hA_wf.1] at hA_err
    simp only [affineAccAux, realDyadDot]
    refine ⟨by have : (0 : ℤ) ≤ (w.natAbs : ℤ) * A.rad := mul_nonneg (Int.natCast_nonneg _) hA_rad; omega, ?_⟩
    rw [evalGensReal_lincomb wPrec prec w A.gens (affineAccAux n ws As).2.1 e
      (hA_wf.2.trans he_len.symm) (hgAcc_len.trans he_len.symm)]
    have hsplit :
        (w : ℝ) / (2 : ℝ) ^ wPrec * x + realDyadDot wPrec ws xs -
          (((w * A.center + (affineAccAux n ws As).1 : ℤ) : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) +
            ((w : ℝ) / (2 : ℝ) ^ wPrec * evalGensReal prec A.gens e +
              evalGensReal prec (affineAccAux n ws As).2.1 e / (2 : ℝ) ^ wPrec)) =
        ((w : ℝ) / (2 : ℝ) ^ wPrec) *
          (x - ((A.center : ℝ) / (2 : ℝ) ^ prec + evalGensReal prec A.gens e)) +
        (realDyadDot wPrec ws xs -
          (((affineAccAux n ws As).1 : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) +
            evalGensReal prec (affineAccAux n ws As).2.1 e / (2 : ℝ) ^ wPrec)) := by
      push_cast; ring
    rw [hsplit]
    have hw_term :
        |((w : ℝ) / (2 : ℝ) ^ wPrec) *
          (x - ((A.center : ℝ) / (2 : ℝ) ^ prec + evalGensReal prec A.gens e))| ≤
        (((w.natAbs : ℤ) * A.rad : ℤ) : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) := by
      rw [abs_mul, abs_div, abs_of_pos (pow2R_pos wPrec)]
      have hwabs : |(w : ℝ)| = ((w.natAbs : ℤ) : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
      rw [hwabs]
      have hw_nn : (0 : ℝ) ≤ ((w.natAbs : ℤ) : ℝ) := by exact_mod_cast Int.natCast_nonneg w.natAbs
      have h1 := mul_le_mul_of_nonneg_left hA_err (div_nonneg hw_nn (pow2R_pos wPrec).le)
      calc
        ((w.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ wPrec *
            |x - ((A.center : ℝ) / (2 : ℝ) ^ prec + evalGensReal prec A.gens e)|
            ≤ ((w.natAbs : ℤ) : ℝ) / (2 : ℝ) ^ wPrec * ((A.rad : ℝ) / (2 : ℝ) ^ prec) := h1
        _ = (((w.natAbs : ℤ) * A.rad : ℤ) : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) := by
              push_cast; ring
    calc
      |((w : ℝ) / (2 : ℝ) ^ wPrec) *
          (x - ((A.center : ℝ) / (2 : ℝ) ^ prec + evalGensReal prec A.gens e)) +
        (realDyadDot wPrec ws xs -
          (((affineAccAux n ws As).1 : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) +
            evalGensReal prec (affineAccAux n ws As).2.1 e / (2 : ℝ) ^ wPrec))|
          ≤ (((w.natAbs : ℤ) * A.rad : ℤ) : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) +
              ((affineAccAux n ws As).2.2 : ℝ) / ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) :=
            (abs_add_le _ _).trans (add_le_add hw_term ih.2)
      _ = ((((w.natAbs : ℤ) * A.rad + (affineAccAux n ws As).2.2 : ℤ) : ℝ)) /
            ((2 : ℝ) ^ wPrec * (2 : ℝ) ^ prec) := by
            push_cast; rw [add_div]

/-- Apply activation relaxation on an `AffineForm`. -/
def Act.evalAffine : Act → AffineForm → AffineForm
  | .id, A => A
  | .relu, A => affineRelu A
  | .tanh, A => affineTanh A

lemma Act.evalAffine_wf (a : Act) (A : AffineForm) :
    (a.evalAffine A).prec = A.prec ∧ (a.evalAffine A).gens.length = A.gens.length := by
  cases a with
  | id => exact ⟨rfl, rfl⟩
  | relu => exact affineRelu_wf A
  | tanh => exact affineTanh_wf A

lemma Act.evalAffine_mem (a : Act) {n : ℕ} {e : List ℝ} {z : ℝ} {A : AffineForm}
    (he : UnitNoise n e) (hg : A.gens.length = n) (hA : A.mem e z) :
    (a.evalAffine A).mem e (a.evalReal z) := by
  cases a with
  | id => exact hA
  | relu => exact affineRelu_mem he hg hA
  | tanh => exact affineTanh_mem he hg hA

/-- Pure-kernel Symbolic Forward-CROWN propagation through one neural network layer. -/
def evalLayerCROWN (n prec : ℕ) (L : NNLayer) (As : List AffineForm) : List AffineForm :=
  let W := pow2Z L.wPrec
  let S := pow2Z prec
  List.zipWith (fun row b =>
    let (cAcc, gAcc, rAcc) := affineAccAux n row As
    let pre : AffineForm :=
      ⟨fdiv (b * S + cAcc) W,
       gAcc.map (fun g => fdiv g W),
       cdiv rAcc W + 1 + (n : ℤ),
       prec⟩
    L.act.evalAffine pre)
    L.weights L.biases

/-- Pure-kernel Symbolic Forward-CROWN propagation through an entire multi-layer network. -/
def evalNNCROWN (n prec : ℕ) : List NNLayer → List AffineForm → List AffineForm
  | [], As => As
  | L :: Ls, As => evalNNCROWN n prec Ls (evalLayerCROWN n prec L As)

lemma evalLayerCROWN_wf (n prec : ℕ) (L : NNLayer) (As : List AffineForm)
    (hwf : ∀ A ∈ As, A.prec = prec ∧ A.gens.length = n) :
    ∀ B ∈ evalLayerCROWN n prec L As, B.prec = prec ∧ B.gens.length = n := by
  intro B hB
  unfold evalLayerCROWN at hB
  rw [List.mem_iff_getElem] at hB
  obtain ⟨i, hi, rfl⟩ := hB
  simp only [List.getElem_zipWith]
  have hi_w : i < L.weights.length := by simp at hi; omega
  have hi_b : i < L.biases.length := by simp at hi; omega
  set row := L.weights[i]'hi_w
  set b := L.biases[i]'hi_b
  let pre : AffineForm :=
    ⟨fdiv (b * pow2Z prec + (affineAccAux n row As).1) (pow2Z L.wPrec),
     (affineAccAux n row As).2.1.map (fun g => fdiv g (pow2Z L.wPrec)),
     cdiv (affineAccAux n row As).2.2 (pow2Z L.wPrec) + 1 + (n : ℤ),
     prec⟩
  have hact := Act.evalAffine_wf L.act pre
  have hglen : (affineAccAux n row As).2.1.length = n :=
    affineAccAux_gens_len n row As (fun A hA => (hwf A hA).2)
  exact ⟨hact.1, by rw [hact.2]; simp [pre, hglen]⟩

lemma evalLayerCROWN_sound (n prec : ℕ) (L : NNLayer) {e xs : List ℝ} {As : List AffineForm}
    (he : UnitNoise n e) (hwf : ∀ A ∈ As, A.prec = prec ∧ A.gens.length = n)
    (hmem : ListAffineMem e xs As) :
    ListAffineMem e (evalLayerReal L xs) (evalLayerCROWN n prec L As) := by
  have hlen : (evalLayerReal L xs).length = (evalLayerCROWN n prec L As).length := by
    simp [evalLayerReal, evalLayerCROWN]
  refine ⟨hlen, fun i hi => ?_⟩
  have hi_rb : i < L.weights.length ∧ i < L.biases.length := by
    simp only [evalLayerReal, List.length_zipWith, Nat.lt_min] at hi
    exact hi
  simp only [evalLayerReal, evalLayerCROWN, List.getElem_zipWith]
  set row := L.weights[i]'(hi_rb.1)
  set b := L.biases[i]'(hi_rb.2)
  have hacc := affineAccAux_sound n L.wPrec prec e he.1 row xs As hwf hmem
  set cAcc := (affineAccAux n row As).1
  set gAcc := (affineAccAux n row As).2.1
  set rAcc := (affineAccAux n row As).2.2
  have hgAcc_len : gAcc.length = n := affineAccAux_gens_len n row As (fun A hA => (hwf A hA).2)
  set W := pow2Z L.wPrec
  set S := pow2Z prec
  have hW_posZ : (0 : ℤ) < W := pow2Z_pos L.wPrec
  have hW_cast : (W : ℝ) = (2 : ℝ) ^ L.wPrec := pow2Z_eq_pow L.wPrec
  have hS_cast : (S : ℝ) = (2 : ℝ) ^ prec := pow2Z_eq_pow prec
  have hSR : (0 : ℝ) < (2 : ℝ) ^ prec := pow2R_pos prec
  have hWR : (0 : ℝ) < (2 : ℝ) ^ L.wPrec := pow2R_pos L.wPrec
  have hcd_nn : 0 ≤ cdiv rAcc W := by
    have h0 : (0 : ℝ) ≤ (rAcc : ℝ) / (W : ℝ) :=
      div_nonneg (by exact_mod_cast hacc.1) (Int.cast_pos.mpr hW_posZ).le
    exact_mod_cast (h0.trans (real_le_cdiv hW_posZ))
  have hpre_mem : (AffineForm.mk (fdiv (b * S + cAcc) W) (gAcc.map (fun g => fdiv g W))
      (cdiv rAcc W + 1 + (n : ℤ)) prec).mem e
      ((b : ℝ) / (2 : ℝ) ^ L.wPrec + realDyadDot L.wPrec row xs) := by
    unfold AffineForm.mem
    dsimp only
    refine ⟨by have : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n; omega, ?_⟩
    have hcerr := abs_sub_fdiv_le_one (a := b * S + cAcc) hW_posZ
    rw [hW_cast] at hcerr
    have hgerr := evalGensReal_fdiv_err prec W hW_posZ gAcc e (hgAcc_len.trans he.1.symm) he.2
    rw [hW_cast, hgAcc_len] at hgerr
    have hsplit :
        (b : ℝ) / (2 : ℝ) ^ L.wPrec + realDyadDot L.wPrec row xs -
          (((fdiv (b * S + cAcc) W : ℤ) : ℝ) / (2 : ℝ) ^ prec +
            evalGensReal prec (gAcc.map (fun g => fdiv g W)) e) =
        (realDyadDot L.wPrec row xs -
          ((cAcc : ℝ) / ((2 : ℝ) ^ L.wPrec * (2 : ℝ) ^ prec) +
            evalGensReal prec gAcc e / (2 : ℝ) ^ L.wPrec)) +
        ((((b * S + cAcc : ℤ) : ℝ) / (2 : ℝ) ^ L.wPrec - ((fdiv (b * S + cAcc) W : ℤ) : ℝ)) /
          (2 : ℝ) ^ prec) +
        (evalGensReal prec gAcc e / (2 : ℝ) ^ L.wPrec -
          evalGensReal prec (gAcc.map (fun g => fdiv g W)) e) := by
      push_cast; rw [hS_cast]; field_simp [hWR.ne', hSR.ne']; ring
    rw [hsplit]
    have hcd := real_le_cdiv (a := rAcc) hW_posZ
    rw [hW_cast] at hcd
    have hterm1 : |realDyadDot L.wPrec row xs -
        ((cAcc : ℝ) / ((2 : ℝ) ^ L.wPrec * (2 : ℝ) ^ prec) +
          evalGensReal prec gAcc e / (2 : ℝ) ^ L.wPrec)| ≤
        ((cdiv rAcc W : ℤ) : ℝ) / (2 : ℝ) ^ prec := by
      calc
        _ ≤ (rAcc : ℝ) / ((2 : ℝ) ^ L.wPrec * (2 : ℝ) ^ prec) := hacc.2
        _ = ((rAcc : ℝ) / (2 : ℝ) ^ L.wPrec) / (2 : ℝ) ^ prec := by rw [div_div]
        _ ≤ ((cdiv rAcc W : ℤ) : ℝ) / (2 : ℝ) ^ prec := div_le_div_of_nonneg_right hcd hSR.le
    have hterm2 : |(((b * S + cAcc : ℤ) : ℝ) / (2 : ℝ) ^ L.wPrec -
        ((fdiv (b * S + cAcc) W : ℤ) : ℝ)) / (2 : ℝ) ^ prec| ≤ 1 / (2 : ℝ) ^ prec := by
      rw [abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right hcerr hSR.le
    have htri := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)) hgerr)
    refine htri.trans ?_
    push_cast
    have hrhs : (((cdiv rAcc W : ℤ) : ℝ) + 1 + (n : ℝ)) / (2 : ℝ) ^ prec =
        ((cdiv rAcc W : ℤ) : ℝ) / (2 : ℝ) ^ prec + 1 / (2 : ℝ) ^ prec + (n : ℝ) / (2 : ℝ) ^ prec := by
      ring
    rw [hrhs]
  exact Act.evalAffine_mem L.act he (by simp [hgAcc_len]) hpre_mem

lemma evalNNCROWN_wf (n prec : ℕ) : ∀ (net : List NNLayer) (As : List AffineForm),
    (∀ A ∈ As, A.prec = prec ∧ A.gens.length = n) →
    ∀ B ∈ evalNNCROWN n prec net As, B.prec = prec ∧ B.gens.length = n
  | [], _, hwf => hwf
  | L :: Ls, As, hwf => evalNNCROWN_wf n prec Ls _ (evalLayerCROWN_wf n prec L As hwf)

theorem evalNNCROWN_sound (n prec : ℕ) :
    ∀ (net : List NNLayer) {e xs : List ℝ} {As : List AffineForm},
      UnitNoise n e →
      (∀ A ∈ As, A.prec = prec ∧ A.gens.length = n) →
      ListAffineMem e xs As →
      ListAffineMem e (evalNNList net xs) (evalNNCROWN n prec net As)
  | [], _, _, _, _, _, hmem => hmem
  | L :: Ls, _, _, _, he, hwf, hmem =>
    evalNNCROWN_sound n prec Ls he (evalLayerCROWN_wf n prec L _ hwf)
      (evalLayerCROWN_sound n prec L he hwf hmem)

/-- Construct the initial symbolic zonotope for `‖x - x0‖_∞ <= eps` with exact error symbols. -/
def initCROWNForms (prec : ℕ) (x0 : List ℤ) (eps : ℤ) : List AffineForm :=
  let n := x0.length
  (List.range n).map fun i =>
    let gens := (List.replicate n (0 : ℤ)).set i eps
    ⟨x0.getD i 0, gens, 0, prec⟩

/-- Pure-kernel Symbolic Forward-CROWN safety margin verifier:
propagates symbolic affine forms through all layers, subtracts `y_0 - y_1` symbolically
(preserving shared input cancellations!), and certifies `margin < (y_0 - y_1).toDInt.lo`. -/
def checkSafetyMargin (prec : ℕ) (net : List NNLayer) (x0 : List ℤ) (eps margin : ℤ) : Bool :=
  let init := initCROWNForms prec x0 eps
  match evalNNCROWN x0.length prec net init with
  | y0 :: y1 :: _ => decide (margin < (y0.sub y1).toDInt.lo)
  | _ => false

lemma evalGensReal_basis (prec : ℕ) (eps : ℤ) :
    ∀ (n i : ℕ) (e : List ℝ) (hi : i < n) (hlen : e.length = n),
      evalGensReal prec ((List.replicate n (0 : ℤ)).set i eps) e =
      ((eps : ℝ) / (2 : ℝ) ^ prec) * e[i]'(hlen ▸ hi)
  | 0, _, _, hi, _ => by omega
  | _ + 1, 0, [], _, hlen => by simp at hlen
  | _ + 1, _ + 1, [], _, hlen => by simp at hlen
  | n + 1, 0, e0 :: es, _, _ => by
    simp [List.replicate_succ, evalGensReal, evalGensReal_replicate_zero]
  | n + 1, i + 1, _ :: es, hi, hlen => by
    simp only [List.replicate_succ, List.set_cons_succ, evalGensReal, Int.cast_zero, zero_div,
      zero_mul, zero_add, List.getElem_cons_succ]
    exact evalGensReal_basis prec eps n i es (by omega) (by simpa using hlen)

/-- **Master Symbolic CROWN Neural-Network `L_inf` Safety Theorem (`crownVerify_sound`):**
If `checkSafetyMargin prec net x0 eps margin = true`, then for EVERY continuous input
`x : Fin n → ℝ` inside the `L_inf` perturbation ball `∀ i, |x i - x0_i / 2^prec| <= eps / 2^prec`,
the exact real neural network output satisfies `evalNN net x 0 - evalNN net x 1 > margin / 2^prec`! -/
theorem crownVerify_sound (prec : ℕ) (net : List NNLayer) {n m : ℕ} (hm : 2 ≤ m)
    (x0 : List ℤ) (eps margin : ℤ) (hx0 : x0.length = n) (heps : 0 ≤ eps)
    (hchk : checkSafetyMargin prec net x0 eps margin = true) :
    ∀ (x : Fin n → ℝ),
      (∀ i : Fin n,
        |x i - ((x0.getD i.1 0 : ℤ) : ℝ) / (2 : ℝ) ^ prec| ≤ (eps : ℝ) / (2 : ℝ) ^ prec) →
      (margin : ℝ) / (2 : ℝ) ^ prec <
        evalNN net (m := m) x ⟨0, by omega⟩ - evalNN net (m := m) x ⟨1, by omega⟩ := by
  intro x hx
  set S : ℝ := (2 : ℝ) ^ prec
  have hSR : 0 < S := pow2R_pos prec
  let eFn : Fin n → ℝ := fun i =>
    if eps = 0 then 0
    else (x i - ((x0.getD i.1 0 : ℤ) : ℝ) / S) / ((eps : ℝ) / S)
  let e : List ℝ := List.ofFn eFn
  have he : UnitNoise n e := by
    refine ⟨by simp [e], fun i hi => ?_⟩
    have hi_n : i < n := by simpa [e] using hi
    simp only [e, List.getElem_ofFn, eFn]
    split_ifs with hz
    · norm_num
    · have heps_pos : (0 : ℝ) < (eps : ℝ) / S :=
        div_pos (Int.cast_pos.mpr (by omega)) hSR
      rw [abs_div, abs_of_pos heps_pos, div_le_one heps_pos]
      exact hx ⟨i, hi_n⟩
  let init := initCROWNForms prec x0 eps
  have hinit_wf : ∀ A ∈ init, A.prec = prec ∧ A.gens.length = n := by
    intro A hA
    simp only [init, initCROWNForms, List.mem_map, List.mem_range] at hA
    obtain ⟨i, _, rfl⟩ := hA
    simp [hx0]
  have hinit_mem : ListAffineMem e (List.ofFn x) init := by
    refine ⟨by simp [init, initCROWNForms, hx0], fun i hi => ?_⟩
    have hi_n : i < n := by simpa using hi
    simp only [init, initCROWNForms, List.getElem_map, List.getElem_range, List.getElem_ofFn, hx0]
    unfold AffineForm.mem
    refine ⟨le_rfl, ?_⟩
    rw [evalGensReal_basis prec eps n i e hi_n he.1]
    simp only [e, List.getElem_ofFn, eFn, Int.cast_zero, zero_div]
    split_ifs with hz
    · have h0 := hx ⟨i, hi_n⟩
      rw [hz, Int.cast_zero, zero_div] at h0
      have hsub0 : x ⟨i, hi_n⟩ - ((x0.getD i 0 : ℤ) : ℝ) / (2 : ℝ) ^ prec = 0 :=
        abs_nonpos_iff.mp h0
      rw [hz, Int.cast_zero, zero_div, zero_mul, add_zero, hsub0, abs_zero]
    · have heps_ne : (eps : ℝ) / (2 : ℝ) ^ prec ≠ 0 :=
        (div_pos (Int.cast_pos.mpr (by omega)) hSR).ne'
      have hcancel : (eps : ℝ) / (2 : ℝ) ^ prec *
          ((x ⟨i, hi_n⟩ - ((x0.getD i 0 : ℤ) : ℝ) / S) / ((eps : ℝ) / S)) =
          x ⟨i, hi_n⟩ - ((x0.getD i 0 : ℤ) : ℝ) / (2 : ℝ) ^ prec := by
        dsimp only [S]; field_simp [heps_ne]
      rw [hcancel]
      have hzero : x ⟨i, hi_n⟩ - (((x0.getD i 0 : ℤ) : ℝ) / (2 : ℝ) ^ prec +
          (x ⟨i, hi_n⟩ - ((x0.getD i 0 : ℤ) : ℝ) / (2 : ℝ) ^ prec)) = 0 := by ring
      rw [hzero, abs_zero]
  have hout := evalNNCROWN_sound n prec net he hinit_wf hinit_mem
  have hout_wf := evalNNCROWN_wf n prec net init hinit_wf
  unfold checkSafetyMargin at hchk
  rw [hx0] at hchk
  change (match evalNNCROWN n prec net init with
    | y0 :: y1 :: _ => decide (margin < (y0.sub y1).toDInt.lo)
    | _ => false) = true at hchk
  cases hres : evalNNCROWN n prec net init with
  | nil => rw [hres] at hchk; simp at hchk
  | cons y0 rest =>
    cases rest with
    | nil => rw [hres] at hchk; simp at hchk
    | cons y1 tail =>
      rw [hres] at hchk hout hout_wf
      have hgt : margin < (y0.sub y1).toDInt.lo := of_decide_eq_true hchk
      have hlen2 : 2 ≤ (evalNNList net (List.ofFn x)).length := by rw [hout.1]; simp
      have hy0_wf := hout_wf y0 (by simp)
      have hy1_wf := hout_wf y1 (by simp)
      have hy0 := hout.2 0 (by omega)
      have hy1 := hout.2 1 (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hy0 hy1
      have hsub := AffineForm.sub_mem (hy1_wf.1.trans hy0_wf.1.symm)
        (hy0_wf.2.trans he.1.symm) (hy1_wf.2.trans he.1.symm) hy0 hy1
      have hdiff_mem := AffineForm.toDInt_mem he hsub
      unfold DInt.mem at hdiff_mem
      have hdiff_prec : (y0.sub y1).toDInt.prec = prec := hy0_wf.1
      rw [hdiff_prec] at hdiff_mem
      have hgtR : (margin : ℝ) / (2 : ℝ) ^ prec <
          ((y0.sub y1).toDInt.lo : ℝ) / (2 : ℝ) ^ prec :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr hgt) hSR
      unfold evalNN
      have h0 : (evalNNList net (List.ofFn x)).getD 0 0 = (evalNNList net (List.ofFn x))[0] := by
        simp [List.getD_eq_getElem?_getD, show 0 < (evalNNList net (List.ofFn x)).length by omega]
      have h1 : (evalNNList net (List.ofFn x)).getD 1 0 = (evalNNList net (List.ofFn x))[1] := by
        simp [List.getD_eq_getElem?_getD, show 1 < (evalNNList net (List.ofFn x)).length by omega]
      rw [h0, h1]
      exact lt_of_lt_of_le hgtR hdiff_mem.1

end DyadCert.NeuralSafety
