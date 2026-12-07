module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import DyadCert.Interval
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DyadCert.Transcendental: Unconditional Verified Transcendentals (`exp`, `sigmoid`, `tanh`, `sin`, `cos`)

Proves unconditional arbitrary-precision soundness against Mathlib's `Real.exp`, `realSigmoid`,
`Real.tanh`, `Real.sin`, and `Real.cos` via certified Taylor remainder bounds, automatic
range reduction, and centered quadratic Taylor interval forms.
-/

@[expose] public section

namespace DyadCert

open scoped BigOperators

/-! ### Part 4: Verified Arbitrary-Precision Exponential (`DInt.exp`) -/

/-- Recursive Taylor term & partial sum evaluator for `exp(r)` up to degree `N`. -/
def dExpPolyAux (r : DInt) : ℕ → DInt × DInt
  | 0 => (DInt.one r.prec, DInt.one r.prec)
  | m + 1 =>
    let (term, acc) := dExpPolyAux r m
    let nextTerm := (DInt.mul term r).divNat (m + 1)
    (nextTerm, DInt.add acc nextTerm)

lemma dExpPolyAux_prec (r : DInt) : ∀ m : ℕ,
    (dExpPolyAux r m).1.prec = r.prec ∧ (dExpPolyAux r m).2.prec = r.prec
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := dExpPolyAux_prec r m
    simp [dExpPolyAux, h1, h2]

lemma dExpPolyAux_mem {r : DInt} {t : ℝ} (hr : r.mem t) : ∀ m : ℕ,
    (dExpPolyAux r m).1.mem (t ^ m / (Nat.factorial m : ℝ)) ∧
    (dExpPolyAux r m).2.mem (∑ j ∈ Finset.range (m + 1), t ^ j / (Nat.factorial j : ℝ))
  | 0 => by
    have hsum : (∑ j ∈ Finset.range 1, t ^ j / (Nat.factorial j : ℝ)) = 1 := by simp
    rw [hsum]
    simpa [dExpPolyAux] using And.intro (DInt.one_mem r.prec) (DInt.one_mem r.prec)
  | m + 1 => by
    obtain ⟨hterm, hacc⟩ := dExpPolyAux_mem hr m
    have hnext_eq : (t ^ m / (Nat.factorial m : ℝ)) * t / ((m + 1 : ℕ) : ℝ) =
        t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]
      have h1 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [h1]
    have hnext : ((DInt.mul (dExpPolyAux r m).1 r).divNat (m + 1)).mem
        (t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
      rw [← hnext_eq]
      exact DInt.divNat_mem (DInt.mul_mem hterm hr) (Nat.succ_pos m)
    have hsum : (DInt.add (dExpPolyAux r m).2
        ((DInt.mul (dExpPolyAux r m).1 r).divNat (m + 1))).mem
        (∑ j ∈ Finset.range (m + 2), t ^ j / (Nat.factorial j : ℝ)) := by
      rw [Finset.sum_range_succ]
      exact DInt.add_mem hacc hnext
    exact ⟨hnext, hsum⟩

/-- Certified `exp(t)` for `|t| <= 1/4` at arbitrary degree `N` and precision `r.prec`. -/
def dExpSmall (N : ℕ) (r : DInt) : DInt :=
  let poly := (dExpPolyAux r N).2
  let denom : ℤ := Int.ofNat (4 ^ (N + 1) * Nat.factorial (N + 1))
  let u : ℤ := cdiv (2 * pow2Z r.prec) denom
  poly.widen u

@[simp] lemma dExpSmall_prec (N : ℕ) (r : DInt) : (dExpSmall N r).prec = r.prec := by
  unfold dExpSmall
  simp [(dExpPolyAux_prec r N).2]

lemma dExpSmall_mem (N : ℕ) {r : DInt} {t : ℝ} (hr : r.mem t) (ht : |t| ≤ 1 / 4) :
    (dExpSmall N r).mem (Real.exp t) := by
  have hpoly := (dExpPolyAux_mem hr N).2
  have hpoly_prec : (dExpPolyAux r N).2.prec = r.prec := (dExpPolyAux_prec r N).2
  have h1 : |t| ≤ 1 := by linarith
  have hbd := Real.exp_bound h1 (n := N + 1) (Nat.succ_pos N)
  have hpow : |t| ^ (N + 1) ≤ (1 / 4 : ℝ) ^ (N + 1) := pow_le_pow_left₀ (abs_nonneg t) ht (N + 1)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (N + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hcoeff_le : (((N + 1 : ℕ).succ : ℝ) / ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ))) ≤
      2 / (Nat.factorial (N + 1) : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hfac_pos hN1_pos) hfac_pos]
    have h2 : (((N + 1 : ℕ).succ : ℝ)) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    nlinarith [hfac_pos]
  have hdenZ_pos : (0 : ℤ) < Int.ofNat (4 ^ (N + 1) * Nat.factorial (N + 1)) :=
    Int.natCast_pos.mpr (Nat.mul_pos (by positivity) (Nat.factorial_pos _))
  have hcd := real_le_cdiv (a := 2 * pow2Z r.prec) hdenZ_pos
  have hrem : |Real.exp t - ∑ j ∈ Finset.range (N + 1), t ^ j / (Nat.factorial j : ℝ)| ≤
      ((cdiv (2 * pow2Z r.prec) (Int.ofNat (4 ^ (N + 1) * Nat.factorial (N + 1))) : ℤ) : ℝ) /
        (2 : ℝ) ^ (dExpPolyAux r N).2.prec := by
    rw [hpoly_prec]
    refine hbd.trans ?_
    have hcoeff_nn : (0 : ℝ) ≤ ((N + 1 : ℕ).succ : ℝ) /
        ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ)) := by positivity
    calc
      |t| ^ (N + 1) * (((N + 1 : ℕ).succ : ℝ) /
          ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ)))
          ≤ (1 / 4 : ℝ) ^ (N + 1) * (((N + 1 : ℕ).succ : ℝ) /
              ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow hcoeff_nn
      _ ≤ (1 / 4 : ℝ) ^ (N + 1) * (2 / (Nat.factorial (N + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoeff_le (by positivity)
      _ = (2 * (2 : ℝ) ^ r.prec / ((4 : ℝ) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ))) /
            (2 : ℝ) ^ r.prec := by
            rw [one_div_pow]
            field_simp [(pow2R_pos r.prec).ne', hfac_pos.ne']
      _ ≤ ((cdiv (2 * pow2Z r.prec) (Int.ofNat (4 ^ (N + 1) * Nat.factorial (N + 1))) : ℤ) : ℝ) /
            (2 : ℝ) ^ r.prec := by
            refine div_le_div_of_nonneg_right ?_ (pow2R_pos r.prec).le
            simpa [pow2Z_eq_pow] using hcd
  exact DInt.widen_mem hpoly hrem

/-- Repeated squaring `I -> I^(2^k)` via tight `DInt.sq`. -/
def dSquarePow : ℕ → DInt → DInt
  | 0, I => I
  | k + 1, I => dSquarePow k I.sq

@[simp] lemma dSquarePow_prec (k : ℕ) : ∀ I : DInt, (dSquarePow k I).prec = I.prec := by
  induction k with
  | zero => intro I; rfl
  | succ k ih =>
    intro I
    unfold dSquarePow
    rw [ih, DInt.sq_prec]

lemma dSquarePow_mem (k : ℕ) : ∀ {I : DInt} {x : ℝ}, I.mem x →
    (dSquarePow k I).mem (x ^ (2 ^ k)) := by
  induction k with
  | zero => intro I x hI; simpa [dSquarePow] using hI
  | succ k ih =>
    intro I x hI
    have hsq : I.sq.mem (x ^ 2) := DInt.sq_mem hI
    have hpow : (x ^ 2) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ']
    simpa [dSquarePow, hpow] using ih hsq

/-- Heuristic Taylor order for `exp` at precision `p` (sound for any order). -/
def expOrder (p : ℕ) : ℕ :=
  if p ≤ 24 then 9 else if p ≤ 44 then 13 else p / 4 + 8

/-- Automatic range-reduction halvings ensuring `|m / 2^p| / 2^halves <= 1/4`. -/
def expHalves (p : ℕ) (m : ℤ) : ℕ :=
  let a := 4 * m.natAbs
  if a ≤ 2 ^ p then 0 else Nat.log2 a + 1 - p

/-- Unconditional certified point evaluation of `exp(m / 2^p)` at precision `p`. -/
def dExpPt (p : ℕ) (m : ℤ) : DInt :=
  let h := expHalves p m
  let r := (DInt.ofDyad m p).divNat (2 ^ h)
  let e := dSquarePow h (dExpSmall (expOrder p) r)
  ⟨Max.max 0 e.lo, e.hi, e.prec⟩

@[simp] lemma dExpPt_prec (p : ℕ) (m : ℤ) : (dExpPt p m).prec = p := by
  unfold dExpPt
  simp

lemma dExpPt_lo_nonneg (p : ℕ) (m : ℤ) : 0 ≤ (dExpPt p m).lo := by
  unfold dExpPt
  exact le_max_left 0 _

lemma dExpPt_mem (p : ℕ) (m : ℤ) :
    (dExpPt p m).mem (Real.exp ((m : ℝ) / (2 : ℝ) ^ p)) := by
  set h := expHalves p m
  have hp2_pos : 0 < 2 ^ h := by positivity
  have hr : ((DInt.ofDyad m p).divNat (2 ^ h)).mem
      (((m : ℝ) / (2 : ℝ) ^ p) / ((2 ^ h : ℕ) : ℝ)) :=
    DInt.divNat_mem (DInt.ofDyad_mem m p) hp2_pos
  have h4_le : 4 * m.natAbs ≤ 2 ^ (h + p) := by
    dsimp only [h, expHalves]
    split_ifs with hle
    · simpa using hle
    · have hne : 4 * m.natAbs ≠ 0 := by
        intro hz
        have : 0 ≤ 2 ^ p := Nat.zero_le _
        omega
      have hlt : 4 * m.natAbs < 2 ^ (Nat.log2 (4 * m.natAbs) + 1) :=
        (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
      have hp_le : p ≤ Nat.log2 (4 * m.natAbs) + 1 := by
        by_contra hgt
        push Not at hgt
        have h1 : 2 ^ (Nat.log2 (4 * m.natAbs) + 1) ≤ 2 ^ p :=
          Nat.pow_le_pow_right (by norm_num) hgt.le
        omega
      rw [Nat.sub_add_cancel hp_le]
      exact hlt.le
  have hsmall : |((m : ℝ) / (2 : ℝ) ^ p) / ((2 ^ h : ℕ) : ℝ)| ≤ 1 / 4 := by
    have hp2R : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := Nat.cast_pos.mpr hp2_pos
    rw [abs_div, abs_div, abs_of_pos (pow2R_pos p), abs_of_pos hp2R, div_div,
      div_le_div_iff₀ (mul_pos (pow2R_pos p) hp2R) (by norm_num)]
    have h4R : (4 : ℝ) * (m.natAbs : ℝ) ≤ (2 : ℝ) ^ (h + p) := by exact_mod_cast h4_le
    have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← habs, pow_add] at h4R
    push_cast
    linarith
  have hstep := dSquarePow_mem h (dExpSmall_mem (expOrder p) hr hsmall)
  have hexp_eq : (Real.exp (((m : ℝ) / (2 : ℝ) ^ p) / ((2 ^ h : ℕ) : ℝ))) ^ (2 ^ h) =
      Real.exp ((m : ℝ) / (2 : ℝ) ^ p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hp2R : ((2 ^ h : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp2_pos.ne'
    field_simp [hp2R]
  rw [hexp_eq] at hstep
  unfold DInt.mem dExpPt at *
  constructor
  · rw [Int.cast_max, Int.cast_zero, max_div_of_pos (pow2R_pos _), zero_div]
    exact max_le (Real.exp_pos _).le hstep.1
  · exact hstep.2

/-- Unconditional certified `Real.exp` on any dyadic interval `I`. -/
def DInt.exp (I : DInt) : DInt :=
  ⟨(dExpPt I.prec I.lo).lo, (dExpPt I.prec I.hi).hi, I.prec⟩

@[simp] lemma DInt.exp_prec (I : DInt) : I.exp.prec = I.prec := rfl

theorem DInt.exp_mem {x : ℝ} {I : DInt} (hI : I.mem x) :
    I.exp.mem (Real.exp x) := by
  have h1 := dExpPt_mem I.prec I.lo
  have h2 := dExpPt_mem I.prec I.hi
  unfold DInt.mem at h1 h2 ⊢
  rw [dExpPt_prec] at h1 h2
  exact ⟨h1.1.trans (Real.exp_le_exp.mpr hI.1), (Real.exp_le_exp.mpr hI.2).trans h2.2⟩

/-! ### Part 5: Verified `sigmoid` and `Real.tanh` -/

/-- Logistic sigmoid function `sigma(x) = 1 / (1 + exp(-x))`. -/
noncomputable def realSigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

lemma realSigmoid_mono : Monotone realSigmoid := by
  intro x y hxy
  unfold realSigmoid
  have hpos : 0 < 1 + Real.exp (-y) := by positivity
  exact inv_anti₀ hpos (by linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)])

lemma realSigmoid_bounds (x : ℝ) : 0 ≤ realSigmoid x ∧ realSigmoid x ≤ 1 := by
  unfold realSigmoid
  have hexp : 0 < Real.exp (-x) := Real.exp_pos _
  constructor
  · positivity
  · exact inv_le_one_of_one_le₀ (by linarith)

lemma realSigmoid_neg_branch (x : ℝ) :
    realSigmoid x = 1 - (1 + Real.exp x)⁻¹ := by
  unfold realSigmoid
  have h1 : 1 + Real.exp x ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  field_simp [h1, h2]
  nlinarith

lemma real_tanh_eq_two_sigmoid_sub_one (x : ℝ) :
    Real.tanh x = 2 * realSigmoid (2 * x) - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, realSigmoid]
  have hpos1 : 0 < Real.exp x + Real.exp (-x) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-(2 * x)) := by positivity
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2' : Real.exp (-(x * 2)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  field_simp [hpos1.ne', hpos2.ne']
  rw [h2']
  nlinarith

/-- Overflow-free point evaluation of `realSigmoid (m / 2^p)` (only calls `exp` on `<= 0`). -/
def dSigmoidPt (p : ℕ) (m : ℤ) : DInt :=
  let raw :=
    if 0 ≤ m then
      (DInt.add (DInt.one p) (dExpPt p (-m))).inv
    else
      DInt.sub (DInt.one p) (DInt.add (DInt.one p) (dExpPt p m)).inv
  raw.clamp 0 (pow2Z p)

lemma dAdd_one_dExpPt_lo_pos (p : ℕ) (m : ℤ) :
    0 < (DInt.add (DInt.one p) (dExpPt p m)).lo := by
  unfold DInt.add DInt.one
  have hp : (dExpPt p m).prec = p := dExpPt_prec p m
  have hbeq : (p == (dExpPt p m).prec) = true := by rw [hp, beq_self_eq_true]
  simp only [hbeq, ↓reduceIte]
  have h1 : 0 < pow2Z p := pow2Z_pos p
  have h2 : 0 ≤ (dExpPt p m).lo := dExpPt_lo_nonneg p m
  omega

@[simp] lemma dSigmoidPt_prec (p : ℕ) (m : ℤ) : (dSigmoidPt p m).prec = p := by
  unfold dSigmoidPt
  split_ifs <;> simp

lemma dSigmoidPt_mem (p : ℕ) (m : ℤ) :
    (dSigmoidPt p m).mem (realSigmoid ((m : ℝ) / (2 : ℝ) ^ p)) := by
  set x : ℝ := (m : ℝ) / (2 : ℝ) ^ p
  have hbd := realSigmoid_bounds x
  have hlo0 : ((0 : ℤ) : ℝ) / (2 : ℝ) ^ p ≤ realSigmoid x := by simpa using hbd.1
  have hhi1 : realSigmoid x ≤ (pow2Z p : ℝ) / (2 : ℝ) ^ p := by
    rw [pow2Z_eq_pow, div_self (pow2R_pos p).ne']; exact hbd.2
  unfold dSigmoidPt
  split_ifs with hm
  · have hexp : (dExpPt p (-m)).mem (Real.exp (-x)) := by
      have hcast : ((-m : ℤ) : ℝ) / (2 : ℝ) ^ p = -x := by dsimp only [x]; push_cast; ring
      rw [← hcast]
      exact dExpPt_mem p (-m)
    have hden := DInt.add_mem (DInt.one_mem p) hexp
    have hinv := DInt.inv_mem hden (dAdd_one_dExpPt_lo_pos p (-m))
    refine DInt.clamp_mem hinv ?_ ?_
    · simpa using hlo0
    · simpa using hhi1
  · have hexp : (dExpPt p m).mem (Real.exp x) := dExpPt_mem p m
    have hden := DInt.add_mem (DInt.one_mem p) hexp
    have hinv := DInt.inv_mem hden (dAdd_one_dExpPt_lo_pos p m)
    have hsub : (DInt.sub (DInt.one p) (DInt.add (DInt.one p) (dExpPt p m)).inv).mem
        (realSigmoid x) := by
      rw [realSigmoid_neg_branch]
      exact DInt.sub_mem (DInt.one_mem p) hinv
    refine DInt.clamp_mem hsub ?_ ?_
    · simpa using hlo0
    · simpa using hhi1

/-- Unconditional certified `realSigmoid` on any dyadic interval `I`. -/
def DInt.sigmoid (I : DInt) : DInt :=
  ⟨(dSigmoidPt I.prec I.lo).lo, (dSigmoidPt I.prec I.hi).hi, I.prec⟩

@[simp] lemma DInt.sigmoid_prec (I : DInt) : I.sigmoid.prec = I.prec := rfl

theorem DInt.sigmoid_mem {x : ℝ} {I : DInt} (hI : I.mem x) :
    I.sigmoid.mem (realSigmoid x) := by
  have h1 := dSigmoidPt_mem I.prec I.lo
  have h2 := dSigmoidPt_mem I.prec I.hi
  unfold DInt.mem at h1 h2 ⊢
  rw [dSigmoidPt_prec] at h1 h2
  exact ⟨h1.1.trans (realSigmoid_mono hI.1), (realSigmoid_mono hI.2).trans h2.2⟩

/-- Unconditional certified `Real.tanh` on any dyadic interval `I`. -/
def DInt.tanh (I : DInt) : DInt :=
  let raw := DInt.sub (DInt.scaleInt 2 (DInt.sigmoid (DInt.scaleInt 2 I))) (DInt.one I.prec)
  raw.clamp (-pow2Z I.prec) (pow2Z I.prec)

@[simp] lemma DInt.tanh_prec (I : DInt) : I.tanh.prec = I.prec := by
  unfold DInt.tanh; simp

lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [real_tanh_eq_two_sigmoid_sub_one, abs_le]
  have h := realSigmoid_bounds (2 * x)
  constructor <;> linarith

theorem DInt.tanh_mem {x : ℝ} {I : DInt} (hI : I.mem x) :
    I.tanh.mem (Real.tanh x) := by
  have h2x : (I.scaleInt 2).mem ((2 : ℝ) * x) := by
    simpa using DInt.scaleInt_mem 2 hI
  have hsig : (I.scaleInt 2).sigmoid.mem (realSigmoid (2 * x)) := DInt.sigmoid_mem h2x
  have h2sig : ((I.scaleInt 2).sigmoid.scaleInt 2).mem (2 * realSigmoid (2 * x)) := by
    simpa using DInt.scaleInt_mem 2 hsig
  have hsub : (DInt.sub ((I.scaleInt 2).sigmoid.scaleInt 2) (DInt.one I.prec)).mem
      (Real.tanh x) := by
    rw [real_tanh_eq_two_sigmoid_sub_one]
    exact DInt.sub_mem h2sig (DInt.one_mem I.prec)
  have hbd := abs_le.mp (abs_tanh_le_one x)
  refine DInt.clamp_mem hsub ?_ ?_
  · simp only [DInt.sub_prec, DInt.scaleInt_prec, DInt.sigmoid_prec, DInt.one_prec, max_self]
    push_cast; rw [pow2Z_eq_pow, neg_div, div_self (pow2R_pos I.prec).ne']; exact hbd.1
  · simp only [DInt.sub_prec, DInt.scaleInt_prec, DInt.sigmoid_prec, DInt.one_prec, max_self]
    rw [pow2Z_eq_pow, div_self (pow2R_pos I.prec).ne']; exact hbd.2

/-! ### Part 6: Verified Arbitrary-Precision `Real.sin` and `Real.cos` -/

/-- Alternating cosine partial sum `C_m(x) = sum_{k=0}^m (-1)^k x^(2k) / (2k)!`. -/
noncomputable def cosPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

/-- Alternating sine partial sum `S_m(x) = sum_{k=0}^m (-1)^k x^(2k+1) / (2k+1)!`. -/
noncomputable def sinPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

lemma hasDerivAt_sinPoly (m : ℕ) (x : ℝ) :
    HasDerivAt (sinPoly m) (cosPoly m x) x := by
  unfold sinPoly cosPoly
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hpow := (hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k) |>.div_const
    (Nat.factorial (2 * k + 1) : ℝ)
  convert hpow using 1
  have hfac : (Nat.factorial (2 * k + 1) : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, Nat.add_sub_cancel]
  field_simp [hne1, hne2]

lemma hasDerivAt_cosPoly_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (cosPoly (m + 1)) (-sinPoly m x) x := by
  have hfun : cosPoly (m + 1) = fun t =>
      (∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ)) + 1 := by
    funext t
    unfold cosPoly
    rw [Finset.sum_range_succ']
    norm_num
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ))
      (-sinPoly m x) x := by
    unfold sinPoly
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hpow := (hasDerivAt_pow (2 * (k + 1)) x).const_mul ((-1 : ℝ) ^ (k + 1)) |>.div_const
      (Nat.factorial (2 * (k + 1)) : ℝ)
    convert hpow using 1
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hfac : (Nat.factorial (2 * (k + 1)) : ℝ) =
        ((2 * (k + 1) : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
      rw [h2, Nat.factorial_succ]; push_cast; ring
    have hne1 : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, pow_succ]
    have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hexp]
    field_simp [hne1, hne2]
    ring
  exact hsum.add_const (1 : ℝ)

lemma sinPoly_zero (m : ℕ) : sinPoly m 0 = 0 := by
  unfold sinPoly
  refine Finset.sum_eq_zero fun k _ => ?_
  simp

lemma cosPoly_zero (m : ℕ) : cosPoly m 0 = 1 := by
  unfold cosPoly
  rw [Finset.sum_range_succ']
  have h0 : ∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : 2 * (k + 1) ≠ 0 := by omega
    simp [zero_pow hne]
  rw [h0, zero_add]
  norm_num

lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t ≥ 0, 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hd t).deriv]
        exact hpos t ht.le)
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rwa [hf0] at hle

/-- Elementary alternating bounds for `cos` and `sin` on `[0, infinity)`. -/
theorem cos_sin_alternating_bounds (m : ℕ) :
    (∀ x ≥ 0, Real.cos x ≤ cosPoly (2 * m) x) ∧
    (∀ x ≥ 0, Real.sin x ≤ sinPoly (2 * m) x) ∧
    (∀ x ≥ 0, cosPoly (2 * m + 1) x ≤ Real.cos x) ∧
    (∀ x ≥ 0, sinPoly (2 * m + 1) x ≤ Real.sin x) := by
  induction m with
  | zero =>
    have h1 : ∀ x ≥ 0, Real.cos x ≤ cosPoly 0 x := fun x _ => by
      simpa [cosPoly] using Real.cos_le_one x
    have h2 : ∀ x ≥ 0, Real.sin x ≤ sinPoly 0 x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => sinPoly 0 t - Real.sin t)
        (by simp [sinPoly_zero])
        (fun t => (hasDerivAt_sinPoly 0 t).sub (Real.hasDerivAt_sin t))
        (fun t ht => sub_nonneg.mpr (h1 t ht)) hx
      linarith
    have h3 : ∀ x ≥ 0, cosPoly 1 x ≤ Real.cos x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => Real.cos t - cosPoly 1 t)
        (by simp [cosPoly_zero])
        (fun t => (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPoly_succ 0 t))
        (fun t ht => by linarith [h2 t ht]) hx
      linarith
    have h4 : ∀ x ≥ 0, sinPoly 1 x ≤ Real.sin x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => Real.sin t - sinPoly 1 t)
        (by simp [sinPoly_zero])
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly 1 t))
        (fun t ht => sub_nonneg.mpr (h3 t ht)) hx
      linarith
    exact ⟨h1, h2, h3, h4⟩
  | succ m ih =>
    obtain ⟨_, _, _, hS_lo⟩ := ih
    have h1 : ∀ x ≥ 0, Real.cos x ≤ cosPoly (2 * (m + 1)) x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => cosPoly (2 * m + 2) t - Real.cos t)
        (by simp [cosPoly_zero])
        (fun t => (hasDerivAt_cosPoly_succ (2 * m + 1) t).sub (Real.hasDerivAt_cos t))
        (fun t ht => by linarith [hS_lo t ht]) hx
      simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using sub_nonneg.mp this
    have h2 : ∀ x ≥ 0, Real.sin x ≤ sinPoly (2 * (m + 1)) x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => sinPoly (2 * (m + 1)) t - Real.sin t)
        (by simp [sinPoly_zero])
        (fun t => (hasDerivAt_sinPoly (2 * (m + 1)) t).sub (Real.hasDerivAt_sin t))
        (fun t ht => sub_nonneg.mpr (h1 t ht)) hx
      linarith
    have h3 : ∀ x ≥ 0, cosPoly (2 * (m + 1) + 1) x ≤ Real.cos x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => Real.cos t - cosPoly (2 * (m + 1) + 1) t)
        (by simp [cosPoly_zero])
        (fun t => (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPoly_succ (2 * (m + 1)) t))
        (fun t ht => by linarith [h2 t ht]) hx
      linarith
    have h4 : ∀ x ≥ 0, sinPoly (2 * (m + 1) + 1) x ≤ Real.sin x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => Real.sin t - sinPoly (2 * (m + 1) + 1) t)
        (by simp [sinPoly_zero])
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly (2 * (m + 1) + 1) t))
        (fun t ht => sub_nonneg.mpr (h3 t ht)) hx
      linarith
    exact ⟨h1, h2, h3, h4⟩

/-- Recursive evaluator for `cosPoly k` from `u2 = u^2`. -/
def dCosPolyAux (u2 : DInt) : ℕ → DInt × DInt
  | 0 => (DInt.one u2.prec, DInt.one u2.prec)
  | k + 1 =>
    let (term, acc) := dCosPolyAux u2 k
    let nextTerm := ((DInt.mul term u2).divNat ((2 * k + 1) * (2 * k + 2))).neg
    (nextTerm, DInt.add acc nextTerm)

/-- Recursive evaluator for `sinPoly k` from `u` and `u2 = u^2`. -/
def dSinPolyAux (u u2 : DInt) : ℕ → DInt × DInt
  | 0 => (u, u)
  | k + 1 =>
    let (term, acc) := dSinPolyAux u u2 k
    let nextTerm := ((DInt.mul term u2).divNat ((2 * k + 2) * (2 * k + 3))).neg
    (nextTerm, DInt.add acc nextTerm)

lemma dCosPolyAux_prec (u2 : DInt) : ∀ k : ℕ,
    (dCosPolyAux u2 k).1.prec = u2.prec ∧ (dCosPolyAux u2 k).2.prec = u2.prec
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := dCosPolyAux_prec u2 k
    simp [dCosPolyAux, h1, h2]

lemma dSinPolyAux_prec {u u2 : DInt} (hp : u2.prec = u.prec) : ∀ k : ℕ,
    (dSinPolyAux u u2 k).1.prec = u.prec ∧ (dSinPolyAux u u2 k).2.prec = u.prec
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := dSinPolyAux_prec hp k
    simp [dSinPolyAux, h1, h2, hp]

lemma dCosPolyAux_mem {u2 : DInt} {t : ℝ} (hu2 : u2.mem (t ^ 2)) : ∀ k : ℕ,
    (dCosPolyAux u2 k).1.mem ((-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) ∧
    (dCosPolyAux u2 k).2.mem (cosPoly k t)
  | 0 => by
    have hsum : cosPoly 0 t = 1 := by simp [cosPoly]
    rw [hsum]
    simpa [dCosPolyAux] using And.intro (DInt.one_mem u2.prec) (DInt.one_mem u2.prec)
  | k + 1 => by
    obtain ⟨hterm, hacc⟩ := dCosPolyAux_mem hu2 k
    have hden_pos : 0 < (2 * k + 1) * (2 * k + 2) := by positivity
    have hnext_eq :
        -((-1 : ℝ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) * t ^ 2 /
          (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ)) =
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) := by
      have hfac : (Nat.factorial (2 * (k + 1)) : ℝ) =
          (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
        have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac, pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      have hne1 : (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      have hne2 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne1, hne2]
      rw [← pow_add]
    have hnext : (((DInt.mul (dCosPolyAux u2 k).1 u2).divNat ((2 * k + 1) * (2 * k + 2))).neg).mem
        ((-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ)) := by
      rw [← hnext_eq]
      exact DInt.neg_mem (DInt.divNat_mem (DInt.mul_mem hterm hu2) hden_pos)
    have hsum : (DInt.add (dCosPolyAux u2 k).2
        (((DInt.mul (dCosPolyAux u2 k).1 u2).divNat ((2 * k + 1) * (2 * k + 2))).neg)).mem
        (cosPoly (k + 1) t) := by
      unfold cosPoly
      rw [Finset.sum_range_succ]
      exact DInt.add_mem hacc hnext
    exact ⟨hnext, hsum⟩

lemma dSinPolyAux_mem {u u2 : DInt} {t : ℝ} (hu : u.mem t) (hu2 : u2.mem (t ^ 2)) : ∀ k : ℕ,
    (dSinPolyAux u u2 k).1.mem
      ((-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) ∧
    (dSinPolyAux u u2 k).2.mem (sinPoly k t)
  | 0 => by
    have hsum : sinPoly 0 t = t := by simp [sinPoly]
    rw [hsum]
    simpa [dSinPolyAux] using And.intro hu hu
  | k + 1 => by
    obtain ⟨hterm, hacc⟩ := dSinPolyAux_mem hu hu2 k
    have hden_pos : 0 < (2 * k + 2) * (2 * k + 3) := by positivity
    have hnext_eq :
        -((-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) * t ^ 2 /
          (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ)) =
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1) + 1) / (Nat.factorial (2 * (k + 1) + 1) : ℝ) := by
      have hfac : (Nat.factorial (2 * (k + 1) + 1) : ℝ) =
          (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
        have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac, pow_succ, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      have hne1 : (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      have hne2 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne1, hne2]
      rw [← pow_add]
    have hnext : (((DInt.mul (dSinPolyAux u u2 k).1 u2).divNat ((2 * k + 2) * (2 * k + 3))).neg).mem
        ((-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1) + 1) / (Nat.factorial (2 * (k + 1) + 1) : ℝ)) := by
      rw [← hnext_eq]
      exact DInt.neg_mem (DInt.divNat_mem (DInt.mul_mem hterm hu2) hden_pos)
    have hsum : (DInt.add (dSinPolyAux u u2 k).2
        (((DInt.mul (dSinPolyAux u u2 k).1 u2).divNat ((2 * k + 2) * (2 * k + 3))).neg)).mem
        (sinPoly (k + 1) t) := by
      unfold sinPoly
      rw [Finset.sum_range_succ]
      exact DInt.add_mem hacc hnext
    exact ⟨hnext, hsum⟩

/-- Taylor order parameter `m` for `sin`/`cos` on `[0, 1]` at precision `p`. -/
def trigOrder (p : ℕ) : ℕ :=
  if p ≤ 20 then 2 else if p ≤ 36 then 3 else p / 8 + 2

/-- Certified `(sin(t), cos(t))` for `t ∈ [0, 1]` via alternating Taylor series. -/
def dSinCosSmall (m : ℕ) (u : DInt) : DInt × DInt :=
  let u2 := u.sq
  let S := pow2Z u.prec
  let uSin := cdiv S (Int.ofNat (Nat.factorial (4 * m + 3)))
  let uCos := cdiv S (Int.ofNat (Nat.factorial (4 * m + 2)))
  let s := ((dSinPolyAux u u2 (2 * m)).2.widen uSin).clamp (-S) S
  let c := ((dCosPolyAux u2 (2 * m)).2.widen uCos).clamp (-S) S
  (s, c)

lemma dSinCosSmall_prec (m : ℕ) (u : DInt) :
    (dSinCosSmall m u).1.prec = u.prec ∧ (dSinCosSmall m u).2.prec = u.prec := by
  unfold dSinCosSmall
  simp [(dSinPolyAux_prec (DInt.sq_prec u) (2 * m)).2, (dCosPolyAux_prec u.sq (2 * m)).2]

lemma dSinCosSmall_mem (m : ℕ) {u : DInt} {t : ℝ} (hu : u.mem t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (dSinCosSmall m u).1.mem (Real.sin t) ∧ (dSinCosSmall m u).2.mem (Real.cos t) := by
  have hu2 : u.sq.mem (t ^ 2) := DInt.sq_mem hu
  have hS_eq : (pow2Z u.prec : ℝ) / (2 : ℝ) ^ u.prec = 1 := by
    rw [pow2Z_eq_pow, div_self (pow2R_pos u.prec).ne']
  have hS_neg : ((-pow2Z u.prec : ℤ) : ℝ) / (2 : ℝ) ^ u.prec = -1 := by
    push_cast; rw [neg_div, pow2Z_eq_pow, div_self (pow2R_pos u.prec).ne']
  obtain ⟨hC_ub, hS_ub, hC_lb, hS_lb⟩ := cos_sin_alternating_bounds m
  constructor
  · have hpoly := (dSinPolyAux_mem hu hu2 (2 * m)).2
    have hprec : (dSinPolyAux u u.sq (2 * m)).2.prec = u.prec :=
      (dSinPolyAux_prec (DInt.sq_prec u) (2 * m)).2
    have hgap : sinPoly (2 * m) t - sinPoly (2 * m + 1) t =
        t ^ (4 * m + 3) / (Nat.factorial (4 * m + 3) : ℝ) := by
      unfold sinPoly
      conv_lhs => rhs; rw [Finset.sum_range_succ]
      have he : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
      have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [he, hsign]
      ring
    have hfac_posZ : (0 : ℤ) < Int.ofNat (Nat.factorial (4 * m + 3)) :=
      Int.natCast_pos.mpr (Nat.factorial_pos _)
    have hcd := real_le_cdiv (a := pow2Z u.prec) hfac_posZ
    have hpow : t ^ (4 * m + 3) ≤ 1 := by
      simpa using pow_le_pow_left₀ ht0 ht1 (4 * m + 3)
    have hdiff : |Real.sin t - sinPoly (2 * m) t| ≤
        ((cdiv (pow2Z u.prec) (Int.ofNat (Nat.factorial (4 * m + 3))) : ℤ) : ℝ) /
          (2 : ℝ) ^ (dSinPolyAux u u.sq (2 * m)).2.prec := by
      rw [hprec, abs_le]
      have hbound : t ^ (4 * m + 3) / (Nat.factorial (4 * m + 3) : ℝ) ≤
          ((cdiv (pow2Z u.prec) (Int.ofNat (Nat.factorial (4 * m + 3))) : ℤ) : ℝ) /
            (2 : ℝ) ^ u.prec := by
        calc
          t ^ (4 * m + 3) / (Nat.factorial (4 * m + 3) : ℝ)
              ≤ 1 / (Nat.factorial (4 * m + 3) : ℝ) :=
                div_le_div_of_nonneg_right hpow (by positivity)
          _ = ((2 : ℝ) ^ u.prec / (Nat.factorial (4 * m + 3) : ℝ)) / (2 : ℝ) ^ u.prec := by
                field_simp [(pow2R_pos u.prec).ne']
          _ ≤ ((cdiv (pow2Z u.prec) (Int.ofNat (Nat.factorial (4 * m + 3))) : ℤ) : ℝ) /
                (2 : ℝ) ^ u.prec := by
                refine div_le_div_of_nonneg_right ?_ (pow2R_pos u.prec).le
                simpa [pow2Z_eq_pow] using hcd
      constructor <;> linarith [hS_ub t ht0, hS_lb t ht0]
    have hw := DInt.widen_mem hpoly hdiff
    refine DInt.clamp_mem hw ?_ ?_
    · change ((-pow2Z u.prec : ℤ) : ℝ) / (2 : ℝ) ^ (dSinPolyAux u u.sq (2 * m)).2.prec ≤ Real.sin t
      rw [hprec, hS_neg]; exact Real.neg_one_le_sin t
    · change Real.sin t ≤ (pow2Z u.prec : ℝ) / (2 : ℝ) ^ (dSinPolyAux u u.sq (2 * m)).2.prec
      rw [hprec, hS_eq]; exact Real.sin_le_one t
  · have hpoly := (dCosPolyAux_mem hu2 (2 * m)).2
    have hprec : (dCosPolyAux u.sq (2 * m)).2.prec = u.prec := by
      rw [(dCosPolyAux_prec u.sq (2 * m)).2, DInt.sq_prec]
    have hgap : cosPoly (2 * m) t - cosPoly (2 * m + 1) t =
        t ^ (4 * m + 2) / (Nat.factorial (4 * m + 2) : ℝ) := by
      unfold cosPoly
      conv_lhs => rhs; rw [Finset.sum_range_succ]
      have he : 2 * (2 * m + 1) = 4 * m + 2 := by omega
      have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [he, hsign]
      ring
    have hfac_posZ : (0 : ℤ) < Int.ofNat (Nat.factorial (4 * m + 2)) :=
      Int.natCast_pos.mpr (Nat.factorial_pos _)
    have hcd := real_le_cdiv (a := pow2Z u.prec) hfac_posZ
    have hpow : t ^ (4 * m + 2) ≤ 1 := by
      simpa using pow_le_pow_left₀ ht0 ht1 (4 * m + 2)
    have hdiff : |Real.cos t - cosPoly (2 * m) t| ≤
        ((cdiv (pow2Z u.prec) (Int.ofNat (Nat.factorial (4 * m + 2))) : ℤ) : ℝ) /
          (2 : ℝ) ^ (dCosPolyAux u.sq (2 * m)).2.prec := by
      rw [hprec, abs_le]
      have hbound : t ^ (4 * m + 2) / (Nat.factorial (4 * m + 2) : ℝ) ≤
          ((cdiv (pow2Z u.prec) (Int.ofNat (Nat.factorial (4 * m + 2))) : ℤ) : ℝ) /
            (2 : ℝ) ^ u.prec := by
        calc
          t ^ (4 * m + 2) / (Nat.factorial (4 * m + 2) : ℝ)
              ≤ 1 / (Nat.factorial (4 * m + 2) : ℝ) :=
                div_le_div_of_nonneg_right hpow (by positivity)
          _ = ((2 : ℝ) ^ u.prec / (Nat.factorial (4 * m + 2) : ℝ)) / (2 : ℝ) ^ u.prec := by
                field_simp [(pow2R_pos u.prec).ne']
          _ ≤ ((cdiv (pow2Z u.prec) (Int.ofNat (Nat.factorial (4 * m + 2))) : ℤ) : ℝ) /
                (2 : ℝ) ^ u.prec := by
                refine div_le_div_of_nonneg_right ?_ (pow2R_pos u.prec).le
                simpa [pow2Z_eq_pow] using hcd
      constructor <;> linarith [hC_ub t ht0, hC_lb t ht0]
    have hw := DInt.widen_mem hpoly hdiff
    refine DInt.clamp_mem hw ?_ ?_
    · change ((-pow2Z u.prec : ℤ) : ℝ) / (2 : ℝ) ^ (dCosPolyAux u.sq (2 * m)).2.prec ≤ Real.cos t
      rw [hprec, hS_neg]; exact Real.neg_one_le_cos t
    · change Real.cos t ≤ (pow2Z u.prec : ℝ) / (2 : ℝ) ^ (dCosPolyAux u.sq (2 * m)).2.prec
      rw [hprec, hS_eq]; exact Real.cos_le_one t

/-- Double-angle iteration `(sin t, cos t) -> (sin (2^k t), cos (2^k t))`. -/
def dDoubleAngle (p : ℕ) : ℕ → DInt × DInt → DInt × DInt
  | 0, sc => sc
  | k + 1, (s, c) =>
    let S := pow2Z p
    let s2 := ((DInt.mul s c).scaleInt 2).clamp (-S) S
    let c2 := (DInt.sub (c.sq.scaleInt 2) (DInt.one p)).clamp (-S) S
    dDoubleAngle p k (s2, c2)

lemma dDoubleAngle_prec (p : ℕ) : ∀ (k : ℕ) (sc : DInt × DInt),
    sc.1.prec = p → sc.2.prec = p →
    (dDoubleAngle p k sc).1.prec = p ∧ (dDoubleAngle p k sc).2.prec = p := by
  intro k
  induction k with
  | zero => intro sc h1 h2; exact ⟨h1, h2⟩
  | succ k ih =>
    intro ⟨s, c⟩ h1 h2
    dsimp only at h1 h2
    refine ih _ ?_ ?_
    · simp [h1, h2]
    · simp [h2]

lemma dDoubleAngle_mem (p : ℕ) : ∀ (k : ℕ) {s c : DInt} {t : ℝ},
    s.prec = p → c.prec = p →
    s.mem (Real.sin t) → c.mem (Real.cos t) →
    (dDoubleAngle p k (s, c)).1.mem (Real.sin ((2 : ℝ) ^ k * t)) ∧
    (dDoubleAngle p k (s, c)).2.mem (Real.cos ((2 : ℝ) ^ k * t)) := by
  intro k
  induction k with
  | zero => intro s c t _ _ hs hc; simpa [dDoubleAngle] using And.intro hs hc
  | succ k ih =>
    intro s c t hsp hcp hs hc
    have hS_eq : (pow2Z p : ℝ) / (2 : ℝ) ^ p = 1 := by
      rw [pow2Z_eq_pow, div_self (pow2R_pos p).ne']
    have hS_neg : ((-pow2Z p : ℤ) : ℝ) / (2 : ℝ) ^ p = -1 := by
      push_cast; rw [neg_div, pow2Z_eq_pow, div_self (pow2R_pos p).ne']
    have hs2_prec : ((DInt.mul s c).scaleInt 2).prec = p := by simp [hsp, hcp]
    have hc2_prec : (DInt.sub (c.sq.scaleInt 2) (DInt.one p)).prec = p := by simp [hcp]
    have hs2_raw : ((DInt.mul s c).scaleInt 2).mem (Real.sin (2 * t)) := by
      rw [Real.sin_two_mul, mul_assoc]
      simpa using DInt.scaleInt_mem 2 (DInt.mul_mem hs hc)
    have hs2 : (((DInt.mul s c).scaleInt 2).clamp (-pow2Z p) (pow2Z p)).mem (Real.sin (2 * t)) := by
      refine DInt.clamp_mem hs2_raw ?_ ?_
      · rw [hs2_prec, hS_neg]; exact Real.neg_one_le_sin _
      · rw [hs2_prec, hS_eq]; exact Real.sin_le_one _
    have hc2_raw : (DInt.sub (c.sq.scaleInt 2) (DInt.one p)).mem (Real.cos (2 * t)) := by
      rw [Real.cos_two_mul]
      simpa using DInt.sub_mem (DInt.scaleInt_mem 2 (DInt.sq_mem hc)) (DInt.one_mem p)
    have hc2 : ((DInt.sub (c.sq.scaleInt 2) (DInt.one p)).clamp (-pow2Z p) (pow2Z p)).mem
        (Real.cos (2 * t)) := by
      refine DInt.clamp_mem hc2_raw ?_ ?_
      · rw [hc2_prec, hS_neg]; exact Real.neg_one_le_cos _
      · rw [hc2_prec, hS_eq]; exact Real.cos_le_one _
    have hstep := ih (by simpa using hs2_prec) (by simpa using hc2_prec) hs2 hc2
    have hpow : (2 : ℝ) ^ k * (2 * t) = (2 : ℝ) ^ (k + 1) * t := by rw [pow_succ]; ring
    rw [hpow] at hstep
    exact hstep

/-- Automatic halvings ensuring `|m / 2^p| / 2^k <= 1`. -/
def trigHalves (p : ℕ) (m : ℤ) : ℕ :=
  let a := m.natAbs
  if a ≤ 2 ^ p then 0 else Nat.log2 a + 1 - p

/-- Unconditional certified point evaluation of `(sin(m/2^p), cos(m/2^p))`. -/
def dSinCosPt (p : ℕ) (m : ℤ) : DInt × DInt :=
  let a : ℤ := (m.natAbs : ℤ)
  let k := trigHalves p m
  let u := (DInt.ofDyad a p).divNat (2 ^ k)
  let (s, c) := dDoubleAngle p k (dSinCosSmall (trigOrder p) u)
  if 0 ≤ m then (s, c) else (s.neg, c)

lemma dSinCosPt_prec (p : ℕ) (m : ℤ) :
    (dSinCosPt p m).1.prec = p ∧ (dSinCosPt p m).2.prec = p := by
  unfold dSinCosPt
  dsimp only
  have hsm := dSinCosSmall_prec (trigOrder p)
    ((DInt.ofDyad (m.natAbs : ℤ) p).divNat (2 ^ trigHalves p m))
  have hda := dDoubleAngle_prec p (trigHalves p m) _ hsm.1 hsm.2
  split_ifs
  · exact hda
  · exact ⟨hda.1, hda.2⟩

lemma dSinCosPt_mem (p : ℕ) (m : ℤ) :
    (dSinCosPt p m).1.mem (Real.sin ((m : ℝ) / (2 : ℝ) ^ p)) ∧
    (dSinCosPt p m).2.mem (Real.cos ((m : ℝ) / (2 : ℝ) ^ p)) := by
  set a : ℤ := (m.natAbs : ℤ)
  set k := trigHalves p m
  have hk_pos : 0 < 2 ^ k := by positivity
  set t : ℝ := ((a : ℝ) / (2 : ℝ) ^ p) / ((2 ^ k : ℕ) : ℝ)
  have hu : ((DInt.ofDyad a p).divNat (2 ^ k)).mem t :=
    DInt.divNat_mem (DInt.ofDyad_mem a p) hk_pos
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := by dsimp only [a]; positivity
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    positivity
  have ha_le : m.natAbs ≤ 2 ^ (k + p) := by
    dsimp only [k, trigHalves]
    split_ifs with hle
    · simpa using hle
    · have hne : m.natAbs ≠ 0 := by
        intro hz; have := Nat.zero_le (2 ^ p); omega
      have hlt : m.natAbs < 2 ^ (Nat.log2 m.natAbs + 1) :=
        (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
      have hp_le : p ≤ Nat.log2 m.natAbs + 1 := by
        by_contra hgt
        push Not at hgt
        have h1 : 2 ^ (Nat.log2 m.natAbs + 1) ≤ 2 ^ p :=
          Nat.pow_le_pow_right (by norm_num) hgt.le
        omega
      rw [Nat.sub_add_cancel hp_le]
      exact hlt.le
  have ht1 : t ≤ 1 := by
    dsimp only [t, a]
    have hp2R : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
    rw [div_div, div_le_one (mul_pos (pow2R_pos p) hp2R)]
    have haR : (m.natAbs : ℝ) ≤ (2 : ℝ) ^ (k + p) := by exact_mod_cast ha_le
    rw [pow_add] at haR
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hsm := dSinCosSmall_mem (trigOrder p) hu ht0 ht1
  have hsm_prec := dSinCosSmall_prec (trigOrder p) ((DInt.ofDyad a p).divNat (2 ^ k))
  have hda := dDoubleAngle_mem p k hsm_prec.1 hsm_prec.2 hsm.1 hsm.2
  have h2kt : (2 : ℝ) ^ k * t = (a : ℝ) / (2 : ℝ) ^ p := by
    dsimp only [t]
    push_cast
    field_simp [(pow2R_pos p).ne', (pow2R_pos k).ne']
  rw [h2kt] at hda
  unfold dSinCosPt
  dsimp only
  split_ifs with hm
  · have ha_eq : (a : ℝ) = (m : ℝ) := by
      have : a = m := by dsimp only [a]; omega
      exact_mod_cast this
    rw [ha_eq] at hda
    exact hda
  · have hm_lt : m ≤ 0 := le_of_not_ge hm
    have ha_eq : (a : ℝ) = -(m : ℝ) := by
      have : a = -m := by dsimp only [a]; omega
      exact_mod_cast this
    rw [ha_eq, neg_div, Real.sin_neg, Real.cos_neg] at hda
    have hneg := DInt.neg_mem hda.1
    rw [neg_neg] at hneg
    exact ⟨hneg, hda.2⟩

/-- Second-order Taylor remainder bound for `sin`:
`|sin x - (sin c + cos c * (x - c))| <= (x - c)^2 / 2`. -/
lemma sin_taylor1_bound (x c : ℝ) :
    |Real.sin x - (Real.sin c + Real.cos c * (x - c))| ≤ (x - c) ^ 2 / 2 := by
  have haux : ∀ d : ℝ, 0 ≤ d →
      ∀ y : ℝ, |Real.sin (y + d) - (Real.sin y + Real.cos y * d)| ≤ d ^ 2 / 2 := by
    intro d hd y
    have hpos_ub : 0 ≤ d ^ 2 / 2 - (Real.sin (y + d) - (Real.sin y + Real.cos y * d)) := by
      have h1 : ∀ t ≥ 0, 0 ≤ t - (Real.cos (y + t) - Real.cos y) := by
        intro t ht
        refine nonneg_of_deriv_nonneg
          (f := fun s => s - (Real.cos (y + s) - Real.cos y))
          (f' := fun s => 1 + Real.sin (y + s))
          (by simp) (fun s => ?_) (fun s _ => by linarith [Real.neg_one_le_sin (y + s)]) ht
        have hc : HasDerivAt (fun s => Real.cos (y + s)) (-Real.sin (y + s) * 1) s :=
          ((hasDerivAt_id' s).const_add y).cos
        have hcomp := (hasDerivAt_id' s).fun_sub (hc.fun_sub (hasDerivAt_const s (Real.cos y)))
        convert hcomp using 1; ring
      refine nonneg_of_deriv_nonneg
        (f := fun s => s ^ 2 / 2 - (Real.sin (y + s) - (Real.sin y + Real.cos y * s)))
        (f' := fun s => s - (Real.cos (y + s) - Real.cos y))
        (by simp) (fun s => ?_) h1 hd
      have hs : HasDerivAt (fun s => Real.sin (y + s)) (Real.cos (y + s) * 1) s :=
        ((hasDerivAt_id' s).const_add y).sin
      have hsq := (hasDerivAt_pow 2 s).div_const 2
      have hlin := (hasDerivAt_const s (Real.sin y)).fun_add ((hasDerivAt_id' s).const_mul (Real.cos y))
      convert hsq.fun_sub (hs.fun_sub hlin) using 1; ring
    have hpos_lb : 0 ≤ d ^ 2 / 2 + (Real.sin (y + d) - (Real.sin y + Real.cos y * d)) := by
      have h1 : ∀ t ≥ 0, 0 ≤ t + (Real.cos (y + t) - Real.cos y) := by
        intro t ht
        refine nonneg_of_deriv_nonneg
          (f := fun s => s + (Real.cos (y + s) - Real.cos y))
          (f' := fun s => 1 - Real.sin (y + s))
          (by simp) (fun s => ?_) (fun s _ => by linarith [Real.sin_le_one (y + s)]) ht
        have hc : HasDerivAt (fun s => Real.cos (y + s)) (-Real.sin (y + s) * 1) s :=
          ((hasDerivAt_id' s).const_add y).cos
        have hcomp := (hasDerivAt_id' s).fun_add (hc.fun_sub (hasDerivAt_const s (Real.cos y)))
        convert hcomp using 1; ring
      refine nonneg_of_deriv_nonneg
        (f := fun s => s ^ 2 / 2 + (Real.sin (y + s) - (Real.sin y + Real.cos y * s)))
        (f' := fun s => s + (Real.cos (y + s) - Real.cos y))
        (by simp) (fun s => ?_) h1 hd
      have hs : HasDerivAt (fun s => Real.sin (y + s)) (Real.cos (y + s) * 1) s :=
        ((hasDerivAt_id' s).const_add y).sin
      have hsq := (hasDerivAt_pow 2 s).div_const 2
      have hlin := (hasDerivAt_const s (Real.sin y)).fun_add ((hasDerivAt_id' s).const_mul (Real.cos y))
      convert hsq.fun_add (hs.fun_sub hlin) using 1; ring
    rw [abs_le]
    constructor <;> linarith
  by_cases hxc : c ≤ x
  · have := haux (x - c) (sub_nonneg.mpr hxc) c
    simpa [add_sub_cancel] using this
  · have hcx : 0 ≤ c - x := sub_nonneg.mpr (le_of_not_ge hxc)
    have := haux (c - x) hcx (-c)
    have h1 : -c + (c - x) = -x := by ring
    rw [h1, Real.sin_neg, Real.sin_neg, Real.cos_neg] at this
    have h2 : |-Real.sin x - (-Real.sin c + Real.cos c * (c - x))| =
        |Real.sin x - (Real.sin c + Real.cos c * (x - c))| := by
      rw [← abs_neg]; congr 1; ring
    rw [h2] at this
    have h3 : (c - x) ^ 2 / 2 = (x - c) ^ 2 / 2 := by ring
    rwa [h3] at this

/-- Second-order Taylor remainder bound for `cos`:
`|cos x - (cos c - sin c * (x - c))| <= (x - c)^2 / 2`. -/
lemma cos_taylor1_bound (x c : ℝ) :
    |Real.cos x - (Real.cos c - Real.sin c * (x - c))| ≤ (x - c) ^ 2 / 2 := by
  have h := sin_taylor1_bound (x + Real.pi / 2) (c + Real.pi / 2)
  rw [Real.sin_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two] at h
  convert h using 2 <;> ring

/-- Unconditional quadratically-tight certified `Real.sin` on any dyadic interval `I`. -/
def DInt.sin (I : DInt) : DInt :=
  let p := I.prec
  let S := pow2Z p
  if 4 * S ≤ I.hi - I.lo then
    ⟨-S, S, p⟩
  else
    let mid := fdiv (I.lo + I.hi) 2
    let dx : DInt := ⟨I.lo - mid, I.hi - mid, p⟩
    let rad : ℤ := Max.max (mid - I.lo) (I.hi - mid)
    let err : ℤ := cdiv (rad * rad) (2 * S)
    let (sc, cc) := dSinCosPt p mid
    ((DInt.add sc (DInt.mul cc dx)).widen err).clamp (-S) S

/-- Unconditional quadratically-tight certified `Real.cos` on any dyadic interval `I`. -/
def DInt.cos (I : DInt) : DInt :=
  let p := I.prec
  let S := pow2Z p
  if 4 * S ≤ I.hi - I.lo then
    ⟨-S, S, p⟩
  else
    let mid := fdiv (I.lo + I.hi) 2
    let dx : DInt := ⟨I.lo - mid, I.hi - mid, p⟩
    let rad : ℤ := Max.max (mid - I.lo) (I.hi - mid)
    let err : ℤ := cdiv (rad * rad) (2 * S)
    let (sc, cc) := dSinCosPt p mid
    ((DInt.sub cc (DInt.mul sc dx)).widen err).clamp (-S) S

theorem DInt.sin_mem {x : ℝ} {I : DInt} (hI : I.mem x) :
    I.sin.mem (Real.sin x) := by
  set p := I.prec
  set S := pow2Z p
  have hS_eq : (S : ℝ) / (2 : ℝ) ^ p = 1 := by
    dsimp only [S]; rw [pow2Z_eq_pow, div_self (pow2R_pos p).ne']
  have hS_neg : ((-S : ℤ) : ℝ) / (2 : ℝ) ^ p = -1 := by
    dsimp only [S]; push_cast; rw [neg_div, pow2Z_eq_pow, div_self (pow2R_pos p).ne']
  unfold DInt.sin
  dsimp only
  split_ifs with hwide
  · unfold DInt.mem
    rw [hS_neg, hS_eq]
    exact ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
  · set mid := fdiv (I.lo + I.hi) 2
    set c : ℝ := (mid : ℝ) / (2 : ℝ) ^ p
    set dx : DInt := ⟨I.lo - mid, I.hi - mid, p⟩
    set rad : ℤ := Max.max (mid - I.lo) (I.hi - mid)
    set err : ℤ := cdiv (rad * rad) (2 * S)
    have hdx : dx.mem (x - c) := by
      unfold DInt.mem dx at *
      push_cast
      rw [sub_div, sub_div]
      exact ⟨sub_le_sub_right hI.1 c, sub_le_sub_right hI.2 c⟩
    have hpt := dSinCosPt_mem p mid
    have hpt_prec := dSinCosPt_prec p mid
    have hlin : (DInt.add (dSinCosPt p mid).1 (DInt.mul (dSinCosPt p mid).2 dx)).mem
        (Real.sin c + Real.cos c * (x - c)) :=
      DInt.add_mem hpt.1 (DInt.mul_mem hpt.2 hdx)
    have hlin_prec : (DInt.add (dSinCosPt p mid).1 (DInt.mul (dSinCosPt p mid).2 dx)).prec = p := by
      simp [hpt_prec.1, hpt_prec.2, dx]
    have habs_dx : |x - c| ≤ (rad : ℝ) / (2 : ℝ) ^ p := by
      rw [abs_le]
      have h1 : (I.lo : ℝ) / (2 : ℝ) ^ p - c ≥ -((rad : ℝ) / (2 : ℝ) ^ p) := by
        dsimp only [c, rad]
        rw [← neg_div, ← sub_div]
        refine div_le_div_of_nonneg_right ?_ (pow2R_pos p).le
        have : (mid - I.lo : ℤ) ≤ Max.max (mid - I.lo) (I.hi - mid) := le_max_left _ _
        have hR : ((mid - I.lo : ℤ) : ℝ) ≤ ((Max.max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) :=
          Int.cast_le.mpr this
        push_cast at hR ⊢
        linarith
      have h2 : (I.hi : ℝ) / (2 : ℝ) ^ p - c ≤ (rad : ℝ) / (2 : ℝ) ^ p := by
        dsimp only [c, rad]
        rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ (pow2R_pos p).le
        have : (I.hi - mid : ℤ) ≤ Max.max (mid - I.lo) (I.hi - mid) := le_max_right _ _
        have hR : ((I.hi - mid : ℤ) : ℝ) ≤ ((Max.max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) :=
          Int.cast_le.mpr this
        push_cast at hR ⊢
        linarith
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
    have hrem : |Real.sin x - (Real.sin c + Real.cos c * (x - c))| ≤
        (err : ℝ) / (2 : ℝ) ^ (DInt.add (dSinCosPt p mid).1 (DInt.mul (dSinCosPt p mid).2 dx)).prec := by
      rw [hlin_prec]
      refine (sin_taylor1_bound x c).trans ?_
      have hsq : (x - c) ^ 2 ≤ ((rad : ℝ) / (2 : ℝ) ^ p) ^ 2 := by
        rw [← sq_abs (x - c)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_dx 2
      have h2S : (0 : ℤ) < 2 * S := by have := pow2Z_pos p; omega
      have hcd := real_le_cdiv (a := rad * rad) h2S
      push_cast at hcd
      rw [pow2Z_eq_pow] at hcd
      calc
        (x - c) ^ 2 / 2 ≤ ((rad : ℝ) / (2 : ℝ) ^ p) ^ 2 / 2 :=
          div_le_div_of_nonneg_right hsq (by norm_num)
        _ = ((rad : ℝ) * (rad : ℝ) / (2 * (2 : ℝ) ^ p)) / (2 : ℝ) ^ p := by
          field_simp [(pow2R_pos p).ne']
        _ ≤ (err : ℝ) / (2 : ℝ) ^ p :=
          div_le_div_of_nonneg_right hcd (pow2R_pos p).le
    have hw := DInt.widen_mem hlin hrem
    refine DInt.clamp_mem hw ?_ ?_
    · change ((-S : ℤ) : ℝ) / (2 : ℝ) ^ (DInt.add (dSinCosPt p mid).1
        (DInt.mul (dSinCosPt p mid).2 dx)).prec ≤ Real.sin x
      rw [hlin_prec, hS_neg]; exact Real.neg_one_le_sin x
    · change Real.sin x ≤ (S : ℝ) / (2 : ℝ) ^ (DInt.add (dSinCosPt p mid).1
        (DInt.mul (dSinCosPt p mid).2 dx)).prec
      rw [hlin_prec, hS_eq]; exact Real.sin_le_one x

theorem DInt.cos_mem {x : ℝ} {I : DInt} (hI : I.mem x) :
    I.cos.mem (Real.cos x) := by
  set p := I.prec
  set S := pow2Z p
  have hS_eq : (S : ℝ) / (2 : ℝ) ^ p = 1 := by
    dsimp only [S]; rw [pow2Z_eq_pow, div_self (pow2R_pos p).ne']
  have hS_neg : ((-S : ℤ) : ℝ) / (2 : ℝ) ^ p = -1 := by
    dsimp only [S]; push_cast; rw [neg_div, pow2Z_eq_pow, div_self (pow2R_pos p).ne']
  unfold DInt.cos
  dsimp only
  split_ifs with hwide
  · unfold DInt.mem
    rw [hS_neg, hS_eq]
    exact ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  · set mid := fdiv (I.lo + I.hi) 2
    set c : ℝ := (mid : ℝ) / (2 : ℝ) ^ p
    set dx : DInt := ⟨I.lo - mid, I.hi - mid, p⟩
    set rad : ℤ := Max.max (mid - I.lo) (I.hi - mid)
    set err : ℤ := cdiv (rad * rad) (2 * S)
    have hdx : dx.mem (x - c) := by
      unfold DInt.mem dx at *
      push_cast
      rw [sub_div, sub_div]
      exact ⟨sub_le_sub_right hI.1 c, sub_le_sub_right hI.2 c⟩
    have hpt := dSinCosPt_mem p mid
    have hpt_prec := dSinCosPt_prec p mid
    have hlin : (DInt.sub (dSinCosPt p mid).2 (DInt.mul (dSinCosPt p mid).1 dx)).mem
        (Real.cos c - Real.sin c * (x - c)) :=
      DInt.sub_mem hpt.2 (DInt.mul_mem hpt.1 hdx)
    have hlin_prec : (DInt.sub (dSinCosPt p mid).2 (DInt.mul (dSinCosPt p mid).1 dx)).prec = p := by
      simp [hpt_prec.1, hpt_prec.2, dx]
    have habs_dx : |x - c| ≤ (rad : ℝ) / (2 : ℝ) ^ p := by
      rw [abs_le]
      have h1 : (I.lo : ℝ) / (2 : ℝ) ^ p - c ≥ -((rad : ℝ) / (2 : ℝ) ^ p) := by
        dsimp only [c, rad]
        rw [← neg_div, ← sub_div]
        refine div_le_div_of_nonneg_right ?_ (pow2R_pos p).le
        have : (mid - I.lo : ℤ) ≤ Max.max (mid - I.lo) (I.hi - mid) := le_max_left _ _
        have hR : ((mid - I.lo : ℤ) : ℝ) ≤ ((Max.max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) :=
          Int.cast_le.mpr this
        push_cast at hR ⊢
        linarith
      have h2 : (I.hi : ℝ) / (2 : ℝ) ^ p - c ≤ (rad : ℝ) / (2 : ℝ) ^ p := by
        dsimp only [c, rad]
        rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ (pow2R_pos p).le
        have : (I.hi - mid : ℤ) ≤ Max.max (mid - I.lo) (I.hi - mid) := le_max_right _ _
        have hR : ((I.hi - mid : ℤ) : ℝ) ≤ ((Max.max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) :=
          Int.cast_le.mpr this
        push_cast at hR ⊢
        linarith
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
    have hrem : |Real.cos x - (Real.cos c - Real.sin c * (x - c))| ≤
        (err : ℝ) / (2 : ℝ) ^ (DInt.sub (dSinCosPt p mid).2 (DInt.mul (dSinCosPt p mid).1 dx)).prec := by
      rw [hlin_prec]
      refine (cos_taylor1_bound x c).trans ?_
      have hsq : (x - c) ^ 2 ≤ ((rad : ℝ) / (2 : ℝ) ^ p) ^ 2 := by
        rw [← sq_abs (x - c)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_dx 2
      have h2S : (0 : ℤ) < 2 * S := by have := pow2Z_pos p; omega
      have hcd := real_le_cdiv (a := rad * rad) h2S
      push_cast at hcd
      rw [pow2Z_eq_pow] at hcd
      calc
        (x - c) ^ 2 / 2 ≤ ((rad : ℝ) / (2 : ℝ) ^ p) ^ 2 / 2 :=
          div_le_div_of_nonneg_right hsq (by norm_num)
        _ = ((rad : ℝ) * (rad : ℝ) / (2 * (2 : ℝ) ^ p)) / (2 : ℝ) ^ p := by
          field_simp [(pow2R_pos p).ne']
        _ ≤ (err : ℝ) / (2 : ℝ) ^ p :=
          div_le_div_of_nonneg_right hcd (pow2R_pos p).le
    have hw := DInt.widen_mem hlin hrem
    refine DInt.clamp_mem hw ?_ ?_
    · change ((-S : ℤ) : ℝ) / (2 : ℝ) ^ (DInt.sub (dSinCosPt p mid).2
        (DInt.mul (dSinCosPt p mid).1 dx)).prec ≤ Real.cos x
      rw [hlin_prec, hS_neg]; exact Real.neg_one_le_cos x
    · change Real.cos x ≤ (S : ℝ) / (2 : ℝ) ^ (DInt.sub (dSinCosPt p mid).2
        (DInt.mul (dSinCosPt p mid).1 dx)).prec
      rw [hlin_prec, hS_eq]; exact Real.cos_le_one x

end DyadCert
