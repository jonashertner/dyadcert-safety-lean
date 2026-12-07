module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

import Mathlib.Tactic.Linarith

/-!
# DyadCert.MIPCertCore: Zero-Trust Exact 0-1 MIP Branch-and-Bound + LP-Dual / Farkas Verifier

Formalizes exact integer global optimality certificates for 0-1 Integer Linear Programs:
`max c^T x  subject to  A x <= b,  x ∈ {0, 1}^n`.

Every leaf of the Branch-and-Bound tree `MIPTree` is pruned by EITHER:
1. **Exact Farkas Infeasibility Certificate (`infeasible y`):**
   `y >= 0` such that `y^T b < min_{x ∈ [lb, ub]} (y^T A) x`.
2. **Exact Integer-Scaled LP-Dual Optimality Bound (`dualBound D y`):**
   `D > 0, y >= 0` such that `y^T b + max_{x ∈ [lb, ub]} (D * c - y^T A) x < D * (zStar + 1)`.

Since `c^T x` and `zStar` are exact integers, `D * (c^T x) < D * (zStar + 1)` implies
`c^T x <= zStar` with ZERO floating-point trust!

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace DyadCert.MIPCert

/-! ### Part 1: Exact Integer Linear Algebra Primitives -/

/-- Exact integer inner product `sum_j u_j * v_j`. -/
def dotInt : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

/-- Binary 0-1 vector predicate of dimension `n`. -/
def IsBinary (n : ℕ) (x : List ℤ) : Prop :=
  x.length = n ∧ ∀ v ∈ x, v = 0 ∨ v = 1

/-- Concrete non-degenerate witness for `IsBinary`. -/
theorem isBinary_witness : IsBinary 3 [1, 0, 1] := by
  refine ⟨rfl, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> omega

/-- Linear inequality feasibility `A x <= b`. -/
def IsFeasible (A : List (List ℤ)) (b x : List ℤ) : Prop :=
  ∀ (i : ℕ) (h1 : i < A.length) (h2 : i < b.length), dotInt (A[i]'h1) x ≤ b[i]'h2

/-- Concrete non-degenerate witness for `IsFeasible`. -/
theorem isFeasible_witness : IsFeasible [[2, 3], [1, 1]] [4, 2] [1, 0] := by
  intro i h1 h2
  match i with
  | 0 => simp [dotInt]
  | 1 => simp [dotInt]
  | i + 2 => simp at h1

/-- Box membership predicate `lb_j <= x_j <= ub_j` for all `j < n`. -/
structure InBox (n : ℕ) (lb ub x : List ℤ) : Prop where
  len_lb : lb.length = n
  len_ub : ub.length = n
  len_x : x.length = n
  bounds : ∀ (j : ℕ) (hj : j < n),
    lb[j]'(len_lb ▸ hj) ≤ x[j]'(len_x ▸ hj) ∧ x[j]'(len_x ▸ hj) ≤ ub[j]'(len_ub ▸ hj)

/-- Concrete non-degenerate witness for `InBox`. -/
theorem inBox_witness : InBox 2 [0, 0] [1, 1] [1, 0] := by
  refine ⟨rfl, rfl, rfl, fun j hj => ?_⟩
  match j with
  | 0 => simp
  | 1 => simp
  | j + 2 => omega

/-- Transpose matrix-vector product `a = y^T A` (list of length `n`). -/
def matVecMulT (n : ℕ) : List (List ℤ) → List ℤ → List ℤ
  | [], _ => List.replicate n 0
  | _, [] => List.replicate n 0
  | row :: rows, yi :: ys =>
    let rest := matVecMulT n rows ys
    if yi == 0 then rest
    else List.zipWith (fun aij acc => yi * aij + acc) row rest

/-- Exact minimum of `a^T x` over box `[lb, ub]`. -/
def boxMinDot : List ℤ → List ℤ → List ℤ → ℤ
  | a :: as, l :: ls, u :: us =>
    (if 0 ≤ a then a * l else a * u) + boxMinDot as ls us
  | _, _, _ => 0

/-- Exact maximum of `r^T x` over box `[lb, ub]`. -/
def boxMaxDot : List ℤ → List ℤ → List ℤ → ℤ
  | r :: rs, l :: ls, u :: us =>
    (if 0 ≤ r then r * u else r * l) + boxMaxDot rs ls us
  | _, _, _ => 0

/-! ### Part 2: Exact Integer Duality Lemmas -/

lemma dotInt_replicate_zero : ∀ (n : ℕ) (x : List ℤ), dotInt (List.replicate n 0) x = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by
    simp [List.replicate_succ, dotInt, dotInt_replicate_zero n xs]

lemma matVecMulT_length (n : ℕ) : ∀ (A : List (List ℤ)) (y : List ℤ),
    (∀ row ∈ A, row.length = n) → (matVecMulT n A y).length = n
  | [], _, _ => by simp [matVecMulT]
  | _ :: _, [], _ => by simp [matVecMulT]
  | row :: rows, yi :: ys, hlen => by
    have hrow : row.length = n := hlen row (List.mem_cons_self ..)
    have hrest : (matVecMulT n rows ys).length = n :=
      matVecMulT_length n rows ys (fun r hr => hlen r (List.mem_cons_of_mem row hr))
    unfold matVecMulT
    dsimp only
    split_ifs
    · exact hrest
    · simp [hrow, hrest]

lemma dotInt_lincomb (yi : ℤ) : ∀ (row rest x : List ℤ),
    row.length = x.length → rest.length = x.length →
    dotInt (List.zipWith (fun aij acc => yi * aij + acc) row rest) x =
    yi * dotInt row x + dotInt rest x
  | [], [], [], _, _ => by simp [dotInt]
  | a :: as, r :: rs, x0 :: xs, h1, h2 => by
    simp only [List.zipWith_cons_cons, dotInt]
    rw [dotInt_lincomb yi as rs xs (by simpa using h1) (by simpa using h2)]
    linarith
  | [], _, _ :: _, h1, _ => by simp at h1
  | _ :: _, [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _, [], h1, _ => by simp at h1
  | [], _ :: _, [], _, h2 => by simp at h2

lemma dotInt_matVecMulT_le (n : ℕ) :
    ∀ (A : List (List ℤ)) (b y x : List ℤ),
      A.length = b.length →
      y.length = b.length →
      x.length = n →
      (∀ row ∈ A, row.length = n) →
      (∀ yi ∈ y, 0 ≤ yi) →
      IsFeasible A b x →
      dotInt (matVecMulT n A y) x ≤ dotInt y b
  | [], [], [], _, _, _, _, _, _, _ => by simp [matVecMulT, dotInt, dotInt_replicate_zero]
  | row :: rows, b0 :: bs, yi :: ys, x, hAb, hyb, hxn, hrow_len, hynn, hfeas => by
    have hrow : row.length = n := hrow_len row (List.mem_cons_self ..)
    have hrows_len : ∀ r ∈ rows, r.length = n :=
      fun r hr => hrow_len r (List.mem_cons_of_mem row hr)
    have hyi : 0 ≤ yi := hynn yi (List.mem_cons_self ..)
    have hys_nn : ∀ v ∈ ys, 0 ≤ v := fun v hv => hynn v (List.mem_cons_of_mem yi hv)
    have hfeas0 : dotInt row x ≤ b0 := hfeas 0 (by simp) (by simp)
    have hfeas_rest : IsFeasible rows bs x := fun i h1 h2 =>
      hfeas (i + 1) (by simpa using h1) (by simpa using h2)
    have ih := dotInt_matVecMulT_le n rows bs ys x
      (by simpa using hAb) (by simpa using hyb) hxn hrows_len hys_nn hfeas_rest
    have hrest_len : (matVecMulT n rows ys).length = n := matVecMulT_length n rows ys hrows_len
    simp only [matVecMulT, dotInt]
    split_ifs with hz
    · have hy0 : yi = 0 := beq_iff_eq.mp hz
      subst hy0
      linarith
    · rw [dotInt_lincomb yi row (matVecMulT n rows ys) x (hrow.trans hxn.symm)
        (hrest_len.trans hxn.symm)]
      have hmul : yi * dotInt row x ≤ yi * b0 := mul_le_mul_of_nonneg_left hfeas0 hyi
      linarith
  | [], _ :: _, _, _, hAb, _, _, _, _, _ => by simp at hAb
  | _ :: _, [], _, _, hAb, _, _, _, _, _ => by simp at hAb
  | _ :: _, _ :: _, [], _, _, hyb, _, _, _, _ => by simp at hyb
  | [], [], _ :: _, _, _, hyb, _, _, _, _ => by simp at hyb

lemma dotInt_reduced_cost (D : ℤ) : ∀ (c a x : List ℤ),
    c.length = x.length → a.length = x.length →
    dotInt (List.zipWith (fun cj aj => D * cj - aj) c a) x =
    D * dotInt c x - dotInt a x
  | [], [], [], _, _ => by simp [dotInt]
  | c0 :: cs, a0 :: as, x0 :: xs, h1, h2 => by
    simp only [List.zipWith_cons_cons, dotInt]
    rw [dotInt_reduced_cost D cs as xs (by simpa using h1) (by simpa using h2)]
    linarith
  | [], _, _ :: _, h1, _ => by simp at h1
  | _ :: _, [], _ :: _, _, h2 => by simp at h2
  | _ :: _, _, [], h1, _ => by simp at h1
  | [], _ :: _, [], _, h2 => by simp at h2

lemma boxMinDot_le : ∀ (a lb ub x : List ℤ),
    a.length = x.length → InBox x.length lb ub x →
    boxMinDot a lb ub ≤ dotInt a x
  | [], [], [], [], _, _ => by simp [boxMinDot, dotInt]
  | a0 :: as, l0 :: ls, u0 :: us, x0 :: xs, ha, hbox => by
    have hx0 : l0 ≤ x0 ∧ x0 ≤ u0 := hbox.bounds 0 (by simp)
    have hbox_tail : InBox xs.length ls us xs :=
      ⟨by simpa using hbox.len_lb, by simpa using hbox.len_ub, rfl,
       fun j hj => hbox.bounds (j + 1) (by simpa using hj)⟩
    have ih := boxMinDot_le as ls us xs (by simpa using ha) hbox_tail
    simp only [boxMinDot, dotInt]
    split_ifs with hpos
    · have : a0 * l0 ≤ a0 * x0 := mul_le_mul_of_nonneg_left hx0.1 hpos
      linarith
    · have hneg : a0 ≤ 0 := by omega
      have : a0 * u0 ≤ a0 * x0 := mul_le_mul_of_nonpos_left hx0.2 hneg
      linarith
  | [], _ :: _, _, _, ha, hbox => by have h1 := hbox.len_lb; simp at ha h1; omega
  | [], _, _ :: _, _, ha, hbox => by have h1 := hbox.len_ub; simp at ha h1; omega
  | [], _, _, _ :: _, ha, _ => by simp at ha
  | _ :: _, [], _, _, ha, hbox => by have h1 := hbox.len_lb; simp at ha h1; omega
  | _ :: _, _, [], _, ha, hbox => by have h1 := hbox.len_ub; simp at ha h1; omega
  | _ :: _, _, _, [], ha, _ => by simp at ha

lemma le_boxMaxDot : ∀ (r lb ub x : List ℤ),
    r.length = x.length → InBox x.length lb ub x →
    dotInt r x ≤ boxMaxDot r lb ub
  | [], [], [], [], _, _ => by simp [boxMaxDot, dotInt]
  | r0 :: rs, l0 :: ls, u0 :: us, x0 :: xs, hr, hbox => by
    have hx0 : l0 ≤ x0 ∧ x0 ≤ u0 := hbox.bounds 0 (by simp)
    have hbox_tail : InBox xs.length ls us xs :=
      ⟨by simpa using hbox.len_lb, by simpa using hbox.len_ub, rfl,
       fun j hj => hbox.bounds (j + 1) (by simpa using hj)⟩
    have ih := le_boxMaxDot rs ls us xs (by simpa using hr) hbox_tail
    simp only [boxMaxDot, dotInt]
    split_ifs with hpos
    · have : r0 * x0 ≤ r0 * u0 := mul_le_mul_of_nonneg_left hx0.2 hpos
      linarith
    · have hneg : r0 ≤ 0 := by omega
      have : r0 * x0 ≤ r0 * l0 := mul_le_mul_of_nonpos_left hx0.1 hneg
      linarith
  | [], _ :: _, _, _, hr, hbox => by have h1 := hbox.len_lb; simp at hr h1; omega
  | [], _, _ :: _, _, hr, hbox => by have h1 := hbox.len_ub; simp at hr h1; omega
  | [], _, _, _ :: _, hr, _ => by simp at hr
  | _ :: _, [], _, _, hr, hbox => by have h1 := hbox.len_lb; simp at hr h1; omega
  | _ :: _, _, [], _, hr, hbox => by have h1 := hbox.len_ub; simp at hr h1; omega
  | _ :: _, _, _, [], hr, _ => by simp at hr

/-! ### Part 3: Branch-and-Bound Certificate Tree & Verifier -/

/-- Exact Branch-and-Bound + LP-Dual / Farkas optimality certificate tree. -/
inductive MIPTree where
  | infeasible (y : List ℤ)
  | dualBound (D : ℤ) (y : List ℤ)
  | branch (var : ℕ) (left right : MIPTree)
  deriving Repr

/-- Check non-negativity of every multiplier in `y`. -/
def allNonneg (y : List ℤ) : Bool :=
  y.all (fun yi => decide (0 ≤ yi))

lemma allNonneg_sound {y : List ℤ} (h : allNonneg y = true) : ∀ yi ∈ y, 0 ≤ yi := by
  intro yi hyi
  unfold allNonneg at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h yi hyi)

/-- Recursive pure-kernel checker for a `MIPTree` node over box `[lb, ub]`. -/
def checkMIPTree (A : List (List ℤ)) (b c : List ℤ) (zStar : ℤ) :
    MIPTree → List ℤ → List ℤ → Bool
  | .infeasible y, lb, ub =>
    (y.length == b.length) && allNonneg y &&
    let a := matVecMulT c.length A y
    decide (dotInt y b < boxMinDot a lb ub)
  | .dualBound D y, lb, ub =>
    decide (0 < D) && (y.length == b.length) && allNonneg y &&
    let a := matVecMulT c.length A y
    let r := List.zipWith (fun cj aj => D * cj - aj) c a
    decide (dotInt y b + boxMaxDot r lb ub < D * (zStar + 1))
  | .branch var left right, lb, ub =>
    decide (var < c.length) &&
    checkMIPTree A b c zStar left lb (ub.set var 0) &&
    checkMIPTree A b c zStar right (lb.set var 1) ub

/-- Pure-kernel primal feasibility check for `xStar`. -/
def checkFeasible (A : List (List ℤ)) (b x : List ℤ) : Bool :=
  (A.length == b.length) &&
  (List.zipWith (fun row bi => decide (dotInt row x ≤ bi)) A b).all id

/-- Pure-kernel binary vector check for `xStar`. -/
def checkBinary (n : ℕ) (x : List ℤ) : Bool :=
  (x.length == n) && x.all (fun v => decide (v = 0 ∨ v = 1))

/-- Top-level exact MIP global optimality certificate verifier `checkMIPCert`. -/
def checkMIPCert (A : List (List ℤ)) (b c xStar : List ℤ) (tree : MIPTree) : Bool :=
  let n := c.length
  (A.length == b.length) &&
  A.all (fun row => row.length == n) &&
  checkBinary n xStar &&
  checkFeasible A b xStar &&
  checkMIPTree A b c (dotInt c xStar) tree (List.replicate n 0) (List.replicate n 1)

lemma checkBinary_sound {n : ℕ} {x : List ℤ} (h : checkBinary n x = true) : IsBinary n x := by
  unfold checkBinary at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun v hv => of_decide_eq_true (h.2 v hv)⟩

lemma checkFeasible_sound {A : List (List ℤ)} {b x : List ℤ} (h : checkFeasible A b x = true) :
    IsFeasible A b x := by
  unfold checkFeasible at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, id_eq] at h
  intro i h1 h2
  have hmem : decide (dotInt (A[i]'h1) x ≤ b[i]'h2) ∈
      List.zipWith (fun row bi => decide (dotInt row x ≤ bi)) A b := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [h1, h2], by simp⟩
  exact of_decide_eq_true (h.2 _ hmem)

lemma checkMIPTree_sound (A : List (List ℤ)) (b c : List ℤ) (zStar : ℤ)
    (hAb : A.length = b.length)
    (hrows : ∀ row ∈ A, row.length = c.length) :
    ∀ (tree : MIPTree) (lb ub : List ℤ),
      checkMIPTree A b c zStar tree lb ub = true →
      ∀ x : List ℤ, IsBinary c.length x → IsFeasible A b x → InBox c.length lb ub x →
      dotInt c x ≤ zStar := by
  intro tree
  induction tree with
  | infeasible y =>
    intro lb ub hchk x hbin hfeas hbox
    unfold checkMIPTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨hylen, hynn⟩, hlt⟩ := hchk
    have hlt' : dotInt y b < boxMinDot (matVecMulT c.length A y) lb ub := of_decide_eq_true hlt
    have hle1 := dotInt_matVecMulT_le c.length A b y x hAb hylen hbin.1 hrows
      (allNonneg_sound hynn) hfeas
    have ha_len : (matVecMulT c.length A y).length = x.length :=
      (matVecMulT_length c.length A y hrows).trans hbin.1.symm
    have hle2 := boxMinDot_le (matVecMulT c.length A y) lb ub x ha_len
      (by rwa [hbin.1])
    omega
  | dualBound D y =>
    intro lb ub hchk x hbin hfeas hbox
    unfold checkMIPTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨hD, hylen⟩, hynn⟩, hlt⟩ := hchk
    have hD_pos : 0 < D := of_decide_eq_true hD
    have hlt' : dotInt y b +
        boxMaxDot (List.zipWith (fun cj aj => D * cj - aj) c (matVecMulT c.length A y)) lb ub <
        D * (zStar + 1) := of_decide_eq_true hlt
    have hle_dual := dotInt_matVecMulT_le c.length A b y x hAb hylen hbin.1 hrows
      (allNonneg_sound hynn) hfeas
    have ha_len : (matVecMulT c.length A y).length = x.length :=
      (matVecMulT_length c.length A y hrows).trans hbin.1.symm
    have hr_len : (List.zipWith (fun cj aj => D * cj - aj) c (matVecMulT c.length A y)).length =
        x.length := by
      simp [ha_len, hbin.1]
    have hle_max := le_boxMaxDot
      (List.zipWith (fun cj aj => D * cj - aj) c (matVecMulT c.length A y))
      lb ub x hr_len (by rwa [hbin.1])
    rw [dotInt_reduced_cost D c (matVecMulT c.length A y) x hbin.1.symm ha_len] at hle_max
    have hDcx : D * dotInt c x < D * (zStar + 1) := by linarith
    nlinarith
  | branch var left right ihL ihR =>
    intro lb ub hchk x hbin hfeas hbox
    unfold checkMIPTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hvar, hL⟩, hR⟩ := hchk
    have hvar' : var < c.length := of_decide_eq_true hvar
    have hx_mem : x[var]'(hbin.1.symm ▸ hvar') ∈ x := List.getElem_mem _
    rcases hbin.2 _ hx_mem with h0 | h1
    · refine ihL lb (ub.set var 0) hL x hbin hfeas ?_
      refine ⟨hbox.len_lb, by simp [hbox.len_ub], hbox.len_x, fun j hj => ?_⟩
      by_cases heq : j = var
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨(hbox.bounds j hj).1, by omega⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hbox.bounds j hj
    · refine ihR (lb.set var 1) ub hR x hbin hfeas ?_
      refine ⟨by simp [hbox.len_lb], hbox.len_ub, hbox.len_x, fun j hj => ?_⟩
      by_cases heq : j = var
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨by omega, (hbox.bounds j hj).2⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hbox.bounds j hj

/-- **Master Zero-Trust 0-1 MIP Global Optimality Soundness Theorem (`checkMIPCert_sound`):**
If `checkMIPCert A b c xStar tree = true`, then:
1. `xStar` is a valid binary feasible solution (`IsBinary c.length xStar ∧ IsFeasible A b xStar`), and
2. For EVERY binary feasible solution `x ∈ {0, 1}^n` satisfying `A x <= b`,
   `c^T x <= c^T xStar`! -/
theorem checkMIPCert_sound (A : List (List ℤ)) (b c xStar : List ℤ) (tree : MIPTree)
    (hchk : checkMIPCert A b c xStar tree = true) :
    IsBinary c.length xStar ∧ IsFeasible A b xStar ∧
    ∀ x : List ℤ, IsBinary c.length x → IsFeasible A b x → dotInt c x ≤ dotInt c xStar := by
  unfold checkMIPCert at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨hAb, hrows⟩, hbinStar⟩, hfeasStar⟩, htree⟩ := hchk
  refine ⟨checkBinary_sound hbinStar, checkFeasible_sound hfeasStar, fun x hbin hfeas => ?_⟩
  have hbox0 : InBox c.length (List.replicate c.length 0) (List.replicate c.length 1) x := by
    refine ⟨by simp, by simp, hbin.1, fun j hj => ?_⟩
    simp only [List.getElem_replicate]
    have hx_mem : x[j]'(hbin.1.symm ▸ hj) ∈ x := List.getElem_mem _
    rcases hbin.2 _ hx_mem with h0 | h1 <;> omega
  exact checkMIPTree_sound A b c (dotInt c xStar) hAb hrows tree
    (List.replicate c.length 0) (List.replicate c.length 1) htree x hbin hfeas hbox0

/-- Helper converting a canonical `Fin n → Bool` binary vector to `List ℤ`. -/
def boolVecToList {n : ℕ} (x : Fin n → Bool) : List ℤ :=
  List.ofFn (fun i => if x i then (1 : ℤ) else 0)

lemma boolVecToList_isBinary {n : ℕ} (x : Fin n → Bool) : IsBinary n (boolVecToList x) := by
  refine ⟨by simp [boolVecToList], fun v hv => ?_⟩
  simp only [boolVecToList, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  cases x i <;> simp

end DyadCert.MIPCert
