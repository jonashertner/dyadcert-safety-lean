module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DyadCert.Interval: Arbitrary-Precision Outward-Rounded Dyadic Interval Arithmetic (`DInt`)

Implements `DInt` representing `[lo * 2^(-prec), hi * 2^(-prec)]` with verified soundness
against `ℝ` for `add`, `sub`, `mul`, `neg`, `sq`, `pow`, `max`, `min`, `relu`, `abs`,
`inv`, `div`, `divNat`, `scaleInt`, `rescale`, `widen`, and `clamp`.
-/

@[expose] public section

namespace DyadCert

/-! ### Part 1: Outward-Rounded Euclidean Division & Powers of Two -/

/-- Exact floor division `floor(a / b)` for `b > 0`. -/
def fdiv (a b : ℤ) : ℤ := a / b

/-- Exact ceiling division `ceil(a / b)` for `b > 0`. -/
def cdiv (a b : ℤ) : ℤ := -((-a) / b)

/-- GMP-accelerated integer power of two `2^p` via `Nat.pow`. -/
def pow2Z (p : ℕ) : ℤ := Int.ofNat (2 ^ p)

lemma pow2Z_eq_pow (p : ℕ) : (pow2Z p : ℝ) = (2 : ℝ) ^ p := by
  unfold pow2Z
  norm_cast

lemma pow2Z_pos (p : ℕ) : (0 : ℤ) < pow2Z p := by
  unfold pow2Z
  exact Int.natCast_pos.mpr (by positivity)

lemma pow2R_pos (p : ℕ) : (0 : ℝ) < (2 : ℝ) ^ p := by positivity

lemma max_div_of_pos {a b c : ℝ} (hc : 0 < c) :
    Max.max a b / c = Max.max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc.le)]

lemma min_div_of_pos {a b c : ℝ} (hc : 0 < c) :
    Min.min a b / c = Min.min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

lemma fdiv_le_real {a b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have hmul : (a / b) * b ≤ a := by
    have hrem := Int.emod_nonneg a hb.ne'
    have hdiv := Int.mul_ediv_add_emod a b
    linarith
  have hR : (((a / b) * b : ℤ) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr hmul
  push_cast at hR
  simpa [fdiv] using hR

lemma real_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have h := fdiv_le_real (a := -a) hb
  unfold cdiv
  unfold fdiv at h
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-! ### Part 2: Arbitrary-Precision Dyadic Intervals (`DInt`) -/

/-- Arbitrary-precision outward-rounded dyadic interval `[lo * 2^(-prec), hi * 2^(-prec)]`. -/
structure DInt where
  /-- Scaled lower endpoint `lo` representing `lo * 2^(-prec)`. -/
  lo : ℤ
  /-- Scaled upper endpoint `hi` representing `hi * 2^(-prec)`. -/
  hi : ℤ
  /-- Binary precision exponent `prec` (scale is `2^prec`). -/
  prec : ℕ
  deriving DecidableEq, Repr

/-- Validity invariant (`lo <= hi`). -/
def DInt.valid (I : DInt) : Prop := I.lo ≤ I.hi

/-- Real membership predicate: `x ∈ [I.lo * 2^(-I.prec), I.hi * 2^(-I.prec)]`. -/
def DInt.mem (x : ℝ) (I : DInt) : Prop :=
  (I.lo : ℝ) / (2 : ℝ) ^ I.prec ≤ x ∧ x ≤ (I.hi : ℝ) / (2 : ℝ) ^ I.prec

/-- Concrete non-degenerate witness for `DInt.valid`. -/
theorem dInt_valid_witness : DInt.valid ⟨-3, 5, 4⟩ := by
  unfold DInt.valid
  decide

/-- Concrete non-degenerate witness for `DInt.mem`. -/
theorem dInt_mem_witness : DInt.mem (3 / 8 : ℝ) ⟨5, 7, 4⟩ := by
  unfold DInt.mem
  norm_num

lemma DInt.valid_of_mem {x : ℝ} {I : DInt} (h : I.mem x) : I.valid := by
  have h1 : (I.lo : ℝ) / (2 : ℝ) ^ I.prec ≤ (I.hi : ℝ) / (2 : ℝ) ^ I.prec := h.1.trans h.2
  have h2 : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right (pow2R_pos I.prec)).mp h1
  exact Int.cast_le.mp h2

/-- Outward-rounded rescaling of `I` to target precision `p`. -/
def DInt.rescale (p : ℕ) (I : DInt) : DInt :=
  if I.prec == p then I
  else if I.prec < p then
    let s := pow2Z (p - I.prec)
    ⟨I.lo * s, I.hi * s, p⟩
  else
    let s := pow2Z (I.prec - p)
    ⟨fdiv I.lo s, cdiv I.hi s, p⟩

@[simp] lemma DInt.rescale_prec (p : ℕ) (I : DInt) : (I.rescale p).prec = p := by
  unfold DInt.rescale
  by_cases heq : (I.prec == p) = true
  · simp only [heq, ↓reduceIte]
    exact beq_iff_eq.mp heq
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

lemma DInt.rescale_mem (p : ℕ) {x : ℝ} {I : DInt} (hI : I.mem x) :
    (I.rescale p).mem x := by
  unfold DInt.rescale
  by_cases heq : (I.prec == p) = true
  · simp only [heq, ↓reduceIte]
    exact hI
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hlt
    · have hadd : I.prec + (p - I.prec) = p := Nat.add_sub_of_le hlt.le
      have hpow : (2 : ℝ) ^ I.prec * (2 : ℝ) ^ (p - I.prec) = (2 : ℝ) ^ p := by
        rw [← pow_add, hadd]
      have hs : (pow2Z (p - I.prec) : ℝ) = (2 : ℝ) ^ (p - I.prec) := pow2Z_eq_pow _
      have hne : (2 : ℝ) ^ (p - I.prec) ≠ 0 := (pow2R_pos _).ne'
      unfold DInt.mem at hI ⊢
      push_cast
      rw [hs]
      have hl : (I.lo : ℝ) * (2 : ℝ) ^ (p - I.prec) / (2 : ℝ) ^ p =
          (I.lo : ℝ) / (2 : ℝ) ^ I.prec := by
        rw [← hpow, mul_div_mul_right _ _ hne]
      have hr : (I.hi : ℝ) * (2 : ℝ) ^ (p - I.prec) / (2 : ℝ) ^ p =
          (I.hi : ℝ) / (2 : ℝ) ^ I.prec := by
        rw [← hpow, mul_div_mul_right _ _ hne]
      rw [hl, hr]
      exact hI
    · have hle : p ≤ I.prec := Nat.le_of_not_lt hlt
      have hadd : p + (I.prec - p) = I.prec := Nat.add_sub_of_le hle
      have hpow : (2 : ℝ) ^ p * (2 : ℝ) ^ (I.prec - p) = (2 : ℝ) ^ I.prec := by
        rw [← pow_add, hadd]
      have hs_pos : (0 : ℤ) < pow2Z (I.prec - p) := pow2Z_pos _
      have hsR : (pow2Z (I.prec - p) : ℝ) = (2 : ℝ) ^ (I.prec - p) := pow2Z_eq_pow _
      have hf := fdiv_le_real (a := I.lo) hs_pos
      have hc := real_le_cdiv (a := I.hi) hs_pos
      rw [hsR] at hf hc
      unfold DInt.mem at hI ⊢
      constructor
      · calc
          ((fdiv I.lo (pow2Z (I.prec - p)) : ℤ) : ℝ) / (2 : ℝ) ^ p
              ≤ ((I.lo : ℝ) / (2 : ℝ) ^ (I.prec - p)) / (2 : ℝ) ^ p :=
                div_le_div_of_nonneg_right hf (pow2R_pos p).le
          _ = (I.lo : ℝ) / (2 : ℝ) ^ I.prec := by rw [div_div, mul_comm, hpow]
          _ ≤ x := hI.1
      · calc
          x ≤ (I.hi : ℝ) / (2 : ℝ) ^ I.prec := hI.2
          _ = ((I.hi : ℝ) / (2 : ℝ) ^ (I.prec - p)) / (2 : ℝ) ^ p := by
                rw [div_div, mul_comm, hpow]
          _ ≤ ((cdiv I.hi (pow2Z (I.prec - p)) : ℤ) : ℝ) / (2 : ℝ) ^ p :=
                div_le_div_of_nonneg_right hc (pow2R_pos p).le

/-- Exact zero interval `[0, 0]` at precision `p`. -/
def DInt.zero (p : ℕ) : DInt := ⟨0, 0, p⟩

/-- Exact unit interval `[1, 1]` at precision `p`. -/
def DInt.one (p : ℕ) : DInt := ⟨pow2Z p, pow2Z p, p⟩

/-- Exact integer interval `[k, k]` at precision `p`. -/
def DInt.ofInt (k : ℤ) (p : ℕ) : DInt := ⟨k * pow2Z p, k * pow2Z p, p⟩

/-- Exact dyadic point `[m * 2^(-p), m * 2^(-p)]`. -/
def DInt.ofDyad (m : ℤ) (p : ℕ) : DInt := ⟨m, m, p⟩

/-- Outward-rounded dyadic enclosure of rational `num / den` at precision `p`. -/
def DInt.ofRat (num : ℤ) (den : ℕ) (p : ℕ) : DInt :=
  ⟨fdiv (num * pow2Z p) (den : ℤ), cdiv (num * pow2Z p) (den : ℤ), p⟩

/-- Symmetric outward widening by `u` ulps at precision `I.prec`. -/
def DInt.widen (I : DInt) (u : ℤ) : DInt := ⟨I.lo - u, I.hi + u, I.prec⟩

/-- Intersect `I` with `[loB * 2^(-I.prec), hiB * 2^(-I.prec)]`. -/
def DInt.clamp (I : DInt) (loB hiB : ℤ) : DInt :=
  ⟨Max.max I.lo loB, Min.min I.hi hiB, I.prec⟩

@[simp] lemma DInt.zero_prec (p : ℕ) : (DInt.zero p).prec = p := rfl
@[simp] lemma DInt.one_prec (p : ℕ) : (DInt.one p).prec = p := rfl
@[simp] lemma DInt.ofInt_prec (k : ℤ) (p : ℕ) : (DInt.ofInt k p).prec = p := rfl
@[simp] lemma DInt.ofDyad_prec (m : ℤ) (p : ℕ) : (DInt.ofDyad m p).prec = p := rfl
@[simp] lemma DInt.ofRat_prec (num : ℤ) (den p : ℕ) : (DInt.ofRat num den p).prec = p := rfl
@[simp] lemma DInt.widen_prec (I : DInt) (u : ℤ) : (I.widen u).prec = I.prec := rfl
@[simp] lemma DInt.clamp_prec (I : DInt) (loB hiB : ℤ) : (I.clamp loB hiB).prec = I.prec := rfl

/-- Boolean check `0 < I.lo` (certifying strict positivity). -/
def DInt.isPos (I : DInt) : Bool := decide (0 < I.lo)

/-- Boolean check `I.hi < 0` (certifying strict negativity). -/
def DInt.isNeg (I : DInt) : Bool := decide (I.hi < 0)

/-- Boolean check `0 <= I.lo` (certifying non-negativity). -/
def DInt.isNonneg (I : DInt) : Bool := decide (0 ≤ I.lo)

/-- Boolean check `I.hi <= 0` (certifying non-positivity). -/
def DInt.isNonpos (I : DInt) : Bool := decide (I.hi ≤ 0)

lemma DInt.pos_of_isPos {x : ℝ} {I : DInt} (hI : I.mem x) (h : I.isPos = true) : 0 < x := by
  have hlo : (0 : ℤ) < I.lo := of_decide_eq_true h
  have hR : (0 : ℝ) < (I.lo : ℝ) / (2 : ℝ) ^ I.prec :=
    div_pos (Int.cast_pos.mpr hlo) (pow2R_pos I.prec)
  exact lt_of_lt_of_le hR hI.1

lemma DInt.neg_of_isNeg {x : ℝ} {I : DInt} (hI : I.mem x) (h : I.isNeg = true) : x < 0 := by
  have hhi : I.hi < (0 : ℤ) := of_decide_eq_true h
  have hR : (I.hi : ℝ) / (2 : ℝ) ^ I.prec < (0 : ℝ) :=
    div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hhi) (pow2R_pos I.prec)
  exact lt_of_le_of_lt hI.2 hR

lemma DInt.nonneg_of_isNonneg {x : ℝ} {I : DInt} (hI : I.mem x) (h : I.isNonneg = true) :
    0 ≤ x := by
  have hlo : (0 : ℤ) ≤ I.lo := of_decide_eq_true h
  have hloR : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
  have hR : (0 : ℝ) ≤ (I.lo : ℝ) / (2 : ℝ) ^ I.prec :=
    div_nonneg hloR (pow2R_pos I.prec).le
  exact hR.trans hI.1

lemma DInt.nonpos_of_isNonpos {x : ℝ} {I : DInt} (hI : I.mem x) (h : I.isNonpos = true) :
    x ≤ 0 := by
  have hhi : I.hi ≤ (0 : ℤ) := of_decide_eq_true h
  have hhiR : (I.hi : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hhi
  have hR : (I.hi : ℝ) / (2 : ℝ) ^ I.prec ≤ (0 : ℝ) :=
    div_nonpos_of_nonpos_of_nonneg hhiR (pow2R_pos I.prec).le
  exact hI.2.trans hR

lemma DInt.zero_mem (p : ℕ) : (DInt.zero p).mem 0 := by
  simp [DInt.mem, DInt.zero]

lemma DInt.one_mem (p : ℕ) : (DInt.one p).mem 1 := by
  unfold DInt.mem DInt.one
  rw [pow2Z_eq_pow, div_self (pow2R_pos p).ne']
  exact ⟨le_rfl, le_rfl⟩

lemma DInt.ofInt_mem (k : ℤ) (p : ℕ) : (DInt.ofInt k p).mem (k : ℝ) := by
  unfold DInt.mem DInt.ofInt
  push_cast
  rw [pow2Z_eq_pow, mul_div_cancel_right₀ _ (pow2R_pos p).ne']
  exact ⟨le_rfl, le_rfl⟩

lemma DInt.ofDyad_mem (m : ℤ) (p : ℕ) : (DInt.ofDyad m p).mem ((m : ℝ) / (2 : ℝ) ^ p) :=
  ⟨le_rfl, le_rfl⟩

lemma DInt.ofRat_mem (num : ℤ) {den : ℕ} (hden : 0 < den) (p : ℕ) :
    (DInt.ofRat num den p).mem ((num : ℝ) / (den : ℝ)) := by
  have hdZ : (0 : ℤ) < (den : ℤ) := Int.natCast_pos.mpr hden
  have h1 := fdiv_le_real (a := num * pow2Z p) hdZ
  have h2 := real_le_cdiv (a := num * pow2Z p) hdZ
  unfold DInt.mem DInt.ofRat
  push_cast at h1 h2 ⊢
  rw [pow2Z_eq_pow] at h1 h2
  constructor
  · rw [div_le_iff₀ (pow2R_pos p)]
    calc
      ((fdiv (num * pow2Z p) (den : ℤ) : ℤ) : ℝ)
          ≤ (num : ℝ) * (2 : ℝ) ^ p / (den : ℝ) := h1
      _ = (num : ℝ) / (den : ℝ) * (2 : ℝ) ^ p := by ring
  · rw [le_div_iff₀ (pow2R_pos p)]
    calc
      (num : ℝ) / (den : ℝ) * (2 : ℝ) ^ p
          = (num : ℝ) * (2 : ℝ) ^ p / (den : ℝ) := by ring
      _ ≤ ((cdiv (num * pow2Z p) (den : ℤ) : ℤ) : ℝ) := h2

lemma DInt.widen_mem {I : DInt} {x y : ℝ} {u : ℤ} (hI : I.mem x)
    (hdiff : |y - x| ≤ (u : ℝ) / (2 : ℝ) ^ I.prec) :
    (I.widen u).mem y := by
  have habs := abs_le.mp hdiff
  unfold DInt.mem DInt.widen at *
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [hI.1, hI.2, habs.1, habs.2]

lemma DInt.clamp_mem {I : DInt} {x : ℝ} {loB hiB : ℤ} (hI : I.mem x)
    (hlo : (loB : ℝ) / (2 : ℝ) ^ I.prec ≤ x)
    (hhi : x ≤ (hiB : ℝ) / (2 : ℝ) ^ I.prec) :
    (I.clamp loB hiB).mem x := by
  unfold DInt.mem DInt.clamp at *
  constructor
  · rw [Int.cast_max, max_div_of_pos (pow2R_pos I.prec)]
    exact max_le hI.1 hlo
  · rw [Int.cast_min, min_div_of_pos (pow2R_pos I.prec)]
    exact le_min hI.2 hhi

/-! ### Part 3: Ring, Lattice, Activation, and Division Operations -/

/-- Outward-rounded interval negation `-I`. -/
def DInt.neg (I : DInt) : DInt := ⟨-I.hi, -I.lo, I.prec⟩

/-- Exact integer scaling `k * I`. -/
def DInt.scaleInt (k : ℤ) (I : DInt) : DInt :=
  if 0 ≤ k then ⟨k * I.lo, k * I.hi, I.prec⟩ else ⟨k * I.hi, k * I.lo, I.prec⟩

/-- Outward-rounded division of `I` by positive natural `n`. -/
def DInt.divNat (I : DInt) (n : ℕ) : DInt :=
  ⟨fdiv I.lo (n : ℤ), cdiv I.hi (n : ℤ), I.prec⟩

/-- Exact aligned interval addition `I + J`. -/
def DInt.add (I J : DInt) : DInt :=
  if I.prec == J.prec then ⟨I.lo + J.lo, I.hi + J.hi, I.prec⟩
  else
    let p := Max.max I.prec J.prec
    let I' := I.rescale p
    let J' := J.rescale p
    ⟨I'.lo + J'.lo, I'.hi + J'.hi, p⟩

/-- Exact aligned interval subtraction `I - J`. -/
def DInt.sub (I J : DInt) : DInt :=
  if I.prec == J.prec then ⟨I.lo - J.hi, I.hi - J.lo, I.prec⟩
  else
    let p := Max.max I.prec J.prec
    let I' := I.rescale p
    let J' := J.rescale p
    ⟨I'.lo - J'.hi, I'.hi - J'.lo, p⟩

/-- Outward-rounded interval multiplication `I * J` (at precision `max I.prec J.prec`). -/
def DInt.mul (I J : DInt) : DInt :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let mn := Min.min (Min.min p1 p2) (Min.min p3 p4)
  let mx := Max.max (Max.max p1 p2) (Max.max p3 p4)
  let s := pow2Z (Min.min I.prec J.prec)
  ⟨fdiv mn s, cdiv mx s, Max.max I.prec J.prec⟩

/-- Tight outward-rounded interval squaring `I^2` (preserving `0 <= x^2`). -/
def DInt.sq (I : DInt) : DInt :=
  let s := pow2Z I.prec
  let a2 := I.lo * I.lo
  let b2 := I.hi * I.hi
  let mx := Max.max a2 b2
  if I.lo ≤ 0 ∧ 0 ≤ I.hi then
    ⟨0, cdiv mx s, I.prec⟩
  else
    ⟨fdiv (Min.min a2 b2) s, cdiv mx s, I.prec⟩

/-- Outward-rounded natural power `I^n` (using tight `sq` for `n = 2`). -/
def DInt.pow (I : DInt) : ℕ → DInt
  | 0 => DInt.one I.prec
  | 1 => I
  | 2 => I.sq
  | n + 1 => DInt.mul I (I.pow n)

/-- Exact aligned interval maximum `max(I, J)`. -/
def DInt.max (I J : DInt) : DInt :=
  if I.prec == J.prec then ⟨Max.max I.lo J.lo, Max.max I.hi J.hi, I.prec⟩
  else
    let p := Max.max I.prec J.prec
    let I' := I.rescale p
    let J' := J.rescale p
    ⟨Max.max I'.lo J'.lo, Max.max I'.hi J'.hi, p⟩

/-- Exact aligned interval minimum `min(I, J)`. -/
def DInt.min (I J : DInt) : DInt :=
  if I.prec == J.prec then ⟨Min.min I.lo J.lo, Min.min I.hi J.hi, I.prec⟩
  else
    let p := Max.max I.prec J.prec
    let I' := I.rescale p
    let J' := J.rescale p
    ⟨Min.min I'.lo J'.lo, Min.min I'.hi J'.hi, p⟩

/-- Exact ReLU activation `max(0, x)` on interval `I`. -/
def DInt.relu (I : DInt) : DInt := ⟨Max.max 0 I.lo, Max.max 0 I.hi, I.prec⟩

/-- Exact tight absolute value `|x|` on interval `I`. -/
def DInt.abs (I : DInt) : DInt :=
  if 0 ≤ I.lo then I
  else if I.hi ≤ 0 then ⟨-I.hi, -I.lo, I.prec⟩
  else ⟨0, Max.max (-I.lo) I.hi, I.prec⟩

/-- Outward-rounded reciprocal `1 / I` for strictly positive intervals `0 < I.lo`. -/
def DInt.inv (I : DInt) : DInt :=
  let s2 := pow2Z (2 * I.prec)
  ⟨fdiv s2 I.hi, cdiv s2 I.lo, I.prec⟩

/-- Outward-rounded quotient `I / J` for strictly positive `J` (`0 < J.lo`). -/
def DInt.div (I J : DInt) : DInt := DInt.mul I (DInt.inv J)

@[simp] lemma DInt.neg_prec (I : DInt) : I.neg.prec = I.prec := rfl

@[simp] lemma DInt.scaleInt_prec (k : ℤ) (I : DInt) : (I.scaleInt k).prec = I.prec := by
  unfold DInt.scaleInt; split_ifs <;> rfl

@[simp] lemma DInt.divNat_prec (I : DInt) (n : ℕ) : (I.divNat n).prec = I.prec := rfl

@[simp] lemma DInt.add_prec (I J : DInt) : (DInt.add I J).prec = Max.max I.prec J.prec := by
  unfold DInt.add
  by_cases heq : (I.prec == J.prec) = true
  · simp only [heq, ↓reduceIte]
    have hp : I.prec = J.prec := beq_iff_eq.mp heq
    rw [hp, max_self]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]

@[simp] lemma DInt.sub_prec (I J : DInt) : (DInt.sub I J).prec = Max.max I.prec J.prec := by
  unfold DInt.sub
  by_cases heq : (I.prec == J.prec) = true
  · simp only [heq, ↓reduceIte]
    have hp : I.prec = J.prec := beq_iff_eq.mp heq
    rw [hp, max_self]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]

@[simp] lemma DInt.mul_prec (I J : DInt) : (DInt.mul I J).prec = Max.max I.prec J.prec := rfl

@[simp] lemma DInt.sq_prec (I : DInt) : I.sq.prec = I.prec := by
  unfold DInt.sq; split_ifs <;> rfl

@[simp] lemma DInt.inv_prec (I : DInt) : I.inv.prec = I.prec := rfl

lemma DInt.neg_mem {I : DInt} {x : ℝ} (hI : I.mem x) : I.neg.mem (-x) := by
  unfold DInt.mem DInt.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hI.2, neg_le_neg hI.1⟩

lemma DInt.scaleInt_mem (k : ℤ) {I : DInt} {x : ℝ} (hI : I.mem x) :
    (I.scaleInt k).mem ((k : ℝ) * x) := by
  unfold DInt.mem DInt.scaleInt at *
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hI.1 hkR, mul_le_mul_of_nonneg_left hI.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hI.2 hkR, mul_le_mul_of_nonpos_left hI.1 hkR⟩

lemma DInt.divNat_mem {I : DInt} {x : ℝ} (hI : I.mem x) {n : ℕ} (hn : 0 < n) :
    (I.divNat n).mem (x / (n : ℝ)) := by
  have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := fdiv_le_real (a := I.lo) hnZ
  have h2 := real_le_cdiv (a := I.hi) hnZ
  unfold DInt.mem DInt.divNat at *
  push_cast at h1 h2 ⊢
  constructor
  · calc
      ((fdiv I.lo (n : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ I.prec
          ≤ ((I.lo : ℝ) / (n : ℝ)) / (2 : ℝ) ^ I.prec :=
            div_le_div_of_nonneg_right h1 (pow2R_pos I.prec).le
      _ = ((I.lo : ℝ) / (2 : ℝ) ^ I.prec) / (n : ℝ) := by ring
      _ ≤ x / (n : ℝ) := div_le_div_of_nonneg_right hI.1 hnR.le
  · calc
      x / (n : ℝ) ≤ ((I.hi : ℝ) / (2 : ℝ) ^ I.prec) / (n : ℝ) :=
          div_le_div_of_nonneg_right hI.2 hnR.le
      _ = ((I.hi : ℝ) / (n : ℝ)) / (2 : ℝ) ^ I.prec := by ring
      _ ≤ ((cdiv I.hi (n : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ I.prec :=
          div_le_div_of_nonneg_right h2 (pow2R_pos I.prec).le

lemma DInt.add_mem {I J : DInt} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) :
    (DInt.add I J).mem (x + y) := by
  unfold DInt.add
  by_cases heq : (I.prec == J.prec) = true
  · simp only [heq, ↓reduceIte]
    have hp : I.prec = J.prec := beq_iff_eq.mp heq
    unfold DInt.mem at *
    rw [← hp] at hJ
    push_cast
    rw [add_div, add_div]
    exact ⟨add_le_add hI.1 hJ.1, add_le_add hI.2 hJ.2⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    set p := Max.max I.prec J.prec
    have hI' := I.rescale_mem p hI
    have hJ' := J.rescale_mem p hJ
    unfold DInt.mem at hI' hJ' ⊢
    rw [DInt.rescale_prec] at hI' hJ'
    push_cast
    rw [add_div, add_div]
    exact ⟨add_le_add hI'.1 hJ'.1, add_le_add hI'.2 hJ'.2⟩

lemma DInt.sub_mem {I J : DInt} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) :
    (DInt.sub I J).mem (x - y) := by
  unfold DInt.sub
  by_cases heq : (I.prec == J.prec) = true
  · simp only [heq, ↓reduceIte]
    have hp : I.prec = J.prec := beq_iff_eq.mp heq
    unfold DInt.mem at *
    rw [← hp] at hJ
    push_cast
    rw [sub_div, sub_div]
    exact ⟨sub_le_sub hI.1 hJ.2, sub_le_sub hI.2 hJ.1⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    set p := Max.max I.prec J.prec
    have hI' := I.rescale_mem p hI
    have hJ' := J.rescale_mem p hJ
    unfold DInt.mem at hI' hJ' ⊢
    rw [DInt.rescale_prec] at hI' hJ'
    push_cast
    rw [sub_div, sub_div]
    exact ⟨sub_le_sub hI'.1 hJ'.2, sub_le_sub hI'.2 hJ'.1⟩

lemma DInt.mul_mem {I J : DInt} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) :
    (DInt.mul I J).mem (x * y) := by
  set S1 : ℝ := (2 : ℝ) ^ I.prec
  set S2 : ℝ := (2 : ℝ) ^ J.prec
  set Smin : ℝ := (2 : ℝ) ^ (Min.min I.prec J.prec)
  set Smax : ℝ := (2 : ℝ) ^ (Max.max I.prec J.prec)
  have hS1 : 0 < S1 := pow2R_pos I.prec
  have hS2 : 0 < S2 := pow2R_pos J.prec
  have hSmin : 0 < Smin := pow2R_pos _
  have hSmax : 0 < Smax := pow2R_pos _
  have hSprod : S1 * S2 = Smin * Smax := by
    dsimp only [S1, S2, Smin, Smax]
    rw [← pow_add, ← pow_add, min_add_max]
  have hx1 : (I.lo : ℝ) ≤ x * S1 := (div_le_iff₀ hS1).mp hI.1
  have hx2 : x * S1 ≤ (I.hi : ℝ) := (le_div_iff₀ hS1).mp hI.2
  have hy1 : (J.lo : ℝ) ≤ y * S2 := (div_le_iff₀ hS2).mp hJ.1
  have hy2 : y * S2 ≤ (J.hi : ℝ) := (le_div_iff₀ hS2).mp hJ.2
  set a := (I.lo : ℝ); set b := (I.hi : ℝ); set c := (J.lo : ℝ); set d := (J.hi : ℝ)
  set X := x * S1; set Y := y * S2
  have hlo : Min.min (Min.min (a * c) (a * d)) (Min.min (b * c) (b * d)) ≤ X * Y := by
    by_cases hX : 0 ≤ X
    · have h1 : X * c ≤ X * Y := mul_le_mul_of_nonneg_left hy1 hX
      by_cases hc : 0 ≤ c
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
          ((mul_le_mul_of_nonneg_right hx1 hc).trans h1)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
          ((mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hc)).trans h1)
    · have h1 : X * d ≤ X * Y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hX)
      by_cases hd : 0 ≤ d
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
          ((mul_le_mul_of_nonneg_right hx1 hd).trans h1)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
          ((mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hd)).trans h1)
  have hhi : X * Y ≤ Max.max (Max.max (a * c) (a * d)) (Max.max (b * c) (b * d)) := by
    by_cases hX : 0 ≤ X
    · have h1 : X * Y ≤ X * d := mul_le_mul_of_nonneg_left hy2 hX
      by_cases hd : 0 ≤ d
      · exact h1.trans ((mul_le_mul_of_nonneg_right hx2 hd).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      · exact h1.trans ((mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hd)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    · have h1 : X * Y ≤ X * c := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hX)
      by_cases hc : 0 ≤ c
      · exact h1.trans ((mul_le_mul_of_nonneg_right hx2 hc).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
      · exact h1.trans ((mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hc)).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
  have hs_pos : (0 : ℤ) < pow2Z (Min.min I.prec J.prec) := pow2Z_pos _
  have hfd := fdiv_le_real (a := Min.min (Min.min (I.lo * J.lo) (I.lo * J.hi))
    (Min.min (I.hi * J.lo) (I.hi * J.hi))) hs_pos
  have hcd := real_le_cdiv (a := Max.max (Max.max (I.lo * J.lo) (I.lo * J.hi))
    (Max.max (I.hi * J.lo) (I.hi * J.hi))) hs_pos
  rw [pow2Z_eq_pow] at hfd hcd
  have hXY : (X * Y / Smin) / Smax = x * y := by
    dsimp only [X, Y]
    rw [div_div, ← hSprod]
    field_simp [hS1.ne', hS2.ne']
  unfold DInt.mem DInt.mul
  constructor
  · calc
      ((fdiv (Min.min (Min.min (I.lo * J.lo) (I.lo * J.hi))
          (Min.min (I.hi * J.lo) (I.hi * J.hi)))
          (pow2Z (Min.min I.prec J.prec)) : ℤ) : ℝ) / Smax
          ≤ (Min.min (Min.min (a * c) (a * d)) (Min.min (b * c) (b * d)) / Smin) / Smax := by
            refine div_le_div_of_nonneg_right ?_ hSmax.le
            have hcast : ((Min.min (Min.min (I.lo * J.lo) (I.lo * J.hi))
                (Min.min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) =
                Min.min (Min.min (a * c) (a * d)) (Min.min (b * c) (b * d)) := by
              push_cast; rfl
            rw [← hcast]; exact hfd
      _ ≤ (X * Y / Smin) / Smax :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlo hSmin.le) hSmax.le
      _ = x * y := hXY
  · calc
      x * y = (X * Y / Smin) / Smax := hXY.symm
      _ ≤ (Max.max (Max.max (a * c) (a * d)) (Max.max (b * c) (b * d)) / Smin) / Smax :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hhi hSmin.le) hSmax.le
      _ ≤ ((cdiv (Max.max (Max.max (I.lo * J.lo) (I.lo * J.hi))
          (Max.max (I.hi * J.lo) (I.hi * J.hi)))
          (pow2Z (Min.min I.prec J.prec)) : ℤ) : ℝ) / Smax := by
            refine div_le_div_of_nonneg_right ?_ hSmax.le
            have hcast : ((Max.max (Max.max (I.lo * J.lo) (I.lo * J.hi))
                (Max.max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) =
                Max.max (Max.max (a * c) (a * d)) (Max.max (b * c) (b * d)) := by
              push_cast; rfl
            rw [← hcast]; exact hcd

lemma DInt.sq_mem {I : DInt} {x : ℝ} (hI : I.mem x) : I.sq.mem (x ^ 2) := by
  set S : ℝ := (2 : ℝ) ^ I.prec
  have hS : 0 < S := pow2R_pos I.prec
  have hx1 : (I.lo : ℝ) ≤ x * S := (div_le_iff₀ hS).mp hI.1
  have hx2 : x * S ≤ (I.hi : ℝ) := (le_div_iff₀ hS).mp hI.2
  set a := (I.lo : ℝ); set b := (I.hi : ℝ); set X := x * S
  have hhi : X * X ≤ Max.max (a * a) (b * b) := by
    by_cases hX : 0 ≤ X
    · have : X * X ≤ b * b := mul_self_le_mul_self hX hx2
      exact this.trans (le_max_right _ _)
    · have hX' : X ≤ 0 := le_of_not_ge hX
      have : X * X ≤ a * a := by nlinarith
      exact this.trans (le_max_left _ _)
  have hs_pos : (0 : ℤ) < pow2Z I.prec := pow2Z_pos I.prec
  have hcd := real_le_cdiv (a := Max.max (I.lo * I.lo) (I.hi * I.hi)) hs_pos
  rw [pow2Z_eq_pow] at hcd
  have hX2 : (X * X / S) / S = x ^ 2 := by
    dsimp only [X]
    field_simp [hS.ne']
  have hub : x ^ 2 ≤ ((cdiv (Max.max (I.lo * I.lo) (I.hi * I.hi)) (pow2Z I.prec) : ℤ) : ℝ) / S := by
    calc
      x ^ 2 = (X * X / S) / S := hX2.symm
      _ ≤ (Max.max (a * a) (b * b) / S) / S :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hhi hS.le) hS.le
      _ ≤ ((cdiv (Max.max (I.lo * I.lo) (I.hi * I.hi)) (pow2Z I.prec) : ℤ) : ℝ) / S := by
            refine div_le_div_of_nonneg_right ?_ hS.le
            have hcast : ((Max.max (I.lo * I.lo) (I.hi * I.hi) : ℤ) : ℝ) =
                Max.max (a * a) (b * b) := by push_cast; rfl
            rw [← hcast]; exact hcd
  unfold DInt.mem DInt.sq
  split_ifs with h0
  · refine ⟨?_, hub⟩
    simp only [Int.cast_zero, zero_div]
    exact sq_nonneg x
  · refine ⟨?_, hub⟩
    have hlo : Min.min (a * a) (b * b) ≤ X * X := by
      have hcases : 0 < I.lo ∨ I.hi < 0 := by omega
      rcases hcases with hpos | hneg
      · have ha : 0 ≤ a := by dsimp only [a]; exact_mod_cast hpos.le
        have : a * a ≤ X * X := mul_self_le_mul_self ha hx1
        exact (min_le_left _ _).trans this
      · have hb : b ≤ 0 := by dsimp only [b]; exact_mod_cast hneg.le
        have : b * b ≤ X * X := by nlinarith
        exact (min_le_right _ _).trans this
    have hfd := fdiv_le_real (a := Min.min (I.lo * I.lo) (I.hi * I.hi)) hs_pos
    rw [pow2Z_eq_pow] at hfd
    calc
      ((fdiv (Min.min (I.lo * I.lo) (I.hi * I.hi)) (pow2Z I.prec) : ℤ) : ℝ) / S
          ≤ (Min.min (a * a) (b * b) / S) / S := by
            refine div_le_div_of_nonneg_right ?_ hS.le
            have hcast : ((Min.min (I.lo * I.lo) (I.hi * I.hi) : ℤ) : ℝ) =
                Min.min (a * a) (b * b) := by push_cast; rfl
            rw [← hcast]; exact hfd
      _ ≤ (X * X / S) / S :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlo hS.le) hS.le
      _ = x ^ 2 := hX2

lemma DInt.pow_mem {I : DInt} {x : ℝ} (hI : I.mem x) : ∀ n : ℕ, (I.pow n).mem (x ^ n)
  | 0 => by simpa [DInt.pow] using DInt.one_mem I.prec
  | 1 => by simpa [DInt.pow] using hI
  | 2 => by simpa [DInt.pow] using DInt.sq_mem hI
  | n + 3 => by
    have ih := DInt.pow_mem hI (n + 2)
    have h := DInt.mul_mem hI ih
    simpa [DInt.pow, pow_succ'] using h

lemma DInt.max_mem {I J : DInt} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) :
    (DInt.max I J).mem (Max.max x y) := by
  unfold DInt.max
  by_cases heq : (I.prec == J.prec) = true
  · simp only [heq, ↓reduceIte]
    have hp : I.prec = J.prec := beq_iff_eq.mp heq
    unfold DInt.mem at *
    rw [← hp] at hJ
    rw [Int.cast_max, Int.cast_max, max_div_of_pos (pow2R_pos _),
      max_div_of_pos (pow2R_pos _)]
    exact ⟨max_le_max hI.1 hJ.1, max_le_max hI.2 hJ.2⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    set p := Max.max I.prec J.prec
    have hI' := I.rescale_mem p hI
    have hJ' := J.rescale_mem p hJ
    unfold DInt.mem at hI' hJ' ⊢
    rw [DInt.rescale_prec] at hI' hJ'
    rw [Int.cast_max, Int.cast_max, max_div_of_pos (pow2R_pos p),
      max_div_of_pos (pow2R_pos p)]
    exact ⟨max_le_max hI'.1 hJ'.1, max_le_max hI'.2 hJ'.2⟩

lemma DInt.min_mem {I J : DInt} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) :
    (DInt.min I J).mem (Min.min x y) := by
  unfold DInt.min
  by_cases heq : (I.prec == J.prec) = true
  · simp only [heq, ↓reduceIte]
    have hp : I.prec = J.prec := beq_iff_eq.mp heq
    unfold DInt.mem at *
    rw [← hp] at hJ
    rw [Int.cast_min, Int.cast_min, min_div_of_pos (pow2R_pos _),
      min_div_of_pos (pow2R_pos _)]
    exact ⟨min_le_min hI.1 hJ.1, min_le_min hI.2 hJ.2⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    set p := Max.max I.prec J.prec
    have hI' := I.rescale_mem p hI
    have hJ' := J.rescale_mem p hJ
    unfold DInt.mem at hI' hJ' ⊢
    rw [DInt.rescale_prec] at hI' hJ'
    rw [Int.cast_min, Int.cast_min, min_div_of_pos (pow2R_pos p),
      min_div_of_pos (pow2R_pos p)]
    exact ⟨min_le_min hI'.1 hJ'.1, min_le_min hI'.2 hJ'.2⟩

lemma DInt.relu_mem {I : DInt} {x : ℝ} (hI : I.mem x) : I.relu.mem (Max.max 0 x) := by
  unfold DInt.mem DInt.relu at *
  rw [Int.cast_max, Int.cast_max, Int.cast_zero,
    max_div_of_pos (pow2R_pos I.prec), max_div_of_pos (pow2R_pos I.prec), zero_div]
  exact ⟨max_le_max le_rfl hI.1, max_le_max le_rfl hI.2⟩

lemma DInt.abs_mem {I : DInt} {x : ℝ} (hI : I.mem x) : I.abs.mem |x| := by
  unfold DInt.abs
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
    have hx0 : 0 ≤ x := (div_nonneg h1R (pow2R_pos I.prec).le).trans hI.1
    rw [abs_of_nonneg hx0]
    exact hI
  · have h2R : (I.hi : ℝ) ≤ (0 : ℝ) := by exact_mod_cast h2
    have hx0 : x ≤ 0 := hI.2.trans (div_nonpos_of_nonpos_of_nonneg h2R (pow2R_pos I.prec).le)
    rw [abs_of_nonpos hx0]
    exact DInt.neg_mem hI
  · unfold DInt.mem at *
    constructor
    · simp only [Int.cast_zero, zero_div]
      exact abs_nonneg x
    · rw [Int.cast_max, Int.cast_neg, max_div_of_pos (pow2R_pos I.prec), neg_div, abs_le]
      have hml := le_max_left (-((I.lo : ℝ) / (2 : ℝ) ^ I.prec)) ((I.hi : ℝ) / (2 : ℝ) ^ I.prec)
      have hmr := le_max_right (-((I.lo : ℝ) / (2 : ℝ) ^ I.prec)) ((I.hi : ℝ) / (2 : ℝ) ^ I.prec)
      exact ⟨by linarith [hI.1], hI.2.trans hmr⟩

lemma DInt.inv_mem {I : DInt} {x : ℝ} (hI : I.mem x) (hpos : 0 < I.lo) :
    I.inv.mem (x⁻¹) := by
  have hS : 0 < (2 : ℝ) ^ I.prec := pow2R_pos I.prec
  have hloR : (0 : ℝ) < (I.lo : ℝ) := Int.cast_pos.mpr hpos
  have hle : I.lo ≤ I.hi := DInt.valid_of_mem hI
  have hhi_pos : 0 < I.hi := lt_of_lt_of_le hpos hle
  have hhiR : (0 : ℝ) < (I.hi : ℝ) := Int.cast_pos.mpr hhi_pos
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hloR hS) hI.1
  have h1 := fdiv_le_real (a := pow2Z (2 * I.prec)) hhi_pos
  have h2 := real_le_cdiv (a := pow2Z (2 * I.prec)) hpos
  rw [pow2Z_eq_pow] at h1 h2
  have h2p : (2 : ℝ) ^ (2 * I.prec) = ((2 : ℝ) ^ I.prec) * ((2 : ℝ) ^ I.prec) := by
    rw [two_mul, pow_add]
  rw [h2p] at h1 h2
  unfold DInt.mem DInt.inv
  constructor
  · calc
      ((fdiv (pow2Z (2 * I.prec)) I.hi : ℤ) : ℝ) / (2 : ℝ) ^ I.prec
          ≤ (((2 : ℝ) ^ I.prec * (2 : ℝ) ^ I.prec) / (I.hi : ℝ)) / (2 : ℝ) ^ I.prec :=
            div_le_div_of_nonneg_right h1 hS.le
      _ = ((I.hi : ℝ) / (2 : ℝ) ^ I.prec)⁻¹ := by field_simp [hS.ne', hhiR.ne']
      _ ≤ x⁻¹ := inv_anti₀ hx_pos hI.2
  · calc
      x⁻¹ ≤ ((I.lo : ℝ) / (2 : ℝ) ^ I.prec)⁻¹ := inv_anti₀ (div_pos hloR hS) hI.1
      _ = (((2 : ℝ) ^ I.prec * (2 : ℝ) ^ I.prec) / (I.lo : ℝ)) / (2 : ℝ) ^ I.prec := by
            field_simp [hS.ne', hloR.ne']
      _ ≤ ((cdiv (pow2Z (2 * I.prec)) I.lo : ℤ) : ℝ) / (2 : ℝ) ^ I.prec :=
            div_le_div_of_nonneg_right h2 hS.le

lemma DInt.div_mem {I J : DInt} {x y : ℝ} (hI : I.mem x) (hJ : J.mem y) (hpos : 0 < J.lo) :
    (DInt.div I J).mem (x / y) := by
  rw [div_eq_mul_inv]
  exact DInt.mul_mem hI (DInt.inv_mem hJ hpos)

end DyadCert
