module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import DyadCert.Interval
public import DyadCert.Transcendental

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DyadCert.Core: Expression AST & Verified Continuous-Domain Branch-and-Bound Engine

Publicly re-exports `DyadCert.Interval` and `DyadCert.Transcendental`, and implements the
expression AST (`Expr`), sound interval evaluator (`evalDInt_sound`), adaptive spatial
subdivision tree (`BoxTree`), and master branch-and-bound soundness theorems
(`evalBoxTree_sound`, `evalBoxTreeNeg_sound`, `evalBoxTreeNonneg_sound`).
-/

@[expose] public section

namespace DyadCert

/-! ### Part 7: Expression AST & Continuous-Domain Branch-and-Bound Checker -/

/-- A continuous hyper-rectangle `B = [a_0, b_0] x ... x [a_{d-1}, b_{d-1}]` in `ℝ^d`. -/
abbrev Box := List DInt

/-- Membership of `x : ℕ → ℝ` in a continuous hyper-rectangle `B : Box`. -/
def Box.mem (x : ℕ → ℝ) (B : Box) : Prop :=
  ∀ (i : ℕ) (h : i < B.length), (B[i]).mem (x i)

/-- Concrete non-degenerate witness for `Box.mem`. -/
theorem box_mem_witness :
    Box.mem (fun i => if i = 0 then (1 / 2 : ℝ) else (-1 / 4 : ℝ))
      [⟨0, 16, 4⟩, ⟨-8, 0, 4⟩] := by
  intro i hi
  match i with
  | 0 => unfold DInt.mem; norm_num
  | 1 => unfold DInt.mem; norm_num
  | i + 2 => simp at hi

/-- Expression language for nonlinear real functions over `ℝ^d`. -/
inductive Expr where
  | constInt (k : ℤ)
  | constRat (num : ℤ) (den : ℕ)
  | constDyad (m : ℤ) (p : ℕ)
  | var (idx : ℕ)
  | add (e₁ e₂ : Expr)
  | sub (e₁ e₂ : Expr)
  | mul (e₁ e₂ : Expr)
  | neg (e : Expr)
  | sq (e : Expr)
  | pow (e : Expr) (n : ℕ)
  | max (e₁ e₂ : Expr)
  | min (e₁ e₂ : Expr)
  | relu (e : Expr)
  | abs (e : Expr)
  | sin (e : Expr)
  | cos (e : Expr)
  | exp (e : Expr)
  | sigmoid (e : Expr)
  | tanh (e : Expr)
  | scaleInt (k : ℤ) (e : Expr)
  | divNat (e : Expr) (n : ℕ)
  deriving Repr

/-- Exact mathematical semantics `evalReal : Expr → (ℕ → ℝ) → ℝ`. -/
noncomputable def evalReal : Expr → (ℕ → ℝ) → ℝ
  | .constInt k, _ => (k : ℝ)
  | .constRat num den, _ => (num : ℝ) / (den : ℝ)
  | .constDyad m p, _ => (m : ℝ) / (2 : ℝ) ^ p
  | .var i, x => x i
  | .add e₁ e₂, x => evalReal e₁ x + evalReal e₂ x
  | .sub e₁ e₂, x => evalReal e₁ x - evalReal e₂ x
  | .mul e₁ e₂, x => evalReal e₁ x * evalReal e₂ x
  | .neg e, x => -(evalReal e x)
  | .sq e, x => (evalReal e x) ^ 2
  | .pow e n, x => (evalReal e x) ^ n
  | .max e₁ e₂, x => Max.max (evalReal e₁ x) (evalReal e₂ x)
  | .min e₁ e₂, x => Min.min (evalReal e₁ x) (evalReal e₂ x)
  | .relu e, x => Max.max 0 (evalReal e x)
  | .abs e, x => |evalReal e x|
  | .sin e, x => Real.sin (evalReal e x)
  | .cos e, x => Real.cos (evalReal e x)
  | .exp e, x => Real.exp (evalReal e x)
  | .sigmoid e, x => realSigmoid (evalReal e x)
  | .tanh e, x => Real.tanh (evalReal e x)
  | .scaleInt k e, x => (k : ℝ) * evalReal e x
  | .divNat e n, x => evalReal e x / (n : ℝ)

/-- Well-formedness check ensuring all rational/natural denominators in `e` are positive
and all variable indices lie within `dim`. -/
def Expr.wf (dim : ℕ) : Expr → Bool
  | .constInt _ => true
  | .constRat _ den => decide (0 < den)
  | .constDyad _ _ => true
  | .var i => decide (i < dim)
  | .add e₁ e₂ | .sub e₁ e₂ | .mul e₁ e₂ | .max e₁ e₂ | .min e₁ e₂ =>
      e₁.wf dim && e₂.wf dim
  | .neg e | .sq e | .pow e _ | .relu e | .abs e | .sin e | .cos e | .exp e
  | .sigmoid e | .tanh e | .scaleInt _ e => e.wf dim
  | .divNat e n => decide (0 < n) && e.wf dim

/-- Pure-kernel interval evaluation of `Expr` over a `Box` at precision `prec`. -/
def evalDInt (prec : ℕ) : Expr → Box → DInt
  | .constInt k, _ => DInt.ofInt k prec
  | .constRat num den, _ => DInt.ofRat num den prec
  | .constDyad m p, _ => (DInt.ofDyad m p).rescale prec
  | .var i, B => B.getD i (DInt.zero prec)
  | .add e₁ e₂, B => DInt.add (evalDInt prec e₁ B) (evalDInt prec e₂ B)
  | .sub e₁ e₂, B => DInt.sub (evalDInt prec e₁ B) (evalDInt prec e₂ B)
  | .mul e₁ e₂, B => DInt.mul (evalDInt prec e₁ B) (evalDInt prec e₂ B)
  | .neg e, B => (evalDInt prec e B).neg
  | .sq e, B => (evalDInt prec e B).sq
  | .pow e n, B => (evalDInt prec e B).pow n
  | .max e₁ e₂, B => DInt.max (evalDInt prec e₁ B) (evalDInt prec e₂ B)
  | .min e₁ e₂, B => DInt.min (evalDInt prec e₁ B) (evalDInt prec e₂ B)
  | .relu e, B => (evalDInt prec e B).relu
  | .abs e, B => (evalDInt prec e B).abs
  | .sin e, B => (evalDInt prec e B).sin
  | .cos e, B => (evalDInt prec e B).cos
  | .exp e, B => (evalDInt prec e B).exp
  | .sigmoid e, B => (evalDInt prec e B).sigmoid
  | .tanh e, B => (evalDInt prec e B).tanh
  | .scaleInt k e, B => (evalDInt prec e B).scaleInt k
  | .divNat e n, B => (evalDInt prec e B).divNat n

theorem evalDInt_sound (prec : ℕ) (e : Expr) (B : Box) (hwf : e.wf B.length = true)
    {x : ℕ → ℝ} (hx : Box.mem x B) :
    (evalDInt prec e B).mem (evalReal e x) := by
  induction e with
  | constInt k => exact DInt.ofInt_mem k prec
  | constRat num den =>
    have hd : 0 < den := of_decide_eq_true (by simpa [Expr.wf] using hwf)
    exact DInt.ofRat_mem num hd prec
  | constDyad m p =>
    exact DInt.rescale_mem prec (DInt.ofDyad_mem m p)
  | var i =>
    have hi : i < B.length := of_decide_eq_true (by simpa [Expr.wf] using hwf)
    simpa [evalDInt, evalReal, List.getD_eq_getElem?_getD, hi] using hx i hi
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.wf, Bool.and_eq_true] at hwf
    exact DInt.add_mem (ih₁ hwf.1) (ih₂ hwf.2)
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.wf, Bool.and_eq_true] at hwf
    exact DInt.sub_mem (ih₁ hwf.1) (ih₂ hwf.2)
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.wf, Bool.and_eq_true] at hwf
    exact DInt.mul_mem (ih₁ hwf.1) (ih₂ hwf.2)
  | neg e ih => exact DInt.neg_mem (ih hwf)
  | sq e ih => exact DInt.sq_mem (ih hwf)
  | pow e n ih => exact DInt.pow_mem (ih hwf) n
  | max e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.wf, Bool.and_eq_true] at hwf
    exact DInt.max_mem (ih₁ hwf.1) (ih₂ hwf.2)
  | min e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.wf, Bool.and_eq_true] at hwf
    exact DInt.min_mem (ih₁ hwf.1) (ih₂ hwf.2)
  | relu e ih => exact DInt.relu_mem (ih hwf)
  | abs e ih => exact DInt.abs_mem (ih hwf)
  | sin e ih => exact DInt.sin_mem (ih hwf)
  | cos e ih => exact DInt.cos_mem (ih hwf)
  | exp e ih => exact DInt.exp_mem (ih hwf)
  | sigmoid e ih => exact DInt.sigmoid_mem (ih hwf)
  | tanh e ih => exact DInt.tanh_mem (ih hwf)
  | scaleInt k e ih => exact DInt.scaleInt_mem k (ih hwf)
  | divNat e n ih =>
    simp only [Expr.wf, Bool.and_eq_true] at hwf
    exact DInt.divNat_mem (ih hwf.2) (of_decide_eq_true hwf.1)

/-- Adaptive binary spatial-subdivision certificate tree for continuous boxes. -/
inductive BoxTree where
  | leaf
  | split (dim : ℕ) (mid : ℤ) (left right : BoxTree)
  | splitHalf (dim : ℕ) (left right : BoxTree)
  deriving Repr

/-- Split box `B` along coordinate `dim` at explicit scaled value `mid`. -/
def Box.splitAt (B : Box) (dim : ℕ) (mid : ℤ) : Option (Box × Box) :=
  if h : dim < B.length then
    let I := B[dim]
    if I.lo ≤ mid ∧ mid ≤ I.hi then
      some (B.set dim ⟨I.lo, mid, I.prec⟩, B.set dim ⟨mid, I.hi, I.prec⟩)
    else none
  else none

/-- Bisect box `B` along coordinate `dim` (upscaling by 1 bit if `I.hi - I.lo <= 1`). -/
def Box.splitHalf (B : Box) (dim : ℕ) : Option (Box × Box) :=
  if h : dim < B.length then
    let I := B[dim]
    if I.lo + 1 < I.hi then
      let mid := fdiv (I.lo + I.hi) 2
      some (B.set dim ⟨I.lo, mid, I.prec⟩, B.set dim ⟨mid, I.hi, I.prec⟩)
    else if I.lo ≤ I.hi then
      let mid := I.lo + I.hi
      some (B.set dim ⟨2 * I.lo, mid, I.prec + 1⟩, B.set dim ⟨mid, 2 * I.hi, I.prec + 1⟩)
    else none
  else none

lemma Box.splitAt_cover {B B₁ B₂ : Box} {dim : ℕ} {mid : ℤ} {x : ℕ → ℝ}
    (hsplit : B.splitAt dim mid = some (B₁, B₂)) (hx : Box.mem x B) :
    (Box.mem x B₁ ∧ B₁.length = B.length) ∨ (Box.mem x B₂ ∧ B₂.length = B.length) := by
  unfold Box.splitAt at hsplit
  split_ifs at hsplit with hdim
  dsimp only at hsplit
  split_ifs at hsplit with hmid
  injection hsplit with hpair
  injection hpair with hB1 hB2
  subst hB1 hB2
  set I := B[dim]
  by_cases hle : x dim ≤ (mid : ℝ) / (2 : ℝ) ^ I.prec
  · left
    refine ⟨fun i hi => ?_, by simp⟩
    have hi' : i < B.length := by simpa using hi
    by_cases heq : i = dim
    · subst heq
      rw [List.getElem_set_self]
      exact ⟨(hx i hi').1, hle⟩
    · rw [List.getElem_set_ne (Ne.symm heq)]
      exact hx i hi'
  · right
    refine ⟨fun i hi => ?_, by simp⟩
    have hi' : i < B.length := by simpa using hi
    by_cases heq : i = dim
    · subst heq
      rw [List.getElem_set_self]
      exact ⟨le_of_not_ge hle, (hx i hi').2⟩
    · rw [List.getElem_set_ne (Ne.symm heq)]
      exact hx i hi'

lemma Box.splitHalf_cover {B B₁ B₂ : Box} {dim : ℕ} {x : ℕ → ℝ}
    (hsplit : B.splitHalf dim = some (B₁, B₂)) (hx : Box.mem x B) :
    (Box.mem x B₁ ∧ B₁.length = B.length) ∨ (Box.mem x B₂ ∧ B₂.length = B.length) := by
  unfold Box.splitHalf at hsplit
  split_ifs at hsplit with hdim
  dsimp only at hsplit
  split_ifs at hsplit with hgap hle_lh
  · injection hsplit with hpair
    injection hpair with hB1 hB2
    subst hB1 hB2
    set I := B[dim]
    set mid := fdiv (I.lo + I.hi) 2
    by_cases hle : x dim ≤ (mid : ℝ) / (2 : ℝ) ^ I.prec
    · left
      refine ⟨fun i hi => ?_, by simp⟩
      have hi' : i < B.length := by simpa using hi
      by_cases heq : i = dim
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨(hx i hi').1, hle⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hx i hi'
    · right
      refine ⟨fun i hi => ?_, by simp⟩
      have hi' : i < B.length := by simpa using hi
      by_cases heq : i = dim
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨le_of_not_ge hle, (hx i hi').2⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hx i hi'
  · injection hsplit with hpair
    injection hpair with hB1 hB2
    subst hB1 hB2
    set I := B[dim]
    set mid := I.lo + I.hi
    have hpow : (2 : ℝ) ^ (I.prec + 1) = (2 : ℝ) ^ I.prec * 2 := pow_succ _ _
    have hlo_eq : ((2 * I.lo : ℤ) : ℝ) / (2 : ℝ) ^ (I.prec + 1) = (I.lo : ℝ) / (2 : ℝ) ^ I.prec := by
      push_cast; rw [hpow]; ring
    have hhi_eq : ((2 * I.hi : ℤ) : ℝ) / (2 : ℝ) ^ (I.prec + 1) = (I.hi : ℝ) / (2 : ℝ) ^ I.prec := by
      push_cast; rw [hpow]; ring
    by_cases hle : x dim ≤ (mid : ℝ) / (2 : ℝ) ^ (I.prec + 1)
    · left
      refine ⟨fun i hi => ?_, by simp⟩
      have hi' : i < B.length := by simpa using hi
      by_cases heq : i = dim
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨by rw [hlo_eq]; exact (hx i hi').1, hle⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hx i hi'
    · right
      refine ⟨fun i hi => ?_, by simp⟩
      have hi' : i < B.length := by simpa using hi
      by_cases heq : i = dim
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨le_of_not_ge hle, by rw [hhi_eq]; exact (hx i hi').2⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hx i hi'

/-- Generic continuous-domain branch-and-bound checker certifying `0 < f(x)` on every leaf. -/
def checkBoxTreePos (evalBox : Box → DInt) : BoxTree → Box → Bool
  | .leaf, B => (evalBox B).isPos
  | .split dim mid left right, B =>
    match B.splitAt dim mid with
    | some (B₁, B₂) => checkBoxTreePos evalBox left B₁ && checkBoxTreePos evalBox right B₂
    | none => false
  | .splitHalf dim left right, B =>
    match B.splitHalf dim with
    | some (B₁, B₂) => checkBoxTreePos evalBox left B₁ && checkBoxTreePos evalBox right B₂
    | none => false

/-- Generic continuous-domain branch-and-bound checker certifying `f(x) < 0` on every leaf. -/
def checkBoxTreeNeg (evalBox : Box → DInt) : BoxTree → Box → Bool
  | .leaf, B => (evalBox B).isNeg
  | .split dim mid left right, B =>
    match B.splitAt dim mid with
    | some (B₁, B₂) => checkBoxTreeNeg evalBox left B₁ && checkBoxTreeNeg evalBox right B₂
    | none => false
  | .splitHalf dim left right, B =>
    match B.splitHalf dim with
    | some (B₁, B₂) => checkBoxTreeNeg evalBox left B₁ && checkBoxTreeNeg evalBox right B₂
    | none => false

/-- Generic continuous-domain branch-and-bound checker certifying `0 <= f(x)` on every leaf. -/
def checkBoxTreeNonneg (evalBox : Box → DInt) : BoxTree → Box → Bool
  | .leaf, B => (evalBox B).isNonneg
  | .split dim mid left right, B =>
    match B.splitAt dim mid with
    | some (B₁, B₂) => checkBoxTreeNonneg evalBox left B₁ && checkBoxTreeNonneg evalBox right B₂
    | none => false
  | .splitHalf dim left right, B =>
    match B.splitHalf dim with
    | some (B₁, B₂) => checkBoxTreeNonneg evalBox left B₁ && checkBoxTreeNonneg evalBox right B₂
    | none => false

theorem checkBoxTreePos_sound (evalBox : Box → DInt) (f : (ℕ → ℝ) → ℝ) (dim : ℕ)
    (hSound : ∀ B x, B.length = dim → Box.mem x B → (evalBox B).mem (f x)) :
    ∀ (tree : BoxTree) (B : Box), B.length = dim →
      checkBoxTreePos evalBox tree B = true → ∀ x, Box.mem x B → 0 < f x := by
  intro tree
  induction tree with
  | leaf =>
    intro B hlen hchk x hx
    exact DInt.pos_of_isPos (hSound B x hlen hx) hchk
  | split d mid left right ihL ihR =>
    intro B hlen hchk x hx
    unfold checkBoxTreePos at hchk
    cases hsp : B.splitAt d mid with
    | none => simp [hsp] at hchk
    | some pair =>
      obtain ⟨B₁, B₂⟩ := pair
      simp only [hsp, Bool.and_eq_true] at hchk
      rcases Box.splitAt_cover hsp hx with ⟨hx1, hlen1⟩ | ⟨hx2, hlen2⟩
      · exact ihL B₁ (hlen1.trans hlen) hchk.1 x hx1
      · exact ihR B₂ (hlen2.trans hlen) hchk.2 x hx2
  | splitHalf d left right ihL ihR =>
    intro B hlen hchk x hx
    unfold checkBoxTreePos at hchk
    cases hsp : B.splitHalf d with
    | none => simp [hsp] at hchk
    | some pair =>
      obtain ⟨B₁, B₂⟩ := pair
      simp only [hsp, Bool.and_eq_true] at hchk
      rcases Box.splitHalf_cover hsp hx with ⟨hx1, hlen1⟩ | ⟨hx2, hlen2⟩
      · exact ihL B₁ (hlen1.trans hlen) hchk.1 x hx1
      · exact ihR B₂ (hlen2.trans hlen) hchk.2 x hx2

theorem checkBoxTreeNeg_sound (evalBox : Box → DInt) (f : (ℕ → ℝ) → ℝ) (dim : ℕ)
    (hSound : ∀ B x, B.length = dim → Box.mem x B → (evalBox B).mem (f x)) :
    ∀ (tree : BoxTree) (B : Box), B.length = dim →
      checkBoxTreeNeg evalBox tree B = true → ∀ x, Box.mem x B → f x < 0 := by
  intro tree
  induction tree with
  | leaf =>
    intro B hlen hchk x hx
    exact DInt.neg_of_isNeg (hSound B x hlen hx) hchk
  | split d mid left right ihL ihR =>
    intro B hlen hchk x hx
    unfold checkBoxTreeNeg at hchk
    cases hsp : B.splitAt d mid with
    | none => simp [hsp] at hchk
    | some pair =>
      obtain ⟨B₁, B₂⟩ := pair
      simp only [hsp, Bool.and_eq_true] at hchk
      rcases Box.splitAt_cover hsp hx with ⟨hx1, hlen1⟩ | ⟨hx2, hlen2⟩
      · exact ihL B₁ (hlen1.trans hlen) hchk.1 x hx1
      · exact ihR B₂ (hlen2.trans hlen) hchk.2 x hx2
  | splitHalf d left right ihL ihR =>
    intro B hlen hchk x hx
    unfold checkBoxTreeNeg at hchk
    cases hsp : B.splitHalf d with
    | none => simp [hsp] at hchk
    | some pair =>
      obtain ⟨B₁, B₂⟩ := pair
      simp only [hsp, Bool.and_eq_true] at hchk
      rcases Box.splitHalf_cover hsp hx with ⟨hx1, hlen1⟩ | ⟨hx2, hlen2⟩
      · exact ihL B₁ (hlen1.trans hlen) hchk.1 x hx1
      · exact ihR B₂ (hlen2.trans hlen) hchk.2 x hx2

theorem checkBoxTreeNonneg_sound (evalBox : Box → DInt) (f : (ℕ → ℝ) → ℝ) (dim : ℕ)
    (hSound : ∀ B x, B.length = dim → Box.mem x B → (evalBox B).mem (f x)) :
    ∀ (tree : BoxTree) (B : Box), B.length = dim →
      checkBoxTreeNonneg evalBox tree B = true → ∀ x, Box.mem x B → 0 ≤ f x := by
  intro tree
  induction tree with
  | leaf =>
    intro B hlen hchk x hx
    exact DInt.nonneg_of_isNonneg (hSound B x hlen hx) hchk
  | split d mid left right ihL ihR =>
    intro B hlen hchk x hx
    unfold checkBoxTreeNonneg at hchk
    cases hsp : B.splitAt d mid with
    | none => simp [hsp] at hchk
    | some pair =>
      obtain ⟨B₁, B₂⟩ := pair
      simp only [hsp, Bool.and_eq_true] at hchk
      rcases Box.splitAt_cover hsp hx with ⟨hx1, hlen1⟩ | ⟨hx2, hlen2⟩
      · exact ihL B₁ (hlen1.trans hlen) hchk.1 x hx1
      · exact ihR B₂ (hlen2.trans hlen) hchk.2 x hx2
  | splitHalf d left right ihL ihR =>
    intro B hlen hchk x hx
    unfold checkBoxTreeNonneg at hchk
    cases hsp : B.splitHalf d with
    | none => simp [hsp] at hchk
    | some pair =>
      obtain ⟨B₁, B₂⟩ := pair
      simp only [hsp, Bool.and_eq_true] at hchk
      rcases Box.splitHalf_cover hsp hx with ⟨hx1, hlen1⟩ | ⟨hx2, hlen2⟩
      · exact ihL B₁ (hlen1.trans hlen) hchk.1 x hx1
      · exact ihR B₂ (hlen2.trans hlen) hchk.2 x hx2

/-- Expression-level branch-and-bound checker certifying `evalReal f x > 0` on `B`. -/
def checkBoxTree (prec : ℕ) (f : Expr) (tree : BoxTree) (B : Box) : Bool :=
  f.wf B.length && checkBoxTreePos (evalDInt prec f) tree B

/-- Expression-level branch-and-bound checker certifying `evalReal f x < 0` on `B`. -/
def checkBoxTreeExprNeg (prec : ℕ) (f : Expr) (tree : BoxTree) (B : Box) : Bool :=
  f.wf B.length && checkBoxTreeNeg (evalDInt prec f) tree B

/-- Expression-level branch-and-bound checker certifying `evalReal f x >= 0` on `B`. -/
def checkBoxTreeExprNonneg (prec : ℕ) (f : Expr) (tree : BoxTree) (B : Box) : Bool :=
  f.wf B.length && checkBoxTreeNonneg (evalDInt prec f) tree B

/-- Master soundness theorem for `checkBoxTree`:
if `checkBoxTree prec f tree B = true`, then `0 < evalReal f x` for all `x ∈ B`. -/
theorem evalBoxTree_sound (prec : ℕ) (f : Expr) (tree : BoxTree) (B : Box)
    (hCheck : checkBoxTree prec f tree B = true) :
    ∀ x, Box.mem x B → 0 < evalReal f x := by
  unfold checkBoxTree at hCheck
  simp only [Bool.and_eq_true] at hCheck
  exact checkBoxTreePos_sound (evalDInt prec f) (evalReal f) B.length
    (fun B' x hlen hx => evalDInt_sound prec f B' (by rw [hlen]; exact hCheck.1) hx)
    tree B rfl hCheck.2

/-- Master soundness theorem for strict negativity `evalReal f x < 0` on `B`. -/
theorem evalBoxTreeNeg_sound (prec : ℕ) (f : Expr) (tree : BoxTree) (B : Box)
    (hCheck : checkBoxTreeExprNeg prec f tree B = true) :
    ∀ x, Box.mem x B → evalReal f x < 0 := by
  unfold checkBoxTreeExprNeg at hCheck
  simp only [Bool.and_eq_true] at hCheck
  exact checkBoxTreeNeg_sound (evalDInt prec f) (evalReal f) B.length
    (fun B' x hlen hx => evalDInt_sound prec f B' (by rw [hlen]; exact hCheck.1) hx)
    tree B rfl hCheck.2

/-- Master soundness theorem for non-negativity `0 <= evalReal f x` on `B`. -/
theorem evalBoxTreeNonneg_sound (prec : ℕ) (f : Expr) (tree : BoxTree) (B : Box)
    (hCheck : checkBoxTreeExprNonneg prec f tree B = true) :
    ∀ x, Box.mem x B → 0 ≤ evalReal f x := by
  unfold checkBoxTreeExprNonneg at hCheck
  simp only [Bool.and_eq_true] at hCheck
  exact checkBoxTreeNonneg_sound (evalDInt prec f) (evalReal f) B.length
    (fun B' x hlen hx => evalDInt_sound prec f B' (by rw [hlen]; exact hCheck.1) hx)
    tree B rfl hCheck.2

end DyadCert
