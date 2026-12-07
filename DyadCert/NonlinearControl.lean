module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import DyadCert.Core
public import DyadCert.NonlinearControlCerts

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DyadCert.NonlinearControl: Benchmarks 1 and 2 (Nonlinear Lyapunov Stability & 4D ACC CBF)

1. **Benchmark 1 (Nonlinear Damped Pendulum / Spacecraft Attitude Lyapunov Certificate):**
   Dynamics `x₁' = x₂`, `x₂' = -sin(x₁) - (1/2) x₁ - x₂` with Lyapunov function
   `V(x₁, x₂) = (3/4) x₁² + (1/2) x₁ x₂ + (1/2) x₂²`. Kernel-proves `V(x) > 0` and
   `∇V(x) · f(x) < 0` for all continuous `(x₁, x₂) ∈ [-3, 3]² \ (-1/16, 1/16)²`
   using adaptive dyadic spatial branch-and-bound with verified `Real.sin`, plus exact
   ODE trajectory Lie-derivative certification via Mathlib calculus.

2. **Benchmark 2 (Autonomous Vehicle 4D ACC Control Barrier Function):**
   Headway braking barrier `h(d, v_e) = d - (3/2) v_e - v_e² / (2 * 4)` under nonlinear
   aerodynamic drag `1/10 + v_e/200 + v_e²/2000` and road grade `10 * sin(θ)` on the 4D
   continuous safe envelope `[0, 200] x [0, 35] x [0, 35] x [-1/10, 1/10]`. Kernel-proves
   existence of bounded braking input `u ∈ [-6, 3]` satisfying `∇h · f(x, u) + (1/2) h(x) >= 0`,
   and proves continuous-time forward invariance `∀ t >= 0, h(x(t)) >= 0`.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace DyadCert.NonlinearControl

/-! ### Benchmark 1: Nonlinear Damped Pendulum / Spacecraft Attitude Lyapunov Stability -/

/-- Nonlinear pendulum first state derivative `x₁' = x₂`. -/
def pendulumF1 (_x₁ x₂ : ℝ) : ℝ := x₂

/-- Nonlinear pendulum second state derivative `x₂' = -sin(x₁) - (1/2) x₁ - x₂`. -/
noncomputable def pendulumF2 (x₁ x₂ : ℝ) : ℝ :=
  -Real.sin x₁ - (1 / 2 : ℝ) * x₁ - x₂

/-- Quadratic Lyapunov function `V(x₁, x₂) = (3/4) x₁² + (1/2) x₁ x₂ + (1/2) x₂²`. -/
noncomputable def pendulumV (x₁ x₂ : ℝ) : ℝ :=
  (3 / 4 : ℝ) * x₁ ^ 2 + (1 / 2 : ℝ) * x₁ * x₂ + (1 / 2 : ℝ) * x₂ ^ 2

/-- Partial derivative `∂V / ∂x₁ = (3/2) x₁ + (1/2) x₂`. -/
noncomputable def pendulumGradV1 (x₁ x₂ : ℝ) : ℝ := (3 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂

/-- Partial derivative `∂V / ∂x₂ = (1/2) x₁ + x₂`. -/
noncomputable def pendulumGradV2 (x₁ x₂ : ℝ) : ℝ := (1 / 2 : ℝ) * x₁ + x₂

/-- Exact Lie derivative `∇V(x) · f(x)` along the nonlinear damped pendulum dynamics. -/
noncomputable def pendulumVdot (x₁ x₂ : ℝ) : ℝ :=
  pendulumGradV1 x₁ x₂ * pendulumF1 x₁ x₂ + pendulumGradV2 x₁ x₂ * pendulumF2 x₁ x₂

/-- Certified continuous region of attraction `[-3, 3]² \ (-1/16, 1/16)²`. -/
def PendulumROA (x₁ x₂ : ℝ) : Prop :=
  |x₁| ≤ 3 ∧ |x₂| ≤ 3 ∧ (1 / 16 : ℝ) ≤ Max.max |x₁| |x₂|

/-- Concrete non-degenerate witness for `PendulumROA`. -/
theorem pendulumROA_witness : PendulumROA 1 (-1 / 2) := by
  unfold PendulumROA
  norm_num

/-- `Expr` encoding `pendulumV(x₀, x₁) = (3/4) x₀² + (1/2) x₀ x₁ + (1/2) x₁²`. -/
def pendVExpr : Expr :=
  .add (.add (.divNat (.scaleInt 3 (.sq (.var 0))) 4)
             (.divNat (.mul (.var 0) (.var 1)) 2))
       (.divNat (.sq (.var 1)) 2)

/-- `Expr` encoding `pendulumVdot(x₀, x₁)` in grouped form:
`-(x₀/2 + x₁) * sin(x₀) - x₀²/4 + (1/2) x₀ x₁ - x₁²/2`. -/
def pendVdotExpr : Expr :=
  .add (.add (.add (.neg (.mul (.add (.divNat (.var 0) 2) (.var 1)) (.sin (.var 0))))
                   (.neg (.divNat (.sq (.var 0)) 4)))
             (.divNat (.mul (.var 0) (.var 1)) 2))
       (.neg (.divNat (.sq (.var 1)) 2))

lemma pendVExpr_eval (x : ℕ → ℝ) :
    evalReal pendVExpr x = pendulumV (x 0) (x 1) := by
  simp only [pendVExpr, evalReal, pendulumV]
  norm_num
  ring

lemma pendVdotExpr_eval (x : ℕ → ℝ) :
    evalReal pendVdotExpr x = pendulumVdot (x 0) (x 1) := by
  simp only [pendVdotExpr, evalReal, pendulumVdot, pendulumGradV1, pendulumGradV2, pendulumF1, pendulumF2]
  norm_num
  ring

/-- Binary precision for Benchmark 1 certificates (`2^(-16)`). -/
def pendPrec : ℕ := 16

/-- Four closed strips covering `[-3, 3]² \ (-1/16, 1/16)²` at precision 16 (`3 * 2^16 = 196608`, `2^16 / 16 = 4096`). -/
def pendBoxRight : Box := [⟨4096, 196608, 16⟩, ⟨-196608, 196608, 16⟩]
def pendBoxLeft  : Box := [⟨-196608, -4096, 16⟩, ⟨-196608, 196608, 16⟩]
def pendBoxTop   : Box := [⟨-4096, 4096, 16⟩, ⟨4096, 196608, 16⟩]
def pendBoxBot   : Box := [⟨-4096, 4096, 16⟩, ⟨-196608, -4096, 16⟩]

lemma check_pendV_Right : checkBoxTree pendPrec pendVExpr pendVTreeRight pendBoxRight = true := by
  decide

lemma check_pendV_Left : checkBoxTree pendPrec pendVExpr pendVTreeLeft pendBoxLeft = true := by
  decide

lemma check_pendV_Top : checkBoxTree pendPrec pendVExpr pendVTreeTop pendBoxTop = true := by
  decide

lemma check_pendV_Bot : checkBoxTree pendPrec pendVExpr pendVTreeBot pendBoxBot = true := by
  decide

lemma check_pendVdot_Right :
    checkBoxTreeExprNeg pendPrec pendVdotExpr pendVdotTreeRight pendBoxRight = true := by
  decide

lemma check_pendVdot_Left :
    checkBoxTreeExprNeg pendPrec pendVdotExpr pendVdotTreeLeft pendBoxLeft = true := by
  decide

lemma check_pendVdot_Top :
    checkBoxTreeExprNeg pendPrec pendVdotExpr pendVdotTreeTop pendBoxTop = true := by
  decide

lemma check_pendVdot_Bot :
    checkBoxTreeExprNeg pendPrec pendVdotExpr pendVdotTreeBot pendBoxBot = true := by
  decide

/-- Helper embedding `(x₁, x₂)` into `ℕ → ℝ`. -/
def vec2 (x₁ x₂ : ℝ) : ℕ → ℝ
  | 0 => x₁
  | 1 => x₂
  | _ => 0

lemma box2_mem {x₁ x₂ : ℝ} {I₁ I₂ : DInt}
    (h1 : I₁.mem x₁) (h2 : I₂.mem x₂) : Box.mem (vec2 x₁ x₂) [I₁, I₂] := by
  intro i hi
  match i with
  | 0 => exact h1
  | 1 => exact h2
  | i + 2 => simp at hi

/-- **Benchmark 1 (Certified Nonlinear Pendulum Lyapunov Stability):**
For EVERY continuous state `(x₁, x₂) ∈ [-3, 3]² \ (-1/16, 1/16)²`,
both `V(x₁, x₂) > 0` and the exact nonlinear Lie derivative `∇V(x) · f(x) < 0` strictly! -/
theorem pendulum_lyapunov_certified (x₁ x₂ : ℝ) (h : PendulumROA x₁ x₂) :
    0 < pendulumV x₁ x₂ ∧ pendulumVdot x₁ x₂ < 0 := by
  obtain ⟨hx1, hx2, hmax⟩ := h
  have hx1' := abs_le.mp hx1
  have hx2' := abs_le.mp hx2
  have hmem_x2_full : (⟨-196608, 196608, 16⟩ : DInt).mem x₂ := by
    unfold DInt.mem; constructor <;> norm_num <;> linarith
  by_cases h1 : (1 / 16 : ℝ) ≤ |x₁|
  · rcases le_or_gt 0 x₁ with hpos | hneg
    · rw [abs_of_nonneg hpos] at h1
      have hm : Box.mem (vec2 x₁ x₂) pendBoxRight :=
        box2_mem (by unfold DInt.mem; constructor <;> norm_num <;> linarith) hmem_x2_full
      have hv := evalBoxTree_sound pendPrec pendVExpr pendVTreeRight pendBoxRight
        check_pendV_Right (vec2 x₁ x₂) hm
      have hvd := evalBoxTreeNeg_sound pendPrec pendVdotExpr pendVdotTreeRight pendBoxRight
        check_pendVdot_Right (vec2 x₁ x₂) hm
      rw [pendVExpr_eval] at hv
      rw [pendVdotExpr_eval] at hvd
      exact ⟨hv, hvd⟩
    · rw [abs_of_neg hneg] at h1
      have hm : Box.mem (vec2 x₁ x₂) pendBoxLeft :=
        box2_mem (by unfold DInt.mem; constructor <;> norm_num <;> linarith) hmem_x2_full
      have hv := evalBoxTree_sound pendPrec pendVExpr pendVTreeLeft pendBoxLeft
        check_pendV_Left (vec2 x₁ x₂) hm
      have hvd := evalBoxTreeNeg_sound pendPrec pendVdotExpr pendVdotTreeLeft pendBoxLeft
        check_pendVdot_Left (vec2 x₁ x₂) hm
      rw [pendVExpr_eval] at hv
      rw [pendVdotExpr_eval] at hvd
      exact ⟨hv, hvd⟩
  · have h1le : |x₁| ≤ (1 / 16 : ℝ) := le_of_not_ge h1
    have h1le' := abs_le.mp h1le
    have h2 : (1 / 16 : ℝ) ≤ |x₂| := by
      rcases le_max_iff.mp hmax with hcontra | hok
      · linarith
      · exact hok
    have hmem_x1_mid : (⟨-4096, 4096, 16⟩ : DInt).mem x₁ := by
      unfold DInt.mem; constructor <;> norm_num <;> linarith
    rcases le_or_gt 0 x₂ with hpos | hneg
    · rw [abs_of_nonneg hpos] at h2
      have hm : Box.mem (vec2 x₁ x₂) pendBoxTop :=
        box2_mem hmem_x1_mid (by unfold DInt.mem; constructor <;> norm_num <;> linarith)
      have hv := evalBoxTree_sound pendPrec pendVExpr pendVTreeTop pendBoxTop
        check_pendV_Top (vec2 x₁ x₂) hm
      have hvd := evalBoxTreeNeg_sound pendPrec pendVdotExpr pendVdotTreeTop pendBoxTop
        check_pendVdot_Top (vec2 x₁ x₂) hm
      rw [pendVExpr_eval] at hv
      rw [pendVdotExpr_eval] at hvd
      exact ⟨hv, hvd⟩
    · rw [abs_of_neg hneg] at h2
      have hm : Box.mem (vec2 x₁ x₂) pendBoxBot :=
        box2_mem hmem_x1_mid (by unfold DInt.mem; constructor <;> norm_num <;> linarith)
      have hv := evalBoxTree_sound pendPrec pendVExpr pendVTreeBot pendBoxBot
        check_pendV_Bot (vec2 x₁ x₂) hm
      have hvd := evalBoxTreeNeg_sound pendPrec pendVdotExpr pendVdotTreeBot pendBoxBot
        check_pendVdot_Bot (vec2 x₁ x₂) hm
      rw [pendVExpr_eval] at hv
      rw [pendVdotExpr_eval] at hvd
      exact ⟨hv, hvd⟩

/-- Exact ODE chain rule: along any differentiable trajectory `(x₁(t), x₂(t))` of the
nonlinear damped pendulum, `d/dt V(x₁(t), x₂(t)) = pendulumVdot (x₁ t) (x₂ t)`, which is
strictly negative throughout `PendulumROA`. -/
theorem pendulum_trajectory_lyapunov_decreasing
    {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (hd1 : HasDerivAt x₁ (pendulumF1 (x₁ t) (x₂ t)) t)
    (hd2 : HasDerivAt x₂ (pendulumF2 (x₁ t) (x₂ t)) t)
    (hroa : PendulumROA (x₁ t) (x₂ t)) :
    HasDerivAt (fun s => pendulumV (x₁ s) (x₂ s)) (pendulumVdot (x₁ t) (x₂ t)) t ∧
    0 < pendulumV (x₁ t) (x₂ t) ∧ pendulumVdot (x₁ t) (x₂ t) < 0 := by
  have hcert := pendulum_lyapunov_certified (x₁ t) (x₂ t) hroa
  refine ⟨?_, hcert.1, hcert.2⟩
  have h1 : HasDerivAt (fun s => (3 / 4 : ℝ) * (x₁ s) ^ 2)
      ((3 / 2 : ℝ) * x₁ t * pendulumF1 (x₁ t) (x₂ t)) t := by
    convert (hd1.pow 2).const_mul (3 / 4 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun s => (1 / 2 : ℝ) * x₁ s * x₂ s)
      ((1 / 2 : ℝ) * (pendulumF1 (x₁ t) (x₂ t) * x₂ t + x₁ t * pendulumF2 (x₁ t) (x₂ t))) t := by
    have hm := (hd1.const_mul (1 / 2 : ℝ)).fun_mul hd2
    convert hm using 1; ring
  have h3 : HasDerivAt (fun s => (1 / 2 : ℝ) * (x₂ s) ^ 2)
      (x₂ t * pendulumF2 (x₁ t) (x₂ t)) t := by
    have hp := (hd2.pow 2).const_mul (1 / 2 : ℝ)
    convert hp using 1; ring
  have htot := (h1.fun_add h2).fun_add h3
  change HasDerivAt (fun s => (3 / 4 : ℝ) * (x₁ s) ^ 2 + (1 / 2 : ℝ) * x₁ s * x₂ s +
      (1 / 2 : ℝ) * (x₂ s) ^ 2) (pendulumVdot (x₁ t) (x₂ t)) t
  convert htot using 1
  unfold pendulumVdot pendulumGradV1 pendulumGradV2
  ring

/-! ### Benchmark 2: Autonomous Vehicle 4D ACC Control Barrier Function (`CBF`) -/

/-- Stopping-distance Control Barrier Function `h(d, v_e) = d - (3/2) v_e - v_e² / (2 * 4)`. -/
noncomputable def accBarrier (d ve : ℝ) : ℝ :=
  d - (3 / 2 : ℝ) * ve - ve ^ 2 / (2 * 4)

/-- ACC headway gap dynamics `d' = v_l - v_e`. -/
def accF_d (vl ve : ℝ) : ℝ := vl - ve

/-- ACC ego velocity dynamics with nonlinear aerodynamic drag and downhill grade `10 sin(θ)`:
`v_e' = u - (1/10 + v_e/200 + v_e²/2000) + 10 * sin(θ)`. -/
noncomputable def accF_ve (ve θ u : ℝ) : ℝ :=
  u - (1 / 10 + ve / 200 + ve ^ 2 / 2000) + 10 * Real.sin θ

/-- Exact Lie derivative `∇h(d, v_e) · f(d, v_e, v_l, θ, u)` of the ACC barrier. -/
noncomputable def accLfH (ve vl θ u : ℝ) : ℝ :=
  accF_d vl ve + (-(3 / 2 : ℝ) - ve / 4) * accF_ve ve θ u

/-- 4D continuous safe operating envelope for ACC:
`d ∈ [0, 200]`, `v_e ∈ [0, 35]`, `v_l ∈ [0, 35]`, `|θ| <= 1/10`, and `h(d, v_e) >= 0`. -/
def ACCSafeEnvelope (d ve vl θ : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 200 ∧ 0 ≤ ve ∧ ve ≤ 35 ∧ 0 ≤ vl ∧ vl ≤ 35 ∧
  |θ| ≤ (1 / 10 : ℝ) ∧ 0 ≤ accBarrier d ve

/-- Concrete non-degenerate witness for `ACCSafeEnvelope`. -/
theorem accSafeEnvelope_witness : ACCSafeEnvelope 100 20 18 (1 / 20) := by
  unfold ACCSafeEnvelope accBarrier
  norm_num

/-- `Expr` encoding `accLfH` at braking control `u = -5` over `[d, v_e, v_l, θ]`. -/
def accLfHExpr : Expr :=
  let ve := Expr.var 1
  let vl := Expr.var 2
  let th := Expr.var 3
  let u := Expr.constInt (-5)
  let drag := Expr.add (Expr.add (Expr.constRat 1 10) (Expr.divNat ve 200))
                       (Expr.divNat (Expr.sq ve) 2000)
  let grade := Expr.scaleInt 10 (Expr.sin th)
  let f_d := Expr.sub vl ve
  let f_ve := Expr.add (Expr.sub u drag) grade
  let dh_dve := Expr.sub (Expr.constRat (-3) 2) (Expr.divNat ve 4)
  Expr.add f_d (Expr.mul dh_dve f_ve)

lemma accLfHExpr_eval (x : ℕ → ℝ) :
    evalReal accLfHExpr x = accLfH (x 1) (x 2) (x 3) (-5) := by
  simp only [accLfHExpr, evalReal, accLfH, accF_d, accF_ve]
  norm_num

/-- 4D outward dyadic bounding box for `[0, 200] x [0, 35] x [0, 35] x [-1/10, 1/10]` at precision 16.
Note `6554 / 65536 = 0.100006... > 1/10`. -/
def accBox : Box :=
  [⟨0, 200 * 65536, 16⟩, ⟨0, 35 * 65536, 16⟩, ⟨0, 35 * 65536, 16⟩, ⟨-6554, 6554, 16⟩]

lemma check_acc_cbf : checkBoxTree 16 accLfHExpr accCbfTree accBox = true := by
  decide

/-- Helper embedding `(d, v_e, v_l, θ)` into `ℕ → ℝ`. -/
def vec4 (x0 x1 x2 x3 : ℝ) : ℕ → ℝ
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ => 0

lemma box4_mem {x0 x1 x2 x3 : ℝ} {I0 I1 I2 I3 : DInt}
    (h0 : I0.mem x0) (h1 : I1.mem x1) (h2 : I2.mem x2) (h3 : I3.mem x3) :
    Box.mem (vec4 x0 x1 x2 x3) [I0, I1, I2, I3] := by
  intro i hi
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | i + 4 => simp at hi

/-- **Benchmark 2 (Certified 4D Autonomous Vehicle ACC Control Barrier Function):**
For EVERY continuous state `(d, v_e, v_l, θ)` in the 4D safe operating envelope
`[0, 200] x [0, 35] x [0, 35] x [-1/10, 1/10]` with `h(d, v_e) >= 0`, there exists a bounded
safe braking input `u ∈ [-6, 3]` satisfying the continuous-time CBF inequality
`∇h(x) · f(x, u) + (1/2) * h(x) >= 0`! -/
theorem acc_cbf_admissible (d ve vl θ : ℝ) (h : ACCSafeEnvelope d ve vl θ) :
    ∃ u : ℝ, -6 ≤ u ∧ u ≤ 3 ∧ 0 ≤ accLfH ve vl θ u + (1 / 2 : ℝ) * accBarrier d ve := by
  obtain ⟨hd0, hd200, hve0, hve35, hvl0, hvl35, hth, hbar⟩ := h
  have hth' := abs_le.mp hth
  have hmem : Box.mem (vec4 d ve vl θ) accBox := by
    refine box4_mem ?_ ?_ ?_ ?_
    · unfold DInt.mem; constructor <;> norm_num <;> linarith
    · unfold DInt.mem; constructor <;> norm_num <;> linarith
    · unfold DInt.mem; constructor <;> norm_num <;> linarith
    · unfold DInt.mem; constructor <;> norm_num <;> linarith
  have hpos := evalBoxTree_sound 16 accLfHExpr accCbfTree accBox check_acc_cbf (vec4 d ve vl θ) hmem
  rw [accLfHExpr_eval] at hpos
  simp only [vec4] at hpos
  refine ⟨-5, by norm_num, by norm_num, ?_⟩
  linarith

/-- **Continuous-Time CBF Forward-Invariance Theorem (Nagumo / Integrating Factor):**
If `h(0) >= 0` and along a trajectory `h'(t) + α * h(t) >= 0` for all `t >= 0`,
then `h(t) >= h(0) * exp(-α * t) >= 0` for ALL `t >= 0`! -/
theorem cbf_forward_invariance {h h' : ℝ → ℝ} (α : ℝ)
    (h0 : 0 ≤ h 0)
    (hd : ∀ t, HasDerivAt h (h' t) t)
    (hcbf : ∀ t ≥ 0, 0 ≤ h' t + α * h t) :
    ∀ t ≥ 0, h 0 * Real.exp (-α * t) ≤ h t ∧ 0 ≤ h t := by
  let g : ℝ → ℝ := fun s => Real.exp (α * s) * h s
  have hgd : ∀ s, HasDerivAt g (Real.exp (α * s) * (h' s + α * h s)) s := by
    intro s
    have hexp : HasDerivAt (fun t => Real.exp (α * t)) (Real.exp (α * s) * α) s := by
      have hlin : HasDerivAt (fun t => α * t) α s := by
        simpa using (hasDerivAt_id' s).const_mul α
      simpa using hlin.exp
    convert hexp.mul (hd s) using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hgd s).continuousAt.continuousWithinAt)
      (fun s _ => (hgd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hgd s).deriv]
        exact mul_nonneg (Real.exp_pos _).le (hcbf s hs.le))
  intro t ht
  have hle := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hbound : h 0 * Real.exp (-α * t) ≤ h t := by
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-α * t)).le
    have hcancel : Real.exp (α * t) * h t * Real.exp (-α * t) = h t := by
      calc
        Real.exp (α * t) * h t * Real.exp (-α * t)
            = (Real.exp (α * t) * Real.exp (-α * t)) * h t := by ring
        _ = Real.exp (α * t + -α * t) * h t := by rw [← Real.exp_add]
        _ = h t := by simp
    rwa [hcancel] at hmul
  exact ⟨hbound, (mul_nonneg h0 (Real.exp_pos _).le).trans hbound⟩

/-- **End-to-End ACC Collision Avoidance Over All Future Time `t >= 0`:**
Along any differentiable closed-loop ACC trajectory starting in the safe set `h(d(0), v_e(0)) >= 0`
and applying a CBF-safe control input `u(t)`, the headway gap strictly respects the full
braking distance `d(t) >= (3/2) v_e(t) + v_e(t)² / 8` for ALL `t >= 0`. -/
theorem acc_collision_avoidance_all_time
    {d ve vl θ u : ℝ → ℝ}
    (hinit : 0 ≤ accBarrier (d 0) (ve 0))
    (hd_d : ∀ t, HasDerivAt d (accF_d (vl t) (ve t)) t)
    (hd_ve : ∀ t, HasDerivAt ve (accF_ve (ve t) (θ t) (u t)) t)
    (hcbf : ∀ t ≥ 0, 0 ≤ accLfH (ve t) (vl t) (θ t) (u t) + (1 / 2 : ℝ) * accBarrier (d t) (ve t)) :
    ∀ t ≥ 0, (3 / 2 : ℝ) * ve t + (ve t) ^ 2 / 8 ≤ d t := by
  have hd_bar : ∀ t, HasDerivAt (fun s => accBarrier (d s) (ve s))
      (accLfH (ve t) (vl t) (θ t) (u t)) t := by
    intro t
    have h1 := hd_d t
    have h2 : HasDerivAt (fun s => (3 / 2 : ℝ) * ve s) ((3 / 2 : ℝ) * accF_ve (ve t) (θ t) (u t)) t :=
      (hd_ve t).const_mul (3 / 2 : ℝ)
    have h3 : HasDerivAt (fun s => (ve s) ^ 2 / (2 * 4 : ℝ))
        (2 * (ve t) ^ (2 - 1) * accF_ve (ve t) (θ t) (u t) / (2 * 4 : ℝ)) t :=
      ((hd_ve t).pow 2).div_const (2 * 4 : ℝ)
    change HasDerivAt (fun s => d s - (3 / 2 : ℝ) * ve s - (ve s) ^ 2 / (2 * 4 : ℝ))
      (accLfH (ve t) (vl t) (θ t) (u t)) t
    convert (h1.fun_sub h2).fun_sub h3 using 1
    unfold accLfH
    ring
  intro t ht
  have hinv := (cbf_forward_invariance (1 / 2 : ℝ) hinit hd_bar hcbf t ht).2
  unfold accBarrier at hinv
  linarith

end DyadCert.NonlinearControl
