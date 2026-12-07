module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import DyadCert.NeuralSafetyCore
public import DyadCert.NeuralSafetyData

import Mathlib.Tactic.NormNum

/-!
# DyadCert.NeuralSafety: Benchmark 3 (Certified Neural-Network `L_inf` Safety)

Kernel-verifies exact `L_inf` robustness and safety margins on TWO genuine SGD-trained
3-layer neural networks over `ℝ` (ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`):
- **Benchmark 3a (`reluNet`, `6 -> 20 -> 16 -> 2`, 510 parameters, 98.0% train acc):**
  At perturbation radius `eps = 5/16 = 0.3125`, naive IBP fails (`checkIBPMargin = false`,
  lower bound `-1.9516`), while Symbolic Forward-CROWN (`AffineForm`) kernel-proves
  `evalNN reluNet x 0 - evalNN reluNet x 1 > 1/2` (and `> 0`) for EVERY continuous
  `x ∈ ℝ⁶` with `‖x - x0‖_∞ <= 5/16`.
- **Benchmark 3b (`tanhNet`, `4 -> 16 -> 12 -> 2`, 310 parameters, 97.9% train acc, smooth `Real.tanh`):**
  At perturbation radius `eps = 9/32 = 0.28125`, naive IBP fails (`checkIBPMargin = false`,
  lower bound `-0.1931`), while Symbolic Forward-CROWN + verified `DInt.tanh` + MVT slope
  relaxation kernel-proves `evalNN tanhNet x 0 - evalNN tanhNet x 1 > 1/16` (and `> 0`) for
  EVERY continuous `x ∈ ℝ⁴` with `‖x - x0‖_∞ <= 9/32`.
-/

@[expose] public section

namespace DyadCert.NeuralSafety

/-- Concrete non-degenerate witness for `ListAffineMem`. -/
theorem listAffineMem_witness :
    ListAffineMem [(1 / 2 : ℝ)] [(5 / 8 : ℝ)] [⟨8, [4], 1, 4⟩] := by
  refine ⟨rfl, fun i hi => ?_⟩
  match i with
  | 0 => simp [AffineForm.mem, evalGensReal]; norm_num
  | i + 1 => simp at hi

/-- Pure-kernel demonstration that naive IBP FAILS on `reluNet` at `eps = 5/16`. -/
theorem relu_ibp_fails : checkIBPMargin 16 reluNet reluX0 reluEps 0 = false := by
  decide

/-- Pure-kernel Symbolic Forward-CROWN check certifying margin `> 1/2` (`32768 / 2^16`)
on the 3-layer `6 -> 20 -> 16 -> 2` ReLU network across `‖x - x0‖_∞ <= 5/16`. -/
lemma check_relu_crown : checkSafetyMargin 16 reluNet reluX0 reluEps 32768 = true := by
  decide

/-- **Benchmark 3a (Certified 3-Layer ReLU Collision-Avoidance Neural Network):**
For EVERY continuous input `x : Fin 6 → ℝ` in the 6D `L_inf` ball `‖x - x0‖_∞ <= 5/16`,
the exact real `6 -> 20 -> 16 -> 2` ReLU network strictly selects the safe maneuver
with certified margin `evalNN reluNet x 0 - evalNN reluNet x 1 > 1/2`. -/
theorem relu_collision_avoidance_certified :
    ∀ (x : Fin 6 → ℝ),
      (∀ i : Fin 6,
        |x i - ((reluX0.getD i.1 0 : ℤ) : ℝ) / (2 : ℝ) ^ 16| ≤ (5 / 16 : ℝ)) →
      (1 / 2 : ℝ) <
        evalNN reluNet (m := 2) x ⟨0, by decide⟩ - evalNN reluNet (m := 2) x ⟨1, by decide⟩ := by
  intro x hx
  have hbound := crownVerify_sound 16 reluNet (n := 6) (m := 2) (by decide)
    reluX0 reluEps 32768 rfl (by decide) check_relu_crown x (fun i => by
      have h := hx i
      have heps : (reluEps : ℝ) / (2 : ℝ) ^ 16 = (5 / 16 : ℝ) := by unfold reluEps; norm_num
      rwa [heps])
  have hm : (32768 : ℝ) / (2 : ℝ) ^ 16 = (1 / 2 : ℝ) := by norm_num
  simpa [hm] using hbound

set_option maxRecDepth 8192 in
/-- Pure-kernel demonstration that naive IBP FAILS on `tanhNet` at `eps = 9/32`. -/
theorem tanh_ibp_fails : checkIBPMargin 16 tanhNet tanhX0 tanhEps 0 = false := by
  decide

set_option maxRecDepth 8192 in
/-- Pure-kernel Symbolic Forward-CROWN + `DInt.tanh` check certifying margin `> 1/16`
(`4096 / 2^16`) on the 3-layer `4 -> 16 -> 12 -> 2` smooth `Real.tanh` network
across `‖x - x0‖_∞ <= 9/32`. -/
lemma check_tanh_crown : checkSafetyMargin 16 tanhNet tanhX0 tanhEps 4096 = true := by
  decide

/-- **Benchmark 3b (Certified 3-Layer Smooth `Real.tanh` Attitude-Control Neural Network):**
For EVERY continuous input `x : Fin 4 → ℝ` in the 4D `L_inf` ball `‖x - x0‖_∞ <= 9/32`,
the exact real `4 -> 16 -> 12 -> 2` smooth `Real.tanh` network strictly certifies
`evalNN tanhNet x 0 - evalNN tanhNet x 1 > 1/16`. -/
theorem tanh_attitude_policy_certified :
    ∀ (x : Fin 4 → ℝ),
      (∀ i : Fin 4,
        |x i - ((tanhX0.getD i.1 0 : ℤ) : ℝ) / (2 : ℝ) ^ 16| ≤ (9 / 32 : ℝ)) →
      (1 / 16 : ℝ) <
        evalNN tanhNet (m := 2) x ⟨0, by decide⟩ - evalNN tanhNet (m := 2) x ⟨1, by decide⟩ := by
  intro x hx
  have hbound := crownVerify_sound 16 tanhNet (n := 4) (m := 2) (by decide)
    tanhX0 tanhEps 4096 rfl (by decide) check_tanh_crown x (fun i => by
      have h := hx i
      have heps : (tanhEps : ℝ) / (2 : ℝ) ^ 16 = (9 / 32 : ℝ) := by unfold tanhEps; norm_num
      rwa [heps])
  have hm : (4096 : ℝ) / (2 : ℝ) ^ 16 = (1 / 16 : ℝ) := by norm_num
  simpa [hm] using hbound

end DyadCert.NeuralSafety
