module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import DyadCert.MIPCertCore
public import DyadCert.MIPCertData

/-!
# DyadCert.MIPCert: Benchmark 4 (Zero-Trust Global Optimality of a 28-Variable 0-1 Dispatch MIP)

Machine-checks exact global optimality of a 28-variable, 5-constraint 0-1 Clean-Energy Grid
Dispatch / Multidimensional Knapsack MIP (`2^28 = 268,435,456` binary schedules; root LP
relaxation `614.20`, exact global integer optimum `z* = 599`, integrality gap `15.20`;
303 internal branches, 304 leaves = 301 LP-dual + 3 Farkas-infeasible leaves) in Lean 4's
pure kernel with ZERO trust in any floating-point solver.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace DyadCert.MIPCert

/-- Pure-kernel check of the 304-leaf exact Branch-and-Bound + LP-Dual / Farkas certificate
for the 28-variable, 5-constraint Clean-Energy Grid Dispatch 0-1 MIP. -/
theorem check_dispatch_mip :
    checkMIPCert dispatchA dispatchB dispatchC dispatchXStar dispatchTree = true := by
  decide

/-- Objective value of `dispatchXStar` equals exact integer `599`. -/
theorem dispatchXStar_obj : dotInt dispatchC dispatchXStar = 599 := by
  decide

/-- **Benchmark 4 (Zero-Trust Global Optimality over `2^28 = 268,435,456` Binary Schedules):**
`dispatchXStar` is a valid binary feasible schedule achieving value `599`, and EVERY binary
feasible schedule `x ∈ {0, 1}^28` satisfying `dispatchA x <= dispatchB` has objective value
`dispatchC^T x <= 599`. -/
theorem dispatch_mip_global_optimal :
    IsBinary 28 dispatchXStar ∧
    IsFeasible dispatchA dispatchB dispatchXStar ∧
    ∀ x : List Int, IsBinary 28 x → IsFeasible dispatchA dispatchB x →
      dotInt dispatchC x ≤ 599 := by
  have h := checkMIPCert_sound dispatchA dispatchB dispatchC dispatchXStar dispatchTree
    check_dispatch_mip
  have hlen : dispatchC.length = 28 := by decide
  rw [hlen, dispatchXStar_obj] at h
  exact h

/-- Canonical `Fin 28 → Bool` statement of Benchmark 4 global optimality:
for EVERY boolean vector `x : Fin 28 → Bool`, if `x` satisfies all 5 grid constraints,
then its total dispatch value is at most `599`. -/
theorem dispatch_mip_global_optimal_fin (x : Fin 28 → Bool)
    (hfeas : IsFeasible dispatchA dispatchB (boolVecToList x)) :
    dotInt dispatchC (boolVecToList x) ≤ 599 :=
  dispatch_mip_global_optimal.2.2 (boolVecToList x) (boolVecToList_isBinary x) hfeas

end DyadCert.MIPCert
