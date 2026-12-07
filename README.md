# DyadCert: Zero-Trust Pure-Kernel Safety & Optimization Certification in Lean 4

`DyadCert` is a pure-kernel Lean 4.36.0 certification library (`5,042` LOC across 13 Lean modules + `1,361` LOC across 3 zero-dependency Python 3.14 certificate synthesizers) that eliminates floating-point and compiler trust across five engineering domains:

1. **Nonlinear Control (Lyapunov Stability):** Damped pendulum (`Real.sin`, `+-172` deg) over `[-3, 3]^2 \ (-1/16, 1/16)^2`, linked to Mathlib ODE derivatives (`pendulum_lyapunov_certified`, `pendulum_trajectory_lyapunov_decreasing`).
2. **4D Autonomous Vehicle Control Barrier Function (CBF):** Quadratic aerodynamic drag + `10 * sin(theta)` road grade + arbitrary time-varying control `u(t)` all-time collision avoidance (`acc_cbf_admissible`, `cbf_forward_invariance`, `acc_collision_avoidance_all_time`).
3. **Trained Multi-Layer `ReLU` & Smooth `Real.tanh` Neural-Network `L_inf` Safety:** Pure-kernel Symbolic Forward-CROWN (`AffineForm` zonotope + MVT derivative-slope `Real.tanh` relaxation) certifying continuous `L_inf` balls where naive Interval Bound Propagation (IBP) is kernel-proved to fail (`relu_ibp_fails`, `relu_collision_avoidance_certified`, `tanh_ibp_fails`, `tanh_attitude_policy_certified`).
4. **Zero-Float Exact 28-Variable 0-1 MIP Optimality:** Global optimality `z* = 599` over all `2^28 = 268,435,456` binary schedules of a 5-constraint Clean-Energy Grid Dispatch MIP with a tight 32% CO2 cap (`dispatch_mip_global_optimal`, `dispatch_mip_global_optimal_fin`), with zero Mathlib `ℝ` / analysis dependency.
5. **144-Bit High-Precision TFHE-64/128 Bootstrapping Noise Safety:** Pure-kernel 144-bit `DInt.exp (-90) < 2^(-129)` tail certifier proving exact `< 2^(-128)` failure probability under CGGI19 Theorem 4.13 at 199.4-bit Core-SVP parameters (`N = 4096, k = 2, nLWE = 900, sigmaBSK = 2^(-126)`), contrasted against formal `f64x2` (`c_fft = 0.53`, phase factor `1 + k * N / 2 = 4097`) margin violations.

## Core Design & Soundness Guarantees

- **Decoupled Zero-Trust Architecture:** Untrusted standard-library Python 3.14 scripts synthesize compact integer certificates (`0.3 KB` to `15.4 KB`), and Lean 4.36.0 checks them strictly inside the trusted kernel via `decide`.
- **Zero Shortcuts:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide` (`Lean.ofReduceBool`), `0` `unsafe`, `0` `implemented_by`, `0` `maxHeartbeats` overrides, and `0` warnings under `warningAsError = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Strictly Standard Axioms:** All 22 headline theorems (plus 9 core soundness theorems) depend strictly on `[propext, Classical.choice, Quot.sound]` (with `relu_ibp_fails` and `tanh_ibp_fails` depending solely on `[propext]`).
- **Transparent Recursion Option Note:** Exactly 3 pure-kernel `decide` lemmas (`DyadCert/NeuralSafety.lean` lines 71 and 76; `DyadCert/TFHENoise.lean` line 40) set `set_option maxRecDepth 8192 in` solely for kernel recursion stack depth (zero soundness impact).
- **Non-Vacuity Witnesses:** All 13 public `Prop` predicates (`DInt.valid`, `DInt.mem`, `Box.mem`, `PendulumROA`, `ACCSafeEnvelope`, `ListDIntMem`, `UnitNoise`, `AffineForm.mem`, `ListAffineMem`, `IsBinary`, `IsFeasible`, `InBox`, `TFHENoiseSafe`) carry machine-checked concrete non-degenerate witness theorems.

## End-to-End Benchmarks (Lean 4.36.0, Apple Silicon)

Clean from-scratch build (`rm -rf .lake/build && lake build`): **`24.23 s`** wall-clock (`0` errors, `0` warnings). Cumulative pure-kernel type-checking time across all six benchmarks: **`11.9 s`**.

| Benchmark | Certified Mathematical Property & Scale | Python Synth | Cert Size | `decide` Tactic | Kernel Check | Combined |
| :-- | :-- | --: | --: | --: | --: | --: |
| 1. Pendulum Lyapunov | `V > 0`, `grad V . f < 0` on `[-3, 3]^2 \ (-1/16, 1/16)^2` (`Real.sin`, 428 leaves: 130 `V` + 298 `Vdot`) | `12.30 ms` | `9.3 KB` | `8.23 s` | `5.84 s` | `14.07 s` |
| 2. 4D ACC CBF | `∃ u ∈ [-6, 3], L_f h + (1/2) h >= 0` on `[0,200] x [0,35]^2 x [-0.1,0.1]` (7 leaves; naive 1-box fails at `[-28.9254, +106.1122]`) + all-time invariance | `0.23 ms` | `0.3 KB` | `98.3 ms` | `102 ms` | `0.20 s` |
| 3a. `ReLU` NN | `6->20->16->2` (510 params, 98.0% acc), `eps = 5/16`: IBP fails (`-1.9516`), CROWN certifies `> 1/2` | `1,818 ms` | `3.1 KB` | `485 ms` | `592 ms` | `1.08 s` |
| 3b. `tanh` NN | `4->16->12->2` (310 params, 97.9% acc, `Real.tanh`), `eps = 9/32`: IBP fails (`-0.1931`), CROWN certifies `> 1/16` | `1,187 ms` | `1.8 KB` | `2.40 s` | `1.84 s` | `4.24 s` |
| 4. 28-Var 0-1 MIP | Exact `z* = 599` over `2^28 = 268,435,456` schedules, 5 constraints (root LP `614.20`, gap `15.20`; 303 branches, 301 dual + 3 Farkas leaves) | `248.24 ms` | `15.4 KB` | `5.40 s` | `3.49 s` | `8.89 s` |
| 5. TFHE-64/128 | 144-bit `DInt.exp (-90) < 2^(-129)` certifying `< 2^(-128)` failure for TFHE-64 & 199.4-bit Core-SVP TFHE-128 (`k=2, N=4096, nLWE=900, ell=1 p=48 & ell=2 p=64`) | direct | `0.0 KB` | `47.4 ms` | `36.4 ms` | `0.08 s` |

### TFHE-128 Cross-Pollination & Honest Scope Notes

At 199.4-bit Core-SVP parameters `(N = 4096, k = 2, nLWE = 900, sigma_BSK = 2^(-126))`, `DyadCert/TFHENoise.lean` certifies `< 2^(-128)` PBS failure for zero-FFT-noise arithmetic at `p = 48, ell = 1, B_g = 2^63` (`tau^2 / var = 218.44 >= 180`) and `p = 64, ell = 2, B_g = 2^42` (`tau^2 / var = 127,821.95 >= 180`), while formally proving that accurate exact-twiddle `f64x2` (`c_fft = 0.53`, 106-bit, phase factor `1 + k * N / 2 = 4097`) violates both margins by `12.91` (`8.20e12x`) and `10.20` (`1.60e10x`) orders of magnitude. In the companion `PM1` implementation, cutting `ell: 2 -> 1` (`p = 48`) and `ell: 4 -> 2` (`p = 64`) delivers `1.15x` to `1.33x` (`p = 48`) and `1.28x` to `1.38x` (`p = 64`) uncontended P-core DRAM-streaming speedups over fair NEON `f64x2` (and `1.28x` to `1.46x` over 4-prime Harvey NTT) with `2.0x` smaller serialized BSK, at the explicit memory trade-off of `2.0x` larger pre-transformed Fourier BSK RAM; `PM1.split_limb16_guard_bound` formally certifies the exact integer magnitude bound `L * N * 2^30 <= 2^45`, whereas IEEE-754 floating-point FFT exactness of the 8-limb implementation is empirically verified with zero bit errors through `L <= 32`.

## Repository Layout

| File | LOC | Description |
| :-- | --: | :-- |
| `DyadCert/Interval.lean` | `772` | Outward-rounded `DInt` (`fdiv`, `cdiv`, `pow2Z`, ring/lattice/division ops) over `ℝ`. |
| `DyadCert/Transcendental.lean` | `1,150` | Unconditional arbitrary-precision `exp`, `sigmoid`, `tanh`, `sin`, `cos`. |
| `DyadCert/Core.lean` | `472` | Re-exports, 21-constructor `Expr` AST, `evalDInt_sound`, zero-seam `BoxTree` checkers. |
| `DyadCert/NonlinearControl.lean` | `413` | Benchmarks 1 & 2: pendulum Lyapunov, 4D ACC CBF, Mathlib ODE forward invariance. |
| `DyadCert/NonlinearControlCerts.lean` | `33` | Auto-generated `BoxTree` certificates (`9,647` bytes). |
| `DyadCert/NeuralSafetyCore.lean` | `1,395` | Real NN semantics, IBP, Symbolic Forward-CROWN (`AffineForm`), `ReLU` & `Real.tanh`. |
| `DyadCert/NeuralSafetyData.lean` | `35` | Quantized dyadic weights of SGD-trained `reluNet` and `tanhNet` (`4,881` bytes). |
| `DyadCert/NeuralSafety.lean` | `102` | Benchmarks 3a & 3b: IBP failure proofs and CROWN `L_inf` safety certificates. |
| `DyadCert/MIPCertCore.lean` | `405` | Exact integer `MIPTree` LP-dual/Farkas verifier (`checkMIPCert_sound`; zero Mathlib `ℝ`). |
| `DyadCert/MIPCertData.lean` | `33` | 28-var, 5-constraint dispatch MIP instance and 304-leaf tree (`15,432` bytes). |
| `DyadCert/MIPCert.lean` | `61` | Benchmark 4 global optimality theorems (`List Int` and `Fin 28 -> Bool`). |
| `DyadCert/TFHENoise.lean` | `164` | 144-bit `exp(-90)` bound, CGGI19 variance model, TFHE-64/128 certificates. |
| `DyadCert.lean` | `7` | Top-level library root. |
| `scripts/synth_control.py` | `344` | Bit-exact Python mirror of `DInt` + adaptive `BoxTree` synthesizer (Benchmarks 1 & 2). |
| `scripts/synth_neural.py` | `568` | Zero-dependency Python mini-batch SGD trainer + IBP/CROWN sweep + exporter (Benchmark 3). |
| `scripts/synth_mip.py` | `449` | Zero-dependency Python two-phase Simplex + BnB + exact integer dual extractor (Benchmark 4). |

## Build & Verification Instructions

Requires Lean `4.36.0` (pinned in `lean-toolchain`) and Python `3.10+` (standard library only, zero external packages).

```bash
export PATH="$HOME/.elan/bin:$PATH"

# 1. Clean from-scratch pure-kernel build (warningAsError = true)
rm -rf .lake/build && lake build

# 2. Optional: regenerate all offline certificates from scratch in Python
python3 scripts/synth_control.py
python3 scripts/synth_neural.py
python3 scripts/synth_mip.py
lake build
```

### Independent `#print axioms` Audit

Run the following one-liner to verify that all 22 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (or `[propext]` for the two pure boolean IBP failure proofs):

```bash
lake env lean --stdin <<'EOF'
import DyadCert

#print axioms DyadCert.evalBoxTree_sound
#print axioms DyadCert.NonlinearControl.pendulum_lyapunov_certified
#print axioms DyadCert.NonlinearControl.pendulum_trajectory_lyapunov_decreasing
#print axioms DyadCert.NonlinearControl.acc_cbf_admissible
#print axioms DyadCert.NonlinearControl.cbf_forward_invariance
#print axioms DyadCert.NonlinearControl.acc_collision_avoidance_all_time
#print axioms DyadCert.NeuralSafety.crownVerify_sound
#print axioms DyadCert.NeuralSafety.ibpVerify_sound
#print axioms DyadCert.NeuralSafety.relu_ibp_fails
#print axioms DyadCert.NeuralSafety.relu_collision_avoidance_certified
#print axioms DyadCert.NeuralSafety.tanh_ibp_fails
#print axioms DyadCert.NeuralSafety.tanh_attitude_policy_certified
#print axioms DyadCert.MIPCert.checkMIPCert_sound
#print axioms DyadCert.MIPCert.dispatch_mip_global_optimal
#print axioms DyadCert.MIPCert.dispatch_mip_global_optimal_fin
#print axioms DyadCert.TFHENoise.two_mul_exp_neg90_lt_two_pow_neg128
#print axioms DyadCert.TFHENoise.subgaussian_tail_lt_two_pow_neg128
#print axioms DyadCert.TFHENoise.tfhe64_bootstrapping_failure_lt_two_pow_neg128
#print axioms DyadCert.TFHENoise.pm1_tfhe128_p48_ell1_certified
#print axioms DyadCert.TFHENoise.pm1_tfhe128_p64_ell2_certified
#print axioms DyadCert.TFHENoise.pm1_f64x2_fft_exceeds_p64_ell2_margin
#print axioms DyadCert.TFHENoise.pm1_f64x2_fft_exceeds_p48_ell1_margin
EOF
```

## Preprint

The companion paper is included in `paper/2026-12-07_paperD_dyadcert_pure_kernel_safety.pdf` (LaTeX source: `paper/2026-12-07_paperD_dyadcert_pure_kernel_safety.tex`).

## Provenance & License

Authored and directed by Jonas Hertner with AI-assisted formalization, synthesis scripting, and independent adversarial specification auditing; every theorem is independently verified by the Lean 4.36.0 kernel. Released under the Apache 2.0 license (`LICENSE`).
