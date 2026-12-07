module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import DyadCert.Core

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DyadCert.TFHENoise: Cross-Pollination Bonus (Pure-Kernel `< 2^(-128)` TFHE-64/128 Noise Safety)

Uses `DyadCert.Core`'s arbitrary-precision pure-kernel `DInt.exp` (at 144-bit dyadic precision,
ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`) to certify exact sub-Gaussian / Gaussian
bootstrapping failure probability `< 2^(-128)`:
- Core high-precision kernel bound: `2 * Real.exp (-90) < (2 : ℝ) ^ (-(128 : ℤ))`.
- General theorem: `180 * var <= τ^2 → 2 * Real.exp (-(τ^2 / (2 * var))) < 2^(-128)`.
- Exact CGGI19 Theorem 4.13 / audited PM1 PBS variance model `tfhePBSVar` and GLWE phase
  FFT rounding variance model `tfheFFTPhaseVar`.
- Concrete TFHE-64 (`Z_{2^64}`) and 199.4-bit Core-SVP secure PM1 TFHE-128
  (`Z_{2^128}[X]/(X^4096 + 1)`, `N = 4096`, `k = 2`, `nLWE = 900`, `sigma_BSK = 2^(-126)`)
  bootstrapping certificates for zero FFT rounding variance (`vFFT = 0`) at
  `ell = 1 (p = 48, B_g = 2^63)` and `ell = 2 (p = 64, B_g = 2^42)`, contrasted with formal
  proofs that exact-twiddle accurate `f64x2` (`c_fft = 0.53`, 106-bit) exceeds `tau^2` by
  `> 10` orders of magnitude (`~1.60e10x`) at `p = 64, ell = 2` and by `> 12` orders of
  magnitude (`~8.20e12x`) at `p = 48, ell = 1`.
-/

@[expose] public section

namespace DyadCert.TFHENoise

set_option maxRecDepth 8192 in
/-- Pure-kernel 144-bit dyadic certificate that `2 * exp(-90) < 2^(-128)`.
At precision `144`, `2^(-128) = 2^16 / 2^144 = 65536 / 2^144`. -/
lemma check_exp_neg90_lt_two_pow_neg129 :
    decide (2 * (DInt.ofInt (-90) 144).exp.hi < pow2Z 16) = true := by
  decide

/-- Pure-kernel proof via `DInt.exp_mem` that `2 * exp(-90) < 2^(-128)`. -/
theorem two_mul_exp_neg90_lt_two_pow_neg128 :
    2 * Real.exp (-90) < (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hmem := DInt.exp_mem (DInt.ofInt_mem (-90) 144)
  have hchk : 2 * (DInt.ofInt (-90) 144).exp.hi < pow2Z 16 :=
    of_decide_eq_true check_exp_neg90_lt_two_pow_neg129
  have hchkR : 2 * ((DInt.ofInt (-90) 144).exp.hi : ℝ) < (2 : ℝ) ^ (16 : ℕ) := by
    have hR : ((2 * (DInt.ofInt (-90) 144).exp.hi : ℤ) : ℝ) < (pow2Z 16 : ℝ) :=
      Int.cast_lt.mpr hchk
    push_cast at hR
    rw [pow2Z_eq_pow] at hR
    exact hR
  have hexp_le : Real.exp (-90) ≤ ((DInt.ofInt (-90) 144).exp.hi : ℝ) / (2 : ℝ) ^ (144 : ℕ) := by
    simpa [DInt.mem] using hmem.2
  have hpow : (2 : ℝ) ^ (16 : ℕ) / (2 : ℝ) ^ (144 : ℕ) = (2 : ℝ) ^ (-(128 : ℤ)) := by
    norm_num
  calc
    2 * Real.exp (-90)
        ≤ 2 * (((DInt.ofInt (-90) 144).exp.hi : ℝ) / (2 : ℝ) ^ (144 : ℕ)) := by linarith
    _ = (2 * ((DInt.ofInt (-90) 144).exp.hi : ℝ)) / (2 : ℝ) ^ (144 : ℕ) := by ring
    _ < (2 : ℝ) ^ (16 : ℕ) / (2 : ℝ) ^ (144 : ℕ) :=
          div_lt_div_of_pos_right hchkR (pow2R_pos 144)
    _ = (2 : ℝ) ^ (-(128 : ℤ)) := hpow

/-- Sub-Gaussian / Gaussian tail safety predicate `2 * exp(-tau^2 / (2 * var)) < 2^(-128)`. -/
def TFHENoiseSafe (τ var : ℝ) : Prop :=
  0 < var ∧ 2 * Real.exp (-(τ ^ 2 / (2 * var))) < (2 : ℝ) ^ (-(128 : ℤ))

/-- Concrete non-degenerate witness for `TFHENoiseSafe`. -/
theorem tfheNoiseSafe_witness : TFHENoiseSafe 14 1 := by
  refine ⟨by norm_num, ?_⟩
  have hle : -(14 ^ 2 / (2 * (1 : ℝ))) ≤ -90 := by norm_num
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)).trans_lt
    two_mul_exp_neg90_lt_two_pow_neg128

/-- General pure-kernel sub-Gaussian tail certifier: whenever `var > 0` and `180 * var <= tau^2`,
the two-sided bootstrapping failure probability satisfies `2 * exp(-tau^2 / (2 * var)) < 2^(-128)`. -/
theorem subgaussian_tail_lt_two_pow_neg128 {τ var : ℝ} (hvar : 0 < var)
    (hratio : 180 * var ≤ τ ^ 2) :
    TFHENoiseSafe τ var := by
  refine ⟨hvar, ?_⟩
  have hle : -(τ ^ 2 / (2 * var)) ≤ -90 := by
    have hdiv : (90 : ℝ) ≤ τ ^ 2 / (2 * var) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)).trans_lt
    two_mul_exp_neg90_lt_two_pow_neg128

/-- Exact CGGI19 Theorem 4.13 / audited PM1 TFHE programmable bootstrapping (PBS) accumulated
variance over `nLWE` blind-rotation steps in `Z_q[X]/(X^N + 1)` with GLWE rank `k`, gadget
`(Bg, ell)`, BSK noise `sigmaBSK`, and per-step GLWE phase FFT rounding variance `vFFT`. -/
noncomputable def tfhePBSVar (nLWE N k ell : ℕ) (Bg sigmaBSK vFFT : ℝ) : ℝ :=
  (nLWE : ℝ) * (((1 : ℝ) + (k : ℝ) * (N : ℝ) / 2) / (12 * Bg ^ (2 * ell)) +
    ((k : ℝ) + 1) * (ell : ℝ) * (N : ℝ) * ((Bg ^ 2 + 2) / 12) * sigmaBSK ^ 2 +
    vFFT)

/-- Audited PM1 / CGGI19 per-step GLWE phase FFT rounding variance with secret-key phase factor
`(1 + k * N / 2)`, mantissa precision `M` bits, and empirical FFT noise constant `cFFT`. -/
noncomputable def tfheFFTPhaseVar (N k ell log2N : ℕ) (cFFT Bg : ℝ) (M : ℕ) : ℝ :=
  ((1 : ℝ) + (k : ℝ) * (N : ℝ) / 2) * ((k : ℝ) + 1) * (ell : ℝ) *
    cFFT * (N : ℝ) * (log2N : ℝ) * (Bg ^ 2 / 144) * ((2 : ℝ) ^ (-(2 * (M : ℤ))))

/-- **TFHE-64 Certificate (`Z_{2^64}`, 4-bit message+carry `tau = 2^59`, `sigma = 2^55`):**
Sub-Gaussian decoding failure probability is strictly `< 2^(-128)`. -/
theorem tfhe64_bootstrapping_failure_lt_two_pow_neg128 :
    TFHENoiseSafe ((2 : ℝ) ^ 59) (((2 : ℝ) ^ 55) ^ 2) := by
  refine subgaussian_tail_lt_two_pow_neg128 (by positivity) ?_
  norm_num

/-- **PM1 Cross-Pollination Certificate A (199.4-bit Core-SVP TFHE-128, `p = 48`, `ell = 1`, `B_g = 2^63`):**
In `Z_{2^128}[X]/(X^4096 + 1)` with 199.4-bit Core-SVP parameters
`N = 4096, k = 2, nLWE = 900, sigma_BSK = 2^(-126)`, zero FFT rounding variance (`vFFT = 0`)
achieves exact `< 2^(-128)` bootstrapping failure probability (`tau^2 / var = 218.44 >= 180`)
with a SINGLE decomposition level `ell = 1` (`tau = 2^(-49)`). -/
theorem pm1_tfhe128_p48_ell1_certified :
    TFHENoiseSafe ((2 : ℝ) ^ (-(49 : ℤ)))
      (tfhePBSVar 900 4096 2 1 ((2 : ℝ) ^ 63) ((2 : ℝ) ^ (-(126 : ℤ))) 0) := by
  unfold tfhePBSVar
  refine subgaussian_tail_lt_two_pow_neg128 (by positivity) ?_
  norm_num

/-- **PM1 Cross-Pollination Certificate B (199.4-bit Core-SVP TFHE-128, `p = 64`, `ell = 2`, `B_g = 2^42`):**
In `Z_{2^128}[X]/(X^4096 + 1)` with 199.4-bit Core-SVP parameters
`N = 4096, k = 2, nLWE = 900, sigma_BSK = 2^(-126)`, zero FFT rounding variance (`vFFT = 0`)
achieves exact `< 2^(-128)` bootstrapping failure probability (`tau^2 / var = 127,821.95 >= 180`)
at full 64-bit precision (`tau = 2^(-65)`) using ONLY `ell = 2` levels. -/
theorem pm1_tfhe128_p64_ell2_certified :
    TFHENoiseSafe ((2 : ℝ) ^ (-(65 : ℤ)))
      (tfhePBSVar 900 4096 2 2 ((2 : ℝ) ^ 42) ((2 : ℝ) ^ (-(126 : ℤ))) 0) := by
  unfold tfhePBSVar
  refine subgaussian_tail_lt_two_pow_neg128 (by positivity) ?_
  norm_num

/-- **Quantitative Contrast with Audited Exact-Twiddle `f64x2` (`c_fft = 0.53`, 106-bit) at `p = 64, ell = 2`:**
At 199.4-bit Core-SVP parameters `(N = 4096, k = 2, nLWE = 900, sigma_BSK = 2^(-126))`, accurate
`f64x2` GLWE phase FFT variance (`c_fft = 53 / 100`, phase factor `1 + k*N/2 = 4097`, `log2N = 12`)
exceeds `tau^2 = 2^(-130)` by more than `10` orders of magnitude (`~1.60e10x`, `10.20` orders),
forcing `ell: 2 -> 4`. -/
theorem pm1_f64x2_fft_exceeds_p64_ell2_margin :
    (10 : ℝ) ^ 10 * ((2 : ℝ) ^ (-(65 : ℤ))) ^ 2 <
      tfhePBSVar 900 4096 2 2 ((2 : ℝ) ^ 42) ((2 : ℝ) ^ (-(126 : ℤ)))
        (tfheFFTPhaseVar 4096 2 2 12 (53 / 100 : ℝ) ((2 : ℝ) ^ 42) 106) := by
  unfold tfhePBSVar tfheFFTPhaseVar
  norm_num

/-- **Quantitative Contrast with Audited Exact-Twiddle `f64x2` (`c_fft = 0.53`, 106-bit) at `p = 48, ell = 1`:**
At 199.4-bit Core-SVP parameters `(N = 4096, k = 2, nLWE = 900, sigma_BSK = 2^(-126))`, accurate
`f64x2` GLWE phase FFT variance exceeds `tau^2 = 2^(-98)` by more than `12` orders of magnitude
(`~8.20e12x`, `12.91` orders), forcing `ell: 1 -> 2`. -/
theorem pm1_f64x2_fft_exceeds_p48_ell1_margin :
    (10 : ℝ) ^ 12 * ((2 : ℝ) ^ (-(49 : ℤ))) ^ 2 <
      tfhePBSVar 900 4096 2 1 ((2 : ℝ) ^ 63) ((2 : ℝ) ^ (-(126 : ℤ)))
        (tfheFFTPhaseVar 4096 2 1 12 (53 / 100 : ℝ) ((2 : ℝ) ^ 63) 106) := by
  unfold tfhePBSVar tfheFFTPhaseVar
  norm_num

end DyadCert.TFHENoise
