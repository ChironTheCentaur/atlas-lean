/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import Mathlib.Topology.Perfect

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The almost Mathieu operator at zero frequency

At frequency `α = 0` the almost Mathieu potential `2 λ cos(2 π (θ + n α))` is the constant
`V₀ = 2 λ cos(2 π θ)`, so `H_{0, λ, θ} = B + S + V₀ • 1` is the free discrete Laplacian shifted
by a scalar. This file computes its spectrum exactly.

## Main results

* `almostMathieuCLM_zero_freq` : `H_{0, λ, θ} = B + S + V₀ • 1`.
* `two_cos_add_const_mem_spectrum_almostMathieuCLM_zero_freq` : every `2 cos φ + V₀` lies in the
  spectrum, via truncated Bloch waves `n ↦ exp(i n φ)` on the window `[-N, N]`.
* `spectrum_almostMathieuCLM_zero_freq` : the spectrum is the real interval `[V₀ - 2, V₀ + 2]`.
* `perfect_spectrum_almostMathieuCLM_zero_freq` : the spectrum is a perfect set.
* `norm_almostMathieuCLM_zero_freq_zero_phase` : `‖H_{0, λ, 0}‖ = 2 + 2 |λ|`, so the bound
  `norm_almostMathieuCLM_le` is sharp.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Set
open scoped ENNReal

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

section ZeroFrequency

/-- **Zero-frequency almost Mathieu operator.** At `α = 0` the potential is the constant
`2 λ cos(2 π θ)`, so `H_{0, λ, θ} = B + S + 2 λ cos(2 π θ) • 1`. -/
theorem almostMathieuCLM_zero_freq (coupling θ : ℝ) :
    almostMathieuCLM 0 coupling θ =
      bilateralBackwardCLM + bilateralShiftCLM +
        ((2 * coupling * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) := by
  ext u n
  rw [almostMathieuCLM_apply]
  simp only [add_apply, smul_apply, one_apply_eq_self, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilateralBackwardCLM_apply,
    bilateralBackwardFun_apply, bilateralShiftCLM_apply, bilateralShiftFun_apply, mul_zero,
    add_zero]

private instance instNontrivialEllTwoZeroFreq : Nontrivial EllTwo := by
  refine ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun u : EllTwo => u 0) h
  simp at h0

private theorem norm_bilateralBackward_add_bilateralShift_le :
    ‖bilateralBackwardCLM (𝕜 := ℂ) + bilateralShiftCLM (𝕜 := ℂ)‖ ≤ 2 :=
  (norm_add_le _ _).trans (by rw [norm_bilateralBackwardCLM, norm_bilateralShiftCLM]; norm_num)

private theorem algebraMap_sub_almostMathieuCLM_zero_freq (coupling θ : ℝ) (z : ℂ) :
    algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM 0 coupling θ =
      algebraMap ℂ (EllTwo →L[ℂ] EllTwo)
          (z - ((2 * coupling * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ)) -
        (bilateralBackwardCLM (𝕜 := ℂ) + bilateralShiftCLM (𝕜 := ℂ)) := by
  rw [almostMathieuCLM_zero_freq, map_sub, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  abel

/-- If `T w_N` stays bounded while `‖w_N‖² ≥ N`, then `T` is not invertible. -/
private theorem not_isUnit_of_quasimode (T : EllTwo →L[ℂ] EllTwo) (C : ℝ)
    (h : ∀ N : ℕ, ∃ w : EllTwo, (N : ℝ) ≤ ‖w‖ ^ 2 ∧ ‖T w‖ ^ 2 ≤ C) : ¬IsUnit T := by
  rintro ⟨u, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (‖(↑u⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ^ 2 * C)
  obtain ⟨w, hw1, hw2⟩ := h N
  have hw : (↑u⁻¹ : EllTwo →L[ℂ] EllTwo) ((u : EllTwo →L[ℂ] EllTwo) w) = w := by
    change ((↑u⁻¹ * ↑u : EllTwo →L[ℂ] EllTwo)) w = w
    rw [Units.inv_mul, one_apply_eq_self]
  have hle : ‖w‖ ≤ ‖(↑u⁻¹ : EllTwo →L[ℂ] EllTwo)‖ * ‖(u : EllTwo →L[ℂ] EllTwo) w‖ := by
    calc ‖w‖ = ‖(↑u⁻¹ : EllTwo →L[ℂ] EllTwo) ((u : EllTwo →L[ℂ] EllTwo) w)‖ := by rw [hw]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
  have hsq : ‖w‖ ^ 2 ≤
      ‖(↑u⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ^ 2 * ‖(u : EllTwo →L[ℂ] EllTwo) w‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hC : ‖(↑u⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ^ 2 * ‖(u : EllTwo →L[ℂ] EllTwo) w‖ ^ 2 ≤
      ‖(↑u⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ^ 2 * C :=
    mul_le_mul_of_nonneg_left hw2 (by positivity)
  linarith

/-- The Bloch plane wave `n ↦ exp(i n φ)`. -/
private noncomputable def blochPhase (φ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((((n : ℝ) * φ : ℝ) : ℂ) * Complex.I)

private theorem norm_blochPhase (φ : ℝ) (n : ℤ) : ‖blochPhase φ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Bloch waves are generalized eigenfunctions of `B + S` with eigenvalue `2 cos φ`. -/
private theorem blochPhase_add_blochPhase (φ : ℝ) (n : ℤ) :
    blochPhase φ (n + 1) + blochPhase φ (n - 1) =
      ((2 * Real.cos φ : ℝ) : ℂ) * blochPhase φ n := by
  have hc : ((2 * Real.cos φ : ℝ) : ℂ) =
      Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I) := by
    rw [← Complex.two_cos]
    norm_num
  have h1 : ((((n + 1 : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I =
      (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I + (φ : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : ((((n - 1 : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I =
      (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I + -(φ : ℂ) * Complex.I := by
    push_cast
    ring
  unfold blochPhase
  rw [h1, h2, Complex.exp_add, Complex.exp_add, hc]
  ring

/-- The Bloch wave truncated to the window `[-N, N]`. -/
private noncomputable def blochWindowFun (φ : ℝ) (N : ℕ) (n : ℤ) : ℂ :=
  if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then blochPhase φ n else 0

private theorem blochWindowFun_of_mem {φ : ℝ} {N : ℕ} {n : ℤ}
    (hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) : blochWindowFun φ N n = blochPhase φ n := by
  simp [blochWindowFun, hn]

private theorem blochWindowFun_of_notMem {φ : ℝ} {N : ℕ} {n : ℤ}
    (hn : n ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) : blochWindowFun φ N n = 0 := by
  simp [blochWindowFun, hn]

private theorem norm_blochWindowFun_le (φ : ℝ) (N : ℕ) (n : ℤ) : ‖blochWindowFun φ N n‖ ≤ 1 := by
  by_cases hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · rw [blochWindowFun_of_mem hn, norm_blochPhase]
  · rw [blochWindowFun_of_notMem hn, norm_zero]
    norm_num

private theorem memℓp_blochWindowFun (φ : ℝ) (N : ℕ) : Memℓp (blochWindowFun φ N) 2 := by
  apply memℓp_gen
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) ?_
  intro n hn
  rw [blochWindowFun_of_notMem hn]
  simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]

/-- The truncated Bloch wave as a vector `w_N ∈ ℓ²(ℤ, ℂ)`. -/
private noncomputable def blochWindow (φ : ℝ) (N : ℕ) : EllTwo :=
  ⟨blochWindowFun φ N, memℓp_blochWindowFun φ N⟩

private theorem norm_sq_blochWindow (φ : ℝ) (N : ℕ) :
    ‖blochWindow φ N‖ ^ 2 = 2 * (N : ℝ) + 1 := by
  have hexp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by simp
  have htsum : ‖blochWindow φ N‖ ^ (2 : ℝ) = ∑' n, ‖blochWindowFun φ N n‖ ^ (2 : ℝ) := by
    rw [← hexp]
    exact lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) _
  rw [Real.rpow_two] at htsum
  rw [htsum]
  have htsum2 : ∑' n, ‖blochWindowFun φ N n‖ ^ (2 : ℝ) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖blochWindowFun φ N n‖ ^ (2 : ℝ) :=
    tsum_eq_sum (by
      intro n hn
      rw [blochWindowFun_of_notMem hn]
      simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)])
  rw [htsum2]
  have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖blochWindowFun φ N n‖ ^ (2 : ℝ) = 1 := by
    intro n hn
    rw [blochWindowFun_of_mem hn, norm_blochPhase]
    exact Real.one_rpow _
  rw [Finset.sum_congr rfl (fun n hn => hterm n hn), Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [Int.card_Icc]
    have heq : (N : ℤ) + 1 - (-(N : ℤ)) = ((2 * N + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [heq, Int.toNat_natCast]
    push_cast
    ring
  rw [hcard, mul_one]

/-- Coordinates of `((2 cos φ + V₀) • 1 - H_{0, λ, θ}) u`. -/
private theorem residual_apply_zero_freq (coupling θ φ : ℝ) (u : EllTwo) (n : ℤ) :
    ((algebraMap ℂ (EllTwo →L[ℂ] EllTwo)
        ((2 * Real.cos φ + 2 * coupling * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) -
        almostMathieuCLM 0 coupling θ) u) n =
      ((2 * Real.cos φ : ℝ) : ℂ) * u n - u (n + 1) - u (n - 1) := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, almostMathieuCLM_apply, mul_zero, add_zero]
  push_cast
  ring

/-- The Bloch residual vanishes off the four boundary sites `{-N - 1, -N, N, N + 1}`. -/
private theorem residual_blochWindowFun_eq_zero (φ : ℝ) (N : ℕ) (n : ℤ)
    (hn : n ∉ ({-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1} : Finset ℤ)) :
    ((2 * Real.cos φ : ℝ) : ℂ) * blochWindowFun φ N n - blochWindowFun φ N (n + 1) -
      blochWindowFun φ N (n - 1) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨h1, h2, h3, h4⟩ := hn
  by_cases hin : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · have hp : n + 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc] at hin ⊢
      omega
    have hm : n - 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc] at hin ⊢
      omega
    rw [blochWindowFun_of_mem hin, blochWindowFun_of_mem hp, blochWindowFun_of_mem hm,
      ← blochPhase_add_blochPhase]
    ring
  · have hp : n + 1 ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc] at hin ⊢
      omega
    have hm : n - 1 ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc] at hin ⊢
      omega
    rw [blochWindowFun_of_notMem hin, blochWindowFun_of_notMem hp, blochWindowFun_of_notMem hm]
    ring

private theorem norm_residual_blochWindowFun_le (φ : ℝ) (N : ℕ) (n : ℤ) :
    ‖((2 * Real.cos φ : ℝ) : ℂ) * blochWindowFun φ N n - blochWindowFun φ N (n + 1) -
      blochWindowFun φ N (n - 1)‖ ≤ 4 := by
  have h0 := norm_blochWindowFun_le φ N n
  have h1 := norm_blochWindowFun_le φ N (n + 1)
  have h2 := norm_blochWindowFun_le φ N (n - 1)
  have hc : ‖((2 * Real.cos φ : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    linarith [Real.abs_cos_le_one φ]
  have hm : ‖((2 * Real.cos φ : ℝ) : ℂ) * blochWindowFun φ N n‖ ≤ 2 := by
    rw [norm_mul]
    have := mul_le_mul hc h0 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hs1 := norm_sub_le (((2 * Real.cos φ : ℝ) : ℂ) * blochWindowFun φ N n -
    blochWindowFun φ N (n + 1)) (blochWindowFun φ N (n - 1))
  have hs2 := norm_sub_le (((2 * Real.cos φ : ℝ) : ℂ) * blochWindowFun φ N n)
    (blochWindowFun φ N (n + 1))
  linarith

/-- A vector whose coordinates are the Bloch residual has squared norm at most `64`. -/
private theorem norm_sq_le_of_residual (φ : ℝ) (N : ℕ) (r : EllTwo)
    (hr : ∀ n, r n = ((2 * Real.cos φ : ℝ) : ℂ) * blochWindowFun φ N n -
      blochWindowFun φ N (n + 1) - blochWindowFun φ N (n - 1)) :
    ‖r‖ ^ 2 ≤ 64 := by
  have hexp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by simp
  have htsum : ‖r‖ ^ (2 : ℝ) = ∑' n, ‖r n‖ ^ (2 : ℝ) := by
    rw [← hexp]
    exact lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) _
  rw [Real.rpow_two] at htsum
  rw [htsum]
  have htsum2 : ∑' n, ‖r n‖ ^ (2 : ℝ) =
      ∑ n ∈ ({-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1} : Finset ℤ), ‖r n‖ ^ (2 : ℝ) := by
    apply tsum_eq_sum
    intro n hn
    rw [hr n, residual_blochWindowFun_eq_zero φ N n hn]
    simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  rw [htsum2]
  calc ∑ n ∈ ({-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1} : Finset ℤ), ‖r n‖ ^ (2 : ℝ)
        ≤ ∑ n ∈ ({-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1} : Finset ℤ), (16 : ℝ) := by
          apply Finset.sum_le_sum
          intro n _
          rw [Real.rpow_two, hr n]
          have h := norm_residual_blochWindowFun_le φ N n
          have h0 := norm_nonneg (((2 * Real.cos φ : ℝ) : ℂ) * blochWindowFun φ N n -
            blochWindowFun φ N (n + 1) - blochWindowFun φ N (n - 1))
          nlinarith
    _ = (({-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1} : Finset ℤ).card : ℝ) * 16 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * 16 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_four) (by norm_num)
    _ = 64 := by norm_num

/-- **Bloch quasimodes at zero frequency.** For every real `φ`, the value
`2 cos φ + 2 λ cos(2 π θ)` lies in the spectrum of `H_{0, λ, θ}`. The truncated Bloch waves
`w_N(n) = exp(i n φ) 1_{[-N, N]}(n)` satisfy `‖w_N‖² = 2N + 1` while the residual is supported on
four boundary sites, so `(2 cos φ + V₀) • 1 - H_{0, λ, θ}` is not bounded below. -/
theorem two_cos_add_const_mem_spectrum_almostMathieuCLM_zero_freq (coupling θ φ : ℝ) :
    ((2 * Real.cos φ + 2 * coupling * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) ∈
      spectrum ℂ (almostMathieuCLM 0 coupling θ) := by
  rw [spectrum.mem_iff]
  refine not_isUnit_of_quasimode _ 64 fun N => ⟨blochWindow φ N, ?_, ?_⟩
  · rw [norm_sq_blochWindow]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · exact norm_sq_le_of_residual φ N _ fun n => residual_apply_zero_freq coupling θ φ _ n

/-- **Exact spectrum at zero frequency.** The spectrum of `H_{0, λ, θ}` is the real interval
`[V₀ - 2, V₀ + 2]` with `V₀ = 2 λ cos(2 π θ)`. -/
theorem spectrum_almostMathieuCLM_zero_freq (coupling θ : ℝ) :
    spectrum ℂ (almostMathieuCLM 0 coupling θ) =
      (fun x : ℝ => (x : ℂ)) '' Set.Icc (2 * coupling * Real.cos (2 * Real.pi * θ) - 2)
        (2 * coupling * Real.cos (2 * Real.pi * θ) + 2) := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = 2 * coupling * Real.cos (2 * Real.pi * θ) := ⟨_, rfl⟩
  rw [← hV]
  apply Set.Subset.antisymm
  · intro z hz
    have him : z.im = 0 := im_eq_zero_of_mem_spectrum_almostMathieuCLM hz
    have hz' := spectrum.mem_iff.mp hz
    rw [algebraMap_sub_almostMathieuCLM_zero_freq, ← hV] at hz'
    have hshift : z - (V : ℂ) ∈
        spectrum ℂ (bilateralBackwardCLM (𝕜 := ℂ) + bilateralShiftCLM (𝕜 := ℂ)) :=
      spectrum.mem_iff.mpr hz'
    have hnorm : ‖z - (V : ℂ)‖ ≤ 2 :=
      (spectrum.norm_le_norm_of_mem hshift).trans norm_bilateralBackward_add_bilateralShift_le
    have hz_eq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [hz_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
    obtain ⟨h1, h2⟩ := abs_le.mp hnorm
    exact ⟨z.re, ⟨by linarith, by linarith⟩, hz_eq.symm⟩
  · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have h1 : -1 ≤ (x - V) / 2 := by linarith
    have h2 : (x - V) / 2 ≤ 1 := by linarith
    have hcos : Real.cos (Real.arccos ((x - V) / 2)) = (x - V) / 2 := Real.cos_arccos h1 h2
    have hmem := two_cos_add_const_mem_spectrum_almostMathieuCLM_zero_freq coupling θ
      (Real.arccos ((x - V) / 2))
    rw [← hV, hcos] at hmem
    have hx : 2 * ((x - V) / 2) + V = x := by ring
    rw [hx] at hmem
    exact hmem

/-- **Perfectness at zero frequency.** The spectrum of `H_{0, λ, θ}` is a perfect set: it is the
image of the nondegenerate interval `[V₀ - 2, V₀ + 2]`, which is preconnected and nontrivial. -/
theorem perfect_spectrum_almostMathieuCLM_zero_freq (coupling θ : ℝ) :
    Perfect (spectrum ℂ (almostMathieuCLM 0 coupling θ)) := by
  refine ⟨spectrum.isClosed _, ?_⟩
  rw [spectrum_almostMathieuCLM_zero_freq]
  refine IsPreconnected.preperfect_of_nontrivial ?_
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn)
  refine ⟨_, ⟨2 * coupling * Real.cos (2 * Real.pi * θ) - 2, ⟨le_rfl, by linarith⟩, rfl⟩,
    _, ⟨2 * coupling * Real.cos (2 * Real.pi * θ) + 2, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩
  intro h
  have := Complex.ofReal_injective h
  linarith

/-- **Sharpness of the operator-norm bound.** At `α = 0` and `θ = 0`,
`‖H_{0, λ, 0}‖ = 2 + 2 |λ|`, so `norm_almostMathieuCLM_le` cannot be improved. -/
theorem norm_almostMathieuCLM_zero_freq_zero_phase (coupling : ℝ) :
    ‖almostMathieuCLM 0 coupling 0‖ = 2 + 2 * |coupling| := by
  refine le_antisymm (norm_almostMathieuCLM_le 0 coupling 0) ?_
  have hθ : Real.cos (2 * Real.pi * 0) = 1 := by simp
  rcases le_total 0 coupling with hc | hc
  · have hmem := two_cos_add_const_mem_spectrum_almostMathieuCLM_zero_freq coupling 0 0
    rw [hθ, Real.cos_zero] at hmem
    have hle := spectrum.norm_le_norm_of_mem hmem
    have hpos : (0 : ℝ) ≤ 2 * 1 + 2 * coupling * 1 := by linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hle
    rw [abs_of_nonneg hc]
    linarith
  · have hmem := two_cos_add_const_mem_spectrum_almostMathieuCLM_zero_freq coupling 0 Real.pi
    rw [hθ, Real.cos_pi] at hmem
    have hle := spectrum.norm_le_norm_of_mem hmem
    have hneg : 2 * -1 + 2 * coupling * 1 ≤ (0 : ℝ) := by linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hneg] at hle
    rw [abs_of_nonpos hc]
    linarith

end ZeroFrequency

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
