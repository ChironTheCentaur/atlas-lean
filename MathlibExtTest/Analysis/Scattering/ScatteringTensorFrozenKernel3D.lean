/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# Tests for `ScatteringTensorFrozenKernel3D` (`BR-T3-SCAT-2b`)

Verifies axiom hygiene (`[propext, Classical.choice, Quot.sound]` only), non-vacuous anisotropic
(`a₁ = 2, a₂ = 3, b = 1/2`) witnesses for the Hermitian symbol operator bounds, physical-space
kernel symmetry and exponential-singular decay, kernel gradient decay (including the punctured
axis), `L¹` integrability, exact Fourier transform, exact Plancherel equivalence with
`frozenNormalForm`, and operator-level `L² ↔ H¹_F` equivalence.
-/

namespace MathlibExtTest.Analysis.Scattering.ScatteringTensorFrozenKernel3D

open MeasureTheory Real
open scoped SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-! ## Axiom Hygiene Guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.inner6_scatFullOpSym_hermitian'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner6_scatFullOpSym_hermitian

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.inner6_scatFullOpSym_self'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner6_scatFullOpSym_self

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.scatFullOpSym_lower_bound'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scatFullOpSym_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.scatNormalOpSym_upper_bound'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scatNormalOpSym_upper_bound

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.scatFullOpSym_upper_bound'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scatFullOpSym_upper_bound

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.frozenNormalKernel_neg'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenNormalKernel_neg

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.abs_frozenNormalKernel_le'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_frozenNormalKernel_le

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.norm_fderiv_frozenNormalKernel_le'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_frozenNormalKernel_le

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.integrable_frozenNormalKernel'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_frozenNormalKernel

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.fourier_frozenNormalKernel'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_frozenNormalKernel

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.fourier_frozenNormalOp'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_frozenNormalOp

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.frozenNormalOp_eq_frozenNormalForm'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenNormalOp_eq_frozenNormalForm

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.integral_inner6_scatFullOpSym_eq'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_inner6_scatFullOpSym_eq

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.frozenNormalOp_l2_to_h1_bound'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenNormalOp_l2_to_h1_bound

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.frozenFullOp_l2_h1_equiv'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenFullOp_l2_h1_equiv

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.frozenNormalOp_solenoidal_equiv'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenNormalOp_solenoidal_equiv

/-! ## Concrete General-Anisotropic (`a₁ = 2, a₂ = 3, b = 1/2`) Non-Vacuous Witnesses -/

/-- Tent cutoff `χ(λ) = max(0, 1 - |λ|)` supported in `[-1, 1]` with `∫_{-1}^1 χ² > 0`. -/
private noncomputable def testChi (lam : ℝ) : ℝ := max 0 (1 - |lam|)

private lemma continuous_testChi : Continuous testChi := by
  unfold testChi; fun_prop

private lemma testChi_supp (lam : ℝ) (h : 1 < |lam|) : testChi lam = 0 := by
  unfold testChi; exact max_eq_left (by linarith)

private lemma testChi_integral_pos : 0 < ∫ lam in (-1 : ℝ)..1, testChi lam ^ 2 := by
  have hcont : Continuous (fun lam : ℝ => testChi lam ^ 2) := continuous_testChi.pow 2
  have h0 : 0 < testChi 0 ^ 2 := by unfold testChi; norm_num
  have hnn : ∀ lam ∈ Set.Ioc (-1 : ℝ) 1, 0 ≤ testChi lam ^ 2 := fun _ _ => sq_nonneg _
  exact intervalIntegral.integral_pos (by norm_num) hcont.continuousOn hnn ⟨0, by norm_num, h0⟩

private lemma aniso_bend_bounds (θ : ℝ) :
    (1 : ℝ) ≤ bendForm 2 3 (1 / 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm 2 3 (1 / 2) (Real.cos θ) (Real.sin θ) ≤ 4 := by
  unfold bendForm
  have hcs := Real.cos_sq_add_sin_sq θ
  have h1 := sq_nonneg (Real.cos θ + Real.sin θ)
  have h2 := sq_nonneg (Real.cos θ - Real.sin θ)
  constructor <;> nlinarith

/-- Non-vacuous general-anisotropic (`b = 1/2`) Order `-1` symbol operator two-sided witness. -/
example :
    ∃ c > 0, ∃ C > 0, ∀ (ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ),
      (c / Real.sqrt (1 ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u ≤
        normSq6 (scatFullOpSym 1 2 3 (1 / 2) ξ e₁ e₂ (scatChiWeight 1 1 testChi) u) ∧
      normSq6 (scatFullOpSym 1 2 3 (1 / 2) ξ e₁ e₂ (scatChiWeight 1 1 testChi) u) ≤
        (C / Real.sqrt (1 ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u := by
  obtain ⟨c, hc, hlo⟩ := scatFullOpSym_lower_bound (F := 1) (κ_min := 1) (κ_max := 4) (S := 1)
    one_pos one_pos (by norm_num) one_pos continuous_testChi testChi_integral_pos
  obtain ⟨C, hC, hhi⟩ := scatFullOpSym_upper_bound (F := 1) (κ_min := 1) (κ_max := 4) (S := 1)
    one_pos one_pos (by norm_num) one_pos continuous_testChi
  exact ⟨c, hc, C, hC, fun ξ e₁ e₂ u =>
    ⟨hlo 2 3 (1 / 2) ξ e₁ e₂ aniso_bend_bounds u,
      hhi 2 3 (1 / 2) ξ e₁ e₂ aniso_bend_bounds u⟩⟩

/-- Non-vacuous general-anisotropic (`b = 1/2`) kernel decay + gradient decay witness,
including an explicit off-axis point and an explicit punctured-axis point `(1, 0, 0)`. -/
example :
    ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ (i j : Fin 6) (Δ : E3), Δ ≠ 0 →
        |frozenNormalKernel 1 2 3 (1 / 2) 1 testChi i j Δ| ≤
          C₀ * Real.exp (-(1 / 4 : ℝ) * ‖Δ‖) / ‖Δ‖ ^ 2 ∧
        ‖fderiv ℝ (frozenNormalKernel 1 2 3 (1 / 2) 1 testChi i j) Δ‖ ≤
          C₁ * Real.exp (-(1 / 4 : ℝ) * ‖Δ‖) / ‖Δ‖ ^ 3 := by
  obtain ⟨C₀, hC₀, h0⟩ := abs_frozenNormalKernel_le (F := 1) (κ_min := 1) (κ_max := 4) (S := 1)
    one_pos one_pos (by norm_num) one_pos continuous_testChi
  obtain ⟨C₁, hC₁, h1⟩ := norm_fderiv_frozenNormalKernel_le (F := 1) (κ_min := 1) (κ_max := 4)
    (S := 1) one_pos one_pos (by norm_num) one_pos continuous_testChi
  exact ⟨C₀, hC₀, C₁, hC₁, fun i j Δ hΔ =>
    ⟨h0 2 3 (1 / 2) aniso_bend_bounds i j Δ hΔ, h1 2 3 (1 / 2) aniso_bend_bounds i j Δ hΔ⟩⟩

/-- Explicit semantic control: on the punctured axis `Δ = (1, 0, 0)`, the kernel vanishes and its
Fréchet derivative is identically `0`. -/
example (i j : Fin 6) :
    let Δ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    frozenNormalKernel 1 2 3 (1 / 2) 1 testChi i j Δ = 0 ∧
      fderiv ℝ (frozenNormalKernel 1 2 3 (1 / 2) 1 testChi i j) Δ = 0 := by
  intro Δ
  have hΔne : Δ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : E3 => v 0) h
    simp [Δ] at h0
  have haxis : Δ 1 ^ 2 + Δ 2 ^ 2 = 0 := by simp [Δ]
  refine ⟨by unfold frozenNormalKernel; simp [haxis], ?_⟩
  exact (hasFDerivAt_frozenNormalKernel_axis (F := 1) (κ_min := 1) (κ_max := 4) (S := 1)
    one_pos one_pos one_pos aniso_bend_bounds continuous_testChi i j hΔne haxis).fderiv

/-- Explicit semantic control: strict positivity of the diagonal kernel `K_{11}(0, 1, 0) > 0`
proves `frozenNormalKernel` is non-degenerate. -/
example :
    0 < frozenNormalKernel 1 2 3 (1 / 2) 1 testChi 1 1
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
  set Δ : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have h0 : Δ 0 = 0 := by simp [Δ]
  have h1 : Δ 1 = 1 := by simp [Δ]
  have h2 : Δ 2 = 0 := by simp [Δ]
  unfold frozenNormalKernel
  simp only [h0, h1, h2, one_pow, zero_pow two_ne_zero, add_zero, one_ne_zero, ↓reduceIte,
    Real.sqrt_one, div_one, zero_div]
  have hκ : bendForm 2 3 (1 / 2) 1 0 = 2 := by unfold bendForm; norm_num
  have hvec : kernelTensorVec (0 - 2 * 1) 1 0 1 = 1 := by unfold kernelTensorVec; norm_num
  have hvec2 : kernelTensorVec (0 + 2 * 1) 1 0 1 = 1 := by unfold kernelTensorVec; norm_num
  rw [hκ, hvec, hvec2, mul_one, mul_one]
  have hchi_pos : 0 < chiMoment 1 1 testChi 2 := by
    have hbd := scatChiWeight_bounds (F := 1) (κ_min := 1) (κ_max := 4) (S := 1) (κ := 2)
      one_pos one_pos one_pos (by norm_num) (by norm_num) continuous_testChi
    rw [scatChiWeight_eq_chiMoment] at hbd
    have hlow : 0 < (Real.pi / 4) * ∫ lam in (-1 : ℝ)..1, testChi lam ^ 2 :=
      mul_pos (div_pos Real.pi_pos (by norm_num)) testChi_integral_pos
    have hprod : 0 < (Real.pi / 2) * chiMoment 1 1 testChi 2 := lt_of_lt_of_le hlow hbd.1
    nlinarith [Real.pi_pos]
  positivity

/-- Non-vacuous general-anisotropic (`b = 1/2`) exact Plancherel + `L² ↔ H¹_F` operator witness. -/
example (u : Fin 6 → 𝓢(E3, ℂ)) :
    ∫ x : E3, inner6 (fun i => u i x)
        (fun i => frozenNormalOp 1 2 3 (1 / 2) 1 testChi (fun k => u k) i x) =
      ((frozenNormalForm 1 2 3 (1 / 2) testChi (fun i => u i) : ℝ) : ℂ) :=
  frozenNormalOp_eq_frozenNormalForm (F := 1) (κ_min := 1) (κ_max := 4) (S := 1)
    one_pos one_pos one_pos aniso_bend_bounds continuous_testChi testChi_supp u

example :
    ∃ c > 0, ∃ C > 0, ∀ u : Fin 6 → 𝓢(E3, ℂ),
      (∀ (j : Fin 3) (x : E3), divScatCurvedOp 1 2 3 (1 / 2) (fun i => u i) j x = 0) →
      c ^ 2 * l2NormSq6 (fun i => u i) ≤
        h1SobolevNormSq6 1 (frozenNormalOp 1 2 3 (1 / 2) 1 testChi (fun i => u i)) ∧
      h1SobolevNormSq6 1 (frozenNormalOp 1 2 3 (1 / 2) 1 testChi (fun i => u i)) ≤
        C ^ 2 * l2NormSq6 (fun i => u i) := by
  obtain ⟨c, hc, C, hC, h⟩ := frozenNormalOp_solenoidal_equiv (F := 1) (κ_min := 1)
    (κ_max := 4) (S := 1) one_pos one_pos (by norm_num) one_pos continuous_testChi
    testChi_integral_pos
  exact ⟨c, hc, C, hC, fun u hdiv => h 2 3 (1 / 2) aniso_bend_bounds u hdiv⟩

/-- Non-vacuous general-anisotropic (`b = 1/2`) Reply 5 full-symbol Plancherel witness. -/
example (u : Fin 6 → 𝓢(E3, ℂ)) :
    ∫ ν : E3, inner6 (fun i => 𝓕 (u i : E3 → ℂ) ν)
        (scatFullOpSym 1 2 3 (1 / 2) (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (scatChiWeight 1 1 testChi) (fun i => 𝓕 (u i : E3 → ℂ) ν)) =
      ((frozenNormalForm 1 2 3 (1 / 2) testChi (fun i => u i) +
        negThreeHalfSobolevNormSq3 1
          (divScatCurvedOp 1 2 3 (1 / 2) (fun i => u i)) : ℝ) : ℂ) :=
  integral_inner6_scatFullOpSym_eq (F := 1) (κ_min := 1) (κ_max := 4) (S := 1)
    one_pos one_pos (by norm_num) one_pos aniso_bend_bounds continuous_testChi testChi_supp u

end MathlibExtTest.Analysis.Scattering.ScatteringTensorFrozenKernel3D
