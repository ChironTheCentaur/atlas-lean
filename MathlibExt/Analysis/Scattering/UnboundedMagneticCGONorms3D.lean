/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

/-!
# CGO norms on `B` with the right powers of `τ` (Theorem A, MS6c-2b, first piece)

The kit's `exists_habRealise` bounds `‖φψ‖_{L²} ≤ C‖ψ‖_{Ẋ^{1/2}_ζ}` uniformly in `τ ≥ 1`; Haberman's
Lemma 6.1 gives `τ^{-1/2}` as well, since the `X^{1/2}_ζ` weight is `≥ τ`. Step 2 needs that power
(cross terms `∫ H a w` must decay). Main result: `exists_habRealise_tau`, `‖R_φ‖ ≤ C τ^{-1/2}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D

open MeasureTheory Real Set SchwartzMap FourierTransform
open scoped ENNReal SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D

/-- `τ ‖v‖²_{L²} ≤ ‖v‖²_{X^{1/2}_ζ}` (Plancherel side; the weight is `≥ τ`). -/
theorem ofReal_mul_lintegral_fourier_sq_le_habX (τ : ℝ) (F : HabFrame) (v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ∫⁻ ξ, ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 ≤ habX τ F (1 / 2) v := by
  rw [habX, habXHat_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ξ => by gcongr; exact le_add_self

/-- **Localized realisation with the `τ^{-1/2}`.** For a Schwartz `φ` there is `C` such that for
every `τ ≥ 1` and frame, `u ↦ φu` extends to `R_φ : Ẋ^{1/2}_ζ → L²(ℝ³)` with
`‖R_φ‖ ≤ C τ^{-1/2}`. -/
theorem exists_habRealise_tau (φ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ F : HabFrame,
      ∃ R : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3), ‖R‖ ≤ C / Real.sqrt τ ∧
        ∀ u, R (habEmbedDot τ F u) = (schwartzMul φ u).toLp 2 := by
  obtain ⟨C, hC0, hC⟩ := habermanLemma61 φ
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun τ hτ F => ?_⟩
  have hτ0 : 0 < τ := by linarith
  set l : 𝓢(R3, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure R3) :=
    ((toLpCLM ℂ ℂ 2 (volume : Measure R3)).comp (smulLeftCLM ℂ (⇑φ))).toLinearMap with hl
  have hlu : ∀ u, l u = (schwartzMul φ u).toLp 2 := fun u => rfl
  have hK0 : 0 ≤ Real.sqrt C / Real.sqrt τ := by positivity
  have hb : ∀ u, ‖l u‖ ≤ Real.sqrt C / Real.sqrt τ * ‖habEmbedDotL τ F u‖ := by
    intro u
    rw [hlu, habEmbedDotL_apply]
    set v := schwartzMul φ u
    have hfin := (habX_half_lt_top (by linarith : (0 : ℝ) ≤ τ) F v).ne
    have hfin2 : ENNReal.ofReal C * habXdot τ F (1 / 2) u ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (habXdot_half_lt_top τ F u).ne
    have h2 := hC τ hτ F u v (schwartzMul_apply φ u)
    have hL : τ * ‖v.toLp 2 (volume : Measure R3)‖ ^ 2 ≤ C * ‖habEmbedDot τ F u‖ ^ 2 := by
      rw [← Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq, sq_norm_toLp_volume,
        sq_norm_habEmbedDot]
      have h3 := (ofReal_mul_lintegral_fourier_sq_le_habX τ F v).trans h2
      have h4 := ENNReal.toReal_mono hfin2 h3
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ0.le,
        ENNReal.toReal_ofReal hC0] at h4
    have h5 : ‖v.toLp 2 (volume : Measure R3)‖ ^ 2 ≤
        (Real.sqrt C / Real.sqrt τ * ‖habEmbedDot τ F u‖) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hC0, Real.sq_sqrt hτ0.le, div_mul_eq_mul_div,
        le_div_iff₀ hτ0]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h5
  refine ⟨l.extendOfNorm (habEmbedDotL τ F),
    LinearMap.opNorm_extendOfNorm_le (denseRange_habEmbedDotL τ F) hK0 hb, fun u => ?_⟩
  exact LinearMap.extendOfNorm_eq (denseRange_habEmbedDotL τ F) ⟨_, hb⟩ u

end MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D
