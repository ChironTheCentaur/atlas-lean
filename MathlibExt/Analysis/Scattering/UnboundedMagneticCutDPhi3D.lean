/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D

/-!
# The realised gradient on `B` is `τ^{1/2}`-bounded in `L²` (Theorem A, MS6c-2b, third piece)

`‖χ DΦψ‖_{L²} ≤ C τ^{1/2} ‖ψ‖_{Ẋ^{1/2}_ζ}` for every realisation (`eLpNorm_cut_DPhi_le`):
`χ DΦψ = ∂(χΦψ) − (∂χ)Φψ` on the dense image, with the kit's `exists_habRealiseGrad` for the first
term and `exists_habRealise_tau` for the second.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D

open MeasureTheory
open scoped SchwartzMap ENNReal LineDeriv
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D

/-- Product rule for `schwartzMul`. -/
theorem lineDeriv_schwartzMul (m : R3) (χ u : 𝓢(R3, ℂ)) (x : R3) :
    (∂_{m} (schwartzMul χ u) : 𝓢(R3, ℂ)) x =
      (∂_{m} χ : 𝓢(R3, ℂ)) x * u x + χ x * (∂_{m} u : 𝓢(R3, ℂ)) x := by
  have he : ⇑(schwartzMul χ u) = ⇑χ * ⇑u := funext fun y => schwartzMul_apply χ u y
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, he]
  rw [fderiv_mul (χ.differentiableAt) (u.differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **`‖χ DΦψ‖_{L²(ℝ³)} ≤ C τ^{1/2}‖ψ‖`** for every realisation (`∂(χΦψ) − (∂χ)Φψ`). -/
theorem eLpNorm_cut_DPhi_le (χ : 𝓢(R3, ℂ)) (hχc : HasCompactSupport ⇑χ) (m : R3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ ψ : HabXDotSp τ F,
        eLpNorm (fun x => χ x * DΦ m ψ x) 2 volume ≤
          ENNReal.ofReal (C * Real.sqrt τ * ‖ψ‖) := by
  obtain ⟨C1, hC1, hD⟩ := exists_habRealiseGrad χ
  obtain ⟨C2, hC2, hR2⟩ := exists_habRealise_tau (∂_{m} χ)
  refine ⟨4 * ‖m‖ * Real.sqrt C1 + C2, by positivity, fun τ hτ F Φ DΦ hR ψ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hsτ : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.mpr hτ
  obtain ⟨D, hDn, hDe⟩ := hD τ hτ F m
  obtain ⟨R, hRn, hRe⟩ := hR2 τ hτ F
  obtain ⟨L, hL⟩ := hR.2.2.2.1 m χ χ.continuous hχc
  have hLR : (L : HabXDotSp τ F → Lp ℂ 2 (volume : Measure R3)) = ⇑(D - R) := by
    refine (denseRange_habEmbedDot τ F).equalizer L.continuous (D - R).continuous
      (funext fun u => ?_)
    simp only [Function.comp_apply, sub_apply]
    rw [hDe u, hRe u]
    refine Lp.ext ((hL _).trans ?_)
    filter_upwards [hR.2.1 m u, Lp.coeFn_sub ((∂_{m} (schwartzMul χ u) : 𝓢(R3, ℂ)).toLp 2
        (volume : Measure R3)) ((schwartzMul (∂_{m} χ) u).toLp 2 (volume : Measure R3)),
      (∂_{m} (schwartzMul χ u) : 𝓢(R3, ℂ)).coeFn_toLp 2 (volume : Measure R3),
      (schwartzMul (∂_{m} χ) u).coeFn_toLp 2 (volume : Measure R3)] with x hx hs h1 h2
    rw [hx, hs, Pi.sub_apply, h1, h2, lineDeriv_schwartzMul, schwartzMul_apply]
    ring
  have hLψ : L ψ = D ψ - R ψ := by rw [congrFun hLR ψ, sub_apply]
  rw [← eLpNorm_congr_ae (hL ψ), ← Lp.eNorm_def, hLψ, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
  have h1 : ‖D ψ‖ ≤ 4 * ‖m‖ * Real.sqrt C1 * Real.sqrt τ * ‖ψ‖ := by
    refine (D.le_opNorm ψ).trans (mul_le_mul_of_nonneg_right (hDn.trans_eq ?_) (norm_nonneg _))
    rw [show 16 * τ * ‖m‖ ^ 2 * C1 = (4 * ‖m‖) ^ 2 * (τ * C1) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul hτ0.le]
    ring
  have h2 : ‖R ψ‖ ≤ C2 * Real.sqrt τ * ‖ψ‖ := by
    refine (R.le_opNorm ψ).trans (mul_le_mul_of_nonneg_right (hRn.trans ?_) (norm_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt hτ0.le]
  nlinarith [norm_nonneg ψ]

end MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D
