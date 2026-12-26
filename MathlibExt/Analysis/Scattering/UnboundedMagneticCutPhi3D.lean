/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D

/-!
# The realised remainder on `B` is `τ^{-1/2}`-small in `L²` (Theorem A, MS6c-2b, second piece)

For any realisation `Φ` (`HabRealise6`) and a compactly supported Schwartz cut-off `χ`,
`‖χ Φψ‖_{L²} ≤ C τ^{-1/2} ‖ψ‖_{Ẋ^{1/2}_ζ}` (`eLpNorm_cut_Phi_le`). The `L²` map that `HabRealise6`
provides agrees with `R_χ` of `exists_habRealise_tau` on the dense image of `𝓢`, so they are equal.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D

open MeasureTheory
open scoped SchwartzMap ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D

/-- **`‖χΦψ‖_{L²(ℝ³)} ≤ C τ^{-1/2}‖ψ‖`** for every realisation, `C` depending on `χ` only. -/
theorem eLpNorm_cut_Phi_le (χ : 𝓢(R3, ℂ)) (hχc : HasCompactSupport ⇑χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ ψ : HabXDotSp τ F,
        eLpNorm (fun x => χ x * Φ ψ x) 2 volume ≤ ENNReal.ofReal (C / Real.sqrt τ * ‖ψ‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_habRealise_tau χ
  refine ⟨C, hC0, fun τ hτ F Φ DΦ hR ψ => ?_⟩
  obtain ⟨R, hRn, hRe⟩ := hC τ hτ F
  obtain ⟨L, hL⟩ := hR.2.2.1 χ χ.continuous hχc
  have hLR : (L : HabXDotSp τ F → Lp ℂ 2 (volume : Measure R3)) = R := by
    refine (denseRange_habEmbedDot τ F).equalizer L.continuous R.continuous (funext fun u => ?_)
    simp only [Function.comp_apply]
    rw [hRe u]
    refine Lp.ext ((hL _).trans ?_)
    filter_upwards [hR.1 u, (schwartzMul χ u).coeFn_toLp 2 (volume : Measure R3)] with x hx hx'
    rw [hx, hx', schwartzMul_apply]
  have hLψ : L ψ = R ψ := congrFun hLR ψ
  rw [← eLpNorm_congr_ae (hL ψ), ← Lp.eNorm_def, hLψ, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((R.le_opNorm ψ).trans ?_)
  gcongr

end MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
