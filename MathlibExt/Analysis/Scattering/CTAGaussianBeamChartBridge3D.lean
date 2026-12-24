/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D

/-!
# The inverse tube chart discharges `TubeInverseChart` (DKSU rungs 3b-3a + 3b-3b)

`exists_tubeInverseChart` (rung 3b-3a) gives an inverse `Θ` of the tube chart
`Φ = tubeChart μ γ θ` of a tube geodesic, injective on `[a, b]`, with the five Fermi bounds.
Here it is repackaged as the hypothesis `TubeInverseChart` of the cut-off beams, so the beam
bounds of `CTAGaussianBeamTubeL2_3D` hold with no chart hypothesis left.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D

open Set
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

variable {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}

/-- **The tube chart of a tube geodesic has an inverse chart** in the sense of
`TubeInverseChart`, on a strip `[a, b] × [−δ, δ]` with `δ > 0`, whenever `γ` is injective on
`[a, b]`. -/
theorem exists_tubeInverseChart_cutoff (h : IsTubeGeodesic μ γ θ) (a b : ℝ)
    (hinj : InjOn γ (Icc a b)) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ C₂ ≥ 0, ∃ β : ℝ → ℝ, ContDiff ℝ 1 β ∧
      ∃ Θ : R2 → ℝ × ℝ, ∃ V : Set R2,
        TubeInverseChart μ (tubeChart μ γ θ) a b δ C C₂ β Θ V := by
  obtain ⟨δ, hδ, C, hC, C₂, hC₂, β, hβ, Θ, U, V, hU, hSU, hV, hVU, hΘ, hl, hr, hb⟩ :=
    exists_tubeInverseChart h a b hinj
  refine ⟨δ, hδ, C, hC, C₂, hC₂, β, hβ, Θ, V, ?_⟩
  exact
    { isOpen := hV
      image_subset := by rw [hVU]; exact image_mono hSU
      contDiffOn := hΘ.of_le (by norm_num)
      left_inv := fun p hp => hl p (hSU hp)
      right_inv := hr
      g11 := fun t ht s hs => (hb t ht s hs).1
      g12 := fun t ht s hs => (hb t ht s hs).2.1
      g22 := fun t ht s hs => (hb t ht s hs).2.2.1
      lap1 := fun t ht s hs => (hb t ht s hs).2.2.2.1
      lap2 := fun t ht s hs => (hb t ht s hs).2.2.2.2 }

/-- The tube chart is `C¹`, as the `L²` bounds require. -/
lemma contDiff_one_tubeChart (h : IsTubeGeodesic μ γ θ) : ContDiff ℝ 1 (tubeChart μ γ θ) :=
  h.contDiff_tubeChart.of_le (by norm_num)

end MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D
