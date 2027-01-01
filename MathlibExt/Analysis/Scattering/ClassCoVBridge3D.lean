/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D
public import MathlibExt.Analysis.Scattering.UniformChartConstants3D

/-!
# Lane A2's uniform change of variables feeds the class-uniform CoV radius

`CurvedKernelUniformCoV3D.normalKernelCoV_C2` (lane A2, #1717) gives, on a compact set `K` of
rest points of a geodesic family, one radius `ρ₁`, one local inverse `ψ` and one constant `M`.
`UniformChartConstants3D.classUniformCoVRadius` (#1724) needs exactly
`UniformCoVOn g φ P (annulus R_lo R)`. This file proves that implication
(`uniformCoVOn_of_geodesicFamily`, with `ρ := ρ₁ / 2`, the same `ψ`, `Cq := M`) and the
composite `classUniformCoVRadius_of_geodesicFamily`: the class-uniform radius from the geodesic
family alone, with the one extra hypothesis that the annulus consists of rest points.

## Main results

* `uniformCoVOn_of_geodesicFamily`
* `classUniformCoVRadius_of_geodesicFamily`
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ClassCoVBridge3D

open MeasureTheory Set Metric
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D (expMap IsGeodesicFamily)
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D (expJac curvedKernel)
open MathlibExt.Analysis.Scattering.UniformChartConstants3D
  (CoVAt UniformCoVOn annulus isCompact_annulus classUniformCoVRadius)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀ Ψ region)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {φ : E3 × E3 → ℝ → E3 × E3}
variable {Ω : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ} {P : Set (E3 × E3)}

/-- **Lane A2's output is `UniformCoVOn`** on any compact set of rest points. -/
theorem uniformCoVOn_of_geodesicFamily (hF : IsGeodesicFamily g Ω C S δ T φ P) {K : Set E3}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, (z, (0 : E3)) ∈ P) : UniformCoVOn g φ P K := by
  obtain ⟨U, -, hKU, ρ₁, hρ₁, ψ, M, hM, hψ, hloc, hz⟩ :=
    CurvedKernelUniformCoV3D.normalKernelCoV_C2 hF hK hKP
  refine ⟨ρ₁ / 2, by positivity, ψ, hψ, M, hM, fun z hzK w hw => ?_⟩
  obtain ⟨hP, hdiff, hJ, hball, hinv⟩ := (hz z (hKU hzK)).1 w hw
  refine ⟨hP, hdiff, lt_trans (by norm_num) hJ, hinv, ?_⟩
  have hq := (hloc (z, expMap g φ (z, w)) (hKU hzK) hball).2.2.2.2.2.2.1
  simp only [hinv] at hq
  rw [norm_sub_rev] at hq ⊢
  simpa [norm_sub_rev] using hq

/-- **The class-uniform CoV radius from the geodesic family** (#1717 → #1724): one `ρ₀ > 0`,
`ψ`, `Cq` for every chart of every rotation, level, shift, height and slack with
`R_lo ≤ r - η` and `r + η₂ ≤ R`. -/
theorem classUniformCoVRadius_of_geodesicFamily (hF : IsGeodesicFamily g Ω C S δ T φ P)
    {Rlo R : ℝ} (hKP : ∀ z ∈ annulus Rlo R, (z, (0 : E3)) ∈ P) :
    ∃ ρ₀ > 0, ∃ ψ : E3 × E3 → E3, Measurable ψ ∧ ∃ Cq, 0 ≤ Cq ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d η η₂ : ℝ), 0 ≤ r → 0 ≤ d → 0 < s₀ r d η → Rlo ≤ r - η →
        r + η₂ ≤ R → ∀ w ∈ region O r d η η₂,
        CoVAt g φ P ρ₀ ψ Cq (Ψ O r d η w) ∧
        ∀ W : E3 × E3 × ℝ → ℝ, Measurable W → (∃ B, ∀ x, |W x| ≤ B) →
        ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
          ∫ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ₀,
              W (Ψ O r d η w, (ω : E3), t) * f (expMap g φ (Ψ O r d η w, t • (ω : E3))))
              ∂(volume : Measure E3).toSphere =
            ∫ y in (fun v => expMap g φ (Ψ O r d η w, v)) '' ball (0 : E3) ρ₀,
              curvedKernel g φ W ψ (Ψ O r d η w, y) * f y :=
  classUniformCoVRadius (uniformCoVOn_of_geodesicFamily hF (isCompact_annulus Rlo R) hKP)

end MathlibExt.Analysis.Scattering.ClassCoVBridge3D
