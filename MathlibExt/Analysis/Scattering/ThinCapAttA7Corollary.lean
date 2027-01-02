/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttA7Shell
public import MathlibExt.Analysis.Scattering.ThinCapAttW3D

/-!
# Injectivity of the attenuated X-ray transform on the shell (`BR-13n`, corollary `AttA7`)

`AttW` turns an attenuation into a weight of the shell with values in `ℝ¹`, equal on each chord to
a nonzero constant times `exp(-∫_t^b a)`. Applying `WA7` at `N = 1` to `f` placed in `ℝ¹` gives the
injectivity of the attenuated transform. At `a = 0` this recovers the unweighted `A7`
(`ThinCapAttDefs3D.attA7_zero`).

## Main results

* `attA7_of : AttWStatement → WA7Statement → AttA7Statement`.
* `attA7 : AttA7Statement`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707-1750.
-/

@[expose] public section

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttA7Shell
open MathlibExt.Analysis.Scattering.ThinCapAttW3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapAttA7Corollary

/-- **`AttA7` from `AttW` and `WA7`.** Put `f` in `ℝ¹`; on each chord the weight of `AttW` acts as
`κ exp(-∫_t^b a)`, so the weighted integral is `κ` times the attenuated one, which vanishes. -/
theorem attA7_of (hW : AttWStatement) (h7 : WA7Statement) : AttA7Statement := by
  intro G r₀ R c₀ C M att hG hr₀ hr₀R hc₀ hC hM hg hconv hatt f hfc hI
  obtain ⟨W, hWs, hWch⟩ := hW G r₀ R c₀ C M att hG hr₀ hr₀R hc₀ hC hM hg hconv hatt
  set f₁ : E3 → Vec 1 := fun z => f z • EuclideanSpace.single 0 1 with hf₁
  have hf₁c : ContinuousOn f₁ (outerShell3D r₀ R) := hfc.smul continuousOn_const
  have hI₁ : WShellXRayVanishes G (metricDeriv G) r₀ R W f₁ := by
    intro γ γ' γ'' a b hab hγ hγa hγb
    obtain ⟨κ, -, hκ⟩ := hWch γ γ' γ'' a b hab hγ hγa hγb
    have hpt : ∀ t ∈ uIcc a b, W (γ t) (γ' t) (f₁ (γ t)) =
        (κ * (rexp (-∫ s in t..b, att (γ s)) * f (γ t))) • EuclideanSpace.single 0 1 := by
      intro t ht
      rw [uIcc_of_le hab.le] at ht
      rw [hκ t ht, hf₁, smul_smul, mul_assoc]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_const_mul, hI γ γ' γ'' a b hab hγ hγa hγb, mul_zero, zero_smul]
  intro z hz
  have h := congrArg (fun v : Vec 1 => v 0)
    (h7 1 G r₀ R c₀ C M W hG hr₀ hr₀R hc₀ hC hM hg hconv hWs f₁ hf₁c hI₁ z hz)
  simpa [hf₁] using h

/-- **`AttA7`**: the attenuated X-ray transform of the shell is injective on continuous functions,
for a `C³` metric with the collar bounds and convex spheres and any `C³` attenuation. -/
theorem attA7 : AttA7Statement := attA7_of attW wa7

end MathlibExt.Analysis.Scattering.ThinCapAttA7Corollary
