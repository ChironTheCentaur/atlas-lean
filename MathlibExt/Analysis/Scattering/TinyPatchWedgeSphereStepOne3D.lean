/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D
public import MathlibExt.Analysis.Scattering.NotchedTinyPatchCollarStep3D

/-!
# AH91 step 1 discharged on the concrete local data

`AH88N` (`NotchedTinyPatchCollarStep3D.notchedTinyPatchCollarStep`) proves
`NotchedTinyPatchCollarStep L ρ c` with no hypotheses. Through
`tinyPatchCollarStep_withAH94Local_iff` this is `AH91`'s `TinyPatchCollarStep` for the instance
`withAH94Local I`, for every choice of the outer and full levels.

## Results

* `tinyPatchCollarStep_withAH94Local`: step 1 holds for `withAH94Local I`, unconditionally.
* `tiny_patch_wedge_sphere_calderon_3D_stepOne` (CONDITIONAL on steps 2-4 only): the `AH91`
  capstone with concrete local data and step 1 proved.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereStepOne3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
open MathlibExt.Analysis.Scattering.NotchedTinyPatchLocalData3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereLocalData3D

variable {L ρ : ℝ} {c : R3}

/-- **AH91 step 1, proved** for the concrete `AH94` local data (`AH88N`). -/
theorem tinyPatchCollarStep_withAH94Local (I : AH91DataInterface L ρ c) :
    TinyPatchCollarStep (withAH94Local I) :=
  (tinyPatchCollarStep_withAH94Local_iff I).2
    (NotchedTinyPatchCollarStep3D.notchedTinyPatchCollarStep L ρ c)

/-- **AH91 with `AH94` local data and step 1 proved (CONDITIONAL on steps 2-4).** A known zero
collar near the accessible boundary `A`, both potentials well posed on `Ω`, `D` and `G`, and
equal weak DtN pairings for `C²` sources vanishing near `∂Ω` outside `A ∩ VD` and `C²` receivers
vanishing near `∂Ω` outside `A ∩ VN` (`VD, VN` open, each meeting the open front face) give
`q₁ = q₂` on the notched cube. -/
theorem tiny_patch_wedge_sphere_calderon_3D_stepOne (hL : 0 < L)
    (I : AH91DataInterface L ρ c)
    (hwedge : WedgeLiftStep (withAH94Local I)) (hkelvin : KelvinGlueStep (withAH94Local I))
    (hfull : FullDataStep (withAH94Local I))
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : NotchedTinyPatchLocalData3D.localWP L ρ c q₁)
    (hW₂ : NotchedTinyPatchLocalData3D.localWP L ρ c q₂)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hF₁ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₁)))
    (hF₂ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₂)))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : ∀ g h : R3 → ℝ,
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VD) g →
      VanishesNearBdryOutside (notchedCube L ρ c) (accessibleBdry L ρ c ∩ VN) h →
      localPairing L ρ c q₁ g h = localPairing L ρ c q₂ g h) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x :=
  tiny_patch_wedge_sphere_calderon_3D_ah94Local hL I
    (NotchedTinyPatchCollarStep3D.notchedTinyPatchCollarStep L ρ c) hwedge hkelvin hfull
    hcl hU hAU hcollar hW₁ hW₂ hO₁ hO₂ hF₁ hF₂ hVD hVN hDne hNne hdata

end MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereStepOne3D
