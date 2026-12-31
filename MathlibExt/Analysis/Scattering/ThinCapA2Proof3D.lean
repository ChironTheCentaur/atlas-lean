/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapInvExp3D
public import MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D

/-!
# Piece `A2` of the thin-cap route, proved

`a2 : A2Statement`: `exists_isGeodesicFamily_near_rest` gives the geodesic family that
`FamilyNearRest` asks for, and `a2_of_familyNearRest` (`ThinCapInvExp3D`) does the rest.
-/

@[expose] public section

open Set Metric

namespace MathlibExt.Analysis.Scattering.ThinCapA2Proof3D

open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapInvExp3D
open MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D

/-- Every `C³` metric has a geodesic family on `ℝ³` whose launch domain contains `(x₁, 0)`. -/
theorem familyNearRest : FamilyNearRest := fun g x₁ hg => by
  obtain ⟨C, S, P, δ, φ, r, hr, hF, hP⟩ :=
    exists_isGeodesicFamily_near_rest hg.smooth hg.coercive x₁
  exact ⟨C, S, P, δ, 2, φ, hF, hP (mem_ball_self hr)⟩

/-- **`A2` holds.** -/
theorem a2 : A2Statement := a2_of_familyNearRest familyNearRest

end MathlibExt.Analysis.Scattering.ThinCapA2Proof3D
