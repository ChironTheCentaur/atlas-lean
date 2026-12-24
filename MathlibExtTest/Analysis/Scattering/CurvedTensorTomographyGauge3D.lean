/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D.symm_eq_symDeriv_of_fibreDegreeLE_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symm_eq_symDeriv_of_fibreDegreeLE_one

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D.exists_eq_symDeriv_of_fibreDegreeLE_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_symDeriv_of_fibreDegreeLE_one

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D.exists_eq_symDeriv_of_xray_tensor_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_symDeriv_of_xray_tensor_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D.exists_eq_symDeriv_of_xray_tensor_tilt_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eq_symDeriv_of_xray_tensor_tilt_fibreProj

/-- In the flat case `μ = 0` the Christoffel symbols vanish. -/
example (k i j : Fin 3) (x : MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.Ed 3) :
    conformalChristoffel (fun _ => 0) k i j x = 0 := by
  simp [conformalChristoffel, MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.dμ]
