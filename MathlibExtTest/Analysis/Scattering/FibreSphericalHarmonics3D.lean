/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonics3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.fibreProj_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibreProj_add

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.fibreProj_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibreProj_smul

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.fibreProj_eq_evalE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibreProj_eq_evalE

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sphProjPoly_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphProjPoly_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.harmBasis_orthonormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harmBasis_orthonormal

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_sub_sphProj_mul_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sub_sphProj_mul_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sphProjPoly_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphProjPoly_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sphProjPoly_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphProjPoly_mem

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.polyL2_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polyL2_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.eq_zero_of_forall_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_forall_sphere

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sphProj_smul_arg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphProj_smul_arg

/-- `fibreProj k` is linear on continuous functions. -/
example (k : ℕ) (g g' : C(Phase 3, ℝ)) (c : ℝ) :
    fibreProjL k (c • g + g') = c • fibreProjL k g + fibreProjL k g' := by
  simp
