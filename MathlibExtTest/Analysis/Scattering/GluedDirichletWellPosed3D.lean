/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D

/-!
# Axiom Verification for `GluedDirichletWellPosed3D` (`AH94-WP`, rung R5)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.GluedDirichletWellPosed3D

open MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.closedBall_subset_openCube3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms closedBall_subset_openCube3

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedCubeSide_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedCubeSide_pos

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedDomain_subset_openCube3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedDomain_subset_openCube3

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.toLInfReal_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms toLInfReal_ae_eq

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedSchrodWP_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedSchrodWP_of_ge

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedSchrodWP_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedSchrodWP_of_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.noZeroDirichletEigenDom_of_wellPosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms noZeroDirichletEigenDom_of_wellPosed

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedNoZeroDirichletEigen_of_wp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedNoZeroDirichletEigen_of_wp

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedSchrodWP_of_noZeroDirichletEigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedSchrodWP_of_noZeroDirichletEigen

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedSchrodWP_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedSchrodWP_iff

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedSchrodWP_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedSchrodWP_forall

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedCalderon_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedCalderon_of_ge

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedCalderon_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedCalderon_of_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D.gluedCalderon_of_noZeroDirichletEigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gluedCalderon_of_noZeroDirichletEigen

end MathlibExtTest.Analysis.Scattering.GluedDirichletWellPosed3D
