/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz

/-!
# DT master theorem with the 2D Helmholtz pillar: API checks

Every theorem of `GlobalNonlinearDiffractionTomography2DHelmholtz` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz.nonlinear_diffraction_tomography_2D_helmholtz_pillar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz.nonlinear_diffraction_tomography_2D_helmholtz_pillar

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz.nonlinear_diffraction_tomography_2D_helmholtz_pillar_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz.nonlinear_diffraction_tomography_2D_helmholtz_pillar_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz.closedForm_nonlinear_diffraction_tomography_master_theorem_with_2D_helmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz.closedForm_nonlinear_diffraction_tomography_master_theorem_with_2D_helmholtz

/--
info: 'MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz.nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz.nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded
