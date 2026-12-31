/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D

/-! Axiom guards for `UniformChartConstantsClass3D`. -/

namespace MathlibExtTest.Analysis.Scattering.UniformChartConstantsClass3D

open MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.abs_inv_apply_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_inv_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.fderiv_pull_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_pull_apply

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.abs_chr_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_chr_le

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.contDiff_ΨF' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_ΨF

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.isCompact_wBox' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_wBox

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.refSet_subset_wBox' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms refSet_subset_wBox

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.exists_chartGeom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_chartGeom

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.fderiv_Ψ_O' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_Ψ_O

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.fderiv_fderiv_Ψ_O' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_fderiv_Ψ_O

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.exists_Cref_class' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_Cref_class

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D.exists_Γs_le_class' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_Γs_le_class

end MathlibExtTest.Analysis.Scattering.UniformChartConstantsClass3D
