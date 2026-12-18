/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D

/-!
# Bukhgeim cross terms: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCrossTerms2D

open MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.bukhgeimMoment_eq_centreAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.bukhgeimMoment_eq_centreAvg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.centreAvg_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.centreAvg_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.crossTerm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.crossTerm_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.tendsto_eLpNorm_crossTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.tendsto_eLpNorm_crossTerm

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.enorm_le_cut_add_of_isCauchyType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.enorm_le_cut_add_of_isCauchyType

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.lintegral_row_le_of_isCauchyType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.lintegral_row_le_of_isCauchyType

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.enorm_kernelApply_le_of_isCauchyType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.enorm_kernelApply_le_of_isCauchyType

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.exists_bound_kernelApply_of_isCauchyType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.exists_bound_kernelApply_of_isCauchyType

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.measurable_toC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.measurable_toC

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.measurable_kernelApply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.measurable_kernelApply

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.tendsto_eLpNorm_crossTerm_cauchyType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCrossTerms2D.tendsto_eLpNorm_crossTerm_cauchyType

end MathlibExtTest.Analysis.Scattering.BukhgeimCrossTerms2D
