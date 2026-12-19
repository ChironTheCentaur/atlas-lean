/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass

/-!
# Finite-dimensional model classes are visible: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass` depends only on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.FiniteDimVisibleModelClass

open MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.norm_lineKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lineKernel

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.norm_lineKernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lineKernel_le

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.hasDerivAt_lineKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_lineKernel

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.lineKernel_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineKernel_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.fourierLine_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierLine_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.continuous_lineKernel_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lineKernel_inner

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.norm_lineKernel_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lineKernel_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.differentiable_fourierLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_fourierLine

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.fourier_eq_zero_of_eqOn_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_zero_of_eqOn_ball

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.eq_zero_of_spectralProj_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_spectralProj_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.exists_visibleOn_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_visibleOn_of_finiteDimensional

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.exists_closedForm_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_closedForm_of_finiteDimensional

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass.finiteDimensional_visible_of_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finiteDimensional_visible_of_ewald

end MathlibExtTest.Analysis.Scattering.FiniteDimVisibleModelClass
