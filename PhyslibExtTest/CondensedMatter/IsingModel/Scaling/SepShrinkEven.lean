/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepShrinkEven
public import Mathlib

/-!
# Tests for `Scaling.SepShrinkEven`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepShrinkEven

open StatMech.Ising.Scaling.SepExtension

/--
info: 'StatMech.Ising.Scaling.SepExtension.evenQr_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQr_eq_integral

/--
info: 'StatMech.Ising.Scaling.SepExtension.twoΨ_mem_sepSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoΨ_mem_sepSet

/--
info: 'StatMech.Ising.Scaling.SepExtension.continuousOn_param_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuousOn_param_integral

/--
info: 'StatMech.Ising.Scaling.SepExtension.continuousOn_evenQr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuousOn_evenQr

/--
info: 'StatMech.Ising.Scaling.SepExtension.evenQ_eq_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQ_eq_gaussian

/--
info: 'StatMech.Ising.Scaling.SepExtension.eq_zero_of_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_zero_of_gaussian

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepShrinkEven
