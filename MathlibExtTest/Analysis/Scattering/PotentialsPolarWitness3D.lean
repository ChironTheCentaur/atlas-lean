/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PotentialsPolarWitness3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PotentialsPolarWitness3D`
-/

open MathlibExt.Analysis.Scattering.PotentialsPolarWitness3D

/-- The witness point is in the region and the field is nonzero there. -/
example : (!₂[Real.log (20 / 19), 0, 0] : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.E3) ∈
    MathlibExt.Analysis.Scattering.PolarCapScatChart3D.witnessChart.region :=
  witness_field_ne_zero.1

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsPolarWitness3D.polar_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_witness

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsPolarWitness3D.witness_field_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_field_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsPolarWitness3D.witness_dsF_mem_potSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_dsF_mem_potSpace
