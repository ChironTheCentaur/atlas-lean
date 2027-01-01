/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorChartClassWitness3D

/-! Axiom guards for `TensorChartClassWitness3D` (step 6, class witness). -/

namespace MathlibExtTest.Analysis.Scattering.TensorChartClassWitness3D

open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClassWitness3D.mem₁' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem₁

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClassWitness3D.chartAt_nonempty' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chartAt_nonempty

/-- The witness class is the 5d class over the shared class `K₁`, with the margins of `K₁`. -/
example : K₁'.toChartClass = K₁ ∧ K₁.ηbar = 1 / 10 ∧ K₁.κmin = 1 / 2 := ⟨rfl, rfl, rfl⟩

end MathlibExtTest.Analysis.Scattering.TensorChartClassWitness3D
