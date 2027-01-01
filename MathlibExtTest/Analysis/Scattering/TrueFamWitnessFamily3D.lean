/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D

/-! Axiom guards and the planted pair for `TrueFamWitnessFamily3D`: on the witness chart the
restated `TrueFam` is inhabited while the former `TrueFamAll` is empty. -/

namespace MathlibExtTest.Analysis.Scattering.TrueFamWitnessFamily3D

open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D
open MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D
open MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D.trueFam_fam40' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueFam_fam40

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D.trueFam_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueFam_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D.trueFam_nonempty_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueFam_nonempty_all

/-- W1: a true family on the headline's chart at every height `η ≤ 1/40`. -/
example : ∀ η (hη : η ∈ Set.Ioc 0 K₁.ηbar), η ≤ 1 / 40 →
    ∃ fam : ScatTensorDefs3D.CurveFamily (chart₁ η hη).ch, TrueFam K₁' fam :=
  trueFam_nonempty_all

/-- The pair: `TrueFam` inhabited, `TrueFamAll` empty, on the same chart. -/
example : (∃ fam : ScatTensorDefs3D.CurveFamily c40.ch, TrueFam K₁' fam) ∧
    ∀ fam : ScatTensorDefs3D.CurveFamily c40.ch, ¬ TrueFamAll K₁' fam :=
  ⟨trueFam_nonempty, trueFamAll_empty⟩

end MathlibExtTest.Analysis.Scattering.TrueFamWitnessFamily3D
