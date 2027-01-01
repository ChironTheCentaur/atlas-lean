/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellBumpWitness3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellBumpWitness3D`

* Non-vacuity beyond the flat case: the 5d class `Kb'` has a chart with the metric
  `G_ε = (1 + sin z₀ / 20) ⟪·,·⟫` at the height `η̄`, and `G_ε` is not constant.
* Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.ShellBumpWitness3D

open Set
open MathlibExt.Analysis.Scattering.ShellBumpWitness3D

/-- A chart of the 5d class whose metric is the bumped, non-constant `G_ε`. -/
example : ∃ c : MathlibExt.Analysis.Scattering.LocalInjectivity3D.ChartAt Kb',
    c.G = Gb ∧ ∃ z w, c.G z ≠ c.G w := by
  obtain ⟨c, -, hG⟩ := bump_chartAt Kb'.ηbar ⟨Kb'_ηbar_pos, le_rfl⟩
  obtain ⟨z, w, h⟩ := bump_not_const
  exact ⟨c, hG, z, w, hG ▸ h⟩

/-- The metric of the witness is `(1 + sin z₀ / 20) ⟪·,·⟫`. -/
example (z u w : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.E3) :
    Gb z u w = (1 + 1 / 20 * Real.sin (z 0)) * inner ℝ u w := by
  rw [Gb_apply]; rfl

/--
info: 'MathlibExt.Analysis.Scattering.ShellBumpWitness3D.bump_conv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellBumpWitness3D.bump_conv

/--
info: 'MathlibExt.Analysis.Scattering.ShellBumpWitness3D.bump_class' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellBumpWitness3D.bump_class

/--
info: 'MathlibExt.Analysis.Scattering.ShellBumpWitness3D.bump_chartAt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellBumpWitness3D.bump_chartAt

/--
info: 'MathlibExt.Analysis.Scattering.ShellBumpWitness3D.bump_not_const' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellBumpWitness3D.bump_not_const

/--
info: 'MathlibExt.Analysis.Scattering.ShellBumpWitness3D.smoothMetric_Gb' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellBumpWitness3D.smoothMetric_Gb

/-- The bump class exports its explicit constants (REVIEW_1794_H3 B1). -/
example : Kb.κmin = 1 / 5 ∧ Kb.cG = 19 / 20 :=
  ⟨Kb_κmin, by rw [Kb_cG]; norm_num [ε]⟩

/--
info: 'MathlibExt.Analysis.Scattering.ShellClassBridge3D.shell_classBridge_of_consts' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellClassBridge3D.shell_classBridge_of_consts

end MathlibExtTest.Analysis.Scattering.ShellBumpWitness3D
