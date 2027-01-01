/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.ScatCutOpL23D

/-!
# Tests for `ScatCutOpL23D`: axiom guards and non-vacuity checks

Confirms that all five main exports of `ScatCutOpL23D` (`cutNormalOp_boxH1_le`,
`cutNormalOp_hFroz_L2`, `cutNormalOpL2_commutator_boxH1_le`, `boxH1_add_le`, `boxH1_sub_le`)
depend only on `[propext, Classical.choice, Quot.sound]`, and checks basic non-vacuity on `0`.
-/

namespace MathlibExtTest.Analysis.Scattering.ScatCutOpL23D

open MathlibExt.Analysis.Scattering.ScatCutOpL23D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (L2S)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (boxH1)

private theorem touch {P : Prop} (_ : P) : True := trivial

/-- Non-vacuity: `boxH1_add_le` applies concretely to `0 : L2S`. -/
example (h0 : WIntS6 (0 : L2S)) : boxH1 ((0 : L2S) + 0) ≤ boxH1 0 + boxH1 0 :=
  boxH1_add_le h0 h0

/-- Combined axiom guard covering all five main exports of `ScatCutOpL23D` in one traversal. -/
theorem all_exports_axiom_guard : True ∧ True ∧ True ∧ True ∧ True :=
  ⟨touch @cutNormalOp_boxH1_le, touch @cutNormalOp_hFroz_L2,
    touch @cutNormalOpL2_commutator_boxH1_le, touch @boxH1_add_le, touch @boxH1_sub_le⟩

/--
info: 'MathlibExtTest.Analysis.Scattering.ScatCutOpL23D.all_exports_axiom_guard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_exports_axiom_guard

end MathlibExtTest.Analysis.Scattering.ScatCutOpL23D
