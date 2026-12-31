/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapAttA7Shell

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttA7Shell`

The pulled-back weight through the identity chart is the weight itself; the identity weight
pulls back to a ball weight; and axiom guards on `WA7` and its lemmas.
-/

open Metric Set
open scoped ContDiff
open MathlibExt.Analysis.Scattering.ThinCapAttA7Shell
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D

/-- Through the identity chart the pulled-back weight is the weight. -/
example (W : MWeight 2) (y u : E3) :
    chartWeight (OpenPartialHomeomorph.refl E3) W y u = W y u := by
  simp [chartWeight]

/-- The identity weight, pulled back through the identity chart, is a ball weight on the unit
ball. -/
example : IsBallWeight (chartWeight (OpenPartialHomeomorph.refl E3)
    (fun _ _ => ContinuousLinearMap.id ℝ (Vec 2))) 0 1 :=
  isBallWeight_chartWeight (by simpa using contDiffOn_id) (by simpa using contDiffOn_id)
    isOpen_univ contDiffOn_const (fun _ _ _ _ => isUnit_one) (by simp)

/-- `WA7` is proved outright. -/
example : WA7Statement := wa7

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA7Shell.wa7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wa7

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA7Shell.wchord_transfer' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wchord_transfer

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA7Shell.isBallWeight_chartWeight' depends on
 axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isBallWeight_chartWeight
