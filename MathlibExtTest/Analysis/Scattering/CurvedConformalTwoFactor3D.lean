/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D`

Axiom guards, and the identity behind the change of background on a concrete pair of factors.
-/

open MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

/-- With `f₁ = 1`, `f₂ = 3`: `e^{2·2} e^{2·1} g = e^{2·3} g`. -/
example (g : MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.Form3D) :
    conformalChange (fun _ => (3 : ℝ) - 1) (conformalChange (fun _ => 1) g) =
      conformalChange (fun _ => 3) g :=
  conformalChange_sub (fun _ => 1) (fun _ => 3) g

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D.two_factor_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_factor_rigidity
/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D.conformalChange_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalChange_sub
/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D.smoothMetric_conformalChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothMetric_conformalChange
