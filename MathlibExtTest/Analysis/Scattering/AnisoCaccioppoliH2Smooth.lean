/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth

/-!
# Axiom Verification for `AnisoCaccioppoliH2Smooth` (AH79B rung 3b)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.AnisoCaccioppoliH2Smooth

open MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.inner_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inner_gradient

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.gradient_eq_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradient_eq_comp

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.contDiff_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_gradient

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.hasCompactSupport_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasCompactSupport_gradient

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.tsupport_gradient_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tsupport_gradient_subset

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.fderiv_gradient_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_gradient_apply

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.gradient_sq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradient_sq_mul

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.key_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms key_ineq

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.hasCompactSupport_of_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasCompactSupport_of_zero

/-- info: 'MathlibExt.Analysis.Scattering.AnisoCaccioppoliH2Smooth.caccioppoli_h2_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms caccioppoli_h2_dir

end MathlibExtTest.Analysis.Scattering.AnisoCaccioppoliH2Smooth
