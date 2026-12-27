/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ActiveResolventBounds3D

/-!
# Axiom-Guard Tests for `ActiveResolventBounds3D` (AH4)

Verifies that every headline theorem in `MathlibExt.Analysis.Scattering.ActiveResolventBounds3D`
depends strictly on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.contrastLip_eq_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.contrastLip_eq_elem

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_neumann' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_neumann

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_of_contrast_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_of_contrast_mul

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_nearPassive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_nearPassive

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_nearDamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_nearDamped

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_inverse_of_approxInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_inverse_of_approxInv

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_jointBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.isUnit_and_norm_lsResolvent_le_jointBox

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.norm_sub_le_rate_of_noisy_farField_active_elemThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.norm_sub_le_rate_of_noisy_farField_active_elemThreshold

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.noisy_stability_nearPassive_elemThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.noisy_stability_nearPassive_elemThreshold

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.noisy_stability_damped_elemThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.noisy_stability_damped_elemThreshold

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.noisy_stability_activeBand_elemThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.noisy_stability_activeBand_elemThreshold

/--
info: 'MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.active_resolvent_bounds_closed_form_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ActiveResolventBounds3D.active_resolvent_bounds_closed_form_capstone
