/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D

open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D.cutH1_sub_cutH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutH1_sub_cutH1

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D.isCut_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCut_sub

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D.conjForm_eq_of_equalDtN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjForm_eq_of_equalDtN

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D.conjForm_iso_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjForm_iso_eq_integral
