/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12AdjointFrame3D

open MathlibExt.Analysis.Scattering.W12AdjointFrame3D

/--
info: 'MathlibExt.Analysis.Scattering.W12AdjointFrame3D.fourier_star_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_star_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12AdjointFrame3D.opA_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms opA_star

/--
info: 'MathlibExt.Analysis.Scattering.W12AdjointFrame3D.inner_habPhaseDot_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_habPhaseDot_conj

/--
info: 'MathlibExt.Analysis.Scattering.W12AdjointFrame3D.adjoint_opT_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_opT_apply

/--
info: 'MathlibExt.Analysis.Scattering.W12AdjointFrame3D.formR_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms formR_conj

/--
info: 'MathlibExt.Analysis.Scattering.W12AdjointFrame3D.adjoint_opT_formR_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_opT_formR_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.W12AdjointFrame3D.habRealise6_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habRealise6_conj

/--
info: 'MathlibExt.Analysis.Scattering.W12AdjointFrame3D.adjoint_fixed_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_fixed_conj
