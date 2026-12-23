/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation

open MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation

/--
info: 'MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation.mollify_eq_zero_of_ae_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mollify_eq_zero_of_ae_ball

/--
info: 'MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation.contDiff_re_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_re_mollify

/--
info: 'MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation.ae_zero_ball_of_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_zero_ball_of_near

/--
info: 'MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation.ae_eq_zero_of_weaklyHarmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_weaklyHarmonic
