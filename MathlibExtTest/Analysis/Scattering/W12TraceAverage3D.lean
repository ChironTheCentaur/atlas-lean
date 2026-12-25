/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12TraceAverage3D

open MathlibExt.Analysis.Scattering.W12TraceAverage3D

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.avgT_mono_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avgT_mono_Icc

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.avgT_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avgT_add_left

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.avgT_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avgT_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.avgT_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms avgT_const

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.ofReal_two_sqrt_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_two_sqrt_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.tendsto_zero_of_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_zero_of_le_four

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.lintegral_majorant_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_majorant_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.tendsto_avg_of_frameBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_avg_of_frameBound

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceAverage3D.W12TraceDecay_of_frameBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms W12TraceDecay_of_frameBound
