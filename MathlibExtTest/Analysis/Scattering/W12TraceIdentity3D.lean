/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12TraceIdentity3D

open MathlibExt.Analysis.Scattering.W12TraceIdentity3D

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceIdentity3D.trace_rankOneInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_rankOneInt

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceIdentity3D.norm_trace_rankOneInt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_trace_rankOneInt_le

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceIdentity3D.trNormB_rankOneInt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormB_rankOneInt_le

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceIdentity3D.hasSum_norm_inner_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_norm_inner_sq

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceIdentity3D.summable_norm_inner_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_norm_inner_mul

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceIdentity3D.countable_of_hilbertBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_of_hilbertBasis

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceIdentity3D.countable_wIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_wIdx

/--
info: 'MathlibExt.Analysis.Scattering.W12TraceIdentity3D.trNormW_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormW_eq
