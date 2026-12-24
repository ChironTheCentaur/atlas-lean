/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.InnerProductSpace.PhaseRetrieval23C7

set_option autoImplicit false

open MathlibExt.Analysis.InnerProductSpace.PhaseRetrieval23C7

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PhaseRetrieval23C7.phase_retrieval_23_vectors_C7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_retrieval_23_vectors_C7

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PhaseRetrieval23C7.exists_phase_retrievable_frame_23_C7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_phase_retrievable_frame_23_C7

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PhaseRetrieval23C7.pure_state_ic_23_C7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pure_state_ic_23_C7

/--
info: 'MathlibExt.Analysis.InnerProductSpace.PhaseRetrieval23C7.phase_retrieval_23_C7_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_retrieval_23_C7_capstone
