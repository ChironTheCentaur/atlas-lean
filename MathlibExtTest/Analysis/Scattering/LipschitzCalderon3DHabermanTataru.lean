/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru

set_option autoImplicit false

/-! # Axiom verification tests for `LipschitzCalderon3DHabermanTataru` (AH60) -/

open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.ht_pointwise_2d_avg_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ht_pointwise_2d_avg_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.haberman_tataru_avg_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_tataru_avg_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.exists_good_ht_params_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_good_ht_params_3D

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.embH1_mem_H10Box3_of_C1_compact_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms embH1_mem_H10Box3_of_C1_compact_support

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.ht_c1_cgo_quasimode_exists_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ht_c1_cgo_quasimode_exists_3D

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.c1_exact_weak_alessandrini_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms c1_exact_weak_alessandrini_3D

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.haberman_tataru_c1_calderon_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_tataru_c1_calderon_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.haberman_tataru_c1_strict_separation_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_tataru_c1_strict_separation_witness_3D

/--
info: 'MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru.haberman_tataru_c1_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_tataru_c1_calderon_3D_capstone
