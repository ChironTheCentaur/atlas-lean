/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightNecessity3D

/-!
# Axiom Hygiene Tests for `LimitingCarlemanWeightNecessity3D` (AH83 necessity rungs)
-/

open MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ricci_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ricci_identity

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.riem4_contract_of_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riem4_contract_of_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.chr2_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chr2_symm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ricci_identity_chr2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ricci_identity_chr2

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ric4_eq_sum_riem4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ric4_eq_sum_riem4

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.riem4_chr2_contract_of_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riem4_chr2_contract_of_parallel

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nilM_dCommute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilM_dCommute

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prodM_dCommute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodM_dCommute

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nilM_gSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilM_gSymm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prodM_gSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodM_gSymm
