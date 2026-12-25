/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D

/-!
Axiom audit test twin for `PartialDataSemilinearCalderon3D` (Track E Rung 3: Krupchyk–Uhlmann
2020 / LLLS 2021 flat-face local partial-data `Γ × Γ` simultaneous inductive uniqueness for
realizable weak `H¹ ∩ C` 3D polynomial semilinear Calderón `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0`).
-/

namespace MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D.laplacianR_faceHarmCos_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacianR_faceHarmCos_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D.laplacianR_faceHarmSin_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacianR_faceHarmSin_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D.exists_tangential_ortho_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tangential_ortho_R3

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D.intervalIntegral_mul_cos_eq_zero_of_one_sub_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intervalIntegral_mul_cos_eq_zero_of_one_sub_cos

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D.boxFourier3D_foldCoord0_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxFourier3D_foldCoord0_eq

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D.partialData_poly_semilinear_simultaneous_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialData_poly_semilinear_simultaneous_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D.concrete_partialData_poly_semilinear_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_partialData_poly_semilinear_witness_3D

end MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D
