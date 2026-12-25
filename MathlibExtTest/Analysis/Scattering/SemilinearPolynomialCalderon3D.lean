/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D

/-!
Axiom audit test twin for `SemilinearPolynomialCalderon3D` (Track E Rung 2: Feizmohammadi–Oksanen
2020 / Lassas–Liimatainen–Lin–Salo 2021 simultaneous inductive uniqueness and optimal
`O((log(1/δ))⁻¹)` logarithmic `H⁻¹(Q_L)` stability for realizable weak `H¹ ∩ C` 3D polynomial
semilinear Calderón `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0`).
-/

namespace MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.exists_unique_polySemilinear_fixedPoint_CB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_polySemilinear_fixedPoint_CB

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearSolH1_weak_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakPolySemilinearSolH1_weak_pde

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearDtN_harmonic_test_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakPolySemilinearDtN_harmonic_test_eq

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.weakPolySemilinearSolC_sub_bound_of_agree_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakPolySemilinearSolC_sub_bound_of_agree_lt

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.poly_semilinear_higher_order_linearization_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poly_semilinear_higher_order_linearization_bound

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.poly_semilinear_calderon_fourier_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poly_semilinear_calderon_fourier_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.poly_semilinear_calderon_simultaneous_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poly_semilinear_calderon_simultaneous_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.poly_semilinear_calderon_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poly_semilinear_calderon_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D.concrete_poly_semilinear_calderon_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_poly_semilinear_calderon_witness_3D

end MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
