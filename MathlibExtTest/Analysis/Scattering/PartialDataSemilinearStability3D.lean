/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D

/-!
Axiom audit test twin for `PartialDataSemilinearStability3D` (Track E Rung 4: explicit
logarithmic `O((log(1/δ))^{-2/5})` interior and folded `H⁻¹` stability for local
partial-data `Γ × Γ` 3D polynomial semilinear Calderón `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0`).
-/

namespace MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.norm_embH1_faceHarmCos_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_embH1_faceHarmCos_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.norm_embH1_faceHarmSin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_embH1_faceHarmSin_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.intervalIntegral_mul_cos_two_pi_m_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intervalIntegral_mul_cos_two_pi_m_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.boxIntegral_mul_cos_two_pi_m_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxIntegral_mul_cos_two_pi_m_le

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.partialData_one_sub_cos_fourier_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialData_one_sub_cos_fourier_bound

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.partialData_poly_semilinear_folded_Hminus1_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialData_poly_semilinear_folded_Hminus1_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.partialData_poly_semilinear_interior_Hminus1_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partialData_poly_semilinear_interior_Hminus1_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D.concrete_partialData_poly_semilinear_stability_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_partialData_poly_semilinear_stability_witness_3D

end MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D
