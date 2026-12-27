/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann

/-!
# Verification Test Twin: Partial-Data 3D Calderón via Bukhgeim–Uhlmann & Heck–Wang (AH39)

Verifies type-checking and strict standard-axiom hygiene (`[propext, Classical.choice, Quot.sound]`)
for all 12 public theorems of `PartialDataCalderon3DBukhgeimUhlmann.lean`:
- Exact 3D Bukhgeim–Uhlmann strictly-convex Carleman identity & complex Schrödinger estimate
  with half-boundary terms (`buConjOpC_exp_mul`, `bukhgeim_uhlmann_carleman_identity_3D_real`,
  `bukhgeim_uhlmann_carleman_estimate_3D_complex`).
- Half-boundary Alessandrini–Carleman bound, uniform positive-octant cone ball orthogonality,
  and Bukhgeim–Uhlmann (2002) 3D partial-data uniqueness (`exists_posOctant_orth_of_mem_ball`,
  `bukhgeim_uhlmann_partial_alessandrini_bound_3D`, `bukhgeim_uhlmann_fourier_cone_bound_3D`,
  `bukhgeim_uhlmann_partial_data_uniqueness_3D`).
- Conical `N = 48` Hadamard propagation, 3D Plancherel tail split, and explicit Heck–Wang (2006)
  double-logarithmic half-boundary stability (`conical_hadamard_fourier_propagation_3D`,
  `plancherel_box_fourier_split_3D`, `heck_wang_cone_to_L2_double_log_3D`,
  `heck_wang_partial_data_double_log_stability_3D`), plus the capstone.
-/

open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann

#check partial_data_calderon_3d_bukhgeim_uhlmann_capstone
#check @bukhgeim_uhlmann_carleman_identity_3D_real
#check @bukhgeim_uhlmann_carleman_estimate_3D_complex
#check @bukhgeim_uhlmann_partial_alessandrini_bound_3D
#check @bukhgeim_uhlmann_partial_data_uniqueness_3D
#check @heck_wang_partial_data_double_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.buConjOpC_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms buConjOpC_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.bukhgeim_uhlmann_carleman_identity_3D_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bukhgeim_uhlmann_carleman_identity_3D_real

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.bukhgeim_uhlmann_carleman_estimate_3D_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bukhgeim_uhlmann_carleman_estimate_3D_complex

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.exists_posOctant_orth_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_posOctant_orth_of_mem_ball

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.bukhgeim_uhlmann_partial_alessandrini_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bukhgeim_uhlmann_partial_alessandrini_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.bukhgeim_uhlmann_fourier_cone_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bukhgeim_uhlmann_fourier_cone_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.conical_hadamard_fourier_propagation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conical_hadamard_fourier_propagation_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.plancherel_box_fourier_split_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plancherel_box_fourier_split_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.bukhgeim_uhlmann_partial_data_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bukhgeim_uhlmann_partial_data_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.heck_wang_cone_to_L2_double_log_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heck_wang_cone_to_L2_double_log_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.heck_wang_partial_data_double_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heck_wang_partial_data_double_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann.partial_data_calderon_3d_bukhgeim_uhlmann_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partial_data_calderon_3d_bukhgeim_uhlmann_capstone
