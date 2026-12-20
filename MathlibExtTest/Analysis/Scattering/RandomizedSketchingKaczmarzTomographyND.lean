/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND

/-!
# Axiom-Hygiene Tests for `RandomizedSketchingKaczmarzTomographyND`

Verifies that every theorem of the randomized Kaczmarz / sketching module (Track V, rung V3) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND

open MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.inner_kaczStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_kaczStep

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.kaczStep_sub_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kaczStep_sub_sq

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.frob_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frob_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.prob_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prob_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.sum_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_prob

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.residSq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms residSq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.residSq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms residSq_le

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.expected_step_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expected_step_le

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.expected_step_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expected_step_eq

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.sum_pathWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_pathWeight

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.expErr_eq_sum_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expErr_eq_sum_paths

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.le_frob_of_lowerFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_frob_of_lowerFrame

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.expErr_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expErr_le

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.strohmer_vershynin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strohmer_vershynin

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.expErr_le_noise_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expErr_le_noise_floor

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.expErr_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expErr_tendsto_zero

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.norm_fwd_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fwd_sq

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.exists_lowerFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_lowerFrame

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.stdBasis_expErr_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stdBasis_expErr_eq

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.inner_sketchRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.inner_sketchRows

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.sketchData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.sketchData_eq

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.sketch_lowerFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.sketch_lowerFrame

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.frob_eq_sum_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.frob_eq_sum_basis

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.frob_sketch_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.frob_sketch_le

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.frob_sketch_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.frob_sketch_ge

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.sketched_strohmer_vershynin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.sketched_strohmer_vershynin

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.sketch_solve_residual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.sketch_solve_residual_le

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.lsResid_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.lsResid_consistent

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.sketch_exact_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.sketch_exact_recovery

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Sketch.exists_lsResid_minimizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Sketch.exists_lsResid_minimizer

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Rademacher.sgn_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rademacher.sgn_sq

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Rademacher.sum_sgn_mul_sgn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rademacher.sum_sgn_mul_sgn

/--
info: 'MathlibExt.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND.Rademacher.rademacher_sketch_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rademacher.rademacher_sketch_mean

end MathlibExtTest.Analysis.Scattering.RandomizedSketchingKaczmarzTomographyND
