/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCocycleSpectrum

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.cocycle_mulVec_eq_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cocycle_mulVec_eq_pair

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.wronskian_const_of_cocycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_const_of_cocycle

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.exists_unitCircle_eigenvector_of_det_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unitCircle_eigenvector_of_det_eq_one

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.exists_bloch_solution_of_abs_trace_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bloch_solution_of_abs_trace_le_two

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.mem_spectrum_almostMathieuCLM_of_abs_trace_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_spectrum_almostMathieuCLM_of_abs_trace_le_two
