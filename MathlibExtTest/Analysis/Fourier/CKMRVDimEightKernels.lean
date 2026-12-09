/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVDimEightKernels

namespace MathlibExtTest.Analysis.Fourier.CKMRVDimEightKernels

open MathlibExt.Analysis.Fourier.CKMRVDimEightKernels

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.PhiPlus_tau_S_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PhiPlus_tau_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.PhiMinus_tau_S_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PhiMinus_tau_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.exists_tendsto_PhiPlus_at_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tendsto_PhiPlus_at_self

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.exists_tendsto_PhiMinus_at_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tendsto_PhiMinus_at_self

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.exists_denom_bounds_on_strips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_denom_bounds_on_strips

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.kernel_bounds_of_denom_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_bounds_of_denom_bounds

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.exists_bound_on_line_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_on_line_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.exists_bound_on_detour_and_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_on_detour_and_ray

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEightKernels.exists_bound_lo_on_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_lo_on_ray

end MathlibExtTest.Analysis.Fourier.CKMRVDimEightKernels
