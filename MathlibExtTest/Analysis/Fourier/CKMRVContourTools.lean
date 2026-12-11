/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVContourTools

namespace MathlibExtTest.Analysis.Fourier.CKMRVContourTools

open MathlibExt.Analysis.Fourier.CKMRVContourTools

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVContourTools.exists_schwartzMap_gaussianIntegral_quant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_schwartzMap_gaussianIntegral_quant

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVContourTools.fourier_gaussian_eight_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_gaussian_eight_mul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVContourTools.sl2z_im_gt_half_re_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sl2z_im_gt_half_re_int

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVContourTools.global_cocycle_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_cocycle_extension

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVContourTools.global_cocycle_poly_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_cocycle_poly_bound

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVContourTools.fourierCoeffAt_eq_of_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierCoeffAt_eq_of_periodic

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVContourTools.norm_fourierCoeffAt_le_of_poly_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourierCoeffAt_le_of_poly_bound

end MathlibExtTest.Analysis.Fourier.CKMRVContourTools
