/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVModularTools

namespace MathlibExtTest.Analysis.Fourier.CKMRVModularTools

open MathlibExt.Analysis.Fourier.CKMRVModularTools

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVModularTools.hasDerivAt_K2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_K2

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVModularTools.K2_S_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms K2_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVModularTools.jInv_eq_K2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms jInv_eq_K2

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVModularTools.K2_eq_imp_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms K2_eq_imp_orbit

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVModularTools.tendsto_norm_jInv_atImInfty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_norm_jInv_atImInfty

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVModularTools.E₄_ne_zero_of_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms E₄_ne_zero_of_strip

end MathlibExtTest.Analysis.Fourier.CKMRVModularTools
