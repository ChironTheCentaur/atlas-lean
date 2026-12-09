/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVDimTwentyFour

namespace MathlibExtTest.Analysis.Fourier.CKMRVDimTwentyFour

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries
open MathlibExt.Analysis.Fourier.CKMRVDimTwentyFour

example (Dpos : GeneratingData 24 2 1) (Dneg : GeneratingData 24 2 (-1)) : CKMRV 24 2 :=
  ckmrv_dimTwentyFour_of_generatingData Dpos Dneg

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFour.ckmrv_dimTwentyFour_of_generatingData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ckmrv_dimTwentyFour_of_generatingData

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFour.functional_iff_zpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms functional_iff_zpow

end MathlibExtTest.Analysis.Fourier.CKMRVDimTwentyFour
