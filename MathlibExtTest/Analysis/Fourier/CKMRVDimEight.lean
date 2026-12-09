/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVDimEight

namespace MathlibExtTest.Analysis.Fourier.CKMRVDimEight

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries
open MathlibExt.Analysis.Fourier.CKMRVDimEight

example (Dpos : GeneratingData 8 1 1) (Dneg : GeneratingData 8 1 (-1)) : CKMRV 8 1 :=
  ckmrv_dimEight_of_generatingData Dpos Dneg

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEight.ckmrv_dimEight_of_generatingData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ckmrv_dimEight_of_generatingData

example : CKMRV 8 1 := ckmrv_dimEight

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimEight.ckmrv_dimEight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ckmrv_dimEight

end MathlibExtTest.Analysis.Fourier.CKMRVDimEight
