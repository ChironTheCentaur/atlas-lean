/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVInterpReduction

namespace MathlibExtTest.Analysis.Fourier.CKMRVInterpReduction

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVInterpReduction

example {n : ℕ} (f : RadialSchwartz n) :
    (radialEvenPart f).1 + (radialOddPart f).1 = f.1 :=
  radialEvenPart_add_radialOddPart f

example {n k₀ : ℕ} [NeZero n]
    (Bpos : EigenInterpBasis n k₀ 1) (Bneg : EigenInterpBasis n k₀ (-1)) :
    Function.Surjective (forwardMap n k₀) :=
  surjective_forwardMap_of_eigen_bases Bpos Bneg

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpReduction.hasSum_schwartzSeries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_schwartzSeries

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpReduction.surjective_forwardMap_of_eigen_bases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_forwardMap_of_eigen_bases

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpReduction.interpRemainderCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interpRemainderCLM_apply

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpReduction.ckmrv_of_eigen_bases_and_remainder_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ckmrv_of_eigen_bases_and_remainder_zero

end MathlibExtTest.Analysis.Fourier.CKMRVInterpReduction
