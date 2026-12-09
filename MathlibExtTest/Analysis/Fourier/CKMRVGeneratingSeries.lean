/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries

namespace MathlibExtTest.Analysis.Fourier.CKMRVGeneratingSeries

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries

example {n k₀ : ℕ} [NeZero n] (hk₀ : 1 ≤ k₀) (Dpos : GeneratingData n k₀ 1)
    (Dneg : GeneratingData n k₀ (-1)) : CKMRV n k₀ :=
  ckmrv_of_generatingData hk₀ Dpos Dneg

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries.coeff_eq_zero_of_tsum_qExp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeff_eq_zero_of_tsum_qExp_eq_zero

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries.coeff_eq_of_tsum_qExp_affine_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeff_eq_of_tsum_qExp_affine_eq

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries.GeneratingData.sample_coeffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GeneratingData.sample_coeffs

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries.GeneratingData.sector_reproduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GeneratingData.sector_reproduction

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries.ckmrv_of_generatingData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ckmrv_of_generatingData

end MathlibExtTest.Analysis.Fourier.CKMRVGeneratingSeries
