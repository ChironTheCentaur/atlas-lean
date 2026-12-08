/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.RadialGaussianDensity

namespace MathlibExtTest.Analysis.Fourier.RadialGaussianDensity

open scoped SchwartzMap
open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVInterpReduction
open MathlibExt.Analysis.Fourier.RadialGaussianDensity

example {n : ℕ} (t : ℝ) (ht : 0 < t) : Radial (gaussianSchwartz n t ht) :=
  gaussianSchwartz_radial n t ht

example {n : ℕ} [NeZero n] (L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ)
    (hL : ∀ (t : ℝ) (ht : 0 < t), L (gaussianSchwartz n t ht) = 0)
    (f : RadialSchwartz n) : L f.1 = 0 :=
  apply_eq_zero_of_radial_of_gaussian_eq_zero L hL f

/--
info: 'MathlibExt.Analysis.Fourier.RadialGaussianDensity.fourierCLM_gaussianSchwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierCLM_gaussianSchwartz

/--
info: 'MathlibExt.Analysis.Fourier.RadialGaussianDensity.tendsto_dampenGaussian_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_dampenGaussian_zero

/--
info: 'MathlibExt.Analysis.Fourier.RadialGaussianDensity.apply_eq_zero_of_radial_of_gaussian_nat_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms apply_eq_zero_of_radial_of_gaussian_nat_eq_zero

/--
info: 'MathlibExt.Analysis.Fourier.RadialGaussianDensity.apply_eq_zero_of_radial_of_gaussian_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms apply_eq_zero_of_radial_of_gaussian_eq_zero

/--
info: 'MathlibExt.Analysis.Fourier.RadialGaussianDensity.ckmrv_of_eigen_bases_and_gaussian_reproduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ckmrv_of_eigen_bases_and_gaussian_reproduction

end MathlibExtTest.Analysis.Fourier.RadialGaussianDensity
