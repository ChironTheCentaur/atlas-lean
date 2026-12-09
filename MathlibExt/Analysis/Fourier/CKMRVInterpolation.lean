/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVDimEight
public import MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourBuild
public import MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

/-!
# Fourier interpolation in dimensions 8 and 24: assembly

Cohn, Kumar, Miller, Radchenko and Viazovska (Ann. of Math. 196 (2022), Theorem 1.9) prove
that in dimension `8` (sampling from `k₀ = 1`, radius `√2`) and in dimension `24` (sampling from
`k₀ = 2`, radius `2`) the sampling map
`f ↦ (f (r_k e₁), f̂ (r_k e₁), ∂ᵣ f (r_k e₁), ∂ᵣ f̂ (r_k e₁))_{k ≥ k₀}`, `r_k = √(2k)`, is a
bijection from radial Schwartz functions onto rapidly decreasing sample quadruples.

This file assembles the two dimensions into the statement of
`WantedExt/Analysis/CKMRVInterpolationWanted.lean`. The definitions used here are those of
`RadialSchwartzInterpPrelim`, which repeat the Wanted file's word for word, so the conjunction
below is definitionally the Wanted statement.

The two inputs are the dimension-8 theorem `CKMRV 8 1` (`CKMRVDimEight.ckmrv_dimEight`) and the
dimension-24 theorem `CKMRV 24 2` (`CKMRVDimTwentyFour.ckmrv_dimTwentyFour`), both proved, so
`ckmrv_interpolation` holds with no hypotheses.

## Main results

* `ckmrv_interpolation`: `CKMRV 8 1 ∧ CKMRV 24 2`, the statement of
  `CKMRVInterpolationWanted.ckmrv_fourier_interpolation`.
* `ckmrv_interpolation_of`: `CKMRV 8 1` and `CKMRV 24 2` give the joint statement.
* `ckmrv_interpolation_of_dimTwentyFour`: the joint statement from `CKMRV 24 2` alone, with
  dimension 8 supplied by `CKMRVDimEight.ckmrv_dimEight`.
* `ckmrv_interpolation_iff_bijective`: the joint statement is bijectivity of the two forward
  sampling maps.
* `samplingEquiv`, `samplingEquiv_apply`: under `CKMRV n k₀`, the forward sampling map itself as
  an equivalence.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.CKMRVInterpolation

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim

/-- **CKMRV interpolation, assembly.** The dimension-8 statement `CKMRV 8 1` and the
dimension-24 statement `CKMRV 24 2` together give the Fourier interpolation theorem of Cohn,
Kumar, Miller, Radchenko and Viazovska in both dimensions. -/
theorem ckmrv_interpolation_of (h8 : CKMRV 8 1) (h24 : CKMRV 24 2) :
    CKMRV 8 1 ∧ CKMRV 24 2 :=
  ⟨h8, h24⟩

/-- **CKMRV interpolation from dimension 24.** With the dimension-8 theorem
`CKMRVDimEight.ckmrv_dimEight` proved, the dimension-24 statement `CKMRV 24 2` alone gives the
Fourier interpolation theorem in both dimensions. -/
theorem ckmrv_interpolation_of_dimTwentyFour (h24 : CKMRV 24 2) : CKMRV 8 1 ∧ CKMRV 24 2 :=
  ckmrv_interpolation_of CKMRVDimEight.ckmrv_dimEight h24

/-- **Cohn–Kumar–Miller–Radchenko–Viazovska Fourier interpolation** (Ann. of Math. 196 (2022),
Theorem 1.9). In dimension 8 (sampling from `k₀ = 1`) and dimension 24 (sampling from `k₀ = 2`)
the sampling map is a bijection from radial Schwartz functions onto rapidly decreasing sample
quadruples. -/
theorem ckmrv_interpolation : CKMRV 8 1 ∧ CKMRV 24 2 :=
  ckmrv_interpolation_of_dimTwentyFour CKMRVDimTwentyFour.ckmrv_dimTwentyFour

/-- The joint CKMRV statement holds exactly when the forward sampling maps
`RadialSchwartz 8 → RapidSampleData 1` and `RadialSchwartz 24 → RapidSampleData 2` are both
bijective. -/
theorem ckmrv_interpolation_iff_bijective :
    (CKMRV 8 1 ∧ CKMRV 24 2) ↔
      Function.Bijective (forwardMap 8 1) ∧ Function.Bijective (forwardMap 24 2) :=
  and_congr ckmrv_iff_bijective_forwardMap ckmrv_iff_bijective_forwardMap

/-- Under `CKMRV n k₀`, the forward sampling map as an equivalence between radial Schwartz
functions and rapidly decreasing sample data. -/
noncomputable def samplingEquiv {n k₀ : ℕ} [NeZero n] (h : CKMRV n k₀) :
    RadialSchwartz n ≃ RapidSampleData k₀ :=
  Equiv.ofBijective (forwardMap n k₀) (ckmrv_iff_bijective_forwardMap.mp h)

/-- `samplingEquiv` sends a radial Schwartz function to its four sample sequences. -/
@[simp]
theorem samplingEquiv_apply {n k₀ : ℕ} [NeZero n] (h : CKMRV n k₀) (f : RadialSchwartz n) :
    (samplingEquiv h f).1 = coeffs n k₀ f.1 :=
  forwardMap_apply_coe f

/-- Under `CKMRV n k₀`, a radial Schwartz function is determined by its four sample sequences. -/
theorem eq_of_coeffs_eq {n k₀ : ℕ} [NeZero n] (h : CKMRV n k₀) {f g : RadialSchwartz n}
    (hfg : coeffs n k₀ f.1 = coeffs n k₀ g.1) : f = g :=
  (samplingEquiv h).injective <| Subtype.ext <| by simp [hfg]

/-- Under `CKMRV n k₀`, every rapidly decreasing sample quadruple is the samples of some radial
Schwartz function. -/
theorem exists_coeffs_eq {n k₀ : ℕ} [NeZero n] (h : CKMRV n k₀) (a : RapidSampleData k₀) :
    ∃ f : RadialSchwartz n, coeffs n k₀ f.1 = a.1 :=
  ⟨(samplingEquiv h).symm a, by rw [← samplingEquiv_apply h, Equiv.apply_symm_apply]⟩

end MathlibExt.Analysis.Fourier.CKMRVInterpolation
