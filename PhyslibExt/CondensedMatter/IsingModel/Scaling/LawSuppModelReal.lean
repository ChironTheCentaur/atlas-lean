/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppModel
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppDense

/-!
# The Repaired Model-Vector Map on the Real Supported Family

Non-vacuity check for `LawSuppModel` (Z. Qiu, arXiv:2612.26587, `sec:rp`): its only hypothesis,
`LawL4.IsSuppDense T c.real`, holds for the real supported family, and its value lemma applies to
every family monomial of that family.

* `FamMono.isSupp_toPos_suppFamily`: every family monomial of `suppFamily base` is supported, so
  `toLawSuppₗᵢ_isingVec` covers all of them;
* `realToLawSuppₗᵢ c`, `realChartToLawEₗᵢ c`: the repaired maps for `suppFamily suppPolyBase` with
  its reflection `suppRefl`, hypothesis discharged by `isSuppDense_suppPoly`;
* `realToLawSuppₗᵢ_isingVec`: their value on every family monomial, no side condition;
* `isSuppDense_of_contains_suppPoly`: the hypothesis for any family containing the polynomial
  supported tests with their boxes (e.g. a signed-sum family), via `IsSuppDense.of_tests_subset`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory UniformSpace
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawSlab

variable {d : ℕ} {B : Type*} [Countable B]

/-- **Every family monomial of a supported family is a supported monomial.** -/
theorem FamMono.isSupp_toPos_suppFamily {Rs : SiteReflection d} {ρ : RealReflection Rs}
    (base : B → SuppBase d) (a : FamMono (suppFamily base) ρ) : a.toPos.IsSupp :=
  fun i => suppFamily_supportedIn base (a.j i)

/-- The hypothesis of `LawSuppModel` for any family containing the polynomial supported tests. -/
theorem isSuppDense_of_contains_suppPoly (c : ChartMirror d) {T' : TestFamily d}
    (hsub : ∀ j, ∃ j', T'.A j' = (suppFamily (suppPolyBase (d := d))).A j ∧
      T'.f j' = (suppFamily (suppPolyBase (d := d))).f j) :
    LawL4.IsSuppDense T' c.real :=
  (LawL4.isSuppDense_suppPoly c).of_tests_subset hsub

variable [hd : Fact (2 < d)]

/-- **The repaired map for the real supported family**, hypothesis discharged. -/
noncomputable def realToLawSuppₗᵢ [MomentScales d] (c : ChartMirror d) :
    suppOS d c →ₗᵢ[ℂ] lawE (suppRefl (suppPolyBase (d := d)) c) :=
  toLawSuppₗᵢ (suppRefl suppPolyBase c) (LawL4.isSuppDense_suppPoly c)

/-- **The chart vectors in the law of the real supported family**, hypothesis discharged. -/
noncomputable def realChartToLawEₗᵢ [MomentScales d] (c : ChartMirror d) :
    KernelHilbert (cKernel (isingMoment hd.out) c.real) →ₗᵢ[ℂ]
      lawE (suppRefl (suppPolyBase (d := d)) c) :=
  chartToLawEₗᵢ (suppRefl suppPolyBase c) (LawL4.isSuppDense_suppPoly c)

/-- **On every family monomial of the real family**: `[a] ↦ [∏ X(f (j i))]`, no side condition. -/
theorem realToLawSuppₗᵢ_isingVec [MomentScales d] (c : ChartMirror d)
    (a : FamMono (suppFamily (suppPolyBase (d := d))) c.real) :
    realToLawSuppₗᵢ c ⟨isingVec c a.toPos,
        isingVec_mem_suppOS c _ (FamMono.isSupp_toPos_suppFamily _ a)⟩ =
      ((OSVec.mk (monoL2 hd.out a)
          (lawSpan_le_halfV ⟨KernelSpace.kvec a, gramMap_kvec _ a⟩) :
        OSVec (reflL2 (lawRefl (suppRefl suppPolyBase c).θ)
            (measurePreserving_lawRefl hd.out (suppRefl suppPolyBase c)))
          (halfV (T := suppFamily suppPolyBase) (posIdx (suppFamily suppPolyBase) c.real)
            hd.out)) : lawE (suppRefl (suppPolyBase (d := d)) c)) :=
  toLawSuppₗᵢ_isingVec _ _ a (FamMono.isSupp_toPos_suppFamily _ a)

end StatMech.Ising.Scaling.Law
