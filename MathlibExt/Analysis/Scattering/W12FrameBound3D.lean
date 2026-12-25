/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12TraceSplit3D
import Mathlib

/-!
# The per-frame trace bound of the free response, abstract form (RC1, PT4f-2a)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.2 (`lem:step7c-w12`, paper lines
1100-1144), for one `τ` and one frame. On `Weights`, with the compatible projection
`P = (compat F₁ F₂ W₁ W₂ C₁⁺ C₂⁻).starProjection`:

* the compressed identity `P Q P = P (N₁ − N₂) P`, `Nᵢ = respOp Wᵢ Cᵢ⁺ Cᵢ⁻` (PT4c),
* Bessel bounds `Mᵢ±` of the four source operators `Cᵢ±` (PT4d sources),
* `rank Fᵢ ≤ kᵢ` (PT4a tail packages),
* a split `Q = Q_A + Q_B` with `Q_A` Hilbert–Schmidt (`BesselBound Q_A M_A`, PT4e (b)) and `Q_B`,
  `P Q_B P` with summable traces (PT4e (c)),

give `‖Q‖₁ ≤ ‖W₁‖ √M₁⁻ √M₁⁺ + ‖W₂‖ √M₂⁻ √M₂⁺ + 2 √(k₁ + k₂) √M_A + ‖Q_B‖₁ + ‖P Q_B P‖₁`
(`trNormW_le_of_compression`). This is the shape `A + 2 √K √M_A + ε` that
`W12TraceAverage3D.tendsto_avg_of_frameBound` averages.

Status: DONE (PT4f-2a). The instance for the mollified family is PT4f-2b (`r2/pt/PT4F_PLAN.md`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12FrameBound3D

open MeasureTheory Filter Topology ContinuousLinearMap Module
open scoped _root_.InnerProductSpace ENNReal NNReal

open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.Scattering.W12DeletionTrace3D
open MathlibExt.Analysis.Scattering.W12TraceSplit3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The compressed response `P (N₁ − N₂) P` has summable traces (Bessel bounds on the four
sources). -/
theorem trSummable_compress_respOp_sub (F₁ F₂ W₁ W₂ : L →L[ℂ] L)
    {C₁p C₁m C₂p C₂m : Weights →L[ℂ] L} {M₁p M₁m M₂p M₂m : ℝ}
    (h₁p : BesselBound C₁p M₁p) (h₁m : BesselBound C₁m M₁m) (h₂p : BesselBound C₂p M₂p)
    (h₂m : BesselBound C₂m M₂m) :
    TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L
      (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) ∘L (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) := by
  set P := (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection
  have hPa : adjoint P = P := (isSelfAdjoint_starProjection _).adjoint_eq
  have hP : ‖P‖ ≤ 1 := Submodule.starProjection_norm_le _
  have e : P ∘L (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) ∘L P =
      adjoint (C₁m ∘L P) ∘L W₁ ∘L (C₁p ∘L P) - adjoint (C₂m ∘L P) ∘L W₂ ∘L (C₂p ∘L P) := by
    unfold respOp
    rw [← compress_adjoint_comp hPa C₁m C₁p W₁, ← compress_adjoint_comp hPa C₂m C₂p W₂, sub_comp,
      comp_sub]
  rw [e]
  exact trSummable_sub
    (trSummable_adjoint_comp (besselBound_comp_contraction h₁m hP)
      (besselBound_comp_contraction h₁p hP) W₁ wBasis)
    (trSummable_adjoint_comp (besselBound_comp_contraction h₂m hP)
      (besselBound_comp_contraction h₂p hP) W₂ wBasis)

/-- **PT4f-2a, the per-frame bound.** Compressed identity + source Bessel bounds + rank counts +
the split `Q = Q_A + Q_B`:
`‖Q‖₁ ≤ ‖W₁‖ √M₁⁻ √M₁⁺ + ‖W₂‖ √M₂⁻ √M₂⁺ + 2 √(k₁ + k₂) √M_A + ‖Q_B‖₁ + ‖P Q_B P‖₁`. -/
theorem trNormW_le_of_compression {F₁ F₂ W₁ W₂ : L →L[ℂ] L}
    {C₁p C₁m C₂p C₂m : Weights →L[ℂ] L} {M₁p M₁m M₂p M₂m : ℝ}
    (h₁p : BesselBound C₁p M₁p) (h₁m : BesselBound C₁m M₁m) (h₂p : BesselBound C₂p M₂p)
    (h₂m : BesselBound C₂m M₂m) {k₁ k₂ : ℕ} (hF₁ : RankLe F₁ k₁) (hF₂ : RankLe F₂ k₂)
    {Q QA QB : Weights →L[ℂ] Weights}
    (hcomp : (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection =
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection)
    (hsplit : Q = QA + QB) {MA : ℝ} (hA : BesselBound QA MA) (hB : TrSummable wBasis QB)
    (hPB : TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L QB ∘L
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection)) :
    trNormW Q ≤ ENNReal.ofReal (‖W₁‖ * (√M₁m * √M₁p)) + ENNReal.ofReal (‖W₂‖ * (√M₂m * √M₂p)) +
      ENNReal.ofReal (2 * (√((k₁ + k₂ : ℕ) : ℝ) * √MA)) + trNormW QB +
      trNormW ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L QB ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) := by
  obtain ⟨hfd₁, hr₁⟩ := hF₁.finrank_range
  obtain ⟨hfd₂, hr₂⟩ := hF₂.finrank_range
  obtain ⟨hfd, hk⟩ := finrank_compat_orthogonal_le F₁ F₂ W₁ W₂ C₁p C₂m
  have hPQP : TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) := by
    rw [hcomp]
    exact trSummable_compress_respOp_sub F₁ F₂ W₁ W₂ h₁p h₁m h₂p h₂m
  have hsp := trNormB_le_of_split (compat F₁ F₂ W₁ W₂ C₁p C₂m) wBasis hsplit hA
    (hk.trans (add_le_add hr₁ hr₂)) hPQP hB hPB
  have hcmp := trNormW_compress_respOp_sub_le F₁ F₂ W₁ W₂ h₁p h₁m h₂p h₂m
  unfold trNormW
  rw [hcomp] at hsp
  refine hsp.trans ?_
  unfold trNormW at hcmp
  gcongr

end MathlibExt.Analysis.Scattering.W12FrameBound3D
