/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12TraceBound3D
public import MathlibExt.Analysis.Scattering.W12CompressionAlgebra
import Mathlib

/-!
# Trace norm of the compressed response (RC1, PT4d assembly)

`lem:step7c-w12`: with `P` the projection onto the compatible weights and
`Nᵢ = (𝒞ᵢ⁻)* 𝒲ᵢ 𝒞ᵢ⁺` (`respOp`),

`‖P (N₁ − N₂) P‖_{𝔖₁} ≤ ‖𝒲₁‖ ‖𝒞₁⁻‖_{𝔖₂} ‖𝒞₁⁺‖_{𝔖₂} + ‖𝒲₂‖ ‖𝒞₂⁻‖_{𝔖₂} ‖𝒞₂⁺‖_{𝔖₂}`.

In the trace-pairing stand-in (`trNormB b X = sup_{‖Z‖ ≤ 1} |tr_b (Z X)|`):

* `trNormB_sub_le`: `trNormB` is subadditive on differences whose trace series are summable for
  every contraction (the junk value `0` of an unsummable `tsum` is why the hypothesis is needed).
* `trNormB_compress_resp_sub_le`: the displayed bound, for any self-adjoint contraction `P`.
* `trNormW_compress_respOp_sub_le`: the same on `Weights` with `P = (compat …).starProjection`.

The Bessel bounds `M⁺`, `M⁻` of the sources are hypotheses; for the concrete `srcPlus`/`srcMinus`
they are `W12SourceColumns3D.besselBound_srcPlus` / `besselBound_srcMinus`.

Status: DONE (PT4d assembly).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12CompressedTrace3D

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped _root_.InnerProductSpace ENNReal NNReal

open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12TraceBound3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.HSCalculus

section Generic

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*}

/-- Trace series of `Z X` summable for every contraction `Z`. -/
def TrSummable (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] H) : Prop :=
  ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 → Summable fun i => ⟪b i, (Z ∘L X) (b i)⟫_ℂ

omit [CompleteSpace H] in
/-- **Subadditivity** of `trNormB` on differences of operators with summable trace series. -/
theorem trNormB_sub_le (b : HilbertBasis ι ℂ H) {X Y : H →L[ℂ] H} (hX : TrSummable b X)
    (hY : TrSummable b Y) : trNormB b (X - Y) ≤ trNormB b X + trNormB b Y := by
  refine iSup_le fun Z => ?_
  obtain ⟨Z, hZ⟩ := Z
  have e : trB b (Z ∘L (X - Y)) = trB b (Z ∘L X) - trB b (Z ∘L Y) := by
    unfold trB
    rw [← (hX Z hZ).tsum_sub (hY Z hZ)]
    congr 1
    funext i
    rw [comp_sub, sub_apply, inner_sub_right]
  have hXZ : ‖trB b (Z ∘L X)‖ₑ ≤ trNormB b X :=
    le_iSup (fun Z : {Z : H →L[ℂ] H // ‖Z‖ ≤ 1} => ‖trB b (Z.1 ∘L X)‖ₑ) ⟨Z, hZ⟩
  have hYZ : ‖trB b (Z ∘L Y)‖ₑ ≤ trNormB b Y :=
    le_iSup (fun Z : {Z : H →L[ℂ] H // ‖Z‖ ≤ 1} => ‖trB b (Z.1 ∘L Y)‖ₑ) ⟨Z, hZ⟩
  change ‖trB b (Z ∘L (X - Y))‖ₑ ≤ _
  rw [e]
  exact (eNorm_sub_le).trans (add_le_add hXZ hYZ)

/-- `A† W B` has summable trace series against every contraction (Bessel bounds on `A`, `B`). -/
theorem trSummable_adjoint_comp {A B : H →L[ℂ] K} {MA MB : ℝ} (hA : BesselBound A MA)
    (hB : BesselBound B MB) (W : K →L[ℂ] K) (b : HilbertBasis ι ℂ H) :
    TrSummable b (adjoint A ∘L W ∘L B) :=
  fun _ hZ => summable_trace_adjoint_comp hA hB W b hZ

/-- Compressing `A† W B` by a self-adjoint `P` gives `(A P)† W (B P)`. -/
theorem compress_adjoint_comp {P : H →L[ℂ] H} (hP : adjoint P = P) (A B : H →L[ℂ] K)
    (W : K →L[ℂ] K) :
    P ∘L (adjoint A ∘L W ∘L B) ∘L P = adjoint (A ∘L P) ∘L W ∘L (B ∘L P) := by
  rw [adjoint_comp, hP]
  rfl

/-- A Bessel bound survives composition with a contraction on the right. -/
theorem besselBound_comp_contraction {A : H →L[ℂ] K} {M : ℝ} (hA : BesselBound A M)
    {P : H →L[ℂ] H} (hP : ‖P‖ ≤ 1) : BesselBound (A ∘L P) M := by
  refine besselBound_mono (besselBound_comp_right hA P) ?_
  have hM := besselBound_nonneg hA
  have h1 : ‖P‖ ^ 2 ≤ 1 := by
    have := norm_nonneg P
    nlinarith
  nlinarith

/-- **The compressed response bound**: for a self-adjoint contraction `P`,
`trNorm (P (A₁† W₁ B₁ − A₂† W₂ B₂) P) ≤ ‖W₁‖ √M_{A₁} √M_{B₁} + ‖W₂‖ √M_{A₂} √M_{B₂}`. -/
theorem trNormB_compress_resp_sub_le (b : HilbertBasis ι ℂ H) {P : H →L[ℂ] H}
    (hPa : adjoint P = P) (hP : ‖P‖ ≤ 1) {A₁ B₁ A₂ B₂ : H →L[ℂ] K} {MA₁ MB₁ MA₂ MB₂ : ℝ}
    (hA₁ : BesselBound A₁ MA₁) (hB₁ : BesselBound B₁ MB₁) (hA₂ : BesselBound A₂ MA₂)
    (hB₂ : BesselBound B₂ MB₂) (W₁ W₂ : K →L[ℂ] K) :
    trNormB b (P ∘L (adjoint A₁ ∘L W₁ ∘L B₁ - adjoint A₂ ∘L W₂ ∘L B₂) ∘L P) ≤
      ENNReal.ofReal (‖W₁‖ * (√MA₁ * √MB₁)) + ENNReal.ofReal (‖W₂‖ * (√MA₂ * √MB₂)) := by
  have e : P ∘L (adjoint A₁ ∘L W₁ ∘L B₁ - adjoint A₂ ∘L W₂ ∘L B₂) ∘L P =
      adjoint (A₁ ∘L P) ∘L W₁ ∘L (B₁ ∘L P) - adjoint (A₂ ∘L P) ∘L W₂ ∘L (B₂ ∘L P) := by
    rw [← compress_adjoint_comp hPa A₁ B₁ W₁, ← compress_adjoint_comp hPa A₂ B₂ W₂, sub_comp,
      comp_sub]
  have hA₁' := besselBound_comp_contraction hA₁ hP
  have hB₁' := besselBound_comp_contraction hB₁ hP
  have hA₂' := besselBound_comp_contraction hA₂ hP
  have hB₂' := besselBound_comp_contraction hB₂ hP
  rw [e]
  refine (trNormB_sub_le b (trSummable_adjoint_comp hA₁' hB₁' W₁ b)
    (trSummable_adjoint_comp hA₂' hB₂' W₂ b)).trans ?_
  exact add_le_add (trNormB_adjoint_comp_le hA₁' hB₁' W₁ b)
    (trNormB_adjoint_comp_le hA₂' hB₂' W₂ b)

end Generic

section Weights

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **PT4d assembly on `Weights`**: the compressed response of `W12CompressionAlgebra`,
`P (N₁ − N₂) P` with `P = (compat F₁ F₂ W₁ W₂ C₁⁺ C₂⁻).starProjection` and
`Nᵢ = respOp Wᵢ Cᵢ⁺ Cᵢ⁻`, has
`trNorm_W ≤ ‖W₁‖ √M₁⁻ √M₁⁺ + ‖W₂‖ √M₂⁻ √M₂⁺`. -/
theorem trNormW_compress_respOp_sub_le (F₁ F₂ W₁ W₂ : K →L[ℂ] K)
    {C₁p C₁m C₂p C₂m : Weights →L[ℂ] K} {M₁p M₁m M₂p M₂m : ℝ}
    (h₁p : BesselBound C₁p M₁p) (h₁m : BesselBound C₁m M₁m) (h₂p : BesselBound C₂p M₂p)
    (h₂m : BesselBound C₂m M₂m) :
    trNormW ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L
        (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) ≤
      ENNReal.ofReal (‖W₁‖ * (√M₁m * √M₁p)) + ENNReal.ofReal (‖W₂‖ * (√M₂m * √M₂p)) :=
  trNormB_compress_resp_sub_le wBasis
    (isSelfAdjoint_starProjection (compat F₁ F₂ W₁ W₂ C₁p C₂m)).adjoint_eq
    (Submodule.starProjection_norm_le _) h₁m h₁p h₂m h₂p W₁ W₂

end Weights

end MathlibExt.Analysis.Scattering.W12CompressedTrace3D
