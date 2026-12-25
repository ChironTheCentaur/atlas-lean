/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabDataError3D
public import MathlibExt.Analysis.Scattering.W12PairingIdentity3D

/-!
# The data error through the compression identity (CAL-STAB-ROUGH-W12, rung SB4, slice 2)

RC1 (`W12PairingIdentity3D`) proves Proposition 2.7 of Chen–Jiang–Liu–Tao, arXiv:2612.17170v3,
`P Q P = P (N₁ - N₂) P`, from equal DtN data. With a data distance `δ` (`HasWeakDtNDistLe`,
slice 1) the identity holds up to an explicit error.

* Abstract part (pure Hilbert space, `W12CompressionAlgebra` pattern):
  - `pairDefect`: `⟪k, Q g⟫` minus the five-term right side of the exact pairing identity;
  - `inner_resp_eq_five`: on compatible weights `⟪k, (N₁ - N₂) g⟫` *is* the five-term side;
  - `inner_compress_sub_eq`: `⟪y, (P Q P - P (N₁ - N₂) P) x⟫ = pairDefect (P x) (P y)`;
  - `norm_inner_compress_sub_le`: a pointwise bound on the defect bounds the compressed
    difference; `compression_eq_of_defect_zero` gives `compression_eq` back.
* Concrete part:
  - `cgoCutNorm`: `‖χ e^{x·ζ} u‖_{H¹(Q)}` (real plus imaginary part) of the realised CGO solution
    of `z` and weights `g` (the paper's `‖w‖`);
  - `pairing_identity_err`: `pairing_identity` with `hdtn` replaced by `hδ`:
    `‖⟪k, (Q₁ - Q₂) g⟫ - (five terms)‖ ≤ δ · A(z₁, g) · B(z₂*, k*)`;
  - `hpair_of_compat_err`: the same on compatible weights for `z₁ = W₁ C₁⁺ g`, `z₂ = W₂† C₂⁻ k`;
  - `norm_inner_compress_sub_le_W12` (**headline**):
    `‖⟪y, (P (Q₁ - Q₂) P - P (N₁ - N₂) P) x⟫‖ ≤ δ · A(W₁ C₁⁺ P x, P x) · B((W₂† C₂⁻ P y)*, (P y)*)`.

With a zero defect the abstract part gives back `compression_eq` (`compression_eq_of_defect_zero`).

## Status

SB4 slice 2 of 3 (paper `PAPER_STABILITY.md` §4.5, Q7). Next: explicit sizes of `A, B`
(`norm_cutH1_le`, `expPartH1` norm) and the trace-norm bound of the compressed error.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabPairingErr3D

open MeasureTheory
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

/-! ## Section 1: abstract compression with a pairing defect -/

section Abstract

open ContinuousLinearMap Submodule
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem sub_five_rearrange (q a b c d e : ℂ) :
    q - (a - d - e + c - b) = q - (a - b + c - d - e) := by
  ring

/-- The five-term right side of the exact pairing identity (proof of Proposition 2.7). -/
def fiveTerm (T₁ T₂ W₁ W₂ : H →L[ℂ] H) (C₁p C₁m C₂p C₂m : G →L[ℂ] H) (g k : G) : ℂ :=
  ⟪C₁m k, W₁ (C₁p g)⟫_ℂ - ⟪adjoint W₂ (C₂m k), C₂p g⟫_ℂ
    - ⟪adjoint W₂ (C₂m k), (T₁ - T₂) (W₁ (C₁p g))⟫_ℂ
    + ⟪adjoint W₂ (C₂m k), C₁p g⟫_ℂ - ⟪C₂m k, W₁ (C₁p g)⟫_ℂ

/-- **The pairing defect** `⟪k, Q g⟫ - (five terms)`; `compression_eq` assumes it vanishes. -/
def pairDefect (T₁ T₂ W₁ W₂ : H →L[ℂ] H) (C₁p C₁m C₂p C₂m : G →L[ℂ] H) (Q : G →L[ℂ] G)
    (g k : G) : ℂ :=
  ⟪k, Q g⟫_ℂ - fiveTerm T₁ T₂ W₁ W₂ C₁p C₁m C₂p C₂m g k

/-- On compatible weights the response difference is the five-term side. -/
theorem inner_resp_eq_five {T₁ T₂ F₁ F₂ W₁ W₂ : H →L[ℂ] H} {C₁p C₁m C₂p C₂m : G →L[ℂ] H}
    (hW₁ : (T₁ - F₁) ∘L W₁ = 1) (hW₂ : W₂ ∘L (T₂ - F₂) = 1)
    {g k : G} (hg : g ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m) (hk : k ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m) :
    ⟪k, (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) g⟫_ℂ =
      fiveTerm T₁ T₂ W₁ W₂ C₁p C₁m C₂p C₂m g k := by
  have hg₁ : F₁ (W₁ (C₁p g)) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hg).1
  have hk₂ : adjoint F₂ (adjoint W₂ (C₂m k)) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hk).2
  have e₁ := solve₁ hW₁ hg₁
  have e₂ := solve₂ hW₂ hk₂
  have hquad : ⟪adjoint W₂ (C₂m k), (T₁ - T₂) (W₁ (C₁p g))⟫_ℂ =
      ⟪adjoint W₂ (C₂m k), C₁p g⟫_ℂ - ⟪C₂m k, W₁ (C₁p g)⟫_ℂ := by
    rw [sub_apply, inner_sub_right, e₁, ← adjoint_inner_left T₂, e₂]
  rw [fiveTerm, hquad, respOp, respOp, sub_apply, inner_sub_right, comp_apply, comp_apply,
    adjoint_inner_right, comp_apply, comp_apply, adjoint_inner_right, ← adjoint_inner_left W₂]
  ring

/-- **Compression with defect.** `⟪y, (P Q P - P (N₁ - N₂) P) x⟫ = pairDefect (P x) (P y)`. -/
theorem inner_compress_sub_eq {T₁ T₂ F₁ F₂ W₁ W₂ : H →L[ℂ] H} {C₁p C₁m C₂p C₂m : G →L[ℂ] H}
    (Q : G →L[ℂ] G) (hW₁ : (T₁ - F₁) ∘L W₁ = 1) (hW₂ : W₂ ∘L (T₂ - F₂) = 1) (x y : G) :
    ⟪y, ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection -
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L
        (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) x⟫_ℂ =
      pairDefect T₁ T₂ W₁ W₂ C₁p C₁m C₂p C₂m Q
        ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection x)
        ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection y) := by
  set K := compat F₁ F₂ W₁ W₂ C₁p C₂m
  rw [sub_apply, inner_sub_right]
  simp only [comp_apply]
  rw [← inner_starProjection_left_eq_right, ← inner_starProjection_left_eq_right K y,
    inner_resp_eq_five hW₁ hW₂ (K.starProjection_apply_mem x) (K.starProjection_apply_mem y),
    pairDefect]

/-- **Compression with a defect bound.** If `‖pairDefect g k‖ ≤ ε g k` on compatible weights,
then `‖⟪y, (P Q P - P (N₁ - N₂) P) x⟫‖ ≤ ε (P x) (P y)`. -/
theorem norm_inner_compress_sub_le {T₁ T₂ F₁ F₂ W₁ W₂ : H →L[ℂ] H}
    {C₁p C₁m C₂p C₂m : G →L[ℂ] H} {Q : G →L[ℂ] G} (hW₁ : (T₁ - F₁) ∘L W₁ = 1)
    (hW₂ : W₂ ∘L (T₂ - F₂) = 1) (ε : G → G → ℝ)
    (hdef : ∀ g ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m, ∀ k ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m,
      ‖pairDefect T₁ T₂ W₁ W₂ C₁p C₁m C₂p C₂m Q g k‖ ≤ ε g k) (x y : G) :
    ‖⟪y, ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection -
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L
        (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) x⟫_ℂ‖ ≤
      ε ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection x)
        ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection y) := by
  rw [inner_compress_sub_eq Q hW₁ hW₂ x y]
  exact hdef _ (Submodule.starProjection_apply_mem _ x) _ (Submodule.starProjection_apply_mem _ y)

/-- **Consistency.** A zero defect gives back `compression_eq`. -/
theorem compression_eq_of_defect_zero {T₁ T₂ F₁ F₂ W₁ W₂ : H →L[ℂ] H}
    {C₁p C₁m C₂p C₂m : G →L[ℂ] H} {Q : G →L[ℂ] G} (hW₁ : (T₁ - F₁) ∘L W₁ = 1)
    (hW₂ : W₂ ∘L (T₂ - F₂) = 1)
    (hdef : ∀ g ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m, ∀ k ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m,
      pairDefect T₁ T₂ W₁ W₂ C₁p C₁m C₂p C₂m Q g k = 0) :
    (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection =
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L
        (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection := by
  rw [← sub_eq_zero]
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_compress_sub_eq Q hW₁ hW₂ x y, hdef _ (Submodule.starProjection_apply_mem _ x) _
    (Submodule.starProjection_apply_mem _ y), zero_apply, inner_zero_right]

end Abstract

/-! ## Section 2: the concrete pairing identity with data error -/

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12BoxConjSol3D
open MathlibExt.Analysis.Scattering.W12ConjSolBox3D
open MathlibExt.Analysis.Scattering.W12ComplexPairing3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingTerms3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12PairingIdentity3D
open MathlibExt.Analysis.Scattering.W12StabDataError3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

section Main

variable {τ : ℝ} (hτ : τ ≠ 0) {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ}
  {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **The size of a realised cut CGO solution.** For the fixed point `z` with weights `g`, the
`H¹(Q_L)` norms of the real and imaginary parts of `χ e^{x·ζ}(φ_g - Φ(𝒜 z))`, added. -/
def cgoCutNorm (hR : HabRealise6 τ F Φ DΦ) {e3 : R3} (he3 : ‖e3‖ = 1) {L : ℝ} (hL : 0 < L)
    {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) (z : L2) (g : Weights) : ℝ :=
  ‖cutH1 hc (expPartH1 (τ := τ) (F := F) Complex.reCLM hL (fixed_pieces hτ hR he3 z g).1
      (fixed_pieces hτ hR he3 z g).2.1 (fixed_pieces hτ hR he3 z g).2.2)‖ +
    ‖cutH1 hc (expPartH1 (τ := τ) (F := F) Complex.imCLM hL (fixed_pieces hτ hR he3 z g).1
      (fixed_pieces hτ hR he3 z g).2.1 (fixed_pieces hτ hR he3 z g).2.2)‖

theorem cgoCutNorm_nonneg (hR : HabRealise6 τ F Φ DΦ) {e3 : R3} (he3 : ‖e3‖ = 1) {L : ℝ}
    (hL : 0 < L) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) (z : L2) (g : Weights) :
    0 ≤ cgoCutNorm hτ hR he3 hL hc z g :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

variable (F) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}

/-- **The pairing identity with data error (SB4 slice 2).** `pairing_identity` with the
equal-data hypothesis replaced by a data distance `δ`:
`‖⟪k, (Q₁ - Q₂) g⟫ - (five terms)‖ ≤ δ · A · B`, with `A` the size of the medium-1 solution
`(z₁, g)` and `B` that of the conjugated medium-2 adjoint solution `(z₂*, k*)` (frame `-F`). -/
theorem pairing_identity_err (hR : HabRealise6 τ F Φ DΦ)
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)} {δ : ℝ}
    (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    (hγ₁ : AEStronglyMeasurable γ₁ volume) (hγ₂ : AEStronglyMeasurable γ₂ volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |γ₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |γ₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hne₁ : ∀ x, χ₁ x ≠ 0) (hne₂ : ∀ x, χ₂ x ≠ 0) (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (r₁ V₁ r₂ V₂ : Lp ℂ ∞ (volume : Measure R3)) (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧ V₁ x = coefV γ₁ χ₁ x ∧
      ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧ V₂ x = coefV γ₂ χ₂ x ∧
      ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₁ x = 0 ∧ V₁ x = 0 ∧ ∀ m, G₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₂ x = 0 ∧ V₂ x = 0 ∧ ∀ m, G₂ m x = 0))
    (z₁ z₂ : L2) (g k : Weights)
    (hfix₁ : opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) z₁ =
      srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g)
    (hfix₂ : ContinuousLinearMap.adjoint (opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld)) z₂ =
      srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k) :
    ‖⟪k, (freeQ (τ := τ) F hη hηc he3 r₁ V₁ G₁ - freeQ (τ := τ) F hη hηc he3 r₂ V₂ G₂) g⟫_ℂ -
      (⟪srcMinus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ k, z₁⟫_ℂ
        - ⟪srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k, z₁⟫_ℂ
        + ⟪z₂, srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g⟫_ℂ
        - ⟪z₂, srcPlus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ g⟫_ℂ
        - ⟪z₂, (opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) -
            opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld)) z₁⟫_ℂ)‖ ≤
      δ * cgoCutNorm hτ hR he3 hL hc₁ z₁ g *
        cgoCutNorm hτ (habRealise6_conj hR) he3 hL hc₂ (star z₂) (star k) := by
  have hfix₂' : opT hτ F.neg (formR (habZeta τ F.neg) r₂ V₂ G₂ (conjMap Lφ)
      fun m => conjMap (Ld m)) (star z₂) =
      opSrc hτ F.neg (formRSrc (habZeta τ F.neg) r₂ V₂ G₂ (conjMap Lφ) (fun m => conjMap (Ld m))
        (extOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg e3)
        fun m => extDOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg he3
          (unitE m)) (star k) := by
    rw [adjoint_fixed_conj hτ F r₂ V₂ G₂ Lφ Ld hfix₂]
    exact star_star _
  have hR' := habRealise6_conj hR
  have h13' : inner ℝ F.neg.e1 e3 = 0 := by
    simp only [HabFrame.neg, inner_neg_left, h13, neg_zero]
  have h23' : inner ℝ F.neg.e2 e3 = 0 := by
    simp only [HabFrame.neg, inner_neg_left, h23, neg_zero]
  have hLφ' : ∀ ψ, (conjMap Lφ ψ : R3 → ℂ) =ᵐ[volume]
      fun x => conj (η x) * conjReal Φ ψ x := fun ψ => coeFn_conjMap hLφ ψ
  have hLd' : ∀ m ψ, (conjMap (Ld m) ψ : R3 → ℂ) =ᵐ[volume]
      fun x => conj (η x) * conjRealD DΦ (unitE m) ψ x := fun m ψ => coeFn_conjMap (hLd m) ψ
  have hsol₁ := fun ℓ => isConjSol_of_opT_eq_opSrc hτ hR r₁ V₁ G₁ hη hηc hLφ hLd he3 h13 h23 z₁ g
    hfix₁ hL hc_min hE₁ hγ₁ hCγ₁ hχ₁ hne₁ hc₁ hcoef₁ hηr₁ ℓ
  have hsol₂ := fun ℓ => isConjSol_of_opT_eq_opSrc hτ hR' r₂ V₂ G₂ (continuous_conj_cut hη)
    (hasCompactSupport_conj_cut hηc) hLφ' hLd' he3 h13' h23' (star z₂) (star k) hfix₂' hL hc_min
    hE₂ hγ₂ hCγ₂ hχ₂ hne₂ hc₂ hcoef₂ (hηr_conj r₂ V₂ G₂ hηr₂) ℓ
  have h0 : ‖_‖ ≤ δ * cgoCutNorm hτ hR he3 hL hc₁ z₁ g *
      cgoCutNorm hτ hR' he3 hL hc₂ (star z₂) (star k) :=
    norm_integral_pertPair_le hL hc_min hδ hχ₁ hχ₂ hc₁ hc₂ hb
      _ _ _ _ _ _ (hsol₁ Complex.reCLM) (hsol₁ Complex.imCLM) (hsol₂ Complex.reCLM)
      (hsol₂ Complex.imCLM)
  rw [integral_box_eq (habZeta τ F) r₁ V₁ r₂ V₂ G₁ G₂ hout hcoef₁ hcoef₂] at h0
  simp only [conjReal_opA_star, conjRealD_opA_star, pertPair_four] at h0
  have q₁ := inner_freeQ_eq (τ := τ) F hη hηc he3 r₁ V₁ G₁ hηr₁ k g
  have q₂ := inner_freeQ_eq (τ := τ) F hη hηc he3 r₂ V₂ G₂ hηr₂ k g
  have p₁ := inner_srcPlus_eq hτ F hη hηc he3 r₁ V₁ G₁ hLφ hLd hηr₁ z₂ g
  have p₂ := inner_srcPlus_eq hτ F hη hηc he3 r₂ V₂ G₂ hLφ hLd hηr₂ z₂ g
  have m₁ := inner_srcMinus_eq hτ F hη hηc he3 r₁ V₁ G₁ hLφ hLd hηr₁ k z₁
  have m₂ := inner_srcMinus_eq hτ F hη hηc he3 r₂ V₂ G₂ hLφ hLd hηr₂ k z₁
  have t₁ := inner_opPert_eq hτ F r₁ V₁ G₁ hLφ hLd hηr₁ z₁ z₂
  have t₂ := inner_opPert_eq hτ F r₂ V₂ G₂ hLφ hLd hηr₂ z₁ z₂
  rw [integral_eight q₁.2 q₂.2 p₁.2 p₂.2 m₁.2 m₂.2 t₁.2 t₂.2, ← q₁.1, ← q₂.1, ← p₁.1, ← p₂.1,
    ← m₁.1, ← m₂.1, ← t₁.1, ← t₂.1] at h0
  rw [sub_apply, inner_sub_right, sub_apply, opT, opT,
    add_apply, add_apply, inner_sub_right, inner_add_right,
    inner_add_right]
  refine (congrArg norm ?_).trans_le h0
  ring

open MathlibExt.Analysis.Scattering.W12CompressionAlgebra in
/-- **`hpair` with data error.** On compatible weights, with `z₁ = W₁ C₁⁺ g` and
`z₂ = W₂† C₂⁻ k`, the pairing defect of the concrete operators is at most
`δ · A(W₁ C₁⁺ g, g) · B((W₂† C₂⁻ k)*, k*)`. -/
theorem hpair_of_compat_err (hR : HabRealise6 τ F Φ DΦ)
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)} {δ : ℝ}
    (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    (hγ₁ : AEStronglyMeasurable γ₁ volume) (hγ₂ : AEStronglyMeasurable γ₂ volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |γ₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |γ₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hne₁ : ∀ x, χ₁ x ≠ 0) (hne₂ : ∀ x, χ₂ x ≠ 0) (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (r₁ V₁ r₂ V₂ : Lp ℂ ∞ (volume : Measure R3)) (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧ V₁ x = coefV γ₁ χ₁ x ∧
      ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧ V₂ x = coefV γ₂ χ₂ x ∧
      ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₁ x = 0 ∧ V₁ x = 0 ∧ ∀ m, G₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₂ x = 0 ∧ V₂ x = 0 ∧ ∀ m, G₂ m x = 0))
    {W₁ W₂ F₁ F₂ : L2 →L[ℂ] L2}
    (hW₁ : (opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) - F₁) ∘L W₁ = 1)
    (hW₂ : W₂ ∘L (opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld) - F₂) = 1) :
    ∀ g ∈ compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂),
      ∀ k ∈ compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂),
      ‖pairDefect (opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld))
          (opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld)) W₁ W₂
          (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁) (srcMinus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
          (srcPlus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂) (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)
          (freeQ (τ := τ) F hη hηc he3 r₁ V₁ G₁ - freeQ (τ := τ) F hη hηc he3 r₂ V₂ G₂) g k‖ ≤
        δ * cgoCutNorm hτ hR he3 hL hc₁ (W₁ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g)) g *
          cgoCutNorm hτ (habRealise6_conj hR) he3 hL hc₂
            (star (ContinuousLinearMap.adjoint W₂ (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k)))
            (star k) := by
  intro g hg k hk
  have e₁ := solve₁ hW₁ (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hg).1)
  have e₂ := solve₂ hW₂ (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hk).2)
  have hp := pairing_identity_err hτ F hη hηc he3 hR hLφ hLd h13 h23 hL hc_min hδ hγ₁ hγ₂
    hCγ₁ hCγ₂ hχ₁ hχ₂ hne₁ hne₂ hc₁ hc₂ hb hout r₁ V₁ r₂ V₂ G₁ G₂ hcoef₁ hcoef₂ hηr₁ hηr₂ _ _ g k
    e₁ e₂
  unfold pairDefect fiveTerm
  refine (congrArg norm (sub_five_rearrange _ _ _ _ _ _)).trans_le ?_
  exact hp

open MathlibExt.Analysis.Scattering.W12CompressionAlgebra in
/-- **Headline (SB4 slice 2): Proposition 2.7 with data error.** For the concrete operators of
RC1 and DtN data at distance `δ`, for all weights `x, y`,
`‖⟪y, (P (Q₁ - Q₂) P - P (N₁ - N₂) P) x⟫‖ ≤ δ · A(W₁ C₁⁺ P x, P x) · B((W₂† C₂⁻ P y)*, (P y)*)`,
with `P` the projection on the compatible weights. -/
theorem norm_inner_compress_sub_le_W12 (hR : HabRealise6 τ F Φ DΦ)
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)} {δ : ℝ}
    (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    (hγ₁ : AEStronglyMeasurable γ₁ volume) (hγ₂ : AEStronglyMeasurable γ₂ volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |γ₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |γ₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hne₁ : ∀ x, χ₁ x ≠ 0) (hne₂ : ∀ x, χ₂ x ≠ 0) (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (r₁ V₁ r₂ V₂ : Lp ℂ ∞ (volume : Measure R3)) (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧ V₁ x = coefV γ₁ χ₁ x ∧
      ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧ V₂ x = coefV γ₂ χ₂ x ∧
      ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₁ x = 0 ∧ V₁ x = 0 ∧ ∀ m, G₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₂ x = 0 ∧ V₂ x = 0 ∧ ∀ m, G₂ m x = 0))
    {W₁ W₂ F₁ F₂ : L2 →L[ℂ] L2}
    (hW₁ : (opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) - F₁) ∘L W₁ = 1)
    (hW₂ : W₂ ∘L (opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld) - F₂) = 1) (x y : Weights) :
    ‖⟪y, ((compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection ∘L
      (freeQ (τ := τ) F hη hηc he3 r₁ V₁ G₁ - freeQ (τ := τ) F hη hηc he3 r₂ V₂ G₂) ∘L
      (compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection -
    (compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection ∘L
      (respOp W₁ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁) (srcMinus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁) -
        respOp W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)
          (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)) ∘L
      (compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection) x⟫_ℂ‖ ≤
      δ * cgoCutNorm hτ hR he3 hL hc₁ (W₁ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁
          ((compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
            (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection x)))
          ((compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
            (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection x) *
        cgoCutNorm hτ (habRealise6_conj hR) he3 hL hc₂
          (star (ContinuousLinearMap.adjoint W₂ (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂
            ((compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
              (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection y))))
          (star ((compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
              (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection y)) :=
  norm_inner_compress_sub_le hW₁ hW₂ (fun g k =>
      δ * cgoCutNorm hτ hR he3 hL hc₁ (W₁ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g)) g *
        cgoCutNorm hτ (habRealise6_conj hR) he3 hL hc₂
          (star (ContinuousLinearMap.adjoint W₂ (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k)))
          (star k))
    (hpair_of_compat_err hτ F hη hηc he3 hR hLφ hLd h13 h23 hL hc_min hδ hγ₁ hγ₂ hCγ₁ hCγ₂
      hχ₁ hχ₂ hne₁ hne₂ hc₁ hc₂ hb hout r₁ V₁ r₂ V₂ G₁ G₂ hcoef₁ hcoef₂ hηr₁ hηr₂ hW₁ hW₂) x y

end Main

end MathlibExt.Analysis.Scattering.W12StabPairingErr3D
