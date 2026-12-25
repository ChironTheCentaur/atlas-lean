/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12CompressedTrace3D
import Mathlib

/-!
# Trace norm of an operator with a factorised pairing bound (CAL-STAB-ROUGH-W12, SB4 slice 3c, R1)

The data error of the stability proof is an operator `X` on the weights with a pairing bound
`‖⟪y, X x⟫‖ ≤ δ A(P x) B(P y)` (`W12StabPairingErr3D.norm_inner_compress_sub_le_W12`). This file
turns such a bound into a bound on the trace-norm stand-in
`trNormB b X = sup_{‖Z‖ ≤ 1} |∑ᵢ ⟪bᵢ, Z X bᵢ⟫|` of `W12TraceIdentity3D`, by Cauchy–Schwarz on the
trace series (no Riesz operator and no complexified `H¹` form needed):

`|⟪bᵢ, Z X bᵢ⟫| = |⟪Z† bᵢ, X bᵢ⟫| ≤ c ‖α bᵢ‖ ‖β Z† bᵢ‖`, and
`∑ᵢ ‖α bᵢ‖ ‖(β Z†) bᵢ‖ ≤ (∑ ‖α bᵢ‖²)^{1/2} (∑ ‖(β Z†) bᵢ‖²)^{1/2} ≤ √M_α √M_β`
(the Hilbert–Schmidt ideal `besselBound_comp_right` gives `‖β Z†‖²_{𝔖₂} ≤ ‖Z‖² M_β`).

* `norm_trace_term_le_of_pairing`: the termwise bound.
* `trSummable_of_pairing_le`, `trNormB_le_of_pairing_le` (**R1 headline**): if
  `‖⟪y, X x⟫‖ ≤ c ‖α x‖ ‖β y‖` for all `x, y`, with Bessel bounds `M_α`, `M_β`, then the trace
  series of `Z X` is absolutely summable for every contraction `Z` (`TrSummable b X`), and
  `trNormB b X ≤ c √M_α √M_β`.
* `trSummable_trNormB_le_of_compress` (**(S1), abstract**): the form with a contraction `P` and
  size functions `A ≤ ‖α ·‖`, `B ≤ ‖β ·‖`, as `norm_inner_compress_sub_le_W12` supplies it.
* `trSummable_trNormW_le_of_compress`: the same on `Weights` with `wBasis`.

## Status

SB4 slice 3c, rung R1: DONE. Open: R2 (linear CGO jet maps `α`, `β` with `A ≤ √2 ‖α ·‖`),
R3/R4 (explicit `M_α`, `M_β`), R5 (assembly for the concrete operators).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabTraceErr3D

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped _root_.InnerProductSpace ENNReal NNReal

open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12TraceBound3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.HSCalculus

section Generic

variable {H K₁ K₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] {ι : Type*}

omit [CompleteSpace K₁] [CompleteSpace K₂] in
/-- The trace terms of `Z X` under a factorised pairing bound:
`‖⟪x, Z X x⟫‖ ≤ c ‖α x‖ ‖(β Z†) x‖`. -/
theorem norm_trace_term_le_of_pairing {X : H →L[ℂ] H} {α : H →L[ℂ] K₁} {β : H →L[ℂ] K₂}
    {c : ℝ} (hX : ∀ x y, ‖⟪y, X x⟫_ℂ‖ ≤ c * ‖α x‖ * ‖β y‖) (Z : H →L[ℂ] H) (x : H) :
    ‖⟪x, (Z ∘L X) x⟫_ℂ‖ ≤ c * (‖α x‖ * ‖(β ∘L adjoint Z) x‖) := by
  have e : ⟪x, (Z ∘L X) x⟫_ℂ = ⟪adjoint Z x, X x⟫_ℂ := by
    rw [comp_apply, ← adjoint_inner_left Z]
  rw [e, comp_apply, ← mul_assoc]
  exact hX x (adjoint Z x)

omit [CompleteSpace K₁] in
/-- Finite partial sums of the dominating series, by Cauchy–Schwarz and the HS ideal. -/
theorem sum_pairing_dom_le {α : H →L[ℂ] K₁} {β : H →L[ℂ] K₂} {Mα Mβ c : ℝ} (hc : 0 ≤ c)
    (hα : BesselBound α Mα) (hβ : BesselBound β Mβ) {Z : H →L[ℂ] H} (hZ : ‖Z‖ ≤ 1)
    (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    ∑ i ∈ s, c * (‖α (b i)‖ * ‖(β ∘L adjoint Z) (b i)‖) ≤ c * (√Mα * √Mβ) := by
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
  have hβZ := besselBound_comp_right hβ (adjoint Z)
  have hZ' : ‖adjoint Z‖ ^ 2 * Mβ ≤ Mβ := by
    have h0 := besselBound_nonneg hβ
    rw [adjoint.norm_map]
    have : ‖Z‖ ^ 2 ≤ 1 := by
      have := norm_nonneg Z
      nlinarith
    nlinarith
  gcongr
  · exact sum_basis_le_of_besselBound hα b s
  · exact (sum_basis_le_of_besselBound hβZ b s).trans hZ'

omit [CompleteSpace K₁] in
/-- The trace series of `Z X` is absolutely summable for every contraction `Z`. -/
theorem summable_norm_trace_of_pairing_le {X : H →L[ℂ] H} {α : H →L[ℂ] K₁} {β : H →L[ℂ] K₂}
    {Mα Mβ c : ℝ} (hc : 0 ≤ c) (hα : BesselBound α Mα) (hβ : BesselBound β Mβ)
    (hX : ∀ x y, ‖⟪y, X x⟫_ℂ‖ ≤ c * ‖α x‖ * ‖β y‖) (b : HilbertBasis ι ℂ H) {Z : H →L[ℂ] H}
    (hZ : ‖Z‖ ≤ 1) :
    Summable fun i => ‖⟪b i, (Z ∘L X) (b i)⟫_ℂ‖ := by
  have hg0 : 0 ≤ fun i => c * (‖α (b i)‖ * ‖(β ∘L adjoint Z) (b i)‖) := fun i => by positivity
  have hgs := summable_of_sum_le hg0 (sum_pairing_dom_le hc hα hβ hZ b)
  exact hgs.of_nonneg_of_le (fun i => norm_nonneg _)
    fun i => norm_trace_term_le_of_pairing hX Z (b i)

omit [CompleteSpace K₁] in
/-- **R1 (summability).** A factorised pairing bound with Bessel bounds gives `TrSummable b X`. -/
theorem trSummable_of_pairing_le {X : H →L[ℂ] H} {α : H →L[ℂ] K₁} {β : H →L[ℂ] K₂}
    {Mα Mβ c : ℝ} (hc : 0 ≤ c) (hα : BesselBound α Mα) (hβ : BesselBound β Mβ)
    (hX : ∀ x y, ‖⟪y, X x⟫_ℂ‖ ≤ c * ‖α x‖ * ‖β y‖) (b : HilbertBasis ι ℂ H) :
    TrSummable b X :=
  fun _ hZ => Summable.of_norm (summable_norm_trace_of_pairing_le hc hα hβ hX b hZ)

omit [CompleteSpace K₁] in
/-- **R1 (headline).** If `‖⟪y, X x⟫‖ ≤ c ‖α x‖ ‖β y‖` for all `x, y` and `α`, `β` have Bessel
(Hilbert–Schmidt²) bounds `M_α`, `M_β`, then `trNorm_b X ≤ c √M_α √M_β`. -/
theorem trNormB_le_of_pairing_le {X : H →L[ℂ] H} {α : H →L[ℂ] K₁} {β : H →L[ℂ] K₂}
    {Mα Mβ c : ℝ} (hc : 0 ≤ c) (hα : BesselBound α Mα) (hβ : BesselBound β Mβ)
    (hX : ∀ x y, ‖⟪y, X x⟫_ℂ‖ ≤ c * ‖α x‖ * ‖β y‖) (b : HilbertBasis ι ℂ H) :
    trNormB b X ≤ ENNReal.ofReal (c * (√Mα * √Mβ)) := by
  refine iSup_le fun Z => ?_
  obtain ⟨Z, hZ⟩ := Z
  set f : ι → ℂ := fun i => ⟪b i, (Z ∘L X) (b i)⟫_ℂ
  set g : ι → ℝ := fun i => c * (‖α (b i)‖ * ‖(β ∘L adjoint Z) (b i)‖)
  have hg0 : 0 ≤ g := fun i => by positivity
  have hfg : ∀ i, ‖f i‖ ≤ g i := fun i => norm_trace_term_le_of_pairing hX Z (b i)
  have hsum : ∀ s : Finset ι, ∑ i ∈ s, g i ≤ c * (√Mα * √Mβ) := sum_pairing_dom_le hc hα hβ hZ b
  have hgs : Summable g := summable_of_sum_le hg0 hsum
  have hfs : Summable fun i => ‖f i‖ := hgs.of_nonneg_of_le (fun i => norm_nonneg _) hfg
  have hle : ‖trB b (Z ∘L X)‖ ≤ c * (√Mα * √Mβ) := by
    change ‖∑' i, f i‖ ≤ _
    refine (norm_tsum_le_tsum_norm hfs).trans ?_
    refine (hfs.tsum_le_tsum hfg hgs).trans ?_
    exact Real.tsum_le_of_sum_le hg0 hsum
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hle

/-- **(S1), abstract form.** For a contraction `P`, size functions `A, B ≥ 0` with
`A ≤ ‖α ·‖`, `B ≤ ‖β ·‖`, and `‖⟪y, X x⟫‖ ≤ δ A(P x) B(P y)`:
`TrSummable b X` and `trNorm_b X ≤ δ √M_α √M_β`. -/
theorem trSummable_trNormB_le_of_compress {X P : H →L[ℂ] H} (hP : ‖P‖ ≤ 1)
    {α : H →L[ℂ] K₁} {β : H →L[ℂ] K₂} {Mα Mβ δ : ℝ} (hδ : 0 ≤ δ)
    (hα : BesselBound α Mα) (hβ : BesselBound β Mβ) {A B : H → ℝ}
    (hA0 : ∀ g, 0 ≤ A g) (hB0 : ∀ k, 0 ≤ B k) (hA : ∀ g, A g ≤ ‖α g‖) (hB : ∀ k, B k ≤ ‖β k‖)
    (hX : ∀ x y, ‖⟪y, X x⟫_ℂ‖ ≤ δ * A (P x) * B (P y)) (b : HilbertBasis ι ℂ H) :
    TrSummable b X ∧ trNormB b X ≤ ENNReal.ofReal (δ * (√Mα * √Mβ)) := by
  have hαP := besselBound_comp_contraction hα hP
  have hβP := besselBound_comp_contraction hβ hP
  have hX' : ∀ x y, ‖⟪y, X x⟫_ℂ‖ ≤ δ * ‖(α ∘L P) x‖ * ‖(β ∘L P) y‖ := fun x y => by
    refine (hX x y).trans ?_
    rw [comp_apply, comp_apply]
    have h1 := hA (P x)
    have h2 := hB (P y)
    have h3 := hA0 (P x)
    have h4 := hB0 (P y)
    have : A (P x) * B (P y) ≤ ‖α (P x)‖ * ‖β (P y)‖ := mul_le_mul h1 h2 h4 (h3.trans h1)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left this hδ
  exact ⟨trSummable_of_pairing_le hδ hαP hβP hX' b, trNormB_le_of_pairing_le hδ hαP hβP hX' b⟩

end Generic

section Weights

variable {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- **(S1) on `Weights`** with the fixed basis `wBasis`. -/
theorem trSummable_trNormW_le_of_compress {X P : Weights →L[ℂ] Weights} (hP : ‖P‖ ≤ 1)
    {α : Weights →L[ℂ] K₁} {β : Weights →L[ℂ] K₂} {Mα Mβ δ : ℝ} (hδ : 0 ≤ δ)
    (hα : BesselBound α Mα) (hβ : BesselBound β Mβ) {A B : Weights → ℝ}
    (hA0 : ∀ g, 0 ≤ A g) (hB0 : ∀ k, 0 ≤ B k) (hA : ∀ g, A g ≤ ‖α g‖) (hB : ∀ k, B k ≤ ‖β k‖)
    (hX : ∀ x y, ‖⟪y, X x⟫_ℂ‖ ≤ δ * A (P x) * B (P y)) :
    TrSummable wBasis X ∧ trNormW X ≤ ENNReal.ofReal (δ * (√Mα * √Mβ)) :=
  trSummable_trNormB_le_of_compress hP hδ hα hβ hA0 hB0 hA hB hX wBasis

end Weights

end MathlibExt.Analysis.Scattering.W12StabTraceErr3D
