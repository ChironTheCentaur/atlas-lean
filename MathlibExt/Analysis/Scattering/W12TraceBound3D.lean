/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12TraceIdentity3D
public import MathlibExt.Analysis.InnerProductSpace.HSCalculus
import Mathlib

/-!
# Trace norm of `A† W B` by Cauchy–Schwarz (RC1, PT4d)

`lem:step7c-w12` bounds `E_a ‖(𝒞⁻)* 𝒲 𝒞⁺‖_{𝔖₁}` by Cauchy–Schwarz in the Hilbert–Schmidt norms
of the sources. In the trace-pairing stand-in of `W12TraceIdentity3D`
(`trNormB b X = sup_{‖Z‖ ≤ 1} |tr_b (Z X)|`):

* `trNormB_adjoint_comp_le`: if `A, B : H → K` have Bessel (Hilbert–Schmidt²) bounds `M_A, M_B`,
  then for every Hilbert basis `b` of `H` and every bounded `W` on `K`,
  `trNormB b (A† W B) ≤ ‖W‖ √M_A √M_B`, and the trace series of `Z A† W B` is summable for every
  bounded `Z` (so `tr_b` is a genuine sum there, not the junk value `0`).
* `trNormW_adjoint_comp_le`: the same on `Weights` with the fixed basis `wBasis`.

Status: DONE (PT4d core). The split `𝒞^± = 𝒞_g^± + 𝒰 V_b^{1/2} E` is handled by applying this to
each piece and `besselBound_add`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TraceBound3D

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped _root_.InnerProductSpace ENNReal NNReal

open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.HSCalculus

section Generic

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*}

omit [CompleteSpace H] [CompleteSpace K] in
/-- A Bessel bound controls the square sum over any finite part of a Hilbert basis. -/
theorem sum_basis_le_of_besselBound {A : H →L[ℂ] K} {M : ℝ} (hA : BesselBound A M)
    (b : HilbertBasis ι ℂ H) (s : Finset ι) : ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ M := by
  classical
  set e := s.equivFin
  have hv : Orthonormal ℂ (fun j : Fin s.card => b (e.symm j : ι)) :=
    b.orthonormal.comp _ (fun j k h => e.symm.injective (Subtype.ext h))
  have h := hA s.card _ hv
  calc ∑ i ∈ s, ‖A (b i)‖ ^ 2 = ∑ i : s, ‖A (b i)‖ ^ 2 := (Finset.sum_coe_sort s _).symm
    _ = ∑ j : Fin s.card, ‖A (b (e.symm j : ι))‖ ^ 2 :=
        (Equiv.sum_comp e.symm (fun i : s => ‖A (b i)‖ ^ 2)).symm
    _ ≤ M := h

/-- The trace terms of `Z A† W B` are dominated termwise. -/
theorem norm_trace_term_le (A B : H →L[ℂ] K) (W : K →L[ℂ] K) (Z : H →L[ℂ] H) (x : H) :
    ‖⟪x, (Z ∘L adjoint A ∘L W ∘L B) x⟫_ℂ‖ ≤ ‖W‖ * (‖(A ∘L adjoint Z) x‖ * ‖B x‖) := by
  have e : ⟪x, (Z ∘L adjoint A ∘L W ∘L B) x⟫_ℂ = ⟪(A ∘L adjoint Z) x, W (B x)⟫_ℂ := by
    simp only [comp_apply]
    rw [← adjoint_inner_left Z, adjoint_inner_right A]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖(A ∘L adjoint Z) x‖ * ‖W (B x)‖ ≤ ‖(A ∘L adjoint Z) x‖ * (‖W‖ * ‖B x‖) :=
        mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _)
    _ = ‖W‖ * (‖(A ∘L adjoint Z) x‖ * ‖B x‖) := by ring

/-- Finite partial sums of the dominating series, by Cauchy–Schwarz. -/
theorem sum_trace_dom_le {A B : H →L[ℂ] K} {MA MB : ℝ} (hA : BesselBound A MA)
    (hB : BesselBound B MB) (W : K →L[ℂ] K) {Z : H →L[ℂ] H} (hZ : ‖Z‖ ≤ 1)
    (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    ∑ i ∈ s, ‖W‖ * (‖(A ∘L adjoint Z) (b i)‖ * ‖B (b i)‖) ≤ ‖W‖ * (√MA * √MB) := by
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
  have hAZ := besselBound_comp_right hA (adjoint Z)
  have hZ' : ‖adjoint Z‖ ^ 2 * MA ≤ MA := by
    have h0 := besselBound_nonneg hA
    rw [adjoint.norm_map]
    have : ‖Z‖ ^ 2 ≤ 1 := by
      have := norm_nonneg Z
      nlinarith
    nlinarith
  gcongr
  · exact (sum_basis_le_of_besselBound hAZ b s).trans hZ'
  · exact sum_basis_le_of_besselBound hB b s

/-- **PT4d.** `trNorm_b (A† W B) ≤ ‖W‖ √M_A √M_B` for Bessel bounds `M_A`, `M_B` of `A`, `B`. -/
theorem trNormB_adjoint_comp_le {A B : H →L[ℂ] K} {MA MB : ℝ} (hA : BesselBound A MA)
    (hB : BesselBound B MB) (W : K →L[ℂ] K) (b : HilbertBasis ι ℂ H) :
    trNormB b (adjoint A ∘L W ∘L B) ≤ ENNReal.ofReal (‖W‖ * (√MA * √MB)) := by
  refine iSup_le fun Z => ?_
  obtain ⟨Z, hZ⟩ := Z
  set f : ι → ℂ := fun i => ⟪b i, (Z ∘L adjoint A ∘L W ∘L B) (b i)⟫_ℂ
  set g : ι → ℝ := fun i => ‖W‖ * (‖(A ∘L adjoint Z) (b i)‖ * ‖B (b i)‖)
  have hg0 : 0 ≤ g := fun i => by positivity
  have hfg : ∀ i, ‖f i‖ ≤ g i := fun i => norm_trace_term_le A B W Z (b i)
  have hsum : ∀ s : Finset ι, ∑ i ∈ s, g i ≤ ‖W‖ * (√MA * √MB) :=
    sum_trace_dom_le hA hB W hZ b
  have hgs : Summable g := summable_of_sum_le hg0 hsum
  have hfs : Summable fun i => ‖f i‖ := hgs.of_nonneg_of_le (fun i => norm_nonneg _) hfg
  have htr : trB b (Z ∘L (adjoint A ∘L W ∘L B)) = ∑' i, f i := rfl
  have hle : ‖trB b (Z ∘L (adjoint A ∘L W ∘L B))‖ ≤ ‖W‖ * (√MA * √MB) := by
    rw [htr]
    refine (norm_tsum_le_tsum_norm hfs).trans ?_
    refine (hfs.tsum_le_tsum hfg hgs).trans ?_
    exact Real.tsum_le_of_sum_le hg0 hsum
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hle

/-- The trace series of `Z A† W B` is summable for every bounded `Z`. -/
theorem summable_trace_adjoint_comp {A B : H →L[ℂ] K} {MA MB : ℝ} (hA : BesselBound A MA)
    (hB : BesselBound B MB) (W : K →L[ℂ] K) (b : HilbertBasis ι ℂ H) {Z : H →L[ℂ] H}
    (hZ : ‖Z‖ ≤ 1) :
    Summable fun i => ⟪b i, (Z ∘L (adjoint A ∘L W ∘L B)) (b i)⟫_ℂ := by
  have hg0 : 0 ≤ fun i => ‖W‖ * (‖(A ∘L adjoint Z) (b i)‖ * ‖B (b i)‖) := fun i => by positivity
  have hgs := summable_of_sum_le hg0 (sum_trace_dom_le hA hB W hZ b)
  exact Summable.of_norm (hgs.of_nonneg_of_le (fun i => norm_nonneg _)
    fun i => norm_trace_term_le A B W Z (b i))

end Generic

section Weights

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **PT4d on `Weights`.** `trNorm_W (A† W B) ≤ ‖W‖ √M_A √M_B`. -/
theorem trNormW_adjoint_comp_le {A B : Weights →L[ℂ] K} {MA MB : ℝ} (hA : BesselBound A MA)
    (hB : BesselBound B MB) (W : K →L[ℂ] K) :
    trNormW (adjoint A ∘L W ∘L B) ≤ ENNReal.ofReal (‖W‖ * (√MA * √MB)) :=
  trNormB_adjoint_comp_le hA hB W wBasis

end Weights

end MathlibExt.Analysis.Scattering.W12TraceBound3D
