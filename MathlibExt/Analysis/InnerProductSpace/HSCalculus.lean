/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.InnerProductSpace.HSRankBound
import Mathlib

/-!
# Calculus of Bessel (Hilbert–Schmidt) bounds

`BesselBound A M` (from `HSRankBound`) says `∑ⱼ ‖A vⱼ‖² ≤ M` for every finite orthonormal family.
This file proves the ideal and linear-space properties used to bound the pieces of
`T_g - 𝒮` in the RC1 positive-tail argument (arXiv 2612.17170v3, `lem:moving-inverse`):

* `besselBound_nonneg`: `0 ≤ M` (the empty family).
* `besselBound_mono`, `besselBound_comp_left`: `‖B A‖²_{𝔖₂} ≤ ‖B‖² ‖A‖²_{𝔖₂}`.
* `besselBound_adjoint`: `‖A†‖_{𝔖₂} ≤ ‖A‖_{𝔖₂}` (through a Hilbert basis of the domain).
* `besselBound_comp_right`: `‖A C‖²_{𝔖₂} ≤ ‖C‖² ‖A‖²_{𝔖₂}`.
* `besselBound_add`, `besselBound_neg`, `besselBound_sub`, `besselBound_smul`, `besselBound_sum`.
* `hsSq A`, the squared Hilbert–Schmidt norm `sup ∑ ‖A vⱼ‖²` over finite orthonormal families:
  `besselBound_hsSq` (it is a Bessel bound once some bound exists) and `hsSq_le`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.InnerProductSpace.HSCalculus

open ContinuousLinearMap MathlibExt.Analysis.InnerProductSpace.HSRankBound
open scoped _root_.InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

theorem besselBound_nonneg {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) : 0 ≤ M := by
  simpa using hA 0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩

theorem besselBound_mono {A : H →L[𝕜] G} {M M' : ℝ} (hA : BesselBound A M) (h : M ≤ M') :
    BesselBound A M' :=
  fun n v hv => (hA n v hv).trans h

theorem besselBound_comp_left {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) (B : G →L[𝕜] K) :
    BesselBound (B ∘L A) (‖B‖ ^ 2 * M) := by
  intro n v hv
  calc ∑ j, ‖(B ∘L A) (v j)‖ ^ 2 ≤ ∑ j, ‖B‖ ^ 2 * ‖A (v j)‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [comp_apply, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
    _ = ‖B‖ ^ 2 * ∑ j, ‖A (v j)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ‖B‖ ^ 2 * M := mul_le_mul_of_nonneg_left (hA n v hv) (by positivity)

/-- **The adjoint has the same Hilbert–Schmidt bound.** -/
theorem besselBound_adjoint {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) :
    BesselBound (adjoint A) M := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  refine besselBound_of_hilbertBasis_adjoint b (adjoint A) fun s => ?_
  rw [adjoint_adjoint]
  have hv : Orthonormal 𝕜 (fun j : Fin s.card => b (s.equivFin.symm j)) :=
    b.orthonormal.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)
  have h := hA s.card _ hv
  calc ∑ i ∈ s, ‖A (b i)‖ ^ 2 = ∑ i : s, ‖A (b i)‖ ^ 2 := (Finset.sum_coe_sort s _).symm
    _ = ∑ j : Fin s.card, ‖A (b (s.equivFin.symm j))‖ ^ 2 :=
        (Equiv.sum_comp s.equivFin.symm (fun i : s => ‖A (b i)‖ ^ 2)).symm
    _ ≤ M := h

theorem besselBound_comp_right {A : G →L[𝕜] K} {M : ℝ} (hA : BesselBound A M) (C : H →L[𝕜] G) :
    BesselBound (A ∘L C) (‖C‖ ^ 2 * M) := by
  have h := besselBound_adjoint (besselBound_comp_left (besselBound_adjoint hA) (adjoint C))
  rwa [adjoint_comp, adjoint_adjoint, adjoint_adjoint, adjoint.norm_map] at h

theorem besselBound_add {A B : H →L[𝕜] G} {MA MB : ℝ} (hA : BesselBound A MA)
    (hB : BesselBound B MB) : BesselBound (A + B) (2 * MA + 2 * MB) := by
  intro n v hv
  have hA' := hA n v hv
  have hB' := hB n v hv
  calc ∑ j, ‖(A + B) (v j)‖ ^ 2 ≤ ∑ j, (2 * ‖A (v j)‖ ^ 2 + 2 * ‖B (v j)‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [add_apply]
        have h1 := norm_add_le (A (v j)) (B (v j))
        have h2 := norm_nonneg (A (v j) + B (v j))
        nlinarith [sq_nonneg (‖A (v j)‖ - ‖B (v j)‖), norm_nonneg (A (v j)),
          norm_nonneg (B (v j))]
    _ = 2 * ∑ j, ‖A (v j)‖ ^ 2 + 2 * ∑ j, ‖B (v j)‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * MA + 2 * MB := by linarith

theorem besselBound_neg {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) : BesselBound (-A) M := by
  intro n v hv
  simpa [neg_apply, norm_neg] using hA n v hv

theorem besselBound_sub {A B : H →L[𝕜] G} {MA MB : ℝ} (hA : BesselBound A MA)
    (hB : BesselBound B MB) : BesselBound (A - B) (2 * MA + 2 * MB) := by
  rw [sub_eq_add_neg]
  exact besselBound_add hA (besselBound_neg hB)

theorem besselBound_smul {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) (c : 𝕜) :
    BesselBound (c • A) (‖c‖ ^ 2 * M) := by
  intro n v hv
  calc ∑ j, ‖(c • A) (v j)‖ ^ 2 = ‖c‖ ^ 2 * ∑ j, ‖A (v j)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_apply, norm_smul, mul_pow]
    _ ≤ ‖c‖ ^ 2 * M := mul_le_mul_of_nonneg_left (hA n v hv) (by positivity)

theorem besselBound_sum {ι : Type*} (s : Finset ι) {A : ι → H →L[𝕜] G} {M : ι → ℝ}
    (hA : ∀ i ∈ s, BesselBound (A i) (M i)) :
    BesselBound (∑ i ∈ s, A i) (s.card * ∑ i ∈ s, M i) := by
  intro n v hv
  calc ∑ j, ‖(∑ i ∈ s, A i) (v j)‖ ^ 2 ≤ ∑ j, ((s.card : ℝ) * ∑ i ∈ s, ‖A i (v j)‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sum_apply]
        calc ‖∑ i ∈ s, A i (v j)‖ ^ 2 ≤ (∑ i ∈ s, ‖A i (v j)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ s.card * ∑ i ∈ s, ‖A i (v j)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = s.card * ∑ i ∈ s, ∑ j, ‖A i (v j)‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ s.card * ∑ i ∈ s, M i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hA i hi n v hv) (by positivity)

/-- **The squared Hilbert–Schmidt norm** `sup ∑ⱼ ‖A vⱼ‖²` over finite orthonormal families
(`0` if unbounded, by the `ℝ` convention for `sSup`). -/
def hsSq (A : H →L[𝕜] G) : ℝ :=
  sSup {s : ℝ | ∃ (n : ℕ) (v : Fin n → H), Orthonormal 𝕜 v ∧ s = ∑ j, ‖A (v j)‖ ^ 2}

theorem hsSq_nonneg (A : H →L[𝕜] G) : 0 ≤ hsSq A :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hs⟩ => hs ▸ Finset.sum_nonneg fun j _ => sq_nonneg _

theorem hsSq_le {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) : hsSq A ≤ M :=
  csSup_le ⟨0, 0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
    fun s ⟨n, v, hv, hs⟩ => hs ▸ hA n v hv

theorem besselBound_hsSq {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) :
    BesselBound A (hsSq A) := fun n v hv =>
  le_csSup ⟨M, fun s ⟨n, v, hv, hs⟩ => hs ▸ hA n v hv⟩ ⟨n, v, hv, rfl⟩

end MathlibExt.Analysis.InnerProductSpace.HSCalculus
