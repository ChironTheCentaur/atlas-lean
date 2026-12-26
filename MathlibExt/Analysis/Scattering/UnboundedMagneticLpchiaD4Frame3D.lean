/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrame3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaDyadic3D

/-!
# d4 against Haberman's norm `N_σ` (rung A2-3d-4i of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md`. Theorem A is **possibly new**; this file is one step
of Lemma lpchia (arXiv 1512.01580), not the theorem.

`framesum_le` with case (III) (`lintegral_box_highmul_le`, shell `shellS`) and the dyadic weight
sums (`dyadicI_le`, `dyadicII_le`, `dyadicIII_le`, weight `habNsWt (refl) σ`) plugged in. Both
weights of `framesum_le` become `habNsWt V σ`, so the bound is `2 · habNs V σ h`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open scoped ENNReal ContDiff

theorem habNsWt_refl_symm (V : R3 ≃ₗᵢ[ℝ] R3) (σ : ℝ) (η : R3) :
    habNsWt (LinearIsometryEquiv.refl ℝ R3) σ (V.symm η) = habNsWt V σ η := by
  have e : ∀ k, inner ℝ (ev k) (V.symm η) = inner ℝ (V (ev k)) η := fun k => by
    rw [← V.inner_map_map, V.apply_symm_apply]
  simp only [habNsWt, LinearIsometryEquiv.coe_refl, id, e]

theorem habNsWt_refl_rotQ_symm (V : R3 ≃ₗᵢ[ℝ] R3) (σ : ℝ) (η : R3) :
    habNsWt (LinearIsometryEquiv.refl ℝ R3) σ (rotQ.symm (V.symm η)) = habNsWt V σ η := by
  have e : ∀ k, inner ℝ (ev k) (rotQ.symm (V.symm η)) = inner ℝ (V (rotQ (ev k))) η :=
    fun k => by rw [← rotQ.inner_map_map, rotQ.apply_symm_apply, ← V.inner_map_map,
      V.apply_symm_apply]
  simp only [habNsWt, LinearIsometryEquiv.coe_refl, id, e, rotQ_ev0, rotQ_ev1, map_neg,
    inner_neg_left, neg_sq]
  ring_nf

/-- **d4 (the `a∇A` term) in a frame**: for `0 < σ < 1`, frame `F` and isometry `V` with
`V e₀ = F.e1`, `V e₁ = F.e2`, the frame box sum of `f h` is at most
`(C M₀² + C M) · 2 N_σ(h)²`, `M₀ = sup |f|`, `M = sup` of the `∂̄_e f` slice norms. -/
theorem lpchia_d4_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3), V (ev 0) = F.e1 → V (ev 1) = F.e2 →
      ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M0 : ℝ}, (∀ x, ‖f x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (fun y => dbarE F f (V y)) (hgt b) ≤ M) →
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxSet F q, ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
        (ENNReal.ofReal (C * M0 ^ 2) + ENNReal.ofReal C * M) * (2 * habNs V σ h) := by
  obtain ⟨C1, hC1, hW1⟩ := dyadicI_le
  obtain ⟨C, hC, H⟩ := framesum_le hσ measurableSet_shellS lintegral_box_highmul_le
    ⟨C1, hC1, fun η => hW1 hσ hσ1 η⟩ (dyadicII_le hσ hσ1) (dyadicIII_le hσ hσ1)
  refine ⟨C, hC, fun F V h0 h1 {f h} hf hfc hh hhc {M0} hM0 {M} hM => ?_⟩
  have := H F V h0 h1 hf hfc hh hhc hM0 hM
  simp only [habNsWt_refl_rotQ_symm V, habNsWt_refl_symm V] at this
  rw [two_mul]; simp only [habNs]
  exact this

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
