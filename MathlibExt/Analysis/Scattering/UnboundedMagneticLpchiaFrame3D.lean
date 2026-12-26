/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFull3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaBox3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaSplit3D

/-!
# d4 in a frame (rung A2-3d-4h of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md`. Theorem A is **possibly new**; this file is one step
of Lemma lpchia (arXiv 1512.01580), not the theorem.

For a frame `F` and an isometry `V` with `V e₀ = F.e1`, `V e₁ = F.e2` (for example `habV U` for
`rotHabFrame U`), the frame boxes `boxSet F q` are bounded through `fullsum_le` for the pair
`(f ∘ V, h ∘ V)`; `∂̄` of `f ∘ V` is the frame `∂̄_e f` at `V x`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open scoped ENNReal ContDiff

theorem eq_sum_ev (v : R3) : v = v 0 • ev 0 + v 1 • ev 1 + v 2 • ev 2 := by
  ext k; fin_cases k <;> simp [ev]

theorem clm_eq_sum_ev (L : R3 →L[ℝ] ℂ) (v : R3) :
    L v = (v 0 : ℂ) * L (ev 0) + (v 1 : ℂ) * L (ev 1) + (v 2 : ℂ) * L (ev 2) := by
  conv_lhs => rw [eq_sum_ev v]
  simp only [map_add, map_smul, Complex.real_smul]

/-- `∂̄` of `f ∘ V` is the frame `∂̄_e f`. -/
theorem dbar3_comp_frame (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3) (h0 : V (ev 0) = F.e1)
    (h1 : V (ev 1) = F.e2) {f : R3 → ℂ} (hf : Differentiable ℝ f) (x : R3) :
    dbar3 (f ∘ V) x = dbarE F f (V x) := by
  have hd : ∀ v : R3, fderiv ℝ (f ∘ V) x v = fderiv ℝ f (V x) (V v) := by
    intro v
    have := (hf (V x)).hasFDerivAt.comp x V.toContinuousLinearEquiv.hasFDerivAt
    rw [this.fderiv]; rfl
  simp only [dbar3, dbarE, dbarC, BoundedMagneticCalderonStatement3D.pd, Fin.sum_univ_three]
  rw [hd, hd]
  change fderiv ℝ f (V x) (V (ev 0)) + Complex.I * fderiv ℝ f (V x) (V (ev 1)) =
    _ * fderiv ℝ f (V x) (ev 0) + _ * fderiv ℝ f (V x) (ev 1) + _ * fderiv ℝ f (V x) (ev 2)
  rw [h0, h1, clm_eq_sum_ev _ F.e1, clm_eq_sum_ev _ F.e2]
  simp only [ev]
  ring

theorem lintegral_weight_iso (V : R3 ≃ₗᵢ[ℝ] R3) (w : R3 → ℝ) (h : R3 → ℂ) :
    ∫⁻ η, ENNReal.ofReal (w η) * ‖𝓕 (h ∘ V) η‖ₑ ^ 2 =
      ∫⁻ η, ENNReal.ofReal (w (V.symm η)) * ‖𝓕 h η‖ₑ ^ 2 := by
  simp_rw [fourier_comp_linearIsometry]
  have e : ∀ η, ENNReal.ofReal (w η) * ‖𝓕 h (V η)‖ₑ ^ 2 =
      (fun ζ => ENNReal.ofReal (w (V.symm ζ)) * ‖𝓕 h ζ‖ₑ ^ 2) (V η) := by
    intro η; simp
  rw [lintegral_congr e]
  exact V.measurePreserving.lintegral_comp_emb V.toHomeomorph.measurableEmbedding
    (fun ζ => ENNReal.ofReal (w (V.symm ζ)) * ‖𝓕 h ζ‖ₑ ^ 2)

theorem boxSet_subset (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3) (h0 : V (ev 0) = F.e1)
    (h1 : V (ev 1) = F.e2) (q : ℕ × ℕ) :
    boxSet F q ⊆ V.symm ⁻¹' boxS (2 ^ q.1) (2 ^ q.2) := by
  intro ξ hξ
  have hp : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
  have key : ∀ (k : Fin 3) (e : R3), V (ev k) = e → ∀ c : ℝ, 0 ≤ c →
      |inner ℝ e (freq ξ)| ≤ c → |inner ℝ (ev k) (V.symm ξ)| ≤ c := by
    intro k e he c hc hle
    have : inner ℝ (ev k) (V.symm ξ) = inner ℝ e ξ := by
      rw [← he, ← V.inner_map_map, V.apply_symm_apply]
    rw [this]
    rw [freq, inner_smul_right, abs_mul, abs_of_pos (by positivity)] at hle
    nlinarith [abs_nonneg (inner ℝ e ξ)]
  exact ⟨key 0 _ h0 _ (by positivity) hξ.1, key 1 _ h1 _ (by positivity) hξ.2⟩

theorem lintegral_boxSet_le (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3) (h0 : V (ev 0) = F.e1)
    (h1 : V (ev 1) = F.e2) (g : R3 → ℂ) (q : ℕ × ℕ) :
    ∫⁻ ξ in boxSet F q, ‖𝓕 g ξ‖ₑ ^ 2 ≤
      ∫⁻ ξ in boxS (2 ^ q.1) (2 ^ q.2), ‖𝓕 (g ∘ V) ξ‖ₑ ^ 2 := by
  simp_rw [fourier_comp_linearIsometry]
  refine (lintegral_mono_set (boxSet_subset F V h0 h1 q)).trans (le_of_eq ?_)
  have e : ∀ ξ, ‖𝓕 g ξ‖ₑ ^ 2 = (fun ζ => ‖𝓕 g (V ζ)‖ₑ ^ 2) (V.symm ξ) := by
    intro ξ; simp
  rw [setLIntegral_congr_fun_ae ((measurableSet_boxS _ _).preimage V.symm.continuous.measurable) (Filter.Eventually.of_forall
    fun ξ _ => e ξ)]
  exact V.symm.measurePreserving.setLIntegral_comp_preimage_emb
    V.symm.toHomeomorph.measurableEmbedding (fun ζ => ‖𝓕 g (V ζ)‖ₑ ^ 2) _

/-- **d4 in a frame**: the frame boxes of `f h`, with `∂̄_e f` along the slices of the frame. -/
theorem framesum_le {σ : ℝ} (hσ : 0 < σ) {shell : ℝ → Set R3}
    (hsh : ∀ κ, MeasurableSet (shell κ)) (hIII : HighCase shell) {w : R3 → ℝ}
    (hWI : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        (boxS (4 * 2 ^ q.1) (4 * 2 ^ q.2)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η))
    (hWII : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) *
        ((q.2.1 : ℝ≥0∞) + 6) * ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹ *
        (boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η))
    (hWIII : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹ *
        (shell (2 ^ (q.2.1 + 4 + q.2.2))).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3), V (ev 0) = F.e1 → V (ev 1) = F.e2 →
      ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M0 : ℝ}, (∀ x, ‖f x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (fun y => dbarE F f (V y)) (hgt b) ≤ M) →
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxSet F q, ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
        (ENNReal.ofReal (C * M0 ^ 2) + ENNReal.ofReal C * M) *
          ((∫⁻ η, ENNReal.ofReal (w (V.symm η)) * ‖𝓕 h η‖ₑ ^ 2) +
            ∫⁻ η, ENNReal.ofReal (w (rotQ.symm (V.symm η))) * ‖𝓕 h η‖ₑ ^ 2) := by
  obtain ⟨C, hC, H⟩ := fullsum_le hσ hsh hIII hWI hWII hWIII
  refine ⟨C, hC, fun F V h0 h1 {f h} hf hfc hh hhc {M0} hM0 {M} hM => ?_⟩
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have e : dbar3 (f ∘ V) = fun y => dbarE F f (V y) := funext (dbar3_comp_frame F V h0 h1 hd)
  have H2 := H (f := f ∘ V) (h := h ∘ V) (hf.comp V.contDiff)
    (hfc.comp_homeomorph V.toHomeomorph) (hh.comp V.contDiff)
    (hhc.comp_homeomorph V.toHomeomorph) (M0 := M0) (fun x => hM0 (V x)) (M := M)
    (fun b => by rw [e]; exact hM b)
  rw [lintegral_weight_iso V w h, lintegral_weight_iso V (fun η => w (rotQ.symm η)) h] at H2
  refine le_trans (tsum_le_tsum fun q => ?_) H2
  exact mul_le_mul_of_nonneg_left (lintegral_boxSet_le F V h0 h1 _ q) zero_le

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
