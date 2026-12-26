/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaBoxMul3D
public import MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D

/-!
# The box sum of a product in the CGO frame (rung A2-3d-3b of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Theorem A is **possibly new**; this file is one
step of Haberman's Lemma lpchia (arXiv 1512.01580), not the theorem.

`habV U` is a frame isometry for `rotHabFrame U` (`e₁ ↦ U e₁`, `e₂ ↦ −U e₂`), `kB` a smooth box
window with `𝓕 kB = 1` on `[-1, 1]`. With these, `boxSum_le` and the slice Sobolev bound give, for
`|H| ≤ |A||G|`: `∑ 2^{-i-j} ∫_{box} |Ĥ|² ≤ (C ‖A‖_{L^∞L²} wMass_{σ'}(G))²`, one constant for every
`U`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The reflection `e₂ ↦ −e₂` (Lean index 1), fixing the other two axes. -/
def reflE2 : R3 ≃ₗᵢ[ℝ] R3 := (ℝ ∙ ev 1)ᗮ.reflection

theorem reflE2_ev0 : reflE2 (ev 0) = ev 0 := by
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ev, ev,
    EuclideanSpace.inner_single_left]
  simp

theorem reflE2_ev1 : reflE2 (ev 1) = -ev 1 :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg _

/-- The frame isometry of `rotHabFrame U`. -/
def habV (U : Rot) : R3 ≃ₗᵢ[ℝ] R3 := reflE2.trans (rotU U)

theorem habV_ev0 (U : Rot) : habV U (ev 0) = (rotHabFrame U).e1 := by
  simp only [habV, LinearIsometryEquiv.trans_apply, reflE2_ev0, rotHabFrame]; rfl

theorem habV_ev1 (U : Rot) : habV U (ev 1) = (rotHabFrame U).e2 := by
  simp only [habV, LinearIsometryEquiv.trans_apply, reflE2_ev1, rotHabFrame,
    map_neg]; rfl

/-- The smooth box window: `𝓕 kB = phiB`, which is `1` on `[-1, 1]`. -/
def kB : ℝ → ℂ := kerOf fun t => phiB (1 * t)

theorem isBump_kB : IsBumpProfile fun t => phiB (1 * t) := isBumpProfile_phiB_comp one_pos

theorem integrable_kB : Integrable kB := isBump_kB.integrable_kerOf

theorem measurable_kB : Measurable kB := isBump_kB.continuous_kerOf.measurable

theorem one_le_norm_fourier_kB {t : ℝ} (ht : |t| ≤ 1) : 1 ≤ ‖𝓕 kB t‖ := by
  rw [kB, isBump_kB.fourier_kerOf, one_mul, phiB_eq_one ht]; simp

theorem boxConst_kB_ne_top {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ kB kB ≠ ⊤ := by
  rw [kB, isBump_kB.kerOf_eq]
  refine boxConst_schwartz_ne_top (by
    have : 0 < 1 - σ / 2 := by linarith
    positivity) ?_ (by positivity) _ _
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem one_sub_two_rpow_inv_ne_top {σ : ℝ} (hσ0 : 0 < σ) :
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-σ)))⁻¹ ≠ ⊤ := by
  refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

/-- **Box sum of a product in the CGO frame**, one constant for every rotation `U`. -/
theorem boxSum_habV_le {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Rot) (H A G : R3 → ℂ), (∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) →
      Integrable H → Measurable H → Measurable A → Integrable G → Continuous G →
      Integrable (𝓕 G) →
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxSet (rotHabFrame U) q, ‖𝓕 H ξ‖ₑ ^ 2 ≤
        (C * mixLinf 2 (A ∘ habV U) * wMassF (habV U) σ' G) ^ 2 := by
  obtain ⟨Cs, hCs, hs⟩ := slice_sobolev_frame hσ0 hσσ' hσ1
  refine ⟨(1 - ENNReal.ofReal ((2 : ℝ) ^ (-σ)))⁻¹ *
    boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ kB kB * Cs, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (one_sub_two_rpow_inv_ne_top hσ0) (boxConst_kB_ne_top hσ0 hσ1)) hCs,
    fun U H A G hHAG hH hHm hA hG hGc hFG => ?_⟩
  have h := boxSum_le (rotHabFrame U) (habV U) (habV_ev0 U) (habV_ev1 U) hσ0 hσ1
    integrable_kB integrable_kB measurable_kB measurable_kB
    (fun t ht => one_le_norm_fourier_kB ht) (fun t ht => one_le_norm_fourier_kB ht)
    hHAG hH hHm hA.eNorm hGc.measurable.eNorm
  refine h.trans ?_
  have hss := hs (habV U) G hG hGc hFG
  calc ((1 - ENNReal.ofReal ((2 : ℝ) ^ (-σ)))⁻¹) ^ 2 *
        (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ kB kB * mixLinf 2 (A ∘ habV U) *
          mixLpq 2 (2 / (1 - σ)) (G ∘ habV U)) ^ 2
      ≤ ((1 - ENNReal.ofReal ((2 : ℝ) ^ (-σ)))⁻¹) ^ 2 *
        (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ kB kB * mixLinf 2 (A ∘ habV U) *
          (Cs * wMassF (habV U) σ' G)) ^ 2 := by gcongr
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
