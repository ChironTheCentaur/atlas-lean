/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module
public import MathlibExt.Analysis.Scattering.WeakDtNPairingContinuity3D
public import MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D

/-!
# The Laplace DtN map near a right-angle edge (AH106a adjacent-face Calderón, piece P3)

PARTIAL. This file collects the steps of P3 as they are proved.

* `abs_weakAnisoDtNPairing_sub_le_of_trace`: replacing Dirichlet data `G` by smooth data `u` whose
  trace differs from `G`'s by the trace of `Φ` changes the pairing by at most `K ‖Φ‖_{H¹} ‖H‖_{H¹}`.
* `norm_embH1_sq_le`: `‖Φ‖²_{H¹(Q_L)} ≤ |Q_L| (M₀² + 3 M₁²)` from pointwise bounds `|Φ| ≤ M₀`,
  `|∂ᵢΦ| ≤ M₁` on the cube.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.EdgeDtNKernel3D

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.WeakDtNPairingContinuity3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

section Generic

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
  (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c_min C_max A)

/-- **Data replacement**: if `u - Φ` and `G` have the same trace on `∂Q_L`, the pairings of `G`
and `u` differ by at most `C_max (C_max / c_min) ‖Φ‖ ‖H‖`. -/
theorem abs_weakAnisoDtNPairing_sub_le_of_trace {u Φ G : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hΦ : ContDiff ℝ 2 Φ) (hG : ContDiff ℝ 2 G)
    (htr : HasSameBdryTraceR L (u - Φ) G) (H : H1Box3 L) :
    |weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL G (hG.of_le (by norm_num))) H -
        weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL u (hu.of_le (by norm_num))) H| ≤
      C_max * (C_max / c_min) * ‖embH1 L hL Φ (hΦ.of_le (by norm_num))‖ * ‖H‖ := by
  have hmem := embH1_sub_mem_H10Box3_of_sameBdryTrace hL (hu.sub hΦ) hG htr
  have e1 := weakAnisoDtNPairing_congr_trace hL hc_min hA hE (h₁ := H) (h₂ := H) hmem
    (by simp)
  have e2 : embH1 L hL (fun x => u x - Φ x) (((hu.sub hΦ).of_le (by norm_num))) =
      embH1 L hL u (hu.of_le (by norm_num)) - embH1 L hL Φ (hΦ.of_le (by norm_num)) :=
    embH1_sub hL _ _
  rw [e2, weakAnisoDtNPairing_sub_left] at e1
  rw [← e1, sub_sub_cancel_left, abs_neg]
  exact abs_weakAnisoDtNPairing_le hL hc_min hA hE _ _

/-- **`H¹` norm from pointwise bounds** on the cube. -/
theorem norm_embH1_sq_le {Φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) {M₀ M₁ : ℝ}
    (h0 : ∀ x ∈ boxSetND b3 L, |Φ x| ≤ M₀) (h1 : ∀ x ∈ boxSetND b3 L, ∀ i, |gradVec Φ x i| ≤ M₁) :
    ‖embH1 L hL Φ hΦ‖ ^ 2 ≤ (μBox3 L).real Set.univ * (M₀ ^ 2 + 3 * M₁ ^ 2) := by
  rw [h1_norm_sq_eq, h1ValNormSq_embH1, h1GradNormSq_embH1]
  have hm := measurableSet_boxSetND b3 L
  have hpt : ∀ x ∈ boxSetND b3 L, (Φ x) ^ 2 + ∑ i : Fin 3, (gradVec Φ x i) ^ 2 ≤
      M₀ ^ 2 + 3 * M₁ ^ 2 := by
    intro x hx
    have a0 : (Φ x) ^ 2 ≤ M₀ ^ 2 := sq_le_sq' (abs_le.1 (h0 x hx)).1 (abs_le.1 (h0 x hx)).2
    have ai : ∀ i, (gradVec Φ x i) ^ 2 ≤ M₁ ^ 2 := fun i =>
      sq_le_sq' (abs_le.1 (h1 x hx i)).1 (abs_le.1 (h1 x hx i)).2
    rw [Fin.sum_univ_three]
    linarith [ai 0, ai 1, ai 2]
  have hc0 : Continuous fun x => (Φ x) ^ 2 := hΦ.continuous.pow 2
  have hc1 : Continuous fun x => ∑ i : Fin 3, (gradVec Φ x i) ^ 2 := by
    exact continuous_finsetSum _ fun i _ => (continuous_gradVec_coord_h1 hΦ i).pow 2
  have hi0 : IntegrableOn (fun x => (Φ x) ^ 2) (boxSetND b3 L) :=
    (hc0.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hi1 : IntegrableOn (fun x => ∑ i : Fin 3, (gradVec Φ x i) ^ 2) (boxSetND b3 L) :=
    (hc1.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  rw [← integral_add hi0 hi1]
  calc ∫ x in boxSetND b3 L, ((Φ x) ^ 2 + ∑ i : Fin 3, (gradVec Φ x i) ^ 2)
      ≤ ∫ _ in boxSetND b3 L, (M₀ ^ 2 + 3 * M₁ ^ 2) :=
        setIntegral_mono_on (hi0.add hi1) (integrableOn_const (by
          have h := measure_lt_top (μBox3 L) Set.univ
          rw [Measure.restrict_apply_univ] at h
          exact h.ne)) hm hpt
    _ = (μBox3 L).real Set.univ * (M₀ ^ 2 + 3 * M₁ ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.real,
          Measure.restrict_apply_univ]

end Generic

end MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
