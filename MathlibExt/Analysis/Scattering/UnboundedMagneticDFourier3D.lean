/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D

/-!
# Piece (d4): the uniform Fourier bound on the frame-free pieces of the phase datum

`gsOne ψ N U P = Σⱼ zⱼ(U) · nsH ψ N P j` (`gsOne_eq_sum`). For `0 < r < s < 1` and `P` in the class,
`∫ (|ξ|^{2r} + 1) |𝓕 (nsH ψ N P j)|² ≤ C`, uniformly in `N ≥ 1`, `j` and `P` (`nsH_fourier_le`).
This is the bound inside `habNs_avg_le_R`, exported on its own (it is also what piece (c) needs in
place of the `L²` route).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDFourier3D

open MeasureTheory Set Metric Real
open scoped ENNReal FourierTransform SchwartzMap ContDiff
open UnboundedMagneticLpchiaWeight3D
open UnboundedMagneticStability3D HabermanAveragedBourgain3D UnboundedMagneticA2AmpNorms3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `Aⱼ ∈ L³`, vanishing off `B_R`, is integrable (only these facts are used, no class). -/
theorem integrable_A_of_memLp {R : ℝ} {P : MagPot} (hL3 : ∀ j, MemLp (P.A j) 3 volume)
    (hv : ∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) (j : Fin 3) :
    Integrable (fun y => (P.A j y : ℂ)) := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : R3) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hi : IntegrableOn (P.A j) (closedBall (0 : R3) R) :=
    ((hL3 j).restrict _).integrable (by norm_num)
  have he : P.A j = (closedBall (0 : R3) R).indicator (P.A j) := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hv j x hx]
  have : Integrable (P.A j) := by rw [he]; exact hi.integrable_indicator measurableSet_closedBall
  exact this.ofReal

/-- **d4.** The uniform weighted Fourier bound on `nsH ψ N P j`. -/
theorem nsH_fourier_le (R ε₀ s : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {r : ℝ} (hr : 0 < r)
    (hrs : r < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ P : MagPot,
      (∀ j, MemLp (P.A j) 3 volume) →
      ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) ≤ ENNReal.ofReal ε₀ →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N → ∀ j,
        Continuous (nsH ψ N P j) ∧ HasCompactSupport (nsH ψ N P j) ∧
        (∀ z, 1 < ‖z‖ → nsH ψ N P j z = 0) ∧
        ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * r) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ (2 : ℝ) ≤ C := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (ψ : R3 → ℂ) := ψ.smooth ⊤
  have hψc : HasCompactSupport (ψ : R3 → ℂ) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 1) isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  have hψ0 : ∀ z : R3, 1 < ‖z‖ → (ψ : R3 → ℂ) z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hψs hm
      rw [mem_closedBall_zero_iff] at this
      linarith
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
  have hψL : ∀ a b, ‖(ψ : R3 → ℂ) a - ψ b‖ ≤ L * ‖a - b‖ := fun a b => by
    have := hL.dist_le_mul a b
    rwa [dist_eq_norm, dist_eq_norm] at this
  obtain ⟨W, hW, hw⟩ := lintegral_weight_le hr hrs
  set B : ℝ≥0∞ := cutC 1 L s * (ENNReal.ofReal (∫ z, ‖nsKer z‖) ^ (3 : ℝ) *
    (2 * ENNReal.ofReal ε₀ ^ (3 : ℝ)))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (cutC_ne_top hs hs1)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
  refine ⟨W * (1 + B), ENNReal.mul_ne_top hW (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hB⟩),
    fun P hL3 hsl hm hv N hN j => ?_⟩
  have hN0 : 0 < N := by linarith
  have hA := integrable_A_of_memLp hL3 hv
  have hHc : Continuous (nsH ψ N P j) := ψ.continuous.mul (continuous_convK_dil nsKer hN0 (hA j))
  have hHcs : HasCompactSupport (nsH ψ N P j) := hψc.mul_right
  have hH0 : ∀ z, 1 < ‖z‖ → nsH ψ N P j z = 0 := fun z hz => by simp [nsH, hψ0 z hz]
  have hQ : Qf s (nsH ψ N P j) ≤ B := by
    have h1 := Qf_term_le (χ := (ψ : R3 → ℂ)) ψ.continuous.measurable hs zero_le_one L.2 hψ1 hψL
      nsKer hN0 (hA j) (Complex.measurable_ofReal.comp (hm j))
    refine le_trans h1 (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    calc Qf s (fun y => (P.A j y : ℂ))
        ≤ 2 * slobNorm s (fun y => (P.A j y : ℂ)) ^ (3 : ℝ) :=
          add_le_two_slobNorm s (Complex.measurable_ofReal.comp (hm j)).aestronglyMeasurable
      _ ≤ 2 * ENNReal.ofReal ε₀ ^ (3 : ℝ) := by
          gcongr
          exact (Finset.single_le_sum (f := fun j => slobNorm s (fun y => (P.A j y : ℂ)))
            (fun _ _ => zero_le) (Finset.mem_univ j)).trans hsl
  exact ⟨hHc, hHcs, hH0, (hw _ hHc hHcs hH0).trans (by gcongr)⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticDFourier3D
