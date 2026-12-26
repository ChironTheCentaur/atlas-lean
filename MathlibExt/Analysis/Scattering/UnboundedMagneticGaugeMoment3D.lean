/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticRieszSlob3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobLink3D
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# `L²` translation differences from `W^{s,3}` with bounded support (MS8 rung G5a)

Rung G5a of MS8 (`haberman-mag-stab-3d/ms8/HANDOFF_MS8.md`, the moment bound MS7 needs). Wording:
Theorem A is **possibly new**; this file proves a standard embedding step, not the theorem.

`exists_lintegral_trD2_le`: for `0 < s' < s` and `R`, one `C < ∞` such that every measurable `f`
vanishing off `closedBall 0 R` has
`∫ |z|^{-(3+2s')} ∫ |f(a − z) − f(a)|² da dz ≤ C ‖f‖²_{W^{s,3}}` (`slobNorm s f ^ 2`).
Proof: near `z = 0` Hölder in `a` on `B_{R+1}` (`trD2_le_near`) and then Hölder in `z` with
exponents `3/2, 3` against the `W^{s,3}` seminorm (`lintegral_ball_trD_le`, which needs `s' < s` for
`|z|^{6s−6s'−3}` to be integrable on the unit ball); far from `0`, `trD2 ≤ 4 ‖f‖₂²` and
`‖f‖₂² ≤ |B_R|^{1/3} ‖f‖₃²`. Rung G5b turns the left side into `∫ |k|^{2s'} |f̂(k)|²` (Plancherel).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-- Hölder on a set: `∫ g² ≤ |S|^{1/3} (∫ g³)^{2/3}` for `g` vanishing off `S`. -/
theorem lintegral_rpow_two_le {S : Set R3} (hS : MeasurableSet S) {g : R3 → ℝ≥0∞}
    (hg : AEMeasurable g volume) (h0 : ∀ x, x ∉ S → g x = 0) :
    ∫⁻ x, g x ^ (2 : ℝ) ≤ volume S ^ (1 / 3 : ℝ) * (∫⁻ x, g x ^ (3 : ℝ)) ^ (2 / 3 : ℝ) := by
  have e : ∀ x, g x ^ (2 : ℝ) = (S.indicator (1 : R3 → ℝ≥0∞) * fun y => g y ^ (2 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, h0 x hx]
  rw [lintegral_congr e]
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    ((aemeasurable_one.indicator hS)) (hg.pow_const _)).trans (le_of_eq ?_)
  have e1 : ∀ x, (S.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (3 : ℝ) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; simp
    · rw [indicator_of_notMem hx]; exact ENNReal.zero_rpow_of_pos (by norm_num)
  have e2 : ∀ x, (g x ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = g x ^ (3 : ℝ) := by
    intro x; rw [← ENNReal.rpow_mul]; norm_num
  have i1 : ∫⁻ a, S.indicator (fun _ => (1 : ℝ≥0∞)) a ^ (3 : ℝ) = volume S := by
    rw [lintegral_congr e1]; exact lintegral_indicator_one hS
  rw [i1, lintegral_congr e2]
  norm_num

/-- The `L²` translation difference `∫ |f(a − z) − f(a)|² da`. -/
def trD2 (f : R3 → ℂ) (z : R3) : ℝ≥0∞ := ∫⁻ a, ‖f (a - z) - f a‖ₑ ^ (2 : ℝ)

theorem measurable_trD2 {f : R3 → ℂ} (hf : Measurable f) : Measurable (trD2 f) := by
  have hm : Measurable fun q : R3 × R3 => ‖f (q.2 - q.1) - f q.2‖ₑ ^ (2 : ℝ) :=
    ((hf.comp (measurable_snd.sub measurable_fst)).sub (hf.comp measurable_snd)).eNorm.pow_const _
  exact hm.lintegral_prod_right'

/-- Near: `trD2 f z ≤ |B_{R+1}|^{1/3} trD f z^{2/3}` for `|z| ≤ 1`, `f = 0` off `B̄_R`. -/
theorem trD2_le_near {f : R3 → ℂ} (hf : Measurable f) {R : ℝ}
    (hs : ∀ x, R < ‖x‖ → f x = 0) {z : R3} (hz : ‖z‖ ≤ 1) :
    trD2 f z ≤ volume (closedBall (0 : R3) (R + 1)) ^ (1 / 3 : ℝ) * trD f z ^ (2 / 3 : ℝ) := by
  refine lintegral_rpow_two_le measurableSet_closedBall
    ((hf.comp (measurable_id.sub_const z)).sub hf).eNorm.aemeasurable fun a ha => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at ha
  have h1 : R < ‖a - z‖ := by
    have := norm_sub_norm_le a z; linarith
  rw [hs _ h1, hs a (by linarith), sub_zero, eNorm_zero]

/-- Far: `trD2 f z ≤ 4 ∫ |f|²`. -/
theorem trD2_le_far {f : R3 → ℂ} (hf : Measurable f) (z : R3) :
    trD2 f z ≤ 4 * ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) := by
  have hp : ∀ a, ‖f (a - z) - f a‖ₑ ^ (2 : ℝ) ≤
      2 * (‖f (a - z)‖ₑ ^ (2 : ℝ) + ‖f a‖ₑ ^ (2 : ℝ)) := by
    intro a
    calc ‖f (a - z) - f a‖ₑ ^ (2 : ℝ) ≤ (‖f (a - z)‖ₑ + ‖f a‖ₑ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow eNorm_sub_le (by norm_num)
      _ ≤ 2 ^ ((2 : ℝ) - 1) * (‖f (a - z)‖ₑ ^ (2 : ℝ) + ‖f a‖ₑ ^ (2 : ℝ)) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
      _ = _ := by norm_num
  calc trD2 f z ≤ ∫⁻ a, 2 * (‖f (a - z)‖ₑ ^ (2 : ℝ) + ‖f a‖ₑ ^ (2 : ℝ)) := lintegral_mono hp
    _ = 2 * ((∫⁻ a, ‖f (a - z)‖ₑ ^ (2 : ℝ)) + ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left
          (f := fun a => ‖f (a - z)‖ₑ ^ (2 : ℝ))
          ((hf.comp (measurable_id.sub_const z)).eNorm.pow_const _)]
    _ = 4 * ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_sub_right_eq_self (fun a => ‖f a‖ₑ ^ (2 : ℝ)) z, ← two_mul, ← mul_assoc]
        norm_num

/-! ## Radial integrals -/

theorem lintegral_ball_rpow_lt_top {β : ℝ} (hβ : -3 < β) :
    ∫⁻ z in ball (0 : R3) 1, ENNReal.ofReal (‖z‖ ^ β) < ⊤ := by
  have h : IntegrableOn (fun z : R3 => ‖z‖ ^ β) (ball 0 1) volume :=
    integrableOn_ball_of_norm_le_rpow (by simp) (α := -β) (C := 1) (by simp; linarith)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), neg_neg,
          one_mul])
      (measurable_norm.pow_const β).aestronglyMeasurable
  exact h.lintegral_lt_top

theorem lintegral_compl_ball_rpow_lt_top {a : ℝ} (ha : 3 < a) :
    ∫⁻ z in (ball (0 : R3) 1)ᶜ, ENNReal.ofReal (‖z‖ ^ (-a)) < ⊤ := by
  have hi : Integrable (fun z : R3 => (2 : ℝ) ^ a * (1 + ‖z‖) ^ (-a)) volume :=
    (integrable_one_add_norm (by simp; linarith)).const_mul _
  refine lt_of_le_of_lt ?_ hi.lintegral_lt_top
  refine (setLIntegral_le_lintegral _ _).trans' (setLIntegral_mono' measurableSet_ball.compl
    fun z hz => ENNReal.ofReal_le_ofReal ?_)
  rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hz
  have ha0 : -a ≤ 0 := by linarith
  have h1 : 0 < 1 + ‖z‖ := by positivity
  calc ‖z‖ ^ (-a) = (2 : ℝ) ^ a * (2 * ‖z‖) ^ (-a) := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _), ← mul_assoc, ← Real.rpow_add
          (by norm_num)]; simp
    _ ≤ (2 : ℝ) ^ a * (1 + ‖z‖) ^ (-a) := by
        gcongr (2 : ℝ) ^ a * ?_
        exact Real.rpow_le_rpow_of_nonpos h1 (by linarith) ha0

/-! ## The weighted `L²` translation-difference integral -/

theorem ofReal_rpow_neg_le_inv (z : R3) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (‖z‖ ^ (-a)) ≤ (‖z‖ₑ ^ a)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]; exact bot_le
  · have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [Real.rpow_neg (norm_nonneg _), ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos h0 _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le, ofReal_norm]

/-- Hölder in `z` over the unit ball: the near part of the weighted `L²` integral. -/
theorem lintegral_ball_trD_le {f : R3 → ℂ} (hf : Measurable f) {s s' : ℝ} (hs' : 0 < s')
    (hss : s' < s) :
    ∫⁻ z in ball (0 : R3) 1, trD f z ^ (2 / 3 : ℝ) * ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * s'))) ≤
      slobNorm s f ^ (2 : ℝ) *
        (∫⁻ z in ball (0 : R3) 1, ENNReal.ofReal (‖z‖ ^ (6 * s - 6 * s' - 3))) ^ (1 / 3 : ℝ) := by
  set F : R3 → ℝ≥0∞ := fun z => trD f z ^ (2 / 3 : ℝ) * ENNReal.ofReal (‖z‖ ^ (-(2 + 2 * s)))
  set G : R3 → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ (2 * s - 2 * s' - 1))
  have hpt : ∀ z, trD f z ^ (2 / 3 : ℝ) * ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * s'))) ≤ (F * G) z := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [norm_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
      refine le_of_eq ?_
      simp only [F, G, Pi.mul_apply]
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_add h0]
      ring_nf
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hF : AEMeasurable F (volume.restrict (ball (0 : R3) 1)) :=
    (((measurable_trD hf).pow_const _).mul
      ((measurable_norm.pow_const _).ennreal_ofReal)).aemeasurable
  have hG : AEMeasurable G (volume.restrict (ball (0 : R3) 1)) :=
    ((measurable_norm.pow_const _).ennreal_ofReal).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0 : R3) 1)) hpq hF hG
  have hF3 : ∀ z, F z ^ (3 / 2 : ℝ) = trD f z * ENNReal.ofReal (‖z‖ ^ (-(3 + 3 * s))) := by
    intro z
    simp only [F]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
    ring_nf
  have hG3 : ∀ z, G z ^ (3 : ℝ) = ENNReal.ofReal (‖z‖ ^ (6 * s - 6 * s' - 3)) := by
    intro z
    simp only [G]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
      ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  have hslob : ∫⁻ z in ball (0 : R3) 1, F z ^ (3 / 2 : ℝ) ≤ slobNorm s f ^ (3 : ℝ) := by
    calc ∫⁻ z in ball (0 : R3) 1, F z ^ (3 / 2 : ℝ)
        ≤ ∫⁻ z, trD f z * ENNReal.ofReal (‖z‖ ^ (-(3 + 3 * s))) := by
          simp_rw [hF3]; exact setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ z, trD f z / ‖z‖ₑ ^ (3 + 3 * s) := by
          refine lintegral_mono fun z => ?_
          rw [div_eq_mul_inv]
          gcongr
          exact ofReal_rpow_neg_le_inv z (by linarith)
      _ = slobD s f := (slobD_eq_lintegral_trD hf s).symm
      _ ≤ _ := slobD_le_slobNorm s f
  calc ∫⁻ z in ball (0 : R3) 1, trD f z ^ (2 / 3 : ℝ) * ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * s')))
      ≤ ∫⁻ z in ball (0 : R3) 1, (F * G) z := lintegral_mono hpt
    _ ≤ _ := hH
    _ ≤ (slobNorm s f ^ (3 : ℝ)) ^ (1 / (3 / 2) : ℝ) *
        (∫⁻ z in ball (0 : R3) 1, ENNReal.ofReal (‖z‖ ^ (6 * s - 6 * s' - 3))) ^ (1 / 3 : ℝ) := by
          simp_rw [hG3]
          gcongr
    _ = _ := by rw [← ENNReal.rpow_mul]; norm_num

/-- **G5a.** For `0 < s' < s` and `f` vanishing off `closedBall 0 R`:
`∫ |z|^{-(3+2s')} ∫ |f(a − z) − f(a)|² da dz ≤ C ‖f‖²_{W^{s,3}}`, one `C < ∞` for all `f`. -/
theorem exists_lintegral_trD2_le {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f → (∀ x, R < ‖x‖ → f x = 0) →
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * s'))) * trD2 f z ≤ C * slobNorm s f ^ (2 : ℝ) := by
  set V := volume (closedBall (0 : R3) (R + 1))
  set VR := volume (closedBall (0 : R3) R)
  set Kn := ∫⁻ z in ball (0 : R3) 1, ENNReal.ofReal (‖z‖ ^ (6 * s - 6 * s' - 3))
  set Kf := ∫⁻ z in (ball (0 : R3) 1)ᶜ, ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * s')))
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have hVR : VR ≠ ⊤ := measure_closedBall_lt_top.ne
  have hKn : Kn ≠ ⊤ := (lintegral_ball_rpow_lt_top (by linarith)).ne
  have hKf : Kf ≠ ⊤ := (lintegral_compl_ball_rpow_lt_top (by linarith)).ne
  refine ⟨V ^ (1 / 3 : ℝ) * Kn ^ (1 / 3 : ℝ) + 4 * VR ^ (1 / 3 : ℝ) * Kf, ?_, fun f hf hs => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKn), ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVR)) hKf⟩
  set w : R3 → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * s')))
  set N := slobNorm s f ^ (2 : ℝ)
  have hnear : ∫⁻ z in ball (0 : R3) 1, w z * trD2 f z ≤ V ^ (1 / 3 : ℝ) * (N * Kn ^ (1 / 3 : ℝ)) := by
    calc ∫⁻ z in ball (0 : R3) 1, w z * trD2 f z
        ≤ ∫⁻ z in ball (0 : R3) 1, V ^ (1 / 3 : ℝ) * (trD f z ^ (2 / 3 : ℝ) * w z) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          have h := trD2_le_near hf hs (z := z) (le_of_lt (mem_ball_zero_iff.1 hz))
          calc w z * trD2 f z ≤ w z * (V ^ (1 / 3 : ℝ) * trD f z ^ (2 / 3 : ℝ)) := by
                gcongr
            _ = _ := by ring
      _ = V ^ (1 / 3 : ℝ) * ∫⁻ z in ball (0 : R3) 1, trD f z ^ (2 / 3 : ℝ) * w z :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV)
      _ ≤ _ := by gcongr; exact lintegral_ball_trD_le hf hs' hss
  have hN2 : ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ≤ VR ^ (1 / 3 : ℝ) * N := by
    calc ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ)
        ≤ VR ^ (1 / 3 : ℝ) * (∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) ^ (2 / 3 : ℝ) :=
          lintegral_rpow_two_le measurableSet_closedBall hf.eNorm.aemeasurable fun x hx => by
            rw [mem_closedBall, dist_zero_right, not_le] at hx
            rw [hs x hx, eNorm_zero]
      _ ≤ VR ^ (1 / 3 : ℝ) * (slobNorm s f ^ (3 : ℝ)) ^ (2 / 3 : ℝ) := by
          gcongr; exact lintegral_rpow_le_slobNorm s hf.aestronglyMeasurable
      _ = VR ^ (1 / 3 : ℝ) * N := by simp only [N]; rw [← ENNReal.rpow_mul]; norm_num
  have hfar : ∫⁻ z in (ball (0 : R3) 1)ᶜ, w z * trD2 f z ≤ 4 * (VR ^ (1 / 3 : ℝ) * N) * Kf := by
    calc ∫⁻ z in (ball (0 : R3) 1)ᶜ, w z * trD2 f z
        ≤ ∫⁻ z in (ball (0 : R3) 1)ᶜ, w z * (4 * (VR ^ (1 / 3 : ℝ) * N)) :=
          lintegral_mono fun z => by gcongr; exact (trD2_le_far hf z).trans (by gcongr)
      _ = _ := by
          rw [lintegral_mul_const _ (measurable_norm.pow_const _).ennreal_ofReal]; ring
  rw [← lintegral_add_compl _ measurableSet_ball]
  calc _ ≤ V ^ (1 / 3 : ℝ) * (N * Kn ^ (1 / 3 : ℝ)) + 4 * (VR ^ (1 / 3 : ℝ) * N) * Kf :=
        add_le_add hnear hfar
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
