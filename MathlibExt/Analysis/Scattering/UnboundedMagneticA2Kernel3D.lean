/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D
public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D

/-!
# The Newton field `∇Φ` (A² representation, kill test K2)

`newtK z = z / (4π |z|³)` (`= ∇Φ`, `Φ = −1/(4π|z|)`).

* `lintegral_closedBall_rpow`, `lintegral_compl_closedBall_rpow`: `∫_{|z| ≤ R} |z|^{-b}` and
  `∫_{|z| > R} |z|^{-a}` in closed form (`b < 3 < a`);
* `norm_newtK_sub_le`: `|K(z+h) − K(z)| ≤ 6|h| / (4π|z|³)` when `2|h| ≤ |z|`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D

open MeasureTheory Real Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `∫⁻_{S²} c = 4π c`. -/
theorem lintegral_sph_const (c : ℝ≥0∞) : ∫⁻ _ω, c ∂sph = ENNReal.ofReal (4 * π) * c := by
  rw [lintegral_const, sph_univ, mul_comm]

theorem norm_smul_sphere {t : ℝ} (ht : 0 < t) (ω : sphere (0 : R3) 1) : ‖t • (ω : R3)‖ = t := by
  rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos ht]

/-- `∫_{|z| ≤ R} |z|^{-b} = 4π R^{3−b} / (3 − b)`. -/
theorem lintegral_closedBall_rpow {b R : ℝ} (hb : b < 3) (hR : 0 < R) :
    ∫⁻ z, (closedBall (0 : R3) R).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-b))) z =
      ENNReal.ofReal (4 * π) * ENNReal.ofReal (R ^ (3 - b) / (3 - b)) := by
  rw [lintegral_eq_sphere_radial _ ((by fun_prop : Measurable fun z : R3 =>
    ENNReal.ofReal (‖z‖ ^ (-b))).indicator measurableSet_closedBall)]
  have hin : ∀ ω : sphere (0 : R3) 1, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
      (closedBall (0 : R3) R).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-b))) (t • (ω : R3)) =
      ENNReal.ofReal (R ^ (3 - b) / (3 - b)) := by
    intro ω
    have e : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
        (closedBall (0 : R3) R).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-b))) (t • (ω : R3)) =
        (Iic R).indicator (fun t => ENNReal.ofReal (t ^ (2 - b))) t := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      by_cases htR : t ≤ R
      · rw [indicator_of_mem (by
            rw [mem_closedBall, dist_zero_right, norm_smul_sphere ht0]; exact htR),
          indicator_of_mem (show t ∈ Iic R from htR), norm_smul_sphere ht0,
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_add ht0]
        norm_num; ring_nf
      · rw [indicator_of_notMem (by
            rw [mem_closedBall, dist_zero_right, norm_smul_sphere ht0]; exact htR),
          indicator_of_notMem (show t ∉ Iic R from htR), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith))]
      congr 1
      rw [Real.zero_rpow (by linarith), sub_zero, show 2 - b + 1 = 3 - b by ring]
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg ht.1.le _
  simp_rw [hin]
  exact lintegral_sph_const _

/-- `∫_{|z| > R} |z|^{-a} = 4π R^{3−a} / (a − 3)`. -/
theorem lintegral_compl_closedBall_rpow {a R : ℝ} (ha : 3 < a) (hR : 0 < R) :
    ∫⁻ z, (closedBall (0 : R3) R)ᶜ.indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-a))) z =
      ENNReal.ofReal (4 * π) * ENNReal.ofReal (R ^ (3 - a) / (a - 3)) := by
  rw [lintegral_eq_sphere_radial _ ((by fun_prop : Measurable fun z : R3 =>
    ENNReal.ofReal (‖z‖ ^ (-a))).indicator measurableSet_closedBall.compl)]
  have hin : ∀ ω : sphere (0 : R3) 1, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
      (closedBall (0 : R3) R)ᶜ.indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-a))) (t • (ω : R3)) =
      ENNReal.ofReal (R ^ (3 - a) / (a - 3)) := by
    intro ω
    have e : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
        (closedBall (0 : R3) R)ᶜ.indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-a))) (t • (ω : R3)) =
        (Ioi R).indicator (fun t => ENNReal.ofReal (t ^ (2 - a))) t := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      by_cases htR : R < t
      · rw [indicator_of_mem (by
            rw [mem_compl_iff, mem_closedBall, dist_zero_right, norm_smul_sphere ht0, not_le]
            exact htR),
          indicator_of_mem (show t ∈ Ioi R from htR), norm_smul_sphere ht0,
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_add ht0]
        norm_num; ring_nf
      · rw [indicator_of_notMem (by
            rw [mem_compl_iff, mem_closedBall, dist_zero_right, norm_smul_sphere ht0, not_not]
            exact not_lt.1 htR),
          indicator_of_notMem (show t ∉ Ioi R from htR), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hR.le]
    have hi : IntegrableOn (fun t : ℝ => t ^ (2 - a)) (Ioi R) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hR
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hR.trans ht).le _),
      integral_Ioi_rpow_of_lt (by linarith) hR]
    congr 1
    rw [show 2 - a + 1 = 3 - a by ring, neg_div, ← div_neg, neg_sub]
  simp_rw [hin]
  exact lintegral_sph_const _

/-- The Newton field `∇Φ(z) = z / (4π|z|³)`. -/
def newtK (z : R3) : R3 := ((4 * π)⁻¹ * (‖z‖ ^ 3)⁻¹) • z

theorem norm_newtK (z : R3) : ‖newtK z‖ = (4 * π)⁻¹ * (‖z‖ ^ 2)⁻¹ := by
  rw [newtK, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have : 0 < ‖z‖ := norm_pos_iff.2 hz
    field_simp

theorem continuousOn_newtK : ContinuousOn newtK {0}ᶜ := by
  intro z hz
  have hz : z ≠ 0 := hz
  have : ‖z‖ ^ 3 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz)
  unfold newtK
  exact ((continuousAt_const.mul ((continuous_norm.pow 3).continuousAt.inv₀ this)).smul
    continuousAt_id).continuousWithinAt

theorem measurable_newtK : Measurable newtK := by
  unfold newtK; fun_prop

/-- `|K(z+h) − K(z)| ≤ 6|h|/(4π|z|³)` when `2|h| ≤ |z|`. -/
theorem norm_newtK_sub_le {z h : R3} (hzh : 2 * ‖h‖ ≤ ‖z‖) :
    ‖newtK (z + h) - newtK z‖ ≤ (4 * π)⁻¹ * (6 * ‖h‖ * (‖z‖ ^ 3)⁻¹) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have : h = 0 := norm_eq_zero.1 (by simp at hzh; linarith [norm_nonneg h])
    simp [this]
  set a := z + h
  have hb : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hab : ‖z‖ / 2 ≤ ‖a‖ := by
    have := norm_sub_le (z + h) h
    rw [add_sub_cancel_right] at this
    linarith
  have ha : 0 < ‖a‖ := by linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 ha
  have hdist : dist a z = ‖h‖ := by rw [dist_eq_norm]; simp [a]
  have hinv := dist_div_norm_sq_smul ha0 hz 1
  rw [hdist] at hinv
  set u : R3 := (1 / ‖a‖) ^ 2 • a
  set v : R3 := (1 / ‖z‖) ^ 2 • z
  have key : newtK a - newtK z = (4 * π)⁻¹ • (‖a‖⁻¹ • (u - v) + (‖a‖⁻¹ - ‖z‖⁻¹) • v) := by
    have e : ‖a‖⁻¹ • (u - v) + (‖a‖⁻¹ - ‖z‖⁻¹) • v = ‖a‖⁻¹ • u - ‖z‖⁻¹ • v := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    simp only [newtK, u, v, smul_sub, smul_smul]
    congr 2
    · field_simp
    · field_simp
  rw [key, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_add_le _ _).trans ?_
  have hu : ‖‖a‖⁻¹ • (u - v)‖ = ‖a‖⁻¹ * (1 ^ 2 / (‖a‖ * ‖z‖) * ‖h‖) := by
    rw [norm_smul, ← dist_eq_norm, hinv, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
  have hv : ‖(‖a‖⁻¹ - ‖z‖⁻¹) • v‖ = |‖a‖⁻¹ - ‖z‖⁻¹| * ((1 / ‖z‖) ^ 2 * ‖z‖) := by
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (1 / ‖z‖))]
  rw [hu, hv]
  have hdiff : |‖a‖⁻¹ - ‖z‖⁻¹| ≤ ‖h‖ / (‖a‖ * ‖z‖) := by
    rw [inv_sub_inv ha.ne' hb.ne', abs_div, abs_of_pos (mul_pos ha hb)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos ha hb).le
    rw [abs_sub_comm]
    have := abs_norm_sub_norm_le a z
    simpa [a] using this
  have hia : ‖a‖⁻¹ ≤ 2 * ‖z‖⁻¹ := by
    rw [inv_le_comm₀ ha (by positivity)]; rw [mul_inv, inv_inv]; linarith
  calc ‖a‖⁻¹ * (1 ^ 2 / (‖a‖ * ‖z‖) * ‖h‖) + |‖a‖⁻¹ - ‖z‖⁻¹| * ((1 / ‖z‖) ^ 2 * ‖z‖)
      ≤ ‖a‖⁻¹ * (1 ^ 2 / (‖a‖ * ‖z‖) * ‖h‖) + ‖h‖ / (‖a‖ * ‖z‖) * ((1 / ‖z‖) ^ 2 * ‖z‖) := by
        gcongr
    _ = ‖h‖ * (‖a‖⁻¹ ^ 2 * ‖z‖⁻¹ + ‖a‖⁻¹ * ‖z‖⁻¹ ^ 2) := by field_simp
    _ ≤ ‖h‖ * ((2 * ‖z‖⁻¹) ^ 2 * ‖z‖⁻¹ + (2 * ‖z‖⁻¹) * ‖z‖⁻¹ ^ 2) := by
        gcongr
    _ = 6 * ‖h‖ * (‖z‖ ^ 3)⁻¹ := by field_simp; ring

/-! ## The dominating function of `K(· + h) − K` -/

theorem indicator_rpow {S : Set R3} {F : R3 → ℝ≥0∞} {q : ℝ} (hq : 0 < q) (z : R3) :
    S.indicator F z ^ q = S.indicator (fun w => F w ^ q) z := by
  by_cases hz : z ∈ S
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hq]

theorem ofReal_mul_rpow_norm {κ x b q : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hq : 0 < q) :
    (ENNReal.ofReal κ * ENNReal.ofReal (x ^ (-b))) ^ q =
      ENNReal.ofReal (κ ^ q) * ENNReal.ofReal (x ^ (-(b * q))) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg hκ hq.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) hq.le, ← Real.rpow_mul hx]
  congr 3; ring

/-- `∫ (κ 1_{|z| ≤ R} |z|^{-b})^q = κ^q · 4π R^{3−bq}/(3−bq)`. -/
theorem lintegral_ball_pow {κ b q R : ℝ} (hκ : 0 ≤ κ) (hq : 0 < q) (hbq : b * q < 3)
    (hR : 0 < R) :
    ∫⁻ z, (ENNReal.ofReal κ *
        (closedBall (0 : R3) R).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-b))) z) ^ q =
      ENNReal.ofReal (κ ^ q * (4 * π * (R ^ (3 - b * q) / (3 - b * q)))) := by
  have e : ∀ z : R3, (ENNReal.ofReal κ *
      (closedBall (0 : R3) R).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-b))) z) ^ q =
      ENNReal.ofReal (κ ^ q) *
        (closedBall (0 : R3) R).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(b * q)))) z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hz, indicator_of_mem hz, ofReal_mul_rpow_norm hκ (norm_nonneg _) hq]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero,
        ENNReal.zero_rpow_of_pos hq]
  simp_rw [e]
  rw [lintegral_const_mul _ ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(b * q)))).indicator measurableSet_closedBall),
    lintegral_closedBall_rpow hbq hR, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hκ _)]

/-- `∫ (κ 1_{|z| > R} |z|^{-a})^q = κ^q · 4π R^{3−aq}/(aq−3)`. -/
theorem lintegral_compl_ball_pow {κ a q R : ℝ} (hκ : 0 ≤ κ) (hq : 0 < q) (haq : 3 < a * q)
    (hR : 0 < R) :
    ∫⁻ z, (ENNReal.ofReal κ *
        (closedBall (0 : R3) R)ᶜ.indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-a))) z) ^ q =
      ENNReal.ofReal (κ ^ q * (4 * π * (R ^ (3 - a * q) / (a * q - 3)))) := by
  have e : ∀ z : R3, (ENNReal.ofReal κ *
      (closedBall (0 : R3) R)ᶜ.indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-a))) z) ^ q =
      ENNReal.ofReal (κ ^ q) *
        (closedBall (0 : R3) R)ᶜ.indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(a * q)))) z := by
    intro z
    by_cases hz : z ∈ (closedBall (0 : R3) R)ᶜ
    · rw [indicator_of_mem hz, indicator_of_mem hz, ofReal_mul_rpow_norm hκ (norm_nonneg _) hq]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero,
        ENNReal.zero_rpow_of_pos hq]
  simp_rw [e]
  have hpos : 0 ≤ R ^ (3 - a * q) / (a * q - 3) :=
    div_nonneg (Real.rpow_nonneg hR.le _) (by linarith)
  rw [lintegral_const_mul _ ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(a * q)))).indicator measurableSet_closedBall.compl),
    lintegral_compl_closedBall_rpow haq hR, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hκ _)]

/-- The three pieces dominating `|K(z+h) − K(z)|`. -/
def domK (h z : R3) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * π)⁻¹ * (6 * ‖h‖)) *
      (closedBall (0 : R3) (2 * ‖h‖))ᶜ.indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(3 : ℝ)))) z +
    (ENNReal.ofReal (4 * π)⁻¹ *
      (closedBall (0 : R3) (3 * ‖h‖)).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))))
        (z + h) +
    ENNReal.ofReal (4 * π)⁻¹ *
      (closedBall (0 : R3) (2 * ‖h‖)).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))) z)

theorem measurable_domK (h : R3) : Measurable (domK h) := by
  unfold domK
  refine Measurable.add (measurable_const.mul ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(3 : ℝ)))).indicator measurableSet_closedBall.compl))
    (Measurable.add (measurable_const.mul (((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))).indicator measurableSet_closedBall).comp
      (measurable_id.add_const h))) (measurable_const.mul ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))).indicator measurableSet_closedBall)))

theorem rpow_neg_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

theorem enorm_newtK_le (z : R3) :
    ‖newtK z‖ₑ ≤ ENNReal.ofReal (4 * π)⁻¹ * ENNReal.ofReal (‖z‖ ^ (-(2 : ℝ))) := by
  rw [← ofReal_norm, norm_newtK, ← ENNReal.ofReal_mul (by positivity)]
  rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg_nat (norm_nonneg _)]

/-- `|K(z+h) − K(z)| ≤ domK h z` for every `z`. -/
theorem enorm_newtK_sub_le_domK (h z : R3) :
    ‖newtK (z + h) - newtK z‖ₑ ≤ domK h z := by
  unfold domK
  by_cases hz : 2 * ‖h‖ < ‖z‖
  · refine le_trans ?_ le_self_add
    have hm : z ∈ (closedBall (0 : R3) (2 * ‖h‖))ᶜ := by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hz
    rw [indicator_of_mem hm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((norm_newtK_sub_le hz.le).trans (le_of_eq ?_))
    rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg_nat (norm_nonneg _)]
    ring
  · push Not at hz
    refine le_trans ?_ le_add_self
    have hm : z ∈ closedBall (0 : R3) (2 * ‖h‖) := by
      rw [mem_closedBall, dist_zero_right]; exact hz
    have hm' : z + h ∈ closedBall (0 : R3) (3 * ‖h‖) := by
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_add_le z h]
    rw [indicator_of_mem hm, indicator_of_mem hm']
    exact (eNorm_sub_le).trans (add_le_add (enorm_newtK_le _) (enorm_newtK_le _))

theorem rpow_scale {κ c ρ q e : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ) :
    (κ * ρ) ^ q * (c * ρ) ^ e = κ ^ q * c ^ e * ρ ^ (q + e) := by
  rw [Real.mul_rpow hκ hρ.le, Real.mul_rpow hc hρ.le, Real.rpow_add hρ]; ring

/-- `∫ (domK h)^q ≤ C |h|^{3−2q}` for `1 < q < 3/2`. -/
theorem lintegral_domK_rpow_le {q : ℝ} (hq1 : 1 < q) (hq : q < 3 / 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : R3, h ≠ 0 →
      ∫⁻ z, domK h z ^ q ≤ C * ENNReal.ofReal (‖h‖ ^ (3 - 2 * q)) := by
  set c : ℝ := (4 * π)⁻¹
  have hc : 0 ≤ c := by positivity
  set A1 : ℝ := (c * 6) ^ q * 2 ^ (3 - 3 * q) * (4 * π / (3 * q - 3))
  set A2 : ℝ := c ^ q * 3 ^ (3 - 2 * q) * (4 * π / (3 - 2 * q))
  set A3 : ℝ := c ^ q * 2 ^ (3 - 2 * q) * (4 * π / (3 - 2 * q))
  refine ⟨2 ^ (q - 1) * (ENNReal.ofReal A1 + 2 ^ (q - 1) * (ENNReal.ofReal A2 +
    ENNReal.ofReal A3)), by
      refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
        (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
          (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)⟩), ?_⟩
  intro h hh
  have hρ : 0 < ‖h‖ := norm_pos_iff.2 hh
  set ρ := ‖h‖
  set fa : R3 → ℝ≥0∞ := fun z => ENNReal.ofReal (c * (6 * ρ)) *
      (closedBall (0 : R3) (2 * ρ))ᶜ.indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(3 : ℝ)))) z
  set fb : R3 → ℝ≥0∞ := fun w => ENNReal.ofReal c *
      (closedBall (0 : R3) (3 * ρ)).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))) w
  set fc : R3 → ℝ≥0∞ := fun z => ENNReal.ofReal c *
      (closedBall (0 : R3) (2 * ρ)).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))) z
  have hfa : Measurable fa := measurable_const.mul ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(3 : ℝ)))).indicator measurableSet_closedBall.compl)
  have hfb : Measurable fb := measurable_const.mul ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))).indicator measurableSet_closedBall)
  have hfc : Measurable fc := measurable_const.mul ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))).indicator measurableSet_closedBall)
  have hpt : ∀ z, domK h z ^ q ≤ 2 ^ (q - 1) * (fa z ^ q + 2 ^ (q - 1) *
      (fb (z + h) ^ q + fc z ^ q)) := by
    intro z
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq1.le).trans ?_
    gcongr
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq1.le
  have Ia : ∫⁻ z, fa z ^ q = ENNReal.ofReal (A1 * ρ ^ (3 - 2 * q)) := by
    rw [lintegral_compl_ball_pow (by positivity) (by linarith) (by linarith) (by positivity)]
    congr 1
    have := rpow_scale (κ := c * 6) (c := 2) (q := q) (e := 3 - 3 * q) (by positivity)
      (by norm_num) hρ
    rw [show c * (6 * ρ) = c * 6 * ρ by ring, show (3 : ℝ) * q - 3 = 3 * q - 3 from rfl]
    rw [show (c * 6 * ρ) ^ q * (4 * π * ((2 * ρ) ^ (3 - 3 * q) / (3 * q - 3))) =
      ((c * 6 * ρ) ^ q * (2 * ρ) ^ (3 - 3 * q)) * (4 * π / (3 * q - 3)) by ring, this,
      show q + (3 - 3 * q) = 3 - 2 * q by ring]
    ring
  have Ib : ∫⁻ z, fb (z + h) ^ q = ENNReal.ofReal (A2 * ρ ^ (3 - 2 * q)) := by
    rw [lintegral_add_right_eq_self (fun w => fb w ^ q) h]
    rw [lintegral_ball_pow hc (by linarith) (by linarith) (by positivity)]
    congr 1
    have : (3 * ρ) ^ (3 - 2 * q) = 3 ^ (3 - 2 * q) * ρ ^ (3 - 2 * q) :=
      Real.mul_rpow (by norm_num) hρ.le
    rw [this]; ring
  have Ic : ∫⁻ z, fc z ^ q = ENNReal.ofReal (A3 * ρ ^ (3 - 2 * q)) := by
    rw [lintegral_ball_pow hc (by linarith) (by linarith) (by positivity)]
    congr 1
    have : (2 * ρ) ^ (3 - 2 * q) = 2 ^ (3 - 2 * q) * ρ ^ (3 - 2 * q) :=
      Real.mul_rpow (by norm_num) hρ.le
    rw [this]; ring
  have hA1 : 0 ≤ A1 := by
    have : 0 < 3 * q - 3 := by linarith
    positivity
  have hA2 : 0 ≤ A2 := by
    have : 0 < 3 - 2 * q := by linarith
    positivity
  have hA3 : 0 ≤ A3 := by
    have : 0 < 3 - 2 * q := by linarith
    positivity
  calc ∫⁻ z, domK h z ^ q
      ≤ ∫⁻ z, 2 ^ (q - 1) * (fa z ^ q + 2 ^ (q - 1) * (fb (z + h) ^ q + fc z ^ q)) :=
        lintegral_mono hpt
    _ = 2 ^ (q - 1) * ((∫⁻ z, fa z ^ q) + 2 ^ (q - 1) * ((∫⁻ z, fb (z + h) ^ q) +
          ∫⁻ z, fc z ^ q)) := by
        have Mb : Measurable fun z => fb (z + h) ^ q :=
          (hfb.comp (measurable_id.add_const h)).pow_const q
        have M1 : Measurable fun z => fa z ^ q + 2 ^ (q - 1) * (fb (z + h) ^ q + fc z ^ q) :=
          (hfa.pow_const q).add (measurable_const.mul (Mb.add (hfc.pow_const q)))
        have M2 : Measurable fun z => fb (z + h) ^ q + fc z ^ q := Mb.add (hfc.pow_const q)
        rw [lintegral_const_mul (2 ^ (q - 1)) M1, lintegral_add_left (hfa.pow_const q),
          lintegral_const_mul (2 ^ (q - 1)) M2, lintegral_add_left Mb]
    _ = _ := by
        rw [Ia, Ib, Ic, ENNReal.ofReal_mul hA1, ENNReal.ofReal_mul hA2, ENNReal.ofReal_mul hA3]
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
