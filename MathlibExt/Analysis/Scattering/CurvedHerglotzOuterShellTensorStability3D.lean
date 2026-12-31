/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D

/-!
# Quantitative `2/3`-Hölder Outer-Shell 2-Tensor Stability & `10/9` Nonlinear Rigidity (`NC-3`)

This module establishes **explicit sharp `2/3`-Hölder quantitative stability** for the curved
Herglotz geodesic X-ray transform of symmetric 2-tensors on the outer shell
`outerShell3D r₀ R = {z ∈ ℝ³ | r₀ ≤ ‖z‖ ≤ R}` (with **zero assumptions on any trapping core
`‖z‖ < r₀`**), and fuses it with `NC-1` (`NonConformalMetricFlowShooting3D`) and `NC-2b`
(`OuterShellSemigeodesicGauge3D`) to discharge `NC-1`'s linear stability `hlin_stab_shell`
and prove **super-linear `10/9` nonlinear contraction rigidity** at fixed uniform `C³` norm.

## Main Results

1. **Exact Constant-Sign `4√(2Pδ)` Telescoping Abel Difference Kernel & Inhomogeneous Grönwall**
   (`abel_singular_weight_integral_Ioo`, `abel_telescoping_diff_bound`,
   `inhomogeneous_gronwall_Icc`, `holder_two_thirds_balance`).
2. **Sharp `2/3`-Hölder Stability for Curved Herglotz Volterra–Abel Modes**
   (`volterra_abel_cos_stability`):
   for every angular mode `k : ℕ`, positive `Lq`-Lipschitz `q` on `[ε, P]`, and `M_H'`-Lipschitz
   `H` bounded by `H_max`, data `|∫_p^P (cos(k Ψ(p, u)) / √(u² - p²)) H(u) du| ≤ B` forces
   `∀ s ∈ Icc ε P, |H s| ≤ C_k * (B ^ (2 / 3 : ℝ) * (H_max + M_H') ^ (1 / 3 : ℝ) + B)`.
3. **Curved Outer-Shell 2-Tensor X-Ray Stability**
   (`radial_gauge_sym2_opNorm_le_tan`, `outer_shell_sym2Tensor_mode_stability_3D`,
   `outer_shell_sym2Tensor_bandlimited_stability_3D`):
   sharp `2/3`-Hölder stability for every angular Fourier mode `(k, isSin)` on every equatorial
   plane and uniform `C⁰` sharp `2/3`-Hölder tensor stability
   `‖h z‖ ≤ C(n, r₀, R, K) * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B)` for
   radial-gauged symmetric 2-tensors on `outerShell3D r₀ R` of angular harmonic degree `≤ K`.
4. **Super-Linear `10/9` Nonlinear Contraction & Outer-Shell Non-Conformal Rigidity Fusion**
   (`holder_contraction_eq_zero_of_c3_interp`, `outer_shell_nonconformal_holder_contraction_3D`,
   `outer_shell_semigeodesic_holder_rigidity_3D`):
   combines `B ≤ C_Q (M_h + M_Dh)²` (`NC-1`), exact zero-residual radial gauge (`NC-2b`), sharp
   `2/3`-Hölder stability (`NC-3`), and `C³` Landau–Kolmogorov interpolation
   `M_Dh ≤ C_LK M_h^{2/3} M_3^{1/3}` to yield `M_h ≤ C M_h^{10/9} ⇒ M_h = 0` on `outerShell3D r₀ R`.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D

@[expose] public section

/-! ## Section 1: `4√(2Pδ)` Telescoping Singular Abel Kernel, Grönwall & `2/3`-Balancing -/

/-- Exact antiderivative and integrability of the singular Abel weight `2p / √(p² - c²)` on
`(a, b)` for all `0 < c ≤ a < b`, including the endpoint singularity `a = c`. -/
theorem abel_singular_weight_integral_Ioo {c a b : ℝ} (hc : 0 < c) (hca : c ≤ a) (hab : a < b) :
    IntegrableOn (fun p : ℝ => 2 * p / √(p ^ 2 - c ^ 2)) (Ioo a b) ∧
    ∫ p in Ioo a b, 2 * p / √(p ^ 2 - c ^ 2) = 2 * √(b ^ 2 - c ^ 2) - 2 * √(a ^ 2 - c ^ 2) := by
  let g : ℝ → ℝ := fun p => 2 * √(p ^ 2 - c ^ 2)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (continuous_const.mul ((continuous_id.pow 2).sub continuous_const).sqrt).continuousOn
  have hg_deriv : ∀ p ∈ Ioo a b, HasDerivAt g (2 * p / √(p ^ 2 - c ^ 2)) p := fun p hp => by
    have hpos : 0 < p ^ 2 - c ^ 2 := by nlinarith [hc, hca, hp.1]
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - c ^ 2) (2 * p) p := by
      have h := (hasDerivAt_pow 2 p).sub_const (c ^ 2)
      convert h using 1; ring
    have h2 := (h1.sqrt hpos.ne').const_mul 2
    convert h2 using 1
    field_simp [(sqrt_pos.2 hpos).ne']
  have hg'_nn : ∀ p ∈ Ioo a b, 0 ≤ 2 * p / √(p ^ 2 - c ^ 2) := fun p hp =>
    div_nonneg (by linarith [hc, hca, hp.1]) (sqrt_nonneg _)
  have hint_Ioc : IntegrableOn (fun p : ℝ => 2 * p / √(p ^ 2 - c ^ 2)) (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hg_cont hg_deriv hg'_nn
  have hint_Ioo : IntegrableOn (fun p : ℝ => 2 * p / √(p ^ 2 - c ^ 2)) (Ioo a b) :=
    hint_Ioc.mono_set Ioo_subset_Ioc_self
  have hival : IntervalIntegrable (fun p : ℝ => 2 * p / √(p ^ 2 - c ^ 2)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hint_Ioc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hg_cont hg_deriv hival
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hftc
  exact ⟨hint_Ioo, hftc⟩

/-- **Exact Constant-Sign `4√(2Pδ)` Telescoping Abel Difference Kernel Estimate:**
for `0 < s < s₂ ≤ P` and any bounded measurable data `|data p| ≤ B` on `(s, P)`, the difference
of Abel transforms satisfies
`|∫_{Ioo s P} (2p / √(p² - s²)) data(p) - ∫_{Ioo s₂ P} (2p / √(p² - s₂²)) data(p)| ≤`
`4 * B * √(2 * P * (s₂ - s))`. -/
theorem abel_telescoping_diff_bound {s s₂ P B : ℝ} {data : ℝ → ℝ}
    (hs : 0 < s) (hss₂ : s < s₂) (hs₂P : s₂ ≤ P) (hB : 0 ≤ B)
    (hdata_meas : AEStronglyMeasurable data (volume.restrict (Ioo s P)))
    (hdata_bd : ∀ p ∈ Ioo s P, |data p| ≤ B) :
    |(∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) * data p) -
      (∫ p in Ioo s₂ P, (2 * p / √(p ^ 2 - s₂ ^ 2)) * data p)| ≤
      4 * B * √(2 * P * (s₂ - s)) := by
  have hs₂_pos : 0 < s₂ := hs.trans hss₂
  have hP_pos : 0 < P := hs₂_pos.trans_le hs₂P
  have hrt_le : √(s₂ ^ 2 - s ^ 2) ≤ √(2 * P * (s₂ - s)) := sqrt_le_sqrt (by nlinarith)
  have hI1 := abel_singular_weight_integral_Ioo hs le_rfl hss₂
  have hI1_val : ∫ p in Ioo s s₂, 2 * p / √(p ^ 2 - s ^ 2) = 2 * √(s₂ ^ 2 - s ^ 2) := by
    rw [hI1.2, sub_self, sqrt_zero, mul_zero, sub_zero]
  have hf1_int : IntegrableOn (fun p : ℝ => (2 * p / √(p ^ 2 - s ^ 2)) * data p) (Ioo s s₂) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ => 2 * p / √(p ^ 2 - s ^ 2))
        (volume.restrict (Ioo s s₂)) := hI1.1.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable data (volume.restrict (Ioo s s₂)) :=
      hdata_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hs₂P) le_rfl)
    refine (hI1.1.mul_const B).mono' (hm1.mul hm2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (by linarith [hs, hp.1]) (sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hdata_bd p ⟨hp.1, hp.2.trans_le hs₂P⟩)
      (div_nonneg (by linarith [hs, hp.1]) (sqrt_nonneg _))
  have hpart1 : |∫ p in Ioo s s₂, (2 * p / √(p ^ 2 - s ^ 2)) * data p| ≤
      2 * B * √(s₂ ^ 2 - s ^ 2) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hmon := MeasureTheory.integral_mono_ae hf1_int.abs (hI1.1.mul_const B) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith [hs, hp.1]) (sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hdata_bd p ⟨hp.1, hp.2.trans_le hs₂P⟩)
        (div_nonneg (by linarith [hs, hp.1]) (sqrt_nonneg _)))
    rw [MeasureTheory.integral_mul_const, hI1_val] at hmon
    linarith
  rcases eq_or_lt_of_le hs₂P with hEq | hs₂P_lt
  · subst hEq
    simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, sub_zero]
    have hsq : √(s₂ ^ 2 - s ^ 2) ≤ √(2 * s₂ * (s₂ - s)) := sqrt_le_sqrt (by nlinarith)
    exact hpart1.trans (by nlinarith [sqrt_nonneg (2 * s₂ * (s₂ - s))])
  · have hI2s := abel_singular_weight_integral_Ioo hs hss₂.le hs₂P_lt
    have hI2s₂ := abel_singular_weight_integral_Ioo hs₂_pos le_rfl hs₂P_lt
    have hI2s₂_val : ∫ p in Ioo s₂ P, 2 * p / √(p ^ 2 - s₂ ^ 2) = 2 * √(P ^ 2 - s₂ ^ 2) := by
      rw [hI2s₂.2, sub_self, sqrt_zero, mul_zero, sub_zero]
    have hdm2 : AEStronglyMeasurable data (volume.restrict (Ioo s₂ P)) :=
      hdata_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hss₂.le) le_rfl)
    have hf2s_int : IntegrableOn (fun p : ℝ => (2 * p / √(p ^ 2 - s ^ 2)) * data p) (Ioo s₂ P) := by
      refine (hI2s.1.mul_const B).mono' (hI2s.1.aestronglyMeasurable.mul hdm2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (by linarith [hs₂_pos, hp.1]) (sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hdata_bd p ⟨hss₂.trans hp.1, hp.2⟩)
        (div_nonneg (by linarith [hs₂_pos, hp.1]) (sqrt_nonneg _))
    have hf2s₂_int : IntegrableOn
        (fun p : ℝ => (2 * p / √(p ^ 2 - s₂ ^ 2)) * data p) (Ioo s₂ P) := by
      refine (hI2s₂.1.mul_const B).mono' (hI2s₂.1.aestronglyMeasurable.mul hdm2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (by linarith [hs₂_pos, hp.1]) (sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hdata_bd p ⟨hss₂.trans hp.1, hp.2⟩)
        (div_nonneg (by linarith [hs₂_pos, hp.1]) (sqrt_nonneg _))
    have hsplit : ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) * data p =
        (∫ p in Ioo s s₂, (2 * p / √(p ^ 2 - s ^ 2)) * data p) +
        (∫ p in Ioo s₂ P, (2 * p / √(p ^ 2 - s ^ 2)) * data p) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hss₂.le.trans hs₂P),
        ← intervalIntegral.integral_of_le hss₂.le, ← intervalIntegral.integral_of_le hs₂P]
      have hi1 : IntervalIntegrable (fun p : ℝ => (2 * p / √(p ^ 2 - s ^ 2)) * data p)
          volume s s₂ :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hss₂.le).2 hf1_int
      have hi2 : IntervalIntegrable (fun p : ℝ => (2 * p / √(p ^ 2 - s ^ 2)) * data p)
          volume s₂ P :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs₂P).2 hf2s_int
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hpart2 : |(∫ p in Ioo s₂ P, (2 * p / √(p ^ 2 - s ^ 2)) * data p) -
        (∫ p in Ioo s₂ P, (2 * p / √(p ^ 2 - s₂ ^ 2)) * data p)| ≤
        2 * B * √(s₂ ^ 2 - s ^ 2) := by
      rw [← MeasureTheory.integral_sub hf2s_int hf2s₂_int]
      refine (abs_integral_le_integral_abs).trans ?_
      let kdiff : ℝ → ℝ := fun p => 2 * p / √(p ^ 2 - s₂ ^ 2) - 2 * p / √(p ^ 2 - s ^ 2)
      have hkdiff_int : IntegrableOn kdiff (Ioo s₂ P) := hI2s₂.1.sub hI2s.1
      have hmon := MeasureTheory.integral_mono_ae (hf2s_int.sub hf2s₂_int).abs
        (hkdiff_int.mul_const B) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
        have h1 : 0 < √(p ^ 2 - s₂ ^ 2) := sqrt_pos.2 (by nlinarith [hs₂_pos, hp.1])
        have h2 : √(p ^ 2 - s₂ ^ 2) ≤ √(p ^ 2 - s ^ 2) := sqrt_le_sqrt (by nlinarith)
        have hkw_nn : 0 ≤ kdiff p := by
          dsimp only [kdiff]
          have hdiv : 2 * p / √(p ^ 2 - s ^ 2) ≤ 2 * p / √(p ^ 2 - s₂ ^ 2) :=
            div_le_div_of_nonneg_left (by linarith [hs₂_pos, hp.1]) h1 h2
          linarith
        have hfac : (2 * p / √(p ^ 2 - s ^ 2)) * data p - (2 * p / √(p ^ 2 - s₂ ^ 2)) * data p =
            -(kdiff p) * data p := by dsimp only [kdiff]; ring
        simp only [Pi.sub_apply]
        rw [hfac, abs_mul, abs_neg, abs_of_nonneg hkw_nn]
        exact mul_le_mul_of_nonneg_left (hdata_bd p ⟨hss₂.trans hp.1, hp.2⟩) hkw_nn)
      have hkdiff_val : ∫ p in Ioo s₂ P, kdiff p =
          2 * √(P ^ 2 - s₂ ^ 2) - (2 * √(P ^ 2 - s ^ 2) - 2 * √(s₂ ^ 2 - s ^ 2)) := by
        dsimp only [kdiff]
        rw [MeasureTheory.integral_sub hI2s₂.1 hI2s.1, hI2s₂_val, hI2s.2]
      rw [MeasureTheory.integral_mul_const, hkdiff_val] at hmon
      have hP_sub : √(P ^ 2 - s₂ ^ 2) ≤ √(P ^ 2 - s ^ 2) := sqrt_le_sqrt (by nlinarith)
      have hgoal : (∫ p in Ioo s₂ P,
          |(2 * p / √(p ^ 2 - s ^ 2)) * data p - (2 * p / √(p ^ 2 - s₂ ^ 2)) * data p|) ≤
          (2 * √(P ^ 2 - s₂ ^ 2) - (2 * √(P ^ 2 - s ^ 2) - 2 * √(s₂ ^ 2 - s ^ 2))) * B := hmon
      nlinarith
    have htri : |(∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) * data p) -
        (∫ p in Ioo s₂ P, (2 * p / √(p ^ 2 - s₂ ^ 2)) * data p)| ≤
        |∫ p in Ioo s s₂, (2 * p / √(p ^ 2 - s ^ 2)) * data p| +
        |(∫ p in Ioo s₂ P, (2 * p / √(p ^ 2 - s ^ 2)) * data p) -
          (∫ p in Ioo s₂ P, (2 * p / √(p ^ 2 - s₂ ^ 2)) * data p)| := by
      rw [hsplit, add_sub_assoc]
      exact abs_add_le _ _
    have hsq : √(s₂ ^ 2 - s ^ 2) ≤ √(2 * P * (s₂ - s)) := sqrt_le_sqrt (by nlinarith)
    have h4 : 4 * B * √(s₂ ^ 2 - s ^ 2) ≤ 4 * B * √(2 * P * (s₂ - s)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith

/-- **Inhomogeneous Grönwall Inequality on `[0, a]`:**
if `G 0 = 0`, `G' t ≤ K * G t + E` on `[0, a]` with `K ≥ 0, E ≥ 0`, then
`G t ≤ E * t * exp (K * t)` for all `t ∈ [0, a]`. -/
theorem inhomogeneous_gronwall_Icc {a K E : ℝ} {G G' : ℝ → ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hG0 : G 0 = 0)
    (hG_d : ∀ t ∈ Icc (0 : ℝ) a, HasDerivWithinAt G (G' t) (Icc 0 a) t)
    (hineq : ∀ t ∈ Icc (0 : ℝ) a, G' t ≤ K * G t + E) :
    ∀ t ∈ Icc (0 : ℝ) a, G t ≤ E * t * Real.exp (K * t) := by
  intro t ht
  let h : ℝ → ℝ := fun s => Real.exp (-K * s) * G s - E * s
  have hh_d : ∀ s ∈ Icc (0 : ℝ) a,
      HasDerivWithinAt h (Real.exp (-K * s) * (G' s - K * G s) - E) (Icc 0 a) s := fun s hs => by
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-K * x)) (Real.exp (-K * s) * (-K)) s := by
      have hlin : HasDerivAt (fun x : ℝ => -K * x) (-K) s := by
        simpa using (hasDerivAt_id s).const_mul (-K)
      simpa [mul_comm] using hlin.exp
    have hprod := hexp.hasDerivWithinAt.mul (hG_d s hs)
    have hlin2 : HasDerivWithinAt (fun x : ℝ => E * x) E (Icc 0 a) s := by
      simpa using ((hasDerivAt_id s).const_mul E).hasDerivWithinAt
    have hsub := hprod.sub hlin2
    convert hsub using 1
    ring
  have hh_anti : AntitoneOn h (Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
      (fun s hs => (hh_d s hs).continuousWithinAt)
      (fun s hs => ((hh_d s (interior_subset hs)).mono interior_subset).differentiableWithinAt) ?_
    intro s hs
    have hs_Icc : s ∈ Icc (0 : ℝ) a := interior_subset hs
    have hderiv_eq : deriv h s = Real.exp (-K * s) * (G' s - K * G s) - E := by
      have hs_nhds : Icc (0 : ℝ) a ∈ 𝓝 s := mem_interior_iff_mem_nhds.1 hs
      exact ((hh_d s hs_Icc).hasDerivAt hs_nhds).deriv
    rw [hderiv_eq]
    have hexp_le1 : Real.exp (-K * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs_Icc.1])
    have hexp_pos : 0 < Real.exp (-K * s) := Real.exp_pos _
    have hstep : Real.exp (-K * s) * (G' s - K * G s) ≤ Real.exp (-K * s) * E :=
      mul_le_mul_of_nonneg_left (by linarith [hineq s hs_Icc]) hexp_pos.le
    nlinarith
  have hle0 : h t ≤ h 0 := hh_anti ⟨le_rfl, ha⟩ ht ht.1
  have hh0 : h 0 = 0 := by simp [h, hG0]
  rw [hh0] at hle0
  dsimp only [h] at hle0
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-K * t) * G t ≤ E * t by linarith)
    (Real.exp_pos (K * t)).le
  have hcancel : Real.exp (K * t) * (Real.exp (-K * t) * G t) = G t := by
    rw [← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith

/-- Optimal `δ`-balancing lemma: if `x ≤ B / √δ + L * δ` for all `δ ∈ (0, d₀]`, then
`x ≤ 2 * B ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) + (2 / √d₀) * B`. -/
theorem holder_two_thirds_balance {d₀ B L x : ℝ}
    (hd₀ : 0 < d₀) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ d₀ → x ≤ B / √δ + L * δ) :
    x ≤ 2 * B ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) + (2 / √d₀) * B := by
  have hrt_d₀ : 0 < √d₀ := sqrt_pos.2 hd₀
  have hrhs_nn : 0 ≤ 2 * B ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) + (2 / √d₀) * B := by
    have h1 : 0 ≤ B ^ (2 / 3 : ℝ) := rpow_nonneg hB _
    have h2 : 0 ≤ L ^ (1 / 3 : ℝ) := rpow_nonneg hL _
    positivity
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hx0 : x ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      let δ := min d₀ (η / (L + 1))
      have hδpos : 0 < δ := lt_min hd₀ (div_pos hη (by linarith))
      have h1 := h δ hδpos (min_le_left _ _)
      rw [zero_div, zero_add] at h1
      have h2 : L * δ ≤ η := by
        have hle : δ ≤ η / (L + 1) := min_le_right _ _
        calc L * δ ≤ L * (η / (L + 1)) := mul_le_mul_of_nonneg_left hle hL
          _ ≤ (L + 1) * (η / (L + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = η := mul_div_cancel₀ η (by linarith)
      linarith
    linarith
  · rcases eq_or_lt_of_le hL with rfl | hLpos
    · have h1 := h d₀ hd₀ le_rfl
      rw [zero_mul, add_zero] at h1
      have h2 : B / √d₀ ≤ (2 / √d₀) * B := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.2 hrt_d₀]
      have h3 : 0 ≤ 2 * B ^ (2 / 3 : ℝ) * (0 : ℝ) ^ (1 / 3 : ℝ) := by positivity
      linarith
    · let δ₀ : ℝ := (B / L) ^ (2 / 3 : ℝ)
      have hδ₀_pos : 0 < δ₀ := rpow_pos_of_pos (div_pos hBpos hLpos) _
      by_cases hle : δ₀ ≤ d₀
      · have h1 := h δ₀ hδ₀_pos hle
        have hrt_δ₀ : √δ₀ = (B / L) ^ (1 / 3 : ℝ) := by
          rw [sqrt_eq_rpow, ← rpow_mul (div_pos hBpos hLpos).le]
          norm_num
        have hterm1 : B / √δ₀ = B ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
          have hBpow : B / B ^ (1 / 3 : ℝ) = B ^ (2 / 3 : ℝ) := by
            rw [div_eq_iff (rpow_pos_of_pos hBpos _).ne', ← rpow_add hBpos]; norm_num
          rw [hrt_δ₀, div_rpow hBpos.le hLpos.le, div_div_eq_mul_div,
            mul_comm B, mul_div_assoc, hBpow, mul_comm]
        have hterm2 : L * δ₀ = B ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
          have hLpow : L / L ^ (2 / 3 : ℝ) = L ^ (1 / 3 : ℝ) := by
            rw [div_eq_iff (rpow_pos_of_pos hLpos _).ne', ← rpow_add hLpos]; norm_num
          dsimp only [δ₀]
          rw [div_rpow hBpos.le hLpos.le, ← mul_div_assoc, mul_comm L, mul_div_assoc, hLpow]
        rw [hterm1, hterm2] at h1
        have hnn : 0 ≤ (2 / √d₀) * B := by positivity
        linarith
      · push Not at hle
        have h1 := h d₀ hd₀ le_rfl
        have hpow : d₀ ^ (3 / 2 : ℝ) ≤ B / L := by
          have h2 := rpow_le_rpow hd₀.le hle.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
          rw [← rpow_mul (div_pos hBpos hLpos).le] at h2
          norm_num at h2
          exact h2
        have hd0_32 : d₀ ^ (3 / 2 : ℝ) = d₀ * √d₀ := by
          rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            rpow_add hd₀, rpow_one]
        rw [hd0_32, le_div_iff₀ hLpos] at hpow
        have hL_le : L * d₀ ≤ B / √d₀ := by
          rw [le_div_iff₀ hrt_d₀]; linarith
        have hsum : B / √d₀ + L * d₀ ≤ (2 / √d₀) * B := by
          have : (2 / √d₀) * B = 2 * (B / √d₀) := by ring
          linarith
        have hnn : 0 ≤ 2 * B ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
          have h1' : 0 ≤ B ^ (2 / 3 : ℝ) := rpow_nonneg hB _
          have h2' : 0 ≤ L ^ (1 / 3 : ℝ) := rpow_nonneg hL _
          positivity
        linarith

/-! ## Section 2: Sharp `2/3`-Hölder Stability for Curved Herglotz Volterra–Abel Modes -/

/-- **Inhomogeneous Abel–Fubini Identity for Curved Herglotz Modes:**
generalizes `#1478`'s zero-RHS Fubini step to arbitrary nonzero data
`data p = ∫ u in Ioo p P, (cos(k Ψ(p, u)) / √(u² - p²)) * H u`, proving BOTH the exact identity
`π * ∫ u in s..P, abelCosKern q k s u * H u = ∫ p in Ioo s P, (2p / √(p² - s²)) * data p`
AND `AEStronglyMeasurable data (volume.restrict (Ioo s P))`. -/
theorem volterra_abel_cos_fubini_identity {q H : ℝ → ℝ} {ε P Lq : ℝ} (k : ℕ)
    (hε : 0 < ε) (hεP : ε < P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|)
    (hH_cont : ContinuousOn H (Icc ε P)) :
    let data : ℝ → ℝ := fun p =>
      ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u
    ∀ s ∈ Ico ε P,
      AEStronglyMeasurable data (volume.restrict (Ioo s P)) ∧
      π * ∫ u in s..P, abelCosKern q k s u * H u =
        ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) * data p := by
  dsimp only
  let data : ℝ → ℝ := fun p =>
    ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u
  obtain ⟨Hmax, hHmax⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  have hHmax_nn : 0 ≤ Hmax := (norm_nonneg (H ε)).trans (hHmax ε (left_mem_Icc.2 hεP.le))
  obtain ⟨LB2, hLB2, hB_jlip⟩ :=
    betaKern_joint_lipschitz hε hεP.le hLq hq_cont hq_pos hq_lip
  intro s hs
  have hsP : s < P := hs.2
  let μ := volume.restrict (Ioo s P)
  let K : ℝ → ℝ → ℝ := fun p u =>
    if p < u then
      (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
        Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u
    else 0
  have hB_cont_tri : ContinuousOn (fun z : ℝ × ℝ => betaKern q z.1 z.2)
      {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P} := by
    refine Metric.continuousOn_iff.2 fun z hz δ hδ => ?_
    refine ⟨δ / (2 * (LB2 + 1)), div_pos hδ (by linarith), fun z' hz' hzz' => ?_⟩
    rw [Real.dist_eq]
    have h1 := hB_jlip z'.1 z'.2 z.1 z.2
      (hs.1.trans hz'.1.le) hz'.2.1.le hz'.2.2.le
      (hs.1.trans hz.1.le) hz.2.1.le hz.2.2.le
    have hd1 : |z'.1 - z.1| < δ / (2 * (LB2 + 1)) := by
      rw [← Real.dist_eq]; exact (le_max_left _ _).trans_lt (by rwa [← Prod.dist_eq])
    have hd2 : |z'.2 - z.2| < δ / (2 * (LB2 + 1)) := by
      rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (by rwa [← Prod.dist_eq])
    calc |betaKern q z'.1 z'.2 - betaKern q z.1 z.2|
        ≤ LB2 * (|z'.1 - z.1| + |z'.2 - z.2|) := h1
      _ ≤ LB2 * (δ / (2 * (LB2 + 1)) + δ / (2 * (LB2 + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) hLB2
      _ < (LB2 + 1) * (δ / (LB2 + 1)) := by
          have : δ / (2 * (LB2 + 1)) + δ / (2 * (LB2 + 1)) = δ / (LB2 + 1) := by
            field_simp [(by linarith : LB2 + 1 ≠ 0)]; ring
          rw [this]
          exact mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by linarith))
      _ = δ := mul_div_cancel₀ δ (by linarith)
  have hK_aesm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | s < z.1 ∧ z.1 < z.2 ∧ z.2 < P}
    have hT_open : IsOpen T :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    let gT : ℝ × ℝ → ℝ := fun z =>
      (2 * z.1 / (√(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2))) *
        Real.cos ((k : ℝ) * √(z.2 ^ 2 - z.1 ^ 2) * betaKern q z.1 z.2) * H z.2
    have hgT_cont : ContinuousOn gT T := by
      unfold gT
      have hden : ∀ z ∈ T, √(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2) ≠ 0 := fun z hz => by
        have hs0 : 0 < s := hε.trans_le hs.1
        have h1 : 0 < z.1 ^ 2 - s ^ 2 := by nlinarith [hz.1]
        have h2 : 0 < z.2 ^ 2 - z.1 ^ 2 := by nlinarith [hz.1, hz.2.1]
        exact (mul_pos (sqrt_pos.2 h1) (sqrt_pos.2 h2)).ne'
      have hnum_c : ContinuousOn (fun z : ℝ × ℝ => 2 * z.1) T :=
        continuousOn_const.mul continuous_fst.continuousOn
      have hden_c : ContinuousOn
          (fun z : ℝ × ℝ => √(z.1 ^ 2 - s ^ 2) * √(z.2 ^ 2 - z.1 ^ 2)) T :=
        (((continuous_fst.pow 2).sub continuous_const).sqrt.mul
          (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt)).continuousOn
      have hcos_c : ContinuousOn
          (fun z : ℝ × ℝ =>
            Real.cos ((k : ℝ) * √(z.2 ^ 2 - z.1 ^ 2) * betaKern q z.1 z.2)) T :=
        Real.continuous_cos.continuousOn.comp
          (((continuousOn_const.mul
            (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt).continuousOn)).mul
            hB_cont_tri) (mapsTo_univ _ _)
      have hH_c : ContinuousOn (fun z : ℝ × ℝ => H z.2) T :=
        hH_cont.comp continuous_snd.continuousOn fun z hz =>
          ⟨hs.1.trans (hz.1.trans hz.2.1).le, hz.2.2.le⟩
      exact ((hnum_c.div hden_c hden).mul hcos_c).mul hH_c
    have hEq_ae : Function.uncurry K =ᵐ[μ.prod μ] T.indicator gT := by
      have hmem : ∀ᵐ z ∂(μ.prod μ), z ∈ Ioo s P ×ˢ Ioo s P := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with z hz
      simp only [Function.uncurry, K, Set.indicator, T, Set.mem_ofPred_eq, gT]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨hz.1.1, h1, hz.2.2⟩ h2
      · exact absurd h2.2.1 h1
      · rfl
    have hmeas : AEStronglyMeasurable (T.indicator gT) (μ.prod μ) :=
      (aestronglyMeasurable_indicator_iff hT_open.measurableSet).2
        (hgT_cont.aestronglyMeasurable hT_open.measurableSet)
    exact hmeas.congr hEq_ae.symm
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hK_aesm]
    have hcol : ∀ u ∈ Ioo s P, Integrable (fun p => K p u) μ ∧
        ∫ p, ‖K p u‖ ∂μ ≤ π * Hmax := by
      intro u hu
      have hab := abel_weight_integrable_and_integral (hε.trans_le hs.1) hu.1
      let dom : ℝ → ℝ := fun p =>
        (Ioo s u).indicator
          (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * Hmax) p
      have hdom_int : Integrable dom μ := by
        change IntegrableOn (fun p => (Ioo s u).indicator
          (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) * Hmax) p) (Ioo s P)
        rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
          inter_eq_left.2 (Ioo_subset_Ioo_right hu.2.le)]
        exact hab.1.mul_const Hmax
      have hK_meas_p : AEStronglyMeasurable (fun p => K p u) μ := by
        let gP : ℝ → ℝ := fun p =>
          (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
            Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u
        have hB_p : ContinuousOn (fun p => betaKern q p u) (Ioo s u) := by
          refine Metric.continuousOn_iff.2 fun p hp δ hδ => ?_
          refine ⟨δ / (LB2 + 1), div_pos hδ (by linarith), fun p' hp' hpp' => ?_⟩
          rw [Real.dist_eq]
          have h1 := hB_jlip p' u p u (hs.1.trans hp'.1.le) hp'.2.le hu.2.le
            (hs.1.trans hp.1.le) hp.2.le hu.2.le
          rw [sub_self, abs_zero, add_zero] at h1
          have h2 : |p' - p| < δ / (LB2 + 1) := by simpa [Real.dist_eq] using hpp'
          calc |betaKern q p' u - betaKern q p u| ≤ LB2 * |p' - p| := h1
            _ ≤ LB2 * (δ / (LB2 + 1)) := mul_le_mul_of_nonneg_left h2.le hLB2
            _ < (LB2 + 1) * (δ / (LB2 + 1)) := mul_lt_mul_of_pos_right (by linarith)
                (div_pos hδ (by linarith))
            _ = δ := mul_div_cancel₀ δ (by linarith)
        have hgP_c : ContinuousOn gP (Ioo s u) := by
          unfold gP
          have hden : ∀ p ∈ Ioo s u, √(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2) ≠ 0 := fun p hp =>
            (mul_pos (sqrt_pos.2 (by nlinarith [hε.trans_le hs.1, hp.1]))
              (sqrt_pos.2 (by nlinarith [hε.trans_le hs.1, hp.1, hp.2]))).ne'
          have h1 : ContinuousOn (fun p => 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)))
              (Ioo s u) :=
            (continuousOn_const.mul continuousOn_id).div
              ((((continuousOn_id.pow 2).sub continuousOn_const).sqrt).mul
                (((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt))) hden
          have h2 : ContinuousOn
              (fun p => Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)) (Ioo s u) :=
            Real.continuous_cos.continuousOn.comp
              ((continuousOn_const.mul
                ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)).mul hB_p)
              (mapsTo_univ _ _)
          exact (h1.mul h2).mul continuousOn_const
        have hEq : (fun p => K p u) =ᵐ[μ] (Ioo s u).indicator gP := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
          simp only [K, Set.indicator, mem_Ioo, gP]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd ⟨hp.1, h1⟩ h2
          · exact absurd h2.2 h1
          · rfl
        have hmP : AEStronglyMeasurable ((Ioo s u).indicator gP) μ :=
          ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
            (hgP_c.aestronglyMeasurable measurableSet_Ioo)).mono_measure
            Measure.restrict_le_self
        exact hmP.congr hEq.symm
      have hbd : ∀ᵐ p ∂μ, ‖K p u‖ ≤ dom p := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
        simp only [K, dom, Set.indicator, mem_Ioo]
        split_ifs with h1 h2 h2
        · rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hw_nn : 0 ≤ 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) :=
            div_nonneg (by linarith [hε.trans_le hs.1, hp.1]) (by positivity)
          rw [abs_of_nonneg hw_nn]
          have hHu : |H u| ≤ Hmax := by
            simpa [Real.norm_eq_abs] using hHmax u ⟨hs.1.trans hu.1.le, hu.2.le⟩
          have hc : |Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)| ≤ 1 :=
            Real.abs_cos_le_one _
          have hm1 : 2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) *
              |Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)| ≤
              2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2)) := by
            simpa using mul_le_mul_of_nonneg_left hc hw_nn
          exact mul_le_mul hm1 hHu (abs_nonneg _) hw_nn
        · exact absurd ⟨hp.1, h1⟩ h2
        · exact absurd h2.2 h1
        · simp
      have hint_p : Integrable (fun p => K p u) μ := hdom_int.mono' hK_meas_p hbd
      refine ⟨hint_p, ?_⟩
      have hle := MeasureTheory.integral_mono_ae hint_p.norm hdom_int hbd
      refine hle.trans ?_
      have hdom_eq : ∫ p, dom p ∂μ = π * Hmax := by
        dsimp only [dom, μ]
        rw [MeasureTheory.integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hu.2.le),
          MeasureTheory.integral_mul_const, hab.2]
      exact hdom_eq.le
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hcol u hu).1
    · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := π * Hmax)).mono'
        (hK_aesm.prod_swap.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
      exact (hcol u hu).2
  have hinner_p : ∀ p ∈ Ioo s P, ∫ u, K p u ∂μ = (2 * p / √(p ^ 2 - s ^ 2)) * data p := by
    intro p hp
    dsimp only [data, μ]
    rw [← MeasureTheory.integral_const_mul]
    have hsub_eq : ∫ u in Ioo s P, K p u =
        ∫ u in Ioo s P, (Ioo p P).indicator
          (fun u => (2 * p / √(p ^ 2 - s ^ 2)) *
            ((Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u)) u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      simp only [K, Set.indicator, mem_Ioo]
      split_ifs with h1 h2 h2
      · rw [psiKern_eq_sqrt_mul_betaKern hε (hs.1.trans hp.1.le) h1 hu.2.le hq_cont hq_pos]
        have harg : (k : ℝ) * (√(u ^ 2 - p ^ 2) * betaKern q p u) =
            (k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u := by ring
        rw [harg]; ring
      · exact absurd ⟨h1, hu.2⟩ h2
      · exact absurd h2.1 h1
      · rfl
    rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 (Ioo_subset_Ioo_left hp.1.le)]
  have hdata_meas : AEStronglyMeasurable data μ := by
    have hF_meas : AEStronglyMeasurable (fun p => ∫ u, K p u ∂μ) μ :=
      hK_int.integral_prod_left.aestronglyMeasurable
    have hinv_c : ContinuousOn (fun p : ℝ => √(p ^ 2 - s ^ 2) / (2 * p)) (Ioo s P) :=
      (((continuous_id.pow 2).sub continuous_const).sqrt.continuousOn).div
        (continuousOn_const.mul continuousOn_id)
        (fun p hp => (mul_pos two_pos ((hε.trans_le hs.1).trans hp.1)).ne')
    have hprod_meas := (hinv_c.aestronglyMeasurable measurableSet_Ioo).mul hF_meas
    refine hprod_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    simp only [Pi.mul_apply]
    rw [hinner_p p hp]
    have hp_pos : 0 < p := (hε.trans_le hs.1).trans hp.1
    have hrt_pos : 0 < √(p ^ 2 - s ^ 2) := sqrt_pos.2 (by nlinarith [hε.trans_le hs.1, hp.1])
    field_simp [hp_pos.ne', hrt_pos.ne']
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hLHS : ∫ p, ∫ u, K p u ∂μ ∂μ = ∫ p in Ioo s P, (2 * p / √(p ^ 2 - s ^ 2)) * data p :=
    setIntegral_congr_fun measurableSet_Ioo hinner_p
  have hRHS : ∫ u, ∫ p, K p u ∂μ ∂μ = π * ∫ u in s..P, abelCosKern q k s u * H u := by
    rw [intervalIntegral.integral_of_le hsP.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hinner : ∫ p in Ioo s P, K p u =
        (∫ p in Ioo s u,
          (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
            Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u)) * H u := by
      rw [← MeasureTheory.integral_mul_const]
      have hsub_eq : ∫ p in Ioo s P, K p u =
          ∫ p in Ioo s P, (Ioo s u).indicator
            (fun p => (2 * p / (√(p ^ 2 - s ^ 2) * √(u ^ 2 - p ^ 2))) *
              Real.cos ((k : ℝ) * √(u ^ 2 - p ^ 2) * betaKern q p u) * H u) p := by
        refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
        simp only [K, Set.indicator, mem_Ioo]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨hp.1, h1⟩ h2
        · exact absurd h2.2 h1
        · rfl
      rw [hsub_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.2 (Ioo_subset_Ioo_right hu.2.le)]
    dsimp only [μ]
    rw [hinner, abel_inner_integral k hε hs.1 hu.1 hu.2.le hq_cont hq_pos]
    ring
  exact ⟨hdata_meas, by linarith⟩

/-- **Sharp `2/3`-Hölder Stability for Curved Herglotz Volterra–Abel Modes (`NC-3` Core Engine):**
upgrades `#1478`'s `volterra_abel_cos_eq_zero` to explicit sharp `2/3`-Hölder stability for every
angular mode `k : ℕ`, with constant `Ck > 0` depending ONLY on `(k, q, ε, P)`. -/
theorem volterra_abel_cos_stability {q : ℝ → ℝ} {ε P Lq : ℝ} (k : ℕ)
    (hε : 0 < ε) (hεP : ε < P) (hLq : 0 ≤ Lq)
    (hq_cont : ContinuousOn q (Icc ε P)) (hq_pos : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|) :
    ∃ Ck : ℝ, 0 < Ck ∧
      ∀ (H : ℝ → ℝ) (H_max M_H' B : ℝ),
        0 ≤ H_max → 0 ≤ M_H' → 0 ≤ B →
        ContinuousOn H (Icc ε P) →
        (∀ u ∈ Icc ε P, |H u| ≤ H_max) →
        (∀ u₁ ∈ Icc ε P, ∀ u₂ ∈ Icc ε P, |H u₁ - H u₂| ≤ M_H' * |u₁ - u₂|) →
        (∀ p ∈ Ioo ε P,
          |∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u| ≤ B) →
        ∀ s ∈ Icc ε P,
          |H s| ≤ Ck * (B ^ (2 / 3 : ℝ) * (H_max + M_H') ^ (1 / 3 : ℝ) + B) := by
  obtain ⟨Mk, hMk_nn, hA_lip⟩ :=
    abelCosKern_lipschitz_fst k hε hεP.le hLq hq_cont hq_pos hq_lip
  have hP0 : 0 < P := hε.trans hεP
  set d₀ : ℝ := (P - ε) / 2
  have hd₀ : 0 < d₀ := half_pos (sub_pos.2 hεP)
  set Gfac : ℝ := 1 + Mk * (P - ε) * Real.exp (Mk * (P - ε))
  have hGfac_pos : 0 < Gfac := by positivity
  set A₀ : ℝ := 4 * √(2 * P) / π
  have hA₀_pos : 0 < A₀ := by positivity
  set Lfac : ℝ := 2 * Mk + 2
  have hLfac_pos : 0 < Lfac := by positivity
  set M_coeff : ℝ := max (Gfac * A₀) (Gfac * Lfac)
  have hMcoeff_pos : 0 < M_coeff := lt_of_lt_of_le (mul_pos hGfac_pos hA₀_pos) (le_max_left _ _)
  set Ck : ℝ := M_coeff * max 2 (2 / √d₀)
  refine ⟨Ck, mul_pos hMcoeff_pos (lt_of_lt_of_le two_pos (le_max_left _ _)),
    fun H H_max M_H' B hHmax_nn hMH'_nn hB_nn hH_cont hH_bd hH_lip hdata_bd s hs => ?_⟩
  let data : ℝ → ℝ := fun p =>
    ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u
  have hfub := volterra_abel_cos_fubini_identity k hε hεP hLq hq_cont hq_pos hq_lip hH_cont
  -- Show for EVERY `δ ∈ (0, d₀]` and EVERY `u ∈ [ε, P]`:
  -- `|H u| ≤ Gfac * (A₀ * B / √δ + Lfac * (H_max + M_H') * δ)`!
  have hstep_δ : ∀ δ : ℝ, 0 < δ → δ ≤ d₀ →
      |H s| ≤ Gfac * (A₀ * B / √δ + Lfac * (H_max + M_H') * δ) := by
    intro δ hδ_pos hδ_le
    set Eδ : ℝ := A₀ * B / √δ + Lfac * (H_max + M_H') * δ
    have hEδ_nn : 0 ≤ Eδ := by positivity
    -- First establish `|H r| ≤ Mk * ∫ u in r..P, |H u| + Eδ` for ALL `r ∈ [ε, P]`
    have hpt : ∀ r ∈ Icc ε P, |H r| ≤ Mk * (∫ u in r..P, |H u|) + Eδ := by
      -- First handle `r ∈ [ε, P - δ]` where `s₂ = r + δ ≤ P`
      have hleft : ∀ r ∈ Icc ε (P - δ),
          |H r| ≤ Mk * (∫ u in r..P, |H u|) + A₀ * B / √δ + (Mk * H_max + M_H') * δ := by
        intro r hr
        set r₂ := r + δ
        have hr_lt_P : r < P := by linarith [hr.2]
        have hr₂_le_P : r₂ ≤ P := by linarith [hr.2]
        have hr_lt_r₂ : r < r₂ := by linarith
        have hr_mem : r ∈ Icc ε P := ⟨hr.1, hr_lt_P.le⟩
        have hr₂_mem : r₂ ∈ Icc ε P := ⟨by linarith [hr.1], hr₂_le_P⟩
        have hAH_c : ContinuousOn (fun u => abelCosKern q k r u * H u) (Icc r P) :=
          (abelCosKern_continuousOn_snd k hε hLq hr_mem hq_cont hq_pos hq_lip).mul
            (hH_cont.mono (Icc_subset_Icc_left hr.1))
        have hAH₂_c : ContinuousOn (fun u => abelCosKern q k r₂ u * H u) (Icc r₂ P) :=
          (abelCosKern_continuousOn_snd k hε hLq hr₂_mem hq_cont hq_pos hq_lip).mul
            (hH_cont.mono (Icc_subset_Icc_left hr₂_mem.1))
        have hf_r := hfub r ⟨hr.1, hr_lt_P⟩
        have hF_diff : |(∫ u in r..P, abelCosKern q k r u * H u) -
            (∫ u in r₂..P, abelCosKern q k r₂ u * H u)| ≤ A₀ * B * √δ := by
          have hFr : ∫ u in r..P, abelCosKern q k r u * H u =
              (∫ p in Ioo r P, (2 * p / √(p ^ 2 - r ^ 2)) * data p) / π := by
            rw [eq_div_iff pi_ne_zero, mul_comm]; exact hf_r.2
          have hFr₂ : ∫ u in r₂..P, abelCosKern q k r₂ u * H u =
              (∫ p in Ioo r₂ P, (2 * p / √(p ^ 2 - r₂ ^ 2)) * data p) / π := by
            rcases eq_or_lt_of_le hr₂_le_P with hEq | hLt
            · subst hEq; simp
            · rw [eq_div_iff pi_ne_zero, mul_comm]; exact (hfub r₂ ⟨hr₂_mem.1, hLt⟩).2
          rw [hFr, hFr₂, ← sub_div, abs_div, abs_of_pos pi_pos]
          have htel := abel_telescoping_diff_bound (hε.trans_le hr.1) hr_lt_r₂ hr₂_le_P hB_nn
            hf_r.1 (fun p hp => hdata_bd p ⟨lt_of_le_of_lt hr.1 hp.1, hp.2⟩)
          have hsq_eq : √(2 * P * (r₂ - r)) = √(2 * P) * √δ := by
            rw [show r₂ - r = δ by dsimp only [r₂]; ring, sqrt_mul (by positivity)]
          rw [hsq_eq] at htel
          rw [div_le_iff₀ pi_pos]
          dsimp only [A₀]
          have hring : 4 * √(2 * P) / π * B * √δ * π = 4 * B * (√(2 * P) * √δ) := by
            field_simp [pi_ne_zero]
          exact htel.trans_eq hring.symm
        -- Split `∫_r^P K_r H - ∫_{r₂}^P K_{r₂} H = ∫_r^{r₂} K_r H + ∫_{r₂}^P (K_r - K_{r₂}) H`
        have hi1 := (hAH_c.mono (Icc_subset_Icc_right hr₂_le_P)).intervalIntegrable_of_Icc
          (μ := volume) hr_lt_r₂.le
        have hi2 := (hAH_c.mono (Icc_subset_Icc_left hr_lt_r₂.le)).intervalIntegrable_of_Icc
          (μ := volume) hr₂_le_P
        have hi2' := hAH₂_c.intervalIntegrable_of_Icc (μ := volume) hr₂_le_P
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hsub_i := intervalIntegral.integral_sub hi2 hi2'
        have htail_bd : |∫ u in r₂..P, (abelCosKern q k r u * H u - abelCosKern q k r₂ u * H u)| ≤
            Mk * δ * ∫ u in r..P, |H u| := by
          refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hr₂_le_P).trans ?_
          have hsub_c : ContinuousOn
              (fun u => abelCosKern q k r u * H u - abelCosKern q k r₂ u * H u) (Icc r₂ P) :=
            (hAH_c.mono (Icc_subset_Icc_left hr_lt_r₂.le)).sub hAH₂_c
          have hH_abs_i2 :=
            (hH_cont.abs.mono (Icc_subset_Icc_left hr₂_mem.1)).intervalIntegrable_of_Icc
            (μ := volume) hr₂_le_P
          have hmon := intervalIntegral.integral_mono_on hr₂_le_P
            (hsub_c.abs.intervalIntegrable_of_Icc (μ := volume) hr₂_le_P)
            (hH_abs_i2.const_mul (Mk * δ)) fun u hu => by
              have hfac : abelCosKern q k r u * H u - abelCosKern q k r₂ u * H u =
                  (abelCosKern q k r u - abelCosKern q k r₂ u) * H u := by ring
              rw [hfac, abs_mul]
              have hlip := hA_lip r r₂ u hr.1 hr_lt_r₂.le hu.1 hu.2
              rw [show r₂ - r = δ by dsimp only [r₂]; ring] at hlip
              exact mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
          rw [intervalIntegral.integral_const_mul] at hmon
          have hH_abs_i1 :=
            (hH_cont.abs.mono (Icc_subset_Icc hr.1 hr₂_le_P)).intervalIntegrable_of_Icc
            (μ := volume) hr_lt_r₂.le
          have hle_tot : ∫ u in r₂..P, |H u| ≤ ∫ u in r..P, |H u| := by
            have hsp := intervalIntegral.integral_add_adjacent_intervals hH_abs_i1 hH_abs_i2
            have hnn : 0 ≤ ∫ u in r..r₂, |H u| :=
              intervalIntegral.integral_nonneg hr_lt_r₂.le fun _ _ => abs_nonneg _
            linarith
          exact hmon.trans (mul_le_mul_of_nonneg_left hle_tot (by positivity))
        have hloc_bd : |(∫ u in r..r₂, abelCosKern q k r u * H u) - δ * H r| ≤
            (Mk * H_max + M_H') * δ ^ 2 := by
          have hconst : δ * H r = ∫ _ in r..r₂, H r := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show r₂ - r = δ by dsimp only [r₂]; ring]
          rw [hconst, ← intervalIntegral.integral_sub hi1
            (intervalIntegrable_const (μ := volume) (c := H r))]
          refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hr_lt_r₂.le).trans ?_
          have hmon := intervalIntegral.integral_mono_on hr_lt_r₂.le
            (((hAH_c.mono (Icc_subset_Icc_right hr₂_le_P)).sub
              continuousOn_const).abs.intervalIntegrable_of_Icc (μ := volume) hr_lt_r₂.le)
            (intervalIntegrable_const (μ := volume) (c := (Mk * H_max + M_H') * δ)) fun u hu => by
              have hu_mem : u ∈ Icc ε P := ⟨hr.1.trans hu.1, hu.2.trans hr₂_le_P⟩
              have hdec : abelCosKern q k r u * H u - H r =
                  (abelCosKern q k r u - abelCosKern q k u u) * H u + (H u - H r) := by
                rw [abelCosKern_diag]; ring
              simp only [Pi.sub_apply]
              rw [hdec]
              have h1 : |(abelCosKern q k r u - abelCosKern q k u u) * H u| ≤
                  Mk * H_max * δ := by
                rw [abs_mul]
                have hkl := hA_lip r u u hr.1 hu.1 le_rfl hu_mem.2
                have hu_sub : u - r ≤ δ := by linarith [hu.2]
                have hkl' : |abelCosKern q k r u - abelCosKern q k u u| ≤ Mk * δ :=
                  hkl.trans (mul_le_mul_of_nonneg_left hu_sub hMk_nn)
                have hH_u := hH_bd u hu_mem
                have hmul := mul_le_mul hkl' hH_u (abs_nonneg _) (by positivity)
                linarith [show Mk * δ * H_max = Mk * H_max * δ by ring]
              have h2 : |H u - H r| ≤ M_H' * δ := by
                have hl := hH_lip u hu_mem r hr_mem
                rw [abs_of_nonneg (sub_nonneg.2 hu.1)] at hl
                exact hl.trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hMH'_nn)
              exact (abs_add_le _ _).trans (by linarith)
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show r₂ - r = δ by dsimp only [r₂]; ring] at hmon
          have hmon' : (∫ u in r..r₂, |abelCosKern q k r u * H u - H r|) ≤
              δ * ((Mk * H_max + M_H') * δ) := hmon
          linarith
        -- Combine local term, Lipschitz tail, and Abel difference `|F_r - F_{r₂}|`
        have hcomb : δ * |H r| ≤
            (Mk * H_max + M_H') * δ ^ 2 + Mk * δ * (∫ u in r..P, |H u|) + A₀ * B * √δ := by
          have h1 : δ * |H r| = |δ * H r| := by rw [abs_mul, abs_of_pos hδ_pos]
          have h2 : |δ * H r| ≤ |(∫ u in r..r₂, abelCosKern q k r u * H u) - δ * H r| +
              |∫ u in r..r₂, abelCosKern q k r u * H u| := by
            have := abs_add_le (δ * H r - ∫ u in r..r₂, abelCosKern q k r u * H u)
              (∫ u in r..r₂, abelCosKern q k r u * H u)
            rw [sub_add_cancel, abs_sub_comm] at this; exact this
          have h3 : |∫ u in r..r₂, abelCosKern q k r u * H u| ≤
              |(∫ u in r..P, abelCosKern q k r u * H u) -
                (∫ u in r₂..P, abelCosKern q k r₂ u * H u)| +
              |∫ u in r₂..P, (abelCosKern q k r u * H u - abelCosKern q k r₂ u * H u)| := by
            have heq : (∫ u in r..r₂, abelCosKern q k r u * H u) =
                ((∫ u in r..P, abelCosKern q k r u * H u) -
                  (∫ u in r₂..P, abelCosKern q k r₂ u * H u)) -
                (∫ u in r₂..P, (abelCosKern q k r u * H u - abelCosKern q k r₂ u * H u)) := by
              linarith
            rw [heq]
            exact abs_sub _ _
          linarith
        have hdiv : δ * |H r| ≤ δ * (Mk * (∫ u in r..P, |H u|) + A₀ * B / √δ +
            (Mk * H_max + M_H') * δ) := by
          have hrt_eq : δ * (A₀ * B / √δ) = A₀ * B * √δ := by
            have hsq : √δ * √δ = δ := mul_self_sqrt hδ_pos.le
            field_simp [(sqrt_pos.2 hδ_pos).ne']
            nlinarith
          have hring : δ * (Mk * (∫ u in r..P, |H u|) + A₀ * B / √δ + (Mk * H_max + M_H') * δ) =
              (Mk * H_max + M_H') * δ ^ 2 + Mk * δ * (∫ u in r..P, |H u|) + A₀ * B * √δ := by
            linear_combination hrt_eq
          linarith
        exact le_of_mul_le_mul_left hdiv hδ_pos
      intro r hr
      by_cases hle : r ≤ P - δ
      · have h1 := hleft r ⟨hr.1, hle⟩
        have h2 : (Mk * H_max + M_H') * δ ≤ Lfac * (H_max + M_H') * δ :=
          mul_le_mul_of_nonneg_right (by dsimp only [Lfac]; nlinarith [hMk_nn, hHmax_nn, hMH'_nn])
            hδ_pos.le
        dsimp only [Eδ]; linarith
      · push Not at hle
        have hPδ_mem : P - δ ∈ Icc ε (P - δ) := ⟨by dsimp only [d₀] at hδ_le; linarith, le_rfl⟩
        have hPδ_Icc : P - δ ∈ Icc ε P := ⟨hPδ_mem.1, by linarith⟩
        have h1 := hleft (P - δ) hPδ_mem
        have hdiff_H : |H r - H (P - δ)| ≤ M_H' * δ := by
          have hl := hH_lip r hr (P - δ) hPδ_Icc
          rw [abs_of_nonneg (by linarith : 0 ≤ r - (P - δ))] at hl
          exact hl.trans (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hMH'_nn)
        have hHr_le : |H r| ≤ |H (P - δ)| + M_H' * δ := by
          have := abs_add_le (H r - H (P - δ)) (H (P - δ))
          rw [sub_add_cancel] at this; linarith
        have hint_diff : ∫ u in (P - δ)..P, |H u| ≤ (∫ u in r..P, |H u|) + δ * H_max := by
          have hi1 := (hH_cont.abs.mono (Icc_subset_Icc hPδ_mem.1 hr.2)).intervalIntegrable_of_Icc
            (μ := volume) hle.le
          have hi2 := (hH_cont.abs.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc
            (μ := volume) hr.2
          have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          have hm := intervalIntegral.integral_mono_on hle.le hi1
            (intervalIntegrable_const (μ := volume) (c := H_max)) fun u hu =>
              hH_bd u ⟨hPδ_mem.1.trans hu.1, hu.2.trans hr.2⟩
          rw [intervalIntegral.integral_const, smul_eq_mul] at hm
          have hgap : r - (P - δ) ≤ δ := by linarith [hr.2]
          nlinarith [hHmax_nn]
        have hMk_mul : Mk * ∫ u in (P - δ)..P, |H u| ≤
            Mk * (∫ u in r..P, |H u|) + Mk * δ * H_max := by
          have := mul_le_mul_of_nonneg_left hint_diff hMk_nn
          linarith
        have hL_le : (Mk * H_max + M_H' + Mk * H_max + M_H') * δ ≤ Lfac * (H_max + M_H') * δ :=
          mul_le_mul_of_nonneg_right (by dsimp only [Lfac]; nlinarith [hMk_nn, hHmax_nn, hMH'_nn])
            hδ_pos.le
        dsimp only [Eδ]
        linarith
    -- Apply inhomogeneous Grönwall to `G(t) = ∫ u in (P - t)..P, |Hc u|` on `[0, P - ε]`!
    let Hc : ℝ → ℝ := fun u => |H (max ε (min P u))|
    have hHc_cont : Continuous Hc :=
      hH_cont.abs.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun u => ⟨le_max_left _ _, max_le hεP.le (min_le_left _ _)⟩
    have hHc_eq : ∀ u ∈ Icc ε P, Hc u = |H u| := fun u hu => by
      dsimp only [Hc]; rw [min_eq_right hu.2, max_eq_right hu.1]
    let G : ℝ → ℝ := fun t => ∫ u in (P - t)..P, Hc u
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (Hc (P - t)) t := fun t => by
      have hF : HasDerivAt (fun x => ∫ u in P..x, Hc u) (Hc (P - t)) (P - t) :=
        intervalIntegral.integral_hasDerivAt_right (hHc_cont.intervalIntegrable _ _)
          (hHc_cont.stronglyMeasurableAtFilter _ _) hHc_cont.continuousAt
      have hlin : HasDerivAt (fun r : ℝ => P - r) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub P
      have hneg := (hF.comp t hlin).neg
      have hfun : (-(fun x => ∫ u in P..x, Hc u) ∘ fun r : ℝ => P - r) = G := by
        ext r; simp only [Pi.neg_apply, Function.comp_apply, G]
        rw [intervalIntegral.integral_symm, neg_neg]
      rw [hfun] at hneg
      convert hneg using 1; ring
    have hG_bound := inhomogeneous_gronwall_Icc (sub_nonneg.2 hεP.le) hMk_nn hEδ_nn
      (by simp [G])
      (fun t _ => (hG_deriv t).hasDerivWithinAt)
      (fun t ht => by
        have hPt : P - t ∈ Icc ε P := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [hHc_eq (P - t) hPt]
        have hcongr : G t = ∫ u in (P - t)..P, |H u| := by
          dsimp only [G]
          exact intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le (by linarith [ht.1])] at hu
            exact hHc_eq u ⟨hPt.1.trans hu.1, hu.2⟩
        rw [hcongr]
        exact hpt (P - t) hPt)
    have ht_s : P - s ∈ Icc (0 : ℝ) (P - ε) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hGs := hG_bound (P - s) ht_s
    have hGs_eq : G (P - s) = ∫ u in s..P, |H u| := by
      dsimp only [G]
      rw [show P - (P - s) = s by ring]
      exact intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le hs.2] at hu
        exact hHc_eq u ⟨hs.1.trans hu.1, hu.2⟩
    rw [hGs_eq] at hGs
    have hGs_le : ∫ u in s..P, |H u| ≤ Eδ * (P - ε) * Real.exp (Mk * (P - ε)) := by
      have he1 : Real.exp (Mk * (P - s)) ≤ Real.exp (Mk * (P - ε)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hMk_nn)
      have hm1 : Eδ * (P - s) ≤ Eδ * (P - ε) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1]) hEδ_nn
      exact hGs.trans (mul_le_mul hm1 he1 (Real.exp_pos _).le (by positivity))
    have h1 := hpt s hs
    have h2 : Mk * ∫ u in s..P, |H u| ≤ Mk * (Eδ * (P - ε) * Real.exp (Mk * (P - ε))) :=
      mul_le_mul_of_nonneg_left hGs_le hMk_nn
    dsimp only [Gfac]
    linarith
  -- Apply optimal `δ`-balancing (`holder_two_thirds_balance`)!
  have hbal := holder_two_thirds_balance (d₀ := d₀) (B := B) (L := H_max + M_H')
    (x := |H s| / M_coeff) hd₀ hB_nn (add_nonneg hHmax_nn hMH'_nn) fun δ hδ_pos hδ_le => by
      rw [div_le_iff₀ hMcoeff_pos]
      have h1 := hstep_δ δ hδ_pos hδ_le
      have hA : Gfac * A₀ ≤ M_coeff := le_max_left _ _
      have hL : Gfac * Lfac ≤ M_coeff := le_max_right _ _
      have hring : Gfac * (A₀ * B / √δ + Lfac * (H_max + M_H') * δ) =
          (Gfac * A₀) * (B / √δ) + (Gfac * Lfac) * ((H_max + M_H') * δ) := by ring
      have hm1 : (Gfac * A₀) * (B / √δ) ≤ M_coeff * (B / √δ) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      have hm2 : (Gfac * Lfac) * ((H_max + M_H') * δ) ≤ M_coeff * ((H_max + M_H') * δ) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      linarith
  rw [div_le_iff₀ hMcoeff_pos] at hbal
  have h1 : 2 * B ^ (2 / 3 : ℝ) * (H_max + M_H') ^ (1 / 3 : ℝ) + (2 / √d₀) * B ≤
      max 2 (2 / √d₀) * (B ^ (2 / 3 : ℝ) * (H_max + M_H') ^ (1 / 3 : ℝ) + B) := by
    have hnn1 : 0 ≤ B ^ (2 / 3 : ℝ) * (H_max + M_H') ^ (1 / 3 : ℝ) :=
      mul_nonneg (rpow_nonneg hB_nn _) (rpow_nonneg (add_nonneg hHmax_nn hMH'_nn) _)
    have hm1 := mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) (2 / √d₀)) hnn1
    have hm2 := mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) (2 / √d₀)) hB_nn
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hMcoeff_pos.le
  dsimp only [Ck]
  linarith

/-! ## Section 3: Curved Outer-Shell 2-Tensor X-Ray Stability -/

/-- **Unit-Constant Tangential Norm Recovery for Radial-Gauged Symmetric 2-Tensors:**
if a symmetric bilinear map `B` satisfies radial gauge (`∀ w, B z w = 0`, `z ≠ 0`) and
`|B v v| ≤ M` for every unit vector `v ⊥ z`, then `‖B‖ ≤ M`! -/
theorem radial_gauge_sym2_opNorm_le_tan {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {z : V} {M : ℝ}
    (hz : z ≠ 0) (hM : 0 ≤ M)
    (hsymm : ∀ u w : V, B u w = B w u)
    (hrad : ∀ w : V, B z w = 0)
    (htan : ∀ v : V, ‖v‖ = 1 → inner ℝ v z = 0 → |B v v| ≤ M) :
    ‖B‖ ≤ M := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hquad : ∀ v : V, inner ℝ v z = 0 → |B v v| ≤ M * ‖v‖ ^ 2 := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      let u := ‖v‖⁻¹ • v
      have hu1 : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hvn).le, inv_mul_cancel₀ hvn.ne']
      have hu_orth : inner ℝ u z = 0 := by
        simp only [u, inner_smul_left, conj_trivial, hv, mul_zero]
      have h1 := htan u hu1 hu_orth
      have h2 : B v v = ‖v‖ ^ 2 * B u u := by
        have hv_eq : v = ‖v‖ • u := by
          simp only [u, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
        conv_lhs => rw [hv_eq]
        simp only [map_smul, smul_apply, smul_eq_mul]; ring
      rw [h2, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)
      linarith
  have hbilin_orth : ∀ u w : V, inner ℝ u z = 0 → inner ℝ w z = 0 → |B u w| ≤ M * ‖u‖ * ‖w‖ := by
    intro u w hu hw
    by_cases hu0 : u = 0
    · simp [hu0]
    · by_cases hw0 : w = 0
      · simp [hw0]
      · have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
        have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
        let û := ‖u‖⁻¹ • u
        let ŵ := ‖w‖⁻¹ • w
        have hû1 : ‖û‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hun).le, inv_mul_cancel₀ hun.ne']
        have hŵ1 : ‖ŵ‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hwn).le, inv_mul_cancel₀ hwn.ne']
        have hû_o : inner ℝ û z = 0 := by simp [û, inner_smul_left, hu]
        have hŵ_o : inner ℝ ŵ z = 0 := by simp [ŵ, inner_smul_left, hw]
        have hpol : B û ŵ = (1 / 4) * (B (û + ŵ) (û + ŵ) - B (û - ŵ) (û - ŵ)) := by
          simp only [map_add, map_sub, add_apply, sub_apply, hsymm ŵ û]; ring
        have hqp := hquad (û + ŵ) (by rw [inner_add_left, hû_o, hŵ_o, add_zero])
        have hqm := hquad (û - ŵ) (by rw [inner_sub_left, hû_o, hŵ_o, sub_zero])
        have hpar : ‖û + ŵ‖ ^ 2 + ‖û - ŵ‖ ^ 2 = 4 := by
          rw [norm_add_sq_real, norm_sub_sq_real, hû1, hŵ1]; ring
        have hunit_bd : |B û ŵ| ≤ M := by
          rw [hpol, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          have htri := abs_sub (B (û + ŵ) (û + ŵ)) (B (û - ŵ) (û - ŵ))
          nlinarith
        have hscale : B u w = (‖u‖ * ‖w‖) * B û ŵ := by
          have hu_eq : u = ‖u‖ • û := by simp [û, smul_smul, mul_inv_cancel₀ hun.ne']
          have hw_eq : w = ‖w‖ • ŵ := by simp [ŵ, smul_smul, mul_inv_cancel₀ hwn.ne']
          conv_lhs => rw [hu_eq, hw_eq]
          simp only [map_smul, smul_apply, smul_eq_mul]; ring
        rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hun.le hwn.le)]
        have := mul_le_mul_of_nonneg_left hunit_bd (mul_nonneg hun.le hwn.le)
        linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [Real.norm_eq_abs]
  let cu : ℝ := ‖z‖⁻¹ ^ 2 * inner ℝ u z
  let cw : ℝ := ‖z‖⁻¹ ^ 2 * inner ℝ w z
  let u_t : V := u - cu • z
  let w_t : V := w - cw • z
  have hut : inner ℝ u_t z = 0 := by
    dsimp only [u_t, cu]
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    field_simp [hz_pos.ne']; ring
  have hwt : inner ℝ w_t z = 0 := by
    dsimp only [w_t, cw]
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    field_simp [hz_pos.ne']; ring
  have hBeq : B u w = B u_t w_t := by
    have hu_eq : u = cu • z + u_t := by simp [u_t]
    have hw_eq : w = cw • z + w_t := by simp [w_t]
    conv_lhs => rw [hu_eq, hw_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, hrad, hsymm u_t z, smul_eq_mul,
      mul_zero, zero_add]
  have hut_le : ‖u_t‖ ≤ ‖u‖ := by
    have hpy : ‖u‖ ^ 2 = ‖cu • z‖ ^ 2 + ‖u_t‖ ^ 2 := by
      have hu_eq : u = cu • z + u_t := by simp [u_t]
      conv_lhs => rw [hu_eq]
      rw [norm_add_sq_real, inner_smul_left, conj_trivial, real_inner_comm u_t z, hut, mul_zero,
        mul_zero, add_zero]
    have hsq : ‖u_t‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith [sq_nonneg ‖cu • z‖]
    nlinarith [norm_nonneg u_t, norm_nonneg u]
  have hwt_le : ‖w_t‖ ≤ ‖w‖ := by
    have hpy : ‖w‖ ^ 2 = ‖cw • z‖ ^ 2 + ‖w_t‖ ^ 2 := by
      have hw_eq : w = cw • z + w_t := by simp [w_t]
      conv_lhs => rw [hw_eq]
      rw [norm_add_sq_real, inner_smul_left, conj_trivial, real_inner_comm w_t z, hwt, mul_zero,
        mul_zero, add_zero]
    have hsq : ‖w_t‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖cw • z‖]
    nlinarith [norm_nonneg w_t, norm_nonneg w]
  rw [hBeq]
  calc |B u_t w_t| ≤ M * ‖u_t‖ * ‖w_t‖ := hbilin_orth u_t w_t hut hwt
    _ ≤ M * ‖u‖ * ‖w‖ := by
        have h1 := mul_le_mul_of_nonneg_left hut_le hM
        exact mul_le_mul h1 hwt_le (norm_nonneg _) (mul_nonneg hM (norm_nonneg u))

private theorem outer_shell_sym2Tensor_H_lipschitz
    {r₀ R ε P c_ρ' q_min q_max Lq M_h M_Dh : ℝ}
    {ρinv q mode : ℝ → ℝ}
    (hr₀ : 0 < r₀) (hε0 : 0 < ε) (hcρ'_pos : 0 < c_ρ') (hqmin_pos : 0 < q_min)
    (hLq_nn : 0 ≤ Lq) (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh)
    (hρinv_ge_r₀ : ∀ w ∈ Icc ε P, ρinv w ∈ Icc r₀ R)
    (hρinv_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P,
      |ρinv w₁ - ρinv w₂| ≤ (1 / c_ρ') * |w₁ - w₂|)
    (hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w)
    (hq_min : ∀ w ∈ Icc ε P, q_min ≤ q w)
    (hq_max : ∀ w ∈ Icc ε P, q w ≤ q_max)
    (hq_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P, |q w₁ - q w₂| ≤ Lq * |w₁ - w₂|)
    (hmode_bd : ∀ s ∈ Icc r₀ R, |mode s| ≤ 2 * π * M_h)
    (hmode_lip : ∀ s₁ ∈ Icc r₀ R, ∀ s₂ ∈ Icc r₀ R,
      |mode s₁ - mode s₂| ≤ (2 * π * M_Dh) * |s₁ - s₂|) :
    let H : ℝ → ℝ := fun u => (ρinv u) ^ 2 * mode (ρinv u) / (u ^ 2 * q u)
    let C_Hlip : ℝ := (2 * R / c_ρ' * (2 * π) + R ^ 2 * (2 * π) / c_ρ') / (ε ^ 2 * q_min) +
      R ^ 2 * (2 * π) * (2 * P * q_max + P ^ 2 * Lq) / (ε ^ 2 * q_min) ^ 2
    ∀ u₁ ∈ Icc ε P, ∀ u₂ ∈ Icc ε P,
      |H u₁ - H u₂| ≤ C_Hlip * (M_h + M_Dh) * |u₁ - u₂| := by
  dsimp only
  intro u₁ hu₁ u₂ hu₂
  set r₁ := ρinv u₁
  set r₂ := ρinv u₂
  have hr₁ := hρinv_ge_r₀ u₁ hu₁
  have hr₂ := hρinv_ge_r₀ u₂ hu₂
  have hR_pos : 0 < R := hr₀.trans_le (hr₁.1.trans hr₁.2)
  have hP_pos : 0 < P := hε0.trans_le (hu₁.1.trans hu₁.2)
  have hqmax_pos : 0 < q_max := hqmin_pos.trans_le ((hq_min u₁ hu₁).trans (hq_max u₁ hu₁))
  set N₁ := r₁ ^ 2 * mode r₁
  set N₂ := r₂ ^ 2 * mode r₂
  set D₁ := u₁ ^ 2 * q u₁
  set D₂ := u₂ ^ 2 * q u₂
  have hD₁_ge : ε ^ 2 * q_min ≤ D₁ :=
    mul_le_mul (pow_le_pow_left₀ hε0.le hu₁.1 2) (hq_min u₁ hu₁) hqmin_pos.le (sq_nonneg u₁)
  have hD₂_ge : ε ^ 2 * q_min ≤ D₂ :=
    mul_le_mul (pow_le_pow_left₀ hε0.le hu₂.1 2) (hq_min u₂ hu₂) hqmin_pos.le (sq_nonneg u₂)
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁_ge
  have hD₂_pos : 0 < D₂ := lt_of_lt_of_le (by positivity) hD₂_ge
  have hN_lip : |N₁ - N₂| ≤
      (2 * R / c_ρ' * (2 * π) * M_h + R ^ 2 * (2 * π) / c_ρ' * M_Dh) * |u₁ - u₂| := by
    have hdec : N₁ - N₂ = (r₁ + r₂) * (r₁ - r₂) * mode r₁ + r₂ ^ 2 * (mode r₁ - mode r₂) := by
      dsimp only [N₁, N₂]; ring
    rw [hdec]
    have h1 : |(r₁ + r₂) * (r₁ - r₂) * mode r₁| ≤
        2 * R / c_ρ' * (2 * π) * M_h * |u₁ - u₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hr₀, hr₁.1, hr₂.1])]
      have hr_sum : r₁ + r₂ ≤ 2 * R := by linarith [hr₁.2, hr₂.2]
      have hr_d := hρinv_lip u₁ hu₁ u₂ hu₂
      have hm1 := hmode_bd r₁ hr₁
      have hstep := mul_le_mul (mul_le_mul hr_sum hr_d (abs_nonneg _) (by positivity))
        hm1 (abs_nonneg _) (by positivity)
      linarith [show 2 * R * (1 / c_ρ' * |u₁ - u₂|) * (2 * π * M_h) =
        2 * R / c_ρ' * (2 * π) * M_h * |u₁ - u₂| by ring]
    have h2 : |r₂ ^ 2 * (mode r₁ - mode r₂)| ≤ R ^ 2 * (2 * π) / c_ρ' * M_Dh * |u₁ - u₂| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hr2_sq : r₂ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hr₀.le.trans hr₂.1) hr₂.2 2
      have hml := (hmode_lip r₁ hr₁ r₂ hr₂).trans
        (mul_le_mul_of_nonneg_left (hρinv_lip u₁ hu₁ u₂ hu₂) (by positivity))
      have hstep := mul_le_mul hr2_sq hml (abs_nonneg _) (sq_nonneg R)
      linarith [show R ^ 2 * (2 * π * M_Dh * (1 / c_ρ' * |u₁ - u₂|)) =
        R ^ 2 * (2 * π) / c_ρ' * M_Dh * |u₁ - u₂| by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hD_lip : |D₁ - D₂| ≤ (2 * P * q_max + P ^ 2 * Lq) * |u₁ - u₂| := by
    have hdec : D₁ - D₂ = (u₁ + u₂) * (u₁ - u₂) * q u₁ + u₂ ^ 2 * (q u₁ - q u₂) := by
      dsimp only [D₁, D₂]; ring
    rw [hdec]
    have h1 : |(u₁ + u₂) * (u₁ - u₂) * q u₁| ≤ 2 * P * q_max * |u₁ - u₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hε0, hu₁.1, hu₂.1]),
        abs_of_pos (hq_pos_ε u₁ hu₁)]
      have hsum : u₁ + u₂ ≤ 2 * P := by linarith [hu₁.2, hu₂.2]
      have hqm : q u₁ ≤ q_max := hq_max u₁ hu₁
      have hstep := mul_le_mul (mul_le_mul_of_nonneg_right hsum (abs_nonneg (u₁ - u₂)))
        hqm (hq_pos_ε u₁ hu₁).le (by positivity)
      linarith [show 2 * P * |u₁ - u₂| * q_max = 2 * P * q_max * |u₁ - u₂| by ring]
    have h2 : |u₂ ^ 2 * (q u₁ - q u₂)| ≤ P ^ 2 * Lq * |u₁ - u₂| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hu2_sq : u₂ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (hε0.le.trans hu₂.1) hu₂.2 2
      have hql := hq_lip u₁ hu₁ u₂ hu₂
      have hstep := mul_le_mul hu2_sq hql (abs_nonneg _) (sq_nonneg P)
      linarith [show P ^ 2 * (Lq * |u₁ - u₂|) = P ^ 2 * Lq * |u₁ - u₂| by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hN₂_bd : |N₂| ≤ R ^ 2 * (2 * π) * M_h := by
    dsimp only [N₂]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 := mul_le_mul (pow_le_pow_left₀ (hr₀.le.trans hr₂.1) hr₂.2 2)
      (hmode_bd r₂ hr₂) (abs_nonneg _) (sq_nonneg R)
    linarith [show R ^ 2 * (2 * π * M_h) = R ^ 2 * (2 * π) * M_h by ring]
  have hquot : N₁ / D₁ - N₂ / D₂ = (N₁ - N₂) / D₁ + N₂ * (D₂ - D₁) / (D₁ * D₂) := by
    field_simp [hD₁_pos.ne', hD₂_pos.ne']; ring
  change |N₁ / D₁ - N₂ / D₂| ≤ _
  rw [hquot]
  have hT1 : |(N₁ - N₂) / D₁| ≤
      (2 * R / c_ρ' * (2 * π) + R ^ 2 * (2 * π) / c_ρ') / (ε ^ 2 * q_min) *
        (M_h + M_Dh) * |u₁ - u₂| := by
    rw [abs_div, abs_of_pos hD₁_pos]
    have hnum : |N₁ - N₂| ≤ (2 * R / c_ρ' * (2 * π) + R ^ 2 * (2 * π) / c_ρ') *
        (M_h + M_Dh) * |u₁ - u₂| := by
      refine hN_lip.trans ?_
      have hstep : 2 * R / c_ρ' * (2 * π) * M_h + R ^ 2 * (2 * π) / c_ρ' * M_Dh ≤
          (2 * R / c_ρ' * (2 * π) + R ^ 2 * (2 * π) / c_ρ') * (M_h + M_Dh) := by
        nlinarith [hMh_nn, hMDh_nn, show 0 ≤ 2 * R / c_ρ' * (2 * π) by positivity,
          show 0 ≤ R ^ 2 * (2 * π) / c_ρ' by positivity]
      exact mul_le_mul_of_nonneg_right hstep (abs_nonneg _)
    calc |N₁ - N₂| / D₁ ≤ ((2 * R / c_ρ' * (2 * π) + R ^ 2 * (2 * π) / c_ρ') *
            (M_h + M_Dh) * |u₁ - u₂|) / (ε ^ 2 * q_min) :=
          div_le_div₀ (by positivity) hnum (by positivity) hD₁_ge
      _ = (2 * R / c_ρ' * (2 * π) + R ^ 2 * (2 * π) / c_ρ') / (ε ^ 2 * q_min) *
            (M_h + M_Dh) * |u₁ - u₂| := by ring
  have hT2 : |N₂ * (D₂ - D₁) / (D₁ * D₂)| ≤
      R ^ 2 * (2 * π) * (2 * P * q_max + P ^ 2 * Lq) / (ε ^ 2 * q_min) ^ 2 *
        (M_h + M_Dh) * |u₁ - u₂| := by
    rw [abs_div, abs_mul, abs_sub_comm D₂ D₁, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
    have hnum : |N₂| * |D₁ - D₂| ≤
        R ^ 2 * (2 * π) * (2 * P * q_max + P ^ 2 * Lq) * (M_h + M_Dh) * |u₁ - u₂| := by
      have h1 := mul_le_mul hN₂_bd hD_lip (abs_nonneg _) (by positivity)
      have h3 : R ^ 2 * (2 * π) * M_h * ((2 * P * q_max + P ^ 2 * Lq) * |u₁ - u₂|) ≤
          R ^ 2 * (2 * π) * (M_h + M_Dh) * ((2 * P * q_max + P ^ 2 * Lq) * |u₁ - u₂|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : M_h ≤ M_h + M_Dh) (by positivity))
          (by positivity)
      linarith [show R ^ 2 * (2 * π) * (M_h + M_Dh) * ((2 * P * q_max + P ^ 2 * Lq) * |u₁ - u₂|) =
        R ^ 2 * (2 * π) * (2 * P * q_max + P ^ 2 * Lq) * (M_h + M_Dh) * |u₁ - u₂| by ring]
    have hden : (ε ^ 2 * q_min) ^ 2 ≤ D₁ * D₂ := by
      rw [sq]; exact mul_le_mul hD₁_ge hD₂_ge (by positivity) hD₁_pos.le
    calc |N₂| * |D₁ - D₂| / (D₁ * D₂)
        ≤ (R ^ 2 * (2 * π) * (2 * P * q_max + P ^ 2 * Lq) * (M_h + M_Dh) * |u₁ - u₂|) /
            (ε ^ 2 * q_min) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = R ^ 2 * (2 * π) * (2 * P * q_max + P ^ 2 * Lq) / (ε ^ 2 * q_min) ^ 2 *
            (M_h + M_Dh) * |u₁ - u₂| := by ring
  exact (abs_add_le _ _).trans (by linarith)

private theorem outer_shell_sym2Tensor_fubini_integrable
    {n : ℝ → ℝ} {r₀ R p r_p M_h : ℝ}
    {u_e w_e : ℝ → EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {ψ trig : ℝ → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hp0 : 0 < p) (hrp : r_p ∈ Ioo 0 R) (hρrp : rho n r_p = p) (hr₀_lt_rp : r₀ < r_p)
    (hMh_nn : 0 ≤ M_h)
    (hAi : IntegrableOn (fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))) (Ioc r_p R))
    (hψ_cont : ContinuousOn ψ (Icc r_p R))
    (hh_c : ContinuousOn h (outerShell3D r₀ R))
    (hu_cont : Continuous u_e) (hw_cont : Continuous w_e)
    (htrig_cont : Continuous trig) (htrig_bd : ∀ φ : ℝ, |trig φ| ≤ 1)
    (hg_mem : ∀ s ∈ Icc r₀ R, ∀ φ : ℝ, s • u_e φ ∈ outerShell3D r₀ R)
    (hg_bd : ∀ s ∈ Icc r₀ R, ∀ φ : ℝ, |h (s • u_e φ) (w_e φ) (w_e φ)| ≤ M_h) :
    let g : ℝ → ℝ → ℝ := fun s φ => h (s • u_e φ) (w_e φ) (w_e φ)
    let G2 : ℝ → ℝ → ℝ := fun φ₀ s =>
      (s * (g s (φ₀ + ψ s) + g s (φ₀ - ψ s)) /
        (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * trig φ₀
    Integrable (Function.uncurry G2)
      ((volume.restrict (Ioo (0 : ℝ) (2 * π))).prod (volume.restrict (Ioo r_p R))) := by
  dsimp only
  let μφ := volume.restrict (Ioo (0 : ℝ) (2 * π))
  let μr := volume.restrict (Ioo r_p R)
  let g : ℝ → ℝ → ℝ := fun s φ => h (s • u_e φ) (w_e φ) (w_e φ)
  let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  let G2 : ℝ → ℝ → ℝ := fun φ₀ s =>
    (s * (g s (φ₀ + ψ s) + g s (φ₀ - ψ s)) /
      (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * trig φ₀
  have hcE := rhoE_continuous hR.le hn
  have hG2_aesm : AEStronglyMeasurable (Function.uncurry G2) (μφ.prod μr) := by
    have hcont : ContinuousOn (Function.uncurry G2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
      have hψ2 : ContinuousOn (fun z : ℝ × ℝ => ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
        (hψ_cont.mono Ioo_subset_Icc_self).comp continuous_snd.continuousOn fun _ hz => hz.2
      have hadd : ContinuousOn (fun z : ℝ × ℝ => z.1 + ψ z.2)
          (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.add hψ2
      have hsub : ContinuousOn (fun z : ℝ × ℝ => z.1 - ψ z.2)
          (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.sub hψ2
      have hgp : ContinuousOn (fun z : ℝ × ℝ => g z.2 (z.1 + ψ z.2))
          (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
        have hhp : ContinuousOn (fun z : ℝ × ℝ => h (z.2 • u_e (z.1 + ψ z.2)))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hh_c.comp (continuous_snd.continuousOn.smul
            (hu_cont.continuousOn.comp hadd (mapsTo_univ _ _))) fun z hz =>
              hg_mem z.2 ⟨hr₀_lt_rp.le.trans hz.2.1.le, hz.2.2.le⟩ _
        exact (hhp.clm_apply (hw_cont.continuousOn.comp hadd (mapsTo_univ _ _))).clm_apply
          (hw_cont.continuousOn.comp hadd (mapsTo_univ _ _))
      have hgm : ContinuousOn (fun z : ℝ × ℝ => g z.2 (z.1 - ψ z.2))
          (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
        have hhm : ContinuousOn (fun z : ℝ × ℝ => h (z.2 • u_e (z.1 - ψ z.2)))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hh_c.comp (continuous_snd.continuousOn.smul
            (hu_cont.continuousOn.comp hsub (mapsTo_univ _ _))) fun z hz =>
              hg_mem z.2 ⟨hr₀_lt_rp.le.trans hz.2.1.le, hz.2.2.le⟩ _
        exact (hhm.clm_apply (hw_cont.continuousOn.comp hsub (mapsTo_univ _ _))).clm_apply
          (hw_cont.continuousOn.comp hsub (mapsTo_univ _ _))
      have hden : ContinuousOn
          (fun z : ℝ × ℝ => rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2))
          (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
        ((hcE.pow 2).comp continuous_snd).continuousOn.mul
          ((((hcE.pow 2).sub continuous_const).sqrt).comp continuous_snd).continuousOn
      refine ((continuous_snd.continuousOn.mul (hgp.add hgm)).div hden fun z hz => ?_).mul
        (htrig_cont.comp continuous_fst).continuousOn
      have hzI : z.2 ∈ Icc 0 R := ⟨(hrp.1.trans hz.2.1).le, hz.2.2.le⟩
      have hρgt : p < rhoE n R z.2 := by
        rw [rhoE_eq hzI, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hzI hz.2.1
      exact mul_ne_zero (pow_ne_zero 2 (hp0.trans hρgt).ne')
        (sqrt_pos.2 (by nlinarith [hp0])).ne'
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have hdom_r : IntegrableOn (fun s => (2 * M_h * R ^ 2 / p ^ 3) * f_ψ s) (Ioo r_p R) :=
    (hAi.mono_set Ioo_subset_Ioc_self).const_mul (2 * M_h * R ^ 2 / p ^ 3)
  have hdom : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * ((2 * M_h * R ^ 2 / p ^ 3) * f_ψ z.2))
      (μφ.prod μr) :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).mul_prod hdom_r
  refine hdom.mono' hG2_aesm ?_
  have hmem : ∀ᵐ z ∂(μφ.prod μr), z ∈ Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hmem] with z hz
  have hr0 : 0 < z.2 := hrp.1.trans hz.2.1
  have hrI : z.2 ∈ Icc r₀ R := ⟨hr₀_lt_rp.le.trans hz.2.1.le, hz.2.2.le⟩
  have hρgt : p < rhoE n R z.2 := by
    rw [rhoE_eq ⟨hr0.le, hz.2.2.le⟩, ← hρrp]
    exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hr0.le, hz.2.2.le⟩ hz.2.1
  have hrt : 0 < √(rhoE n R z.2 ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp0])
  have hg_sum : |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| ≤ 2 * M_h := by
    calc |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)|
        ≤ |g z.2 (z.1 + ψ z.2)| + |g z.2 (z.1 - ψ z.2)| := abs_add_le _ _
      _ ≤ M_h + M_h := add_le_add (hg_bd z.2 hrI _) (hg_bd z.2 hrI _)
      _ = 2 * M_h := by ring
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_div, one_mul,
    abs_of_pos hr0, abs_of_pos (pow_pos (hp0.trans hρgt) 2), abs_of_pos hrt]
  have hfrac : z.2 / (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2)) ≤
      (R ^ 2 / p ^ 3) * f_ψ z.2 := by
    dsimp only [f_ψ]
    have h1 : z.2 ^ 2 ≤ R ^ 2 := by nlinarith [hr0, hz.2.2]
    have h2 : p ^ 2 ≤ rhoE n R z.2 ^ 2 := by nlinarith [hp0, hρgt]
    have h3 : z.2 ^ 2 / rhoE n R z.2 ^ 2 ≤ R ^ 2 / p ^ 2 :=
      div_le_div₀ (sq_nonneg R) h1 (pow_pos hp0 2) h2
    have h4 : z.2 / (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2)) =
        (z.2 ^ 2 / rhoE n R z.2 ^ 2) * (1 / (z.2 * √(rhoE n R z.2 ^ 2 - p ^ 2))) := by
      field_simp [hr0.ne', (hp0.trans hρgt).ne', hrt.ne']
    have h5 : (R ^ 2 / p ^ 3) * (p / (z.2 * √(rhoE n R z.2 ^ 2 - p ^ 2))) =
        (R ^ 2 / p ^ 2) * (1 / (z.2 * √(rhoE n R z.2 ^ 2 - p ^ 2))) := by
      field_simp [hp0.ne', hr0.ne', hrt.ne']
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hstep : z.2 * |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| /
      (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2)) ≤
      (2 * M_h * R ^ 2 / p ^ 3) * f_ψ z.2 := by
    calc z.2 * |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| /
          (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2))
        = |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| *
            (z.2 / (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2))) := by ring
      _ ≤ (2 * M_h) * ((R ^ 2 / p ^ 3) * f_ψ z.2) :=
          mul_le_mul hg_sum hfrac (by positivity) (by positivity)
      _ = (2 * M_h * R ^ 2 / p ^ 3) * f_ψ z.2 := by ring
  calc z.2 * |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| /
        (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2)) * |trig z.1|
      ≤ ((2 * M_h * R ^ 2 / p ^ 3) * f_ψ z.2) * 1 :=
        mul_le_mul hstep (htrig_bd z.1) (abs_nonneg _)
          (mul_nonneg (by positivity) (div_nonneg hp0.le (mul_nonneg hr0.le hrt.le)))
    _ = (2 * M_h * R ^ 2 / p ^ 3) * f_ψ z.2 := mul_one _

private theorem outer_shell_sym2Tensor_mode_volt_bound
    {n : ℝ → ℝ} {r₀ R : ℝ} (k : ℕ) (isSin : Bool)
    {ρ' ρinv : ℝ → ℝ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {M_h B : ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hρinv_left : ∀ r ∈ Icc 0 R, ρinv (rho n r) = r)
    (hρinv_mono : StrictMonoOn ρinv (Icc 0 (rho n R)))
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hMh_nn : 0 ≤ M_h) (hB_nn : 0 ≤ B)
    (hh_c : ContinuousOn h (outerShell3D r₀ R))
    (hh_symm : ∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3), h z u w = h z w u)
    (hh_rad : ∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), h z z w = 0)
    (hX_bd : ∀ (x y : EuclideanSpace ℝ (Fin 3)) (c : AdmissibleRadialCurve R x y),
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
      y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
      radialLen n c.γ c.γ' = radialBdryDist n R x y →
      (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
      |sym2TensorXRayIntegral n h c.γ c.γ'| ≤ B)
    (hu_norm : ∀ φ : ℝ, ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ = 1)
    (hw_norm : ∀ φ : ℝ, ‖(-Real.sin φ) • e₁ + Real.cos φ • e₂‖ = 1)
    (hu_cont : Continuous (fun φ : ℝ => Real.cos φ • e₁ + Real.sin φ • e₂))
    (hw_cont : Continuous (fun φ : ℝ => (-Real.sin φ) • e₁ + Real.cos φ • e₂))
    (htrig_cont : Continuous (fun φ : ℝ =>
      if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)))
    (htrig_bd : ∀ φ : ℝ,
      |if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)| ≤ 1)
    (hg_mem : ∀ s ∈ Icc r₀ R, ∀ φ : ℝ,
      s • (Real.cos φ • e₁ + Real.sin φ • e₂) ∈ outerShell3D r₀ R)
    (hg_bd : ∀ s ∈ Icc r₀ R, ∀ φ : ℝ,
      |h (s • (Real.cos φ • e₁ + Real.sin φ • e₂))
        ((-Real.sin φ) • e₁ + Real.cos φ • e₂)
        ((-Real.sin φ) • e₁ + Real.cos φ • e₂)| ≤ M_h)
    (hg_c_φ : ∀ s ∈ Icc r₀ R, Continuous (fun φ : ℝ =>
      h (s • (Real.cos φ • e₁ + Real.sin φ • e₂))
        ((-Real.sin φ) • e₁ + Real.cos φ • e₂)
        ((-Real.sin φ) • e₁ + Real.cos φ • e₂))) :
    let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun s => ∫ φ in (0 : ℝ)..2 * π, h (s • u_e φ) (w_e φ) (w_e φ) * trig φ
    let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
    let H : ℝ → ℝ := fun u => (ρinv u) ^ 2 * mode (ρinv u) / (u ^ 2 * q u)
    ∀ p ∈ Ioo (rho n r₀) (rho n R),
      |∫ u in Ioo p (rho n R), (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u| ≤
        (π / (rho n r₀) ^ 2) * B := by
  dsimp only
  intro p hp_ioo
  have hR : 0 < R := hr₀.trans hr₀R
  have hn := hH.simple.cont
  have hanti := hH.simple.angle_strictAnti.antitoneOn
  set ε := rho n r₀
  set P := rho n R
  have hε0 : 0 < ε := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀.le, hr₀R.le⟩ hr₀; rwa [rho_zero] at this
  have hεP : ε < P := hm ⟨hr₀.le, hr₀R.le⟩ ⟨hR.le, le_rfl⟩ hr₀R
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let g : ℝ → ℝ → ℝ := fun s φ => h (s • u_e φ) (w_e φ) (w_e φ)
  let mode : ℝ → ℝ := fun s => ∫ φ in (0 : ℝ)..2 * π, g s φ * trig φ
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let H : ℝ → ℝ := fun u => (ρinv u) ^ 2 * mode (ρinv u) / (u ^ 2 * q u)
  have hp : p ∈ Ioo 0 P := ⟨hε0.trans hp_ioo.1, hp_ioo.2⟩
  have hπ : rayAngle n R p < π := ((hH.simple.exists_angle_inv hR).1 p hp).2
  obtain ⟨hrp, hρrp, hAi, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  have hr₀_lt_rp : r₀ < r_p := by
    have h1 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀.le, hr₀R.le⟩
    have h2 : ρinv p = r_p := by rw [← hρrp]; exact hρinv_left r_p ⟨hrp.1.le, hrp.2.le⟩
    rw [← h1, ← h2]
    exact hρinv_mono ⟨hε0.le, hεP.le⟩ ⟨hp.1.le, hp.2.le⟩ hp_ioo.1
  have hshell_eq :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀ =
        outerShell3D r₀ R := by
    ext z
    simp only [Metric.mem_closedBall, Metric.mem_ball, Set.mem_sdiff, dist_zero_right,
      outerShell3D, Set.mem_ofPred_eq, not_lt]
    exact and_comm
  let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  let ψ : ℝ → ℝ := fun s => ∫ t in r_p..s, f_ψ t
  have hg_per : ∀ s : ℝ, Function.Periodic (g s) (2 * π) := fun s φ => by
    simp only [g, u_e, w_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 :=
      intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
        (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hpolar_bd : ∀ φ₀ : ℝ,
      |∫ s in Ioo r_p R,
        s * (g s (φ₀ + ψ s) + g s (φ₀ - ψ s)) /
          (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))| ≤ B / p ^ 2 := by
    intro φ₀
    let u₁ := u_e φ₀
    let u₂ := w_e φ₀
    have hu₁ : ‖u₁‖ = 1 := hu_norm φ₀
    have hu₂ : ‖u₂‖ = 1 := hw_norm φ₀
    have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
      simp only [u₁, u₂, u_e, w_e, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂]
      have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
      rw [he₂₁]; ring
    obtain ⟨c, hmin, hturn_ge, -, -, hrad_eval⟩ :=
      exists_minimizing_clairaut_sym2Tensor hR hn hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂
    have hrot_u : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ = u_e (φ₀ + a) := fun a => by
      dsimp only [u₁, u₂, u_e, w_e]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    have hrot_w : ∀ a : ℝ, (-Real.sin a) • u₁ + Real.cos a • u₂ = w_e (φ₀ + a) := fun a => by
      dsimp only [u₁, u₂, u_e, w_e]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    have hnx' : R • (Real.cos (-(rayAngle n R p / 2)) • u₁ +
        Real.sin (-(rayAngle n R p / 2)) • u₂) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [hrot_u, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
        hu_norm, mul_one]
    have hny' : R • (Real.cos (rayAngle n R p / 2) • u₁ +
        Real.sin (rayAngle n R p / 2) • u₂) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [hrot_u, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
        hu_norm, mul_one]
    have hB_c := hX_bd _ _ c hnx' hny' hmin
      (fun t ht => hr₀_lt_rp.trans_le (hturn_ge t ht))
    have hev := hrad_eval r₀ hr₀ hr₀_lt_rp h
      (by rwa [hshell_eq])
      (fun z hz => hh_symm z (hshell_eq ▸ hz))
      (fun z hz => hh_rad z (hshell_eq ▸ hz))
    rw [hev, abs_mul, abs_of_pos (sq_pos_of_pos hp.1)] at hB_c
    have hcongr :
        ∫ s in Ioo r_p R,
          s * (g s (φ₀ + ψ s) + g s (φ₀ - ψ s)) /
            (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2)) =
        ∫ s in Ioo r_p R,
          s * (h (s • (Real.cos (ψ s) • u₁ + Real.sin (ψ s) • u₂))
              ((-Real.sin (ψ s)) • u₁ + Real.cos (ψ s) • u₂)
              ((-Real.sin (ψ s)) • u₁ + Real.cos (ψ s) • u₂) +
            h (s • (Real.cos (-(ψ s)) • u₁ + Real.sin (-(ψ s)) • u₂))
              ((-Real.sin (-(ψ s))) • u₁ + Real.cos (-(ψ s)) • u₂)
              ((-Real.sin (-(ψ s))) • u₁ + Real.cos (-(ψ s)) • u₂)) /
            (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      simp only [g, hrot_u, hrot_w, ← sub_eq_add_neg]
    rw [hcongr, le_div_iff₀ (sq_pos_of_pos hp.1), mul_comm]
    exact hB_c
  let μφ := volume.restrict (Ioo (0 : ℝ) (2 * π))
  let μr := volume.restrict (Ioo r_p R)
  let G2 : ℝ → ℝ → ℝ := fun φ₀ s =>
    (s * (g s (φ₀ + ψ s) + g s (φ₀ - ψ s)) /
      (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * trig φ₀
  have hG2_int : Integrable (Function.uncurry G2) (μφ.prod μr) :=
    outer_shell_sym2Tensor_fubini_integrable hR hn hm hp.1 hrp hρrp hr₀_lt_rp hMh_nn hAi hψ_cont
      hh_c hu_cont hw_cont htrig_cont htrig_bd hg_mem hg_bd
  have hswap := MeasureTheory.integral_integral_swap hG2_int
  have hLHS_bd : |∫ φ₀, ∫ s, G2 φ₀ s ∂μr ∂μφ| ≤ 2 * π * (B / p ^ 2) := by
    have hF_int : Integrable (fun φ₀ => ∫ s, G2 φ₀ s ∂μr) μφ := hG2_int.integral_prod_left
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    have hmono := MeasureTheory.integral_mono_ae hF_int.abs
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B / p ^ 2))
      (Filter.Eventually.of_forall fun φ₀ => by
        dsimp only [G2, μr]
        rw [MeasureTheory.integral_mul_const, abs_mul]
        calc |∫ s in Ioo r_p R,
              s * (g s (φ₀ + ψ s) + g s (φ₀ - ψ s)) /
                (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))| * |trig φ₀|
            ≤ (B / p ^ 2) * 1 :=
              mul_le_mul (hpolar_bd φ₀) (htrig_bd φ₀) (abs_nonneg _) (by positivity)
          _ = B / p ^ 2 := mul_one _)
    refine hmono.trans ?_
    dsimp only [μφ]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le h2pi.le,
      sub_zero]
  have hRHS_eq : ∫ s, ∫ φ₀, G2 φ₀ s ∂μφ ∂μr =
      2 * ∫ s in Ioo r_p R,
        (s * Real.cos ((k : ℝ) * ψ s) /
          (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * mode s := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hsI : s ∈ Icc r₀ R := ⟨hr₀_lt_rp.le.trans hs.1.le, hs.2.le⟩
    dsimp only [G2, μφ]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le]
    have hpull : ∫ φ₀ in (0 : ℝ)..2 * π,
        s * (g s (φ₀ + ψ s) + g s (φ₀ - ψ s)) /
          (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2)) * trig φ₀ =
        (s / (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) *
          ∫ φ₀ in (0 : ℝ)..2 * π, (g s (φ₀ + ψ s) + g s (φ₀ - ψ s)) * trig φ₀ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ₀ _ => by ring
    rw [hpull, plane_fourier_shift_combine (hg_c_φ s hsI) (hg_per s) k isSin (ψ s)]
    dsimp only [mode, trig]; ring
  have hrad_bd :
      |∫ s in Ioo r_p R,
        (s * Real.cos ((k : ℝ) * ψ s) /
          (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * mode s| ≤ (π / ε ^ 2) * B := by
    have h2bd : 2 * |∫ s in Ioo r_p R,
        (s * Real.cos ((k : ℝ) * ψ s) /
          (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * mode s| ≤ 2 * π * (B / p ^ 2) := by
      calc 2 * |∫ s in Ioo r_p R,
            (s * Real.cos ((k : ℝ) * ψ s) /
              (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * mode s|
          = |2 * ∫ s in Ioo r_p R,
              (s * Real.cos ((k : ℝ) * ψ s) /
                (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * mode s| := by
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ = |∫ φ₀, ∫ s, G2 φ₀ s ∂μr ∂μφ| := by rw [← hRHS_eq, ← hswap]
        _ ≤ 2 * π * (B / p ^ 2) := hLHS_bd
    have h1 : |∫ s in Ioo r_p R,
        (s * Real.cos ((k : ℝ) * ψ s) /
          (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * mode s| ≤ π * (B / p ^ 2) := by
      linarith
    refine h1.trans ?_
    have hdiv : B / p ^ 2 ≤ B / ε ^ 2 :=
      div_le_div_of_nonneg_left hB_nn (sq_pos_of_pos hε0)
        (pow_le_pow_left₀ hε0.le hp_ioo.1.le 2)
    have hm := mul_le_mul_of_nonneg_left hdiv pi_pos.le
    linarith [show π * (B / ε ^ 2) = π / ε ^ 2 * B by ring]
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  have hpsi_eq : ∀ s ∈ Ioo r_p R,
      (∫ t in r_p..s, p / (t * √(rhoE n R t ^ 2 - p ^ 2))) = psiKern q p (rho n s) := by
    intro s hs
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := rho n) (f' := ρ') (g := fun w => p / (q w * √(w ^ 2 - p ^ 2)))
      (a := r_p) (b := s)
      (by rw [uIcc_of_le hs.1.le]; exact hρ_cont.mono (Icc_subset_Icc hrp.1.le hs.2.le))
      (fun t ht => by
        rw [min_eq_left hs.1.le, max_eq_right hs.1.le] at ht
        exact (hρd t ⟨(hrp.1.trans ht.1).le, (ht.2.trans hs.2).le⟩).hasDerivAt
          (Icc_mem_nhds (hrp.1.trans ht.1) (ht.2.trans hs.2)))
      (fun t ht => by
        rw [min_eq_left hs.1.le, max_eq_right hs.1.le] at ht
        exact (hρ'pos t ⟨(hrp.1.trans ht.1).le, (ht.2.trans hs.2).le⟩).le)
    rw [hρrp] at hsub
    rw [psiKern, ← hsub, intervalIntegral.integral_of_le hs.1.le,
      intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have htI : t ∈ Icc 0 R := ⟨(hrp.1.trans ht.1).le, (ht.2.trans hs.2).le⟩
    simp only [Function.comp_apply, q, hρinv_left t htI, rhoE_eq htI]
    field_simp [(hρ'pos t htI).ne']
  have hsub_vol := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := rho n) (f' := ρ')
    (g := fun u => (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u)
    (a := r_p) (b := R)
    (by rw [uIcc_of_le hrp.2.le]; exact hρ_cont.mono (Icc_subset_Icc_left hrp.1.le))
    (fun s hs => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hs
      exact (hρd s ⟨(hrp.1.trans hs.1).le, hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds (hrp.1.trans hs.1) hs.2))
    (fun s hs => by
      rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hs
      exact (hρ'pos s ⟨(hrp.1.trans hs.1).le, hs.2.le⟩).le)
  rw [hρrp] at hsub_vol
  have hvol_eq :
      ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u =
      ∫ s in Ioo r_p R,
        (s * Real.cos ((k : ℝ) * ψ s) /
          (rhoE n R s ^ 2 * √(rhoE n R s ^ 2 - p ^ 2))) * mode s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2.le, ← hsub_vol,
      intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs.1
    have hsI : s ∈ Icc 0 R := ⟨hs0.le, hs.2.le⟩
    have hgt : p < rho n s := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hsI hs.1
    have hρs_pos : 0 < rho n s := hp.1.trans hgt
    have hrt : 0 < √(rho n s ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
    simp only [Function.comp_apply, H, q, hρinv_left s hsI, ← hpsi_eq s hs, rhoE_eq hsI, ψ, f_ψ]
    field_simp [hs0.ne', (hρ'pos s hsI).ne', hρs_pos.ne', hrt.ne']
  rw [hvol_eq]
  exact hrad_bd

/-- **Per-Mode Sharp `2/3`-Hölder Stability for Curved Herglotz Outer-Shell 2-Tensor X-Ray:**
for ANY `0 < r₀ < R`, `IsC2SimpleHerglotzRadial n R`, and angular mode `k : ℕ`, there exists
`C_mode > 0` (depending ONLY on `n, r₀, R, k`) such that every continuous, `M_Dh`-Lipschitz
symmetric 2-tensor `h` on `outerShell3D r₀ R` in radial gauge (`h z z w = 0`) with `‖h z‖ ≤ M_h`
and Clairaut X-ray integrals bounded by `B` on `outerShell3D r₀ R` satisfies sharp `2/3`-Hölder
stability on EVERY equatorial plane `span {e₁, e₂}` and EVERY radius `r ∈ [r₀, R]`! -/
theorem outer_shell_sym2Tensor_mode_stability_3D {n : ℝ → ℝ} {r₀ R : ℝ} (k : ℕ) (isSin : Bool)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∃ C_mode : ℝ, 0 < C_mode ∧
      ∀ (e₁ e₂ : EuclideanSpace ℝ (Fin 3))
        (h : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (M_h M_Dh B : ℝ),
        ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ B →
        ContinuousOn h (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3), h z u w = h z w u) →
        (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), h z z w = 0) →
        (∀ z ∈ outerShell3D r₀ R, ‖h z‖ ≤ M_h) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R, ‖h z₁ - h z₂‖ ≤ M_Dh * ‖z₁ - z₂‖) →
        (∀ (x y : EuclideanSpace ℝ (Fin 3)) (c : AdmissibleRadialCurve R x y),
          x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
          y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
          radialLen n c.γ c.γ' = radialBdryDist n R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
          |sym2TensorXRayIntegral n h c.γ c.γ'| ≤ B) →
        ∀ r ∈ Icc r₀ R,
          let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
          let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
          let trig : ℝ → ℝ := fun φ =>
            if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
          |∫ φ in (0 : ℝ)..2 * π, h (r • u_e φ) (w_e φ) (w_e φ) * trig φ| ≤
            C_mode * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) := by
  have hR : 0 < R := hr₀.trans hr₀R
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := hH.exists_rho_deriv_lip
  have hn := hH.simple.cont
  have hanti := hH.simple.angle_strictAnti.antitoneOn
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  set ε := rho n r₀
  set P := rho n R
  have hε0 : 0 < ε := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀.le, hr₀R.le⟩ hr₀; rwa [rho_zero] at this
  have hεP : ε < P := hm ⟨hr₀.le, hr₀R.le⟩ ⟨hR.le, le_rfl⟩ hr₀R
  have hP0 : 0 < P := hε0.trans hεP
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw => by
    have hrw_pos : 0 < ρinv w := by
      have h0 : ρinv 0 = 0 := by simpa [rho_zero] using hρinv_left 0 ⟨le_rfl, hR.le⟩
      rw [← h0]; exact hρinv_mono ⟨le_rfl, hP0.le⟩ ⟨hε0.le.trans hw.1, hw.2⟩ (hε0.trans_le hw.1)
    exact mul_pos hrw_pos (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
  have hρinv_ge_r₀ : ∀ w ∈ Icc ε P, ρinv w ∈ Icc r₀ R := fun w hw => by
    refine ⟨?_, (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1.2⟩
    have h0 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀.le, hr₀R.le⟩
    rw [← h0]; exact hρinv_mono.monotoneOn ⟨hε0.le, hεP.le⟩ ⟨hε0.le.trans hw.1, hw.2⟩ hw.1
  -- Positive bounds on `ρ'` and `q`, and Lipschitz constant `1 / c_ρ'` of `ρinv` on `[ε, P]`
  obtain ⟨r_min, hr_min, hρ'min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hR.le) hρ'c
  set c_ρ' := ρ' r_min
  have hcρ'_pos : 0 < c_ρ' := hρ'pos r_min hr_min
  have hρinv_lip : ∀ w₁ ∈ Icc ε P, ∀ w₂ ∈ Icc ε P,
      |ρinv w₁ - ρinv w₂| ≤ (1 / c_ρ') * |w₁ - w₂| := by
    intro w₁ hw₁ w₂ hw₂
    wlog hw12 : w₁ ≤ w₂ generalizing w₁ w₂
    · have h := this w₂ hw₂ w₁ hw₁ (le_of_not_ge hw12)
      rwa [abs_sub_comm w₂ w₁, abs_sub_comm (ρinv w₂)] at h
    set r₁ := ρinv w₁
    set r₂ := ρinv w₂
    have hr₁ : r₁ ∈ Icc r₀ R := hρinv_ge_r₀ w₁ hw₁
    have hr₂ : r₂ ∈ Icc r₀ R := hρinv_ge_r₀ w₂ hw₂
    have hr12 : r₁ ≤ r₂ := hρinv_mono.monotoneOn ⟨hε0.le.trans hw₁.1, hw₁.2⟩
      ⟨hε0.le.trans hw₂.1, hw₂.2⟩ hw12
    have hρ_eq1 : rho n r₁ = w₁ := (hρinv_mem w₁ ⟨hε0.le.trans hw₁.1, hw₁.2⟩).2
    have hρ_eq2 : rho n r₂ = w₂ := (hρinv_mem w₂ ⟨hε0.le.trans hw₂.1, hw₂.2⟩).2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr12
      ((continuousOn_id.mul hn).mono (Icc_subset_Icc (hr₀.le.trans hr₁.1) hr₂.2))
      (fun s hs => (hρd s ⟨hr₀.le.trans (hr₁.1.trans hs.1.le), hs.2.le.trans hr₂.2⟩).hasDerivAt
        (Icc_mem_nhds (hr₀.trans_le (hr₁.1.trans hs.1.le)) (hs.2.trans_le hr₂.2)))
      ((hρ'c.mono (Icc_subset_Icc (hr₀.le.trans hr₁.1) hr₂.2)).intervalIntegrable_of_Icc
        (μ := volume) hr12)
    have hmono := intervalIntegral.integral_mono_on hr12
      (intervalIntegrable_const (μ := volume) (c := c_ρ'))
      ((hρ'c.mono (Icc_subset_Icc (hr₀.le.trans hr₁.1) hr₂.2)).intervalIntegrable_of_Icc
        (μ := volume) hr12)
      (fun s hs => hρ'min ⟨hr₀.le.trans (hr₁.1.trans hs.1), hs.2.trans hr₂.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
    change (r₂ - r₁) * c_ρ' ≤ rho n r₂ - rho n r₁ at hmono
    rw [hρ_eq1, hρ_eq2] at hmono
    rw [abs_sub_comm r₁ r₂, abs_sub_comm w₁ w₂, abs_of_nonneg (sub_nonneg.2 hr12),
      abs_of_nonneg (sub_nonneg.2 hw12)]
    rw [one_div_mul_eq_div, le_div_iff₀ hcρ'_pos]
    linarith
  obtain ⟨w_qmin, hw_qmin, hq_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hεP.le) (hq_cont.mono (Icc_subset_Icc_left hε0.le))
  obtain ⟨w_qmax, hw_qmax, hq_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hεP.le) (hq_cont.mono (Icc_subset_Icc_left hε0.le))
  set q_min := q w_qmin
  set q_max := q w_qmax
  have hqmin_pos : 0 < q_min := hq_pos_ε w_qmin hw_qmin
  have hqmax_pos : 0 < q_max := hq_pos_ε w_qmax hw_qmax
  -- Obtain mode-`k` sharp `2/3`-Hölder constant `Ck` from `volterra_abel_cos_stability`!
  obtain ⟨Ck, hCk_pos, hVol_stab⟩ := volterra_abel_cos_stability k hε0 hεP hLq_nn
    (hq_cont.mono (Icc_subset_Icc_left hε0.le)) hq_pos_ε
    (fun w₁ hw₁ w₂ hw₂ => hq_lip w₁ ⟨hε0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε0.le.trans hw₂.1, hw₂.2⟩)
  -- Explicit geometry-only conversion factors between `H`, `mode`, and `B`
  set C_Hmax : ℝ := R ^ 2 * (2 * π) / (ε ^ 2 * q_min)
  set C_Hlip : ℝ := (2 * R / c_ρ' * (2 * π) + R ^ 2 * (2 * π) / c_ρ') / (ε ^ 2 * q_min) +
    R ^ 2 * (2 * π) * (2 * P * q_max + P ^ 2 * Lq) / (ε ^ 2 * q_min) ^ 2
  set C_B : ℝ := π / ε ^ 2
  set C_back : ℝ := P ^ 2 * q_max / r₀ ^ 2
  have hCHmax_pos : 0 < C_Hmax := by positivity
  have hCHlip_pos : 0 < C_Hlip := by positivity
  have hCB_pos : 0 < C_B := by positivity
  have hCback_pos : 0 < C_back := by positivity
  set C_L : ℝ := C_Hmax + C_Hlip
  have hCL_pos : 0 < C_L := by positivity
  set C_mode : ℝ := C_back * Ck * max (C_B ^ (2 / 3 : ℝ) * C_L ^ (1 / 3 : ℝ)) C_B
  refine ⟨C_mode, mul_pos (mul_pos hCback_pos hCk_pos)
    (lt_of_lt_of_le hCB_pos (le_max_right _ _)), ?_⟩
  intro e₁ e₂ h M_h M_Dh B he₁ he₂ he₁₂ hMh_nn hMDh_nn hB_nn hh_c hh_symm hh_rad hh_bd hh_lip hX_bd
    r hr
  dsimp only
  let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => by
    have hsq : ‖u_e φ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ φ : ℝ, ‖w_e φ‖ = 1 := fun φ => by
    have hsq : ‖w_e φ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs, abs_neg]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hu_cont : Continuous u_e :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hw_cont : Continuous w_e :=
    (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have htrig_bd : ∀ φ : ℝ, |trig φ| ≤ 1 := fun φ => by
    unfold trig; split_ifs
    · exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
  let g : ℝ → ℝ → ℝ := fun s φ => h (s • u_e φ) (w_e φ) (w_e φ)
  let mode : ℝ → ℝ := fun s => ∫ φ in (0 : ℝ)..2 * π, g s φ * trig φ
  have hg_mem : ∀ s ∈ Icc r₀ R, ∀ φ : ℝ, s • u_e φ ∈ outerShell3D r₀ R := fun s hs φ => by
    have hnrm : ‖s • u_e φ‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (hr₀.le.trans hs.1), hu_norm, mul_one]
    exact ⟨by rw [hnrm]; exact hs.1, by rw [hnrm]; exact hs.2⟩
  have hg_bd : ∀ s ∈ Icc r₀ R, ∀ φ : ℝ, |g s φ| ≤ M_h := fun s hs φ => by
    have h1 := ContinuousLinearMap.le_opNorm₂ (h (s • u_e φ)) (w_e φ) (w_e φ)
    rw [Real.norm_eq_abs, hw_norm φ, mul_one, mul_one] at h1
    exact h1.trans (hh_bd _ (hg_mem s hs φ))
  have hg_lip : ∀ s₁ ∈ Icc r₀ R, ∀ s₂ ∈ Icc r₀ R, ∀ φ : ℝ,
      |g s₁ φ - g s₂ φ| ≤ M_Dh * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ φ => by
    have hsub : g s₁ φ - g s₂ φ = (h (s₁ • u_e φ) - h (s₂ • u_e φ)) (w_e φ) (w_e φ) := by
      simp [g, sub_apply]
    rw [hsub]
    have h1 := ContinuousLinearMap.le_opNorm₂ (h (s₁ • u_e φ) - h (s₂ • u_e φ)) (w_e φ) (w_e φ)
    rw [Real.norm_eq_abs, hw_norm φ, mul_one, mul_one] at h1
    have h2 := hh_lip _ (hg_mem s₁ hs₁ φ) _ (hg_mem s₂ hs₂ φ)
    have h3 : ‖s₁ • u_e φ - s₂ • u_e φ‖ = |s₁ - s₂| := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    rw [h3] at h2
    exact h1.trans h2
  have hg_c_φ : ∀ s ∈ Icc r₀ R, Continuous (g s) := fun s hs => by
    have hray : Continuous (fun φ : ℝ => s • u_e φ) := (continuous_const_smul s).comp hu_cont
    have hh_s : Continuous (fun φ => h (s • u_e φ)) := hh_c.comp_continuous hray (hg_mem s hs)
    exact (hh_s.clm_apply hw_cont).clm_apply hw_cont
  have hmode_bd : ∀ s ∈ Icc r₀ R, |mode s| ≤ 2 * π * M_h := fun s hs => by
    dsimp only [mode]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans ?_
    have hprod_c : Continuous (fun φ => g s φ * trig φ) := (hg_c_φ s hs).mul htrig_cont
    have hm := intervalIntegral.integral_mono_on h2pi.le
      (hprod_c.abs.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := M_h)) fun φ _ => by
        rw [abs_mul]
        calc |g s φ| * |trig φ| ≤ M_h * 1 :=
              mul_le_mul (hg_bd s hs φ) (htrig_bd φ) (abs_nonneg _) hMh_nn
          _ = M_h := mul_one _
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hmode_lip : ∀ s₁ ∈ Icc r₀ R, ∀ s₂ ∈ Icc r₀ R,
      |mode s₁ - mode s₂| ≤ (2 * π * M_Dh) * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ => by
    dsimp only [mode]
    have hc1 : Continuous (fun φ => g s₁ φ * trig φ) := (hg_c_φ s₁ hs₁).mul htrig_cont
    have hc2 : Continuous (fun φ => g s₂ φ * trig φ) := (hg_c_φ s₂ hs₂).mul htrig_cont
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans ?_
    have hdiff_c : Continuous (fun φ => g s₁ φ * trig φ - g s₂ φ * trig φ) := hc1.sub hc2
    have hm := intervalIntegral.integral_mono_on h2pi.le
      (hdiff_c.abs.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := M_Dh * |s₁ - s₂|)) fun φ _ => by
        have hfac : g s₁ φ * trig φ - g s₂ φ * trig φ = (g s₁ φ - g s₂ φ) * trig φ := by ring
        rw [hfac, abs_mul]
        calc |g s₁ φ - g s₂ φ| * |trig φ| ≤ (M_Dh * |s₁ - s₂|) * 1 :=
              mul_le_mul (hg_lip s₁ hs₁ s₂ hs₂ φ) (htrig_bd φ) (abs_nonneg _) (by positivity)
          _ = M_Dh * |s₁ - s₂| := mul_one _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    linarith
  have hmode_cont : ContinuousOn mode (Icc r₀ R) := by
    refine Metric.continuousOn_iff.2 fun s₁ hs₁ η hη =>
      ⟨η / (2 * π * M_Dh + 1), div_pos hη (by positivity), fun s₂ hs₂ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |mode s₂ - mode s₁| ≤ (2 * π * M_Dh) * |s₂ - s₁| := hmode_lip s₂ hs₂ s₁ hs₁
      _ ≤ (2 * π * M_Dh) * (η / (2 * π * M_Dh + 1)) :=
          mul_le_mul_of_nonneg_left hdist.le (by positivity)
      _ < (2 * π * M_Dh + 1) * (η / (2 * π * M_Dh + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hη (by positivity))
      _ = η := mul_div_cancel₀ η (by positivity)
  -- Define `H(u) = (ρinv u)² * mode (ρinv u) / (u² * q u)` on `[ε, P]`
  let H : ℝ → ℝ := fun u => (ρinv u) ^ 2 * mode (ρinv u) / (u ^ 2 * q u)
  have hH_cont : ContinuousOn H (Icc ε P) :=
    (((hρinv_cont.mono (Icc_subset_Icc_left hε0.le)).pow 2).mul
      (hmode_cont.comp (hρinv_cont.mono (Icc_subset_Icc_left hε0.le)) hρinv_ge_r₀)).div
      ((continuousOn_id.pow 2).mul (hq_cont.mono (Icc_subset_Icc_left hε0.le)))
      fun w hw => mul_ne_zero (pow_ne_zero 2 (hε0.trans_le hw.1).ne') (hq_pos_ε w hw).ne'
  have hH_bd : ∀ u ∈ Icc ε P, |H u| ≤ C_Hmax * M_h := fun u hu => by
    dsimp only [H, C_Hmax]
    have hu_pos : 0 < u := hε0.trans_le hu.1
    have hr_mem := hρinv_ge_r₀ u hu
    have hden_pos : 0 < u ^ 2 * q u := mul_pos (sq_pos_of_pos hu_pos) (hq_pos_ε u hu)
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hden_pos]
    have hnum : (ρinv u) ^ 2 * |mode (ρinv u)| ≤ R ^ 2 * (2 * π * M_h) :=
      mul_le_mul (pow_le_pow_left₀ (hr₀.le.trans hr_mem.1) hr_mem.2 2)
        (hmode_bd _ hr_mem) (abs_nonneg _) (sq_nonneg R)
    have hden_ge : ε ^ 2 * q_min ≤ u ^ 2 * q u :=
      mul_le_mul (pow_le_pow_left₀ hε0.le hu.1 2) (hq_min hu) hqmin_pos.le (sq_nonneg u)
    calc (ρinv u) ^ 2 * |mode (ρinv u)| / (u ^ 2 * q u)
        ≤ R ^ 2 * (2 * π * M_h) / (ε ^ 2 * q_min) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = R ^ 2 * (2 * π) / (ε ^ 2 * q_min) * M_h := by ring
  have hH_lip : ∀ u₁ ∈ Icc ε P, ∀ u₂ ∈ Icc ε P,
      |H u₁ - H u₂| ≤ C_Hlip * (M_h + M_Dh) * |u₁ - u₂| :=
    outer_shell_sym2Tensor_H_lipschitz hr₀ hε0 hcρ'_pos hqmin_pos hLq_nn hMh_nn hMDh_nn
      hρinv_ge_r₀ hρinv_lip hq_pos_ε (fun w hw => hq_min hw) (fun w hw => hq_max hw)
      (fun w₁ hw₁ w₂ hw₂ => hq_lip w₁ ⟨hε0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε0.le.trans hw₂.1, hw₂.2⟩)
      hmode_bd hmode_lip
  -- Bound the inhomogeneous Volterra–Abel data `|∫_p^P (cos(k Ψ) / √(u² - p²)) H(u) du| ≤ C_B * B`
  have hVolt_bd : ∀ p ∈ Ioo ε P,
      |∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u| ≤
        C_B * B :=
    outer_shell_sym2Tensor_mode_volt_bound k isSin hr₀ hr₀R hH hρd hρ'c hρ'pos hm
      hρinv_left hρinv_mono he₁ he₂ he₁₂ hMh_nn hB_nn hh_c hh_symm hh_rad hX_bd
      hu_norm hw_norm hu_cont hw_cont htrig_cont htrig_bd hg_mem hg_bd hg_c_φ
  -- Apply `volterra_abel_cos_stability` at `s = rho n r ∈ Icc ε P` and convert back to `|mode r|`!
  have hs_mem : rho n r ∈ Icc ε P :=
    ⟨hm.monotoneOn ⟨hr₀.le, hr₀R.le⟩ ⟨hr₀.le.trans hr.1, hr.2⟩ hr.1,
     hm.monotoneOn ⟨hr₀.le.trans hr.1, hr.2⟩ ⟨hR.le, le_rfl⟩ hr.2⟩
  have hH_s := hVol_stab H (C_Hmax * M_h) (C_Hlip * (M_h + M_Dh)) (C_B * B)
    (by positivity) (by positivity) (by positivity) hH_cont hH_bd hH_lip hVolt_bd (rho n r) hs_mem
  have hr_pos : 0 < r := hr₀.trans_le hr.1
  have hr_in : r ∈ Icc 0 R := ⟨hr_pos.le, hr.2⟩
  have hρr_pos : 0 < rho n r := hε0.trans_le hs_mem.1
  have hqr_pos : 0 < q (rho n r) := hq_pos_ε (rho n r) hs_mem
  have hmode_eq : mode r = H (rho n r) * ((rho n r) ^ 2 * q (rho n r) / r ^ 2) := by
    dsimp only [H]
    rw [hρinv_left r hr_in]
    field_simp [hr_pos.ne', hρr_pos.ne', hqr_pos.ne']
  have hfac_le : (rho n r) ^ 2 * q (rho n r) / r ^ 2 ≤ C_back := by
    dsimp only [C_back]
    have hnum : (rho n r) ^ 2 * q (rho n r) ≤ P ^ 2 * q_max :=
      mul_le_mul (pow_le_pow_left₀ hρr_pos.le hs_mem.2 2) (hq_max hs_mem) hqr_pos.le (sq_nonneg P)
    have hden : r₀ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₀.le hr.1 2
    exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr₀) hden
  have hmode_le_H : |mode r| ≤ C_back * |H (rho n r)| := by
    rw [hmode_eq, abs_mul, abs_of_pos (by positivity : 0 < (rho n r) ^ 2 * q (rho n r) / r ^ 2)]
    linarith [mul_le_mul_of_nonneg_left hfac_le (abs_nonneg (H (rho n r)))]
  have hsum_L : C_Hmax * M_h + C_Hlip * (M_h + M_Dh) ≤ C_L * (M_h + M_Dh) := by
    dsimp only [C_L]; nlinarith [hCHmax_pos, hMDh_nn]
  have hrpow1 : (C_B * B) ^ (2 / 3 : ℝ) * (C_Hmax * M_h + C_Hlip * (M_h + M_Dh)) ^ (1 / 3 : ℝ) ≤
      (C_B ^ (2 / 3 : ℝ) * C_L ^ (1 / 3 : ℝ)) *
        (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ)) := by
    rw [mul_rpow hCB_pos.le hB_nn]
    have h1 : (C_Hmax * M_h + C_Hlip * (M_h + M_Dh)) ^ (1 / 3 : ℝ) ≤
        (C_L * (M_h + M_Dh)) ^ (1 / 3 : ℝ) :=
      rpow_le_rpow (by positivity) hsum_L (by norm_num)
    rw [mul_rpow hCL_pos.le (add_nonneg hMh_nn hMDh_nn)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (rpow_nonneg hCB_pos.le (2 / 3 : ℝ)) (rpow_nonneg hB_nn (2 / 3 : ℝ)))
    linarith
  have hcomb_M : (C_B * B) ^ (2 / 3 : ℝ) * (C_Hmax * M_h + C_Hlip * (M_h + M_Dh)) ^ (1 / 3 : ℝ) +
      C_B * B ≤ max (C_B ^ (2 / 3 : ℝ) * C_L ^ (1 / 3 : ℝ)) C_B *
        (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) := by
    have hnn1 : 0 ≤ B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) :=
      mul_nonneg (rpow_nonneg hB_nn _) (rpow_nonneg (add_nonneg hMh_nn hMDh_nn) _)
    have hm1 := mul_le_mul_of_nonneg_right
      (le_max_left (C_B ^ (2 / 3 : ℝ) * C_L ^ (1 / 3 : ℝ)) C_B) hnn1
    have hm2 := mul_le_mul_of_nonneg_right
      (le_max_right (C_B ^ (2 / 3 : ℝ) * C_L ^ (1 / 3 : ℝ)) C_B) hB_nn
    linarith
  have hfinal := hmode_le_H.trans
    (mul_le_mul_of_nonneg_left (hH_s.trans (mul_le_mul_of_nonneg_left hcomb_M hCk_pos.le))
      hCback_pos.le)
  dsimp only [C_mode]
  linarith

/-- **3-Phase & 2-Phase Azimuthal Monodromy Annihilation (`Spin-0` Conformal vs `Spin-2` Shear
Ablation on `S²_r`):** for ANY symmetric bilinear map `B` and orthonormal tangent vectors `e₁, e₂`,
evaluating `B` on the rotated tangent direction `e_α(α) = cos α • e₁ + sin α • e₂` splits exactly
into spin-0 conformal trace plus spin-2 trace-free shear. Averaging over 3 phases
`{α, α + 2π/3, α + 4π/3}` or 2 phases `{α, α + π/2}` annihilates all anisotropic shear with
**exact zero residue**, while the `90°` difference ablates the conformal background with exact zero
residue, obeying exact Parseval energy conservation. -/
theorem spin0_spin2_azimuthal_ablation_3D {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {e₁ e₂ : V}
    (hsymm : ∀ u w : V, B u w = B w u) (α : ℝ) :
    let e_α : ℝ → V := fun θ => Real.cos θ • e₁ + Real.sin θ • e₂
    let tr₀ : ℝ := (B e₁ e₁ + B e₂ e₂) / 2
    let sh₁ : ℝ := (B e₁ e₁ - B e₂ e₂) / 2
    let sh₂ : ℝ := B e₁ e₂
    B (e_α α) (e_α α) = tr₀ + sh₁ * Real.cos (2 * α) + sh₂ * Real.sin (2 * α) ∧
    (B (e_α α) (e_α α) + B (e_α (α + 2 * π / 3)) (e_α (α + 2 * π / 3)) +
      B (e_α (α + 4 * π / 3)) (e_α (α + 4 * π / 3))) / 3 = tr₀ ∧
    (B (e_α α) (e_α α) + B (e_α (α + π / 2)) (e_α (α + π / 2))) / 2 = tr₀ ∧
    (B (e_α α) (e_α α) - B (e_α (α + π / 2)) (e_α (α + π / 2))) / 2 =
      sh₁ * Real.cos (2 * α) + sh₂ * Real.sin (2 * α) ∧
    tr₀ ^ 2 + sh₁ ^ 2 + sh₂ ^ 2 = (B e₁ e₁ ^ 2 + B e₂ e₂ ^ 2) / 2 + (B e₁ e₂) ^ 2 := by
  dsimp only
  have hdec : ∀ θ : ℝ,
      B (Real.cos θ • e₁ + Real.sin θ • e₂) (Real.cos θ • e₁ + Real.sin θ • e₂) =
        (B e₁ e₁ + B e₂ e₂) / 2 + ((B e₁ e₁ - B e₂ e₂) / 2) * Real.cos (2 * θ) +
          B e₁ e₂ * Real.sin (2 * θ) := fun θ => by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm e₂ e₁]
    have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hpy : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [hc2, hs2]
    linear_combination ((B e₁ e₁ + B e₂ e₂) / 2) * hpy
  have hcos23 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hcos3 : Real.cos (2 * α) + Real.cos (2 * (α + 2 * π / 3)) +
      Real.cos (2 * (α + 4 * π / 3)) = 0 := by
    have h1 : 2 * (α + 2 * π / 3) = (2 * α + 2 * π) - 2 * π / 3 := by ring
    have h2 : 2 * (α + 4 * π / 3) = (2 * α + 2 * π) + 2 * π / 3 := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add (2 * α + 2 * π), Real.cos_add_two_pi,
      Real.sin_add_two_pi, hcos23]
    ring
  have hsin3 : Real.sin (2 * α) + Real.sin (2 * (α + 2 * π / 3)) +
      Real.sin (2 * (α + 4 * π / 3)) = 0 := by
    have h1 : 2 * (α + 2 * π / 3) = (2 * α + 2 * π) - 2 * π / 3 := by ring
    have h2 : 2 * (α + 4 * π / 3) = (2 * α + 2 * π) + 2 * π / 3 := by ring
    rw [h1, h2, Real.sin_sub, Real.sin_add (2 * α + 2 * π), Real.cos_add_two_pi,
      Real.sin_add_two_pi, hcos23]
    ring
  have hcos2 : Real.cos (2 * (α + π / 2)) = -Real.cos (2 * α) := by
    rw [show 2 * (α + π / 2) = 2 * α + π by ring, Real.cos_add_pi]
  have hsin2 : Real.sin (2 * (α + π / 2)) = -Real.sin (2 * α) := by
    rw [show 2 * (α + π / 2) = 2 * α + π by ring, Real.sin_add_pi]
  refine ⟨hdec α, ?_, ?_, ?_, by ring⟩
  · rw [hdec α, hdec (α + 2 * π / 3), hdec (α + 4 * π / 3)]
    linear_combination ((B e₁ e₁ - B e₂ e₂) / 6) * hcos3 + (B e₁ e₂ / 3) * hsin3
  · rw [hdec α, hdec (α + π / 2), hcos2, hsin2]; ring
  · rw [hdec α, hdec (α + π / 2), hcos2, hsin2]; ring

/-- **Uniform `C⁰` Sharp `2/3`-Hölder Outer-Shell 2-Tensor Stability (`NC-3` Bandlimited + Tail
Form):** for ANY `0 < r₀ < R`, `IsC2SimpleHerglotzRadial n R`, and angular cutoff `K : ℕ`, there
exists `C_K > 0` (depending ONLY on `n, r₀, R, K`) such that every continuous, `M_Dh`-Lipschitz
radial-gauged symmetric 2-tensor `h` on `outerShell3D r₀ R` with `‖h z‖ ≤ M_h`, Fourier truncation
tail `≤ E_tail` at degree `K`, and shell Clairaut X-ray integrals `≤ B` satisfies
`∀ z ∈ outerShell3D r₀ R, ‖h z‖ ≤ C_K * (B^{2/3} * (M_h + M_Dh)^{1/3} + B) + E_tail`!
Setting `E_tail = 0` recovers exact finite-bandlimited sharp `2/3`-Hölder stability. -/
theorem outer_shell_sym2Tensor_bandlimited_stability_3D {n : ℝ → ℝ} {r₀ R : ℝ} (K : ℕ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (h : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (M_h M_Dh B E_tail : ℝ),
        0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ B → 0 ≤ E_tail →
        ContinuousOn h (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3), h z u w = h z w u) →
        (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), h z z w = 0) →
        (∀ z ∈ outerShell3D r₀ R, ‖h z‖ ≤ M_h) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R, ‖h z₁ - h z₂‖ ≤ M_Dh * ‖z₁ - z₂‖) →
        (∀ (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
          ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → r ∈ Icc r₀ R →
          let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
          let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
          |h (r • e₁) e₂ e₂ -
            ((1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, h (r • u_e θ) (w_e θ) (w_e θ)) +
             ∑ k ∈ Finset.Icc 1 K,
               (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
                 h (r • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ)))| ≤ E_tail) →
        (∀ (x y : EuclideanSpace ℝ (Fin 3)) (c : AdmissibleRadialCurve R x y),
          x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
          y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
          radialLen n c.γ c.γ' = radialBdryDist n R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
          |sym2TensorXRayIntegral n h c.γ c.γ'| ≤ B) →
        ∀ z ∈ outerShell3D r₀ R,
          ‖h z‖ ≤ C_K * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) + E_tail := by
  choose C_mode hC_pos hC_bd using fun k : ℕ =>
    outer_shell_sym2Tensor_mode_stability_3D k false hr₀ hr₀R hH
  set C_K : ℝ := (1 / (2 * π)) * C_mode 0 + ∑ k ∈ Finset.Icc 1 K, (1 / π) * C_mode k
  have hCK_pos : 0 < C_K := by
    have h0 : 0 < (1 / (2 * π)) * C_mode 0 := mul_pos (by positivity) (hC_pos 0)
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 K, (1 / π) * C_mode k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hC_pos k).le
    linarith
  refine ⟨C_K, hCK_pos, fun h M_h M_Dh B E_tail hMh hMDh hB hEt hh_c hh_symm hh_rad hh_bd hh_lip
    htail hX_bd z hz => ?_⟩
  set M_out : ℝ := C_K * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) + E_tail
  have hF_nn : 0 ≤ B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B :=
    add_nonneg (mul_nonneg (rpow_nonneg hB _) (rpow_nonneg (add_nonneg hMh hMDh) _)) hB
  have hMout_nn : 0 ≤ M_out := add_nonneg (mul_nonneg hCK_pos.le hF_nn) hEt
  have hz_pos : 0 < ‖z‖ := hr₀.trans_le hz.1
  have hz_ne : z ≠ 0 := norm_pos_iff.1 hz_pos
  refine radial_gauge_sym2_opNorm_le_tan hz_ne hMout_nn (hh_symm z hz) (hh_rad z hz) ?_
  intro v hv1 hvz
  let e₁ : EuclideanSpace ℝ (Fin 3) := ‖z‖⁻¹ • z
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hz_pos).le, inv_mul_cancel₀ hz_pos.ne']
  have he₁₂ : inner ℝ e₁ v = 0 := by
    simp only [e₁, inner_smul_left, conj_trivial, real_inner_comm v z, hvz, mul_zero]
  have hz_eq : ‖z‖ • e₁ = z := by simp only [e₁, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
  have ht := htail e₁ v ‖z‖ he₁ hv1 he₁₂ hz
  dsimp only at ht
  rw [hz_eq] at ht
  let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • v
  let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • v
  have h0_bd : |(1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, h (‖z‖ • u_e θ) (w_e θ) (w_e θ))| ≤
      (1 / (2 * π)) * C_mode 0 * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) := by
    have hm0 := hC_bd 0 e₁ v h M_h M_Dh B he₁ hv1 he₁₂ hMh hMDh hB hh_c hh_symm hh_rad hh_bd
      hh_lip hX_bd ‖z‖ hz
    dsimp only at hm0
    simp only [Bool.false_eq_true, ↓reduceIte, CharP.cast_eq_zero, zero_mul, Real.cos_zero,
      mul_one] at hm0
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)), mul_assoc]
    exact mul_le_mul_of_nonneg_left hm0 (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
  have hk_bd : ∀ k ∈ Finset.Icc 1 K,
      |(1 / π) * (∫ θ in (0 : ℝ)..2 * π,
          h (‖z‖ • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ))| ≤
        (1 / π) * C_mode k * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) := by
    intro k _
    have hmk := hC_bd k e₁ v h M_h M_Dh B he₁ hv1 he₁₂ hMh hMDh hB hh_c hh_symm hh_rad hh_bd
      hh_lip hX_bd ‖z‖ hz
    dsimp only at hmk
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π), mul_assoc]
    exact mul_le_mul_of_nonneg_left hmk (by positivity : (0 : ℝ) ≤ 1 / π)
  have hsum_bd : |∑ k ∈ Finset.Icc 1 K,
      (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
        h (‖z‖ • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ))| ≤
      (∑ k ∈ Finset.Icc 1 K, (1 / π) * C_mode k) *
        (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hk_bd
  have htri : |h z v v| ≤
      |h z v v - ((1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, h (‖z‖ • u_e θ) (w_e θ) (w_e θ)) +
        ∑ k ∈ Finset.Icc 1 K, (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
          h (‖z‖ • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ)))| +
      |(1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, h (‖z‖ • u_e θ) (w_e θ) (w_e θ))| +
      |∑ k ∈ Finset.Icc 1 K, (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
        h (‖z‖ • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ))| := by
    set S0 := (1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, h (‖z‖ • u_e θ) (w_e θ) (w_e θ))
    set S1 := ∑ k ∈ Finset.Icc 1 K, (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
      h (‖z‖ • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ))
    have h1 := abs_add_le (h z v v - (S0 + S1)) (S0 + S1)
    rw [sub_add_cancel] at h1
    have h2 := abs_add_le S0 S1
    linarith
  dsimp only [M_out, C_K]
  linarith

/-! ## Section 4: Super-Linear `10/9` Contraction, Infinite-Mode Cutoff & Track NC Fusion -/

/-- **Algebraic `10/9` Super-Linear Contraction from `2/3`-Hölder Stability + `C³` Interpolation:**
combining quadratic pseudolinearization `B ≤ C_Q (M_h + M_Dh)²`, sharp `2/3`-Hölder stability
`M_h ≤ C_stab (B^{2/3} (M_h + M_Dh)^{1/3} + B)`, and `C³` Landau–Kolmogorov interpolation
`M_Dh ≤ C_LK M_h^{2/3} M_3^{1/3}` yields `M_h ≤ C_tot * M_h^{10/9}`, so explicit smallness of
`M_h` forces **`M_h = 0`**! -/
theorem holder_contraction_eq_zero_of_c3_interp
    {M_h M_Dh B M_3 C_Q C_stab C_LK : ℝ}
    (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh) (hB_nn : 0 ≤ B) (hM3_nn : 0 ≤ M_3)
    (hCQ_pos : 0 < C_Q) (hCstab_pos : 0 < C_stab) (hCLK_nn : 0 ≤ C_LK)
    (hB : B ≤ C_Q * (M_h + M_Dh) ^ 2)
    (hStab : M_h ≤ C_stab * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B))
    (hLK : M_Dh ≤ C_LK * M_h ^ (2 / 3 : ℝ) * M_3 ^ (1 / 3 : ℝ))
    (hsmall :
      let S := M_h ^ (1 / 3 : ℝ) + C_LK * M_3 ^ (1 / 3 : ℝ)
      C_stab * (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ)) *
        M_h ^ (1 / 9 : ℝ) < 1) :
    M_h = 0 := by
  dsimp only at hsmall
  by_contra hne
  have hMh_pos : 0 < M_h := lt_of_le_of_ne hMh_nn (Ne.symm hne)
  set S : ℝ := M_h ^ (1 / 3 : ℝ) + C_LK * M_3 ^ (1 / 3 : ℝ)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (rpow_pos_of_pos hMh_pos _)
      (le_add_of_nonneg_right (mul_nonneg hCLK_nn (rpow_nonneg hM3_nn _)))
  have hM_sum : M_h + M_Dh ≤ S * M_h ^ (2 / 3 : ℝ) := by
    have hMh_split : M_h = M_h ^ (1 / 3 : ℝ) * M_h ^ (2 / 3 : ℝ) := by
      rw [← rpow_add hMh_pos]; norm_num
    dsimp only [S]
    linarith [hLK, hMh_split]
  have hM_nn : 0 ≤ M_h + M_Dh := add_nonneg hMh_nn hMDh_nn
  have hB_le : B ≤ C_Q * S ^ 2 * M_h ^ (4 / 3 : ℝ) := by
    have hsq : (M_h + M_Dh) ^ 2 ≤ S ^ 2 * M_h ^ (4 / 3 : ℝ) := by
      have h1 : (M_h + M_Dh) ^ 2 ≤ (S * M_h ^ (2 / 3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hM_nn hM_sum 2
      have h2 : (M_h ^ (2 / 3 : ℝ)) ^ 2 = M_h ^ (4 / 3 : ℝ) := by
        rw [← rpow_natCast (M_h ^ (2 / 3 : ℝ)) 2, ← rpow_mul hMh_pos.le]; norm_num
      rw [mul_pow, h2] at h1; exact h1
    exact hB.trans (by
      have := mul_le_mul_of_nonneg_left hsq hCQ_pos.le
      linarith [show C_Q * (S ^ 2 * M_h ^ (4 / 3 : ℝ)) = C_Q * S ^ 2 * M_h ^ (4 / 3 : ℝ) by ring])
  have hterm1 : B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) ≤
      C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) * M_h ^ (10 / 9 : ℝ) := by
    have hB_p : B ^ (2 / 3 : ℝ) ≤
        C_Q ^ (2 / 3 : ℝ) * S ^ (4 / 3 : ℝ) * M_h ^ (8 / 9 : ℝ) := by
      have h1 := rpow_le_rpow hB_nn hB_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [mul_rpow (mul_nonneg hCQ_pos.le (sq_nonneg S)) (rpow_nonneg hMh_pos.le _),
        mul_rpow hCQ_pos.le (sq_nonneg S), ← rpow_natCast S 2, ← rpow_mul hS_pos.le,
        ← rpow_mul hMh_pos.le] at h1
      norm_num at h1
      exact h1
    have hM_p : (M_h + M_Dh) ^ (1 / 3 : ℝ) ≤ S ^ (1 / 3 : ℝ) * M_h ^ (2 / 9 : ℝ) := by
      have h1 := rpow_le_rpow hM_nn hM_sum (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [mul_rpow hS_pos.le (rpow_nonneg hMh_pos.le _), ← rpow_mul hMh_pos.le] at h1
      norm_num at h1
      exact h1
    have hm := mul_le_mul hB_p hM_p (rpow_nonneg hM_nn _) (by positivity)
    have hSp : S ^ (4 / 3 : ℝ) * S ^ (1 / 3 : ℝ) = S ^ (5 / 3 : ℝ) := by
      rw [← rpow_add hS_pos]; norm_num
    have hMp : M_h ^ (8 / 9 : ℝ) * M_h ^ (2 / 9 : ℝ) = M_h ^ (10 / 9 : ℝ) := by
      rw [← rpow_add hMh_pos]; norm_num
    calc B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ)
        ≤ C_Q ^ (2 / 3 : ℝ) * S ^ (4 / 3 : ℝ) * M_h ^ (8 / 9 : ℝ) *
            (S ^ (1 / 3 : ℝ) * M_h ^ (2 / 9 : ℝ)) := hm
      _ = C_Q ^ (2 / 3 : ℝ) * (S ^ (4 / 3 : ℝ) * S ^ (1 / 3 : ℝ)) *
            (M_h ^ (8 / 9 : ℝ) * M_h ^ (2 / 9 : ℝ)) := by ring
      _ = C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) * M_h ^ (10 / 9 : ℝ) := by rw [hSp, hMp]
  have hterm2 : B ≤ C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ) := by
    have hMp : M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ) = M_h ^ (4 / 3 : ℝ) := by
      rw [← rpow_add hMh_pos]; norm_num
    calc B ≤ C_Q * S ^ 2 * M_h ^ (4 / 3 : ℝ) := hB_le
      _ = C_Q * S ^ 2 * (M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ)) := by rw [hMp]
      _ = C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ) := by ring
  have h109 : M_h ^ (10 / 9 : ℝ) = M_h ^ (1 / 9 : ℝ) * M_h := by
    rw [show M_h ^ (1 / 9 : ℝ) * M_h = M_h ^ (1 / 9 : ℝ) * M_h ^ (1 : ℝ) by rw [rpow_one],
      ← rpow_add hMh_pos]
    norm_num
  have hbound : M_h ≤
      (C_stab * (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ)) *
        M_h ^ (1 / 9 : ℝ)) * M_h := by
    have h1 := hStab.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCstab_pos.le)
    rw [show C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) * M_h ^ (10 / 9 : ℝ) +
          C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ) =
        (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ)) *
          M_h ^ (10 / 9 : ℝ) by ring, h109] at h1
    linarith
  nlinarith

/-- **Infinite-Mode Exponential-Cutoff Contraction (Collatz `#1067`-Inspired Analytic Strip
Rigidity):** if an infinite-mode tensor satisfies `M_h ≤ C₀ e^{λ K} (B^{2/3} (M_h + M_Dh)^{1/3} + B)
+ M_A e^{-α K}` for EVERY cutoff `K : ℕ` with exponential angular decay rate `α > 9 λ` (which
holds automatically for any fixed analyticity radius `α > 0` on a thin outer shell where `λ → 0`!),
then optimizing `K` gives explicit Hölder exponent `10 α / (9 (α + λ)) > 1`, so smallness forces
**`M_h = 0`** with **ZERO finite bandlimit assumption**! -/
theorem holder_infinite_mode_contraction_eq_zero
    {M_h M_Dh B M_3 M_A C₀ lam α C_Q C_LK : ℝ}
    (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh) (hB_nn : 0 ≤ B) (hM3_nn : 0 ≤ M_3)
    (hMA_pos : 0 < M_A) (hC₀_pos : 0 < C₀) (hlam_pos : 0 < lam) (hα_gt : 9 * lam < α)
    (hCQ_pos : 0 < C_Q) (hCLK_nn : 0 ≤ C_LK)
    (hB : B ≤ C_Q * (M_h + M_Dh) ^ 2)
    (hLK : M_Dh ≤ C_LK * M_h ^ (2 / 3 : ℝ) * M_3 ^ (1 / 3 : ℝ))
    (hInfStab : ∀ K : ℕ,
      M_h ≤ C₀ * Real.exp (lam * (K : ℝ)) *
        (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) + M_A * Real.exp (-α * (K : ℝ)))
    (hsmall :
      let S := M_h ^ (1 / 3 : ℝ) + C_LK * M_3 ^ (1 / 3 : ℝ)
      let C_E := C₀ * (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ))
      let θ := α / (α + lam)
      C_E * M_h ^ (10 / 9 : ℝ) < M_A ∧
      (1 + Real.exp α) * M_A ^ (lam / (α + lam)) * C_E ^ θ *
        M_h ^ ((α - 9 * lam) / (9 * (α + lam))) < 1) :
    M_h = 0 := by
  dsimp only at hsmall
  by_contra hne
  have hMh_pos : 0 < M_h := lt_of_le_of_ne hMh_nn (Ne.symm hne)
  have hα_pos : 0 < α := by linarith
  have hden_pos : 0 < α + lam := by linarith
  set S : ℝ := M_h ^ (1 / 3 : ℝ) + C_LK * M_3 ^ (1 / 3 : ℝ)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (rpow_pos_of_pos hMh_pos _)
      (le_add_of_nonneg_right (mul_nonneg hCLK_nn (rpow_nonneg hM3_nn _)))
  set C_E : ℝ := C₀ * (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ))
  have hCE_pos : 0 < C_E := by positivity
  set E : ℝ := C₀ * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B)
  have hE_le : E ≤ C_E * M_h ^ (10 / 9 : ℝ) := by
    have hM_sum : M_h + M_Dh ≤ S * M_h ^ (2 / 3 : ℝ) := by
      have hMh_split : M_h = M_h ^ (1 / 3 : ℝ) * M_h ^ (2 / 3 : ℝ) := by
        rw [← rpow_add hMh_pos]; norm_num
      dsimp only [S]; linarith [hLK, hMh_split]
    have hM_nn : 0 ≤ M_h + M_Dh := add_nonneg hMh_nn hMDh_nn
    have hB_le : B ≤ C_Q * S ^ 2 * M_h ^ (4 / 3 : ℝ) := by
      have h1 : (M_h + M_Dh) ^ 2 ≤ (S * M_h ^ (2 / 3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hM_nn hM_sum 2
      have h2 : (M_h ^ (2 / 3 : ℝ)) ^ 2 = M_h ^ (4 / 3 : ℝ) := by
        rw [← rpow_natCast (M_h ^ (2 / 3 : ℝ)) 2, ← rpow_mul hMh_pos.le]; norm_num
      exact hB.trans (by
        have hsq : (M_h + M_Dh) ^ 2 ≤ S ^ 2 * M_h ^ (4 / 3 : ℝ) := by
          rw [mul_pow, h2] at h1; exact h1
        have := mul_le_mul_of_nonneg_left hsq hCQ_pos.le
        linarith [show C_Q * (S ^ 2 * M_h ^ (4 / 3 : ℝ)) =
          C_Q * S ^ 2 * M_h ^ (4 / 3 : ℝ) by ring])
    have ht1 : B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) ≤
        C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) * M_h ^ (10 / 9 : ℝ) := by
      have hBp : B ^ (2 / 3 : ℝ) ≤ C_Q ^ (2 / 3 : ℝ) * S ^ (4 / 3 : ℝ) * M_h ^ (8 / 9 : ℝ) := by
        have h1 := rpow_le_rpow hB_nn hB_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [mul_rpow (mul_nonneg hCQ_pos.le (sq_nonneg S)) (rpow_nonneg hMh_pos.le _),
          mul_rpow hCQ_pos.le (sq_nonneg S), ← rpow_natCast S 2, ← rpow_mul hS_pos.le,
          ← rpow_mul hMh_pos.le] at h1
        norm_num at h1; exact h1
      have hMp : (M_h + M_Dh) ^ (1 / 3 : ℝ) ≤ S ^ (1 / 3 : ℝ) * M_h ^ (2 / 9 : ℝ) := by
        have h1 := rpow_le_rpow hM_nn hM_sum (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [mul_rpow hS_pos.le (rpow_nonneg hMh_pos.le _), ← rpow_mul hMh_pos.le] at h1
        norm_num at h1; exact h1
      have hm := mul_le_mul hBp hMp (rpow_nonneg hM_nn _) (by positivity)
      have hSp : S ^ (4 / 3 : ℝ) * S ^ (1 / 3 : ℝ) = S ^ (5 / 3 : ℝ) := by
        rw [← rpow_add hS_pos]; norm_num
      have hMp2 : M_h ^ (8 / 9 : ℝ) * M_h ^ (2 / 9 : ℝ) = M_h ^ (10 / 9 : ℝ) := by
        rw [← rpow_add hMh_pos]; norm_num
      calc B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ)
          ≤ C_Q ^ (2 / 3 : ℝ) * S ^ (4 / 3 : ℝ) * M_h ^ (8 / 9 : ℝ) *
              (S ^ (1 / 3 : ℝ) * M_h ^ (2 / 9 : ℝ)) := hm
        _ = C_Q ^ (2 / 3 : ℝ) * (S ^ (4 / 3 : ℝ) * S ^ (1 / 3 : ℝ)) *
              (M_h ^ (8 / 9 : ℝ) * M_h ^ (2 / 9 : ℝ)) := by ring
        _ = C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) * M_h ^ (10 / 9 : ℝ) := by rw [hSp, hMp2]
    have ht2 : B ≤ C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ) := by
      have hMp : M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ) = M_h ^ (4 / 3 : ℝ) := by
        rw [← rpow_add hMh_pos]; norm_num
      calc B ≤ C_Q * S ^ 2 * M_h ^ (4 / 3 : ℝ) := hB_le
        _ = C_Q * S ^ 2 * (M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ)) := by rw [hMp]
        _ = C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ) * M_h ^ (10 / 9 : ℝ) := by ring
    dsimp only [E, C_E]
    have := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC₀_pos.le
    linarith
  set E_bar : ℝ := C_E * M_h ^ (10 / 9 : ℝ)
  have hEbar_pos : 0 < E_bar := mul_pos hCE_pos (rpow_pos_of_pos hMh_pos _)
  have hEbar_lt : E_bar < M_A := hsmall.1
  set t : ℝ := Real.log (M_A / E_bar) / (α + lam)
  have ht_pos : 0 < t :=
    div_pos (Real.log_pos ((one_lt_div hEbar_pos).2 hEbar_lt)) hden_pos
  set K : ℕ := Nat.floor t
  have hK_le : (K : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have hK_gt : t - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have hinf := hInfStab K
  have h1 : C₀ * Real.exp (lam * (K : ℝ)) *
      (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) ≤
      M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
    have hrearr : C₀ * Real.exp (lam * (K : ℝ)) *
        (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) =
        Real.exp (lam * (K : ℝ)) * E := by dsimp only [E]; ring
    rw [hrearr]
    have hstep1 : Real.exp (lam * (K : ℝ)) * E ≤ Real.exp (lam * t) * E_bar :=
      mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hK_le hlam_pos.le)) hE_le
        (by dsimp only [E]; positivity) (Real.exp_pos _).le
    have hexp_eq : Real.exp (lam * t) * E_bar =
        M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
      have hratio_pos : 0 < M_A / E_bar := div_pos hMA_pos hEbar_pos
      have hlt : lam * t = Real.log (M_A / E_bar) * (lam / (α + lam)) := by
        dsimp only [t]; ring
      rw [hlt, ← Real.rpow_def_of_pos hratio_pos, div_rpow hMA_pos.le hEbar_pos.le]
      have hpow : E_bar / E_bar ^ (lam / (α + lam)) = E_bar ^ (α / (α + lam)) := by
        rw [div_eq_iff (rpow_pos_of_pos hEbar_pos _).ne', ← rpow_add hEbar_pos]
        have hadd : α / (α + lam) + lam / (α + lam) = 1 := by
          field_simp [hden_pos.ne']
        rw [hadd, rpow_one]
      calc M_A ^ (lam / (α + lam)) / E_bar ^ (lam / (α + lam)) * E_bar
          = M_A ^ (lam / (α + lam)) * (E_bar / E_bar ^ (lam / (α + lam))) := by ring
        _ = M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by rw [hpow]
    linarith
  have h2 : M_A * Real.exp (-α * (K : ℝ)) ≤
      Real.exp α * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
    have hstep1 : Real.exp (-α * (K : ℝ)) ≤ Real.exp (α - α * t) :=
      Real.exp_le_exp.2 (by nlinarith [hα_pos, hK_gt])
    have hstep2 : M_A * Real.exp (α - α * t) =
        Real.exp α * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
      rw [Real.exp_sub]
      have hratio_pos : 0 < M_A / E_bar := div_pos hMA_pos hEbar_pos
      have hat : α * t = Real.log (M_A / E_bar) * (α / (α + lam)) := by
        dsimp only [t]; ring
      rw [hat, ← Real.rpow_def_of_pos hratio_pos, div_rpow hMA_pos.le hEbar_pos.le]
      have hMpow : M_A / M_A ^ (α / (α + lam)) = M_A ^ (lam / (α + lam)) := by
        rw [div_eq_iff (rpow_pos_of_pos hMA_pos _).ne', ← rpow_add hMA_pos]
        have hadd : lam / (α + lam) + α / (α + lam) = 1 := by
          field_simp [hden_pos.ne']; ring
        rw [hadd, rpow_one]
      have hEne : E_bar ^ (α / (α + lam)) ≠ 0 := (rpow_pos_of_pos hEbar_pos _).ne'
      have hMne : M_A ^ (α / (α + lam)) ≠ 0 := (rpow_pos_of_pos hMA_pos _).ne'
      calc M_A * (Real.exp α / (M_A ^ (α / (α + lam)) / E_bar ^ (α / (α + lam))))
          = Real.exp α * (M_A / M_A ^ (α / (α + lam))) * E_bar ^ (α / (α + lam)) := by
            field_simp [hEne, hMne]
        _ = Real.exp α * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by rw [hMpow]
    calc M_A * Real.exp (-α * (K : ℝ)) ≤ M_A * Real.exp (α - α * t) :=
          mul_le_mul_of_nonneg_left hstep1 hMA_pos.le
      _ = Real.exp α * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := hstep2
  have hEbar_pow : E_bar ^ (α / (α + lam)) =
      C_E ^ (α / (α + lam)) * M_h ^ ((α - 9 * lam) / (9 * (α + lam))) * M_h := by
    dsimp only [E_bar]
    rw [mul_rpow hCE_pos.le (rpow_nonneg hMh_pos.le _), ← rpow_mul hMh_pos.le]
    have hexp : (10 / 9 : ℝ) * (α / (α + lam)) = (α - 9 * lam) / (9 * (α + lam)) + 1 := by
      field_simp [hden_pos.ne']; ring
    rw [hexp, rpow_add hMh_pos, rpow_one]; ring
  have htot : M_h ≤
      ((1 + Real.exp α) * M_A ^ (lam / (α + lam)) * C_E ^ (α / (α + lam)) *
        M_h ^ ((α - 9 * lam) / (9 * (α + lam)))) * M_h := by
    have hsum : M_h ≤ (1 + Real.exp α) * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
      linarith
    rw [hEbar_pow] at hsum
    linarith
  nlinarith [hsmall.2]

/-- **Higher-Moment Regularity Compression (`β ∈ (3/5, 1)`, up to `6×` Strip Compression):**
upgrading `C³` interpolation (`β = 2/3`, requiring `α > 9λ`) to higher-order `Cˢ` interpolation
`M_Dh ≤ C_LK * M_h ^ β * M_s ^ (1 - β)` (`β = (s - 1)/s ∈ (3/5, 1)`) compresses the infinite-mode
exponential-cutoff threshold to `α > 3 / (5β - 3) * λ` (`4λ` at `C⁴`, `3λ` at `C⁵`, approaching
`3/2 * λ` as `β → 1`, a `6×` compression!) with strictly positive superlinear margin
`((5β - 3)α - 3λ) / (3(α + λ)) > 0`. -/
theorem holder_higher_moment_infinite_contraction_eq_zero
    {M_h M_Dh B M_s M_A C₀ lam α β C_Q C_LK : ℝ}
    (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh) (hB_nn : 0 ≤ B) (hMs_nn : 0 ≤ M_s)
    (hMA_pos : 0 < M_A) (hC₀_pos : 0 < C₀) (hlam_pos : 0 < lam)
    (hβ_lo : 3 / 5 < β) (hβ_hi : β < 1) (hα_gt : 3 * lam < (5 * β - 3) * α)
    (hCQ_pos : 0 < C_Q) (hCLK_nn : 0 ≤ C_LK)
    (hB : B ≤ C_Q * (M_h + M_Dh) ^ 2)
    (hLK : M_Dh ≤ C_LK * M_h ^ β * M_s ^ (1 - β))
    (hInfStab : ∀ K : ℕ,
      M_h ≤ C₀ * Real.exp (lam * (K : ℝ)) *
        (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) + M_A * Real.exp (-α * (K : ℝ)))
    (hsmall :
      let S := M_h ^ (1 - β) + C_LK * M_s ^ (1 - β)
      let C_E := C₀ * (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (β / 3))
      let θ := α / (α + lam)
      C_E * M_h ^ (5 * β / 3) < M_A ∧
      (1 + Real.exp α) * M_A ^ (lam / (α + lam)) * C_E ^ θ *
        M_h ^ (((5 * β - 3) * α - 3 * lam) / (3 * (α + lam))) < 1) :
    M_h = 0 := by
  dsimp only at hsmall
  by_contra hne
  have hMh_pos : 0 < M_h := lt_of_le_of_ne hMh_nn (Ne.symm hne)
  have h5β : 0 < 5 * β - 3 := by linarith
  have hα_pos : 0 < α := by nlinarith
  have hden_pos : 0 < α + lam := by linarith
  set S : ℝ := M_h ^ (1 - β) + C_LK * M_s ^ (1 - β)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (rpow_pos_of_pos hMh_pos _)
      (le_add_of_nonneg_right (mul_nonneg hCLK_nn (rpow_nonneg hMs_nn _)))
  set C_E : ℝ := C₀ * (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (β / 3))
  have hCE_pos : 0 < C_E := by positivity
  set E : ℝ := C₀ * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B)
  have hE_le : E ≤ C_E * M_h ^ (5 * β / 3) := by
    have hM_sum : M_h + M_Dh ≤ S * M_h ^ β := by
      have hMh_split : M_h = M_h ^ (1 - β) * M_h ^ β := by
        rw [← rpow_add hMh_pos, sub_add_cancel, rpow_one]
      dsimp only [S]; linarith [hLK, hMh_split]
    have hM_nn : 0 ≤ M_h + M_Dh := add_nonneg hMh_nn hMDh_nn
    have hB_le : B ≤ C_Q * S ^ 2 * M_h ^ (2 * β) := by
      have h1 : (M_h + M_Dh) ^ 2 ≤ (S * M_h ^ β) ^ 2 := pow_le_pow_left₀ hM_nn hM_sum 2
      have h2 : (M_h ^ β) ^ 2 = M_h ^ (2 * β) := by
        rw [← rpow_natCast (M_h ^ β) 2, ← rpow_mul hMh_pos.le]; congr 1; ring
      exact hB.trans (by
        have hsq : (M_h + M_Dh) ^ 2 ≤ S ^ 2 * M_h ^ (2 * β) := by
          rw [mul_pow, h2] at h1; exact h1
        have := mul_le_mul_of_nonneg_left hsq hCQ_pos.le
        linarith [show C_Q * (S ^ 2 * M_h ^ (2 * β)) = C_Q * S ^ 2 * M_h ^ (2 * β) by ring])
    have ht1 : B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) ≤
        C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) * M_h ^ (5 * β / 3) := by
      have hBp : B ^ (2 / 3 : ℝ) ≤ C_Q ^ (2 / 3 : ℝ) * S ^ (4 / 3 : ℝ) * M_h ^ (4 * β / 3) := by
        have h1 := rpow_le_rpow hB_nn hB_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [mul_rpow (mul_nonneg hCQ_pos.le (sq_nonneg S)) (rpow_nonneg hMh_pos.le _),
          mul_rpow hCQ_pos.le (sq_nonneg S), ← rpow_natCast S 2, ← rpow_mul hS_pos.le,
          ← rpow_mul hMh_pos.le] at h1
        have h21 : ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = 4 / 3 := by norm_num
        have h22 : 2 * β * (2 / 3 : ℝ) = 4 * β / 3 := by ring
        rw [h21, h22] at h1; exact h1
      have hMp : (M_h + M_Dh) ^ (1 / 3 : ℝ) ≤ S ^ (1 / 3 : ℝ) * M_h ^ (β / 3) := by
        have h1 := rpow_le_rpow hM_nn hM_sum (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [mul_rpow hS_pos.le (rpow_nonneg hMh_pos.le _), ← rpow_mul hMh_pos.le,
          show β * (1 / 3 : ℝ) = β / 3 by ring] at h1
        exact h1
      have hm := mul_le_mul hBp hMp (rpow_nonneg hM_nn _) (by positivity)
      have hSp : S ^ (4 / 3 : ℝ) * S ^ (1 / 3 : ℝ) = S ^ (5 / 3 : ℝ) := by
        rw [← rpow_add hS_pos]; norm_num
      have hMp2 : M_h ^ (4 * β / 3) * M_h ^ (β / 3) = M_h ^ (5 * β / 3) := by
        rw [← rpow_add hMh_pos]; congr 1; ring
      calc B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ)
          ≤ C_Q ^ (2 / 3 : ℝ) * S ^ (4 / 3 : ℝ) * M_h ^ (4 * β / 3) *
              (S ^ (1 / 3 : ℝ) * M_h ^ (β / 3)) := hm
        _ = C_Q ^ (2 / 3 : ℝ) * (S ^ (4 / 3 : ℝ) * S ^ (1 / 3 : ℝ)) *
              (M_h ^ (4 * β / 3) * M_h ^ (β / 3)) := by ring
        _ = C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) * M_h ^ (5 * β / 3) := by rw [hSp, hMp2]
    have ht2 : B ≤ C_Q * S ^ 2 * M_h ^ (β / 3) * M_h ^ (5 * β / 3) := by
      have hMp : M_h ^ (β / 3) * M_h ^ (5 * β / 3) = M_h ^ (2 * β) := by
        rw [← rpow_add hMh_pos]; congr 1; ring
      calc B ≤ C_Q * S ^ 2 * M_h ^ (2 * β) := hB_le
        _ = C_Q * S ^ 2 * (M_h ^ (β / 3) * M_h ^ (5 * β / 3)) := by rw [hMp]
        _ = C_Q * S ^ 2 * M_h ^ (β / 3) * M_h ^ (5 * β / 3) := by ring
    dsimp only [E, C_E]
    have := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC₀_pos.le
    linarith
  set E_bar : ℝ := C_E * M_h ^ (5 * β / 3)
  have hEbar_pos : 0 < E_bar := mul_pos hCE_pos (rpow_pos_of_pos hMh_pos _)
  have hEbar_lt : E_bar < M_A := hsmall.1
  set t : ℝ := Real.log (M_A / E_bar) / (α + lam)
  have ht_pos : 0 < t :=
    div_pos (Real.log_pos ((one_lt_div hEbar_pos).2 hEbar_lt)) hden_pos
  set K : ℕ := Nat.floor t
  have hK_le : (K : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have hK_gt : t - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have hinf := hInfStab K
  have h1 : C₀ * Real.exp (lam * (K : ℝ)) *
      (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) ≤
      M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
    have hrearr : C₀ * Real.exp (lam * (K : ℝ)) *
        (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) =
        Real.exp (lam * (K : ℝ)) * E := by dsimp only [E]; ring
    rw [hrearr]
    have hstep1 : Real.exp (lam * (K : ℝ)) * E ≤ Real.exp (lam * t) * E_bar :=
      mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hK_le hlam_pos.le)) hE_le
        (by dsimp only [E]; positivity) (Real.exp_pos _).le
    have hexp_eq : Real.exp (lam * t) * E_bar =
        M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
      have hratio_pos : 0 < M_A / E_bar := div_pos hMA_pos hEbar_pos
      have hlt : lam * t = Real.log (M_A / E_bar) * (lam / (α + lam)) := by
        dsimp only [t]; ring
      rw [hlt, ← Real.rpow_def_of_pos hratio_pos, div_rpow hMA_pos.le hEbar_pos.le]
      have hpow : E_bar / E_bar ^ (lam / (α + lam)) = E_bar ^ (α / (α + lam)) := by
        rw [div_eq_iff (rpow_pos_of_pos hEbar_pos _).ne', ← rpow_add hEbar_pos]
        have hadd : α / (α + lam) + lam / (α + lam) = 1 := by field_simp [hden_pos.ne']
        rw [hadd, rpow_one]
      calc M_A ^ (lam / (α + lam)) / E_bar ^ (lam / (α + lam)) * E_bar
          = M_A ^ (lam / (α + lam)) * (E_bar / E_bar ^ (lam / (α + lam))) := by ring
        _ = M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by rw [hpow]
    linarith
  have h2 : M_A * Real.exp (-α * (K : ℝ)) ≤
      Real.exp α * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
    have hstep1 : Real.exp (-α * (K : ℝ)) ≤ Real.exp (α - α * t) :=
      Real.exp_le_exp.2 (by nlinarith [hα_pos, hK_gt])
    have hstep2 : M_A * Real.exp (α - α * t) =
        Real.exp α * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
      rw [Real.exp_sub]
      have hratio_pos : 0 < M_A / E_bar := div_pos hMA_pos hEbar_pos
      have hat : α * t = Real.log (M_A / E_bar) * (α / (α + lam)) := by dsimp only [t]; ring
      rw [hat, ← Real.rpow_def_of_pos hratio_pos, div_rpow hMA_pos.le hEbar_pos.le]
      have hMpow : M_A / M_A ^ (α / (α + lam)) = M_A ^ (lam / (α + lam)) := by
        rw [div_eq_iff (rpow_pos_of_pos hMA_pos _).ne', ← rpow_add hMA_pos]
        have hadd : lam / (α + lam) + α / (α + lam) = 1 := by field_simp [hden_pos.ne']; ring
        rw [hadd, rpow_one]
      have hEne : E_bar ^ (α / (α + lam)) ≠ 0 := (rpow_pos_of_pos hEbar_pos _).ne'
      have hMne : M_A ^ (α / (α + lam)) ≠ 0 := (rpow_pos_of_pos hMA_pos _).ne'
      calc M_A * (Real.exp α / (M_A ^ (α / (α + lam)) / E_bar ^ (α / (α + lam))))
          = Real.exp α * (M_A / M_A ^ (α / (α + lam))) * E_bar ^ (α / (α + lam)) := by
            field_simp [hEne, hMne]
        _ = Real.exp α * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by rw [hMpow]
    calc M_A * Real.exp (-α * (K : ℝ)) ≤ M_A * Real.exp (α - α * t) :=
          mul_le_mul_of_nonneg_left hstep1 hMA_pos.le
      _ = Real.exp α * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := hstep2
  have hEbar_pow : E_bar ^ (α / (α + lam)) =
      C_E ^ (α / (α + lam)) *
        M_h ^ (((5 * β - 3) * α - 3 * lam) / (3 * (α + lam))) * M_h := by
    dsimp only [E_bar]
    rw [mul_rpow hCE_pos.le (rpow_nonneg hMh_pos.le _), ← rpow_mul hMh_pos.le]
    have hexp : (5 * β / 3) * (α / (α + lam)) =
        ((5 * β - 3) * α - 3 * lam) / (3 * (α + lam)) + 1 := by
      field_simp [hden_pos.ne']; ring
    rw [hexp, rpow_add hMh_pos, rpow_one]; ring
  have htot : M_h ≤
      ((1 + Real.exp α) * M_A ^ (lam / (α + lam)) * C_E ^ (α / (α + lam)) *
        M_h ^ (((5 * β - 3) * α - 3 * lam) / (3 * (α + lam)))) * M_h := by
    have hsum : M_h ≤ (1 + Real.exp α) * M_A ^ (lam / (α + lam)) * E_bar ^ (α / (α + lam)) := by
      linarith
    rw [hEbar_pow] at hsum
    linarith
  nlinarith [hsmall.2]

/-- **Outer-Shell Non-Conformal `10/9` Hölder Contraction Rigidity (`NC-1` + `NC-3` Fusion,
Discharging `hlin_stab_shell`!):** for ANY curved `C²` simple Herglotz background `(B_R, g₀)` and
inner shell radius `0 < r₀ < R` (with **ZERO assumption on any trapping core `‖z‖ < r₀`**), any
radial-gauged symmetric 2-tensor `h` on `outerShell3D r₀ R` of angular degree `≤ K` obeying
`C³` interpolation and scale-invariant outer-shell curve stability satisfies **`h z = 0` for every
`z ∈ outerShell3D r₀ R`** once `M_h` lies below the explicit super-linear contraction threshold! -/
theorem outer_shell_nonconformal_holder_contraction_3D {n : ℝ → ℝ} {r₀ R : ℝ} (K : ℕ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {c_n L_n M_h M_Dh M_3 V_max κ_v L_max C_geo C_LK : ℝ}
        {h : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
        {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ},
        0 < c_n → 0 ≤ L_n → 0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ M_3 →
        0 < V_max → 0 < κ_v → 0 ≤ L_max → 0 ≤ C_geo → 0 ≤ C_LK →
        (∀ r ∈ Icc 0 R, 0 ≤ n r) →
        (∀ r ∈ Icc r₀ R, c_n ≤ n r) →
        (∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|) →
        ContinuousOn h (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3), h z u w = h z w u) →
        (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), h z z w = 0) →
        (∀ z ∈ outerShell3D r₀ R, ‖h z‖ ≤ M_h) →
        (∃ z₀ ∈ outerShell3D r₀ R, M_h ≤ ‖h z₀‖) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R, ‖h z₁ - h z₂‖ ≤ M_Dh * ‖z₁ - z₂‖) →
        (∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
          HasFDerivWithinAt (fun p => h p u w) (Dh z u w) (outerShell3D r₀ R) z) →
        (∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
          ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖) →
        (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
          0 ≤ conformalMetric n z w w + h z w w) →
        M_Dh ≤ C_LK * M_h ^ (2 / 3 : ℝ) * M_3 ^ (1 / 3 : ℝ) →
        (∀ (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
          ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → r ∈ Icc r₀ R →
          let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
          let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
          h (r • e₁) e₂ e₂ =
            (1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, h (r • u_e θ) (w_e θ) (w_e θ)) +
            ∑ k ∈ Finset.Icc 1 K,
              (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
                h (r • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ))) →
        (∀ (x y : EuclideanSpace ℝ (Fin 3)) (c₀ : AdmissibleRadialCurve R x y),
          x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
          y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
          radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c₀.γ t‖) →
          riemBdryDist (fun z => conformalMetric n z + h z) R x y = radialBdryDist n R x y ∧
          ∃ (v₀ V₀ : ℝ) (c₁ : AdmissibleRadialCurve R x y),
            0 < v₀ ∧ V₀ ≤ V_max ∧ V₀ ≤ κ_v * v₀ ∧
            (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, c₁.γ t ∈ outerShell3D r₀ R) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
              c₀.γ t + s • (c₁.γ t - c₀.γ t) ∈ outerShell3D r₀ R) ∧
            riemLen (fun z => conformalMetric n z + h z) c₁.γ c₁.γ' =
              riemBdryDist (fun z => conformalMetric n z + h z) R x y ∧
            radialLen n c₁.γ c₁.γ' ≤ L_max ∧
            (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀) ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
              max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_h + M_Dh) * v₀)) →
        (let C_Q := 1 + L_max / c_n ^ 4 +
            (V_max ^ 2 / c_n + 2 * V_max / c_n + L_n * V_max ^ 2 / c_n ^ 2 +
              κ_v * V_max / c_n) * C_geo
          let S := M_h ^ (1 / 3 : ℝ) + C_LK * M_3 ^ (1 / 3 : ℝ)
          C_K * (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ)) *
            M_h ^ (1 / 9 : ℝ) < 1) →
        ∀ z ∈ outerShell3D r₀ R, h z = 0 := by
  obtain ⟨C_K, hCK_pos, hStab_K⟩ :=
    outer_shell_sym2Tensor_bandlimited_stability_3D K hr₀ hr₀R hH
  refine ⟨C_K, hCK_pos, ?_⟩
  intro c_n L_n M_h M_Dh M_3 V_max κ_v L_max C_geo C_LK h Dh
    hcn hLn hMh_nn hMDh_nn hM3_nn hVmax hκv hLmax hCgeo hCLK
    hn_nn hn_lo hn_lip hh_c hh_symm hh_rad hh_bd hh_att hh_lip hh_d hDh_bd hpsd hLK hband hcurve
    hsmall
  dsimp only at hsmall
  have hn_c : ContinuousOn n (Icc r₀ R) :=
    hH.simple.cont.mono (Icc_subset_Icc_left hr₀.le)
  set M := M_h + M_Dh
  have hM_nn : 0 ≤ M := add_nonneg hMh_nn hMDh_nn
  set K_unif : ℝ := V_max ^ 2 / c_n + 2 * V_max / c_n + L_n * V_max ^ 2 / c_n ^ 2 +
    κ_v * V_max / c_n
  set C_Q : ℝ := 1 + L_max / c_n ^ 4 + K_unif * C_geo
  have hCQ_pos : 0 < C_Q := by positivity
  set B : ℝ := C_Q * M ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hX_bd : ∀ (x y : EuclideanSpace ℝ (Fin 3)) (c₀ : AdmissibleRadialCurve R x y),
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
      y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
      radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
      (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c₀.γ t‖) →
      |sym2TensorXRayIntegral n h c₀.γ c₀.γ'| ≤ B := by
    intro x y c₀ hx hy hmin₀ hgt₀
    obtain ⟨hdeq, v₀, V₀, c₁, hv₀, hV₀_le, hV₀_κ, hv₀_c, hsh₁, hseg, hmin₁, hL₁, hv₁_c, hclose⟩ :=
      hcurve x y c₀ hx hy hmin₀ hgt₀
    have hsh₀ : ∀ t ∈ Icc (0 : ℝ) 1, c₀.γ t ∈ outerShell3D r₀ R := fun t ht =>
      ⟨(hgt₀ t ht).le, by simpa [Metric.mem_closedBall, dist_zero_right] using c₀.in_ball t ht⟩
    have hv₀_le_V₀ : v₀ ≤ V₀ := (hv₀_c 0 ⟨le_rfl, zero_le_one⟩).1.trans
      (hv₀_c 0 ⟨le_rfl, zero_le_one⟩).2
    have hV₀_pos : 0 < V₀ := lt_of_lt_of_le hv₀ hv₀_le_V₀
    have hv₀_le_Vmax : v₀ ≤ V_max := hv₀_le_V₀.trans hV₀_le
    have hsu := outer_shell_stefanov_uhlmann_pseudolinearization_3D hr₀ hcn hv₀ hLn hMh_nn hMDh_nn
      (mul_nonneg (mul_nonneg hCgeo hM_nn) hv₀.le) le_rfl hn_nn hn_c hn_lo hn_lip
      hh_c hh_bd hh_d hDh_bd hpsd c₀ c₁ hsh₀ hsh₁ hseg hmin₀ (by rw [hmin₁, add_zero])
      hv₀_c hv₁_c hclose
    simp only [hdeq, sub_self, abs_zero, mul_zero, zero_add] at hsu
    have h1 : (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ' ≤ (L_max / c_n ^ 4) * M ^ 2 := by
      have hMhM : M_h ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMh_nn (le_add_of_nonneg_right hMDh_nn) 2
      calc (M_h ^ 2 / c_n ^ 4) * radialLen n c₁.γ c₁.γ'
          ≤ (M_h ^ 2 / c_n ^ 4) * L_max := mul_le_mul_of_nonneg_left hL₁ (by positivity)
        _ = (L_max / c_n ^ 4) * M_h ^ 2 := by ring
        _ ≤ (L_max / c_n ^ 4) * M ^ 2 := mul_le_mul_of_nonneg_left hMhM (by positivity)
    have h2 : ((V₀ / c_n) * M_Dh +
        ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
          V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * M * v₀) ≤
        (K_unif * C_geo) * M ^ 2 := by
      have hA : (V₀ / c_n) * M_Dh * v₀ ≤ (V_max ^ 2 / c_n) * M := by
        have hvv : V₀ * v₀ ≤ V_max ^ 2 := by
          rw [sq]; exact mul_le_mul hV₀_le hv₀_le_Vmax hv₀.le hVmax.le
        have h1' : (V₀ / c_n) * v₀ ≤ V_max ^ 2 / c_n := by
          rw [show (V₀ / c_n) * v₀ = (V₀ * v₀) / c_n by ring]
          exact div_le_div_of_nonneg_right hvv hcn.le
        calc (V₀ / c_n) * M_Dh * v₀ = ((V₀ / c_n) * v₀) * M_Dh := by ring
          _ ≤ (V_max ^ 2 / c_n) * M :=
              mul_le_mul h1' (le_add_of_nonneg_left hMh_nn) hMDh_nn (by positivity)
      have hB1 : (2 * V₀ / (c_n * v₀)) * v₀ ≤ 2 * V_max / c_n := by
        have heq : (2 * V₀ / (c_n * v₀)) * v₀ = 2 * V₀ / c_n := by field_simp [hcn.ne', hv₀.ne']
        rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hcn.le
      have hB2 : ((L_n * V₀ ^ 2) / (c_n ^ 2 * v₀)) * v₀ ≤ L_n * V_max ^ 2 / c_n ^ 2 := by
        have heq : ((L_n * V₀ ^ 2) / (c_n ^ 2 * v₀)) * v₀ = L_n * V₀ ^ 2 / c_n ^ 2 := by
          field_simp [hcn.ne', hv₀.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV₀_pos.le hV₀_le 2) hLn) (sq_nonneg c_n)
      have hB3 : (V₀ ^ 2 / (c_n * v₀ ^ 2)) * v₀ ≤ κ_v * V_max / c_n := by
        have heq : (V₀ ^ 2 / (c_n * v₀ ^ 2)) * v₀ = (V₀ / v₀) * (V₀ / c_n) := by
          field_simp [hcn.ne', hv₀.ne']
        rw [heq]
        have hrat : V₀ / v₀ ≤ κ_v := (div_le_iff₀ hv₀).2 hV₀_κ
        have hVc : V₀ / c_n ≤ V_max / c_n := div_le_div_of_nonneg_right hV₀_le hcn.le
        calc (V₀ / v₀) * (V₀ / c_n) ≤ κ_v * (V_max / c_n) :=
              mul_le_mul hrat hVc (by positivity) hκv.le
          _ = κ_v * V_max / c_n := by ring
      have hsum : ((V₀ / c_n) * M_Dh +
          ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * v₀ ≤ K_unif * M := by
        have hBtot : (2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * v₀ * M_h ≤
            (2 * V_max / c_n + L_n * V_max ^ 2 / c_n ^ 2 + κ_v * V_max / c_n) * M :=
          mul_le_mul (by linarith) (le_add_of_nonneg_right hMDh_nn) hMh_nn (by positivity)
        dsimp only [K_unif]
        linarith
      have hrearr : ((V₀ / c_n) * M_Dh +
          ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
            V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * (C_geo * M * v₀) =
          (((V₀ / c_n) * M_Dh +
            ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
              V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * v₀) * (C_geo * M) := by ring
      rw [hrearr]
      calc (((V₀ / c_n) * M_Dh +
              ((2 * V₀ / (c_n * v₀) + (L_n * V₀ ^ 2) / (c_n ^ 2 * v₀) +
                V₀ ^ 2 / (c_n * v₀ ^ 2)) * M_h)) * v₀) * (C_geo * M)
          ≤ (K_unif * M) * (C_geo * M) :=
            mul_le_mul_of_nonneg_right hsum (mul_nonneg hCgeo hM_nn)
        _ = (K_unif * C_geo) * M ^ 2 := by ring
    have h3 : (L_max / c_n ^ 4) * M ^ 2 + (K_unif * C_geo) * M ^ 2 ≤ B := by
      dsimp only [B, C_Q]; nlinarith [sq_nonneg M]
    linarith
  obtain ⟨z₀, hz₀, hMh_le_z₀⟩ := hh_att
  have hStab_Mh : M_h ≤ C_K * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) := by
    have h1 := hStab_K h M_h M_Dh B 0 hMh_nn hMDh_nn hB_nn le_rfl hh_c hh_symm hh_rad hh_bd
      hh_lip (fun e₁ e₂ r he₁ he₂ he₁₂ hr => by
        have hb := hband e₁ e₂ r he₁ he₂ he₁₂ hr
        dsimp only at hb ⊢
        rw [hb, sub_self, abs_zero])
      hX_bd z₀ hz₀
    linarith
  have hMh0 : M_h = 0 :=
    holder_contraction_eq_zero_of_c3_interp hMh_nn hMDh_nn hB_nn hM3_nn hCQ_pos hCK_pos hCLK
      le_rfl hStab_Mh hLK hsmall
  intro z hz
  have h0 : ‖h z‖ ≤ 0 := (hh_bd z hz).trans_eq hMh0
  ext u w
  have h1 := ContinuousLinearMap.le_opNorm₂ (h z) u w
  rw [Real.norm_eq_abs] at h1
  have h2 : ‖h z‖ * ‖u‖ * ‖w‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg u))
      (norm_nonneg w)
  exact abs_nonpos_iff.1 (h1.trans h2)

/-- **NC capstone (`NC-1` + `NC-2b` + `NC-3`), outer-shell non-conformal rigidity in a gauge:**
for a curved `C²` simple Herglotz background `(B_R, g₀ = n(‖x‖)² |dx|²)`, inner radius
`0 < r₀ < R` and angular degree `K : ℕ`, there is a shell stability constant `C_K > 0` such that
for every `C¹` SPD metric `g₁` on `closedBall 0 R` with `conformalMetric n`'s boundary distances
on `S²_R` and a `C¹` boundary-normal exponential map (`NC-2b`) with shell contraction `θ < 1`,
whose constants satisfy `C³` interpolation and the explicit `10/9` smallness condition:
1. a gauge exists: a `C¹` map `ψ` of `closedBall 0 R` into itself, with `Dψ` its derivative,
   fixing `S²_R` and `closedBall 0 (r₀ / 2)`, preserving the boundary distances, and putting
   `g₁` in exact radial gauge on `outerShell3D r₀ R`;
2. for EVERY gauge `(ψ, Dψ)` (`Dψ` the derivative of `ψ`) with those boundary distances and
   radial gauge, if `h = pullbackMetric ψ Dψ g₁ - conformalMetric n` satisfies the regularity
   package for THIS `ψ` (continuity, sup norm `M_h` attained, Lipschitz and derivative bounds
   `M_Dh`, angular degree `≤ K`, outer-shell curve stability), then
   `pullbackMetric ψ Dψ g₁ = conformalMetric n` on `outerShell3D r₀ R`.
Part 1 does not show that its own gauge satisfies the regularity package of part 2, so the two
parts do not chain without a proof of that package for the gauge of part 1.
No assumption is made on the core `‖z‖ < r₀`. The linear stability `hlin_stab_shell` of `NC-1` is
not among the hypotheses. The band limit, the `C³` interpolation, the curve stability and the
smallness condition are. Here "`C³` interpolation" is only the inequality
`M_Dh ≤ C_LK M_h^{2/3} M_3^{1/3}` for some chosen number `M_3`; `M_3` is not tied to any `C³`
bound of `h`.

(Before 2026-12-31 the regularity package was assumed for every pair `(ψ, Dψ)` with an
unconstrained `Dψ`, with one shared `M_h`; a junk pair with pullback `conformalMetric n` then
forced `M_h = 0` and the conclusion with no analysis. It is now a hypothesis about each gauge
separately, and the conclusion is proved by the `10/9` contraction.) -/
theorem outer_shell_semigeodesic_holder_rigidity_3D {n : ℝ → ℝ} {r₀ R : ℝ} (K : ℕ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {c₀ c_n L_n θ M_h M_Dh M_3 V_max κ_v L_max C_geo C_LK : ℝ}
        {g₁ : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
        {Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
        {Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
        {DΦ : EuclideanSpace ℝ (Fin 3) × ℝ →
          (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
        {Φ_t Φ_tt : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
        {DΦ_t : EuclideanSpace ℝ (Fin 3) × ℝ →
          (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)},
        0 < c₀ → 0 < c_n → 0 ≤ L_n → 0 ≤ θ → θ < 1 →
        0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ M_3 →
        0 < V_max → 0 < κ_v → 0 ≤ L_max → 0 ≤ C_geo → 0 ≤ C_LK →
        (∀ r ∈ Icc 0 R, 0 < n r) →
        (∀ r ∈ Icc r₀ R, c_n ≤ n r) →
        (∀ r₁ ∈ Icc r₀ R, ∀ r₂ ∈ Icc r₀ R, |n r₁ - n r₂| ≤ L_n * |r₁ - r₂|) →
        (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ z u w = g₁ z w u) →
        (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₁ z w w) →
        ContinuousOn g₁ (Metric.closedBall 0 R) →
        (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ u w : EuclideanSpace ℝ (Fin 3),
            HasFDerivWithinAt (fun p => g₁ p u w) (Dg₁ z u w) (Metric.closedBall 0 R) z) →
        IsBoundaryNormalExpMap3D g₁ Dg₁ R (radialTravelTime n R (r₀ / 2))
          Φ DΦ Φ_t Φ_tt DΦ_t →
        (∀ z ∈ outerShell3D (r₀ / 2) R,
          ‖smoothRadialStepCutoff (r₀ / 2) r₀ ‖z‖ •
              (semigeodesicMapDeriv3D n R DΦ z -
                ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) +
            (smoothRadialStepCutoffDeriv (r₀ / 2) r₀ ‖z‖ •
              innerSL ℝ (‖z‖⁻¹ • z)).smulRight (semigeodesicMap3D n R Φ z - z)‖ ≤ θ) →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
            riemBdryDist g₁ R x y = radialBdryDist n R x y) →
        M_Dh ≤ C_LK * M_h ^ (2 / 3 : ℝ) * M_3 ^ (1 / 3 : ℝ) →
        (let C_Q := 1 + L_max / c_n ^ 4 +
            (V_max ^ 2 / c_n + 2 * V_max / c_n + L_n * V_max ^ 2 / c_n ^ 2 +
              κ_v * V_max / c_n) * C_geo
          let S := M_h ^ (1 / 3 : ℝ) + C_LK * M_3 ^ (1 / 3 : ℝ)
          C_K * (C_Q ^ (2 / 3 : ℝ) * S ^ (5 / 3 : ℝ) + C_Q * S ^ 2 * M_h ^ (2 / 9 : ℝ)) *
            M_h ^ (1 / 9 : ℝ) < 1) →
        (∃ (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          (Dψ : EuclideanSpace ℝ (Fin 3) →
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
          (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
            ψ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ∧
            HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z) ∧
          ContinuousOn Dψ (Metric.closedBall 0 R) ∧
          (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ x = x ∧ ψInv x = x) ∧
          (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / 2),
            ψ z = z ∧ ψInv z = z) ∧
          (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
            ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
              riemBdryDist (pullbackMetric ψ Dψ g₁) R x y = radialBdryDist n R x y) ∧
          (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
            (pullbackMetric ψ Dψ g₁ z - conformalMetric n z) z w = 0)) ∧
        (∀ (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          (Dψ : EuclideanSpace ℝ (Fin 3) →
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
          (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
            HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z) →
          (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
            ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
              riemBdryDist (pullbackMetric ψ Dψ g₁) R x y = radialBdryDist n R x y) →
          (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
            (pullbackMetric ψ Dψ g₁ z - conformalMetric n z) z w = 0) →
           (let h := fun z => pullbackMetric ψ Dψ g₁ z - conformalMetric n z
            ContinuousOn h (outerShell3D r₀ R) ∧
            (∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3), h z u w = h z w u) ∧
            (∀ z ∈ outerShell3D r₀ R, ‖h z‖ ≤ M_h) ∧
            (∃ z₀ ∈ outerShell3D r₀ R, M_h ≤ ‖h z₀‖) ∧
            (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
              ‖h z₁ - h z₂‖ ≤ M_Dh * ‖z₁ - z₂‖) ∧
            (∃ Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
                EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
              (∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
                HasFDerivWithinAt (fun p => h p u w) (Dh z u w) (outerShell3D r₀ R) z) ∧
              (∀ z ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
                ‖Dh z u w‖ ≤ M_Dh * ‖u‖ * ‖w‖)) ∧
            (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
              0 ≤ pullbackMetric ψ Dψ g₁ z w w) ∧
            (∀ (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
              ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → r ∈ Icc r₀ R →
              let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
              let w_e : ℝ → EuclideanSpace ℝ (Fin 3) :=
                fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
              h (r • e₁) e₂ e₂ =
                (1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, h (r • u_e θ) (w_e θ) (w_e θ)) +
                ∑ k ∈ Finset.Icc 1 K,
                  (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
                    h (r • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ))) ∧
            (∀ (x y : EuclideanSpace ℝ (Fin 3)) (c₀ : AdmissibleRadialCurve R x y),
              x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
              y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
              radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
              (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c₀.γ t‖) →
              ∃ (v₀ V₀ : ℝ) (c₁ : AdmissibleRadialCurve R x y),
                0 < v₀ ∧ V₀ ≤ V_max ∧ V₀ ≤ κ_v * v₀ ∧
                (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, c₁.γ t ∈ outerShell3D r₀ R) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
                  c₀.γ t + s • (c₁.γ t - c₀.γ t) ∈ outerShell3D r₀ R) ∧
                riemLen (pullbackMetric ψ Dψ g₁) c₁.γ c₁.γ' =
                  riemBdryDist (pullbackMetric ψ Dψ g₁) R x y ∧
                radialLen n c₁.γ c₁.γ' ≤ L_max ∧
                (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀) ∧
                (∀ t ∈ Icc (0 : ℝ) 1,
                  max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_h + M_Dh) * v₀))) →
          ∀ z ∈ outerShell3D r₀ R, pullbackMetric ψ Dψ g₁ z = conformalMetric n z) := by
  obtain ⟨C_K, hCK_pos, hContr⟩ :=
    outer_shell_nonconformal_holder_contraction_3D K hr₀ hr₀R hH
  refine ⟨C_K, hCK_pos, ?_⟩
  intro c₀ c_n L_n θ M_h M_Dh M_3 V_max κ_v L_max C_geo C_LK g₁ Dg₁ Φ DΦ Φ_t Φ_tt DΦ_t
    hc₀ hcn hLn hθ_nn hθ_lt hMh_nn hMDh_nn hM3_nn hVmax hκv hLmax hCgeo hCLK
    hn_pos hn_lo hn_lip hg₁_symm hg₁_lo hg₁_c hg₁_d hExp hDF_shell heq_dist hLK hsmall
  have hR : 0 < R := hr₀.trans hr₀R
  have hn_nn : ∀ r ∈ Icc 0 R, 0 ≤ n r := fun r hr => (hn_pos r hr).le
  have hconformal_dist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (conformalMetric n) R x y = radialBdryDist n R x y := fun x _ y _ =>
    riemBdryDist_conformalMetric hn_nn
  have hhalf_nn : 0 ≤ r₀ / 2 := (half_pos hr₀).le
  obtain ⟨ψ, ψInv, Dψ, hψ_inB, hDψ_c, hbdry, hcore, hdist_pb, hrad_zero⟩ :=
    exists_exact_outer_shell_semigeodesic_diffeo_3D hr₀ hr₀R hc₀ hθ_nn hθ_lt
      (hH.simple.cont.mono (Icc_subset_Icc_left hhalf_nn))
      (fun r hr => hn_pos r ⟨hhalf_nn.trans hr.1, hr.2⟩)
      hg₁_symm hg₁_lo hg₁_c hg₁_d hExp hDF_shell
  have hdist_rad : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist (pullbackMetric ψ Dψ g₁) R x y = radialBdryDist n R x y := fun x hx y hy => by
    rw [hdist_pb x hx y hy, heq_dist x hx y hy]
  refine ⟨⟨ψ, ψInv, Dψ, hψ_inB, hDψ_c, hbdry, hcore, hdist_rad, hrad_zero⟩, ?_⟩
  clear hψ_inB hDψ_c hbdry hcore hdist_pb hrad_zero hdist_rad
  intro ψ Dψ _ hdist_rad hrad_zero hreg
  obtain ⟨hh_c, hh_symm, hh_bd, hh_att, hh_lip, ⟨Dh, hh_d, hDh_bd⟩, hpsd_pb, hband, hcurve_pb⟩ :=
    hreg
  let h := fun z => pullbackMetric ψ Dψ g₁ z - conformalMetric n z
  have hpb_eq : (fun z => conformalMetric n z + h z) = pullbackMetric ψ Dψ g₁ := by
    funext z; ext u w; simp only [h, add_apply, sub_apply]; ring
  have hpsd' : ∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
      0 ≤ conformalMetric n z w w + h z w w := fun z hz w => by
    have h1 : conformalMetric n z w w + h z w w = pullbackMetric ψ Dψ g₁ z w w := by
      simp only [h, sub_apply]; ring
    rw [h1]; exact hpsd_pb z hz w
  have hcurve' : ∀ (x y : EuclideanSpace ℝ (Fin 3)) (c₀ : AdmissibleRadialCurve R x y),
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
      y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R →
      radialLen n c₀.γ c₀.γ' = radialBdryDist n R x y →
      (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c₀.γ t‖) →
      riemBdryDist (fun z => conformalMetric n z + h z) R x y = radialBdryDist n R x y ∧
      ∃ (v₀ V₀ : ℝ) (c₁ : AdmissibleRadialCurve R x y),
        0 < v₀ ∧ V₀ ≤ V_max ∧ V₀ ≤ κ_v * v₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₀.γ' t‖ ∧ ‖c₀.γ' t‖ ≤ V₀) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, c₁.γ t ∈ outerShell3D r₀ R) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          c₀.γ t + s • (c₁.γ t - c₀.γ t) ∈ outerShell3D r₀ R) ∧
        riemLen (fun z => conformalMetric n z + h z) c₁.γ c₁.γ' =
          riemBdryDist (fun z => conformalMetric n z + h z) R x y ∧
        radialLen n c₁.γ c₁.γ' ≤ L_max ∧
        (∀ t ∈ Icc (0 : ℝ) 1, v₀ ≤ ‖c₁.γ' t‖ ∧ ‖c₁.γ' t‖ ≤ V₀) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ ≤ C_geo * (M_h + M_Dh) * v₀) := by
    intro x y c₀ hx hy hmin₀ hgt₀
    rw [hpb_eq]
    exact ⟨hdist_rad x hx y hy, hcurve_pb x y c₀ hx hy hmin₀ hgt₀⟩
  have hh0 : ∀ z ∈ outerShell3D r₀ R, h z = 0 :=
    hContr hcn hLn hMh_nn hMDh_nn hM3_nn hVmax hκv hLmax hCgeo hCLK
      hn_nn hn_lo hn_lip hh_c hh_symm hrad_zero hh_bd hh_att hh_lip hh_d hDh_bd hpsd' hLK hband
      hcurve' hsmall
  intro z hz
  exact sub_eq_zero.1 (hh0 z hz)

/-- **Concrete Non-Flat Curved Witness (`quadIndex 1 10`):**
verifies non-vacuity of the `NC-3` contraction engine + spin-0/spin-2 azimuthal ablation on the
strictly curved Herglotz background `n = quadIndex 1 10` on `outerShell3D (1 / 2) 1`, confirming
strict positivity of the bandlimited shell stability constant `C_K > 0` for every `K : ℕ` and
explicit `3`-phase / `2`-phase shear ablation on `conformalMetric n + anisoShearTensor3D ε`. -/
theorem quadIndex_outer_shell_holder_rigidity_witness_3D (K : ℕ) (ε α : ℝ) :
    let n := quadIndex 1 10
    (∃ C_K : ℝ, 0 < C_K ∧
      ∀ (h : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (M_h M_Dh B E_tail : ℝ),
        0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ B → 0 ≤ E_tail →
        ContinuousOn h (outerShell3D (1 / 2) 1) →
        (∀ z ∈ outerShell3D (1 / 2) 1, ∀ u w : EuclideanSpace ℝ (Fin 3), h z u w = h z w u) →
        (∀ z ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3), h z z w = 0) →
        (∀ z ∈ outerShell3D (1 / 2) 1, ‖h z‖ ≤ M_h) →
        (∀ z₁ ∈ outerShell3D (1 / 2) 1, ∀ z₂ ∈ outerShell3D (1 / 2) 1,
          ‖h z₁ - h z₂‖ ≤ M_Dh * ‖z₁ - z₂‖) →
        (∀ (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
          ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → r ∈ Icc (1 / 2) 1 →
          let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
          let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
          |h (r • e₁) e₂ e₂ -
            ((1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, h (r • u_e θ) (w_e θ) (w_e θ)) +
             ∑ k ∈ Finset.Icc 1 K,
               (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
                 h (r • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ)))| ≤ E_tail) →
        (∀ (x y : EuclideanSpace ℝ (Fin 3)) (c : AdmissibleRadialCurve 1 x y),
          x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          radialLen n c.γ c.γ' = radialBdryDist n 1 x y →
          (∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 < ‖c.γ t‖) →
          |sym2TensorXRayIntegral n h c.γ c.γ'| ≤ B) →
        ∀ z ∈ outerShell3D (1 / 2) 1,
          ‖h z‖ ≤ C_K * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) + E_tail) ∧
    (let B := anisoShearTensor3D ε
     let e₁ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
     let e₂ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
     let e_α : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => Real.cos θ • e₁ + Real.sin θ • e₂
     (B (e_α α) (e_α α) + B (e_α (α + 2 * π / 3)) (e_α (α + 2 * π / 3)) +
       B (e_α (α + 4 * π / 3)) (e_α (α + 4 * π / 3))) / 3 = 0) := by
  dsimp only
  refine ⟨outer_shell_sym2Tensor_bandlimited_stability_3D K (by norm_num) (by norm_num)
    (quadIndex_isC2SimpleHerglotzRadial zero_lt_one zero_lt_one (by norm_num)), ?_⟩
  have hab := spin0_spin2_azimuthal_ablation_3D (B := anisoShearTensor3D ε)
    (e₁ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (e₂ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (anisoShearTensor3D_symm ε) α
  have htr : (anisoShearTensor3D ε (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      anisoShearTensor3D ε (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) / 2 = 0 := by
    simp only [anisoShearTensor3D_apply, PiLp.single_apply, Fin.reduceEq, ↓reduceIte]
    norm_num
  simpa only [htr] using hab.2.1

end

end MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D
