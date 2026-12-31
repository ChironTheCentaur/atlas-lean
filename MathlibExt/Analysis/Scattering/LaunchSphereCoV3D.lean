/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Launch sphere change of variables (tensor rigidity, LaunchSphereCoV)

The frozen steps of the tensor-rigidity line launch curves with scattering velocity
`(λ, cos θ, sin θ)`; the true normal operator (route (b), `RULING_FLOW_2010` 21:40Z) launches
with a unit vector `ω ∈ S²`. The two are related by
`ω = launchDir λ θ = (λ, cos θ, sin θ) / √(1 + λ²)`, and

* `lintegral_cyl0`, `lintegral_eq_launch_radial`: `∫ H = ∫_θ ∫_λ ∫_{ρ>0} ρ² H(ρ (λ, cos θ, sin θ))`
  (cylindrical coordinates about the normal axis, then `ξ₀ = ρ λ`);
* `lintegral_sphere_launch`: `∫_{S²} G dσ = ∫_{-π}^{π} ∫_ℝ (1 + λ²)^{-3/2} G(launchDir λ θ) dλ dθ`
  for every measurable `G ≥ 0`, `σ = volume.toSphere`;
* `lintegral_sphere_time_launch` (headline): with the time rescale `t = s √(1 + λ²)`,
  `∫_{S²} ∫_ℝ Φ(ω, t) dt dσ = ∫_θ ∫_λ ∫_s (1 + λ²)⁻¹ Φ(launchDir λ θ, s √(1 + λ²))`.
* `sphTime_eq_launchTime`, `integral_sphere_time_launch`: the measure form of the headline and its
  signed (Bochner) version, for integrable real `Φ`.
* `lintegral_sphere_linear`: for a linear launch rescale `A` (the `D(z)` of the 21:50Z ruling),
  `∫_{S²} G(Aω/|Aω|) |Aω|⁻³ dσ(ω) = |det A|⁻¹ ∫_{S²} G dσ`.
  So a `(λ, θ, s)` frozen operator with weight `w` equals the sphere-form operator with weight
  `W_sph(launchDir λ θ, s √(1+λ²)) = (1 + λ²) · w(λ, θ, s)`: the exact factor is `(1 + λ²)`
  (`(1+λ²)^{3/2}` from the angle Jacobian times `(1+λ²)^{-1/2}` from `ds = dt / √(1+λ²)`).

No mathematical novelty is claimed: these are spherical/cylindrical coordinates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchSphereCoV3D

open MeasureTheory Real Set
open scoped ENNReal

/-- The model space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Cylindrical placement with the axis in coordinate `0`: `((a, b), c) ↦ (c, a, b)`. -/
def cyl0 (q : (ℝ × ℝ) × ℝ) : E3 := !₂[q.2, q.1.1, q.1.2]

theorem measurePreserving_cyl0 : MeasurePreserving cyl0 volume volume := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h2 := (volume_preserving_piFinTwo (fun _ => ℝ)).symm
  have h3 : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => (q.2, q.1)) volume volume :=
    Measure.measurePreserving_swap
  have h4 := ((MeasurePreserving.id (volume : Measure ℝ)).prod h2).comp h3
  have h5 := (PiLp.volume_preserving_toLp (Fin 3)).comp (h1.comp h4)
  convert h5 using 1
  funext q
  ext i
  fin_cases i <;> simp [cyl0, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

theorem lintegral_cyl0 {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ v, H v = ∫⁻ y : ℝ × ℝ, ∫⁻ c : ℝ, H (cyl0 (y, c)) := by
  rw [← measurePreserving_cyl0.lintegral_comp hH]
  exact lintegral_prod _ (hH.comp measurePreserving_cyl0.measurable).aemeasurable

/-- The scattering launch velocity `(λ, cos θ, sin θ)`. -/
def lv (l θ : ℝ) : E3 := !₂[l, Real.cos θ, Real.sin θ]

/-- Its speed `√(1 + λ²)`. -/
def spd (l : ℝ) : ℝ := √(1 + l ^ 2)

theorem spd_pos (l : ℝ) : 0 < spd l := Real.sqrt_pos.2 (by positivity)

theorem norm_lv (l θ : ℝ) : ‖lv l θ‖ = spd l := by
  rw [EuclideanSpace.norm_eq, spd, Fin.sum_univ_three]
  congr 1
  simp only [lv, Real.norm_eq_abs, sq_abs]
  simp [Real.cos_sq_add_sin_sq, add_assoc]
  ring

/-- The unit launch direction `(λ, cos θ, sin θ) / √(1 + λ²)`. -/
def launchDir (l θ : ℝ) : E3 := (spd l)⁻¹ • lv l θ

theorem norm_launchDir (l θ : ℝ) : ‖launchDir l θ‖ = 1 := by
  rw [launchDir, norm_smul, norm_lv, Real.norm_eq_abs, abs_inv, abs_of_pos (spd_pos l),
    inv_mul_cancel₀ (spd_pos l).ne']

theorem continuous_lv : Continuous fun p : ℝ × ℝ => lv p.1 p.2 := by
  unfold lv
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using continuous_fst
  · change Continuous fun p : ℝ × ℝ => Real.cos p.2; fun_prop
  · change Continuous fun p : ℝ × ℝ => Real.sin p.2; fun_prop

theorem cyl0_polar (ρ θ l : ℝ) :
    cyl0 (polarCoord.symm (ρ, θ), l * ρ) = ρ • lv l θ := by
  ext i
  fin_cases i
  · simp [cyl0, lv, polarCoord_symm_apply]; ring
  · simp [cyl0, lv, polarCoord_symm_apply]
  · simp [cyl0, lv, polarCoord_symm_apply]

/-- `∫ g = t ∫ g(l t)` on `ℝ`, for `t > 0`. -/
theorem lintegral_scale {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x = ENNReal.ofReal t * ∫⁻ l : ℝ, g (l * t) := by
  have h2 := (Homeomorph.mulRight₀ t ht.ne').measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) g
  have h3 := Real.map_volume_mul_right ht.ne'
  have h4 : ⇑(Homeomorph.mulRight₀ t ht.ne') = fun x => x * t := rfl
  rw [h4, h3, lintegral_smul_measure, abs_of_pos (inv_pos.2 ht)] at h2
  rw [← h2, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
    ENNReal.ofReal_one, one_mul]

/-- Cylindrical coordinates about the normal axis, then `ξ₀ = ρ λ`. -/
theorem lintegral_eq_launch_radial {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ v, H v = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ∫⁻ l : ℝ, ENNReal.ofReal (p.1 ^ 2) * H (p.1 • lv l p.2) := by
  rw [lintegral_cyl0 hH, ← lintegral_comp_polarCoord_symm, ← polarCoord_target]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  have hρ : 0 < p.1 := hp.1
  rw [smul_eq_mul, lintegral_scale hρ, ← mul_assoc, ← ENNReal.ofReal_mul hρ.le]
  have hm : Measurable fun l : ℝ => H (cyl0 (polarCoord.symm p, l * p.1)) :=
    hH.comp (measurePreserving_cyl0.measurable.comp (by fun_prop))
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun l => ?_
  rw [show p = (p.1, p.2) from rfl, cyl0_polar, sq]

/-- The surface measure on `S²` (total mass `4π`). -/
abbrev sph : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere

/-- Polar coordinates on `ℝ³` (as in `HabermanLemma52Sphere3D`, restated to keep imports to
Mathlib). -/
theorem lintegral_eq_sphere_radial (H : E3 → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ k, H k = ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * H (t • (ω : E3))) ∂sph := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)
  rw [finrank_euclideanSpace_fin] at hmp
  have hc : MeasurableSet ({0}ᶜ : Set E3) := (measurableSet_singleton 0).compl
  calc ∫⁻ k, H k = ∫⁻ k in ({0}ᶜ : Set E3), H k := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set E3), H x ∂((volume : Measure E3).comap (↑)) :=
        (lintegral_subtype_comap hc _).symm
    _ = ∫⁻ p, H ((homeomorphUnitSphereProd E3).symm p)
          ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        rw [← hmp.lintegral_comp_emb (homeomorphUnitSphereProd E3).measurableEmbedding]
        simp
    _ = ∫⁻ ω, (∫⁻ t, H ((t : ℝ) • (ω : E3)) ∂(Measure.volumeIoiPow 2)) ∂sph := by
        rw [lintegral_prod]
        · rfl
        · exact (hH.comp (by fun_prop)).aemeasurable
    _ = _ := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
          (f := fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ 2)) (by fun_prop)
          (g := fun t : Ioi (0 : ℝ) ↦ H ((t : ℝ) • (ω : E3))) (hH.comp (by fun_prop))]
        exact lintegral_subtype_comap measurableSet_Ioi
          (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2) * H (t • (ω : E3)))

/-- The radial test profile `r² 1_{(1,2)}(r)` and its mass. -/
def rad (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r ^ 2) * (Ioo (1 : ℝ) 2).indicator 1 r

theorem measurable_rad : Measurable rad :=
  (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2)).mul
    ((measurable_const.indicator measurableSet_Ioo))

/-- `c₀ = ∫ r² 1_{(1,2)} = 7/3`, kept abstract: only `0 < c₀ < ∞` is used. -/
def c0 : ℝ≥0∞ := ∫⁻ r, rad r

theorem c0_ne_top : c0 ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioo (1 : ℝ) 2, (4 : ℝ≥0∞)) ?_ ?_
  · simp [Real.volume_Ioo, ENNReal.mul_eq_top]
  · rw [c0, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun r => ?_
    by_cases hr : r ∈ Ioo (1 : ℝ) 2
    · simp only [rad, indicator_of_mem hr, Pi.one_apply, mul_one]
      calc ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal 4 :=
            ENNReal.ofReal_le_ofReal (by nlinarith [hr.1, hr.2])
        _ = 4 := by norm_num
    · simp [rad, indicator_of_notMem hr]

theorem c0_ne_zero : c0 ≠ 0 := by
  have h1 : (1 : ℝ≥0∞) ≤ c0 := by
    calc (1 : ℝ≥0∞) = ∫⁻ r, (Ioo (1 : ℝ) 2).indicator 1 r := by
          rw [lintegral_indicator measurableSet_Ioo]; simp [Real.volume_Ioo]; norm_num
      _ ≤ c0 := by
          refine lintegral_mono fun r => ?_
          by_cases hr : r ∈ Ioo (1 : ℝ) 2
          · simp only [rad, indicator_of_mem hr, Pi.one_apply, mul_one]
            calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
              _ ≤ ENNReal.ofReal (r ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith [hr.1])
          · simp [indicator_of_notMem hr]
  exact (lt_of_lt_of_le one_pos h1).ne'

theorem setLIntegral_Ioi_rad : ∫⁻ t in Ioi (0 : ℝ), rad t = c0 := by
  rw [c0, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]
  · have : t ∉ Ioo (1 : ℝ) 2 := fun h => ht (lt_trans one_pos h.1)
    simp [indicator_of_notMem ht, rad, indicator_of_notMem this]

/-- `∫ ρ² 1_{(1,2)}(ρ s) dρ = s⁻³ c₀` for `s > 0`. -/
theorem lintegral_rad_scale {s : ℝ} (hs : 0 < s) :
    ∫⁻ ρ, ENNReal.ofReal (ρ ^ 2) * (Ioo (1 : ℝ) 2).indicator 1 (ρ * s) =
      ENNReal.ofReal (s⁻¹ ^ 3) * c0 := by
  have hm : Measurable fun l : ℝ =>
      ENNReal.ofReal ((l * s⁻¹) ^ 2) * (Ioo (1 : ℝ) 2).indicator 1 (l * s⁻¹ * s) :=
    (by fun_prop : Measurable fun l : ℝ => ENNReal.ofReal ((l * s⁻¹) ^ 2)).mul
      ((measurable_const.indicator measurableSet_Ioo).comp (by fun_prop))
  rw [lintegral_scale (inv_pos.2 hs), c0, ← lintegral_const_mul _ measurable_rad,
    ← lintegral_const_mul _ hm]
  refine lintegral_congr fun l => ?_
  rw [show l * s⁻¹ * s = l by field_simp, rad, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The test function `H v = G(v/‖v‖) 1_{(1,2)}(‖v‖)`. -/
def testH (G : E3 → ℝ≥0∞) (v : E3) : ℝ≥0∞ :=
  G (‖v‖⁻¹ • v) * (Ioo (1 : ℝ) 2).indicator 1 ‖v‖

theorem measurable_testH {G : E3 → ℝ≥0∞} (hG : Measurable G) : Measurable (testH G) :=
  (hG.comp (by fun_prop)).mul ((measurable_const.indicator measurableSet_Ioo).comp
    measurable_norm)

theorem testH_sphere {G : E3 → ℝ≥0∞} {ω : E3} (hω : ‖ω‖ = 1) {t : ℝ} (ht : 0 < t) :
    testH G (t • ω) = G ω * (Ioo (1 : ℝ) 2).indicator 1 t := by
  have hn : ‖t • ω‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  rw [testH, hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

theorem testH_launch (G : E3 → ℝ≥0∞) {ρ : ℝ} (hρ : 0 < ρ) (l θ : ℝ) :
    testH G (ρ • lv l θ) = G (launchDir l θ) * (Ioo (1 : ℝ) 2).indicator 1 (ρ * spd l) := by
  have hn : ‖ρ • lv l θ‖ = ρ * spd l := by
    rw [norm_smul, norm_lv, Real.norm_eq_abs, abs_of_pos hρ]
  rw [testH, hn, smul_smul, launchDir]
  congr 2
  field_simp [(spd_pos l).ne', hρ.ne']

/-- The launch integrand after `testH_launch`. -/
def launchF (G : E3 → ℝ≥0∞) (ρ θ l : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ ^ 2) * (G (launchDir l θ) * (Ioo (1 : ℝ) 2).indicator 1 (ρ * spd l))

theorem continuous_launchDir : Continuous fun p : ℝ × ℝ => launchDir p.1 p.2 := by
  have hs : Continuous fun p : ℝ × ℝ => (spd p.1)⁻¹ :=
    ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun p => (spd_pos p.1).ne')
  exact hs.smul continuous_lv

theorem measurable_launchF {G : E3 → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun q : ℝ × ℝ × ℝ => launchF G q.1 q.2.1 q.2.2 := by
  have h0 : Continuous fun q : ℝ × ℝ × ℝ => launchDir q.2.2 q.2.1 :=
    continuous_launchDir.comp (continuous_snd.comp continuous_snd |>.prodMk
      (continuous_fst.comp continuous_snd))
  have h1 : Measurable fun q : ℝ × ℝ × ℝ => G (launchDir q.2.2 q.2.1) :=
    hG.comp h0.measurable
  have hspd : Continuous spd := by unfold spd; fun_prop
  have h3 : Continuous fun q : ℝ × ℝ × ℝ => q.1 * spd q.2.2 :=
    continuous_fst.mul (hspd.comp (continuous_snd.comp continuous_snd))
  have h2 : Measurable fun q : ℝ × ℝ × ℝ => (Ioo (1 : ℝ) 2).indicator (1 : ℝ → ℝ≥0∞)
      (q.1 * spd q.2.2) :=
    (measurable_const.indicator measurableSet_Ioo).comp h3.measurable
  exact (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal (q.1 ^ 2)).mul (h1.mul h2)

theorem launchF_nonpos (G : E3 → ℝ≥0∞) {ρ : ℝ} (hρ : ρ ≤ 0) (θ l : ℝ) : launchF G ρ θ l = 0 := by
  have : ρ * spd l ∉ Ioo (1 : ℝ) 2 := fun h =>
    absurd h.1 (not_lt.2 ((mul_nonpos_of_nonpos_of_nonneg hρ (spd_pos l).le).trans zero_le_one))
  simp [launchF, indicator_of_notMem this]

/-- **Sphere measure in launch coordinates.** For every measurable `G ≥ 0`,
`∫_{S²} G dσ = ∫_{-π}^{π} ∫_ℝ (1 + λ²)^{-3/2} G(launchDir λ θ) dλ dθ`
(with `(1 + λ²)^{-3/2} = (spd λ)⁻¹ ^ 3`). -/
theorem lintegral_sphere_launch {G : E3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (ω : E3) ∂sph =
      ∫⁻ θ in Ioo (-π) π, ∫⁻ l, ENNReal.ofReal ((spd l)⁻¹ ^ 3) * G (launchDir l θ) := by
  have hH := measurable_testH hG
  have e1 : ∫⁻ v, testH G v = (∫⁻ ω, G (ω : E3) ∂sph) * c0 := by
    have hGs : Measurable fun ω : Metric.sphere (0 : E3) 1 => G (ω : E3) :=
      hG.comp measurable_subtype_coe
    rw [lintegral_eq_sphere_radial _ hH, ← lintegral_mul_const _ hGs]
    refine lintegral_congr fun ω => ?_
    have hω : ‖(ω : E3)‖ = 1 := by simp
    rw [← setLIntegral_Ioi_rad, ← lintegral_const_mul _ measurable_rad]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [testH_sphere hω ht, rad]; ring
  have hF := measurable_launchF hG
  have hF2 : Measurable fun q : (ℝ × ℝ) × ℝ => launchF G q.1.1 q.1.2 q.2 :=
    hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hF3 : Measurable fun q : (ℝ × ℝ) × ℝ => launchF G q.1.2 q.1.1 q.2 :=
    hF.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  have hT : Measurable fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (q.1.1 ^ 2) *
      testH G (q.1.1 • lv q.2 q.1.2) :=
    (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (q.1.1 ^ 2)).mul
      (hH.comp ((continuous_fst.comp continuous_fst).smul (continuous_lv.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).measurable)
  -- the ρ-integral of `launchF`
  have hρ : ∀ θ l, ∫⁻ ρ, launchF G ρ θ l =
      ENNReal.ofReal ((spd l)⁻¹ ^ 3) * G (launchDir l θ) * c0 := fun θ l => by
    simp_rw [launchF, mul_left_comm (ENNReal.ofReal _) (G _)]
    rw [lintegral_const_mul _ (by
        exact (by fun_prop : Measurable fun ρ : ℝ => ENNReal.ofReal (ρ ^ 2)).mul
          ((measurable_const.indicator measurableSet_Ioo).comp (by fun_prop))),
      lintegral_rad_scale (spd_pos l)]
    ring
  have e2 : ∫⁻ v, testH G v =
      (∫⁻ θ in Ioo (-π) π, ∫⁻ l, ENNReal.ofReal ((spd l)⁻¹ ^ 3) * G (launchDir l θ)) * c0 := by
    rw [lintegral_eq_launch_radial hH, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (hT.lintegral_prod_right').aemeasurable]
    have step1 : ∀ ρ ∈ Ioi (0 : ℝ), (∫⁻ θ in Ioo (-π) π, ∫⁻ l,
        ENNReal.ofReal ((ρ, θ).1 ^ 2) * testH G ((ρ, θ).1 • lv l (ρ, θ).2)) =
        ∫⁻ θ in Ioo (-π) π, ∫⁻ l, launchF G ρ θ l := fun ρ hρ0 => by
      refine lintegral_congr fun θ => lintegral_congr fun l => ?_
      rw [testH_launch G hρ0]; rfl
    rw [setLIntegral_congr_fun measurableSet_Ioi step1, ← lintegral_indicator measurableSet_Ioi]
    have step2 : (Ioi (0 : ℝ)).indicator (fun ρ => ∫⁻ θ in Ioo (-π) π, ∫⁻ l, launchF G ρ θ l) =
        fun ρ => ∫⁻ θ in Ioo (-π) π, ∫⁻ l, launchF G ρ θ l := by
      funext ρ
      by_cases h : ρ ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        simp [launchF_nonpos G (not_lt.1 h)]
    rw [step2, lintegral_lintegral_swap (hF2.lintegral_prod_right').aemeasurable]
    have hinner : ∀ θ, ∫⁻ x, ∫⁻ l, launchF G x θ l =
        (∫⁻ l, ENNReal.ofReal ((spd l)⁻¹ ^ 3) * G (launchDir l θ)) * c0 := fun θ => by
      have hm : Measurable (Function.uncurry fun x l => launchF G x θ l) :=
        hF.comp (measurable_fst.prodMk ((measurable_const (a := θ)).prodMk measurable_snd))
      rw [lintegral_lintegral_swap hm.aemeasurable]
      simp_rw [hρ]
      rw [lintegral_mul_const' _ _ c0_ne_top]
    simp_rw [hinner]
    rw [lintegral_mul_const' _ _ c0_ne_top]
  rw [e1] at e2
  exact (ENNReal.mul_left_inj c0_ne_zero c0_ne_top).1 e2

theorem spd_sq (l : ℝ) : spd l ^ 2 = 1 + l ^ 2 := Real.sq_sqrt (by positivity)

/-- **LaunchSphereCoV (headline).** With the time rescale `t = s √(1 + λ²)`,
`∫_{S²} ∫_ℝ Φ(ω, t) dt dσ(ω) = ∫_{-π}^{π} ∫_ℝ ∫_ℝ (1 + λ²)⁻¹ Φ(launchDir λ θ, s √(1 + λ²)) ds dλ dθ`
for every measurable `Φ ≥ 0`. Read with `Φ(launchDir λ θ, s √(1+λ²)) = (1 + λ²) w(λ, θ, s) f(…)`, a
`(λ, θ, s)` operator with weight `w` IS the sphere-form operator with weight `(1 + λ²) w`. -/
theorem lintegral_sphere_time_launch {Φ : E3 × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, (∫⁻ t, Φ ((ω : E3), t)) ∂sph =
      ∫⁻ θ in Ioo (-π) π, ∫⁻ l, ∫⁻ s,
        ENNReal.ofReal (1 + l ^ 2)⁻¹ * Φ (launchDir l θ, s * spd l) := by
  have hG : Measurable fun ω : E3 => ∫⁻ t, Φ (ω, t) := hΦ.lintegral_prod_right'
  rw [lintegral_sphere_launch hG]
  refine lintegral_congr fun θ => lintegral_congr fun l => ?_
  have hs := spd_pos l
  have hm : Measurable fun s : ℝ => Φ (launchDir l θ, s * spd l) :=
    hΦ.comp (measurable_const.prodMk (measurable_id.mul measurable_const))
  rw [lintegral_scale hs, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← lintegral_const_mul _ hm]
  refine lintegral_congr fun s => ?_
  congr 2
  rw [← spd_sq]
  field_simp

/-! ## A linear launch rescale on the sphere (the `D(z)` of `RULING_FLOW_2010` 21:50Z) -/

/-- `∫ H(A v) dv = |det A|⁻¹ ∫ H` for a linear equivalence `A` of `ℝ³`. -/
theorem lintegral_comp_linearEquiv (A : E3 ≃L[ℝ] E3) (H : E3 → ℝ≥0∞) :
    ∫⁻ v, H (A v) = ENNReal.ofReal |(LinearMap.det (A : E3 →ₗ[ℝ] E3))⁻¹| * ∫⁻ v, H v := by
  have hL : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hmap : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det (A : E3 →ₗ[ℝ] E3))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL
  have h := A.toHomeomorph.measurableEmbedding.lintegral_map (μ := volume) H
  rw [show (A.toHomeomorph : E3 → E3) = A from rfl, hmap, lintegral_smul_measure] at h
  exact h.symm

/-- **Sphere measure under a linear launch rescale.** For a linear equivalence `A` and every
measurable `G ≥ 0`, `∫_{S²} G(Aω/|Aω|) |Aω|⁻³ dσ(ω) = |det A|⁻¹ ∫_{S²} G dσ`. -/
theorem lintegral_sphere_linear (A : E3 ≃L[ℝ] E3) {G : E3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (‖A (ω : E3)‖⁻¹ • A (ω : E3)) * ENNReal.ofReal (‖A (ω : E3)‖⁻¹ ^ 3) ∂sph =
      ENNReal.ofReal |(LinearMap.det (A : E3 →ₗ[ℝ] E3))⁻¹| * ∫⁻ ω, G (ω : E3) ∂sph := by
  have hH := measurable_testH hG
  have hA : Measurable fun v => testH G (A v) := hH.comp A.continuous.measurable
  have hpos : ∀ ω : Metric.sphere (0 : E3) 1, 0 < ‖A (ω : E3)‖ := fun ω => by
    have : (ω : E3) ≠ 0 := by
      intro h; have := ω.2; simp [h] at this
    exact norm_pos_iff.2 (fun h => this (A.injective (h.trans A.map_zero.symm)))
  -- radial form of the left side
  have e1 : ∫⁻ v, testH G (A v) =
      (∫⁻ ω, G (‖A (ω : E3)‖⁻¹ • A (ω : E3)) * ENNReal.ofReal (‖A (ω : E3)‖⁻¹ ^ 3) ∂sph) * c0 := by
    have hGs : Measurable fun ω : Metric.sphere (0 : E3) 1 =>
        G (‖A (ω : E3)‖⁻¹ • A (ω : E3)) * ENNReal.ofReal (‖A (ω : E3)‖⁻¹ ^ 3) := by
      have hc : Continuous fun ω : Metric.sphere (0 : E3) 1 => A (ω : E3) :=
        A.continuous.comp continuous_subtype_val
      exact (hG.comp ((hc.norm.inv₀ fun ω => (hpos ω).ne').smul hc).measurable).mul
        ((hc.norm.inv₀ fun ω => (hpos ω).ne').pow 3).measurable.ennreal_ofReal
    rw [lintegral_eq_sphere_radial _ hA, ← lintegral_mul_const _ hGs]
    refine lintegral_congr fun ω => ?_
    have hr := hpos ω
    have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2) *
        (Ioo (1 : ℝ) 2).indicator 1 (t * ‖A (ω : E3)‖) :=
      (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2)).mul
        ((measurable_const.indicator measurableSet_Ioo).comp (by fun_prop))
    have hcongr : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * testH G (A (t • (ω : E3))) =
        ∫⁻ t in Ioi (0 : ℝ), G (‖A (ω : E3)‖⁻¹ • A (ω : E3)) *
          (ENNReal.ofReal (t ^ 2) * (Ioo (1 : ℝ) 2).indicator 1 (t * ‖A (ω : E3)‖)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : (0 : ℝ) < t := ht
      have hn : ‖A (t • (ω : E3))‖ = t * ‖A (ω : E3)‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      rw [testH, hn, map_smul, smul_smul]
      have : (t * ‖A (ω : E3)‖)⁻¹ * t = ‖A (ω : E3)‖⁻¹ := by field_simp
      rw [this]; ring
    rw [hcongr, lintegral_const_mul _ hm, ← lintegral_indicator measurableSet_Ioi]
    have hind : (Ioi (0 : ℝ)).indicator (fun t : ℝ => ENNReal.ofReal (t ^ 2) *
        (Ioo (1 : ℝ) 2).indicator 1 (t * ‖A (ω : E3)‖)) =
        fun t => ENNReal.ofReal (t ^ 2) * (Ioo (1 : ℝ) 2).indicator 1 (t * ‖A (ω : E3)‖) := by
      funext t
      by_cases h : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h]
      · have : t * ‖A (ω : E3)‖ ∉ Ioo (1 : ℝ) 2 := fun h' => absurd h'.1
          (not_lt.2 ((mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hr.le).trans zero_le_one))
        simp [indicator_of_notMem h, indicator_of_notMem this]
    rw [hind, lintegral_rad_scale hr, mul_assoc]
  -- the right side
  have e2 : ∫⁻ v, testH G (A v) =
      ENNReal.ofReal |(LinearMap.det (A : E3 →ₗ[ℝ] E3))⁻¹| * ((∫⁻ ω, G (ω : E3) ∂sph) * c0) := by
    rw [lintegral_comp_linearEquiv A (testH G)]
    congr 1
    have hGs : Measurable fun ω : Metric.sphere (0 : E3) 1 => G (ω : E3) :=
      hG.comp measurable_subtype_coe
    rw [lintegral_eq_sphere_radial _ hH, ← lintegral_mul_const _ hGs]
    refine lintegral_congr fun ω => ?_
    have hω : ‖(ω : E3)‖ = 1 := by simp
    rw [← setLIntegral_Ioi_rad, ← lintegral_const_mul _ measurable_rad]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [testH_sphere hω ht, rad]; ring
  rw [e1, ← mul_assoc] at e2
  exact (ENNReal.mul_left_inj c0_ne_zero c0_ne_top).1 e2

/-! ## Signed (Bochner) form (K2B-2: the 6×6 kernel entries are signed)

`sphTime_eq_launchTime` is the measure form of `lintegral_sphere_time_launch`: the push-forward of
`σ ⊗ dt` to `E3 × ℝ` equals the push-forward by `launchT` of `(1 + λ²)⁻¹ dθ dλ ds` on
`(-π, π) × ℝ × ℝ`. From it, `integral_sphere_time_launch` holds for every integrable real `Φ`. -/

open scoped NNReal

/-- The launch-coordinate map `(θ, (λ, s)) ↦ (launchDir λ θ, s √(1 + λ²))`. -/
def launchT (q : ℝ × ℝ × ℝ) : E3 × ℝ := (launchDir q.2.1 q.1, q.2.2 * spd q.2.1)

/-- The launch density `(1 + λ²)⁻¹`. -/
def launchW (q : ℝ × ℝ × ℝ) : ℝ≥0 := Real.toNNReal (1 + q.2.1 ^ 2)⁻¹

theorem continuous_spd : Continuous spd := Real.continuous_sqrt.comp (by fun_prop)

theorem measurable_launchT : Measurable launchT :=
  ((continuous_launchDir.comp (continuous_snd.fst.prodMk continuous_fst)).prodMk
    (continuous_snd.snd.mul (continuous_spd.comp continuous_snd.fst))).measurable

theorem measurable_launchW : Measurable launchW :=
  (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ => (1 + q.2.1 ^ 2)⁻¹).real_toNNReal

/-- The sphere-time measure, pushed to `E3 × ℝ`. -/
def sphTime : Measure (E3 × ℝ) :=
  Measure.map (fun p : Metric.sphere (0 : E3) 1 × ℝ => ((p.1 : E3), p.2)) (sph.prod volume)

/-- The launch-coordinate measure `(1 + λ²)⁻¹ dθ dλ ds` on `(-π, π) × ℝ × ℝ`, pushed by
`launchT`. -/
def launchTime : Measure (E3 × ℝ) :=
  Measure.map launchT
    (((volume.restrict (Ioo (-π) π)).prod (volume : Measure (ℝ × ℝ))).withDensity
      fun q => (launchW q : ℝ≥0∞))

theorem measurable_coeProd :
    Measurable (fun p : Metric.sphere (0 : E3) 1 × ℝ => ((p.1 : E3), p.2)) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

/-- **The two measures agree** (measure form of `lintegral_sphere_time_launch`). -/
theorem sphTime_eq_launchTime : sphTime = launchTime := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hT := measurable_launchT
  rw [sphTime, launchTime, lintegral_map hf measurable_coeProd, lintegral_map hf hT]
  erw [lintegral_withDensity_eq_lintegral_mul _ (measurable_launchW.coe_nnreal_ennreal)
      (hf.comp hT)]
  have hf2 : Measurable fun p : Metric.sphere (0 : E3) 1 × ℝ => f ((p.1 : E3), p.2) :=
    hf.comp measurable_coeProd
  rw [lintegral_prod _ hf2.aemeasurable]
  have hΦ := lintegral_sphere_time_launch hf
  rw [hΦ]
  have hg : Measurable fun q : ℝ × ℝ × ℝ => (launchW q : ℝ≥0∞) * f (launchT q) :=
    measurable_launchW.coe_nnreal_ennreal.mul (hf.comp hT)
  change _ = ∫⁻ q, (launchW q : ℝ≥0∞) * f (launchT q) ∂((volume.restrict (Ioo (-π) π)).prod
    (volume : Measure (ℝ × ℝ)))
  rw [lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun θ => ?_
  have hg' : Measurable fun p : ℝ × ℝ => (launchW (θ, p) : ℝ≥0∞) * f (launchT (θ, p)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod, lintegral_prod _ hg'.aemeasurable]
  rfl

theorem coe_launchW (θ l s : ℝ) : (launchW (θ, l, s) : ℝ) = (1 + l ^ 2)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

/-- Integrability transfers from the sphere side to the launch side. -/
theorem integrable_launch_of_sphere {Φ : E3 × ℝ → ℝ} (hΦm : StronglyMeasurable Φ)
    (hΦ : Integrable (fun p : Metric.sphere (0 : E3) 1 × ℝ => Φ ((p.1 : E3), p.2))
      (sph.prod volume)) :
    Integrable (fun q : ℝ × ℝ × ℝ => launchW q • Φ (launchT q))
      ((volume.restrict (Ioo (-π) π)).prod (volume : Measure (ℝ × ℝ))) := by
  have h1 : Integrable Φ sphTime :=
    (integrable_map_measure hΦm.aestronglyMeasurable measurable_coeProd.aemeasurable).2 hΦ
  have hm : AEStronglyMeasurable Φ launchTime := by
    rw [← sphTime_eq_launchTime]; exact hΦm.aestronglyMeasurable
  rw [sphTime_eq_launchTime] at h1
  have h2 := (integrable_map_measure hm measurable_launchT.aemeasurable).1 h1
  exact (integrable_withDensity_iff_integrable_smul measurable_launchW).1 h2

/-- **LaunchSphereCoV, signed (Bochner) form.** For a strongly measurable `Φ` integrable on
`S² × ℝ`,
`∫_{S²} ∫_ℝ Φ(ω, t) dt dσ = ∫_{-π}^{π} ∫_ℝ ∫_ℝ (1 + λ²)⁻¹ Φ(launchDir λ θ, s √(1 + λ²))`. -/
theorem integral_sphere_time_launch {Φ : E3 × ℝ → ℝ} (hΦm : StronglyMeasurable Φ)
    (hΦ : Integrable (fun p : Metric.sphere (0 : E3) 1 × ℝ => Φ ((p.1 : E3), p.2))
      (sph.prod volume)) :
    ∫ ω, (∫ t, Φ ((ω : E3), t)) ∂sph =
      ∫ θ in Ioo (-π) π, ∫ l, ∫ s, (1 + l ^ 2)⁻¹ * Φ (launchDir l θ, s * spd l) := by
  have hg := integrable_launch_of_sphere hΦm hΦ
  have e1 : ∫ ω, (∫ t, Φ ((ω : E3), t)) ∂sph = ∫ y, Φ y ∂sphTime := by
    rw [sphTime, integral_map measurable_coeProd.aemeasurable hΦm.aestronglyMeasurable,
      integral_prod _ hΦ]
  have hmT : AEStronglyMeasurable Φ launchTime := by
    rw [← sphTime_eq_launchTime]; exact hΦm.aestronglyMeasurable
  rw [e1, sphTime_eq_launchTime, launchTime,
    integral_map measurable_launchT.aemeasurable hmT,
    integral_withDensity_eq_integral_smul measurable_launchW, integral_prod _ hg]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hae := hg.prod_right_ae
  rw [ae_restrict_iff' measurableSet_Ioo] at hae
  filter_upwards [hae] with θ hθ hθmem
  have hθ' := hθ hθmem
  rw [Measure.volume_eq_prod] at hθ'
  rw [Measure.volume_eq_prod, integral_prod _ hθ']
  refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [launchT, NNReal.smul_def, coe_launchW, smul_eq_mul]

end MathlibExt.Analysis.Scattering.LaunchSphereCoV3D
