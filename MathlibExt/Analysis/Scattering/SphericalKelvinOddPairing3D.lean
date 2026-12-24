/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D

/-!
# AH80 rung 7c, part R3: the pairing on the reflected domain (ℝ³)

STATUS: PARTIAL (being written). Plan: `/mnt/project-files/board-1215-sidework/AH80-spherical-kelvin/r7c/PLAN.md`.

`K = kelvin c ρ`, `Ω ⊆ ball c ρ`, `c ∉ Ω`, `‖x - c‖ ≥ d > 0` on `Ω`, `K⁻¹Ω = kelvin c ρ ⁻¹' Ω`.

* **`setIntegral_kelvin_preimage_smul`**, **`integrableOn_kelvin_preimage_iff`**: the change of
  variables `∫_{K⁻¹Ω} g = ∫_Ω (ρ/‖x-c‖)⁶ • g(Kx)` for any normed-space valued `g`, and the same
  for integrability.
* **`disjoint_kelvin_preimage`**: `Ω` and `K⁻¹Ω` are disjoint (one inside, one outside the
  sphere).
* **`memLp_kOdd`**: `K♯` maps `L²(Ω)` to `L²(K⁻¹Ω)` (weight `(ρ/‖x-c‖)⁴ ≤ (ρ/d)⁴`).
* **`integral_odd_weakSol_mul_source_eq_zero`**: if `w ∈ H¹₀(Ω)` solves the partial-data equation
  with source `f` (as in R2) and `u` is an annulus weak solution for the **glued** potential
  `q̃ = 1_Ω q + 1_{K⁻¹Ω} q^K`, with `Ω ∪ K⁻¹Ω` well inside the annulus, then
  `∫_Ω (u + K♯u) f = 0`.

Not yet done: Step A / Step B with partial data and the final orthogonality
`∫_Ω (q₁ - q₂)(u₁ + K♯u₁)(u₂ + K♯u₂) = 0` (NOT ATTACKED).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kelvin_kelvin norm_kelvin_sub)
open MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D
  (lapR integral_weakSol_mul_source_eq_zero memLp_mul_of_bound memLp_h1ValDom continuous_lapR
    hasCompactSupport_lapR memLp_ofReal)
open MathlibExt.Analysis.Scattering.SphericalKelvinCGOUniqueness3D (IsSphWeakSol)
open MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D (sphAnnulus sphAnnulusOpen)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — Geometry and change of variables on `K⁻¹Ω` -/

section Geometry

variable {Ω : Set E3} {c : E3} {ρ : ℝ}

lemma ne_center_of_mem (hcΩ : c ∉ Ω) {x : E3} (hx : x ∈ Ω) : x ≠ c :=
  fun h => hcΩ (h ▸ hx)

lemma ne_center_of_mem_preimage (hcΩ : c ∉ Ω) {y : E3} (hy : y ∈ kelvin c ρ ⁻¹' Ω) : y ≠ c := by
  rintro rfl
  exact hcΩ (by simpa [Set.mem_preimage, kelvin_center] using hy)

lemma kelvin_preimage_eq_image (hcΩ : c ∉ Ω) (hρ : ρ ≠ 0) :
    kelvin c ρ ⁻¹' Ω = EuclideanGeometry.inversion c ρ '' Ω := by
  rw [← kelvin_eq_inversion]
  ext y
  constructor
  · intro hy
    exact ⟨kelvin c ρ y, hy, kelvin_kelvin hρ (ne_center_of_mem_preimage hcΩ hy)⟩
  · rintro ⟨x, hx, rfl⟩
    simpa [Set.mem_preimage, kelvin_kelvin hρ (ne_center_of_mem hcΩ hx)] using hx

lemma hasFDerivWithinAt_inversion_on (hcΩ : c ∉ Ω) (ρ : ℝ) :
    ∀ x ∈ Ω, HasFDerivWithinAt (EuclideanGeometry.inversion c ρ)
      ((ρ / dist x c) ^ 2 • ((ℝ ∙ (x - c))ᗮ.reflection : E3 →L[ℝ] E3)) Ω x := fun _ hx =>
  (EuclideanGeometry.hasFDerivAt_inversion (R := ρ) (ne_center_of_mem hcΩ hx)).hasFDerivWithinAt

lemma measurableSet_kelvin_preimage (hΩ : MeasurableSet Ω) (c : E3) (ρ : ℝ) :
    MeasurableSet (kelvin c ρ ⁻¹' Ω) :=
  measurable_kelvin c ρ hΩ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `∫_{K⁻¹Ω} g = ∫_Ω (ρ/‖x-c‖)⁶ • g(K x)`. -/
theorem setIntegral_kelvin_preimage_smul (hΩ : MeasurableSet Ω) (hcΩ : c ∉ Ω) (hρ : ρ ≠ 0)
    (g : E3 → F) :
    ∫ y in kelvin c ρ ⁻¹' Ω, g y = ∫ x in Ω, (ρ / ‖x - c‖) ^ 6 • g (kelvin c ρ x) := by
  rw [kelvin_preimage_eq_image hcΩ hρ, integral_image_eq_integral_abs_det_fderiv_smul volume hΩ
    (hasFDerivWithinAt_inversion_on hcΩ ρ)
    (EuclideanGeometry.inversion_involutive c hρ).injective.injOn g]
  refine setIntegral_congr_fun hΩ fun x _ => ?_
  simp only [abs_det_inversion_fderiv_rad, kelvin_eq_inversion]

/-- Integrability on `K⁻¹Ω` is integrability of the pull-back on `Ω`. -/
theorem integrableOn_kelvin_preimage_iff (hΩ : MeasurableSet Ω) (hcΩ : c ∉ Ω) (hρ : ρ ≠ 0)
    (g : E3 → F) :
    IntegrableOn g (kelvin c ρ ⁻¹' Ω) ↔
      IntegrableOn (fun x => (ρ / ‖x - c‖) ^ 6 • g (kelvin c ρ x)) Ω := by
  rw [kelvin_preimage_eq_image hcΩ hρ, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hΩ (hasFDerivWithinAt_inversion_on hcΩ ρ)
    (EuclideanGeometry.inversion_involutive c hρ).injective.injOn g]
  simp only [abs_det_inversion_fderiv_rad, kelvin_eq_inversion]

/-- Points of `K⁻¹Ω` lie outside the sphere when `Ω` lies inside. -/
lemma lt_norm_of_mem_preimage (hρ : 0 < ρ) (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ Ω) {y : E3}
    (hy : y ∈ kelvin c ρ ⁻¹' Ω) : ρ < ‖y - c‖ := by
  have hyc := ne_center_of_mem_preimage hcΩ hy
  have hpos : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
  have h := hΩc hy
  rw [Metric.mem_ball, dist_eq_norm, norm_kelvin_sub hyc, div_lt_iff₀ hpos] at h
  nlinarith

lemma disjoint_kelvin_preimage (hρ : 0 < ρ) (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ Ω) :
    Disjoint Ω (kelvin c ρ ⁻¹' Ω) := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h1 := hΩc hx
  rw [Metric.mem_ball, dist_eq_norm] at h1
  linarith [lt_norm_of_mem_preimage hρ hΩc hcΩ hx']

end Geometry


/-! ## Section 2 — `L²` transfer, the complex odd transform and gluing -/

lemma measurable_kOdd (c : E3) (ρ : ℝ) {u : E3 → ℝ} (hu : Measurable u) :
    Measurable (kOdd c ρ u) := by
  unfold kOdd
  exact (measurable_const.div ((measurable_id.sub_const c).norm)).neg.mul
    (hu.comp (measurable_kelvin c ρ))

lemma measurable_qKel (c : E3) (ρ : ℝ) {q : E3 → ℝ} (hq : Measurable q) :
    Measurable (qKel c ρ q) := by
  unfold qKel
  exact ((measurable_const.div ((measurable_id.sub_const c).norm)).pow_const 4).mul
    (hq.comp (measurable_kelvin c ρ))

/-- `K♯ : L²(Ω) → L²(K⁻¹Ω)` when `Ω` stays at distance `d > 0` from the centre. -/
theorem memLp_kOdd {Ω : Set E3} (hΩ : MeasurableSet Ω) {c : E3} (hcΩ : c ∉ Ω) {ρ : ℝ}
    (hρ : 0 < ρ) {d : ℝ} (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - c‖) {u : E3 → ℝ}
    (hum : Measurable u) (hu : MemLp u 2 (μDom Ω)) :
    MemLp (kOdd c ρ u) 2 (μDom (kelvin c ρ ⁻¹' Ω)) := by
  have hm := measurable_kOdd c ρ hum
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  change IntegrableOn _ _ volume
  rw [integrableOn_kelvin_preimage_iff hΩ hcΩ hρ.ne']
  have hu2 : Integrable (fun x => u x ^ 2) (μDom Ω) :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  refine (hu2.const_mul ((ρ / d) ^ 4)).mono' ?_ ?_
  · exact (((measurable_const.div ((measurable_id.sub_const c).norm)).pow_const 6).smul
      ((hm.comp (measurable_kelvin c ρ)).pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hΩ] with x hx
    have hxc := ne_center_of_mem hcΩ hx
    have hr : 0 < ‖x - c‖ := hd.trans_le (hdΩ x hx)
    have heq : (ρ / ‖x - c‖) ^ 6 • kOdd c ρ u (kelvin c ρ x) ^ 2 =
        (ρ / ‖x - c‖) ^ 4 * u x ^ 2 := by
      simp only [kOdd, smul_eq_mul, kelvin_kelvin hρ.ne' hxc, norm_kelvin_sub hxc]
      field_simp
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hρ.le hd (hdΩ x hx)) 4) (sq_nonneg _)

/-- The odd Kelvin transform of a complex function. -/
def kOddC (c : E3) (ρ : ℝ) (u : E3 → ℂ) (y : E3) : ℂ :=
  ((-(ρ / ‖y - c‖) : ℝ) : ℂ) * u (kelvin c ρ y)

/-- Gluing a function on `Ω` with one on `K⁻¹Ω`. -/
def oddGlue (Ω : Set E3) (c : E3) (ρ : ℝ) {F : Type*} [AddZeroClass F] (a b : E3 → F) (x : E3) :
    F :=
  Ω.indicator a x + (kelvin c ρ ⁻¹' Ω).indicator b x

lemma oddGlue_of_mem {Ω : Set E3} {c : E3} {ρ : ℝ} {F : Type*} [AddZeroClass F]
    (hdisj : Disjoint Ω (kelvin c ρ ⁻¹' Ω)) (a b : E3 → F) {x : E3} (hx : x ∈ Ω) :
    oddGlue Ω c ρ a b x = a x := by
  simp [oddGlue, Set.indicator_of_mem hx,
    Set.indicator_of_notMem (Set.disjoint_left.1 hdisj hx)]

lemma oddGlue_of_mem_preimage {Ω : Set E3} {c : E3} {ρ : ℝ} {F : Type*} [AddZeroClass F]
    (hdisj : Disjoint Ω (kelvin c ρ ⁻¹' Ω)) (a b : E3 → F) {x : E3}
    (hx : x ∈ kelvin c ρ ⁻¹' Ω) : oddGlue Ω c ρ a b x = b x := by
  simp [oddGlue, Set.indicator_of_mem hx,
    Set.indicator_of_notMem (Set.disjoint_right.1 hdisj hx)]

/-! ## Section 3 — The pairing on `Ω ∪ K⁻¹Ω` -/

lemma measurable_h1Val {Ω : Set E3} (w : H1Dom Ω) :
    Measurable fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 :=
  (EuclideanSpace.proj (0 : Fin 4)).continuous.measurable.comp
    (Lp.stronglyMeasurable (w.1 : H1DomAmbient Ω)).measurable

/-- `|q̃| ≤ max M 0` everywhere. -/
lemma abs_oddGlue_qKel_le {Ω : Set E3} {c : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ Ω) {q : E3 → ℝ} {M : ℝ}
    (hqM : ∀ x ∈ Ω, |q x| ≤ M) (x : E3) : |oddGlue Ω c ρ q (qKel c ρ q) x| ≤ max M 0 := by
  have hdisj := disjoint_kelvin_preimage hρ hΩc hcΩ
  by_cases hx : x ∈ Ω
  · rw [oddGlue_of_mem hdisj _ _ hx]; exact (hqM x hx).trans (le_max_left _ _)
  · by_cases hx' : x ∈ kelvin c ρ ⁻¹' Ω
    · rw [oddGlue_of_mem_preimage hdisj _ _ hx', qKel, abs_mul]
      have hlt := lt_norm_of_mem_preimage hρ hΩc hcΩ hx'
      have h1 : |(ρ / ‖x - c‖) ^ 4| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) ((div_le_one (hρ.trans hlt)).2 hlt.le)
      calc |(ρ / ‖x - c‖) ^ 4| * |q (kelvin c ρ x)| ≤ 1 * max M 0 :=
            mul_le_mul h1 ((hqM _ hx').trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    · simp [oddGlue, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

/-- **Pairing on the reflected domain.** Let `w ∈ H¹₀(Ω)` solve the partial-data equation
`S_q(w, g) = ∫_Ω f g` for `g ∈ H10DomOff hb (sphere c ρ)`, with `Ω ⊆ ball c ρ` at distance
`d > 0` from `c`, and let `u` be a weak solution on the annulus `A(p; r₁, r₂)` of
`(-Δ + q̃) u = 0`, `q̃ = 1_Ω q + 1_{K⁻¹Ω} q^K`, with `Ω ∪ K⁻¹Ω` at distance `δ` inside the open
annulus. Then `∫_Ω (u + K♯u) f = 0`. -/
theorem integral_odd_weakSol_mul_source_eq_zero {Ω : Set E3} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {c : E3} {ρ : ℝ} (hρ : 0 < ρ) (hΩc : Ω ⊆ Metric.ball c ρ)
    (hcΩ : c ∉ Ω) {d : ℝ} (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - c‖)
    {p : E3} {r₁ r₂ δ : ℝ} (hδ : 0 < δ)
    (hGA : Metric.cthickening δ (Ω ∪ kelvin c ρ ⁻¹' Ω) ⊆ sphAnnulusOpen p r₁ r₂)
    {q : E3 → ℝ} {M : ℝ} (hqm : Measurable q) (hqM : ∀ x ∈ Ω, |q x| ≤ M)
    {qL : Lp ℝ ∞ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q) {w : H1Dom Ω} (hw : w ∈ H10Dom hΩ)
    {f : E3 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (μDom Ω))
    (hwf : ∀ g ∈ H10DomOff hb (Metric.sphere c ρ),
      schrodFormDom Ω qL w g = ∫ x in Ω, f x * (g.1 x : EuclideanSpace ℝ (Fin 4)) 0)
    {u : E3 → ℂ} (hu : IsSphWeakSol p r₁ r₂ (fun x => ((oddGlue Ω c ρ q (qKel c ρ q) x : ℝ) : ℂ)) u) :
    ∫ x in Ω, (u x + kOddC c ρ u x) * (f x : ℂ) = 0 := by
  set K' := kelvin c ρ ⁻¹' Ω with hK'_def
  have hK' : MeasurableSet K' := measurableSet_kelvin_preimage hΩ c ρ
  have hdisj : Disjoint Ω K' := disjoint_kelvin_preimage hρ hΩc hcΩ
  set G := Ω ∪ K' with hG_def
  have hG : MeasurableSet G := hΩ.union hK'
  set wf : E3 → ℝ := fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 with hwf_def
  have hwm : Measurable wf := measurable_h1Val w
  have hw2 : MemLp wf 2 (μDom Ω) := memLp_h1ValDom Ω w
  set M' := max M 0
  have hqK'm : Measurable (qKel c ρ q) := measurable_qKel c ρ hqm
  set qt := oddGlue Ω c ρ q (qKel c ρ q) with hqt_def
  have hqtm : Measurable qt := (hqm.indicator hΩ).add (hqK'm.indicator hK')
  have hqtM : ∀ x, |qt x| ≤ M' := abs_oddGlue_qKel_le hρ hΩc hcΩ hqM
  -- the glued solution and source
  set fK : E3 → ℝ := fun y => (ρ / ‖y - c‖) ^ 4 * kOdd c ρ f y with hfK_def
  have hwK2 : MemLp (kOdd c ρ wf) 2 (μDom K') := memLp_kOdd hΩ hcΩ hρ hd hdΩ hwm hw2
  have hfK2 : MemLp fK 2 (μDom K') := by
    refine memLp_mul_of_bound (q := fun y => (ρ / ‖y - c‖) ^ 4) (M := 1) hK'
      ((measurable_const.div ((measurable_id.sub_const c).norm)).pow_const 4).aestronglyMeasurable
      (fun y hy => ?_) (memLp_kOdd hΩ hcΩ hρ hd hdΩ hfm hf)
    have hlt := lt_norm_of_mem_preimage hρ hΩc hcΩ hy
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) ((div_le_one (hρ.trans hlt)).2 hlt.le)
  set W := oddGlue Ω c ρ wf (kOdd c ρ wf) with hW_def
  set FG := oddGlue Ω c ρ f fK with hFG_def
  have hWv : MemLp W 2 volume :=
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hw2).add
      ((memLp_indicator_iff_restrict hK'.nullMeasurableSet).2 hwK2)
  have hFv : MemLp FG 2 volume :=
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hf).add
      ((memLp_indicator_iff_restrict hK'.nullMeasurableSet).2 hfK2)
  -- the glued function is a distributional solution on `G`
  have hdist : ∀ φ : E3 → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x in G, W x * (-lapR φ x + qt x * φ x) = ∫ x in G, FG x * φ x := by
    intro φ hφ hφc
    have hφ2 : ∀ S : Set E3, MemLp φ 2 (μDom S) := fun S =>
      hφ.continuous.memLp_of_hasCompactSupport hφc
    have hT : ∀ S : Set E3, MeasurableSet S →
        MemLp (fun x => -lapR φ x + qt x * φ x) 2 (μDom S) := fun S hS =>
      ((continuous_lapR hφ).memLp_of_hasCompactSupport (hasCompactSupport_lapR hφc)).neg.add
        (memLp_mul_of_bound hS hqtm.aestronglyMeasurable (fun x _ => hqtM x) (hφ2 S))
    have IW : ∀ S : Set E3, MeasurableSet S →
        IntegrableOn (fun x => W x * (-lapR φ x + qt x * φ x)) S := fun S hS =>
      (hWv.restrict S).integrable_mul (hT S hS)
    have IF : ∀ S : Set E3, IntegrableOn (fun x => FG x * φ x) S := fun S =>
      (hFv.restrict S).integrable_mul (hφ2 S)
    rw [hG_def, setIntegral_union hdisj hK' (IW Ω hΩ) (IW K' hK'),
      setIntegral_union hdisj hK' (IF Ω) (IF K')]
    have e1 : ∫ x in Ω, W x * (-lapR φ x + qt x * φ x) =
        ∫ x in Ω, wf x * (-lapR φ x + q x * φ x) :=
      setIntegral_congr_fun hΩ fun x hx => by
        simp only [hW_def, hqt_def, oddGlue_of_mem hdisj _ _ hx]
    have e2 : ∫ x in K', W x * (-lapR φ x + qt x * φ x) =
        ∫ y in K', kOdd c ρ wf y * (-lapR φ y + qKel c ρ q y * φ y) :=
      setIntegral_congr_fun hK' fun x hx => by
        simp only [hW_def, hqt_def, oddGlue_of_mem_preimage hdisj _ _ hx]
    have e3 : ∫ x in Ω, FG x * φ x = ∫ x in Ω, f x * φ x :=
      setIntegral_congr_fun hΩ fun x hx => by
        simp only [hFG_def, oddGlue_of_mem hdisj _ _ hx]
    have e4 : ∫ x in K', FG x * φ x = ∫ y in K', (ρ / ‖y - c‖) ^ 4 * kOdd c ρ f y * φ y :=
      setIntegral_congr_fun hK' fun x hx => by
        simp only [hFG_def, hfK_def, oddGlue_of_mem_preimage hdisj _ _ hx]
    rw [e1, e2, e3, e4]
    exact odd_kelvin_weak_identity hΩ hb hcΩ hρ hqm.aestronglyMeasurable hqM hqL hw hf hwf hφ hφc
  -- the 7b pairing lemma on `G`
  have hP := integral_weakSol_mul_source_eq_zero hδ hG hGA hqtm.aestronglyMeasurable
    (fun x _ => hqtM x) hu (hWv.restrict G) (hFv.restrict G) hdist
  have hGsub : G ⊆ sphAnnulus p r₁ r₂ := (Metric.self_subset_cthickening G).trans
    (hGA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩)
  have hu2 : ∀ S ⊆ G, MemLp u 2 (μDom S) := fun S hS =>
    hu.1.mono_measure (Measure.restrict_mono (hS.trans hGsub) le_rfl)
  have I1 : Integrable (fun x => u x * (FG x : ℂ)) (μDom Ω) :=
    (hu2 Ω Set.subset_union_left).integrable_mul (memLp_ofReal (hFv.restrict Ω))
  have I2 : Integrable (fun x => u x * (FG x : ℂ)) (μDom K') :=
    (hu2 K' Set.subset_union_right).integrable_mul (memLp_ofReal (hFv.restrict K'))
  rw [hG_def, setIntegral_union hdisj hK' I1 I2] at hP
  have hpt : ∀ x ∈ Ω, (ρ / ‖x - c‖) ^ 6 •
      (u (kelvin c ρ x) * ((fK (kelvin c ρ x) : ℝ) : ℂ)) = kOddC c ρ u x * (f x : ℂ) := by
    intro x hx
    have hxc := ne_center_of_mem hcΩ hx
    have hr : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    simp only [hfK_def, kOdd, kOddC, kelvin_kelvin hρ.ne' hxc, norm_kelvin_sub hxc,
      Complex.real_smul]
    push_cast
    field_simp
  have hK'eq : ∀ x ∈ K', u x * (FG x : ℂ) = u x * ((fK x : ℝ) : ℂ) := fun x hx => by
    simp only [hFG_def, oddGlue_of_mem_preimage hdisj _ _ hx]
  have e5 : ∫ x in Ω, u x * (FG x : ℂ) = ∫ x in Ω, u x * (f x : ℂ) :=
    setIntegral_congr_fun hΩ fun x hx => by simp only [hFG_def, oddGlue_of_mem hdisj _ _ hx]
  have e6 : ∫ x in K', u x * (FG x : ℂ) = ∫ x in Ω, kOddC c ρ u x * (f x : ℂ) := by
    rw [setIntegral_congr_fun hK' hK'eq, setIntegral_kelvin_preimage_smul hΩ hcΩ hρ.ne']
    exact setIntegral_congr_fun hΩ hpt
  have I3 : Integrable (fun x => kOddC c ρ u x * (f x : ℂ)) (μDom Ω) := by
    have h := (IntegrableOn.congr_fun I2 hK'eq hK')
    rw [integrableOn_kelvin_preimage_iff hΩ hcΩ hρ.ne'] at h
    exact h.congr_fun hpt hΩ
  have I4 : Integrable (fun x => u x * (f x : ℂ)) (μDom Ω) :=
    IntegrableOn.congr_fun (s := Ω) I1 (fun x hx => by simp only [hFG_def, oddGlue_of_mem hdisj _ _ hx]) hΩ
  simp_rw [add_mul]
  rw [integral_add I4 I3, ← e5, ← e6, hP]

end MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D
