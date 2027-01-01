/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Chord integrals of weak potentials vanish along almost every launch (C1 of `nullSub`)

For a weak field `w = (w₁, w₂)` on `ℝ³` (a complex one-form `w₁` with its claimed gradient `w₂`)
and a continuous bilinear `Γ`, the chord integrand of `d^s w` is

  `pair Γ (w z) z v = w₂(z) v v − w₁(z) (Γ z v v)`,

which along a `Γ`-geodesic (`γ' = v`, `v' = −Γ(γ, v, v)`) is `d/dt [w₁(γ t)(v t)]` when `w₁` is
`C¹` and `w₂ = D w₁`. This file proves, with mathlib only:

* `integral_pair_smooth_eq_zero` (the smooth case, FTC): for `C¹` `φ` with `tsupport φ` in the
  ball `‖z‖ < R`, every geodesic segment `[a, b]` whose ends lie outside the ball has
  `∫_{[a,b]} 1_{B_R}(γ) · pair Γ (φ, Dφ)(γ) γ v = 0`;
* `lintegral_launch_le` (Tonelli with a launch-time density bound);
* `ae_integral_pair_eq_zero_of_approx` (the limit): if smooth fields `g k` approximate an
  a.e.-strongly measurable `u` summably in `L¹(ℝ³)`, and every `g k` has vanishing chord
  integrals, then for ν-almost every launch of a family of bounded launch-time density, the chord
  integral of `u` vanishes on EVERY chord of its curve (non-integrable chords read `0`, as a
  Bochner integral).

The a.e. set does not depend on the chord. The mollifier approximation of a weak potential by
such `g k` and the wiring to `GlobalTensorRigidity3D.TensorRigidityInputs.nullSub` are separate.

No mathematical novelty is claimed: this is the fundamental theorem of calculus along curves and
the standard Fubini / Borel–Cantelli argument behind absolute continuity on almost every curve
(B. Fuglede, Acta Math. 98 (1957)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordFTCWeak3D

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A weak field: a complex one-form with its (claimed) gradient, as `UCOnTau3D.EField`. -/
abbrev EField := (E3 →L[ℝ] ℂ) × (E3 →L[ℝ] E3 →L[ℝ] ℂ)

/-- Instance search on the product of operator spaces times out; these name the instances. -/
instance instNormedAddCommGroupEField : NormedAddCommGroup EField := Prod.normedAddCommGroup

instance instContinuousSubEField : ContinuousSub EField := IsTopologicalAddGroup.to_continuousSub

/-- **The chord integrand** of `d^s w` at `z` in direction `v`:
`w₂ v v − w₁ (Γ z v v)` (twice the symmetric part, halved: `edsE Γ w z v v / 2`). -/
def pair (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (y : EField) (z v : E3) : ℂ :=
  y.2 v v - y.1 (Γ z v v)

theorem pair_sub (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (y y' : EField) (z v : E3) :
    pair Γ y z v - pair Γ y' z v = pair Γ (y - y') z v := by
  simp only [pair, Prod.fst_sub, Prod.snd_sub, sub_apply]
  ring

theorem norm_pair_le (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (y : EField) (z v : E3) :
    ‖pair Γ y z v‖ ≤ (‖v‖ ^ 2 + ‖Γ z v v‖) * ‖y‖ := by
  have h2 : ‖y.2 v v‖ ≤ ‖y‖ * ‖v‖ ^ 2 := by
    calc ‖y.2 v v‖ ≤ ‖y.2 v‖ * ‖v‖ := (y.2 v).le_opNorm v
      _ ≤ ‖y.2‖ * ‖v‖ * ‖v‖ := by gcongr; exact y.2.le_opNorm v
      _ ≤ ‖y‖ * ‖v‖ ^ 2 := by
        rw [sq, ← mul_assoc]; gcongr; exact norm_snd_le y
  have h1 : ‖y.1 (Γ z v v)‖ ≤ ‖y‖ * ‖Γ z v v‖ :=
    (y.1.le_opNorm _).trans (by gcongr; exact norm_fst_le y)
  calc ‖pair Γ y z v‖ ≤ ‖y.2 v v‖ + ‖y.1 (Γ z v v)‖ := norm_sub_le _ _
    _ ≤ ‖y‖ * ‖v‖ ^ 2 + ‖y‖ * ‖Γ z v v‖ := add_le_add h2 h1
    _ = (‖v‖ ^ 2 + ‖Γ z v v‖) * ‖y‖ := by ring

theorem continuous_pair {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : Continuous Γ) :
    Continuous fun p : EField × E3 × E3 => pair Γ p.1 p.2.1 p.2.2 := by
  unfold pair
  fun_prop

/-- The chord integrand of a field along a curve, with the indicator of the ball `‖z‖ < R`. -/
def chordFn (R : ℝ) (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (w : E3 → EField) (γ v : ℝ → E3) (t : ℝ) :
    ℂ :=
  (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (γ t) * pair Γ (w (γ t)) (γ t) (v t)

/-- A `Γ`-geodesic segment on `[a, b]` with velocity `v` (the shape of
`ShellGlobalChart3D.IsGGeodesicOn`, with `Γ` as a bilinear map). -/
def IsGeodOn (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (γ v : ℝ → E3) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t ∧
    HasDerivWithinAt v (-Γ (γ t) (v t) (v t)) (Icc a b) t

/-- The chord integrand of a continuous field along measurable curve data is strongly
measurable. -/
theorem stronglyMeasurable_chordFn {R : ℝ} {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : Continuous Γ)
    {w : E3 → EField} (hw : StronglyMeasurable w) {γ v : ℝ → E3} (hγ : Measurable γ)
    (hv : Measurable v) : StronglyMeasurable (chordFn R Γ w γ v) := by
  have hind : Measurable fun t => (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (γ t) :=
    (measurable_const.indicator measurableSet_ball).comp hγ
  have h2 : StronglyMeasurable fun t => pair Γ (w (γ t)) (γ t) (v t) :=
    (continuous_pair hΓ).comp_stronglyMeasurable
      ((hw.comp_measurable hγ).prodMk (hγ.stronglyMeasurable.prodMk hv.stronglyMeasurable))
  exact hind.stronglyMeasurable.mul h2

/-! ## The smooth case: the fundamental theorem of calculus along a geodesic -/

/-- **The smooth case.** For `φ` of class `C¹` with `tsupport φ ⊆ B_R`, along a `Γ`-geodesic
segment `[a, b]` with both ends outside `B_R`, the chord integral of `(φ, Dφ)` is `0`: the
integrand is `d/dt [φ(γ t)(v t)]`, which vanishes at both ends. -/
theorem integral_pair_smooth_eq_zero {R : ℝ} {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3}
    (hΓ : Continuous Γ) {φ : E3 → E3 →L[ℝ] ℂ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ Metric.ball 0 R) {γ v : ℝ → E3} {a b : ℝ} (hab : a ≤ b)
    (hg : IsGeodOn Γ γ v a b) (ha : γ a ∉ Metric.ball 0 R) (hb : γ b ∉ Metric.ball 0 R) :
    ∫ t in Icc a b, chordFn R Γ (fun z => (φ z, fderiv ℝ φ z)) γ v t = 0 := by
  have hγc : ContinuousOn γ (Icc a b) := fun t ht => (hg t ht).1.continuousWithinAt
  have hvc : ContinuousOn v (Icc a b) := fun t ht => (hg t ht).2.continuousWithinAt
  have hφd : ∀ z, HasFDerivAt φ (fderiv ℝ φ z) z := fun z =>
    (hφ.differentiable one_ne_zero z).hasFDerivAt
  -- the integrand without the indicator
  set f' : ℝ → ℂ := fun t => pair Γ (φ (γ t), fderiv ℝ φ (γ t)) (γ t) (v t)
  have hind : ∀ t, chordFn R Γ (fun z => (φ z, fderiv ℝ φ z)) γ v t = f' t := by
    intro t
    by_cases ht : γ t ∈ Metric.ball (0 : E3) R
    · simp [chordFn, f', Set.indicator_of_mem ht]
    · have h0 : γ t ∉ tsupport φ := fun h => ht (hsupp h)
      have e1 : φ (γ t) = 0 := image_eq_zero_of_notMem_tsupport h0
      have e2 : fderiv ℝ φ (γ t) = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) h0
      simp [chordFn, f', Set.indicator_of_notMem ht, pair, e1, e2]
  simp_rw [hind]
  -- the primitive
  set F : ℝ → ℂ := fun t => φ (γ t) (v t)
  have hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (f' t) (Icc a b) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => φ (γ s)) (fderiv ℝ φ (γ t) (v t)) (Icc a b) t :=
      (hφd (γ t)).comp_hasDerivWithinAt t (hg t ht).1
    have h2 := h1.clm_apply (hg t ht).2
    convert h2 using 1
    simp [f', pair, sub_eq_add_neg]
  have hFc : ContinuousOn F (Icc a b) := fun t ht => (hF t ht).continuousWithinAt
  have hf'c : ContinuousOn f' (Icc a b) := by
    have hp := continuous_pair hΓ
    have hφc : Continuous φ := hφ.continuous
    have hdc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    exact hp.comp_continuousOn (((hφc.comp_continuousOn hγc).prodMk
      (hdc.comp_continuousOn hγc)).prodMk (hγc.prodMk hvc))
  have hFa : F a = 0 := by
    have : φ (γ a) = 0 := image_eq_zero_of_notMem_tsupport fun h => ha (hsupp h)
    simp [F, this]
  have hFb : F b = 0 := by
    have : φ (γ b) = 0 := image_eq_zero_of_notMem_tsupport fun h => hb (hsupp h)
    simp [F, this]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hFc
      (fun t ht => ((hF t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
      (hf'c.intervalIntegrable_of_Icc hab), hFa, hFb, sub_zero]

/-! ## Tonelli with a launch-time density bound -/

/-- **Launch-time Tonelli.** If `ν.map (γ · t) ≤ C • volume` for `|t| ≤ T`, then
`∫ν ∫_{[-T,T]} h(γ m t) dt ≤ 2T · C · ∫ h`. -/
theorem lintegral_launch_le {Λ : Type*} [MeasurableSpace Λ] (ν : Measure Λ) [SFinite ν]
    (γ : Λ → ℝ → E3) (hγ : Measurable fun p : Λ × ℝ => γ p.1 p.2) {T : ℝ} {C : ℝ≥0∞}
    (hC : ∀ t, |t| ≤ T → ν.map (fun m => γ m t) ≤ C • volume) {h : E3 → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ m, (∫⁻ t in Icc (-T) T, h (γ m t)) ∂ν ≤ ENNReal.ofReal (2 * T) * (C * ∫⁻ z, h z) := by
  have hm : Measurable (Function.uncurry fun m t => h (γ m t)) := hh.comp hγ
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hin : ∀ t ∈ Icc (-T) T, ∫⁻ m, h (γ m t) ∂ν ≤ C * ∫⁻ z, h z := by
    intro t ht
    have hγt : Measurable fun m => γ m t := hγ.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_map hh hγt]
    calc ∫⁻ z, h z ∂(ν.map fun m => γ m t) ≤ ∫⁻ z, h z ∂(C • volume) :=
          lintegral_mono' (hC t (abs_le.2 ht)) le_rfl
      _ = C * ∫⁻ z, h z := lintegral_smul_measure _ _
  calc ∫⁻ t in Icc (-T) T, ∫⁻ m, h (γ m t) ∂ν
      ≤ ∫⁻ _ in Icc (-T) T, C * ∫⁻ z, h z := setLIntegral_mono measurable_const hin
    _ = ENNReal.ofReal (2 * T) * (C * ∫⁻ z, h z) := by
      rw [setLIntegral_const, Real.volume_Icc, mul_comm]
      congr 2; ring

/-! ## The limit -/

/-- **Borel–Cantelli for integrals**: a summable sequence of integrals of measurable functions
tends to `0` pointwise almost everywhere. -/
theorem ae_tendsto_zero_of_tsum_lintegral {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ}
    {F : ℕ → Λ → ℝ≥0∞} (hF : ∀ k, Measurable (F k)) (hs : ∑' k, ∫⁻ m, F k m ∂ν ≠ ∞) :
    ∀ᵐ m ∂ν, Tendsto (fun k => F k m) atTop (𝓝 0) := by
  have h1 : ∫⁻ m, ∑' k, F k m ∂ν ≠ ∞ := by
    rwa [lintegral_tsum fun k => (hF k).aemeasurable]
  filter_upwards [ae_lt_top (Measurable.tsum hF) h1] with m hm
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hm.ne

/-- **The limit step.** Let `ν` be an s-finite launch measure with jointly measurable curves `γ`
and velocities `v` whose launch-time pushforwards have bounded density on every bounded time
interval. Let `g k` be continuous fields with `∑ₖ ∫ ‖g k − u‖ < ∞` and `u` a.e.-strongly
measurable. Let `P m a b` be any chord condition under which `γ m` and `v m` are continuous on
`[a, b]`, and assume every `g k` has vanishing chord integrals on every chord. Then for ν-a.e.
launch, on every chord, the chord integrand of `u` is integrable and its integral vanishes. -/
theorem ae_integral_pair_eq_zero_of_approx {Λ : Type*} [MeasurableSpace Λ] (ν : Measure Λ)
    [SFinite ν] (γ v : Λ → ℝ → E3) (hγ : Measurable fun p : Λ × ℝ => γ p.1 p.2)
    (hv : Measurable fun p : Λ × ℝ => v p.1 p.2)
    (hdens : ∀ T : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t, |t| ≤ T → ν.map (fun m => γ m t) ≤ C • volume)
    {R : ℝ} {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : Continuous Γ)
    {u : E3 → EField} (hu : AEStronglyMeasurable u volume) {g : ℕ → E3 → EField}
    (hgc : ∀ k, Continuous (g k)) (hsum : ∑' k, ∫⁻ z, ‖g k z - u z‖ₑ ≠ ∞)
    (P : Λ → ℝ → ℝ → Prop)
    (hP : ∀ m a b, P m a b → ContinuousOn (γ m) (Icc a b) ∧ ContinuousOn (v m) (Icc a b))
    (hk : ∀ k m a b, P m a b → ∫ t in Icc a b, chordFn R Γ (g k) (γ m) (v m) t = 0) :
    ∀ᵐ m ∂ν, ∀ a b, P m a b → IntegrableOn (chordFn R Γ u (γ m) (v m)) (Icc a b) ∧
      ∫ t in Icc a b, chordFn R Γ u (γ m) (v m) t = 0 := by
  -- a measurable representative and its null exceptional set
  set u' := hu.mk u
  set N := toMeasurable volume {z | u z ≠ u' z}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]; exact hu.ae_eq_mk
  have hγt : ∀ m, Measurable (γ m) := fun m => hγ.comp (measurable_const.prodMk measurable_id)
  have hvt : ∀ m, Measurable (v m) := fun m => hv.comp (measurable_const.prodMk measurable_id)
  -- the density constants
  choose C hCtop hC using fun n : ℕ => hdens n
  -- (i) a.e. launch meets `N` at a null set of times in `[-n, n]`
  have hmiss : ∀ᵐ m ∂ν, ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Icc (-(n : ℝ)) n)), γ m t ∉ N := by
    rw [ae_all_iff]
    intro n
    have hle := lintegral_launch_le ν γ hγ (hC n) (measurable_one.indicator hNm)
    rw [lintegral_indicator hNm, setLIntegral_measure_zero _ _ hN0, mul_zero, mul_zero,
      nonpos_iff_eq_zero] at hle
    have hmeas : Measurable fun m => ∫⁻ t in Icc (-(n : ℝ)) n, N.indicator 1 (γ m t) :=
      ((measurable_one.indicator hNm).comp hγ).lintegral_prod_right'
    filter_upwards [(lintegral_eq_zero_iff hmeas).1 hle] with m hm
    have hm' : ∫⁻ t in Icc (-(n : ℝ)) n, N.indicator 1 (γ m t) = 0 := hm
    have hm'' := (lintegral_eq_zero_iff ((measurable_one.indicator hNm).comp (hγt m))).1 hm'
    filter_upwards [hm''] with t ht
    intro htN
    simp [Set.indicator_of_mem htN] at ht
  -- (ii) the errors along the curves tend to `0`, for a.e. launch and every `n`
  set D : ℕ → E3 → ℝ≥0∞ := fun k z => ‖g k z - u' z‖ₑ
  have hDm : ∀ k, Measurable (D k) := fun k =>
    ((hgc k).stronglyMeasurable.sub hu.stronglyMeasurable_mk).eNorm
  have hDint : ∀ k, ∫⁻ z, D k z = ∫⁻ z, ‖g k z - u z‖ₑ := fun k =>
    lintegral_congr_ae (by filter_upwards [hu.ae_eq_mk] with z hz; simp [D, u', hz])
  have herr : ∀ᵐ m ∂ν, ∀ n : ℕ,
      Tendsto (fun k => ∫⁻ t in Icc (-(n : ℝ)) n, D k (γ m t)) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro n
    refine ae_tendsto_zero_of_tsum_lintegral (fun k => ((hDm k).comp hγ).lintegral_prod_right') ?_
    refine ne_top_of_le_ne_top ?_ (CompleteLattice.summable.tsum_le_tsum (fun k =>
      lintegral_launch_le ν γ hγ (hC n) (hDm k)) CompleteLattice.summable)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    simp_rw [hDint]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hCtop n) hsum)
  -- (iii) on a good launch, every chord
  filter_upwards [hmiss, herr] with m hm he a b hPab
  obtain ⟨hγc, hvc⟩ := hP m a b hPab
  set f : ℝ → ℂ := chordFn R Γ u (γ m) (v m)
  by_cases hab : a ≤ b
  swap
  · rw [Icc_eq_empty hab, Measure.restrict_empty, integral_zero_measure]
    exact ⟨integrableOn_empty, rfl⟩
  -- the time box and the bound of the integrand's coefficient on the chord
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max |a| |b| ≤ n := exists_nat_ge _
  have hsub : Icc a b ⊆ Icc (-(n : ℝ)) n := by
    intro t ht
    have h1 : |a| ≤ n := (le_max_left _ _).trans hn
    have h2 : |b| ≤ n := (le_max_right _ _).trans hn
    exact ⟨by linarith [ht.1, neg_abs_le a], by linarith [ht.2, le_abs_self b]⟩
  have hKc : ContinuousOn (fun t => ‖v m t‖ ^ 2 + ‖Γ (γ m t) (v m t) (v m t)‖) (Icc a b) := by
    have h1 : ContinuousOn (fun t => Γ (γ m t) (v m t) (v m t)) (Icc a b) :=
      (((hΓ.comp_continuousOn hγc).clm_apply hvc).clm_apply hvc)
    exact (hvc.norm.pow 2).add h1.norm
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a ⟨le_rfl, hab⟩)
  -- the pointwise error bound
  set fk : ℕ → ℝ → ℂ := fun k => chordFn R Γ (g k) (γ m) (v m)
  have hbound : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ‖f t - fk k t‖ₑ ≤ ENNReal.ofReal K * D k (γ m t) := by
    intro k
    have hmiss' := ae_restrict_of_ae_restrict_of_subset hsub (hm n)
    filter_upwards [hmiss', ae_restrict_mem measurableSet_Icc] with t ht htI
    have hue : u (γ m t) = u' (γ m t) := by
      by_contra hne
      exact ht (subset_toMeasurable _ _ hne)
    have hKt : ‖v m t‖ ^ 2 + ‖Γ (γ m t) (v m t) (v m t)‖ ≤ K := by
      have := hK t htI
      rwa [Real.norm_of_nonneg (by positivity)] at this
    have hpt : ‖f t - fk k t‖ ≤ K * ‖g k (γ m t) - u' (γ m t)‖ := by
      simp only [f, fk, chordFn, ← mul_sub, pair_sub, hue]
      calc _ ≤ 1 * ‖pair Γ (u' (γ m t) - g k (γ m t)) (γ m t) (v m t)‖ := by
            rw [norm_mul]; gcongr
            by_cases hb : γ m t ∈ Metric.ball (0 : E3) R <;> simp [hb]
        _ ≤ (‖v m t‖ ^ 2 + ‖Γ (γ m t) (v m t) (v m t)‖) * ‖u' (γ m t) - g k (γ m t)‖ := by
            rw [one_mul]; exact norm_pair_le _ _ _ _
        _ ≤ K * ‖g k (γ m t) - u' (γ m t)‖ := by
            rw [norm_sub_rev]; gcongr
    simp only [D]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal hpt
  -- measurability of the approximating integrands
  have hfkm : ∀ k, StronglyMeasurable (fk k) := by
    intro k
    exact stronglyMeasurable_chordFn hΓ (hgc k).stronglyMeasurable (hγt m) (hvt m)
  -- the errors on the chord tend to `0`
  have hlim : Tendsto (fun k => ENNReal.ofReal K * ∫⁻ t in Icc a b, D k (γ m t)) atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) (he n)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun k => ?_
    gcongr
  have hlint : ∀ k, ∫⁻ t in Icc a b, ‖f t - fk k t‖ₑ ≤
      ENNReal.ofReal K * ∫⁻ t in Icc a b, D k (γ m t) := fun k =>
    calc ∫⁻ t in Icc a b, ‖f t - fk k t‖ₑ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal K * D k (γ m t) :=
          lintegral_mono_ae (hbound k)
      _ = ENNReal.ofReal K * ∫⁻ t in Icc a b, D k (γ m t) :=
          lintegral_const_mul _ ((hDm k).comp (hγt m))
  -- the chord integrand of `u` is integrable: it is within finite `L¹` distance of a bounded one
  have hfm : AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
    refine (stronglyMeasurable_chordFn (R := R) hΓ hu.stronglyMeasurable_mk (hγt m)
      (hvt m)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hm n)] with t ht
    have hue : u (γ m t) = u' (γ m t) := by
      by_contra hne
      exact ht (subset_toMeasurable _ _ hne)
    simp only [f, chordFn, hue, u']
  have hki : ∀ k, IntegrableOn (fk k) (Icc a b) := by
    intro k
    have hgc' : ContinuousOn (fun t => g k (γ m t)) (Icc a b) :=
      (hgc k).comp_continuousOn hγc
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc'
    refine IntegrableOn.of_bound measure_Icc_lt_top (hfkm k).aestronglyMeasurable (K * M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hKt : ‖v m t‖ ^ 2 + ‖Γ (γ m t) (v m t) (v m t)‖ ≤ K := by
      have := hK t ht
      rwa [Real.norm_of_nonneg (by positivity)] at this
    calc ‖fk k t‖ ≤ 1 * ‖pair Γ (g k (γ m t)) (γ m t) (v m t)‖ := by
          simp only [fk, chordFn]; rw [norm_mul]; gcongr
          by_cases hb : γ m t ∈ Metric.ball (0 : E3) R <;> simp [hb]
      _ ≤ (‖v m t‖ ^ 2 + ‖Γ (γ m t) (v m t) (v m t)‖) * ‖g k (γ m t)‖ := by
          rw [one_mul]; exact norm_pair_le _ _ _ _
      _ ≤ K * M := by gcongr; exact hM t ht
  have hint : IntegrableOn f (Icc a b) := by
    obtain ⟨k, hk1⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
    have hfin : ∫⁻ t in Icc a b, ‖f t - fk k t‖ₑ < ∞ :=
      ((hlint k).trans_lt hk1).trans ENNReal.one_lt_top
    have hdi : IntegrableOn (fun t => f t - fk k t) (Icc a b) :=
      ⟨hfm.sub (hfkm k).aestronglyMeasurable, hfin⟩
    have h := hdi.add (hki k)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Icc
    simp
  refine ⟨hint, ?_⟩
  -- conclude: `‖∫ f‖ₑ ≤ K · ∫ D k (γ)` for every `k`
  have hle : ∀ k, ‖∫ t in Icc a b, f t‖ₑ ≤ ENNReal.ofReal K * ∫⁻ t in Icc a b, D k (γ m t) := by
    intro k
    have heq : ∫ t in Icc a b, f t = ∫ t in Icc a b, (f t - fk k t) := by
      rw [integral_sub hint (hki k), hk k m a b hPab, sub_zero]
    rw [heq]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (hlint k)
  have h0 : ‖∫ t in Icc a b, f t‖ₑ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hle)
  exact eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h0)

/-- **The chord pushforward is `≪` Lebesgue** (nForm wiring, RULING_UNITFAM Q2 (i)): under the
density bound of `lintegral_launch_le`, the image of `ν ⊗ vol|_[-T, T]` under `(m, t) ↦ γ_m(t)` puts
no mass on a Lebesgue-null set. With `ChordLaunchTransfer3D.ae_ae_not_mem_of_map_ac` it makes a.e.
chord miss a null set at a.e. time. -/
theorem map_launch_ac {Λ : Type*} [MeasurableSpace Λ] (ν : Measure Λ) [SFinite ν]
    (γ : Λ → ℝ → E3) (hγ : Measurable fun p : Λ × ℝ => γ p.1 p.2) {T : ℝ} {C : ℝ≥0∞}
    (hC : ∀ t, |t| ≤ T → ν.map (fun m => γ m t) ≤ C • volume) :
    (ν.prod (volume.restrict (Icc (-T) T))).map (fun p : Λ × ℝ => γ p.1 p.2) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hγ hN, Measure.prod_apply (hγ hN)]
  have h := lintegral_launch_le ν γ hγ hC (h := N.indicator 1) (measurable_one.indicator hN)
  rw [lintegral_indicator_one hN, hN0, mul_zero, mul_zero, nonpos_iff_eq_zero] at h
  rw [← h]
  refine lintegral_congr fun m => ?_
  have hmN : MeasurableSet {t : ℝ | γ m t ∈ N} := (hγ.comp measurable_prodMk_left) hN
  change _ = ∫⁻ t in Icc (-T) T, ({t : ℝ | γ m t ∈ N}).indicator 1 t
  rw [lintegral_indicator_one hmN]
  rfl

end MathlibExt.Analysis.Scattering.ChordFTCWeak3D
