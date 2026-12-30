/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12SourceOps3D
public import MathlibExt.Analysis.Scattering.HabermanRotationAverage3D

/-!
# The `n = 3` window lemma for the free response (RC1 rung 2a, part 1)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Lemma 2.5 (`lem:free-response-window`) for `n = 3`:

  `𝔸_T ‖𝒬_s(a, τ)‖²_{𝔖₂} ≤ C T^{-1} ‖s‖²_{Ḣ^{-1}}`.

The Hilbert–Schmidt norm of `𝒬_s` is the `L²` norm of its kernel `K(θ', θ)` over the circle
squared; the kernel is a function of `k(θ) - k(θ')` (`k = circleFreq`). This file proves the
estimate for an arbitrary measurable `G ≥ 0` in place of `|K|²` (`window_abstract`):

  `T⁻¹ ∫_T^{2T} ∫_{O(3)} ∫∫ G(k_U(θ) - k_U(θ')) dσ dσ dρ(U) dτ ≤ 3/(4πT) ∫ ‖ξ‖⁻² G(ξ) dξ`,

where `k_U` are the frequencies of the rotated frame `F.map U⁻¹` (`e₃ ↦ U⁻¹ e₃`), `ρ` is the
Haar probability on `O(3)` (`rotRho`), and `σ` is `circleMeasure` (`dθ/2π` on `(0, 2π]`).

## Route (as in the paper, made elementary)

* `‖k(θ) - k(θ')‖ = |τ| c(θ, θ')`, `c = √(2 - 2 cos(θ - θ'))` (`norm_circleFreq_sub`).
* Haberman's (20) (`lintegral_rot_apply`) turns the `O(3)` average into the sphere average
  `g(r) = sphAvg G r` at radius `r = τ c`.
* The substitution `t = τ c` (`avg_comp_mul_le`) bounds the `τ`-average by
  `∫_0^∞ g(t) 1_{cT ≤ t} 2/t dt`; the chord is small on a short arc only
  (`circleMeasure_chord_le`: `σ{θ : c(θ, θ') ≤ δ} ≤ 3δ/2`, from `1 - cos y ≥ 2y²/π²`), so
  integrating over the circle gives `3/T ∫_0^∞ g`.
* Polar coordinates (`lintegral_eq_sphere_radial`): `∫ ‖ξ‖⁻² G = 4π ∫_0^∞ g`.

This replaces the paper's density computation for `ξ = τ(b - c)`; it is the same estimate.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12WindowLemma3D

open MeasureTheory Real Set
open scoped ENNReal InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The chord of the circle -/

/-- The chord `|b(θ) - b(θ')| = √(2 - 2 cos(θ - θ'))`. -/
def chord (θ θ' : ℝ) : ℝ := √(2 - 2 * cos (θ - θ'))

theorem chord_nonneg (θ θ' : ℝ) : 0 ≤ chord θ θ' := sqrt_nonneg _

theorem chord_sq (θ θ' : ℝ) : chord θ θ' ^ 2 = 2 - 2 * cos (θ - θ') := by
  unfold chord
  rw [sq_sqrt]
  linarith [cos_le_one (θ - θ')]

theorem continuous_chord : Continuous fun p : ℝ × ℝ => chord p.1 p.2 := by
  unfold chord; fun_prop

/-- Jordan: `2 - 2 cos y ≥ 4 y²/π²` for `|y| ≤ π`. -/
theorem four_mul_sq_div_le {y : ℝ} (hy : |y| ≤ π) : 4 * y ^ 2 / π ^ 2 ≤ 2 - 2 * cos y := by
  have hc : cos y = 1 - 2 * sin (y / 2) ^ 2 := by
    have h2 := sin_sq_add_cos_sq (y / 2)
    have h3 := cos_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h3
    nlinarith
  have hpi := pi_pos
  have hs : 2 / π * |y / 2| ≤ |sin (y / 2)| := by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y / 2)]
      have := mul_le_sin (x := y / 2) (by linarith) (by rw [abs_of_nonneg h0] at hy; linarith)
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos (by linarith : y / 2 ≤ 0)]
      have := mul_le_sin (x := -(y / 2)) (by linarith)
        (by rw [abs_of_nonpos h0] at hy; linarith)
      rw [sin_neg] at this
      exact this.trans (neg_le_abs _)
  have hs2 : (2 / π * |y / 2|) ^ 2 ≤ sin (y / 2) ^ 2 := by
    rw [← sq_abs (sin (y / 2))]
    exact pow_le_pow_left₀ (by positivity) hs 2
  have he : (2 / π * |y / 2|) ^ 2 = y ^ 2 / π ^ 2 := by
    rw [mul_pow, sq_abs]; field_simp
  rw [he] at hs2
  rw [hc]
  have : 4 * y ^ 2 / π ^ 2 = 4 * (y ^ 2 / π ^ 2) := by ring
  rw [this]
  linarith

/-- A small chord forces `y` close to `0` when `|y| ≤ π`. -/
theorem abs_le_of_two_sub_le {y δ : ℝ} (hδ : 0 ≤ δ) (hy : |y| ≤ π) (h : 2 - 2 * cos y ≤ δ ^ 2) :
    |y| ≤ π * δ / 2 := by
  have h1 := four_mul_sq_div_le hy
  have hpi := pi_pos
  have h2 : y ^ 2 ≤ (π * δ / 2) ^ 2 := by
    have : 4 * y ^ 2 / π ^ 2 ≤ δ ^ 2 := h1.trans h
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  rw [← sq_abs y] at h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h2

/-- The arc where the chord is at most `δ`, for `θ'` in `(0, 2π]`: three short intervals. -/
theorem chord_le_subset {θ' δ : ℝ} (hδ : 0 ≤ δ) (hθ' : θ' ∈ Ioc 0 (2 * π)) :
    {θ | chord θ θ' ≤ δ} ∩ Ioc 0 (2 * π) ⊆
      Icc (θ' - π * δ / 2) (θ' + π * δ / 2) ∪
        Icc (θ' - 2 * π - π * δ / 2) (θ' - 2 * π + π * δ / 2) ∪
        Icc (θ' + 2 * π - π * δ / 2) (θ' + 2 * π + π * δ / 2) := by
  rintro θ ⟨hθc, hθ⟩
  have hc : 2 - 2 * cos (θ - θ') ≤ δ ^ 2 := by
    rw [← chord_sq]
    exact pow_le_pow_left₀ (chord_nonneg _ _) hθc 2
  have hpi := pi_pos
  obtain ⟨h1, h2⟩ := hθ
  obtain ⟨h3, h4⟩ := hθ'
  rcases le_or_gt (θ - θ') π with ha | ha
  · rcases le_or_gt (-π) (θ - θ') with hb | hb
    · have := abs_le_of_two_sub_le hδ (abs_le.mpr ⟨hb, ha⟩) hc
      rw [abs_le] at this
      left; left; constructor <;> linarith
    · -- `θ - θ' < -π`: shift by `2π`
      have hy : |θ - θ' + 2 * π| ≤ π := abs_le.mpr ⟨by linarith, by linarith⟩
      have hc' : 2 - 2 * cos (θ - θ' + 2 * π) ≤ δ ^ 2 := by rwa [cos_add_two_pi]
      have := abs_le_of_two_sub_le hδ hy hc'
      rw [abs_le] at this
      left; right; constructor <;> linarith
  · have hy : |θ - θ' - 2 * π| ≤ π := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc' : 2 - 2 * cos (θ - θ' - 2 * π) ≤ δ ^ 2 := by rwa [cos_sub_two_pi]
    have := abs_le_of_two_sub_le hδ hy hc'
    rw [abs_le] at this
    right; constructor <;> linarith

theorem measurableSet_chord_le (θ' δ : ℝ) : MeasurableSet {θ | chord θ θ' ≤ δ} :=
  measurableSet_le ((continuous_chord.comp (continuous_id.prodMk continuous_const)).measurable)
    measurable_const

/-- **Short arcs**: `σ{θ : c(θ, θ') ≤ δ} ≤ 3δ/2` for `θ' ∈ (0, 2π]`. -/
theorem circleMeasure_chord_le {θ' δ : ℝ} (hδ : 0 ≤ δ) (hθ' : θ' ∈ Ioc 0 (2 * π)) :
    circleMeasure {θ | chord θ θ' ≤ δ} ≤ ENNReal.ofReal (3 * δ / 2) := by
  have hpi := pi_pos
  rw [circleMeasure, smul_apply, Measure.restrict_apply (measurableSet_chord_le θ' δ),
    smul_eq_mul]
  have hvol : volume ({θ | chord θ θ' ≤ δ} ∩ Ioc 0 (2 * π)) ≤ ENNReal.ofReal (3 * (π * δ)) := by
    refine (measure_mono (chord_le_subset hδ hθ')).trans ?_
    refine (measure_union_le (μ := (volume : Measure ℝ)) _ _).trans ?_
    refine (add_le_add_left (measure_union_le (μ := (volume : Measure ℝ)) _ _) _).trans ?_
    have e : ∀ c : ℝ, volume (Icc (c - π * δ / 2) (c + π * δ / 2)) = ENNReal.ofReal (π * δ) := by
      intro c; rw [Real.volume_Icc]; congr 1; ring
    rw [e, e, e, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ENNReal.ofReal (1 / (2 * π)) * volume ({θ | chord θ θ' ≤ δ} ∩ Ioc 0 (2 * π))
      ≤ ENNReal.ofReal (1 / (2 * π)) * ENNReal.ofReal (3 * (π * δ)) := by gcongr
    _ = ENNReal.ofReal (3 * δ / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- The chord vanishes only on a null set. -/
theorem ae_chord_pos {θ' : ℝ} (hθ' : θ' ∈ Ioc 0 (2 * π)) :
    ∀ᵐ θ ∂circleMeasure, 0 < chord θ θ' := by
  have h0 : circleMeasure {θ | chord θ θ' ≤ 0} = 0 := by
    have := circleMeasure_chord_le le_rfl hθ'
    simpa using this
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ => ?_) h0
  simp only [Set.mem_ofPred_eq, not_lt] at hθ ⊢
  exact hθ

theorem ae_mem_Ioc_circleMeasure : ∀ᵐ θ ∂circleMeasure, θ ∈ Ioc 0 (2 * π) := by
  have : circleMeasure ≪ volume.restrict (Ioc 0 (2 * π)) := by
    rw [circleMeasure]; exact Measure.smul_absolutelyContinuous
  exact this (ae_restrict_mem measurableSet_Ioc)

/-! ## The frequencies of the circle and of rotated frames -/

theorem circleFreq_sub (τ : ℝ) (F : HabFrame) (e3 : R3) (θ θ' : ℝ) :
    circleFreq τ F e3 θ - circleFreq τ F e3 θ' =
      τ • ((cos θ - cos θ') • F.e2 + (sin θ - sin θ') • e3) := by
  unfold circleFreq
  rw [← smul_sub, sub_smul, sub_smul]
  congr 1
  abel

/-- `‖k(θ) - k(θ')‖ = |τ| c(θ, θ')` for a unit `e₃ ⊥ e₂`. -/
theorem norm_circleFreq_sub (τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h23 : ⟪F.e2, e3⟫_ℝ = 0) (θ θ' : ℝ) :
    ‖circleFreq τ F e3 θ - circleFreq τ F e3 θ'‖ = |τ| * chord θ θ' := by
  rw [circleFreq_sub, norm_smul, Real.norm_eq_abs]
  congr 1
  set w : R3 := (cos θ - cos θ') • F.e2 + (sin θ - sin θ') • e3
  have hw : ‖w‖ ^ 2 = chord θ θ' ^ 2 := by
    rw [chord_sq, norm_add_sq_real, norm_smul, norm_smul, F.norm_e2, he3, inner_smul_left,
      inner_smul_right, h23, Real.norm_eq_abs, Real.norm_eq_abs, cos_sub]
    simp only [mul_one, mul_zero, conj_trivial]
    rw [sq_abs, sq_abs]
    nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq θ']
  exact (pow_left_inj₀ (norm_nonneg _) (chord_nonneg _ _) two_ne_zero).mp hw

/-- Rotating the frame rotates the frequencies. -/
theorem circleFreq_map (τ : ℝ) (V : R3 ≃ₗᵢ[ℝ] R3) (F : HabFrame) (e3 : R3) (θ : ℝ) :
    circleFreq τ (F.map V) (V e3) θ = V (circleFreq τ F e3 θ) := by
  unfold circleFreq HabFrame.map
  simp only [map_add, map_smul]

theorem continuous_circleFreq_sub (F : HabFrame) (e3 : R3) :
    Continuous fun p : ℝ × ℝ × ℝ => circleFreq p.1 F e3 p.2.1 - circleFreq p.1 F e3 p.2.2 := by
  unfold circleFreq; fun_prop

/-! ## The `τ`-average after the substitution `t = τ c` -/

/-- `T⁻¹ ∫_T^{2T} g(τ c) dτ ≤ ∫_0^∞ g(t) 1_{cT ≤ t} (2/t) dt` for `T, c > 0`. -/
theorem avg_comp_mul_le {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    (ENNReal.ofReal T)⁻¹ * ∫⁻ τ in Icc T (2 * T), g (τ * c) ≤
      ∫⁻ t in Ioi 0, g t * {t | c * T ≤ t}.indicator (fun t => ENNReal.ofReal (2 / t)) t := by
  have himg : (fun τ => τ * c) '' Icc T (2 * T) = Icc (T * c) (2 * T * c) := by
    ext t; constructor
    · rintro ⟨τ, ⟨h1, h2⟩, rfl⟩
      exact ⟨mul_le_mul_of_nonneg_right h1 hc.le, mul_le_mul_of_nonneg_right h2 hc.le⟩
    · rintro ⟨h1, h2⟩
      refine ⟨t / c, ⟨?_, ?_⟩, by field_simp⟩
      · rw [le_div_iff₀ hc]; exact h1
      · rw [div_le_iff₀ hc]; exact h2
  have hderiv : ∀ τ ∈ Icc T (2 * T),
      HasDerivWithinAt (fun τ => τ * c) c (Icc T (2 * T)) τ := by
    intro τ _
    simpa using ((hasDerivAt_id τ).mul_const c).hasDerivWithinAt
  have hinj : InjOn (fun τ => τ * c) (Icc T (2 * T)) := by
    intro a _ b _ hab
    exact mul_right_cancel₀ hc.ne' hab
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv hinj g
  rw [himg, abs_of_pos hc] at hsub
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsub
  have hint : ∫⁻ τ in Icc T (2 * T), g (τ * c) =
      (ENNReal.ofReal c)⁻¹ * ∫⁻ t in Icc (T * c) (2 * T * c), g t := by
    rw [hsub, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hc) ENNReal.ofReal_ne_top,
      one_mul]
  rw [hint, ← mul_assoc, ← lintegral_const_mul' _ _ (by
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simpa using hT))
      (ENNReal.inv_ne_top.mpr (by simpa using hc)))]
  have hIcc : Icc (T * c) (2 * T * c) ⊆ Ioi 0 := fun t ht =>
    lt_of_lt_of_le (by positivity) ht.1
  refine le_trans ?_ (lintegral_mono_set hIcc)
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hmem : t ∈ {t | c * T ≤ t} := by
    have := ht.1
    rw [Set.mem_ofPred_eq]
    linarith
  rw [indicator_of_mem hmem, mul_comm (g t)]
  gcongr
  rw [← ENNReal.ofReal_inv_of_pos hT, ← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) ht0]
  linarith [ht.2]

/-! ## The averaged Hilbert–Schmidt integral -/

/-- The circle integral `∫∫ G(k(θ) - k(θ')) dσ(θ) dσ(θ')`; for `G = |K|²` with `K` the free
response kernel this is `‖𝒬‖²_{𝔖₂}` (kernel `K(θ', θ)`, output `θ'`, input `θ`). -/
def hsCirc (G : R3 → ℝ≥0∞) (τ : ℝ) (F : HabFrame) (e3 : R3) : ℝ≥0∞ :=
  ∫⁻ θ', ∫⁻ θ, G (circleFreq τ F e3 θ - circleFreq τ F e3 θ') ∂circleMeasure ∂circleMeasure

/-- The direction average `𝔼_a`: the Haar average over `O(3)` of the rotated frame
`(F.map U⁻¹, U⁻¹ e₃)`. -/
def dirAvg (Φ : HabFrame → R3 → ℝ≥0∞) (F : HabFrame) (e3 : R3) : ℝ≥0∞ :=
  ∫⁻ U, Φ (F.map (rotU U).symm) ((rotU U).symm e3) ∂rotRho

/-- The radial average `T⁻¹ ∫_T^{2T} Φ(τ) dτ`. -/
def avgT (T : ℝ) (Φ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal T)⁻¹ * ∫⁻ τ in Icc T (2 * T), Φ τ

theorem measurable_sphAvg {G : R3 → ℝ≥0∞} (hG : Measurable G) : Measurable (sphAvg G) := by
  unfold sphAvg
  refine measurable_const.mul ?_
  exact Measurable.lintegral_prod_right'
    (f := fun p : ℝ × Metric.sphere (0 : R3) 1 => G (p.1 • (p.2 : R3)))
    (hG.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)))

theorem continuous_rot_circleFreq_sub (τ : ℝ) (F : HabFrame) (e3 : R3) :
    Continuous fun q : (Rot × ℝ) × ℝ => ((star q.1.1 : Rot) : R3 →L[ℝ] R3)
      (circleFreq τ F e3 q.2 - circleFreq τ F e3 q.1.2) := by
  have hv : Continuous fun q : (Rot × ℝ) × ℝ =>
      circleFreq τ F e3 q.2 - circleFreq τ F e3 q.1.2 :=
    (continuous_circleFreq_sub F e3).comp (f := fun q : (Rot × ℝ) × ℝ => (τ, q.2, q.1.2))
      (continuous_const.prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hU : Continuous fun q : (Rot × ℝ) × ℝ => ((star q.1.1 : Rot) : R3 →L[ℝ] R3) :=
    continuous_subtype_val.comp (continuous_star.comp (continuous_fst.comp continuous_fst))
  exact hU.clm_apply hv

/-- **Direction average** (Haberman (20)): the `O(3)` average of the circle integral is the
circle integral of the sphere average at radius `|τ| c(θ, θ')`. -/
theorem dirAvg_hsCirc {G : R3 → ℝ≥0∞} (hG : Measurable G) (τ : ℝ) (F : HabFrame) {e3 : R3}
    (he3 : ‖e3‖ = 1) (h23 : ⟪F.e2, e3⟫_ℝ = 0) :
    dirAvg (hsCirc G τ) F e3 =
      ∫⁻ θ', ∫⁻ θ, sphAvg G (|τ| * chord θ θ') ∂circleMeasure ∂circleMeasure := by
  unfold dirAvg hsCirc
  simp_rw [circleFreq_map, ← map_sub]
  have hm : Measurable fun q : (Rot × ℝ) × ℝ => G ((rotU q.1.1).symm
      (circleFreq τ F e3 q.2 - circleFreq τ F e3 q.1.2)) := by
    simp_rw [rotU_symm_apply]
    exact hG.comp (continuous_rot_circleFreq_sub τ F e3).measurable
  rw [lintegral_lintegral_swap (f := fun (U : Rot) (θ' : ℝ) => ∫⁻ θ, G ((rotU U).symm
      (circleFreq τ F e3 θ - circleFreq τ F e3 θ')) ∂circleMeasure)
    (Measurable.lintegral_prod_right' (ν := circleMeasure) hm).aemeasurable]
  refine lintegral_congr fun θ' => ?_
  have hm2 : Measurable fun p : Rot × ℝ => G ((rotU p.1).symm
      (circleFreq τ F e3 p.2 - circleFreq τ F e3 θ')) := by
    simp_rw [rotU_symm_apply]
    exact hG.comp ((continuous_rot_circleFreq_sub τ F e3).comp
      (f := fun p : Rot × ℝ => ((p.1, θ'), p.2)) (by fun_prop)).measurable
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun θ => ?_
  rw [lintegral_rot_apply G hG, norm_circleFreq_sub τ F he3 h23]

/-- **The `n = 3` window lemma**, abstract form (paper Lemma 2.5 with `G` for `|K|²`):
`𝔸_T ∫∫ G(k(θ) - k(θ')) ≤ 3/(4πT) ∫ ‖ξ‖⁻² G(ξ) dξ`. -/
theorem window_abstract {G : R3 → ℝ≥0∞} (hG : Measurable G) {T : ℝ} (hT : 0 < T)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h23 : ⟪F.e2, e3⟫_ℝ = 0) :
    avgT T (fun τ => dirAvg (hsCirc G τ) F e3) ≤
      ENNReal.ofReal (3 / (4 * π * T)) * ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * G ξ := by
  have hpi := pi_pos
  set g := sphAvg G with hg_def
  have hgm : Measurable g := measurable_sphAvg hG
  unfold avgT
  -- Step 1: direction average, `|τ| = τ` on `[T, 2T]`
  have h1 : ∫⁻ τ in Icc T (2 * T), dirAvg (hsCirc G τ) F e3 =
      ∫⁻ τ in Icc T (2 * T), ∫⁻ θ', ∫⁻ θ, g (τ * chord θ θ') ∂circleMeasure ∂circleMeasure := by
    refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
    rw [dirAvg_hsCirc hG τ F he3 h23, abs_of_pos (hT.trans_le hτ.1)]
  rw [h1]
  -- Step 2: Tonelli, the `τ` integral innermost
  have hm3 : Measurable fun q : ℝ × ℝ × ℝ => g (q.1 * chord q.2.2 q.2.1) :=
    hgm.comp (measurable_fst.mul
      (continuous_chord.comp (continuous_snd.comp continuous_snd |>.prodMk
        (continuous_fst.comp continuous_snd))).measurable)
  have h2 : ∫⁻ τ in Icc T (2 * T), ∫⁻ θ', ∫⁻ θ, g (τ * chord θ θ') ∂circleMeasure ∂circleMeasure =
      ∫⁻ θ', ∫⁻ θ, (∫⁻ τ in Icc T (2 * T), g (τ * chord θ θ')) ∂circleMeasure ∂circleMeasure := by
    rw [lintegral_lintegral_swap (f := fun (τ θ' : ℝ) => ∫⁻ θ, g (τ * chord θ θ') ∂circleMeasure)
      (Measurable.lintegral_prod_right' (ν := circleMeasure)
        (f := fun q : (ℝ × ℝ) × ℝ => g (q.1.1 * chord q.2 q.1.2))
        (hm3.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
        ).aemeasurable]
    refine lintegral_congr fun θ' => ?_
    exact lintegral_lintegral_swap ((hm3.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd))).aemeasurable)
  rw [h2]
  -- Step 3: the substitution, a.e. on the circle squared
  set w : ℝ → ℝ → ℝ → ℝ≥0∞ := fun θ' θ t =>
    {t | chord θ θ' * T ≤ t}.indicator (fun t => ENNReal.ofReal (2 / t)) t with hw
  have hTne : (ENNReal.ofReal T)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simpa using hT)
  have h3 : (ENNReal.ofReal T)⁻¹ *
      ∫⁻ θ', ∫⁻ θ, (∫⁻ τ in Icc T (2 * T), g (τ * chord θ θ')) ∂circleMeasure ∂circleMeasure ≤
      ∫⁻ θ', ∫⁻ θ, (∫⁻ t in Ioi 0, g t * w θ' θ t) ∂circleMeasure ∂circleMeasure := by
    rw [← lintegral_const_mul' (μ := circleMeasure) _ _ hTne]
    refine lintegral_mono_ae (μ := circleMeasure) ?_
    filter_upwards [ae_mem_Ioc_circleMeasure] with θ' hθ'
    rw [← lintegral_const_mul' (μ := circleMeasure) _ _ hTne]
    refine lintegral_mono_ae (μ := circleMeasure) ?_
    filter_upwards [ae_chord_pos hθ'] with θ hθ
    exact avg_comp_mul_le hT hθ g
  refine h3.trans ?_
  -- Step 4: Tonelli again, the `t` integral outermost
  have hwm : Measurable fun q : ℝ × ℝ × ℝ => g q.1 * w q.2.1 q.2.2 q.1 := by
    refine (hgm.comp measurable_fst).mul ?_
    simp only [hw, Set.indicator_apply, Set.mem_ofPred_eq]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le ((continuous_chord.comp ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd))).mul continuous_const).measurable measurable_fst
    · exact ENNReal.measurable_ofReal.comp (measurable_const.div measurable_fst)
  have h4 : ∫⁻ θ', ∫⁻ θ, (∫⁻ t in Ioi 0, g t * w θ' θ t) ∂circleMeasure ∂circleMeasure =
      ∫⁻ t in Ioi 0, ∫⁻ θ', ∫⁻ θ, g t * w θ' θ t ∂circleMeasure ∂circleMeasure := by
    have hin : ∀ θ', ∫⁻ θ, (∫⁻ t in Ioi 0, g t * w θ' θ t) ∂circleMeasure =
        ∫⁻ t in Ioi 0, ∫⁻ θ, g t * w θ' θ t ∂circleMeasure := fun θ' =>
      lintegral_lintegral_swap (f := fun (θ t : ℝ) => g t * w θ' θ t)
        ((hwm.comp (measurable_snd.prodMk
        (measurable_const.prodMk measurable_fst))).aemeasurable)
    simp_rw [hin]
    exact lintegral_lintegral_swap (f := fun (θ' t : ℝ) => ∫⁻ θ, g t * w θ' θ t ∂circleMeasure)
      ((Measurable.lintegral_prod_right' (ν := circleMeasure)
      (f := fun q : (ℝ × ℝ) × ℝ => g q.1.2 * w q.1.1 q.2 q.1.2)
      (hwm.comp (measurable_fst.snd.prodMk
        (measurable_fst.fst.prodMk measurable_snd))))).aemeasurable
  rw [h4]
  -- Step 5: the short-arc bound
  have h5 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ θ', ∫⁻ θ, g t * w θ' θ t ∂circleMeasure ∂circleMeasure ≤
      ENNReal.ofReal (3 / T) * g t := by
    intro t ht
    have ht0 : 0 < t := ht
    calc ∫⁻ θ', ∫⁻ θ, g t * w θ' θ t ∂circleMeasure ∂circleMeasure
        ≤ ∫⁻ _θ', ENNReal.ofReal (3 / T) * g t ∂circleMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_Ioc_circleMeasure] with θ' hθ'
          have hset : ∀ θ, w θ' θ t =
              {θ | chord θ θ' ≤ t / T}.indicator (fun _ => ENNReal.ofReal (2 / t)) θ := by
            intro θ
            simp only [hw, Set.indicator_apply, Set.mem_ofPred_eq]
            congr 1
            exact propext (le_div_iff₀ hT).symm
          simp_rw [hset]
          rw [lintegral_const_mul _ ((measurable_const.indicator
            (measurableSet_chord_le θ' (t / T)))),
            lintegral_indicator_const (measurableSet_chord_le θ' (t / T)), mul_comm _ (g t)]
          gcongr
          calc ENNReal.ofReal (2 / t) * circleMeasure {θ | chord θ θ' ≤ t / T}
              ≤ ENNReal.ofReal (2 / t) * ENNReal.ofReal (3 * (t / T) / 2) := by
                gcongr; exact circleMeasure_chord_le (by positivity) hθ'
            _ = ENNReal.ofReal (3 / T) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                field_simp
      _ = ENNReal.ofReal (3 / T) * g t := by rw [lintegral_const, measure_univ, mul_one]
  -- Step 6: polar coordinates, `∫ ‖ξ‖⁻² G = 4π ∫_0^∞ g`
  have hHm : Measurable fun ξ : R3 => (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * G ξ :=
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const 2)).inv.mul hG
  have hpolar : ∫⁻ t in Ioi (0 : ℝ), g t =
      (sph Set.univ)⁻¹ * ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * G ξ := by
    rw [lintegral_eq_sphere_radial _ hHm]
    have hin : ∀ ω : Metric.sphere (0 : R3) 1, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
        ((ENNReal.ofReal (‖t • (ω : R3)‖ ^ 2))⁻¹ * G (t • (ω : R3))) =
        ∫⁻ t in Ioi (0 : ℝ), G (t • (ω : R3)) := by
      intro ω
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      have hω : ‖(ω : R3)‖ = 1 := by simp
      rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht0.le, ← mul_assoc,
        ENNReal.mul_inv_cancel (by simpa using ht0.ne') ENNReal.ofReal_ne_top, one_mul]
    simp_rw [hin]
    have hm : Measurable fun p : Metric.sphere (0 : R3) 1 × ℝ => G (p.2 • (p.1 : R3)) :=
      hG.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))
    rw [lintegral_lintegral_swap (f := fun (ω : Metric.sphere (0 : R3) 1) (t : ℝ) =>
      G (t • (ω : R3))) hm.aemeasurable]
    rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right'
      (f := fun p : ℝ × Metric.sphere (0 : R3) 1 => G (p.1 • (p.2 : R3)))
      (hG.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))))]
    rfl
  calc ∫⁻ t in Ioi 0, ∫⁻ θ', ∫⁻ θ, g t * w θ' θ t ∂circleMeasure ∂circleMeasure
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (3 / T) * g t := setLIntegral_mono' measurableSet_Ioi h5
    _ = ENNReal.ofReal (3 / T) * ∫⁻ t in Ioi 0, g t := lintegral_const_mul _ hgm
    _ = ENNReal.ofReal (3 / T) * (sph Set.univ)⁻¹ *
          ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * G ξ := by rw [hpolar, mul_assoc]
    _ = ENNReal.ofReal (3 / (4 * π * T)) * ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * G ξ := by
        congr 1
        rw [sph_univ, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-! ## The free response `𝒬_s` and the window lemma for it -/

/-- `ŝ`-type transform `∫ s(x) e^{i⟨ξ, x⟩} dx` (`= 𝓕⁻ s (ξ/2π)`, `planeFT_eq_fourierInv`). -/
def planeFT (s : R3 → ℂ) (ξ : R3) : ℂ :=
  ∫ x, s x * Complex.exp (Complex.I * (inner ℝ ξ x : ℝ))

/-- The kernel of the free response (Definition 2.4, `(2.7)`): output `θ'`, input `θ`,
`K(θ', θ) = ⟨s, e^{i⟨k(θ) - k(θ'), x⟩}⟩`, so `(𝒬_s g, k) = ∫ s (ℰ g) conj(ℰ k)`. -/
def freeKer (s : R3 → ℂ) (τ : ℝ) (F : HabFrame) (e3 : R3) (θ' θ : ℝ) : ℂ :=
  planeFT s (circleFreq τ F e3 θ - circleFreq τ F e3 θ')

/-- `‖𝒬_s(a, τ)‖²_{𝔖₂}`: the squared `L²` norm of the kernel over the circle squared. -/
def hsFree (s : R3 → ℂ) (τ : ℝ) (F : HabFrame) (e3 : R3) : ℝ≥0∞ :=
  ∫⁻ θ', ∫⁻ θ, ‖freeKer s τ F e3 θ' θ‖ₑ ^ 2 ∂circleMeasure ∂circleMeasure

/-- `∫ ‖ξ‖⁻² |∫ s e^{i⟨ξ,x⟩}|² dξ`; in the paper's unitary normalization this is
`(2π)³ ‖s‖²_{Ḣ^{-1}}`. -/
def hdotNegOneSq (s : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * ‖planeFT s ξ‖ₑ ^ 2

theorem planeFT_eq_fourierInv (s : R3 → ℂ) (ξ : R3) :
    planeFT s ξ = FourierTransformInv.fourierInv s ((2 * π)⁻¹ • ξ) := by
  rw [Real.fourierInv_eq', planeFT]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, inner_smul_right, real_inner_comm x ξ]
  rw [mul_comm (s x)]
  congr 2
  have hpi : (2 * π) ≠ 0 := by positivity
  push_cast
  field_simp

theorem continuous_planeFT {s : R3 → ℂ} (hs : Integrable s) : Continuous (planeFT s) := by
  unfold planeFT
  refine continuous_of_dominated (bound := fun x => ‖s x‖) (fun ξ => ?_) (fun ξ => ?_)
    hs.norm (Filter.Eventually.of_forall fun x => ?_)
  · exact hs.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  · fun_prop

/-- **The `n = 3` window lemma** (arXiv:2612.17170v3, Lemma 2.5, `n = 3`) for an integrable `s`:
`𝔸_T ‖𝒬_s(a, τ)‖²_{𝔖₂} ≤ 3/(4πT) ∫ ‖ξ‖⁻² |ŝ(ξ)|² dξ`
(`= 6π²/T ‖s‖²_{Ḣ^{-1}}` in the paper's normalization). -/
theorem window_free {s : R3 → ℂ} (hs : Integrable s) {T : ℝ} (hT : 0 < T)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h23 : ⟪F.e2, e3⟫_ℝ = 0) :
    avgT T (fun τ => dirAvg (hsFree s τ) F e3) ≤
      ENNReal.ofReal (3 / (4 * π * T)) * hdotNegOneSq s :=
  window_abstract (G := fun ξ => ‖planeFT s ξ‖ₑ ^ 2)
    ((continuous_planeFT hs).eNorm.measurable.pow_const 2) hT F he3 h23

end MathlibExt.Analysis.Scattering.W12WindowLemma3D
