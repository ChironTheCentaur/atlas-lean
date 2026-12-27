/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Avg3D
public import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-!
# Haberman's (pavg) at `p = 2`: frame averages of two anisotropic norms of `∇A`

In the frame `U` write `y_j = ⟨ξ, U e_j⟩`. For `0 < σ < 1/2`:

* `wt12 σ U ξ = (1 + y₀² + y₁²)^{-(1-σ)}`, the symbol of `⟨∇₁₂⟩^{-2+2σ}`;
* `wtMix σ U ξ = (1 + y₀²)^{-(1/2-σ)} (1 + y₁²)^{-(1/2-σ)}`, the symbol of
  `⟨∇₁⟩^{-1+2σ} ⟨∇₂⟩^{-1+2σ}`.

`lintegral_rot_wt12_le` and `lintegral_rot_wtMix_le`: there is `C < ∞` with, for every `ξ`,
`∫_{O(3)} |ξ|² wt12 dρ ≤ C |ξ|^{2σ}` and `∫_{O(3)} |ξ|² wtMix dρ ≤ C |ξ|^{4σ}`. Integrated against
any measurable `f ≥ 0` (for example `|𝓕A|²`) the same holds (`lintegral_rot_*_mul_le`).

Route: the frame average is a sphere average (`lintegral_rot_apply`); pointwise the weights are at
most `|ξ|^{2σ'}` times `|ω₀|^{-a} |ω₁|^{-a}` with `a < 1`, and `∫_{S²} |ω₀|^{-a} |ω₁|^{-a} < ∞`
(`lintegral_sph_absPow_lt_top`: the sphere integral is `≤ 8 ×` the integral over the shell
`1/2 < |x| < 1`, which sits in the cube, where the integrand is a product of `1D` integrals).
-/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanPAvgTwo

open MathlibExt.Analysis.Scattering.HabermanLemmaH1
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The sphere integral is controlled by the shell -/

/-- The radial measure of the shell `1/2 < r < 1` is at least `1/8`. -/
theorem volumeIoiPow_shell_ge :
    ENNReal.ofReal (1 / 8) ≤
      Measure.volumeIoiPow 2 {r : Ioi (0 : ℝ) | 1 / 2 < r.1 ∧ r.1 < 1} := by
  set A := {r : Ioi (0 : ℝ) | 1 / 2 < r.1 ∧ r.1 < 1} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  rw [Measure.volumeIoiPow, withDensity_apply _ hAm]
  have himg : ((↑) : Ioi (0 : ℝ) → ℝ) '' A = Ioo (1 / 2) 1 := by
    ext t; constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro ht; exact ⟨⟨t, show (0 : ℝ) < t by linarith [ht.1]⟩, ht, rfl⟩
  calc ENNReal.ofReal (1 / 8)
      = ∫⁻ _ in A, ENNReal.ofReal (1 / 4) ∂(Measure.comap Subtype.val volume) := by
        rw [setLIntegral_const, comap_subtype_coe_apply measurableSet_Ioi, himg, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ∫⁻ r in A, ENNReal.ofReal (r.1 ^ 2) ∂(Measure.comap Subtype.val volume) := by
        refine setLIntegral_mono (measurable_subtype_coe.pow_const 2).ennreal_ofReal fun r hr => ?_
        apply ENNReal.ofReal_le_ofReal
        have : (1 / 2 : ℝ) ≤ r.1 := hr.1.le
        nlinarith

/-- **Sphere vs shell.** If `G (x / |x|) ≤ G x` for `0 < |x| < 1`, then
`(1/8) ∫_{S²} G ≤ ∫_{|x| < 1} G`. -/
theorem lintegral_sph_le_ball {G : R3 → ℝ≥0∞} (hG : Measurable G)
    (hhom : ∀ x : R3, x ≠ 0 → ‖x‖ < 1 → G (‖x‖⁻¹ • x) ≤ G x) :
    ENNReal.ofReal (1 / 8) * ∫⁻ ω, G ω ∂sph ≤ ∫⁻ x in Metric.ball (0 : R3) 1, G x := by
  set Sh : Set R3 := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} with hSh
  have hShm : MeasurableSet Sh :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  set S : R3 → ℝ≥0∞ := Sh.indicator fun x => G (‖x‖⁻¹ • x) with hS
  have hSm : Measurable S :=
    (hG.comp ((measurable_norm.inv).smul measurable_id)).indicator hShm
  -- `S ≤ G` on the ball
  have h1 : ∫⁻ x, S x ≤ ∫⁻ x in Metric.ball (0 : R3) 1, G x := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Sh
    · have hx0 : x ≠ 0 := by
        intro h; subst h; simp only [hSh, mem_ofPred_eq, norm_zero] at hx; linarith [hx.1]
      have hxb : x ∈ Metric.ball (0 : R3) 1 := by simpa using hx.2
      rw [hS, indicator_of_mem hx, indicator_of_mem hxb]
      exact hhom x hx0 hx.2
    · rw [hS, indicator_of_notMem hx]; exact bot_le
  -- `S` lives on `{0}ᶜ`
  have hsupp : Function.support S ⊆ ({0}ᶜ : Set R3) := by
    intro x hx h0
    rw [mem_singleton_iff] at h0
    apply hx
    rw [h0, hS, indicator_of_notMem]
    simp [hSh]
  have h2 : ∫⁻ x, S x = ∫⁻ x : ({0}ᶜ : Set R3), S x ∂(Measure.comap Subtype.val volume) := by
    rw [← setLIntegral_eq_of_support_subset hsupp,
      lintegral_subtype_comap (measurableSet_singleton _).compl]
  have hmp := (volume : Measure R3).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin, show (3 : ℕ) - 1 = 2 from rfl] at hmp
  have h3 : ∫⁻ x : ({0}ᶜ : Set R3), S x ∂(Measure.comap Subtype.val volume) =
      ∫⁻ p, S (((homeomorphUnitSphereProd R3).symm p : ({0}ᶜ : Set R3)) : R3)
        ∂(sph.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.lintegral_comp_emb (homeomorphUnitSphereProd R3).measurableEmbedding]
    congr 1; funext x; simp
  set A := {r : Ioi (0 : ℝ) | 1 / 2 < r.1 ∧ r.1 < 1} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hpt : ∀ p : Metric.sphere (0 : R3) 1 × Ioi (0 : ℝ),
      S (((homeomorphUnitSphereProd R3).symm p : ({0}ᶜ : Set R3)) : R3) =
        A.indicator (fun _ => G p.1) p.2 := by
    rintro ⟨ω, r⟩
    have hω : ‖(ω : R3)‖ = 1 := by simp
    have hr : (0 : ℝ) < r.1 := r.2
    have hn : ‖r.1 • (ω : R3)‖ = r.1 := by
      rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
    simp only [homeomorphUnitSphereProd_symm_apply_coe]
    rw [hS]
    by_cases hrA : r ∈ A
    · rw [indicator_of_mem hrA, indicator_of_mem (show r.1 • (ω : R3) ∈ Sh by
        simp only [hSh, mem_ofPred_eq, hn]; exact hrA)]
      rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    · rw [indicator_of_notMem hrA, indicator_of_notMem (show r.1 • (ω : R3) ∉ Sh by
        simp only [hSh, mem_ofPred_eq, hn]; exact hrA)]
  have h4 : ∫⁻ p, S (((homeomorphUnitSphereProd R3).symm p : ({0}ᶜ : Set R3)) : R3)
        ∂(sph.prod (Measure.volumeIoiPow 2)) =
      ∫⁻ ω, G ω * Measure.volumeIoiPow 2 A ∂sph := by
    simp_rw [hpt]
    have hfun :
        (fun p : Metric.sphere (0 : R3) 1 × Ioi (0 : ℝ) => A.indicator (fun _ => G p.1) p.2) =
        (Prod.snd ⁻¹' A).indicator (fun p : Metric.sphere (0 : R3) 1 × Ioi (0 : ℝ) => G p.1) := by
      funext p; by_cases h : p.2 ∈ A <;> simp [indicator, h]
    have hm : Measurable fun p : Metric.sphere (0 : R3) 1 × Ioi (0 : ℝ) =>
        A.indicator (fun _ => G p.1) p.2 := by
      rw [hfun]
      exact (hG.comp (measurable_subtype_coe.comp measurable_fst)).indicator
        (hAm.preimage measurable_snd)
    rw [lintegral_prod _ hm.aemeasurable]
    congr 1; funext ω
    exact lintegral_indicator_const hAm (G ω)
  calc ENNReal.ofReal (1 / 8) * ∫⁻ ω, G ω ∂sph
      ≤ ∫⁻ ω, G ω * Measure.volumeIoiPow 2 A ∂sph := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun ω => by
          rw [mul_comm]; exact mul_le_mul_right volumeIoiPow_shell_ge _
    _ = ∫⁻ x, S x := by rw [h2, h3, h4]
    _ ≤ _ := h1

/-! ### `∫_{S²} |ω₀|^{-a} |ω₁|^{-a} < ∞` for `0 < a < 1` -/

/-- `|x₀|^{-a} |x₁|^{-a}` (real powers, so `0` where a coordinate vanishes). -/
def absPow (a : ℝ) (x : R3) : ℝ := |x 0| ^ (-a) * |x 1| ^ (-a)

theorem absPow_nonneg (a : ℝ) (x : R3) : 0 ≤ absPow a x :=
  mul_nonneg (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg (abs_nonneg _) _)

theorem measurable_absPow (a : ℝ) : Measurable (absPow a) := by
  unfold absPow; fun_prop

theorem absPow_smul_le {a : ℝ} (ha : 0 ≤ a) {c : ℝ} (hc : 1 ≤ c) (x : R3) :
    absPow a (c • x) ≤ absPow a x := by
  have hc0 : 0 ≤ c := by linarith
  have key : ∀ t : ℝ, |c * t| ^ (-a) ≤ |t| ^ (-a) := fun t => by
    rw [abs_mul, abs_of_nonneg hc0, mul_rpow hc0 (abs_nonneg t)]
    calc c ^ (-a) * |t| ^ (-a) ≤ 1 * |t| ^ (-a) :=
          mul_le_mul_of_nonneg_right (rpow_le_one_of_one_le_of_nonpos hc (by linarith))
            (rpow_nonneg (abs_nonneg t) _)
      _ = |t| ^ (-a) := one_mul _
  simp only [absPow, PiLp.smul_apply, smul_eq_mul]
  exact mul_le_mul (key _) (key _) (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg (abs_nonneg _) _)

/-- The `1D` factor `1_{[-1,1]} |t|^{-a}`. -/
def absPow1 (a : ℝ) : ℝ → ℝ≥0∞ := (Icc (-1 : ℝ) 1).indicator fun t => ENNReal.ofReal (|t| ^ (-a))

theorem lintegral_absPow1_lt_top {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫⁻ t, absPow1 a t < ⊤ := by
  set k : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator fun t => ENNReal.ofReal (t ^ (-a)) with hk
  have hpt : ∀ t, absPow1 a t ≤ k t + k (-t) := by
    intro t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · by_cases hm : t ∈ Icc (-1 : ℝ) 1
      · rw [absPow1, indicator_of_mem hm, abs_of_neg ht, hk,
          indicator_of_mem (show -t ∈ Ioc (0 : ℝ) 1 from ⟨by linarith, by linarith [hm.1]⟩)]
        exact le_add_self
      · rw [absPow1, indicator_of_notMem hm]; exact bot_le
    · subst ht
      rw [absPow1, indicator_of_mem (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num),
        abs_zero, zero_rpow (neg_ne_zero.2 ha0.ne'), ENNReal.ofReal_zero]
      exact bot_le
    · by_cases hm : t ∈ Icc (-1 : ℝ) 1
      · rw [absPow1, indicator_of_mem hm, abs_of_pos ht, hk,
          indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, hm.2⟩)]
        exact le_self_add
      · rw [absPow1, indicator_of_notMem hm]; exact bot_le
  have hkm : Measurable k :=
    ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioc
  have hint : IntegrableOn (fun t : ℝ => t ^ (-a)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
  have hkf : ∫⁻ t, k t < ⊤ := by
    rw [hk, lintegral_indicator measurableSet_Ioc]
    exact hint.lintegral_lt_top
  calc ∫⁻ t, absPow1 a t ≤ ∫⁻ t, (k t + k (-t)) := lintegral_mono hpt
    _ = (∫⁻ t, k t) + ∫⁻ t, k (-t) := lintegral_add_left hkm _
    _ = (∫⁻ t, k t) + ∫⁻ t, k t := by rw [lintegral_neg_eq_self]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hkf, hkf⟩

/-- The unit ball sits in the cube, where `absPow` is a product of `1D` factors. -/
theorem lintegral_ball_absPow_lt_top {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫⁻ x in Metric.ball (0 : R3) 1, ENNReal.ofReal (absPow a x) < ⊤ := by
  set g : Fin 3 → ℝ → ℝ≥0∞ := ![absPow1 a, absPow1 a, (Icc (-1 : ℝ) 1).indicator 1] with hg
  have hgm : ∀ i, Measurable (g i) := by
    intro i
    have h1 : Measurable (absPow1 a) :=
      ((continuous_abs.measurable.pow_const _).ennreal_ofReal).indicator measurableSet_Icc
    fin_cases i
    · exact h1
    · exact h1
    · exact measurable_const.indicator measurableSet_Icc
  have hpt : ∀ x : R3, (Metric.ball (0 : R3) 1).indicator (fun x => ENNReal.ofReal (absPow a x)) x ≤
      ∏ i, g i (x i) := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : R3) 1
    · rw [indicator_of_mem hx, Fin.prod_univ_three]
      have hn : ‖x‖ < 1 := by simpa using hx
      have hc : ∀ i, x i ∈ Icc (-1 : ℝ) 1 := fun i => by
        have := (PiLp.norm_apply_le x i).trans_lt hn
        rw [Real.norm_eq_abs] at this
        exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩
      simp only [hg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, absPow1, indicator_of_mem (hc _), Pi.one_apply, mul_one]
      rw [absPow, ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg _) _)]
    · rw [indicator_of_notMem hx]; exact bot_le
  have hprod : ∫⁻ x : R3, ∏ i, g i (x i) = ∏ i, ∫⁻ t, g i t := by
    have := (PiLp.volume_preserving_ofLp (Fin 3)).lintegral_comp
      (f := fun y : Fin 3 → ℝ => ∏ i, g i (y i))
      (Finset.measurable_prod _ fun i _ => (hgm i).comp (measurable_pi_apply i))
    rw [this, volume_pi, lintegral_fintype_prod_eq_prod hgm]
  have hfin : ∀ i, ∫⁻ t, g i t < ⊤ := by
    intro i
    fin_cases i
    · exact lintegral_absPow1_lt_top ha0 ha1
    · exact lintegral_absPow1_lt_top ha0 ha1
    · change ∫⁻ t, (Icc (-1 : ℝ) 1).indicator 1 t < ⊤
      rw [lintegral_indicator measurableSet_Icc]
      simp
  rw [← lintegral_indicator measurableSet_ball]
  calc ∫⁻ x, (Metric.ball (0 : R3) 1).indicator (fun x => ENNReal.ofReal (absPow a x)) x
      ≤ ∫⁻ x : R3, ∏ i, g i (x i) := lintegral_mono hpt
    _ < ⊤ := by rw [hprod]; exact ENNReal.prod_lt_top fun i _ => hfin i

/-- **`∫_{S²} |ω₀|^{-a} |ω₁|^{-a} dσ < ∞`** for `0 < a < 1`. -/
theorem lintegral_sph_absPow_lt_top {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫⁻ ω, ENNReal.ofReal (absPow a ω) ∂sph < ⊤ := by
  have h := lintegral_sph_le_ball (G := fun x => ENNReal.ofReal (absPow a x))
    (measurable_absPow a).ennreal_ofReal (fun x hx0 hx1 => by
      apply ENNReal.ofReal_le_ofReal
      apply absPow_smul_le ha0.le
      rw [one_le_inv₀ (norm_pos_iff.2 hx0)]; exact hx1.le)
  have h8 : ENNReal.ofReal (1 / 8) ≠ 0 := by simp
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.mul_top h8, top_le_iff] at h
  exact (lintegral_ball_absPow_lt_top ha0 ha1).ne h

/-! ### The two weights, pointwise on the sphere -/

theorem one_add_rpow_neg_le {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) {q : ℝ} (hq : p ≤ q) :
    (1 + q) ^ (-b) ≤ p ^ (-b) :=
  rpow_le_rpow_of_nonpos hp (by linarith) (by linarith)

/-- The sphere is a.e. off the two coordinate great circles. -/
theorem ae_sph_coord_ne :
    ∀ᵐ ω : Metric.sphere (0 : R3) 1 ∂sph, (ω : R3) 0 ≠ 0 ∧ (ω : R3) 1 ≠ 0 := by
  have hnull : ∀ j : Fin 3,
      sph {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) (bv j)| ≤ 0} = 0 :=
    fun j => le_antisymm ((sph_band_le (norm_bv j) le_rfl).trans (by simp)) bot_le
  have h : ∀ j : Fin 3, ∀ᵐ ω : Metric.sphere (0 : R3) 1 ∂sph, (ω : R3) j ≠ 0 := fun j => by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (hnull j)
    simp only [not_not, mem_ofPred_eq] at hω ⊢
    rw [inner_bv_right, hω, abs_zero]
  filter_upwards [h 0, h 1] with ω h0 h1 using ⟨h0, h1⟩

/-- `F₁₂(y) = |y|² (1 + y₀² + y₁²)^{-(1-σ)}`. -/
def F12 (σ : ℝ) (y : R3) : ℝ := ‖y‖ ^ 2 * (1 + y 0 ^ 2 + y 1 ^ 2) ^ (-(1 - σ))

/-- `F_mix(y) = |y|² (1 + y₀²)^{-(1/2-σ)} (1 + y₁²)^{-(1/2-σ)}`. -/
def Fmix (σ : ℝ) (y : R3) : ℝ :=
  ‖y‖ ^ 2 * ((1 + y 0 ^ 2) ^ (-(1 / 2 - σ)) * (1 + y 1 ^ 2) ^ (-(1 / 2 - σ)))

theorem F12_smul_le {σ : ℝ} (hσ1 : σ ≤ 1) {r : ℝ} (hr : 0 < r) {ω : R3} (hω : ‖ω‖ = 1)
    (h0 : ω 0 ≠ 0) (h1 : ω 1 ≠ 0) :
    F12 σ (r • ω) ≤ 2 ^ (-(1 - σ)) * (r ^ 2) ^ σ * absPow (1 - σ) ω := by
  have ha0 : 0 < |ω 0| := abs_pos.2 h0
  have ha1 : 0 < |ω 1| := abs_pos.2 h1
  have hr2 : 0 < r ^ 2 := by positivity
  have hP : 0 < 2 * r ^ 2 * (|ω 0| * |ω 1|) := by positivity
  have hPq : 2 * r ^ 2 * (|ω 0| * |ω 1|) ≤ (r * ω 0) ^ 2 + (r * ω 1) ^ 2 := by
    have := two_mul_le_add_sq |ω 0| |ω 1|
    rw [sq_abs, sq_abs] at this
    nlinarith
  have hb := one_add_rpow_neg_le hP (by linarith : (0 : ℝ) ≤ 1 - σ) hPq
  simp only [F12, PiLp.smul_apply, smul_eq_mul, norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
  rw [← add_assoc] at hb
  calc r ^ 2 * (1 + (r * ω 0) ^ 2 + (r * ω 1) ^ 2) ^ (-(1 - σ))
      ≤ r ^ 2 * (2 * r ^ 2 * (|ω 0| * |ω 1|)) ^ (-(1 - σ)) :=
        mul_le_mul_of_nonneg_left hb hr2.le
    _ = 2 ^ (-(1 - σ)) * (r ^ 2) ^ σ * absPow (1 - σ) ω := by
        rw [mul_rpow (by positivity) (by positivity), mul_rpow (by norm_num) hr2.le,
          mul_rpow ha0.le ha1.le, absPow]
        have : r ^ 2 * (r ^ 2) ^ (-(1 - σ)) = (r ^ 2) ^ σ := by
          have f := rpow_add hr2 1 (-(1 - σ))
          rw [rpow_one] at f
          rw [← f]; congr 1; ring
        rw [← this]; ring

theorem Fmix_smul_le {σ : ℝ} (hσ1 : σ ≤ 1 / 2) {r : ℝ} (hr : 0 < r) {ω : R3} (hω : ‖ω‖ = 1)
    (h0 : ω 0 ≠ 0) (h1 : ω 1 ≠ 0) :
    Fmix σ (r • ω) ≤ (r ^ 2) ^ (2 * σ) * absPow (1 - 2 * σ) ω := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hα : (0 : ℝ) ≤ 1 / 2 - σ := by linarith
  have key : ∀ t : ℝ, t ≠ 0 →
      (1 + (r * t) ^ 2) ^ (-(1 / 2 - σ)) ≤ (r ^ 2) ^ (-(1 / 2 - σ)) * |t| ^ (-(1 - 2 * σ)) := by
    intro t ht
    have hp : 0 < r ^ 2 * |t| ^ 2 := by have := abs_pos.2 ht; positivity
    have h := one_add_rpow_neg_le hp hα (show r ^ 2 * |t| ^ 2 ≤ (r * t) ^ 2 by
      rw [sq_abs, mul_pow])
    rw [mul_rpow hr2.le (by positivity)] at h
    have he : (|t| ^ 2) ^ (-(1 / 2 - σ)) = |t| ^ (-(1 - 2 * σ)) := by
      rw [← rpow_natCast, ← rpow_mul (abs_nonneg t)]; congr 1; push_cast; ring
    rwa [he] at h
  simp only [Fmix, PiLp.smul_apply, smul_eq_mul, norm_smul, hω, mul_one,
    Real.norm_of_nonneg hr.le]
  calc r ^ 2 * ((1 + (r * ω 0) ^ 2) ^ (-(1 / 2 - σ)) * (1 + (r * ω 1) ^ 2) ^ (-(1 / 2 - σ)))
      ≤ r ^ 2 * (((r ^ 2) ^ (-(1 / 2 - σ)) * |ω 0| ^ (-(1 - 2 * σ))) *
          ((r ^ 2) ^ (-(1 / 2 - σ)) * |ω 1| ^ (-(1 - 2 * σ)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (key _ h0) (key _ h1)
          (rpow_nonneg (by positivity) _) ?_) hr2.le
        exact mul_nonneg (rpow_nonneg hr2.le _) (rpow_nonneg (abs_nonneg _) _)
    _ = (r ^ 2) ^ (2 * σ) * absPow (1 - 2 * σ) ω := by
        have : r ^ 2 * ((r ^ 2) ^ (-(1 / 2 - σ)) * (r ^ 2) ^ (-(1 / 2 - σ))) =
            (r ^ 2) ^ (2 * σ) := by
          have e := rpow_add hr2 (-(1 / 2 - σ)) (-(1 / 2 - σ))
          have f := rpow_add hr2 1 (-(1 / 2 - σ) + -(1 / 2 - σ))
          rw [rpow_one] at f
          rw [← e, ← f]; congr 1; ring
        rw [absPow, ← this]; ring

theorem measurable_F12 (σ : ℝ) : Measurable (F12 σ) := by unfold F12; fun_prop

theorem measurable_Fmix (σ : ℝ) : Measurable (Fmix σ) := by unfold Fmix; fun_prop

theorem norm_coe_sph (ω : Metric.sphere (0 : R3) 1) : ‖(ω : R3)‖ = 1 := by simp

/-- Sphere integral of `F₁₂(r ω)`. -/
theorem lintegral_sph_F12_le {σ : ℝ} (hσ1 : σ < 1) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (F12 σ (r • (ω : R3))) ∂sph ≤
      ENNReal.ofReal (2 ^ (-(1 - σ)) * (r ^ 2) ^ σ) *
        ∫⁻ ω, ENNReal.ofReal (absPow (1 - σ) ω) ∂sph := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    simp [F12]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_sph_coord_ne] with ω hω
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (F12_smul_le hσ1.le hpos (norm_coe_sph ω) hω.1 hω.2)

/-- Sphere integral of `F_mix(r ω)`. -/
theorem lintegral_sph_Fmix_le {σ : ℝ} (hσ1 : σ ≤ 1 / 2) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (Fmix σ (r • (ω : R3))) ∂sph ≤
      ENNReal.ofReal ((r ^ 2) ^ (2 * σ)) *
        ∫⁻ ω, ENNReal.ofReal (absPow (1 - 2 * σ) ω) ∂sph := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    simp [Fmix]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_sph_coord_ne] with ω hω
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Fmix_smul_le hσ1 hpos (norm_coe_sph ω) hω.1 hω.2)

/-! ### The weights in Fourier form, frame by frame, and their frame averages -/

/-- Symbol of `⟨∇₁₂⟩^{-2(1-σ)}` in the frame `U`: `(1 + ⟨ξ,Ue₀⟩² + ⟨ξ,Ue₁⟩²)^{-(1-σ)}`. -/
def wt12 (σ : ℝ) (U : Rot) (ξ : R3) : ℝ :=
  (1 + inner ℝ ξ (rotU U (bv 0)) ^ 2 + inner ℝ ξ (rotU U (bv 1)) ^ 2) ^ (-(1 - σ))

/-- Symbol of `⟨∇₁⟩^{-(1-2σ)} ⟨∇₂⟩^{-(1-2σ)}` in the frame `U`:
`(1 + ⟨ξ,Ue₀⟩²)^{-(1/2-σ)} (1 + ⟨ξ,Ue₁⟩²)^{-(1/2-σ)}`. -/
def wtMix (σ : ℝ) (U : Rot) (ξ : R3) : ℝ :=
  (1 + inner ℝ ξ (rotU U (bv 0)) ^ 2) ^ (-(1 / 2 - σ)) *
    (1 + inner ℝ ξ (rotU U (bv 1)) ^ 2) ^ (-(1 / 2 - σ))

theorem norm_sq_mul_wt12 (σ : ℝ) (U : Rot) (ξ : R3) :
    ‖ξ‖ ^ 2 * wt12 σ U ξ = F12 σ ((rotU U).symm ξ) := by
  simp only [wt12, F12, inner_rotU_right, LinearIsometryEquiv.norm_map]

theorem norm_sq_mul_wtMix (σ : ℝ) (U : Rot) (ξ : R3) :
    ‖ξ‖ ^ 2 * wtMix σ U ξ = Fmix σ ((rotU U).symm ξ) := by
  simp only [wtMix, Fmix, inner_rotU_right, LinearIsometryEquiv.norm_map]

theorem measurable_inner_rot (j : Fin 3) :
    Measurable fun p : Rot × R3 => inner ℝ p.2 (rotU p.1 (bv j)) :=
  (continuous_snd.inner ((continuous_rotU_apply (bv j)).comp continuous_fst)).measurable

theorem measurable_wt12 (σ : ℝ) : Measurable fun p : Rot × R3 => ‖p.2‖ ^ 2 * wt12 σ p.1 p.2 := by
  have h0 := measurable_inner_rot 0
  have h1 := measurable_inner_rot 1
  unfold wt12; fun_prop

theorem measurable_wtMix (σ : ℝ) :
    Measurable fun p : Rot × R3 => ‖p.2‖ ^ 2 * wtMix σ p.1 p.2 := by
  have h0 := measurable_inner_rot 0
  have h1 := measurable_inner_rot 1
  unfold wtMix; fun_prop

theorem rpow_sq_rpow {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : (r ^ 2) ^ s = r ^ (2 * s) := by
  rw [← rpow_natCast, ← rpow_mul hr]; norm_num

/-- **Frame average of `⟨∇₁₂⟩^{-1+σ}∇`**: `∫_{O(3)} |ξ|² wt12 dρ ≤ C |ξ|^{2σ}`, `0 < σ < 1`. -/
theorem lintegral_rot_wt12_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ξ : R3,
      ∫⁻ U, ENNReal.ofReal (‖ξ‖ ^ 2 * wt12 σ U ξ) ∂rotRho ≤
        C * ENNReal.ofReal (‖ξ‖ ^ (2 * σ)) := by
  set I := ∫⁻ ω, ENNReal.ofReal (absPow (1 - σ) ω) ∂sph
  have hI : I ≠ ⊤ := (lintegral_sph_absPow_lt_top (by linarith) (by linarith)).ne
  refine ⟨(sph Set.univ)⁻¹ * (ENNReal.ofReal (2 ^ (-(1 - σ))) * I),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 sph_univ_ne_zero)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI), fun ξ => ?_⟩
  simp_rw [norm_sq_mul_wt12]
  rw [lintegral_rot_apply (fun y => ENNReal.ofReal (F12 σ y)) (measurable_F12 σ).ennreal_ofReal ξ,
    sphAvg]
  have h := lintegral_sph_F12_le hσ1 (norm_nonneg ξ)
  rw [rpow_sq_rpow (norm_nonneg ξ), ENNReal.ofReal_mul (by positivity)] at h
  calc (sph Set.univ)⁻¹ * ∫⁻ ω, ENNReal.ofReal (F12 σ (‖ξ‖ • (ω : R3))) ∂sph
      ≤ (sph Set.univ)⁻¹ *
          (ENNReal.ofReal (2 ^ (-(1 - σ))) * ENNReal.ofReal (‖ξ‖ ^ (2 * σ)) * I) := by gcongr
    _ = _ := by ring

/-- **Frame average of `⟨∇₁⟩^{-1/2+σ}⟨∇₂⟩^{-1/2+σ}∇`**: `∫_{O(3)} |ξ|² wtMix dρ ≤ C |ξ|^{4σ}`,
`0 < σ < 1/2`. -/
theorem lintegral_rot_wtMix_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ξ : R3,
      ∫⁻ U, ENNReal.ofReal (‖ξ‖ ^ 2 * wtMix σ U ξ) ∂rotRho ≤
        C * ENNReal.ofReal (‖ξ‖ ^ (4 * σ)) := by
  set I := ∫⁻ ω, ENNReal.ofReal (absPow (1 - 2 * σ) ω) ∂sph
  have hI : I ≠ ⊤ := (lintegral_sph_absPow_lt_top (by linarith) (by linarith)).ne
  refine ⟨(sph Set.univ)⁻¹ * I,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 sph_univ_ne_zero) hI, fun ξ => ?_⟩
  simp_rw [norm_sq_mul_wtMix]
  rw [lintegral_rot_apply (fun y => ENNReal.ofReal (Fmix σ y)) (measurable_Fmix σ).ennreal_ofReal
    ξ, sphAvg]
  have h := lintegral_sph_Fmix_le hσ1.le (norm_nonneg ξ)
  rw [rpow_sq_rpow (norm_nonneg ξ), show 2 * (2 * σ) = 4 * σ by ring] at h
  calc (sph Set.univ)⁻¹ * ∫⁻ ω, ENNReal.ofReal (Fmix σ (‖ξ‖ • (ω : R3))) ∂sph
      ≤ (sph Set.univ)⁻¹ * (ENNReal.ofReal (‖ξ‖ ^ (4 * σ)) * I) := by gcongr
    _ = _ := by ring

/-- From a pointwise frame average to the weighted `L²` form, for any measurable `f ≥ 0`. -/
theorem lintegral_rot_mul_le_of {W : Rot → R3 → ℝ}
    (hW : Measurable fun p : Rot × R3 => W p.1 p.2) {C : ℝ≥0∞} {s : ℝ}
    (h : ∀ ξ : R3, ∫⁻ U, ENNReal.ofReal (W U ξ) ∂rotRho ≤ C * ENNReal.ofReal (‖ξ‖ ^ s))
    {f : R3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, (∫⁻ ξ, ENNReal.ofReal (W U ξ) * f ξ) ∂rotRho ≤
      C * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ s) * f ξ := by
  have hm : Measurable (Function.uncurry fun (U : Rot) (ξ : R3) => ENNReal.ofReal (W U ξ) * f ξ) :=
    hW.ennreal_ofReal.mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul _ (show Measurable fun ξ : R3 => ENNReal.ofReal (‖ξ‖ ^ s) * f ξ from
      ((measurable_norm.pow_const s).ennreal_ofReal).mul hf)]
  refine lintegral_mono fun ξ => ?_
  have hU : Measurable fun U : Rot => ENNReal.ofReal (W U ξ) :=
    (hW.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [lintegral_mul_const _ hU, ← mul_assoc]
  gcongr
  exact h ξ

theorem lintegral_rpow_mul_le_add_one (s : ℝ) (f : R3 → ℝ≥0∞) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ s) * f ξ ≤ ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ s + 1) * f ξ :=
  lintegral_mono fun ξ => by gcongr; linarith

/-- **(pavg), `p = 2`, the `⟨∇₁₂⟩^{-1+σ}` norm** (`σ' = σ`): for `0 < σ < 1` there is `C < ∞` with
`∫_{O(3)} ∫ |ξ|² wt12 σ U ξ · f(ξ) dξ dρ(U) ≤ C ∫ (|ξ|^{2σ} + 1) f(ξ) dξ` for every measurable
`f ≥ 0` (take `f = Σⱼ |𝓕 Aⱼ|²`). -/
theorem pavg2_wt12 {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℝ≥0∞, Measurable f →
      ∫⁻ U, (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * wt12 σ U ξ) * f ξ) ∂rotRho ≤
        C * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * σ) + 1) * f ξ := by
  obtain ⟨C, hC, h⟩ := lintegral_rot_wt12_le hσ0 hσ1
  exact ⟨C, hC, fun f hf => (lintegral_rot_mul_le_of (measurable_wt12 σ) h hf).trans
    (by gcongr; linarith)⟩

/-- **(pavg), `p = 2`, the `⟨∇₁⟩^{-1/2+σ}⟨∇₂⟩^{-1/2+σ}` norm** (`σ' = 2σ`): for `0 < σ < 1/2`
there is `C < ∞` with `∫_{O(3)} ∫ |ξ|² wtMix σ U ξ · f(ξ) dξ dρ(U) ≤ C ∫ (|ξ|^{4σ} + 1) f(ξ) dξ`. -/
theorem pavg2_wtMix {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℝ≥0∞, Measurable f →
      ∫⁻ U, (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * wtMix σ U ξ) * f ξ) ∂rotRho ≤
        C * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * (2 * σ)) + 1) * f ξ := by
  obtain ⟨C, hC, h⟩ := lintegral_rot_wtMix_le hσ0 hσ1
  refine ⟨C, hC, fun f hf => (lintegral_rot_mul_le_of (measurable_wtMix σ) h hf).trans ?_⟩
  rw [show 2 * (2 * σ) = 4 * σ by ring]
  gcongr; linarith

end MathlibExt.Analysis.Scattering.HabermanPAvgTwo
