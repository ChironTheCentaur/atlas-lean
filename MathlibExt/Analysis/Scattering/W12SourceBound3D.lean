/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12WindowLemma3D

/-!
# Averaged Hilbert–Schmidt bounds for the sources (RC1 rung 2a, part 2)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, the source estimates (3.8) (`eq:step7c-sources`), `n = 3`:

  `𝔼_a ‖𝒜 s ℰ_a‖²_{𝔖₂} ≤ C Γ_s(τ)`,  `𝔼_a ‖𝒜 ℛ_{r,a} ℰ_a‖²_{𝔖₂} ≤ C τ² ‖r‖²₂`,

with `Γ_s(τ) = ∫ |ŝ(ξ)|² / (|ξ|² + τ|ξ|) dξ` (paper (3.4)), here averaged also over `τ ∈ [T, 2T]`
(the final statement, Lemma 3.2 `eq:step7c-w12-decay`, is averaged in `τ` anyway).

In the Haberman frame of rung 1 (`HabFrame`, plane waves at `k(θ) = circleFreq τ F e3 θ`, CGO
weight `|p_ζ|`, `p_ζ = habSym`), the column `θ` of `𝒜 s ℰ_a` is `𝒜 (s e^{i⟪k(θ), ·⟫})`, whose
squared `L²` norm is `∫ |ŝ(ξ)|² |p_ζ(ξ + k(θ))|⁻¹ dξ`. This file proves the bound for an arbitrary
measurable `G ≥ 0` in place of `|ŝ|²` (`source_abstract`):

  `T⁻¹ ∫_T^{2T} ∫_{O(3)} ∫ ∫ G(ξ) |p_{ζ_U}(ξ + k_U(θ))|⁻¹ dξ dσ(θ) dρ(U) dτ
     ≤ (248832/π) ∫ G(ξ) / (‖ξ‖² + T‖ξ‖) dξ`,

and the `τ`-dependent majorant form (`source_abstract_mono`) used for the principal part, where
the kernel majorant is `τ² ‖ξ‖² |r̂(ξ)|²` (`source_principal`, `≤ (248832/π) 4T² ∫ |r̂|²`).

## Route

* `p_ζ(ξ + k(θ)) = p_{ζ'}(ξ)` for the frame `ζ' = τ(e₁ - i b'(θ))`, `b' = -(cos θ e₂ + sin θ e₃)`
  (`habSym_add_circleFreq`, `srcFrame`): the source symbol is Haberman's symbol in another frame.
* The `O(3)` average: substitute `ξ ↦ U⁻¹ ξ` (volume is rotation invariant) so the rotation acts
  on `G`, then Haberman's (20) (`lintegral_rot_apply`) gives `sphAvg G ‖ξ‖` (`dirAvg_srcHS`).
* Polar coordinates exchange the sphere average from `G` to the symbol
  (`lintegral_sphAvg_mul_comm`), and Haberman's Lemma 5.2 kernel bounds
  (`avg_sphAvg_habSym_inv_le_low/high`, AH81, any frame) bound the `τ`- and sphere-averaged
  `|p_{ζ'}|⁻¹` by `27648/(π T r)` (`r ≤ 8T`) and `2 r⁻²` (`r ≥ 8T`), both `≤ C/(r² + Tr)`.

This replaces the paper's disk-density computation for `z = (b·η, a·η)/|η|`; it is the same
estimate, averaged in `τ`.

## Scope

The identification of `srcHS` with `‖𝒜 s ℰ_a‖²_{𝔖₂}` for the operators of `W12SourceOps3D`
(Plancherel on the kernel) is not done here, nor the principal kernel majorant from `formRSrc`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12SourceBound3D

open MeasureTheory Real Set
open scoped ENNReal InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The source symbol is Haberman's symbol in a rotated frame -/

theorem norm_circle_dir {F : HabFrame} {e3 : R3} (he3 : ‖e3‖ = 1) (h23 : ⟪F.e2, e3⟫_ℝ = 0)
    (θ : ℝ) : ‖Real.cos θ • F.e2 + Real.sin θ • e3‖ = 1 := by
  have h22 : ⟪F.e2, F.e2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e2]; norm_num
  have h33 : ⟪e3, e3⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he3]; norm_num
  have h32 : ⟪e3, F.e2⟫_ℝ = 0 := by rw [real_inner_comm]; exact h23
  have hsq : ‖Real.cos θ • F.e2 + Real.sin θ • e3‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h22, h33, h23,
      h32, RCLike.conj_to_real]
    nlinarith [sin_sq_add_cos_sq θ]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp hsq

/-- The frame `(e₁, -b(θ))`, `b(θ) = cos θ e₂ + sin θ e₃`: the source symbol at the plane wave
`k(θ)` is Haberman's symbol for this frame. -/
def srcFrame (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : ⟪F.e1, e3⟫_ℝ = 0)
    (h23 : ⟪F.e2, e3⟫_ℝ = 0) (θ : ℝ) : HabFrame where
  e1 := F.e1
  e2 := -(Real.cos θ • F.e2 + Real.sin θ • e3)
  norm_e1 := F.norm_e1
  norm_e2 := by rw [norm_neg]; exact norm_circle_dir he3 h23 θ
  inner_e1_e2 := by
    simp only [inner_neg_right, inner_add_right, inner_smul_right, F.inner_e1_e2, h13]
    ring

/-- `p_ζ(ξ + k(θ)) = p_{ζ'}(ξ)` with `ζ'` from `srcFrame`. -/
theorem habSym_add_circleFreq (τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : ⟪F.e1, e3⟫_ℝ = 0) (h23 : ⟪F.e2, e3⟫_ℝ = 0) (θ : ℝ) (ξ : R3) :
    habSym τ F (ξ + circleFreq τ F e3 θ) = habSym τ (srcFrame F he3 h13 h23 θ) ξ := by
  have h22 : ⟪F.e2, F.e2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e2]; norm_num
  have h33 : ⟪e3, e3⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he3]; norm_num
  have h32 : ⟪e3, F.e2⟫_ℝ = 0 := by rw [real_inner_comm]; exact h23
  have h21 : ⟪F.e2, F.e1⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.inner_e1_e2
  have h31 : ⟪e3, F.e1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h13
  have hξ2 : ⟪ξ, F.e2⟫_ℝ = ⟪F.e2, ξ⟫_ℝ := real_inner_comm _ _
  have hξ3 : ⟪ξ, e3⟫_ℝ = ⟪e3, ξ⟫_ℝ := real_inner_comm _ _
  have hn : ‖ξ + circleFreq τ F e3 θ‖ ^ 2 = ‖ξ‖ ^ 2 +
      2 * τ * (Real.cos θ * ⟪F.e2, ξ⟫_ℝ + Real.sin θ * ⟪e3, ξ⟫_ℝ + ⟪F.e2, ξ⟫_ℝ) +
      τ ^ 2 * (2 + 2 * Real.cos θ) := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    unfold circleFreq
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h22, h33, h23,
      h32, hξ2, hξ3, RCLike.conj_to_real]
    nlinarith [sin_sq_add_cos_sq θ]
  have h2 : ⟪F.e2, ξ + circleFreq τ F e3 θ⟫_ℝ = ⟪F.e2, ξ⟫_ℝ + τ * (Real.cos θ + 1) := by
    unfold circleFreq
    simp only [inner_add_right, inner_smul_right, h22, h23]
    ring
  have h1 : ⟪F.e1, ξ + circleFreq τ F e3 θ⟫_ℝ = ⟪F.e1, ξ⟫_ℝ := by
    unfold circleFreq
    simp only [inner_add_right, inner_smul_right, F.inner_e1_e2, h13]
    ring
  have hb : ⟪-(Real.cos θ • F.e2 + Real.sin θ • e3), ξ⟫_ℝ =
      -(Real.cos θ * ⟪F.e2, ξ⟫_ℝ + Real.sin θ * ⟪e3, ξ⟫_ℝ) := by
    simp only [inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  unfold habSym
  simp only [srcFrame]
  rw [hn, h2, h1, hb]
  congr 2
  ring

theorem measurable_srcSym (F : HabFrame) (e3 : R3) :
    Measurable fun q : ℝ × ℝ × R3 =>
      (‖habSym q.1 F (q.2.2 + circleFreq q.1 F e3 q.2.1)‖ₑ)⁻¹ := by
  have : Continuous fun q : ℝ × ℝ × R3 => habSym q.1 F (q.2.2 + circleFreq q.1 F e3 q.2.1) := by
    unfold habSym circleFreq; fun_prop
  exact this.measurable.eNorm.inv

/-! ## The source Hilbert–Schmidt integral and its direction average -/

/-- `∫∫ G(ξ) |p_ζ(ξ + k(θ))|⁻¹ dξ dσ(θ)`; for `G = |ŝ|²` this is `‖𝒜 s ℰ_a‖²_{𝔖₂}` (column `θ` is
`𝒜(s e^{i⟪k(θ),·⟫})`). -/
def srcHS (G : R3 → ℝ≥0∞) (τ : ℝ) (F : HabFrame) (e3 : R3) : ℝ≥0∞ :=
  ∫⁻ θ, (∫⁻ ξ, G ξ * (‖habSym τ F (ξ + circleFreq τ F e3 θ)‖ₑ)⁻¹) ∂circleMeasure

/-- The paper's `Γ` at scale `T` for a weight `G` (`= |ŝ|²`): `∫ G(ξ) / (‖ξ‖² + T‖ξ‖) dξ`. -/
def gammaW (T : ℝ) (G : R3 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2 + T * ‖ξ‖))⁻¹ * G ξ

/-- **Direction average of the source integral**: the `O(3)` average moves onto `G` as the
sphere average at radius `‖ξ‖`. -/
theorem dirAvg_srcHS {G : R3 → ℝ≥0∞} (hG : Measurable G) (τ : ℝ) (F : HabFrame) (e3 : R3) :
    dirAvg (srcHS G τ) F e3 = ∫⁻ θ, (∫⁻ ξ, sphAvg G ‖ξ‖ *
      (‖habSym τ F (ξ + circleFreq τ F e3 θ)‖ₑ)⁻¹) ∂circleMeasure := by
  unfold dirAvg srcHS
  set f : ℝ → R3 → ℝ≥0∞ := fun θ ξ => (‖habSym τ F (ξ + circleFreq τ F e3 θ)‖ₑ)⁻¹ with hf
  have hfm : Measurable fun q : ℝ × R3 => f q.1 q.2 :=
    (measurable_srcSym F e3).comp (f := fun q : ℝ × R3 => (τ, q.1, q.2)) (by fun_prop)
  -- Step 1: for each rotation, substitute `ξ = V ξ'`
  have h1 : ∀ U : Rot, (∫⁻ θ, (∫⁻ ξ, G ξ * (‖habSym τ (F.map (rotU U).symm)
      (ξ + circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) θ)‖ₑ)⁻¹) ∂circleMeasure) =
      ∫⁻ θ, (∫⁻ ξ, G ((rotU U).symm ξ) * f θ ξ) ∂circleMeasure := by
    intro U
    refine lintegral_congr fun θ => ?_
    set V := (rotU U).symm
    rw [circleFreq_map]
    rw [← V.measurePreserving.lintegral_comp_emb V.toMeasurableEquiv.measurableEmbedding]
    refine lintegral_congr fun ξ => ?_
    rw [← map_add, habSym_map]
  simp_rw [h1]
  -- Step 2: Tonelli, the rotation innermost
  have hm : Measurable fun q : (Rot × ℝ) × R3 => G ((rotU q.1.1).symm q.2) * f q.1.2 q.2 := by
    simp_rw [rotU_symm_apply]
    refine Measurable.mul ?_ (hfm.comp (f := fun q : (Rot × ℝ) × R3 => (q.1.2, q.2))
      (by fun_prop))
    refine hG.comp (Continuous.measurable ?_)
    exact (continuous_subtype_val.comp (continuous_star.comp
      (continuous_fst.comp continuous_fst))).clm_apply continuous_snd
  rw [lintegral_lintegral_swap (f := fun (U : Rot) (θ : ℝ) => ∫⁻ ξ, G ((rotU U).symm ξ) * f θ ξ)
    (Measurable.lintegral_prod_right' hm).aemeasurable]
  refine lintegral_congr fun θ => ?_
  have hm2 : Measurable fun p : Rot × R3 => G ((rotU p.1).symm p.2) * f θ p.2 :=
    hm.comp (f := fun p : Rot × R3 => ((p.1, θ), p.2)) (by fun_prop)
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  have hGU : Measurable fun U : Rot => G ((rotU U).symm ξ) := by
    simp_rw [rotU_symm_apply]
    exact hG.comp ((continuous_subtype_val.comp continuous_star).clm_apply
      continuous_const).measurable
  rw [lintegral_mul_const _ hGU, lintegral_rot_apply G hG]

/-! ## Polar coordinates: moving the sphere average across -/

theorem lintegral_sphAvg_mul_eq {G f : R3 → ℝ≥0∞} (hG : Measurable G) (hf : Measurable f) :
    ∫⁻ ξ, sphAvg G ‖ξ‖ * f ξ = ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ 2) * (sphAvg G t * ∫⁻ ω, f (t • (ω : R3)) ∂sph) := by
  have hA : Measurable fun ξ : R3 => sphAvg G ‖ξ‖ := (measurable_sphAvg hG).comp measurable_norm
  rw [lintegral_eq_sphere_radial (fun ξ => sphAvg G ‖ξ‖ * f ξ) (hA.mul hf)]
  have hn : ∀ ω : Metric.sphere (0 : R3) 1, ∀ t ∈ Ioi (0 : ℝ), ‖t • (ω : R3)‖ = t := by
    intro ω t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_eq_of_mem_sphere ω, mul_one]
  have h1 : ∀ ω : Metric.sphere (0 : R3) 1,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * (sphAvg G ‖t • (ω : R3)‖ * f (t • (ω : R3))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * (sphAvg G t * f (t • (ω : R3))) := by
    intro ω
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hn ω t ht]
  simp_rw [h1]
  have hm : Measurable fun p : Metric.sphere (0 : R3) 1 × ℝ =>
      ENNReal.ofReal (p.2 ^ 2) * (sphAvg G p.2 * f (p.2 • (p.1 : R3))) := by
    refine (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).mul
      (((measurable_sphAvg hG).comp measurable_snd).mul (hf.comp ?_))
    exact measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hft : Measurable fun ω : Metric.sphere (0 : R3) 1 => f (t • (ω : R3)) :=
    hf.comp (f := fun ω : Metric.sphere (0 : R3) 1 => t • (ω : R3)) (by fun_prop)
  rw [lintegral_const_mul _ (hft.const_mul (sphAvg G t)), lintegral_const_mul _ hft]

/-- **Polar exchange**: `∫ (⨍ G)(‖ξ‖) f(ξ) dξ = ∫ G(ξ) (⨍ f)(‖ξ‖) dξ`. -/
theorem lintegral_sphAvg_mul_comm {G f : R3 → ℝ≥0∞} (hG : Measurable G) (hf : Measurable f) :
    ∫⁻ ξ, sphAvg G ‖ξ‖ * f ξ = ∫⁻ ξ, G ξ * sphAvg f ‖ξ‖ := by
  simp_rw [mul_comm (G _)]
  rw [lintegral_sphAvg_mul_eq hG hf, lintegral_sphAvg_mul_eq hf hG]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold sphAvg
  ring

/-- `⨍` commutes with a parameter integral. -/
theorem sphAvg_lintegral {μ : Measure ℝ} [SFinite μ] {f : ℝ → R3 → ℝ≥0∞}
    (hf : Measurable fun q : ℝ × R3 => f q.1 q.2) (c : ℝ≥0∞) (r : ℝ) :
    sphAvg (fun ξ => c * ∫⁻ τ, f τ ξ ∂μ) r = c * ∫⁻ τ, sphAvg (f τ) r ∂μ := by
  unfold sphAvg
  have hm : Measurable fun p : Metric.sphere (0 : R3) 1 × ℝ => f p.2 (r • (p.1 : R3)) :=
    hf.comp (f := fun p : Metric.sphere (0 : R3) 1 × ℝ => (p.2, r • (p.1 : R3))) (by fun_prop)
  have hi : Measurable fun ω : Metric.sphere (0 : R3) 1 => ∫⁻ τ, f τ (r • (ω : R3)) ∂μ :=
    hm.lintegral_prod_right'
  have hj : Measurable fun τ : ℝ => ∫⁻ ω, f τ (r • (ω : R3)) ∂sph :=
    (hm.comp (f := fun p : ℝ × Metric.sphere (0 : R3) 1 => (p.2, p.1)) (by fun_prop)
      ).lintegral_prod_right'
  rw [lintegral_const_mul _ hi, lintegral_const_mul _ hj, lintegral_lintegral_swap hm.aemeasurable]
  ring

/-! ## The kernel bound (Haberman's Lemma 5.2 in the source frame) -/

/-- The combined Haberman kernel bound: for every frame and `r ≥ 0`,
`T⁻¹ ∫_T^{2T} ⨍ |p_{ζ(τ)}(rω)|⁻¹ dσ dτ ≤ (248832/π) / (r² + T r)`. -/
theorem avg_sphAvg_habSym_inv_le (F : HabFrame) {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r) :
    (ENNReal.ofReal T)⁻¹ * ∫⁻ τ in Icc T (2 * T), sphAvg (fun k ↦ (‖habSym τ F k‖ₑ)⁻¹) r ≤
      ENNReal.ofReal (248832 / π) * (ENNReal.ofReal (r ^ 2 + T * r))⁻¹ := by
  have hpi := pi_pos
  rcases hr.eq_or_lt with h0 | hr0
  · subst h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      ENNReal.ofReal_zero, ENNReal.inv_zero]
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hb : 0 < r ^ 2 + T * r := by positivity
  rw [← ENNReal.ofReal_inv_of_pos hb, ← ENNReal.ofReal_mul (by positivity)]
  rcases le_or_gt r (8 * T) with h8 | h8
  · refine (avg_sphAvg_habSym_inv_le_low F hT hr0 h8).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    have he : 248832 / π * (r ^ 2 + T * r)⁻¹ * (π * T * r) =
        248832 * (T * r) / (r ^ 2 + T * r) := by
      field_simp
    rw [he, le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_right h8 hr0.le]
  · refine (avg_sphAvg_habSym_inv_le_high F hT h8.le).trans ?_
    rw [← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 248832 / 4 ≤ 248832 / π := div_le_div_of_nonneg_left (by norm_num) hpi pi_le_four
    nlinarith [mul_le_mul_of_nonneg_right h8.le hr0.le, mul_le_mul_of_nonneg_right h1 (sq_nonneg r)]

/-! ## The averaged source bound -/

/-- **Averaged source bound** (paper (3.8), scalar part, abstract weight `G` for `|ŝ|²`):
`𝔸_T ∫∫ G(ξ) |p_ζ(ξ + k(θ))|⁻¹ ≤ (248832/π) ∫ G(ξ)/(‖ξ‖² + T‖ξ‖)`. -/
theorem source_abstract {G : R3 → ℝ≥0∞} (hG : Measurable G) {T : ℝ} (hT : 0 < T)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : ⟪F.e1, e3⟫_ℝ = 0)
    (h23 : ⟪F.e2, e3⟫_ℝ = 0) :
    avgT T (fun τ => dirAvg (srcHS G τ) F e3) ≤ ENNReal.ofReal (248832 / π) * gammaW T G := by
  unfold avgT
  simp_rw [dirAvg_srcHS hG]
  set A : R3 → ℝ≥0∞ := fun ξ => sphAvg G ‖ξ‖ with hA_def
  have hA : Measurable A := (measurable_sphAvg hG).comp measurable_norm
  set f : ℝ → ℝ → R3 → ℝ≥0∞ :=
    fun τ θ ξ => (‖habSym τ F (ξ + circleFreq τ F e3 θ)‖ₑ)⁻¹ with hf_def
  have hfm : Measurable fun q : ℝ × ℝ × R3 => f q.1 q.2.1 q.2.2 := measurable_srcSym F e3
  set c : ℝ≥0∞ := (ENNReal.ofReal T)⁻¹ with hc_def
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simpa using hT)
  -- Tonelli: `τ` innermost
  have hm3 : Measurable fun q : (ℝ × ℝ) × R3 => A q.2 * f q.1.1 q.1.2 q.2 :=
    (hA.comp measurable_snd).mul (hfm.comp (f := fun q : (ℝ × ℝ) × R3 => (q.1.1, q.1.2, q.2))
      (by fun_prop))
  rw [lintegral_lintegral_swap (μ := volume.restrict (Icc T (2 * T))) (ν := circleMeasure)
    (f := fun τ θ => ∫⁻ ξ, A ξ * f τ θ ξ) (Measurable.lintegral_prod_right' hm3).aemeasurable]
  have h2 : ∀ θ : ℝ, ∫⁻ τ in Icc T (2 * T), ∫⁻ ξ, A ξ * f τ θ ξ =
      ∫⁻ ξ, A ξ * ∫⁻ τ in Icc T (2 * T), f τ θ ξ := by
    intro θ
    have hmθ : Measurable fun p : ℝ × R3 => A p.2 * f p.1 θ p.2 :=
      hm3.comp (f := fun p : ℝ × R3 => ((p.1, θ), p.2)) (by fun_prop)
    rw [lintegral_lintegral_swap hmθ.aemeasurable]
    refine lintegral_congr fun ξ => ?_
    exact lintegral_const_mul _ (hfm.comp (f := fun τ : ℝ => (τ, θ, ξ)) (by fun_prop))
  simp_rw [h2]
  rw [← lintegral_const_mul' _ _ hct]
  -- pointwise in `θ`
  have h3 : ∀ θ : ℝ, c * ∫⁻ ξ, A ξ * ∫⁻ τ in Icc T (2 * T), f τ θ ξ ≤
      ENNReal.ofReal (248832 / π) * gammaW T G := by
    intro θ
    have hfθ : Measurable fun q : ℝ × R3 => f q.1 θ q.2 :=
      hfm.comp (f := fun q : ℝ × R3 => (q.1, θ, q.2)) (by fun_prop)
    have hfb : Measurable fun ξ => c * ∫⁻ τ in Icc T (2 * T), f τ θ ξ :=
      measurable_const.mul hfθ.lintegral_prod_left'
    rw [← lintegral_const_mul' _ _ hct]
    simp_rw [mul_left_comm c]
    rw [lintegral_sphAvg_mul_comm hG hfb]
    unfold gammaW
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [sphAvg_lintegral hfθ c ‖ξ‖, mul_comm (G ξ), ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hk : ∀ τ, f τ θ = fun k => (‖habSym τ (srcFrame F he3 h13 h23 θ) k‖ₑ)⁻¹ := by
      intro τ; funext k; rw [hf_def]; simp only; rw [habSym_add_circleFreq]
    simp_rw [hk]
    exact avg_sphAvg_habSym_inv_le _ hT (norm_nonneg ξ)
  calc ∫⁻ θ, (c * ∫⁻ ξ, A ξ * ∫⁻ τ in Icc T (2 * T), f τ θ ξ) ∂circleMeasure
      ≤ ∫⁻ _, ENNReal.ofReal (248832 / π) * gammaW T G ∂circleMeasure := lintegral_mono h3
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Monotone form: a `τ`-dependent weight under a fixed majorant `H` on `[T, 2T]`. -/
theorem source_abstract_mono {G : ℝ → R3 → ℝ≥0∞} {H : R3 → ℝ≥0∞} (hH : Measurable H)
    {T : ℝ} (hT : 0 < T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : ⟪F.e1, e3⟫_ℝ = 0) (h23 : ⟪F.e2, e3⟫_ℝ = 0)
    (hGH : ∀ τ ∈ Icc T (2 * T), ∀ ξ, G τ ξ ≤ H ξ) :
    avgT T (fun τ => dirAvg (srcHS (G τ) τ) F e3) ≤
      ENNReal.ofReal (248832 / π) * gammaW T H := by
  refine le_trans ?_ (source_abstract hH hT F he3 h13 h23)
  unfold avgT
  refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_)
  unfold dirAvg srcHS
  refine lintegral_mono fun U => lintegral_mono fun θ => lintegral_mono fun ξ => ?_
  exact mul_le_mul' (hGH τ hτ ξ) le_rfl

/-- **Averaged principal source bound** (paper (3.8), principal part): with the kernel majorant
`τ² ‖ξ‖² R(ξ)` (`R = |r̂|²`), `𝔸_T 𝔼_a ‖·‖²_{𝔖₂} ≤ (248832/π) (2T)² ∫ R`. -/
theorem source_principal {G : ℝ → R3 → ℝ≥0∞} {R : R3 → ℝ≥0∞} (hR : Measurable R)
    {T : ℝ} (hT : 0 < T) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : ⟪F.e1, e3⟫_ℝ = 0) (h23 : ⟪F.e2, e3⟫_ℝ = 0)
    (hGR : ∀ τ ∈ Icc T (2 * T), ∀ ξ, G τ ξ ≤ ENNReal.ofReal (τ ^ 2 * ‖ξ‖ ^ 2) * R ξ) :
    avgT T (fun τ => dirAvg (srcHS (G τ) τ) F e3) ≤
      ENNReal.ofReal (248832 / π) * (ENNReal.ofReal ((2 * T) ^ 2) * ∫⁻ ξ, R ξ) := by
  set H : R3 → ℝ≥0∞ := fun ξ => ENNReal.ofReal ((2 * T) ^ 2 * ‖ξ‖ ^ 2) * R ξ with hH_def
  have hHm : Measurable H := (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_norm.pow_const 2))).mul hR
  refine (source_abstract_mono hHm hT F he3 h13 h23 fun τ hτ ξ => (hGR τ hτ ξ).trans ?_).trans ?_
  · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h0 : 0 ≤ τ := hT.le.trans hτ.1
    have : τ ^ 2 ≤ (2 * T) ^ 2 := pow_le_pow_left₀ h0 hτ.2 2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · refine mul_le_mul' le_rfl ?_
    unfold gammaW
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [hH_def]; simp only
    rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [mul_comm, ← mul_assoc]
    refine le_of_le_of_eq (mul_le_mul' (b := 1) ?_ le_rfl) (one_mul _)
    rcases (norm_nonneg ξ).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [mul_pos hT h0]

end MathlibExt.Analysis.Scattering.W12SourceBound3D
