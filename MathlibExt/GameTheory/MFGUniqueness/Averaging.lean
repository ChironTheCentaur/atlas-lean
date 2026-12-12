/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.InitialTerm

/-!
# Averaging over the cube size: a subsolution lies below the heat convolution of its initial datum

Rung V3e. Let `z ≥ 0` be a pointwise subsolution of the heat equation on `ℝᵈ × (0, T]`
(`d = n + 1`), measurable, continuous on `ℝᵈ × [0, T]`, with `∫₀ᵀ ∫ z < ∞` and bounded initial
datum. Then `z(x, t) ≤ (Γ_t * z(·, 0))(x)` (`le_initTerm`).

Proof. `le_heat_add_faces` gives `z ≤ Γ_t * z₀ + ∑_{faces} H_R` on the cube of half-side `R`, for
every `R` at which the `2d` face integrals are finite.

* Kernel decay (`kerD_le_decay`): `Kᵢ(z, τ) ≤ (n+2)! 4^{n+2} (√τ)^{n+1} / b^{2n+3}`, `b = -zᵢ > 0`,
  uniformly in `τ > 0`; so a face potential at distance `≥ a` from its face is at most
  `C(n, T) a^{-(2n+3)}` times the face integral of `z` (`hypPot_le_decay`, `hypPotNeg_le_decay`).
* Averaging (`exists_good_radius`): by Tonelli the face integrals at `R`, integrated over all `R`,
  give `∫₀ᵀ ∫ z`; so on `[R₀, 2R₀]` some `R` has all `2d` face integrals finite and their sum at
  most `2d ∫₀ᵀ∫ z / R₀`.
* For `|x| < R₀/2` the faces are at distance `≥ R₀/2`, so the face sum is `O(R₀^{-(2n+3)})`;
  let `R₀ → ∞`.
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open MathlibExt.Probability.FokkerPlanck
open scoped ENNReal

namespace MathlibExt.GameTheory.MFGUniqueness

variable {n : ℕ}

/-! ### Kernel decay away from the face -/

lemma heat1_le_inv_sqrt {τ : ℝ} (hτ : 0 < τ) (a : ℝ) : heat1 a τ ≤ (√τ)⁻¹ := by
  unfold heat1
  have hπ : 1 ≤ 2 * √π := by
    have : 1 ≤ √π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    linarith
  have h1 : (2 * √π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hπ
  have h2 : exp (-a ^ 2 / (4 * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ a ^ 2 / (4 * τ) := by positivity
    rw [neg_div]; linarith)
  have hs : 0 ≤ (√τ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc (2 * √π)⁻¹ * (√τ)⁻¹ * exp (-a ^ 2 / (4 * τ)) ≤ 1 * (√τ)⁻¹ * 1 := by
        gcongr
    _ = (√τ)⁻¹ := by ring

lemma decay_algebra (n : ℕ) {s b : ℝ} (hs : s ≠ 0) (hb : b ≠ 0) (F : ℝ) :
    b * (s ^ 2)⁻¹ * (s⁻¹ * (F / (b ^ 2 / (4 * s ^ 2)) ^ (n + 2))) * s⁻¹ ^ n =
      F * 4 ^ (n + 2) * s ^ (n + 1) / b ^ (2 * n + 3) := by
  rw [inv_pow, div_pow, div_div_eq_mul_div]
  field_simp
  ring

/-- **Decay of the face kernel**, uniformly in time: with `b = -zᵢ > 0`,
`Kᵢ(z, τ) ≤ (n+2)! 4^{n+2} (√τ)^{n+1} / b^{2n+3}`. -/
theorem kerD_le_decay (i : Fin (n + 1)) {z : Fin (n + 1) → ℝ} {τ b : ℝ} (hτ : 0 < τ)
    (hb : 0 < b) (hzb : -z i = b) :
    kerD i z τ ≤ (n + 2).factorial * 4 ^ (n + 2) * (√τ) ^ (n + 1) / b ^ (2 * n + 3) := by
  classical
  set s := √τ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hτ
  have hτs : τ = s ^ 2 := (Real.sq_sqrt hτ.le).symm
  rw [kerD_eq, hzb]
  have hP : ∏ j ∈ Finset.univ.erase i, heat1 (z j) τ ≤ (s⁻¹) ^ n := by
    calc ∏ j ∈ Finset.univ.erase i, heat1 (z j) τ ≤ ∏ _j ∈ Finset.univ.erase i, s⁻¹ :=
          Finset.prod_le_prod₀ (fun j _ => heat1_nonneg _ _) fun j _ => heat1_le_inv_sqrt hτ _
      _ = (s⁻¹) ^ n := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          simp
  set v := b ^ 2 / (4 * τ) with hv
  have hv0 : 0 < v := by positivity
  have hE : exp (-(b ^ 2) / (4 * τ)) ≤ (n + 2).factorial / v ^ (n + 2) := by
    have h := Real.pow_div_factorial_le_exp v hv0.le (n + 2)
    have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h
  have hB : bdryK b τ ≤ b * τ⁻¹ * (s⁻¹ * ((n + 2).factorial / v ^ (n + 2))) := by
    unfold bdryK heat1
    have h1 : (2 * √π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have : 1 ≤ √π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
      linarith)
    have hbt : 0 ≤ b * τ⁻¹ := by positivity
    have hE0 : 0 ≤ exp (-b ^ 2 / (4 * τ)) := (Real.exp_pos _).le
    calc b * τ⁻¹ * ((2 * √π)⁻¹ * (√τ)⁻¹ * exp (-b ^ 2 / (4 * τ)))
        ≤ b * τ⁻¹ * (1 * s⁻¹ * ((n + 2).factorial / v ^ (n + 2))) := by
          gcongr
      _ = _ := by ring
  have hBn : 0 ≤ bdryK b τ := bdryK_nonneg hb.le hτ.le
  calc bdryK b τ * ∏ j ∈ Finset.univ.erase i, heat1 (z j) τ
      ≤ (b * τ⁻¹ * (s⁻¹ * ((n + 2).factorial / v ^ (n + 2)))) * (s⁻¹) ^ n :=
        mul_le_mul hB hP (Finset.prod_nonneg fun j _ => heat1_nonneg _ _) (by positivity)
    _ = (n + 2).factorial * 4 ^ (n + 2) * s ^ (n + 1) / b ^ (2 * n + 3) := by
        rw [hv, hτs]
        exact decay_algebra n hs0.ne' hb.ne' _

/-! ### Face potentials far from their face -/

/-- The decay constant `C(n, T) = (n+2)! 4^{n+2} (√T)^{n+1}`. -/
noncomputable def decayC (n : ℕ) (T : ℝ) : ℝ := (n + 2).factorial * 4 ^ (n + 2) * (√T) ^ (n + 1)

lemma decayC_nonneg (n : ℕ) (T : ℝ) : 0 ≤ decayC n T := by unfold decayC; positivity

/-- A face potential at distance `≥ a` from its face, at a time `t ≤ T`, is at most
`C(n, T) a^{-(2n+3)}` times the face integral. -/
theorem hypPot_le_decay {i : Fin (n + 1)} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    (hz : FaceIntegrable i R T z) (hz0 : ∀ y s, 0 ≤ z y s) {x : Fin (n + 1) → ℝ} {a t : ℝ}
    (ha : 0 < a) (hxa : x i ≤ R - a) (htT : t ≤ T) :
    hypPot i R T z x t ≤
      decayC n T / a ^ (2 * n + 3) * ∫ p, z (faceY i R p) p.2 ∂(faceMeasure T) := by
  rw [← integral_const_mul]
  unfold hypPot pot
  refine integral_mono_of_nonneg ?_ (hz.const_mul _) ?_
  · refine Eventually.of_forall fun p => mul_nonneg (extP_zero_nonneg i ?_ _) (hz0 _ _)
    rw [Pi.sub_apply, faceY_apply_self]; linarith
  · have hm : ∀ᵐ p ∂(faceMeasure T : Measure ((Fin n → ℝ) × ℝ)), p ∈ univ ×ˢ Icc 0 T :=
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)
    filter_upwards [hm] with p hp
    have hg := hz0 (faceY i R p) p.2
    rcases le_or_gt (t - p.2) 0 with hτ | hτ
    · rw [extP_of_nonpos _ _ _ hτ, zero_mul]
      exact mul_nonneg (div_nonneg (decayC_nonneg _ _) (by positivity)) hg
    · refine mul_le_mul_of_nonneg_right ?_ hg
      rw [extP_zero_eq _ _ hτ]
      have hb : -(x - faceY i R p) i = R - x i := by
        rw [Pi.sub_apply, faceY_apply_self]; ring
      have hRx : a ≤ R - x i := by linarith
      refine (kerD_le_decay i hτ (by linarith) hb).trans ?_
      unfold decayC
      have hτT : √(t - p.2) ≤ √T := Real.sqrt_le_sqrt (by linarith [hp.2.1])
      calc (n + 2).factorial * 4 ^ (n + 2) * √(t - p.2) ^ (n + 1) / (R - x i) ^ (2 * n + 3)
          ≤ (n + 2).factorial * 4 ^ (n + 2) * √T ^ (n + 1) / (R - x i) ^ (2 * n + 3) := by
            gcongr
            exact pow_nonneg (by linarith) _
        _ ≤ (n + 2).factorial * 4 ^ (n + 2) * √T ^ (n + 1) / a ^ (2 * n + 3) := by
            gcongr

/-- The `-R` face version. -/
theorem hypPotNeg_le_decay {i : Fin (n + 1)} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    (hz : FaceIntegrableNeg i R T z) (hz0 : ∀ y s, 0 ≤ z y s) {x : Fin (n + 1) → ℝ} {a t : ℝ}
    (ha : 0 < a) (hxa : a - R ≤ x i) (htT : t ≤ T) :
    hypPotNeg i R T z x t ≤
      decayC n T / a ^ (2 * n + 3) * ∫ p, z (faceY i (-R) p) p.2 ∂(faceMeasure T) := by
  have h := hypPot_le_decay (z := fun y s => z (reflL i y) s) hz (fun y s => hz0 _ _)
    (x := reflL i x) ha (by rw [reflL_apply_self]; linarith) htT
  simp only [reflL_faceY] at h
  exact h

/-! ### Tonelli over the face position, and a good cube -/

section Tonelli

variable {T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}

/-- The face integral of `z` on `{yᵢ = R} × [0, T]`, as an extended nonnegative real. -/

noncomputable def faceL (i : Fin (n + 1)) (T : ℝ) (z : (Fin (n + 1) → ℝ) → ℝ → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (z (faceY i R p) p.2) ∂(faceMeasure T)

/-- `(R, (y', s)) ↦ ((y', R)ᵢ, s)` preserves Lebesgue measure. -/
lemma measurePreserving_faceParam (i : Fin (n + 1)) :
    MeasurePreserving (fun q : ℝ × ((Fin n → ℝ) × ℝ) => (faceY i q.1 q.2, q.2.2)) volume volume := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Fin n → ℝ))
    (volume : Measure ℝ)).symm
  have h2 := ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  exact h2.comp h1

theorem lintegral_faceL (i : Fin (n + 1))
    (hzm : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2) :
    ∫⁻ R, faceL i T z R = ∫⁻ q in univ ×ˢ Icc 0 T, ENNReal.ofReal (z q.1 q.2) := by
  have hS : MeasurableSet (univ ×ˢ Icc (0 : ℝ) T : Set ((Fin (n + 1) → ℝ) × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  set F : (Fin (n + 1) → ℝ) × ℝ → ℝ≥0∞ :=
    (univ ×ˢ Icc 0 T).indicator fun q => ENNReal.ofReal (z q.1 q.2) with hF
  have hFm : Measurable F := (ENNReal.measurable_ofReal.comp hzm).indicator hS
  have hface : ∀ R, faceL i T z R = ∫⁻ p, F (faceY i R p, p.2) := by
    intro R
    unfold faceL faceMeasure
    rw [← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Icc)]
    congr 1
  rw [← lintegral_indicator hS]
  simp_rw [hface]
  have hΦ := measurePreserving_faceParam (n := n) i
  rw [← hΦ.lintegral_comp hFm]
  exact (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ((Fin n → ℝ) × ℝ)))
    _ (hFm.comp hΦ.measurable).aemeasurable).symm

lemma faceL_neg (i : Fin (n + 1)) (R : ℝ) :
    ∫⁻ p, ENNReal.ofReal (z (reflL i (faceY i R p)) p.2) ∂(faceMeasure T) = faceL i T z (-R) := by
  simp only [reflL_faceY]; rfl

theorem lintegral_faceL_neg (i : Fin (n + 1))
    (hzm : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2) :
    ∫⁻ R, faceL i T z (-R) = ∫⁻ q in univ ×ˢ Icc 0 T, ENNReal.ofReal (z q.1 q.2) := by
  rw [← lintegral_faceL i hzm]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (faceL i T z)

/-- The `2d` face integrals at radius `R`: `(i, true)` is the face `yᵢ = R`, `(i, false)` the face
`yᵢ = -R`. -/
noncomputable def faceLs (T : ℝ) (z : (Fin (n + 1) → ℝ) → ℝ → ℝ) (R : ℝ) :
    Fin (n + 1) × Bool → ℝ≥0∞
  | (i, true) => faceL i T z R
  | (i, false) => faceL i T z (-R)

lemma measurable_faceL (i : Fin (n + 1))
    (hzm : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2) :
    Measurable (faceL i T z) := by
  have hm : Measurable fun q : ℝ × ((Fin n → ℝ) × ℝ) =>
      ENNReal.ofReal (z (faceY i q.1 q.2) q.2.2) :=
    ENNReal.measurable_ofReal.comp (hzm.comp (measurePreserving_faceParam i).measurable)
  have : SFinite (faceMeasure T : Measure ((Fin n → ℝ) × ℝ)) := by
    unfold faceMeasure; infer_instance
  exact hm.lintegral_prod_right'

/-- **A good cube.** For `R₀ > 0` some `R ∈ [R₀, 2R₀]` has all `2d` face integrals summing to at
most `2d Z / R₀`, where `Z = ∫₀ᵀ ∫ z`. -/
theorem exists_good_radius (hzm : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2)
    {R0 : ℝ} (hR0 : 0 < R0) :
    ∃ R ∈ Icc R0 (2 * R0), ∑ j, faceLs T z R j ≤
      (∑ _j : Fin (n + 1) × Bool, ∫⁻ q in univ ×ˢ Icc 0 T, ENNReal.ofReal (z q.1 q.2)) /
        ENNReal.ofReal R0 := by
  set μ : Measure ℝ := volume.restrict (Icc R0 (2 * R0)) with hμ
  have hμuniv : μ univ = ENNReal.ofReal R0 := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Icc]; congr 1; ring
  have hμ0 : μ ≠ 0 := by
    intro h; have := congrArg (fun m : Measure ℝ => m univ) h
    simp only [hμuniv, FunLike.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
    linarith
  have hmeas : ∀ j, Measurable fun R => faceLs T z R j := by
    rintro ⟨i, _ | _⟩
    · exact (measurable_faceL i hzm).comp measurable_neg
    · exact measurable_faceL i hzm
  have hf : AEMeasurable (fun R => ∑ j, faceLs T z R j) μ :=
    (Finset.measurable_sum _ fun j _ => hmeas j).aemeasurable
  have hN : μ (Icc R0 (2 * R0))ᶜ = 0 := by
    rw [hμ, Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]
  obtain ⟨R, hR, hle⟩ := exists_notMem_null_le_laverage hμ0 hf hN
  refine ⟨R, not_not.mp hR, hle.trans ?_⟩
  rw [laverage_eq, hμuniv]
  gcongr
  rw [lintegral_finsetSum _ fun j _ => hmeas j]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases j with ⟨i, _ | _⟩
  · exact (setLIntegral_le_lintegral _ _).trans (lintegral_faceL_neg i hzm).le
  · exact (setLIntegral_le_lintegral _ _).trans (lintegral_faceL i hzm).le

end Tonelli

/-! ### Letting the cube grow -/

section Limit

variable {T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}

lemma measurable_face_slice (hzm : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2)
    (i : Fin (n + 1)) (R : ℝ) : Measurable fun p : (Fin n → ℝ) × ℝ => z (faceY i R p) p.2 :=
  hzm.comp ((measurePreserving_faceParam i).measurable.comp
    (measurable_const.prodMk measurable_id))

lemma faceIntegrable_of_faceL (hzm : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2)
    (hz0 : ∀ y s, 0 ≤ z y s) {i : Fin (n + 1)} {R : ℝ} (h : faceL i T z R ≠ ∞) :
    FaceIntegrable i R T z := by
  refine ⟨(measurable_face_slice hzm i R).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => hz0 _ _)]
  exact lt_top_iff_ne_top.2 h

lemma integral_face_eq (hzm : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2)
    (hz0 : ∀ y s, 0 ≤ z y s) (i : Fin (n + 1)) (R : ℝ) :
    ∫ p, z (faceY i R p) p.2 ∂(faceMeasure T) = (faceL i T z R).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hz0 _ _)
    (measurable_face_slice hzm i R).aestronglyMeasurable

/-- **V3e: a nonnegative subsolution of the heat equation lies below the heat convolution of its
initial datum.** Hypotheses: `z ≥ 0` measurable, continuous on `ℝᵈ × [0, T]`, pointwise regular
with `∂ₜz ≤ Δz` on `ℝᵈ × (0, T]`, `∫₀ᵀ∫ z < ∞`, bounded initial datum. -/
theorem le_initTerm (hT : 0 < T) (hz0 : ∀ y s, 0 ≤ z y s)
    (hzm : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2)
    (hzc : ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2) (univ ×ˢ Icc 0 T))
    (hzx : ∀ x, ∀ t ∈ Ioc 0 T, Reg2 (fun y => z y t) x)
    (hzt : ∀ x, ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ (z x) t)
    (hzsub : ∀ x, ∀ t ∈ Ioc 0 T, deriv (z x) t ≤ divergence (grad fun y => z y t) x)
    (hzI : IntegrableOn (fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2) (univ ×ˢ Icc 0 T))
    {M : ℝ} (hM : ∀ y, |z y 0| ≤ M) :
    ∀ x, ∀ t ∈ Ioc 0 T, z x t ≤ initTerm (fun y => z y 0) x t := by
  intro x t ht
  set Z := ∫⁻ q in univ ×ˢ Icc 0 T, ENNReal.ofReal (z q.1 q.2) with hZ
  have hZfin : Z ≠ ∞ := by
    have h := hzI.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => hz0 _ _)] at h
    exact h.ne
  set k := 2 * n + 3 with hk
  set c := decayC n T * (2 * (n + 1) * Z.toReal) with hc
  have hc0 : 0 ≤ c := mul_nonneg (decayC_nonneg _ _) (by positivity)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set A := max 1 (c / ε) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAc : c ≤ ε * A := by
    have := le_max_right 1 (c / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  set R0 := 2 * A + 2 * ‖x‖ + 2 with hR0
  have hxn : 0 ≤ ‖x‖ := norm_nonneg _
  have hR0pos : 0 < R0 := by positivity
  set a := R0 / 2 with ha
  have ha1 : 1 ≤ a := by rw [ha, hR0]; linarith
  obtain ⟨R, hR, hgood⟩ := exists_good_radius (T := T) hzm hR0pos
  have hsumZ : (∑ _j : Fin (n + 1) × Bool, Z) = (2 * (n + 1) : ℕ) * Z := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hbound_fin : (∑ _j : Fin (n + 1) × Bool, Z) / ENNReal.ofReal R0 ≠ ∞ := by
    refine ENNReal.div_ne_top ?_ (by simpa using hR0pos)
    rw [hsumZ]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hZfin
  have hsum_fin : ∑ j, faceLs T z R j ≠ ∞ := ne_top_of_le_ne_top hbound_fin hgood
  have hfin : ∀ j, faceLs T z R j ≠ ∞ := fun j =>
    ne_top_of_le_ne_top hsum_fin
      (Finset.single_le_sum (f := fun j => faceLs T z R j) (fun _ _ => zero_le)
        (Finset.mem_univ j))
  have hAll : AllFacesIntegrable R T z := fun i => by
    refine ⟨faceIntegrable_of_faceL hzm hz0 (hfin (i, true)), ?_⟩
    have h := faceIntegrable_of_faceL hzm hz0 (hfin (i, false))
    unfold FaceIntegrableNeg FaceIntegrable
    simp only [reflL_faceY]
    exact h
  have hRR0 : R0 ≤ R := hR.1
  have hxi : ∀ i, |x i| ≤ ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hxR : x ∈ ball (0 : Fin (n + 1) → ℝ) R := by
    rw [mem_ball_zero_iff]; linarith
  have hmain := le_heat_add_faces (t₁ := T) (by linarith) hT.le le_rfl hz0 hzc
    (fun x _ t ht => hzx x t ht) (fun x _ t ht => hzt x t ht) (fun x _ t ht => hzsub x t ht)
    hAll hM x hxR t ht
  -- each face term is small
  have hface : ∀ j, faceTerm R T z j x t ≤ decayC n T / a ^ k * (faceLs T z R j).toReal := by
    rintro ⟨i, _ | _⟩
    · have h := hypPotNeg_le_decay (hAll i).2 hz0 (x := x) (a := a) (t := t) (by linarith)
        (by have := (abs_le.mp (hxi i)).1; linarith [ha, hR0, hRR0, hA1]) ht.2
      rw [integral_face_eq hzm hz0] at h
      exact h
    · have h := hypPot_le_decay (hAll i).1 hz0 (x := x) (a := a) (t := t) (by linarith)
        (by have := (abs_le.mp (hxi i)).2; linarith [ha, hR0, hRR0, hA1]) ht.2
      rw [integral_face_eq hzm hz0] at h
      exact h
  have hsum_real : (∑ j, faceLs T z R j).toReal ≤ 2 * (n + 1) * Z.toReal := by
    calc (∑ j, faceLs T z R j).toReal
        ≤ ((∑ _j : Fin (n + 1) × Bool, Z) / ENNReal.ofReal R0).toReal :=
          ENNReal.toReal_mono hbound_fin hgood
      _ = 2 * (n + 1) * Z.toReal / R0 := by
          rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hR0pos.le, hsumZ, ENNReal.toReal_mul,
            ENNReal.toReal_natCast]
          push_cast; ring
      _ ≤ 2 * (n + 1) * Z.toReal := by
          apply div_le_self (by positivity); linarith
  have hak : a ≤ a ^ k := le_self_pow₀ ha1 (by omega)
  have hsmall : ∑ j, faceTerm R T z j x t ≤ ε := by
    calc ∑ j, faceTerm R T z j x t
        ≤ ∑ j, decayC n T / a ^ k * (faceLs T z R j).toReal :=
          Finset.sum_le_sum fun j _ => hface j
      _ = decayC n T / a ^ k * (∑ j, faceLs T z R j).toReal := by
          rw [← Finset.mul_sum, ENNReal.toReal_sum fun j _ => hfin j]
      _ ≤ decayC n T / a ^ k * (2 * (n + 1) * Z.toReal) := by
          gcongr
          exact div_nonneg (decayC_nonneg _ _) (by positivity)
      _ = c / a ^ k := by rw [hc]; ring
      _ ≤ c / A := by
          apply div_le_div_of_nonneg_left hc0 (by linarith)
          linarith [ha, hR0, hak]
      _ ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

end Limit

end MathlibExt.GameTheory.MFGUniqueness
