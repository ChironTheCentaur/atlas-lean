/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgSlab3D
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sphere caps and the logarithmic frame average (Haberman's Lemma h1, sphere part)

* `sph_cap_le`: `σ{ω ∈ S² : 1 - ⟨ω, u⟩² ≤ h} ≤ 24 h` (polar formula and a box of volume `8h`).
* `lintegral_sph_log_le`: if `0 ≤ F ≤ A` and `F(ω)·(1 - ⟨ω, u⟩²) ≤ B` then
  `∫_{S²} F dσ ≤ 24 B (1 + log (1 + A / B))` (layer cake: `σ{F > t} ≤ min(24, 24B/t)`).

This is the step where the frame average of the cut-off Cauchy symbol `|ξ|² |κ̂(P_ω ξ)|²` costs only
`log |ξ|`, while on a single frame it is unbounded (q step of Theorem A, rung Q6d).
-/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped ENNReal Pointwise

namespace MathlibExt.Analysis.Scattering.HabermanLemmaH1

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem volume_cyl_ball_le {u : R3} (hu : ‖u‖ = 1) {h : ℝ} (hh : 0 ≤ h) :
    volume {x : R3 | ‖x‖ ^ 2 - inner ℝ x u ^ 2 ≤ h ∧ ‖x‖ < 1} ≤ ENNReal.ofReal (8 * h) := by
  obtain ⟨b, hb⟩ := exists_basis_first hu
  set w : Fin 3 → ℝ := ![1, √h, √h]
  set T : Set (Fin 3 → ℝ) := Set.pi univ fun i => Icc (-w i) (w i)
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsub : {x : R3 | ‖x‖ ^ 2 - inner ℝ x u ^ 2 ≤ h ∧ ‖x‖ < 1} ⊆ coordEquiv b ⁻¹' T := by
    rintro x ⟨hx1, hx2⟩
    have hsum := b.sum_sq_inner_right x
    rw [Fin.sum_univ_three, hb, real_inner_comm] at hsum
    have h1 : inner ℝ (b 1) x ^ 2 ≤ h := by nlinarith [sq_nonneg (inner ℝ (b 2) x)]
    have h2 : inner ℝ (b 2) x ^ 2 ≤ h := by nlinarith [sq_nonneg (inner ℝ (b 1) x)]
    simp only [mem_preimage, T, mem_pi, mem_univ, true_implies, mem_Icc, ← abs_le]
    intro i
    fin_cases i
    · exact (abs_coord_le b x 0).trans (by simpa [w] using hx2.le)
    · simp only [w, coordEquiv_apply]; simpa using Real.abs_le_sqrt h1
    · simp only [w, coordEquiv_apply]; simpa using Real.abs_le_sqrt h2
  calc volume {x : R3 | ‖x‖ ^ 2 - inner ℝ x u ^ 2 ≤ h ∧ ‖x‖ < 1}
      ≤ volume (coordEquiv b ⁻¹' T) := measure_mono hsub
    _ = volume T := (measurePreserving_coordEquiv b).measure_preimage hT.nullMeasurableSet
    _ = ENNReal.ofReal (8 * h) := by
        rw [volume_pi_pi, Fin.prod_univ_three]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.volume_Icc]
        have hs := Real.sqrt_nonneg h
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith [hs])]
        congr 1
        have : √h * √h = h := Real.mul_self_sqrt hh
        nlinarith

theorem measurableSet_cap (u : R3) (h : ℝ) :
    MeasurableSet {ω : Metric.sphere (0 : R3) 1 | 1 - inner ℝ (ω : R3) u ^ 2 ≤ h} :=
  measurableSet_le (measurable_const.sub
    ((continuous_subtype_val.inner continuous_const).pow 2).measurable) measurable_const

/-- **Cap area**: `σ{ω ∈ S² : 1 - ⟨ω, u⟩² ≤ h} ≤ 24 h`. -/
theorem sph_cap_le {u : R3} (hu : ‖u‖ = 1) {h : ℝ} (hh : 0 ≤ h) :
    sph {ω : Metric.sphere (0 : R3) 1 | 1 - inner ℝ (ω : R3) u ^ 2 ≤ h} ≤
      ENNReal.ofReal (24 * h) := by
  set B := {ω : Metric.sphere (0 : R3) 1 | 1 - inner ℝ (ω : R3) u ^ 2 ≤ h} with hB
  rw [sph, Measure.toSphere_apply' _ (measurableSet_cap u h), finrank_euclideanSpace_fin]
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' B) ⊆
      {x : R3 | ‖x‖ ^ 2 - inner ℝ x u ^ 2 ≤ h ∧ ‖x‖ < 1} := by
    rintro x ⟨r, hr, y, ⟨ω, hω, rfl⟩, rfl⟩
    simp only [hB, mem_ofPred_eq] at hω
    have hn : ‖(ω : R3)‖ = 1 := by simp
    refine ⟨?_, ?_⟩
    · rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.1.le, real_inner_smul_left]
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      have hq : 0 ≤ 1 - inner ℝ (ω : R3) u ^ 2 := by
        have := abs_real_inner_le_norm (ω : R3) u
        rw [hn, hu, one_mul] at this
        nlinarith [abs_nonneg (inner ℝ (ω : R3) u), sq_abs (inner ℝ (ω : R3) u)]
      calc r ^ 2 - (r * inner ℝ (ω : R3) u) ^ 2 = r ^ 2 * (1 - inner ℝ (ω : R3) u ^ 2) := by ring
        _ ≤ 1 * h := mul_le_mul hr2 hω hq zero_le_one
        _ = h := one_mul h
    · rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.1.le]; exact hr.2
  calc ((3 : ℕ) : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • (Subtype.val '' B : Set R3))
      ≤ 3 * ENNReal.ofReal (8 * h) := by
        push_cast; gcongr; exact (measure_mono hsub).trans (volume_cyl_ball_le hu hh)
    _ = ENNReal.ofReal (24 * h) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring


theorem one_sub_inner_sq_nonneg {u : R3} (hu : ‖u‖ = 1) (ω : Metric.sphere (0 : R3) 1) :
    0 ≤ 1 - inner ℝ (ω : R3) u ^ 2 := by
  have hn : ‖(ω : R3)‖ = 1 := by simp
  have := abs_real_inner_le_norm (ω : R3) u
  rw [hn, hu, one_mul] at this
  nlinarith [abs_nonneg (inner ℝ (ω : R3) u), sq_abs (inner ℝ (ω : R3) u)]

/-- **Logarithmic frame average**: if `0 ≤ F ≤ A` and `F(ω)(1 - ⟨ω,u⟩²) ≤ B` on `S²`, then
`∫_{S²} F dσ ≤ 24 B (1 + log (1 + A/B))`. -/
theorem lintegral_sph_log_le {u : R3} (hu : ‖u‖ = 1) {F : Metric.sphere (0 : R3) 1 → ℝ}
    (hF : Measurable F) (h0 : ∀ ω, 0 ≤ F ω) {A B : ℝ} (hB : 0 < B) (hA : ∀ ω, F ω ≤ A)
    (hFB : ∀ ω, F ω * (1 - inner ℝ (ω : R3) u ^ 2) ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂sph ≤ ENNReal.ofReal (24 * B * (1 + Real.log (1 + A / B))) := by
  have hA0 : 0 ≤ A := (h0 ⟨u, by simp [hu]⟩).trans (hA _)
  set M := max B (B + A) with hM
  have hBM : B ≤ M := le_max_left _ _
  have hAM : A ≤ M := by rw [hM]; exact le_max_of_le_right (by linarith)
  rw [lintegral_eq_lintegral_meas_lt sph (Filter.Eventually.of_forall h0) hF.aemeasurable]
  -- the level sets sit in caps
  have hcap : ∀ t : ℝ, 0 < t → sph {ω | t < F ω} ≤ ENNReal.ofReal (24 * (B / t)) := by
    intro t ht
    have hs : {ω : Metric.sphere (0 : R3) 1 | t < F ω} ⊆
        {ω | 1 - inner ℝ (ω : R3) u ^ 2 ≤ B / t} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      rw [le_div_iff₀ ht]
      have hq := one_sub_inner_sq_nonneg hu ω
      nlinarith [hFB ω, mul_le_mul_of_nonneg_right hω.le hq]
    exact (measure_mono hs).trans (sph_cap_le hu (by positivity))
  have hall : ∀ t : ℝ, sph {ω | t < F ω} ≤ ENNReal.ofReal 24 := by
    intro t
    have hs : {ω : Metric.sphere (0 : R3) 1 | t < F ω} ⊆
        {ω | 1 - inner ℝ (ω : R3) u ^ 2 ≤ 1} := by
      intro ω _
      simp only [mem_ofPred_eq]
      nlinarith [sq_nonneg (inner ℝ (ω : R3) u)]
    exact (measure_mono hs).trans ((sph_cap_le hu zero_le_one).trans (by simp))
  have hnone : ∀ t : ℝ, M ≤ t → sph {ω | t < F ω} = 0 := by
    intro t ht
    have : {ω | t < F ω} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [hA ω]
    rw [this, measure_empty]
  have hdisj : Disjoint (Ioc (0 : ℝ) B) (Ioi B) :=
    Set.disjoint_left.2 fun t h1 h2 => absurd h2 (not_lt.2 h1.2)
  rw [← Ioc_union_Ioi_eq_Ioi hB.le, lintegral_union measurableSet_Ioi hdisj]
  have hI1 : ∫⁻ t in Ioc (0 : ℝ) B, sph {ω | t < F ω} ≤ ENNReal.ofReal (24 * B) := by
    calc ∫⁻ t in Ioc (0 : ℝ) B, sph {ω | t < F ω} ≤ ∫⁻ _ in Ioc (0 : ℝ) B, ENNReal.ofReal 24 :=
          setLIntegral_mono measurable_const fun t _ => hall t
      _ = ENNReal.ofReal (24 * B) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
  have hsub : Ioi B ⊆ Ioo B M ∪ Ici M := fun t (ht : B < t) => by
    rcases lt_or_ge t M with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  have hint : IntegrableOn (fun t : ℝ => 24 * B * t⁻¹) (Ioo B M) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (hB.trans_le ht.1).ne')
  have hI2 : ∫⁻ t in Ioi B, sph {ω | t < F ω} ≤
      ENNReal.ofReal (24 * B * Real.log (1 + A / B)) := by
    calc ∫⁻ t in Ioi B, sph {ω | t < F ω}
        ≤ ∫⁻ t in Ioo B M ∪ Ici M, sph {ω | t < F ω} := lintegral_mono_set hsub
      _ ≤ (∫⁻ t in Ioo B M, sph {ω | t < F ω}) + ∫⁻ t in Ici M, sph {ω | t < F ω} :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ t in Ioo B M, ENNReal.ofReal (24 * B * t⁻¹)) + ∫⁻ _ in Ici M, 0 := by
          refine add_le_add (setLIntegral_mono (s := Ioo B M)
              (g := fun t => ENNReal.ofReal (24 * B * t⁻¹))
              ((measurable_const.mul measurable_inv).ennreal_ofReal) fun t ht => ?_)
            (setLIntegral_mono (s := Ici M) (g := fun _ => (0 : ℝ≥0∞)) measurable_const
              fun t (ht : M ≤ t) => (hnone t ht).le)
          have ht0 : 0 < t := hB.trans ht.1
          simpa [div_eq_mul_inv, mul_assoc] using hcap t ht0
      _ = ENNReal.ofReal (∫ t in Ioo B M, 24 * B * t⁻¹) := by
          simp only [lintegral_zero, add_zero]
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
            have : 0 < t := hB.trans ht.1
            simp only [Pi.zero_apply]; positivity
      _ ≤ ENNReal.ofReal (24 * B * Real.log (1 + A / B)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hBM,
            intervalIntegral.integral_const_mul, integral_inv_of_pos hB (hB.trans_le hBM)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.log_le_log (div_pos (hB.trans_le hBM) hB)
          rw [div_le_iff₀ hB, add_mul, one_mul, div_mul_cancel₀ _ hB.ne', hM]
          exact max_le (by linarith) (by linarith)
  calc (∫⁻ t in Ioc (0 : ℝ) B, sph {ω | t < F ω}) + ∫⁻ t in Ioi B, sph {ω | t < F ω}
      ≤ ENNReal.ofReal (24 * B) + ENNReal.ofReal (24 * B * Real.log (1 + A / B)) :=
        add_le_add hI1 hI2
    _ = ENNReal.ofReal (24 * B * (1 + Real.log (1 + A / B))) := by
        have hl : 0 ≤ Real.log (1 + A / B) :=
          Real.log_nonneg (by linarith [div_nonneg hA0 hB.le])
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end MathlibExt.Analysis.Scattering.HabermanLemmaH1
