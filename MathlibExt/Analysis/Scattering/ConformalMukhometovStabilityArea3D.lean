/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityWitness3D

/-!
# Global conformal stability on the 3D cube: the constant is the boundary area (G3)

`ConformalMukhometovStability3D` proves, for two simple conformal metrics `gⱼ = e^{2μⱼ} δ` on
the cube `Q_L` whose boundary distances differ by at most `η`,
`∫_{Q_L} (a + b)(a - b)² ≤ (2/√3) η (K₁ + K₂)` with `Kⱼ = santaloMass μⱼ L`, the mass of the
Santaló boundary measure divided by the band constant. Here we compute `Kⱼ` exactly:

* `lintegral_half_shell_three`: `∫_{a ≤ |w|² ≤ b, ±wᵢ < 0} |wᵢ| dw = π (b² - a²) / 4`
  (slicing `ℝ³ = ℝ × ℝ²`, annulus areas, one-variable integral);
* `lintegral_velocity_band`: the velocity integral at a boundary point is `e^{2μ} π (b² - a²)/4`;
* `lintegral_faceSlab`, `santaloMeasure_univ_eq`: the Santaló measure of everything is
  `π (b² - a²)/4 · Σ_faces ∫_face e^{2μ} dσ`;
* `santaloMass_eq_areaConst_mul`: `Kⱼ = κ · Area_{gⱼ}(∂Q_L)`,
  `κ = 3 / (16 ((5/4)^{3/2} - (3/4)^{3/2}))`;
* `mukhometov_conformal_stability_3D_area`, `mukhometov_conformal_stability_3D_area_le`:
  `∫_{Q_L} (a + b)(a - b)² ≤ (2/√3) κ η (A₁ + A₂) ≤ (3/10) η (A₁ + A₂)`, with `Aⱼ` the
  `gⱼ`-area of `∂Q_L` (`boundaryArea`), and the flat-versus-bowl instance.

`(2/√3) κ = 3 / (5√15 - 9) ≈ 0.2894`; the paper constant is `1/4`, lost to the energy band
`[3/4, 5/4]` used by the Lean Santaló formula.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D

open MeasureTheory Set Filter _root_.Topology Real Metric
open scoped ENNReal NNReal

section Shell

/-- The one-dimensional profile `t ↦ t π ((b - t²)₊ - (a - t²)₊)`. -/
noncomputable def shellProfile (a b t : ℝ) : ℝ :=
  t * π * (max (b - t ^ 2) 0 - max (a - t ^ 2) 0)

lemma integral_shellProfile {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in (0 : ℝ)..Real.sqrt b, shellProfile a b t = π * (b ^ 2 - a ^ 2) / 4 := by
  have hsa := Real.sqrt_nonneg a
  have hsab : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hc : Continuous (shellProfile a b) := by unfold shellProfile; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.sqrt a)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ t in (0 : ℝ)..Real.sqrt a, shellProfile a b t =
      ∫ t in (0 : ℝ)..Real.sqrt a, (π * (b - a)) * t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hsa] at ht
    have ht2 : t ^ 2 ≤ a := by
      have := Real.sq_sqrt ha; nlinarith [ht.1, ht.2]
    simp only [shellProfile]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have h2 : ∫ t in Real.sqrt a..Real.sqrt b, shellProfile a b t =
      ∫ t in Real.sqrt a..Real.sqrt b, (π * b * t - π * t ^ 3) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hsab] at ht
    have hb2 : t ^ 2 ≤ b := by
      have := Real.sq_sqrt (ha.trans hab); nlinarith [ht.1, ht.2]
    have ha2 : a ≤ t ^ 2 := by
      have := Real.sq_sqrt ha; nlinarith [ht.1, ht.2]
    simp only [shellProfile]
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [h1, h2, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ => π * b * t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => π * t ^ 3).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_id, integral_pow]
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt (ha.trans hab)
  have hA4 : Real.sqrt a ^ 4 = a ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hA]
  have hB4 : Real.sqrt b ^ 4 = b ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hB]
  norm_num
  rw [hA, hB, hA4, hB4]; ring

lemma shellProfile_nonneg {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) : 0 ≤ shellProfile a b t := by
  unfold shellProfile
  have : max (a - t ^ 2) 0 ≤ max (b - t ^ 2) 0 := max_le_max (by linarith) le_rfl
  have := Real.pi_pos
  have h1 : 0 ≤ t * π := by positivity
  nlinarith

lemma lintegral_Ioi_shellProfile {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (shellProfile a b t) =
      ENNReal.ofReal (π * (b ^ 2 - a ^ 2) / 4) := by
  have hsb := Real.sqrt_nonneg b
  have hc : Continuous (shellProfile a b) := by unfold shellProfile; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi hsb, lintegral_union measurableSet_Ioi
    (Ioc_disjoint_Ioi le_rfl)]
  have h0 : ∫⁻ t in Ioi (Real.sqrt b), ENNReal.ofReal (shellProfile a b t) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun t ht => ?_,
      lintegral_zero]
    have hb : b < t ^ 2 := by
      have := Real.sq_sqrt (ha.trans hab)
      have ht' : Real.sqrt b < t := ht
      nlinarith
    simp only [shellProfile]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp
  rw [h0, add_zero, ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => shellProfile_nonneg hab ht.1.le),
    ← intervalIntegral.integral_of_le hsb, integral_shellProfile ha hab]

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D in
lemma lintegral_half_shell {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (s : Bool) :
    ∫⁻ t in {t : ℝ | faceSign s * t < 0},
        ENNReal.ofReal (|t| * π * (max (b - t ^ 2) 0 - max (a - t ^ 2) 0)) =
      ENNReal.ofReal (π * (b ^ 2 - a ^ 2) / 4) := by
  cases s
  · have hset : {t : ℝ | faceSign false * t < 0} = Ioi 0 := by
      ext t; simp [faceSign]
    rw [hset, ← lintegral_Ioi_shellProfile ha hab]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [shellProfile, abs_of_pos (show (0:ℝ) < t from ht)]
  · have hset : {t : ℝ | faceSign true * t < 0} = Neg.neg ⁻¹' Ioi 0 := by
      ext t; simp [faceSign]
    rw [hset, ← lintegral_Ioi_shellProfile ha hab, ←
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun t => ENNReal.ofReal (shellProfile a b t))]
    refine setLIntegral_congr_fun (measurableSet_Ioi.preimage (measurable_neg (G := ℝ)))
      fun t ht => ?_
    have ht' : t < 0 := by simpa using ht
    simp only [shellProfile, abs_of_neg ht', neg_sq]

lemma volume_normSq_le_two (c : ℝ) :
    volume {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 ≤ c} =
      ENNReal.ofReal (π * max c 0) := by
  rcases lt_or_ge c 0 with hc | hc
  · have : {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 ≤ c} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hc.trans_le (sq_nonneg _)
    rw [this, max_eq_right hc.le]; simp
  · have : {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 ≤ c} = closedBall 0 (Real.sqrt c) := by
      ext u
      rw [mem_ofPred_eq, mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) hc]
    rw [this, EuclideanSpace.volume_closedBall_fin_two, max_eq_left hc,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hc,
      ← ENNReal.ofReal_mul hc, mul_comm]

lemma volume_normSq_lt_two (c : ℝ) :
    volume {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 < c} =
      ENNReal.ofReal (π * max c 0) := by
  rcases le_or_gt c 0 with hc | hc
  · have : {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 < c} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hc.trans (sq_nonneg _)
    rw [this, max_eq_right hc]; simp
  · have : {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 < c} = ball 0 (Real.sqrt c) := by
      ext u
      rw [mem_ofPred_eq, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
    rw [this, EuclideanSpace.volume_ball_fin_two, max_eq_left hc.le,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hc.le,
      ← ENNReal.ofReal_mul hc.le, mul_comm]

lemma volume_annulus_two {a b : ℝ} (hab : a ≤ b) :
    volume {z : Fin 2 → ℝ | a ≤ ∑ k, z k ^ 2 ∧ ∑ k, z k ^ 2 ≤ b} =
      ENNReal.ofReal (π * (max b 0 - max a 0)) := by
  have hn : ∀ z : Fin 2 → ℝ, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      ∑ k, z k ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hpre : {z : Fin 2 → ℝ | a ≤ ∑ k, z k ^ 2 ∧ ∑ k, z k ^ 2 ≤ b} =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        ({u | ‖u‖ ^ 2 ≤ b} \ {u | ‖u‖ ^ 2 < a}) := by
    ext z; simp only [mem_ofPred_eq, mem_preimage, Set.mem_sdiff, hn, not_lt]; tauto
  have hmeas : ∀ c : ℝ, MeasurableSet {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 ≤ c} :=
    fun c => measurableSet_le (by fun_prop) measurable_const
  have hmeas' : ∀ c : ℝ, MeasurableSet {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 < c} :=
    fun c => measurableSet_lt (by fun_prop) measurable_const
  rw [hpre, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      ((hmeas b).diff (hmeas' a)).nullMeasurableSet,
    measure_sdiff (show {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 < a} ⊆ {u | ‖u‖ ^ 2 ≤ b} from
      fun u hu => by simp only [mem_ofPred_eq] at hu ⊢; linarith)
      (hmeas' a).nullMeasurableSet (by rw [volume_normSq_lt_two]; exact ENNReal.ofReal_ne_top),
    volume_normSq_le_two, volume_normSq_lt_two, ← ENNReal.ofReal_sub _
      (mul_nonneg Real.pi_pos.le (le_max_right _ _))]
  ring_nf

/-- Coordinates `x ↦ (x_i, (x_j)_{j ≠ i})` on `ℝ³`, as a measurable equivalence. -/
noncomputable def splitCoord (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i)

lemma measurePreserving_splitCoord (i : Fin 3) :
    MeasurePreserving (splitCoord i) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

lemma splitCoord_symm_apply (i : Fin 3) (q : ℝ × (Fin 2 → ℝ)) :
    (splitCoord i).symm q = WithLp.toLp 2 (Fin.insertNth i q.1 q.2) := by
  rfl

lemma splitCoord_symm_apply_self (i : Fin 3) (q : ℝ × (Fin 2 → ℝ)) :
    (splitCoord i).symm q i = q.1 := by
  rw [splitCoord_symm_apply]; simp

lemma norm_sq_splitCoord_symm (i : Fin 3) (q : ℝ × (Fin 2 → ℝ)) :
    ‖(splitCoord i).symm q‖ ^ 2 = q.1 ^ 2 + ∑ k, q.2 k ^ 2 := by
  rw [splitCoord_symm_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
  simp [Real.norm_eq_abs, sq_abs]

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D in
/-- **Half-shell flux integral:** `∫_{a ≤ |w|² ≤ b, ±w_i < 0} |w_i| dw = π (b² - a²) / 4`. -/
theorem lintegral_half_shell_three {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin 3)
    (s : Bool) :
    ∫⁻ w : EuclideanSpace ℝ (Fin 3),
        {w : EuclideanSpace ℝ (Fin 3) | faceSign s * w i < 0 ∧ a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b}.indicator
          (fun w => ENNReal.ofReal |w i|) w =
      ENNReal.ofReal (π * (b ^ 2 - a ^ 2) / 4) := by
  set S : Set (ℝ × (Fin 2 → ℝ)) :=
    {q | faceSign s * q.1 < 0 ∧ a ≤ q.1 ^ 2 + ∑ k, q.2 k ^ 2 ∧ q.1 ^ 2 + ∑ k, q.2 k ^ 2 ≤ b}
  have hS : MeasurableSet S := by
    have h1 : Measurable fun q : ℝ × (Fin 2 → ℝ) => faceSign s * q.1 := by fun_prop
    have h2 : Measurable fun q : ℝ × (Fin 2 → ℝ) => q.1 ^ 2 + ∑ k, q.2 k ^ 2 := by fun_prop
    exact (measurableSet_lt h1 measurable_const).inter
      ((measurableSet_le measurable_const h2).inter (measurableSet_le h2 measurable_const))
  rw [← (measurePreserving_splitCoord i).symm.lintegral_comp_emb
    (splitCoord i).symm.measurableEmbedding]
  have hfun : (fun q => {w : EuclideanSpace ℝ (Fin 3) |
        faceSign s * w i < 0 ∧ a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b}.indicator
          (fun w => ENNReal.ofReal |w i|) ((splitCoord i).symm q)) =
      S.indicator (fun q => ENNReal.ofReal |q.1|) := by
    funext q
    simp only [indicator_apply, mem_ofPred_eq, splitCoord_symm_apply_self,
      norm_sq_splitCoord_symm, S]
  have hf : Measurable (S.indicator fun q : ℝ × (Fin 2 → ℝ) => ENNReal.ofReal |q.1|) :=
    (by fun_prop : Measurable fun q : ℝ × (Fin 2 → ℝ) => ENNReal.ofReal |q.1|).indicator hS
  rw [hfun, Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
  have hT : MeasurableSet {t : ℝ | faceSign s * t < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  have inner : ∀ t : ℝ, ∫⁻ z : Fin 2 → ℝ, S.indicator (fun q => ENNReal.ofReal |q.1|) (t, z) =
      {t : ℝ | faceSign s * t < 0}.indicator
        (fun t => ENNReal.ofReal (|t| * π * (max (b - t ^ 2) 0 - max (a - t ^ 2) 0))) t := by
    intro t
    by_cases ht : faceSign s * t < 0
    · rw [indicator_of_mem (show t ∈ {t : ℝ | faceSign s * t < 0} from ht)]
      have hset : (fun z : Fin 2 → ℝ => S.indicator (fun q => ENNReal.ofReal |q.1|) (t, z)) =
          {z : Fin 2 → ℝ | a - t ^ 2 ≤ ∑ k, z k ^ 2 ∧ ∑ k, z k ^ 2 ≤ b - t ^ 2}.indicator
            (fun _ => ENNReal.ofReal |t|) := by
        funext z
        have hiff : (t, z) ∈ S ↔
            z ∈ {z : Fin 2 → ℝ | a - t ^ 2 ≤ ∑ k, z k ^ 2 ∧ ∑ k, z k ^ 2 ≤ b - t ^ 2} := by
          simp only [S, mem_ofPred_eq, ht, true_and]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        by_cases hz : (t, z) ∈ S
        · rw [indicator_of_mem hz, indicator_of_mem (hiff.1 hz)]
        · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hiff.2 h))]
      have hmz : MeasurableSet
          {z : Fin 2 → ℝ | a - t ^ 2 ≤ ∑ k, z k ^ 2 ∧ ∑ k, z k ^ 2 ≤ b - t ^ 2} := by
        have h2 : Measurable fun z : Fin 2 → ℝ => ∑ k, z k ^ 2 := by fun_prop
        exact (measurableSet_le measurable_const h2).inter (measurableSet_le h2 measurable_const)
      rw [hset, lintegral_indicator_const hmz, volume_annulus_two (by linarith),
        ← ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    · rw [indicator_of_notMem (show t ∉ {t : ℝ | faceSign s * t < 0} from ht)]
      have : ∀ z : Fin 2 → ℝ, (t, z) ∉ S := fun z hz => ht hz.1
      simp [indicator_of_notMem (this _)]
  simp_rw [inner]
  rw [lintegral_indicator hT, lintegral_half_shell ha hab]

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D in
/-- **Velocity integral at a boundary point:** with conformal factor `e^{2m}`, the inward
velocities of energy in `[a, b]`, weighted by `e^{6m} |v_i|`, have mass `e^{2m} π (b² - a²)/4`. -/
theorem lintegral_velocity_band {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin 3) (s : Bool)
    (m : ℝ) :
    ∫⁻ v : EuclideanSpace ℝ (Fin 3),
        {v : EuclideanSpace ℝ (Fin 3) | faceSign s * v i < 0 ∧
          Real.exp (2 * m) * ‖v‖ ^ 2 ∈ Icc a b}.indicator
          (fun v => ENNReal.ofReal (Real.exp (6 * m) * |v i|)) v =
      ENNReal.ofReal (Real.exp (2 * m)) * ENNReal.ofReal (π * (b ^ 2 - a ^ 2) / 4) := by
  set G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := {v : EuclideanSpace ℝ (Fin 3) |
      faceSign s * v i < 0 ∧ Real.exp (2 * m) * ‖v‖ ^ 2 ∈ Icc a b}.indicator
        (fun v => ENNReal.ofReal (Real.exp (6 * m) * |v i|)) with hGdef
  have hGm : Measurable G := by
    have h1 : Measurable fun v : EuclideanSpace ℝ (Fin 3) => faceSign s * v i := by fun_prop
    have h2 : Measurable fun v : EuclideanSpace ℝ (Fin 3) => Real.exp (2 * m) * ‖v‖ ^ 2 := by
      fun_prop
    exact (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal (Real.exp (6 * m) * |v i|)).indicator
        ((measurableSet_lt h1 measurable_const).inter (h2 measurableSet_Icc))
  set r : ℝ := Real.exp (-m)
  have hr : 0 < r := Real.exp_pos _
  have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin 3))) hr.ne'
  have hsub : ∫⁻ w, G (r • w) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))⁻¹| * ∫⁻ v, G v := by
    rw [← lintegral_map hGm (measurable_const_smul r), hmap, lintegral_smul_measure]; rfl
  have hpt : (fun w => G (r • w)) = fun w => ENNReal.ofReal (Real.exp (5 * m)) *
      {w : EuclideanSpace ℝ (Fin 3) | faceSign s * w i < 0 ∧ a ≤ ‖w‖ ^ 2 ∧
        ‖w‖ ^ 2 ≤ b}.indicator (fun w => ENNReal.ofReal |w i|) w := by
    funext w
    have hnorm : Real.exp (2 * m) * ‖r • w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, ← mul_assoc, ← Real.exp_nat_mul,
        ← Real.exp_add]
      norm_num
    have hcoord : (r • w) i = r * w i := by simp
    have hsign : faceSign s * (r • w) i < 0 ↔ faceSign s * w i < 0 := by
      rw [hcoord, show faceSign s * (r * w i) = r * (faceSign s * w i) by ring]
      constructor
      · intro h; by_contra hc; nlinarith [mul_nonneg hr.le (not_lt.1 hc)]
      · intro h; exact mul_neg_of_pos_of_neg hr h
    by_cases hw : faceSign s * w i < 0 ∧ a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b
    · rw [indicator_of_mem (show w ∈ {w : EuclideanSpace ℝ (Fin 3) | faceSign s * w i < 0 ∧
        a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} from hw), hGdef, indicator_of_mem (show r • w ∈
        {v : EuclideanSpace ℝ (Fin 3) | faceSign s * v i < 0 ∧
          Real.exp (2 * m) * ‖v‖ ^ 2 ∈ Icc a b} from
        ⟨hsign.2 hw.1, by rw [hnorm]; exact ⟨hw.2.1, hw.2.2⟩⟩), ← ENNReal.ofReal_mul
        (Real.exp_pos _).le, hcoord, abs_mul, abs_of_pos hr]
      congr 1
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · rw [indicator_of_notMem (show w ∉ {w : EuclideanSpace ℝ (Fin 3) | faceSign s * w i < 0 ∧
        a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} from hw), mul_zero, hGdef, indicator_of_notMem]
      rintro ⟨h1, h2⟩
      rw [hnorm] at h2
      exact hw ⟨hsign.1 h1, h2.1, h2.2⟩
  rw [hpt, lintegral_const_mul _ ((by fun_prop : Measurable fun w : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal |w i|).indicator ?_), lintegral_half_shell_three ha hab i s] at hsub
  · have hk : ENNReal.ofReal |(r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))⁻¹| =
        ENNReal.ofReal (Real.exp (3 * m)) := by
      rw [finrank_euclideanSpace_fin, ← Real.exp_nat_mul, ← Real.exp_neg,
        abs_of_pos (Real.exp_pos _)]
      congr 2; push_cast; ring
    rw [hk] at hsub
    calc ∫⁻ v, G v
        = ENNReal.ofReal (Real.exp (-3 * m)) * (ENNReal.ofReal (Real.exp (3 * m)) * ∫⁻ v, G v) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          simp
      _ = ENNReal.ofReal (Real.exp (-3 * m)) * (ENNReal.ofReal (Real.exp (5 * m)) *
            ENNReal.ofReal (π * (b ^ 2 - a ^ 2) / 4)) := by rw [← hsub]
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3; ring
  · have h2 : Measurable fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖ ^ 2 := by fun_prop
    have h1 : Measurable fun w : EuclideanSpace ℝ (Fin 3) => faceSign s * w i := by fun_prop
    exact (measurableSet_lt h1 measurable_const).inter
      ((measurableSet_le measurable_const h2).inter (measurableSet_le h2 measurable_const))

end Shell


section Face

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/-- The `g`-area of the open face `(i, s)` of `Q_L` for `g = e^{2μ} δ`: the face is parametrized
by its two tangential coordinates `z`, and the area element of `e^{2μ} δ` on it is `e^{2μ} dz`. -/
noncomputable def faceArea (μ : Ed 3 → ℝ) (L : ℝ) (i : Fin 3) (s : Bool) : ℝ≥0∞ :=
  ∫⁻ z : Fin 2 → ℝ in Set.pi univ (fun _ => Ioo (-(L / 2)) (L / 2)),
    ENNReal.ofReal (Real.exp (2 * μ (WithLp.toLp 2 (Fin.insertNth i (faceSign s * L / 2) z))))

lemma facePoint_splitCoord_symm (L : ℝ) (i : Fin 3) (s : Bool) (q : ℝ × (Fin 2 → ℝ)) :
    facePoint L i s ((splitCoord i).symm q) =
      WithLp.toLp 2 (Fin.insertNth i (faceSign s * L / 2) q.2) := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · rw [facePoint_apply_self]; simp
  · rw [facePoint_apply_ne L (Fin.succAbove_ne i k), splitCoord_symm_apply]; simp

lemma facePoint_mem_openFace_splitCoord_iff (L : ℝ) (i : Fin 3) (s : Bool)
    (q : ℝ × (Fin 2 → ℝ)) :
    facePoint L i s ((splitCoord i).symm q) ∈ openFace L i s ↔
      q.2 ∈ Set.pi univ (fun _ => Ioo (-(L / 2)) (L / 2)) := by
  rw [facePoint_mem_openFace_iff, Fin.forall_iff_succAbove i]
  simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and, Fin.succAbove_ne i,
    not_false_eq_true, forall_const, splitCoord_symm_apply, Set.mem_pi, mem_univ, mem_Ioo,
    abs_lt]
  simp

lemma volume_faceTime_slab (L : ℝ) (s : Bool) :
    volume {t : ℝ | L / 2 - faceSign s * t ∈ Ioo 0 1} = 1 := by
  cases s
  · have : {t : ℝ | L / 2 - faceSign false * t ∈ Ioo 0 1} = Ioo (-(L / 2)) (1 - L / 2) := by
      ext t; simp only [faceSign, mem_ofPred_eq, mem_Ioo]; constructor <;> intro h <;>
        constructor <;> simp at * <;> linarith [h.1, h.2]
    rw [this, Real.volume_Ioo]; norm_num
  · have : {t : ℝ | L / 2 - faceSign true * t ∈ Ioo 0 1} = Ioo (L / 2 - 1) (L / 2) := by
      ext t; simp only [faceSign, mem_ofPred_eq, mem_Ioo]; constructor <;> intro h <;>
        constructor <;> simp at * <;> linarith [h.1, h.2]
    rw [this, Real.volume_Ioo]; norm_num

lemma measurableSet_openFace (L : ℝ) (i : Fin 3) (s : Bool) : MeasurableSet (openFace L i s) := by
  have : openFace L i s = {x : Ed 3 | x i = faceSign s * L / 2} ∩
      ⋂ j : Fin 3, {x : Ed 3 | j ≠ i → |x j| < L / 2} := by
    ext x; simp [openFace]
  rw [this]
  refine (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j ≠ i
  · simpa [hj] using measurableSet_lt (by fun_prop : Measurable fun x : Ed 3 => |x j|)
      measurable_const
  · simp [hj]

variable {μ : Ed 3 → ℝ}

/-- **One face of the Santaló measure:** its mass is `π (b² - a²) / 4` times the face's
`g`-area. -/
theorem lintegral_faceSlab (hμ : Continuous μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (L : ℝ)
    (i : Fin 3) (s : Bool) :
    ∫⁻ p in faceSlab (μ := μ) L a b i s,
        ENNReal.ofReal (liouvilleWeight 3 μ (facePoint L i s p.1) * |p.2 i|) =
      ENNReal.ofReal (π * (b ^ 2 - a ^ 2) / 4) * faceArea μ L i s := by
  set C := ENNReal.ofReal (π * (b ^ 2 - a ^ 2) / 4)
  have hμm := hμ.measurable
  have hfp : Measurable (facePoint L i s) := by unfold facePoint; fun_prop
  have hft : Measurable (faceTime L i s) := by unfold faceTime; fun_prop
  set X : Set (Ed 3) := {x | facePoint L i s x ∈ openFace L i s ∧ faceTime L i s x ∈ Ioo 0 1}
  have hX : MeasurableSet X :=
    ((measurableSet_openFace L i s).preimage hfp).inter (measurableSet_Ioo.preimage hft)
  have hSlab : MeasurableSet (faceSlab (μ := μ) L a b i s) := by
    have h1 : Measurable fun p : Phase 3 => faceSign s * p.2 i := by fun_prop
    have h2 : Measurable fun p : Phase 3 => conformalEnergy μ (facePoint L i s p.1, p.2) := by
      unfold conformalEnergy; fun_prop
    exact ((measurableSet_openFace L i s).preimage (hfp.comp measurable_fst)).inter
      ((measurableSet_lt h1 measurable_const).inter ((h2 measurableSet_Icc).inter
        (measurableSet_Ioo.preimage (hft.comp measurable_fst))))
  set W : Phase 3 → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (liouvilleWeight 3 μ (facePoint L i s p.1) * |p.2 i|)
  have hW : Measurable W := by
    simp only [W, liouvilleWeight]; fun_prop
  have hint : Measurable ((faceSlab (μ := μ) L a b i s).indicator W) := hW.indicator hSlab
  rw [← lintegral_indicator hSlab, Measure.volume_eq_prod, lintegral_prod _ hint.aemeasurable]
  have inner : ∀ x : Ed 3, ∫⁻ v, (faceSlab (μ := μ) L a b i s).indicator W (x, v) =
      X.indicator (fun x => ENNReal.ofReal (Real.exp (2 * μ (facePoint L i s x))) * C) x := by
    intro x
    by_cases hx : x ∈ X
    · rw [indicator_of_mem hx, ← lintegral_velocity_band ha hab i s (μ (facePoint L i s x))]
      refine lintegral_congr fun v => ?_
      have hiff : (x, v) ∈ faceSlab (μ := μ) L a b i s ↔ v ∈ {v : EuclideanSpace ℝ (Fin 3) |
          faceSign s * v i < 0 ∧
            Real.exp (2 * μ (facePoint L i s x)) * ‖v‖ ^ 2 ∈ Icc a b} := by
        simp only [faceSlab, conformalEnergy, mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨hx.1, h.1, h.2, hx.2⟩⟩
      have hWx : W (x, v) = ENNReal.ofReal (Real.exp (6 * μ (facePoint L i s x)) * |v i|) := by
        simp only [W, liouvilleWeight]; congr 3; push_cast; ring
      by_cases hv : (x, v) ∈ faceSlab (μ := μ) L a b i s
      · rw [indicator_of_mem hv, indicator_of_mem (hiff.1 hv), hWx]
      · rw [indicator_of_notMem hv, indicator_of_notMem (fun h => hv (hiff.2 h))]
    · rw [indicator_of_notMem hx]
      have : ∀ v, (x, v) ∉ faceSlab (μ := μ) L a b i s :=
        fun v hv => hx ⟨hv.1, hv.2.2.2⟩
      simp [indicator_of_notMem (this _)]
  simp_rw [inner]
  have hh : Measurable fun x : Ed 3 => ENNReal.ofReal (Real.exp (2 * μ (facePoint L i s x))) := by
    fun_prop
  rw [lintegral_indicator hX, lintegral_mul_const _ hh, mul_comm]
  congr 1
  -- the space integral over the unit slab is the face area
  rw [← lintegral_indicator hX, ← (measurePreserving_splitCoord i).symm.lintegral_comp_emb
    (splitCoord i).symm.measurableEmbedding]
  set T : Set ℝ := {t : ℝ | L / 2 - faceSign s * t ∈ Ioo 0 1}
  set B : Set (Fin 2 → ℝ) := Set.pi univ (fun _ => Ioo (-(L / 2)) (L / 2))
  set h' : (Fin 2 → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal
    (Real.exp (2 * μ (WithLp.toLp 2 (Fin.insertNth i (faceSign s * L / 2) z))))
  have hT : MeasurableSet T := measurableSet_Ioo.preimage (by fun_prop)
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hfun : (fun q => X.indicator
      (fun x => ENNReal.ofReal (Real.exp (2 * μ (facePoint L i s x)))) ((splitCoord i).symm q)) =
      fun q => T.indicator 1 q.1 * B.indicator h' q.2 := by
    funext q
    have hmem : (splitCoord i).symm q ∈ X ↔ q.1 ∈ T ∧ q.2 ∈ B := by
      simp only [X, mem_ofPred_eq, facePoint_mem_openFace_splitCoord_iff, faceTime,
        splitCoord_symm_apply_self, T, B]
      tauto
    by_cases hq : (splitCoord i).symm q ∈ X
    · rw [indicator_of_mem hq, indicator_of_mem (hmem.1 hq).1, indicator_of_mem (hmem.1 hq).2,
        facePoint_splitCoord_symm]
      simp [h']
    · rw [indicator_of_notMem hq]
      by_cases h1 : q.1 ∈ T
      · rw [indicator_of_notMem (fun h2 => hq (hmem.2 ⟨h1, h2⟩)), mul_zero]
      · rw [indicator_of_notMem h1, zero_mul]
  have hh' : Measurable h' := by simp only [h']; fun_prop
  have hTm : Measurable (T.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hT
  rw [hfun, Measure.volume_eq_prod, lintegral_prod_mul
    hTm.aemeasurable ((hh'.indicator hB).aemeasurable),
    lintegral_indicator_one hT, volume_faceTime_slab, one_mul, lintegral_indicator hB]
  rfl

end Face


section Area

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D

variable {μ : Ed 3 → ℝ}

/-- The `g`-area of `∂Q_L` for `g = e^{2μ} δ`: the sum of the six face areas (the edges have
area zero). -/
noncomputable def boundaryArea (μ : Ed 3 → ℝ) (L : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ s : Bool, (faceArea μ L i s).toReal

/-- **The Santaló boundary measure is `π (b² - a²)/4` times the boundary area.** -/
theorem santaloMeasure_univ_eq (hμ : Continuous μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (L : ℝ) :
    santaloMeasure μ L a b univ =
      ENNReal.ofReal (π * (b ^ 2 - a ^ 2) / 4) * ∑ i : Fin 3, ∑ s : Bool, faceArea μ L i s := by
  simp only [santaloMeasure, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  have hg : Measurable (fun p : Phase 3 => (facePoint L i s p.1, p.2)) := by
    unfold facePoint; fun_prop
  rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_faceSlab hμ ha hab L i s]

lemma faceArea_ne_top (hμ : Continuous μ) {L : ℝ} (hL : 0 < L) (i : Fin 3) (s : Bool) :
    faceArea μ L i s ≠ ⊤ := by
  have h := santaloMeasure_univ_ne_top hμ hL
  rw [santaloMeasure_univ_eq hμ (by norm_num) (by norm_num)] at h
  have hC : ENNReal.ofReal (π * ((5 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2) / 4) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; have := Real.pi_pos; nlinarith
  have hsum : ∑ i : Fin 3, ∑ s : Bool, faceArea μ L i s ≠ ⊤ := fun hs =>
    h (by rw [hs, ENNReal.mul_top hC])
  exact ENNReal.sum_ne_top.1 (ENNReal.sum_ne_top.1 hsum i (Finset.mem_univ _)) s
    (Finset.mem_univ _)

lemma boundaryArea_nonneg (μ : Ed 3 → ℝ) (L : ℝ) : 0 ≤ boundaryArea μ L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- The band constant `D = (5/4)^{3/2} - (3/4)^{3/2}` of the energy band `[3/4, 5/4]`. -/
noncomputable def bandGap : ℝ := Real.sqrt (5 / 4) ^ 3 - Real.sqrt (3 / 4) ^ 3

lemma bandGap_pos : 0 < bandGap := by
  unfold bandGap
  have : Real.sqrt (3 / 4) < Real.sqrt (5 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 := Real.sqrt_nonneg (3 / 4)
  nlinarith [pow_lt_pow_left₀ this h0 (by norm_num : (3 : ℕ) ≠ 0)]

/-- The area constant `κ = 3 / (16 D)`: `santaloMass = κ · area`. -/
noncomputable def areaConst : ℝ := 3 / (16 * bandGap)

lemma toReal_bandConst_three : (bandConst 3).toReal = bandGap * (π * 4 / 3) := by
  have hball := EuclideanSpace.volume_ball_fin_three (0 : EuclideanSpace ℝ (Fin 3)) 1
  simp only [bandConst, Ed] at *
  rw [hball, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ Real.sqrt (5 / 4) ^ 3 - Real.sqrt (3 / 4) ^ 3 from
      bandGap_pos.le), ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  · unfold bandGap; ring

/-- **The constant of the stability estimate is the boundary area:**
`santaloMass μ L = κ · Area_g(∂Q_L)` with `κ = 3 / (16 ((5/4)^{3/2} - (3/4)^{3/2}))`. -/
theorem santaloMass_eq_areaConst_mul (hμ : Continuous μ) {L : ℝ} (hL : 0 < L) :
    santaloMass μ L = areaConst * boundaryArea μ L := by
  unfold santaloMass
  rw [santaloMeasure_univ_eq hμ (by norm_num) (by norm_num), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_bandConst_three,
    ENNReal.toReal_ofReal (by have := Real.pi_pos; nlinarith), ENNReal.toReal_sum
      (fun i _ => ENNReal.sum_ne_top.2 fun s _ => faceArea_ne_top hμ hL i s)]
  simp_rw [ENNReal.toReal_sum (fun s _ => faceArea_ne_top hμ hL _ s)]
  unfold boundaryArea areaConst
  have := bandGap_pos
  have := Real.pi_pos
  field_simp
  ring

/-- `(2/√3) κ ≤ 3/10`. -/
lemma two_div_sqrt_three_mul_areaConst_le : 2 / Real.sqrt 3 * areaConst ≤ 3 / 10 := by
  have h5 : (1118 / 1000 : ℝ) ≤ Real.sqrt (5 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : Real.sqrt (3 / 4) ≤ 8661 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h30 := Real.sqrt_nonneg (3 / 4)
  have hD : (7477 / 10000 : ℝ) ≤ bandGap := by
    unfold bandGap
    have a1 : (1118 / 1000 : ℝ) ^ 3 ≤ Real.sqrt (5 / 4) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h5 3
    have a2 : Real.sqrt (3 / 4) ^ 3 ≤ (8661 / 10000) ^ 3 := pow_le_pow_left₀ h30 h3 3
    nlinarith
  have hsq : 0 < Real.sqrt 3 := by linarith
  unfold areaConst
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul hs hD (by norm_num) hsq.le]

/-- **Global stability of conformal boundary rigidity on the 3D cube, geometric form.** For two
simple conformal metrics `gⱼ = e^{2μⱼ} δ` on `Q_L` whose boundary distance functions differ by
at most `η`, with `a = e^{μ₁}`, `b = e^{μ₂}`:
`∫_{Q_L} (a + b)(a - b)² ≤ (2/√3) κ η (Area_{g₁}(∂Q_L) + Area_{g₂}(∂Q_L))`,
`κ = 3 / (16 ((5/4)^{3/2} - (3/4)^{3/2}))`. No closeness of the two metrics is assumed. -/
theorem mukhometov_conformal_stability_3D_area {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hLR : Real.sqrt 3 * (L / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L T₁) (hNT₂ : IsNonTrapping hμ₂ hR L T₂)
    (hcal₁ : ChordsCalibrated hμ₁ hR L) (hcal₂ : ChordsCalibrated hμ₂ hR L)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (μ₁ x) + Real.exp (μ₂ x)) *
        (Real.exp (μ₁ x) - Real.exp (μ₂ x)) ^ 2 ≤
      2 / Real.sqrt 3 * areaConst * η * (boundaryArea μ₁ L + boundaryArea μ₂ L) := by
  have h := mukhometov_conformal_stability_3D_simple hμ₁ hμ₂ hR hL hLR hNT₁ hNT₂ hcal₁ hcal₂
    hη hdist
  rw [santaloMass_eq_areaConst_mul hμ₁.continuous hL,
    santaloMass_eq_areaConst_mul hμ₂.continuous hL] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **Geometric form with a round constant:**
`∫_{Q_L} (a + b)(a - b)² ≤ (3/10) η (Area_{g₁}(∂Q_L) + Area_{g₂}(∂Q_L))`. -/
theorem mukhometov_conformal_stability_3D_area_le {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hLR : Real.sqrt 3 * (L / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L T₁) (hNT₂ : IsNonTrapping hμ₂ hR L T₂)
    (hcal₁ : ChordsCalibrated hμ₁ hR L) (hcal₂ : ChordsCalibrated hμ₂ hR L)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (μ₁ x) + Real.exp (μ₂ x)) *
        (Real.exp (μ₁ x) - Real.exp (μ₂ x)) ^ 2 ≤
      3 / 10 * η * (boundaryArea μ₁ L + boundaryArea μ₂ L) := by
  refine (mukhometov_conformal_stability_3D_area hμ₁ hμ₂ hR hL hLR hNT₁ hNT₂ hcal₁ hcal₂ hη
    hdist).trans ?_
  have hA := add_nonneg (boundaryArea_nonneg μ₁ L) (boundaryArea_nonneg μ₂ L)
  have := two_div_sqrt_three_mul_areaConst_le
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hη hA)
  calc _ = 2 / Real.sqrt 3 * areaConst * (η * (boundaryArea μ₁ L + boundaryArea μ₂ L)) := by
        ring
    _ ≤ 3 / 10 * (η * (boundaryArea μ₁ L + boundaryArea μ₂ L)) := this
    _ = _ := by ring

/-- **The geometric form is not vacuous:** the flat cube against the bowl
`μ = (1/200000) ‖x‖²` on the unit cube, every hypothesis discharged. -/
theorem mukhometov_conformal_stability_3D_area_flat_vs_bowl {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 1), ∀ p' ∈ frontier (openCube 3 1),
      |riemDist (closure (openCube 3 1)) (expConformalMetric (bowlFactor 0)) p p' -
        riemDist (closure (openCube 3 1)) (expConformalMetric (bowlFactor (1 / 200000))) p p'|
          ≤ η) :
    ∫ x in openCube 3 1, (Real.exp (bowlFactor 0 x) + Real.exp (bowlFactor (1 / 200000) x)) *
        (Real.exp (bowlFactor 0 x) - Real.exp (bowlFactor (1 / 200000) x)) ^ 2 ≤
      2 / Real.sqrt 3 * areaConst * η *
        (boundaryArea (bowlFactor 0) 1 + boundaryArea (bowlFactor (1 / 200000)) 1) := by
  have h := mukhometov_conformal_stability_3D_flat_vs_bowl hη hdist
  rw [santaloMass_eq_areaConst_mul (by unfold bowlFactor; fun_prop) one_pos,
    santaloMass_eq_areaConst_mul (by unfold bowlFactor; fun_prop) one_pos] at h
  calc _ ≤ _ := h
    _ = _ := by ring

end Area

end MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityArea3D
