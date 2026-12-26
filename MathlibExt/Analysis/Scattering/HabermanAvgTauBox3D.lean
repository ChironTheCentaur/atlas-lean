/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgQavgRot3D

/-!
# MS4 Q3b: (qavg) at `p = 2` averaged over `τ` and rotations, for `λ ≍ τ`

Haberman, arXiv 1512.01580, (qavg) at `p = 2` (H:l.470-490): for `τ ∈ [T, 2T]` and `U` Haar,
the low-modulation set `habMod τ (F.map U) k ≤ ν` has `(τ, U)`-measure `≲ T (ν/|k|)²` once
`T ≲ |k|`, with no tangency loss at `|k| ≈ 2τ`.

Route (elementary, no polar coordinates): `habMod ≤ ν` gives `|⟨e₁, k⟩| ≤ ν` (a band of
directions, `sph_band_le`) and `|q − 2τ⟨e₂, k⟩| ≤ ν(2τ + ν)` with `q = |k|² − ⟨e₁, k⟩²`, which is
**linear in `τ`**: for fixed `U` the `τ`-set has diameter `≤ ν(4T+ν)/|⟨e₂,k⟩|`, and
`|⟨e₂,k⟩| ≳ |k|²/T` whenever that set is non-empty.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `habMod ≤ ν` as a band in `⟨e₁, k⟩` and a condition linear in `τ`. -/
theorem habMod_le_lin (F : HabFrame) {τ ν : ℝ} (hτ : 0 ≤ τ) (hν : 0 ≤ ν) {k : R3}
    (h : habMod τ F k ≤ ν) :
    |inner ℝ F.e1 k| ≤ ν ∧
      |(‖k‖ ^ 2 - inner ℝ F.e1 k ^ 2) - 2 * τ * inner ℝ F.e2 k| ≤ ν * (2 * τ + ν) := by
  unfold habMod at h
  obtain ⟨h1, h2⟩ := max_le_iff.1 h
  refine ⟨h1, ?_⟩
  set P := perpSq F.e1 (k - τ • F.e2)
  have hP : 0 ≤ P := perpSq_nonneg F.norm_e1 _
  have hPe : P - τ ^ 2 = (‖k‖ ^ 2 - inner ℝ F.e1 k ^ 2) - 2 * τ * inner ℝ F.e2 k := by
    have hi : inner ℝ F.e1 (k - τ • F.e2) = inner ℝ F.e1 k := by
      rw [inner_sub_right, inner_smul_right, F.inner_e1_e2]; ring
    have hn : ‖k - τ • F.e2‖ ^ 2 = ‖k‖ ^ 2 - 2 * τ * inner ℝ F.e2 k + τ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, F.norm_e2, real_inner_comm,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    simp only [P, perpSq, hi, hn]; ring
  rw [← hPe]
  have hs : √P ^ 2 = P := Real.sq_sqrt hP
  rw [abs_le] at h2
  have hsq0 : 0 ≤ √P := Real.sqrt_nonneg P
  rw [abs_le]
  constructor <;> nlinarith [h2.1, h2.2]

/-- A set of `τ` on which `|q − 2τp| ≤ c` has diameter `≤ c/|p|`, hence measure `≤ c/|p|`. -/
theorem volume_lin_le {q p c : ℝ} (hp : p ≠ 0) (S : Set ℝ) (hS : ∀ τ ∈ S, |q - 2 * τ * p| ≤ c) :
    volume S ≤ ENNReal.ofReal (c / |p|) := by
  refine (Real.volume_le_diam S).trans (Metric.ediam_le fun x hx y hy => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx' := hS x hx
  have hy' := hS y hy
  have hp' : 0 < |p| := abs_pos.2 hp
  rw [le_div_iff₀ hp', ← abs_mul]
  have : |(x - y) * p| = |(q - 2 * y * p) - (q - 2 * x * p)| / 2 := by
    rw [show (q - 2 * y * p) - (q - 2 * x * p) = 2 * ((x - y) * p) by ring, abs_mul]
    norm_num
  rw [this]
  have := abs_sub (q - 2 * y * p) (q - 2 * x * p)
  linarith

theorem continuous_habMod_tau (F : HabFrame) : Continuous fun p : ℝ × R3 => habMod p.1 F p.2 := by
  have hi : Continuous fun p : ℝ × R3 => inner ℝ F.e1 p.2 :=
    continuous_const.inner continuous_snd
  have hs : Continuous fun p : ℝ × R3 => p.2 - p.1 • F.e2 :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  have hp : Continuous fun p : ℝ × R3 => perpSq F.e1 (p.2 - p.1 • F.e2) :=
    ((continuous_norm.comp hs).pow 2).sub (((continuous_const.inner continuous_id).comp hs).pow 2)
  exact hi.abs.max ((hp.sqrt.sub continuous_fst).abs)

/-- **The `τ`-slice**: for `T ≤ a|k|` and `ν ≤ |k|/(20a)`, the `τ ∈ [T, 2T]` with
`habMod τ F k ≤ ν` have measure `≤ 8Tν(4T+ν)/|k|²`. -/
theorem volume_tau_habMod_le (F : HabFrame) {T ν a : ℝ} (hT : 0 < T) (ha : 1 ≤ a) (hν0 : 0 ≤ ν)
    {k : R3} (hkT : T ≤ a * ‖k‖) (hνk : ν ≤ ‖k‖ / (20 * a)) :
    volume (Icc T (2 * T) ∩ {τ | habMod τ F k ≤ ν}) ≤
      ENNReal.ofReal (8 * T * (ν * (4 * T + ν)) / ‖k‖ ^ 2) := by
  set S := Icc T (2 * T) ∩ {τ | habMod τ F k ≤ ν}
  rcases S.eq_empty_or_nonempty with hS | ⟨τ0, hτ0⟩
  · rw [hS, measure_empty]; exact zero_le
  have hr : 0 < ‖k‖ := by
    by_contra h; replace h := not_lt.mp h; nlinarith [norm_nonneg k]
  set r := ‖k‖
  set p := inner ℝ F.e2 k
  set q := r ^ 2 - inner ℝ F.e1 k ^ 2
  have hlin : ∀ τ ∈ S, |q - 2 * τ * p| ≤ ν * (4 * T + ν) := by
    intro τ hτ
    have hτ1 := hτ.1
    obtain ⟨_, h2⟩ := habMod_le_lin F (by linarith [hτ1.1]) hν0 hτ.2
    refine h2.trans ?_
    have : 2 * τ ≤ 4 * T := by linarith [hτ1.2]
    nlinarith
  have hb0 : |inner ℝ F.e1 k| ≤ ν :=
    (habMod_le_lin F (by linarith [hτ0.1.1]) hν0 hτ0.2).1
  have ha0 : 0 < a := by linarith
  have hν20 : ν ≤ r / 20 := hνk.trans (div_le_div_of_nonneg_left hr.le (by norm_num)
    (by linarith))
  have hTν : T * ν ≤ r ^ 2 / 20 := by
    have h1 : ν * (20 * a) ≤ r := by rwa [le_div_iff₀ (by positivity)] at hνk
    nlinarith
  have hq : r ^ 2 - ν ^ 2 ≤ q := by
    have : inner ℝ F.e1 k ^ 2 ≤ ν ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb0 2
    linarith
  have hp : r ^ 2 / (8 * T) ≤ |p| := by
    have h0 := hlin τ0 hτ0
    have h1 := abs_sub_abs_le_abs_sub q (2 * τ0 * p)
    have hτ0' := hτ0.1
    have h2 : |2 * τ0 * p| ≤ 4 * T * |p| := by
      rw [abs_mul, abs_of_pos (by linarith [hτ0'.1] : (0 : ℝ) < 2 * τ0)]
      exact mul_le_mul_of_nonneg_right (by linarith [hτ0'.2]) (abs_nonneg _)
    have hq0 : 0 ≤ q := by nlinarith
    rw [abs_of_nonneg hq0] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hp0 : 0 < |p| := lt_of_lt_of_le (by positivity) hp
  refine (volume_lin_le (abs_pos.1 hp0) S hlin).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ hp0 (by positivity)]
  have hc : 0 ≤ ν * (4 * T + ν) := by positivity
  rw [div_le_iff₀ (by positivity)] at hp
  nlinarith

/-- The band of directions `|⟨e, ω⟩| ≤ ν/r`, rotation-averaged at radius `r`. -/
theorem lintegral_rot_band_le {e : R3} (he : ‖e‖ = 1) {ν : ℝ} (hν : 0 ≤ ν) {k : R3}
    (hk : 0 < ‖k‖) (c : ℝ≥0∞) :
    ∫⁻ U, {x : R3 | |inner ℝ e x| ≤ ν}.indicator (fun _ => c) ((rotU U).symm k) ∂rotRho ≤
      c * ENNReal.ofReal (2 * (ν / ‖k‖)) := by
  have hS : MeasurableSet {x : R3 | |inner ℝ e x| ≤ ν} :=
    measurableSet_le ((continuous_const.inner continuous_id).abs).measurable measurable_const
  rw [lintegral_rot_apply _ (measurable_const.indicator hS) k, sphAvg, sph_univ]
  have hc : Measurable fun ω : Metric.sphere (0 : R3) 1 => ‖k‖ • (ω : R3) :=
    (continuous_subtype_val.const_smul ‖k‖).measurable
  have hpre : ∫⁻ ω, {x : R3 | |inner ℝ e x| ≤ ν}.indicator (fun _ => c) (‖k‖ • (ω : R3)) ∂sph =
      c * sph {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) e| ≤ ν / ‖k‖} := by
    have hset : ((fun ω : Metric.sphere (0 : R3) 1 => ‖k‖ • (ω : R3)) ⁻¹'
        {x : R3 | |inner ℝ e x| ≤ ν}) =
          {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) e| ≤ ν / ‖k‖} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, inner_smul_right, abs_mul,
        abs_of_pos hk, real_inner_comm e]
      rw [le_div_iff₀ hk, mul_comm]
    have e1 : (fun ω : Metric.sphere (0 : R3) 1 => {x : R3 | |inner ℝ e x| ≤ ν}.indicator
        (fun _ => c) (‖k‖ • (ω : R3))) =
          ((fun ω : Metric.sphere (0 : R3) 1 => ‖k‖ • (ω : R3)) ⁻¹'
            {x : R3 | |inner ℝ e x| ≤ ν}).indicator (fun _ => c) := by
      funext ω
      exact (Set.indicator_comp_right (fun ω : Metric.sphere (0 : R3) 1 => ‖k‖ • (ω : R3))
        (g := fun _ => c)).symm
    rw [e1, lintegral_indicator_const (hc hS), hset]
  rw [hpre]
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc (ENNReal.ofReal (4 * Real.pi))⁻¹ *
        (c * sph {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) e| ≤ ν / ‖k‖})
      ≤ (ENNReal.ofReal 12)⁻¹ * (c * ENNReal.ofReal (24 * (ν / ‖k‖))) := by
        gcongr
        · linarith
        · exact sph_band_le he (by positivity)
    _ = c * ENNReal.ofReal (2 * (ν / ‖k‖)) := by
        rw [← ENNReal.ofReal_inv_of_pos (by norm_num), mul_left_comm,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring

/-- The constant of the `(τ, U)` box. -/
def boxC (a : ℝ) : ℝ := 400 * a ^ 2 + 64 * a + 1

/-- **(qavg) at `p = 2`, averaged over `τ ∈ [T, 2T]` and rotations** (H:l.470-490): for
`T ≤ a|k|`, the `(τ, U)`-measure of `habMod τ (F.map U) k ≤ ν` is `≤ T · boxC a · (ν/|k|)²`. -/
theorem lintegral_tau_rot_habMod_le (F : HabFrame) {T ν a : ℝ} (hT : 0 < T) (ha : 1 ≤ a)
    (hν0 : 0 ≤ ν) {k : R3} (hkT : T ≤ a * ‖k‖) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, {x : R3 | habMod τ F x ≤ ν}.indicator 1 ((rotU U).symm k)
        ∂rotRho ≤ ENNReal.ofReal (T * (boxC a * (ν / ‖k‖) ^ 2)) := by
  have ha0 : 0 < a := by linarith
  have hr : 0 < ‖k‖ := by
    by_contra h; replace h := not_lt.mp h; nlinarith [norm_nonneg k]
  set r := ‖k‖ with hr_def
  have hbox0 : 0 ≤ boxC a := by unfold boxC; positivity
  by_cases hν : ν ≤ r / (20 * a)
  · -- the main case: swap, slice in `τ`, then the band in `U`
    have hmeas : Measurable (Function.uncurry fun (τ : ℝ) (U : Rot) =>
        {x : R3 | habMod τ F x ≤ ν}.indicator (1 : R3 → ℝ≥0∞) ((rotU U).symm k)) := by
      have hc : Continuous fun p : ℝ × Rot => habMod p.1 F (rotU p.2⁻¹ k) :=
        (continuous_habMod_tau F).comp (continuous_fst.prodMk
          (continuous_rotU_inv_apply.comp (continuous_snd.prodMk continuous_const)))
      have hS : MeasurableSet {p : ℝ × Rot | habMod p.1 F (rotU p.2⁻¹ k) ≤ ν} :=
        measurableSet_le hc.measurable measurable_const
      have e : (Function.uncurry fun (τ : ℝ) (U : Rot) =>
          {x : R3 | habMod τ F x ≤ ν}.indicator (1 : R3 → ℝ≥0∞) ((rotU U).symm k)) =
            {p : ℝ × Rot | habMod p.1 F (rotU p.2⁻¹ k) ≤ ν}.indicator 1 := by
        funext p
        by_cases h : habMod p.1 F (rotU p.2⁻¹ k) ≤ ν
        · rw [indicator_of_mem (by exact h)]
          simp only [Function.uncurry]
          rw [indicator_of_mem (by exact h)]
          rfl
        · rw [indicator_of_notMem (by exact h)]
          simp only [Function.uncurry]
          rw [indicator_of_notMem (by exact h)]
      rw [e]; exact measurable_one.indicator hS
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    set c : ℝ≥0∞ := ENNReal.ofReal (8 * T * (ν * (4 * T + ν)) / r ^ 2)
    have hslice : ∀ U : Rot, ∫⁻ τ in Icc T (2 * T),
        {x : R3 | habMod τ F x ≤ ν}.indicator 1 ((rotU U).symm k) ≤
          {x : R3 | |inner ℝ F.e1 x| ≤ ν}.indicator (fun _ => c) ((rotU U).symm k) := by
      intro U
      set k' := (rotU U).symm k
      have hk' : ‖k'‖ = r := (rotU U).symm.norm_map k
      have hA : MeasurableSet {τ : ℝ | habMod τ F k' ≤ ν} :=
        measurableSet_le ((continuous_habMod_tau F).comp
          (continuous_id.prodMk continuous_const)).measurable measurable_const
      have e : (fun τ : ℝ => {x : R3 | habMod τ F x ≤ ν}.indicator (1 : R3 → ℝ≥0∞) k') =
          {τ : ℝ | habMod τ F k' ≤ ν}.indicator 1 := by
        funext τ
        by_cases h : habMod τ F k' ≤ ν
        · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h)]; rfl
        · rw [indicator_of_notMem (by exact h), indicator_of_notMem (by exact h)]
      rw [e, lintegral_indicator_one hA, Measure.restrict_apply hA, inter_comm]
      by_cases hb : |inner ℝ F.e1 k'| ≤ ν
      · rw [indicator_of_mem (by exact hb)]
        exact volume_tau_habMod_le F hT ha hν0 (by rw [hk']; exact hkT) (by rw [hk']; exact hν)
          |>.trans_eq (by rw [hk'])
      · rw [indicator_of_notMem (by exact hb)]
        have : Icc T (2 * T) ∩ {τ | habMod τ F k' ≤ ν} = ∅ := by
          ext τ
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _ h
          exact hb ((le_max_left _ _).trans h)
        rw [this, measure_empty]
    calc _ ≤ ∫⁻ U, {x : R3 | |inner ℝ F.e1 x| ≤ ν}.indicator (fun _ => c) ((rotU U).symm k)
          ∂rotRho := lintegral_mono hslice
      _ ≤ c * ENNReal.ofReal (2 * (ν / r)) := lintegral_rot_band_le F.norm_e1 hν0 hr c
      _ ≤ ENNReal.ofReal (T * (boxC a * (ν / r) ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hν20 : ν ≤ r / 20 := hν.trans (div_le_div_of_nonneg_left hr.le (by norm_num)
            (by linarith))
          have hTr : T / r ≤ a := by rw [div_le_iff₀ hr]; exact hkT
          have e : 8 * T * (ν * (4 * T + ν)) / r ^ 2 * (2 * (ν / r)) =
              T * (ν / r) ^ 2 * (64 * (T / r) + 16 * (ν / r)) := by
            field_simp; ring
          rw [e]
          have hνr : ν / r ≤ 1 / 20 := by rw [div_le_iff₀ hr]; linarith
          have h1 : 64 * (T / r) + 16 * (ν / r) ≤ boxC a := by
            unfold boxC; nlinarith
          have : 0 ≤ T * (ν / r) ^ 2 := by positivity
          nlinarith
  · -- large `ν`: the trivial bound `T`
    have hν' : r / (20 * a) < ν := not_le.mp hν
    calc ∫⁻ τ in Icc T (2 * T), ∫⁻ U, {x : R3 | habMod τ F x ≤ ν}.indicator 1 ((rotU U).symm k)
          ∂rotRho
        ≤ ∫⁻ τ in Icc T (2 * T), 1 := by
          refine lintegral_mono fun τ => ?_
          calc ∫⁻ U, {x : R3 | habMod τ F x ≤ ν}.indicator 1 ((rotU U).symm k) ∂rotRho
              ≤ ∫⁻ _U, 1 ∂rotRho :=
                lintegral_mono fun U => indicator_le (fun _ _ => le_rfl) _
            _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
      _ = ENNReal.ofReal T := by
          rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 / (20 * a) < ν / r := by
            rw [lt_div_iff₀ hr, div_mul_eq_mul_div, one_mul]; exact hν'
          have h2 : 1 ≤ 400 * a ^ 2 * (ν / r) ^ 2 := by
            have h0 : 0 < 1 / (20 * a) := by positivity
            have h3 : (1 / (20 * a)) ^ 2 ≤ (ν / r) ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
            have h4 : 400 * a ^ 2 * (1 / (20 * a)) ^ 2 = 1 := by field_simp; ring
            nlinarith
          have h5 : 400 * a ^ 2 * (ν / r) ^ 2 ≤ boxC a * (ν / r) ^ 2 := by
            unfold boxC
            have : 0 ≤ (ν / r) ^ 2 := by positivity
            nlinarith
          nlinarith

/-- The low-modulation indicator at `(τ, U, ξ)`, in the frame `F` pulled back by `U`. -/
def indTU (F : HabFrame) (ν τ : ℝ) (U : Rot) (ξ : R3) : ℝ≥0∞ :=
  {x : R3 | habMod τ F x ≤ ν}.indicator 1 (rotU U⁻¹ (freq ξ))

theorem measurable_indTU (F : HabFrame) (ν : ℝ) :
    Measurable fun p : (ℝ × R3) × Rot => indTU F ν p.1.1 p.2 p.1.2 := by
  have hc : Continuous fun p : (ℝ × R3) × Rot => habMod p.1.1 F (rotU p.2⁻¹ (freq p.1.2)) :=
    (continuous_habMod_tau F).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_rotU_inv_apply.comp (continuous_snd.prodMk
        ((continuous_snd.comp continuous_fst).const_smul (2 * Real.pi)))))
  have hS : MeasurableSet {p : (ℝ × R3) × Rot | habMod p.1.1 F (rotU p.2⁻¹ (freq p.1.2)) ≤ ν} :=
    measurableSet_le hc.measurable measurable_const
  have e : (fun p : (ℝ × R3) × Rot => indTU F ν p.1.1 p.2 p.1.2) =
      {p : (ℝ × R3) × Rot | habMod p.1.1 F (rotU p.2⁻¹ (freq p.1.2)) ≤ ν}.indicator 1 := by
    funext p
    by_cases hx : habMod p.1.1 F (rotU p.2⁻¹ (freq p.1.2)) ≤ ν
    · unfold indTU; rw [indicator_of_mem (by exact hx), indicator_of_mem (by exact hx)]; rfl
    · unfold indTU; rw [indicator_of_notMem (by exact hx), indicator_of_notMem (by exact hx)]
  rw [e]; exact measurable_one.indicator hS

theorem measurableSet_habMod_le (F : HabFrame) (ν τ : ℝ) :
    MeasurableSet {x : R3 | habMod τ F x ≤ ν} :=
  measurableSet_le (continuous_habMod τ F).measurable measurable_const

theorem measurable_indTU_U (F : HabFrame) (ν τ : ℝ) (ξ : R3) :
    Measurable fun U : Rot => indTU F ν τ U ξ := by
  unfold indTU
  exact (measurable_one.indicator (measurableSet_habMod_le F ν τ)).comp
    (continuous_rotU_inv_apply.comp (continuous_id.prodMk continuous_const)).measurable

theorem measurable_indTU_UX (F : HabFrame) (ν τ : ℝ) :
    Measurable fun q : Rot × R3 => indTU F ν τ q.1 q.2 := by
  unfold indTU
  exact (measurable_one.indicator (measurableSet_habMod_le F ν τ)).comp
    (continuous_rotU_inv_apply.comp (continuous_fst.prodMk
      (continuous_snd.const_smul (2 * Real.pi)))).measurable

theorem measurable_indTU_TU (F : HabFrame) (ν : ℝ) (ξ : R3) :
    Measurable fun q : ℝ × Rot => indTU F ν q.1 q.2 ξ := by
  have hc : Continuous fun q : ℝ × Rot => habMod q.1 F (rotU q.2⁻¹ (freq ξ)) :=
    (continuous_habMod_tau F).comp (continuous_fst.prodMk
      (continuous_rotU_inv_apply.comp (continuous_snd.prodMk continuous_const)))
  have hS : MeasurableSet {q : ℝ × Rot | habMod q.1 F (rotU q.2⁻¹ (freq ξ)) ≤ ν} :=
    measurableSet_le hc.measurable measurable_const
  have e : (fun q : ℝ × Rot => indTU F ν q.1 q.2 ξ) =
      {q : ℝ × Rot | habMod q.1 F (rotU q.2⁻¹ (freq ξ)) ≤ ν}.indicator 1 := by
    funext q
    by_cases hx : habMod q.1 F (rotU q.2⁻¹ (freq ξ)) ≤ ν
    · unfold indTU; rw [indicator_of_mem (by exact hx), indicator_of_mem (by exact hx)]; rfl
    · unfold indTU; rw [indicator_of_notMem (by exact hx), indicator_of_notMem (by exact hx)]
  rw [e]; exact measurable_one.indicator hS

theorem measurable_lintegral_indTU (F : HabFrame) (ν : ℝ) :
    Measurable fun q : ℝ × R3 => ∫⁻ U, indTU F ν q.1 U q.2 ∂rotRho :=
  (measurable_indTU F ν).lintegral_prod_right'

theorem measurable_lintegral_indTU_tau (F : HabFrame) (ν : ℝ) (ξ : R3) :
    Measurable fun τ : ℝ => ∫⁻ U, indTU F ν τ U ξ ∂rotRho :=
  (measurable_indTU_TU F ν ξ).lintegral_prod_right'

/-- **(qavg) at `p = 2`, `(τ, U)`-averaged, integrated against `|g|²`** (`λ ≍ τ`): if `g` lives
on `λ/2 ≤ |2πξ|` with `T ≤ a |2πξ|`, the low-modulation part has `(τ, U)` mean square
`≤ T · boxC a · (2ν/λ)² ∫ |g|²`. -/
theorem lintegral_tau_rot_lowMod_le (F : HabFrame) {T ν a lam : ℝ} (hT : 0 < T) (ha : 1 ≤ a)
    (hν0 : 0 ≤ ν) (hlam : 0 < lam) {g : R3 → ℂ} (hg : Measurable g)
    (hsupp : ∀ ξ, g ξ ≠ 0 → lam / 2 ≤ ‖freq ξ‖ ∧ T ≤ a * ‖freq ξ‖) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, ∫⁻ ξ, {ξ | habMod τ (F.map (rotU U)) (freq ξ) ≤ ν}.indicator
        (fun ξ => ‖g ξ‖ₑ ^ 2) ξ ∂volume ∂rotRho ≤
      ENNReal.ofReal (T * (boxC a * (2 * ν / lam) ^ 2)) * ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 := by
  have hh : Measurable fun ξ => ‖g ξ‖ₑ ^ 2 := hg.eNorm.pow_const 2
  have hpt : ∀ τ (U : Rot) ξ, {ξ | habMod τ (F.map (rotU U)) (freq ξ) ≤ ν}.indicator
      (fun ξ => ‖g ξ‖ₑ ^ 2) ξ = indTU F ν τ U ξ * ‖g ξ‖ₑ ^ 2 := by
    intro τ U ξ
    by_cases hx : habMod τ F ((rotU U).symm (freq ξ)) ≤ ν
    · rw [indicator_of_mem (by simpa [habMod_map] using hx)]
      unfold indTU
      rw [indicator_of_mem (by exact hx), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (by simpa [habMod_map] using hx)]
      unfold indTU
      rw [indicator_of_notMem (by exact hx), zero_mul]
  simp_rw [hpt]
  have hstep : ∀ τ, ∫⁻ U, ∫⁻ ξ, indTU F ν τ U ξ * ‖g ξ‖ₑ ^ 2 ∂volume ∂rotRho =
      ∫⁻ ξ, (∫⁻ U, indTU F ν τ U ξ ∂rotRho) * ‖g ξ‖ₑ ^ 2 := by
    intro τ
    have hm : Measurable (Function.uncurry fun (U : Rot) (ξ : R3) =>
        indTU F ν τ U ξ * ‖g ξ‖ₑ ^ 2) :=
      (measurable_indTU_UX F ν τ).mul (hh.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    exact lintegral_congr fun ξ => lintegral_mul_const _ (measurable_indTU_U F ν τ ξ)
  simp_rw [hstep]
  have hJ := measurable_lintegral_indTU F ν
  have hm2 : Measurable (Function.uncurry fun (τ : ℝ) (ξ : R3) =>
      (∫⁻ U, indTU F ν τ U ξ ∂rotRho) * ‖g ξ‖ₑ ^ 2) := hJ.mul (hh.comp measurable_snd)
  rw [lintegral_lintegral_swap hm2.aemeasurable, ← lintegral_const_mul _ hh]
  refine lintegral_mono fun ξ => ?_
  rw [lintegral_mul_const _ (measurable_lintegral_indTU_tau F ν ξ)]
  by_cases hg0 : g ξ = 0
  · simp [hg0]
  obtain ⟨hl, hu⟩ := hsupp ξ hg0
  have hk : 0 < ‖freq ξ‖ := by linarith
  have hbox := lintegral_tau_rot_habMod_le F hT ha hν0 hu
  refine mul_le_mul' (le_trans (le_of_eq ?_) (hbox.trans (ENNReal.ofReal_le_ofReal ?_))) le_rfl
  · rfl
  have h1 : ν / ‖freq ξ‖ ≤ 2 * ν / lam := by
    rw [div_le_div_iff₀ hk hlam]; nlinarith
  have h0 : 0 ≤ ν / ‖freq ξ‖ := by positivity
  have hb : 0 ≤ boxC a := by unfold boxC; nlinarith
  have := pow_le_pow_left₀ h0 h1 2
  have : 0 ≤ T * boxC a := by positivity
  nlinarith

theorem measurable_indTU_TUX (F : HabFrame) (ν : ℝ) :
    Measurable fun p : (ℝ × Rot) × R3 => indTU F ν p.1.1 p.1.2 p.2 := by
  have hc : Continuous fun p : (ℝ × Rot) × R3 => habMod p.1.1 F (rotU p.1.2⁻¹ (freq p.2)) :=
    (continuous_habMod_tau F).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_rotU_inv_apply.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.const_smul (2 * Real.pi)))))
  have hS : MeasurableSet {p : (ℝ × Rot) × R3 | habMod p.1.1 F (rotU p.1.2⁻¹ (freq p.2)) ≤ ν} :=
    measurableSet_le hc.measurable measurable_const
  have e : (fun p : (ℝ × Rot) × R3 => indTU F ν p.1.1 p.1.2 p.2) =
      {p : (ℝ × Rot) × R3 | habMod p.1.1 F (rotU p.1.2⁻¹ (freq p.2)) ≤ ν}.indicator 1 := by
    funext p
    by_cases hx : habMod p.1.1 F (rotU p.1.2⁻¹ (freq p.2)) ≤ ν
    · unfold indTU; rw [indicator_of_mem (by exact hx), indicator_of_mem (by exact hx)]; rfl
    · unfold indTU; rw [indicator_of_notMem (by exact hx), indicator_of_notMem (by exact hx)]
  rw [e]; exact measurable_one.indicator hS

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
