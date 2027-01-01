/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
public import MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D

/-!
# Controls for the layer data `ChordNull` (RULING_EXIT_FRAME addendum 3, coordinator 00:12Z)

`ChordNull` quantifies over launch families of bounded density. These controls show that the chord
clause is not vacuous: the straight-line family of the flat metric is such a family
(`flatFamily`: launch points with Lebesgue measure and directions in a unit box; at each time the
lines push it to Lebesgue measure, by translation invariance, `map_flat`), and a
non-zero bump `g = 1_M · id` on `M = closedBall 0 (1/2)` satisfies the regularity and support
clauses but NOT the chord clause (`not_chordNull_bump`). So `ChordNull` is not everything. That it
is not empty beyond `g = 0` (a non-zero potential) follows from `chordNull_of_nullG` once `NullG` of
a flat potential is proved (the flat-metric control of REVIEW_1725_METRIC_RECHECK_SECOND N2).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 symPair toSym6)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

namespace MathlibExt.Analysis.Scattering.ChordNullControls3D

/-- The launch velocity `(λ, cos θ, sin θ)`. -/
def lv (p : ℝ × ℝ) : E3 := WithLp.toLp 2 ![p.1, Real.cos p.2, Real.sin p.2]

theorem continuous_lv : Continuous lv := by
  unfold lv
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp <;> fun_prop

theorem norm_lv_sq (p : ℝ × ℝ) : ‖lv p‖ ^ 2 = p.1 ^ 2 + 1 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [lv, Fin.sum_univ_succ, Real.cos_sq_add_sin_sq]

theorem one_le_norm_lv (p : ℝ × ℝ) : 1 ≤ ‖lv p‖ := by
  have h := norm_lv_sq p
  nlinarith [norm_nonneg (lv p), sq_nonneg p.1]

/-- The shear flow of straight lines on launches. -/
def flatΦ (t : ℝ) (m : E3 × ℝ × ℝ) : E3 × ℝ × ℝ := (m.1 + t • lv m.2, m.2)

theorem continuous_flatΦ : Continuous fun p : ℝ × (E3 × ℝ × ℝ) => flatΦ p.1 p.2 := by
  unfold flatΦ
  have := continuous_lv
  fun_prop

/-- The shear flow preserves Lebesgue measure on launches. -/
theorem measurePreserving_flatΦ (t : ℝ) :
    MeasurePreserving (flatΦ t) (volume : Measure (E3 × ℝ × ℝ)) volume := by
  have hg : Measurable (Function.uncurry fun (w : ℝ × ℝ) (z : E3) => z + t • lv w) := by
    have := continuous_lv
    exact (by fun_prop : Continuous fun p : (ℝ × ℝ) × E3 => p.2 + t • lv p.1).measurable
  have hsk : MeasurePreserving (fun p : (ℝ × ℝ) × E3 => (p.1, p.2 + t • lv p.1))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure E3))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure E3)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) hg
      (Eventually.of_forall fun w => map_add_right_eq_self volume (t • lv w))
  have h := (Measure.measurePreserving_swap.comp hsk).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure E3))
      (ν := (volume : Measure (ℝ × ℝ))))
  rw [Measure.volume_eq_prod]
  convert h using 1
  funext m; rfl

/-- The launch directions of the flat family: Lebesgue measure on the unit box of `(λ, θ)`. -/
def μbox : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict (Icc 0 1 ×ˢ Icc 0 1)

instance : IsFiniteMeasure μbox := by
  unfold μbox
  refine isFiniteMeasure_restrict.2 ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

theorem μbox_univ : μbox univ = 1 := by
  rw [μbox, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

/-- At every time the straight-line family pushes the launch measure to Lebesgue measure. -/
theorem map_flat (t : ℝ) :
    ((volume : Measure E3).prod μbox).map (fun m : E3 × ℝ × ℝ => m.1 + t • lv m.2) = volume := by
  have hf : Measurable fun m : E3 × ℝ × ℝ => m.1 + t • lv m.2 := by
    have := continuous_lv
    exact (by fun_prop : Continuous fun m : E3 × ℝ × ℝ => m.1 + t • lv m.2).measurable
  ext A hA
  rw [Measure.map_apply hf hA, Measure.prod_apply_symm (hf hA)]
  have : ∀ p : ℝ × ℝ, (volume : Measure E3) ((fun z => (z, p)) ⁻¹'
      ((fun m : E3 × ℝ × ℝ => m.1 + t • lv m.2) ⁻¹' A)) = volume A := fun p =>
    measure_preimage_add_right volume (t • lv p) A
  simp only [this, lintegral_const, μbox_univ, mul_one]

/-- **The straight-line launch family of the flat metric**, of density `1`: launch points with
Lebesgue measure, directions `(λ, θ)` in the unit box. -/
def flatFamily : GeoLaunchFamily (E3 × ℝ × ℝ) where
  ν := (volume : Measure E3).prod μbox
  sFinite := inferInstance
  γ m t := m.1 + t • lv m.2
  vel m _ := lv m.2
  measurable_γ := by
    have := continuous_lv
    exact (by fun_prop : Continuous fun p : (E3 × ℝ × ℝ) × ℝ =>
      p.1.1 + p.2 • lv p.1.2).measurable
  measurable_vel := by
    have := continuous_lv
    exact (by fun_prop : Continuous fun p : (E3 × ℝ × ℝ) × ℝ => lv p.1.2).measurable
  density _ := ⟨1, ENNReal.one_ne_top, fun t _ => by rw [map_flat, one_smul]⟩

/-- Straight lines are geodesics of the flat metric. -/
theorem isGGeodesicOn_line (z v : E3) (a b : ℝ) :
    ShellGlobalChart3D.IsGGeodesicOn euclid3D (fun t => z + t • v) (fun _ => v) a b := by
  intro t _
  refine ⟨?_, ?_⟩
  · simpa using ((hasDerivAt_id t).smul_const v).const_add z |>.hasDerivWithinAt
  · have h0 : (WithLp.toLp 2 fun k => -∑ i, ∑ j,
        PolarCapScatChart3D.chr euclid3D (z + t • v) k i j * v i * v j : E3) = 0 := by
      ext k
      simp [ShellConvexExtensionBuild3D.chr_euclid3D]
    rw [h0]
    exact hasDerivWithinAt_const _ _ _

/-- The identity tensor. -/
def idT : Sym6 := toSym6 fun i j => if i = j then 1 else 0

theorem inner_symPair_idT (v : E3) : ⟪symPair v, idT⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [symPair, ScatTensorDefs3D.inner_toSym6 _ (fun i j => by rw [mul_comm]), idT]
  simp only [ScatTensorDefs3D.unsym_toSym6 (T := fun i j : Fin 3 => if i = j then (1 : ℂ) else 0)
    (fun i j => by by_cases h : i = j <;> simp [h, eq_comm])]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_succ, Complex.conj_ofReal, sq]

/-- The bump `1_M · id` on `M = closedBall 0 (1/2)`. -/
def bump : E3 → Sym6 := (Metric.closedBall (0 : E3) (1 / 2)).indicator fun _ => idT

/-- The chord of a launch from the ball `‖z‖ < 1/4` on `[-3, 3]`, and its non-zero bump data. -/
theorem chord_bump {m : E3 × ℝ × ℝ} (hm : ‖m.1‖ < 1 / 4) :
    ShellGlobalChart3D.IsChord 1 euclid3D (flatFamily.γ m) (flatFamily.vel m) (-3) 3 ∧
      ShellGlobalChart3D.IgRay 1 bump (flatFamily.γ m) (flatFamily.vel m) (-3) 3 ≠ 0 := by
  obtain ⟨z, p⟩ := m
  simp only at hm
  set v := lv p
  have hv : 1 ≤ ‖v‖ := one_le_norm_lv p
  have hγ : ∀ t, flatFamily.γ (z, p) t = z + t • v := fun _ => rfl
  have hvel : ∀ t, flatFamily.vel (z, p) t = v := fun _ => rfl
  have hend : ∀ s : ℝ, |s| = 3 → 1 < ‖z + s • v‖ := by
    intro s hs
    have h1 : ‖s • v‖ ≤ ‖z + s • v‖ + ‖z‖ := by
      calc ‖s • v‖ = ‖(z + s • v) - z‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖z + s • v‖ + ‖z‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, hs] at h1
    linarith
  refine ⟨⟨by norm_num, ?_, ?_, ?_⟩, ?_⟩
  · rw [show flatFamily.γ (z, p) = fun t => z + t • v from rfl,
      show flatFamily.vel (z, p) = fun _ => v from rfl]
    exact isGGeodesicOn_line z v _ _
  · rw [hγ]; exact hend _ (by norm_num)
  · rw [hγ]; exact hend _ (by norm_num)
  -- the integrand is `‖v‖² 1_S(t)`, `S` the times in `M`
  set S : Set ℝ := (fun t : ℝ => z + t • v) ⁻¹' Metric.closedBall (0 : E3) (1 / 2)
  have hSm : MeasurableSet S :=
    (Metric.isClosed_closedBall.preimage (by fun_prop)).measurableSet
  have hpt : ∀ t, (Metric.ball (0 : E3) 1).indicator (fun _ => (1 : ℂ)) (flatFamily.γ (z, p) t) *
      ⟪symPair (flatFamily.vel (z, p) t), bump (flatFamily.γ (z, p) t)⟫_ℂ =
      ((S.indicator (fun _ => ‖v‖ ^ 2) t : ℝ) : ℂ) := by
    intro t
    rw [hγ, hvel]
    by_cases ht : t ∈ S
    · have ht' : z + t • v ∈ Metric.closedBall (0 : E3) (1 / 2) := ht
      have hb : z + t • v ∈ Metric.ball (0 : E3) 1 :=
        Metric.closedBall_subset_ball (by norm_num) ht
      rw [indicator_of_mem hb, bump, indicator_of_mem ht', indicator_of_mem ht, one_mul,
        inner_symPair_idT]
    · have ht' : z + t • v ∉ Metric.closedBall (0 : E3) (1 / 2) := ht
      rw [bump, indicator_of_notMem ht', indicator_of_notMem ht, inner_zero_right, mul_zero,
        Complex.ofReal_zero]
  rw [ShellGlobalChart3D.IgRay]
  simp only [hpt]
  rw [integral_complex_ofReal, Ne, Complex.ofReal_eq_zero]
  refine (lt_of_lt_of_le ?_ (setIntegral_mono_set (s := Icc (-(1 / (4 * ‖v‖))) (1 / (4 * ‖v‖)))
    ((integrableOn_const (by simp) (by simp)).indicator hSm) ?_ ?_)).ne'
  · have hcongr : ∫ t in Icc (-(1 / (4 * ‖v‖))) (1 / (4 * ‖v‖)), S.indicator (fun _ => ‖v‖ ^ 2) t =
        ∫ _ in Icc (-(1 / (4 * ‖v‖))) (1 / (4 * ‖v‖)), ‖v‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => indicator_of_mem ?_ _
      change z + t • v ∈ Metric.closedBall (0 : E3) (1 / 2)
      rw [Metric.mem_closedBall, dist_zero_right]
      have hvpos : 0 < ‖v‖ := by linarith
      have hta : |t| ≤ 1 / (4 * ‖v‖) := abs_le.2 ⟨ht.1, ht.2⟩
      have : ‖t • v‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |t| * ‖v‖ ≤ 1 / (4 * ‖v‖) * ‖v‖ := by gcongr
          _ = 1 / 4 := by field_simp
      linarith [norm_add_le z (t • v)]
    rw [hcongr, setIntegral_const, Real.volume_real_Icc]
    have hvpos : 0 < ‖v‖ := by linarith
    have : 0 < 1 / (4 * ‖v‖) := by positivity
    rw [max_eq_left (by linarith), smul_eq_mul]
    exact mul_pos (by linarith) (by positivity)
  · exact Eventually.of_forall fun t => indicator_nonneg (fun _ _ => by positivity) t
  · refine Eventually.of_forall (Icc_subset_Icc ?_ ?_)
    · have : 1 / (4 * ‖v‖) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- **Control: `ChordNull` is not everything.** The bump is measurable, `L²` on `M` and zero off
`M`, but its flat chord data do not vanish on a set of launches of positive measure. -/
theorem not_chordNull_bump :
    ¬ ChordNull 1 euclid3D (Metric.closedBall (0 : E3) (1 / 2)) bump := by
  rintro ⟨-, -, h⟩
  have h1 := h (E3 × ℝ × ℝ) flatFamily
  set U : Set (E3 × ℝ × ℝ) := Metric.ball (0 : E3) (1 / 4) ×ˢ univ
  have hU : ∀ m ∈ U, ShellGlobalChart3D.IsChord 1 euclid3D (flatFamily.γ m) (flatFamily.vel m)
      (-3) 3 ∧ ShellGlobalChart3D.IgRay 1 bump (flatFamily.γ m) (flatFamily.vel m) (-3) 3 ≠ 0 :=
    fun m hm => chord_bump (by simpa using hm.1)
  have h0 : ((volume : Measure E3).prod μbox) U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with m hm hmU
    obtain ⟨hc, hne⟩ := hU m hmU
    exact hne (hm _ _ hc)
  rw [Measure.prod_prod, μbox_univ, mul_one] at h0
  exact (Metric.measure_ball_pos volume (0 : E3) (by norm_num)).ne' h0

end MathlibExt.Analysis.Scattering.ChordNullControls3D
