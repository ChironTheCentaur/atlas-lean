/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D

open MeasureTheory Set Metric Filter Topology Real
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Polar coordinates for the Bochner integral on `ℝ³`. -/
theorem integral_eq_sphere_radial (H : R3 → ℂ) (hH : Integrable H) :
    ∫ k, H k = ∫ ω, (∫ t in Ioi (0 : ℝ), ((t ^ 2 : ℝ) : ℂ) * H (t • (ω : R3))) ∂sph := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure R3)
  rw [finrank_euclideanSpace_fin] at hmp
  have hc : MeasurableSet ({0}ᶜ : Set R3) := (measurableSet_singleton 0).compl
  have hint : Integrable (fun p => H ((homeomorphUnitSphereProd R3).symm p))
      ((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integrable_comp_emb (homeomorphUnitSphereProd R3).measurableEmbedding]
    have : Integrable (H ∘ ((↑) : ({0}ᶜ : Set R3) → R3)) ((volume : Measure R3).comap (↑)) :=
      (integrableOn_iff_comap_subtypeVal hc).1 hH.integrableOn
    convert this using 1
    funext x
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  calc ∫ k, H k = ∫ k in ({0}ᶜ : Set R3), H k := by
        rw [restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set R3), H x ∂((volume : Measure R3).comap (↑)) :=
        (integral_subtype_comap hc _).symm
    _ = ∫ p, H ((homeomorphUnitSphereProd R3).symm p)
          ∂((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        rw [← hmp.integral_comp (homeomorphUnitSphereProd R3).measurableEmbedding]
        simp
    _ = ∫ ω, (∫ t, H ((t : ℝ) • (ω : R3)) ∂(Measure.volumeIoiPow 2)) ∂sph := by
        rw [integral_prod _ hint]
        rfl
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only
        rw [Measure.volumeIoiPow]
        rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rw [← integral_subtype_comap measurableSet_Ioi
          (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ) * H (t • (ω : R3)))]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]

theorem fderiv_eq_zero_of_far {ψ : R3 → ℂ} {R : ℝ} (hψR : ∀ x, R < ‖x‖ → ψ x = 0) {x : R3}
    (hx : R < ‖x‖) : fderiv ℝ ψ x = 0 := by
  have hts : tsupport ψ ⊆ closedBall 0 R := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra h
    exact hz (hψR z (by simpa using h))
  have hxt : x ∉ tsupport ψ := fun h => by
    have := hts h; simp at this; linarith
  by_contra h
  exact hxt (support_fderiv_subset (𝕜 := ℝ) h)

theorem hasCompactSupport_of_far {ψ : R3 → ℂ} {R : ℝ} (hψR : ∀ x, R < ‖x‖ → ψ x = 0) :
    HasCompactSupport ψ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R)
    (fun z hz => ?_)
  by_contra h
  exact hz (hψR z (by simpa using h))

theorem fderiv_apply_eq_sum (L : R3 →L[ℝ] ℂ) (ω : R3) :
    L ω = ∑ j, (ω j : ℂ) * L (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr ω]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, Complex.real_smul]

/-- **The kernel identity** `∫ K(z)·∇ψ(y+z) dz = −ψ(y)` (`div K = δ`), for `ψ` `C¹`, vanishing off a
ball. -/
theorem integral_newtK_pd {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ) {R : ℝ} (hR : 0 < R)
    (hψR : ∀ x, R < ‖x‖ → ψ x = 0) (y : R3) :
    ∫ z, ∑ j, ((newtK z j : ℝ) : ℂ) * pd j ψ (y + z) = -ψ y := by
  have hψc : HasCompactSupport ψ := hasCompactSupport_of_far hψR
  have hfc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  obtain ⟨D, hD⟩ := hfc.bounded_above_of_compact_support (hψc.fderiv (𝕜 := ℝ))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set R' := R + ‖y‖ with hR'
  have hR'0 : 0 < R' := by positivity
  have hfar : ∀ z : R3, R' < ‖z‖ → R < ‖y + z‖ := fun z hz => by
    have : ‖z‖ ≤ ‖y + z‖ + ‖y‖ := by
      calc ‖z‖ = ‖(y + z) - y‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖y + z‖ + ‖y‖ := norm_sub_le _ _
    linarith
  have hpd : ∀ j x, ‖pd j ψ x‖ ≤ D := fun j x => by
    unfold pd
    calc ‖fderiv ℝ ψ x (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ ψ x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ D := by simpa using hD x
  have hpd0 : ∀ j (z : R3), R' < ‖z‖ → pd j ψ (y + z) = 0 := fun j z hz => by
    unfold pd; rw [fderiv_eq_zero_of_far hψR (hfar z hz)]; rfl
  have hpdc : ∀ j, Continuous (pd j ψ) := fun j => hfc.clm_apply continuous_const
  set H : R3 → ℂ := fun z => ∑ j, ((newtK z j : ℝ) : ℂ) * pd j ψ (y + z) with hH
  have hHm : Measurable H := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hK : Measurable fun z : R3 => newtK z j :=
      (by fun_prop : Measurable fun v : R3 => v j).comp measurable_newtK
    exact (Complex.measurable_ofReal.comp hK).mul
      ((hpdc j).comp (continuous_const.add continuous_id)).measurable
  set g : R3 → ℝ := (closedBall (0 : R3) R').indicator
    (fun z => 3 * D * (4 * π)⁻¹ * ‖z‖ ^ (-(2 : ℝ))) with hg
  have hHb : ∀ z, ‖H z‖ ≤ g z := fun z => by
    by_cases hz : ‖z‖ ≤ R'
    · rw [hg, indicator_of_mem (by simpa using hz)]
      calc ‖H z‖ ≤ ∑ j, ‖((newtK z j : ℝ) : ℂ) * pd j ψ (y + z)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, ‖newtK z‖ * D := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul (PiLp.norm_apply_le (newtK z) j) (hpd j _) (norm_nonneg _)
              (norm_nonneg _)
        _ = 3 * D * (4 * π)⁻¹ * ‖z‖ ^ (-(2 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, norm_newtK,
              show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg_nat (norm_nonneg _)]
            simp only [nsmul_eq_mul]; push_cast; ring
    · push Not at hz
      have : H z = 0 := Finset.sum_eq_zero fun j _ => by rw [hpd0 j z hz, mul_zero]
      rw [this, norm_zero, hg, indicator_of_notMem (by simpa using hz.not_ge)]
  have hgi : Integrable g := by
    refine ⟨?_, ?_⟩
    · exact ((by fun_prop : Measurable fun z : R3 => 3 * D * (4 * π)⁻¹ * ‖z‖ ^ (-(2 : ℝ))).indicator
        measurableSet_closedBall).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by
        rw [hg]; exact indicator_nonneg (fun z _ => by positivity) z)]
      have e : ∀ z, ENNReal.ofReal (g z) = ENNReal.ofReal (3 * D * (4 * π)⁻¹) *
          (closedBall (0 : R3) R').indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(2 : ℝ)))) z := by
        intro z
        rw [hg]
        by_cases hz : z ∈ closedBall (0 : R3) R'
        · rw [indicator_of_mem hz, indicator_of_mem hz, ENNReal.ofReal_mul (by positivity)]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
      simp_rw [e]
      rw [lintegral_const_mul _ ((by fun_prop : Measurable fun z : R3 =>
        ENNReal.ofReal (‖z‖ ^ (-(2 : ℝ)))).indicator measurableSet_closedBall),
        show (-(2 : ℝ)) = -(2 : ℝ) from rfl, lintegral_closedBall_rpow (by norm_num) hR'0]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top)
  have hHi : Integrable H := hgi.mono' hHm.aestronglyMeasurable (Eventually.of_forall hHb)
  have hinner : ∀ ω : sphere (0 : R3) 1,
      ∫ t in Ioi (0 : ℝ), ((t ^ 2 : ℝ) : ℂ) * H (t • (ω : R3)) = ((4 * π)⁻¹ : ℝ) * -ψ y := by
    intro ω
    set f : ℝ → ℂ := fun t => ψ (y + t • (ω : R3)) with hf
    set f' : ℝ → ℂ := fun t => fderiv ℝ ψ (y + t • (ω : R3)) (ω : R3) with hf'
    have hpt : ∀ t ∈ Ioi (0 : ℝ), ((t ^ 2 : ℝ) : ℂ) * H (t • (ω : R3)) =
        ((4 * π)⁻¹ : ℝ) * f' t := by
      intro t ht
      have ht0 : 0 < t := ht
      have hn : ‖t • (ω : R3)‖ = t := norm_smul_sphere ht0 ω
      simp only [hH, hf']
      rw [fderiv_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [newtK, hn]
      simp only [PiLp.smul_apply, smul_eq_mul]
      unfold pd
      push_cast
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      field_simp
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => y + t • (ω : R3)) (ω : R3) t := by
        simpa using ((hasDerivAt_id t).smul_const (ω : R3)).const_add y
      exact ((hψ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
    have hcont : Continuous f := hψ.continuous.comp (by fun_prop)
    have hf'c : Continuous f' := (hfc.comp (by fun_prop)).clm_apply continuous_const
    have hf'0 : ∀ t ∈ Ioi (0 : ℝ) \ Ioc 0 R', f' t = 0 := by
      intro t ht
      have h1 : R' < t := by
        rcases ht with ⟨h0, h1⟩
        by_contra h; exact h1 ⟨h0, by push Not at h; exact h⟩
      have h2 : R' < ‖t • (ω : R3)‖ := by rw [norm_smul_sphere (lt_trans hR'0 h1) ω]; exact h1
      simp only [hf', fderiv_eq_zero_of_far hψR (hfar _ h2)]; rfl
    have hint : IntegrableOn f' (Ioi 0) :=
      ((hf'c.integrableOn_Icc (a := 0) (b := R')).mono_set
        Ioc_subset_Icc_self).of_forall_sdiff_eq_zero
        measurableSet_Ioi hf'0
    have hlim : Tendsto f atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R'] with t ht
      have h2 : R' < ‖t • (ω : R3)‖ := by rw [norm_smul_sphere (lt_trans hR'0 ht) ω]; exact ht
      exact (hψR _ (hfar _ h2)).symm
    have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint hlim
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hFTC]
    simp [hf]
  rw [integral_eq_sphere_radial H hHi, integral_congr_ae (Eventually.of_forall hinner),
    integral_const]
  have hs : sph.real univ = 4 * π := by
    rw [Measure.real, sph_univ, ENNReal.toReal_ofReal (by positivity)]
  rw [hs, Complex.real_smul]
  push_cast
  field_simp


/-- `∫_{|x| ≤ R} |K(x − y)| dx ≤ C`, uniformly in `y`. -/
theorem lintegral_newtK_ball_le (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y : R3,
      ∫⁻ x, (closedBall (0 : R3) R).indicator (fun x => ‖newtK (x - y)‖ₑ) x ≤ C := by
  set c := ENNReal.ofReal (4 * π)⁻¹
  set F : R3 → ℝ≥0∞ :=
    (closedBall (0 : R3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(2 : ℝ))))
  have hF : Measurable F := (by fun_prop : Measurable fun z : R3 =>
    ENNReal.ofReal (‖z‖ ^ (-(2 : ℝ)))).indicator measurableSet_closedBall
  refine ⟨c * ((∫⁻ z, F z) + volume (closedBall (0 : R3) R)), ?_, fun y => ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · simp only [F]
      rw [lintegral_closedBall_rpow (b := 2) (by norm_num) one_pos]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · exact measure_closedBall_lt_top.ne
  have hpt : ∀ x, (closedBall (0 : R3) R).indicator (fun x => ‖newtK (x - y)‖ₑ) x ≤
      c * (F (x - y) + (closedBall (0 : R3) R).indicator (fun _ => 1) x) := by
    intro x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      refine (enorm_newtK_le _).trans (mul_le_mul' le_rfl ?_)
      by_cases hz : ‖x - y‖ ≤ 1
      · rw [show F (x - y) = ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) from
          indicator_of_mem (by simpa using hz) _]
        exact le_self_add
      · push Not at hz
        refine (ENNReal.ofReal_le_one.2 ?_).trans le_add_self
        exact Real.rpow_le_one_of_one_le_of_nonpos hz.le (by norm_num)
    · rw [indicator_of_notMem hx]; exact zero_le
  calc _ ≤ ∫⁻ x, c * (F (x - y) + (closedBall (0 : R3) R).indicator (fun _ => 1) x) :=
        lintegral_mono hpt
    _ = c * ((∫⁻ z, F z) + volume (closedBall (0 : R3) R)) := by
        have h1 : Measurable fun x : R3 => F (x - y) := hF.comp (measurable_id.sub_const y)
        have h2 : Measurable fun x : R3 =>
            F (x - y) + (closedBall (0 : R3) R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
          h1.add (measurable_const.indicator measurableSet_closedBall)
        rw [lintegral_const_mul _ h2,
          lintegral_add_left h1, lintegral_sub_right_eq_self F y,
          lintegral_indicator_const measurableSet_closedBall, one_mul]

/-- **K4: the divergence identity.** For `f` integrable and `ψ` `C¹` vanishing off a ball,
`∫ f ψ = −Σⱼ ∫ (∇Φ * f)ⱼ ∂ⱼψ` (`newtConv j f = (K * f)ⱼ`, `K = z/(4π|z|³)`). -/
theorem integral_mul_eq_neg_sum_newtConv {f : R3 → ℂ} (hfm : Measurable f) (hf : Integrable f)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ) {R : ℝ} (hR : 0 < R) (hψR : ∀ x, R < ‖x‖ → ψ x = 0) :
    ∫ x, f x * ψ x = -∑ j, ∫ x, newtConv j f x * pd j ψ x := by
  have hψc : HasCompactSupport ψ := hasCompactSupport_of_far hψR
  have hfc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  obtain ⟨D, hD⟩ := hfc.bounded_above_of_compact_support (hψc.fderiv (𝕜 := ℝ))
  have hpd : ∀ j x, ‖pd j ψ x‖ ≤ D := fun j x => by
    unfold pd
    calc ‖fderiv ℝ ψ x (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ ψ x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ D := by simpa using hD x
  have hpdc : ∀ j, Continuous (pd j ψ) := fun j => hfc.clm_apply continuous_const
  have hpdR : ∀ j x, ‖pd j ψ x‖ₑ ≤ ENNReal.ofReal D *
      (closedBall (0 : R3) R).indicator (fun _ => (1 : ℝ≥0∞)) x := fun j x => by
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx, mul_one, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpd j x)
    · have : R < ‖x‖ := by simpa using hx
      rw [show pd j ψ x = 0 by unfold pd; rw [fderiv_eq_zero_of_far hψR this]; rfl]; simp
  obtain ⟨Ck, hCk, hk⟩ := lintegral_newtK_ball_le R
  set F : Fin 3 → R3 → R3 → ℂ := fun j x y => ((newtK (x - y) j : ℝ) : ℂ) * f y * pd j ψ x
    with hF_def
  have hFm : ∀ j, Measurable (Function.uncurry (F j)) := fun j =>
    (measurable_newtConv_integrand j hfm).mul ((hpdc j).measurable.comp measurable_fst)
  have hFi : ∀ j, Integrable (Function.uncurry (F j)) (volume.prod volume) := by
    intro j
    refine ⟨(hFm j).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ (hFm j).eNorm.aemeasurable]
    have hin : ∀ y, ∫⁻ x, ‖Function.uncurry (F j) (x, y)‖ₑ ≤ ‖f y‖ₑ * (ENNReal.ofReal D * Ck) := by
      intro y
      calc ∫⁻ x, ‖Function.uncurry (F j) (x, y)‖ₑ ≤ ∫⁻ x, ‖f y‖ₑ * (ENNReal.ofReal D *
            (closedBall (0 : R3) R).indicator (fun x => ‖newtK (x - y)‖ₑ) x) := by
            refine lintegral_mono fun x => ?_
            simp only [Function.uncurry_apply_pair, hF_def, eNorm_mul]
            calc ‖((newtK (x - y) j : ℝ) : ℂ)‖ₑ * ‖f y‖ₑ * ‖pd j ψ x‖ₑ
                ≤ ‖newtK (x - y)‖ₑ * ‖f y‖ₑ * (ENNReal.ofReal D *
                  (closedBall (0 : R3) R).indicator (fun _ => (1 : ℝ≥0∞)) x) := by
                  gcongr
                  · exact enorm_newtK_apply_le _ j
                  · exact hpdR j x
              _ = ‖f y‖ₑ * (ENNReal.ofReal D *
                  (closedBall (0 : R3) R).indicator (fun x => ‖newtK (x - y)‖ₑ) x) := by
                  by_cases hx : x ∈ closedBall (0 : R3) R
                  · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
                  · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring
        _ = ‖f y‖ₑ * (ENNReal.ofReal D *
            ∫⁻ x, (closedBall (0 : R3) R).indicator (fun x => ‖newtK (x - y)‖ₑ) x) := by
            rw [lintegral_const_mul, lintegral_const_mul]
            · exact (measurable_newtK.comp (measurable_id.sub_const y)).eNorm.indicator
                measurableSet_closedBall
            · exact ((measurable_newtK.comp (measurable_id.sub_const y)).eNorm.indicator
                measurableSet_closedBall).const_mul _
        _ ≤ ‖f y‖ₑ * (ENNReal.ofReal D * Ck) := by gcongr; exact hk y
    calc ∫⁻ y, ∫⁻ x, ‖Function.uncurry (F j) (x, y)‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * (ENNReal.ofReal D * Ck) :=
          lintegral_mono hin
      _ = (∫⁻ y, ‖f y‖ₑ) * (ENNReal.ofReal D * Ck) := lintegral_mul_const _ hfm.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hf.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCk.lt_top)
  have hstep : ∀ j, ∫ x, newtConv j f x * pd j ψ x = ∫ y, ∫ x, F j x y := by
    intro j
    rw [← integral_integral_swap (hFi j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [newtConv, hF_def]
    rw [← integral_mul_const]
  simp_rw [hstep]
  have hI : ∀ j, Integrable (fun y => ∫ x, F j x y) := fun j => (hFi j).integral_prod_right
  rw [← integral_finsetSum _ fun j _ => hI j]
  have hae : ∀ᵐ y ∂(volume : Measure R3), ∀ j, Integrable (fun x => F j x y) :=
    ae_all_iff.2 fun j => (hFi j).prod_left_ae
  have hpt : ∀ᵐ y ∂(volume : Measure R3), ∑ j, ∫ x, F j x y = f y * -ψ y := by
    filter_upwards [hae] with y hy
    rw [← integral_finsetSum _ fun j _ => hy j]
    have e : ∀ x, ∑ j, F j x y = f y * ∑ j, ((newtK (x - y) j : ℝ) : ℂ) * pd j ψ x := by
      intro x; simp only [hF_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    simp_rw [e]
    rw [integral_const_mul, ← integral_newtK_pd hψ hR hψR y,
      ← integral_add_left_eq_self (fun x => ∑ j, ((newtK (x - y) j : ℝ) : ℂ) * pd j ψ x) y]
    simp only [add_sub_cancel_left]
  rw [integral_congr_ae hpt]
  simp only [mul_neg, integral_neg, neg_neg]

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D
