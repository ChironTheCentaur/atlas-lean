/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.CollarAssembly3D

/-!
# Unique continuation for graph-norm limits on a connected open set (tensor rigidity 5d, step 5)

Step 5 of rung 5d needs: let test fields `w n → v₂` and `dsF (w n) → p` in `L²(μ_r)` (a graph-norm
limit, which is how the potential part of a field is produced). If `p = 0` a.e. on an open
preconnected `U ⊆ region` and `v₂ = 0` a.e. on a nonempty open `W ⊆ U`, then `v₂ = 0` a.e. on all
of `U`. This is the weak Killing unique continuation of #1691 (`wdsF_uniqueContinuation`), fed by
the closure of #1697 (`test_closure`), but with NO compact set containing `U` (the collar of a cap
reaches `x → 0`, so its closure is not in the region) and NO vanishing of the approximants
anywhere.

## Main results

* `uc_of_cutoff`: the local form. If a smooth cutoff `χ = 1` on `U` has support in a compact `S`
  on which Korn holds, then the approximants `χ w n` (supported in `S`) feed `test_closure`, and
  unique continuation runs on `U`.
* `exists_uc_ball`: on the polar cap chart, around every point of an open `U ⊆ region` there is a
  ball in `U` on which the local form applies (local Korn `kornOn_polar_box` on a closed ball where
  `x` moves by at most `x/34`, a bump cutoff, the polar coframe).
* `graph_limit_uc`: the global form on any open preconnected `U ⊆ region`, by a connectedness
  sweep of the set of points near which `v₂` vanishes, and the countable cover of `U`.

No mathematical novelty is claimed: this is the local-to-global step of unique continuation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology Real MeasureTheory Metric
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKorn3D
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.CollarAssembly3D

namespace MathlibExt.Analysis.Scattering.GraphLimitUC3D

/-! ## The local form, with a cutoff -/

section Cutoff

variable {ch : ScatChart} {r : ℝ}

/-- **Unique continuation through a cutoff.** Let `χ` be a smooth cutoff with compact support in
a compact `S ⊆ region` on which Korn holds, `χ = 1` on an open preconnected `U` with a `C²`
coframe. For a graph-norm limit (`w n → v₂`, `dsF (w n) → p` in `L²(μ_r)`, `w n` test fields of
the region) with `p = 0` a.e. on `U` and `v₂ = 0` a.e. on a nonempty open `W ⊆ U`: `v₂ = 0` a.e.
on `U`. The approximants `χ w n` of `χ v₂` are supported in `S`, and
`dsF (χ w n) → χ p + sym(dχ ⊗ v₂)`, which is `p` on `U`. -/
theorem uc_of_cutoff {S U W : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region) {F A B : ℝ}
    (hKo : KornOn ch F r S A B) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχS : tsupport χ ⊆ S) (hU : IsOpen U) (hχU : ∀ z ∈ U, χ z = 1) (hUc : IsPreconnected U)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    (hWo : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    {w : ℕ → E3 → Vec3C} (hw : ∀ n, ch.IsTestField (w n))
    {v₂ : E3 → Vec3C} (hv₂m : AEStronglyMeasurable v₂ volume)
    {p : E3 → Sym6} (hpm : AEStronglyMeasurable p volume)
    (hp0 : ∀ᵐ z ∂volume.restrict U, p z = 0)
    (hv0 : ∀ᵐ z ∂volume.restrict W, v₂ z = 0)
    (htv : Tendsto (fun n => eLpNorm (w n - v₂) 2 (ch.measureF r)) atTop (𝓝 0))
    (htp : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 (ch.measureF r)) atTop (𝓝 0)) :
    ∀ᵐ z ∂volume.restrict U, v₂ z = 0 := by
  set μ := ch.measureF r
  have hUS : U ⊆ S := fun z hz =>
    hχS (subset_tsupport _ (by rw [Function.mem_support, hχU z hz]; norm_num))
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n => (hw n).1.of_le (by simp)
  obtain ⟨Cχ, hCχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨D, hD⟩ := exists_bound_commutator (ch := ch) hχ hχc
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hD0 : 0 ≤ D := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans (hD 0)
  set χc : E3 → ℂ := fun y => (χ y : ℂ)
  have hχcc : Continuous χc := Complex.continuous_ofReal.comp hχ.continuous
  set v : ℕ → E3 → Vec3C := fun n y => χc y • w n y
  set v₀ : E3 → Vec3C := fun y => χc y • v₂ y
  set a : E3 → Fin 3 → ℂ := fun z i => (fderiv ℝ χ z (ch.frame z i) : ℂ)
  set g : E3 → Sym6 := fun z => χc z • p z + toSym6 (symD fun i j => a z i * v₂ z j)
  -- the approximants are test fields supported in `S`
  have hvt : ∀ n, ch.IsTestField (v n) := fun n => by
    refine ⟨(Complex.ofRealCLM.contDiff.comp hχ).smul (hw n).1, ?_, ?_⟩
    · exact (hχc.comp_left Complex.ofReal_zero).smul_right
    · exact (tsupport_smul_subset_left _ _).trans
        ((tsupport_comp_subset Complex.ofReal_zero _).trans (hχS.trans hSr))
  have hvS : ∀ n, tsupport (v n) ⊆ S := fun n =>
    (tsupport_smul_subset_left _ _).trans ((tsupport_comp_subset Complex.ofReal_zero _).trans hχS)
  -- measurability
  have hacont : Continuous fun z : E3 => a z := continuous_pi fun i =>
    Complex.continuous_ofReal.comp
      ((hχ.continuous_fderiv (by simp)).clm_apply (ch.contDiff_frame i).continuous)
  have hcomm : Continuous fun q : (Fin 3 → ℂ) × Vec3C =>
      toSym6 (symD fun i j => q.1 i * q.2 j) := by
    refine ScatCollarPoincare3D.continuous_toSym6.comp (continuous_pi fun i => continuous_pi
      fun j => ?_)
    simp only [symD]
    fun_prop
  have hgm : AEStronglyMeasurable g volume :=
    (hχcc.aestronglyMeasurable.smul hpm).add
      (hcomm.comp_aestronglyMeasurable (hacont.aestronglyMeasurable.prodMk hv₂m))
  have hv₀m : AEStronglyMeasurable v₀ volume := hχcc.aestronglyMeasurable.smul hv₂m
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hwm : ∀ n, AEStronglyMeasurable (w n - v₂) μ := fun n =>
    ((hw1 n).continuous.aestronglyMeasurable.sub hv₂m).mono_ac hac
  have hdm : ∀ n, AEStronglyMeasurable (ch.dsF F (w n) - p) μ := fun n =>
    ((PotentialsDensity3D.continuous_dsF ch F (hw1 n) (hw n).2.1
      (hw n).2.2).aestronglyMeasurable.sub
      hpm).mono_ac hac
  have hCt : ENNReal.ofReal Cχ ≠ ⊤ := ENNReal.ofReal_ne_top
  -- `χ w n → χ v₂`
  have htv' : Tendsto (fun n => eLpNorm (v n - v₀) 2 (μ.restrict S)) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul htv (Or.inr hCt)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le)
      fun n => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((((hvt n).1.continuous.aestronglyMeasurable).sub hv₀m).mono_ac hac)
      (Eventually.of_forall fun z => ?_) _
    simp only [v, v₀, Pi.sub_apply, ← smul_sub, norm_smul, χc, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hCχ z) (norm_nonneg _)
  -- `dsF (χ w n) → g`, by the product rule
  have hpt : ∀ n, ∀ᵐ z ∂μ, ‖ch.dsF F (v n) z - g z‖ ≤
      Cχ * ‖(ch.dsF F (w n) - p) z‖ + 3 * D * ‖(w n - v₂) z‖ := fun n => by
    filter_upwards [PotentialsCutoff3D.ae_mem_region ch r] with z hz
    have hχd : DifferentiableAt ℝ χ z := (hχ.of_le (by simp)).differentiable one_ne_zero z
    rw [PotentialsCutoff3D.dsF_smul ch F hz hχd ((hw1 n).differentiable one_ne_zero z)]
    have he : (χc z • ch.dsF F (w n) z + toSym6 (symD fun i j => a z i * w n z j)) - g z =
        χc z • (ch.dsF F (w n) - p) z + toSym6 (symD fun i j => a z i * (w n - v₂) z j) := by
      simp only [g, Pi.sub_apply, smul_sub]
      rw [← toSym6_symD_sub]; abel
    change ‖(χc z • ch.dsF F (w n) z + toSym6 (symD fun i j => a z i * w n z j)) - g z‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hCχ z) (norm_nonneg _)
    · refine (PotentialsCutoff3D.norm_toSym6_symD_le (A := D) fun i => ?_).trans_eq (by ring)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun i => |fderiv ℝ χ z (ch.frame z i)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (hD z)
  have htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - g) 2 (μ.restrict S)) atTop (𝓝 0) := by
    have hlim := (ENNReal.Tendsto.const_mul htp (Or.inr hCt)).add
      (ENNReal.Tendsto.const_mul htv (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (3 * D) ≠ ⊤)))
    simp only [mul_zero, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le)
      fun n => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have hvd : ContDiff ℝ 1 (v n) := (hvt n).1.of_le (by simp)
    refine (eLpNorm_mono_ae_real (((PotentialsDensity3D.continuous_dsF ch F hvd (hvt n).2.1
      (hvt n).2.2).aestronglyMeasurable.sub hgm).mono_ac hac) (hpt n)).trans ((eLpNorm_add_le
      (f := fun z => Cχ * ‖(ch.dsF F (w n) - p) z‖) (g := fun z => 3 * D * ‖(w n - v₂) z‖)
      (by norm_num)).trans ?_)
    refine add_le_add ?_ ?_
    · rw [show (fun z => Cχ * ‖(ch.dsF F (w n) - p) z‖) = Cχ • fun z =>
          ‖(ch.dsF F (w n) - p) z‖ from rfl, eLpNorm_const_smul, eLpNorm_norm,
        Real.eNorm_eq_ofReal hCχ0]
      exact hdm n
    · rw [show (fun z => 3 * D * ‖(w n - v₂) z‖) = (3 * D) • fun z => ‖(w n - v₂) z‖ from rfl,
        eLpNorm_const_smul, eLpNorm_norm, Real.eNorm_eq_ofReal (by positivity)]
      exact hwm n
  -- `g = p` on `U`, so `g = 0` a.e. on `U`
  have hgp : ∀ z ∈ U, g z = p z := fun z hz => by
    have hev : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy => hχU y hy
    have hfd : fderiv ℝ χ z = 0 := by rw [hev.fderiv_eq]; simp
    simp [g, a, χc, hχU z hz, hfd, symD, toSym6]
    rfl
  have hgU : ∀ᵐ z ∂volume.restrict U, g z = 0 := by
    filter_upwards [hp0, ae_restrict_mem hU.measurableSet] with z hz hzU
    rw [hgp z hzU, hz]
  have hv₀U : ∀ z ∈ U, v₀ z = v₂ z := fun z hz => by simp [v₀, χc, hχU z hz]
  have hv₀W : ∀ᵐ z ∂volume.restrict W, v₀ z = 0 := by
    filter_upwards [hv0, ae_restrict_mem hWo.measurableSet] with z hz hzW
    rw [hv₀U z (hWU hzW), hz]
  obtain ⟨Dv₀, hwg, hvj, hDj, hds⟩ := test_closure hSc hSr hKo hU hUS hθ
    (fun i => (hθc i).continuousOn) hvt hvS hv₀m hgm htv' htg
  have hU0 := wdsF_uniqueContinuation hU (hUS.trans hSr) hθc hvj hDj hwg hθ hUc
    (by filter_upwards [hds, hgU] with z hz hz' using hz.trans hz') hWo hWU hWne hv₀W
  filter_upwards [hU0, ae_restrict_mem hU.measurableSet] with z hz hzU
  rw [← hv₀U z hzU, hz]

end Cutoff

/-! ## Balls on the polar cap chart -/

section Polar

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc s₀ polarCapChart Form3D)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- **The local form on a ball of the polar cap chart.** Around every point `z` of an open
`U ⊆ region` there is a ball in `U` on which unique continuation holds for graph-norm limits:
`p = 0` on the ball and `v₂ = 0` on a nonempty open subset give `v₂ = 0` on the ball. -/
theorem exists_uc_ball (F r : ℝ) {U : Set E3} (hU : IsOpen U)
    (hUr : U ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region) {z : E3} (hz : z ∈ U) :
    ∃ ε > 0, ball z ε ⊆ U ∧
      ∀ {W : Set E3}, IsOpen W → W ⊆ ball z ε → W.Nonempty →
      ∀ {w : ℕ → E3 → Vec3C}, (∀ n, (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField (w n)) →
      ∀ {v₂ : E3 → Vec3C}, AEStronglyMeasurable v₂ volume →
      ∀ {p : E3 → Sym6}, AEStronglyMeasurable p volume →
      (∀ᵐ y ∂volume.restrict (ball z ε), p y = 0) →
      (∀ᵐ y ∂volume.restrict W, v₂ y = 0) →
      Tendsto (fun n => eLpNorm (w n - v₂) 2
        ((polarCapChart O rr d η η₂ Gm hs hGm).measureF r)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((polarCapChart O rr d η η₂ Gm hs hGm).dsF F (w n) - p) 2
        ((polarCapChart O rr d η η₂ Gm hs hGm).measureF r)) atTop (𝓝 0) →
      ∀ᵐ y ∂volume.restrict (ball z ε), v₂ y = 0 := by
  set ch := polarCapChart O rr d η η₂ Gm hs hGm
  have hx0 : 0 < xc rr d η z := ch.x_pos z (hUr hz)
  have hxc : Continuous (xc rr d η) := (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous
  obtain ⟨ε₀, hε₀, hε₀U⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨δ, hδ, hδx⟩ := Metric.continuous_iff.1 hxc z (xc rr d η z / 34) (by positivity)
  set ε := min ε₀ δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεlt : ε < min ε₀ δ := by rw [hε]; linarith [lt_min hε₀ hδ]
  have hcl : closedBall z ε ⊆ ball z (min ε₀ δ) := closedBall_subset_ball hεlt
  have hSU : closedBall z ε ⊆ U :=
    hcl.trans ((ball_subset_ball (min_le_left _ _)).trans hε₀U)
  have hSr : closedBall z ε ⊆ ch.region := hSU.trans hUr
  have hSx : ∀ y ∈ closedBall z ε, |xc rr d η y - xc rr d η z| ≤ 1 / 34 * xc rr d η z :=
    fun y hy => by
      have h := hδx y (lt_of_lt_of_le (mem_ball.1 (hcl hy)) (min_le_right _ _))
      rw [Real.dist_eq] at h
      linarith
  obtain ⟨A, B, hK⟩ := kornOn_polar_box (isCompact_closedBall z ε) hSr hx0 (by norm_num) le_rfl
    hSx F r
  let φ : ContDiffBump z := ⟨ε / 2, ε, half_pos hε0, half_lt_self hε0⟩
  have hφ1 : ∀ y ∈ ball z (ε / 2), φ y = 1 := fun y hy => φ.one_of_mem_closedBall
    (ball_subset_closedBall hy)
  have hφS : tsupport φ ⊆ closedBall z ε := by rw [φ.tsupport_eq]
  have hbU : ball z (ε / 2) ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans hSU
  refine ⟨ε / 2, half_pos hε0, hbU,
    fun {W} hWo hWb hWne {w} hw {v₂} hv₂m {p} hpm hp0 hv0 htv htp => ?_⟩
  have hbr : ball z (ε / 2) ⊆ ch.region := hbU.trans hUr
  exact uc_of_cutoff (isCompact_closedBall z ε) hSr hK φ.contDiff φ.hasCompactSupport hφS
    isOpen_ball hφ1 (convex_ball z (ε / 2)).isPreconnected
    (PolarChartFrameFacts3D.isCoframe_polarCapChart.mono hbr)
    (fun i => (PolarChartFrameFacts3D.contDiffOn_polarCoframe i).mono hbr)
    hWo hWb hWne hw hv₂m hpm hp0 hv0 htv htp

/-- **Unique continuation for graph-norm limits (step 5).** On the polar cap chart, let `U ⊆ region`
be open and preconnected. For test fields `w n → v₂`, `dsF (w n) → p` in `L²(μ_r)` with `p = 0`
a.e. on `U` and `v₂ = 0` a.e. on a nonempty open `W ⊆ U`: `v₂ = 0` a.e. on `U`. No compact set
containing `U` is needed. -/
theorem graph_limit_uc (F r : ℝ) {U W : Set E3} (hU : IsOpen U)
    (hUr : U ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region) (hUc : IsPreconnected U)
    (hWo : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    {w : ℕ → E3 → Vec3C} (hw : ∀ n, (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField (w n))
    {v₂ : E3 → Vec3C} (hv₂m : AEStronglyMeasurable v₂ volume)
    {p : E3 → Sym6} (hpm : AEStronglyMeasurable p volume)
    (hp0 : ∀ᵐ y ∂volume.restrict U, p y = 0) (hv0 : ∀ᵐ y ∂volume.restrict W, v₂ y = 0)
    (htv : Tendsto (fun n => eLpNorm (w n - v₂) 2
      ((polarCapChart O rr d η η₂ Gm hs hGm).measureF r)) atTop (𝓝 0))
    (htp : Tendsto (fun n => eLpNorm ((polarCapChart O rr d η η₂ Gm hs hGm).dsF F (w n) - p) 2
      ((polarCapChart O rr d η η₂ Gm hs hGm).measureF r)) atTop (𝓝 0)) :
    ∀ᵐ y ∂volume.restrict U, v₂ y = 0 := by
  -- the points near which `v₂` vanishes
  set Z : Set E3 := {z | z ∈ U ∧ ∃ V : Set E3, IsOpen V ∧ z ∈ V ∧
    ∀ᵐ y ∂volume.restrict V, v₂ y = 0}
  have hZo : IsOpen Z := by
    refine isOpen_iff_forall_mem_open.2 fun z ⟨hzU, V, hVo, hzV, hV⟩ => ⟨U ∩ V, ?_, hU.inter hVo,
      hzU, hzV⟩
    exact fun y ⟨hyU, hyV⟩ => ⟨hyU, V, hVo, hyV, hV⟩
  obtain ⟨z₀, hz₀⟩ := hWne
  have hUZ : U ⊆ Z := by
    refine hUc.subset_of_closure_inter_subset hZo ⟨z₀, hWU hz₀, hWU hz₀, W, hWo, hz₀, hv0⟩ ?_
    rintro z ⟨hzZ, hzU⟩
    obtain ⟨ε, hε, hbU, huc⟩ := exists_uc_ball (O := O) (Gm := Gm) (hs := hs) (hGm := hGm) F r
      hU hUr hzU
    obtain ⟨y, hyb, hyU, V, hVo, hyV, hV⟩ :=
      mem_closure_iff.1 hzZ (ball z ε) isOpen_ball (mem_ball_self hε)
    have hW' : ∀ᵐ x ∂volume.restrict (ball z ε ∩ V), v₂ x = 0 :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hV
    have hb := huc (isOpen_ball.inter hVo) inter_subset_left ⟨y, hyb, hyV⟩ hw hv₂m hpm
      (ae_restrict_of_ae_restrict_of_subset hbU hp0) hW' htv htp
    exact ⟨hzU, ball z ε, isOpen_ball, mem_ball_self hε, hb⟩
  -- local vanishing everywhere on `U` gives vanishing a.e. on `U`
  rw [ae_restrict_iff' hU.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun z hz => ?_
  have hzU : z ∈ U := by
    by_contra h
    exact hz fun h' => absurd h' h
  obtain ⟨-, V, hVo, hzV, hV⟩ := hUZ hzU
  refine ⟨{y | ¬(y ∈ U → v₂ y = 0)} ∩ V, inter_mem_nhdsWithin _ (hVo.mem_nhds hzV), ?_⟩
  have h := (ae_restrict_iff' hVo.measurableSet).1 hV
  rw [ae_iff] at h
  refine measure_mono_null (fun y ⟨hy1, hy2⟩ => ?_) h
  intro hc
  exact hy1 fun _ => hc hy2

end Polar

end MathlibExt.Analysis.Scattering.GraphLimitUC3D
