/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
import MathlibExt.Analysis.Scattering.FlatCapCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D`

* Axiom guards for every declaration of the module.
* `grid_lipschitz`: the grid partition meets #1581's partition hypotheses `hL`, `hG` with
  `L = G = √27 C / σ`.
* `headline_nonvacuous`: `lensCapCoercivity_of_boxes` applied to the Euclidean metric, on every cap
  strictly inside the outer sphere. One box (`χ = 1`), `N = h⁻³ Q`, `Cov = 1`, defect `0`, and the
  duality from #1589's `kernel_coercive`; every hypothesis, `PatchIntegrable` included, is proved.
  The partition is trivial here, so this control does not exercise the defect bound.
-/

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapSymbol3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rho

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.contDiff_rho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_rho

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.rho_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rho_of_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.rho_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rho_of_ge

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.rho_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rho_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.rho_sq_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rho_sq_add

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_rho_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_rho_sq

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_rho_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_rho_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_sq_shift_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_shift_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.deriv_rho_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_rho_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.continuous_deriv_rho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_deriv_rho

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.exists_deriv_rho_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_deriv_rho_bound

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.Cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cell

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.gridChi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridChi

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_gridChi_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_gridChi_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_gridChi_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_gridChi_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_gridChi_sq_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_gridChi_sq_of

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.facD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms facD

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.hasFDerivAt_fac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_fac

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.norm_facD_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_facD_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.gridChiD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridChiD

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.hasFDerivAt_gridChi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_gridChi

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.hProf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hProf

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sq_term_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_term_eq

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_prod_hProf_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_prod_hProf_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_norm_gridChiD_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_gridChiD_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_sq_sub_le_of_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_sub_le_of_grad

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.chordIntegral_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordIntegral_rep

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.intervalIntegrable_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intervalIntegrable_comp

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.chord_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_patch

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.launchInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchInt

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.capDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capDefect

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.capForm_eq_launchInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capForm_eq_launchInt

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.PatchIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PatchIntegrable

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.sum_capForm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_capForm_eq

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.patch_absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patch_absorb

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.CapFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CapFn

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D.lensCapCoercivity_of_boxes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lensCapCoercivity_of_boxes

/-! ## The grid partition meets #1581's hypotheses -/

/-- With `C` bounding `|ρ'|`, the grid partition at scale `σ` satisfies `∑ ‖∇χ‖² ≤ G²` and
`∑ (χ x - χ y)² ≤ G² ‖x - y‖²` with `G = √27 C / σ`, and `∑ χ² = 1` at the origin once `N ≥ 1`. -/
theorem grid_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → ∀ N : ℤ, 1 ≤ N →
    (∀ x : E3, ∑ k : Cell N, ‖gridChiD σ N k x‖ ^ 2 ≤ (√27 * C / σ) ^ 2) ∧
    (∀ x y : E3, ∑ k : Cell N, (gridChi σ N k x - gridChi σ N k y) ^ 2 ≤
      (√27 * C / σ) ^ 2 * ‖x - y‖ ^ 2) ∧
    ∑ k : Cell N, gridChi σ N k 0 ^ 2 = 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_deriv_rho_bound
  refine ⟨C, hC0, fun σ hσ N hN => ?_⟩
  have hG : ∀ x : E3, ∑ k : Cell N, ‖gridChiD σ N k x‖ ^ 2 ≤ (√27 * C / σ) ^ 2 := fun x => by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    exact (sum_norm_gridChiD_sq_le hσ hC N x).trans_eq (by ring)
  refine ⟨hG, fun x y => sum_sq_sub_le_of_grad (by positivity)
    (fun k x => hasFDerivAt_gridChi σ N k x) hG x y, sum_gridChi_sq_of fun i => ?_⟩
  simp only [PiLp.zero_apply, zero_div, abs_zero, sub_nonneg]
  exact_mod_cast hN

/-! ## The flat instance -/

namespace Ctl

variable {r₀ R r d η : ℝ} {x₀ : E3}

/-- The flat coercivity with its weight `capWeight ψ` named (the proof of
`lensCapCoercivity_euclid`, with the weight kept). -/
theorem flat_coercive (hR : 0 < R) (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r₀) (hη : r₀ < r - η) :
    ∃ (S : ℝ) (ψ : ℝ → ℝ) (h₀ κ : ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < κ ∧ Continuous ψ ∧
      (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧ (∀ l, S ≤ |l| → ψ l = 0) ∧
      (∀ h ∈ Ioo 0 h₀, (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) ∧
      ∀ h ∈ Ioo 0 h₀, ∀ F : E3 → ℝ, Measurable F → (∃ m, ∀ z, |F z| ≤ m) →
        (∀ z ∉ lensCap x₀ d r η, F z = 0) → ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          κ * h ^ 3 * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2 ≤
            ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
              capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F := by
  obtain ⟨S, c, ε, ψ, g₁, g₂, g₃, hS1, hc, hψ, he, hψb, hψ0, H, hsym⟩ := exists_cutoff_symbol
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  have hρ : 0 ≤ (1 + d) * r - η := by nlinarith
  set gap := ((1 + d) * r - η) ^ 2 - (r₀ + d * r) ^ 2 with hgap
  have hgap0 : 0 < gap := sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  obtain ⟨κ, hκ, hker⟩ := kernel_coercive H he hψ (fun l => (hψb l).1) hc hsym ((1 + d) * r + 1)
    (by nlinarith)
  have hcl' : ∀ h ∈ Ioo 0 (min 1 (gap / (2 * S) ^ 2)),
      (r₀ + d * r) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + d) * r - η) ^ 2 := fun h hh => by
    have h2 := hh.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  refine ⟨2 * S, ψ, min 1 (gap / (2 * S) ^ 2), κ, by positivity, min_le_left _ _, hκ, hψ,
    hψb, hψ0, hcl', fun h hh F hFm ⟨m, hm⟩ hF φ hφ hφc => ?_⟩
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hcl := hcl' h hh
  rw [capForm_eq_kernel hR hrR hx hd hr₀ hρ hcl hh0 hψ (fun l => (hψb l).1) (fun l => (hψb l).2)
    hψ0 hF hFm hm]
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have huz : ∀ p, (1 + d) * r + 1 < ‖p‖ → capU x₀ d ((1 + d) * r - η) h F p = 0 := fun p hp => by
    rw [capU, hF _ fun hc => ?_, mul_zero]
    have h3 := norm_add_le (p - d • x₀) (d • x₀)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hd, hx] at h3
    linarith [hc.1]
  have key := hker h hh0 hh1 (capU x₀ d ((1 + d) * r - η) h F)
    (by unfold capU; fun_prop)
    ⟨Real.exp ((((1 + d) * r + 1) ^ 2 - ((1 + d) * r - η) ^ 2) / 2 / h) * m, fun p => by
      by_cases hp : (1 + d) * r + 1 < ‖p‖
      · rw [huz p hp, abs_zero]; positivity
      · rw [capU, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h4 := pow_le_pow_left₀ (norm_nonneg p) (not_lt.1 hp) 2
        gcongr
        exact hm _⟩ huz
    (fun p => φ (p - d • x₀)) (hφ.comp (contDiff_id.sub contDiff_const))
    (hφc.comp_homeomorph (Homeomorph.subRight (d • x₀)))
  have hd1 : ∀ p, fderiv ℝ (fun p => φ (p - d • x₀)) p = fderiv ℝ φ (p - d • x₀) :=
    fun p => fderiv_comp_sub _
  simp only [hd1, capU] at key
  rw [integral_sub_right_eq_self (fun p => φ p ^ 2) (d • x₀),
    integral_sub_right_eq_self (fun p => ‖fderiv ℝ φ p‖ ^ 2) (d • x₀)] at key
  have hI : ∫ p : E3, Real.exp ((‖p‖ ^ 2 - ((1 + d) * r - η) ^ 2) / 2 / h) * F (p - d • x₀) *
      φ (p - d • x₀) = ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z := by
    rw [← integral_sub_right_eq_self
      (fun z => Real.exp (capDepth x₀ d r η z / h) * F z * φ z) (d • x₀)]
    simp only [sub_add_cancel, capDepth]
  rw [hI] at key
  have h5 := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hh0.le)
  calc _ = h⁻¹ * (κ * h ^ 4 * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2) := by
        field_simp
    _ ≤ _ := h5
    _ = _ := by simp only [capU]; ring


theorem norm_le_of_mem_lensCap {z : E3} (hz : z ∈ lensCap x₀ d r η) : ‖z‖ ≤ r := hz.1

/-- The line integral `∫ F(z + t w) dt` of a function vanishing off the ball of radius `r`. -/
theorem abs_lineInt_le {F : E3 → ℝ} {m : ℝ} (hm : ∀ y, |F y| ≤ m) (hF : ∀ y, r < ‖y‖ → F y = 0)
    {z : E3} (hz : ‖z‖ ≤ r) {w : E3} (hw : ‖w‖ = 1) :
    |∫ t : ℝ, F (z + t • w)| ≤ m * (4 * r) := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hs : ∫ t : ℝ, F (z + t • w) = ∫ t in Icc (-(2 * r)) (2 * r), F (z + t • w) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hF _ ?_).symm
    have h1 : 2 * r < |t| := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    have h2 := norm_sub_norm_le (t • w) (-z)
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at h2
    linarith
  rw [hs, ← Real.norm_eq_abs]
  have h3 := norm_setIntegral_le_of_norm_le_const (s := Icc (-(2 * r)) (2 * r))
    (f := fun t => F (z + t • w)) (C := m) (measure_Icc_lt_top (μ := volume)) fun t _ => by
      rw [Real.norm_eq_abs]; exact hm _
  rw [Real.volume_real_Icc_of_le (by linarith)] at h3
  linarith

/-- `∫_w W ∫ F(z + t w) dt`, the flat launch integral. -/
noncomputable def flatInt (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (F : E3 → ℝ) (z : E3) : ℝ :=
  ∫ w : Dir, W h z w * (∫ t : ℝ, F (z + t • (w : E3))) ∂(volume : Measure E3).toSphere

theorem measurable_lineInt {F : E3 → ℝ} (hFm : Measurable F) :
    StronglyMeasurable fun p : E3 × Dir => ∫ t : ℝ, F (p.1 + t • (p.2 : E3)) := by
  have : Measurable fun q : (E3 × Dir) × ℝ => F (q.1.1 + q.2 • (q.1.2 : E3)) :=
    hFm.comp (by fun_prop)
  exact this.stronglyMeasurable.integral_prod_right


variable {S h : ℝ} {ψ : ℝ → ℝ}

/-- On the cap, the curved launch integrand is the flat one, pointwise in the launch. -/
theorem integrand_eq (hR : 0 < R) (hrR : r < R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀)
    (hρ : 0 ≤ (1 + d) * r - η) (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2)
    (hh : 0 < h) (hS : ∀ l, S ≤ |l| → ψ l = 0) {G : E3 → ℝ} (hG : ∀ y, r < ‖y‖ → G y = 0)
    {z : E3} (hz : z ∈ lensCap x₀ d r η) (w : Dir) :
    capWeight ψ x₀ d h z w * chordIntegral euclidG euclidDg r₀ R G z (launch euclidG z w) =
      capWeight ψ x₀ d h z w * ∫ t : ℝ, G (z + t • (w : E3)) := by
  have hw : ‖(w : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  by_cases h0 : capWeight ψ x₀ d h z w = 0
  · simp [h0]
  have hs := capWeight_support hh hS h0
  rw [launch_euclid z hw] at hs ⊢
  have hzR : ‖z‖ < R := lt_of_le_of_lt hz.1 hrR
  have hGR : ∀ y : E3, R < ‖y‖ → G y = 0 := fun y hy => hG y (by linarith)
  rw [chordIntegral_euclid_of_lt hR hzR hw (le_norm_add_smul hx hd hr₀ hρ hcl hz hw hs) hGR]

theorem measurable_capWeight (hψ : Continuous ψ) :
    Measurable fun p : E3 × Dir => capWeight ψ x₀ d h p.1 p.2 := by
  unfold capWeight
  exact (measurable_gaussCut hψ).comp (by fun_prop)

theorem abs_flatInt_le (hψb : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) {F : E3 → ℝ} {m : ℝ}
    (hm : ∀ y, |F y| ≤ m) (hF : ∀ y, r < ‖y‖ → F y = 0) {z : E3} (hz : ‖z‖ ≤ r) :
    |flatInt (fun h => capWeight ψ x₀ d h) h F z| ≤
      m * (4 * r) * (volume : Measure E3).toSphere.real univ := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_gaussCut_le (fun l => (hψb l).1) (fun l => (hψb l).2)
    (inner ℝ (z + d • x₀) (w : E3) / √h)
  have h2 := abs_lineInt_le hm hF hz (mem_sphere_zero_iff_norm.1 w.2)
  calc |capWeight ψ x₀ d h z w| * |∫ t : ℝ, F (z + t • (w : E3))| ≤ 1 * (m * (4 * r)) :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = m * (4 * r) := one_mul _

theorem integrable_inner (hψ : Continuous ψ) (hψb : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) {F : E3 → ℝ}
    (hFm : Measurable F) {m : ℝ} (hm : ∀ y, |F y| ≤ m) (hF : ∀ y, r < ‖y‖ → F y = 0) {z : E3}
    (hz : ‖z‖ ≤ r) :
    Integrable (fun w : Dir => capWeight ψ x₀ d h z w * ∫ t : ℝ, F (z + t • (w : E3)))
      (volume : Measure E3).toSphere := by
  refine Integrable.of_bound (C := m * (4 * r)) ?_ (Eventually.of_forall fun w => ?_)
  · have h1 : Measurable fun w : Dir => capWeight ψ x₀ d h z w :=
      (measurable_gaussCut hψ).comp (by fun_prop)
    have hu : Measurable fun q : Dir × ℝ => F (z + q.2 • (q.1 : E3)) := hFm.comp (by fun_prop)
    have h2 : StronglyMeasurable fun w : Dir => ∫ t : ℝ, F (z + t • (w : E3)) :=
      hu.stronglyMeasurable.integral_prod_right
    exact (h1.stronglyMeasurable.mul h2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_gaussCut_le (fun l => (hψb l).1) (fun l => (hψb l).2)
      (inner ℝ (z + d • x₀) (w : E3) / √h)
    have h2 := abs_lineInt_le hm hF hz (mem_sphere_zero_iff_norm.1 w.2)
    calc |capWeight ψ x₀ d h z w| * |∫ t : ℝ, F (z + t • (w : E3))| ≤ 1 * (m * (4 * r)) :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = m * (4 * r) := one_mul _


variable (hR : 0 < R) (hrR : r < R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀)
    (hρ : 0 ≤ (1 + d) * r - η) (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2)
    (hh : 0 < h) (hS : ∀ l, S ≤ |l| → ψ l = 0) (hψ : Continuous ψ)
    (hψb : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1)
include hR hrR hx hd hr₀ hρ hcl hh hS hψ hψb

theorem integrable_inner' {G : E3 → ℝ} (hGm : Measurable G) {m : ℝ} (hm : ∀ y, |G y| ≤ m)
    (hG : ∀ y, r < ‖y‖ → G y = 0) {z : E3} (hz : z ∈ lensCap x₀ d r η) :
    Integrable (fun w : Dir => capWeight ψ x₀ d h z w *
      chordIntegral euclidG euclidDg r₀ R G z (launch euclidG z w))
      (volume : Measure E3).toSphere :=
  (integrable_inner hψ hψb hGm hm hG hz.1).congr (Eventually.of_forall fun w =>
    (integrand_eq hR hrR hx hd hr₀ hρ hcl hh hS hG hz w).symm)

omit hψ hψb in
theorem launchInt_eq {G : E3 → ℝ} (hG : ∀ y, r < ‖y‖ → G y = 0) {z : E3}
    (hz : z ∈ lensCap x₀ d r η) :
    launchInt euclidG euclidDg r₀ R (fun h => capWeight ψ x₀ d h) h G z =
      flatInt (fun h => capWeight ψ x₀ d h) h G z :=
  integral_congr_ae (Eventually.of_forall fun w =>
    integrand_eq hR hrR hx hd hr₀ hρ hcl hh hS hG hz w)

theorem integrable_outer {F G : E3 → ℝ} (hFm : Measurable F) {m : ℝ} (hm : ∀ y, |F y| ≤ m)
    (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) (hGm : Measurable G) {m' : ℝ}
    (hm' : ∀ y, |G y| ≤ m') (hG : ∀ y, r < ‖y‖ → G y = 0) :
    Integrable fun z => Real.exp (2 * capDepth x₀ d r η z / h) * F z *
      launchInt euclidG euclidDg r₀ R (fun h => capWeight ψ x₀ d h) h G z := by
  have he : ∀ z, Real.exp (2 * capDepth x₀ d r η z / h) * F z *
      launchInt euclidG euclidDg r₀ R (fun h => capWeight ψ x₀ d h) h G z =
      Real.exp (2 * capDepth x₀ d r η z / h) * F z *
        flatInt (fun h => capWeight ψ x₀ d h) h G z := fun z => by
    by_cases hz : z ∈ lensCap x₀ d r η
    · rw [launchInt_eq hR hrR hx hd hr₀ hρ hcl hh hS hG hz]
    · simp [hF z hz]
  simp_rw [he]
  set K := Real.exp (((1 + d) * r) ^ 2 / h) * m * (m' * (4 * r) *
    (volume : Measure E3).toSphere.real univ)
  have hInd : Integrable ((Metric.closedBall (0 : E3) r).indicator fun _ => K) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall (0 : E3) r).measure_lt_top.ne)
  refine hInd.mono' ?_ (Eventually.of_forall fun z => ?_)
  · have hW : Measurable fun p : E3 × Dir => capWeight ψ x₀ d h p.1 p.2 :=
      measurable_capWeight hψ
    have hfl : StronglyMeasurable fun z => flatInt (fun h => capWeight ψ x₀ d h) h G z :=
      (hW.stronglyMeasurable.mul (measurable_lineInt hGm)).integral_prod_right'
    have hE : Measurable fun z => Real.exp (2 * capDepth x₀ d r η z / h) := by
      unfold capDepth; fun_prop
    exact ((hE.mul hFm).stronglyMeasurable.mul hfl).aestronglyMeasurable
  · by_cases hz : z ∈ lensCap x₀ d r η
    · have hzb : z ∈ Metric.closedBall (0 : E3) r := mem_closedBall_zero_iff.2 hz.1
      rw [Set.indicator_of_mem hzb, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hr : 0 ≤ r := hx ▸ norm_nonneg _
      have h1 : Real.exp (2 * capDepth x₀ d r η z / h) ≤ Real.exp (((1 + d) * r) ^ 2 / h) := by
        refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hh.le)
        have h3 : ‖z + d • x₀‖ ≤ (1 + d) * r := by
          calc ‖z + d • x₀‖ ≤ ‖z‖ + ‖d • x₀‖ := norm_add_le _ _
            _ ≤ r + d * r := by rw [norm_smul, Real.norm_of_nonneg hd, hx]; linarith [hz.1]
            _ = (1 + d) * r := by ring
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        unfold capDepth; nlinarith [sq_nonneg ((1 + d) * r - η)]
      have h2 := abs_flatInt_le (x₀ := x₀) (d := d) (h := h) hψb hm' hG hz.1
      have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
      calc Real.exp (2 * capDepth x₀ d r η z / h) * |F z| *
            |flatInt (fun h => capWeight ψ x₀ d h) h G z|
          ≤ Real.exp (((1 + d) * r) ^ 2 / h) * m *
            (m' * (4 * r) * (volume : Measure E3).toSphere.real univ) := by
            gcongr
            · exact hm z
      _ = K := rfl
    · simp only [hF z hz, mul_zero, zero_mul, norm_zero]
      have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
      have hm0' : 0 ≤ m' := (abs_nonneg _).trans (hm' 0)
      have hr : 0 ≤ r := hx ▸ norm_nonneg _
      have hK : 0 ≤ K := mul_nonneg (mul_nonneg (Real.exp_pos _).le hm0)
        (mul_nonneg (mul_nonneg hm0' (by linarith)) measureReal_nonneg)
      exact Set.indicator_nonneg (fun _ _ => hK) z


omit hR hrR hx hd hr₀ hρ hcl hh hS hψ hψb in
theorem chordIntegral_zero_fn
    (g : MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.Form3D)
    (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (z v : E3) :
    chordIntegral g Dg r₀ R (fun _ => 0) z v = 0 := by
  rw [chordIntegral]
  split_ifs with hex
  · obtain ⟨γ, γ', γ'', a, b, -, -, -, -, -, -, -, hI⟩ := hex.choose_spec
    rw [hI]; simp
  · rfl


omit hR hrR hx hd hr₀ hρ hcl hh hS hψ hψb in
theorem vanish_of_capFn {F : E3 → ℝ} (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) :
    ∀ y, r < ‖y‖ → F y = 0 := fun y hy => hF y fun hc => absurd hc.1 (not_le.2 hy)

omit hR hrR hx hd hr₀ hρ hcl hh hS hψ hψb in
/-- A test function with `∫ φ² > 0`. -/
theorem exists_test_pos : ∃ φ : E3 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    0 < (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  have hi := integrable_test (φ := b) b.contDiff b.hasCompactSupport
  have h1 : 0 < ∫ z, (b z) ^ 2 := by
    have hc : Continuous fun z => (b z) ^ 2 := b.continuous.pow 2
    rw [integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) hi.1]
    have : Metric.ball (0 : E3) 1 ⊆ Function.support fun z => (b z) ^ 2 := fun z hz => by
      simp only [Function.mem_support]
      rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]; norm_num
    exact (Metric.measure_ball_pos volume (0 : E3) one_pos).trans_le (measure_mono this)
  have h2 : 0 ≤ ∫ z, ‖fderiv ℝ b z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith

end Ctl

open Ctl in
/-- **Non-vacuity**: `lensCapCoercivity_of_boxes` applies to the Euclidean metric, with one box
(`χ = 1`), `N = h⁻³ Q`, defect `0`, `Cov = 1`, and the duality from `kernel_coercive`
(`FlatCapCoercivity3D`, #1589). Every hypothesis, `PatchIntegrable` included, is discharged. -/
theorem headline_nonvacuous {r₀ R r d η : ℝ} {x₀ : E3} (hR : 0 < R) (hrR : r < R)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hη : r₀ < r - η) :
    LensCapCoercivity euclidG euclidDg r₀ R x₀ d r η := by
  obtain ⟨S, ψ, h₀, κ, hh₀, hh₀1, hκ, hψ, hψb, hS, hcl, hcoer⟩ :=
    flat_coercive hR hrR.le hx hd hr₀ hη
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hρ : 0 ≤ (1 + d) * r - η := by nlinarith [mul_nonneg hd hr]
  obtain ⟨φ₀, hφ₀, hφ₀c, hP₀⟩ := exists_test_pos
  set Q := fun h F => capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F
  have hQ0 : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F → 0 ≤ Q h F := by
    intro h hh F ⟨hFm, hFb, hF0⟩
    have := hcoer h hh F hFm hFb hF0 φ₀ hφ₀ hφ₀c
    have h1 : 0 ≤ κ * h ^ 3 * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ₀ z) ^ 2 := by
      have := hh.1; positivity
    exact nonneg_of_mul_nonneg_right (h1.trans this) hP₀
  refine lensCapCoercivity_of_boxes (K := 0) hR one_pos one_pos le_rfl le_rfl (by norm_num)
    (collarMetricBounds_euclid r₀ R) (derivLipschitz_euclid R) (S := S) (B := 1) hh₀
    (W := fun h => capWeight ψ x₀ d h)
    (fun h z w => abs_gaussCut_le (fun l => (hψb l).1) (fun l => (hψb l).2) _)
    (fun h hh z _ w hw => capWeight_support hh.1 hS hw) (ι := Unit) (fun _ => {()})
    (fun _ _ _ => 1) (fun _ _ => measurable_const) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun h F => (h ^ 3)⁻¹ * Q h F) (c := 1) (Cov := 1) (ε := 0) (cd := κ) (k := 3) one_pos
    one_pos hκ (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · intro h hh F hF
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg hh.1.le 3)) (hQ0 h hh F hF)
  · intro h hh F hF j _
    simp only [one_mul]; exact le_rfl
  · intro h hh F hF
    have hD : capDefect euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h {()}
        (fun _ _ => 1) F = 0 := by
      unfold capDefect launchInt
      simp [chordIntegral_zero_fn]
    rw [hD]; simp
  · intro h hh F hF
    simp only [Finset.sum_singleton, one_mul]; exact le_rfl
  · intro h hh F hF φ hφ hφc
    have h1 := hcoer h hh F hF.1 hF.2.1 hF.2.2 φ hφ hφc
    have hP : 0 ≤ (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 :=
      add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    have hh1 : h ≤ 1 := hh.2.le.trans hh₀1
    have hinv : 1 ≤ (h ^ 3)⁻¹ := one_le_inv₀ (pow_pos hh.1 3) |>.2 (pow_le_one₀ hh.1.le hh1)
    refine h1.trans ?_
    have := hQ0 h hh F hF
    calc ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) * Q h F
        = ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) * (1 * Q h F) := by rw [one_mul]
      _ ≤ ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) * ((h ^ 3)⁻¹ * Q h F) := by gcongr
  · intro h hh F ⟨hFm, ⟨m, hm⟩, hF0⟩
    have hcl' := hcl h hh
    have hv := vanish_of_capFn hF0
    have hz : ∀ z, F z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
      by_contra hc; exact hz (hF0 z hc)
    have hm1 : ∀ y, |1 * F y| ≤ m := fun y => by rw [one_mul]; exact hm y
    have hv1 : ∀ y, r < ‖y‖ → 1 * F y = 0 := fun y hy => by rw [hv y hy, mul_zero]
    refine ⟨fun z hFz j _ => ?_, fun z hFz => ?_, fun z hFz => ?_, fun j _ => ?_, ?_, ?_⟩
    · exact integrable_inner' hR hrR hx hd hr₀ hρ hcl' hh.1 hS hψ hψb
        (measurable_const.mul hFm) hm1 hv1 (hz z hFz)
    · exact integrable_inner' hR hrR hx hd hr₀ hρ hcl' hh.1 hS hψ hψb hFm hm hv (hz z hFz)
    · simp only [Finset.sum_singleton, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, chordIntegral_zero_fn, mul_zero]
      exact integrable_zero _ _ _
    · simpa using integrable_outer hR hrR hx hd hr₀ hρ hcl' hh.1 hS hψ hψb hFm hm hF0 hFm hm hv
    · exact integrable_outer hR hrR hx hd hr₀ hρ hcl' hh.1 hS hψ hψb hFm hm hF0 hFm hm hv
    · simp only [Finset.sum_singleton, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
      simpa using integrable_outer hR hrR hx hd hr₀ hρ hcl' hh.1 hS hψ hψb hFm hm hF0
        (G := fun _ => 0) measurable_const (m' := 0) (by simp) (fun _ _ => rfl)

/--
info: '_private.MathlibExtTest.Analysis.Scattering.GlobalCapBoxPatching3D.0.headline_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms headline_nonvacuous
