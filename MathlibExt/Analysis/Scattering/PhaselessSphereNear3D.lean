/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSphereFlux3D

/-!
# Phaseless sphere step: the flux vanishes when the field vanishes on a sphere

If the exterior field `v = helmholtzVolumeRaw k η u` vanishes on the sphere `‖x‖ = Rs`
(`Rs > R`), then the radial flux integral `∫ fluxDensity · P'(‖x‖)/‖x‖` is zero for every
`C¹` profile `P` that is `0` below `Rs` and `1` far out. The proof squeezes the transition
layer of the profile onto the sphere: on a shell of width `ε` the field is `O(ε)` (mean value
theorem from the sphere), the profile's derivative is `O(1/ε)`, and the shell's volume is
`O(ε)`; the flux integral does not depend on the profile (`flux_radial_eq`), so it is `O(ε)`
for every `ε`, hence zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set ContinuousLinearMap
open scoped RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

theorem deriv_smoothTransition_eq_zero {s : ℝ} (hs : s < 0 ∨ 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  rcases hs with hs | hs
  · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]
  · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]

theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |deriv Real.smoothTransition s| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hC s hs).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero]
    · simp
    · simp only [mem_Icc, not_and_or, not_le] at hs
      exact hs

/-- The transition profile `t ↦ smoothTransition ((t - c)/ε)`. -/
def stProfile (c ε : ℝ) (t : ℝ) : ℝ := Real.smoothTransition ((t - c) / ε)

theorem contDiff_stProfile (c ε : ℝ) : ContDiff ℝ 1 (stProfile c ε) :=
  (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const ε)

theorem deriv_stProfile (c ε t : ℝ) :
    deriv (stProfile c ε) t = deriv Real.smoothTransition ((t - c) / ε) / ε := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((t - c) / ε))
      ((t - c) / ε) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t - c) / ε) (1 / ε) t :=
    ((hasDerivAt_id t).sub_const c).div_const ε
  have := hd.comp t h2
  rw [show stProfile c ε = Real.smoothTransition ∘ fun t : ℝ => (t - c) / ε from rfl,
    this.deriv]
  ring

theorem stProfile_eq_zero {c ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ≤ c) : stProfile c ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem stProfile_eq_one {c ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : c + ε ≤ t) :
    stProfile c ε t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)

/-- Volume of a closed ball in `R3`, as a real number. -/
theorem volume_real_closedBall (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure R3).real (closedBall (0 : R3) r) =
      r ^ 3 * (volume : Measure R3).real (ball (0 : R3) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall _ _ hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem volume_real_ball (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure R3).real (ball (0 : R3) r) =
      r ^ 3 * (volume : Measure R3).real (ball (0 : R3) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball _ _ hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The shell `c ≤ ‖x‖ ≤ c + ε` has volume at most `ε (3c² + 3c + 1) V` for `ε ≤ 1`. -/
theorem volume_real_shell_le {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (volume : Measure R3).real {x : R3 | c ≤ ‖x‖ ∧ ‖x‖ ≤ c + ε} ≤
      ε * ((3 * c ^ 2 + 3 * c + 1) * (volume : Measure R3).real (ball (0 : R3) 1)) := by
  have hsplit : closedBall (0 : R3) (c + ε) = {x : R3 | c ≤ ‖x‖ ∧ ‖x‖ ≤ c + ε} ∪ ball 0 c := by
    ext x
    simp only [mem_closedBall, dist_zero_right, mem_union, mem_ofPred_eq, mem_ball]
    constructor
    · intro h
      by_cases hx : c ≤ ‖x‖
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge hx)
    · rintro (⟨_, h⟩ | h) <;> linarith
  have hdisj : Disjoint {x : R3 | c ≤ ‖x‖ ∧ ‖x‖ ≤ c + ε} (ball 0 c) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [mem_ofPred_eq, mem_ball, dist_zero_right] at hx hx'
    linarith [hx.1]
  have hfin : (volume : Measure R3) {x : R3 | c ≤ ‖x‖ ∧ ‖x‖ ≤ c + ε} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : R3)) (r := c + ε)).ne
      (measure_mono ?_)
    rw [hsplit]; exact subset_union_left
  have hu := measureReal_union (μ := (volume : Measure R3)) hdisj measurableSet_ball hfin
    measure_ball_lt_top.ne
  rw [← hsplit, volume_real_closedBall _ (by linarith), volume_real_ball _ hc] at hu
  have hV : 0 ≤ (volume : Measure R3).real (ball (0 : R3) 1) := measureReal_nonneg
  have hpoly : (c + ε) ^ 3 - c ^ 3 ≤ ε * (3 * c ^ 2 + 3 * c + 1) := by
    have : (c + ε) ^ 3 - c ^ 3 = ε * (3 * c ^ 2 + 3 * c * ε + ε ^ 2) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hε
    nlinarith
  nlinarith

/-- Mean value bound from the sphere: if `v = 0` on `‖x‖ = Rs`, then
`‖v x‖ ≤ L (‖x‖ - Rs)` for `‖x‖ ≥ Rs`. -/
theorem norm_raw_le_of_sphere (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {Rs : ℝ} (hRs : R < Rs) (hv0 : ∀ x : R3, ‖x‖ = Rs → helmholtzVolumeRaw k η u x = 0)
    {x : R3} (hx : Rs ≤ ‖x‖) :
    ‖helmholtzVolumeRaw k η u x‖ ≤
      k ^ 2 * ((4 * Real.pi * (Rs - R))⁻¹ * (|k| + (Rs - R)⁻¹) *
        ∫ y in X, ‖(η : L2R 3) y * u y‖) * (‖x‖ - Rs) := by
  have hRs0 : 0 < Rs := hR.trans hRs
  have hx0 : 0 < ‖x‖ := hRs0.trans_le hx
  set y : R3 := (Rs / ‖x‖) • x with hy
  have hyn : ‖y‖ = Rs := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hRs0 hx0), div_mul_cancel₀ _ hx0.ne']
  have hseg : ∀ z ∈ segment ℝ y x, Rs ≤ ‖z‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rw [hy, smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have : (a * (Rs / ‖x‖) + b) * ‖x‖ = a * Rs + b * ‖x‖ := by field_simp
    rw [this]; nlinarith
  have hmv := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le
    (f := helmholtzVolumeRaw k η u)
    (fun z hz => (hasFDerivAt_raw_exterior k hR hXsub η u
      (hRs.trans_le (hseg z hz))).differentiableAt)
    (fun z hz => norm_fderiv_raw_le k hR hXsub η u (sub_pos.2 hRs)
      (by have := hseg z hz; linarith))
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  rw [hv0 y hyn, sub_zero] at hmv
  have hxy : ‖x - y‖ = ‖x‖ - Rs := by
    rw [hy, show x - (Rs / ‖x‖) • x = (1 - Rs / ‖x‖) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg, sub_mul, one_mul, div_mul_cancel₀ _ hx0.ne']
    rw [sub_nonneg, div_le_one hx0]; exact hx
  rwa [hxy] at hmv

/-- **Sphere step, near half.** If the exterior field vanishes on the sphere `‖x‖ = Rs`, the
radial flux integral is zero for every admissible profile. -/
theorem flux_eq_zero_of_sphere (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {Rs : ℝ} (hRs : R < Rs) (hv0 : ∀ x : R3, ‖x‖ = Rs → helmholtzVolumeRaw k η u x = 0)
    {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) {B : ℝ} (hP0 : ∀ t ≤ Rs, P t = 0)
    (hP1 : ∀ t, B ≤ t → P t = 1) :
    ∫ x, fluxDensity k η u x * (deriv P ‖x‖ / ‖x‖) = 0 := by
  have hRs0 : 0 < Rs := hR.trans hRs
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  set L : ℝ := k ^ 2 * ((4 * Real.pi * (Rs - R))⁻¹ * (|k| + (Rs - R)⁻¹) *
    ∫ y in X, ‖(η : L2R 3) y * u y‖) with hLdef
  have hA0 : 0 ≤ ∫ y in X, ‖(η : L2R 3) y * u y‖ := integral_nonneg fun _ => norm_nonneg _
  have hδ : 0 < Rs - R := sub_pos.2 hRs
  have hL0 : 0 ≤ L := by positivity
  set V : ℝ := (volume : Measure R3).real (ball (0 : R3) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set J := ∫ x, fluxDensity k η u x * (deriv P ‖x‖ / ‖x‖)
  set K : ℝ := L * L * M * ((3 * Rs ^ 2 + 3 * Rs + 1) * V)
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |J| ≤ K * ε := by
    intro ε hε hε1
    have hJ : J = ∫ x, fluxDensity k η u x * (deriv (stProfile Rs ε) ‖x‖ / ‖x‖) :=
      flux_radial_eq k hR hXsub η u hP (contDiff_stProfile Rs ε) (B := max B (Rs + 1)) hRs hP0
        (fun t ht => stProfile_eq_zero hε ht)
        (fun t ht => hP1 t (le_trans (le_max_left _ _) ht))
        (fun t ht => stProfile_eq_one hε (by linarith [le_max_right B (Rs + 1)]))
    set S : Set R3 := {x : R3 | Rs ≤ ‖x‖ ∧ ‖x‖ ≤ Rs + ε} with hS
    have hSm : MeasurableSet S :=
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).measurableSet
    have hbound : ∀ x, ‖fluxDensity k η u x * (deriv (stProfile Rs ε) ‖x‖ / ‖x‖)‖ ≤
        S.indicator (fun _ => L * L * M) x := by
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have hx0 : 0 < ‖x‖ := hRs0.trans_le hx.1
        have hvx := norm_raw_le_of_sphere k hR hXsub η u hRs hv0 hx.1
        have hD : ‖fderiv ℝ (helmholtzVolumeRaw k η u) x x‖ ≤ L * ‖x‖ :=
          ((fderiv ℝ _ x).le_opNorm x).trans (mul_le_mul_of_nonneg_right
            (norm_fderiv_raw_le k hR hXsub η u hδ (by linarith [hx.1])) (norm_nonneg _))
        have hflux : |fluxDensity k η u x| ≤ (L * ε) * (L * ‖x‖) := by
          unfold fluxDensity
          refine (Complex.abs_im_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hvx.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL0)) hD
            (norm_nonneg _) (by positivity)
        have hP' : |deriv (stProfile Rs ε) ‖x‖| ≤ M / ε := by
          rw [deriv_stProfile, abs_div, abs_of_pos hε]
          exact div_le_div_of_nonneg_right (hM _) hε.le
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hx0]
        calc |fluxDensity k η u x| * (|deriv (stProfile Rs ε) ‖x‖| / ‖x‖)
            ≤ (L * ε * (L * ‖x‖)) * ((M / ε) / ‖x‖) := by gcongr
          _ = L * L * M := by field_simp
      · rw [indicator_of_notMem hx]
        have : deriv (stProfile Rs ε) ‖x‖ = 0 := by
          rw [deriv_stProfile, deriv_smoothTransition_eq_zero, zero_div]
          simp only [hS, mem_ofPred_eq, not_and_or, not_le] at hx
          rcases hx with h | h
          · left; exact div_neg_of_neg_of_pos (by linarith) hε
          · right; rw [lt_div_iff₀ hε]; linarith
        simp [this]
    have hint : Integrable (S.indicator fun _ : R3 => L * L * M) := by
      refine (integrable_indicator_iff hSm).2 (integrableOn_const ?_)
      refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : R3)) (r := Rs + ε)).ne
        (measure_mono ?_)
      intro x hx
      simp only [hS, mem_ofPred_eq] at hx
      simpa [mem_closedBall, dist_zero_right] using hx.2
    rw [hJ, ← Real.norm_eq_abs]
    calc _ ≤ ∫ x, S.indicator (fun _ => L * L * M) x :=
          norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
      _ = (volume : Measure R3).real S * (L * L * M) := by
          rw [integral_indicator_const _ hSm, smul_eq_mul]
      _ ≤ ε * ((3 * Rs ^ 2 + 3 * Rs + 1) * V) * (L * L * M) :=
          mul_le_mul_of_nonneg_right (volume_real_shell_le hRs0.le hε.le hε1) (by positivity)
      _ = K * ε := by ring
  by_contra hne
  have hJpos : 0 < |J| := abs_pos.2 hne
  set ε := min 1 (|J| / (2 * (K + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have h1 := key ε hε (min_le_left _ _)
  have h2 : ε ≤ |J| / (2 * (K + 1)) := min_le_right _ _
  have h3 : K * ε ≤ |J| / 2 := by
    calc K * ε ≤ (K + 1) * ε := by nlinarith
      _ ≤ (K + 1) * (|J| / (2 * (K + 1))) := by gcongr
      _ = |J| / 2 := by field_simp
  linarith

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
