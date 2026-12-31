/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D

/-!
# Curved-Metric 3D Herglotz Outer-Shell Geodesic X-Ray & Randers–Finsler Rigidity

Proves **arbitrary-amplitude (non-near-flat) 3D curved-metric local outer-shell layer-stripping
rigidity** above an arbitrary unprobed interior core `Metric.closedBall 0 r₀` (`0 < r₀ < R`)
on any `C²` simple Herglotz radial ball `(B_R, g₀ = n(‖x‖)² |dx|²) ⊂ ℝ³`:

Using ONLY short length-minimizing geodesics `c` between two points of `Metric.sphere 0 R`
(boundary data) staying strictly inside the outer shell
`{r₀ < ‖x‖ ≤ R}` (equivalently `∀ t ∈ Icc 0 1, r₀ < ‖c.γ t‖` — ZERO rays entering the interior
core `Metric.closedBall 0 r₀`!):

1. **Unified outer-shell minimizing Clairaut ray** (`exists_minimizing_clairaut_outerShell_curve`):
   for every ray parameter `p ∈ (0, ρ(R))` with turning radius `r_p = turn n R p`, builds a
   minimizing `C¹` Clairaut geodesic staying in `{r_p ≤ ‖x‖ ≤ R}` with exact outer-shell polar
   integral formulas for both scalar `I₀ f` and 1-form `I₁ A` (for fields continuous ONLY on
   `Metric.closedBall 0 R \ Metric.ball 0 r₀`).
2. **Outer-shell scalar X-ray rigidity** (`curved_herglotz_outerShell_xray_injectivity_3D`):
   for any `f : ℝ³ → ℝ` continuous ONLY on `Metric.closedBall 0 R \ Metric.ball 0 r₀` (arbitrary
   and possibly discontinuous inside `Metric.ball 0 r₀`), `I₀ f(c) = 0` on outer-shell minimizing
   curves forces `f ≡ 0` on `Metric.closedBall 0 R \ Metric.ball 0 r₀`.
3. **Outer-shell 1-form X-ray rigidity & causal radial-tail potential**
   (`outerShellPotential`, `outerShellPotential_hasFDerivAt`,
   `curved_herglotz_outerShell_oneForm_xray_rigidity_3D`): `I₁ A(c) = 0` on outer-shell minimizing
   curves forces tangential boundary vanishing `A_tan|_{S²_R} = 0`, symmetric Jacobian `curl A = 0`
   on `Metric.closedBall 0 R \ Metric.ball 0 r₀`, and exact gradient recovery `A = ∇φ` on
   `Metric.ball 0 R \ Metric.closedBall 0 r₀` via the strictly causal radial-tail potential
   `φ(x) = -∫_{‖x‖}^R ⟨A(s ω), ω⟩ ds` (`φ|_{S²_R} = 0`, never evaluating `A` inside `B_{r₀}`!).
4. **Outer-shell symmetric 2-tensor & nonlinear Randers–Finsler rigidity**
   (`curved_herglotz_outerShell_sym2Tensor_xray_rigidity_3D`,
   `curved_herglotz_outerShell_nonlinear_randers_rigidity_3D`): first-order stationarity of the
   nonlinear asymmetric Randers–Finsler length `ε ↦ randersLen n h A ε c.γ c.γ'` along outer-shell
   minimizing curves avoiding `Metric.closedBall 0 r₀` simultaneously forces `h = L_v g₀` on
   `Metric.closedBall 0 R \ Metric.ball 0 r₀` (`v ∈ C¹`, `v|_{S²_R} = 0`) AND `A = ∇φ` on
   `Metric.ball 0 R \ Metric.closedBall 0 r₀` (`φ ∈ C¹`, `φ|_{S²_R} = 0`, `curl A = 0`).
5. **Exact interior-cloaking sharpness converse & strongly curved witness**
   (`outerShell_interior_cloaking_converse`,
   `quadIndex_outerShell_nonlinear_randers_rigidity_3D_example`): any `(f, h, A)` supported inside
   `Metric.ball 0 r₀` is completely invisible (even nonlinearly for all `ε ∈ ℝ`) to all outer-shell
   curves avoiding `Metric.closedBall 0 r₀`, proving the recovered shell `{r₀ ≤ ‖x‖ ≤ R}` is sharp;
   instantiated on the strongly curved metric `n(r) = 1 + 10 r²` (`quadIndex 1 10`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Unified Outer-Shell Minimizing Clairaut Geodesic -/

omit [CompleteSpace V] in
/-- Orientation reversal preserves strict containment outside `Metric.closedBall 0 r₀`. -/
theorem reverseCurve_outerShell {R r₀ : ℝ} {x y : V} {c : AdmissibleRadialCurve R x y}
    (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) :
    ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖(reverseCurve c).γ t‖ := fun t ht =>
  hAvoid (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

omit [CompleteSpace V] in
private lemma orthonormal_rot_frame {v₁ v₂ : V} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hv₁₂ : inner ℝ v₁ v₂ = 0) (φ : ℝ) :
    ‖Real.cos φ • v₁ + Real.sin φ • v₂‖ = 1 ∧
      ‖(-Real.sin φ) • v₁ + Real.cos φ • v₂‖ = 1 ∧
      inner ℝ (Real.cos φ • v₁ + Real.sin φ • v₂) ((-Real.sin φ) • v₁ + Real.cos φ • v₂) = 0 := by
  have hv₂₁ : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, hv₁₂]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖Real.cos φ • v₁ + Real.sin φ • v₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hv₁, hv₂, hv₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  · have hsq : ‖(-Real.sin φ) • v₁ + Real.cos φ • v₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hv₁, hv₂, hv₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  · rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv₁, hv₂, hv₁₂, hv₂₁]
    simp only [conj_trivial]; ring

/-- **Unified outer-shell minimizing Clairaut geodesic:** for any `p ∈ (0, ρ(R))` with turning
radius `r_p = turn n R p` and orthonormal `(u₁, u₂)`, constructs an explicit minimizing `C¹`
Clairaut geodesic `c` staying in `{r_p ≤ ‖x‖ ≤ R}` (`c.γ t ∈ Metric.ball 0 R` for `t ∈ (0, 1)`)
with exact polar integral formulas for BOTH scalar `I₀ f` and 1-form `I₁ A` for fields continuous
ONLY on any outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀` (`0 < r₀ < r_p`). -/
theorem exists_minimizing_clairaut_outerShell_curve {n ρ' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    let r_p := turn n R p
    let Φ := rayAngle n R p / 2
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
    let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
    ∃ c : AdmissibleRadialCurve R (R • u_dir (-Φ)) (R • u_dir Φ),
      radialLen n c.γ c.γ' = radialBdryDist n R (R • u_dir (-Φ)) (R • u_dir Φ) ∧
      angle (R • u_dir (-Φ)) (R • u_dir Φ) = rayAngle n R p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, r_p ≤ ‖c.γ t‖) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R) ∧
      (∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p → ∀ (f : V → ℝ),
        ContinuousOn f (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
        geodesicXRayIntegral n f c.γ c.γ' =
          ∫ r in Ioo r_p R,
            (f (r • u_dir (ψ r)) + f (r • u_dir (-(ψ r)))) *
              (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) ∧
      (∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p → ∀ (A : V → V),
        ContinuousOn A (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
        oneFormXRayIntegral A c.γ c.γ' =
          ∫ r in Ioo r_p R,
            ((inner ℝ (A (r • u_dir (ψ r))) (u_dir (ψ r)) -
                inner ℝ (A (r • u_dir (-(ψ r)))) (u_dir (-(ψ r)))) +
              f_ψ r *
                (r * inner ℝ (A (r • u_dir (ψ r))) (w_dir (ψ r)) +
                  r * inner ℝ (A (r • u_dir (-(ψ r)))) (w_dir (-(ψ r)))))) := by
  dsimp only
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, -, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦI : Φ ∈ Ioo 0 (π / 2) := ⟨by rw [hΦdef]; linarith, by rw [hΦdef]; linarith⟩
  have hp0 : 0 < p := hp.1
  have hcE := rhoE_continuous hR.le hn
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
  have hu₂₁ : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm, hu₁₂]
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => by
    have hsq : ‖u_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ a : ℝ, ‖w_dir a‖ = 1 := fun a => by
    have hsq : ‖w_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have huw_orth : ∀ a : ℝ, inner ℝ (u_dir a) (w_dir a) = 0 := fun a => by
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
    simp only [conj_trivial]; ring
  set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hfψdef
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s with hψdef
  have hψ_0 : ψ r_p = 0 := intervalIntegral.integral_same
  have hψ_R : ψ R = Φ := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, hΦdef,
      rayAngle, setIntegral_rhoE hR.le hp.1.le (fun r z => 1 / (r * √(z ^ 2 - p ^ 2)))]
    have hmul : (2 * p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        ∫ r in Ioo r_p R, p / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      rw [show 2 * p * (∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) by ring,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    exact hmul.symm
  have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
    refine continuousOn_const.div (continuousOn_id.mul
      (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs
    have hρgt : p < rhoE n R s := by
      rcases le_or_gt s R with hle | hgt
      · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
      · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]; exact hp.2
    exact (mul_pos hs0 (sqrt_pos.2 (by nlinarith [hp.1]))).ne'
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
        (hAi.mono_set (Ioc_subset_Ioc_right hr.2)))
      (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
      (hfψ_cont.continuousAt (Ioi_mem_nhds hr.1))
  have hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r := fun r hr => by
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hsq : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
      rw [rhoE_eq hrI]; exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [hfψdef]; positivity
  have hψ_mono : StrictMonoOn ψ (Icc r_p R) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := f_ψ) (convex_Icc r_p R) hψ_cont
      (fun r hr => by rw [interior_Icc] at hr; exact (hψ_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
      (fun r hr => by rw [interior_Icc] at hr; exact hfψ_pos r ⟨hr.1, hr.2.le⟩)
  obtain ⟨r_rad, hr_mem, hrr_inv, hr_cont, hr_0, hr_Φ, hr_deriv⟩ :=
    exists_clairaut_radial_inv hR hn hρd hρ'c hρ'pos hp hπ
  set g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p with hgraddef
  have hgrad_cont : Continuous g_rad :=
    (continuous_id.mul (((hcE.pow 2).sub continuous_const).sqrt)).div_const p
  have hgrad_0 : g_rad r_p = 0 := by
    simp [hgraddef, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]
  obtain ⟨hRsym'_cont, hRsym_deriv⟩ :=
    clairaut_sym_radius_deriv hΦI.1 hgrad_cont hr_cont hr_0 hgrad_0 hr_deriv
  set x : V := R • u_dir (-Φ)
  set y : V := R • u_dir Φ
  have hx : ‖x‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hy : ‖y‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hang : angle x y = rayAngle n R p := by
    have hcos : inner ℝ x y = R ^ 2 * Real.cos (2 * Φ) := by
      dsimp only [x, y, u_dir]
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
      simp only [conj_trivial, Real.cos_neg, Real.sin_neg]
      have h1 : Real.cos Φ ^ 2 - Real.sin Φ ^ 2 = Real.cos (2 * Φ) := by
        linarith [Real.cos_two_mul Φ, Real.sin_sq_add_cos_sq Φ]
      rw [← h1]; ring
    have hca := cos_angle x y
    rw [hx, hy, hcos] at hca
    have hcos_eq : Real.cos (angle x y) = Real.cos (2 * Φ) := by
      rw [hca]; field_simp [hR.ne']
    have h1 := Real.injOn_cos ⟨angle_nonneg x y, angle_le_pi x y⟩
      ⟨by linarith [hΦI.1], by linarith [hΦI.2]⟩ hcos_eq
    linarith [hΦdef]
  set R_sym : ℝ → ℝ := fun a => r_rad |a|
  set R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  have hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, R_sym a ∈ Icc r_p R := fun a ha =>
    (hr_mem |a| ⟨abs_nonneg a, abs_le.2 ha⟩).1
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht =>
    ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  let γ : ℝ → V := fun t => R_sym (α t) • u_dir (α t)
  let γ' : ℝ → V := fun t => (2 * Φ) • (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t))
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t := by
    intro t ht
    have hα_d : HasDerivWithinAt α (2 * Φ) (Icc 0 1) t := by
      have h1 := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      exact (by convert h1 using 1; ring : HasDerivAt α (2 * Φ) t).hasDerivWithinAt
    have hR_d : HasDerivWithinAt (fun s => R_sym (α s)) (R_sym' (α t) * (2 * Φ)) (Icc 0 1) t :=
      (hRsym_deriv (α t) (hα_mem t ht)).comp t hα_d hα_mem
    have hu_d : HasDerivAt u_dir (w_dir (α t)) (α t) :=
      ((Real.hasDerivAt_cos (α t)).smul_const u₁).add ((Real.hasDerivAt_sin (α t)).smul_const u₂)
    have hu_comp : HasDerivWithinAt (fun s => u_dir (α s)) ((2 * Φ) • w_dir (α t)) (Icc 0 1) t :=
      hu_d.hasDerivWithinAt.scomp t hα_d (mapsTo_univ _ _)
    have hsmul := hR_d.smul hu_comp
    have heq : R_sym (α t) • (2 * Φ) • w_dir (α t) + (R_sym' (α t) * (2 * Φ)) • u_dir (α t) =
        γ' t := by dsimp only [γ']; module
    rwa [heq] at hsmul
  have hγ'_cont : ContinuousOn γ' (Icc 0 1) := by
    have hα_c : ContinuousOn α (Icc 0 1) :=
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
    have hR_c : ContinuousOn (fun t => R_sym (α t)) (Icc 0 1) :=
      (hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩).comp
        hα_c hα_mem
    have hR'_c : ContinuousOn (fun t => R_sym' (α t)) (Icc 0 1) := hRsym'_cont.comp hα_c hα_mem
    have hu_c : ContinuousOn (fun t => u_dir (α t)) (Icc 0 1) :=
      ((Real.continuous_cos.continuousOn.comp hα_c (mapsTo_univ _ _)).smul continuousOn_const).add
        ((Real.continuous_sin.continuousOn.comp hα_c (mapsTo_univ _ _)).smul continuousOn_const)
    have hw_c : ContinuousOn (fun t => w_dir (α t)) (Icc 0 1) :=
      (((Real.continuous_sin.continuousOn.comp hα_c (mapsTo_univ _ _)).neg).smul
        continuousOn_const).add
        ((Real.continuous_cos.continuousOn.comp hα_c (mapsTo_univ _ _)).smul continuousOn_const)
    exact continuousOn_const.smul ((hR'_c.smul hu_c).add (hR_c.smul hw_c))
  have hγ_rad : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = R_sym (α t) := fun t ht => by
    have hr0 : 0 < R_sym (α t) := hrp.1.trans_le (hRsym_mem (α t) (hα_mem t ht)).1
    change ‖R_sym (α t) • u_dir (α t)‖ = R_sym (α t)
    rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
  let c : AdmissibleRadialCurve R x y :=
    { γ := γ
      γ' := γ'
      hasDeriv := hγ_deriv
      cont_deriv := hγ'_cont
      in_ball := fun t ht => by rw [hγ_rad t ht]; exact (hRsym_mem (α t) (hα_mem t ht)).2
      start_eq := by
        change R_sym (α 0) • u_dir (α 0) = R • u_dir (-Φ)
        have h0 : α 0 = -Φ := by simp [α]
        rw [h0]; dsimp only [R_sym]; rw [abs_neg, abs_of_pos hΦI.1, hr_Φ]
      end_eq := by
        change R_sym (α 1) • u_dir (α 1) = R • u_dir Φ
        have h1 : α 1 = Φ := by simp [α]; ring
        rw [h1]; dsimp only [R_sym]; rw [abs_of_pos hΦI.1, hr_Φ] }
  have hge_rp : ∀ t ∈ Icc (0 : ℝ) 1, r_p ≤ ‖c.γ t‖ := fun t ht => by
    change r_p ≤ ‖γ t‖
    rw [hγ_rad t ht]; exact (hRsym_mem (α t) (hα_mem t ht)).1
  have hball : ∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R := fun t ht => by
    have hα_lt : |α t| < Φ := abs_lt.2 ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
    have hrm := hr_mem |α t| ⟨abs_nonneg _, hα_lt.le⟩
    have hr_lt_R : r_rad |α t| < R := by
      rcases eq_or_lt_of_le hrm.1.2 with heq | hlt
      · exfalso
        have : |α t| = Φ := by rw [← hrm.2, heq]; exact hψ_R
        linarith
      · exact hlt
    rw [Metric.mem_ball, dist_zero_right]
    change ‖γ t‖ < R
    rw [hγ_rad t ⟨ht.1.le, ht.2.le⟩]; exact hr_lt_R
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖c.γ t‖ * ‖c.γ' t‖ = (rhoE n R (R_sym (α t)) ^ 2 / p) * (2 * Φ) := by
    intro t ht
    have hrm := hRsym_mem (α t) (hα_mem t ht)
    have hr0 : 0 < R_sym (α t) := hrp.1.trans_le hrm.1
    have hrI : R_sym (α t) ∈ Icc 0 R := ⟨hr0.le, hrm.2⟩
    have hρge : p ≤ rho n (R_sym (α t)) := by
      rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI hrm.1
    have hR'sq : R_sym' (α t) ^ 2 =
        R_sym (α t) ^ 2 * (rhoE n R (R_sym (α t)) ^ 2 - p ^ 2) / p ^ 2 := by
      have hsq_g : g_rad (R_sym (α t)) ^ 2 =
          R_sym (α t) ^ 2 * (rhoE n R (R_sym (α t)) ^ 2 - p ^ 2) / p ^ 2 := by
        dsimp only [g_rad]
        rw [div_pow, mul_pow, Real.sq_sqrt (by rw [rhoE_eq hrI]; nlinarith [hp0, hρge])]
      have hR'abs : R_sym' (α t) ^ 2 = g_rad (R_sym (α t)) ^ 2 := by
        dsimp only [R_sym', R_sym]
        split_ifs with h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.1 h0), neg_sq]
      rw [hR'abs, hsq_g]
    have hv_sq : ‖R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t)‖ ^ 2 =
        (R_sym (α t) * rhoE n R (R_sym (α t)) / p) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      rw [hR'sq]; field_simp [hp0.ne']; ring
    have hρ_nn : 0 ≤ rhoE n R (R_sym (α t)) := by rw [rhoE_eq hrI]; linarith
    have hv_nrm : ‖R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t)‖ =
        R_sym (α t) * rhoE n R (R_sym (α t)) / p :=
      (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hv_sq
    change n ‖γ t‖ * ‖γ' t‖ = _
    rw [hγ_rad t ht]
    dsimp only [γ']
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hΦI.1]), hv_nrm, rhoE_eq hrI, rho]
    field_simp [hp0.ne']
  -- Helper: pull any continuous angular function `G` on `[-Φ, Φ]` to `[r_p, R]` via `ψ`.
  have pull_angle : ∀ (G : ℝ → ℝ), ContinuousOn G (Icc (-Φ) Φ) →
      ∫ t in (0 : ℝ)..1, G (α t) * (2 * Φ) =
        ∫ r in Ioo r_p R, (G (-(ψ r)) + G (ψ r)) * f_ψ r := by
    intro G hGcont
    have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := α) (f' := fun _ => 2 * Φ) (g := G) (a := 0) (b := 1)
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
        convert this using 1; ring)
      (fun _ _ => by linarith [hΦI.1])
    change ∫ t in (0 : ℝ)..1, (G ∘ α) t * (2 * Φ) = _
    rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
    have hiL : IntervalIntegrable G volume (-Φ) 0 :=
      (hGcont.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
        (neg_nonpos.2 hΦI.1.le)
    have hiR : IntervalIntegrable G volume 0 Φ :=
      (hGcont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc
        hΦI.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hflip : ∫ a in (-Φ)..0, G a = ∫ a in (0 : ℝ)..Φ, G (-a) := by
      have h1' : ∫ a in (-Φ)..0, G a =
          -(∫ a in (-Φ)..0, ((fun u => G (-u)) ∘ fun a => -a) a * (-1)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun a _ => by simp
      rw [h1']
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => G (-u))
        (a := -Φ) (b := 0) continuousOn_neg (fun z _ => hasDerivAt_neg z)
        (fun _ _ => by norm_num)
      rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
    rw [hflip]
    have hiL' : IntervalIntegrable (fun a => G (-a)) volume 0 Φ :=
      ((hGcont.comp continuousOn_neg fun a ha => ⟨by linarith [ha.2], by linarith [ha.1]⟩).mono
        (Icc_subset_Icc_left le_rfl)).intervalIntegrable_of_Icc hΦI.1.le
    rw [← intervalIntegral.integral_add hiL' hiR]
    have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := ψ) (f' := f_ψ) (g := fun a => G (-a) + G a) (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
    rw [hψ_0, hψ_R] at hsub2
    rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo]
    rfl
  have hmaps_shell : ∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p →
      MapsTo (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ)
        (Metric.closedBall (0 : V) R \ Metric.ball 0 r₀) := by
    intro r₀ _ hr₀rp a ha
    have hrm := hRsym_mem a ha
    have hnrm : ‖R_sym a • u_dir a‖ = R_sym a := by
      rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans_le hrm.1).le, hu_norm, mul_one]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hrm.2
    · rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hr₀rp.le.trans hrm.1
  have hRsym_c : ContinuousOn R_sym (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
  have hu_c : ContinuousOn u_dir (Icc (-Φ) Φ) :=
    (Real.continuous_cos.continuousOn.smul continuousOn_const).add
      (Real.continuous_sin.continuousOn.smul continuousOn_const)
  have hw_c : ContinuousOn w_dir (Icc (-Φ) Φ) :=
    ((Real.continuous_sin.continuousOn.neg).smul continuousOn_const).add
      (Real.continuous_cos.continuousOn.smul continuousOn_const)
  have eval_scalar : ∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p → ∀ (f : V → ℝ),
      ContinuousOn f (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
      geodesicXRayIntegral n f c.γ c.γ' =
        ∫ r in Ioo r_p R,
          (f (r • u_dir (ψ r)) + f (r • u_dir (-(ψ r)))) *
            (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) := by
    intro r₀ hr₀0 hr₀rp f hf
    let G : ℝ → ℝ := fun a => f (R_sym a • u_dir a) * (rhoE n R (R_sym a) ^ 2 / p)
    have hGcont : ContinuousOn G (Icc (-Φ) Φ) :=
      (hf.comp (hRsym_c.smul hu_c) (hmaps_shell r₀ hr₀0 hr₀rp)).mul
        (((hcE.continuousOn.comp hRsym_c (mapsTo_univ _ _)).pow 2).div_const p)
    unfold geodesicXRayIntegral
    have h1 : ∫ t in (0 : ℝ)..1, f (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖ =
        ∫ t in (0 : ℝ)..1, G (α t) * (2 * Φ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [mul_assoc, hspeed t ht]
      change f (R_sym (α t) • u_dir (α t)) * ((rhoE n R (R_sym (α t)) ^ 2 / p) * (2 * Φ)) = _
      dsimp only [G]; ring
    rw [h1, pull_angle G hGcont]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    have hψ_nn : 0 ≤ ψ r := by
      rw [← hψ_0]; exact (hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1).le
    have hrr : r_rad (ψ r) = r := hrr_inv r ⟨hr.1.le, hr.2.le⟩
    have hrt_pos : 0 < √((r * n r) ^ 2 - p ^ 2) := by
      have hρgt : p < r * n r := by rw [← rho, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
      exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [G, R_sym, abs_neg, abs_of_nonneg hψ_nn, hrr, hfψdef, rhoE_eq hrI, rho]
    field_simp [hp0.ne', hr0.ne', hrt_pos.ne']; ring
  have hlen : radialLen n c.γ c.γ' = radialBdryDist n R x y := by
    rw [radialBdryDist_eq_rayTime hR hn hρd hρ'c hρ'pos hanti hp hπ hx hy hang,
      ← geodesicXRayIntegral_one,
      eval_scalar (r_p / 2) (half_pos hrp.1) (half_lt_self hrp.1) (fun _ => 1) continuousOn_const,
      rayTime, setIntegral_rhoE hR.le hp.1.le (fun r z => z ^ 2 / (r * √(z ^ 2 - p ^ 2)))]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    rw [rhoE_eq hrI, rho]
    field_simp [hr0.ne']; ring
  have eval_oneForm : ∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p → ∀ (A : V → V),
      ContinuousOn A (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
      oneFormXRayIntegral A c.γ c.γ' =
        ∫ r in Ioo r_p R,
          ((inner ℝ (A (r • u_dir (ψ r))) (u_dir (ψ r)) -
              inner ℝ (A (r • u_dir (-(ψ r)))) (u_dir (-(ψ r)))) +
            f_ψ r *
              (r * inner ℝ (A (r • u_dir (ψ r))) (w_dir (ψ r)) +
                r * inner ℝ (A (r • u_dir (-(ψ r)))) (w_dir (-(ψ r))))) := by
    intro r₀ hr₀0 hr₀rp A hA
    let G1 : ℝ → ℝ := fun a =>
      R_sym' a * inner ℝ (A (R_sym a • u_dir a)) (u_dir a) +
        R_sym a * inner ℝ (A (R_sym a • u_dir a)) (w_dir a)
    have hA_a : ContinuousOn (fun a => A (R_sym a • u_dir a)) (Icc (-Φ) Φ) :=
      hA.comp (hRsym_c.smul hu_c) (hmaps_shell r₀ hr₀0 hr₀rp)
    have hG1_cont : ContinuousOn G1 (Icc (-Φ) Φ) :=
      (hRsym'_cont.mul (hA_a.inner hu_c)).add (hRsym_c.mul (hA_a.inner hw_c))
    unfold oneFormXRayIntegral
    have h1 : ∫ t in (0 : ℝ)..1, inner ℝ (A (c.γ t)) (c.γ' t) =
        ∫ t in (0 : ℝ)..1, G1 (α t) * (2 * Φ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      change inner ℝ (A (R_sym (α t) • u_dir (α t)))
          ((2 * Φ) • (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t))) = _
      rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
      dsimp only [G1]; ring
    rw [h1, pull_angle G1 hG1_cont]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    have hψ_pos : 0 < ψ r := by
      rw [← hψ_0]; exact hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
    have hrr : r_rad (ψ r) = r := hrr_inv r ⟨hr.1.le, hr.2.le⟩
    have hgf : g_rad r * f_ψ r = 1 := by
      have hrt : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
        rw [rhoE_eq hrI]
        have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
        exact sqrt_pos.2 (by nlinarith [hp.1])
      simp only [hgraddef, hfψdef]; field_simp [hp0.ne', hr0.ne', hrt.ne']
    have hRp : R_sym' (ψ r) = g_rad r := by simp only [R_sym', hψ_pos.le, ↓reduceIte, hrr]
    have hRm : R_sym' (-(ψ r)) = -(g_rad r) := by
      simp only [R_sym', not_le.2 (neg_lt_zero.2 hψ_pos), ↓reduceIte, neg_neg, hrr]
    have hS1 : R_sym (ψ r) = r := by dsimp only [R_sym]; rw [abs_of_pos hψ_pos, hrr]
    have hS2 : R_sym (-(ψ r)) = r := by dsimp only [R_sym]; rw [abs_neg, abs_of_pos hψ_pos, hrr]
    simp only [G1, hRp, hRm, hS1, hS2]
    linear_combination
      (inner ℝ (A (r • u_dir (ψ r))) (u_dir (ψ r)) -
        inner ℝ (A (r • u_dir (-(ψ r)))) (u_dir (-(ψ r)))) * hgf
  exact ⟨c, hlen, hang, hge_rp, hball, eval_scalar, eval_oneForm⟩

/-! ## Section 2: Outer-Shell Scalar Geodesic X-Ray Rigidity (`I₀`) -/

private lemma outerShell_scalar_mode_radial_eq_zero {n ρ' : ℝ → ℝ} {R r₀ p : ℝ} {e₁ e₂ : V}
    {f : V → ℝ} (hR : 0 < R) (hr₀0 : 0 < r₀) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π) (hr₀rp : r₀ < turn n R p)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hf : ContinuousOn f (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        geodesicXRayIntegral n f c.γ c.γ' = 0)
    (k : ℕ) (isSin : Bool) :
    let r_p := turn n R p
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r =>
      ∫ φ in (0 : ℝ)..2 * π, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ
    ∫ r in Ioo r_p R,
      (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r = 0 := by
  dsimp only
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, hTi, -, -⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let Fpol : ℝ → ℝ → ℝ := fun r φ => f (r • u_e φ)
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Fpol r φ * trig φ
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have hFpol_per : ∀ r : ℝ, Function.Periodic (Fpol r) (2 * π) := fun r φ => by
    simp only [Fpol, u_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hFpol_joint_cont : ContinuousOn (fun z : ℝ × ℝ => Fpol z.1 z.2)
      (Icc r_p R ×ˢ Icc 0 (2 * π)) := by
    have hmap_c : Continuous (fun z : ℝ × ℝ => z.1 • u_e z.2) :=
      continuous_fst.smul (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
    refine hf.comp hmap_c.continuousOn fun z hz => ?_
    have hnrm : ‖z.1 • u_e z.2‖ = z.1 := by
      rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans_le hz.1.1).le, hu_norm, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2,
      by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hr₀rp.le.trans hz.1.1⟩
  obtain ⟨Mf, hMf⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFpol_joint_cont
  have hMf_nn : 0 ≤ Mf :=
    (norm_nonneg _).trans (hMf (r_p, 0) ⟨⟨le_rfl, hrp.2.le⟩, ⟨le_rfl, h2pi.le⟩⟩)
  have hMf_all : ∀ r ∈ Icc r_p R, ∀ φ : ℝ, |Fpol r φ| ≤ Mf := fun r hr φ => by
    let k0 : ℤ := ⌊φ / (2 * π)⌋
    let φ' := φ - (k0 : ℝ) * (2 * π)
    have hφ' : φ' ∈ Icc 0 (2 * π) := by
      have hf1 := Int.floor_le (φ / (2 * π))
      have hf2 := Int.lt_floor_add_one (φ / (2 * π))
      exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
        by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
    have hper : Fpol r φ = Fpol r φ' := by
      simp only [Fpol, u_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rw [hper]; simpa [Real.norm_eq_abs] using hMf (r, φ') ⟨hr, hφ'⟩
  -- For every azimuth `φ₀`, the minimizing outer-shell Clairaut ray in `(u_e φ₀, w_e φ₀)` gives 0.
  have hray_zero : ∀ φ₀ : ℝ,
      ∫ r in Ioo r_p R,
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) = 0 := by
    intro φ₀
    let u₁ : V := u_e φ₀
    let u₂ : V := (-Real.sin φ₀) • e₁ + Real.cos φ₀ • e₂
    have hu₁ : ‖u₁‖ = 1 := hu_norm φ₀
    have hu₂ : ‖u₂‖ = 1 := by
      have hsq : ‖u₂‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
        simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
        linarith [Real.sin_sq_add_cos_sq φ₀]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
    have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
    have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
      dsimp only [u₁, u₂, u_e]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁]
      simp only [conj_trivial]; ring
    obtain ⟨c, hmin, -, hge_rp, -, hscalar, -⟩ :=
      exists_minimizing_clairaut_outerShell_curve hR hn hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂
    have hu_rot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ = u_e (φ₀ + a) := fun a => by
      dsimp only [u₁, u₂, u_e]
      rw [Real.cos_add, Real.sin_add]
      module
    have hxS : R • (Real.cos (-(rayAngle n R p / 2)) • u₁ +
        Real.sin (-(rayAngle n R p / 2)) • u₂) ∈ Metric.sphere (0 : V) R := by
      rw [hu_rot, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
        hu_norm, mul_one]
    have hyS : R • (Real.cos (rayAngle n R p / 2) • u₁ +
        Real.sin (rayAngle n R p / 2) • u₂) ∈ Metric.sphere (0 : V) R := by
      rw [hu_rot, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
        hu_norm, mul_one]
    have h0 := hxray _ hxS _ hyS c hmin fun t ht => hr₀rp.trans_le (hge_rp t ht)
    rw [hscalar r₀ hr₀0 hr₀rp f hf] at h0
    rw [← h0]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    dsimp only [Fpol, ψ, r_p]
    simp only [hu_rot, sub_eq_add_neg]
  -- Fubini on `Ioo r_p R ×ˢ Ioc 0 (2π)` + `plane_fourier_shift_combine`!
  let w : ℝ → ℝ := fun r => n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)
  let K2 : ℝ → ℝ → ℝ := fun r φ₀ => (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * w r * trig φ₀
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := r_p) (b := R)
      (f := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hw_cont : ContinuousOn w (Ioo r_p R) := by
    refine ((hn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hrp.1.le))).pow 2 |>.mul
      continuousOn_id).div
      ((((continuousOn_id.mul (hn.mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc_left hrp.1.le)))).pow 2).sub continuousOn_const).sqrt)
      fun r hr => ?_
    have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    exact (sqrt_pos.2 (by nlinarith [hp.1])).ne'
  have hw_nn : ∀ r ∈ Ioo r_p R, 0 ≤ w r := fun r hr =>
    div_nonneg (mul_nonneg (sq_nonneg _) (hrp.1.trans hr.1).le) (sqrt_nonneg _)
  have hw_int : IntegrableOn w (Ioo r_p R) volume := by
    refine IntegrableOn.congr_fun ((hTi.mono_set Ioo_subset_Ioc_self).const_mul (1 / 2 : ℝ))
      (fun r hr => ?_) measurableSet_Ioo
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hrt : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
    dsimp only [w]
    rw [rhoE_eq hrI]
    have hρsq : rho n r ^ 2 = r ^ 2 * n r ^ 2 := by rw [rho, mul_pow]
    rw [hρsq]
    field_simp [hr0.ne', hrt.ne']
  have hK_cont : ContinuousOn (Function.uncurry K2) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) := by
    have hψ_fst : ContinuousOn (fun z : ℝ × ℝ => ψ z.1) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hψ_cont.comp continuousOn_fst fun z hz => Ioo_subset_Icc_self hz.1
    have hray_p : ContinuousOn (fun z : ℝ × ℝ => z.1 • u_e (z.2 + ψ z.1))
        (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      continuousOn_fst.smul
        (((Real.continuous_cos.continuousOn.comp (continuousOn_snd.add hψ_fst)
          (mapsTo_univ _ _)).smul continuousOn_const).add
         ((Real.continuous_sin.continuousOn.comp (continuousOn_snd.add hψ_fst)
          (mapsTo_univ _ _)).smul continuousOn_const))
    have hray_m : ContinuousOn (fun z : ℝ × ℝ => z.1 • u_e (z.2 - ψ z.1))
        (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      continuousOn_fst.smul
        (((Real.continuous_cos.continuousOn.comp (continuousOn_snd.sub hψ_fst)
          (mapsTo_univ _ _)).smul continuousOn_const).add
         ((Real.continuous_sin.continuousOn.comp (continuousOn_snd.sub hψ_fst)
          (mapsTo_univ _ _)).smul continuousOn_const))
    have hmaps_p : MapsTo (fun z : ℝ × ℝ => z.1 • u_e (z.2 + ψ z.1))
        (Ioo r_p R ×ˢ Ioc 0 (2 * π)) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun z hz => by
      have hnrm : ‖z.1 • u_e (z.2 + ψ z.1)‖ = z.1 := by
        rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hz.1.1).le, hu_norm, mul_one]
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2.le,
        by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact (hr₀rp.trans hz.1.1).le⟩
    have hmaps_m : MapsTo (fun z : ℝ × ℝ => z.1 • u_e (z.2 - ψ z.1))
        (Ioo r_p R ×ˢ Ioc 0 (2 * π)) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun z hz => by
      have hnrm : ‖z.1 • u_e (z.2 - ψ z.1)‖ = z.1 := by
        rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hz.1.1).le, hu_norm, mul_one]
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2.le,
        by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact (hr₀rp.trans hz.1.1).le⟩
    exact (((hf.comp hray_p hmaps_p).add (hf.comp hray_m hmaps_m)).mul
      (hw_cont.comp continuousOn_fst fun _ hz => hz.1)).mul
      (htrig_cont.continuousOn.comp continuousOn_snd (mapsTo_univ _ _))
  have hK_int : Integrable (Function.uncurry K2)
      ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    have hdom : Integrable (fun z : ℝ × ℝ => ((2 * Mf) * w z.1) * (1 : ℝ))
        ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) :=
      (hw_int.const_mul (2 * Mf)).mul_prod
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
    have hmeas : AEStronglyMeasurable (Function.uncurry K2)
        ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
      rw [Measure.prod_restrict]
      exact hK_cont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioc)
    refine hdom.mono' hmeas ?_
    have hmem : ∀ᵐ z ∂((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))),
        z ∈ Ioo r_p R ×ˢ Ioc 0 (2 * π) := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)
    filter_upwards [hmem] with z hz
    simp only [Function.uncurry, K2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn z.1 hz.1),
      mul_one]
    have htr : |trig z.2| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hsum : |Fpol z.1 (z.2 + ψ z.1) + Fpol z.1 (z.2 - ψ z.1)| ≤ 2 * Mf := by
      have h1 := hMf_all z.1 (Ioo_subset_Icc_self hz.1) (z.2 + ψ z.1)
      have h2 := hMf_all z.1 (Ioo_subset_Icc_self hz.1) (z.2 - ψ z.1)
      linarith [abs_add_le (Fpol z.1 (z.2 + ψ z.1)) (Fpol z.1 (z.2 - ψ z.1))]
    calc |Fpol z.1 (z.2 + ψ z.1) + Fpol z.1 (z.2 - ψ z.1)| * w z.1 * |trig z.2|
        ≤ (2 * Mf) * w z.1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsum (hw_nn z.1 hz.1)) htr
            (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hMf_nn) (hw_nn z.1 hz.1))
      _ = (2 * Mf) * w z.1 := mul_one _
  have hfub := MeasureTheory.integral_integral_swap hK_int
  have hrhs_zero : ∫ φ₀ in Ioc 0 (2 * π), ∫ r in Ioo r_p R, K2 r φ₀ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun φ₀ _ => ?_
    have hpull : ∫ r in Ioo r_p R, K2 r φ₀ =
        (∫ r in Ioo r_p R, (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * w r) * trig φ₀ :=
      MeasureTheory.integral_mul_const (trig φ₀) _
    rw [hpull, hray_zero φ₀, zero_mul]
  have hlhs_eq : ∫ r in Ioo r_p R, ∫ φ₀ in Ioc 0 (2 * π), K2 r φ₀ =
      2 * ∫ r in Ioo r_p R, (Real.cos ((k : ℝ) * ψ r) * w r) * mode r := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hg_c : Continuous (Fpol r) := by
      refine hf.comp_continuous (continuous_const.smul
        ((Real.continuous_cos.smul continuous_const).add
          (Real.continuous_sin.smul continuous_const))) fun φ => ?_
      have hnrm : ‖r • u_e φ‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hr.1).le, hu_norm, mul_one]
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hr.2.le,
        by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact (hr₀rp.trans hr.1).le⟩
    have hshift := plane_fourier_shift_combine hg_c (hFpol_per r) k isSin (ψ r)
    rw [← intervalIntegral.integral_of_le h2pi.le]
    have hfac : ∫ φ₀ in (0 : ℝ)..2 * π, K2 r φ₀ =
        w r * ∫ φ₀ in (0 : ℝ)..2 * π, (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * trig φ₀ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ₀ _ => by dsimp only [K2]; ring
    rw [hfac, hshift]; dsimp only [mode, trig]; ring
  have h2 : 2 * ∫ r in Ioo r_p R, (Real.cos ((k : ℝ) * ψ r) * w r) * mode r = 0 := by
    rw [← hlhs_eq, hfub, hrhs_zero]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **2D outer-shell scalar geodesic X-ray injectivity:** on any equatorial plane `span {e₁, e₂}`
and any outer annulus `r₀ ≤ r ≤ R` (`0 < r₀ < R`), a function `f` continuous ONLY on
`Metric.closedBall 0 R \ Metric.ball 0 r₀` whose geodesic X-ray integral vanishes on outer-shell
minimizing curves avoiding `Metric.closedBall 0 r₀` vanishes identically on `[r₀, R] × ℝ`. -/
theorem curved_herglotz_outerShell_xray_injectivity_plane {n : ℝ → ℝ} {R r₀ : ℝ} {e₁ e₂ : V}
    {f : V → ℝ} (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (h : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hf : ContinuousOn f (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        geodesicXRayIntegral n f c.γ c.γ' = 0) :
    ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) = 0 := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := h.exists_rho_deriv_lip
  have hn : ContinuousOn n (Icc 0 R) := h.simple.cont
  have hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)) := h.simple.angle_strictAnti.antitoneOn
  have hm : StrictMonoOn (rho n) (Icc 0 R) := h.simple.strictMono hR
  set P := rho n R
  have hP0 : 0 < P := h.simple.rho_R_pos hR
  set ε := rho n r₀
  have hε0 : 0 < ε := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0; rwa [rho_zero] at this
  have hεP : ε < P := hm ⟨hr₀0.le, hr₀R.le⟩ ⟨hR.le, le_rfl⟩ hr₀R
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let Fpol : ℝ → ℝ → ℝ := fun r φ => f (r • u_e φ)
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hFpol_joint_cont : ContinuousOn (fun z : ℝ × ℝ => Fpol z.1 z.2)
      (Icc r₀ R ×ˢ Icc 0 (2 * π)) := by
    have hmap_c : Continuous (fun z : ℝ × ℝ => z.1 • u_e z.2) :=
      continuous_fst.smul (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
    refine hf.comp hmap_c.continuousOn fun z hz => ?_
    have hnrm : ‖z.1 • u_e z.2‖ = z.1 := by
      rw [norm_smul, Real.norm_of_nonneg (hr₀0.trans_le hz.1.1).le, hu_norm, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2,
      by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hz.1.1⟩
  have hρinv_shell : ∀ u ∈ Icc ε P, ρinv u ∈ Icc r₀ R := fun u hu => by
    refine ⟨?_, (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1.2⟩
    have h0 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
    rw [← h0]; exact hρinv_mono.monotoneOn ⟨hε0.le, hεP.le⟩ ⟨hε0.le.trans hu.1, hu.2⟩ hu.1
  have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw =>
    mul_pos (hr₀0.trans_le (hρinv_shell w hw).1)
      (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
  have hmode_zero : ∀ (k : ℕ) (isSin : Bool), ∀ r ∈ Icc r₀ R,
      ∫ φ in (0 : ℝ)..2 * π,
        Fpol r φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)) = 0 := by
    intro k isSin
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Fpol r φ * trig φ
    have htrig_cont : Continuous trig := by
      unfold trig; split_ifs
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hmode_cont : ContinuousOn mode (Icc r₀ R) := by
      have hj : ContinuousOn (fun z : ℝ × ℝ => Fpol z.1 z.2 * trig z.2)
          (Icc r₀ R ×ˢ Icc 0 (2 * π)) :=
        hFpol_joint_cont.mul (htrig_cont.comp continuous_snd).continuousOn
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hj
      refine Metric.continuousOn_iff.2 fun r hr δ hδ => ?_
      obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (2 * π + 1))
        (div_pos hδ (by positivity))
      refine ⟨η, hηpos, fun r' hr' hrr' => ?_⟩
      rw [Real.dist_eq]
      have hc_r : ContinuousOn (fun φ => Fpol r φ * trig φ) (Icc 0 (2 * π)) :=
        hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr, hφ⟩
      have hc_r' : ContinuousOn (fun φ => Fpol r' φ * trig φ) (Icc 0 (2 * π)) :=
        hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr', hφ⟩
      dsimp only [mode]
      rw [← intervalIntegral.integral_sub (hc_r'.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
        (hc_r.intervalIntegrable_of_Icc (μ := volume) h2pi.le)]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans_lt ?_
      have hmon := intervalIntegral.integral_mono_on h2pi.le
        ((hc_r'.sub hc_r).abs.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
        (intervalIntegrable_const (μ := volume) (c := δ / (2 * π + 1))) fun φ hφ => by
          have hd : dist (r', φ) (r, φ) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hrr'
          exact (by simpa [Real.dist_eq] using (hη (r', φ) ⟨hr', hφ⟩ (r, φ) ⟨hr, hφ⟩ hd).le)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
      calc ∫ φ in (0 : ℝ)..2 * π, |Fpol r' φ * trig φ - Fpol r φ * trig φ|
          ≤ 2 * π * (δ / (2 * π + 1)) := hmon
        _ < (2 * π + 1) * (δ / (2 * π + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
        _ = δ := mul_div_cancel₀ δ (by positivity)
    let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * mode (ρinv u)
    have hH_cont : ContinuousOn H (Icc ε P) := by
      have hρinv_ε : ContinuousOn ρinv (Icc ε P) := hρinv_cont.mono (Icc_subset_Icc_left hε0.le)
      have h1 : ContinuousOn (fun u => n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) (Icc ε P) :=
        (((hn.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).pow 2).mul
          hρinv_ε).div
          (hρ'c.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1)
          fun u hu => (hρ'pos _ (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).ne'
      exact h1.mul (hmode_cont.comp hρinv_ε hρinv_shell)
    have hVolterra_open : ∀ p ∈ Ioo ε P,
        ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
      intro p hp_o
      have hp : p ∈ Ioo 0 P := ⟨hε0.trans hp_o.1, hp_o.2⟩
      have hπ : rayAngle n R p < π := ((h.simple.exists_angle_inv hR).1 p hp).2
      obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
      have hr₀rp : r₀ < turn n R p := by
        have h1 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
        have h2 : ρinv p = turn n R p :=
          calc ρinv p = ρinv (rho n (turn n R p)) := by rw [hρrp]
            _ = turn n R p := hρinv_left (turn n R p) ⟨hrp.1.le, hrp.2.le⟩
        rw [← h1, ← h2]
        exact hρinv_mono ⟨hε0.le, hεP.le⟩ ⟨hp.1.le, hp.2.le⟩ hp_o.1
      have hrad := outerShell_scalar_mode_radial_eq_zero hR hr₀0 hn hρd hρ'c hρ'pos hanti hp hπ
        hr₀rp he₁ he₂ he₁₂ hf hxray k isSin
      exact plane_mode_volterra_eq_zero hR hn hρd hρ'c hρ'pos hρinv_left hp k hrad
    -- Apply `volterra_abel_cos_eq_zero` on `[ε', P]` for every `ε' ∈ (ε, P)` and take `ε' → ε⁺`!
    intro r hr
    have hH_gt : ∀ r' ∈ Ioc r₀ R, mode r' = 0 := fun r' hr' => by
      have hr'0 : 0 < r' := hr₀0.trans hr'.1
      have hr'I : r' ∈ Icc 0 R := ⟨hr'0.le, hr'.2⟩
      set ε' := (ε + rho n r') / 2
      have hρr'_gt : ε < rho n r' := hm ⟨hr₀0.le, hr₀R.le⟩ hr'I hr'.1
      have hρr'_le : rho n r' ≤ P := hm.monotoneOn hr'I ⟨hR.le, le_rfl⟩ hr'.2
      have hε'_gt : ε < ε' := by dsimp only [ε']; linarith
      have hε'_0 : 0 < ε' := hε0.trans hε'_gt
      have hε'_lt_r' : ε' < rho n r' := by dsimp only [ε']; linarith
      have hε'_P : ε' < P := hε'_lt_r'.trans_le hρr'_le
      have hH0 := volterra_abel_cos_eq_zero k hε'_0 hε'_P hLq_nn
        (hq_cont.mono (Icc_subset_Icc_left hε'_0.le))
        (fun w hw => hq_pos_ε w ⟨hε'_gt.le.trans hw.1, hw.2⟩)
        (fun w₁ hw₁ w₂ hw₂ =>
          hq_lip w₁ ⟨hε'_0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε'_0.le.trans hw₂.1, hw₂.2⟩)
        (hH_cont.mono (Icc_subset_Icc_left hε'_gt.le))
        (fun p hp => hVolterra_open p ⟨hε'_gt.trans_le hp.1, hp.2⟩)
        (rho n r') ⟨hε'_lt_r'.le, hρr'_le⟩
      dsimp only [H] at hH0
      rw [hρinv_left r' hr'I] at hH0
      have hρr'_pos : 0 < r' * n r' := hε0.trans hρr'_gt
      have hnr'_pos : 0 < n r' := pos_of_mul_pos_right hρr'_pos hr'0.le
      have hfac_pos : 0 < n r' ^ 2 * r' / ρ' r' :=
        div_pos (mul_pos (sq_pos_of_pos hnr'_pos) hr'0) (hρ'pos r' hr'I)
      exact (mul_eq_zero.1 hH0).resolve_left hfac_pos.ne'
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · have hlim : Tendsto mode (𝓝[>] r₀) (𝓝 (mode r₀)) :=
        ((hmode_cont r₀ ⟨le_rfl, hr₀R.le⟩).mono_left
          (nhdsWithin_mono r₀ Ioo_subset_Icc_self)).mono_left
          (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hr₀R))
      have hzero_ev : mode =ᶠ[𝓝[>] r₀] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsGT hr₀R] with t ht
        exact hH_gt t ⟨ht.1, ht.2.le⟩
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero_ev.symm)
    · exact hH_gt r ⟨hgt, hr.2⟩
  intro r hr φ
  let k0 : ℤ := ⌊φ / (2 * π)⌋
  let φ' := φ - (k0 : ℝ) * (2 * π)
  have hφ' : φ' ∈ Icc 0 (2 * π) := by
    have hf1 := Int.floor_le (φ / (2 * π))
    have hf2 := Int.lt_floor_add_one (φ / (2 * π))
    exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
      by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
  have hper : Fpol r φ = Fpol r φ' := by
    simp only [Fpol, u_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have hg_cont : ContinuousOn (Fpol r) (Icc 0 (2 * π)) :=
    hFpol_joint_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ => ⟨hr, hθ⟩
  change Fpol r φ = 0
  rw [hper]
  exact eq_zero_of_fourier_cos_sin_eq_zero hg_cont
    (fun k => by simpa using hmode_zero k false r hr)
    (fun k => by simpa using hmode_zero k true r hr) φ' hφ'

/-- **Global 3D curved-metric outer-shell scalar geodesic X-ray rigidity (local layer stripping):**
for any `0 < r₀ < R`, any `C²` simple Herglotz radial index `n` on `[0, R]` (arbitrary amplitude!),
and ANY function `f : ℝ³ → ℝ` continuous ONLY on `Metric.closedBall 0 R \ Metric.ball 0 r₀`
(completely unrestricted inside the unprobed core `Metric.ball 0 r₀`), if `I₀ f(c) = 0` along
every minimizing `C¹` curve `c` staying strictly outside `Metric.closedBall 0 r₀`, then `f ≡ 0`
on the entire outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀`. -/
theorem curved_herglotz_outerShell_xray_injectivity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (h : IsC2SimpleHerglotzRadial n R)
    (hf : ContinuousOn f (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        geodesicXRayIntegral n f c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, f x = 0 := by
  intro x hx
  have hnx_ge : r₀ ≤ ‖x‖ := by
    have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
  have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hnx_pos : 0 < ‖x‖ := hr₀0.trans_le hnx_ge
  let e₁ : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx_pos.le),
      inv_mul_cancel₀ hnx_pos.ne']
  -- Pick a unit vector `e₂ ⊥ e₁` in `ℝ³`
  have hex_orth : ∃ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 := by
    let b0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    let b1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
    have hb0 : ‖b0‖ = 1 := by
      dsimp only [b0]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    have hb1 : ‖b1‖ = 1 := by
      dsimp only [b1]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    have hb01 : inner ℝ b0 b1 = 0 := by
      change inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0
      rw [EuclideanSpace.inner_single_left]; simp
    let v0 : EuclideanSpace ℝ (Fin 3) := b0 - inner ℝ e₁ b0 • e₁
    by_cases hv0 : v0 = 0
    · refine ⟨b1, hb1, ?_⟩
      have he1_eq : b0 = inner ℝ e₁ b0 • e₁ := sub_eq_zero.1 hv0
      have hc0 : inner ℝ e₁ b0 ≠ 0 := by
        intro hc; rw [hc, zero_smul] at he1_eq
        have : ‖b0‖ = 0 := by rw [he1_eq, norm_zero]
        linarith
      have h1 : inner ℝ e₁ b0 * inner ℝ e₁ b1 = 0 := by
        rw [he1_eq, inner_smul_left] at hb01
        simpa only [conj_trivial] using hb01
      exact (mul_eq_zero.1 h1).resolve_left hc0
    · have hnv0 : 0 < ‖v0‖ := norm_pos_iff.2 hv0
      refine ⟨‖v0‖⁻¹ • v0, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnv0.le), inv_mul_cancel₀ hnv0.ne']
      · rw [inner_smul_right]
        have horth : inner ℝ e₁ v0 = 0 := by
          dsimp only [v0]
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁]; ring
        rw [horth, mul_zero]
  obtain ⟨e₂, he₂, he₁₂⟩ := hex_orth
  have h0 := curved_herglotz_outerShell_xray_injectivity_plane hR hr₀0 hr₀R h he₁ he₂ he₁₂ hf hxray
    ‖x‖ ⟨hnx_ge, hnx_le⟩ 0
  simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at h0
  have hx_eq : ‖x‖ • e₁ = x := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
  rwa [hx_eq] at h0

/-! ## Section 3: Outer-Shell 1-Form Geodesic X-Ray Rigidity (`I₁`) & Causal Potential -/

private lemma outerShell_oneForm_mode_radial_eq_zero {n ρ' : ℝ → ℝ} {R r₀ p : ℝ} {e₁ e₂ : V}
    {A : V → V} (hR : 0 < R) (hr₀0 : 0 < r₀) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π) (hr₀rp : r₀ < turn n R p)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hA : ContinuousOn A (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        oneFormXRayIntegral A c.γ c.γ' = 0)
    (k : ℕ) (isSin : Bool) :
    let r_p := turn n R p
    let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    let Ar : ℝ → ℝ → ℝ := fun r φ => inner ℝ (A (r • u_e φ)) (u_e φ)
    let Ap : ℝ → ℝ → ℝ := fun r φ => r * inner ℝ (A (r • u_e φ)) (w_e φ)
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let dual : ℝ → ℝ := fun φ => if isSin then Real.cos ((k : ℝ) * φ) else Real.sin ((k : ℝ) * φ)
    let sgn : ℝ := if isSin then -1 else 1
    let ap_mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Ap r φ * trig φ
    let ar_dual : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Ar r φ * dual φ
    ∫ r in Ioo r_p R,
      (Real.cos ((k : ℝ) * ψ r) * f_ψ r) *
        (ap_mode r + sgn * (k : ℝ) * ∫ t in r..R, ar_dual t) = 0 := by
  dsimp only
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, -, -, -⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hfψdef
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let Ar : ℝ → ℝ → ℝ := fun r φ => inner ℝ (A (r • u_e φ)) (u_e φ)
  let Ap : ℝ → ℝ → ℝ := fun r φ => r * inner ℝ (A (r • u_e φ)) (w_e φ)
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let dual : ℝ → ℝ := fun φ => if isSin then Real.cos ((k : ℝ) * φ) else Real.sin ((k : ℝ) * φ)
  let sgn : ℝ := if isSin then -1 else 1
  let ap_mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Ap r φ * trig φ
  let ar_dual : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Ar r φ * dual φ
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hdual_cont : Continuous dual := by
    unfold dual; split_ifs
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have hw_norm : ∀ φ : ℝ, ‖w_e φ‖ = 1 := fun φ => by
    have hsq : ‖w_e φ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hu_cont : Continuous u_e :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hw_cont : Continuous w_e :=
    (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hA_joint : ContinuousOn (fun z : ℝ × ℝ => A (z.1 • u_e z.2))
      (Icc r_p R ×ˢ Icc 0 (2 * π)) := by
    refine hA.comp (continuous_fst.smul (hu_cont.comp continuous_snd)).continuousOn fun z hz => ?_
    have hnrm : ‖z.1 • u_e z.2‖ = z.1 := by
      rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans_le hz.1.1).le, hu_norm, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2,
      by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hr₀rp.le.trans hz.1.1⟩
  obtain ⟨MA, hMA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hA_joint
  have hMA_nn : 0 ≤ MA :=
    (norm_nonneg _).trans (hMA (r_p, 0) ⟨⟨le_rfl, hrp.2.le⟩, ⟨le_rfl, h2pi.le⟩⟩)
  have hMA_all : ∀ r ∈ Icc r_p R, ∀ φ : ℝ, ‖A (r • u_e φ)‖ ≤ MA := fun r hr φ => by
    let k0 : ℤ := ⌊φ / (2 * π)⌋
    let φ' := φ - (k0 : ℝ) * (2 * π)
    have hφ' : φ' ∈ Icc 0 (2 * π) := by
      have hf1 := Int.floor_le (φ / (2 * π))
      have hf2 := Int.lt_floor_add_one (φ / (2 * π))
      exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
        by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
    have hper : u_e φ = u_e φ' := by
      simp only [u_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rw [hper]; exact hMA (r, φ') ⟨hr, hφ'⟩
  have hAr_bd : ∀ r ∈ Icc r_p R, ∀ φ : ℝ, |Ar r φ| ≤ MA := fun r hr φ =>
    (abs_real_inner_le_norm _ _).trans (by rw [hu_norm, mul_one]; exact hMA_all r hr φ)
  have hAp_bd : ∀ r ∈ Icc r_p R, ∀ φ : ℝ, |Ap r φ| ≤ R * MA := fun r hr φ => by
    dsimp only [Ap]
    rw [abs_mul, abs_of_nonneg (hrp.1.trans_le hr.1).le]
    have h1 : |inner ℝ (A (r • u_e φ)) (w_e φ)| ≤ MA :=
      (abs_real_inner_le_norm _ _).trans (by rw [hw_norm, mul_one]; exact hMA_all r hr φ)
    exact mul_le_mul hr.2 h1 (abs_nonneg _) hR.le
  have hray_zero : ∀ φ₀ : ℝ,
      ∫ r in Ioo r_p R,
        ((Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) +
          f_ψ r * (Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r))) = 0 := by
    intro φ₀
    let u₁ : V := u_e φ₀
    let u₂ : V := w_e φ₀
    have hu₁ : ‖u₁‖ = 1 := hu_norm φ₀
    have hu₂ : ‖u₂‖ = 1 := hw_norm φ₀
    have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
    have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
      dsimp only [u₁, u₂, u_e, w_e]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁]
      simp only [conj_trivial]; ring
    obtain ⟨c, hmin, -, hge_rp, -, -, hone⟩ :=
      exists_minimizing_clairaut_outerShell_curve hR hn hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂
    have hu_rot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ = u_e (φ₀ + a) := fun a => by
      dsimp only [u₁, u₂, u_e, w_e]; rw [Real.cos_add, Real.sin_add]; module
    have hw_rot : ∀ a : ℝ, (-Real.sin a) • u₁ + Real.cos a • u₂ = w_e (φ₀ + a) := fun a => by
      dsimp only [u₁, u₂, u_e, w_e]; rw [Real.cos_add, Real.sin_add]; module
    have hxS : R • (Real.cos (-(rayAngle n R p / 2)) • u₁ +
        Real.sin (-(rayAngle n R p / 2)) • u₂) ∈ Metric.sphere (0 : V) R := by
      rw [hu_rot, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
        hu_norm, mul_one]
    have hyS : R • (Real.cos (rayAngle n R p / 2) • u₁ +
        Real.sin (rayAngle n R p / 2) • u₂) ∈ Metric.sphere (0 : V) R := by
      rw [hu_rot, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
        hu_norm, mul_one]
    have h0 := hxray _ hxS _ hyS c hmin fun t ht => hr₀rp.trans_le (hge_rp t ht)
    rw [hone r₀ hr₀0 hr₀rp A hA] at h0
    rw [← h0]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    dsimp only [Ar, Ap, ψ, f_ψ, r_p]
    simp only [hu_rot, hw_rot, sub_eq_add_neg]
  have hcE := rhoE_continuous hR.le hn
  have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
    refine continuousOn_const.div (continuousOn_id.mul
      (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs
    have hρgt : p < rhoE n R s := by
      rcases le_or_gt s R with hle | hgt
      · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
      · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]; exact hp.2
    exact (mul_pos hs0 (sqrt_pos.2 (by nlinarith [hp.1]))).ne'
  have hfψ_nn : ∀ r ∈ Ioo r_p R, 0 ≤ f_ψ r := fun r hr =>
    div_nonneg hp.1.le (mul_nonneg (hrp.1.trans hr.1).le (sqrt_nonneg _))
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  let K2 : ℝ → ℝ → ℝ := fun r φ₀ =>
    ((Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) +
      f_ψ r * (Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r))) * trig φ₀
  have hK_cont : ContinuousOn (Function.uncurry K2) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) := by
    have hψ_fst : ContinuousOn (fun z : ℝ × ℝ => ψ z.1) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hψ_cont.comp continuousOn_fst fun z hz => Ioo_subset_Icc_self hz.1
    have hu_p : ContinuousOn (fun z : ℝ × ℝ => u_e (z.2 + ψ z.1)) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hu_cont.continuousOn.comp (continuousOn_snd.add hψ_fst) (mapsTo_univ _ _)
    have hu_m : ContinuousOn (fun z : ℝ × ℝ => u_e (z.2 - ψ z.1)) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hu_cont.continuousOn.comp (continuousOn_snd.sub hψ_fst) (mapsTo_univ _ _)
    have hw_p : ContinuousOn (fun z : ℝ × ℝ => w_e (z.2 + ψ z.1)) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hw_cont.continuousOn.comp (continuousOn_snd.add hψ_fst) (mapsTo_univ _ _)
    have hw_m : ContinuousOn (fun z : ℝ × ℝ => w_e (z.2 - ψ z.1)) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hw_cont.continuousOn.comp (continuousOn_snd.sub hψ_fst) (mapsTo_univ _ _)
    have hA_p : ContinuousOn (fun z : ℝ × ℝ => A (z.1 • u_e (z.2 + ψ z.1)))
        (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hA.comp (continuousOn_fst.smul hu_p) fun z hz => by
        have hnrm : ‖z.1 • u_e (z.2 + ψ z.1)‖ = z.1 := by
          rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hz.1.1).le, hu_norm, mul_one]
        exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2.le,
          by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact (hr₀rp.trans hz.1.1).le⟩
    have hA_m : ContinuousOn (fun z : ℝ × ℝ => A (z.1 • u_e (z.2 - ψ z.1)))
        (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hA.comp (continuousOn_fst.smul hu_m) fun z hz => by
        have hnrm : ‖z.1 • u_e (z.2 - ψ z.1)‖ = z.1 := by
          rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hz.1.1).le, hu_norm, mul_one]
        exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2.le,
          by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact (hr₀rp.trans hz.1.1).le⟩
    have hfψ_fst : ContinuousOn (fun z : ℝ × ℝ => f_ψ z.1) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
      hfψ_cont.comp continuousOn_fst fun _ hz => hz.1.1
    exact (((hA_p.inner hu_p).sub (hA_m.inner hu_m)).add
      (hfψ_fst.mul
        ((continuousOn_fst.mul (hA_p.inner hw_p)).add
          (continuousOn_fst.mul (hA_m.inner hw_m))))).mul
      (htrig_cont.continuousOn.comp continuousOn_snd (mapsTo_univ _ _))
  have hK_int : Integrable (Function.uncurry K2)
      ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    have hdom1 : IntegrableOn (fun r => 2 * MA + (2 * R * MA) * f_ψ r) (Ioo r_p R) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
        ((hAi.mono_set Ioo_subset_Ioc_self).const_mul (2 * R * MA))
    have hdom : Integrable (fun z : ℝ × ℝ => (2 * MA + (2 * R * MA) * f_ψ z.1) * (1 : ℝ))
        ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) :=
      hdom1.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
    have hmeas : AEStronglyMeasurable (Function.uncurry K2)
        ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
      rw [Measure.prod_restrict]
      exact hK_cont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioc)
    refine hdom.mono' hmeas ?_
    have hmem : ∀ᵐ z ∂((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))),
        z ∈ Ioo r_p R ×ˢ Ioc 0 (2 * π) := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)
    filter_upwards [hmem] with z hz
    simp only [Function.uncurry, K2, Real.norm_eq_abs, abs_mul, mul_one]
    have htr : |trig z.2| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have h1 : |Ar z.1 (z.2 + ψ z.1) - Ar z.1 (z.2 - ψ z.1)| ≤ 2 * MA := by
      have ha := hAr_bd z.1 (Ioo_subset_Icc_self hz.1) (z.2 + ψ z.1)
      have hb := hAr_bd z.1 (Ioo_subset_Icc_self hz.1) (z.2 - ψ z.1)
      linarith [abs_sub (Ar z.1 (z.2 + ψ z.1)) (Ar z.1 (z.2 - ψ z.1))]
    have h2 : |Ap z.1 (z.2 + ψ z.1) + Ap z.1 (z.2 - ψ z.1)| ≤ 2 * R * MA := by
      have ha := hAp_bd z.1 (Ioo_subset_Icc_self hz.1) (z.2 + ψ z.1)
      have hb := hAp_bd z.1 (Ioo_subset_Icc_self hz.1) (z.2 - ψ z.1)
      linarith [abs_add_le (Ap z.1 (z.2 + ψ z.1)) (Ap z.1 (z.2 - ψ z.1))]
    have h3 : |f_ψ z.1 * (Ap z.1 (z.2 + ψ z.1) + Ap z.1 (z.2 - ψ z.1))| ≤
        (2 * R * MA) * f_ψ z.1 := by
      rw [abs_mul, abs_of_nonneg (hfψ_nn z.1 hz.1)]
      nlinarith [hfψ_nn z.1 hz.1]
    have hsum : |(Ar z.1 (z.2 + ψ z.1) - Ar z.1 (z.2 - ψ z.1)) +
        f_ψ z.1 * (Ap z.1 (z.2 + ψ z.1) + Ap z.1 (z.2 - ψ z.1))| ≤
        2 * MA + (2 * R * MA) * f_ψ z.1 :=
      (abs_add_le _ _).trans (add_le_add h1 h3)
    calc |(Ar z.1 (z.2 + ψ z.1) - Ar z.1 (z.2 - ψ z.1)) +
            f_ψ z.1 * (Ap z.1 (z.2 + ψ z.1) + Ap z.1 (z.2 - ψ z.1))| * |trig z.2|
        ≤ (2 * MA + (2 * R * MA) * f_ψ z.1) * 1 :=
          mul_le_mul hsum htr (abs_nonneg _) (by have := hfψ_nn z.1 hz.1; positivity)
      _ = 2 * MA + (2 * R * MA) * f_ψ z.1 := mul_one _
  have hfub := MeasureTheory.integral_integral_swap hK_int
  have hrhs_zero : ∫ φ₀ in Ioc 0 (2 * π), ∫ r in Ioo r_p R, K2 r φ₀ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun φ₀ _ => ?_
    have hpull : ∫ r in Ioo r_p R, K2 r φ₀ =
        (∫ r in Ioo r_p R, (Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) +
          f_ψ r * (Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r))) * trig φ₀ :=
      MeasureTheory.integral_mul_const (trig φ₀) _
    rw [hpull, hray_zero φ₀, zero_mul]
  have hlhs_eq : ∫ r in Ioo r_p R, ∫ φ₀ in Ioc 0 (2 * π), K2 r φ₀ =
      2 * ∫ r in Ioo r_p R,
        (sgn * Real.sin ((k : ℝ) * ψ r) * ar_dual r +
          Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hAr_c : Continuous (Ar r) := by
      have hAc : Continuous (fun φ => A (r • u_e φ)) :=
        hA.comp_continuous (continuous_const.smul hu_cont) fun φ => by
          have hnrm : ‖r • u_e φ‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hr.1).le, hu_norm, mul_one]
          exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hr.2.le,
            by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact (hr₀rp.trans hr.1).le⟩
      exact hAc.inner hu_cont
    have hAp_c : Continuous (Ap r) := by
      have hAc : Continuous (fun φ => A (r • u_e φ)) :=
        hA.comp_continuous (continuous_const.smul hu_cont) fun φ => by
          have hnrm : ‖r • u_e φ‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hr.1).le, hu_norm, mul_one]
          exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hr.2.le,
            by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact (hr₀rp.trans hr.1).le⟩
      exact continuous_const.mul (hAc.inner hw_cont)
    have hAr_per : Function.Periodic (Ar r) (2 * π) := fun φ => by
      simp only [Ar, u_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hAp_per : Function.Periodic (Ap r) (2 * π) := fun φ => by
      simp only [Ap, u_e, w_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hdiff := plane_fourier_shift_diff hAr_c hAr_per k isSin (ψ r)
    have hcomb := plane_fourier_shift_combine hAp_c hAp_per k isSin (ψ r)
    rw [← intervalIntegral.integral_of_le h2pi.le]
    have hi1 : IntervalIntegrable (fun φ₀ => (Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) * trig φ₀)
        volume 0 (2 * π) :=
      (((hAr_c.comp (continuous_id.add continuous_const)).sub
        (hAr_c.comp (continuous_id.sub continuous_const))).mul htrig_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun φ₀ => f_ψ r * ((Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r)) * trig φ₀)) volume 0 (2 * π) :=
      (continuous_const.mul (((hAp_c.comp (continuous_id.add continuous_const)).add
        (hAp_c.comp (continuous_id.sub continuous_const))).mul htrig_cont)).intervalIntegrable _ _
    have hsplit : ∫ φ₀ in (0 : ℝ)..2 * π, K2 r φ₀ =
        (∫ φ₀ in (0 : ℝ)..2 * π, (Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) * trig φ₀) +
          f_ψ r * ∫ φ₀ in (0 : ℝ)..2 * π, (Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r)) * trig φ₀ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun φ₀ _ => by dsimp only [K2]; ring
    rw [hsplit, hdiff, hcomb]
    dsimp only [sgn, ar_dual, ap_mode, trig, dual]
    split_ifs <;> ring
  have hzero_sum : ∫ r in Ioo r_p R,
      (sgn * Real.sin ((k : ℝ) * ψ r) * ar_dual r +
        Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) = 0 := by
    have h2 : 2 * ∫ r in Ioo r_p R,
        (sgn * Real.sin ((k : ℝ) * ψ r) * ar_dual r +
          Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) = 0 := by
      rw [← hlhs_eq, hfub, hrhs_zero]
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  -- Apply `ibp_sin_psi_mode` from D8 to convert the `sin(k ψ r)` term to `cos(k ψ r)`!
  have har_cont : ContinuousOn ar_dual (Icc r_p R) := by
    have hj : ContinuousOn (fun z : ℝ × ℝ => Ar z.1 z.2 * dual z.2)
        (Icc r_p R ×ˢ Icc 0 (2 * π)) :=
      (hA_joint.inner (hu_cont.comp continuous_snd).continuousOn).mul
        (hdual_cont.comp continuous_snd).continuousOn
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hj
    refine Metric.continuousOn_iff.2 fun r hr δ hδ => ?_
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (2 * π + 1))
      (div_pos hδ (by positivity))
    refine ⟨η, hηpos, fun r' hr' hrr' => ?_⟩
    rw [Real.dist_eq]
    have hc_r : ContinuousOn (fun φ => Ar r φ * dual φ) (Icc 0 (2 * π)) :=
      hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr, hφ⟩
    have hc_r' : ContinuousOn (fun φ => Ar r' φ * dual φ) (Icc 0 (2 * π)) :=
      hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr', hφ⟩
    dsimp only [ar_dual]
    rw [← intervalIntegral.integral_sub (hc_r'.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
      (hc_r.intervalIntegrable_of_Icc (μ := volume) h2pi.le)]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans_lt ?_
    have hmon := intervalIntegral.integral_mono_on h2pi.le
      ((hc_r'.sub hc_r).abs.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
      (intervalIntegrable_const (μ := volume) (c := δ / (2 * π + 1))) fun φ hφ => by
        have hd : dist (r', φ) (r, φ) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hrr'
        exact (by simpa [Real.dist_eq] using (hη (r', φ) ⟨hr', hφ⟩ (r, φ) ⟨hr, hφ⟩ hd).le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
    calc ∫ φ in (0 : ℝ)..2 * π, |Ar r' φ * dual φ - Ar r φ * dual φ|
        ≤ 2 * π * (δ / (2 * π + 1)) := hmon
      _ < (2 * π + 1) * (δ / (2 * π + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hap_cont : ContinuousOn ap_mode (Icc r_p R) := by
    have hj : ContinuousOn (fun z : ℝ × ℝ => Ap z.1 z.2 * trig z.2)
        (Icc r_p R ×ˢ Icc 0 (2 * π)) :=
      (continuousOn_fst.mul (hA_joint.inner (hw_cont.comp continuous_snd).continuousOn)).mul
        (htrig_cont.comp continuous_snd).continuousOn
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hj
    refine Metric.continuousOn_iff.2 fun r hr δ hδ => ?_
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (2 * π + 1))
      (div_pos hδ (by positivity))
    refine ⟨η, hηpos, fun r' hr' hrr' => ?_⟩
    rw [Real.dist_eq]
    have hc_r : ContinuousOn (fun φ => Ap r φ * trig φ) (Icc 0 (2 * π)) :=
      hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr, hφ⟩
    have hc_r' : ContinuousOn (fun φ => Ap r' φ * trig φ) (Icc 0 (2 * π)) :=
      hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr', hφ⟩
    dsimp only [ap_mode]
    rw [← intervalIntegral.integral_sub (hc_r'.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
      (hc_r.intervalIntegrable_of_Icc (μ := volume) h2pi.le)]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans_lt ?_
    have hmon := intervalIntegral.integral_mono_on h2pi.le
      ((hc_r'.sub hc_r).abs.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
      (intervalIntegrable_const (μ := volume) (c := δ / (2 * π + 1))) fun φ hφ => by
        have hd : dist (r', φ) (r, φ) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hrr'
        exact (by simpa [Real.dist_eq] using (hη (r', φ) ⟨hr', hφ⟩ (r, φ) ⟨hr, hφ⟩ hd).le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
    calc ∫ φ in (0 : ℝ)..2 * π, |Ap r' φ * trig φ - Ap r φ * trig φ|
        ≤ 2 * π * (δ / (2 * π + 1)) := hmon
      _ < (2 * π + 1) * (δ / (2 * π + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hibp := ibp_sin_psi_mode k hrp.2 hfψ_cont hAi har_cont
  have hU_cont : ContinuousOn (fun r => ∫ t in r..R, ar_dual t) (Icc r_p R) := by
    have h1 : ContinuousOn (fun r => ∫ t in r_p..r, ar_dual t) (Icc r_p R) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
        (f := ar_dual) (by rw [uIcc_of_le hrp.2.le]; exact har_cont.integrableOn_Icc)
      rwa [uIcc_of_le hrp.2.le] at this
    refine ((continuousOn_const (c := ∫ t in r_p..R, ar_dual t)).sub h1).congr fun r hr => ?_
    have hi1 := (har_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
      (μ := volume) hr.1
    have hi2 := (har_cont.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc
      (μ := volume) hr.2
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    simp only [Pi.sub_apply]; linarith
  have hi_sin :
      IntegrableOn (fun r => sgn * Real.sin ((k : ℝ) * ψ r) * ar_dual r) (Ioo r_p R) := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioo_subset_Icc_self
    exact (continuousOn_const.mul (Real.continuous_sin.continuousOn.comp
      (continuousOn_const.mul hψ_cont) (mapsTo_univ _ _))).mul har_cont
  have hi_ap :
      IntegrableOn (fun r => Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) (Ioo r_p R) := by
    obtain ⟨Map, hMap⟩ := isCompact_Icc.exists_bound_of_continuousOn hap_cont
    have hMap_nn : 0 ≤ max Map 0 := le_max_right _ _
    refine ((hAi.mono_set Ioo_subset_Ioc_self).const_mul (max Map 0)).mono' ?_ ?_
    · exact (((Real.continuous_cos.continuousOn.comp (continuousOn_const.mul
        (hψ_cont.mono Ioo_subset_Icc_self)) (mapsTo_univ _ _)).mul
        (hfψ_cont.mono fun _ hr => hr.1)).mul
        (hap_cont.mono Ioo_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hfψ_nn r hr)]
      have h1 : |Real.cos ((k : ℝ) * ψ r)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |ap_mode r| ≤ max Map 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hMap r (Ioo_subset_Icc_self hr))
          (le_max_left _ _)
      calc |Real.cos ((k : ℝ) * ψ r)| * f_ψ r * |ap_mode r|
          ≤ 1 * f_ψ r * max Map 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (hfψ_nn r hr)) h2 (abs_nonneg _)
              (by linarith [hfψ_nn r hr])
        _ = max Map 0 * f_ψ r := by ring
  have hi_u : IntegrableOn
      (fun r => (Real.cos ((k : ℝ) * ψ r) * f_ψ r) * (sgn * (k : ℝ) * ∫ t in r..R, ar_dual t))
      (Ioo r_p R) := by
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
    have hMu_nn : 0 ≤ max Mu 0 := le_max_right _ _
    refine ((hAi.mono_set Ioo_subset_Ioc_self).const_mul
      ((|sgn| * (k : ℝ)) * max Mu 0)).mono' ?_ ?_
    · exact (((Real.continuous_cos.continuousOn.comp (continuousOn_const.mul
        (hψ_cont.mono Ioo_subset_Icc_self)) (mapsTo_univ _ _)).mul
        (hfψ_cont.mono fun _ hr => hr.1)).mul
        (continuousOn_const.mul (hU_cont.mono Ioo_subset_Icc_self))).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hfψ_nn r hr), abs_of_nonneg (a := (k : ℝ)) (Nat.cast_nonneg k)]
      have h1 : |Real.cos ((k : ℝ) * ψ r)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |∫ t in r..R, ar_dual t| ≤ max Mu 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hMu r (Ioo_subset_Icc_self hr))
          (le_max_left _ _)
      calc |Real.cos ((k : ℝ) * ψ r)| * f_ψ r * (|sgn| * (k : ℝ) * |∫ t in r..R, ar_dual t|)
          ≤ 1 * f_ψ r * (|sgn| * (k : ℝ) * max Mu 0) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (hfψ_nn r hr))
              (mul_le_mul_of_nonneg_left h2 (by positivity))
              (by positivity) (by linarith [hfψ_nn r hr])
        _ = |sgn| * (k : ℝ) * max Mu 0 * f_ψ r := by ring
  rw [MeasureTheory.integral_add hi_sin hi_ap] at hzero_sum
  have hsin_eq : ∫ r in Ioo r_p R, sgn * Real.sin ((k : ℝ) * ψ r) * ar_dual r =
      ∫ r in Ioo r_p R,
        (Real.cos ((k : ℝ) * ψ r) * f_ψ r) * (sgn * (k : ℝ) * ∫ t in r..R, ar_dual t) := by
    have h1 : ∫ r in Ioo r_p R, sgn * Real.sin ((k : ℝ) * ψ r) * ar_dual r =
        sgn * ∫ r in Ioo r_p R, Real.sin ((k : ℝ) * ψ r) * ar_dual r := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    rw [h1, hibp, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
  rw [hsin_eq, ← MeasureTheory.integral_add hi_u hi_ap] at hzero_sum
  refine Eq.trans ?_ hzero_sum
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by
    dsimp only [ap_mode, ar_dual, sgn, f_ψ, ψ]; ring

/-- Outer-shell Volterra inversion for 1-forms: vanishing `I₁ A` on outer-shell minimizing curves
forces the exact integrated mode identity `ap_mode r + sgn * k * ∫_r^R ar_dual t dt = 0` for all
`r ∈ [r₀, R]`. -/
theorem outerShell_oneForm_mode_integrated_eq_zero {n : ℝ → ℝ} {R r₀ : ℝ} {e₁ e₂ : V} {A : V → V}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (h : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hA : ContinuousOn A (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        oneFormXRayIntegral A c.γ c.γ' = 0)
    (k : ℕ) (isSin : Bool) :
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    let Ar : ℝ → ℝ → ℝ := fun r φ => inner ℝ (A (r • u_e φ)) (u_e φ)
    let Ap : ℝ → ℝ → ℝ := fun r φ => r * inner ℝ (A (r • u_e φ)) (w_e φ)
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let dual : ℝ → ℝ := fun φ => if isSin then Real.cos ((k : ℝ) * φ) else Real.sin ((k : ℝ) * φ)
    let sgn : ℝ := if isSin then -1 else 1
    ∀ r ∈ Icc r₀ R,
      (∫ φ in (0 : ℝ)..2 * π, Ap r φ * trig φ) +
        sgn * (k : ℝ) * (∫ t in r..R, ∫ φ in (0 : ℝ)..2 * π, Ar t φ * dual φ) = 0 := by
  dsimp only
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := h.exists_rho_deriv_lip
  have hn := h.simple.cont
  have hanti := h.simple.angle_strictAnti.antitoneOn
  have hm := h.simple.strictMono hR
  set P := rho n R
  set ε := rho n r₀
  have hε0 : 0 < ε := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0; rwa [rho_zero] at this
  have hεP : ε < P := hm ⟨hr₀0.le, hr₀R.le⟩ ⟨hR.le, le_rfl⟩ hr₀R
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let Ar : ℝ → ℝ → ℝ := fun r φ => inner ℝ (A (r • u_e φ)) (u_e φ)
  let Ap : ℝ → ℝ → ℝ := fun r φ => r * inner ℝ (A (r • u_e φ)) (w_e φ)
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let dual : ℝ → ℝ := fun φ => if isSin then Real.cos ((k : ℝ) * φ) else Real.sin ((k : ℝ) * φ)
  let sgn : ℝ := if isSin then -1 else 1
  let ap_mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Ap r φ * trig φ
  let ar_dual : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Ar r φ * dual φ
  let M : ℝ → ℝ := fun r => ap_mode r + sgn * (k : ℝ) * ∫ t in r..R, ar_dual t
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have hu_cont : Continuous u_e :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hw_cont : Continuous w_e :=
    (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hdual_cont : Continuous dual := by
    unfold dual; split_ifs
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hA_joint : ContinuousOn (fun z : ℝ × ℝ => A (z.1 • u_e z.2))
      (Icc r₀ R ×ˢ Icc 0 (2 * π)) := by
    refine hA.comp (continuous_fst.smul (hu_cont.comp continuous_snd)).continuousOn fun z hz => ?_
    have hnrm : ‖z.1 • u_e z.2‖ = z.1 := by
      rw [norm_smul, Real.norm_of_nonneg (hr₀0.trans_le hz.1.1).le, hu_norm, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2,
      by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hz.1.1⟩
  have hcont_mode : ∀ (G : ℝ → ℝ → ℝ) (T : ℝ → ℝ),
      ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Icc r₀ R ×ˢ Icc 0 (2 * π)) → Continuous T →
      ContinuousOn (fun r => ∫ φ in (0 : ℝ)..2 * π, G r φ * T φ) (Icc r₀ R) := by
    intro G T hG hT
    have hjoint : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2 * T z.2)
        (Icc r₀ R ×ˢ Icc 0 (2 * π)) := hG.mul (hT.comp continuous_snd).continuousOn
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
    refine Metric.continuousOn_iff.2 fun r hr δ hδ => ?_
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (2 * π + 1))
      (div_pos hδ (by positivity))
    refine ⟨η, hηpos, fun r' hr' hrr' => ?_⟩
    rw [Real.dist_eq]
    have hc_r : ContinuousOn (fun φ => G r φ * T φ) (Icc 0 (2 * π)) :=
      hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr, hφ⟩
    have hc_r' : ContinuousOn (fun φ => G r' φ * T φ) (Icc 0 (2 * π)) :=
      hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr', hφ⟩
    rw [← intervalIntegral.integral_sub (hc_r'.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
      (hc_r.intervalIntegrable_of_Icc (μ := volume) h2pi.le)]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans_lt ?_
    have hmon := intervalIntegral.integral_mono_on h2pi.le
      ((hc_r'.sub hc_r).abs.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
      (intervalIntegrable_const (μ := volume) (c := δ / (2 * π + 1))) fun φ hφ => by
        have hd : dist (r', φ) (r, φ) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hrr'
        exact (by simpa [Real.dist_eq] using (hη (r', φ) ⟨hr', hφ⟩ (r, φ) ⟨hr, hφ⟩ hd).le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
    calc ∫ φ in (0 : ℝ)..2 * π, |G r' φ * T φ - G r φ * T φ|
        ≤ 2 * π * (δ / (2 * π + 1)) := hmon
      _ < (2 * π + 1) * (δ / (2 * π + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hap_cont : ContinuousOn ap_mode (Icc r₀ R) :=
    hcont_mode Ap trig
      (continuous_fst.continuousOn.mul (hA_joint.inner (hw_cont.comp continuous_snd).continuousOn))
      htrig_cont
  have har_cont : ContinuousOn ar_dual (Icc r₀ R) :=
    hcont_mode Ar dual (hA_joint.inner (hu_cont.comp continuous_snd).continuousOn) hdual_cont
  have hM_cont : ContinuousOn M (Icc r₀ R) := by
    have hU : ContinuousOn (fun r => ∫ t in r..R, ar_dual t) (Icc r₀ R) := by
      have h1 : ContinuousOn (fun r => ∫ t in r₀..r, ar_dual t) (Icc r₀ R) := by
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r₀) (b := R)
          (f := ar_dual) (by rw [uIcc_of_le hr₀R.le]; exact har_cont.integrableOn_Icc)
        rwa [uIcc_of_le hr₀R.le] at this
      refine ((continuousOn_const (c := ∫ t in r₀..R, ar_dual t)).sub h1).congr fun r hr => ?_
      have hi1 := (har_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
        (μ := volume) hr.1
      have hi2 := (har_cont.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc
        (μ := volume) hr.2
      have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      simp only [Pi.sub_apply]; linarith
    exact hap_cont.add (continuousOn_const.mul hU)
  have hρinv_shell : ∀ u ∈ Icc ε P, ρinv u ∈ Icc r₀ R := fun u hu => by
    refine ⟨?_, (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1.2⟩
    have h0 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
    rw [← h0]; exact hρinv_mono.monotoneOn ⟨hε0.le, hεP.le⟩ ⟨hε0.le.trans hu.1, hu.2⟩ hu.1
  have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw =>
    mul_pos (hr₀0.trans_le (hρinv_shell w hw).1)
      (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
  have hn_pos_shell : ∀ r ∈ Icc r₀ R, 0 < n r := fun r hr => by
    have hr0 : 0 < r := hr₀0.trans_le hr.1
    have hρr : 0 < r * n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr0.le, hr.2⟩ hr0; rwa [rho_zero] at this
    exact pos_of_mul_pos_right hρr hr0.le
  -- Reuse D6's public `plane_mode_volterra_eq_zero` with `Mtilde r = M r / (r^2 * n r ^ 2)`!
  let Mtilde : ℝ → ℝ := fun r => M r / (r ^ 2 * n r ^ 2)
  let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * Mtilde (ρinv u)
  have hMtilde_cont : ContinuousOn Mtilde (Icc r₀ R) :=
    hM_cont.div ((continuousOn_id.pow 2).mul ((hn.mono (Icc_subset_Icc_left hr₀0.le)).pow 2))
      fun r hr => mul_ne_zero (pow_ne_zero 2 (hr₀0.trans_le hr.1).ne')
        (pow_ne_zero 2 (hn_pos_shell r hr).ne')
  have hH_cont : ContinuousOn H (Icc ε P) := by
    have hρinv_ε : ContinuousOn ρinv (Icc ε P) := hρinv_cont.mono (Icc_subset_Icc_left hε0.le)
    have h1 : ContinuousOn (fun u => n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) (Icc ε P) :=
      (((hn.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).pow 2).mul
        hρinv_ε).div
        (hρ'c.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1)
        fun u hu => (hρ'pos _ (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).ne'
    exact h1.mul (hMtilde_cont.comp hρinv_ε hρinv_shell)
  have hVolterra_open : ∀ p ∈ Ioo ε P,
      ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
    intro p hp_o
    have hp : p ∈ Ioo 0 P := ⟨hε0.trans hp_o.1, hp_o.2⟩
    have hπ : rayAngle n R p < π := ((h.simple.exists_angle_inv hR).1 p hp).2
    obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
    have hr₀rp : r₀ < turn n R p := by
      have h1 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
      have h2 : ρinv p = turn n R p :=
        calc ρinv p = ρinv (rho n (turn n R p)) := by rw [hρrp]
          _ = turn n R p := hρinv_left (turn n R p) ⟨hrp.1.le, hrp.2.le⟩
      rw [← h1, ← h2]
      exact hρinv_mono ⟨hε0.le, hεP.le⟩ ⟨hp.1.le, hp.2.le⟩ hp_o.1
    have hrad := outerShell_oneForm_mode_radial_eq_zero hR hr₀0 hn hρd hρ'c hρ'pos hanti hp hπ
      hr₀rp he₁ he₂ he₁₂ hA hxray k isSin
    have hrad_std : ∫ r in Ioo (turn n R p) R,
        (Real.cos ((k : ℝ) * (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * Mtilde r = 0 := by
      have hpmul : p * ∫ r in Ioo (turn n R p) R,
          (Real.cos ((k : ℝ) * (∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))) *
            (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * Mtilde r = 0 := by
        rw [← MeasureTheory.integral_const_mul]
        refine Eq.trans ?_ hrad
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hr0 : 0 < r := hrp.1.trans hr.1
        have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
        have hnr : 0 < n r := hn_pos_shell r ⟨(hr₀rp.trans hr.1).le, hr.2.le⟩
        dsimp only [Mtilde, M, ap_mode, ar_dual, Ap, Ar, trig, dual, u_e, w_e, sgn]
        rw [rhoE_eq (n := n) hrI]
        field_simp [hr0.ne', hnr.ne']
      exact (mul_eq_zero.1 hpmul).resolve_left hp.1.ne'
    exact plane_mode_volterra_eq_zero hR hn hρd hρ'c hρ'pos hρinv_left hp k hrad_std
  have hM_gt : ∀ r' ∈ Ioc r₀ R, M r' = 0 := fun r' hr' => by
    have hr'0 : 0 < r' := hr₀0.trans hr'.1
    have hr'I : r' ∈ Icc 0 R := ⟨hr'0.le, hr'.2⟩
    set ε' := (ε + rho n r') / 2
    have hρr'_gt : ε < rho n r' := hm ⟨hr₀0.le, hr₀R.le⟩ hr'I hr'.1
    have hρr'_le : rho n r' ≤ P := hm.monotoneOn hr'I ⟨hR.le, le_rfl⟩ hr'.2
    have hε'_gt : ε < ε' := by dsimp only [ε']; linarith
    have hε'_0 : 0 < ε' := hε0.trans hε'_gt
    have hε'_lt_r' : ε' < rho n r' := by dsimp only [ε']; linarith
    have hε'_P : ε' < P := hε'_lt_r'.trans_le hρr'_le
    have hH0 := volterra_abel_cos_eq_zero k hε'_0 hε'_P hLq_nn
      (hq_cont.mono (Icc_subset_Icc_left hε'_0.le))
      (fun w hw => hq_pos_ε w ⟨hε'_gt.le.trans hw.1, hw.2⟩)
      (fun w₁ hw₁ w₂ hw₂ =>
        hq_lip w₁ ⟨hε'_0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε'_0.le.trans hw₂.1, hw₂.2⟩)
      (hH_cont.mono (Icc_subset_Icc_left hε'_gt.le))
      (fun p hp => hVolterra_open p ⟨hε'_gt.trans_le hp.1, hp.2⟩)
      (rho n r') ⟨hε'_lt_r'.le, hρr'_le⟩
    dsimp only [H, Mtilde] at hH0
    rw [hρinv_left r' hr'I] at hH0
    have hnr' : 0 < n r' := hn_pos_shell r' ⟨hr'.1.le, hr'.2⟩
    have hfac1 : n r' ^ 2 * r' / ρ' r' ≠ 0 :=
      (div_pos (mul_pos (sq_pos_of_pos hnr') hr'0) (hρ'pos r' hr'I)).ne'
    have hdiv0 : M r' / (r' ^ 2 * n r' ^ 2) = 0 := (mul_eq_zero.1 hH0).resolve_left hfac1
    exact (div_eq_zero_iff.1 hdiv0).resolve_right
      (mul_ne_zero (pow_ne_zero 2 hr'0.ne') (pow_ne_zero 2 hnr'.ne'))
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · have hlim : Tendsto M (𝓝[>] r₀) (𝓝 (M r₀)) :=
      ((hM_cont r₀ ⟨le_rfl, hr₀R.le⟩).mono_left
        (nhdsWithin_mono r₀ Ioo_subset_Icc_self)).mono_left
        (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hr₀R))
    have hzero_ev : M =ᶠ[𝓝[>] r₀] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT hr₀R] with t ht
      exact hM_gt t ⟨ht.1, ht.2.le⟩
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero_ev.symm)
  · exact hM_gt r ⟨hgt, hr.2⟩

/-- **Tangential boundary vanishing from outer-shell grazing rays:** evaluating
`outerShell_oneForm_mode_integrated_eq_zero` at `r = R` forces `⟨A x, w⟩ = 0` for every
boundary point `x ∈ S²_R` and every tangent vector `w ⊥ x`. -/
theorem outerShell_oneForm_bdry_tan_zero {n : ℝ → ℝ} {R r₀ : ℝ} {A : V → V}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (h : IsC2SimpleHerglotzRadial n R)
    (hA : ContinuousOn A (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        oneFormXRayIntegral A c.γ c.γ' = 0)
    {x w : V} (hx : x ∈ Metric.sphere (0 : V) R) (hwx : inner ℝ x w = 0) :
    inner ℝ (A x) w = 0 := by
  by_cases hw0 : w = 0
  · simp [hw0]
  have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  let e₁ : V := R⁻¹ • x
  let e₂ : V := ‖w‖⁻¹ • w
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hnx,
      inv_mul_cancel₀ hR.ne']
  have he₂ : ‖e₂‖ = 1 := by
    dsimp only [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnw.le),
      inv_mul_cancel₀ hnw.ne']
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    dsimp only [e₁, e₂]; rw [inner_smul_left, inner_smul_right, hwx, mul_zero, mul_zero]
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let g : ℝ → ℝ := fun φ => R * inner ℝ (A (R • u_e φ)) (w_e φ)
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have hg_cont : ContinuousOn g (Icc 0 (2 * π)) := by
    have hu_c : Continuous u_e :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hw_c : Continuous w_e :=
      (Real.continuous_sin.neg.smul continuous_const).add
        (Real.continuous_cos.smul continuous_const)
    have hA_c : ContinuousOn (fun φ => A (R • u_e φ)) (Icc 0 (2 * π)) :=
      hA.comp (continuous_const.smul hu_c).continuousOn fun φ _ => by
        have hnrm : ‖R • u_e φ‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
        exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm],
          by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hr₀R.le⟩
    exact continuousOn_const.mul (hA_c.inner hw_c.continuousOn)
  have hmode : ∀ (k : ℕ) (isSin : Bool),
      ∫ φ in (0 : ℝ)..2 * π,
        g φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)) = 0 := by
    intro k isSin
    have h0 := outerShell_oneForm_mode_integrated_eq_zero hR hr₀0 hr₀R h he₁ he₂ he₁₂ hA hxray
      k isSin R ⟨hr₀R.le, le_rfl⟩
    simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using h0
  have hg0 : g 0 = 0 := eq_zero_of_fourier_cos_sin_eq_zero hg_cont
    (fun k => by simpa using hmode k false) (fun k => by simpa using hmode k true)
    0 ⟨le_rfl, by positivity⟩
  dsimp only [g, u_e, w_e] at hg0
  simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero, zero_add] at hg0
  have hRe1 : R • e₁ = x := by dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [hRe1] at hg0
  have he2_0 : inner ℝ (A x) e₂ = 0 := (mul_eq_zero.1 hg0).resolve_left hR.ne'
  have hw_eq : w = ‖w‖ • e₂ := by
    dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]
  rw [hw_eq, inner_smul_right, he2_0, mul_zero]

private lemma outerShell_oneForm_plane_curl_zero {n : ℝ → ℝ} {R r₀ : ℝ} {e₁ e₂ : V}
    {A : V → V} {DA : V → V →L[ℝ] V}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (h : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hA : IsC1VectorFieldOnBall A DA R)
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        oneFormXRayIntegral A c.γ c.γ' = 0) :
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    ∀ r ∈ Ioo r₀ R, ∀ φ : ℝ,
      inner ℝ (DA (r • u_e φ) (u_e φ)) (w_e φ) = inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) := by
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let Ar : ℝ → ℝ → ℝ := fun r φ => inner ℝ (A (r • u_e φ)) (u_e φ)
  let Ap : ℝ → ℝ → ℝ := fun r φ => r * inner ℝ (A (r • u_e φ)) (w_e φ)
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have hw_norm : ∀ φ : ℝ, ‖w_e φ‖ = 1 := fun φ => by
    have hsq : ‖w_e φ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hu_cont : Continuous u_e :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hw_cont : Continuous w_e :=
    (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
  have hA_at : ∀ x ∈ Metric.ball (0 : V) R, HasFDerivAt A (DA x) x := fun x hx =>
    (hA.hasFDeriv x (Metric.ball_subset_closedBall hx)).hasFDerivAt
      (Metric.closedBall_mem_nhds_of_mem hx)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  dsimp only
  intro r hr
  have hr0 : 0 < r := hr₀0.trans hr.1
  let g_curl : ℝ → ℝ := fun φ =>
    r * (inner ℝ (DA (r • u_e φ) (u_e φ)) (w_e φ) - inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ))
  have hg_cont : ContinuousOn g_curl (Icc 0 (2 * π)) := by
    have hDA_c : ContinuousOn (fun φ => DA (r • u_e φ)) (Icc 0 (2 * π)) :=
      hA.cont_DA.comp (continuous_const.smul hu_cont).continuousOn fun φ _ => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
          hu_norm, mul_one]; exact hr.2.le
    exact continuousOn_const.mul
      (((hDA_c.clm_apply hu_cont.continuousOn).inner hw_cont.continuousOn).sub
        ((hDA_c.clm_apply hw_cont.continuousOn).inner hu_cont.continuousOn))
  have hmode : ∀ (k : ℕ) (isSin : Bool),
      ∫ φ in (0 : ℝ)..2 * π,
        g_curl φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)) = 0 := by
    intro k isSin
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let dual : ℝ → ℝ := fun φ => if isSin then Real.cos ((k : ℝ) * φ) else Real.sin ((k : ℝ) * φ)
    let sgn : ℝ := if isSin then -1 else 1
    have htrig_cont : Continuous trig := by
      unfold trig; split_ifs
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hdual_cont : Continuous dual := by
      unfold dual; split_ifs
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    let δ := min ((r - r₀) / 2) ((R - r) / 2)
    have hδ0 : 0 < δ := lt_min (half_pos (sub_pos.2 hr.1)) (half_pos (sub_pos.2 hr.2))
    let a0 := r - δ
    let b0 := r + δ
    have ha0_gt : r₀ < a0 := by linarith [min_le_left ((r - r₀) / 2) ((R - r) / 2)]
    have ha0_pos : 0 < a0 := hr₀0.trans ha0_gt
    have hb0_lt : b0 < R := by linarith [min_le_right ((r - r₀) / 2) ((R - r) / 2)]
    have hIoo_mem : Ioo a0 b0 ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
    have hAp_d : ∀ s ∈ Ioo a0 b0, ∀ φ : ℝ,
        HasDerivAt (fun t => Ap t φ * trig φ)
          ((inner ℝ (A (s • u_e φ)) (w_e φ) +
            s * inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)) * trig φ) s := by
      intro s hs φ
      have hs0 : 0 < s := ha0_pos.trans hs.1
      have hsb : s • u_e φ ∈ Metric.ball (0 : V) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le,
          hu_norm, mul_one]; exact hs.2.trans hb0_lt
      have hd_ray : HasDerivAt (fun t : ℝ => t • u_e φ) (u_e φ) s := by
        simpa using (hasDerivAt_id' s).smul_const (u_e φ)
      have hd_A : HasDerivAt (fun t => A (t • u_e φ)) (DA (s • u_e φ) (u_e φ)) s :=
        (hA_at (s • u_e φ) hsb).comp_hasDerivAt s hd_ray
      have hd_in : HasDerivAt (fun t => inner ℝ (A (t • u_e φ)) (w_e φ))
          (inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)) s := by
        simpa using hd_A.inner ℝ (hasDerivAt_const s (w_e φ))
      have hd_Ap : HasDerivAt (fun t => Ap t φ)
          (inner ℝ (A (s • u_e φ)) (w_e φ) + s * inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)) s := by
        have h1 := (hasDerivAt_id' s).mul hd_in
        convert h1 using 1; ring
      exact hd_Ap.mul_const (trig φ)
    have hray_c : Continuous (fun z : ℝ × ℝ => z.1 • u_e z.2) :=
      continuous_fst.smul (hu_cont.comp continuous_snd)
    obtain ⟨MA, hMA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hA.cont_A.comp hray_c.continuousOn
        fun z (hz : z ∈ Icc a0 b0 ×ˢ Icc 0 (2 * π)) => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (ha0_pos.le.trans hz.1.1), hu_norm, mul_one]
          exact hz.1.2.trans hb0_lt.le)
    obtain ⟨MDA, hMDA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hA.cont_DA.comp hray_c.continuousOn
        fun z (hz : z ∈ Icc a0 b0 ×ˢ Icc 0 (2 * π)) => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (ha0_pos.le.trans hz.1.1), hu_norm, mul_one]
          exact hz.1.2.trans hb0_lt.le)
    have hMA_nn : 0 ≤ MA :=
      (norm_nonneg _).trans (hMA (r, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, h2pi.le⟩⟩)
    have hMDA_nn : 0 ≤ MDA :=
      (norm_nonneg _).trans (hMDA (r, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, h2pi.le⟩⟩)
    let F_ap : ℝ → ℝ → ℝ := fun s φ => Ap s φ * trig φ
    let F'_ap : ℝ → ℝ → ℝ := fun s φ =>
      (inner ℝ (A (s • u_e φ)) (w_e φ) + s * inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)) * trig φ
    have hd_ap_int : HasDerivAt (fun s => ∫ φ in (0 : ℝ)..2 * π, F_ap s φ)
        (∫ φ in (0 : ℝ)..2 * π, F'_ap r φ) r := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F_ap) (F' := F'_ap) (bound := fun _ => MA + R * MDA) hIoo_mem ?_ ?_ ?_ ?_
        (intervalIntegrable_const (μ := volume)) ?_).2
      · filter_upwards [hIoo_mem] with s hs
        have hc : ContinuousOn (F_ap s) (Icc 0 (2 * π)) := by
          have hcA : ContinuousOn (fun φ => A (s • u_e φ)) (Icc 0 (2 * π)) :=
            hA.cont_A.comp (continuous_const.smul hu_cont).continuousOn fun φ _ => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (ha0_pos.trans hs.1).le, hu_norm, mul_one]
              exact (hs.2.trans hb0_lt).le
          exact (continuousOn_const.mul (hcA.inner hw_cont.continuousOn)).mul
            htrig_cont.continuousOn
        rw [uIoc_of_le h2pi.le]
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · have hc : ContinuousOn (F_ap r) (Icc 0 (2 * π)) := by
          have hcA : ContinuousOn (fun φ => A (r • u_e φ)) (Icc 0 (2 * π)) :=
            hA.cont_A.comp (continuous_const.smul hu_cont).continuousOn fun φ _ => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
                hu_norm, mul_one]; exact hr.2.le
          exact (continuousOn_const.mul (hcA.inner hw_cont.continuousOn)).mul
            htrig_cont.continuousOn
        exact hc.intervalIntegrable_of_Icc (μ := volume) h2pi.le
      · have hc : ContinuousOn (F'_ap r) (Icc 0 (2 * π)) := by
          have hcA : ContinuousOn (fun φ => A (r • u_e φ)) (Icc 0 (2 * π)) :=
            hA.cont_A.comp (continuous_const.smul hu_cont).continuousOn fun φ _ => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
                hu_norm, mul_one]; exact hr.2.le
          have hcDA : ContinuousOn (fun φ => DA (r • u_e φ)) (Icc 0 (2 * π)) :=
            hA.cont_DA.comp (continuous_const.smul hu_cont).continuousOn fun φ _ => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
                hu_norm, mul_one]; exact hr.2.le
          exact ((hcA.inner hw_cont.continuousOn).add
            (continuousOn_const.mul ((hcDA.clm_apply hu_cont.continuousOn).inner
              hw_cont.continuousOn))).mul htrig_cont.continuousOn
        rw [uIoc_of_le h2pi.le]
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · refine Filter.Eventually.of_forall fun φ hφ s hs => ?_
        rw [uIoc_of_le h2pi.le] at hφ
        have hφc : φ ∈ Icc 0 (2 * π) := Ioc_subset_Icc_self hφ
        rw [Real.norm_eq_abs]
        dsimp only [F'_ap]
        rw [abs_mul]
        have htr : |trig φ| ≤ 1 := by
          dsimp only [trig]; split_ifs
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
        have h1 : |inner ℝ (A (s • u_e φ)) (w_e φ)| ≤ MA :=
          (abs_real_inner_le_norm _ _).trans
            (by rw [hw_norm, mul_one]; exact hMA (s, φ) ⟨Ioo_subset_Icc_self hs, hφc⟩)
        have h2 : |s * inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)| ≤ R * MDA := by
          rw [abs_mul, abs_of_nonneg (ha0_pos.trans hs.1).le]
          have hda : |inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)| ≤ MDA :=
            (abs_real_inner_le_norm _ _).trans <| by
              rw [hw_norm, mul_one]
              exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
                rw [hu_norm, mul_one]; exact hMDA (s, φ) ⟨Ioo_subset_Icc_self hs, hφc⟩
          exact mul_le_mul (hs.2.trans hb0_lt).le hda (abs_nonneg _) hR.le
        have hsum : |inner ℝ (A (s • u_e φ)) (w_e φ) +
            s * inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)| ≤ MA + R * MDA :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
        calc |inner ℝ (A (s • u_e φ)) (w_e φ) +
                s * inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)| * |trig φ|
            ≤ (MA + R * MDA) * 1 := mul_le_mul hsum htr (abs_nonneg _) (by positivity)
          _ = MA + R * MDA := mul_one _
      · refine Filter.Eventually.of_forall fun φ _ s hs => ?_
        exact hAp_d s hs φ
    let ar_dual : ℝ → ℝ := fun t => ∫ φ in (0 : ℝ)..2 * π, Ar t φ * dual φ
    have har_cont : ContinuousOn ar_dual (Icc 0 R) := by
      have hj : ContinuousOn (fun z : ℝ × ℝ => Ar z.1 z.2 * dual z.2)
          (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
        ((hA.cont_A.comp hray_c.continuousOn fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.1.1,
              hu_norm, mul_one]; exact hz.1.2).inner
          (hu_cont.comp continuous_snd).continuousOn).mul
          (hdual_cont.comp continuous_snd).continuousOn
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hj
      refine Metric.continuousOn_iff.2 fun t ht ε' hε' => ?_
      obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (ε' / (2 * π + 1))
        (div_pos hε' (by positivity))
      refine ⟨η, hηpos, fun t' ht' htt' => ?_⟩
      rw [Real.dist_eq]
      have hc_t : ContinuousOn (fun φ => Ar t φ * dual φ) (Icc 0 (2 * π)) :=
        hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨ht, hφ⟩
      have hc_t' : ContinuousOn (fun φ => Ar t' φ * dual φ) (Icc 0 (2 * π)) :=
        hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨ht', hφ⟩
      dsimp only [ar_dual]
      rw [← intervalIntegral.integral_sub (hc_t'.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
        (hc_t.intervalIntegrable_of_Icc (μ := volume) h2pi.le)]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans_lt ?_
      have hmon := intervalIntegral.integral_mono_on h2pi.le
        ((hc_t'.sub hc_t).abs.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
        (intervalIntegrable_const (μ := volume) (c := ε' / (2 * π + 1))) fun φ hφ => by
          have hd : dist (t', φ) (t, φ) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact htt'
          exact (by simpa [Real.dist_eq] using (hη (t', φ) ⟨ht', hφ⟩ (t, φ) ⟨ht, hφ⟩ hd).le)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
      calc ∫ φ in (0 : ℝ)..2 * π, |Ar t' φ * dual φ - Ar t φ * dual φ|
          ≤ 2 * π * (ε' / (2 * π + 1)) := hmon
        _ < (2 * π + 1) * (ε' / (2 * π + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε' (by positivity))
        _ = ε' := mul_div_cancel₀ ε' (by positivity)
    have hd_U : HasDerivAt (fun s => ∫ t in s..R, ar_dual t) (-ar_dual r) r := by
      have hftc := intervalIntegral.integral_hasDerivAt_right
        ((har_cont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc
          (μ := volume) hr0.le)
        ((har_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr0, hr.2⟩)
        (har_cont.continuousAt (Icc_mem_nhds hr0 hr.2))
      have hev : (fun s => ∫ t in s..R, ar_dual t) =ᶠ[𝓝 r]
          fun s => (∫ t in (0 : ℝ)..R, ar_dual t) - ∫ t in (0 : ℝ)..s, ar_dual t := by
        filter_upwards [Ioo_mem_nhds hr0 hr.2] with s hs
        have hi1 := (har_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc
          (μ := volume) hs.1.le
        have hi2 := (har_cont.mono (Icc_subset_Icc_left hs.1.le)).intervalIntegrable_of_Icc
          (μ := volume) hs.2.le
        have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        linarith
      exact (hftc.const_sub (∫ t in (0 : ℝ)..R, ar_dual t)).congr_of_eventuallyEq hev
    have hd_sum : HasDerivAt
        (fun s => (∫ φ in (0 : ℝ)..2 * π, F_ap s φ) +
          sgn * (k : ℝ) * ∫ t in s..R, ar_dual t)
        ((∫ φ in (0 : ℝ)..2 * π, F'_ap r φ) + -(sgn * (k : ℝ) * ar_dual r)) r := by
      have h1 := hd_U.const_mul (sgn * (k : ℝ))
      convert hd_ap_int.add h1 using 1; ring
    have hzero_ev : (fun s => (∫ φ in (0 : ℝ)..2 * π, F_ap s φ) +
        sgn * (k : ℝ) * ∫ t in s..R, ar_dual t) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact outerShell_oneForm_mode_integrated_eq_zero hR hr₀0 hr₀R h he₁ he₂ he₁₂
        (hA.cont_A.mono sdiff_subset) hxray k isSin s ⟨hs.1.le, hs.2.le⟩
    have hd_zero : (∫ φ in (0 : ℝ)..2 * π, F'_ap r φ) + -(sgn * (k : ℝ) * ar_dual r) = 0 :=
      (hd_sum.congr_of_eventuallyEq hzero_ev.symm).unique (hasDerivAt_const r (0 : ℝ))
    -- IBP in `φ ∈ [0, 2π]`
    have hAr_φ_d : ∀ φ : ℝ,
        HasDerivAt (Ar r)
          (r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) + inner ℝ (A (r • u_e φ)) (w_e φ)) φ := by
      intro φ
      have hrb : r • u_e φ ∈ Metric.ball (0 : V) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
          hu_norm, mul_one]; exact hr.2
      have hu_d : HasDerivAt u_e (w_e φ) φ :=
        ((Real.hasDerivAt_cos φ).smul_const e₁).add ((Real.hasDerivAt_sin φ).smul_const e₂)
      have hru_d : HasDerivAt (fun θ => r • u_e θ) (r • w_e φ) φ := hu_d.const_smul r
      have hA_d : HasDerivAt (fun θ => A (r • u_e θ)) (DA (r • u_e φ) (r • w_e φ)) φ :=
        (hA_at (r • u_e φ) hrb).comp_hasDerivAt φ hru_d
      have hin := hA_d.inner ℝ hu_d
      rw [map_smul, inner_smul_left] at hin
      simpa only [conj_trivial, add_comm] using hin
    have htrig_d : ∀ φ : ℝ, HasDerivAt trig (-(sgn * (k : ℝ)) * dual φ) φ := fun φ => by
      dsimp only [trig, dual, sgn]; split_ifs
      · exact ((Real.hasDerivAt_sin ((k : ℝ) * φ)).comp φ
          ((hasDerivAt_id' φ).const_mul (k : ℝ))).congr_deriv (by ring)
      · exact ((Real.hasDerivAt_cos ((k : ℝ) * φ)).comp φ
          ((hasDerivAt_id' φ).const_mul (k : ℝ))).congr_deriv (by ring)
    have hc_Ar' : Continuous (fun φ =>
        r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) + inner ℝ (A (r • u_e φ)) (w_e φ)) := by
      have hcA : Continuous (fun φ => A (r • u_e φ)) :=
        hA.cont_A.comp_continuous (continuous_const.smul hu_cont) fun φ => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
            hu_norm, mul_one]; exact hr.2.le
      have hcDA : Continuous (fun φ => DA (r • u_e φ)) :=
        hA.cont_DA.comp_continuous (continuous_const.smul hu_cont) fun φ => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
            hu_norm, mul_one]; exact hr.2.le
      exact (continuous_const.mul ((hcDA.clm_apply hw_cont).inner hu_cont)).add (hcA.inner hw_cont)
    have hibp_φ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 2 * π) (u := Ar r) (v := trig)
      (fun φ _ => hAr_φ_d φ) (fun φ _ => htrig_d φ)
      (hc_Ar'.intervalIntegrable _ _) ((continuous_const.mul hdual_cont).intervalIntegrable _ _)
    have hper_end : Ar r (2 * π) * trig (2 * π) - Ar r 0 * trig 0 = 0 := by
      have hAr2 : Ar r (2 * π) = Ar r 0 := by
        simp only [Ar, u_e, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
      have htr2 : trig (2 * π) = trig 0 := by
        dsimp only [trig]; split_ifs
        · rw [mul_zero, Real.sin_zero, show (k : ℝ) * (2 * π) = 0 + (k : ℝ) * (2 * π) by ring,
            Real.sin_add_nat_mul_two_pi, Real.sin_zero]
        · rw [mul_zero, Real.cos_zero, show (k : ℝ) * (2 * π) = 0 + (k : ℝ) * (2 * π) by ring,
            Real.cos_add_nat_mul_two_pi, Real.cos_zero]
      rw [hAr2, htr2, sub_self]
    rw [hper_end, zero_sub] at hibp_φ
    have hsg_eq : ∫ φ in (0 : ℝ)..2 * π, Ar r φ * (-(sgn * (k : ℝ)) * dual φ) =
        -(sgn * (k : ℝ) * ar_dual r) := by
      dsimp only [ar_dual]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun φ _ => by ring
    rw [hsg_eq] at hibp_φ
    have hdiff_int : ∫ φ in (0 : ℝ)..2 * π, g_curl φ * trig φ =
        (∫ φ in (0 : ℝ)..2 * π, F'_ap r φ) +
          ∫ φ in (0 : ℝ)..2 * π,
            (r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) + inner ℝ (A (r • u_e φ)) (w_e φ)) *
              (-trig φ) := by
      have hi1 : IntervalIntegrable (F'_ap r) volume 0 (2 * π) := by
        have hcA : Continuous (fun φ => A (r • u_e φ)) :=
          hA.cont_A.comp_continuous (continuous_const.smul hu_cont) fun φ => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
              hu_norm, mul_one]; exact hr.2.le
        have hcDA : Continuous (fun φ => DA (r • u_e φ)) :=
          hA.cont_DA.comp_continuous (continuous_const.smul hu_cont) fun φ => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
              hu_norm, mul_one]; exact hr.2.le
        exact (((hcA.inner hw_cont).add
          (continuous_const.mul ((hcDA.clm_apply hu_cont).inner hw_cont))).mul
          htrig_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun φ => (r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) +
            inner ℝ (A (r • u_e φ)) (w_e φ)) * (-trig φ)) volume 0 (2 * π) :=
        (hc_Ar'.mul htrig_cont.neg).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun φ _ => by dsimp only [g_curl, F'_ap]; ring
    have hneg2 : ∫ φ in (0 : ℝ)..2 * π,
        (r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) + inner ℝ (A (r • u_e φ)) (w_e φ)) *
          (-trig φ) = -(∫ φ in (0 : ℝ)..2 * π,
        (r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) + inner ℝ (A (r • u_e φ)) (w_e φ)) *
          trig φ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun φ _ => by ring
    change ∫ φ in (0 : ℝ)..2 * π, g_curl φ * trig φ = 0
    rw [hdiff_int, hneg2]; linarith
  intro φ
  let k0 : ℤ := ⌊φ / (2 * π)⌋
  let φ' := φ - (k0 : ℝ) * (2 * π)
  have hφ' : φ' ∈ Icc 0 (2 * π) := by
    have hf1 := Int.floor_le (φ / (2 * π))
    have hf2 := Int.lt_floor_add_one (φ / (2 * π))
    exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
      by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
  have hper : g_curl φ = g_curl φ' := by
    simp only [g_curl, u_e, w_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have h0 : g_curl φ' = 0 := eq_zero_of_fourier_cos_sin_eq_zero hg_cont
    (fun k => by simpa using hmode k false) (fun k => by simpa using hmode k true) φ' hφ'
  rw [← hper] at h0
  dsimp only [g_curl] at h0
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hr0.ne')

private lemma outerShell_oneForm_radial_symm {n : ℝ → ℝ} {R r₀ : ℝ}
    {A : V → V} {DA : V → V →L[ℝ] V}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (h : IsC2SimpleHerglotzRadial n R)
    (hA : IsC1VectorFieldOnBall A DA R)
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        oneFormXRayIntegral A c.γ c.γ' = 0)
    (y : V) (hy : y ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀) (v : V) :
    inner ℝ (DA y v) y = inner ℝ (DA y y) v := by
  have hny_gt : r₀ < ‖y‖ := by
    have := hy.2; rwa [Metric.mem_closedBall, dist_zero_right, not_le] at this
  have hny_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
  have hny_pos : 0 < ‖y‖ := hr₀0.trans hny_gt
  let e₁ : V := ‖y‖⁻¹ • y
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hny_pos.le),
      inv_mul_cancel₀ hny_pos.ne']
  have hy_eq : y = ‖y‖ • e₁ := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hny_pos.ne', one_smul]
  let α := inner ℝ v e₁
  let v_perp : V := v - α • e₁
  have hv_orth : inner ℝ e₁ v_perp = 0 := by
    dsimp only [v_perp, α]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁, real_inner_comm]
    ring
  set T := DA y
  by_cases hvp0 : v_perp = 0
  · have hv_y : v = (α * ‖y‖⁻¹) • y := by
      have hv_eq : v = α • e₁ := sub_eq_zero.1 hvp0
      rw [hv_eq]; dsimp only [e₁]; rw [smul_smul]
    rw [hv_y, map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
  · have hnvp_pos : 0 < ‖v_perp‖ := norm_pos_iff.2 hvp0
    let e₂ : V := ‖v_perp‖⁻¹ • v_perp
    have he₂ : ‖e₂‖ = 1 := by
      dsimp only [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnvp_pos.le),
        inv_mul_cancel₀ hnvp_pos.ne']
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by
      dsimp only [e₂]; rw [inner_smul_right, hv_orth, mul_zero]
    have hv_eq : v = α • e₁ + ‖v_perp‖ • e₂ := by
      have h1 : ‖v_perp‖ • e₂ = v_perp := by
        dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hnvp_pos.ne', one_smul]
      rw [h1]; dsimp only [v_perp]; abel
    have hcurl := outerShell_oneForm_plane_curl_zero hR hr₀0 hr₀R h he₁ he₂ he₁₂ hA hxray
      ‖y‖ ⟨hny_gt, hny_lt⟩ 0
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero, zero_add]
      at hcurl
    rw [← hy_eq] at hcurl
    change inner ℝ (T e₁) e₂ = inner ℝ (T e₂) e₁ at hcurl
    have h_alg : ∀ u₁ u₂ : V, inner ℝ (T u₁) u₂ = inner ℝ (T u₂) u₁ →
        inner ℝ (T (α • u₁ + ‖v_perp‖ • u₂)) (‖y‖ • u₁) =
          inner ℝ (T (‖y‖ • u₁)) (α • u₁ + ‖v_perp‖ • u₂) := fun u₁ u₂ hc => by
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, conj_trivial]
      linear_combination ‖y‖ * ‖v_perp‖ * hc.symm
    rw [hv_eq, hy_eq]; exact h_alg e₁ e₂ hcurl

/-- Strictly causal radial-tail scalar potential `φ(x) = -∫_{‖x‖}^R ⟨A(s ω), ω⟩ ds` (`ω = x/‖x‖`),
vanishing identically on `Metric.sphere 0 R` and depending ONLY on `A` on the outer shell
`{‖x‖ ≤ ‖z‖ ≤ R}`! -/
def outerShellPotential (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(∫ s in ‖x‖..R, inner ℝ (A (s • (‖x‖⁻¹ • x))) (‖x‖⁻¹ • x))

/-- **Exact outer-shell gradient theorem for the causal radial-tail potential:** whenever `DA`
satisfies radial symmetry `⟨DA y v, y⟩ = ⟨DA y y, v⟩` on `Metric.ball 0 R \ Metric.closedBall 0 r₀`
and `A` has vanishing tangential boundary trace on `S²_R`, the causal radial-tail potential
`φ = outerShellPotential A R` is continuous on `Metric.closedBall 0 R \ Metric.ball 0 r₀`,
vanishes on `S²_R`, and satisfies `HasFDerivAt φ (innerSL ℝ (A x)) x` on the entire open outer
shell `Metric.ball 0 R \ Metric.closedBall 0 r₀`! -/
private def osUnitDir (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖x‖⁻¹ • x

private def osDUnitDir (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    (innerSL ℝ (osUnitDir x)).smulRight (osUnitDir x))

private def osPotF (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (A (s • osUnitDir x)) (osUnitDir x)

private def osPotDF
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ((innerSL ℝ (osUnitDir x)).comp ((DA (s • osUnitDir x)).comp (s • osDUnitDir x))) +
    (innerSL ℝ (A (s • osUnitDir x))).comp (osDUnitDir x)

private lemma osUnitDir_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖osUnitDir x‖ = 1 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  dsimp only [osUnitDir]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']

omit [CompleteSpace V] in
private lemma osDUnitDir_cont_gen :
    ContinuousOn
      (fun x : V =>
        ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V -
          (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)))
      ({(0 : V)}ᶜ) := by
  have hω : ContinuousOn (fun x : V => ‖x‖⁻¹ • x) ({(0 : V)}ᶜ) :=
    (continuous_norm.continuousOn.inv₀ fun _ hx => norm_ne_zero_iff.2 hx).smul continuousOn_id
  have hin : ContinuousOn (fun x : V => innerSL ℝ (‖x‖⁻¹ • x)) ({(0 : V)}ᶜ) :=
    (innerSL ℝ).continuous.continuousOn.comp hω (mapsTo_univ _ _)
  have hsm : Continuous (fun q : StrongDual ℝ V × V => q.1.smulRight q.2) :=
    (ContinuousLinearMap.smulRightL ℝ V V).isBoundedBilinearMap.continuous
  have hsr : ContinuousOn (fun x : V => (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x))
      ({(0 : V)}ᶜ) := hsm.comp_continuousOn (hin.prodMk hω)
  exact (continuous_norm.continuousOn.inv₀ fun _ hx => norm_ne_zero_iff.2 hx).smul
    (continuousOn_const.sub hsr)

private lemma osDUnitDir_cont :
    ContinuousOn osDUnitDir ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) :=
  osDUnitDir_cont_gen

private lemma outerShellPotential_F_data {R : ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : IsC1VectorFieldOnBall A DA R) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => osPotF A p.1 p.2)
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => osPotDF A DA p.1 p.2)
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) ∧
      (∀ s ∈ Ioo 0 R, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
        HasFDerivAt (osPotF A s) (osPotDF A DA s x) x) := by
  have hω_cont : ContinuousOn osUnitDir ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) :=
    (continuous_norm.continuousOn.inv₀ fun _ hx => norm_ne_zero_iff.2 hx).smul continuousOn_id
  have hdω_cont : ContinuousOn osDUnitDir ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) := osDUnitDir_cont
  have hsω_maps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 • osUnitDir p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := fun p hp => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hp.1.1.le,
      osUnitDir_norm hp.2, mul_one]
    exact hp.1.2
  have hsω_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 • osUnitDir p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
    continuousOn_fst.smul (hω_cont.comp continuousOn_snd fun _ hp => hp.2)
  have hA_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => A (p.1 • osUnitDir p.2))
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) := hA.cont_A.comp hsω_cont hsω_maps
  have hDA_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => DA (p.1 • osUnitDir p.2))
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) := hA.cont_DA.comp hsω_cont hsω_maps
  have hF_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => osPotF A p.1 p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
    hA_p.inner (hω_cont.comp continuousOn_snd fun _ hp => hp.2)
  have hDF_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => osPotDF A DA p.1 p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) := by
    have hcompL : Continuous
        (fun q : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ×
          (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) => q.1.comp q.2) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) ℝ).continuous₂
    have hcompLL : Continuous
        (fun q : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ×
          (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) => q.1.comp q.2) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).continuous₂
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => innerSL ℝ (osUnitDir p.2))
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
      (innerSL ℝ).continuous.continuousOn.comp
        (hω_cont.comp continuousOn_snd fun _ hp => hp.2) (mapsTo_univ _ _)
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 • osDUnitDir p.2)
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
      continuousOn_fst.smul (hdω_cont.comp continuousOn_snd fun _ hp => hp.2)
    have h3 : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (DA (p.1 • osUnitDir p.2)).comp (p.1 • osDUnitDir p.2))
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
      hcompLL.comp_continuousOn (hDA_p.prodMk h2)
    have h4 : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => innerSL ℝ (A (p.1 • osUnitDir p.2)))
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
      (innerSL ℝ).continuous.continuousOn.comp hA_p (mapsTo_univ _ _)
    exact (hcompL.comp_continuousOn (h1.prodMk h3)).add
      (hcompL.comp_continuousOn (h4.prodMk (hdω_cont.comp continuousOn_snd fun _ hp => hp.2)))
  refine ⟨hF_cont, hDF_cont, fun s hs x hx => ?_⟩
  have hω_d : HasFDerivAt osUnitDir (osDUnitDir x) x := hasFDerivAt_unitDir hx
  have hsω_d : HasFDerivAt (fun y => s • osUnitDir y) (s • osDUnitDir x) x := hω_d.const_smul s
  have hball : s • osUnitDir x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1.le,
      osUnitDir_norm hx, mul_one]; exact hs.2
  have hA_d : HasFDerivAt (fun y => A (s • osUnitDir y))
      ((DA (s • osUnitDir x)).comp (s • osDUnitDir x)) x :=
    ((hA.hasFDeriv _ (Metric.ball_subset_closedBall hball)).hasFDerivAt
      (Metric.closedBall_mem_nhds_of_mem hball)).comp x hsω_d
  have hin := hA_d.inner ℝ hω_d
  refine hin.congr_fderiv ?_
  ext d
  simp only [osPotDF, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply]
  rw [real_inner_comm (osUnitDir x)]; ring

theorem outerShellPotential_hasFDerivAt {R r₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hA : IsC1VectorFieldOnBall A DA R)
    (hsymm : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
      ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ (DA y v) y = inner ℝ (DA y y) v)
    (hbdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w : EuclideanSpace ℝ (Fin 3), inner ℝ x w = 0 → inner ℝ (A x) w = 0) :
    ContinuousOn (outerShellPotential A R) (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, outerShellPotential A R x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
        HasFDerivAt (outerShellPotential A R) (innerSL ℝ (A x)) x) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let ωf := osUnitDir
  let dωf := osDUnitDir
  let F := osPotF A
  let DF := osPotDF A DA
  have hω_norm : ∀ x : E3, x ≠ 0 → ‖ωf x‖ = 1 := fun _ hx => osUnitDir_norm hx
  obtain ⟨hF_cont, hDF_cont, hF_diff⟩ := outerShellPotential_F_data hA
  obtain ⟨hJ_c, -, hJ_d⟩ := hasFDerivAt_radialTailIntegral hR hF_cont hDF_cont hF_diff
  have hsub_shell : Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ ⊆
      Metric.closedBall (0 : E3) R \ {0} := fun x hx =>
    ⟨hx.1, fun h0 => hx.2 (by rw [h0]; exact Metric.mem_ball_self hr₀0)⟩
  refine ⟨(hJ_c.mono hsub_shell).neg, fun x hx => ?_, fun x hx => ?_⟩
  · have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp only [outerShellPotential, hnx, intervalIntegral.integral_same, neg_zero]
  · have hnx_gt : r₀ < ‖x‖ := by
      have := hx.2; rwa [Metric.mem_closedBall, dist_zero_right, not_le] at this
    have hnx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hnx_pos : 0 < ‖x‖ := hr₀0.trans hnx_gt
    have hx_ne : x ≠ 0 := norm_pos_iff.1 hnx_pos
    have hJ_at := (hJ_d x ⟨hx.1, hx_ne⟩).neg
    refine hJ_at.congr_fderiv ?_
    ext d
    simp only [neg_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hDF_cont_s : ContinuousOn (fun s => osPotDF A DA s x) (Icc ‖x‖ R) := by
      have hsec : ∀ {Y : Type} [TopologicalSpace Y] (g : ℝ × EuclideanSpace ℝ (Fin 3) → Y),
          ContinuousOn g (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) →
          ContinuousOn (fun s : ℝ => g (s, x)) (Icc ‖x‖ R) := fun g hg =>
        hg.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨⟨hnx_pos.trans_le hs.1, hs.2⟩, hx_ne⟩
      exact hsec (fun p => osPotDF A DA p.1 p.2) hDF_cont
    have hDF_int : IntervalIntegrable (fun s => osPotDF A DA s x) volume ‖x‖ R :=
      hDF_cont_s.intervalIntegrable_of_Icc (μ := volume) hnx_lt.le
    have hev_int : (∫ s in ‖x‖..R, osPotDF A DA s x) d = ∫ s in ‖x‖..R, osPotDF A DA s x d :=
      (ContinuousLinearMap.apply ℝ ℝ d).intervalIntegral_comp_comm hDF_int |>.symm
    rw [hev_int]
    -- Decompose `d = α • ω + d_⊥` with `d_⊥ ⊥ ω`!
    let ω := ωf x
    have hω1 : ‖ω‖ = 1 := hω_norm x hx_ne
    have hω_eq : ‖x‖ • ω = x := by
      dsimp only [ω, ωf, osUnitDir]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
    let α := inner ℝ d ω
    let d_perp : E3 := d - α • ω
    have hd_orth : inner ℝ ω d_perp = 0 := by
      dsimp only [d_perp, α]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hω1, real_inner_comm]
      ring
    have hdω_eval : dωf x d = ‖x‖⁻¹ • d_perp := by
      dsimp only [dωf, osDUnitDir, d_perp, α, ω, ωf]
      simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [real_inner_comm (osUnitDir x) d]
    -- Evaluate `∫ s in ‖x‖..R, DF s x d` via FTC using radial symmetry of `DA` on `(r₀, R)`!
    let g_ftc : ℝ → ℝ := fun s => s * inner ℝ (A (s • ω)) d_perp
    have hg_cont : ContinuousOn g_ftc (Icc ‖x‖ R) := by
      have hAc : ContinuousOn (fun s : ℝ => A (s • ω)) (Icc ‖x‖ R) :=
        hA.cont_A.comp (continuousOn_id.smul continuousOn_const) fun s hs => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (hnx_pos.le.trans hs.1), hω1, mul_one]; exact hs.2
      exact continuousOn_id.mul (hAc.inner continuousOn_const)
    have hg_deriv : ∀ s ∈ Ioo ‖x‖ R, HasDerivAt g_ftc (‖x‖ * DF s x d) s := by
      intro s hs
      have hs0 : 0 < s := hnx_pos.trans hs.1
      have hs_gt : r₀ < s := hnx_gt.trans hs.1
      have hsb : s • ω ∈ Metric.ball (0 : E3) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le,
          hω1, mul_one]; exact hs.2
      have hsshell : s • ω ∈ Metric.ball (0 : E3) R \ Metric.closedBall 0 r₀ := by
        refine ⟨hsb, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le,
          hω1, mul_one, not_le]; exact hs_gt
      have hd_ray : HasDerivAt (fun t : ℝ => t • ω) ω s := by
        simpa using (hasDerivAt_id' s).smul_const ω
      have hd_A : HasDerivAt (fun t : ℝ => A (t • ω)) (DA (s • ω) ω) s :=
        ((hA.hasFDeriv _ (Metric.ball_subset_closedBall hsb)).hasFDerivAt
          (Metric.closedBall_mem_nhds_of_mem hsb)).comp_hasDerivAt s hd_ray
      have hd_in : HasDerivAt (fun t : ℝ => inner ℝ (A (t • ω)) d_perp)
          (inner ℝ (DA (s • ω) ω) d_perp) s := by
        simpa using hd_A.inner ℝ (hasDerivAt_const s d_perp)
      have hd_g : HasDerivAt g_ftc
          (inner ℝ (A (s • ω)) d_perp + s * inner ℝ (DA (s • ω) ω) d_perp) s := by
        have h1 := (hasDerivAt_id' s).mul hd_in
        convert h1 using 1; ring
      refine hd_g.congr_deriv ?_
      have hsym_s : inner ℝ (DA (s • ω) d_perp) ω = inner ℝ (DA (s • ω) ω) d_perp := by
        have hsy := hsymm (s • ω) hsshell d_perp
        rw [map_smul, inner_smul_right, inner_smul_left] at hsy
        simp only [conj_trivial] at hsy
        exact mul_left_cancel₀ hs0.ne' hsy
      dsimp only [DF, osPotDF]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, innerSL_apply_apply,
        show osDUnitDir x d = ‖x‖⁻¹ • d_perp from hdω_eval]
      change inner ℝ (A (s • ω)) d_perp + s * inner ℝ (DA (s • ω) ω) d_perp =
        ‖x‖ * (inner ℝ ω (DA (s • ω) (s • ‖x‖⁻¹ • d_perp)) +
          inner ℝ (A (s • ω)) (‖x‖⁻¹ • d_perp))
      rw [map_smul, map_smul, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_comm (DA (s • ω) d_perp) ω, hsym_s]
      field_simp [hnx_pos.ne']
      ring
    have hDF_d_int : IntervalIntegrable (fun s => ‖x‖ * DF s x d) volume ‖x‖ R :=
      (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℝ d).continuous.comp_continuousOn
        hDF_cont_s)).intervalIntegrable_of_Icc (μ := volume) hnx_lt.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hnx_lt.le hg_cont hg_deriv
      hDF_d_int
    rw [intervalIntegral.integral_const_mul] at hftc
    have hR_sph : R • ω ∈ Metric.sphere (0 : E3) R := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hω1, mul_one]
    have hR_orth : inner ℝ (R • ω) d_perp = 0 := by
      rw [inner_smul_left, hd_orth, mul_zero]
    have hgR : g_ftc R = 0 := by
      dsimp only [g_ftc]; rw [hbdry (R • ω) hR_sph d_perp hR_orth, mul_zero]
    have hgx : g_ftc ‖x‖ = ‖x‖ * inner ℝ (A x) d_perp := by dsimp only [g_ftc]; rw [hω_eq]
    rw [hgR, hgx, zero_sub] at hftc
    have hint_d : ∫ s in ‖x‖..R, DF s x d = -inner ℝ (A x) d_perp :=
      mul_left_cancel₀ hnx_pos.ne' (by linarith)
    rw [hint_d]
    have hFx : osPotF A ‖x‖ x = inner ℝ (A x) ω := by dsimp only [osPotF]; rw [hω_eq]
    rw [hFx]
    have hd_split : d = α • ω + d_perp := by dsimp only [d_perp]; abel
    have hAd : inner ℝ (A x) d = α * inner ℝ (A x) ω + inner ℝ (A x) d_perp := by
      conv_lhs => rw [hd_split]
      rw [inner_add_right, inner_smul_right]
    have hα_eq : inner ℝ ω d = α := by dsimp only [α]; rw [real_inner_comm]
    rw [hAd, show inner ℝ (‖x‖⁻¹ • x) d = α from hα_eq]
    ring

/-- **Global 3D curved-metric outer-shell 1-form geodesic X-ray rigidity:**
for any `0 < r₀ < R`, any `C²` simple Herglotz radial index `n` on `[0, R]` (arbitrary amplitude!),
and any `C¹` vector field `A` on `Metric.closedBall 0 R`, if `I₁ A(c) = 0` along every minimizing
`C¹` curve `c` staying strictly outside `Metric.closedBall 0 r₀`, then:
1. `A = ∇φ` on the open outer shell `Metric.ball 0 R \ Metric.closedBall 0 r₀` for the strictly
   causal radial-tail potential `φ = outerShellPotential A R` (`ContinuousOn φ` on
   `Metric.closedBall 0 R \ Metric.ball 0 r₀`, `φ|_{S²_R} = 0`), AND
2. `DA` is symmetric (`curl A = 0`) everywhere on the closed outer shell
   `Metric.closedBall 0 R \ Metric.ball 0 r₀`! -/
theorem curved_herglotz_outerShell_oneForm_xray_rigidity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (h : IsC2SimpleHerglotzRadial n R) (hA : IsC1VectorFieldOnBall A DA R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        oneFormXRayIntegral A c.γ c.γ' = 0) :
    (∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn φ (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
        HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
          inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hsymm_rad := outerShell_oneForm_radial_symm hR hr₀0 hr₀R h hA hxray
  have hbdry : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ w : E3, inner ℝ x w = 0 → inner ℝ (A x) w = 0 :=
    fun x hx w hwx => outerShell_oneForm_bdry_tan_zero hR hr₀0 hr₀R h
      (hA.cont_A.mono sdiff_subset) hxray hx hwx
  obtain ⟨hφ_c, hφ_bdry, hφ_d⟩ := outerShellPotential_hasFDerivAt hR hr₀0 hA hsymm_rad hbdry
  refine ⟨⟨outerShellPotential A R, hφ_c, hφ_bdry, hφ_d⟩, ?_⟩
  -- Schwarz symmetry on the open outer shell `Metric.ball 0 R \ Metric.closedBall 0 r₀`!
  have hopen : IsOpen (Metric.ball (0 : E3) R \ Metric.closedBall 0 r₀) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hsymm_open : ∀ y ∈ Metric.ball (0 : E3) R \ Metric.closedBall 0 r₀,
      ∀ w₁ w₂ : E3, inner ℝ (DA y w₁) w₂ = inner ℝ (DA y w₂) w₁ := by
    intro y hy w₁ w₂
    have hA_at : HasFDerivAt A (DA y) y :=
      (hA.hasFDeriv y (Metric.ball_subset_closedBall hy.1)).hasFDerivAt
        (Metric.closedBall_mem_nhds_of_mem hy.1)
    have h1 : ∀ᶠ z in 𝓝 y, HasFDerivAt (outerShellPotential A R) (innerSL ℝ (A z)) z := by
      filter_upwards [hopen.mem_nhds hy] with z hz; exact hφ_d z hz
    have h2 : HasFDerivAt (fun z => innerSL ℝ (A z))
        ((innerSL ℝ (E := E3)).toContinuousLinearMap.comp (DA y)) y :=
      (innerSL ℝ (E := E3)).hasFDerivAt.comp y hA_at
    have hsw := second_derivative_symmetric_of_eventually_of_real h1 h2 w₁ w₂
    simpa [innerSL_apply_apply] using hsw
  -- Extend symmetry by continuity along the radial segment toward midpoint radius `r_mid`!
  intro x hx w₁ w₂
  have hnx_ge : r₀ ≤ ‖x‖ := by
    have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
  have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hnx_pos : 0 < ‖x‖ := hr₀0.trans_le hnx_ge
  let r_mid := (r₀ + R) / 2
  have hrm_gt : r₀ < r_mid := by dsimp only [r_mid]; linarith
  have hrm_lt : r_mid < R := by dsimp only [r_mid]; linarith
  let ρt : ℝ → ℝ := fun t => (1 - t) * ‖x‖ + t * r_mid
  let γx : ℝ → E3 := fun t => (ρt t / ‖x‖) • x
  have hγ_c : Continuous γx :=
    ((((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).div_const ‖x‖).smul continuous_const
  have hγ0 : γx 0 = x := by
    dsimp only [γx, ρt]; simp [div_self hnx_pos.ne']
  have hγ_lim : Tendsto γx (𝓝[>] (0 : ℝ)) (𝓝[Metric.closedBall 0 R] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto γx (𝓝 (0 : ℝ)) (𝓝 x) := by rw [← hγ0]; exact hγ_c.tendsto 0
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hρ_pos : 0 < ρt t := by dsimp only [ρt]; nlinarith [ht.1, ht.2, hnx_pos, hrm_gt, hr₀0]
      have hρ_le : ρt t ≤ R := by dsimp only [ρt]; nlinarith [ht.1, ht.2, hnx_le, hrm_lt]
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [γx]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le hnx_pos.le),
        div_mul_cancel₀ _ hnx_pos.ne']
      exact hρ_le
  have hDA_lim : Tendsto (fun t : ℝ => DA (γx t)) (𝓝[>] (0 : ℝ)) (𝓝 (DA x)) :=
    (hA.cont_DA x hx.1).tendsto.comp hγ_lim
  have hL : Tendsto (fun t : ℝ => inner ℝ (DA (γx t) w₁) w₂) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (DA x w₁) w₂)) :=
    (((ContinuousLinearMap.apply ℝ E3 w₁).continuous.inner continuous_const).tendsto
      (DA x)).comp hDA_lim
  have hR_lim : Tendsto (fun t : ℝ => inner ℝ (DA (γx t) w₂) w₁) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (DA x w₂) w₁)) :=
    (((ContinuousLinearMap.apply ℝ E3 w₂).continuous.inner continuous_const).tendsto
      (DA x)).comp hDA_lim
  have heq_ev : (fun t : ℝ => inner ℝ (DA (γx t) w₁) w₂) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ => inner ℝ (DA (γx t) w₂) w₁ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hρ_gt : r₀ < ρt t := by dsimp only [ρt]; nlinarith [ht.1, ht.2, hnx_ge, hrm_gt]
    have hρ_lt : ρt t < R := by dsimp only [ρt]; nlinarith [ht.1, ht.2, hnx_le, hrm_lt]
    have hρ_pos : 0 < ρt t := hr₀0.trans hρ_gt
    have hnrm : ‖γx t‖ = ρt t := by
      dsimp only [γx]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le hnx_pos.le),
        div_mul_cancel₀ _ hnx_pos.ne']
    refine hsymm_open (γx t) ⟨?_, ?_⟩ w₁ w₂
    · rw [Metric.mem_ball, dist_zero_right, hnrm]; exact hρ_lt
    · rw [Metric.mem_closedBall, dist_zero_right, hnrm, not_le]; exact hρ_gt
  exact tendsto_nhds_unique hL (hR_lim.congr' heq_ev.symm)

/-! ## Section 4: Outer-Shell Symmetric 2-Tensor (`I₂`) & Nonlinear Randers–Finsler Rigidity -/

omit [CompleteSpace V] in
private lemma outerShell_sym2Tensor_radial_gauge_plane_eq_zero {n : ℝ → ℝ} {R r₀ : ℝ} {e₁ e₂ : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hh_cont : ContinuousOn h (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hpolar : ∀ p ∈ Ioo (rho n r₀) (rho n R), rayAngle n R p < π → ∀ φ₀ : ℝ,
      let r_p := turn n R p
      let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
      let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
      let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
      let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
      ∫ r in Ioo r_p R,
        r * (h (r • u_e (φ₀ + ψ r)) (w_e (φ₀ + ψ r)) (w_e (φ₀ + ψ r)) +
          h (r • u_e (φ₀ - ψ r)) (w_e (φ₀ - ψ r)) (w_e (φ₀ - ψ r))) /
          (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2)) = 0) :
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, h (r • u_e φ) (w_e φ) (w_e φ) = 0 := by
  dsimp only
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := hH.exists_rho_deriv_lip
  have hn := hH.simple.cont
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  set P := rho n R
  set ε := rho n r₀
  have hε0 : 0 < ε := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0; rwa [rho_zero] at this
  have hεP : ε < P := hm ⟨hr₀0.le, hr₀R.le⟩ ⟨hR.le, le_rfl⟩ hr₀R
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have hu_cont : Continuous u_e :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hw_cont : Continuous w_e :=
    (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
  let g : ℝ → ℝ → ℝ := fun r φ => h (r • u_e φ) (w_e φ) (w_e φ)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hg_joint : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) (Icc r₀ R ×ˢ Icc 0 (2 * π)) := by
    have hray : Continuous (fun z : ℝ × ℝ => z.1 • u_e z.2) :=
      continuous_fst.smul (hu_cont.comp continuous_snd)
    have hh_j : ContinuousOn (fun z : ℝ × ℝ => h (z.1 • u_e z.2))
        (Icc r₀ R ×ˢ Icc 0 (2 * π)) :=
      hh_cont.comp hray.continuousOn fun z hz => by
        have hnrm : ‖z.1 • u_e z.2‖ = z.1 := by
          rw [norm_smul, Real.norm_of_nonneg (hr₀0.trans_le hz.1.1).le, hu_norm, mul_one]
        exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2,
          by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hz.1.1⟩
    exact (hh_j.clm_apply (hw_cont.comp continuous_snd).continuousOn).clm_apply
      (hw_cont.comp continuous_snd).continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_joint
  have hMg_nn : 0 ≤ Mg :=
    (norm_nonneg _).trans (hMg (r₀, 0) ⟨⟨le_rfl, hr₀R.le⟩, ⟨le_rfl, h2pi.le⟩⟩)
  have hMg_all : ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, |g r φ| ≤ Mg := fun r hr φ => by
    let k0 : ℤ := ⌊φ / (2 * π)⌋
    let φ' := φ - (k0 : ℝ) * (2 * π)
    have hφ' : φ' ∈ Icc 0 (2 * π) := by
      have hf1 := Int.floor_le (φ / (2 * π))
      have hf2 := Int.lt_floor_add_one (φ / (2 * π))
      exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
        by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
    have hper : g r φ = g r φ' := by
      simp only [g, u_e, w_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rw [hper]; simpa [Real.norm_eq_abs] using hMg (r, φ') ⟨hr, hφ'⟩
  have hρinv_shell : ∀ u ∈ Icc ε P, ρinv u ∈ Icc r₀ R := fun u hu => by
    refine ⟨?_, (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1.2⟩
    have h0 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
    rw [← h0]; exact hρinv_mono.monotoneOn ⟨hε0.le, hεP.le⟩ ⟨hε0.le.trans hu.1, hu.2⟩ hu.1
  have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw =>
    mul_pos (hr₀0.trans_le (hρinv_shell w hw).1)
      (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
  have hn_pos_shell : ∀ r ∈ Icc r₀ R, 0 < n r := fun r hr => by
    have hr0 : 0 < r := hr₀0.trans_le hr.1
    have hρr : 0 < r * n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr0.le, hr.2⟩ hr0; rwa [rho_zero] at this
    exact pos_of_mul_pos_right hρr hr0.le
  have hmode_zero : ∀ (k : ℕ) (isSin : Bool), ∀ r ∈ Icc r₀ R,
      ∫ φ in (0 : ℝ)..2 * π,
        g r φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)) = 0 := by
    intro k isSin
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, g r φ * trig φ
    have htrig_cont : Continuous trig := by
      unfold trig; split_ifs
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hmode_cont : ContinuousOn mode (Icc r₀ R) := by
      have hj : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2 * trig z.2)
          (Icc r₀ R ×ˢ Icc 0 (2 * π)) :=
        hg_joint.mul (htrig_cont.comp continuous_snd).continuousOn
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hj
      refine Metric.continuousOn_iff.2 fun r hr δ hδ => ?_
      obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (2 * π + 1))
        (div_pos hδ (by positivity))
      refine ⟨η, hηpos, fun r' hr' hrr' => ?_⟩
      rw [Real.dist_eq]
      have hc_r : ContinuousOn (fun φ => g r φ * trig φ) (Icc 0 (2 * π)) :=
        hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr, hφ⟩
      have hc_r' : ContinuousOn (fun φ => g r' φ * trig φ) (Icc 0 (2 * π)) :=
        hj.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr', hφ⟩
      dsimp only [mode]
      rw [← intervalIntegral.integral_sub (hc_r'.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
        (hc_r.intervalIntegrable_of_Icc (μ := volume) h2pi.le)]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans_lt ?_
      have hmon := intervalIntegral.integral_mono_on h2pi.le
        ((hc_r'.sub hc_r).abs.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
        (intervalIntegrable_const (μ := volume) (c := δ / (2 * π + 1))) fun φ hφ => by
          have hd : dist (r', φ) (r, φ) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hrr'
          exact (by simpa [Real.dist_eq] using (hη (r', φ) ⟨hr', hφ⟩ (r, φ) ⟨hr, hφ⟩ hd).le)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
      calc ∫ φ in (0 : ℝ)..2 * π, |g r' φ * trig φ - g r φ * trig φ|
          ≤ 2 * π * (δ / (2 * π + 1)) := hmon
        _ < (2 * π + 1) * (δ / (2 * π + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hδ (by positivity))
        _ = δ := mul_div_cancel₀ δ (by positivity)
    -- Reuse D6's public `plane_mode_volterra_eq_zero` via `modeTilde r = mode r / (r^2 * n r ^ 4)`!
    let modeTilde : ℝ → ℝ := fun r => mode r / (r ^ 2 * n r ^ 4)
    let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * modeTilde (ρinv u)
    have hmt_cont : ContinuousOn modeTilde (Icc r₀ R) :=
      hmode_cont.div ((continuousOn_id.pow 2).mul ((hn.mono (Icc_subset_Icc_left hr₀0.le)).pow 4))
        fun r hr => mul_ne_zero (pow_ne_zero 2 (hr₀0.trans_le hr.1).ne')
          (pow_ne_zero 4 (hn_pos_shell r hr).ne')
    have hH_cont : ContinuousOn H (Icc ε P) := by
      have hρinv_ε : ContinuousOn ρinv (Icc ε P) := hρinv_cont.mono (Icc_subset_Icc_left hε0.le)
      have h1 : ContinuousOn (fun u => n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) (Icc ε P) :=
        (((hn.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).pow 2).mul
          hρinv_ε).div
          (hρ'c.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1)
          fun u hu => (hρ'pos _ (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).ne'
      exact h1.mul (hmt_cont.comp hρinv_ε hρinv_shell)
    have hVolterra_open : ∀ p ∈ Ioo ε P,
        ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
      intro p hp_o
      have hp : p ∈ Ioo 0 P := ⟨hε0.trans hp_o.1, hp_o.2⟩
      have hπ : rayAngle n R p < π := ((hH.simple.exists_angle_inv hR).1 p hp).2
      obtain ⟨hrp, hρrp, hAi, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
      set r_p := turn n R p
      have hr₀rp : r₀ < r_p := by
        have h1 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
        have h2 : ρinv p = r_p := by
          rw [← hρrp]; exact hρinv_left r_p ⟨hrp.1.le, hrp.2.le⟩
        rw [← h1, ← h2]
        exact hρinv_mono ⟨hε0.le, hεP.le⟩ ⟨hp.1.le, hp.2.le⟩ hp_o.1
      let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
      let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
      have hcE := rhoE_continuous hR.le hn
      have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval
          (μ := volume) (a := r_p) (b := R)
          (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
        rwa [uIcc_of_le hrp.2.le] at h1
      let w : ℝ → ℝ := fun r => r / (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2))
      have hw_wt_cont : ContinuousOn w (Ioo r_p R) := by
        refine continuousOn_id.div
          (((hcE.continuousOn.pow 2).mul
            (((hcE.continuousOn.pow 2).sub continuousOn_const).sqrt))) fun r hr => ?_
        have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
        have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
        rw [rhoE_eq hrI]
        exact mul_ne_zero (pow_ne_zero 2 (hp.1.trans hρgt).ne')
          (sqrt_pos.2 (by nlinarith [hp.1])).ne'
      have hw_nn : ∀ r ∈ Ioo r_p R, 0 ≤ w r := fun r hr =>
        div_nonneg (hrp.1.trans hr.1).le (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))
      have hw_int : IntegrableOn w (Ioo r_p R) volume := by
        refine ((hAi.mono_set Ioo_subset_Ioc_self).const_mul (R ^ 2 / p ^ 3)).mono'
          (hw_wt_cont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr0 : 0 < r := hrp.1.trans hr.1
        have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
        have hρgt : p < rhoE n R r := by
          rw [rhoE_eq hrI, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
        have hρ_pos : 0 < rhoE n R r := hp.1.trans hρgt
        have hrt : 0 < √(rhoE n R r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn r hr)]
        dsimp only [w, f_ψ]
        have hr2 : r ^ 2 ≤ R ^ 2 := by nlinarith [hr0, hr.2]
        have hρ2 : p ^ 2 ≤ rhoE n R r ^ 2 := by nlinarith [hp.1, hρgt]
        have hmul_le : r * (p ^ 2 * r) ≤ R ^ 2 * rhoE n R r ^ 2 := by
          have : r * (p ^ 2 * r) = r ^ 2 * p ^ 2 := by ring
          rw [this]; exact mul_le_mul hr2 hρ2 (sq_nonneg _) (sq_nonneg _)
        have hden : 0 < rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2) :=
          mul_pos (pow_pos hρ_pos 2) hrt
        have hden2 : 0 < p ^ 2 * r * √(rhoE n R r ^ 2 - p ^ 2) :=
          mul_pos (mul_pos (pow_pos hp.1 2) hr0) hrt
        rw [show R ^ 2 / p ^ 3 * (p / (r * √(rhoE n R r ^ 2 - p ^ 2))) =
            R ^ 2 / (p ^ 2 * r * √(rhoE n R r ^ 2 - p ^ 2)) by field_simp [hp.1.ne']]
        rw [div_le_div_iff₀ hden hden2]
        nlinarith [hrt, hmul_le]
      let K2 : ℝ → ℝ → ℝ := fun r φ₀ =>
        (g r (φ₀ + ψ r) + g r (φ₀ - ψ r)) * w r * trig φ₀
      have hK_cont : ContinuousOn (Function.uncurry K2) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) := by
        have hψ_f : ContinuousOn (fun z : ℝ × ℝ => ψ z.1) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
          hψ_cont.comp continuousOn_fst fun z hz => Ioo_subset_Icc_self hz.1
        have hgp : ContinuousOn (fun z : ℝ × ℝ => g z.1 (z.2 + ψ z.1))
            (Ioo r_p R ×ˢ Ioc 0 (2 * π)) := by
          have hup : ContinuousOn (fun z : ℝ × ℝ => z.1 • u_e (z.2 + ψ z.1))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            continuousOn_fst.smul (hu_cont.continuousOn.comp (continuousOn_snd.add hψ_f)
              (mapsTo_univ _ _))
          have hwp : ContinuousOn (fun z : ℝ × ℝ => w_e (z.2 + ψ z.1))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hw_cont.continuousOn.comp (continuousOn_snd.add hψ_f) (mapsTo_univ _ _)
          have hhp : ContinuousOn (fun z : ℝ × ℝ => h (z.1 • u_e (z.2 + ψ z.1)))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hh_cont.comp hup fun z hz => by
              have hnrm : ‖z.1 • u_e (z.2 + ψ z.1)‖ = z.1 := by
                rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hz.1.1).le, hu_norm, mul_one]
              exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2.le,
                by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]
                   exact (hr₀rp.trans hz.1.1).le⟩
          exact (hhp.clm_apply hwp).clm_apply hwp
        have hgm : ContinuousOn (fun z : ℝ × ℝ => g z.1 (z.2 - ψ z.1))
            (Ioo r_p R ×ˢ Ioc 0 (2 * π)) := by
          have hum : ContinuousOn (fun z : ℝ × ℝ => z.1 • u_e (z.2 - ψ z.1))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            continuousOn_fst.smul (hu_cont.continuousOn.comp (continuousOn_snd.sub hψ_f)
              (mapsTo_univ _ _))
          have hwm : ContinuousOn (fun z : ℝ × ℝ => w_e (z.2 - ψ z.1))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hw_cont.continuousOn.comp (continuousOn_snd.sub hψ_f) (mapsTo_univ _ _)
          have hhm : ContinuousOn (fun z : ℝ × ℝ => h (z.1 • u_e (z.2 - ψ z.1)))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hh_cont.comp hum fun z hz => by
              have hnrm : ‖z.1 • u_e (z.2 - ψ z.1)‖ = z.1 := by
                rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hz.1.1).le, hu_norm, mul_one]
              exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2.le,
                by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]
                   exact (hr₀rp.trans hz.1.1).le⟩
          exact (hhm.clm_apply hwm).clm_apply hwm
        exact ((hgp.add hgm).mul (hw_wt_cont.comp continuousOn_fst fun _ hz => hz.1)).mul
          (htrig_cont.continuousOn.comp continuousOn_snd (mapsTo_univ _ _))
      have hK_int : Integrable (Function.uncurry K2)
          ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
        have hdom : Integrable (fun z : ℝ × ℝ => ((2 * Mg) * w z.1) * (1 : ℝ))
            ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) :=
          (hw_int.const_mul (2 * Mg)).mul_prod
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
        have hmeas : AEStronglyMeasurable (Function.uncurry K2)
            ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
          rw [Measure.prod_restrict]
          exact hK_cont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioc)
        refine hdom.mono' hmeas ?_
        have hmem : ∀ᵐ z ∂((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))),
            z ∈ Ioo r_p R ×ˢ Ioc 0 (2 * π) := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)
        filter_upwards [hmem] with z hz
        simp only [Function.uncurry, K2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn z.1 hz.1),
          mul_one]
        have htr : |trig z.2| ≤ 1 := by
          dsimp only [trig]; split_ifs
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
        have hsum : |g z.1 (z.2 + ψ z.1) + g z.1 (z.2 - ψ z.1)| ≤ 2 * Mg := by
          have h1 := hMg_all z.1 ⟨(hr₀rp.trans hz.1.1).le, hz.1.2.le⟩ (z.2 + ψ z.1)
          have h2 := hMg_all z.1 ⟨(hr₀rp.trans hz.1.1).le, hz.1.2.le⟩ (z.2 - ψ z.1)
          linarith [abs_add_le (g z.1 (z.2 + ψ z.1)) (g z.1 (z.2 - ψ z.1))]
        calc |g z.1 (z.2 + ψ z.1) + g z.1 (z.2 - ψ z.1)| * w z.1 * |trig z.2|
            ≤ (2 * Mg) * w z.1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hsum (hw_nn z.1 hz.1)) htr
                (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hMg_nn) (hw_nn z.1 hz.1))
          _ = (2 * Mg) * w z.1 := mul_one _
      have hfub := MeasureTheory.integral_integral_swap hK_int
      have hrhs_zero : ∫ φ₀ in Ioc 0 (2 * π), ∫ r in Ioo r_p R, K2 r φ₀ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun φ₀ _ => ?_
        have hpull : ∫ r in Ioo r_p R, K2 r φ₀ =
            (∫ r in Ioo r_p R, (g r (φ₀ + ψ r) + g r (φ₀ - ψ r)) * w r) * trig φ₀ :=
          MeasureTheory.integral_mul_const (trig φ₀) _
        have hp0 := hpolar p hp_o hπ φ₀
        have heq_p : ∫ r in Ioo r_p R, (g r (φ₀ + ψ r) + g r (φ₀ - ψ r)) * w r = 0 := by
          rw [← hp0]
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by dsimp only [g, w]; ring
        rw [hpull, heq_p, zero_mul]
      have hlhs_eq : ∫ r in Ioo r_p R, ∫ φ₀ in Ioc 0 (2 * π), K2 r φ₀ =
          2 * ∫ r in Ioo r_p R, (Real.cos ((k : ℝ) * ψ r) * w r) * mode r := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hgr_c : Continuous (g r) := by
          have hh_r : Continuous (fun φ => h (r • u_e φ)) :=
            hh_cont.comp_continuous (continuous_const.smul hu_cont) fun φ => by
              have hnrm : ‖r • u_e φ‖ = r := by
                rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans hr.1).le, hu_norm, mul_one]
              exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hr.2.le,
                by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact (hr₀rp.trans hr.1).le⟩
          exact (hh_r.clm_apply hw_cont).clm_apply hw_cont
        have hgr_per : Function.Periodic (g r) (2 * π) := fun φ => by
          simp only [g, u_e, w_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
        have hshift := plane_fourier_shift_combine hgr_c hgr_per k isSin (ψ r)
        rw [← intervalIntegral.integral_of_le h2pi.le]
        have hfac : ∫ φ₀ in (0 : ℝ)..2 * π, K2 r φ₀ =
            w r * ∫ φ₀ in (0 : ℝ)..2 * π, (g r (φ₀ + ψ r) + g r (φ₀ - ψ r)) * trig φ₀ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun φ₀ _ => by dsimp only [K2]; ring
        rw [hfac, hshift]; dsimp only [mode, trig]; ring
      have hrad : ∫ r in Ioo r_p R, (Real.cos ((k : ℝ) * ψ r) * w r) * mode r = 0 := by
        have h2 : 2 * ∫ r in Ioo r_p R, (Real.cos ((k : ℝ) * ψ r) * w r) * mode r = 0 := by
          rw [← hlhs_eq, hfub, hrhs_zero]
        exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
      have hrad_std : ∫ r in Ioo r_p R,
          (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) *
            modeTilde r = 0 := by
        rw [← hrad]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hr0 : 0 < r := hrp.1.trans hr.1
        have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
        have hnr : 0 < n r := hn_pos_shell r ⟨(hr₀rp.trans hr.1).le, hr.2.le⟩
        dsimp only [w, modeTilde]
        rw [rhoE_eq hrI, rho]
        field_simp [hr0.ne', hnr.ne']
      exact plane_mode_volterra_eq_zero hR hn hρd hρ'c hρ'pos hρinv_left hp k hrad_std
    have hm_gt : ∀ r' ∈ Ioc r₀ R, mode r' = 0 := fun r' hr' => by
      have hr'0 : 0 < r' := hr₀0.trans hr'.1
      have hr'I : r' ∈ Icc 0 R := ⟨hr'0.le, hr'.2⟩
      set ε' := (ε + rho n r') / 2
      have hρr'_gt : ε < rho n r' := hm ⟨hr₀0.le, hr₀R.le⟩ hr'I hr'.1
      have hρr'_le : rho n r' ≤ P := hm.monotoneOn hr'I ⟨hR.le, le_rfl⟩ hr'.2
      have hε'_gt : ε < ε' := by dsimp only [ε']; linarith
      have hε'_0 : 0 < ε' := hε0.trans hε'_gt
      have hε'_lt_r' : ε' < rho n r' := by dsimp only [ε']; linarith
      have hε'_P : ε' < P := hε'_lt_r'.trans_le hρr'_le
      have hH0 := volterra_abel_cos_eq_zero k hε'_0 hε'_P hLq_nn
        (hq_cont.mono (Icc_subset_Icc_left hε'_0.le))
        (fun w hw => hq_pos_ε w ⟨hε'_gt.le.trans hw.1, hw.2⟩)
        (fun w₁ hw₁ w₂ hw₂ =>
          hq_lip w₁ ⟨hε'_0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε'_0.le.trans hw₂.1, hw₂.2⟩)
        (hH_cont.mono (Icc_subset_Icc_left hε'_gt.le))
        (fun p hp => hVolterra_open p ⟨hε'_gt.trans_le hp.1, hp.2⟩)
        (rho n r') ⟨hε'_lt_r'.le, hρr'_le⟩
      dsimp only [H, modeTilde] at hH0
      rw [hρinv_left r' hr'I] at hH0
      have hnr' : 0 < n r' := hn_pos_shell r' ⟨hr'.1.le, hr'.2⟩
      have hfac1 : n r' ^ 2 * r' / ρ' r' ≠ 0 :=
        (div_pos (mul_pos (sq_pos_of_pos hnr') hr'0) (hρ'pos r' hr'I)).ne'
      have hdiv0 : mode r' / (r' ^ 2 * n r' ^ 4) = 0 := (mul_eq_zero.1 hH0).resolve_left hfac1
      exact (div_eq_zero_iff.1 hdiv0).resolve_right
        (mul_ne_zero (pow_ne_zero 2 hr'0.ne') (pow_ne_zero 4 hnr'.ne'))
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · have hlim : Tendsto mode (𝓝[>] r₀) (𝓝 (mode r₀)) :=
        ((hmode_cont r₀ ⟨le_rfl, hr₀R.le⟩).mono_left
          (nhdsWithin_mono r₀ Ioo_subset_Icc_self)).mono_left
          (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hr₀R))
      have hzero_ev : mode =ᶠ[𝓝[>] r₀] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsGT hr₀R] with t ht
        exact hm_gt t ⟨ht.1, ht.2.le⟩
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero_ev.symm)
    · exact hm_gt r ⟨hgt, hr.2⟩
  intro r hr φ
  let k0 : ℤ := ⌊φ / (2 * π)⌋
  let φ' := φ - (k0 : ℝ) * (2 * π)
  have hφ' : φ' ∈ Icc 0 (2 * π) := by
    have hf1 := Int.floor_le (φ / (2 * π))
    have hf2 := Int.lt_floor_add_one (φ / (2 * π))
    exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
      by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
  have hper : g r φ = g r φ' := by
    simp only [g, u_e, w_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have hg_c : ContinuousOn (g r) (Icc 0 (2 * π)) :=
    hg_joint.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ => ⟨hr, hθ⟩
  change g r φ = 0
  rw [hper]
  exact eq_zero_of_fourier_cos_sin_eq_zero hg_c
    (fun k => by simpa using hmode_zero k false r hr)
    (fun k => by simpa using hmode_zero k true r hr) φ' hφ'

omit [CompleteSpace V] in
private lemma outerShell_conformalLieDerivCLM_cont {n n' : ℝ → ℝ} {s : Set V}
    {v : V → V} {Dv : V → V →L[ℝ] V}
    (hs0 : ∀ x ∈ s, x ≠ 0)
    (hn : ContinuousOn (fun x : V => n ‖x‖) s)
    (hn' : ContinuousOn (fun x : V => n' ‖x‖) s)
    (hv : ContinuousOn v s) (hDv : ContinuousOn Dv s) :
    ContinuousOn (conformalLieDerivCLM n n' v Dv) s := by
  let I : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ (E := V)
  have hc_coeff : ContinuousOn
      (fun x : V => 2 * n ‖x‖ * n' ‖x‖ * (inner ℝ (v x) x / ‖x‖)) s :=
    (((continuousOn_const.mul hn).mul hn').mul
      ((ContinuousOn.inner (𝕜 := ℝ) hv continuousOn_id).div continuous_norm.continuousOn
        fun x hx => norm_ne_zero_iff.2 (hs0 x hx)))
  have hA : ContinuousOn
      (fun x : V => ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x)) s :=
    (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I).continuous.comp_continuousOn hDv
  have hA_flip : ContinuousOn
      (fun x : V => (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x)).flip) s :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp_continuousOn hA
  have h1 : ContinuousOn
      (fun x : V => (2 * n ‖x‖ * n' ‖x‖ * (inner ℝ (v x) x / ‖x‖)) • I) s :=
    hc_coeff.smul (continuousOn_const (c := I))
  have : ContinuousAdd (V →L[ℝ] V →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (V →L[ℝ] V →L[ℝ] ℝ)).toContinuousAdd
  have h2 : ContinuousOn
      (fun x : V => (n ‖x‖ ^ 2) •
        (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x) +
          (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x)).flip)) s :=
    (hn.pow 2).smul (hA.add hA_flip)
  exact h1.add h2

private lemma outerShell_sym2Tensor_integrable {n : ℝ → ℝ} {R r₀ : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)}
    {T : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hr₀ : 0 < r₀) (hH : IsC2SimpleHerglotzRadial n R)
    (hT_c : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (c : AdmissibleRadialCurve R x y) (hmin_r : ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) :
    IntervalIntegrable
      (fun t => T (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hn_c := hH.simple.cont
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hn_pos : ∀ r ∈ Ioc 0 R, 0 < n r := fun r hr => by
    have hρr : 0 < r * n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1; rwa [rho_zero] at this
    exact pos_of_mul_pos_right hρr hr.1.le
  have hr₀R : r₀ ≤ R := (hmin_r 0 ⟨le_rfl, zero_le_one⟩).trans (c.in_ball 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨u₀, hu₀, hmin_n⟩ := isCompact_Icc.exists_isMinOn ⟨r₀, left_mem_Icc.2 hr₀R⟩
    (hn_c.mono (Icc_subset_Icc_left hr₀.le))
  have hcn_pos : 0 < n u₀ := hn_pos u₀ ⟨hr₀.trans_le hu₀.1, hu₀.2⟩
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
    ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hmin_r t ht⟩
  have hnum_c : ContinuousOn (fun t => T (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
    ((hT_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv
  have hden_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    (hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩).mul c.cont_deriv.norm
  have hmeas : AEStronglyMeasurable
      (fun t => T (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖))
      (volume.restrict (Ioc 0 1)) :=
    (((hnum_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).div
      ((hden_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).aestronglyMeasurable
  let e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ)
  have hcomp : ∀ j l : Fin 3, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |T (c.γ t) (e j) (e l)| ≤ M := fun j l => by
    have hc : ContinuousOn (fun t => T (c.γ t) (e j) (e l)) (Icc 0 1) :=
      ((hT_c.comp hγ_c hγ_maps).clm_apply (continuousOn_const (c := e j))).clm_apply
        (continuousOn_const (c := e l))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max M 0, le_max_right _ _, fun t ht =>
      le_trans (by simpa [Real.norm_eq_abs] using hM t ht) (le_max_left _ _)⟩
  choose M hM_nn hM using hcomp
  let MT : ℝ := ∑ j : Fin 3, ∑ l : Fin 3, M j l
  have hMT_nn : 0 ≤ MT :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hM_nn j l
  have hT_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u w : E3, |T (c.γ t) u w| ≤ MT * ‖u‖ * ‖w‖ := by
    intro t ht u w
    have hexp : T (c.γ t) u w = ∑ j : Fin 3, ∑ l : Fin 3,
        inner ℝ (e j) u * inner ℝ (e l) w * T (c.γ t) (e j) (e l) := by
      have hu : u = ∑ j : Fin 3, inner ℝ (e j) u • e j := by
        dsimp only [e, E3]
        simp only [EuclideanSpace.inner_single_left, one_mul, conj_trivial]
        ext k
        change u.ofLp k = (∑ j : Fin 3, u.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp k
        simp [Finset.sum_apply, Pi.single_apply]
      have hw : w = ∑ l : Fin 3, inner ℝ (e l) w • e l := by
        dsimp only [e, E3]
        simp only [EuclideanSpace.inner_single_left, one_mul, conj_trivial]
        ext k
        change w.ofLp k = (∑ l : Fin 3, w.ofLp l • EuclideanSpace.single l (1 : ℝ)).ofLp k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu, hw]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp]
    have h1 := Finset.abs_sum_le_sum_abs
      (fun j : Fin 3 => ∑ l : Fin 3, inner ℝ (e j) u * inner ℝ (e l) w * T (c.γ t) (e j) (e l))
      Finset.univ
    have h2 : ∑ j : Fin 3, |∑ l : Fin 3,
          inner ℝ (e j) u * inner ℝ (e l) w * T (c.γ t) (e j) (e l)| ≤
        ∑ j : Fin 3, ∑ l : Fin 3, M j l * ‖u‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun l _ => ?_
      have hej : ‖e j‖ = 1 := by
        dsimp only [e]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
      have hel : ‖e l‖ = 1 := by
        dsimp only [e]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
      have hiu : |inner ℝ (e j) u| ≤ ‖u‖ := by simpa [hej] using abs_real_inner_le_norm (e j) u
      have hiw : |inner ℝ (e l) w| ≤ ‖w‖ := by simpa [hel] using abs_real_inner_le_norm (e l) w
      rw [abs_mul, abs_mul]
      calc |inner ℝ (e j) u| * |inner ℝ (e l) w| * |T (c.γ t) (e j) (e l)|
          ≤ ‖u‖ * ‖w‖ * M j l :=
            mul_le_mul (mul_le_mul hiu hiw (abs_nonneg _) (norm_nonneg _)) (hM j l t ht)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = M j l * ‖u‖ * ‖w‖ := by ring
    refine h1.trans (h2.trans_eq ?_)
    dsimp only [MT]; simp_rw [← Finset.sum_mul]
  obtain ⟨Mγ', hMγ'⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cont_deriv.norm
  have hMγ'_nn : 0 ≤ Mγ' := (norm_nonneg _).trans (hMγ' 0 ⟨le_rfl, zero_le_one⟩)
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
  refine Integrable.mono' (integrableOn_const (C := MT * Mγ' / n u₀)
    (hs := measure_Ioc_lt_top.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htI := Ioc_subset_Icc_self ht
  by_cases h0 : c.γ' t = 0
  · simp only [h0, map_zero, norm_zero, mul_zero, div_zero]; positivity
  · have hng : 0 < ‖c.γ' t‖ := norm_pos_iff.2 h0
    have hnt : n u₀ ≤ n ‖c.γ t‖ := hmin_n ⟨hmin_r t htI, c.in_ball t htI⟩
    have hnt_pos : 0 < n ‖c.γ t‖ := hcn_pos.trans_le hnt
    have hγ't : ‖c.γ' t‖ ≤ Mγ' := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMγ' t htI
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hnt_pos hng)]
    calc |T (c.γ t) (c.γ' t) (c.γ' t)| / (n ‖c.γ t‖ * ‖c.γ' t‖)
        ≤ (MT * ‖c.γ' t‖ * ‖c.γ' t‖) / (n u₀ * ‖c.γ' t‖) :=
          div_le_div₀ (by positivity) (hT_bd t htI (c.γ' t) (c.γ' t))
            (mul_pos hcn_pos hng) (mul_le_mul_of_nonneg_right hnt hng.le)
      _ = MT * ‖c.γ' t‖ / n u₀ := by field_simp [hng.ne', hcn_pos.ne']
      _ ≤ MT * Mγ' / n u₀ := by gcongr

/-- **Global 3D curved-metric outer-shell symmetric 2-tensor geodesic X-ray rigidity
(local linearized boundary rigidity above an unprobed interior core `B_{r₀}`):**
for any `0 < r₀ < R`, any `C²` simple Herglotz radial index `n` on `[0, R]` (arbitrary amplitude!),
and any `C²` symmetric 2-tensor `h` on `Metric.closedBall 0 R`, if `I₂ h(c) = 0` along every
minimizing `C¹` curve `c` between two points of `Metric.sphere 0 R` staying strictly outside
`Metric.closedBall 0 r₀`, then `h = L_v g₀`
on the ENTIRE closed outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀` for the explicit
`C¹` radial-gauge vector field `v` vanishing on `Metric.sphere 0 R`! -/
theorem curved_herglotz_outerShell_sym2Tensor_xray_rigidity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        sym2TensorXRayIntegral n h c.γ c.γ' = 0) :
    ∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
        HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = conformalLieDeriv n n' v Dv x u w) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hn_c := hH.simple.cont
  have hanti := hH.simple.angle_strictAnti.antitoneOn
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  let v : E3 → E3 := radialGaugePotential n h Dh R
  obtain ⟨Dv, hv_c, hDv_c, hv_d, hv_bdry, hgauge_cball⟩ :=
    exists_radial_gauge_potential_3D hR hH hρd hρ'c hh
  have hshell_sub : Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ ⊆
      Metric.closedBall (0 : E3) R \ {0} := fun x hx =>
    ⟨hx.1, fun h0 => hx.2 (by rw [h0]; exact Metric.mem_ball_self hr₀0)⟩
  have hopen_sub : Metric.ball (0 : E3) R \ Metric.closedBall 0 r₀ ⊆
      Metric.ball (0 : E3) R \ {0} := fun x hx =>
    ⟨hx.1, fun h0 => hx.2 (by rw [h0]; exact Metric.mem_closedBall_self hr₀0.le)⟩
  let h_rem : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun x => h x - conformalLieDerivCLM n n' v Dv x
  have hmaps_Icc :
      MapsTo (fun x : E3 => ‖x‖) (Metric.closedBall 0 R \ Metric.ball 0 r₀) (Icc 0 R) :=
    fun x hx => ⟨norm_nonneg x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hn_x : ContinuousOn (fun x : E3 => n ‖x‖) (Metric.closedBall 0 R \ Metric.ball 0 r₀) :=
    hn_c.comp continuous_norm.continuousOn hmaps_Icc
  have hn'_x : ContinuousOn (fun x : E3 => n' ‖x‖) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := by
    have hρ'_x := hρ'c.comp continuous_norm.continuousOn hmaps_Icc
    exact ((continuous_norm.continuousOn.mul hρ'_x).sub
      (continuous_norm.continuousOn.mul hn_x)).div
      (continuous_norm.continuousOn.pow 2) fun x hx =>
        pow_ne_zero 2 (norm_ne_zero_iff.2 (hshell_sub hx).2)
  have hLie_c : ContinuousOn (conformalLieDerivCLM n n' v Dv)
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) :=
    outerShell_conformalLieDerivCLM_cont (fun _ hx => (hshell_sub hx).2) hn_x hn'_x
      (hv_c.mono hshell_sub) (hDv_c.mono hshell_sub)
  have : ContinuousAdd (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ)).toContinuousAdd
  have : ContinuousNeg (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ)).toContinuousNeg
  have hrem_c : ContinuousOn h_rem (Metric.closedBall 0 R \ Metric.ball 0 r₀) :=
    ((hh.cont_h.mono sdiff_subset).add hLie_c.neg).congr fun y _ => by
      change h y - conformalLieDerivCLM n n' v Dv y = h y + -(conformalLieDerivCLM n n' v Dv y)
      exact sub_eq_add_neg (h y) (conformalLieDerivCLM n n' v Dv y)
  have hrem_symm : ∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀,
      ∀ u w, h_rem x u w = h_rem x w u := fun x hx u w => by
    dsimp only [h_rem]; simp only [sub_apply, conformalLieDerivCLM_apply]
    rw [hh.symm x hx.1 u w, conformalLieDeriv_symm]
  have hrem_rad : ∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀,
      ∀ w, h_rem x x w = 0 := fun x hx w => by
    dsimp only [h_rem]; simp only [sub_apply, conformalLieDerivCLM_apply]
    rw [hgauge_cball x (hshell_sub hx) w, sub_self]
  have hrem_tan : ∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀, ∀ w : E3,
      inner ℝ x w = 0 → h_rem x w w = 0 := by
    intro x hx w hxw
    by_cases hw0 : w = 0
    · rw [hw0, map_zero]
    · have hnx_ge : r₀ ≤ ‖x‖ := by
        have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
      have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
      have hnx_pos : 0 < ‖x‖ := hr₀0.trans_le hnx_ge
      have hnw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      let e₁ : E3 := ‖x‖⁻¹ • x
      let e₂ : E3 := ‖w‖⁻¹ • w
      have he₁ : ‖e₁‖ = 1 := by
        dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx_pos.le),
          inv_mul_cancel₀ hnx_pos.ne']
      have he₂ : ‖e₂‖ = 1 := by
        dsimp only [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnw_pos.le),
          inv_mul_cancel₀ hnw_pos.ne']
      have he₁₂ : inner ℝ e₁ e₂ = 0 := by
        dsimp only [e₁, e₂]
        rw [inner_smul_left, inner_smul_right, conj_trivial, hxw, mul_zero, mul_zero]
      have hε0 : 0 < rho n r₀ := by
        have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0; rwa [rho_zero] at this
      have hplane := outerShell_sym2Tensor_radial_gauge_plane_eq_zero hR hr₀0 hr₀R hH he₁ he₂ he₁₂
        hrem_c (fun p hp_o hπ φ₀ => by
          dsimp only
          have hp : p ∈ Ioo 0 (rho n R) := ⟨hε0.trans hp_o.1, hp_o.2⟩
          obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn_c hρd hρ'c hρ'pos hp
          have hr₀rp : r₀ < turn n R p := by
            by_contra hle; push Not at hle
            have hle_ρ : rho n (turn n R p) ≤ rho n r₀ :=
              hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hle
            rw [hρrp] at hle_ρ; linarith [hp_o.1]
          let u₁ : E3 := Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂
          let u₂ : E3 := (-Real.sin φ₀) • e₁ + Real.cos φ₀ • e₂
          obtain ⟨hu₁, hu₂, hu₁₂⟩ := orthonormal_rot_frame he₁ he₂ he₁₂ φ₀
          obtain ⟨c, hmin, hrp_le, -, hgauge_c, hrad_eval⟩ :=
            exists_minimizing_clairaut_sym2Tensor hR hn_c hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂
          have hsph : ∀ a : ℝ, R • (Real.cos a • u₁ + Real.sin a • u₂) ∈
              Metric.sphere (0 : E3) R := fun a => by
            have hsq : ‖Real.cos a • u₁ + Real.sin a • u₂‖ ^ 2 = 1 := by
              rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
                hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
              simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
              linarith [Real.sin_sq_add_cos_sq a]
            have h1 : ‖Real.cos a • u₁ + Real.sin a • u₂‖ = 1 :=
              (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, h1,
              mul_one]
          have hIh : sym2TensorXRayIntegral n h c.γ c.γ' = 0 :=
            hxray _ (hsph _) _ (hsph _) c hmin fun t ht => hr₀rp.trans_le (hrp_le t ht)
          have hIL : sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) c.γ c.γ' = 0 :=
            hgauge_c r₀ hr₀0 hr₀rp v Dv (hv_c.mono hshell_sub) (hDv_c.mono hshell_sub)
              (fun y hy => hv_d y (hopen_sub hy)) hv_bdry
          have hi_h := outerShell_sym2Tensor_integrable hR hr₀0 hH (hh.cont_h.mono sdiff_subset) c
            fun t ht => hr₀rp.le.trans (hrp_le t ht)
          have hi_L := outerShell_sym2Tensor_integrable hR hr₀0 hH hLie_c c
            fun t ht => hr₀rp.le.trans (hrp_le t ht)
          have hIrem : sym2TensorXRayIntegral n h_rem c.γ c.γ' = 0 := by
            unfold sym2TensorXRayIntegral
            have hsub_eq : ∫ t in (0 : ℝ)..1,
                  h_rem (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) =
                (∫ t in (0 : ℝ)..1, h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) -
                (∫ t in (0 : ℝ)..1, conformalLieDerivCLM n n' v Dv (c.γ t) (c.γ' t) (c.γ' t) /
                  (n ‖c.γ t‖ * ‖c.γ' t‖)) := by
              rw [← intervalIntegral.integral_sub hi_h hi_L]
              refine intervalIntegral.integral_congr fun t _ => by
                dsimp only [h_rem]; simp only [sub_apply]; ring
            rw [hsub_eq]; dsimp only [sym2TensorXRayIntegral] at hIh hIL; linarith
          have heval := hrad_eval r₀ hr₀0 hr₀rp h_rem hrem_c hrem_symm hrem_rad
          rw [hIrem] at heval
          have hu_rot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ =
              Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
            dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]; module
          have hw_rot : ∀ a : ℝ, (-Real.sin a) • u₁ + Real.cos a • u₂ =
              (-Real.sin (φ₀ + a)) • e₁ + Real.cos (φ₀ + a) • e₂ := fun a => by
            dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]; module
          have hint0 := (mul_eq_zero.1 heval.symm).resolve_left (pow_ne_zero 2 hp.1.ne')
          rw [← hint0]
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
          have h1 := hu_rot (∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
          have h2 := hu_rot (-(∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))))
          have h3 := hw_rot (∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
          have h4 := hw_rot (-(∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))))
          rw [← sub_eq_add_neg] at h2 h4
          rw [← h1, ← h2, ← h3, ← h4])
      have h0 := hplane ‖x‖ ⟨hnx_ge, hnx_le⟩ 0
      simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, zero_add,
        neg_zero] at h0
      have hx_eq : ‖x‖ • e₁ = x := by
        dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
      have hw_eq : w = ‖w‖ • e₂ := by
        dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
      rw [hx_eq] at h0
      calc h_rem x w w = h_rem x (‖w‖ • e₂) (‖w‖ • e₂) := by rw [← hw_eq]
        _ = ‖w‖ * h_rem x e₂ (‖w‖ • e₂) := by rw [(h_rem x).map_smul, smul_apply, smul_eq_mul]
        _ = ‖w‖ * (‖w‖ * h_rem x e₂ e₂) := by rw [(h_rem x e₂).map_smul, smul_eq_mul]
        _ = 0 := by rw [h0, mul_zero, mul_zero]
  have hLie_eq : ∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀, ∀ u w : E3,
      h x u w = conformalLieDeriv n n' v Dv x u w := fun x hx u w => by
    have h0 := sym2_eq_zero_of_radial_gauge_and_tan_diag (hshell_sub hx).2 (h_rem x)
      (hrem_symm x hx) (hrem_rad x hx) (hrem_tan x hx) u w
    dsimp only [h_rem] at h0
    simp only [sub_apply, conformalLieDerivCLM_apply] at h0
    linarith
  exact ⟨n', v, Dv,
    fun r hr => hasDerivAt_index_of_rho_deriv hr.1 hr.2 hρd,
    hv_c.mono hshell_sub, hDv_c.mono hshell_sub,
    fun x hx => hv_d x (hopen_sub hx), hv_bdry, hLie_eq⟩

/-- **Global 3D curved-metric outer-shell nonlinear stationary Randers–Finsler rigidity:**
for any `0 < r₀ < R`, any `C²` simple Herglotz radial index `n` on `[0, R]` (arbitrary amplitude!),
any `C²` symmetric 2-tensor `h`, and any `C¹` drift 1-form `A` on `Metric.closedBall 0 R`, if the
nonlinear asymmetric Randers–Finsler length `ε ↦ randersLen n h A ε c.γ c.γ'` is stationary to
first order at `ε = 0` (`HasDerivAt ... 0 0`) ONLY along directed length-minimizing `C¹` curves
`c` between two points of `Metric.sphere 0 R` staying strictly outside the unprobed core
`Metric.closedBall 0 r₀`, then simultaneously on
the ENTIRE outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀`:
1. `h = L_v g₀` on `Metric.closedBall 0 R \ Metric.ball 0 r₀` (`v ∈ C¹`, `v|_{S²_R} = 0`), AND
2. `A = ∇φ` on `Metric.ball 0 R \ Metric.closedBall 0 r₀` (`φ ∈ C¹`, `φ|_{S²_R} = 0`, `curl A = 0`
   on `Metric.closedBall 0 R \ Metric.ball 0 r₀`)! -/
theorem curved_herglotz_outerShell_nonlinear_randers_rigidity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hH : IsC2SimpleHerglotzRadial n R)
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hA : IsC1VectorFieldOnBall A DA R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => randersLen n h A ε c.γ c.γ') 0 0) :
    (∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
        HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = conformalLieDeriv n n' v Dv x u w)) ∧
    ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn φ (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
        HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) := by
  have hdecouple : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        sym2TensorXRayIntegral n h c.γ c.γ' = 0 ∧ oneFormXRayIntegral A c.γ c.γ' = 0 := by
    intro x hx y hy c hmin hAvoid
    have hfwd : sym2TensorXRayIntegral n h c.γ c.γ' + oneFormXRayIntegral A c.γ c.γ' = 0 :=
      (hasDerivAt_randersLen_zero hR hH hh.cont_h hA.cont_A c).unique
        (hstat x hx y hy c hmin hAvoid)
    have hrev : sym2TensorXRayIntegral n h c.γ c.γ' - oneFormXRayIntegral A c.γ c.γ' = 0 := by
      have h1 := (hasDerivAt_randersLen_zero hR hH hh.cont_h hA.cont_A (reverseCurve c)).unique
        (hstat y hy x hx (reverseCurve c) (isMinimizing_reverse hmin)
          (reverseCurve_outerShell hAvoid))
      dsimp only [randersLinearizedXRay] at h1
      rw [sym2TensorXRayIntegral_reverse, oneFormXRayIntegral_reverse] at h1
      linarith
    exact ⟨by linarith, by linarith⟩
  exact ⟨curved_herglotz_outerShell_sym2Tensor_xray_rigidity_3D hR hr₀0 hr₀R hH hh
      fun x hx y hy c hmin hAvoid => (hdecouple x hx y hy c hmin hAvoid).1,
    curved_herglotz_outerShell_oneForm_xray_rigidity_3D hR hr₀0 hr₀R hH hA
      fun x hx y hy c hmin hAvoid => (hdecouple x hx y hy c hmin hAvoid).2⟩

/-! ## Section 5: Exact Interior-Cloaking Sharpness Converse & Strongly Curved Witness -/

omit [CompleteSpace V] in
/-- **Exact interior-cloaking sharpness converse:** ANY perturbation `(f, h, A)` vanishing on the
outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀` (completely arbitrary inside the unprobed
interior core `Metric.ball 0 r₀`!) has identically zero `I₀ f`, `I₁ A`, `I₂ h`, AND leaves the
nonlinear asymmetric Randers–Finsler length `randersLen n h A ε` identically equal to `radialLen n`
for EVERY `ε ∈ ℝ` along EVERY outer-shell curve `c` avoiding `Metric.closedBall 0 r₀`! -/
theorem outerShell_interior_cloaking_converse {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {f : V → ℝ} {h : V → V →L[ℝ] V →L[ℝ] ℝ} {A : V → V}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hf_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, f z = 0)
    (hh_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, h z = 0)
    (hA_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, A z = 0)
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) :
    geodesicXRayIntegral n f c.γ c.γ' = 0 ∧
      oneFormXRayIntegral A c.γ c.γ' = 0 ∧
      sym2TensorXRayIntegral n h c.γ c.γ' = 0 ∧
      (∀ ε : ℝ, randersLen n h A ε c.γ c.γ' = radialLen n c.γ c.γ') := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c.γ t ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
    fun t ht => ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
  refine ⟨?_, ?_, ?_, fun ε => ?_⟩
  · unfold geodesicXRayIntegral
    have h0 : ∫ t in (0 : ℝ)..1, f (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [hf_supp (c.γ t) (hmem t ht), zero_mul, zero_mul]
    rw [h0, intervalIntegral.integral_zero]
  · unfold oneFormXRayIntegral
    have h0 : ∫ t in (0 : ℝ)..1, inner ℝ (A (c.γ t)) (c.γ' t) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [hA_supp (c.γ t) (hmem t ht), inner_zero_left]
    rw [h0, intervalIntegral.integral_zero]
  · unfold sym2TensorXRayIntegral
    have h0 : ∫ t in (0 : ℝ)..1, h (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [hh_supp (c.γ t) (hmem t ht), zero_apply, zero_apply, zero_div]
    rw [h0, intervalIntegral.integral_zero]
  · unfold randersLen radialLen
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hn0 : 0 ≤ n ‖c.γ t‖ := hnn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩
    rw [hh_supp (c.γ t) (hmem t ht), hA_supp (c.γ t) (hmem t ht)]
    simp only [zero_apply, mul_zero, add_zero, inner_zero_left]
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hn0 (norm_nonneg _))]

/-- **Concrete strongly curved 3D outer-shell witness (`n(r) = 1 + 10 r²`):**
on ANY outer shell `{r₀ ≤ ‖x‖ ≤ R} ⊂ ℝ³` (`0 < r₀ < R`, arbitrary amplitude!), stationary
nonlinear asymmetric Randers–Finsler lengths along minimizing curves between boundary points
strictly avoiding the core `Metric.closedBall 0 r₀` simultaneously recover BOTH `h = L_v g₀`
(`v|_{S²_R} = 0`) AND `A = ∇φ` (`φ|_{S²_R} = 0`, `curl A = 0`) on the outer shell
`closedBall 0 R \ ball 0 r₀`. -/
theorem quadIndex_outerShell_nonlinear_randers_rigidity_3D_example {R r₀ : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hA : IsC1VectorFieldOnBall A DA R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => randersLen (quadIndex 1 10) h A ε c.γ c.γ') 0 0) :
    (∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt (quadIndex 1 10) (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
        HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          h x u w = conformalLieDeriv (quadIndex 1 10) n' v Dv x u w)) ∧
    ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn φ (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
        HasFDerivAt φ (innerSL ℝ (A x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁)) :=
  curved_herglotz_outerShell_nonlinear_randers_rigidity_3D hR hr₀0 hr₀R
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hh hA hstat

end MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D
