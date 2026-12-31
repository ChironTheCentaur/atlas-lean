/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

/-!
# Curved-Metric 3D Herglotz 1-Form (Vector-Field) Geodesic X-Ray Rigidity

Proves coordinate-free **non-radial 3D curved-metric solenoidal 1-form geodesic X-ray rigidity** on
arbitrary-amplitude (non-near-flat) `C²` Herglotz radial balls `(B_R, n₀(‖x‖)² |dx|²)`:
if a `C¹` vector field (1-form) `A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)`
on `Metric.closedBall 0 R` has vanishing line integral `∫₀¹ ⟨A(c.γ t), c.γ' t⟩ dt = 0` along every
length-minimizing `C¹` boundary-to-boundary geodesic `c` in `(B_R, n₀(‖x‖)² |dx|²)`, then:

1. There exists a `C¹` potential `v : EuclideanSpace ℝ (Fin 3) → ℝ` continuous on
   `Metric.closedBall 0 R`, vanishing identically on the entire boundary sphere `Metric.sphere 0 R`,
   with `HasFDerivAt v (innerSL ℝ (A x)) x` on `Metric.ball 0 R` (`A = ∇v`, `v|_{S²_R} = 0`).
2. The Fréchet derivative `DA x` is symmetric (`curl A = 0`) everywhere on `Metric.closedBall 0 R`.

## Proof strategy (Fourier–IBP–Volterra–Abel + Radial-Poincaré Miracle)

1. **Minimizing Clairaut 1-form evaluation:** Along rotated minimizing Clairaut rays `γ_{p, φ₀}`
   in any 2D equatorial plane `span {e₁, e₂}` (which remain strictly inside `Metric.ball 0 R` for
   `t ∈ (0, 1)`), the 1-form line integral equals
   `∫_{r_p}^R ([A_r(r, φ₀ + ψ) - A_r(r, φ₀ - ψ)] + f_ψ(r) [A_φ(r, φ₀ + ψ) + A_φ(r, φ₀ - ψ)]) dr`.
2. **Fourier decoupling & singular IBP:** Projecting against `cos(k φ₀)` and `sin(k φ₀)` and
   integrating the `sin(k ψ(r))` radial-component term by parts via
   `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt` eliminates `sin(k ψ)` and turns
   the equation directly into a single call to `volterra_abel_cos_eq_zero` from
   `CurvedHerglotzGeodesicXRayRigidity3D`.
3. **2D radial-azimuthal curl vanishing:** Differentiating the radial-mode identities in `r`
   and integrating by parts in `φ ∈ [0, 2π]` kills all Fourier modes of the 2D curl
   `r (⟨DA e_r, e_φ⟩ - ⟨DA e_φ, e_r⟩)`, so Parseval (`eq_zero_of_fourier_cos_sin_eq_zero`) yields
   `⟨DA(x) e_r, e_φ⟩ = ⟨DA(x) e_φ, e_r⟩` on every 2D equatorial disk through the origin.
4. **Radial-Poincaré potential & boundary gauge:** For every `y ∈ Metric.ball 0 R` and every
   `v ∈ ℝ³`, the 2D plane `span {y, v}` passes through `0`, so Step 3 immediately gives
   `⟨DA(y) v, y⟩ = ⟨DA(y) y, v⟩`. Plugging this into the star-shaped Poincaré integral
   `u(x) = ∫₀¹ ⟨A(t • x), x⟩ dt` yields `HasFDerivAt u (innerSL ℝ (A x)) x` on `Metric.ball 0 R`.
   FTC along minimizing Clairaut geodesics forces `u` to be constant on `S²_R`, giving
   `v(x) = u(x) - u(x₀)` with `v|_{S²_R} = 0`, and Schwarz symmetry
   (`second_derivative_symmetric_of_eventually_of_real`) closes `DA = DAᵀ` on all of `B_R`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: 1-form line integral & explicit minimizing Clairaut geodesic evaluation -/

omit [CompleteSpace V] in
/-- Differential 1-form (vector-field) line integral `∫₀¹ ⟨A(γ t), γ' t⟩ dt` along a `C¹` curve. -/
def oneFormXRayIntegral (A : V → V) (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, inner ℝ (A (γ t)) (γ' t)

/-- A continuously differentiable vector field `A : V → V` on `Metric.closedBall 0 R` with
continuous Fréchet derivative `DA : V → V →L[ℝ] V`. -/
structure IsC1VectorFieldOnBall (A : V → V) (DA : V → V →L[ℝ] V) (R : ℝ) : Prop where
  hasFDeriv : ∀ x ∈ Metric.closedBall (0 : V) R,
    HasFDerivWithinAt A (DA x) (Metric.closedBall 0 R) x
  cont_A : ContinuousOn A (Metric.closedBall 0 R)
  cont_DA : ContinuousOn DA (Metric.closedBall 0 R)

/-- Explicit minimizing Clairaut geodesic between `x = R u_dir(-Φ)` and `y = R u_dir(Φ)` with
exact velocity formula, strict interior containment `c.γ t ∈ Metric.ball 0 R` for `t ∈ (0, 1)`,
and exact 1-form line integral formula. -/
theorem exists_minimizing_clairaut_oneForm {n ρ' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V} {A : V → V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hA : ContinuousOn A (Metric.closedBall 0 R)) :
    let r_p := turn n R p
    let Φ := rayAngle n R p / 2
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
    let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
    ∃ c : AdmissibleRadialCurve R (R • u_dir (-Φ)) (R • u_dir Φ),
      radialLen n c.γ c.γ' = radialBdryDist n R (R • u_dir (-Φ)) (R • u_dir Φ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R) ∧
      oneFormXRayIntegral A c.γ c.γ' =
        ∫ r in Ioo r_p R,
          ((inner ℝ (A (r • u_dir (ψ r))) (u_dir (ψ r)) -
              inner ℝ (A (r • u_dir (-(ψ r)))) (u_dir (-(ψ r)))) +
            f_ψ r *
              (r * inner ℝ (A (r • u_dir (ψ r))) (w_dir (ψ r)) +
                r * inner ℝ (A (r • u_dir (-(ψ r)))) (w_dir (-(ψ r))))) := by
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
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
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
  let c : AdmissibleRadialCurve R x y := {
    γ := γ
    γ' := γ'
    hasDeriv := hγ_deriv
    cont_deriv := hγ'_cont
    in_ball := fun t ht => by rw [hγ_rad t ht]; exact (hRsym_mem (α t) (hα_mem t ht)).2
    start_eq := by
      change R_sym (α 0) • u_dir (α 0) = x
      have h0 : α 0 = -Φ := by simp [α]
      rw [h0]; simp only [R_sym, abs_neg, abs_of_pos hΦI.1]; rw [hΦdef, hr_Φ]
    end_eq := by
      change R_sym (α 1) • u_dir (α 1) = y
      have h1 : α 1 = Φ := by simp [α]; ring
      rw [h1]; simp only [R_sym, abs_of_pos hΦI.1]; rw [hΦdef, hr_Φ]
  }
  have hball : ∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    change ‖γ t‖ < R
    rw [hγ_rad t ⟨ht.1.le, ht.2.le⟩]
    have hα_lt : |α t| < Φ := abs_lt.2 ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
    have hmem := hRsym_mem (α t) (hα_mem t ⟨ht.1.le, ht.2.le⟩)
    refine lt_of_le_of_ne hmem.2 fun hEq => ?_
    have hψ_eq : ψ (r_rad |α t|) = |α t| :=
      (hr_mem |α t| ⟨abs_nonneg _, hα_lt.le⟩).2
    dsimp only [R_sym] at hEq
    rw [hEq, hψ_R] at hψ_eq
    exact hα_lt.ne hψ_eq.symm
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖c.γ t‖ * ‖c.γ' t‖ = (rhoE n R (r_rad |α t|) ^ 2 / p) * (2 * Φ) := by
    intro t ht
    set a := α t
    have ha : a ∈ Icc (-Φ) Φ := hα_mem t ht
    have hr_mem_t : R_sym a ∈ Icc r_p R := hRsym_mem a ha
    have hr0 : 0 < R_sym a := hrp.1.trans_le hr_mem_t.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hr_mem_t.2⟩
    have hρge : p ≤ rhoE n R (R_sym a) := by
      rw [rhoE_eq hrI, ← hρrp]
      rcases eq_or_lt_of_le hr_mem_t.1 with hEq | hLt
      · rw [← hEq]
      · exact (hm ⟨hrp.1.le, hrp.2.le⟩ hrI hLt).le
    have hR'_sq : R_sym' a ^ 2 = R_sym a ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
      have hsq : R_sym' a ^ 2 = g_rad (R_sym a) ^ 2 := by
        dsimp only [R_sym', R_sym]
        split_ifs with h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (lt_of_not_ge h0), neg_sq]
      rw [hsq, hgraddef, div_pow, mul_pow, sq_sqrt (by nlinarith [hp.1])]
    have hsum_sq : R_sym' a ^ 2 + R_sym a ^ 2 = (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
      rw [hR'_sq]; field_simp [hp.1.ne']; ring
    have hvec_norm : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ =
        R_sym a * rhoE n R (R_sym a) / p := by
      have hsq : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ ^ 2 =
          (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]; exact hsum_sq
      have hρpos : 0 < rhoE n R (R_sym a) := hp0.trans_le hρge
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    have hγ'_norm : ‖γ' t‖ = (2 * Φ) * (R_sym a * rhoE n R (R_sym a) / p) := by
      change ‖(2 * Φ) • (R_sym' a • u_dir a + R_sym a • w_dir a)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hΦI.1]), hvec_norm]
    have hn_eq : n (R_sym a) = rhoE n R (R_sym a) / R_sym a := by
      rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
    change n ‖γ t‖ * ‖γ' t‖ = _
    rw [hγ_rad t ht, hγ'_norm, hn_eq]
    dsimp only [R_sym] at hr0 ⊢; field_simp [hr0.ne', hp0.ne']
  have hlen : radialLen n c.γ c.γ' = radialBdryDist n R x y := by
    rw [radialBdryDist_eq_rayTime hR hn hρd hρ'c hρ'pos hanti hp hπ hx hy hang]
    let Gs : ℝ → ℝ := fun a => rhoE n R (r_rad |a|) ^ 2 / p
    have hGs_c : ContinuousOn Gs (Icc (-Φ) Φ) :=
      (((hcE.continuousOn.comp
        (hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩)
        (mapsTo_univ _ _)).pow 2).div_const p)
    unfold radialLen
    have h1 : ∫ t in (0 : ℝ)..1, n ‖c.γ t‖ * ‖c.γ' t‖ =
        ∫ t in (0 : ℝ)..1, (Gs ∘ α) t * (2 * Φ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht; exact hspeed t ht
    rw [h1]
    have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := α) (f' := fun _ => 2 * Φ) (g := Gs) (a := 0) (b := 1)
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
        convert this using 1; ring)
      (fun _ _ => by linarith [hΦI.1])
    rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
    have hiL := (hGs_c.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
      (μ := volume) (neg_nonpos.2 hΦI.1.le)
    have hiR := (hGs_c.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc
      (μ := volume) hΦI.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hflip : ∫ a in (-Φ)..0, Gs a = ∫ a in (0 : ℝ)..Φ, Gs a := by
      have h1' : ∫ a in (-Φ)..0, Gs a =
          -(∫ a in (-Φ)..0, ((fun u => Gs (-u)) ∘ fun a => -a) a * (-1)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun a _ => by simp
      rw [h1']
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => Gs (-u))
        (a := -Φ) (b := 0) continuousOn_neg (fun z _ => hasDerivAt_neg z)
        (fun _ _ => by norm_num)
      rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
      refine intervalIntegral.integral_congr fun a _ => by simp [Gs]
    rw [hflip, ← two_mul]
    have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := ψ) (f' := f_ψ) (g := Gs) (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
    rw [hψ_0, hψ_R] at hsub2
    rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo,
      rayTime, setIntegral_rhoE hR.le hp.1.le (fun r z => z ^ 2 / (r * √(z ^ 2 - p ^ 2))),
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hψ_nn : 0 ≤ ψ r := by
      rw [← hψ_0]; exact (hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1).le
    have hrr : r_rad (ψ r) = r := hrr_inv r ⟨hr.1.le, hr.2.le⟩
    simp only [Function.comp_apply, Gs, abs_of_nonneg hψ_nn, hrr, hfψdef]
    field_simp [hp0.ne']
  -- Evaluate `oneFormXRayIntegral A c.γ c.γ'`
  have heval : oneFormXRayIntegral A c.γ c.γ' =
      ∫ r in Ioo r_p R,
        ((inner ℝ (A (r • u_dir (ψ r))) (u_dir (ψ r)) -
            inner ℝ (A (r • u_dir (-(ψ r)))) (u_dir (-(ψ r)))) +
          f_ψ r *
            (r * inner ℝ (A (r • u_dir (ψ r))) (w_dir (ψ r)) +
              r * inner ℝ (A (r • u_dir (-(ψ r)))) (w_dir (-(ψ r))))) := by
    let G1 : ℝ → ℝ := fun a =>
      R_sym' a * inner ℝ (A (R_sym a • u_dir a)) (u_dir a) +
        R_sym a * inner ℝ (A (R_sym a • u_dir a)) (w_dir a)
    have hG1_cont : ContinuousOn G1 (Icc (-Φ) Φ) := by
      have hRc : ContinuousOn R_sym (Icc (-Φ) Φ) :=
        hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
      have huc : ContinuousOn u_dir (Icc (-Φ) Φ) :=
        (Real.continuous_cos.continuousOn.smul continuousOn_const).add
          (Real.continuous_sin.continuousOn.smul continuousOn_const)
      have hwc : ContinuousOn w_dir (Icc (-Φ) Φ) :=
        (Real.continuous_sin.continuousOn.neg.smul continuousOn_const).add
          (Real.continuous_cos.continuousOn.smul continuousOn_const)
      have hAc : ContinuousOn (fun a => A (R_sym a • u_dir a)) (Icc (-Φ) Φ) :=
        hA.comp (hRc.smul huc) fun a ha => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg (hrp.1.trans_le (hRsym_mem a ha).1).le]
          exact (hRsym_mem a ha).2
      exact (hRsym'_cont.mul (hAc.inner huc)).add (hRc.mul (hAc.inner hwc))
    unfold oneFormXRayIntegral
    have h1 : ∫ t in (0 : ℝ)..1, inner ℝ (A (c.γ t)) (c.γ' t) =
        ∫ t in (0 : ℝ)..1, (G1 ∘ α) t * (2 * Φ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      change inner ℝ (A (R_sym (α t) • u_dir (α t)))
        ((2 * Φ) • (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t))) = _
      rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
      simp only [Function.comp_apply, G1]; ring
    rw [h1]
    have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := α) (f' := fun _ => 2 * Φ) (g := G1) (a := 0) (b := 1)
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
        convert this using 1; ring)
      (fun _ _ => by linarith [hΦI.1])
    rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
    have hiL := (hG1_cont.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
      (μ := volume) (neg_nonpos.2 hΦI.1.le)
    have hiR :=
      (hG1_cont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc
      (μ := volume) hΦI.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hflip : ∫ a in (-Φ)..0, G1 a = ∫ a in (0 : ℝ)..Φ, G1 (-a) := by
      have h1' : ∫ a in (-Φ)..0, G1 a =
          -(∫ a in (-Φ)..0, ((fun u => G1 (-u)) ∘ fun a => -a) a * (-1)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun a _ => by simp
      rw [h1']
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => G1 (-u))
        (a := -Φ) (b := 0) continuousOn_neg (fun z _ => hasDerivAt_neg z)
        (fun _ _ => by norm_num)
      rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
    rw [hflip]
    have hiL' : IntervalIntegrable (fun a => G1 (-a)) volume 0 Φ :=
      ((hG1_cont.comp continuousOn_neg fun a ha =>
        ⟨by linarith [ha.2], by linarith [ha.1]⟩).mono
        (Icc_subset_Icc_left le_rfl)).intervalIntegrable_of_Icc (μ := volume) hΦI.1.le
    rw [← intervalIntegral.integral_add hiL' hiR]
    have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := ψ) (f' := f_ψ) (g := fun a => G1 (-a) + G1 a) (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
    rw [hψ_0, hψ_R] at hsub2
    rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    have hψ_pos : 0 < ψ r := by
      rw [← hψ_0]; exact hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
    have hrr : r_rad (ψ r) = r := hrr_inv r ⟨hr.1.le, hr.2.le⟩
    have hgf : g_rad r * f_ψ r = 1 := by
      have hrt : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
        rw [rhoE_eq hrI]; have hρgt : p < rho n r := by
          rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
        exact sqrt_pos.2 (by nlinarith [hp.1])
      simp only [hgraddef, hfψdef]; field_simp [hp0.ne', hr0.ne', hrt.ne']
    have hRp : R_sym' (ψ r) = g_rad r := by
      simp only [R_sym', hψ_pos.le, ↓reduceIte, hrr]
    have hRm : R_sym' (-(ψ r)) = -(g_rad r) := by
      simp only [R_sym', not_le.2 (neg_lt_zero.2 hψ_pos), ↓reduceIte, neg_neg, hrr]
    have hS1 : R_sym (ψ r) = r := by dsimp only [R_sym]; rw [abs_of_pos hψ_pos, hrr]
    have hS2 : R_sym (-(ψ r)) = r := by dsimp only [R_sym]; rw [abs_neg, abs_of_pos hψ_pos, hrr]
    simp only [Function.comp_apply, G1, hRp, hRm, hS1, hS2]
    linear_combination
      (inner ℝ (A (r • u_dir (ψ r))) (u_dir (ψ r)) -
        inner ℝ (A (r • u_dir (-(ψ r)))) (u_dir (-(ψ r)))) * hgf
  exact ⟨c, hlen, hball, heval⟩

/-- Any two distinct non-antipodal boundary points `x, y ∈ Metric.sphere 0 R` are joined by a
minimizing `C¹` Clairaut geodesic lying strictly inside `Metric.ball 0 R` for `t ∈ (0, 1)`. -/
theorem exists_minimizing_clairaut_between {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R)
    (hx : x ∈ Metric.sphere (0 : V) R) (hy : y ∈ Metric.sphere (0 : V) R)
    (h0 : 0 < angle x y) (hπ : angle x y < π) :
    ∃ c : AdmissibleRadialCurve R x y,
      radialLen n c.γ c.γ' = radialBdryDist n R x y ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := h.exists_rho_deriv_lip
  have hn := h.simple.cont
  have hanti := h.simple.angle_strictAnti.antitoneOn
  obtain ⟨-, p_inv, hp_inv, -⟩ := h.simple.exists_angle_inv hR
  set p := p_inv (angle x y)
  obtain ⟨hp, hθp⟩ := hp_inv (angle x y) ⟨h0, hπ⟩
  have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hny : ‖y‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  set Φ := angle x y / 2 with hΦdef
  have hΦI : Φ ∈ Ioo 0 (π / 2) := ⟨by linarith, by linarith⟩
  have hcos_pos : 0 < Real.cos Φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hΦI.1], hΦI.2⟩
  have hsin_pos : 0 < Real.sin Φ := Real.sin_pos_of_pos_of_lt_pi hΦI.1 (by linarith [hΦI.2])
  have hxy_in : inner ℝ x y = R ^ 2 * Real.cos (2 * Φ) := by
    have hca := cos_angle x y
    rw [hnx, hny] at hca
    have h2 : 2 * Φ = angle x y := by linarith [hΦdef]
    rw [h2, hca]; field_simp [hR.ne']
  let u₁ : V := (1 / (2 * R * Real.cos Φ)) • (y + x)
  let u₂ : V := (1 / (2 * R * Real.sin Φ)) • (y - x)
  have hu₁ : ‖u₁‖ = 1 := by
    have hsq : ‖y + x‖ ^ 2 = (2 * R * Real.cos Φ) ^ 2 := by
      rw [norm_add_sq_real, hny, hnx, real_inner_comm, hxy_in, Real.cos_two_mul]; ring
    have hnyx : ‖y + x‖ = 2 * R * Real.cos Φ :=
      (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    dsimp only [u₁]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnyx]; field_simp [hR.ne', hcos_pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    have hsq : ‖y - x‖ ^ 2 = (2 * R * Real.sin Φ) ^ 2 := by
      rw [norm_sub_sq_real, hny, hnx, real_inner_comm, hxy_in, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq Φ]
    have hnyx : ‖y - x‖ = 2 * R * Real.sin Φ :=
      (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    dsimp only [u₂]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnyx]; field_simp [hR.ne', hsin_pos.ne']
  have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
    dsimp only [u₁, u₂]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y, hnx, hny]
    simp only [conj_trivial]; ring
  obtain ⟨c, hmin, hball, -⟩ := exists_minimizing_clairaut_oneForm (A := fun _ => 0)
    hR hn hρd hρ'c hρ'pos hanti hp (by rw [hθp]; exact hπ) hu₁ hu₂ hu₁₂ continuousOn_const
  have hx_eq : R • (Real.cos (-(rayAngle n R p / 2)) • u₁ +
      Real.sin (-(rayAngle n R p / 2)) • u₂) = x := by
    rw [hθp, ← hΦdef, Real.cos_neg, Real.sin_neg]
    dsimp only [u₁, u₂]
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : R * Real.cos Φ * (1 / (2 * R * Real.cos Φ)) = 1 / 2 := by
      field_simp [hR.ne', hcos_pos.ne']
    have h2 : R * -Real.sin Φ * (1 / (2 * R * Real.sin Φ)) = -(1 / 2) := by
      field_simp [hR.ne', hsin_pos.ne']
    rw [h1, h2]; module
  have hy_eq : R • (Real.cos (rayAngle n R p / 2) • u₁ +
      Real.sin (rayAngle n R p / 2) • u₂) = y := by
    rw [hθp, ← hΦdef]
    dsimp only [u₁, u₂]
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : R * Real.cos Φ * (1 / (2 * R * Real.cos Φ)) = 1 / 2 := by
      field_simp [hR.ne', hcos_pos.ne']
    have h2 : R * Real.sin Φ * (1 / (2 * R * Real.sin Φ)) = 1 / 2 := by
      field_simp [hR.ne', hsin_pos.ne']
    rw [h1, h2]; module
  let c' : AdmissibleRadialCurve R x y := {
    γ := c.γ
    γ' := c.γ'
    hasDeriv := c.hasDeriv
    cont_deriv := c.cont_deriv
    in_ball := c.in_ball
    start_eq := by rw [c.start_eq, hx_eq]
    end_eq := by rw [c.end_eq, hy_eq]
  }
  have hmin' : radialLen n c'.γ c'.γ' = radialBdryDist n R x y := by
    change radialLen n c.γ c.γ' = radialBdryDist n R x y
    rw [hmin]; dsimp only; rw [hx_eq, hy_eq]
  exact ⟨c', hmin', hball⟩

/-! ## Section 2: Fourier shift difference identity & singular radial IBP -/

/-- Anti-symmetric `2π`-periodic Fourier shift identity:
`∫₀^{2π} (g(φ₀ + δ) - g(φ₀ - δ)) cos(k φ₀) dφ₀ = 2 sin(k δ) ∫₀^{2π} g(θ) sin(k θ) dθ`,
`∫₀^{2π} (g(φ₀ + δ) - g(φ₀ - δ)) sin(k φ₀) dφ₀ = -2 sin(k δ) ∫₀^{2π} g(θ) cos(k θ) dθ`. -/
theorem plane_fourier_shift_diff {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * π)) (k : ℕ) (isSin : Bool) (δ : ℝ) :
    ∫ φ₀ in (0 : ℝ)..2 * π,
        (g (φ₀ + δ) - g (φ₀ - δ)) *
          (if isSin then Real.sin ((k : ℝ) * φ₀) else Real.cos ((k : ℝ) * φ₀)) =
      (if isSin then -(2 * Real.sin ((k : ℝ) * δ)) else 2 * Real.sin ((k : ℝ) * δ)) *
        ∫ θ in (0 : ℝ)..2 * π,
          g θ * (if isSin then Real.cos ((k : ℝ) * θ) else Real.sin ((k : ℝ) * θ)) := by
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let dual : ℝ → ℝ := fun φ => if isSin then Real.cos ((k : ℝ) * φ) else Real.sin ((k : ℝ) * φ)
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have htrig_per : Function.Periodic trig (2 * π) := by
    intro φ; dsimp only [trig]; split_ifs
    · rw [mul_add, Real.sin_add_nat_mul_two_pi]
    · rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hi_p : IntervalIntegrable (fun φ₀ => g (φ₀ + δ) * trig φ₀) volume 0 (2 * π) :=
    ((hg_cont.comp (continuous_id.add continuous_const)).mul htrig_cont).intervalIntegrable _ _
  have hi_m : IntervalIntegrable (fun φ₀ => g (φ₀ - δ) * trig φ₀) volume 0 (2 * π) :=
    ((hg_cont.comp (continuous_id.sub continuous_const)).mul htrig_cont).intervalIntegrable _ _
  have hsub_eq : ∫ φ₀ in (0 : ℝ)..2 * π, (g (φ₀ + δ) - g (φ₀ - δ)) * trig φ₀ =
      (∫ φ₀ in (0 : ℝ)..2 * π, g (φ₀ + δ) * trig φ₀) -
        ∫ φ₀ in (0 : ℝ)..2 * π, g (φ₀ - δ) * trig φ₀ := by
    rw [← intervalIntegral.integral_sub hi_p hi_m]
    refine intervalIntegral.integral_congr fun φ₀ _ => by ring
  have hshift : ∀ s : ℝ, ∫ φ₀ in (0 : ℝ)..2 * π, g (φ₀ + s) * trig φ₀ =
      ∫ θ in (0 : ℝ)..2 * π, g θ * trig (θ - s) := fun s => by
    have h1 := intervalIntegral.integral_comp_add_right
      (f := fun θ => g θ * trig (θ - s)) (a := 0) (b := 2 * π) s
    have hper : Function.Periodic (fun θ => g θ * trig (θ - s)) (2 * π) := fun θ => by
      simp only [hg_per θ, show θ + 2 * π - s = (θ - s) + 2 * π by ring]; rw [htrig_per]
    have h2 := hper.intervalIntegral_add_eq s 0
    rw [zero_add] at h2
    rw [show (0 : ℝ) + s = s by ring, add_comm (2 * π) s] at h1
    have hcongr : ∫ x in (0 : ℝ)..2 * π, g (x + s) * trig (x + s - s) =
        ∫ x in (0 : ℝ)..2 * π, g (x + s) * trig x :=
      intervalIntegral.integral_congr fun x _ => by rw [add_sub_cancel_right]
    linarith
  have hshift_m : ∫ φ₀ in (0 : ℝ)..2 * π, g (φ₀ - δ) * trig φ₀ =
      ∫ θ in (0 : ℝ)..2 * π, g θ * trig (θ + δ) := by
    simpa [sub_eq_add_neg] using hshift (-δ)
  change ∫ φ₀ in (0 : ℝ)..2 * π, (g (φ₀ + δ) - g (φ₀ - δ)) * trig φ₀ = _
  rw [hsub_eq, hshift δ, hshift_m]
  have hi1 : IntervalIntegrable (fun θ => g θ * trig (θ - δ)) volume 0 (2 * π) :=
    (hg_cont.mul (htrig_cont.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => g θ * trig (θ + δ)) volume 0 (2 * π) :=
    (hg_cont.mul (htrig_cont.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hcomb : ∀ θ : ℝ,
      g θ * trig (θ - δ) - g θ * trig (θ + δ) =
        (if isSin then -(2 * Real.sin ((k : ℝ) * δ)) else 2 * Real.sin ((k : ℝ) * δ)) *
          (g θ * dual θ) := fun θ => by
    dsimp only [trig, dual]; split_ifs
    · rw [mul_sub, mul_add, Real.sin_sub, Real.sin_add]; ring
    · rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hcomb, intervalIntegral.integral_const_mul]; rfl

/-- Singular radial integration by parts eliminating `sin(k ψ(r))` at the turning point `r_p`
where `ψ(r_p) = 0` and `ψ' = f_ψ` is integrable on `(r_p, R]`. -/
theorem ibp_sin_psi_mode {f_ψ m : ℝ → ℝ} {r_p R : ℝ} (k : ℕ) (hrpR : r_p < R)
    (hfψ_cont : ContinuousOn f_ψ (Ioi r_p)) (hfψ_int : IntegrableOn f_ψ (Ioc r_p R))
    (hm_cont : ContinuousOn m (Icc r_p R)) :
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
    let U : ℝ → ℝ := fun r => ∫ t in r..R, m t
    ∫ r in Ioo r_p R, Real.sin ((k : ℝ) * ψ r) * m r =
      ∫ r in Ioo r_p R, (k : ℝ) * f_ψ r * Real.cos ((k : ℝ) * ψ r) * U r := by
  let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
  let U : ℝ → ℝ := fun r => ∫ t in r..R, m t
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrpR.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hfψ_int)
    rwa [uIcc_of_le hrpR.le] at h1
  have hψ_deriv : ∀ r ∈ Ioo r_p R, HasDerivAt ψ (f_ψ r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
        (hfψ_int.mono_set (Ioc_subset_Ioc_right hr.2.le)))
      (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
      (hfψ_cont.continuousAt (Ioi_mem_nhds hr.1))
  have hm_int : IntervalIntegrable m volume r_p R :=
    hm_cont.intervalIntegrable_of_Icc (μ := volume) hrpR.le
  have hU_cont : ContinuousOn U (Icc r_p R) := by
    have h1 : ContinuousOn (fun r => ∫ t in r_p..r, m t) (Icc r_p R) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
        (f := m) (by rw [uIcc_of_le hrpR.le]; exact hm_cont.integrableOn_Icc)
      rwa [uIcc_of_le hrpR.le] at this
    refine ((continuousOn_const (c := ∫ t in r_p..R, m t)).sub h1).congr fun r hr => ?_
    have hi1 : IntervalIntegrable m volume r_p r :=
      (hm_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hi2 : IntervalIntegrable m volume r R :=
      (hm_cont.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc (μ := volume) hr.2
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    simp only [Pi.sub_apply, U]; linarith
  have hU_deriv : ∀ r ∈ Ioo r_p R, HasDerivAt U (-m r) r := fun r hr => by
    have h1 := intervalIntegral.integral_hasDerivAt_left
      ((hm_cont.mono (Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc (μ := volume) hr.2.le)
      ((hm_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hm_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
    exact h1
  have hu_cont : ContinuousOn (fun r => Real.sin ((k : ℝ) * ψ r)) (uIcc r_p R) := by
    rw [uIcc_of_le hrpR.le]
    exact Real.continuous_sin.continuousOn.comp (continuousOn_const.mul hψ_cont) (mapsTo_univ _ _)
  have hv_cont : ContinuousOn U (uIcc r_p R) := by rw [uIcc_of_le hrpR.le]; exact hU_cont
  have hu_deriv : ∀ r ∈ Ioo (min r_p R) (max r_p R),
      HasDerivAt (fun r => Real.sin ((k : ℝ) * ψ r))
        (Real.cos ((k : ℝ) * ψ r) * ((k : ℝ) * f_ψ r)) r := fun r hr => by
    rw [min_eq_left hrpR.le, max_eq_right hrpR.le] at hr
    exact (Real.hasDerivAt_sin ((k : ℝ) * ψ r)).comp r ((hψ_deriv r hr).const_mul (k : ℝ))
  have hv_deriv : ∀ r ∈ Ioo (min r_p R) (max r_p R), HasDerivAt U (-m r) r := fun r hr => by
    rw [min_eq_left hrpR.le, max_eq_right hrpR.le] at hr; exact hU_deriv r hr
  have hu'_int : IntervalIntegrable
      (fun r => Real.cos ((k : ℝ) * ψ r) * ((k : ℝ) * f_ψ r)) volume r_p R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrpR.le]
    have hdom : IntegrableOn (fun r => (k : ℝ) * ‖f_ψ r‖) (Ioc r_p R) :=
      hfψ_int.norm.const_mul (k : ℝ)
    have haesm : AEStronglyMeasurable
        (fun r => Real.cos ((k : ℝ) * ψ r) * ((k : ℝ) * f_ψ r)) (volume.restrict (Ioc r_p R)) := by
      have hc : ContinuousOn (fun r => Real.cos ((k : ℝ) * ψ r) * ((k : ℝ) * f_ψ r)) (Ioc r_p R) :=
        (Real.continuous_cos.continuousOn.comp
          (continuousOn_const.mul (hψ_cont.mono Ioc_subset_Icc_self)) (mapsTo_univ _ _)).mul
          (continuousOn_const.mul (hfψ_cont.mono fun _ h => h.1))
      exact hc.aestronglyMeasurable measurableSet_Ioc
    refine hdom.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    calc |Real.cos ((k : ℝ) * ψ r)| * ((k : ℝ) * |f_ψ r|)
        ≤ 1 * ((k : ℝ) * |f_ψ r|) :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      _ = (k : ℝ) * |f_ψ r| := one_mul _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hm_int.neg
  have hUR : U R = 0 := intervalIntegral.integral_same
  have hψ0 : ψ r_p = 0 := intervalIntegral.integral_same
  rw [hUR, mul_zero, hψ0, mul_zero, Real.sin_zero, zero_mul, sub_self, zero_sub] at hibp
  have hneg : ∫ r in r_p..R, Real.sin ((k : ℝ) * ψ r) * (-m r) =
      -(∫ r in r_p..R, Real.sin ((k : ℝ) * ψ r) * m r) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ => by ring
  rw [hneg, neg_inj] at hibp
  dsimp only
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hrpR.le, ← intervalIntegral.integral_of_le hrpR.le, hibp]
  refine intervalIntegral.integral_congr fun r _ => by ring

/-! ## Section 3: 2D plane Fourier–Volterra decoupling & curl vanishing -/

/-- Fubini + Fourier shift + singular radial IBP reducing the vanishing 1-form X-ray data on
`span {e₁, e₂}` to a pure cosine-weighted radial integral for every mode `(k, isSin)`. -/
theorem oneForm_mode_radial_eq_zero {n ρ' : ℝ → ℝ} {R p : ℝ} {e₁ e₂ : V} {A : V → V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hA : ContinuousOn A (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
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
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => by
    have hsq : ‖u_e φ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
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
  have hAr_per : ∀ r : ℝ, Function.Periodic (Ar r) (2 * π) := fun r φ => by
    simp only [Ar, u_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hAp_per : ∀ r : ℝ, Function.Periodic (Ap r) (2 * π) := fun r φ => by
    simp only [Ap, u_e, w_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hA_joint : ContinuousOn (fun z : ℝ × ℝ => A (z.1 • u_e z.2))
      (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
    hA.comp (continuous_fst.smul (hu_cont.comp continuous_snd)).continuousOn fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.1.1,
        hu_norm, mul_one]; exact hz.1.2
  have hAr_joint : ContinuousOn (fun z : ℝ × ℝ => Ar z.1 z.2) (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
    hA_joint.inner (hu_cont.comp continuous_snd).continuousOn
  have hAp_joint : ContinuousOn (fun z : ℝ × ℝ => Ap z.1 z.2) (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
    continuous_fst.continuousOn.mul (hA_joint.inner (hw_cont.comp continuous_snd).continuousOn)
  have hray_zero : ∀ φ₀ : ℝ,
      ∫ r in Ioo r_p R,
        ((Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) +
          f_ψ r * (Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r))) = 0 := by
    intro φ₀
    let u₁ : V := u_e φ₀
    let u₂ : V := w_e φ₀
    have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
      have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁]
      simp only [conj_trivial]; ring
    obtain ⟨c, hmin, -, heval⟩ :=
      exists_minimizing_clairaut_oneForm hR hn hρd hρ'c hρ'pos hanti hp hπ
        (hu_norm φ₀) (hw_norm φ₀) hu₁₂ hA
    have hnx : R • (Real.cos (-(rayAngle n R p / 2)) • u₁ +
        Real.sin (-(rayAngle n R p / 2)) • u₂) ∈ Metric.sphere (0 : V) R := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
      have hrot : Real.cos (-(rayAngle n R p / 2)) • u₁ +
          Real.sin (-(rayAngle n R p / 2)) • u₂ = u_e (φ₀ - rayAngle n R p / 2) := by
        dsimp only [u₁, u₂, u_e, w_e]; rw [Real.cos_neg, Real.sin_neg, Real.cos_sub, Real.sin_sub]
        simp only [smul_add, smul_smul]; module
      rw [hrot, hu_norm, mul_one]
    have hny : R • (Real.cos (rayAngle n R p / 2) • u₁ +
        Real.sin (rayAngle n R p / 2) • u₂) ∈ Metric.sphere (0 : V) R := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
      have hrot : Real.cos (rayAngle n R p / 2) • u₁ +
          Real.sin (rayAngle n R p / 2) • u₂ = u_e (φ₀ + rayAngle n R p / 2) := by
        dsimp only [u₁, u₂, u_e, w_e]; rw [Real.cos_add, Real.sin_add]
        simp only [smul_add, smul_smul]; module
      rw [hrot, hu_norm, mul_one]
    have h0 := hxray _ hnx _ hny c hmin
    rw [heval] at h0
    have hrot_u : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ = u_e (φ₀ + a) := fun a => by
      dsimp only [u₁, u₂, u_e, w_e]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    have hrot_w : ∀ a : ℝ, (-Real.sin a) • u₁ + Real.cos a • u₂ = w_e (φ₀ + a) := fun a => by
      dsimp only [u₁, u₂, u_e, w_e]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    dsimp only [u₁, u₂] at hrot_u hrot_w
    dsimp only [Ar, Ap, f_ψ, ψ]; rw [← h0]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    simp only [hrot_u, hrot_w, ← sub_eq_add_neg]; rfl
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let μφ := volume.restrict (Ioo (0 : ℝ) (2 * π))
  let μr := volume.restrict (Ioo r_p R)
  let G2 : ℝ → ℝ → ℝ := fun φ₀ r =>
    ((Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) + f_ψ r * (Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r))) * trig φ₀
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
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p)
      (b := R) (f := f_ψ)
      (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hG2_int : Integrable (Function.uncurry G2) (μφ.prod μr) := by
    obtain ⟨MA, hMA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hA_joint
    have hMA_all : ∀ r ∈ Icc 0 R, ∀ φ : ℝ, ‖A (r • u_e φ)‖ ≤ MA := by
      intro r hr φ
      let k0 : ℤ := ⌊φ / (2 * π)⌋
      let φ' := φ - (k0 : ℝ) * (2 * π)
      have hφ' : φ' ∈ Icc 0 (2 * π) := by
        have hf1 := Int.floor_le (φ / (2 * π))
        have hf2 := Int.lt_floor_add_one (φ / (2 * π))
        exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
          by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
      have hper : u_e φ' = u_e φ := by
        simp only [u_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      simpa [hper] using hMA (r, φ') ⟨hr, hφ'⟩
    have hMA_nn : 0 ≤ MA := (norm_nonneg _).trans (hMA_all 0 ⟨le_rfl, hR.le⟩ 0)
    have hG2_aesm : AEStronglyMeasurable (Function.uncurry G2) (μφ.prod μr) := by
      have hcont : ContinuousOn (Function.uncurry G2) (Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R) := by
        have hψ2 : ContinuousOn (fun z : ℝ × ℝ => ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hψ_cont.comp continuous_snd.continuousOn fun z hz => ⟨hz.2.1.le, hz.2.2.le⟩
        have hadd : ContinuousOn (fun z : ℝ × ℝ => z.1 + ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          continuous_fst.continuousOn.add hψ2
        have hsub : ContinuousOn (fun z : ℝ × ℝ => z.1 - ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          continuous_fst.continuousOn.sub hψ2
        have hAp1 : ContinuousOn (fun z : ℝ × ℝ => A (z.2 • u_e (z.1 + ψ z.2)))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hA.comp (continuous_snd.continuousOn.smul
            (hu_cont.continuousOn.comp hadd (mapsTo_univ _ _)))
            fun z hz => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (hrp.1.trans hz.2.1).le, hu_norm, mul_one]; exact hz.2.2.le
        have hAm1 : ContinuousOn (fun z : ℝ × ℝ => A (z.2 • u_e (z.1 - ψ z.2)))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hA.comp (continuous_snd.continuousOn.smul
            (hu_cont.continuousOn.comp hsub (mapsTo_univ _ _)))
            fun z hz => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (hrp.1.trans hz.2.1).le, hu_norm, mul_one]; exact hz.2.2.le
        have hfψ2 : ContinuousOn (fun z : ℝ × ℝ => f_ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hfψ_cont.comp continuous_snd.continuousOn fun z hz => hz.2.1
        have hArp := hAp1.inner (𝕜 := ℝ) (hu_cont.continuousOn.comp hadd (mapsTo_univ _ _))
        have hArm := hAm1.inner (𝕜 := ℝ) (hu_cont.continuousOn.comp hsub (mapsTo_univ _ _))
        have hApp := continuous_snd.continuousOn.mul
          (hAp1.inner (𝕜 := ℝ) (hw_cont.continuousOn.comp hadd (mapsTo_univ _ _)))
        have hApm := continuous_snd.continuousOn.mul
          (hAm1.inner (𝕜 := ℝ) (hw_cont.continuousOn.comp hsub (mapsTo_univ _ _)))
        exact ((hArp.sub hArm).add (hfψ2.mul (hApp.add hApm))).mul
          (htrig_cont.comp continuous_fst).continuousOn
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    have hdom_r : IntegrableOn (fun r => 2 * MA + 2 * R * MA * f_ψ r) (Ioo r_p R) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
        ((hAi.mono_set Ioo_subset_Ioc_self).const_mul (2 * R * MA))
    have hdom : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * (2 * MA + 2 * R * MA * f_ψ z.2))
        (μφ.prod μr) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).mul_prod hdom_r
    refine hdom.mono' hG2_aesm ?_
    have hmem : ∀ᵐ z ∂(μφ.prod μr), z ∈ Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with z hz
    have hr0 : 0 < z.2 := hrp.1.trans hz.2.1
    have hrI : z.2 ∈ Icc 0 R := ⟨hr0.le, hz.2.2.le⟩
    have hfψ_nn : 0 ≤ f_ψ z.2 := by
      simp only [hfψdef]; exact div_nonneg hp.1.le (mul_nonneg hr0.le (sqrt_nonneg _))
    have htr_le : |trig z.1| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hAr_bd : ∀ φ : ℝ, |Ar z.2 φ| ≤ MA := fun φ => by
      dsimp only [Ar]
      calc |inner ℝ (A (z.2 • u_e φ)) (u_e φ)|
          ≤ ‖A (z.2 • u_e φ)‖ * ‖u_e φ‖ := abs_real_inner_le_norm _ _
        _ ≤ MA * 1 := by
          rw [hu_norm]; exact mul_le_mul_of_nonneg_right (hMA_all z.2 hrI φ) zero_le_one
        _ = MA := mul_one _
    have hAp_bd : ∀ φ : ℝ, |Ap z.2 φ| ≤ R * MA := fun φ => by
      dsimp only [Ap]; rw [abs_mul, abs_of_pos hr0]
      have h1 : |inner ℝ (A (z.2 • u_e φ)) (w_e φ)| ≤ MA := by
        calc |inner ℝ (A (z.2 • u_e φ)) (w_e φ)|
            ≤ ‖A (z.2 • u_e φ)‖ * ‖w_e φ‖ := abs_real_inner_le_norm _ _
          _ ≤ MA * 1 := by
              rw [hw_norm]; exact mul_le_mul_of_nonneg_right (hMA_all z.2 hrI φ) zero_le_one
          _ = MA := mul_one _
      exact mul_le_mul hz.2.2.le h1 (abs_nonneg _) hR.le
    simp only [Function.uncurry, G2, Real.norm_eq_abs, abs_mul, one_mul]
    have hcore : |(Ar z.2 (z.1 + ψ z.2) - Ar z.2 (z.1 - ψ z.2)) +
        f_ψ z.2 * (Ap z.2 (z.1 + ψ z.2) + Ap z.2 (z.1 - ψ z.2))| ≤
        2 * MA + 2 * R * MA * f_ψ z.2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |Ar z.2 (z.1 + ψ z.2) - Ar z.2 (z.1 - ψ z.2)|
            ≤ |Ar z.2 (z.1 + ψ z.2)| + |Ar z.2 (z.1 - ψ z.2)| := abs_sub _ _
          _ ≤ MA + MA := add_le_add (hAr_bd _) (hAr_bd _)
          _ = 2 * MA := by ring
      · rw [abs_mul, abs_of_nonneg hfψ_nn]
        have hsum : |Ap z.2 (z.1 + ψ z.2) + Ap z.2 (z.1 - ψ z.2)| ≤ 2 * R * MA := by
          calc |Ap z.2 (z.1 + ψ z.2) + Ap z.2 (z.1 - ψ z.2)|
              ≤ |Ap z.2 (z.1 + ψ z.2)| + |Ap z.2 (z.1 - ψ z.2)| := abs_add_le _ _
            _ ≤ R * MA + R * MA := add_le_add (hAp_bd _) (hAp_bd _)
            _ = 2 * R * MA := by ring
        calc f_ψ z.2 * |Ap z.2 (z.1 + ψ z.2) + Ap z.2 (z.1 - ψ z.2)|
            ≤ f_ψ z.2 * (2 * R * MA) := mul_le_mul_of_nonneg_left hsum hfψ_nn
          _ = 2 * R * MA * f_ψ z.2 := by ring
    calc |(Ar z.2 (z.1 + ψ z.2) - Ar z.2 (z.1 - ψ z.2)) +
            f_ψ z.2 * (Ap z.2 (z.1 + ψ z.2) + Ap z.2 (z.1 - ψ z.2))| * |trig z.1|
        ≤ (2 * MA + 2 * R * MA * f_ψ z.2) * 1 :=
          mul_le_mul hcore htr_le (abs_nonneg _) (by positivity)
      _ = 2 * MA + 2 * R * MA * f_ψ z.2 := mul_one _
  have hswap := MeasureTheory.integral_integral_swap hG2_int
  have hLHS : ∫ φ₀, ∫ r, G2 φ₀ r ∂μr ∂μφ = 0 := by
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ₀ => ?_)
    dsimp only [G2, μr, Pi.zero_apply]
    rw [MeasureTheory.integral_mul_const, hray_zero φ₀, zero_mul]
  have hRHS_zero : ∫ r, ∫ φ₀, G2 φ₀ r ∂μφ ∂μr = 0 := by linarith
  have hinner_eq : ∫ r in Ioo r_p R,
      (2 * sgn * Real.sin ((k : ℝ) * ψ r) * ar_dual r +
        2 * Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) = 0 := by
    rw [← hRHS_zero]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
    have hcA : Continuous (fun φ => A (r • u_e φ)) :=
      hA.comp_continuous (continuous_const.smul hu_cont) fun φ => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hrI.1,
          hu_norm, mul_one]; exact hrI.2
    have hc_Ar : Continuous (Ar r) := hcA.inner hu_cont
    have hc_Ap : Continuous (Ap r) := continuous_const.mul (hcA.inner hw_cont)
    dsimp only [G2, μφ]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le]
    have hi1 : IntervalIntegrable
        (fun φ₀ => (Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) * trig φ₀) volume 0 (2 * π) :=
      (((hc_Ar.comp (continuous_id.add continuous_const)).sub
        (hc_Ar.comp (continuous_id.sub continuous_const))).mul htrig_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun φ₀ => f_ψ r * ((Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r)) * trig φ₀)) volume 0 (2 * π) :=
      (continuous_const.mul (((hc_Ap.comp (continuous_id.add continuous_const)).add
        (hc_Ap.comp (continuous_id.sub continuous_const))).mul htrig_cont)).intervalIntegrable _ _
    have hsp : ∫ φ₀ in (0 : ℝ)..2 * π,
        ((Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) +
          f_ψ r * (Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r))) * trig φ₀ =
        (∫ φ₀ in (0 : ℝ)..2 * π, (Ar r (φ₀ + ψ r) - Ar r (φ₀ - ψ r)) * trig φ₀) +
          f_ψ r * ∫ φ₀ in (0 : ℝ)..2 * π, (Ap r (φ₀ + ψ r) + Ap r (φ₀ - ψ r)) * trig φ₀ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun φ₀ _ => by ring
    rw [hsp, plane_fourier_shift_diff hc_Ar (hAr_per r) k isSin (ψ r),
      plane_fourier_shift_combine hc_Ap (hAp_per r) k isSin (ψ r)]
    dsimp only [sgn, ar_dual, ap_mode, trig, dual]; split_ifs <;> ring
  -- Apply `ibp_sin_psi_mode` to the first term
  have har_cont : ContinuousOn ar_dual (Icc 0 R) := by
    have hjoint : ContinuousOn (fun z : ℝ × ℝ => Ar z.1 z.2 * dual z.2)
        (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
      hAr_joint.mul (hdual_cont.comp continuous_snd).continuousOn
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
    refine Metric.continuousOn_iff.2 fun r hr δ hδ => ?_
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (2 * π + 1))
      (div_pos hδ (by positivity))
    refine ⟨η, hηpos, fun r' hr' hrr' => ?_⟩
    rw [Real.dist_eq]
    have hc_r : ContinuousOn (fun φ => Ar r φ * dual φ) (Icc 0 (2 * π)) :=
      hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr, hφ⟩
    have hc_r' : ContinuousOn (fun φ => Ar r' φ * dual φ) (Icc 0 (2 * π)) :=
      hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr', hφ⟩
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
  have hap_cont : ContinuousOn ap_mode (Icc 0 R) := by
    have hjoint : ContinuousOn (fun z : ℝ × ℝ => Ap z.1 z.2 * trig z.2)
        (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
      hAp_joint.mul (htrig_cont.comp continuous_snd).continuousOn
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
    refine Metric.continuousOn_iff.2 fun r hr δ hδ => ?_
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (2 * π + 1))
      (div_pos hδ (by positivity))
    refine ⟨η, hηpos, fun r' hr' hrr' => ?_⟩
    rw [Real.dist_eq]
    have hc_r : ContinuousOn (fun φ => Ap r φ * trig φ) (Icc 0 (2 * π)) :=
      hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr, hφ⟩
    have hc_r' : ContinuousOn (fun φ => Ap r' φ * trig φ) (Icc 0 (2 * π)) :=
      hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hr', hφ⟩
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
  have hibp := ibp_sin_psi_mode k hrp.2 hfψ_cont hAi (har_cont.mono (Icc_subset_Icc_left hrp.1.le))
  have hint1 : IntegrableOn (fun r => Real.sin ((k : ℝ) * ψ r) * ar_dual r) (Ioo r_p R) := by
    have hc : ContinuousOn (fun r => Real.sin ((k : ℝ) * ψ r) * ar_dual r) (Icc r_p R) :=
      (Real.continuous_sin.continuousOn.comp (continuousOn_const.mul hψ_cont) (mapsTo_univ _ _)).mul
        (har_cont.mono (Icc_subset_Icc_left hrp.1.le))
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint2 : IntegrableOn
      (fun r => Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) (Ioo r_p R) := by
    obtain ⟨Map, hMap⟩ := isCompact_Icc.exists_bound_of_continuousOn hap_cont
    have hMap_nn : 0 ≤ Map := (norm_nonneg _).trans (hMap 0 ⟨le_rfl, hR.le⟩)
    have hdom : IntegrableOn (fun r => Map * ‖f_ψ r‖) (Ioo r_p R) :=
      (hAi.mono_set Ioo_subset_Ioc_self).norm.const_mul Map
    have hc : ContinuousOn (fun r => Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) (Ioo r_p R) :=
      ((Real.continuous_cos.continuousOn.comp
        (continuousOn_const.mul (hψ_cont.mono Ioo_subset_Icc_self)) (mapsTo_univ _ _)).mul
        (hfψ_cont.mono fun _ h => h.1)).mul
        (hap_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hrp.1.le)))
    refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    have h1 : |Real.cos ((k : ℝ) * ψ r)| * |f_ψ r| ≤ |f_ψ r| := by
      simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg (f_ψ r))
    have h2 : |ap_mode r| ≤ Map := by simpa [Real.norm_eq_abs] using hMap r hrI
    calc |Real.cos ((k : ℝ) * ψ r)| * |f_ψ r| * |ap_mode r|
        ≤ |f_ψ r| * Map := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ = Map * |f_ψ r| := mul_comm _ _
  have hint3 : IntegrableOn
      (fun r => (k : ℝ) * f_ψ r * Real.cos ((k : ℝ) * ψ r) * ∫ t in r..R, ar_dual t)
      (Ioo r_p R) := by
    obtain ⟨Mar, hMar⟩ := isCompact_Icc.exists_bound_of_continuousOn har_cont
    have hMar_nn : 0 ≤ Mar := (norm_nonneg _).trans (hMar 0 ⟨le_rfl, hR.le⟩)
    have hU_c : ContinuousOn (fun r => ∫ t in r..R, ar_dual t) (Icc r_p R) := by
      have h1 : ContinuousOn (fun r => ∫ t in r_p..r, ar_dual t) (Icc r_p R) := by
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
          (f := ar_dual)
          (by rw [uIcc_of_le hrp.2.le]
              exact (har_cont.mono (Icc_subset_Icc_left hrp.1.le)).integrableOn_Icc)
        rwa [uIcc_of_le hrp.2.le] at this
      refine ((continuousOn_const (c := ∫ t in r_p..R, ar_dual t)).sub h1).congr
        fun r hr => ?_
      have hi1 := (har_cont.mono (Icc_subset_Icc hrp.1.le hr.2)).intervalIntegrable_of_Icc
        (μ := volume) hr.1
      have hi2 :=
        (har_cont.mono (Icc_subset_Icc_left (hrp.1.le.trans hr.1))).intervalIntegrable_of_Icc
        (μ := volume) hr.2
      have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      simp only [Pi.sub_apply]; linarith
    have hc : ContinuousOn
        (fun r => (k : ℝ) * f_ψ r * Real.cos ((k : ℝ) * ψ r) * ∫ t in r..R, ar_dual t)
        (Ioo r_p R) :=
      (((continuousOn_const.mul (hfψ_cont.mono Ioo_subset_Ioi_self)).mul
        (Real.continuous_cos.continuousOn.comp
          (continuousOn_const.mul (hψ_cont.mono Ioo_subset_Icc_self)) (mapsTo_univ _ _))).mul
        (hU_c.mono Ioo_subset_Icc_self))
    have hdom : IntegrableOn (fun r => ((k : ℝ) * (R * Mar)) * ‖f_ψ r‖) (Ioo r_p R) :=
      (hAi.mono_set Ioo_subset_Ioc_self).norm.const_mul ((k : ℝ) * (R * Mar))
    refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hU_bd : |∫ t in r..R, ar_dual t| ≤ R * Mar := by
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hr.2.le).trans ?_
      have hmon := intervalIntegral.integral_mono_on hr.2.le
        ((har_cont.abs.mono (Icc_subset_Icc_left (hrp.1.trans hr.1).le)).intervalIntegrable_of_Icc
          (μ := volume) hr.2.le)
        (intervalIntegrable_const (μ := volume) (c := Mar)) fun t ht => by
          simpa [Real.norm_eq_abs] using hMar t ⟨(hrp.1.trans hr.1).le.trans ht.1, ht.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmon
      have hle : R - r ≤ R := by linarith [hrp.1.trans hr.1]
      exact hmon.trans (mul_le_mul_of_nonneg_right hle hMar_nn)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      Real.norm_eq_abs]
    have h1 : (k : ℝ) * |f_ψ r| * |Real.cos ((k : ℝ) * ψ r)| ≤ (k : ℝ) * |f_ψ r| := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (by positivity : 0 ≤ (k : ℝ) * |f_ψ r|)
    calc (k : ℝ) * |f_ψ r| * |Real.cos ((k : ℝ) * ψ r)| * |∫ t in r..R, ar_dual t|
        ≤ ((k : ℝ) * |f_ψ r|) * (R * Mar) := mul_le_mul h1 hU_bd (abs_nonneg _) (by positivity)
      _ = (k : ℝ) * (R * Mar) * |f_ψ r| := by ring
  have hcomb2 : ∫ r in Ioo r_p R,
      2 * ((Real.cos ((k : ℝ) * ψ r) * f_ψ r) *
        (ap_mode r + sgn * (k : ℝ) * ∫ t in r..R, ar_dual t)) = 0 := by
    have h1 : ∫ r in Ioo r_p R,
        (2 * sgn * Real.sin ((k : ℝ) * ψ r) * ar_dual r +
          2 * Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) =
        (2 * sgn) * (∫ r in Ioo r_p R, Real.sin ((k : ℝ) * ψ r) * ar_dual r) +
          2 * (∫ r in Ioo r_p R, Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) := by
      have ha := MeasureTheory.integral_add (hint1.const_mul (2 * sgn)) (hint2.const_mul 2)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at ha
      rw [← ha]; refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    have h2 : ∫ r in Ioo r_p R,
        2 * ((Real.cos ((k : ℝ) * ψ r) * f_ψ r) *
          (ap_mode r + sgn * (k : ℝ) * ∫ t in r..R, ar_dual t)) =
        (2 * sgn) * (∫ r in Ioo r_p R,
          (k : ℝ) * f_ψ r * Real.cos ((k : ℝ) * ψ r) * ∫ t in r..R, ar_dual t) +
          2 * (∫ r in Ioo r_p R, Real.cos ((k : ℝ) * ψ r) * f_ψ r * ap_mode r) := by
      have ha := MeasureTheory.integral_add (hint3.const_mul (2 * sgn)) (hint2.const_mul 2)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at ha
      rw [← ha]; refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    rw [h2, ← hibp, ← h1, hinner_eq]
  rw [MeasureTheory.integral_const_mul] at hcomb2
  exact (mul_eq_zero.1 hcomb2).resolve_left two_ne_zero

/-- Applying `volterra_abel_cos_eq_zero` to the 1-form radial mode equation gives exact vanishing
`ap_mode r + sgn * k * ∫_r^R ar_dual t dt = 0` for all `k : ℕ`, `isSin : Bool`, and `r ∈ (0, R]`. -/
theorem oneForm_mode_integrated_eq_zero {n : ℝ → ℝ} {R : ℝ} {e₁ e₂ : V} {A : V → V}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hA : ContinuousOn A (Metric.closedBall 0 R))
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        oneFormXRayIntegral A c.γ c.γ' = 0)
    (k : ℕ) (isSin : Bool) :
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    let Ar : ℝ → ℝ → ℝ := fun r φ => inner ℝ (A (r • u_e φ)) (u_e φ)
    let Ap : ℝ → ℝ → ℝ := fun r φ => r * inner ℝ (A (r • u_e φ)) (w_e φ)
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let dual : ℝ → ℝ := fun φ => if isSin then Real.cos ((k : ℝ) * φ) else Real.sin ((k : ℝ) * φ)
    let sgn : ℝ := if isSin then -1 else 1
    ∀ r ∈ Ioc 0 R,
      (∫ φ in (0 : ℝ)..2 * π, Ap r φ * trig φ) +
        sgn * (k : ℝ) * (∫ t in r..R, ∫ φ in (0 : ℝ)..2 * π, Ar t φ * dual φ) = 0 := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := h.exists_rho_deriv_lip
  have hn := h.simple.cont
  have hanti := h.simple.angle_strictAnti.antitoneOn
  have hm := h.simple.strictMono hR
  set P := rho n R
  have hP0 : 0 < P := h.simple.rho_R_pos hR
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
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => by
    have hsq : ‖u_e φ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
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
  have hA_joint : ContinuousOn (fun z : ℝ × ℝ => A (z.1 • u_e z.2))
      (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
    hA.comp (continuous_fst.smul (hu_cont.comp continuous_snd)).continuousOn fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.1.1,
        hu_norm, mul_one]; exact hz.1.2
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hcont_mode : ∀ (G : ℝ → ℝ → ℝ) (T : ℝ → ℝ),
      ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Icc 0 R ×ˢ Icc 0 (2 * π)) → Continuous T →
      ContinuousOn (fun r => ∫ φ in (0 : ℝ)..2 * π, G r φ * T φ) (Icc 0 R) := by
    intro G T hG hT
    have hjoint : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2 * T z.2) (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
      hG.mul (hT.comp continuous_snd).continuousOn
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
  have hap_cont : ContinuousOn ap_mode (Icc 0 R) :=
    hcont_mode Ap trig
      (continuous_fst.continuousOn.mul (hA_joint.inner (hw_cont.comp continuous_snd).continuousOn))
      htrig_cont
  have har_cont : ContinuousOn ar_dual (Icc 0 R) :=
    hcont_mode Ar dual (hA_joint.inner (hu_cont.comp continuous_snd).continuousOn) hdual_cont
  have hM_cont : ContinuousOn M (Icc 0 R) := by
    have hU : ContinuousOn (fun r => ∫ t in r..R, ar_dual t) (Icc 0 R) := by
      have h1 : ContinuousOn (fun r => ∫ t in (0 : ℝ)..r, ar_dual t) (Icc 0 R) := by
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := R)
          (f := ar_dual) (by rw [uIcc_of_le hR.le]; exact har_cont.integrableOn_Icc)
        rwa [uIcc_of_le hR.le] at this
      refine ((continuousOn_const (c := ∫ t in (0 : ℝ)..R, ar_dual t)).sub h1).congr
        fun r hr => ?_
      have hi1 := (har_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
        (μ := volume) hr.1
      have hi2 := (har_cont.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc
        (μ := volume) hr.2
      have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      simp only [Pi.sub_apply]; linarith
    exact hap_cont.add (continuousOn_const.mul hU)
  let H : ℝ → ℝ := fun u => M (ρinv u) / q u
  have hVolterra : ∀ p ∈ Ioo 0 P,
      ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
    intro p hp
    have hπ : rayAngle n R p < π := ((h.simple.exists_angle_inv hR).1 p hp).2
    have hrad := oneForm_mode_radial_eq_zero hR hn hρd hρ'c hρ'pos hanti hp hπ he₁ he₂ he₁₂
      hA hxray k isSin
    obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
    set r_p := turn n R p
    have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
    have hpsi_eq : ∀ r ∈ Ioo r_p R,
        (∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) = psiKern q p (rho n r) := by
      intro r hr
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (f := rho n) (f' := ρ') (g := fun w => p / (q w * √(w ^ 2 - p ^ 2)))
        (a := r_p) (b := r)
        (by rw [uIcc_of_le hr.1.le]; exact hρ_cont.mono (Icc_subset_Icc hrp.1.le hr.2.le))
        (fun s hs => by
          rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hs
          exact (hρd s ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩).hasDerivAt
            (Icc_mem_nhds (hrp.1.trans hs.1) (hs.2.trans hr.2)))
        (fun s hs => by
          rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hs
          exact (hρ'pos s ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩).le)
      rw [hρrp] at hsub
      rw [psiKern, ← hsub, intervalIntegral.integral_of_le hr.1.le,
        intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hsI : s ∈ Icc 0 R := ⟨(hrp.1.trans hs.1).le, (hs.2.trans hr.2).le⟩
      simp only [Function.comp_apply, q, hρinv_left s hsI, rhoE_eq hsI]
      field_simp [(hρ'pos s hsI).ne']
    have hsub_vol := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := rho n) (f' := ρ')
      (g := fun u => (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u)
      (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact hρ_cont.mono (Icc_subset_Icc_left hrp.1.le))
      (fun r hr => by
        rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
        exact (hρd r ⟨(hrp.1.trans hr.1).le, hr.2.le⟩).hasDerivAt
          (Icc_mem_nhds (hrp.1.trans hr.1) hr.2))
      (fun r hr => by
        rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
        exact (hρ'pos r ⟨(hrp.1.trans hr.1).le, hr.2.le⟩).le)
    rw [hρrp] at hsub_vol
    have hpmul : p * ∫ u in Ioo p P,
        (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2.le, ← hsub_vol,
        intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul, ← hrad]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr0 : 0 < r := hrp.1.trans hr.1
      have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
      simp only [Function.comp_apply, H, q, hρinv_left r hrI, ← hpsi_eq r hr, rhoE_eq hrI,
        M, ap_mode, ar_dual, sgn]
      field_simp [hr0.ne', (hρ'pos r hrI).ne']; ring
    exact (mul_eq_zero.1 hpmul).resolve_left hp.1.ne'
  dsimp only
  intro r hr
  have hρr_pos : 0 < rho n r := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1; rwa [rho_zero] at this
  have hρr_le : rho n r ≤ P := hm.monotoneOn ⟨hr.1.le, hr.2⟩ ⟨hR.le, le_rfl⟩ hr.2
  let ε := min (rho n r / 2) (P / 2)
  have hε0 : 0 < ε := lt_min (half_pos hρr_pos) (half_pos hP0)
  have hεP : ε < P := (min_le_right _ _).trans_lt (half_lt_self hP0)
  have hρr_mem : rho n r ∈ Icc ε P := ⟨(min_le_left _ _).trans (half_le_self hρr_pos.le), hρr_le⟩
  have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw => by
    have hrw_pos : 0 < ρinv w := by
      have h0 : ρinv 0 = 0 := by simpa [rho_zero] using hρinv_left 0 ⟨le_rfl, hR.le⟩
      rw [← h0]; exact hρinv_mono ⟨le_rfl, hP0.le⟩ ⟨hε0.le.trans hw.1, hw.2⟩ (hε0.trans_le hw.1)
    exact mul_pos hrw_pos (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
  have hH_cont_ε : ContinuousOn H (Icc ε P) :=
    (hM_cont.comp (hρinv_cont.mono (Icc_subset_Icc_left hε0.le)) fun w hw =>
      (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1).div
      (hq_cont.mono (Icc_subset_Icc_left hε0.le)) fun w hw => (hq_pos_ε w hw).ne'
  have hH0 := volterra_abel_cos_eq_zero k hε0 hεP hLq_nn
    (hq_cont.mono (Icc_subset_Icc_left hε0.le)) hq_pos_ε
    (fun w₁ hw₁ w₂ hw₂ => hq_lip w₁ ⟨hε0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε0.le.trans hw₂.1, hw₂.2⟩)
    hH_cont_ε (fun p hp => hVolterra p ⟨hε0.trans_le hp.1, hp.2⟩) (rho n r) hρr_mem
  have hrI : r ∈ Icc 0 R := ⟨hr.1.le, hr.2⟩
  dsimp only [H] at hH0
  rw [hρinv_left r hrI] at hH0
  have hqr_pos : 0 < q (rho n r) := hq_pos_ε (rho n r) hρr_mem
  exact (div_eq_zero_iff.1 hH0).resolve_right hqr_pos.ne'

/-- Differentiating the integrated mode identity in `r ∈ (0, R)` and integrating by parts in `φ`
forces the 2D radial-azimuthal curl `⟨DA(r u(φ)) u(φ), w(φ)⟩ - ⟨DA(r u(φ)) w(φ), u(φ)⟩` to
vanish on the entire open disk `r ∈ (0, R)` in `span {e₁, e₂}`. -/
theorem oneForm_plane_curl_zero {n : ℝ → ℝ} {R : ℝ} {e₁ e₂ : V} {A : V → V} {DA : V → V →L[ℝ] V}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hA : IsC1VectorFieldOnBall A DA R)
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        oneFormXRayIntegral A c.γ c.γ' = 0) :
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    ∀ r ∈ Ioo 0 R, ∀ φ : ℝ,
      inner ℝ (DA (r • u_e φ) (u_e φ)) (w_e φ) = inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) := by
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let Ar : ℝ → ℝ → ℝ := fun r φ => inner ℝ (A (r • u_e φ)) (u_e φ)
  let Ap : ℝ → ℝ → ℝ := fun r φ => r * inner ℝ (A (r • u_e φ)) (w_e φ)
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => by
    have hsq : ‖u_e φ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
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
  let g_curl : ℝ → ℝ := fun φ =>
    r * (inner ℝ (DA (r • u_e φ) (u_e φ)) (w_e φ) - inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ))
  have hg_cont : ContinuousOn g_curl (Icc 0 (2 * π)) := by
    have hDA_c : ContinuousOn (fun φ => DA (r • u_e φ)) (Icc 0 (2 * π)) :=
      hA.cont_DA.comp (continuous_const.smul hu_cont).continuousOn fun φ _ => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
          hu_norm, mul_one]; exact hr.2.le
    have h1 : ContinuousOn (fun φ => DA (r • u_e φ) (u_e φ)) (Icc 0 (2 * π)) :=
      hDA_c.clm_apply hu_cont.continuousOn
    have h2 : ContinuousOn (fun φ => DA (r • u_e φ) (w_e φ)) (Icc 0 (2 * π)) :=
      hDA_c.clm_apply hw_cont.continuousOn
    exact continuousOn_const.mul
      ((h1.inner hw_cont.continuousOn).sub (h2.inner hu_cont.continuousOn))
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
    -- Step 1: Derivative of `s ↦ ∫₀^{2π} Ap s φ * trig φ` at `s = r`
    let δ := min (r / 2) ((R - r) / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hr.1) (half_pos (sub_pos.2 hr.2))
    let a0 := r - δ
    let b0 := r + δ
    have ha0_pos : 0 < a0 := by linarith [min_le_left (r / 2) ((R - r) / 2)]
    have hb0_lt : b0 < R := by linarith [min_le_right (r / 2) ((R - r) / 2)]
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
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
                hu_norm, mul_one]; exact hr.2.le
          exact (continuousOn_const.mul (hcA.inner hw_cont.continuousOn)).mul
            htrig_cont.continuousOn
        exact hc.intervalIntegrable_of_Icc (μ := volume) h2pi.le
      · have hc : ContinuousOn (F'_ap r) (Icc 0 (2 * π)) := by
          have hcA : ContinuousOn (fun φ => A (r • u_e φ)) (Icc 0 (2 * π)) :=
            hA.cont_A.comp (continuous_const.smul hu_cont).continuousOn fun φ _ => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
                hu_norm, mul_one]; exact hr.2.le
          have hcDA : ContinuousOn (fun φ => DA (r • u_e φ)) (Icc 0 (2 * π)) :=
            hA.cont_DA.comp (continuous_const.smul hu_cont).continuousOn fun φ _ => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
                hu_norm, mul_one]; exact hr.2.le
          exact ((hcA.inner hw_cont.continuousOn).add
            (continuousOn_const.mul ((hcDA.clm_apply hu_cont.continuousOn).inner
              hw_cont.continuousOn))).mul htrig_cont.continuousOn
        rw [uIoc_of_le h2pi.le]
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · refine Filter.Eventually.of_forall fun φ hφ s hs => ?_
        rw [uIoc_of_le h2pi.le] at hφ
        have hsI : s ∈ Icc a0 b0 := ⟨hs.1.le, hs.2.le⟩
        have hφI : φ ∈ Icc 0 (2 * π) := ⟨hφ.1.le, hφ.2⟩
        have hs0 : 0 < s := ha0_pos.trans hs.1
        have htr : |trig φ| ≤ 1 := by
          dsimp only [trig]; split_ifs
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
        have h1 : |inner ℝ (A (s • u_e φ)) (w_e φ)| ≤ MA := by
          calc |inner ℝ (A (s • u_e φ)) (w_e φ)|
              ≤ ‖A (s • u_e φ)‖ * ‖w_e φ‖ := abs_real_inner_le_norm _ _
            _ ≤ MA * 1 := by
              rw [hw_norm]; exact mul_le_mul_of_nonneg_right (hMA (s, φ) ⟨hsI, hφI⟩) zero_le_one
            _ = MA := mul_one _
        have h2 : |s * inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)| ≤ R * MDA := by
          rw [abs_mul, abs_of_pos hs0]
          have h2a : |inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)| ≤ MDA := by
            calc |inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)|
                ≤ ‖DA (s • u_e φ) (u_e φ)‖ * ‖w_e φ‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖DA (s • u_e φ)‖ * ‖u_e φ‖) * ‖w_e φ‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ MDA * 1 * 1 := by
                  rw [hu_norm, hw_norm, mul_one, mul_one, mul_one, mul_one]
                  exact hMDA (s, φ) ⟨hsI, hφI⟩
              _ = MDA := by ring
          exact mul_le_mul (hs.2.le.trans hb0_lt.le) h2a (abs_nonneg _) hR.le
        dsimp only [F'_ap]; rw [Real.norm_eq_abs, abs_mul]
        calc |inner ℝ (A (s • u_e φ)) (w_e φ) +
              s * inner ℝ (DA (s • u_e φ) (u_e φ)) (w_e φ)| * |trig φ|
            ≤ (MA + R * MDA) * 1 :=
              mul_le_mul ((abs_add_le _ _).trans (add_le_add h1 h2)) htr
                (abs_nonneg _) (by positivity)
          _ = MA + R * MDA := mul_one _
      · exact Filter.Eventually.of_forall fun φ _ s hs => hAp_d s hs φ
    -- Step 2: Derivative of `s ↦ sgn * k * ∫_s^R ar_dual t dt` equals `-sgn * k * ar_dual r`
    let ar_dual : ℝ → ℝ := fun t => ∫ φ in (0 : ℝ)..2 * π, Ar t φ * dual φ
    have har_cont : ContinuousOn ar_dual (Icc 0 R) := by
      have hAr_j : ContinuousOn (fun z : ℝ × ℝ => Ar z.1 z.2 * dual z.2)
          (Icc 0 R ×ˢ Icc 0 (2 * π)) :=
        ((hA.cont_A.comp hray_c.continuousOn
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.1.1,
              hu_norm, mul_one]; exact hz.1.2).inner
          (hu_cont.comp continuous_snd).continuousOn).mul
          (hdual_cont.comp continuous_snd).continuousOn
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hAr_j
      refine Metric.continuousOn_iff.2 fun s hs ε' hε' => ?_
      obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (ε' / (2 * π + 1))
        (div_pos hε' (by positivity))
      refine ⟨η, hηpos, fun s' hs' hss' => ?_⟩
      rw [Real.dist_eq]
      have hc_s : ContinuousOn (fun φ => Ar s φ * dual φ) (Icc 0 (2 * π)) :=
        hAr_j.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hs, hφ⟩
      have hc_s' : ContinuousOn (fun φ => Ar s' φ * dual φ) (Icc 0 (2 * π)) :=
        hAr_j.comp (continuous_const.prodMk continuous_id).continuousOn fun φ hφ => ⟨hs', hφ⟩
      dsimp only [ar_dual]
      rw [← intervalIntegral.integral_sub (hc_s'.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
        (hc_s.intervalIntegrable_of_Icc (μ := volume) h2pi.le)]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi.le).trans_lt ?_
      have hmon := intervalIntegral.integral_mono_on h2pi.le
        ((hc_s'.sub hc_s).abs.intervalIntegrable_of_Icc (μ := volume) h2pi.le)
        (intervalIntegrable_const (μ := volume) (c := ε' / (2 * π + 1))) fun φ hφ => by
          have hd : dist (s', φ) (s, φ) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hss'
          exact (by simpa [Real.dist_eq] using (hη (s', φ) ⟨hs', hφ⟩ (s, φ) ⟨hs, hφ⟩ hd).le)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
      calc ∫ φ in (0 : ℝ)..2 * π, |Ar s' φ * dual φ - Ar s φ * dual φ|
          ≤ 2 * π * (ε' / (2 * π + 1)) := hmon
        _ < (2 * π + 1) * (ε' / (2 * π + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε' (by positivity))
        _ = ε' := mul_div_cancel₀ ε' (by positivity)
    have hd_U : HasDerivAt (fun s => sgn * (k : ℝ) * ∫ t in s..R, ar_dual t)
        (-(sgn * (k : ℝ) * ar_dual r)) r := by
      have h1 := intervalIntegral.integral_hasDerivAt_left
        ((har_cont.mono (Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc
          (μ := volume) hr.2.le)
        ((har_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (har_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
      convert h1.const_mul (sgn * (k : ℝ)) using 1; ring
    have hd_sum := hd_ap_int.add hd_U
    have hzero_ev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 r]
        ((fun s => ∫ φ in (0 : ℝ)..2 * π, F_ap s φ) +
          fun s => sgn * (k : ℝ) * ∫ t in s..R, ar_dual t) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact (oneForm_mode_integrated_eq_zero hR h he₁ he₂ he₁₂ hA.cont_A hxray k isSin s
        ⟨hs.1, hs.2.le⟩).symm
    have hd_zero : (∫ φ in (0 : ℝ)..2 * π, F'_ap r φ) + -(sgn * (k : ℝ) * ar_dual r) = 0 :=
      (hd_sum.congr_of_eventuallyEq hzero_ev).unique (hasDerivAt_const r (0 : ℝ))
    -- Step 3: IBP in `φ ∈ [0, 2π]` shows `∫ ∂_φ(Ar r φ) * trig φ = sgn * k * ar_dual r`!
    have hAr_φ_d : ∀ φ : ℝ,
        HasDerivAt (Ar r)
          (r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) + inner ℝ (A (r • u_e φ)) (w_e φ)) φ := by
      intro φ
      have hrb : r • u_e φ ∈ Metric.ball (0 : V) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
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
      · have h1 :=
          (Real.hasDerivAt_sin ((k : ℝ) * φ)).comp φ ((hasDerivAt_id' φ).const_mul (k : ℝ))
        exact h1.congr_deriv (by ring)
      · have h1 :=
          (Real.hasDerivAt_cos ((k : ℝ) * φ)).comp φ ((hasDerivAt_id' φ).const_mul (k : ℝ))
        exact h1.congr_deriv (by ring)
    have hc_Ar' : Continuous (fun φ =>
        r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) + inner ℝ (A (r • u_e φ)) (w_e φ)) := by
      have hcA : Continuous (fun φ => A (r • u_e φ)) :=
        hA.cont_A.comp_continuous (continuous_const.smul hu_cont) fun φ => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
            hu_norm, mul_one]; exact hr.2.le
      have hcDA : Continuous (fun φ => DA (r • u_e φ)) :=
        hA.cont_DA.comp_continuous (continuous_const.smul hu_cont) fun φ => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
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
    -- Combine `hd_zero` and `hibp_φ`!
    have hdiff_int : ∫ φ in (0 : ℝ)..2 * π, g_curl φ * trig φ =
        (∫ φ in (0 : ℝ)..2 * π, F'_ap r φ) +
          ∫ φ in (0 : ℝ)..2 * π,
            (r * inner ℝ (DA (r • u_e φ) (w_e φ)) (u_e φ) + inner ℝ (A (r • u_e φ)) (w_e φ)) *
              (-trig φ) := by
      have hi1 : IntervalIntegrable (F'_ap r) volume 0 (2 * π) := by
        have hcA : Continuous (fun φ => A (r • u_e φ)) :=
          hA.cont_A.comp_continuous (continuous_const.smul hu_cont) fun φ => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
              hu_norm, mul_one]; exact hr.2.le
        have hcDA : Continuous (fun φ => DA (r • u_e φ)) :=
          hA.cont_DA.comp_continuous (continuous_const.smul hu_cont) fun φ => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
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
  -- Apply Parseval (`eq_zero_of_fourier_cos_sin_eq_zero`)!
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
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hr.1.ne')

/-! ## Section 4: Radial-Poincaré potential & 3D curved-metric 1-form X-ray rigidity -/

/-- **Radial-Poincaré symmetry miracle:** since `{y, v}` always lies in a 2D equatorial plane
through the origin, `oneForm_plane_curl_zero` immediately yields `⟨DA(y) v, y⟩ = ⟨DA(y) y, v⟩`
for EVERY `y ∈ Metric.ball 0 R` and EVERY `v : V`! -/
theorem oneForm_radial_symm {n : ℝ → ℝ} {R : ℝ} {A : V → V} {DA : V → V →L[ℝ] V}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R) (hA : IsC1VectorFieldOnBall A DA R)
    (hxray : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        oneFormXRayIntegral A c.γ c.γ' = 0)
    (y : V) (hy : y ∈ Metric.ball (0 : V) R) (v : V) :
    inner ℝ (DA y v) y = inner ℝ (DA y y) v := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hny_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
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
    have hcurl := oneForm_plane_curl_zero hR h he₁ he₂ he₁₂ hA hxray ‖y‖ ⟨hny_pos, hny_lt⟩ 0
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

private theorem poincare_potential_continuousOn {R : ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : ContinuousOn A (Metric.closedBall 0 R)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, inner ℝ (A (t • x)) x)
      (Metric.closedBall 0 R) := by
  have hcomp_B : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    isCompact_closedBall 0 R
  have hjoint_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => inner ℝ (A (z.2 • z.1)) z.1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc 0 1) := by
    have hsm : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => z.2 • z.1)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc 0 1) :=
      (continuous_snd.smul continuous_fst).continuousOn
    have hA_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => A (z.2 • z.1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc 0 1) :=
      hA.comp hsm fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.2.1]
        have hx : ‖z.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
        calc z.2 * ‖z.1‖ ≤ 1 * R := mul_le_mul hz.2.2 hx (norm_nonneg _) zero_le_one
          _ = R := one_mul R
    exact hA_c.inner continuous_fst.continuousOn
  have huc := (hcomp_B.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint_c
  refine Metric.continuousOn_iff.2 fun x hx δ hδ => ?_
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / 2) (half_pos hδ)
  refine ⟨η, hηpos, fun x' hx' hxx' => ?_⟩
  rw [Real.dist_eq]
  have hcx : ContinuousOn (fun t : ℝ => inner ℝ (A (t • x)) x) (Icc 0 1) :=
    hjoint_c.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hx, ht⟩
  have hcx' : ContinuousOn (fun t : ℝ => inner ℝ (A (t • x')) x') (Icc 0 1) :=
    hjoint_c.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hx', ht⟩
  rw [← intervalIntegral.integral_sub (hcx'.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (hcx.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans_lt ?_
  have hmon := intervalIntegral.integral_mono_on zero_le_one
    ((hcx'.sub hcx).abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (intervalIntegrable_const (μ := volume) (c := δ / 2)) fun t ht => by
      have hd : dist (x', t) (x, t) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxx'
      exact (by simpa [Real.dist_eq] using (hη (x', t) ⟨hx', ht⟩ (x, t) ⟨hx, ht⟩ hd).le)
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmon
  calc ∫ t in (0 : ℝ)..1, |inner ℝ (A (t • x')) x' - inner ℝ (A (t • x)) x|
      ≤ δ / 2 := hmon
    _ < δ := half_lt_self hδ

/-- Star-shaped Poincaré potential `u(x) = ∫₀¹ ⟨A(t • x), x⟩ dt` on `B_R ⊂ ℝ³`: continuous on
`Metric.closedBall 0 R` with exact gradient `HasFDerivAt u (innerSL ℝ (A x)) x` on
`Metric.ball 0 R` whenever `DA` satisfies `⟨DA(y) v, y⟩ = ⟨DA(y) y, v⟩`. -/
theorem poincare_potential_hasFDerivAt {R : ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hA : IsC1VectorFieldOnBall A DA R)
    (hsymm : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), inner ℝ (DA y v) y = inner ℝ (DA y y) v) :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∫ t in (0 : ℝ)..1, inner ℝ (A (t • x)) x
    ContinuousOn u (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivAt u (innerSL ℝ (A x)) x) := by
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∫ t in (0 : ℝ)..1, inner ℝ (A (t • x)) x
  have hcomp_B : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    isCompact_closedBall 0 R
  have hA_at : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, HasFDerivAt A (DA x) x :=
    fun x hx => (hA.hasFDeriv x (Metric.ball_subset_closedBall hx)).hasFDerivAt
      (Metric.closedBall_mem_nhds_of_mem hx)
  have hjoint_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => inner ℝ (A (z.2 • z.1)) z.1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc 0 1) := by
    have hsm : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => z.2 • z.1)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc 0 1) :=
      (continuous_snd.smul continuous_fst).continuousOn
    have hA_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => A (z.2 • z.1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc 0 1) :=
      hA.cont_A.comp hsm fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.2.1]
        have hx : ‖z.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
        calc z.2 * ‖z.1‖ ≤ 1 * R := mul_le_mul hz.2.2 hx (norm_nonneg _) zero_le_one
          _ = R := one_mul R
    exact hA_c.inner continuous_fst.continuousOn
  have hu_cont : ContinuousOn u (Metric.closedBall 0 R) :=
    poincare_potential_continuousOn hA.cont_A
  have hu_deriv : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivAt u (innerSL ℝ (A x)) x := by
    intro x₀ hx₀
    obtain ⟨MA, hMA⟩ := hcomp_B.exists_bound_of_continuousOn hA.cont_A
    obtain ⟨MDA, hMDA⟩ := hcomp_B.exists_bound_of_continuousOn hA.cont_DA
    have hMA_nn : 0 ≤ MA := (norm_nonneg _).trans (hMA 0 (Metric.mem_closedBall_self hR.le))
    have hMDA_nn : 0 ≤ MDA := (norm_nonneg _).trans (hMDA 0 (Metric.mem_closedBall_self hR.le))
    let F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t => inner ℝ (A (t • x)) x
    let F' : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun x t =>
      (innerSL ℝ x).comp (t • DA (t • x)) + innerSL ℝ (A (t • x))
    have hball_nhds : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R ∈ 𝓝 x₀ :=
      Metric.isOpen_ball.mem_nhds hx₀
    have hdiff_F : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivAt (fun y => F y t) (F' x t) x := by
      intro t ht x hx
      have htx : t • x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
        have hx' : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
        calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖x‖ := one_mul _
          _ < R := hx'
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => t • y)
          (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
        (hasFDerivAt_id x).const_smul t
      have h2 : HasFDerivAt (fun y => A (t • y)) (t • DA (t • x)) x := by
        have hcomp := (hA_at (t • x) htx).comp x h1
        have heq : (DA (t • x)).comp (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) =
            t • DA (t • x) := by ext v; simp
        rwa [heq] at hcomp
      have hin : HasFDerivAt (fun y => F y t) ((fderivInnerCLM ℝ (A (t • x), x)).comp
          ((t • DA (t • x)).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) x :=
        h2.inner ℝ (hasFDerivAt_id x)
      convert hin using 1
      ext v; dsimp only [F']
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        smul_apply, ContinuousLinearMap.id_apply,
        add_apply, fderivInnerCLM_apply, innerSL_apply_apply,
        real_inner_comm x]
      ring
    have hF'_cont_x₀ : ContinuousOn (F' x₀) (Icc 0 1) := by
      have htx_m : MapsTo (fun t : ℝ => t • x₀) (Icc 0 1)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
        have hx' : ‖x₀‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using Metric.ball_subset_closedBall hx₀
        calc t * ‖x₀‖ ≤ 1 * R := mul_le_mul ht.2 hx' (norm_nonneg _) zero_le_one
          _ = R := one_mul R
      have hc1 : ContinuousOn (fun t : ℝ => t • DA (t • x₀)) (Icc 0 1) :=
        continuousOn_id.smul
          (hA.cont_DA.comp (continuous_id.smul continuous_const).continuousOn htx_m)
      have hc2 : ContinuousOn (fun t : ℝ => innerSL ℝ (A (t • x₀))) (Icc 0 1) :=
        (innerSL ℝ).continuous.continuousOn.comp
          (hA.cont_A.comp (continuous_id.smul continuous_const).continuousOn htx_m)
          (mapsTo_univ _ _)
      have hc_comp : ContinuousOn
          (fun t : ℝ => (innerSL ℝ x₀).comp (t • DA (t • x₀))) (Icc 0 1) :=
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ
          (innerSL ℝ x₀)).continuous.continuousOn.comp hc1 (mapsTo_univ _ _)
      exact hc_comp.add hc2
    have hFd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (a := (0 : ℝ)) (b := (1 : ℝ)) (F := F) (F' := F')
      (bound := fun _ => R * MDA + MA) hball_nhds ?_ ?_ ?_ ?_
      (intervalIntegrable_const (μ := volume)) ?_
    · have heq_clm : (∫ t in (0 : ℝ)..1, F' x₀ t) = innerSL ℝ (A x₀) := by
        ext v
        rw [intervalIntegral.integral_of_le zero_le_one]
        have hint : Integrable (F' x₀) (volume.restrict (Ioc 0 1)) :=
          (hF'_cont_x₀.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        rw [ContinuousLinearMap.integral_apply hint v,
          ← intervalIntegral.integral_of_le zero_le_one]
        let g_v : ℝ → ℝ := fun t => t * inner ℝ (A (t • x₀)) v
        have hgv_c : ContinuousOn g_v (Icc 0 1) := by
          have hcA : ContinuousOn (fun t : ℝ => A (t • x₀)) (Icc 0 1) :=
            hA.cont_A.comp (continuous_id.smul continuous_const).continuousOn fun t ht => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
              have hx' : ‖x₀‖ ≤ R := by
                simpa [Metric.mem_closedBall, dist_zero_right] using
                  Metric.ball_subset_closedBall hx₀
              calc t * ‖x₀‖ ≤ 1 * R := mul_le_mul ht.2 hx' (norm_nonneg _) zero_le_one
                _ = R := one_mul R
          exact continuousOn_id.mul (hcA.inner continuousOn_const)
        have hgv_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g_v (F' x₀ t v) t := by
          intro t ht
          have htx : t • x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
            have hx' : ‖x₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
            calc t * ‖x₀‖ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
              _ = ‖x₀‖ := one_mul _
              _ < R := hx'
          have hd_ray : HasDerivAt (fun s : ℝ => s • x₀) x₀ t := by
            simpa using (hasDerivAt_id' t).smul_const x₀
          have hd_A : HasDerivAt (fun s => A (s • x₀)) (DA (t • x₀) x₀) t :=
            (hA_at (t • x₀) htx).comp_hasDerivAt t hd_ray
          have hd_in : HasDerivAt (fun s => inner ℝ (A (s • x₀)) v)
              (inner ℝ (DA (t • x₀) x₀) v) t := by
            simpa using hd_A.inner ℝ (hasDerivAt_const t v)
          have hd_g : HasDerivAt g_v
              (1 * inner ℝ (A (t • x₀)) v + t * inner ℝ (DA (t • x₀) x₀) v) t :=
            (hasDerivAt_id' t).mul hd_in
          have hsym_t : t * inner ℝ (DA (t • x₀) v) x₀ = t * inner ℝ (DA (t • x₀) x₀) v := by
            have hs := hsymm (t • x₀) htx v
            rw [map_smul, inner_smul_right, inner_smul_left] at hs
            simp only [conj_trivial] at hs; exact hs
          convert hd_g using 1
          dsimp only [F']
          simp only [add_apply, ContinuousLinearMap.comp_apply,
            smul_apply, innerSL_apply_apply, inner_smul_right]
          rw [← real_inner_comm x₀]; linarith
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hgv_c hgv_d
          ((hF'_cont_x₀.clm_apply continuousOn_const).intervalIntegrable_of_Icc
            (μ := volume) zero_le_one)
        rw [hftc]
        simp [g_v, innerSL_apply_apply]
      rwa [heq_clm] at hFd
    · filter_upwards [hball_nhds] with x hx
      have hcx : ContinuousOn (F x) (Icc 0 1) :=
        hjoint_c.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
          ⟨Metric.ball_subset_closedBall hx, ht⟩
      rw [uIoc_of_le zero_le_one]
      exact (hcx.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · have hcx : ContinuousOn (F x₀) (Icc 0 1) :=
        hjoint_c.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
          ⟨Metric.ball_subset_closedBall hx₀, ht⟩
      exact hcx.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    · rw [uIoc_of_le zero_le_one]
      exact (hF'_cont_x₀.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht x hx => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have htx : t • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
        have hx' : ‖x‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using Metric.ball_subset_closedBall hx
        calc t * ‖x‖ ≤ 1 * R := mul_le_mul ht.2 hx' (norm_nonneg _) zero_le_one
          _ = R := one_mul R
      have hx' : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using Metric.ball_subset_closedBall hx
      dsimp only [F']
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖(innerSL ℝ x).comp (t • DA (t • x))‖
            ≤ ‖innerSL ℝ x‖ * ‖t • DA (t • x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖x‖ * (t * ‖DA (t • x)‖) := by
              rw [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg ht.1.le]
          _ ≤ R * (1 * MDA) := by
              have h1 : t * ‖DA (t • x)‖ ≤ 1 * MDA :=
                mul_le_mul ht.2 (hMDA (t • x) htx) (norm_nonneg _) zero_le_one
              exact mul_le_mul hx' h1 (mul_nonneg ht.1.le (norm_nonneg _)) hR.le
          _ = R * MDA := by ring
      · rw [innerSL_apply_norm]; exact hMA (t • x) htx
    · exact Filter.Eventually.of_forall fun t ht x hx => by
        rw [uIoc_of_le zero_le_one] at ht; exact hdiff_F t ht x hx
  exact ⟨hu_cont, hu_deriv⟩

/-- **Global 3D curved-metric 1-form (vector-field) geodesic X-ray rigidity (arbitrary amplitude).**
For any `C²` simple Herglotz radial refractive index `n` on `[0, R]` and ANY `C¹` vector field
`A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` on `Metric.closedBall 0 R`, if the
1-form line integral `∫₀¹ ⟨A(c.γ t), c.γ' t⟩ dt` vanishes along every length-minimizing `C¹`
boundary-to-boundary curve `c` in `(B_R, n(‖x‖)² |dx|²)`, then:
1. There exists a `C¹` potential `v` continuous on `Metric.closedBall 0 R` vanishing identically
   on `Metric.sphere 0 R` with `HasFDerivAt v (innerSL ℝ (A x)) x` on `Metric.ball 0 R`, and
2. `DA x` is symmetric (`curl A = 0`) everywhere on `Metric.closedBall 0 R`. -/
theorem curved_herglotz_oneForm_xray_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R) (hA : IsC1VectorFieldOnBall A DA R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        oneFormXRayIntegral A c.γ c.γ' = 0) :
    (∃ v : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn v (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivAt v (innerSL ℝ (A x)) x)) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁) := by
  have hrad := oneForm_radial_symm hR h hA hxray
  obtain ⟨hu_cont, hu_deriv⟩ := poincare_potential_hasFDerivAt hR hA hrad
  set u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∫ t in (0 : ℝ)..1, inner ℝ (A (t • x)) x
  -- Show `u x = u y` for non-antipodal boundary points via FTC along a minimizing Clairaut ray
  have hu_eq_nonanti : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      0 < angle x y → angle x y < π → u x = u y := by
    intro x hx y hy h0 hπ
    obtain ⟨c, hmin, hball⟩ := exists_minimizing_clairaut_between hR h hx hy h0 hπ
    have hγ_cont : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have huγ_cont : ContinuousOn (u ∘ c.γ) (Icc 0 1) :=
      hu_cont.comp hγ_cont fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact c.in_ball t ht
    have huγ_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (u ∘ c.γ) (inner ℝ (A (c.γ t)) (c.γ' t)) t := by
      intro t ht
      have hd1 : HasDerivAt c.γ (c.γ' t) t :=
        (c.hasDeriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      simpa [innerSL_apply_apply] using (hu_deriv (c.γ t) (hball t ht)).comp_hasDerivAt t hd1
    have hint : IntervalIntegrable (fun t => inner ℝ (A (c.γ t)) (c.γ' t)) volume 0 1 :=
      ((hA.cont_A.comp hγ_cont fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact c.in_ball t ht).inner
        c.cont_deriv).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one huγ_cont huγ_d hint
    have h0' : oneFormXRayIntegral A c.γ c.γ' = 0 := hxray x hx y hy c hmin
    unfold oneFormXRayIntegral at h0'
    simp only [Function.comp_apply, c.start_eq, c.end_eq] at hftc
    linarith
  -- Pick reference boundary point `x₀ = R • e₀` and show `u x = u x₀` on ALL of `S²_R`
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let x₀ : EuclideanSpace ℝ (Fin 3) := R • e₀
  let z₀ : EuclideanSpace ℝ (Fin 3) := R • e₁
  have hx₀ : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, he₀, mul_one]
  have hz₀ : z₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, he₁, mul_one]
  have hu_const : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, u x = u x₀ := by
    intro x hx
    have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hnx₀ : ‖x₀‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀
    rcases eq_or_lt_of_le (angle_nonneg x x₀) with h0 | hpos
    · have hca := cos_angle x x₀
      rw [← h0, Real.cos_zero, hnx, hnx₀] at hca
      have hin : inner ℝ x x₀ = R ^ 2 := by
        have hR2 : (R * R) ≠ 0 := mul_ne_zero hR.ne' hR.ne'
        have := (div_eq_iff hR2).1 hca.symm; linarith
      have hsq : ‖x - x₀‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hnx, hnx₀, hin]; ring
      have hxx₀ : x = x₀ := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
      rw [hxx₀]
    · rcases eq_or_lt_of_le (angle_le_pi x x₀) with hpi | hlt
      · -- Antipodal `x = -x₀`: go through orthogonal midpoint `z₀`!
        have hca := cos_angle x x₀
        rw [hpi, Real.cos_pi, hnx, hnx₀] at hca
        have hin : inner ℝ x x₀ = -(R ^ 2) := by
          have hR2 : (R * R) ≠ 0 := mul_ne_zero hR.ne' hR.ne'
          have := (div_eq_iff hR2).1 hca.symm; linarith
        have hsq : ‖x + x₀‖ ^ 2 = 0 := by rw [norm_add_sq_real, hnx, hnx₀, hin]; ring
        have hxneg : x = -x₀ := eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
        have hang1 : angle x₀ z₀ = π / 2 := by
          have hca1 := cos_angle x₀ z₀
          have hin1 : inner ℝ x₀ z₀ = 0 := by
            dsimp only [x₀, z₀]; rw [inner_smul_left, inner_smul_right, he₀₁]; simp
          rw [hin1, zero_div] at hca1
          exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
            ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by rw [hca1, Real.cos_pi_div_two])
        have hang2 : angle x z₀ = π / 2 := by
          rw [hxneg]
          have hca2 := cos_angle (-x₀) z₀
          have hin2 : inner ℝ (-x₀) z₀ = 0 := by
            dsimp only [x₀, z₀]; rw [inner_neg_left, inner_smul_left, inner_smul_right, he₀₁]; simp
          rw [hin2, zero_div] at hca2
          exact Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
            ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by rw [hca2, Real.cos_pi_div_two])
        have h1 := hu_eq_nonanti x hx z₀ hz₀ (by linarith [pi_pos]) (by linarith [pi_pos])
        have h2 := hu_eq_nonanti x₀ hx₀ z₀ hz₀ (by linarith [pi_pos]) (by linarith [pi_pos])
        linarith
      · exact hu_eq_nonanti x hx x₀ hx₀ hpos hlt
  refine ⟨⟨fun x => u x - u x₀, hu_cont.sub continuousOn_const,
    fun x hx => sub_eq_zero.2 (hu_const x hx),
    fun x hx => (hu_deriv x hx).sub_const (u x₀)⟩, ?_⟩
  -- Symmetry of `DA` on `Metric.ball 0 R` via Schwarz's theorem, then extend to `closedBall 0 R`!
  have hsymm_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁ := by
    intro x hx w₁ w₂
    have hA_at : HasFDerivAt A (DA x) x :=
      (hA.hasFDeriv x (Metric.ball_subset_closedBall hx)).hasFDerivAt
        (Metric.closedBall_mem_nhds_of_mem hx)
    have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt u (innerSL ℝ (A y)) y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; exact hu_deriv y hy
    have h2 : HasFDerivAt (fun y => innerSL ℝ (A y))
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap.comp (DA x)) x :=
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp x hA_at
    have hsw := second_derivative_symmetric_of_eventually_of_real h1 h2 w₁ w₂
    simpa [innerSL_apply_apply] using hsw
  intro x hx w₁ w₂
  have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hlim_ray : Tendsto (fun t : ℝ => t • x) (𝓝[<] (1 : ℝ)) (𝓝[Metric.closedBall 0 R] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc_ray : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
      have h1 : Tendsto (fun t : ℝ => t • x) (𝓝 (1 : ℝ)) (𝓝 x) := by
        simpa using hc_ray.tendsto (1 : ℝ)
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
      calc t * ‖x‖ ≤ 1 * R := mul_le_mul ht.2.le hx_le (norm_nonneg _) zero_le_one
        _ = R := one_mul R
  have hDA_lim : Tendsto (fun t : ℝ => DA (t • x)) (𝓝[<] (1 : ℝ)) (𝓝 (DA x)) :=
    (hA.cont_DA x hx).tendsto.comp hlim_ray
  have hL : Tendsto (fun t : ℝ => inner ℝ (DA (t • x) w₁) w₂) (𝓝[<] (1 : ℝ))
      (𝓝 (inner ℝ (DA x w₁) w₂)) :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) w₁).continuous.inner
      continuous_const).tendsto (DA x)).comp hDA_lim
  have hR_lim : Tendsto (fun t : ℝ => inner ℝ (DA (t • x) w₂) w₁) (𝓝[<] (1 : ℝ))
      (𝓝 (inner ℝ (DA x w₂) w₁)) :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) w₂).continuous.inner
      continuous_const).tendsto (DA x)).comp hDA_lim
  have heq_ev : (fun t : ℝ => inner ℝ (DA (t • x) w₁) w₂) =ᶠ[𝓝[<] (1 : ℝ)]
      fun t : ℝ => inner ℝ (DA (t • x) w₂) w₁ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    refine hsymm_ball (t • x) ?_ w₁ w₂
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
    calc t * ‖x‖ ≤ t * R := mul_le_mul_of_nonneg_left hx_le ht.1.le
      _ < 1 * R := mul_lt_mul_of_pos_right ht.2 hR
      _ = R := one_mul R
  exact tendsto_nhds_unique hL (hR_lim.congr' heq_ev.symm)

/-- Concrete non-near-flat 3D curved-metric 1-form geodesic X-ray rigidity witness for the
strongly curved radial metric `n(r) = 1 + 10 r²` on `B_R ⊂ ℝ³`. -/
theorem quadIndex_oneForm_xray_rigidity_3D_example {R : ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hA : IsC1VectorFieldOnBall A DA R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        oneFormXRayIntegral A c.γ c.γ' = 0) :
    (∃ v : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn v (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivAt v (innerSL ℝ (A x)) x)) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3), inner ℝ (DA x w₁) w₂ = inner ℝ (DA x w₂) w₁) :=
  curved_herglotz_oneForm_xray_rigidity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hA hxray

end MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
