/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D
public import MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D

/-! # Stability of the curved 1-form X-ray transform for tangential 1-forms

The 1-form X-ray transform `∫ ⟨ω(γ), γ'⟩` along the length-minimizing curves of a simple
Herglotz radial medium `n` (D8, `CurvedHerglotzOneFormXRayRigidity3D`) determines a 1-form only
up to an exact form `dφ` with `φ = 0` on the boundary. This file proves stability **for
tangential 1-forms**: every headline statement ASSUMES that `ω` is tangential, `⟨ω x, x⟩ = 0`
on the ball, and all regularity and size hypotheses are placed on its plane components
`planeComp n r₀ ω e₁ e₂ x = ⟨ω x, ⟨x, e₁⟩ e₂ - ⟨x, e₂⟩ e₁⟩ / (n(‖x‖)² ‖x‖²)`. This is NOT a
statement about every gauge class: a continuous tangential 1-form with the same data as a given
`ω` need not exist on the ball. The only candidate is `ω + dφ` with
`φ(r θ) = ∫_r^R ⟨ω(s θ), θ⟩ ds`, which is continuous at `0` only if `∫_0^R ⟨ω(s θ), θ⟩ ds` does not
depend on `θ`; for a constant `ω = e` it is `(R - r) ⟨θ, e⟩`, with no limit at `0`. Within the
tangential class the 1-form is determined by its data (D8), so the estimates stand.

## Main results

* `oneForm_plane_ray_le`: plane-only data. For tangential `ω` the 1-form X-ray integral along
  the Clairaut minimizer with parameter `p` in a plane equals `p` times the two-branch radial
  integral of the plane component, so data `≤ δ` gives plane data `≤ δ / p`.
* `plane_mode_radial_abs_le_of_ray`: D16's mode step with plane-only data in place of scalar
  X-ray data.
* `curved_herglotz_oneForm_mode_stability`, `curved_herglotz_oneForm_mode_holder`: per-mode
  Hölder-`1/2` stability (D16 chain).
* `curved_herglotz_oneForm_mode_stability_uniform`, `curved_herglotz_oneForm_mode_holder_uniform`,
  `curved_herglotz_oneForm_angular_approx_bound`,
  `curved_herglotz_oneForm_angular_approx_stability`:
  the D16c whole-shell layer under `HasOneFormJacksonBound` (uniform modulus `→ 0`, no rate).
* `curved_herglotz_oneForm_stability_shell`: `‖ω x‖ ≤ ε n(‖x‖)² ‖x‖` on the shell.
* `rotField_oneForm_mode_example`: a witness. The rotation field `ε (⟨x, e₁⟩ e₂ - ⟨x, e₂⟩ e₁)`
  in the homogeneous ball meets every hypothesis of the per-mode theorem, with zero-th mode
  `2 π ε ≠ 0`, and the bound reads `2 π ε ≤ C₁ (4 ε R²)/η + C₂ (8 ε / r₀ + ε) η`.
* `rotField_oneForm_shell_example`: a witness for the whole-shell headlines. Its plane components
  are constant on every circle of the shell in every plane (`planeComp_rotField_circle`), so it
  is in the Jackson class with tail constant `0`, and with a small amplitude it meets every
  hypothesis of `curved_herglotz_oneForm_stability_shell` with `δ ≤ δ₀` while being non-zero.

On paper: Anikonov–Romanov, J. Inverse Ill-Posed Probl. 5 (1997) (1-forms on simple surfaces),
Sharafutdinov (1994) and Stefanov–Uhlmann, Duke Math. J. 123 (2004) (simple metrics) treat the
SOLENOIDAL part, which always exists. This file is a Lean formalization of the radial Herglotz
case for tangential 1-forms only. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Plane-only data -/

omit [CompleteSpace V] in
/-- **Plane-only data.** If the two-branch radial integrals of the polar form of `f` on the plane
`span {e₁, e₂}` are at most `δ` for every rotation `φ₀` (the plane rays with parameter `p`), then
the radial integral of each angular mode `k` against the phase-shifted cosine kernel is at most
`π δ`. A copy of D16's `plane_mode_radial_abs_le` with this hypothesis in place of X-ray data
of one function on all minimizing curves. -/
theorem plane_mode_radial_abs_le_of_ray {n ρ' : ℝ → ℝ} {R p δ : ℝ} {e₁ e₂ : V} {f : V → ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hp : p ∈ Ioo 0 (rho n R))
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hf : ContinuousOn f (Metric.closedBall 0 R))
    (hray : ∀ φ₀ : ℝ,
      |∫ r in Ioo (turn n R p) R,
        (f (r • (Real.cos (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
            Real.sin (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂)) +
          f (r • (Real.cos (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
            Real.sin (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))| ≤ δ)
    (k : ℕ) (isSin : Bool) :
    let r_p := turn n R p
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r =>
      ∫ φ in (0 : ℝ)..2 * π, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * trig φ
    |∫ r in Ioo r_p R,
      (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) * mode r| ≤ π * δ := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, hTi, -, -⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  let Fpol : ℝ → ℝ → ℝ := fun r φ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, Fpol r φ * trig φ
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hFpol_per : ∀ r : ℝ, Function.Periodic (Fpol r) (2 * π) := fun r φ => by
    simp only [Fpol, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hdir_norm : ∀ φ : ℝ, ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ = 1 := fun φ => by
    have hsq : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hFpol_joint_cont : ContinuousOn (fun z : ℝ × ℝ => Fpol z.1 z.2)
      (Icc 0 R ×ˢ Icc 0 (2 * π)) := by
    have hmap_c : Continuous (fun z : ℝ × ℝ => z.1 • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂)) :=
      continuous_fst.smul (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
    refine hf.comp hmap_c.continuousOn fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hz.1.1, hdir_norm,
      mul_one]
    exact hz.1.2
  have hρ_cont : ContinuousOn (rho n) (Icc 0 R) := continuousOn_id.mul hn
  have hray_zero : ∀ φ₀ : ℝ,
      |∫ r in Ioo r_p R,
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))| ≤ δ := hray
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let μφ := volume.restrict (Ioo (0 : ℝ) (2 * π))
  let μr := volume.restrict (Ioo r_p R)
  let W : ℝ → ℝ := fun r => n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)
  let G2 : ℝ → ℝ → ℝ := fun φ₀ r => (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * W r * trig φ₀
  have hW_int : IntegrableOn W (Ioo r_p R) := by
    have h1 : IntegrableOn
        (fun r => (1 / 2 : ℝ) * (2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2))))
        (Ioo r_p R) := (hTi.mono_set Ioo_subset_Ioc_self).const_mul (1 / 2 : ℝ)
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioo
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    dsimp only [W]; rw [rhoE_eq hrI, rho]; field_simp [hr0.ne']
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p)
      (b := R) (f := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hG2_int : Integrable (Function.uncurry G2) (μφ.prod μr) := by
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hFpol_joint_cont
    have hMf_all : ∀ r ∈ Icc 0 R, ∀ φ : ℝ, |Fpol r φ| ≤ Mf := by
      intro r hr φ
      let k0 : ℤ := ⌊φ / (2 * π)⌋
      let φ' := φ - (k0 : ℝ) * (2 * π)
      have hφ' : φ' ∈ Icc 0 (2 * π) := by
        have hf1 := Int.floor_le (φ / (2 * π))
        have hf2 := Int.lt_floor_add_one (φ / (2 * π))
        exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
          by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
      have hper : Fpol r φ' = Fpol r φ := by
        simp only [Fpol, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      simpa [Real.norm_eq_abs, hper] using hMf (r, φ') ⟨hr, hφ'⟩
    have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf_all 0 ⟨le_rfl, hR.le⟩ 0)
    have hG2_aesm : AEStronglyMeasurable (Function.uncurry G2) (μφ.prod μr) := by
      have hcont : ContinuousOn (Function.uncurry G2) (Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R) := by
        have hψ2 : ContinuousOn (fun z : ℝ × ℝ => ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          hψ_cont.comp continuous_snd.continuousOn fun z hz => ⟨hz.2.1.le, hz.2.2.le⟩
        have hf_plus : ContinuousOn (fun z : ℝ × ℝ => Fpol z.2 (z.1 + ψ z.2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have hadd : ContinuousOn (fun z : ℝ × ℝ => z.1 + ψ z.2)
              (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.add hψ2
          have hmap : ContinuousOn
              (fun z : ℝ × ℝ => z.2 • (Real.cos (z.1 + ψ z.2) • e₁ +
                Real.sin (z.1 + ψ z.2) • e₂)) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
            continuous_snd.continuousOn.smul
              (((Real.continuous_cos.continuousOn.comp hadd (mapsTo_univ _ _)).smul
                continuousOn_const).add
              ((Real.continuous_sin.continuousOn.comp hadd (mapsTo_univ _ _)).smul
                continuousOn_const))
          exact hf.comp hmap fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (hrp.1.trans hz.2.1).le, hdir_norm, mul_one]
            exact hz.2.2.le
        have hf_minus : ContinuousOn (fun z : ℝ × ℝ => Fpol z.2 (z.1 - ψ z.2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have hsub : ContinuousOn (fun z : ℝ × ℝ => z.1 - ψ z.2)
              (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.sub hψ2
          have hmap : ContinuousOn
              (fun z : ℝ × ℝ => z.2 • (Real.cos (z.1 - ψ z.2) • e₁ +
                Real.sin (z.1 - ψ z.2) • e₂)) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
            continuous_snd.continuousOn.smul
              (((Real.continuous_cos.continuousOn.comp hsub (mapsTo_univ _ _)).smul
                continuousOn_const).add
              ((Real.continuous_sin.continuousOn.comp hsub (mapsTo_univ _ _)).smul
                continuousOn_const))
          exact hf.comp hmap fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (hrp.1.trans hz.2.1).le, hdir_norm, mul_one]
            exact hz.2.2.le
        have hW_c : ContinuousOn (fun z : ℝ × ℝ => W z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have h1 : ContinuousOn W (Ioo r_p R) := by
            have hsubI : Ioo r_p R ⊆ Icc 0 R :=
              Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hrp.1.le)
            refine (((hn.mono hsubI).pow 2).mul continuousOn_id).div
              (((hρ_cont.mono hsubI).pow 2).sub continuousOn_const).sqrt fun r hr => by
                have hρgt : p < rho n r := by
                  rw [← hρrp]
                  exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨(hrp.1.trans hr.1).le, hr.2.le⟩ hr.1
                exact (sqrt_pos.2 (by nlinarith only [hp.1, hρgt])).ne'
          exact h1.comp continuous_snd.continuousOn fun z hz => hz.2
        exact ((hf_plus.add hf_minus).mul hW_c).mul (htrig_cont.comp continuous_fst).continuousOn
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    have hdom : Integrable (fun z : ℝ × ℝ => (2 * Mf) * W z.2) (μφ.prod μr) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).mul_prod hW_int
    refine hdom.mono' hG2_aesm ?_
    have hmem : ∀ᵐ z ∂(μφ.prod μr), z ∈ Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with z hz
    have hW_nn : 0 ≤ W z.2 := div_nonneg (mul_nonneg (sq_nonneg _) (hrp.1.trans hz.2.1).le)
      (sqrt_nonneg _)
    have htr_le : |trig z.1| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hsum_le : |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)| ≤ 2 * Mf := by
      have hrI : z.2 ∈ Icc 0 R := ⟨(hrp.1.trans hz.2.1).le, hz.2.2.le⟩
      calc |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)|
          ≤ |Fpol z.2 (z.1 + ψ z.2)| + |Fpol z.2 (z.1 - ψ z.2)| := abs_add_le _ _
        _ ≤ Mf + Mf := add_le_add (hMf_all z.2 hrI _) (hMf_all z.2 hrI _)
        _ = 2 * Mf := by ring
    simp only [Function.uncurry, G2, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn]
    calc |Fpol z.2 (z.1 + ψ z.2) + Fpol z.2 (z.1 - ψ z.2)| * W z.2 * |trig z.1|
        ≤ (2 * Mf) * W z.2 * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsum_le hW_nn) htr_le (abs_nonneg _)
            (by positivity)
      _ = 2 * Mf * W z.2 := mul_one _
  have hswap := MeasureTheory.integral_integral_swap hG2_int
  have hLHS : ‖∫ φ₀, ∫ r, G2 φ₀ r ∂μr ∂μφ‖ ≤ δ * μφ.real univ := by
    refine MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
      fun φ₀ => ?_)
    dsimp only [G2, μr]
    rw [MeasureTheory.integral_mul_const, Real.norm_eq_abs, abs_mul]
    have htr_le : |trig φ₀| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    calc _ ≤ δ * 1 := mul_le_mul (hray_zero φ₀) htr_le (abs_nonneg _)
          ((abs_nonneg _).trans (hray_zero φ₀))
      _ = δ := mul_one δ
  have hμφ : μφ.real univ = 2 * π := by
    simp only [μφ, measureReal_restrict_apply_univ, Real.volume_real_Ioo, sub_zero,
      max_eq_left h2pi.le]
  rw [hμφ, hswap] at hLHS
  have h2 : ∫ r in Ioo r_p R, 2 * ((Real.cos ((k : ℝ) * ψ r) * W r) * mode r) =
      ∫ r, ∫ φ₀, G2 φ₀ r ∂μφ ∂μr := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    dsimp only [G2, μφ]
    have hpull : ∫ φ₀ in Ioo (0 : ℝ) (2 * π),
        (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * W r * trig φ₀ =
        W r * ∫ φ₀ in (0 : ℝ)..2 * π, (Fpol r (φ₀ + ψ r) + Fpol r (φ₀ - ψ r)) * trig φ₀ := by
      rw [intervalIntegral.integral_of_le h2pi.le, integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ₀ _ => by ring
    rw [hpull]
    have hc_f : Continuous (fun φ => Fpol r φ) := by
      have hrI : r ∈ Icc 0 R := ⟨(hrp.1.trans hr.1).le, hr.2.le⟩
      have hmap : Continuous (fun φ : ℝ => r • (Real.cos φ • e₁ + Real.sin φ • e₂)) :=
        continuous_const.smul ((Real.continuous_cos.smul continuous_const).add
          (Real.continuous_sin.smul continuous_const))
      exact hf.comp_continuous hmap fun φ => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hrI.1,
          hdir_norm, mul_one]; exact hrI.2
    rw [plane_fourier_shift_combine hc_f (hFpol_per r) k isSin (ψ r)]
    dsimp only [mode]; ring
  rw [MeasureTheory.integral_const_mul] at h2
  rw [← h2, Real.norm_eq_abs, abs_mul, abs_two] at hLHS
  dsimp only [W] at hLHS
  linarith

/-! ## The tangential 1-form on a plane -/

/-- Denominator `n(r)² r²` of the plane component, frozen at `r₀` below the shell so that the
component is continuous on the whole ball. -/
def planeDen (n : ℝ → ℝ) (r₀ r : ℝ) : ℝ := n (max r r₀) ^ 2 * max r r₀ ^ 2

/-- The angular component of a 1-form `A` on the plane `span {e₁, e₂}`, divided by `n(r)² r²`:
`⟨A x, J x⟩ / (n(|x|)² |x|²)` with `J x = ⟨x, e₁⟩ e₂ - ⟨x, e₂⟩ e₁` the in-plane rotation (for
`|x| ≥ r₀`). For a tangential `A` its plane ray integrals are the 1-form X-ray data divided by
`p` (`oneForm_plane_ray_le`). -/
def planeComp (n : ℝ → ℝ) (r₀ : ℝ) (A : V → V) (e₁ e₂ : V) (x : V) : ℝ :=
  inner ℝ (A x) (inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁) / planeDen n r₀ ‖x‖

theorem planeDen_pos {n : ℝ → ℝ} {R r₀ : ℝ} (hpos : ∀ r ∈ Icc r₀ R, 0 < n r) (hr₀ : 0 < r₀)
    (hr₀R : r₀ ≤ R) {r : ℝ} (hr : r ≤ R) : 0 < planeDen n r₀ r := by
  have := hpos _ ⟨le_max_right r r₀, max_le hr hr₀R⟩
  have h0 : 0 < max r r₀ := hr₀.trans_le (le_max_right _ _)
  unfold planeDen
  positivity

omit [CompleteSpace V] in
theorem planeDen_eq {n : ℝ → ℝ} {r₀ r : ℝ} (hr : r₀ ≤ r) : planeDen n r₀ r = n r ^ 2 * r ^ 2 := by
  simp [planeDen, max_eq_left hr]

omit [CompleteSpace V] in
/-- Polar form of a tangential 1-form on a plane: the radial part vanishes, and the angular part
is `r` times `n(r)² r²` times the plane component. -/
theorem polar_oneForm {n : ℝ → ℝ} {R r₀ r θ : ℝ} {e₁ e₂ : V} {A : V → V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (htan : ∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (A x) x = 0)
    (hpos : ∀ s ∈ Icc r₀ R, 0 < n s) (hr₀ : 0 < r₀) (hr : r ∈ Icc r₀ R) :
    inner ℝ (A (r • (Real.cos θ • e₁ + Real.sin θ • e₂))) (Real.cos θ • e₁ + Real.sin θ • e₂) = 0 ∧
      r * inner ℝ (A (r • (Real.cos θ • e₁ + Real.sin θ • e₂)))
          ((-Real.sin θ) • e₁ + Real.cos θ • e₂) =
        planeComp n r₀ A e₁ e₂ (r • (Real.cos θ • e₁ + Real.sin θ • e₂)) *
          (n r ^ 2 * r ^ 2) := by
  set u : V := Real.cos θ • e₁ + Real.sin θ • e₂
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq θ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hr0 : 0 < r := hr₀.trans_le hr.1
  have hxn : ‖r • u‖ = r := by rw [norm_smul, hu, Real.norm_of_nonneg hr0.le, mul_one]
  have hxB : r • u ∈ Metric.closedBall (0 : V) R := by
    rw [Metric.mem_closedBall, dist_zero_right, hxn]; exact hr.2
  refine ⟨?_, ?_⟩
  · have h := htan _ hxB
    rw [inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left hr0.ne'
  · have hn0 := hpos r hr
    have h1 : inner ℝ (r • u) e₁ = r * Real.cos θ := by
      simp only [u, inner_smul_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
        he₁, he₂₁, conj_trivial]; ring
    have h2 : inner ℝ (r • u) e₂ = r * Real.sin θ := by
      simp only [u, inner_smul_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
        he₂, he₁₂, conj_trivial]; ring
    have hv : inner ℝ (r • u) e₁ • e₂ - inner ℝ (r • u) e₂ • e₁ =
        r • ((-Real.sin θ) • e₁ + Real.cos θ • e₂) := by
      rw [h1, h2]; module
    rw [planeComp, hv, hxn, planeDen_eq hr.1, inner_smul_right]
    field_simp

/-- **1-form plane rays give plane data.** For a tangential 1-form (`⟨A x, x⟩ = 0`) whose
1-form X-ray integrals along every length-minimizing curve are at most `δ`, and a ray parameter
`p ∈ (ρ(r₀), ρ(R))`, the two-branch radial integrals of the plane component are at most `δ / p`
for every rotation `φ₀`: the radial terms vanish and the angular terms are `p` times them. -/
theorem oneForm_plane_ray_le {n ρ' : ℝ → ℝ} {R r₀ p δ : ℝ} {e₁ e₂ : V} {A : V → V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hr₀ : r₀ ∈ Ioo 0 R) (hp : p ∈ Ioo (rho n r₀) (rho n R)) (hπ : rayAngle n R p < π)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hA : ContinuousOn A (Metric.closedBall 0 R))
    (htan : ∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (A x) x = 0)
    (hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        |oneFormXRayIntegral A c.γ c.γ'| ≤ δ) (φ₀ : ℝ) :
    |∫ r in Ioo (turn n R p) R,
        (planeComp n r₀ A e₁ e₂
            (r • (Real.cos (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
              Real.sin (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂)) +
          planeComp n r₀ A e₁ e₂
            (r • (Real.cos (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
              Real.sin (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))| ≤ δ / p := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hr₀I : r₀ ∈ Icc 0 R := ⟨hr₀.1.le, hr₀.2.le⟩
  have hρ₀ : 0 < rho n r₀ := by
    have := hm ⟨le_rfl, hR.le⟩ hr₀I hr₀.1; rwa [rho_zero] at this
  have hp0 : 0 < p := hρ₀.trans hp.1
  have hp' : p ∈ Ioo 0 (rho n R) := ⟨hp0, hp.2⟩
  obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp'
  set r_p := turn n R p
  have hrp₀ : r₀ < r_p := by
    by_contra h; push Not at h
    have := hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hr₀I h
    rw [hρrp] at this; linarith [hp.1]
  have hpos : ∀ s ∈ Icc r₀ R, 0 < n s := by
    intro s hs
    have hs0 : 0 < s := hr₀.1.trans_le hs.1
    have := hm ⟨le_rfl, hR.le⟩ ⟨hs0.le, hs.2⟩ hs0
    rw [rho_zero, rho] at this
    exact pos_of_mul_pos_right this hs0.le
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hψ
  let u₁ : V := Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂
  let u₂ : V := (-Real.sin φ₀) • e₁ + Real.cos φ₀ • e₂
  have hu₁ : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ₀]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hu₂ : ‖u₂‖ = 1 := by
    have hsq : ‖u₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ₀]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
    have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁]
    simp only [conj_trivial]; ring
  obtain ⟨c, hmin, -, heval⟩ :=
    exists_minimizing_clairaut_oneForm hR hn hρd hρ'c hρ'pos hanti hp' hπ hu₁ hu₂ hu₁₂ hA
  have hsph : ∀ a : ℝ, R • (Real.cos a • u₁ + Real.sin a • u₂) ∈ Metric.sphere (0 : V) R := by
    intro a
    have hsq : ‖Real.cos a • u₁ + Real.sin a • u₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    have h1 : ‖Real.cos a • u₁ + Real.sin a • u₂‖ = 1 :=
      (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
    rw [mem_sphere_zero_iff_norm, norm_smul, h1, Real.norm_of_nonneg hR.le, mul_one]
  have h0 := hdata _ (hsph _) _ (hsph _) c hmin
  rw [heval] at h0
  have hrot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ =
      Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
    dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]
    simp only [smul_add, smul_smul]; module
  have hrotw : ∀ a : ℝ, (-Real.sin a) • u₁ + Real.cos a • u₂ =
      (-Real.sin (φ₀ + a)) • e₁ + Real.cos (φ₀ + a) • e₂ := fun a => by
    dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]
    simp only [smul_add, smul_smul]; module
  set X := ∫ r in Ioo r_p R,
      (planeComp n r₀ A e₁ e₂ (r • (Real.cos (φ₀ + ψ r) • e₁ + Real.sin (φ₀ + ψ r) • e₂)) +
        planeComp n r₀ A e₁ e₂ (r • (Real.cos (φ₀ - ψ r) • e₁ + Real.sin (φ₀ - ψ r) • e₂))) *
        (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) with hX
  have hcongr : (∫ r in Ioo r_p R,
        ((inner ℝ (A (r • (Real.cos (ψ r) • u₁ + Real.sin (ψ r) • u₂)))
              (Real.cos (ψ r) • u₁ + Real.sin (ψ r) • u₂) -
            inner ℝ (A (r • (Real.cos (-(ψ r)) • u₁ + Real.sin (-(ψ r)) • u₂)))
              (Real.cos (-(ψ r)) • u₁ + Real.sin (-(ψ r)) • u₂)) +
          p / (r * √(rhoE n R r ^ 2 - p ^ 2)) *
            (r * inner ℝ (A (r • (Real.cos (ψ r) • u₁ + Real.sin (ψ r) • u₂)))
                ((-Real.sin (ψ r)) • u₁ + Real.cos (ψ r) • u₂) +
              r * inner ℝ (A (r • (Real.cos (-(ψ r)) • u₁ + Real.sin (-(ψ r)) • u₂)))
                ((-Real.sin (-(ψ r))) • u₁ + Real.cos (-(ψ r)) • u₂)))) = p * X := by
    rw [hX, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hrI : r ∈ Icc r₀ R := ⟨(hrp₀.trans hr.1).le, hr.2.le⟩
    have hr0 : 0 < r := hr₀.1.trans_le hrI.1
    have hρgt : p < rho n r := by
      rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hr0.le, hr.2.le⟩ hr.1
    have hD : 0 < rho n r ^ 2 - p ^ 2 := by nlinarith only [hp0, hρgt]
    have hE : rhoE n R r = rho n r := rhoE_eq ⟨hr0.le, hr.2.le⟩
    have hn0 := hpos r hrI
    obtain ⟨hp1, hp2⟩ := polar_oneForm (n := n) (θ := φ₀ + ψ r) he₁ he₂ he₁₂ htan hpos hr₀.1 hrI
    obtain ⟨hm1, hm2⟩ := polar_oneForm (n := n) (θ := φ₀ - ψ r) he₁ he₂ he₁₂ htan hpos hr₀.1 hrI
    rw [hrot, hrot, hrotw, hrotw, ← sub_eq_add_neg, hp1, hm1, hp2, hm2, hE]
    have hs : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 hD
    field_simp
    ring
  rw [hcongr, abs_mul, abs_of_pos hp0] at h0
  rw [le_div_iff₀ hp0]; linarith

omit [CompleteSpace V] in
theorem planeComp_continuousOn {n : ℝ → ℝ} {R r₀ : ℝ} {e₁ e₂ : V} {A : V → V}
    (hn : ContinuousOn n (Icc 0 R)) (hpos : ∀ s ∈ Icc r₀ R, 0 < n s) (hr₀ : 0 < r₀)
    (hr₀R : r₀ ≤ R) (hA : ContinuousOn A (Metric.closedBall 0 R)) :
    ContinuousOn (planeComp n r₀ A e₁ e₂) (Metric.closedBall 0 R) := by
  have hmax : ContinuousOn (fun x : V => n (max ‖x‖ r₀)) (Metric.closedBall 0 R) :=
    hn.comp (continuous_norm.max continuous_const).continuousOn fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact ⟨hr₀.le.trans (le_max_right _ _), max_le hx hr₀R⟩
  have hnum : ContinuousOn (fun x : V => inner ℝ (A x) (inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁))
      (Metric.closedBall 0 R) :=
    hA.inner (((continuous_id.inner continuous_const).smul continuous_const).sub
      ((continuous_id.inner continuous_const).smul continuous_const)).continuousOn
  refine hnum.div ((hmax.pow 2).mul ((continuous_norm.max continuous_const).continuousOn.pow 2))
    fun x hx => (planeDen_pos hpos hr₀ hr₀R ?_).ne'
  rwa [Metric.mem_closedBall, dist_zero_right] at hx

/-- **Per-mode stability for tangential 1-forms.** For a simple Herglotz radial medium
(`IsC2SimpleHerglotzRadial`), `0 < r₀ < R` and an angular mode `k` (cosine or sine), there are
`C₁, C₂ ≥ 0`, `h₀ > 0` depending only on `n`, `R`, `r₀`, `k` (chosen before the plane) such
that: for every plane `span {e₁, e₂}` and every 1-form `A` continuous on the ball and
**tangential** (`⟨A x, x⟩ = 0`; not every gauge class contains such a form, see the module doc),
whose plane component `planeComp n r₀ A e₁ e₂` is bounded by `G` and `L`-Lipschitz on the shell,
and whose 1-form X-ray integrals along all length-minimizing boundary-to-boundary curves are at
most `δ`, the `k`-th angular mode of the plane component satisfies
`|planeMode (planeComp n r₀ A e₁ e₂) e₁ e₂ k isSin r| ≤ C₁ δ/η + C₂ (L + G) η` on `[r₀, R]`
for every `η ∈ (0, h₀]`. The constants grow with `k`. -/
theorem curved_herglotz_oneForm_mode_stability {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (k : ℕ) (isSin : Bool) :
    ∃ C₁ C₂ h₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < h₀ ∧
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (A : V → V) (G L δ : ℝ), ContinuousOn A (Metric.closedBall 0 R) →
        (∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (A x) x = 0) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp n r₀ A e₁ e₂ x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp n r₀ A e₁ e₂ x - planeComp n r₀ A e₁ e₂ y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |oneFormXRayIntegral A c.γ c.γ'| ≤ δ) →
        ∀ η ∈ Ioc 0 h₀, ∀ r ∈ Icc r₀ R,
          |planeMode (planeComp n r₀ A e₁ e₂) e₁ e₂ k isSin r| ≤ C₁ * δ / η + C₂ * (L + G) * η := by
  have hsimple := h.simple
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ', hρ'lip⟩ := h.exists_rho_deriv_lip
  obtain ⟨hm, m, hm0, hlin⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨ρinv, Lq, hmem, hleft, hinv_mono, hinv_cont, hLq, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hsimple.cont hρd hρ'c hρ'pos hLρ' hρ'lip
  set P := rho n R with hPdef
  set a := rho n r₀ with hadef
  set q : ℝ → ℝ := fun u => ρinv u * ρ' (ρinv u) with hqdef
  have hr₀I : r₀ ∈ Icc 0 R := ⟨hr₀.1.le, hr₀.2.le⟩
  have hRI : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have ha0 : 0 < a := by
    have := hm ⟨le_rfl, hR.le⟩ hr₀I hr₀.1; rwa [rho_zero] at this
  have haP : a < P := hm hr₀I hRI hr₀.2
  have hIcc : Icc a P ⊆ Icc 0 P := Icc_subset_Icc_left ha0.le
  have hmaps : ∀ u ∈ Icc a P, ρinv u ∈ Icc r₀ R := by
    intro u hu
    refine ⟨?_, (hmem u (hIcc hu)).1.2⟩
    rw [← hleft r₀ hr₀I]
    exact hinv_mono.monotoneOn ⟨ha0.le, haP.le⟩ (hIcc hu) hu.1
  have hq_pos : ∀ u ∈ Icc a P, 0 < q u := by
    intro u hu
    have hx := hmem u (hIcc hu)
    have hne : ρinv u ≠ 0 := by
      intro h0; have := hx.2; rw [h0, rho_zero] at this; linarith [hu.1]
    exact mul_pos (lt_of_le_of_ne hx.1.1 (Ne.symm hne)) (hρ'pos _ hx.1)
  have hqc : ContinuousOn q (Icc a P) := hq_cont.mono hIcc
  obtain ⟨umin, humin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, haP.le⟩⟩ hqc
  obtain ⟨umax, humax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, haP.le⟩⟩ hqc
  set qmin := q umin
  set Qmax := q umax
  have hqmin : 0 < qmin := hq_pos umin humin
  have hq_lo : ∀ u ∈ Icc a P, qmin ≤ q u := fun u hu => hmin hu
  have hq_hi : ∀ u ∈ Icc a P, q u ≤ Qmax := fun u hu => hmax hu
  have hLi : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |ρinv u - ρinv v| ≤ m⁻¹ * |u - v| := by
    have key : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, u ≤ v → |ρinv u - ρinv v| ≤ m⁻¹ * |u - v| := by
      intro u hu v hv huv
      have hxu := hmem u (hIcc hu); have hxv := hmem v (hIcc hv)
      have hmono := hinv_mono.monotoneOn (hIcc hu) (hIcc hv) huv
      have hl := hlin _ hxu.1 _ hxv.1 hmono
      rw [hxu.2, hxv.2] at hl
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 huv), le_inv_mul_iff₀ hm0]
      exact hl
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · exact key u hu v hv huv
    · rw [abs_sub_comm, abs_sub_comm u]; exact key v hv u hu hvu
  have hq_lip' : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |q u - q v| ≤ Lq * |u - v| :=
    fun u hu v hv => hq_lip u (hIcc hu) v (hIcc hv)
  set Lw := (2 * P * Qmax + P ^ 2 * Lq) / qmin ^ 2
  obtain ⟨Mk, hMk, hvolt⟩ := volterra_abel_cos_stability k ha0 haP hLq hqc hq_pos hq_lip'
  set Ex := Real.exp ((Mk + 1) * (P - a))
  set M := 2 * π * max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw)
  set K := Qmax / a ^ 2
  have hQmax0 : 0 < Qmax := hqmin.trans_le (hq_lo umax humax)
  have hK0 : 0 ≤ K := by positivity
  have hEx0 : 0 ≤ Ex := (Real.exp_pos _).le
  have hP0 : 0 < P := ha0.trans haP
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (le_max_of_le_left
    (mul_nonneg (div_nonneg (sq_nonneg _) hqmin.le) (inv_nonneg.2 hm0.le)))
  refine ⟨K * Ex * (4 * P) / a, K * Ex * M, P - a,
    div_nonneg (mul_nonneg (mul_nonneg hK0 hEx0) (by linarith)) ha0.le,
    mul_nonneg (mul_nonneg hK0 hEx0) hM0, by linarith, ?_⟩
  intro e₁ e₂ he₁ he₂ he₁₂ A G L δ hA htan hG hL hdata η hη r hr
  have hnpos : ∀ s ∈ Icc r₀ R, 0 < n s := by
    intro s hs
    have hs0 : 0 < s := hr₀.1.trans_le hs.1
    have := hm ⟨le_rfl, hR.le⟩ ⟨hs0.le, hs.2⟩ hs0
    rw [rho_zero, rho] at this
    exact pos_of_mul_pos_right this hs0.le
  set f := planeComp n r₀ A e₁ e₂ with hfdef
  have hf : ContinuousOn f (Metric.closedBall 0 R) :=
    planeComp_continuousOn hsimple.cont hnpos hr₀.1 hr₀.2.le hA
  set mode := planeMode f e₁ e₂ k isSin with hmode
  obtain ⟨hmG, hmL⟩ := planeMode_bound_lipschitz k isSin hr₀.1.le he₁ he₂ he₁₂ hf hG hL
  have hG0 : 0 ≤ G := by
    have := hmG r hr
    have h2 : 0 ≤ 2 * π * G := (abs_nonneg _).trans this
    nlinarith [pi_pos]
  have hL0 : 0 ≤ L := by
    have h1 := hmL r₀ ⟨le_rfl, hr₀.2.le⟩ R ⟨hr₀.2.le, le_rfl⟩
    have hpos : 0 < |r₀ - R| := abs_pos.2 (by linarith [hr₀.2])
    by_contra hneg; push Not at hneg
    have : 2 * π * L * |r₀ - R| < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) hpos
    linarith [abs_nonneg (mode r₀ - mode R)]
  have hmode_cont : ContinuousOn mode (Icc r₀ R) := by
    refine Metric.continuousOn_iff.2 fun x hx ε hε => ⟨ε / (2 * π * L + 1),
      div_pos hε (by positivity), fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |mode y - mode x| ≤ 2 * π * L * |y - x| := hmL y hy x hx
      _ ≤ (2 * π * L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (2 * π * L + 1) * (ε / (2 * π * L + 1)) :=
          mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := by field_simp
  set Hd := abelDensity ρinv ρ' mode
  have hHd_cont : ContinuousOn Hd (Icc a P) := by
    have hgc : ContinuousOn (fun u => mode (ρinv u)) (Icc a P) :=
      hmode_cont.comp (hinv_cont.mono hIcc) fun u hu => hmaps u hu
    exact (((continuousOn_id.pow 2).div hqc fun u hu => (hq_pos u hu).ne')).mul hgc
  have hHd_lip := abelDensity_lipschitz (q := q) (ρinv := ρinv) (ρ' := ρ') (g := mode)
    ha0.le (fun _ => rfl) hqmin hq_lo hq_hi hq_lip' hLq hmaps hLi hmG hmL (by positivity)
  have hHd_bd : ∀ u ∈ Icc a P, |Hd u| ≤ P ^ 2 / qmin * (2 * π * G) := by
    intro u hu
    have hqu := hq_pos u hu
    simp only [Hd, abelDensity]
    rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by
      simpa [hqdef] using hqu.le))]
    have hu0 : 0 ≤ u := ha0.le.trans hu.1
    have h1 : u ^ 2 / (ρinv u * ρ' (ρinv u)) ≤ P ^ 2 / qmin := by
      have := hq_lo u hu
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hu0 hu.2 2) hqmin
        (by simpa [hqdef] using this)
    exact mul_le_mul h1 (hmG _ (hmaps u hu)) (abs_nonneg _) (by positivity)
  have hAbel : ∀ p ∈ Ioo a P,
      |∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * Hd u| ≤
        π * (δ / a) := by
    intro p hp
    have hp' : p ∈ Ioo 0 P := ⟨ha0.trans hp.1, hp.2⟩
    have hπ := ((hsimple.exists_angle_inv hR).1 p hp').2
    have hray := fun φ₀ => oneForm_plane_ray_le hR hsimple.cont hρd hρ'c hρ'pos
      hsimple.angle_strictAnti.antitoneOn hr₀ hp hπ he₁ he₂ he₁₂ hA htan hdata φ₀
    have hδ0 : 0 ≤ δ := by
      have := (abs_nonneg _).trans (hray 0)
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hp'.1)
    have hray' := fun φ₀ => (hray φ₀).trans (div_le_div_of_nonneg_left hδ0 ha0 hp.1.le)
    have h1 := plane_mode_radial_abs_le_of_ray hR hsimple.cont hρd hρ'c hρ'pos
      hp' he₁ he₂ he₁₂ hf hray' k isSin
    have h2 := plane_mode_eq_abel (mode := mode) hR hsimple.cont hρd hρ'c hρ'pos hleft hp' k
    simp only at h1 h2
    rw [h2]
    exact h1
  have hb := hvolt Hd (P ^ 2 / qmin * (2 * π * G))
    (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) (π * (δ / a)) η hHd_cont hHd_bd hHd_lip
    hAbel hη.1 (by linarith [hη.2])
  set u := rho n r with hudef
  have hrI : r ∈ Icc 0 R := ⟨hr₀.1.le.trans hr.1, hr.2⟩
  have huI : u ∈ Icc a P := ⟨hm.monotoneOn hr₀I hrI hr.1, hm.monotoneOn hrI hRI hr.2⟩
  have hu0 : 0 < u := ha0.trans_le huI.1
  have hgr : mode r = Hd u * q u / u ^ 2 := by
    simp only [Hd, abelDensity, hudef, hleft r hrI, hqdef]
    have h1 : rho n r ≠ 0 := hu0.ne'
    have h2 : r ≠ 0 := (hr₀.1.trans_le hr.1).ne'
    have h3 := (hρ'pos r hrI).ne'
    field_simp
  have hfac : |q u / u ^ 2| ≤ K := by
    rw [abs_div, abs_of_pos (hq_pos u huI), abs_of_pos (pow_pos hu0 2)]
    exact div_le_div₀ hQmax0.le (hq_hi u huI) (pow_pos ha0 2) (pow_le_pow_left₀ ha0.le huI.1 2)
  have hLH : Mk * (P ^ 2 / qmin * (2 * π * G)) +
      (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) ≤ M * (L + G) := by
    have h1 : P ^ 2 / qmin * m⁻¹ ≤ max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw) :=
      le_max_left _ _
    have h2 : Mk * (P ^ 2 / qmin) + Lw ≤ max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw) :=
      le_max_right _ _
    have hpi := pi_pos
    simp only [M]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π * L),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * π * G)]
  have hb' := hb u huI
  rw [hgr, mul_div_assoc, abs_mul]
  have he : 4 * (π * (δ / a)) * P / (π * η) = 4 * P * (δ / a) / η := by field_simp
  rw [he] at hb'
  have hη0 : 0 ≤ η := hη.1.le
  have hb2 : |Hd u| ≤ (4 * P * (δ / a) / η + M * (L + G) * η) * Ex := hb'.trans (by gcongr)
  calc |Hd u| * |q u / u ^ 2| ≤ ((4 * P * (δ / a) / η + M * (L + G) * η) * Ex) * K :=
        mul_le_mul hb2 hfac (abs_nonneg _) ((abs_nonneg _).trans hb2)
    _ = K * Ex * (4 * P) / a * δ / η + K * Ex * M * (L + G) * η := by
        field_simp

/-- **Hölder-`1/2` per-mode estimate for tangential 1-forms.** Under the hypotheses of
`curved_herglotz_oneForm_mode_stability`, with `S = L + G > 0` and `0 ≤ δ ≤ h₀² S`, the `k`-th
mode of the plane component is at most `C √(δ S)` on `[r₀, R]`, with `C` and `h₀` depending only
on `n`, `R`, `r₀` and `k` (chosen before the plane). -/
theorem curved_herglotz_oneForm_mode_holder {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (k : ℕ) (isSin : Bool) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (A : V → V) (G L δ : ℝ), ContinuousOn A (Metric.closedBall 0 R) →
        (∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (A x) x = 0) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp n r₀ A e₁ e₂ x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp n r₀ A e₁ e₂ x - planeComp n r₀ A e₁ e₂ y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |oneFormXRayIntegral A c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |planeMode (planeComp n r₀ A e₁ e₂) e₁ e₂ k isSin r| ≤
          C * √(δ * (L + G)) := by
  obtain ⟨C₁, C₂, h₀, hC₁, hC₂, hh₀, hmain⟩ :=
    curved_herglotz_oneForm_mode_stability (V := V) hR h hr₀ k isSin
  refine ⟨C₁ + C₂, h₀, by linarith, hh₀, ?_⟩
  intro e₁ e₂ he₁ he₂ he₁₂ A G L δ hA htan hG hL hdata hS hδ hδh r hr
  set S := L + G with hSdef
  have hmain' := hmain e₁ e₂ he₁ he₂ he₁₂ A G L δ hA htan hG hL hdata
  rcases eq_or_lt_of_le hδ with hδ0 | hδ0
  · -- `δ = 0`: let `η → 0`
    subst hδ0
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set η := min h₀ (ε / (C₂ * S + 1)) with hηdef
    have hη0 : 0 < η := lt_min hh₀ (div_pos hε (by positivity))
    have hb := hmain' η ⟨hη0, min_le_left _ _⟩ r hr
    rw [mul_zero, zero_div, zero_add] at hb
    have hηle : η ≤ ε / (C₂ * S + 1) := min_le_right _ _
    have h1 : C₂ * S * η ≤ ε := by
      calc C₂ * S * η ≤ (C₂ * S + 1) * (ε / (C₂ * S + 1)) := by
            apply mul_le_mul (by linarith) hηle hη0.le (by positivity)
        _ = ε := by field_simp
    linarith
  · set η := √(δ / S) with hηdef
    have hη0 : 0 < η := Real.sqrt_pos.2 (div_pos hδ0 hS)
    have hηh : η ≤ h₀ := by
      rw [hηdef, Real.sqrt_le_left hh₀.le, div_le_iff₀ hS]; linarith
    have hb := hmain' η ⟨hη0, hηh⟩ r hr
    have hsq : η ^ 2 = δ / S := Real.sq_sqrt (div_nonneg hδ hS.le)
    have hSη : S * η = √(δ * S) := by
      rw [← Real.sqrt_sq (mul_nonneg hS.le hη0.le), mul_pow, hsq]
      congr 1; field_simp
    have hδη : δ / η = S * η := by
      rw [div_eq_iff hη0.ne', mul_assoc, ← sq, hsq]; field_simp
    have e : C₁ * δ / η + C₂ * S * η = (C₁ + C₂) * √(δ * S) := by
      rw [mul_div_assoc, hδη, mul_assoc C₂, hSη, ← hSη]; ring
    linarith


/-! ## Witness: a rotation field in the homogeneous ball -/

/-- The rotation field `ε (⟨x, e₁⟩ e₂ - ⟨x, e₂⟩ e₁)` of the plane `span {e₁, e₂}`: tangential, with
non-zero curl, so not a gradient. -/
def rotField (ε : ℝ) (e₁ e₂ : V) (x : V) : V := ε • (inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁)

omit [CompleteSpace V] in
theorem rotField_tangential (ε : ℝ) (e₁ e₂ x : V) : inner ℝ (rotField ε e₁ e₂ x) x = 0 := by
  simp only [rotField, inner_smul_left, inner_sub_left, conj_trivial]
  rw [real_inner_comm e₂ x, real_inner_comm e₁ x]; ring

omit [CompleteSpace V] in
theorem rotField_continuous (ε : ℝ) (e₁ e₂ : V) : Continuous (rotField ε e₁ e₂) :=
  continuous_const.smul (((continuous_id.inner continuous_const).smul continuous_const).sub
    ((continuous_id.inner continuous_const).smul continuous_const))

omit [CompleteSpace V] in
theorem norm_rotField_le {ε : ℝ} {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (x : V) :
    ‖rotField ε e₁ e₂ x‖ ≤ 2 * |ε| * ‖x‖ := by
  have h1 : |inner ℝ x e₁| ≤ ‖x‖ := by simpa [he₁] using abs_real_inner_le_norm x e₁
  have h2 : |inner ℝ x e₂| ≤ ‖x‖ := by simpa [he₂] using abs_real_inner_le_norm x e₂
  calc ‖rotField ε e₁ e₂ x‖ = |ε| * ‖inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁‖ := by
        rw [rotField, norm_smul, Real.norm_eq_abs]
    _ ≤ |ε| * (|inner ℝ x e₁| + |inner ℝ x e₂|) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, he₁, he₂, Real.norm_eq_abs, Real.norm_eq_abs]; simp
    _ ≤ 2 * |ε| * ‖x‖ := by nlinarith [abs_nonneg ε]

omit [CompleteSpace V] in
/-- Bessel for two orthonormal vectors. -/
theorem inner_sq_add_inner_sq_le {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (x : V) : inner ℝ x e₁ ^ 2 + inner ℝ x e₂ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h : 0 ≤ ‖x - inner ℝ x e₁ • e₁ - inner ℝ x e₂ • e₂‖ ^ 2 := sq_nonneg _
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁, conj_trivial] at h
  rw [real_inner_comm x e₁, real_inner_comm x e₂] at h
  nlinarith [h]

omit [CompleteSpace V] in
theorem planeComp_rotField {ε r₀ : ℝ} {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (x : V) :
    planeComp (quadIndex 1 0) r₀ (rotField ε e₁ e₂) e₁ e₂ x =
      ε * (inner ℝ x e₁ ^ 2 + inner ℝ x e₂ ^ 2) / max ‖x‖ r₀ ^ 2 := by
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
  simp only [planeComp, planeDen, quadIndex, rotField, inner_smul_left, inner_sub_left,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁,
    conj_trivial]
  ring

omit [CompleteSpace V] in
theorem norm_normalize_sub_le {x y : V} {r₀ : ℝ} (hr₀ : 0 < r₀) (hx : r₀ ≤ ‖x‖) (hy : r₀ ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 / r₀ * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := hr₀.trans_le hx
  have hy0 : 0 < ‖y‖ := hr₀.trans_le hy
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by module
  have h2 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ := by
    have : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| * ‖x‖⁻¹ := by
      rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0)]
      field_simp
    rw [this, mul_comm]
    gcongr
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  calc ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
        rw [e]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), Real.norm_eq_abs]
    _ ≤ 2 * ‖x‖⁻¹ * ‖x - y‖ := by linarith
    _ ≤ 2 / r₀ * ‖x - y‖ := by
        have : ‖x‖⁻¹ ≤ r₀⁻¹ := inv_anti₀ hr₀ hx
        rw [div_eq_mul_inv]; gcongr

omit [CompleteSpace V] in
/-- On the shell the plane component of the rotation field is `ε (⟨u, e₁⟩² + ⟨u, e₂⟩²)` with
`u = x / |x|`: bounded by `|ε|` and `8|ε|/r₀`-Lipschitz. -/
theorem planeComp_rotField_bound_lip {ε r₀ R : ℝ} {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (hr₀ : 0 < r₀) :
    (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      |planeComp (quadIndex 1 0) r₀ (rotField ε e₁ e₂) e₁ e₂ x| ≤ |ε|) ∧
    (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
      |planeComp (quadIndex 1 0) r₀ (rotField ε e₁ e₂) e₁ e₂ x -
        planeComp (quadIndex 1 0) r₀ (rotField ε e₁ e₂) e₁ e₂ y| ≤ 8 * |ε| / r₀ * ‖x - y‖) := by
  have key : ∀ x : V, r₀ ≤ ‖x‖ →
      planeComp (quadIndex 1 0) r₀ (rotField ε e₁ e₂) e₁ e₂ x =
        ε * (inner ℝ (‖x‖⁻¹ • x) e₁ ^ 2 + inner ℝ (‖x‖⁻¹ • x) e₂ ^ 2) := by
    intro x hx
    have hx0 : 0 < ‖x‖ := hr₀.trans_le hx
    rw [planeComp_rotField he₁ he₂ he₁₂, max_eq_left hx, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    field_simp
  refine ⟨fun x hx _ => ?_, fun x y hx _ hy _ => ?_⟩
  · rw [key x hx, abs_mul]
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (hr₀.trans_le hx).ne']
    have hb := inner_sq_add_inner_sq_le he₁ he₂ he₁₂ (‖x‖⁻¹ • x)
    rw [hu] at hb
    rw [abs_of_nonneg (show (0 : ℝ) ≤ inner ℝ (‖x‖⁻¹ • x) e₁ ^ 2 + inner ℝ (‖x‖⁻¹ • x) e₂ ^ 2 by
      positivity)]
    nlinarith [abs_nonneg ε]
  · rw [key x hx, key y hy, ← mul_sub, abs_mul]
    set u := ‖x‖⁻¹ • x; set v := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (hr₀.trans_le hx).ne']
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (hr₀.trans_le hy).ne']
    have huv := norm_normalize_sub_le hr₀ hx hy
    have hs : ‖u + v‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hu, hv]; norm_num)
    have hd : ∀ e : V, ‖e‖ = 1 →
        |inner ℝ u e ^ 2 - inner ℝ v e ^ 2| ≤ 2 * ‖u - v‖ := by
      intro e he
      have e1 : inner ℝ u e ^ 2 - inner ℝ v e ^ 2 = inner ℝ (u - v) e * inner ℝ (u + v) e := by
        rw [inner_sub_left, inner_add_left]; ring
      rw [e1, abs_mul]
      have a1 : |inner ℝ (u - v) e| ≤ ‖u - v‖ := by
        simpa [he] using abs_real_inner_le_norm (u - v) e
      have a2 : |inner ℝ (u + v) e| ≤ 2 := by
        have := abs_real_inner_le_norm (u + v) e; rw [he, mul_one] at this; linarith
      nlinarith [abs_nonneg (inner ℝ (u - v) e), abs_nonneg (inner ℝ (u + v) e),
        norm_nonneg (u - v)]
    have h3 : |(inner ℝ u e₁ ^ 2 + inner ℝ u e₂ ^ 2) - (inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2)| ≤
        4 * ‖u - v‖ := by
      have := abs_add_le (inner ℝ u e₁ ^ 2 - inner ℝ v e₁ ^ 2) (inner ℝ u e₂ ^ 2 - inner ℝ v e₂ ^ 2)
      have e2 : (inner ℝ u e₁ ^ 2 + inner ℝ u e₂ ^ 2) - (inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2) =
          (inner ℝ u e₁ ^ 2 - inner ℝ v e₁ ^ 2) + (inner ℝ u e₂ ^ 2 - inner ℝ v e₂ ^ 2) := by ring
      rw [e2]; linarith [hd e₁ he₁, hd e₂ he₂]
    calc |ε| * |(inner ℝ u e₁ ^ 2 + inner ℝ u e₂ ^ 2) - (inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2)|
        ≤ |ε| * (4 * (2 / r₀ * ‖x - y‖)) := by
          gcongr; exact h3.trans (by linarith)
      _ = 8 * |ε| / r₀ * ‖x - y‖ := by ring

omit [CompleteSpace V] in
/-- In the homogeneous ball the rotation field's 1-form X-ray integral along any
length-minimizing curve between boundary points is at most `4 |ε| R²`. -/
theorem rotField_oneForm_data_le {ε R : ℝ} {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    {x y : V} (hx : x ∈ Metric.sphere (0 : V) R) (hy : y ∈ Metric.sphere (0 : V) R)
    (c : AdmissibleRadialCurve R x y)
    (hmin : radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y) :
    |oneFormXRayIntegral (rotField ε e₁ e₂) c.γ c.γ'| ≤ 4 * |ε| * R ^ 2 := by
  have hxR : ‖x‖ = R := by simpa using hx
  have hyR : ‖y‖ = R := by simpa using hy
  have hR0 : 0 ≤ R := hxR ▸ norm_nonneg x
  have hnn : ∀ r ∈ Icc 0 R, 0 ≤ quadIndex 1 0 r := fun r _ => by simp [quadIndex]
  have hlen : radialLen (quadIndex 1 0) c.γ c.γ' = ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ := by
    simp [radialLen, quadIndex]
  have hseg : radialLen (quadIndex 1 0) (segmentAdmissible (R := R) hxR.le hyR.le).γ
      (segmentAdmissible (R := R) hxR.le hyR.le).γ' = ‖y - x‖ := by
    simp [radialLen, quadIndex, segmentAdmissible]
  have hd : ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ ≤ 2 * R := by
    rw [← hlen, hmin]
    refine (radialBdryDist_le hnn (segmentAdmissible (R := R) hxR.le hyR.le)).trans ?_
    rw [hseg]
    exact (norm_sub_le _ _).trans (by rw [hxR, hyR]; linarith)
  have hint : IntervalIntegrable (fun t => 2 * |ε| * R * ‖c.γ' t‖) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul c.cont_deriv.norm
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖inner ℝ (rotField ε e₁ e₂ (c.γ t)) (c.γ' t)‖ ≤ 2 * |ε| * R * ‖c.γ' t‖ := by
    intro t ht
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    exact (norm_rotField_le he₁ he₂ _).trans (by
      gcongr; exact c.in_ball t ⟨ht.1.le, ht.2⟩)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hb) hint
  rw [intervalIntegral.integral_const_mul] at h1
  rw [oneFormXRayIntegral, ← Real.norm_eq_abs]
  refine h1.trans ?_
  have h2 : 0 ≤ 2 * |ε| * R := by positivity
  calc 2 * |ε| * R * ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ ≤ 2 * |ε| * R * (2 * R) :=
        mul_le_mul_of_nonneg_left hd h2
    _ = 4 * |ε| * R ^ 2 := by ring

omit [CompleteSpace V] in
/-- The rotation field's zero-th angular mode of the plane component is `2πε` on the shell. -/
theorem planeMode_rotField {ε r₀ r : ℝ} {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : inner ℝ e₁ e₂ = 0) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    planeMode (planeComp (quadIndex 1 0) r₀ (rotField ε e₁ e₂) e₁ e₂) e₁ e₂ 0 false r =
      2 * π * ε := by
  have hr0 : 0 < r := hr₀.trans_le hr
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
  have hpt : ∀ φ : ℝ, planeComp (quadIndex 1 0) r₀ (rotField ε e₁ e₂) e₁ e₂
      (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) * Real.cos (((0 : ℕ) : ℝ) * φ) = ε := by
    intro φ
    have hn : ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r := by
      rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, Real.norm_of_nonneg hr0.le,
        mul_one]
    rw [planeComp_rotField he₁ he₂ he₁₂, hn, max_eq_left hr]
    simp only [inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, he₁, he₂, he₁₂,
      he₂₁, conj_trivial, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have := Real.sin_sq_add_cos_sq φ
    field_simp
    linear_combination ε * this
  simp only [planeMode, Bool.false_eq_true, ↓reduceIte]
  rw [intervalIntegral.integral_congr (g := fun _ => ε) fun φ _ => hpt φ]
  simp

/-- **Witness meeting every hypothesis, with a non-zero mode.** In the homogeneous ball of
radius `R` (`n = quadIndex 1 0 ≡ 1`), the rotation field `A = ε (⟨x, e₁⟩ e₂ - ⟨x, e₂⟩ e₁)`,
`ε > 0`, is tangential and continuous, its plane component is bounded by `G = ε` and
`8ε/r₀`-Lipschitz on the shell, and its 1-form X-ray data are at most `δ = 4 ε R²`. So
`curved_herglotz_oneForm_mode_stability` applies, and its zero-th mode is `2πε ≠ 0`: the bound
reads `2πε ≤ C₁ (4εR²)/η + C₂ (8ε/r₀ + ε) η`. -/
theorem rotField_oneForm_mode_example {R r₀ ε : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R)
    (hε : 0 < ε) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0) :
    ∃ C₁ C₂ h₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < h₀ ∧ ∀ η ∈ Ioc 0 h₀, ∀ r ∈ Icc r₀ R,
      planeMode (planeComp (quadIndex 1 0) r₀ (rotField ε e₁ e₂) e₁ e₂) e₁ e₂ 0 false r =
          2 * π * ε ∧
        2 * π * ε ≤ C₁ * (4 * ε * R ^ 2) / η + C₂ * (8 * ε / r₀ + ε) * η := by
  obtain ⟨C₁, C₂, h₀, hC₁, hC₂, hh₀, hmain⟩ := curved_herglotz_oneForm_mode_stability (V := V) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 0) hR one_pos le_rfl) hr₀ 0 false
  obtain ⟨hG, hL⟩ := planeComp_rotField_bound_lip (ε := ε) (R := R) he₁ he₂ he₁₂ hr₀.1
  rw [abs_of_pos hε] at hG hL
  refine ⟨C₁, C₂, h₀, hC₁, hC₂, hh₀, fun η hη r hr =>
    ⟨planeMode_rotField he₁ he₂ he₁₂ hr₀.1 hr.1, ?_⟩⟩
  have h := hmain e₁ e₂ he₁ he₂ he₁₂ (rotField ε e₁ e₂) ε (8 * ε / r₀) (4 * ε * R ^ 2)
    (rotField_continuous ε e₁ e₂).continuousOn (fun x _ => rotField_tangential ε e₁ e₂ x) hG hL
    (fun x hx y hy c hmin => by
      have := rotField_oneForm_data_le (ε := ε) he₁ he₂ hx hy c hmin
      rwa [abs_of_pos hε] at this) η hη r hr
  rw [planeMode_rotField he₁ he₂ he₁₂ hr₀.1 hr.1, abs_of_pos (by positivity)] at h
  exact h

/-! ## Whole-shell stability under an angular Jackson bound on the plane components -/

section WholeShell

open Finset MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D

/-- A simple Herglotz radial index is positive on the shell `[r₀, R]`. -/
theorem n_pos_shell {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R) (h : IsC2SimpleHerglotzRadial n R)
    (hr₀ : r₀ ∈ Ioo 0 R) : ∀ s ∈ Icc r₀ R, 0 < n s := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -⟩ := h.exists_rho_deriv_lip
  obtain ⟨hm, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  intro s hs
  have hs0 : 0 < s := hr₀.1.trans_le hs.1
  have := hm ⟨le_rfl, hR.le⟩ ⟨hs0.le, hs.2⟩ hs0
  rw [rho_zero, rho] at this
  exact pos_of_mul_pos_right this hs0.le

/-- The angular Jackson class (`HasAngularJacksonBound` of D16c) put on the plane components of
a 1-form: on every plane, the plane component of `ω` is within `A (K + 1)^{-σ}` of a
trigonometric polynomial of degree `≤ K` on every circle of the shell. -/
def HasOneFormJacksonBound (n : ℝ → ℝ) (ω : V → V) (A σ r₀ R : ℝ) : Prop :=
  ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → ∀ r ∈ Icc r₀ R, ∀ K : ℕ,
    ∃ a b : ℕ → ℝ, ∀ φ : ℝ, |planeComp n r₀ ω e₁ e₂ (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) -
      ∑ j ∈ range (K + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ))| ≤
        A * ((K : ℝ) + 1) ^ (-σ)

/-- **Per-mode stability for tangential 1-forms, constants explicit in `k`.** As
`curved_herglotz_oneForm_mode_stability`, with constants `B, D ≥ 0`, `h₀ > 0` chosen before the
mode `k` and the plane, and the data bound normalised to `ρ(r₀) δ` (`ρ = r n(r)`): the `k`-th mode
of the plane component is at most `B e^{D k²} (δ/η + (L + G) η)`. -/
theorem curved_herglotz_oneForm_mode_stability_uniform {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ B D h₀ : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 < h₀ ∧ ∀ (k : ℕ) (isSin : Bool),
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (A : V → V) (G L δ : ℝ), ContinuousOn A (Metric.closedBall 0 R) →
        (∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (A x) x = 0) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp n r₀ A e₁ e₂ x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp n r₀ A e₁ e₂ x - planeComp n r₀ A e₁ e₂ y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |oneFormXRayIntegral A c.γ c.γ'| ≤ rho n r₀ * δ) → 0 ≤ δ →
        ∀ η ∈ Ioc 0 h₀, ∀ r ∈ Icc r₀ R,
          |planeMode (planeComp n r₀ A e₁ e₂) e₁ e₂ k isSin r| ≤
            B * Real.exp (D * (k : ℝ) ^ 2) * δ / η +
              B * Real.exp (D * (k : ℝ) ^ 2) * (L + G) * η := by
  have hsimple := h.simple
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ', hρ'lip⟩ := h.exists_rho_deriv_lip
  obtain ⟨hm, m, hm0, hlin⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨ρinv, Lq, hmem, hleft, hinv_mono, hinv_cont, hLq, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hsimple.cont hρd hρ'c hρ'pos hLρ' hρ'lip
  set P := rho n R with hPdef
  set a := rho n r₀ with hadef
  set q : ℝ → ℝ := fun u => ρinv u * ρ' (ρinv u) with hqdef
  have hr₀I : r₀ ∈ Icc 0 R := ⟨hr₀.1.le, hr₀.2.le⟩
  have hRI : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have ha0 : 0 < a := by
    have := hm ⟨le_rfl, hR.le⟩ hr₀I hr₀.1; rwa [rho_zero] at this
  have haP : a < P := hm hr₀I hRI hr₀.2
  have hIcc : Icc a P ⊆ Icc 0 P := Icc_subset_Icc_left ha0.le
  have hmaps : ∀ u ∈ Icc a P, ρinv u ∈ Icc r₀ R := by
    intro u hu
    refine ⟨?_, (hmem u (hIcc hu)).1.2⟩
    rw [← hleft r₀ hr₀I]
    exact hinv_mono.monotoneOn ⟨ha0.le, haP.le⟩ (hIcc hu) hu.1
  have hq_pos : ∀ u ∈ Icc a P, 0 < q u := by
    intro u hu
    have hx := hmem u (hIcc hu)
    have hne : ρinv u ≠ 0 := by
      intro h0; have := hx.2; rw [h0, rho_zero] at this; linarith [hu.1]
    exact mul_pos (lt_of_le_of_ne hx.1.1 (Ne.symm hne)) (hρ'pos _ hx.1)
  have hqc : ContinuousOn q (Icc a P) := hq_cont.mono hIcc
  obtain ⟨umin, humin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, haP.le⟩⟩ hqc
  obtain ⟨umax, humax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, haP.le⟩⟩ hqc
  set qmin := q umin
  set Qmax := q umax
  have hqmin : 0 < qmin := hq_pos umin humin
  have hq_lo : ∀ u ∈ Icc a P, qmin ≤ q u := fun u hu => hmin hu
  have hq_hi : ∀ u ∈ Icc a P, q u ≤ Qmax := fun u hu => hmax hu
  have hLi : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |ρinv u - ρinv v| ≤ m⁻¹ * |u - v| := by
    have key : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, u ≤ v → |ρinv u - ρinv v| ≤ m⁻¹ * |u - v| := by
      intro u hu v hv huv
      have hxu := hmem u (hIcc hu); have hxv := hmem v (hIcc hv)
      have hmono := hinv_mono.monotoneOn (hIcc hu) (hIcc hv) huv
      have hl := hlin _ hxu.1 _ hxv.1 hmono
      rw [hxu.2, hxv.2] at hl
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 huv), le_inv_mul_iff₀ hm0]
      exact hl
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · exact key u hu v hv huv
    · rw [abs_sub_comm, abs_sub_comm u]; exact key v hv u hu hvu
  have hq_lip' : ∀ u ∈ Icc a P, ∀ v ∈ Icc a P, |q u - q v| ≤ Lq * |u - v| :=
    fun u hu v hv => hq_lip u (hIcc hu) v (hIcc hv)
  set Lw := (2 * P * Qmax + P ^ 2 * Lq) / qmin ^ 2
  obtain ⟨A₀, hA₀, hAlip⟩ := abelCosKern_lipschitz_fst_sq ha0 haP.le hLq hqc hq_pos hq_lip'
  set K := Qmax / a ^ 2
  have hQmax0 : 0 < Qmax := hqmin.trans_le (hq_lo umax humax)
  have hK0 : 0 ≤ K := by positivity
  have hP0 : 0 < P := ha0.trans haP
  have hX0 : 0 ≤ P ^ 2 / qmin * m⁻¹ :=
    mul_nonneg (div_nonneg (sq_nonneg _) hqmin.le) (inv_nonneg.2 hm0.le)
  have hY0 : 0 ≤ P ^ 2 / qmin := div_nonneg (sq_nonneg _) hqmin.le
  have hLw0 : 0 ≤ Lw := by positivity
  have hW0 : 0 ≤ P ^ 2 / qmin * m⁻¹ + A₀ * (P ^ 2 / qmin) + Lw := by positivity
  refine ⟨K * Real.exp (P - a) *
      (4 * P + 2 * π * (P ^ 2 / qmin * m⁻¹ + A₀ * (P ^ 2 / qmin) + Lw)),
    A₀ * (P - a) + 1, P - a, by positivity,
    add_nonneg (mul_nonneg hA₀ (by linarith)) zero_le_one, by linarith, ?_⟩
  intro k isSin e₁ e₂ he₁ he₂ he₁₂ A G L δ hA htan hG hL hdata hδ0 η hη r hr
  have hnpos := n_pos_shell hR h hr₀
  set f := planeComp n r₀ A e₁ e₂ with hfdef
  have hf : ContinuousOn f (Metric.closedBall 0 R) :=
    planeComp_continuousOn h.simple.cont hnpos hr₀.1 hr₀.2.le hA
  set Mk : ℝ := (k : ℝ) ^ 2 * A₀ with hMkdef
  have hMk : 0 ≤ Mk := by positivity
  have hvolt := volterra_abel_cos_stability_of_lip k ha0 haP hLq hqc hq_pos hq_lip' hMk (hAlip k)
  set Ex := Real.exp ((Mk + 1) * (P - a))
  set M := 2 * π * max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw)
  have hEx0 : 0 ≤ Ex := (Real.exp_pos _).le
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (le_max_of_le_left hX0)
  have hfinal : 0 ≤ L + G ∧ |planeMode f e₁ e₂ k isSin r| ≤
      K * Ex * (4 * P) * δ / η + K * Ex * M * (L + G) * η := by
    set mode := planeMode f e₁ e₂ k isSin with hmode
    obtain ⟨hmG, hmL⟩ := planeMode_bound_lipschitz k isSin hr₀.1.le he₁ he₂ he₁₂ hf hG hL
    have hG0 : 0 ≤ G := by
      have := hmG r hr
      have h2 : 0 ≤ 2 * π * G := (abs_nonneg _).trans this
      nlinarith [pi_pos]
    have hL0 : 0 ≤ L := by
      have h1 := hmL r₀ ⟨le_rfl, hr₀.2.le⟩ R ⟨hr₀.2.le, le_rfl⟩
      have hpos : 0 < |r₀ - R| := abs_pos.2 (by linarith [hr₀.2])
      by_contra hneg; push Not at hneg
      have : 2 * π * L * |r₀ - R| < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) hpos
      linarith [abs_nonneg (mode r₀ - mode R)]
    refine ⟨add_nonneg hL0 hG0, ?_⟩
    have hmode_cont : ContinuousOn mode (Icc r₀ R) := by
      refine Metric.continuousOn_iff.2 fun x hx ε hε => ⟨ε / (2 * π * L + 1),
        div_pos hε (by positivity), fun y hy hxy => ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      calc |mode y - mode x| ≤ 2 * π * L * |y - x| := hmL y hy x hx
        _ ≤ (2 * π * L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
        _ < (2 * π * L + 1) * (ε / (2 * π * L + 1)) :=
            mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε := by field_simp
    set Hd := abelDensity ρinv ρ' mode
    have hHd_cont : ContinuousOn Hd (Icc a P) := by
      have hgc : ContinuousOn (fun u => mode (ρinv u)) (Icc a P) :=
        hmode_cont.comp (hinv_cont.mono hIcc) fun u hu => hmaps u hu
      exact (((continuousOn_id.pow 2).div hqc fun u hu => (hq_pos u hu).ne')).mul hgc
    have hHd_lip := abelDensity_lipschitz (q := q) (ρinv := ρinv) (ρ' := ρ') (g := mode)
      ha0.le (fun _ => rfl) hqmin hq_lo hq_hi hq_lip' hLq hmaps hLi hmG hmL (by positivity)
    have hHd_bd : ∀ u ∈ Icc a P, |Hd u| ≤ P ^ 2 / qmin * (2 * π * G) := by
      intro u hu
      have hqu := hq_pos u hu
      simp only [Hd, abelDensity]
      rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by
        simpa [hqdef] using hqu.le))]
      have hu0 : 0 ≤ u := ha0.le.trans hu.1
      have h1 : u ^ 2 / (ρinv u * ρ' (ρinv u)) ≤ P ^ 2 / qmin := by
        have := hq_lo u hu
        exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hu0 hu.2 2) hqmin
          (by simpa [hqdef] using this)
      exact mul_le_mul h1 (hmG _ (hmaps u hu)) (abs_nonneg _) (by positivity)
    have hAbel : ∀ p ∈ Ioo a P,
        |∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * Hd u| ≤
          π * δ := by
      intro p hp
      have hp' : p ∈ Ioo 0 P := ⟨ha0.trans hp.1, hp.2⟩
      have hπ := ((hsimple.exists_angle_inv hR).1 p hp').2
      have hray := fun φ₀ => oneForm_plane_ray_le hR hsimple.cont hρd hρ'c hρ'pos
        hsimple.angle_strictAnti.antitoneOn hr₀ hp hπ he₁ he₂ he₁₂ hA htan hdata φ₀
      have hray' := fun φ₀ => (hray φ₀).trans (show rho n r₀ * δ / p ≤ δ by
        rw [div_le_iff₀ hp'.1]; nlinarith [hp.1, hδ0])
      have h1 := plane_mode_radial_abs_le_of_ray hR hsimple.cont hρd hρ'c hρ'pos
        hp' he₁ he₂ he₁₂ hf hray' k isSin
      have h2 := plane_mode_eq_abel (mode := mode) hR hsimple.cont hρd hρ'c hρ'pos hleft hp' k
      simp only at h1 h2
      rw [h2]
      exact h1
    have hb := hvolt Hd (P ^ 2 / qmin * (2 * π * G))
      (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) (π * δ) η hHd_cont hHd_bd hHd_lip
      hAbel hη.1 (by linarith [hη.2])
    set u := rho n r with hudef
    have hrI : r ∈ Icc 0 R := ⟨hr₀.1.le.trans hr.1, hr.2⟩
    have huI : u ∈ Icc a P := ⟨hm.monotoneOn hr₀I hrI hr.1, hm.monotoneOn hrI hRI hr.2⟩
    have hu0 : 0 < u := ha0.trans_le huI.1
    have hgr : mode r = Hd u * q u / u ^ 2 := by
      simp only [Hd, abelDensity, hudef, hleft r hrI, hqdef]
      have h1 : rho n r ≠ 0 := hu0.ne'
      have h2 : r ≠ 0 := (hr₀.1.trans_le hr.1).ne'
      have h3 := (hρ'pos r hrI).ne'
      field_simp
    have hfac : |q u / u ^ 2| ≤ K := by
      rw [abs_div, abs_of_pos (hq_pos u huI), abs_of_pos (pow_pos hu0 2)]
      exact div_le_div₀ hQmax0.le (hq_hi u huI) (pow_pos ha0 2) (pow_le_pow_left₀ ha0.le huI.1 2)
    have hLH : Mk * (P ^ 2 / qmin * (2 * π * G)) +
        (P ^ 2 / qmin * m⁻¹ * (2 * π * L) + 2 * π * G * Lw) ≤ M * (L + G) := by
      have h1 : P ^ 2 / qmin * m⁻¹ ≤ max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw) :=
        le_max_left _ _
      have h2 : Mk * (P ^ 2 / qmin) + Lw ≤ max (P ^ 2 / qmin * m⁻¹) (Mk * (P ^ 2 / qmin) + Lw) :=
        le_max_right _ _
      have hpi := pi_pos
      simp only [M]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π * L),
        mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * π * G)]
    have hb' := hb u huI
    rw [hgr, mul_div_assoc, abs_mul]
    have he : 4 * (π * δ) * P / (π * η) = 4 * P * δ / η := by field_simp
    rw [he] at hb'
    have hη0 : 0 ≤ η := hη.1.le
    have hb2 : |Hd u| ≤ (4 * P * δ / η + M * (L + G) * η) * Ex := hb'.trans (by gcongr)
    calc |Hd u| * |q u / u ^ 2| ≤ ((4 * P * δ / η + M * (L + G) * η) * Ex) * K :=
          mul_le_mul hb2 hfac (abs_nonneg _) ((abs_nonneg _).trans hb2)
      _ = K * Ex * (4 * P) * δ / η + K * Ex * M * (L + G) * η := by
          field_simp
  obtain ⟨hS0, hfin⟩ := hfinal
  obtain ⟨hC1, hC2⟩ := mode_const_le (c := P - a) k hK0 hP0.le hX0 hY0 hLw0 hA₀
  refine hfin.trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hδ0) hη.1.le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hS0) hη.1.le


/-- **Hölder-`1/2` per-mode estimate for tangential 1-forms, constants explicit in `k`.**
With `S = L + G > 0`, data at most `ρ(r₀) δ` and `0 ≤ δ ≤ h₀² S`, the `k`-th mode of the plane
component is at most `2 B e^{D k²} √(δ S)` on `[r₀, R]`, with `B`, `D`, `h₀` chosen before `k` and
the plane. -/
theorem curved_herglotz_oneForm_mode_holder_uniform {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ B D h₀ : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 < h₀ ∧ ∀ (k : ℕ) (isSin : Bool),
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (A : V → V) (G L δ : ℝ), ContinuousOn A (Metric.closedBall 0 R) →
        (∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (A x) x = 0) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp n r₀ A e₁ e₂ x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp n r₀ A e₁ e₂ x - planeComp n r₀ A e₁ e₂ y| ≤ L * ‖x - y‖) →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |oneFormXRayIntegral A c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |planeMode (planeComp n r₀ A e₁ e₂) e₁ e₂ k isSin r| ≤
          2 * B * Real.exp (D * (k : ℝ) ^ 2) * √(δ * (L + G)) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain0⟩ :=
    curved_herglotz_oneForm_mode_stability_uniform (V := V) hR h hr₀
  refine ⟨B, D, h₀, hB, hD, hh₀, ?_⟩
  intro k isSin e₁ e₂ he₁ he₂ he₁₂ A G L δ hA htan hG hL hdata hS hδ hδh r hr
  set C₁ := B * Real.exp (D * (k : ℝ) ^ 2) with hC₁def
  set C₂ := C₁
  have hC₁ : 0 ≤ C₁ := mul_nonneg hB (Real.exp_pos _).le
  have hC₂ : 0 ≤ C₂ := hC₁
  set S := L + G with hSdef
  have hmain' := fun η hη r hr =>
    hmain0 k isSin e₁ e₂ he₁ he₂ he₁₂ A G L δ hA htan hG hL hdata hδ η hη r hr
  have e2 : 2 * B * Real.exp (D * (k : ℝ) ^ 2) = C₁ + C₂ := by rw [hC₁def]; ring
  rw [e2]
  rcases eq_or_lt_of_le hδ with hδ0 | hδ0
  · -- `δ = 0`: let `η → 0`
    subst hδ0
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set η := min h₀ (ε / (C₂ * S + 1)) with hηdef
    have hη0 : 0 < η := lt_min hh₀ (div_pos hε (by positivity))
    have hb := hmain' η ⟨hη0, min_le_left _ _⟩ r hr
    rw [mul_zero, zero_div, zero_add] at hb
    have hηle : η ≤ ε / (C₂ * S + 1) := min_le_right _ _
    have h1 : C₂ * S * η ≤ ε := by
      calc C₂ * S * η ≤ (C₂ * S + 1) * (ε / (C₂ * S + 1)) := by
            apply mul_le_mul (by linarith) hηle hη0.le (by positivity)
        _ = ε := by field_simp
    linarith
  · set η := √(δ / S) with hηdef
    have hη0 : 0 < η := Real.sqrt_pos.2 (div_pos hδ0 hS)
    have hηh : η ≤ h₀ := by
      rw [hηdef, Real.sqrt_le_left hh₀.le, div_le_iff₀ hS]; linarith
    have hb := hmain' η ⟨hη0, hηh⟩ r hr
    have hsq : η ^ 2 = δ / S := Real.sq_sqrt (div_nonneg hδ hS.le)
    have hSη : S * η = √(δ * S) := by
      rw [← Real.sqrt_sq (mul_nonneg hS.le hη0.le), mul_pow, hsq]
      congr 1; field_simp
    have hδη : δ / η = S * η := by
      rw [div_eq_iff hη0.ne', mul_assoc, ← sq, hsq]; field_simp
    have e : C₁ * δ / η + C₂ * S * η = (C₁ + C₂) * √(δ * S) := by
      rw [mul_div_assoc, hδη, mul_assoc C₂, hSη, ← hSη]; ring
    linarith


/-! ## Sources of angular approximation order `σ` -/

/-- **Truncation estimate for tangential 1-forms.** For a simple Herglotz radial medium
and `0 < r₀ < R` there are `C, D ≥ 0`, `h₀ > 0` depending only on `n`, `R`, `r₀` such that every
tangential 1-form `ω` continuous on the ball, whose plane components are bounded by `G` and
`L`-Lipschitz on the shell in every plane, with `HasOneFormJacksonBound n ω A σ r₀ R` and 1-form
X-ray data at most `ρ(r₀) δ` on all minimizing curves (`S = L + G > 0`, `0 ≤ δ ≤ h₀² S`),
satisfies, on every circle of radius `r ∈ [r₀, R]` in every plane and for EVERY cut-off `K`,
`|planeComp n r₀ ω e₁ e₂| ≤ C (K + 1) e^{D K²} √(δ S) + 5 A (K + 1)^{1 - σ}`. -/
theorem curved_herglotz_oneForm_angular_approx_bound {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ C D h₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < h₀ ∧
      ∀ (ω : V → V) (G L A σ δ : ℝ), ContinuousOn ω (Metric.closedBall 0 R) →
        (∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (ω x) x = 0) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp n r₀ ω e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp n r₀ ω e₁ e₂ x - planeComp n r₀ ω e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasOneFormJacksonBound n ω A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ (φ : ℝ) (K : ℕ),
          |planeComp n r₀ ω e₁ e₂ (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤
            C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) +
              5 * A * ((K : ℝ) + 1) ^ (1 - σ) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain⟩ :=
    curved_herglotz_oneForm_mode_holder_uniform (V := V) hR h hr₀
  refine ⟨4 * B / π, D, h₀, by positivity, hD, hh₀, ?_⟩
  intro ω G L A σ δ hωc htan hG hL htail hdata hS hδ hδh e₁ e₂ he₁ he₂ he₁₂ r hr φ K
  have hnpos := n_pos_shell hR h hr₀
  set f := planeComp n r₀ ω e₁ e₂ with hfdef
  have hfc : ContinuousOn f (Metric.closedBall 0 R) :=
    planeComp_continuousOn h.simple.cont hnpos hr₀.1 hr₀.2.le hωc
  obtain ⟨a, b, hab⟩ := htail e₁ e₂ he₁ he₂ he₁₂ r hr K
  have hpi := pi_pos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hrp : 0 < ((K : ℝ) + 1) ^ (-σ) := Real.rpow_pos_of_pos hK1 _
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hab 0)
    exact nonneg_of_mul_nonneg_left this hrp
  have hcont : Continuous fun φ : ℝ => f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) := by
    refine hfc.comp_continuous (by fun_prop) fun φ => ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one, Real.norm_of_nonneg
        (hr₀.1.le.trans hr.1)]
    exact hr.2
  have hb := abs_le_of_trig_approx hcont hab φ
  have hsum : ∑ j ∈ range (K + 1),
      (|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π ≤
        4 * B / π * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) := by
    have hterm : ∀ j ∈ range (K + 1),
        (|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π ≤
          4 * B / π * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) := by
      intro j hj
      have hjK : (j : ℝ) ≤ K := by exact_mod_cast (by have := mem_range.1 hj; omega : j ≤ K)
      have hexp : Real.exp (D * (j : ℝ) ^ 2) ≤ Real.exp (D * (K : ℝ) ^ 2) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg j) hjK 2) hD)
      have h1 := hmain j false e₁ e₂ he₁ he₂ he₁₂ ω G L δ hωc htan (hG e₁ e₂ he₁ he₂ he₁₂)
        (hL e₁ e₂ he₁ he₂ he₁₂) hdata hS hδ hδh r hr
      have h2 := hmain j true e₁ e₂ he₁ he₂ he₁₂ ω G L δ hωc htan (hG e₁ e₂ he₁ he₂ he₁₂)
        (hL e₁ e₂ he₁ he₂ he₁₂) hdata hS hδ hδh r hr
      have hsq := Real.sqrt_nonneg (δ * (L + G))
      have h3 : 2 * B * Real.exp (D * (j : ℝ) ^ 2) * √(δ * (L + G)) ≤
          2 * B * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) := by gcongr
      rw [div_le_iff₀ hpi]
      have e : 4 * B / π * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) * π =
          4 * B * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) := by field_simp
      rw [e]; linarith
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have htl : (4 * (K : ℝ) + 5) * (A * ((K : ℝ) + 1) ^ (-σ)) ≤
      5 * A * ((K : ℝ) + 1) ^ (1 - σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hK1, Real.rpow_one]
    have : (4 * (K : ℝ) + 5) ≤ 5 * ((K : ℝ) + 1) := by
      have := Nat.cast_nonneg (α := ℝ) K; linarith
    have hAr := mul_nonneg hA hrp.le
    nlinarith
  linarith


/-- **Uniform stability for tangential 1-forms, angular order `σ > 1`.** For a simple
Herglotz radial medium, `0 < r₀ < R`, bounds `G`, `L` (`L + G > 0`), a tail constant `A` and
`σ > 1`: for every `ε > 0` there is `δ₀ > 0` such that every tangential 1-form `ω` continuous on
the ball, with plane components bounded by `G` and `L`-Lipschitz on the shell in every plane,
`HasOneFormJacksonBound n ω A σ r₀ R`, and 1-form X-ray data at most `ρ(r₀) δ` with `δ ≤ δ₀` on all
minimizing curves, has every plane component at most `ε` on every circle of radius in `[r₀, R]`.
The result is a uniform modulus `→ 0`; no rate is stated (logarithmic on paper, not
formalized). -/
theorem curved_herglotz_oneForm_angular_approx_stability {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (ω : V → V) (δ : ℝ), ContinuousOn ω (Metric.closedBall 0 R) →
        (∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (ω x) x = 0) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp n r₀ ω e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp n r₀ ω e₁ e₂ x - planeComp n r₀ ω e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasOneFormJacksonBound n ω A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ φ : ℝ,
          |planeComp n r₀ ω e₁ e₂ (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤ ε := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hmain⟩ :=
    curved_herglotz_oneForm_angular_approx_bound (V := V) hR h hr₀
  intro ε hε
  have hlim : Tendsto (fun K : ℕ => ((K : ℝ) + 1) ^ (1 - σ)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (y := σ - 1) (by linarith)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine h1.congr fun K => ?_
    simp only [Function.comp_apply, neg_sub]
  set c := ε / (2 * (5 * |A| + 1)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hc0)).exists
  set M := C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  set t := ε / (2 * (M + 1)) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨min (h₀ ^ 2 * (L + G)) (t ^ 2 / (L + G)), lt_min (by positivity) (by positivity), ?_⟩
  intro ω δ hωc htan hG hL htail hdata hδ hδ₀ e₁ e₂ he₁ he₂ he₁₂ r hr φ
  have hb := hmain ω G L A σ δ hωc htan hG hL htail hdata hS hδ (hδ₀.trans (min_le_left _ _))
    e₁ e₂ he₁ he₂ he₁₂ r hr φ K
  have hsq : √(δ * (L + G)) ≤ t := by
    rw [Real.sqrt_le_left ht0.le]
    have := hδ₀.trans (min_le_right _ _)
    rw [le_div_iff₀ hS] at this
    linarith
  have h1 : M * √(δ * (L + G)) ≤ ε / 2 := by
    calc M * √(δ * (L + G)) ≤ M * t := mul_le_mul_of_nonneg_left hsq hM0
      _ ≤ (M + 1) * t := by nlinarith
      _ = ε / 2 := by rw [ht]; field_simp
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hx0 : 0 ≤ ((K : ℝ) + 1) ^ (1 - σ) := (Real.rpow_pos_of_pos hK1 _).le
  have h2 : 5 * A * ((K : ℝ) + 1) ^ (1 - σ) ≤ ε / 2 := by
    have hA := le_abs_self A
    calc 5 * A * ((K : ℝ) + 1) ^ (1 - σ) ≤ 5 * |A| * ((K : ℝ) + 1) ^ (1 - σ) := by gcongr
      _ ≤ (5 * |A| + 1) * c := by
          have : 5 * |A| * ((K : ℝ) + 1) ^ (1 - σ) ≤ 5 * |A| * c :=
            mul_le_mul_of_nonneg_left hK.le (by positivity)
          nlinarith
      _ = ε / 2 := by rw [hc]; field_simp
  have e : C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) =
      M * √(δ * (L + G)) := by rw [hM]
  linarith

/-- **Whole-shell stability for tangential 1-forms, pointwise.** Under
the hypotheses of `curved_herglotz_oneForm_angular_approx_stability` (with the bounds `G`, `L`
and the Jackson bound holding in every plane), for every `ε > 0` there is `δ₀ > 0` such that
X-ray data at most `ρ(r₀) δ` with `δ ≤ δ₀` forces `‖ω x‖ ≤ ε n(‖x‖)² ‖x‖` at every point of the
shell `r₀ ≤ ‖x‖ ≤ R`. (Apply the circle estimate in the plane spanned by `x` and `ω x`, which are
orthogonal because `ω` is tangential; no finite-dimension assumption is used.) -/
theorem curved_herglotz_oneForm_stability_shell {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (ω : V → V) (δ : ℝ), ContinuousOn ω (Metric.closedBall 0 R) →
        (∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (ω x) x = 0) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp n r₀ ω e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp n r₀ ω e₁ e₂ x - planeComp n r₀ ω e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasOneFormJacksonBound n ω A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → ‖ω x‖ ≤ ε * (n ‖x‖ ^ 2 * ‖x‖) := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    curved_herglotz_oneForm_angular_approx_stability (V := V) hR h hr₀ G L A σ hσ hS ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro ω δ hωc htan hG hL htail hdata hδ hδδ₀ x hx1 hx2
  have hnpos := n_pos_shell hR h hr₀
  have hxpos : 0 < ‖x‖ := hr₀.1.trans_le hx1
  have hx0 : x ≠ 0 := norm_pos_iff.1 hxpos
  by_cases hω0 : ω x = 0
  · rw [hω0, norm_zero]; positivity
  have hωpos : 0 < ‖ω x‖ := norm_pos_iff.2 hω0
  set e₁ : V := ‖x‖⁻¹ • x with he₁def
  set e₂ : V := ‖ω x‖⁻¹ • ω x with he₂def
  have he₁ : ‖e₁‖ = 1 := norm_smul_inv_norm hx0
  have he₂ : ‖e₂‖ = 1 := norm_smul_inv_norm hω0
  have hxω : inner ℝ x (ω x) = 0 := by
    rw [real_inner_comm]; exact htan x (mem_closedBall_zero_iff.2 hx2)
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    rw [he₁def, he₂def, inner_smul_left, inner_smul_right, hxω]; simp
  have hpt : ‖x‖ • (Real.cos 0 • e₁ + Real.sin 0 • e₂) = x := by
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, he₁def, smul_smul,
      mul_inv_cancel₀ hxpos.ne', one_smul]
  have hb := hmain ω δ hωc htan hG hL htail hdata hδ hδδ₀ e₁ e₂ he₁ he₂ he₁₂ ‖x‖
    ⟨hx1, hx2⟩ 0
  rw [hpt] at hb
  have hxe₁ : inner ℝ x e₁ = ‖x‖ := by
    rw [he₁def, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have hxe₂ : inner ℝ x e₂ = 0 := by rw [he₂def, inner_smul_right, hxω, mul_zero]
  have hωe₂ : inner ℝ (ω x) e₂ = ‖ω x‖ := by
    rw [he₂def, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have hden := planeDen_pos hnpos hr₀.1 hr₀.2.le hx2
  have hcomp : planeComp n r₀ ω e₁ e₂ x = ‖x‖ * ‖ω x‖ / (n ‖x‖ ^ 2 * ‖x‖ ^ 2) := by
    rw [planeComp, hxe₁, hxe₂, zero_smul, sub_zero, inner_smul_right, hωe₂, planeDen_eq hx1]
  have hden' : 0 < n ‖x‖ ^ 2 * ‖x‖ ^ 2 := by rw [← planeDen_eq hx1]; exact hden
  rw [hcomp, abs_of_nonneg (by positivity), div_le_iff₀ hden'] at hb
  have hxx : ‖x‖ * ‖ω x‖ ≤ ‖x‖ * (ε * (n ‖x‖ ^ 2 * ‖x‖)) := by nlinarith
  exact le_of_mul_le_mul_left hxx hxpos

/-! ### A witness for the whole-shell headlines -/

omit [CompleteSpace V] in
theorem rotField_sub (ε : ℝ) (a b x y : V) :
    rotField ε a b (x - y) = rotField ε a b x - rotField ε a b y := by
  simp only [rotField, inner_sub_left, sub_smul]; module

omit [CompleteSpace V] in
theorem rotField_smul (ε : ℝ) (a b : V) (c : ℝ) (x : V) :
    rotField ε a b (c • x) = c • rotField ε a b x := by
  simp only [rotField, real_inner_smul_left]; module

omit [CompleteSpace V] in
/-- In the homogeneous ball the plane component of the rotation field of the plane `span {a, b}`,
taken in ANY plane `span {f₁, f₂}`, is `⟨R u, J u⟩` with `u = x / ‖x‖`, `R` the rotation field
and `J = rotField 1 f₁ f₂`. -/
theorem planeComp_rotField_unit {ε r₀ : ℝ} {a b f₁ f₂ x : V} (hr₀ : 0 < r₀) (hx : r₀ ≤ ‖x‖) :
    planeComp (quadIndex 1 0) r₀ (rotField ε a b) f₁ f₂ x =
      inner ℝ (rotField ε a b (‖x‖⁻¹ • x)) (rotField 1 f₁ f₂ (‖x‖⁻¹ • x)) := by
  have hx0 : 0 < ‖x‖ := hr₀.trans_le hx
  rw [rotField_smul, rotField_smul, real_inner_smul_left, real_inner_smul_right, planeComp,
    planeDen_eq hx]
  have hJ : inner ℝ x f₁ • f₂ - inner ℝ x f₂ • f₁ = rotField 1 f₁ f₂ x := by
    simp [rotField]
  rw [hJ]
  simp only [quadIndex]
  field_simp
  ring

omit [CompleteSpace V] in
/-- The plane component of the rotation field in any plane is bounded by `4|ε|` and
`16|ε|/r₀`-Lipschitz on the shell. -/
theorem planeComp_rotField_any_bound_lip {ε r₀ R : ℝ} {a b f₁ f₂ : V} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1) (hr₀ : 0 < r₀) :
    (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      |planeComp (quadIndex 1 0) r₀ (rotField ε a b) f₁ f₂ x| ≤ 4 * |ε|) ∧
    (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
      |planeComp (quadIndex 1 0) r₀ (rotField ε a b) f₁ f₂ x -
        planeComp (quadIndex 1 0) r₀ (rotField ε a b) f₁ f₂ y| ≤ 16 * |ε| / r₀ * ‖x - y‖) := by
  have hunit : ∀ x : V, r₀ ≤ ‖x‖ → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (hr₀.trans_le hx).ne']
  have hR := fun u : V => norm_rotField_le (ε := ε) ha hb u
  have hJ := fun u : V => norm_rotField_le (ε := 1) hf₁ hf₂ u
  rw [abs_one] at hJ
  refine ⟨fun x hx _ => ?_, fun x y hx _ hy _ => ?_⟩
  · rw [planeComp_rotField_unit hr₀ hx]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := hR (‖x‖⁻¹ • x); have h2 := hJ (‖x‖⁻¹ • x)
    rw [hunit x hx] at h1 h2
    have := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    linarith
  · rw [planeComp_rotField_unit hr₀ hx, planeComp_rotField_unit hr₀ hy]
    set u := ‖x‖⁻¹ • x; set v := ‖y‖⁻¹ • y
    have hu := hunit x hx; have hv := hunit y hy
    have huv := norm_normalize_sub_le hr₀ hx hy
    have e : inner ℝ (rotField ε a b u) (rotField 1 f₁ f₂ u) -
        inner ℝ (rotField ε a b v) (rotField 1 f₁ f₂ v) =
        inner ℝ (rotField ε a b (u - v)) (rotField 1 f₁ f₂ u) +
          inner ℝ (rotField ε a b v) (rotField 1 f₁ f₂ (u - v)) := by
      rw [rotField_sub, rotField_sub, inner_sub_left, inner_sub_right]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have t1 := abs_real_inner_le_norm (rotField ε a b (u - v)) (rotField 1 f₁ f₂ u)
    have t2 := abs_real_inner_le_norm (rotField ε a b v) (rotField 1 f₁ f₂ (u - v))
    have k1 := hR (u - v); have k2 := hJ u; have k3 := hR v; have k4 := hJ (u - v)
    rw [hu] at k2; rw [hv] at k3
    have m1 := mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
    have m2 := mul_le_mul k3 k4 (norm_nonneg _) (by positivity)
    have hd : 8 * |ε| * ‖u - v‖ ≤ 16 * |ε| / r₀ * ‖x - y‖ := by
      have := mul_le_mul_of_nonneg_left huv (show 0 ≤ 8 * |ε| by positivity)
      calc 8 * |ε| * ‖u - v‖ ≤ 8 * |ε| * (2 / r₀ * ‖x - y‖) := this
        _ = 16 * |ε| / r₀ * ‖x - y‖ := by ring
    nlinarith

omit [CompleteSpace V] in
/-- On every circle of the shell in any plane `span {f₁, f₂}`, the plane component of the
rotation field of `span {a, b}` is the constant `ε (⟨a, f₁⟩⟨b, f₂⟩ - ⟨a, f₂⟩⟨b, f₁⟩)`. -/
theorem planeComp_rotField_circle {ε r₀ r φ : ℝ} {a b f₁ f₂ : V} (hf₁ : ‖f₁‖ = 1)
    (hf₂ : ‖f₂‖ = 1) (hf₁₂ : inner ℝ f₁ f₂ = 0) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    planeComp (quadIndex 1 0) r₀ (rotField ε a b) f₁ f₂ (r • (Real.cos φ • f₁ + Real.sin φ • f₂)) =
      ε * (inner ℝ a f₁ * inner ℝ b f₂ - inner ℝ a f₂ * inner ℝ b f₁) := by
  have hr0 : 0 < r := hr₀.trans_le hr
  have hn : ‖r • (Real.cos φ • f₁ + Real.sin φ • f₂)‖ = r := by
    rw [norm_smul, norm_cos_smul_add_sin_smul hf₁ hf₂ hf₁₂, Real.norm_of_nonneg hr0.le, mul_one]
  rw [planeComp_rotField_unit hr₀ (by rw [hn]; exact hr), hn, smul_smul, inv_mul_cancel₀ hr0.ne',
    one_smul]
  have hf₂₁ : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, hf₁₂]
  simp only [rotField, inner_smul_left, inner_smul_right, inner_add_left,
    inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hf₁, hf₂, hf₁₂, hf₂₁,
    conj_trivial, real_inner_comm a f₁, real_inner_comm a f₂, real_inner_comm b f₁,
    real_inner_comm b f₂]
  linear_combination (ε * (inner ℝ a f₁ * inner ℝ b f₂ - inner ℝ a f₂ * inner ℝ b f₁)) *
    Real.sin_sq_add_cos_sq φ

omit [CompleteSpace V] in
/-- The rotation field is in the Jackson class with tail constant `0`: its plane components are
constant on every circle of the shell. -/
theorem rotField_hasOneFormJacksonBound {ε r₀ R σ : ℝ} (a b : V) (hr₀ : 0 < r₀) :
    HasOneFormJacksonBound (quadIndex 1 0) (rotField ε a b) 0 σ r₀ R := by
  intro f₁ f₂ hf₁ hf₂ hf₁₂ r hr K
  set c := ε * (inner ℝ a f₁ * inner ℝ b f₂ - inner ℝ a f₂ * inner ℝ b f₁)
  refine ⟨fun j => if j = 0 then c else 0, fun _ => 0, fun φ => ?_⟩
  rw [planeComp_rotField_circle hf₁ hf₂ hf₁₂ hr₀ hr.1, zero_mul]
  have hs : ∑ j ∈ range (K + 1), ((if j = 0 then c else 0) * Real.cos ((j : ℝ) * φ) +
      0 * Real.sin ((j : ℝ) * φ)) = c := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp) (fun j _ hj => by simp [hj])]
    simp
  rw [hs, sub_self, abs_zero]

/-- **Witness for the whole-shell headlines.** In the homogeneous ball (`n ≡ 1`) with
`0 < r₀ < R`, bounds `G = L = 1`, tail constant `A = 0` and `σ = 2`: for every `ε' > 0` there are
the `δ₀ > 0` of `curved_herglotz_oneForm_stability_shell`, an amplitude `ε > 0` and a data level
`δ ≤ δ₀` such that the rotation field `ω = ε (⟨x, a⟩ b - ⟨x, b⟩ a)` meets EVERY hypothesis of
that theorem (continuity, tangential, plane components bounded and Lipschitz in every plane,
the Jackson bound, data at most `ρ(r₀) δ`), is not zero (`‖ω (r₀ a)‖ = ε r₀`), and satisfies its
conclusion `‖ω x‖ ≤ ε' ‖x‖` on the shell. -/
theorem rotField_oneForm_shell_example {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R) {a b : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ∀ ε' > 0, ∃ δ₀ > 0, ∃ ε > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
      ContinuousOn (rotField ε a b) (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (rotField ε a b x) x = 0) ∧
      (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
          |planeComp (quadIndex 1 0) r₀ (rotField ε a b) e₁ e₂ x| ≤ 1) ∧
      (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp (quadIndex 1 0) r₀ (rotField ε a b) e₁ e₂ x -
            planeComp (quadIndex 1 0) r₀ (rotField ε a b) e₁ e₂ y| ≤ 1 * ‖x - y‖) ∧
      HasOneFormJacksonBound (quadIndex 1 0) (rotField ε a b) 0 2 r₀ R ∧
      (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
        ∀ c : AdmissibleRadialCurve R x y,
          radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
          |oneFormXRayIntegral (rotField ε a b) c.γ c.γ'| ≤ rho (quadIndex 1 0) r₀ * δ) ∧
      ‖rotField ε a b (r₀ • a)‖ = ε * r₀ ∧
      ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        ‖rotField ε a b x‖ ≤ ε' * (quadIndex 1 0 ‖x‖ ^ 2 * ‖x‖) := by
  intro ε' hε'
  have hr0 := hr₀.1
  obtain ⟨δ₀, hδ₀, hmain⟩ := curved_herglotz_oneForm_stability_shell (V := V) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 0) hR one_pos le_rfl) hr₀ 1 1 0 2
    (by norm_num) (by norm_num) ε' hε'
  set ε := min (min (1 / 4) (r₀ / 16)) (δ₀ * r₀ / (4 * R ^ 2)) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ r₀ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ δ₀ * r₀ / (4 * R ^ 2) := min_le_right _ _
  set δ := 4 * ε * R ^ 2 / r₀ with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδdef, div_le_iff₀ hr0]
    rw [le_div_iff₀ (by positivity)] at hε3
    linarith
  have hrho : rho (quadIndex 1 0) r₀ * δ = 4 * ε * R ^ 2 := by
    simp only [rho, quadIndex, hδdef]; field_simp; ring
  have hcont := (rotField_continuous ε a b).continuousOn (s := Metric.closedBall (0 : V) R)
  have htan : ∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (rotField ε a b x) x = 0 :=
    fun x _ => rotField_tangential ε a b x
  have hG : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        |planeComp (quadIndex 1 0) r₀ (rotField ε a b) e₁ e₂ x| ≤ 1 := by
    intro e₁ e₂ he₁ he₂ _ x hx1 hx2
    have := (planeComp_rotField_any_bound_lip (ε := ε) (R := R) ha hb he₁ he₂ hr0).1 x hx1 hx2
    rw [abs_of_pos hε] at this; linarith
  have hL : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
        |planeComp (quadIndex 1 0) r₀ (rotField ε a b) e₁ e₂ x -
          planeComp (quadIndex 1 0) r₀ (rotField ε a b) e₁ e₂ y| ≤ 1 * ‖x - y‖ := by
    intro e₁ e₂ he₁ he₂ _ x y hx1 hx2 hy1 hy2
    have := (planeComp_rotField_any_bound_lip (ε := ε) (R := R) ha hb he₁ he₂ hr0).2 x y
      hx1 hx2 hy1 hy2
    rw [abs_of_pos hε] at this
    have h16 : 16 * ε / r₀ ≤ 1 := by rw [div_le_iff₀ hr0]; linarith
    exact this.trans (mul_le_mul_of_nonneg_right h16 (norm_nonneg _))
  have hJk := rotField_hasOneFormJacksonBound (ε := ε) (R := R) (σ := 2) a b hr0
  have hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
        |oneFormXRayIntegral (rotField ε a b) c.γ c.γ'| ≤ rho (quadIndex 1 0) r₀ * δ := by
    intro x hx y hy c hmin
    have := rotField_oneForm_data_le (ε := ε) ha hb hx hy c hmin
    rwa [abs_of_pos hε, ← hrho] at this
  have hnorm : ‖rotField ε a b (r₀ • a)‖ = ε * r₀ := by
    have : rotField ε a b (r₀ • a) = (ε * r₀) • b := by
      simp only [rotField, real_inner_smul_left, real_inner_self_eq_norm_sq, ha, hab]
      module
    rw [this, norm_smul, hb, mul_one, Real.norm_of_nonneg (by positivity)]
  exact ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, hcont, htan, hG, hL, hJk, hdata, hnorm,
    hmain (rotField ε a b) δ hcont htan hG hL hJk hdata hδ hδδ₀⟩

end WholeShell

end MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D
