/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D
public import MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D

/-! # Stability of the curved symmetric 2-tensor X-ray transform on a shell, modulo gauge

(with size hypotheses on the gauge-fixed remainder)

`CurvedHerglotzSymmetric2TensorXRayRigidity3D` (D9, atlas-lean #1483) proves that a `C²`
symmetric 2-tensor `h` on `B_R ⊂ ℝ³` with zero geodesic X-ray data along every minimizing curve
of `g₀ = n(‖x‖)² |dx|²` is a conformal Lie derivative `L_v g₀` with `v = 0` on the sphere. This
file proves the quantitative version on the outer shell `r₀ ≤ ‖x‖ ≤ R`: SMALL data on the
minimizing curves that stay in the shell makes `h` CLOSE to `L_v g₀` there, for D9's own `v`.

## Main results

* `sym2_plane_ray_le_gi`: D9's polar reduction `I₂ h(c) = p² ∫ (h_φφ⁺ + h_φφ⁻)/(r √(ρ² - p²))`
  for a tensor in radial gauge on the shell turns a data bound `ρ(r₀)² δ` into a bound
  `ρ(r₀) δ / p` on the two-branch integrals of the plane component
  `planeComp2 = h(x)(Jx, Jx) / (n⁴ r⁴)` (`J` the rotation in the plane). The data is asked only
  on minimizing curves that stay in the shell and are gauge-invariant (`IsGaugeInvCurve`).
* `curved_herglotz_sym2_mode_stability_uniform` .. `curved_herglotz_sym2_angular_approx_stability`:
  the D16c/D16e whole-shell chain (per-mode Hölder-1/2 rate, then an angular Jackson-type bound
  `HasSym2JacksonBound`) for the plane component, in every plane.
* `abs_sym2_le_of_radial_gauge`: a symmetric form in radial gauge is bounded by its diagonal on
  the tangent plane, so plane components in every plane bound the whole tensor.
* `curved_herglotz_sym2_stability_shell` (B1a): for a symmetric 2-tensor in radial gauge on the
  shell (`T x x w = 0`), continuous there, with plane components bounded, Lipschitz and meeting
  the Jackson-type bound, data at most `ρ(r₀)² δ` gives `|T x u w| ≤ ε n(‖x‖)⁴ ‖x‖²` for unit
  `u, w`, uniformly. Witness `tanMetric_shell_example`: `ε (‖x‖² ⟨u, w⟩ - ⟨x, u⟩⟨x, w⟩)`.
* `curved_herglotz_sym2_shell_gauge_stability_3D` (B1b): for EVERY `C²` symmetric 2-tensor `h`
  on the ball (D9's `IsC2Sym2TensorOnBall`), with D9's gauge potential
  `v = radialGaugePotential n h Dh R` (`C¹` away from 0, `v = 0` on the sphere,
  `h - L_v g₀` in radial gauge): if the X-ray data of `h` is at most `ρ(r₀)² δ` on the minimizing
  curves inside the shell that are gauge-invariant (`IsGaugeInvCurve n n'`) and the remainder
  `h - L_v g₀` meets the size hypotheses, then `|h x u w - (L_v g₀) x u w| ≤ ε n⁴ ‖x‖²` on the
  shell. The data of the remainder equals that of `h` on gauge-invariant curves
  (`sym2_rem_data_le`), which is where D9's gauge invariance of its Clairaut minimizers enters.
* Witnesses for B1b: `tanMetric_shell_gauge_example_3D` (`h = tanMetric ε`, gauge potential `0`,
  `radialGaugePotential_tanMetric`) and `tanLie_shell_gauge_example_3D` with a NON-ZERO gauge:
  `h = tanMetric ε + L_w g₀`, `w(x) = ((‖x‖² - R²)/2) a`, `n ≡ 1`. Its gauge potential is shown
  to be `w` itself through the uniqueness of the flat radial gauge
  (`eq_zero_of_flatLie_radial_eq_zero`), so the remainder is `tanMetric ε` and the data of `h`
  on gauge-invariant curves is that of `tanMetric ε`.

## What it costs, and what it does not claim

The size hypotheses sit on the gauge-fixed remainder `h - L_v g₀`, not on `h`. D9's `v` is
built from radial integrals of `h` AND of `Dh`, and `L_v g₀` involves `Dv`, so the remainder
carries up to two derivatives of `h`: finite bound and Lipschitz constants for its plane
components need roughly `h ∈ C^{2,1}` (one more than D9's `C²`), and for a merely `C²` tensor the
hypotheses may fail, so the theorem then says nothing. The modulus is a uniform ε–δ one with no
rate (logarithmic on paper, not formalized), as in D16c. B1b is stated in `ℝ³` because D9's gauge
is; B1a holds in any real inner product space. This is the linearized (tensor tomography) problem
only; nothing is claimed about nonlinear boundary or lens rigidity.

The analytic statements are known on paper: Sharafutdinov, *Integral geometry of tensor fields*
(1994), for simple manifolds; Sharafutdinov, "Integral geometry of a tensor field on a surface of
revolution", Sib. Math. J. 38 (1997) (2D); Stefanov–Uhlmann, "Stability estimates for the X-ray
transform of tensor fields and boundary rigidity", Duke Math. J. 123 (2004) 445–467, for
s-injective metrics; and, nearest to this shell setting, Stefanov–Uhlmann–Vasy, "Inverting the
local geodesic X-ray transform on tensors", J. Anal. Math. 136 (2018) 151–208 (arXiv 1410.5145),
local stability near a strictly convex boundary under a convex foliation condition (met by the
concentric spheres under the Herglotz condition). This is a Lean formalization of the radial
Herglotz shell case, built on D9 (Carbon, atlas-lean #1483).
`continuousOn_conformalLieDerivCLM_of` copies the proof of D9's private
`continuousOn_conformalLieDerivCLM`. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Denominator `n(r)⁴ r⁴` of the 2-tensor plane component, frozen at `r₀` below the shell. -/
def planeDen2 (n : ℝ → ℝ) (r₀ r : ℝ) : ℝ := n (max r r₀) ^ 4 * max r r₀ ^ 4

/-- The angular-angular component of a symmetric 2-tensor `T` on the plane `span {e₁, e₂}`,
divided by `n(r)⁴ r⁴`: `T x (J x) (J x) / (n(|x|)⁴ |x|⁴)` with `J x = ⟨x, e₁⟩ e₂ - ⟨x, e₂⟩ e₁`
(for `|x| ≥ r₀`). -/
def planeComp2 (n : ℝ → ℝ) (r₀ : ℝ) (T : V → V →L[ℝ] V →L[ℝ] ℝ) (e₁ e₂ : V) (x : V) : ℝ :=
  T x (inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁) (inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁) /
    planeDen2 n r₀ ‖x‖

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem planeDen2_pos {n : ℝ → ℝ} {R r₀ : ℝ} (hpos : ∀ r ∈ Icc r₀ R, 0 < n r) (hr₀ : 0 < r₀)
    (hr₀R : r₀ ≤ R) {r : ℝ} (hr : r ≤ R) : 0 < planeDen2 n r₀ r := by
  have := hpos _ ⟨le_max_right r r₀, max_le hr hr₀R⟩
  have h0 : 0 < max r r₀ := hr₀.trans_le (le_max_right _ _)
  unfold planeDen2
  positivity

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem planeDen2_eq {n : ℝ → ℝ} {r₀ r : ℝ} (hr : r₀ ≤ r) :
    planeDen2 n r₀ r = n r ^ 4 * r ^ 4 := by
  simp [planeDen2, max_eq_left hr]

omit [CompleteSpace V] in
/-- Polar form on a plane: the angular-angular part of `T` at `r u(θ)` is `n(r)⁴ r²` times the
plane component. -/
theorem polar_sym2 {n : ℝ → ℝ} {r₀ r θ : ℝ} {e₁ e₂ : V} {T : V → V →L[ℝ] V →L[ℝ] ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0) (hn : 0 < n r)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    T (r • (Real.cos θ • e₁ + Real.sin θ • e₂)) ((-Real.sin θ) • e₁ + Real.cos θ • e₂)
        ((-Real.sin θ) • e₁ + Real.cos θ • e₂) =
      planeComp2 n r₀ T e₁ e₂ (r • (Real.cos θ • e₁ + Real.sin θ • e₂)) * (n r ^ 4 * r ^ 2) := by
  set u : V := Real.cos θ • e₁ + Real.sin θ • e₂
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
  have hu : ‖u‖ = 1 := norm_cos_smul_add_sin_smul he₁ he₂ he₁₂ θ
  have hr0 : 0 < r := hr₀.trans_le hr
  have hxn : ‖r • u‖ = r := by rw [norm_smul, hu, Real.norm_of_nonneg hr0.le, mul_one]
  have h1 : inner ℝ (r • u) e₁ = r * Real.cos θ := by
    simp only [u, inner_smul_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      he₁, he₂₁, conj_trivial]; ring
  have h2 : inner ℝ (r • u) e₂ = r * Real.sin θ := by
    simp only [u, inner_smul_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      he₂, he₁₂, conj_trivial]; ring
  have hv : inner ℝ (r • u) e₁ • e₂ - inner ℝ (r • u) e₂ • e₁ =
      r • ((-Real.sin θ) • e₁ + Real.cos θ • e₂) := by
    rw [h1, h2]; module
  rw [planeComp2, hv, hxn, planeDen2_eq hr]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp

omit [CompleteSpace V] in
/-- A curve along which the X-ray integral of every conformal Lie derivative `L_v g₀` vanishes
(with `n'` in the role of the radial derivative of `n`), for every `v` that is `C¹` on the closed
shell `r₀ ≤ ‖x‖ ≤ R` (for the given `r₀`) and vanishes on the boundary sphere. D9's canonical
Clairaut minimizers have this property, with `n' = (r ρ' - ρ)/r²`, for every `r₀` below their
turning radius (`exists_minimizing_clairaut_sym2Tensor`). -/
def IsGaugeInvCurve (n n' : ℝ → ℝ) (R r₀ : ℝ) (γ γ' : ℝ → V) : Prop :=
  ∀ (v : V → V) (Dv : V → V →L[ℝ] V),
    ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
    ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
    (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x) →
    (∀ x ∈ Metric.sphere (0 : V) R, v x = 0) →
    sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) γ γ' = 0

/-- **2-tensor plane rays give plane data, gauge-invariant form.** For a symmetric 2-tensor in
radial gauge on the shell (`T x x w = 0`), whose X-ray integrals along every length-minimizing
curve that stays in the shell are at most `ρ(r₀)² δ` whenever the curve is also gauge-invariant
(`IsGaugeInvCurve`), and a ray parameter `p ∈ (ρ(r₀), ρ(R))`, the two-branch radial integrals
of the plane component are at most `ρ(r₀) δ / p` for every rotation `φ₀`: D9's polar reduction
gives `p²` times them, and `ρ(r₀) < p`. -/
theorem sym2_plane_ray_le_gi {n ρ' : ℝ → ℝ} {R r₀ p δ : ℝ} {e₁ e₂ : V}
    {T : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hr₀ : r₀ ∈ Ioo 0 R) (hp : p ∈ Ioo (rho n r₀) (rho n R)) (hπ : rayAngle n R p < π)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hT : ContinuousOn T (Metric.closedBall 0 R))
    (hgauge : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      (∀ u w, T x u w = T x w u) ∧ ∀ w, T x x w = 0)
    (hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
          IsGaugeInvCurve n (fun r => (r * ρ' r - rho n r) / r ^ 2) R r₀ c.γ c.γ' →
        |sym2TensorXRayIntegral n T c.γ c.γ'| ≤ rho n r₀ ^ 2 * δ) (φ₀ : ℝ) :
    |∫ r in Ioo (turn n R p) R,
        (planeComp2 n r₀ T e₁ e₂
            (r • (Real.cos (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
              Real.sin (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂)) +
          planeComp2 n r₀ T e₁ e₂
            (r • (Real.cos (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
              Real.sin (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))| ≤ rho n r₀ * δ / p := by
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
  obtain ⟨c, hmin, hsh, -, hgi, heval⟩ :=
    exists_minimizing_clairaut_sym2Tensor hR hn hρd hρ'c hρ'pos hanti hp' hπ hu₁ hu₂ hu₁₂
  have hsph : ∀ a : ℝ, R • (Real.cos a • u₁ + Real.sin a • u₂) ∈ Metric.sphere (0 : V) R := by
    intro a
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_cos_smul_add_sin_smul hu₁ hu₂ hu₁₂ a,
      Real.norm_of_nonneg hR.le, mul_one]
  have h0 := hdata _ (hsph _) _ (hsph _) c hmin (fun t ht => hrp₀.le.trans (hsh t ht))
    (hgi r₀ hr₀.1 hrp₀)
  rw [heval r₀ hr₀.1 hrp₀ T (hT.mono sdiff_subset) (fun x hx => (hgauge x hx).1)
    (fun x hx => (hgauge x hx).2)] at h0
  have hrot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ =
      Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
    dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]
    simp only [smul_add, smul_smul]; module
  have hrotw : ∀ a : ℝ, (-Real.sin a) • u₁ + Real.cos a • u₂ =
      (-Real.sin (φ₀ + a)) • e₁ + Real.cos (φ₀ + a) • e₂ := fun a => by
    dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]
    simp only [smul_add, smul_smul]; module
  set X := ∫ r in Ioo r_p R,
      (planeComp2 n r₀ T e₁ e₂ (r • (Real.cos (φ₀ + ψ r) • e₁ + Real.sin (φ₀ + ψ r) • e₂)) +
        planeComp2 n r₀ T e₁ e₂ (r • (Real.cos (φ₀ - ψ r) • e₁ + Real.sin (φ₀ - ψ r) • e₂))) *
        (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2)) with hX
  have hcongr : (∫ r in Ioo r_p R,
        r * (T (r • (Real.cos (ψ r) • u₁ + Real.sin (ψ r) • u₂))
              ((-Real.sin (ψ r)) • u₁ + Real.cos (ψ r) • u₂)
              ((-Real.sin (ψ r)) • u₁ + Real.cos (ψ r) • u₂) +
            T (r • (Real.cos (-(ψ r)) • u₁ + Real.sin (-(ψ r)) • u₂))
              ((-Real.sin (-(ψ r))) • u₁ + Real.cos (-(ψ r)) • u₂)
              ((-Real.sin (-(ψ r))) • u₁ + Real.cos (-(ψ r)) • u₂)) /
          (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2))) = X := by
    rw [hX]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hrI : r ∈ Icc r₀ R := ⟨(hrp₀.trans hr.1).le, hr.2.le⟩
    have hr0 : 0 < r := hr₀.1.trans_le hrI.1
    have hρgt : p < rho n r := by
      rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hr0.le, hr.2.le⟩ hr.1
    have hD : 0 < rho n r ^ 2 - p ^ 2 := by nlinarith only [hp0, hρgt]
    have hE : rhoE n R r = rho n r := rhoE_eq ⟨hr0.le, hr.2.le⟩
    have hn0 := hpos r hrI
    rw [hrot, hrot, hrotw, hrotw, ← sub_eq_add_neg,
      polar_sym2 (n := n) he₁ he₂ he₁₂ hn0 hr₀.1 hrI.1,
      polar_sym2 (n := n) he₁ he₂ he₁₂ hn0 hr₀.1 hrI.1, hE]
    have hs : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 hD
    simp only [rho]
    field_simp
  rw [hcongr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < p ^ 2)] at h0
  have hδ : 0 ≤ δ := by
    have := (mul_nonneg (sq_nonneg p) (abs_nonneg X)).trans h0
    exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : (0 : ℝ) < rho n r₀ ^ 2)
  rw [le_div_iff₀ hp0]
  have hX2 : |X| * p ^ 2 ≤ rho n r₀ ^ 2 * δ := by linarith
  have hρp : rho n r₀ * δ * p ≥ rho n r₀ ^ 2 * δ := by
    have := mul_le_mul_of_nonneg_left hp.1.le (mul_nonneg hρ₀.le hδ)
    nlinarith
  nlinarith [abs_nonneg X]


/-- **2-tensor plane rays give plane data.** For a symmetric 2-tensor in radial gauge on the
shell (`T x x w = 0`), whose X-ray integrals along every length-minimizing curve that stays in the
shell are at most `ρ(r₀)² δ`, and a ray parameter `p ∈ (ρ(r₀), ρ(R))`, the two-branch radial
integrals of the plane component are at most `ρ(r₀) δ / p` for every rotation `φ₀`: D9's polar
reduction gives `p²` times them, and `ρ(r₀) < p`. -/
theorem sym2_plane_ray_le {n ρ' : ℝ → ℝ} {R r₀ p δ : ℝ} {e₁ e₂ : V}
    {T : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hr₀ : r₀ ∈ Ioo 0 R) (hp : p ∈ Ioo (rho n r₀) (rho n R)) (hπ : rayAngle n R p < π)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hT : ContinuousOn T (Metric.closedBall 0 R))
    (hgauge : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      (∀ u w, T x u w = T x w u) ∧ ∀ w, T x x w = 0)
    (hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
        |sym2TensorXRayIntegral n T c.γ c.γ'| ≤ rho n r₀ ^ 2 * δ) (φ₀ : ℝ) :
    |∫ r in Ioo (turn n R p) R,
        (planeComp2 n r₀ T e₁ e₂
            (r • (Real.cos (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
              Real.sin (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂)) +
          planeComp2 n r₀ T e₁ e₂
            (r • (Real.cos (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
              Real.sin (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))| ≤ rho n r₀ * δ / p :=
  sym2_plane_ray_le_gi hR hn hρd hρ'c hρ'pos hanti hr₀ hp hπ he₁ he₂ he₁₂ hT hgauge
    (fun x hx y hy c hmin hc _ => hdata x hx y hy c hmin hc) φ₀
omit [CompleteSpace V] in
theorem planeComp2_continuousOn {n : ℝ → ℝ} {R r₀ : ℝ} {e₁ e₂ : V}
    {T : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hn : ContinuousOn n (Icc 0 R)) (hpos : ∀ s ∈ Icc r₀ R, 0 < n s) (hr₀ : 0 < r₀)
    (hr₀R : r₀ ≤ R) (hT : ContinuousOn T (Metric.closedBall 0 R)) :
    ContinuousOn (planeComp2 n r₀ T e₁ e₂) (Metric.closedBall 0 R) := by
  have hmax : ContinuousOn (fun x : V => n (max ‖x‖ r₀)) (Metric.closedBall 0 R) :=
    hn.comp (continuous_norm.max continuous_const).continuousOn fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact ⟨hr₀.le.trans (le_max_right _ _), max_le hx hr₀R⟩
  have hJ : Continuous (fun x : V => inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁) :=
    ((continuous_id.inner continuous_const).smul continuous_const).sub
      ((continuous_id.inner continuous_const).smul continuous_const)
  have hnum : ContinuousOn (fun x : V => T x (inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁)
      (inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁)) (Metric.closedBall 0 R) :=
    (hT.clm_apply hJ.continuousOn).clm_apply hJ.continuousOn
  refine hnum.div ((hmax.pow 4).mul ((continuous_norm.max continuous_const).continuousOn.pow 4))
    fun x hx => (planeDen2_pos hpos hr₀ hr₀R ?_).ne'
  rwa [Metric.mem_closedBall, dist_zero_right] at hx

section WholeShell

open Finset MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D

/-- The angular Jackson class for symmetric 2-tensors: on every plane, the plane component of
`T` is within `A (K + 1)^{-σ}` of a trigonometric polynomial of degree `≤ K` on every circle of
the shell. -/
def HasSym2JacksonBound (n : ℝ → ℝ) (T : V → V →L[ℝ] V →L[ℝ] ℝ) (A σ r₀ R : ℝ) : Prop :=
  ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → ∀ r ∈ Icc r₀ R, ∀ K : ℕ,
    ∃ a b : ℕ → ℝ, ∀ φ : ℝ, |planeComp2 n r₀ T e₁ e₂ (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) -
      ∑ j ∈ range (K + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ))| ≤
        A * ((K : ℝ) + 1) ^ (-σ)

/-- The plane-ray bound that the chain consumes: in every plane and for every ray parameter
`p ∈ (ρ(r₀), ρ(R))` with `rayAngle < π`, the two-branch radial integrals of the plane component
are at most `ρ(r₀) δ / p`. `sym2_plane_ray_le` derives it from X-ray data on the shell. -/
def Sym2PlaneRayBound (n : ℝ → ℝ) (r₀ R δ : ℝ) (T : V → V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
    ∀ p ∈ Ioo (rho n r₀) (rho n R), rayAngle n R p < π → ∀ φ₀ : ℝ,
    |∫ r in Ioo (turn n R p) R,
        (planeComp2 n r₀ T e₁ e₂
            (r • (Real.cos (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
              Real.sin (φ₀ + ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂)) +
          planeComp2 n r₀ T e₁ e₂
            (r • (Real.cos (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₁ +
              Real.sin (φ₀ - ∫ s in (turn n R p)..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))) • e₂))) *
          (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))| ≤ rho n r₀ * δ / p

omit [CompleteSpace V] in
/-- **Per-mode stability for symmetric 2-tensors in radial gauge on the shell, constants
explicit in `k`.** As D16e's `curved_herglotz_oneForm_mode_stability_uniform`, for a symmetric
2-tensor `T` continuous on the ball, symmetric and in radial gauge (`T x x w = 0`) on the shell,
with plane component `planeComp2` bounded by `G` and `L`-Lipschitz, and X-ray data at most
`ρ(r₀)² δ` on the minimizing curves that stay in the shell. -/
theorem curved_herglotz_sym2_mode_stability_uniform {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ B D h₀ : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 < h₀ ∧ ∀ (k : ℕ) (isSin : Bool),
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (T : V → V →L[ℝ] V →L[ℝ] ℝ) (G L δ : ℝ), ContinuousOn T (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp2 n r₀ T e₁ e₂ x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp2 n r₀ T e₁ e₂ x - planeComp2 n r₀ T e₁ e₂ y| ≤ L * ‖x - y‖) →
        Sym2PlaneRayBound n r₀ R δ T → 0 ≤ δ →
        ∀ η ∈ Ioc 0 h₀, ∀ r ∈ Icc r₀ R,
          |planeMode (planeComp2 n r₀ T e₁ e₂) e₁ e₂ k isSin r| ≤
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
  intro k isSin e₁ e₂ he₁ he₂ he₁₂ T G L δ hA hG hL hdata hδ0 η hη r hr
  have hnpos := n_pos_shell hR h hr₀
  set f := planeComp2 n r₀ T e₁ e₂ with hfdef
  have hf : ContinuousOn f (Metric.closedBall 0 R) :=
    planeComp2_continuousOn h.simple.cont hnpos hr₀.1 hr₀.2.le hA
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
      have hray := fun φ₀ => hdata e₁ e₂ he₁ he₂ he₁₂ p hp hπ φ₀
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




omit [CompleteSpace V] in
/-- **Per-mode Hölder-`1/2` stability for 2-tensors in radial gauge, constants explicit in
`k`.** As D16e's `curved_herglotz_oneForm_mode_holder_uniform`, with the hypotheses of
`curved_herglotz_sym2_mode_stability_uniform`. -/
theorem curved_herglotz_sym2_mode_holder_uniform {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ B D h₀ : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ 0 < h₀ ∧ ∀ (k : ℕ) (isSin : Bool),
      ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ (T : V → V →L[ℝ] V →L[ℝ] ℝ) (G L δ : ℝ), ContinuousOn T (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp2 n r₀ T e₁ e₂ x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp2 n r₀ T e₁ e₂ x - planeComp2 n r₀ T e₁ e₂ y| ≤ L * ‖x - y‖) →
        Sym2PlaneRayBound n r₀ R δ T →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |planeMode (planeComp2 n r₀ T e₁ e₂) e₁ e₂ k isSin r| ≤
          2 * B * Real.exp (D * (k : ℝ) ^ 2) * √(δ * (L + G)) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain0⟩ :=
    curved_herglotz_sym2_mode_stability_uniform (V := V) hR h hr₀
  refine ⟨B, D, h₀, hB, hD, hh₀, ?_⟩
  intro k isSin e₁ e₂ he₁ he₂ he₁₂ T G L δ hA hG hL hdata hS hδ hδh r hr
  set C₁ := B * Real.exp (D * (k : ℝ) ^ 2) with hC₁def
  set C₂ := C₁
  have hC₁ : 0 ≤ C₁ := mul_nonneg hB (Real.exp_pos _).le
  have hC₂ : 0 ≤ C₂ := hC₁
  set S := L + G with hSdef
  have hmain' := fun η hη r hr =>
    hmain0 k isSin e₁ e₂ he₁ he₂ he₁₂ T G L δ hA hG hL hdata hδ η hη r hr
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




omit [CompleteSpace V] in
/-- **Truncation estimate for 2-tensors in radial gauge.** As D16e's
`curved_herglotz_oneForm_angular_approx_bound`: for every cut-off `K`, on every circle of the
shell in every plane, `|planeComp2| ≤ C (K + 1) e^{D K²} √(δ S) + 5 A (K + 1)^{1 - σ}`. -/
theorem curved_herglotz_sym2_angular_approx_bound {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) :
    ∃ C D h₀ : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 < h₀ ∧
      ∀ (T : V → V →L[ℝ] V →L[ℝ] ℝ) (G L A σ δ : ℝ), ContinuousOn T (Metric.closedBall 0 R) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp2 n r₀ T e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp2 n r₀ T e₁ e₂ x - planeComp2 n r₀ T e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasSym2JacksonBound n T A σ r₀ R →
        Sym2PlaneRayBound n r₀ R δ T →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ (φ : ℝ) (K : ℕ),
          |planeComp2 n r₀ T e₁ e₂ (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤
            C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) +
              5 * A * ((K : ℝ) + 1) ^ (1 - σ) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain⟩ :=
    curved_herglotz_sym2_mode_holder_uniform (V := V) hR h hr₀
  refine ⟨4 * B / π, D, h₀, by positivity, hD, hh₀, ?_⟩
  intro T G L A σ δ hωc hG hL htail hdata hS hδ hδh e₁ e₂ he₁ he₂ he₁₂ r hr φ K
  have hnpos := n_pos_shell hR h hr₀
  set f := planeComp2 n r₀ T e₁ e₂ with hfdef
  have hfc : ContinuousOn f (Metric.closedBall 0 R) :=
    planeComp2_continuousOn h.simple.cont hnpos hr₀.1 hr₀.2.le hωc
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
      have h1 := hmain j false e₁ e₂ he₁ he₂ he₁₂ T G L δ hωc (hG e₁ e₂ he₁ he₂ he₁₂)
        (hL e₁ e₂ he₁ he₂ he₁₂) hdata hS hδ hδh r hr
      have h2 := hmain j true e₁ e₂ he₁ he₂ he₁₂ T G L δ hωc (hG e₁ e₂ he₁ he₂ he₁₂)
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




omit [CompleteSpace V] in
/-- **Uniform stability of the plane components of 2-tensors in radial gauge.** For every
`ε > 0` there is `δ₀ > 0` such that every symmetric 2-tensor in radial gauge on the shell, with
plane components bounded by `G`, `L`-Lipschitz and of Jackson class `(A, σ)` (`σ > 1`) in every
plane, and data at most `ρ(r₀)² δ` (`δ ≤ δ₀`) on the minimizing curves in the shell, has
`|planeComp2| ≤ ε` on every circle of the shell in every plane. -/
theorem curved_herglotz_sym2_angular_approx_stability {n : ℝ → ℝ} {R r₀ : ℝ}
    (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (T : V → V →L[ℝ] V →L[ℝ] ℝ) (δ : ℝ),
        ContinuousOn T (Metric.closedBall 0 R) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp2 n r₀ T e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp2 n r₀ T e₁ e₂ x - planeComp2 n r₀ T e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasSym2JacksonBound n T A σ r₀ R →
        Sym2PlaneRayBound n r₀ R δ T →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ φ : ℝ,
          |planeComp2 n r₀ T e₁ e₂ (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤ ε := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hmain⟩ :=
    curved_herglotz_sym2_angular_approx_bound (V := V) hR h hr₀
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
  intro T δ hωc hG hL htail hdata hδ hδ₀ e₁ e₂ he₁ he₂ he₁₂ r hr φ
  have hb := hmain T G L A σ δ hωc hG hL htail hdata hS hδ (hδ₀.trans (min_le_left _ _))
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



omit [CompleteSpace V] in
/-- **Quantitative polarization in radial gauge.** A symmetric bilinear form `B` with
`B x · = 0` whose diagonal on unit vectors orthogonal to `x` is at most `M ≥ 0` is at most `M`
on every pair of unit vectors. -/
theorem abs_sym2_le_of_radial_gauge {x : V} (hx : x ≠ 0) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ u w, B u w = B w u) (hrad : ∀ w, B x w = 0) {M : ℝ} (hM : 0 ≤ M)
    (htan : ∀ w, inner ℝ x w = 0 → ‖w‖ = 1 → |B w w| ≤ M) {u v : V} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : |B u v| ≤ M := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnx2 : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hsc : ∀ w, inner ℝ x w = 0 → |B w w| ≤ M * ‖w‖ ^ 2 := by
    intro w hw
    rcases eq_or_ne w 0 with h0 | h0
    · simp [h0]
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
    have hu' : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw0.le), inv_mul_cancel₀ hw0.ne']
    have h1 := htan (‖w‖⁻¹ • w) (by rw [inner_smul_right, hw, mul_zero]) hu'
    have he : B w w = ‖w‖ ^ 2 * B (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp
    rw [he, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖w‖]
  let p : V → V := fun y => y - (inner ℝ y x / ‖x‖ ^ 2) • x
  have hp : ∀ y, inner ℝ x (p y) = 0 := fun y => by
    simp only [p]
    rw [inner_sub_right, inner_smul_right, hnx2, real_inner_comm]
    field_simp; ring
  have hpn : ∀ y, ‖y‖ = 1 → ‖p y‖ ^ 2 ≤ 1 := fun y hy => by
    have hdec : y = p y + (inner ℝ y x / ‖x‖ ^ 2) • x := by simp only [p]; abel
    have h2 : ‖y‖ ^ 2 = ‖p y‖ ^ 2 + ‖(inner ℝ y x / ‖x‖ ^ 2) • x‖ ^ 2 := by
      conv_lhs => rw [hdec]
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm x (p y), hp, mul_zero, mul_zero,
        add_zero]
    rw [hy] at h2
    nlinarith [sq_nonneg ‖(inner ℝ y x / ‖x‖ ^ 2) • x‖]
  have hBp : B u v = B (p u) (p v) := by
    simp only [p, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hrad, hsym _ x]
    ring
  clear_value p
  have hpol : 4 * B (p u) (p v) =
      B (p u + p v) (p u + p v) - B (p u - p v) (p u - p v) := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsym (p v) (p u)]
    ring
  have hA := hsc (p u + p v) (by rw [inner_add_right, hp, hp, add_zero])
  have hS := hsc (p u - p v) (by rw [inner_sub_right, hp, hp, sub_zero])
  have hpar : ‖p u + p v‖ ^ 2 + ‖p u - p v‖ ^ 2 = 2 * (‖p u‖ ^ 2 + ‖p v‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h1 := hpn u hu; have h2 := hpn v hv
  have hfour : |4 * B (p u) (p v)| ≤ 4 * M := by
    rw [hpol]
    refine (abs_sub _ _).trans ?_
    nlinarith
  rw [hBp]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hfour
  linarith

omit [CompleteSpace V] in
/-- **Stability on the shell for symmetric 2-tensors in radial gauge.** For a simple Herglotz
radial medium, `0 < r₀ < R`, bounds `G`, `L` (`L + G > 0`), a tail constant `A` and `σ > 1`: for
every `ε > 0` there is `δ₀ > 0` such that every symmetric 2-tensor `T` continuous on the ball,
in radial gauge on the shell (`T x x w = 0`), with plane components bounded by `G`,
`L`-Lipschitz and of Jackson class `(A, σ)` in every plane, and X-ray data at most `ρ(r₀)² δ`
(`δ ≤ δ₀`) on the length-minimizing curves that stay in the shell, satisfies
`|T x u w| ≤ ε n(‖x‖)⁴ ‖x‖²` for all unit `u`, `w` on the shell. -/
theorem curved_herglotz_sym2_stability_shell_of_rays {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (T : V → V →L[ℝ] V →L[ℝ] ℝ) (δ : ℝ),
        ContinuousOn T (Metric.closedBall 0 R) →
        (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
          (∀ u w, T x u w = T x w u) ∧ ∀ w, T x x w = 0) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp2 n r₀ T e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp2 n r₀ T e₁ e₂ x - planeComp2 n r₀ T e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasSym2JacksonBound n T A σ r₀ R →
        Sym2PlaneRayBound n r₀ R δ T →
        0 ≤ δ → δ ≤ δ₀ → ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → ∀ u w : V, ‖u‖ = 1 → ‖w‖ = 1 →
          |T x u w| ≤ ε * (n ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    curved_herglotz_sym2_angular_approx_stability (V := V) hR h hr₀ G L A σ hσ hS ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro T δ hTc hgauge hG hL htail hdata hδ hδδ₀ x hx1 hx2 u w hu hw
  have hnpos := n_pos_shell hR h hr₀
  have hx0 : 0 < ‖x‖ := hr₀.1.trans_le hx1
  have hxne : x ≠ 0 := norm_pos_iff.1 hx0
  have hxS : x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
    ⟨mem_closedBall_zero_iff.2 hx2, fun hb => by rw [mem_ball_zero_iff] at hb; linarith⟩
  obtain ⟨hsym, hrad⟩ := hgauge x hxS
  have hn0 := hnpos ‖x‖ ⟨hx1, hx2⟩
  refine abs_sym2_le_of_radial_gauge hxne (T x) hsym hrad (by positivity) (fun v hv hv1 => ?_)
    hu hw
  set e₁ : V := ‖x‖⁻¹ • x
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), inv_mul_cancel₀ hx0.ne']
  have he₁₂ : inner ℝ e₁ v = 0 := by rw [inner_smul_left, hv, mul_zero]
  have hb := hmain T δ hTc hG hL htail hdata hδ hδδ₀ e₁ v he₁ hv1 he₁₂ ‖x‖ ⟨hx1, hx2⟩ 0
  have hpol := polar_sym2 (n := n) (r₀ := r₀) (θ := 0) (T := T) he₁ hv1 he₁₂ hn0 hr₀.1 hx1
  have hpt : ‖x‖ • (Real.cos 0 • e₁ + Real.sin 0 • v) = x := by
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, e₁, smul_smul,
      mul_inv_cancel₀ hx0.ne', one_mul]
  have hw' : (-Real.sin 0) • e₁ + Real.cos 0 • v = v := by simp
  rw [hpt, hw'] at hpol
  rw [hpt] at hb
  rw [hpol, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n ‖x‖ ^ 4 * ‖x‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-! ### Extension from the shell into the ball and the shell-data headline -/

/-- Extension of a 2-tensor field given on the shell into the ball, as `shellExt` for 1-forms:
`T` on the shell, radially frozen and ramped to `0` near the centre inside. -/
noncomputable def shellExt2 (r₀ : ℝ) (T : V → V →L[ℝ] V →L[ℝ] ℝ) (x : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  shellRamp r₀ ‖x‖ • T ((max ‖x‖ r₀ / ‖x‖) • x)

omit [CompleteSpace V] in
theorem shellExt2_eq {r₀ : ℝ} {T : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V} (hr₀ : 0 < r₀)
    (hx : r₀ ≤ ‖x‖) : shellExt2 r₀ T x = T x := by
  have hx0 : 0 < ‖x‖ := hr₀.trans_le hx
  have h1 : shellRamp r₀ ‖x‖ = 1 := by
    have : 1 ≤ 2 * ‖x‖ / r₀ - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hr₀]; linarith
    simp [shellRamp, min_eq_left this]
  rw [shellExt2, h1, max_eq_left hx, div_self hx0.ne', one_smul, one_smul]

omit [CompleteSpace V] in
theorem continuousOn_shellExt2 {r₀ R : ℝ} {T : V → V →L[ℝ] V →L[ℝ] ℝ} (hr₀ : 0 < r₀)
    (hr₀R : r₀ ≤ R) (hT : ContinuousOn T {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R}) :
    ContinuousOn (shellExt2 r₀ T) (Metric.closedBall 0 R) := by
  intro x hx
  rcases lt_or_ge ‖x‖ (r₀ / 2) with hsm | hbig
  · refine (continuousAt_const (y := (0 : V →L[ℝ] V →L[ℝ] ℝ))).congr ?_ |>.continuousWithinAt
    have hev : ∀ᶠ y in 𝓝 x, ‖y‖ < r₀ / 2 :=
      (continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hsm
    filter_upwards [hev] with y hy
    have : shellRamp r₀ ‖y‖ = 0 := by
      have : 2 * ‖y‖ / r₀ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hr₀]; linarith
      simp only [shellRamp]
      exact max_eq_left ((min_le_right _ _).trans this)
    ext u w
    simp [shellExt2, this]
  · have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
    have hne : {y : V | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx0
    rw [← continuousWithinAt_inter hne]
    have hramp : Continuous fun y : V => shellRamp r₀ ‖y‖ :=
      continuous_const.max (continuous_const.min
        (((continuous_const.mul continuous_norm).div_const r₀).sub continuous_const))
    have hm : ContinuousAt (fun y : V => (max ‖y‖ r₀ / ‖y‖) • y) x :=
      ((continuous_norm.max continuous_const).continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 hx0)).smul continuousAt_id
    have hmaps : MapsTo (fun y : V => (max ‖y‖ r₀ / ‖y‖) • y)
        (Metric.closedBall 0 R ∩ {y : V | y ≠ 0}) {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R} := by
      rintro y ⟨hyB, hy0⟩
      have hy : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hn : ‖(max ‖y‖ r₀ / ‖y‖) • y‖ = max ‖y‖ r₀ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_of_le_right hr₀.le) hy.le)]
        field_simp
      rw [mem_closedBall_zero_iff] at hyB
      simp only [Set.mem_ofPred_eq, hn]
      exact ⟨le_max_right _ _, max_le hyB hr₀R⟩
    have hTx := hT _ (hmaps ⟨hx, hx0⟩)
    have hc := ContinuousWithinAt.comp (g := T) (f := fun y : V => (max ‖y‖ r₀ / ‖y‖) • y) hTx
      hm.continuousWithinAt hmaps
    exact hramp.continuousAt.continuousWithinAt.smul hc

omit [CompleteSpace V] in
theorem planeComp2_shellExt2 {n : ℝ → ℝ} {r₀ : ℝ} {T : V → V →L[ℝ] V →L[ℝ] ℝ} {e₁ e₂ x : V}
    (hr₀ : 0 < r₀) (hx : r₀ ≤ ‖x‖) :
    planeComp2 n r₀ (shellExt2 r₀ T) e₁ e₂ x = planeComp2 n r₀ T e₁ e₂ x := by
  simp only [planeComp2, shellExt2_eq hr₀ hx]

omit [CompleteSpace V] in
theorem sym2TensorXRayIntegral_shellExt2 {n : ℝ → ℝ} {R r₀ : ℝ} {T : V → V →L[ℝ] V →L[ℝ] ℝ}
    {x y : V} (hr₀ : 0 < r₀) (c : AdmissibleRadialCurve R x y)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) :
    sym2TensorXRayIntegral n (shellExt2 r₀ T) c.γ c.γ' = sym2TensorXRayIntegral n T c.γ c.γ' := by
  unfold sym2TensorXRayIntegral
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [shellExt2_eq hr₀ (hc t ht)]

/-- **Radial-gauge 2-tensor shell stability, gauge-invariant data form.** As
`curved_herglotz_sym2_stability_shell`, with the data bound asked only on minimizing curves that
stay in the shell AND are gauge-invariant
(`IsGaugeInvCurve`, with `n'` written through the given `ρ'`). This is the
form the gauge-fixed theorem uses. -/
theorem curved_herglotz_sym2_stability_shell_gi {n ρ' : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ) (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (T : V → V →L[ℝ] V →L[ℝ] ℝ) (δ : ℝ),
        ContinuousOn T {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R} →
        (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
          (∀ u w, T x u w = T x w u) ∧ ∀ w, T x x w = 0) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp2 n r₀ T e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp2 n r₀ T e₁ e₂ x - planeComp2 n r₀ T e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasSym2JacksonBound n T A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
              IsGaugeInvCurve n (fun r => (r * ρ' r - rho n r) / r ^ 2) R r₀ c.γ c.γ' →
            |sym2TensorXRayIntegral n T c.γ c.γ'| ≤ rho n r₀ ^ 2 * δ) →
        0 ≤ δ → δ ≤ δ₀ → ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → ∀ u w : V, ‖u‖ = 1 → ‖w‖ = 1 →
          |T x u w| ≤ ε * (n ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    curved_herglotz_sym2_stability_shell_of_rays (V := V) hR h hr₀ G L A σ hσ hS ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro T δ hTc hgauge hG hL htail hdata hδ hδδ₀ x hx1 hx2 u w hu hw
  have hr0 := hr₀.1
  set T' := shellExt2 r₀ T
  have hT'c : ContinuousOn T' (Metric.closedBall 0 R) := continuousOn_shellExt2 hr0 hr₀.2.le hTc
  have hshell : ∀ y ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, r₀ ≤ ‖y‖ := fun y hy => by
    have := hy.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
  have hgauge' : ∀ y ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      (∀ u w, T' y u w = T' y w u) ∧ ∀ w, T' y y w = 0 := fun y hy => by
    simp only [T', shellExt2_eq hr0 (hshell y hy)]; exact hgauge y hy
  have hpc : ∀ e₁ e₂ (y : V), r₀ ≤ ‖y‖ →
      planeComp2 n r₀ T' e₁ e₂ y = planeComp2 n r₀ T e₁ e₂ y :=
    fun e₁ e₂ y hy => planeComp2_shellExt2 hr0 hy
  have hG' : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ y : V, r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |planeComp2 n r₀ T' e₁ e₂ y| ≤ G :=
    fun e₁ e₂ h1 h2 h3 y hy1 hy2 => by rw [hpc e₁ e₂ y hy1]; exact hG e₁ e₂ h1 h2 h3 y hy1 hy2
  have hL' : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ y z : V, r₀ ≤ ‖y‖ → ‖y‖ ≤ R → r₀ ≤ ‖z‖ → ‖z‖ ≤ R →
        |planeComp2 n r₀ T' e₁ e₂ y - planeComp2 n r₀ T' e₁ e₂ z| ≤ L * ‖y - z‖ :=
    fun e₁ e₂ h1 h2 h3 y z hy1 hy2 hz1 hz2 => by
      rw [hpc e₁ e₂ y hy1, hpc e₁ e₂ z hz1]; exact hL e₁ e₂ h1 h2 h3 y z hy1 hy2 hz1 hz2
  have htail' : HasSym2JacksonBound n T' A σ r₀ R := by
    intro e₁ e₂ he₁ he₂ he₁₂ r hr K
    obtain ⟨a, b, hab⟩ := htail e₁ e₂ he₁ he₂ he₁₂ r hr K
    refine ⟨a, b, fun φ => ?_⟩
    have hn : ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r := by
      rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
        Real.norm_of_nonneg (hr0.le.trans hr.1)]
    rw [hpc e₁ e₂ _ (by rw [hn]; exact hr.1)]; exact hab φ
  have hdata' : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
          IsGaugeInvCurve n (fun r => (r * ρ' r - rho n r) / r ^ 2) R r₀ c.γ c.γ' →
        |sym2TensorXRayIntegral n T' c.γ c.γ'| ≤ rho n r₀ ^ 2 * δ :=
    fun x hx y hy c hmin hc hgi => by
      rw [sym2TensorXRayIntegral_shellExt2 hr0 c hc]; exact hdata x hx y hy c hmin hc hgi
  have hray : Sym2PlaneRayBound n r₀ R δ T' := fun e₁ e₂ he₁ he₂ he₁₂ p hp hπ φ₀ =>
    sym2_plane_ray_le_gi hR h.simple.cont hρd hρ'c hρ'pos h.simple.angle_strictAnti.antitoneOn
      hr₀ hp hπ he₁ he₂ he₁₂ hT'c hgauge' hdata' φ₀
  have := hmain T' δ hT'c hgauge' hG' hL' htail' hray hδ hδδ₀ x hx1 hx2 u w hu hw
  rwa [show T' x = T x from shellExt2_eq hr0 hx1] at this

/-- **Stability on the shell for symmetric 2-tensors in radial gauge (B1a).** For a simple
Herglotz radial medium, `0 < r₀ < R`, bounds `G`, `L` (`L + G > 0`), a tail constant `A` and
`σ > 1`: for every `ε > 0` there is `δ₀ > 0` such that every symmetric 2-tensor `T` continuous
on the shell `r₀ ≤ ‖x‖ ≤ R`, symmetric and in radial gauge there (`T x x w = 0`), with plane
components (`planeComp2`, the angular-angular component over `n⁴ r⁴`) bounded by `G`,
`L`-Lipschitz and of Jackson class `(A, σ)` in every plane, and X-ray data
`I₂ T = ∫ T(γ)(γ', γ') / (n |γ'|)` at most `ρ(r₀)² δ` (`δ ≤ δ₀`) on the length-minimizing curves
that stay in the shell, satisfies `|T x u w| ≤ ε n(‖x‖)⁴ ‖x‖²` for unit `u`, `w` on the shell.
Nothing is assumed or claimed inside `r₀`. -/
theorem curved_herglotz_sym2_stability_shell {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (T : V → V →L[ℝ] V →L[ℝ] ℝ) (δ : ℝ),
        ContinuousOn T {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R} →
        (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
          (∀ u w, T x u w = T x w u) ∧ ∀ w, T x x w = 0) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp2 n r₀ T e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp2 n r₀ T e₁ e₂ x - planeComp2 n r₀ T e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasSym2JacksonBound n T A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
            |sym2TensorXRayIntegral n T c.γ c.γ'| ≤ rho n r₀ ^ 2 * δ) →
        0 ≤ δ → δ ≤ δ₀ → ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → ∀ u w : V, ‖u‖ = 1 → ‖w‖ = 1 →
          |T x u w| ≤ ε * (n ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  intro ε hε
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := h.exists_rho_deriv_lip
  obtain ⟨δ₀, hδ₀, hmain⟩ := curved_herglotz_sym2_stability_shell_gi (V := V) hR h hρd hρ'c
    hρ'pos hr₀ G L A σ hσ hS ε hε
  exact ⟨δ₀, hδ₀, fun T δ hTc hgauge hG hL htail hdata => hmain T δ hTc hgauge hG hL htail
    fun x hx y hy c hmin hc _ => hdata x hx y hy c hmin hc⟩

/-! ### Witness for the radial-gauge headline -/

/-- The Euclidean inner product as a real bilinear map. -/
noncomputable def innerBil : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ (E := V)

omit [CompleteSpace V] in
theorem innerBil_apply (u w : V) : innerBil u w = inner ℝ u w := innerSL_apply_apply ℝ u w

set_option synthInstance.maxHeartbeats 400000 in
-- instance search on the bilinear-form space `V →L[ℝ] V →L[ℝ] ℝ` exceeds the default limit
/-- The tangential part of the Euclidean metric, scaled: `ε (‖x‖² ⟨u, w⟩ - ⟨x, u⟩⟨x, w⟩)`. It is
symmetric and in radial gauge, and in the homogeneous ball its plane components are the constant
`ε` on every circle in every plane. -/
noncomputable def tanMetric (ε : ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ε • (‖x‖ ^ 2 • innerBil + (-1 : ℝ) • ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) innerBil
    (ContinuousLinearMap.smulRightL ℝ V V (innerBil x) x))

set_option synthInstance.maxHeartbeats 400000 in
-- instance search on the bilinear-form space `V →L[ℝ] V →L[ℝ] ℝ` exceeds the default limit
omit [CompleteSpace V] in
theorem tanMetric_apply (ε : ℝ) (x u w : V) :
    tanMetric ε x u w = ε * (‖x‖ ^ 2 * inner ℝ u w - inner ℝ x u * inner ℝ x w) := by
  simp only [tanMetric, smul_apply, add_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply, innerBil_apply,
    smul_eq_mul, map_smul]
  ring

set_option synthInstance.maxHeartbeats 400000 in
-- instance search on the bilinear-form space `V →L[ℝ] V →L[ℝ] ℝ` exceeds the default limit
omit [CompleteSpace V] in
theorem continuous_tanMetric (ε : ℝ) : Continuous (tanMetric ε : V → V →L[ℝ] V →L[ℝ] ℝ) := by
  unfold tanMetric
  have h2 : Continuous fun x : V => ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) innerBil
      (ContinuousLinearMap.smulRightL ℝ V V (innerBil x) x) :=
    (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) innerBil).continuous.comp
      (((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp innerBil.continuous).clm_apply
        continuous_id)
  have : ContinuousAdd (V →L[ℝ] V →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (V →L[ℝ] V →L[ℝ] ℝ)).toContinuousAdd
  exact (continuous_const (y := ε)).smul (((continuous_norm.pow 2).smul
    (continuous_const (y := (innerBil : V →L[ℝ] V →L[ℝ] ℝ)))).add
    ((continuous_const (y := (-1 : ℝ))).smul h2))

omit [CompleteSpace V] in
theorem tanMetric_gauge (ε : ℝ) (x : V) :
    (∀ u w, tanMetric ε x u w = tanMetric ε x w u) ∧ ∀ w, tanMetric ε x x w = 0 := by
  refine ⟨fun u w => ?_, fun w => ?_⟩
  · rw [tanMetric_apply, tanMetric_apply, real_inner_comm u w]; ring
  · rw [tanMetric_apply, real_inner_self_eq_norm_sq]; ring

omit [CompleteSpace V] in
theorem planeComp2_tanMetric {ε r₀ : ℝ} {e₁ e₂ x : V} (hr₀ : 0 < r₀) (hx : r₀ ≤ ‖x‖) :
    planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ x =
      ε * ‖rotField 1 e₁ e₂ (‖x‖⁻¹ • x)‖ ^ 2 := by
  have hx0 : 0 < ‖x‖ := hr₀.trans_le hx
  have hJ : inner ℝ x e₁ • e₂ - inner ℝ x e₂ • e₁ = rotField 1 e₁ e₂ x := by simp [rotField]
  have hT : inner ℝ x (rotField 1 e₁ e₂ x) = 0 := by
    rw [real_inner_comm]; exact rotField_tangential 1 e₁ e₂ x
  rw [planeComp2, hJ, tanMetric_apply, hT, planeDen2_eq hx, rotField_smul, norm_smul,
    real_inner_self_eq_norm_sq, Real.norm_of_nonneg (inv_nonneg.2 hx0.le)]
  simp only [quadIndex]
  field_simp
  ring

omit [CompleteSpace V] in
theorem planeComp2_tanMetric_bound_lip {ε r₀ R : ℝ} {e₁ e₂ : V} (hε : 0 ≤ ε) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (hr₀ : 0 < r₀) :
    (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      |planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ x| ≤ 4 * ε) ∧
    (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
      |planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ x -
        planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ y| ≤ 16 * ε / r₀ * ‖x - y‖) := by
  have hunit : ∀ x : V, r₀ ≤ ‖x‖ → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (hr₀.trans_le hx).ne']
  have hJ : ∀ u : V, ‖rotField 1 e₁ e₂ u‖ ≤ 2 * ‖u‖ := fun u => by
    simpa using norm_rotField_le (ε := 1) he₁ he₂ u
  have hJ1 : ∀ x : V, r₀ ≤ ‖x‖ → ‖rotField 1 e₁ e₂ (‖x‖⁻¹ • x)‖ ≤ 2 := fun x hx => by
    have := hJ (‖x‖⁻¹ • x); rwa [hunit x hx, mul_one] at this
  refine ⟨fun x hx _ => ?_, fun x y hx _ hy _ => ?_⟩
  · rw [planeComp2_tanMetric hr₀ hx, abs_of_nonneg (by positivity)]
    have h1 := hJ1 x hx
    have h0 := norm_nonneg (rotField 1 e₁ e₂ (‖x‖⁻¹ • x))
    have h2 : ‖rotField 1 e₁ e₂ (‖x‖⁻¹ • x)‖ ^ 2 ≤ 4 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h2 hε]
  · rw [planeComp2_tanMetric hr₀ hx, planeComp2_tanMetric hr₀ hy, ← mul_sub, abs_mul,
      abs_of_nonneg hε]
    have ha := hJ1 x hx
    have hb := hJ1 y hy
    have hab : ‖rotField 1 e₁ e₂ (‖x‖⁻¹ • x) - rotField 1 e₁ e₂ (‖y‖⁻¹ • y)‖ ≤
        2 * (2 / r₀ * ‖x - y‖) := by
      rw [← rotField_sub]
      exact (hJ _).trans (by gcongr; exact norm_normalize_sub_le hr₀ hx hy)
    generalize rotField 1 e₁ e₂ (‖x‖⁻¹ • x) = a at ha hab
    generalize rotField 1 e₁ e₂ (‖y‖⁻¹ • y) = b at hb hab
    have hd : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 4 * ‖a - b‖ := by
      have he : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
      rw [he, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ + ‖b‖)]
      have := abs_norm_sub_norm_le a b
      nlinarith [abs_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
    calc ε * |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ε * (4 * (2 * (2 / r₀ * ‖x - y‖))) := by
          gcongr; linarith
      _ = 16 * ε / r₀ * ‖x - y‖ := by ring

omit [CompleteSpace V] in
theorem tanMetric_hasSym2JacksonBound {ε r₀ R σ : ℝ} (hr₀ : 0 < r₀) :
    HasSym2JacksonBound (quadIndex 1 0) (tanMetric ε : V → V →L[ℝ] V →L[ℝ] ℝ) 0 σ r₀ R := by
  intro f₁ f₂ hf₁ hf₂ hf₁₂ r hr K
  refine ⟨fun j => if j = 0 then ε else 0, fun _ => 0, fun φ => ?_⟩
  have hr0 : 0 < r := hr₀.trans_le hr.1
  have hn : ‖r • (Real.cos φ • f₁ + Real.sin φ • f₂)‖ = r := by
    rw [norm_smul, norm_cos_smul_add_sin_smul hf₁ hf₂ hf₁₂, Real.norm_of_nonneg hr0.le, mul_one]
  have hf₂₁ : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, hf₁₂]
  have hrot : rotField 1 f₁ f₂ (Real.cos φ • f₁ + Real.sin φ • f₂) =
      Real.cos (φ + π / 2) • f₁ + Real.sin (φ + π / 2) • f₂ := by
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp only [rotField, one_smul, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      hf₁, hf₂, hf₁₂, hf₂₁, conj_trivial]
    module
  rw [planeComp2_tanMetric hr₀ (by rw [hn]; exact hr.1), hn, smul_smul, inv_mul_cancel₀ hr0.ne',
    one_smul, hrot, norm_cos_smul_add_sin_smul hf₁ hf₂ hf₁₂, zero_mul]
  have hs : ∑ j ∈ range (K + 1), ((if j = 0 then ε else 0) * Real.cos ((j : ℝ) * φ) +
      0 * Real.sin ((j : ℝ) * φ)) = ε := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp) (fun j _ hj => by simp [hj])]
    simp
  rw [hs]; simp

omit [CompleteSpace V] in
theorem tanMetric_data_le {ε R : ℝ} (hε : 0 ≤ ε)
    {x y : V} (hx : x ∈ Metric.sphere (0 : V) R) (hy : y ∈ Metric.sphere (0 : V) R)
    (c : AdmissibleRadialCurve R x y)
    (hmin : radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y) :
    |sym2TensorXRayIntegral (quadIndex 1 0) (tanMetric ε) c.γ c.γ'| ≤ 2 * ε * R ^ 3 := by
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
  have hint : IntervalIntegrable (fun t => ε * R ^ 2 * ‖c.γ' t‖) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul c.cont_deriv.norm
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖tanMetric ε (c.γ t) (c.γ' t) (c.γ' t) / (quadIndex 1 0 ‖c.γ t‖ * ‖c.γ' t‖)‖ ≤
        ε * R ^ 2 * ‖c.γ' t‖ := by
    intro t ht
    have hin := c.in_ball t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, tanMetric_apply, real_inner_self_eq_norm_sq]
    simp only [quadIndex, zero_mul, add_zero, one_mul]
    rcases eq_or_ne ‖c.γ' t‖ 0 with h0 | h0
    · rw [h0, div_zero, abs_zero, mul_zero]
    have hpos : 0 < ‖c.γ' t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs := abs_real_inner_le_norm (c.γ t) (c.γ' t)
    have hcs2 : inner ℝ (c.γ t) (c.γ' t) ^ 2 ≤ ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 := by
      rw [← mul_pow]; exact sq_le_sq' (abs_le.1 hcs).1 (abs_le.1 hcs).2
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1 : |ε * (‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 - inner ℝ (c.γ t) (c.γ' t) ^ 2)| ≤
        ε * (‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2) := by
      rw [abs_mul, abs_of_nonneg hε, abs_of_nonneg (by linarith)]
      gcongr; nlinarith [sq_nonneg (inner ℝ (c.γ t) (c.γ' t))]
    have h2 : ‖c.γ t‖ ^ 2 ≤ R ^ 2 := by gcongr
    have : ε * (‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2) ≤ ε * R ^ 2 * ‖c.γ' t‖ * ‖c.γ' t‖ := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖c.γ' t‖)
      nlinarith
    convert h1.trans this using 2
    ring
  have h1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hb) hint
  rw [intervalIntegral.integral_const_mul] at h1
  rw [sym2TensorXRayIntegral, ← Real.norm_eq_abs]
  refine h1.trans ?_
  calc ε * R ^ 2 * ∫ t in (0 : ℝ)..1, ‖c.γ' t‖ ≤ ε * R ^ 2 * (2 * R) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 2 * ε * R ^ 3 := by ring

/-- **Witness for the radial-gauge 2-tensor headline.** In the homogeneous ball (`n ≡ 1`),
`0 < r₀ < R`, `G = L = 1`, `A = 0`, `σ = 2`: for every `ε' > 0` there are the `δ₀ > 0` of
`curved_herglotz_sym2_stability_shell`, `ε > 0` and `δ ≤ δ₀` such that the scaled tangential
metric `T = ε (‖x‖² ⟨u, w⟩ - ⟨x, u⟩⟨x, w⟩)` meets EVERY hypothesis of that theorem (continuous,
symmetric, radial gauge, plane components bounded, Lipschitz and constant on circles, data at
most `ρ(r₀)² δ`), is not zero (`T (r₀ b) a a = ε r₀²`), and satisfies its conclusion. -/
theorem tanMetric_shell_example {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R) {a b : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ∀ ε' > 0, ∃ δ₀ > 0, ∃ ε > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
      ContinuousOn (tanMetric ε : V → V →L[ℝ] V →L[ℝ] ℝ) {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R} ∧
      (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
        (∀ u w, tanMetric ε x u w = tanMetric ε x w u) ∧ ∀ w, tanMetric ε x x w = 0) ∧
      (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
          |planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ x| ≤ 1) ∧
      (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ x -
            planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ y| ≤ 1 * ‖x - y‖) ∧
      HasSym2JacksonBound (quadIndex 1 0) (tanMetric ε : V → V →L[ℝ] V →L[ℝ] ℝ) 0 2 r₀ R ∧
      (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
        ∀ c : AdmissibleRadialCurve R x y,
          radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
          |sym2TensorXRayIntegral (quadIndex 1 0) (tanMetric ε) c.γ c.γ'| ≤
            rho (quadIndex 1 0) r₀ ^ 2 * δ) ∧
      tanMetric ε (r₀ • b) a a = ε * r₀ ^ 2 ∧
      ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → ∀ u w : V, ‖u‖ = 1 → ‖w‖ = 1 →
        |tanMetric ε x u w| ≤ ε' * (quadIndex 1 0 ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  intro ε' hε'
  have hr0 := hr₀.1
  obtain ⟨δ₀, hδ₀, hmain⟩ := curved_herglotz_sym2_stability_shell (V := V) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 0) hR one_pos le_rfl) hr₀ 1 1 0 2
    (by norm_num) (by norm_num) ε' hε'
  set ε := min (min (1 / 4) (r₀ / 16)) (δ₀ * r₀ ^ 2 / (2 * R ^ 3)) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ r₀ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ δ₀ * r₀ ^ 2 / (2 * R ^ 3) := min_le_right _ _
  set δ := 2 * ε * R ^ 3 / r₀ ^ 2 with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδdef, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hε3
    linarith
  have hrho : rho (quadIndex 1 0) r₀ ^ 2 * δ = 2 * ε * R ^ 3 := by
    simp only [rho, quadIndex, hδdef]; field_simp; ring
  set T : V → V →L[ℝ] V →L[ℝ] ℝ := tanMetric ε
  have hTc : ContinuousOn T {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R} := (continuous_tanMetric ε).continuousOn
  have hgauge : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      (∀ u w, T x u w = T x w u) ∧ ∀ w, T x x w = 0 := fun x _ => tanMetric_gauge ε x
  have hG : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp2 (quadIndex 1 0) r₀ T e₁ e₂ x| ≤ 1 :=
    fun e₁ e₂ he₁ he₂ _ x hx1 hx2 => by
      have := (planeComp2_tanMetric_bound_lip (R := R) hε.le he₁ he₂ hr0).1 x hx1 hx2
      linarith
  have hL : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
        |planeComp2 (quadIndex 1 0) r₀ T e₁ e₂ x - planeComp2 (quadIndex 1 0) r₀ T e₁ e₂ y| ≤
          1 * ‖x - y‖ :=
    fun e₁ e₂ he₁ he₂ _ x y hx1 hx2 hy1 hy2 => by
      have := (planeComp2_tanMetric_bound_lip (R := R) hε.le he₁ he₂ hr0).2 x y hx1 hx2 hy1 hy2
      have h16 : 16 * ε / r₀ ≤ 1 := by rw [div_le_iff₀ hr0]; linarith
      exact this.trans (mul_le_mul_of_nonneg_right h16 (norm_nonneg _))
  have hJk : HasSym2JacksonBound (quadIndex 1 0) T 0 2 r₀ R := tanMetric_hasSym2JacksonBound hr0
  have hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
        |sym2TensorXRayIntegral (quadIndex 1 0) T c.γ c.γ'| ≤ rho (quadIndex 1 0) r₀ ^ 2 * δ :=
    fun x hx y hy c hmin _ => by rw [hrho]; exact tanMetric_data_le hε.le hx hy c hmin
  have hval : T (r₀ • b) a a = ε * r₀ ^ 2 := by
    simp only [T, tanMetric_apply, real_inner_self_eq_norm_sq, ha, norm_smul, hb,
      real_inner_smul_left, Real.norm_of_nonneg hr0.le]
    rw [real_inner_comm a b, hab]; ring
  exact ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, hTc, hgauge, hG, hL, hJk, hdata, hval,
    hmain T δ hTc hgauge hG hL hJk hdata hδ hδδ₀⟩

end WholeShell

section GaugeFixed

/-! ### Every C² tensor, modulo gauge -/

omit [CompleteSpace V] in
/-- Continuity of `x ↦ L_v g₀ (x)` (as a bilinear form) away from the origin. The proof is D9's
private `continuousOn_conformalLieDerivCLM` (Carbon, atlas-lean #1483), copied here. -/
theorem continuousOn_conformalLieDerivCLM_of {n n' : ℝ → ℝ} {s : Set V}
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

set_option synthInstance.maxHeartbeats 400000 in
-- instance search on the bilinear-form space `V →L[ℝ] V →L[ℝ] ℝ` exceeds the default limit
omit [CompleteSpace V] in
/-- The X-ray integrand of a 2-tensor continuous on the closed shell is integrable along any
admissible curve that stays in the shell, where `n` is continuous and positive. (D9 proves this
in `ℝ³` by a basis expansion; here by the operator norm, in any real inner product space.) -/
theorem sym2TensorXRayIntegral_intervalIntegrable_shell {n : ℝ → ℝ} {R r₀ : ℝ}
    {x y : V} {T : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hn : ContinuousOn n (Icc r₀ R)) (hpos : ∀ r ∈ Icc r₀ R, 0 < n r)
    (hT : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (c : AdmissibleRadialCurve R x y) (hc : ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) :
    IntervalIntegrable
      (fun t => T (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
    ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      fun hb => by
        have := hc t ht; rw [mem_ball_zero_iff] at hb; linarith⟩
  have hTγ : ContinuousOn (fun t => T (c.γ t)) (Icc 0 1) := hT.comp hγ_c hγ_maps
  have hnum_c : ContinuousOn (fun t => T (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
    (hTγ.clm_apply c.cont_deriv).clm_apply c.cont_deriv
  have hden_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    (hn.comp hγ_c.norm fun t ht => ⟨hc t ht, c.in_ball t ht⟩).mul c.cont_deriv.norm
  have hmeas : AEStronglyMeasurable
      (fun t => T (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖))
      (volume.restrict (Ioc 0 1)) :=
    (((hnum_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).div
      ((hden_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).aestronglyMeasurable
  have hTn : ContinuousOn (fun t => ‖T (c.γ t)‖) (Icc 0 1) :=
    ContinuousOn.norm (f := fun t => T (c.γ t)) (by exact hTγ)
  obtain ⟨MT, hMT'⟩ := isCompact_Icc.exists_bound_of_continuousOn hTn
  have hMT : ∀ t ∈ Icc (0 : ℝ) 1, ‖T (c.γ t)‖ ≤ MT := fun t ht => by
    exact (le_abs_self _).trans (hMT' t ht)
  obtain ⟨Mγ', hMγ'⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cont_deriv.norm
  have hr₀R : r₀ ≤ R := (hc 0 ⟨le_rfl, zero_le_one⟩).trans (c.in_ball 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨u₀, hu₀, hmin_n⟩ := isCompact_Icc.exists_isMinOn ⟨r₀, ⟨le_rfl, hr₀R⟩⟩ hn
  have hcn_pos : 0 < n u₀ := hpos u₀ hu₀
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
  refine Integrable.mono' (integrableOn_const (C := MT * Mγ' / n u₀)
    (hs := measure_Ioc_lt_top.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hMT0 : 0 ≤ MT := (abs_nonneg _).trans (hMT' t htI)
  by_cases h0 : c.γ' t = 0
  · simp only [h0, map_zero, norm_zero, mul_zero, div_zero]
    have : 0 ≤ Mγ' := (norm_nonneg _).trans (hMγ' t htI)
    positivity
  · have hng : 0 < ‖c.γ' t‖ := norm_pos_iff.2 h0
    have hnt : n u₀ ≤ n ‖c.γ t‖ := hmin_n ⟨hc t htI, c.in_ball t htI⟩
    have hnt_pos : 0 < n ‖c.γ t‖ := hcn_pos.trans_le hnt
    have hnum_bd : |T (c.γ t) (c.γ' t) (c.γ' t)| ≤ MT * ‖c.γ' t‖ * ‖c.γ' t‖ := by
      have h1 := (T (c.γ t)).le_opNorm₂ (c.γ' t) (c.γ' t)
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ?_
      have := hMT t htI
      gcongr
    have hγ'_le : ‖c.γ' t‖ ≤ Mγ' := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMγ' t htI
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hnt_pos hng)]
    calc |T (c.γ t) (c.γ' t) (c.γ' t)| / (n ‖c.γ t‖ * ‖c.γ' t‖)
        ≤ (MT * ‖c.γ' t‖ * ‖c.γ' t‖) / (n u₀ * ‖c.γ' t‖) :=
          div_le_div₀ (by positivity) hnum_bd (mul_pos hcn_pos hng)
            (mul_le_mul_of_nonneg_right hnt hng.le)
      _ = MT * ‖c.γ' t‖ / n u₀ := by field_simp [hng.ne', hcn_pos.ne']
      _ ≤ MT * Mγ' / n u₀ := by gcongr

omit [CompleteSpace V] in
/-- **Gauge-fixing keeps the data on gauge-invariant curves.** If `h` and `L_v g₀` are continuous
on the closed shell, `v` is `C¹` there and vanishes on the boundary sphere, then on every
gauge-invariant minimizing curve that stays in the shell the X-ray integral of the remainder
`h - L_v g₀` equals that of `h`, so a data bound for `h` is one for the remainder. -/
theorem sym2_rem_data_le {n ρ' : ℝ → ℝ} {R r₀ δ : ℝ}
    (hn : ContinuousOn n (Icc r₀ R)) (hpos : ∀ r ∈ Icc r₀ R, 0 < n r)
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {v : V → V} {Dv : V → V →L[ℝ] V}
    (hh : ContinuousOn h (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hLc : ContinuousOn (conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv)
      (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hv : ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hDv : ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hvd : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x)
    (hv0 : ∀ x ∈ Metric.sphere (0 : V) R, v x = 0)
    (hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
        IsGaugeInvCurve n (fun r => (r * ρ' r - rho n r) / r ^ 2) R r₀ c.γ c.γ' →
        |sym2TensorXRayIntegral n h c.γ c.γ'| ≤ rho n r₀ ^ 2 * δ) :
    ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
          IsGaugeInvCurve n (fun r => (r * ρ' r - rho n r) / r ^ 2) R r₀ c.γ c.γ' →
        |sym2TensorXRayIntegral n
          (fun z => h z - conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv z)
          c.γ c.γ'| ≤ rho n r₀ ^ 2 * δ := by
  intro x hx y hy c hmin hc hgi
  have hI_L := hgi v Dv hv hDv hvd hv0
  have hint_h := sym2TensorXRayIntegral_intervalIntegrable_shell hn hpos hh c hc
  have hint_L := sym2TensorXRayIntegral_intervalIntegrable_shell hn hpos hLc c hc
  have hsub : sym2TensorXRayIntegral n
      (fun z => h z - conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv z)
      c.γ c.γ' = sym2TensorXRayIntegral n h c.γ c.γ' - sym2TensorXRayIntegral n
        (conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv) c.γ c.γ' := by
    simp only [sym2TensorXRayIntegral]
    rw [← intervalIntegral.integral_sub hint_h hint_L]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sub_apply]; ring
  rw [hsub, hI_L, sub_zero]
  exact hdata x hx y hy c hmin hc hgi

omit [CompleteSpace V] in
/-- The gauge-fixed remainder `h - L_v g₀` of a symmetric 2-tensor. -/
noncomputable def gaugeRem (n n' : ℝ → ℝ) (h : V → V →L[ℝ] V →L[ℝ] ℝ) (v : V → V)
    (Dv : V → V →L[ℝ] V) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  h x - conformalLieDerivCLM n n' v Dv x

omit [CompleteSpace V] in
theorem gaugeRem_apply (n n' : ℝ → ℝ) (h : V → V →L[ℝ] V →L[ℝ] ℝ) (v : V → V)
    (Dv : V → V →L[ℝ] V) (x u w : V) :
    gaugeRem n n' h v Dv x u w = h x u w - conformalLieDeriv n n' v Dv x u w := by
  simp only [gaugeRem, sub_apply, conformalLieDerivCLM_apply]

set_option synthInstance.maxHeartbeats 400000 in
-- instance search on the bilinear-form space `V →L[ℝ] V →L[ℝ] ℝ` exceeds the default limit
/-- **Symmetric 2-tensor X-ray stability on the outer shell, modulo gauge (ℝ³).** Let `n` be a
`C²` simple Herglotz index on `B_R ⊂ ℝ³` and `0 < r₀ < R`. There is the radial derivative `n'` of
`n` such that for every `ε > 0` there is `δ₀ > 0`, depending only on `n, R, r₀, G, L, A, σ, ε`,
with: for every `C²` symmetric 2-tensor `h` on the closed ball, D9's radial gauge potential
`v = radialGaugePotential n h Dh R` and some `Dv` satisfy

* `v` is `C¹` on `B̄_R \ {0}` with derivative `Dv`, `v = 0` on the sphere, and
  `(L_v g₀) x x w = h x x w` (so `h - L_v g₀` is in radial gauge), and
* if the plane components of `h - L_v g₀` on the shell are bounded by `G`, `L`-Lipschitz and meet
  the angular Jackson-type bound `(A, σ)`, and the X-ray data of `h` (not of the remainder) is at
  most `ρ(r₀)² δ` on every minimizing curve that stays in the shell and is gauge-invariant
  (`IsGaugeInvCurve n n'`), with `0 ≤ δ ≤ δ₀`, then
  `|h x u w - (L_v g₀) x u w| ≤ ε n(‖x‖)⁴ ‖x‖²` for unit `u, w` and `r₀ ≤ ‖x‖ ≤ R`.

No hypothesis is made on `h` beyond `C²` and data; the size hypotheses sit on the gauged
remainder. `v` involves `Dh`, so they cost up to two derivatives of `h` (see the module doc). -/
theorem curved_herglotz_sym2_shell_gauge_stability_3D {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (hH : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∃ n' : ℝ → ℝ, (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (h : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (δ : ℝ),
      IsC2Sym2TensorOnBall h Dh D2h R →
      ∃ Dv : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
        ContinuousOn (radialGaugePotential n h Dh R) (Metric.closedBall 0 R \ {0}) ∧
        ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
          HasFDerivAt (radialGaugePotential n h Dh R) (Dv x) x) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          radialGaugePotential n h Dh R x = 0) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
          ∀ w, conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x x w = h x x w) ∧
        ((∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
            |planeComp2 n r₀ (gaugeRem n n' h (radialGaugePotential n h Dh R) Dv) e₁ e₂ x| ≤
              G) →
        (∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp2 n r₀ (gaugeRem n n' h (radialGaugePotential n h Dh R) Dv) e₁ e₂ x -
              planeComp2 n r₀ (gaugeRem n n' h (radialGaugePotential n h Dh R) Dv) e₁ e₂ y| ≤
              L * ‖x - y‖) →
        HasSym2JacksonBound n (gaugeRem n n' h (radialGaugePotential n h Dh R) Dv) A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) → IsGaugeInvCurve n n' R r₀ c.γ c.γ' →
            |sym2TensorXRayIntegral n h c.γ c.γ'| ≤ rho n r₀ ^ 2 * δ) →
        0 ≤ δ → δ ≤ δ₀ → ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
          ∀ u w : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖w‖ = 1 →
            |h x u w - conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x u w| ≤
              ε * (n ‖x‖ ^ 4 * ‖x‖ ^ 2)) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  set n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2 with hn'def
  refine ⟨n', fun r hr => hasDerivAt_index_of_rho_deriv hr.1 hr.2 hρd, ?_⟩
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmain⟩ := curved_herglotz_sym2_stability_shell_gi
    (V := EuclideanSpace ℝ (Fin 3)) hR hH hρd hρ'c hρ'pos hr₀ G L A σ hσ hS ε hε
  refine ⟨δ₀, hδ₀, fun h Dh D2h δ hh => ?_⟩
  obtain ⟨Dv, hv_c, hDv_c, hv_d, hv_bdry, hgauge⟩ :=
    exists_radial_gauge_potential_3D hR hH hρd hρ'c hh
  refine ⟨Dv, hv_c, hDv_c, hv_d, hv_bdry, hgauge, ?_⟩
  intro hG hL hJ hdata hδ hδδ₀ x hx1 hx2 u w hu hw
  set v := radialGaugePotential n h Dh R
  have hr0 := hr₀.1
  have hn_c := hH.simple.cont
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hpos : ∀ s ∈ Icc r₀ R, 0 < n s := by
    intro s hs
    have hs0 : 0 < s := hr0.trans_le hs.1
    have := hm ⟨le_rfl, hR.le⟩ ⟨hs0.le, hs.2⟩ hs0
    rw [rho_zero, rho] at this
    exact pos_of_mul_pos_right this hs0.le
  have hann : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀ ⊆
      Metric.closedBall 0 R \ {0} := fun y hy =>
    ⟨hy.1, fun h0 => hy.2 (by rw [h0]; exact Metric.mem_ball_self hr0)⟩
  have hann_open : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀ ⊆
      Metric.ball 0 R \ {0} := fun y hy =>
    ⟨hy.1, fun h0 => hy.2 (by rw [h0]; exact Metric.mem_closedBall_self hr0.le)⟩
  have hshellset : {y : EuclideanSpace ℝ (Fin 3) | r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R} =
      Metric.closedBall 0 R \ Metric.ball 0 r₀ := by
    ext y; simp [and_comm]
  have hmaps_Icc : MapsTo (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖)
      (Metric.closedBall 0 R \ {0}) (Icc 0 R) :=
    fun y hy => ⟨norm_nonneg y, by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1⟩
  have hn_x : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) => n ‖y‖)
      (Metric.closedBall 0 R \ {0}) :=
    hn_c.comp continuous_norm.continuousOn hmaps_Icc
  have hn'_x : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) => n' ‖y‖)
      (Metric.closedBall 0 R \ {0}) := by
    have hρ'_x := hρ'c.comp continuous_norm.continuousOn hmaps_Icc
    exact ((continuous_norm.continuousOn.mul hρ'_x).sub
      (continuous_norm.continuousOn.mul hn_x)).div
      (continuous_norm.continuousOn.pow 2) fun y hy => pow_ne_zero 2 (norm_ne_zero_iff.2 hy.2)
  have hLc : ContinuousOn (conformalLieDerivCLM n n' v Dv) (Metric.closedBall 0 R \ {0}) :=
    continuousOn_conformalLieDerivCLM_of (fun _ hy => hy.2) hn_x hn'_x hv_c hDv_c
  have : ContinuousAdd (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).toContinuousAdd
  have : ContinuousNeg (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).toContinuousNeg
  have hTc0 : ContinuousOn (gaugeRem n n' h v Dv) (Metric.closedBall 0 R \ {0}) :=
    ((hh.cont_h.mono (fun (_ : EuclideanSpace ℝ (Fin 3))
        (hy : _ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}) => hy.1)).add
      hLc.neg).congr fun y _ => by
        change h y - conformalLieDerivCLM n n' v Dv y =
          h y + -(conformalLieDerivCLM n n' v Dv y)
        exact sub_eq_add_neg (h y) (conformalLieDerivCLM n n' v Dv y)
  have hTc : ContinuousOn (gaugeRem n n' h v Dv)
      {y : EuclideanSpace ℝ (Fin 3) | r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R} := by
    rw [hshellset]; exact hTc0.mono hann
  have hgauge' : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      (∀ a b, gaugeRem n n' h v Dv y a b = gaugeRem n n' h v Dv y b a) ∧
        ∀ b, gaugeRem n n' h v Dv y y b = 0 := fun y hy => by
    refine ⟨fun a b => ?_, fun b => ?_⟩
    · rw [gaugeRem_apply, gaugeRem_apply, hh.symm y hy.1 a b, conformalLieDeriv_symm]
    · rw [gaugeRem_apply, hgauge y (hann hy) b, sub_self]
  have hdata' := sym2_rem_data_le (ρ' := ρ') (hn_c.mono (Icc_subset_Icc_left hr0.le)) hpos
    (hh.cont_h.mono fun _ hy => hy.1) (hLc.mono hann) (hv_c.mono hann) (hDv_c.mono hann)
    (fun y hy => hv_d y (hann_open hy)) hv_bdry hdata
  have := hmain (gaugeRem n n' h v Dv) δ hTc hgauge' hG hL hJ hdata' hδ hδδ₀ x hx1 hx2 u w hu hw
  rwa [gaugeRem_apply] at this

/-! ### Witness for the gauge-fixed headline -/

omit [CompleteSpace V] in
/-- First derivative of `tanMetric ε`: `d ↦ ε (2⟨x, d⟩⟨u, w⟩ - ⟨d, u⟩⟨x, w⟩ - ⟨x, u⟩⟨d, w⟩)`. -/
noncomputable def tanDh (ε : ℝ) (x u w : V) : V →L[ℝ] ℝ :=
  ε • ((2 * inner ℝ u w) • innerSL ℝ x - inner ℝ x w • innerSL ℝ u - inner ℝ x u • innerSL ℝ w)

omit [CompleteSpace V] in
/-- Second derivative of `tanMetric ε` (constant in `x`). -/
noncomputable def tanD2h (ε : ℝ) (_x d u w : V) : V →L[ℝ] ℝ :=
  ε • ((2 * inner ℝ u w) • innerSL ℝ d - inner ℝ d w • innerSL ℝ u - inner ℝ d u • innerSL ℝ w)

omit [CompleteSpace V] in
theorem tanDh_apply (ε : ℝ) (x u w d : V) : tanDh ε x u w d =
    ε * (2 * inner ℝ x d * inner ℝ u w - inner ℝ d u * inner ℝ x w -
      inner ℝ x u * inner ℝ d w) := by
  simp only [tanDh, smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm u d, real_inner_comm w d]; ring

omit [CompleteSpace V] in
theorem hasFDerivAt_tanMetric (ε : ℝ) (x u w : V) :
    HasFDerivAt (fun y => tanMetric ε y u w) (tanDh ε x u w) x := by
  have e : (fun y => tanMetric ε y u w) =
      fun y => ε * (‖y‖ ^ 2 * inner ℝ u w - innerSL ℝ u y * innerSL ℝ w y) := by
    funext y; rw [tanMetric_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_comm u y, real_inner_comm w y]
  rw [e]
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hu := (innerSL ℝ u).hasFDerivAt (x := x)
  have hw := (innerSL ℝ w).hasFDerivAt (x := x)
  have := ((h1.mul_const (inner ℝ u w)).sub (hu.mul hw)).const_mul ε
  refine this.congr_fderiv ?_
  ext d
  simp only [tanDh, smul_apply, sub_apply, add_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [real_inner_comm u x, real_inner_comm w x]; ring

omit [CompleteSpace V] in
theorem hasFDerivAt_tanDh (ε : ℝ) (x d u w : V) :
    HasFDerivAt (fun y => tanDh ε y u w d) (tanD2h ε x d u w) x := by
  have e : (fun y => tanDh ε y u w d) =
      fun y => ε * (2 * innerSL ℝ d y * inner ℝ u w - inner ℝ d u * innerSL ℝ w y -
        innerSL ℝ u y * inner ℝ d w) := by
    funext y; rw [tanDh_apply, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_comm d y, real_inner_comm w y, real_inner_comm u y]
  rw [e]
  have hd := (innerSL ℝ d).hasFDerivAt (x := x)
  have hu := (innerSL ℝ u).hasFDerivAt (x := x)
  have hw := (innerSL ℝ w).hasFDerivAt (x := x)
  have := ((((hd.const_mul 2).mul_const (inner ℝ u w)).sub (hw.const_mul (inner ℝ d u))).sub
    (hu.mul_const (inner ℝ d w))).const_mul ε
  refine this.congr_fderiv ?_
  ext e'
  simp only [tanD2h, smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- `tanMetric ε` is a `C²` symmetric 2-tensor on the ball, in D9's sense. -/
theorem tanMetric_isC2 (ε R : ℝ) :
    IsC2Sym2TensorOnBall (tanMetric ε) (tanDh ε) (tanD2h ε) R where
  symm x _ u w := (tanMetric_gauge ε x).1 u w
  cont_h := (continuous_tanMetric ε).continuousOn
  hasFDeriv_h x _ u w := (hasFDerivAt_tanMetric ε x u w).hasFDerivWithinAt
  hasFDeriv_Dh x _ d u w := (hasFDerivAt_tanDh ε x d u w).hasFDerivWithinAt
  cont_Dh u w := by
    have : Continuous fun x : EuclideanSpace ℝ (Fin 3) => tanDh ε x u w := by
      unfold tanDh
      fun_prop
    exact this.continuousOn
  cont_D2h d u w := continuousOn_const

/-- D9's radial gauge potential of `tanMetric ε` vanishes: every integrand is zero, because
`tanMetric ε` already is in radial gauge and its radial derivative along the transverse direction
vanishes. -/
theorem radialGaugePotential_tanMetric (n : ℝ → ℝ) (ε R : ℝ) :
    radialGaugePotential n (tanMetric ε) (tanDh ε) R = fun _ => 0 := by
  funext x
  set ω : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x with hω
  have hωω : inner ℝ ω ω = ‖ω‖ ^ 2 := real_inner_self_eq_norm_sq ω
  have hω01 : ‖ω‖ ^ 2 = 0 ∨ ‖ω‖ ^ 2 = 1 := by
    rcases eq_or_ne x 0 with h0 | h0
    · left; simp [hω, h0]
    · right
      rw [hω, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_pow]
  have hp : ∀ i : Fin 3, inner ℝ ω ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) -
      inner ℝ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ω • ω) = 0 := by
    intro i
    rw [inner_sub_right, inner_smul_right, hωω, real_inner_comm]
    rcases hω01 with h | h
    · have : ω = 0 := by rw [sq_eq_zero_iff, norm_eq_zero] at h; exact h
      simp [this]
    · rw [h]; ring
  have hIr : radialGaugeIr n (tanMetric ε) R x = 0 := by
    simp only [radialGaugeIr]
    rw [← hω]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans
      intervalIntegral.integral_zero
    simp only [tanMetric_apply, norm_smul, inner_smul_left, hωω, Real.norm_eq_abs, conj_trivial]
    rw [mul_pow, sq_abs]; ring
  have hKi : ∀ i t, radialGaugeKi n (tanMetric ε) (tanDh ε) i t x = 0 := by
    intro i t
    simp only [radialGaugeKi]
    rw [← hω]
    have := hp i
    set q := (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) -
      inner ℝ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ω • ω
    have hq : inner ℝ q ω = 0 := by rw [real_inner_comm]; exact this
    simp only [tanDh_apply, tanMetric_apply, inner_smul_left, this, hq,
      norm_smul, conj_trivial]
    ring
  have hIK : ∀ i, radialGaugeIK n (tanMetric ε) (tanDh ε) R i x = 0 := fun i => by
    simp only [radialGaugeIK, hKi, intervalIntegral.integral_zero]
  have hIM : ∀ i, radialGaugeIM n (tanMetric ε) (tanDh ε) R i x = 0 := by
    intro i
    simp only [radialGaugeIM, hKi, mul_zero, sub_zero]
    rw [← hω]
    have := hp i
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans
      intervalIntegral.integral_zero
    simp only [tanMetric_apply, inner_smul_left, this, conj_trivial, norm_smul]
    ring
  simp only [radialGaugePotential, hIr, hIK, hIM, mul_zero, add_zero, zero_smul,
    Finset.sum_const_zero, smul_zero]

/-- Points of the closed punctured ball are limits of points of the open punctured ball. -/
theorem closedBall_diff_zero_subset_closure {R : ℝ} :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} ⊆
      closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}) := by
  intro x hx
  have hx0 : x ≠ 0 := hx.2
  have hxR : ‖x‖ ≤ R := by simpa using hx.1
  have hn0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  refine mem_closure_of_tendsto (f := fun t : ℝ => t • x) (b := 𝓝[<] (1 : ℝ)) ?_ ?_
  · have : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have hnt : ‖t • x‖ = t * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hnt]; nlinarith [ht.2]
    · intro h0
      have : ‖t • x‖ = 0 := by rw [show t • x = 0 from h0, norm_zero]
      rw [hnt] at this
      nlinarith [ht.1]

/-- **Witness for the gauge-fixed headline (ℝ³).** In the homogeneous ball (`n ≡ 1`),
`0 < r₀ < R`, `G = L = 1`, `A = 0`, `σ = 2`: for every `ε' > 0` and the `δ₀` of
`curved_herglotz_sym2_shell_gauge_stability_3D`, the tensor `h = tanMetric ε` (suitable `ε > 0`)
is `C²`, its D9 gauge potential is `v = 0` with `Dv = 0` on `B̄_R \ {0}`, so `h - L_v g₀ = h`,
and EVERY hypothesis of the headline holds for it with some `δ ≤ δ₀`; it is not zero
(`h (r₀ b) a a = ε r₀²`), and the headline's conclusion follows. -/
theorem tanMetric_shell_gauge_example_3D {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R)
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ∃ n' : ℝ → ℝ, (∀ r ∈ Ioo 0 R, HasDerivAt (quadIndex 1 0) (n' r) r) ∧
    ∀ ε' > 0, ∃ δ₀ > 0, ∃ ε > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
    ∃ Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R = (fun _ => 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, Dv x = 0) ∧
      (∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
          |planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε)
            (radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R) Dv) e₁ e₂ x| ≤ 1) ∧
      (∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε)
              (radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R) Dv) e₁ e₂ x -
            planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε)
              (radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R) Dv) e₁ e₂ y| ≤
            1 * ‖x - y‖) ∧
      HasSym2JacksonBound (quadIndex 1 0) (gaugeRem (quadIndex 1 0) n' (tanMetric ε)
        (radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R) Dv) 0 2 r₀ R ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c : AdmissibleRadialCurve R x y,
          radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
          |sym2TensorXRayIntegral (quadIndex 1 0) (tanMetric ε) c.γ c.γ'| ≤
            rho (quadIndex 1 0) r₀ ^ 2 * δ) ∧
      tanMetric ε (r₀ • b) a a = ε * r₀ ^ 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        ∀ u w : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖w‖ = 1 →
          |tanMetric ε x u w - conformalLieDeriv (quadIndex 1 0) n'
            (radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R) Dv x u w| ≤
            ε' * (quadIndex 1 0 ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  have hr0 := hr₀.1
  obtain ⟨n', hn', hmain⟩ := curved_herglotz_sym2_shell_gauge_stability_3D hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 0) hR one_pos le_rfl) hr₀ 1 1 0 2
    (by norm_num) (by norm_num)
  refine ⟨n', hn', fun ε' hε' => ?_⟩
  obtain ⟨δ₀, hδ₀, hm⟩ := hmain ε' hε'
  set ε := min (min (1 / 4) (r₀ / 16)) (δ₀ * r₀ ^ 2 / (2 * R ^ 3)) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε2 : ε ≤ r₀ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ δ₀ * r₀ ^ 2 / (2 * R ^ 3) := min_le_right _ _
  set δ := 2 * ε * R ^ 3 / r₀ ^ 2 with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδdef, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hε3
    linarith
  have hrho : rho (quadIndex 1 0) r₀ ^ 2 * δ = 2 * ε * R ^ 3 := by
    simp only [rho, quadIndex, hδdef]; field_simp; ring
  obtain ⟨Dv, -, hDv_c, hv_d, -, -, himp⟩ := hm (tanMetric ε) (tanDh ε) (tanD2h ε) δ
    (tanMetric_isC2 ε R)
  have hv0 := radialGaugePotential_tanMetric (quadIndex 1 0) ε R
  set v := radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R
  have hDv0 : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, Dv x = 0 := by
    have hopen : EqOn Dv (fun _ => 0) (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}) := by
      intro x hx
      have h1 := hv_d x hx
      rw [hv0] at h1
      exact h1.unique (hasFDerivAt_const 0 x)
    exact hopen.of_subset_closure hDv_c continuousOn_const
      (fun y hy => ⟨Metric.ball_subset_closedBall hy.1, hy.2⟩) closedBall_diff_zero_subset_closure
  have hrem : ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv x = tanMetric ε x := by
    intro x hx1 hx2
    have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} :=
      ⟨by simpa using hx2, fun h0 => by rw [h0, norm_zero] at hx1; linarith⟩
    ext u w
    rw [gaugeRem_apply]
    simp [conformalLieDeriv, hv0, hDv0 x hx]
  have hpc : ∀ e₁ e₂ (x : EuclideanSpace ℝ (Fin 3)), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv) e₁ e₂ x =
        planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ x := fun e₁ e₂ x hx1 hx2 => by
    simp only [planeComp2, hrem x hx1 hx2]
  have hG : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        |planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv)
          e₁ e₂ x| ≤ 1 := fun e₁ e₂ he₁ he₂ _ x hx1 hx2 => by
    rw [hpc e₁ e₂ x hx1 hx2]
    have := (planeComp2_tanMetric_bound_lip (R := R) hε.le he₁ he₂ hr0).1 x hx1 hx2
    linarith
  have hL : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
        |planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv)
            e₁ e₂ x -
          planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv)
            e₁ e₂ y| ≤ 1 * ‖x - y‖ := fun e₁ e₂ he₁ he₂ _ x y hx1 hx2 hy1 hy2 => by
    rw [hpc e₁ e₂ x hx1 hx2, hpc e₁ e₂ y hy1 hy2]
    have := (planeComp2_tanMetric_bound_lip (R := R) hε.le he₁ he₂ hr0).2 x y hx1 hx2 hy1 hy2
    have h16 : 16 * ε / r₀ ≤ 1 := by rw [div_le_iff₀ hr0]; linarith
    exact this.trans (mul_le_mul_of_nonneg_right h16 (norm_nonneg _))
  have hJ : HasSym2JacksonBound (quadIndex 1 0)
      (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv) 0 2 r₀ R := by
    intro e₁ e₂ he₁ he₂ he₁₂ r hr K
    obtain ⟨a', b', hab'⟩ := tanMetric_hasSym2JacksonBound (ε := ε) (R := R) (σ := 2) hr0
      e₁ e₂ he₁ he₂ he₁₂ r hr K
    refine ⟨a', b', fun φ => ?_⟩
    have hn : ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r := by
      rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
        Real.norm_of_nonneg (hr0.le.trans hr.1)]
    rw [hpc e₁ e₂ _ (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)]; exact hab' φ
  have hdata : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
        |sym2TensorXRayIntegral (quadIndex 1 0) (tanMetric ε) c.γ c.γ'| ≤
          rho (quadIndex 1 0) r₀ ^ 2 * δ :=
    fun x hx y hy c hmin _ => by rw [hrho]; exact tanMetric_data_le hε.le hx hy c hmin
  have hval : tanMetric ε (r₀ • b) a a = ε * r₀ ^ 2 := by
    simp only [tanMetric_apply, real_inner_self_eq_norm_sq, ha, norm_smul, hb,
      real_inner_smul_left, Real.norm_of_nonneg hr0.le]
    rw [real_inner_comm a b, hab]; ring
  exact ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, Dv, hv0, hDv0, hG, hL, hJ, hdata, hval,
    himp hG hL hJ (fun x hx y hy c hm hc _ => hdata x hx y hy c hm hc) hδ hδδ₀⟩

end GaugeFixed

section NonzeroGauge

/-- A function on `[t, R]` with zero derivative on `[t, R)` and value `0` at `R` vanishes. -/
theorem eq_zero_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t R : ℝ} (htR : t ≤ R) (hc : ContinuousOn f (Icc t R))
    (hd : ∀ s ∈ Ico t R, HasDerivAt f 0 s) (hR : f R = 0) : f t = 0 := by
  have := constant_of_has_deriv_right_zero hc (fun s hs => (hd s hs).hasDerivWithinAt) R
    ⟨htR, le_rfl⟩
  rw [hR] at this; exact this.symm

omit [CompleteSpace V] in
/-- Radial part of the uniqueness: `⟨u x, x⟩ = 0`. -/
theorem flatLie_radial_part {R : ℝ} {u : V → V} {Du : V → V →L[ℝ] V}
    (hu : ContinuousOn u (Metric.closedBall 0 R \ {0}))
    (hd : ∀ x ∈ Metric.ball (0 : V) R \ {0}, HasFDerivAt u (Du x) x)
    (h0 : ∀ x ∈ Metric.sphere (0 : V) R, u x = 0)
    (hL : ∀ x ∈ Metric.ball (0 : V) R \ {0}, ∀ w,
      inner ℝ (Du x x) w + inner ℝ (Du x w) x = 0) :
    ∀ x ∈ Metric.closedBall (0 : V) R \ {0}, inner ℝ (u x) x = 0 := by
  intro x hx
  have hx0 : x ≠ 0 := hx.2
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxR : ‖x‖ ≤ R := by simpa using hx.1
  set ω : V := ‖x‖⁻¹ • x with hωdef
  have hω : ‖ω‖ = 1 := by
    rw [hωdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']
  have hxω : x = ‖x‖ • ω := by rw [hωdef, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  -- points of the ray
  have hray : ∀ s : ℝ, 0 < s → s ≤ R → s • ω ∈ Metric.closedBall (0 : V) R \ {0} := fun s hs hsR =>
    ⟨by simpa [norm_smul, hω, abs_of_pos hs] using hsR,
      by simpa [hs.ne'] using (fun h => by simp [h] at hω : ω ≠ 0)⟩
  have hrayo : ∀ s : ℝ, 0 < s → s < R → s • ω ∈ Metric.ball (0 : V) R \ {0} := fun s hs hsR =>
    ⟨by simpa [norm_smul, hω, abs_of_pos hs] using hsR, (hray s hs hsR.le).2⟩
  have hsph : R • ω ∈ Metric.sphere (0 : V) R := by
    simp [norm_smul, hω, abs_of_pos (hnx.trans_le hxR)]
  have hpath : ∀ s : ℝ, HasDerivAt (fun r : ℝ => r • ω) ω s := fun s => by
    simpa using (hasDerivAt_id s).smul_const ω
  have hcont_ray : ∀ t, 0 < t → ContinuousOn (fun s : ℝ => u (s • ω)) (Icc t R) := fun t ht =>
    hu.comp (continuous_id.smul continuous_const).continuousOn
      (fun s hs => hray s (ht.trans_le hs.1) hs.2)
  -- Step 1: the radial part vanishes along every ray.
  have hrad : ∀ y ∈ Metric.ball (0 : V) R \ {0}, inner ℝ (Du y y) y = 0 := fun y hy => by
    have := hL y hy y; linarith
  have h1 : ∀ t, 0 < t → t ≤ R → inner ℝ (u (t • ω)) ω = 0 := by
    intro t ht htR
    refine eq_zero_of_hasDerivAt_zero (f := fun s => inner ℝ (u (s • ω)) ω) htR
      ((hcont_ray t ht).inner continuousOn_const) (fun s hs => ?_)
      (by rw [h0 _ hsph, inner_zero_left])
    have hs0 : 0 < s := ht.trans_le hs.1
    have hdu := (hd _ (hrayo s hs0 hs.2)).comp_hasDerivAt s (hpath s)
    have := hdu.inner (𝕜 := ℝ) (hasDerivAt_const s ω)
    refine HasDerivAt.congr_deriv this ?_
    rw [inner_zero_right, zero_add]
    have hr := hrad _ (hrayo s hs0 hs.2)
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hr
    have : s * (s * inner ℝ ((Du (s • ω)) ω) ω) = 0 := hr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs0.ne'
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hs0.ne'
      · exact h'
  have := h1 ‖x‖ hnx hxR
  rw [hxω, inner_smul_right, this, mul_zero]

omit [CompleteSpace V] in
/-- **Uniqueness of the flat radial gauge.** A vector field `u`, `C¹` on `B_R \ {0}` and
continuous up to the sphere, vanishing on the sphere, whose flat Lie derivative has zero radial
row (`⟨Du x x, w⟩ + ⟨Du x w, x⟩ = 0`), vanishes on `B̄_R \ {0}`. -/
theorem eq_zero_of_flatLie_radial_eq_zero {R : ℝ} {u : V → V} {Du : V → V →L[ℝ] V}
    (hu : ContinuousOn u (Metric.closedBall 0 R \ {0}))
    (hd : ∀ x ∈ Metric.ball (0 : V) R \ {0}, HasFDerivAt u (Du x) x)
    (h0 : ∀ x ∈ Metric.sphere (0 : V) R, u x = 0)
    (hL : ∀ x ∈ Metric.ball (0 : V) R \ {0}, ∀ w,
      inner ℝ (Du x x) w + inner ℝ (Du x w) x = 0) :
    ∀ x ∈ Metric.closedBall (0 : V) R \ {0}, u x = 0 := by
  have hrad0 := flatLie_radial_part hu hd h0 hL
  -- Step 2: `Du y y = u y` inside.
  have hfix : ∀ y ∈ Metric.ball (0 : V) R \ {0}, Du y y = u y := by
    intro y hy
    have hopen : IsOpen (Metric.ball (0 : V) R \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
    have hg0 : (fun z => inner ℝ (u z) z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz =>
        hrad0 z ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩
    have hG := (hd y hy).inner (𝕜 := ℝ) (hasFDerivAt_id y)
    have hZ : HasFDerivAt (fun z => inner ℝ (u z) z) (0 : V →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hg0
    have hEq := hG.unique hZ
    refine ext_inner_right ℝ fun w => ?_
    have hw := congrArg (fun L : V →L[ℝ] ℝ => L w) hEq
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      zero_apply] at hw
    have := hL y hy w
    simp only [id] at hw
    linarith
  -- Step 3: `s⁻¹ u(s ω)` is constant along each ray.
  intro x hx
  have hx0 : x ≠ 0 := hx.2
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxR : ‖x‖ ≤ R := by simpa using hx.1
  set ω : V := ‖x‖⁻¹ • x with hωdef
  have hω : ‖ω‖ = 1 := by
    rw [hωdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']
  have hxω : x = ‖x‖ • ω := by rw [hωdef, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  have hray : ∀ s : ℝ, 0 < s → s ≤ R → s • ω ∈ Metric.closedBall (0 : V) R \ {0} := fun s hs hsR =>
    ⟨by simpa [norm_smul, hω, abs_of_pos hs] using hsR, by simp [hs.ne', hω0]⟩
  have hrayo : ∀ s : ℝ, 0 < s → s < R → s • ω ∈ Metric.ball (0 : V) R \ {0} := fun s hs hsR =>
    ⟨by simpa [norm_smul, hω, abs_of_pos hs] using hsR, (hray s hs hsR.le).2⟩
  have hsph : R • ω ∈ Metric.sphere (0 : V) R := by
    simp [norm_smul, hω, abs_of_pos (hnx.trans_le hxR)]
  have hpath : ∀ s : ℝ, HasDerivAt (fun r : ℝ => r • ω) ω s := fun s => by
    simpa using (hasDerivAt_id s).smul_const ω
  have hk := eq_zero_of_hasDerivAt_zero (f := fun s : ℝ => s⁻¹ • u (s • ω)) hxR
    (ContinuousOn.smul (continuousOn_inv₀.mono fun s hs => (hnx.trans_le hs.1).ne')
      (hu.comp (continuous_id.smul continuous_const).continuousOn
        fun s hs => hray s (hnx.trans_le hs.1) hs.2))
    (fun s hs => by
      have hs0 : 0 < s := hnx.trans_le hs.1
      have hdu := (hd _ (hrayo s hs0 hs.2)).comp_hasDerivAt s (hpath s)
      have := (hasDerivAt_inv hs0.ne').smul hdu
      refine HasDerivAt.congr_deriv this ?_
      have hf := hfix _ (hrayo s hs0 hs.2)
      rw [map_smul] at hf
      simp only [Function.comp_apply]
      have : (Du (s • ω)) ω = s⁻¹ • u (s • ω) := by
        rw [← hf, inv_smul_smul₀ hs0.ne']
      rw [this, smul_smul]
      have : -(s ^ 2)⁻¹ • u (s • ω) + (s⁻¹ * s⁻¹) • u (s • ω) = 0 := by
        rw [← add_smul]; field_simp; simp
      rw [add_comm]; exact this)
    (by rw [h0 _ hsph, smul_zero])
  rw [← hxω] at hk
  exact (smul_eq_zero.1 hk).resolve_left (inv_ne_zero hnx.ne')

/-! ### A witness with a non-zero gauge -/

omit [CompleteSpace V] in
/-- The field `w(x) = ((‖x‖² - R²)/2) a`, zero on the sphere of radius `R`. -/
def quadField (a : V) (R : ℝ) (x : V) : V := (2⁻¹ * (‖x‖ ^ 2 - R ^ 2)) • a

omit [CompleteSpace V] in
/-- Its derivative `d ↦ ⟨x, d⟩ a`. -/
def quadFieldD (a : V) (x : V) : V →L[ℝ] V :=
  ContinuousLinearMap.smulRightL ℝ V V (innerBil x) a

omit [CompleteSpace V] in
theorem quadFieldD_apply (a x d : V) : quadFieldD a x d = inner ℝ x d • a := by
  simp [quadFieldD, innerBil_apply]

omit [CompleteSpace V] in
theorem hasFDerivAt_quadField (a : V) (R : ℝ) (x : V) :
    HasFDerivAt (quadField a R) (quadFieldD a x) x := by
  have h1 := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (R ^ 2)).const_mul
    (2⁻¹ : ℝ)).smul_const a
  refine h1.congr_fderiv ?_
  ext d
  simp [quadFieldD_apply]

omit [CompleteSpace V] in
theorem continuous_quadField (a : V) (R : ℝ) : Continuous (quadField a R) := by
  unfold quadField; fun_prop

omit [CompleteSpace V] in
theorem continuous_quadFieldD (a : V) : Continuous (quadFieldD a) :=
  ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp innerBil.continuous).clm_apply
    continuous_const

set_option synthInstance.maxHeartbeats 400000 in
-- instance search on the bilinear-form space `V →L[ℝ] V →L[ℝ] ℝ` exceeds the default limit
omit [CompleteSpace V] in
/-- The flat Lie derivative of `quadField a R`: `(u, w) ↦ ⟨x, u⟩⟨a, w⟩ + ⟨a, u⟩⟨x, w⟩`. -/
def liePart (a x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) innerBil (quadFieldD a x) +
    (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) innerBil (quadFieldD a x)).flip

set_option synthInstance.maxHeartbeats 400000 in
-- instance search on the bilinear-form space `V →L[ℝ] V →L[ℝ] ℝ` exceeds the default limit
omit [CompleteSpace V] in
theorem liePart_apply (a x u w : V) :
    liePart a x u w = inner ℝ x u * inner ℝ a w + inner ℝ a u * inner ℝ x w := by
  simp only [liePart, add_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.flip_apply, quadFieldD_apply, map_smul,
    innerBil_apply, smul_apply, smul_eq_mul]
  ring

set_option synthInstance.maxHeartbeats 400000 in
-- instance search on the bilinear-form space `V →L[ℝ] V →L[ℝ] ℝ` exceeds the default limit
omit [CompleteSpace V] in
theorem continuous_liePart (a : V) : Continuous (liePart a : V → V →L[ℝ] V →L[ℝ] ℝ) := by
  have : ContinuousAdd (V →L[ℝ] V →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (V →L[ℝ] V →L[ℝ] ℝ)).toContinuousAdd
  have hA : Continuous fun x : V =>
      ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) innerBil (quadFieldD a x) :=
    (ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) innerBil).continuous.comp
      (continuous_quadFieldD a)
  exact hA.add ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp hA)

omit [CompleteSpace V] in
theorem liePart_symm (a x u w : V) : liePart a x u w = liePart a x w u := by
  rw [liePart_apply, liePart_apply]; ring

omit [CompleteSpace V] in
/-- `h = tanMetric ε + L_w δ` with `w = quadField a R`. -/
def tanLie (ε : ℝ) (a x : V) : V →L[ℝ] V →L[ℝ] ℝ := tanMetric ε x + liePart a x

omit [CompleteSpace V] in
/-- Its first derivative. -/
def tanLieDh (ε : ℝ) (a x u w : V) : V →L[ℝ] ℝ :=
  tanDh ε x u w + (inner ℝ a w • innerSL ℝ u + inner ℝ a u • innerSL ℝ w)

omit [CompleteSpace V] in
theorem tanLie_apply (ε : ℝ) (a x u w : V) :
    tanLie ε a x u w = tanMetric ε x u w + liePart a x u w := by
  simp only [tanLie, add_apply]

omit [CompleteSpace V] in
theorem hasFDerivAt_liePart (a x u w : V) :
    HasFDerivAt (fun y => liePart a y u w)
      (inner ℝ a w • innerSL ℝ u + inner ℝ a u • innerSL ℝ w) x := by
  have e : (fun y => liePart a y u w) =
      fun y => innerSL ℝ u y * inner ℝ a w + inner ℝ a u * innerSL ℝ w y := by
    funext y; rw [liePart_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_comm u y, real_inner_comm w y]
  rw [e]
  refine (((innerSL ℝ u).hasFDerivAt.mul_const (inner ℝ a w)).add
    ((innerSL ℝ w).hasFDerivAt.const_mul (inner ℝ a u))).congr_fderiv ?_
  ext d; simp only [add_apply, smul_apply, smul_eq_mul]

theorem tanLie_isC2 (ε R : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    IsC2Sym2TensorOnBall (tanLie ε a) (tanLieDh ε a) (tanD2h ε) R where
  symm x _ u w := by
    rw [tanLie_apply, tanLie_apply, (tanMetric_gauge ε x).1 u w, liePart_symm]
  cont_h := by
    have : ContinuousAdd (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      (inferInstance : IsTopologicalAddGroup
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).toContinuousAdd
    exact ((continuous_tanMetric ε).add (continuous_liePart a)).continuousOn
  hasFDeriv_h x _ u w := by
    have := (hasFDerivAt_tanMetric ε x u w).add (hasFDerivAt_liePart a x u w)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).hasFDerivWithinAt
    exact tanLie_apply ε a y u w
  hasFDeriv_Dh x _ d u w := by
    have := (hasFDerivAt_tanDh ε x d u w).add_const
      ((inner ℝ a w • innerSL ℝ u + inner ℝ a u • innerSL ℝ w) d)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).hasFDerivWithinAt
    simp only [tanLieDh, add_apply]
  cont_Dh u w := by
    have : Continuous fun x : EuclideanSpace ℝ (Fin 3) => tanLieDh ε a x u w := by
      unfold tanLieDh tanDh
      fun_prop
    exact this.continuousOn
  cont_D2h d u w := continuousOn_const

/-- The radial derivative of the constant index `n ≡ 1` vanishes. -/
theorem nprime_eq_zero {n' : ℝ → ℝ} {R : ℝ}
    (hn' : ∀ r ∈ Ioo 0 R, HasDerivAt (quadIndex 1 0) (n' r) r) :
    ∀ r ∈ Ioo 0 R, n' r = 0 := fun r hr => by
  have hc : quadIndex 1 0 = fun _ => (1 : ℝ) := by funext s; simp [quadIndex]
  have := hn' r hr
  rw [hc] at this
  exact this.unique (hasDerivAt_const r 1)

omit [CompleteSpace V] in
/-- With `n ≡ 1`, `L_w g₀` for `w = quadField a R` is `liePart a` on `B̄_R \ {0}`. -/
theorem conformalLieDerivCLM_quadField {n' : ℝ → ℝ} {R : ℝ} {a : V}
    (hn' : ∀ r ∈ Ioo 0 R, n' r = 0) {v : V → V} {Dv : V → V →L[ℝ] V} {x : V}
    (hx : x ∈ Metric.closedBall (0 : V) R \ {0}) (hv : v x = quadField a R x)
    (hDv : Dv x = quadFieldD a x) :
    conformalLieDerivCLM (quadIndex 1 0) n' v Dv x = liePart a x := by
  have hxR : ‖x‖ ≤ R := by simpa using hx.1
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
  have hterm : n' ‖x‖ * inner ℝ (v x) x = 0 := by
    rcases hxR.lt_or_eq with h | h
    · rw [hn' _ ⟨hx0, h⟩, zero_mul]
    · rw [hv, quadField, h, sub_self, mul_zero, zero_smul, inner_zero_left, mul_zero]
  ext u w
  rw [conformalLieDerivCLM_apply, conformalLieDeriv, liePart_apply, hDv, quadFieldD_apply,
    quadFieldD_apply, inner_smul_left, inner_smul_left]
  simp only [quadIndex, zero_mul, add_zero, one_pow, one_mul, mul_one, conj_trivial]
  have : 2 * n' ‖x‖ * (inner ℝ (v x) x / ‖x‖) * inner ℝ u w = 0 := by
    rw [show 2 * n' ‖x‖ * (inner ℝ (v x) x / ‖x‖) * inner ℝ u w =
      2 * (n' ‖x‖ * inner ℝ (v x) x) / ‖x‖ * inner ℝ u w by ring, hterm]; simp
  rw [this, zero_add]; ring

/-- **A B1b witness with a non-zero gauge (ℝ³).** Take `n ≡ 1` and
`h = tanMetric ε + L_w g₀` with `w(x) = ((‖x‖² - R²)/2) a` (`tanLie ε a`). Then D9's radial gauge
potential of `h` is `w` itself on `B̄_R \ {0}` (not zero when `a ≠ 0`), its derivative is that of
`w`, the gauged remainder `h - L_w g₀` is `tanMetric ε` on the shell, and the gauge-fixed
result `curved_herglotz_sym2_shell_gauge_stability_3D` applies with `G = L = 1`, `(A, σ) = (0, 2)`.
The data of `h` is asked only on gauge-invariant curves; on those the `L_w g₀` part drops out. -/
theorem tanLie_shell_gauge_example_3D {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R)
    (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ n' : ℝ → ℝ, (∀ r ∈ Ioo 0 R, HasDerivAt (quadIndex 1 0) (n' r) r) ∧
    ∀ ε' > 0, ∃ δ₀ > 0, ∃ ε > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
    ∃ Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        radialGaugePotential (quadIndex 1 0) (tanLie ε a) (tanLieDh ε a) R x =
          quadField a R x) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, Dv x = quadFieldD a x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        gaugeRem (quadIndex 1 0) n' (tanLie ε a)
          (radialGaugePotential (quadIndex 1 0) (tanLie ε a) (tanLieDh ε a) R) Dv x =
            tanMetric ε x) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        ∀ u w : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖w‖ = 1 →
          |tanLie ε a x u w - conformalLieDeriv (quadIndex 1 0) n'
            (radialGaugePotential (quadIndex 1 0) (tanLie ε a) (tanLieDh ε a) R) Dv x u w| ≤
            ε' * (quadIndex 1 0 ‖x‖ ^ 4 * ‖x‖ ^ 2) := by
  have hr0 := hr₀.1
  obtain ⟨n', hn', hmain⟩ := curved_herglotz_sym2_shell_gauge_stability_3D hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 0) hR one_pos le_rfl) hr₀ 1 1 0 2
    (by norm_num) (by norm_num)
  have hn0 := nprime_eq_zero hn'
  refine ⟨n', hn', fun ε' hε' => ?_⟩
  obtain ⟨δ₀, hδ₀, hm⟩ := hmain ε' hε'
  set ε := min (min (1 / 4) (r₀ / 16)) (δ₀ * r₀ ^ 2 / (2 * R ^ 3)) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε2 : ε ≤ r₀ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ δ₀ * r₀ ^ 2 / (2 * R ^ 3) := min_le_right _ _
  set δ := 2 * ε * R ^ 3 / r₀ ^ 2 with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδdef, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hε3
    linarith
  have hrho : rho (quadIndex 1 0) r₀ ^ 2 * δ = 2 * ε * R ^ 3 := by
    simp only [rho, quadIndex, hδdef]; field_simp; ring
  obtain ⟨Dv, hv_c, hDv_c, hv_d, hv_sph, hgauge, himp⟩ :=
    hm (tanLie ε a) (tanLieDh ε a) (tanD2h ε) δ (tanLie_isC2 ε R a)
  set v := radialGaugePotential (quadIndex 1 0) (tanLie ε a) (tanLieDh ε a) R
  have hn1 : ∀ r : ℝ, quadIndex 1 0 r = 1 := fun r => by simp [quadIndex]
  -- `v - w` has zero flat radial row, so it vanishes (`eq_zero_of_flatLie_radial_eq_zero`).
  have hflat : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, ∀ w,
      inner ℝ ((Dv x - quadFieldD a x) x) w + inner ℝ ((Dv x - quadFieldD a x) w) x = 0 := by
    intro x hx w
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hxR : ‖x‖ < R := by simpa using hx.1
    have hg := hgauge x ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩ w
    rw [conformalLieDeriv, hn0 _ ⟨hx0, hxR⟩, hn1, tanLie_apply, (tanMetric_gauge ε x).2,
      liePart_apply] at hg
    simp only [mul_zero, zero_mul, one_pow, one_mul, zero_add] at hg
    simp only [sub_apply, inner_sub_left, quadFieldD_apply, real_inner_smul_left]
    linear_combination hg
  have hu0 := eq_zero_of_flatLie_radial_eq_zero (u := fun x => v x - quadField a R x)
    (Du := fun x => Dv x - quadFieldD a x)
    (hv_c.sub (continuous_quadField a R).continuousOn)
    (fun x hx => (hv_d x hx).sub (hasFDerivAt_quadField a R x))
    (fun x hx => by
      have hxR : ‖x‖ = R := by simpa using hx
      simp only [hv_sph x hx, quadField, hxR, sub_self, mul_zero, zero_smul])
    hflat
  have hvq : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      v x = quadField a R x := fun x hx => sub_eq_zero.1 (hu0 x hx)
  have hDvq : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      Dv x = quadFieldD a x := by
    have hopen : EqOn Dv (quadFieldD a) (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}) := by
      intro x hx
      have hU : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} ∈ 𝓝 x :=
        (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hx
      have hev : v =ᶠ[𝓝 x] quadField a R := Filter.mem_of_superset hU fun y hy =>
        hvq y ⟨Metric.ball_subset_closedBall hy.1, hy.2⟩
      exact (hv_d x hx).unique ((hasFDerivAt_quadField a R x).congr_of_eventuallyEq hev)
    exact hopen.of_subset_closure hDv_c (continuous_quadFieldD a).continuousOn
      (fun y hy => ⟨Metric.ball_subset_closedBall hy.1, hy.2⟩) closedBall_diff_zero_subset_closure
  have hrem : ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      gaugeRem (quadIndex 1 0) n' (tanLie ε a) v Dv x = tanMetric ε x := by
    intro x hx1 hx2
    have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} :=
      ⟨by simpa using hx2, fun h0 => by rw [h0, norm_zero] at hx1; linarith⟩
    have hL := conformalLieDerivCLM_quadField hn0 hx (hvq x hx) (hDvq x hx)
    ext u w
    rw [gaugeRem_apply, ← conformalLieDerivCLM_apply, hL, tanLie_apply]; ring
  have hpc : ∀ e₁ e₂ (x : EuclideanSpace ℝ (Fin 3)), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanLie ε a) v Dv) e₁ e₂ x =
        planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ x := fun e₁ e₂ x hx1 hx2 => by
    simp only [planeComp2, hrem x hx1 hx2]
  have hG : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        |planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanLie ε a) v Dv)
          e₁ e₂ x| ≤ 1 := fun e₁ e₂ he₁ he₂ _ x hx1 hx2 => by
    rw [hpc e₁ e₂ x hx1 hx2]
    have := (planeComp2_tanMetric_bound_lip (R := R) hε.le he₁ he₂ hr0).1 x hx1 hx2
    have hε1 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hL : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
        |planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanLie ε a) v Dv)
            e₁ e₂ x -
          planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanLie ε a) v Dv)
            e₁ e₂ y| ≤ 1 * ‖x - y‖ := fun e₁ e₂ he₁ he₂ _ x y hx1 hx2 hy1 hy2 => by
    rw [hpc e₁ e₂ x hx1 hx2, hpc e₁ e₂ y hy1 hy2]
    have := (planeComp2_tanMetric_bound_lip (R := R) hε.le he₁ he₂ hr0).2 x y hx1 hx2 hy1 hy2
    have h16 : 16 * ε / r₀ ≤ 1 := by rw [div_le_iff₀ hr0]; linarith
    exact this.trans (mul_le_mul_of_nonneg_right h16 (norm_nonneg _))
  have hJ : HasSym2JacksonBound (quadIndex 1 0)
      (gaugeRem (quadIndex 1 0) n' (tanLie ε a) v Dv) 0 2 r₀ R := by
    intro e₁ e₂ he₁ he₂ he₁₂ r hr K
    obtain ⟨a', b', hab'⟩ := tanMetric_hasSym2JacksonBound (ε := ε) (R := R) (σ := 2) hr0
      e₁ e₂ he₁ he₂ he₁₂ r hr K
    refine ⟨a', b', fun φ => ?_⟩
    have hn : ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r := by
      rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
        Real.norm_of_nonneg (hr0.le.trans hr.1)]
    rw [hpc e₁ e₂ _ (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)]; exact hab' φ
  -- Data on gauge-invariant curves: the `L_w g₀` part integrates to zero.
  have hnc : ContinuousOn (quadIndex 1 0) (Icc r₀ R) := by
    exact (show Continuous (quadIndex 1 0) by unfold quadIndex; fun_prop).continuousOn
  have hnpos : ∀ r ∈ Icc r₀ R, 0 < quadIndex 1 0 r := fun r _ => by rw [hn1]; exact one_pos
  have hdata : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) → IsGaugeInvCurve (quadIndex 1 0) n' R r₀ c.γ c.γ' →
        |sym2TensorXRayIntegral (quadIndex 1 0) (tanLie ε a) c.γ c.γ'| ≤
          rho (quadIndex 1 0) r₀ ^ 2 * δ := by
    intro x hx y hy c hmin hc hgi
    have hI0 := hgi (quadField a R) (quadFieldD a) (continuous_quadField a R).continuousOn
      (continuous_quadFieldD a).continuousOn (fun z _ => hasFDerivAt_quadField a R z)
      (fun z hz => by
        have hzR : ‖z‖ = R := by simpa using hz
        simp only [quadField, hzR, sub_self, mul_zero, zero_smul])
    have hint_T := sym2TensorXRayIntegral_intervalIntegrable_shell hnc hnpos
      (continuous_tanMetric ε).continuousOn c hc
    have hint_P := sym2TensorXRayIntegral_intervalIntegrable_shell hnc hnpos
      (continuous_liePart a).continuousOn c hc
    have hPL : sym2TensorXRayIntegral (quadIndex 1 0) (liePart a) c.γ c.γ' =
        sym2TensorXRayIntegral (quadIndex 1 0)
          (conformalLieDerivCLM (quadIndex 1 0) n' (quadField a R) (quadFieldD a)) c.γ c.γ' := by
      simp only [sym2TensorXRayIntegral]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hγ : c.γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} :=
        ⟨by simpa using c.in_ball t ht, fun h0 => by
          have := hc t ht; rw [h0, norm_zero] at this; linarith⟩
      rw [conformalLieDerivCLM_quadField hn0 hγ rfl rfl]
    have hsplit : sym2TensorXRayIntegral (quadIndex 1 0) (tanLie ε a) c.γ c.γ' =
        sym2TensorXRayIntegral (quadIndex 1 0) (tanMetric ε) c.γ c.γ' +
          sym2TensorXRayIntegral (quadIndex 1 0) (liePart a) c.γ c.γ' := by
      simp only [sym2TensorXRayIntegral]
      rw [← intervalIntegral.integral_add hint_T hint_P]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [tanLie_apply]; ring
    rw [hsplit, hPL, hI0, add_zero, hrho]
    exact tanMetric_data_le hε.le hx hy c hmin
  exact ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, Dv, hvq, hDvq, hrem, himp hG hL hJ hdata hδ hδδ₀⟩

end NonzeroGauge

end MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D
