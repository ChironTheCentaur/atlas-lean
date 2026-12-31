/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D

/-!
# Curved-Metric 3D Herglotz Symmetric 2-Tensor Geodesic X-Ray Rigidity

Proves coordinate-free **arbitrary-amplitude (non-near-flat) 3D curved-metric symmetric 2-tensor
geodesic X-ray rigidity** (s-injectivity of the linearized boundary distance operator `I₂`, with
a potential that is `C¹` away from the origin and continuous at it) on any `C²` simple Herglotz
radial ball `(B_R, g₀ = n(‖x‖)² |dx|²)`:

If a `C²` symmetric bilinear 2-tensor field `h` on `Metric.closedBall 0 R` has vanishing geodesic
X-ray integral `I₂ h(c) = ∫₀¹ h(c.γ t)(c.γ' t, c.γ' t) / (n(‖c.γ t‖) ‖c.γ' t‖) dt = 0` along every
length-minimizing `C¹` boundary-to-boundary curve `c` in `(B_R, g₀)`, then there exists a `C¹`
potential vector field `v` on `Metric.closedBall 0 R \ {0}` vanishing on `Metric.sphere 0 R` such
that `h = L_v g₀` on `Metric.ball 0 R \ {0}` and `v` extends continuously across the origin `0`.

## References

* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, Inverse and Ill-Posed Problems
  Series, VSP, Utrecht, 1994.
* G. P. Paternain, M. Salo, G. Uhlmann, *Tensor tomography on surfaces*, Invent. Math. 193
  (2013), 229–247.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: 2-tensor geodesic X-ray transform, conformal Lie derivative & algebraic lemmas -/

omit [CompleteSpace V] in
/-- Intrinsic curved-metric symmetric 2-tensor geodesic X-ray integral
`I₂ h(γ, γ') = ∫₀¹ h(γ t)(γ' t, γ' t) / (n(‖γ t‖) ‖γ' t‖) dt`, equal to twice the first variation
`(d/dε)|_{ε=0} L_{g₀ + ε h}(γ)` of Riemannian arc length around `g₀ = n(‖x‖)² |dx|²`. -/
def sym2TensorXRayIntegral (n : ℝ → ℝ) (h : V → V →L[ℝ] V →L[ℝ] ℝ) (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, h (γ t) (γ' t) (γ' t) / (n ‖γ t‖ * ‖γ' t‖)

omit [CompleteSpace V] in
/-- Conformal Lie derivative `(L_v g₀)(x)(u, w)` of `g₀ = n(‖x‖)² |dx|²` along a `C¹` vector field
`v` with Fréchet derivative `Dv` at `x ≠ 0`. -/
def conformalLieDeriv (n n' : ℝ → ℝ) (v : V → V) (Dv : V → V →L[ℝ] V) (x u w : V) : ℝ :=
  2 * n ‖x‖ * n' ‖x‖ * (inner ℝ (v x) x / ‖x‖) * inner ℝ u w +
    n ‖x‖ ^ 2 * (inner ℝ (Dv x u) w + inner ℝ (Dv x w) u)

omit [CompleteSpace V] in
/-- Continuous bilinear form packaging `conformalLieDeriv n n' v Dv x`. -/
def conformalLieDerivCLM (n n' : ℝ → ℝ) (v : V → V) (Dv : V → V →L[ℝ] V) (x : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let I : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ (E := V)
  let A : V →L[ℝ] V →L[ℝ] ℝ := ContinuousLinearMap.compL ℝ V V (V →L[ℝ] ℝ) I (Dv x)
  (2 * n ‖x‖ * n' ‖x‖ * (inner ℝ (v x) x / ‖x‖)) • I + (n ‖x‖ ^ 2) • (A + A.flip)

omit [CompleteSpace V] in
theorem conformalLieDerivCLM_apply (n n' : ℝ → ℝ) (v : V → V) (Dv : V → V →L[ℝ] V) (x u w : V) :
    conformalLieDerivCLM n n' v Dv x u w = conformalLieDeriv n n' v Dv x u w := by
  have hI : ∀ a b : V, (innerSL ℝ (E := V) : V →L[ℝ] V →L[ℝ] ℝ) a b = inner ℝ a b :=
    fun a b => innerSL_apply_apply ℝ a b
  simp only [conformalLieDerivCLM, conformalLieDeriv, add_apply, smul_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hI, smul_eq_mul, real_inner_comm]

omit [CompleteSpace V] in
theorem conformalLieDeriv_symm (n n' : ℝ → ℝ) (v : V → V) (Dv : V → V →L[ℝ] V) (x u w : V) :
    conformalLieDeriv n n' v Dv x u w = conformalLieDeriv n n' v Dv x w u := by
  simp only [conformalLieDeriv, real_inner_comm u w]; ring

/-- Radial derivative `n'(r) = (r ρ'(r) - ρ(r)) / r²` of `n(r) = ρ(r) / r` for `r > 0`. -/
theorem hasDerivAt_index_of_rho_deriv {n ρ' : ℝ → ℝ} {R r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hρd : ∀ s ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' s) (Icc 0 R) s) :
    HasDerivAt n ((r * ρ' r - rho n r) / r ^ 2) r := by
  have hρ_at : HasDerivAt (rho n) (ρ' r) r :=
    (hρd r ⟨hr0.le, hrR.le⟩).hasDerivAt (Icc_mem_nhds hr0 hrR)
  have hq : HasDerivAt (fun s => rho n s / s) ((ρ' r * r - rho n r * 1) / r ^ 2) r :=
    hρ_at.div (hasDerivAt_id' r) hr0.ne'
  have heq : n =ᶠ[𝓝 r] fun s => rho n s / s := by
    filter_upwards [Ioi_mem_nhds hr0] with s hs
    simp only [rho, mul_div_cancel_left₀ _ hs.ne']
  exact (hq.congr_of_eventuallyEq heq).congr_deriv (by ring)

omit [CompleteSpace V] in
/-- Polarization identity for a symmetric bilinear map in radial gauge: if `B x w = 0` for all `w`
and `B w w = 0` for all `w ⊥ x`, then `B u₁ u₂ = 0` for all `u₁, u₂ : V`. -/
theorem sym2_eq_zero_of_radial_gauge_and_tan_diag {x : V} (hx : x ≠ 0)
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ u w, B u w = B w u)
    (hrad : ∀ w, B x w = 0)
    (htan : ∀ w, inner ℝ x w = 0 → B w w = 0) (u₁ u₂ : V) :
    B u₁ u₂ = 0 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnx2 : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  let α₁ := inner ℝ u₁ x / ‖x‖ ^ 2
  let α₂ := inner ℝ u₂ x / ‖x‖ ^ 2
  let w₁ : V := u₁ - α₁ • x
  let w₂ : V := u₂ - α₂ • x
  have hw₁ : inner ℝ x w₁ = 0 := by
    dsimp only [w₁, α₁]
    rw [inner_sub_right, inner_smul_right, hnx2, real_inner_comm]
    field_simp [hnx.ne']; ring
  have hw₂ : inner ℝ x w₂ = 0 := by
    dsimp only [w₂, α₂]
    rw [inner_sub_right, inner_smul_right, hnx2, real_inner_comm]
    field_simp [hnx.ne']; ring
  have hw12 : inner ℝ x (w₁ + w₂) = 0 := by rw [inner_add_right, hw₁, hw₂, add_zero]
  have hB_ww : B w₁ w₂ = 0 := by
    have h0 := htan (w₁ + w₂) hw12
    have h1 := htan w₁ hw₁
    have h2 := htan w₂ hw₂
    simp only [map_add, add_apply] at h0
    rw [hsym w₂ w₁, h1, h2] at h0
    linarith
  have hu₁ : u₁ = w₁ + α₁ • x := by dsimp only [w₁]; abel
  have hu₂ : u₂ = w₂ + α₂ • x := by dsimp only [w₂]; abel
  rw [hu₁, hu₂]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hrad, hsym _ x, hB_ww]
  ring

/-- Great-circle harmonic oscillator uniqueness: `f' = g` and `g' = -f` force
`f θ = f 0 * cos θ + g 0 * sin θ` for all `θ : ℝ`. -/
theorem harmonic_oscillator_eq_cos_sin {f g : ℝ → ℝ}
    (hf : ∀ θ : ℝ, HasDerivAt f (g θ) θ)
    (hg : ∀ θ : ℝ, HasDerivAt g (-(f θ)) θ) (θ : ℝ) :
    f θ = f 0 * Real.cos θ + g 0 * Real.sin θ := by
  let A : ℝ → ℝ := fun t => f t * Real.cos t - g t * Real.sin t
  let B : ℝ → ℝ := fun t => f t * Real.sin t + g t * Real.cos t
  have hA_d : ∀ t : ℝ, HasDerivAt A 0 t := fun t => by
    have h1 := ((hf t).mul (Real.hasDerivAt_cos t)).sub ((hg t).mul (Real.hasDerivAt_sin t))
    exact h1.congr_deriv (by ring)
  have hB_d : ∀ t : ℝ, HasDerivAt B 0 t := fun t => by
    have h1 := ((hf t).mul (Real.hasDerivAt_sin t)).add ((hg t).mul (Real.hasDerivAt_cos t))
    exact h1.congr_deriv (by ring)
  have hA_const : A θ = A 0 := is_const_of_deriv_eq_zero (fun t => (hA_d t).differentiableAt)
    (fun t => (hA_d t).deriv) θ 0
  have hB_const : B θ = B 0 := is_const_of_deriv_eq_zero (fun t => (hB_d t).differentiableAt)
    (fun t => (hB_d t).deriv) θ 0
  have hA0 : A 0 = f 0 := by simp [A]
  have hB0 : B 0 = g 0 := by simp [B]
  have hsq := Real.sin_sq_add_cos_sq θ
  have hrec : f θ = A θ * Real.cos θ + B θ * Real.sin θ := by
    dsimp only [A, B]; linear_combination -f θ * hsq
  rw [hrec, hA_const, hB_const, hA0, hB0]

/-! ## Section 2: Fermat geodesic equation, gauge invariance & radial-gauge Clairaut evaluation -/

omit [CompleteSpace V] in
/-- Fermat's geodesic equation along each smooth branch (`s = +1` outgoing, `s = -1` incoming) of
a minimizing Clairaut geodesic `γ(a) = r_rad(s a) • u_dir(a)`. -/
theorem fermat_clairaut_branch_deriv {n ρ' : ℝ → ℝ} {R p Φ r_p : ℝ}
    {r_rad g_rad : ℝ → ℝ} {u₁ u₂ : V}
    (hp0 : 0 < p) (hrp : r_p ∈ Ioo 0 R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hρrp : rho n r_p = p)
    (hgrad_def : ∀ r, g_rad r = r * √(rhoE n R r ^ 2 - p ^ 2) / p)
    (hr_mem : ∀ β ∈ Ioo 0 Φ, r_rad β ∈ Ioo r_p R)
    (hr_deriv : ∀ β ∈ Ioo 0 Φ, HasDerivAt r_rad (g_rad (r_rad β)) β)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {a : ℝ} (ha : s * a ∈ Ioo 0 Φ) :
    let u_dir : ℝ → V := fun θ => Real.cos θ • u₁ + Real.sin θ • u₂
    let w_dir : ℝ → V := fun θ => (-Real.sin θ) • u₁ + Real.cos θ • u₂
    let r := r_rad (s * a)
    let n' : ℝ → ℝ := fun t => (t * ρ' t - rho n t) / t ^ 2
    HasDerivAt
      (fun θ =>
        ((s * √(rhoE n R (r_rad (s * θ)) ^ 2 - p ^ 2)) / r_rad (s * θ)) • u_dir θ +
          (p / r_rad (s * θ)) • w_dir θ)
      ((n' r * (r * rho n r / p)) • u_dir a) a := by
  intro u_dir w_dir r n'
  have hr_oo : r ∈ Ioo r_p R := hr_mem (s * a) ha
  have hr0 : 0 < r := hrp.1.trans hr_oo.1
  have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr_oo.2.le⟩
  have hρ_gt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr_oo.1
  have hsq_pos : 0 < rho n r ^ 2 - p ^ 2 := by nlinarith [hp0]
  have hrad_d : HasDerivAt (fun θ => r_rad (s * θ)) (s * g_rad r) a := by
    have h1 := (hr_deriv (s * a) ha).comp a ((hasDerivAt_id' a).const_mul s)
    exact h1.congr_deriv (by ring)
  have hρ_at : HasDerivAt (rho n) (ρ' r) r :=
    (hρd r hrI).hasDerivAt (Icc_mem_nhds hr0 hr_oo.2)
  have hρE_at : HasDerivAt (rhoE n R) (ρ' r) r := by
    refine hρ_at.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr0 hr_oo.2] with t ht
    exact rhoE_eq ⟨ht.1.le, ht.2.le⟩
  have hρ_comp : HasDerivAt (fun θ => rhoE n R (r_rad (s * θ))) (ρ' r * (s * g_rad r)) a :=
    HasDerivAt.comp (h₂ := rhoE n R) a hρE_at hrad_d
  have hsq_comp : HasDerivAt (fun θ => rhoE n R (r_rad (s * θ)) ^ 2 - p ^ 2)
      (2 * rho n r * (ρ' r * (s * g_rad r))) a := by
    have h1 := (hρ_comp.pow 2).sub_const (p ^ 2)
    rw [rhoE_eq hrI] at h1
    exact h1.congr_deriv (by ring)
  have hsqrt_comp : HasDerivAt (fun θ => √(rhoE n R (r_rad (s * θ)) ^ 2 - p ^ 2))
      ((rho n r * ρ' r * (s * g_rad r)) / √(rho n r ^ 2 - p ^ 2)) a := by
    have h1 := hsq_comp.sqrt (by rw [rhoE_eq hrI]; exact hsq_pos.ne')
    rw [rhoE_eq hrI] at h1
    exact h1.congr_deriv (by field_simp [(sqrt_pos.2 hsq_pos).ne'])
  have hc1_d : HasDerivAt
      (fun θ => (s * √(rhoE n R (r_rad (s * θ)) ^ 2 - p ^ 2)) / r_rad (s * θ))
      ((rho n r * ρ' r) / p - (rho n r ^ 2 - p ^ 2) / (r * p)) a := by
    have h1 := (hsqrt_comp.const_mul s).div hrad_d hr0.ne'
    rw [rhoE_eq hrI] at h1
    refine h1.congr_deriv ?_
    have hgr : g_rad r = r * √(rho n r ^ 2 - p ^ 2) / p := by
      rw [hgrad_def r, rhoE_eq hrI]
    have hrt : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 hsq_pos
    change (s * (rho n r * ρ' r * (s * g_rad r) / √(rho n r ^ 2 - p ^ 2)) * r -
        s * √(rho n r ^ 2 - p ^ 2) * (s * g_rad r)) / r ^ 2 = _
    rw [hgr]
    field_simp [hp0.ne', hr0.ne', hrt.ne']
    rw [Real.sq_sqrt hsq_pos.le]
    rcases hs with rfl | rfl <;> ring
  have hc2_d : HasDerivAt (fun θ => p / r_rad (s * θ))
      (-(s * √(rho n r ^ 2 - p ^ 2)) / r) a := by
    have h1 := (hasDerivAt_const a p).div hrad_d hr0.ne'
    refine h1.congr_deriv ?_
    have hgr : g_rad r = r * √(rho n r ^ 2 - p ^ 2) / p := by
      rw [hgrad_def r, rhoE_eq hrI]
    change (0 * r - p * (s * g_rad r)) / r ^ 2 = _
    rw [hgr]
    field_simp [hp0.ne', hr0.ne']; ring
  have hu_d : HasDerivAt u_dir (w_dir a) a :=
    ((Real.hasDerivAt_cos a).smul_const u₁).add ((Real.hasDerivAt_sin a).smul_const u₂)
  have hw_d : HasDerivAt w_dir (-(u_dir a)) a := by
    have h1 :=
      ((Real.hasDerivAt_sin a).neg.smul_const u₁).add ((Real.hasDerivAt_cos a).smul_const u₂)
    convert h1 using 1; dsimp only [u_dir]; module
  have hsum := (hc1_d.smul hu_d).add (hc2_d.smul hw_d)
  rw [rhoE_eq hrI] at hsum
  refine hsum.congr_deriv ?_
  have hcoef_u :
      ((rho n r * ρ' r) / p - (rho n r ^ 2 - p ^ 2) / (r * p)) - p / r =
        n' r * (r * rho n r / p) := by
    dsimp only [n']
    field_simp [hp0.ne', hr0.ne']; ring
  change (s * √(rho n r ^ 2 - p ^ 2) / r) • w_dir a +
      ((rho n r * ρ' r) / p - (rho n r ^ 2 - p ^ 2) / (r * p)) • u_dir a +
      ((p / r) • -(u_dir a) + (-(s * √(rho n r ^ 2 - p ^ 2)) / r) • w_dir a) =
    (n' r * (r * rho n r / p)) • u_dir a
  rw [← hcoef_u, smul_neg, ← neg_smul, sub_smul]
  have hw_cancel : (-(s * √(rho n r ^ 2 - p ^ 2)) / r) = -(s * √(rho n r ^ 2 - p ^ 2) / r) :=
    neg_div _ _
  rw [hw_cancel, neg_smul]; module

omit [CompleteSpace V] in
private theorem clairaut_sym2Tensor_gauge_zero {n ρ' r_rad : ℝ → ℝ} {R p Φ r_p r₀ : ℝ}
    {u₁ u₂ : V} {v : V → V} {Dv : V → V →L[ℝ] V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hp0 : 0 < p) (hrp : r_p ∈ Ioo 0 R) (hρrp : rho n r_p = p) (hΦI : Φ ∈ Ioo 0 (π / 2))
    (hu_norm : ∀ a : ℝ, ‖Real.cos a • u₁ + Real.sin a • u₂‖ = 1)
    (hr_cont : ContinuousOn r_rad (Icc 0 Φ)) (hr_Φ : r_rad Φ = R)
    (hr_mem_oo : ∀ β ∈ Ioo 0 Φ, r_rad β ∈ Ioo r_p R)
    (hr_deriv_at : ∀ β ∈ Ioo 0 Φ,
      HasDerivAt r_rad (r_rad β * √(rhoE n R (r_rad β) ^ 2 - p ^ 2) / p) β)
    (hRsym'_cont : ContinuousOn
      (fun a => if 0 ≤ a then r_rad a * √(rhoE n R (r_rad a) ^ 2 - p ^ 2) / p
        else -(r_rad (-a) * √(rhoE n R (r_rad (-a)) ^ 2 - p ^ 2) / p)) (Icc (-Φ) Φ))
    (hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, r_rad |a| ∈ Icc r_p R)
    (hvec_norm : ∀ a ∈ Icc (-Φ) Φ,
      ‖(if 0 ≤ a then r_rad a * √(rhoE n R (r_rad a) ^ 2 - p ^ 2) / p
          else -(r_rad (-a) * √(rhoE n R (r_rad (-a)) ^ 2 - p ^ 2) / p)) •
          (Real.cos a • u₁ + Real.sin a • u₂) +
        r_rad |a| • ((-Real.sin a) • u₁ + Real.cos a • u₂)‖ =
        r_rad |a| * rhoE n R (r_rad |a|) / p)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      let α : ℝ → ℝ := fun s => (2 * s - 1) * Φ
      let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
      let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
      let R_sym' : ℝ → ℝ := fun a =>
        if 0 ≤ a then r_rad a * √(rhoE n R (r_rad a) ^ 2 - p ^ 2) / p
        else -(r_rad (-a) * √(rhoE n R (r_rad (-a)) ^ 2 - p ^ 2) / p)
      n ‖r_rad |α t| • u_dir (α t)‖ *
        ‖(2 * Φ) • (R_sym' (α t) • u_dir (α t) + r_rad |α t| • w_dir (α t))‖ =
        (rhoE n R (r_rad |α t|) ^ 2 / p) * (2 * Φ))
    (hr₀p : r₀ < r_p)
    (hv_cont : ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hDv_cont : ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hv_deriv : ∀ z ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv z) z)
    (hv_bdry : ∀ z ∈ Metric.sphere (0 : V) R, v z = 0) :
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
    let g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
    let R_sym : ℝ → ℝ := fun a => r_rad |a|
    let R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
    let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
    let γ : ℝ → V := fun t => R_sym (α t) • u_dir (α t)
    let γ' : ℝ → V := fun t => (2 * Φ) • (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t))
    let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
    sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) γ γ' = 0 := by
  dsimp only
  have hcE := rhoE_continuous hR.le hn
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
  let g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
  let R_sym : ℝ → ℝ := fun a => r_rad |a|
  let R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  let hL := conformalLieDerivCLM n n' v Dv
  let tan_v : ℝ → V := fun a => R_sym' a • u_dir a + R_sym a • w_dir a
  let G_a : ℝ → ℝ := fun a =>
    (p / rhoE n R (R_sym a) ^ 2) * hL (R_sym a • u_dir a) (tan_v a) (tan_v a)
  let F_a : ℝ → ℝ := fun a =>
    (p / R_sym a ^ 2) * inner ℝ (v (R_sym a • u_dir a)) (tan_v a)
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht =>
    ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  have hRc : ContinuousOn R_sym (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
  have huc : ContinuousOn u_dir (Icc (-Φ) Φ) :=
    (Real.continuous_cos.continuousOn.smul continuousOn_const).add
      (Real.continuous_sin.continuousOn.smul continuousOn_const)
  have hwc : ContinuousOn w_dir (Icc (-Φ) Φ) :=
    (Real.continuous_sin.continuousOn.neg.smul continuousOn_const).add
      (Real.continuous_cos.continuousOn.smul continuousOn_const)
  have hγa_c : ContinuousOn (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ) := hRc.smul huc
  have hta_c : ContinuousOn tan_v (Icc (-Φ) Φ) := (hRsym'_cont.smul huc).add (hRc.smul hwc)
  have hρa_pos : ∀ a ∈ Icc (-Φ) Φ, 0 < rhoE n R (R_sym a) := fun a ha => by
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, (hRsym_mem a ha).2⟩
    rw [rhoE_eq hrI]
    have hge : p ≤ rho n (R_sym a) := by
      rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI (hRsym_mem a ha).1
    exact hp0.trans_le hge
  have hγa_ann : MapsTo (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ)
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun a ha => by
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hnrm : ‖R_sym a • u_dir a‖ = R_sym a := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact (hRsym_mem a ha).2
    · rw [Metric.mem_ball, dist_zero_right, hnrm]
      exact not_lt.2 (hr₀p.le.trans (hRsym_mem a ha).1)
  have hF_cont : ContinuousOn F_a (Icc (-Φ) Φ) := by
    have hc1 : ContinuousOn (fun a => p / R_sym a ^ 2) (Icc (-Φ) Φ) :=
      continuousOn_const.div (hRc.pow 2) fun a ha =>
        pow_ne_zero 2 (hrp.1.trans_le (hRsym_mem a ha).1).ne'
    exact hc1.mul ((hv_cont.comp hγa_c hγa_ann).inner hta_c)
  have hG_cont : ContinuousOn G_a (Icc (-Φ) Φ) := by
    have hc_p : ContinuousOn (fun a => p / rhoE n R (R_sym a) ^ 2) (Icc (-Φ) Φ) :=
      continuousOn_const.div ((hcE.continuousOn.comp hRc (mapsTo_univ _ _)).pow 2)
        fun a ha => pow_ne_zero 2 (hρa_pos a ha).ne'
    have hn_a : ContinuousOn (fun a => n (R_sym a)) (Icc (-Φ) Φ) :=
      hn.comp hRc fun a ha => ⟨(hrp.1.trans_le (hRsym_mem a ha).1).le, (hRsym_mem a ha).2⟩
    have hn'_a : ContinuousOn (fun a => n' (R_sym a)) (Icc (-Φ) Φ) := by
      have hρ'_a : ContinuousOn (fun a => ρ' (R_sym a)) (Icc (-Φ) Φ) :=
        hρ'c.comp hRc fun a ha => ⟨(hrp.1.trans_le (hRsym_mem a ha).1).le, (hRsym_mem a ha).2⟩
      have hρ_a : ContinuousOn (fun a => rho n (R_sym a)) (Icc (-Φ) Φ) := hRc.mul hn_a
      exact ((hRc.mul hρ'_a).sub hρ_a).div (hRc.pow 2) fun a ha =>
        pow_ne_zero 2 (hrp.1.trans_le (hRsym_mem a ha).1).ne'
    have hDv_a : ContinuousOn (fun a => Dv (R_sym a • u_dir a) (tan_v a)) (Icc (-Φ) Φ) :=
      (hDv_cont.comp hγa_c hγa_ann).clm_apply hta_c
    have hv_a : ContinuousOn (fun a => v (R_sym a • u_dir a)) (Icc (-Φ) Φ) :=
      hv_cont.comp hγa_c hγa_ann
    have hL_cont : ContinuousOn (fun a => hL (R_sym a • u_dir a) (tan_v a) (tan_v a))
        (Icc (-Φ) Φ) := by
      have heq : EqOn (fun a => hL (R_sym a • u_dir a) (tan_v a) (tan_v a))
          (fun a =>
            2 * n (R_sym a) * n' (R_sym a) *
              (inner ℝ (v (R_sym a • u_dir a)) (R_sym a • u_dir a) / R_sym a) *
              inner ℝ (tan_v a) (tan_v a) +
              n (R_sym a) ^ 2 * (2 * inner ℝ (Dv (R_sym a • u_dir a) (tan_v a)) (tan_v a)))
          (Icc (-Φ) Φ) := fun a ha => by
        have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
        have hnrm : ‖R_sym a • u_dir a‖ = R_sym a := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
        dsimp only [hL]; rw [conformalLieDerivCLM_apply, conformalLieDeriv, hnrm]; ring
      refine ContinuousOn.congr ?_ heq
      exact ((((continuousOn_const.mul hn_a).mul hn'_a).mul
        ((hv_a.inner hγa_c).div hRc fun a ha => (hrp.1.trans_le (hRsym_mem a ha).1).ne')).mul
        (hta_c.inner hta_c)).add
        ((hn_a.pow 2).mul (continuousOn_const.mul (hDv_a.inner hta_c)))
    exact hc_p.mul hL_cont
  have hF_deriv_branch : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ a : ℝ, s * a ∈ Ioo 0 Φ →
      HasDerivAt F_a (G_a a / 2) a := by
    intro s hs a ha
    have ha_Icc : a ∈ Icc (-Φ) Φ := by
      rcases hs with rfl | rfl
      · exact ⟨by linarith [ha.1, hΦI.1], by linarith [ha.2]⟩
      · exact ⟨by linarith [ha.2], by linarith [ha.1, hΦI.1]⟩
    have hr_oo : r_rad (s * a) ∈ Ioo r_p R := hr_mem_oo (s * a) ha
    have hr0 : 0 < r_rad (s * a) := hrp.1.trans hr_oo.1
    have hrI : r_rad (s * a) ∈ Icc 0 R := ⟨hr0.le, hr_oo.2.le⟩
    have habs_eq : ∀ᶠ θ in 𝓝 a, R_sym θ = r_rad (s * θ) := by
      rcases hs with rfl | rfl
      · filter_upwards [Ioi_mem_nhds (by simpa using ha.1 : 0 < a)] with θ hθ
        dsimp only [R_sym]; rw [abs_of_pos hθ, one_mul]
      · filter_upwards [Iio_mem_nhds (by linarith [ha.1] : a < 0)] with θ hθ
        dsimp only [R_sym]; rw [abs_of_neg hθ, neg_one_mul]
    have hvec_eq : ∀ᶠ θ in 𝓝 a,
        (p / R_sym θ ^ 2) • tan_v θ =
          ((s * √(rhoE n R (r_rad (s * θ)) ^ 2 - p ^ 2)) / r_rad (s * θ)) • u_dir θ +
            (p / r_rad (s * θ)) • w_dir θ := by
      rcases hs with rfl | rfl
      · filter_upwards [Ioo_mem_nhds (by simpa using ha.1 : 0 < a) (by simpa using ha.2 : a < Φ)]
          with θ hθ
        have hrθ0 : 0 < r_rad θ := hrp.1.trans (hr_mem_oo θ hθ).1
        dsimp only [tan_v, R_sym, R_sym', g_rad]
        simp only [abs_of_pos hθ.1, hθ.1.le, ↓reduceIte, one_mul]
        rw [smul_add, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [hp0.ne', hrθ0.ne']
      · filter_upwards [Ioo_mem_nhds (by linarith [ha.2] : -Φ < a) (by linarith [ha.1] : a < 0)]
          with θ hθ
        have hrθ0 : 0 < r_rad (-θ) :=
          hrp.1.trans (hr_mem_oo (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩).1
        dsimp only [tan_v, R_sym, R_sym', g_rad]
        simp only [abs_of_neg hθ.2, not_le.2 hθ.2, ↓reduceIte, neg_one_mul]
        rw [smul_add, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [hp0.ne', hrθ0.ne']
    have hF_ev : F_a =ᶠ[𝓝 a] fun θ =>
        inner ℝ (v (r_rad (s * θ) • u_dir θ))
          (((s * √(rhoE n R (r_rad (s * θ)) ^ 2 - p ^ 2)) / r_rad (s * θ)) • u_dir θ +
            (p / r_rad (s * θ)) • w_dir θ) := by
      filter_upwards [habs_eq, hvec_eq] with θ h1 h2
      dsimp only [F_a]; rw [← inner_smul_right, h2, h1]
    have hrad_d : HasDerivAt (fun θ => r_rad (s * θ)) (s * g_rad (r_rad (s * a))) a := by
      have h1 := (hr_deriv_at (s * a) ha).comp a ((hasDerivAt_id' a).const_mul s)
      exact h1.congr_deriv (by ring)
    have hu_d : HasDerivAt u_dir (w_dir a) a :=
      ((Real.hasDerivAt_cos a).smul_const u₁).add ((Real.hasDerivAt_sin a).smul_const u₂)
    have hRa : R_sym a = r_rad (s * a) := by
      rcases hs with rfl | rfl
      · dsimp only [R_sym]; rw [abs_of_pos (by simpa using ha.1), one_mul]
      · dsimp only [R_sym]; rw [abs_of_neg (by linarith [ha.1]), neg_one_mul]
    have hγ_d : HasDerivAt (fun θ => r_rad (s * θ) • u_dir θ) (tan_v a) a := by
      have h1 := hrad_d.smul hu_d
      have hRa' : R_sym' a = s * g_rad (r_rad (s * a)) := by
        rcases hs with rfl | rfl
        · simp only [R_sym', show (0 : ℝ) ≤ a by linarith [ha.1], ↓reduceIte, one_mul]
        · simp only [R_sym', not_le.2 (show a < 0 by linarith [ha.1]), ↓reduceIte, neg_one_mul]
      refine h1.congr_deriv ?_
      dsimp only [tan_v]; rw [hRa, hRa']; module
    have hpt_in : r_rad (s * a) • u_dir a ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀ := by
      have hnrm : ‖r_rad (s * a) • u_dir a‖ = r_rad (s * a) := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hnrm]; exact hr_oo.2
      · rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact not_le.2 (hr₀p.trans hr_oo.1)
    have hv_d : HasDerivAt (fun θ => v (r_rad (s * θ) • u_dir θ))
        (Dv (r_rad (s * a) • u_dir a) (tan_v a)) a :=
      (hv_deriv _ hpt_in).comp_hasDerivAt a hγ_d
    have hferm := fermat_clairaut_branch_deriv (u₁ := u₁) (u₂ := u₂) hp0 hrp hρd hm hρrp
      (fun _ => rfl) hr_mem_oo hr_deriv_at s hs ha
    have hin := hv_d.inner ℝ hferm
    have hvec_a : (p / R_sym a ^ 2) • tan_v a =
        ((s * √(rhoE n R (r_rad (s * a)) ^ 2 - p ^ 2)) / r_rad (s * a)) • u_dir a +
          (p / r_rad (s * a)) • w_dir a := hvec_eq.self_of_nhds
    refine (hin.congr_of_eventuallyEq hF_ev).congr_deriv ?_
    rw [← hvec_a, ← hRa]
    have htan_sq : inner ℝ (tan_v a) (tan_v a) = (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; exact congrArg (· ^ 2) (hvec_norm a ha_Icc)
    have hnrm_a : ‖R_sym a • u_dir a‖ = R_sym a := by
      rw [norm_smul, Real.norm_of_nonneg (hrp.1.trans_le (hRsym_mem a ha_Icc).1).le,
        hu_norm, mul_one]
    have hρ_a : rhoE n R (R_sym a) = R_sym a * n (R_sym a) := by
      rw [hRa, rhoE_eq hrI, rho]
    have hn_pos : 0 < n (R_sym a) := by
      have hρp := hρa_pos a ha_Icc
      rw [hρ_a] at hρp
      exact (mul_pos_iff_of_pos_left (hrp.1.trans_le (hRsym_mem a ha_Icc).1)).1 hρp
    dsimp only [G_a, hL]
    rw [conformalLieDerivCLM_apply, conformalLieDeriv, hnrm_a, htan_sq,
      inner_smul_right, inner_smul_right, inner_smul_right, hρ_a]
    have hRa0 : R_sym a ≠ 0 := (hrp.1.trans_le (hRsym_mem a ha_Icc).1).ne'
    dsimp only [n', u_dir]
    rw [rho]
    field_simp [hp0.ne', hRa0, hn_pos.ne']
    ring
  -- Apply split FTC on `[-Φ, 0]` and `[0, Φ]`
  have hftc_L := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (neg_nonpos.2 hΦI.1.le)
    (hF_cont.mono (Icc_subset_Icc_right hΦI.1.le))
    (fun a ha => hF_deriv_branch (-1) (Or.inr rfl) a ⟨by linarith [ha.2], by linarith [ha.1]⟩)
    (((hG_cont.div_const 2).mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
      (μ := volume) (neg_nonpos.2 hΦI.1.le))
  have hftc_R := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΦI.1.le
    (hF_cont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le)))
    (fun a ha => hF_deriv_branch 1 (Or.inl rfl) a ⟨by simpa using ha.1, by simpa using ha.2⟩)
    (((hG_cont.div_const 2).mono
      (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc
      (μ := volume) hΦI.1.le)
  have hF_neg : F_a (-Φ) = 0 := by
    have hmem : R_sym (-Φ) • u_dir (-Φ) ∈ Metric.sphere (0 : V) R := by
      dsimp only [R_sym]; rw [abs_neg, abs_of_pos hΦI.1, hr_Φ,
        Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hu_norm,
        mul_one]
    dsimp only [F_a]; rw [hv_bdry _ hmem, inner_zero_left, mul_zero]
  have hF_pos : F_a Φ = 0 := by
    have hmem : R_sym Φ • u_dir Φ ∈ Metric.sphere (0 : V) R := by
      dsimp only [R_sym]; rw [abs_of_pos hΦI.1, hr_Φ,
        Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hu_norm,
        mul_one]
    dsimp only [F_a]; rw [hv_bdry _ hmem, inner_zero_left, mul_zero]
  have hG_int_zero : ∫ a in (-Φ)..Φ, G_a a = 0 := by
    have hiL := (hG_cont.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
      (μ := volume) (neg_nonpos.2 hΦI.1.le)
    have hiR :=
      (hG_cont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc
      (μ := volume) hΦI.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    rw [intervalIntegral.integral_div] at hftc_L hftc_R
    linarith
  unfold sym2TensorXRayIntegral
  have h1 : ∫ t in (0 : ℝ)..1,
      hL (R_sym (α t) • u_dir (α t)) ((2 * Φ) • tan_v (α t)) ((2 * Φ) • tan_v (α t)) /
        (n ‖R_sym (α t) • u_dir (α t)‖ * ‖(2 * Φ) • tan_v (α t)‖) =
      ∫ t in (0 : ℝ)..1, (G_a ∘ α) t * (2 * Φ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hsp : n ‖R_sym (α t) • u_dir (α t)‖ * ‖(2 * Φ) • tan_v (α t)‖ =
        (rhoE n R (R_sym (α t)) ^ 2 / p) * (2 * Φ) := hspeed t ht
    have hρpos : 0 < rhoE n R (R_sym (α t)) := hρa_pos (α t) (hα_mem t ht)
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hsp]
    dsimp only [Function.comp_apply, G_a]
    field_simp [hp0.ne', hρpos.ne', hΦI.1.ne']
  rw [h1]
  have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := α) (f' := fun _ => 2 * Φ) (g := G_a) (a := 0) (b := 1)
    (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
    (fun t _ => by
      have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      convert this using 1; ring)
    (fun _ _ => by linarith [hΦI.1])
  rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring, hG_int_zero]

omit [CompleteSpace V] in
private theorem clairaut_sym2Tensor_radial_eval {n r_rad ψ f_ψ : ℝ → ℝ} {R p Φ r_p r₀ : ℝ}
    {u₁ u₂ : V} {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hp0 : 0 < p) (hrp : r_p ∈ Ioo 0 R) (hρrp : rho n r_p = p) (hΦI : Φ ∈ Ioo 0 (π / 2))
    (hu_norm : ∀ a : ℝ, ‖Real.cos a • u₁ + Real.sin a • u₂‖ = 1)
    (hψ_0 : ψ r_p = 0) (hψ_R : ψ R = Φ) (hψ_cont : ContinuousOn ψ (Icc r_p R))
    (hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r)
    (hfψ_eq : ∀ s, f_ψ s = p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
    (hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r) (hψ_mono : StrictMonoOn ψ (Icc r_p R))
    (hrr_inv : ∀ r ∈ Icc r_p R, r_rad (ψ r) = r)
    (hr_cont : ContinuousOn r_rad (Icc 0 Φ))
    (hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, r_rad |a| ∈ Icc r_p R)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      let α : ℝ → ℝ := fun s => (2 * s - 1) * Φ
      let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
      let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
      let R_sym' : ℝ → ℝ := fun a =>
        if 0 ≤ a then r_rad a * √(rhoE n R (r_rad a) ^ 2 - p ^ 2) / p
        else -(r_rad (-a) * √(rhoE n R (r_rad (-a)) ^ 2 - p ^ 2) / p)
      n ‖r_rad |α t| • u_dir (α t)‖ *
        ‖(2 * Φ) • (R_sym' (α t) • u_dir (α t) + r_rad |α t| • w_dir (α t))‖ =
        (rhoE n R (r_rad |α t|) ^ 2 / p) * (2 * Φ))
    (hr₀p : r₀ < r_p)
    (hh_cont : ContinuousOn h (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hh_sym : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, ∀ u w, h z u w = h z w u)
    (hh_rad : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, ∀ w, h z z w = 0) :
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
    let g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
    let R_sym : ℝ → ℝ := fun a => r_rad |a|
    let R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
    let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
    let γ : ℝ → V := fun t => R_sym (α t) • u_dir (α t)
    let γ' : ℝ → V := fun t => (2 * Φ) • (R_sym' (α t) • u_dir (α t) + R_sym (α t) • w_dir (α t))
    sym2TensorXRayIntegral n h γ γ' =
      p ^ 2 * ∫ r in Ioo r_p R,
        r * (h (r • u_dir (ψ r)) (w_dir (ψ r)) (w_dir (ψ r)) +
          h (r • u_dir (-(ψ r))) (w_dir (-(ψ r))) (w_dir (-(ψ r)))) /
          (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2)) := by
  dsimp only
  have hcE := rhoE_continuous hR.le hn
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
  let g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
  let R_sym : ℝ → ℝ := fun a => r_rad |a|
  let R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  let tan_v : ℝ → V := fun a => R_sym' a • u_dir a + R_sym a • w_dir a
  let Gh : ℝ → ℝ := fun a =>
    (p * R_sym a ^ 2 / rhoE n R (R_sym a) ^ 2) * h (R_sym a • u_dir a) (w_dir a) (w_dir a)
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht =>
    ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  have hRc : ContinuousOn R_sym (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
  have huc : ContinuousOn u_dir (Icc (-Φ) Φ) :=
    (Real.continuous_cos.continuousOn.smul continuousOn_const).add
      (Real.continuous_sin.continuousOn.smul continuousOn_const)
  have hwc : ContinuousOn w_dir (Icc (-Φ) Φ) :=
    (Real.continuous_sin.continuousOn.neg.smul continuousOn_const).add
      (Real.continuous_cos.continuousOn.smul continuousOn_const)
  have hγa_c : ContinuousOn (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ) := hRc.smul huc
  have hρa_pos : ∀ a ∈ Icc (-Φ) Φ, 0 < rhoE n R (R_sym a) := fun a ha => by
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, (hRsym_mem a ha).2⟩
    rw [rhoE_eq hrI]
    have hge : p ≤ rho n (R_sym a) := by
      rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI (hRsym_mem a ha).1
    exact hp0.trans_le hge
  have hγa_ann : MapsTo (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ)
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun a ha => by
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hnrm : ‖R_sym a • u_dir a‖ = R_sym a := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact (hRsym_mem a ha).2
    · rw [Metric.mem_ball, dist_zero_right, hnrm]
      exact not_lt.2 (hr₀p.le.trans (hRsym_mem a ha).1)
  have hGh_cont : ContinuousOn Gh (Icc (-Φ) Φ) := by
    have hc1 : ContinuousOn (fun a => p * R_sym a ^ 2 / rhoE n R (R_sym a) ^ 2) (Icc (-Φ) Φ) :=
      (continuousOn_const.mul (hRc.pow 2)).div
        ((hcE.continuousOn.comp hRc (mapsTo_univ _ _)).pow 2)
        fun a ha => pow_ne_zero 2 (hρa_pos a ha).ne'
    have hh_a : ContinuousOn (fun a => h (R_sym a • u_dir a)) (Icc (-Φ) Φ) :=
      hh_cont.comp hγa_c hγa_ann
    exact hc1.mul ((hh_a.clm_apply hwc).clm_apply hwc)
  unfold sym2TensorXRayIntegral
  have h1 : ∫ t in (0 : ℝ)..1,
      h (R_sym (α t) • u_dir (α t)) ((2 * Φ) • tan_v (α t)) ((2 * Φ) • tan_v (α t)) /
        (n ‖R_sym (α t) • u_dir (α t)‖ * ‖(2 * Φ) • tan_v (α t)‖) =
      ∫ t in (0 : ℝ)..1, (Gh ∘ α) t * (2 * Φ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    set a := α t
    have ha := hα_mem t ht
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hsp : n ‖R_sym a • u_dir a‖ * ‖(2 * Φ) • tan_v a‖ =
        (rhoE n R (R_sym a) ^ 2 / p) * (2 * Φ) := hspeed t ht
    have hρpos : 0 < rhoE n R (R_sym a) := hρa_pos a ha
    have hu_kill : ∀ w : V, h (R_sym a • u_dir a) (u_dir a) w = 0 := fun w => by
      have h0 := hh_rad (R_sym a • u_dir a) (hγa_ann ha) w
      rw [map_smul, smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left hr0.ne'
    have hquad : h (R_sym a • u_dir a) (tan_v a) (tan_v a) =
        R_sym a ^ 2 * h (R_sym a • u_dir a) (w_dir a) (w_dir a) := by
      dsimp only [tan_v]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hh_sym _ (hγa_ann ha) (w_dir a) (u_dir a), hu_kill, hu_kill]; ring
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hquad, hsp]
    dsimp only [Function.comp_apply, Gh, a] at hρpos ⊢
    field_simp [hp0.ne', hρpos.ne', hΦI.1.ne']
  rw [h1]
  have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := α) (f' := fun _ => 2 * Φ) (g := Gh) (a := 0) (b := 1)
    (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
    (fun t _ => by
      have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      convert this using 1; ring)
    (fun _ _ => by linarith [hΦI.1])
  rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
  have hiL := (hGh_cont.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
    (μ := volume) (neg_nonpos.2 hΦI.1.le)
  have hiR :=
    (hGh_cont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc
    (μ := volume) hΦI.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  have hflip : ∫ a in (-Φ)..0, Gh a = ∫ a in (0 : ℝ)..Φ, Gh (-a) := by
    have h1' : ∫ a in (-Φ)..0, Gh a =
        -(∫ a in (-Φ)..0, ((fun u => Gh (-u)) ∘ fun a => -a) a * (-1)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun a _ => by simp
    rw [h1']
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => Gh (-u))
      (a := -Φ) (b := 0) continuousOn_neg (fun z _ => hasDerivAt_neg z)
      (fun _ _ => by norm_num)
    rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
  rw [hflip]
  have hiL' : IntervalIntegrable (fun a => Gh (-a)) volume 0 Φ :=
    ((hGh_cont.comp continuousOn_neg fun a ha =>
      ⟨by linarith [ha.2], by linarith [ha.1, hΦI.1]⟩).mono
      (Icc_subset_Icc_left le_rfl)).intervalIntegrable_of_Icc (μ := volume) hΦI.1.le
  rw [← intervalIntegral.integral_add hiL' hiR]
  have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := ψ) (f' := f_ψ) (g := fun a => Gh (-a) + Gh a) (a := r_p) (b := R)
    (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
    (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                    exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
    (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                    exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
  rw [hψ_0, hψ_R] at hsub2
  rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hrp.1.trans hr.1
  have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
  have hψ_pos : 0 < ψ r := by
    rw [← hψ_0]; exact hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
  have hrr : r_rad (ψ r) = r := hrr_inv r ⟨hr.1.le, hr.2.le⟩
  have hS1 : R_sym (ψ r) = r := by dsimp only [R_sym]; rw [abs_of_pos hψ_pos, hrr]
  have hS2 : R_sym (-(ψ r)) = r := by dsimp only [R_sym]; rw [abs_neg, abs_of_pos hψ_pos, hrr]
  have hρr_pos : 0 < rhoE n R r := by
    rw [rhoE_eq hrI]
    have hgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    exact hp0.trans hgt
  have hrt : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
    rw [rhoE_eq hrI]
    have hgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    exact sqrt_pos.2 (by nlinarith [hp0])
  simp only [Function.comp_apply, Gh, hS1, hS2, hfψ_eq]
  field_simp [hr0.ne', hρr_pos.ne', hrt.ne']; ring

/-- Canonical minimizing Clairaut geodesic on `(B_R, n(‖x‖)² |dx|²)` carrying BOTH:
1. Exact conformal Lie-derivative gauge invariance (`I₂(L_v g₀)(c) = 0`) for any `C¹` vector field
   `v` on a closed annulus containing `c` with `v|_{S²_R} = 0`, and
2. Exact polar reduction (`I₂ h(c) = p² ∫ (h_φφ⁺ + h_φφ⁻) / (r √(ρ² - p²))`) for any symmetric
   continuous 2-tensor `h` in radial gauge (`h x x w = 0`) on that annulus. -/
theorem exists_minimizing_clairaut_sym2Tensor {n ρ' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V}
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
    let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
    ∃ c : AdmissibleRadialCurve R (R • u_dir (-Φ)) (R • u_dir Φ),
      radialLen n c.γ c.γ' = radialBdryDist n R (R • u_dir (-Φ)) (R • u_dir Φ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, r_p ≤ ‖c.γ t‖) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R) ∧
      (∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p →
        ∀ (v : V → V) (Dv : V → V →L[ℝ] V),
          ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
          ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
          (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x) →
          (∀ x ∈ Metric.sphere (0 : V) R, v x = 0) →
          sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) c.γ c.γ' = 0) ∧
      (∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p →
        ∀ (h : V → V →L[ℝ] V →L[ℝ] ℝ),
          ContinuousOn h (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
          (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, ∀ u w, h x u w = h x w u) →
          (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, ∀ w, h x x w = 0) →
          sym2TensorXRayIntegral n h c.γ c.γ' =
            p ^ 2 * ∫ r in Ioo r_p R,
              r * (h (r • u_dir (ψ r)) (w_dir (ψ r)) (w_dir (ψ r)) +
                h (r • u_dir (-(ψ r))) (w_dir (-(ψ r))) (w_dir (-(ψ r)))) /
                (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2))) := by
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
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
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
  have hr_mem_oo : ∀ β ∈ Ioo 0 Φ, r_rad β ∈ Ioo r_p R := fun β hβ => by
    have hm1 := (hr_mem β ⟨hβ.1.le, hβ.2.le⟩)
    refine ⟨lt_of_le_of_ne hm1.1.1 fun heq => ?_, lt_of_le_of_ne hm1.1.2 fun heq => ?_⟩
    · have := hm1.2; rw [← heq] at this
      have h0 : (fun r => ∫ s in turn n R p..r,
          (fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))) s) (turn n R p) = 0 :=
        intervalIntegral.integral_same
      linarith [hβ.1]
    · have := hm1.2; rw [heq] at this
      have hR' : (fun r => ∫ s in turn n R p..r,
          (fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))) s) R = Φ := hψ_R
      linarith [hβ.2]
  have hr_deriv_at : ∀ β ∈ Ioo 0 Φ, HasDerivAt r_rad (g_rad (r_rad β)) β := fun β hβ =>
    (hr_deriv β ⟨hβ.1.le, hβ.2.le⟩).hasDerivAt (Icc_mem_nhds hβ.1 hβ.2)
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
      rw [h0]; dsimp only [R_sym, x]; rw [abs_neg, abs_of_pos hΦI.1, hΦdef, hr_Φ]
    end_eq := by
      change R_sym (α 1) • u_dir (α 1) = y
      have h1 : α 1 = Φ := by simp [α]; ring
      rw [h1]; dsimp only [R_sym, y]; rw [abs_of_pos hΦI.1, hΦdef, hr_Φ]
  }
  have hge_rp : ∀ t ∈ Icc (0 : ℝ) 1, r_p ≤ ‖c.γ t‖ := fun t ht => by
    change r_p ≤ ‖γ t‖; rw [hγ_rad t ht]; exact (hRsym_mem (α t) (hα_mem t ht)).1
  have hball : ∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖γ t‖ < R; rw [hγ_rad t ⟨ht.1.le, ht.2.le⟩]
    have hα_lt : |α t| < Φ := abs_lt.2 ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
    have hm_t := hr_mem |α t| ⟨abs_nonneg _, hα_lt.le⟩
    refine lt_of_le_of_ne hm_t.1.2 fun heq => ?_
    have hψ_eq := hm_t.2; dsimp only [R_sym] at heq; rw [heq] at hψ_eq
    have hψR' : (fun r => ∫ s in turn n R p..r,
        (fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))) s) R = Φ := hψ_R
    linarith
  have hvec_norm : ∀ a ∈ Icc (-Φ) Φ,
      ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ = R_sym a * rhoE n R (R_sym a) / p := by
    intro a ha
    have hr_mem_a := hRsym_mem a ha
    have hr0 : 0 < R_sym a := hrp.1.trans_le hr_mem_a.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hr_mem_a.2⟩
    have hρge : p ≤ rhoE n R (R_sym a) := by
      rw [rhoE_eq hrI, ← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI hr_mem_a.1
    have hR'_sq : R_sym' a ^ 2 = R_sym a ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
      have hge0 : 0 ≤ rhoE n R (R_sym a) ^ 2 - p ^ 2 := by nlinarith
      have hgsq : g_rad (R_sym a) ^ 2 =
          R_sym a ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
        simp only [hgraddef]; rw [div_pow, mul_pow, Real.sq_sqrt hge0]
      have heq_abs : R_sym' a ^ 2 = g_rad (R_sym a) ^ 2 := by
        dsimp only [R_sym', R_sym]; split_ifs with h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.1 h0), neg_sq]
      rw [heq_abs]; exact hgsq
    have hsq : ‖R_sym' a • u_dir a + R_sym a • w_dir a‖ ^ 2 =
        (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      rw [hR'_sq]; field_simp [hp0.ne']; ring
    have hρpos : 0 < rhoE n R (R_sym a) := hp0.trans_le hρge
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖c.γ t‖ * ‖c.γ' t‖ = (rhoE n R (r_rad |α t|) ^ 2 / p) * (2 * Φ) := by
    intro t ht
    set a := α t
    have ha := hα_mem t ht
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, (hRsym_mem a ha).2⟩
    have hγ'_norm : ‖γ' t‖ = (2 * Φ) * (R_sym a * rhoE n R (R_sym a) / p) := by
      change ‖(2 * Φ) • (R_sym' a • u_dir a + R_sym a • w_dir a)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hΦI.1]), hvec_norm a ha]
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
  have hgauge : ∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p →
      ∀ (v : V → V) (Dv : V → V →L[ℝ] V),
        ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
        ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
        (∀ z ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv z) z) →
        (∀ z ∈ Metric.sphere (0 : V) R, v z = 0) →
        sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) c.γ c.γ' = 0 :=
    fun _ _ hr₀p _ _ hv_cont hDv_cont hv_deriv hv_bdry =>
      clairaut_sym2Tensor_gauge_zero hR hn hρd hρ'c hm hp0 hrp hρrp hΦI hu_norm hr_cont
        (by rw [hΦdef]; exact hr_Φ) hr_mem_oo hr_deriv_at hRsym'_cont hRsym_mem hvec_norm hspeed
        hr₀p hv_cont hDv_cont hv_deriv hv_bdry
  have hrad_eval : ∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p →
      ∀ (h : V → V →L[ℝ] V →L[ℝ] ℝ),
        ContinuousOn h (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
        (∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, ∀ u w, h z u w = h z w u) →
        (∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, ∀ w, h z z w = 0) →
        sym2TensorXRayIntegral n h c.γ c.γ' =
          p ^ 2 * ∫ r in Ioo r_p R,
            r * (h (r • u_dir (ψ r)) (w_dir (ψ r)) (w_dir (ψ r)) +
              h (r • u_dir (-(ψ r))) (w_dir (-(ψ r))) (w_dir (-(ψ r)))) /
              (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2)) :=
    fun _ _ hr₀p _ hh_cont hh_sym hh_rad =>
      clairaut_sym2Tensor_radial_eval hR hn hm hp0 hrp hρrp hΦI hu_norm hψ_0 hψ_R hψ_cont
        hψ_deriv (fun _ => rfl) hfψ_pos hψ_mono hrr_inv hr_cont hRsym_mem hspeed hr₀p hh_cont
        hh_sym hh_rad
  exact ⟨c, hlen, hge_rp, hball, hgauge, hrad_eval⟩

/-! ## Section 3: Radial-gauge 3D symmetric 2-tensor geodesic X-ray injectivity -/

omit [CompleteSpace V] in
private theorem sym2Tensor_mode_volterra_eq_zero {n ρ' ρinv : ℝ → ℝ} {R r₀ p Mg : ℝ}
    {e₁ e₂ : V} {h : V → V →L[ℝ] V →L[ℝ] ℝ} (k : ℕ) (isSin : Bool)
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hρinv_left : ∀ r ∈ Icc 0 R, ρinv (rho n r) = r)
    (hu_norm : ∀ φ : ℝ, ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ = 1)
    (hh_cont : ContinuousOn h (Metric.closedBall 0 R \ {0}))
    (hMg_nn : 0 ≤ Mg)
    (hMg_all : ∀ r ∈ Icc r₀ R, ∀ φ : ℝ,
      |h (r • (Real.cos φ • e₁ + Real.sin φ • e₂))
        ((-Real.sin φ) • e₁ + Real.cos φ • e₂)
        ((-Real.sin φ) • e₁ + Real.cos φ • e₂)| ≤ Mg)
    (hp : p ∈ Ioo 0 (rho n R)) (hr₀_le_rp : r₀ ≤ turn n R p)
    (hpolar_p : ∀ φ₀ : ℝ,
      let r_p := turn n R p
      let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
      let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
      let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
      let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
      ∫ r in Ioo r_p R,
        r * (h (r • u_e (φ₀ + ψ r)) (w_e (φ₀ + ψ r)) (w_e (φ₀ + ψ r)) +
          h (r • u_e (φ₀ - ψ r)) (w_e (φ₀ - ψ r)) (w_e (φ₀ - ψ r))) /
          (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2)) = 0) :
    let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, h (r • u_e φ) (w_e φ) (w_e φ) * trig φ
    let H : ℝ → ℝ := fun u => (ρinv u) ^ 2 * mode (ρinv u) / (u ^ 2 * q u)
    ∫ u in Ioo p (rho n R),
      (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
  dsimp only
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let g : ℝ → ℝ → ℝ := fun r φ => h (r • u_e φ) (w_e φ) (w_e φ)
  let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
  let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, g r φ * trig φ
  let H : ℝ → ℝ := fun u => (ρinv u) ^ 2 * mode (ρinv u) / (u ^ 2 * q u)
  have hu_cont : Continuous u_e :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hw_cont : Continuous w_e :=
    (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
  have hg_per : ∀ r : ℝ, Function.Periodic (g r) (2 * π) := fun r φ => by
    simp only [g, u_e, w_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have htrig_cont : Continuous trig := by
    unfold trig; split_ifs
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hcE := rhoE_continuous hR.le hn
  obtain ⟨hrp, hρrp, hAi, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
  let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 :=
      intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  let μφ := volume.restrict (Ioo (0 : ℝ) (2 * π))
  let μr := volume.restrict (Ioo r_p R)
  let G2 : ℝ → ℝ → ℝ := fun φ₀ r =>
    (r * (g r (φ₀ + ψ r) + g r (φ₀ - ψ r)) / (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2))) *
      trig φ₀
  have hG2_int : Integrable (Function.uncurry G2) (μφ.prod μr) := by
    have hG2_aesm : AEStronglyMeasurable (Function.uncurry G2) (μφ.prod μr) := by
      have hcont : ContinuousOn (Function.uncurry G2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
        have hψ2 : ContinuousOn (fun z : ℝ × ℝ => ψ z.2) (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          (hψ_cont.mono Ioo_subset_Icc_self).comp continuous_snd.continuousOn fun _ hz => hz.2
        have hadd : ContinuousOn (fun z : ℝ × ℝ => z.1 + ψ z.2)
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.add hψ2
        have hsub : ContinuousOn (fun z : ℝ × ℝ => z.1 - ψ z.2)
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := continuous_fst.continuousOn.sub hψ2
        have hgp : ContinuousOn (fun z : ℝ × ℝ => g z.2 (z.1 + ψ z.2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have hhp : ContinuousOn (fun z : ℝ × ℝ => h (z.2 • u_e (z.1 + ψ z.2)))
              (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
            hh_cont.comp (continuous_snd.continuousOn.smul
              (hu_cont.continuousOn.comp hadd (mapsTo_univ _ _))) fun z hz => by
                have hz0 : 0 < z.2 := hrp.1.trans hz.2.1
                have hnrm : ‖z.2 • u_e (z.1 + ψ z.2)‖ = z.2 := by
                  rw [norm_smul, Real.norm_of_nonneg hz0.le, hu_norm, mul_one]
                refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.2.2.le,
                  fun h0 => by have : ‖z.2 • u_e (z.1 + ψ z.2)‖ = 0 := by rw [h0, norm_zero]
                               linarith⟩
          exact (hhp.clm_apply (hw_cont.continuousOn.comp hadd (mapsTo_univ _ _))).clm_apply
            (hw_cont.continuousOn.comp hadd (mapsTo_univ _ _))
        have hgm : ContinuousOn (fun z : ℝ × ℝ => g z.2 (z.1 - ψ z.2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) := by
          have hhm : ContinuousOn (fun z : ℝ × ℝ => h (z.2 • u_e (z.1 - ψ z.2)))
              (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
            hh_cont.comp (continuous_snd.continuousOn.smul
              (hu_cont.continuousOn.comp hsub (mapsTo_univ _ _))) fun z hz => by
                have hz0 : 0 < z.2 := hrp.1.trans hz.2.1
                have hnrm : ‖z.2 • u_e (z.1 - ψ z.2)‖ = z.2 := by
                  rw [norm_smul, Real.norm_of_nonneg hz0.le, hu_norm, mul_one]
                refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.2.2.le,
                  fun h0 => by have : ‖z.2 • u_e (z.1 - ψ z.2)‖ = 0 := by rw [h0, norm_zero]
                               linarith⟩
          exact (hhm.clm_apply (hw_cont.continuousOn.comp hsub (mapsTo_univ _ _))).clm_apply
            (hw_cont.continuousOn.comp hsub (mapsTo_univ _ _))
        have hden : ContinuousOn
            (fun z : ℝ × ℝ => rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2))
            (Ioo 0 (2 * π) ×ˢ Ioo r_p R) :=
          ((hcE.pow 2).comp continuous_snd).continuousOn.mul
            ((((hcE.pow 2).sub continuous_const).sqrt).comp continuous_snd).continuousOn
        refine ((continuous_snd.continuousOn.mul (hgp.add hgm)).div hden fun z hz => ?_).mul
          (htrig_cont.comp continuous_fst).continuousOn
        have hzI : z.2 ∈ Icc 0 R := ⟨(hrp.1.trans hz.2.1).le, hz.2.2.le⟩
        have hρgt : p < rhoE n R z.2 := by
          rw [rhoE_eq hzI, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hzI hz.2.1
        exact mul_ne_zero (pow_ne_zero 2 (hp.1.trans hρgt).ne')
          (sqrt_pos.2 (by nlinarith [hp.1])).ne'
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    have hdom_r : IntegrableOn (fun r => (2 * Mg * R ^ 2 / p ^ 3) * f_ψ r) (Ioo r_p R) :=
      (hAi.mono_set Ioo_subset_Ioc_self).const_mul (2 * Mg * R ^ 2 / p ^ 3)
    have hdom : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * ((2 * Mg * R ^ 2 / p ^ 3) * f_ψ z.2))
        (μφ.prod μr) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).mul_prod hdom_r
    refine hdom.mono' hG2_aesm ?_
    have hmem : ∀ᵐ z ∂(μφ.prod μr), z ∈ Ioo (0 : ℝ) (2 * π) ×ˢ Ioo r_p R := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with z hz
    have hr0 : 0 < z.2 := hrp.1.trans hz.2.1
    have hrI : z.2 ∈ Icc r₀ R := ⟨hr₀_le_rp.trans hz.2.1.le, hz.2.2.le⟩
    have hρgt : p < rhoE n R z.2 := by
      rw [rhoE_eq ⟨hr0.le, hz.2.2.le⟩, ← hρrp]
      exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hr0.le, hz.2.2.le⟩ hz.2.1
    have hrt : 0 < √(rhoE n R z.2 ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
    have htr_le : |trig z.1| ≤ 1 := by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hg_bd : |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| ≤ 2 * Mg := by
      calc |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)|
          ≤ |g z.2 (z.1 + ψ z.2)| + |g z.2 (z.1 - ψ z.2)| := abs_add_le _ _
        _ ≤ Mg + Mg := add_le_add (hMg_all z.2 hrI _) (hMg_all z.2 hrI _)
        _ = 2 * Mg := by ring
    simp only [Function.uncurry, G2, Real.norm_eq_abs, abs_mul, abs_div, one_mul,
      abs_of_pos hr0, abs_of_pos (pow_pos (hp.1.trans hρgt) 2), abs_of_pos hrt]
    have hfrac : z.2 / (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2)) ≤
        (R ^ 2 / p ^ 3) * f_ψ z.2 := by
      dsimp only [f_ψ]
      have h1 : z.2 ^ 2 ≤ R ^ 2 := by nlinarith [hr0, hz.2.2]
      have h2 : p ^ 2 ≤ rhoE n R z.2 ^ 2 := by nlinarith [hp.1, hρgt]
      have h3 : z.2 ^ 2 / rhoE n R z.2 ^ 2 ≤ R ^ 2 / p ^ 2 :=
        div_le_div₀ (sq_nonneg R) h1 (pow_pos hp.1 2) h2
      have h4 : z.2 / (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2)) =
          (z.2 ^ 2 / rhoE n R z.2 ^ 2) * (1 / (z.2 * √(rhoE n R z.2 ^ 2 - p ^ 2))) := by
        field_simp [hr0.ne', (hp.1.trans hρgt).ne', hrt.ne']
      have h5 : (R ^ 2 / p ^ 3) * (p / (z.2 * √(rhoE n R z.2 ^ 2 - p ^ 2))) =
          (R ^ 2 / p ^ 2) * (1 / (z.2 * √(rhoE n R z.2 ^ 2 - p ^ 2))) := by
        field_simp [hp.1.ne', hr0.ne', hrt.ne']
      rw [h4, h5]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have hstep : z.2 * |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| /
        (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2)) ≤
        (2 * Mg * R ^ 2 / p ^ 3) * f_ψ z.2 := by
      calc z.2 * |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| /
            (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2))
          = |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| *
              (z.2 / (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2))) := by ring
        _ ≤ (2 * Mg) * ((R ^ 2 / p ^ 3) * f_ψ z.2) :=
            mul_le_mul hg_bd hfrac (by positivity) (by positivity)
        _ = (2 * Mg * R ^ 2 / p ^ 3) * f_ψ z.2 := by ring
    have hp0 : 0 < p := hp.1
    calc z.2 * |g z.2 (z.1 + ψ z.2) + g z.2 (z.1 - ψ z.2)| /
          (rhoE n R z.2 ^ 2 * √(rhoE n R z.2 ^ 2 - p ^ 2)) * |trig z.1|
        ≤ ((2 * Mg * R ^ 2 / p ^ 3) * f_ψ z.2) * 1 :=
          mul_le_mul hstep htr_le (abs_nonneg _)
            (mul_nonneg (by positivity) (div_nonneg hp0.le (mul_nonneg hr0.le hrt.le)))
      _ = (2 * Mg * R ^ 2 / p ^ 3) * f_ψ z.2 := mul_one _
  have hswap := MeasureTheory.integral_integral_swap hG2_int
  have hLHS : ∫ φ₀, ∫ r, G2 φ₀ r ∂μr ∂μφ = 0 := by
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ₀ => ?_)
    dsimp only [G2, μr, Pi.zero_apply]
    rw [MeasureTheory.integral_mul_const]
    have hz0 := hpolar_p φ₀
    dsimp only at hz0
    rw [hz0, zero_mul]
  have hRHS_zero : ∫ r, ∫ φ₀, G2 φ₀ r ∂μφ ∂μr = 0 := by linarith
  have hrad_mode : ∫ r in Ioo r_p R,
      (r * Real.cos ((k : ℝ) * ψ r) / (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2))) *
        mode r = 0 := by
    have h2eq : (2 : ℝ) * ∫ r in Ioo r_p R,
        (r * Real.cos ((k : ℝ) * ψ r) / (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2))) *
          mode r = 0 := by
      rw [← MeasureTheory.integral_const_mul, ← hRHS_zero]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr0 : 0 < r := hrp.1.trans hr.1
      have hc_g : Continuous (g r) := by
        have hh_r : Continuous (fun φ => h (r • u_e φ)) :=
          hh_cont.comp_continuous (continuous_const.smul hu_cont) fun φ => by
            have hnrm : ‖r • u_e φ‖ = r := by
              rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
            exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hr.2.le,
              fun h0 => by have hz : ‖r • u_e φ‖ = 0 := by rw [h0, norm_zero]
                           linarith⟩
        exact (hh_r.clm_apply hw_cont).clm_apply hw_cont
      dsimp only [G2, μφ]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi.le]
      have hpull : ∫ φ₀ in (0 : ℝ)..2 * π,
          r * (g r (φ₀ + ψ r) + g r (φ₀ - ψ r)) /
            (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2)) * trig φ₀ =
          (r / (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2))) *
            ∫ φ₀ in (0 : ℝ)..2 * π, (g r (φ₀ + ψ r) + g r (φ₀ - ψ r)) * trig φ₀ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun φ₀ _ => by ring
      rw [hpull, plane_fourier_shift_combine hc_g (hg_per r) k isSin (ψ r)]
      dsimp only [mode, trig]; ring
    exact (mul_eq_zero.1 h2eq).resolve_left two_ne_zero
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
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2.le, ← hsub_vol,
    intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, ← hrad_mode]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hrp.1.trans hr.1
  have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
  have hgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
  have hρr_pos : 0 < rho n r := hp.1.trans hgt
  have hrt : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hp.1])
  simp only [Function.comp_apply, H, q, hρinv_left r hrI, ← hpsi_eq r hr, rhoE_eq hrI, ψ,
    f_ψ]
  field_simp [hr0.ne', (hρ'pos r hrI).ne', hρr_pos.ne', hrt.ne']

omit [CompleteSpace V] in
/-- Polar-plane Volterra–Abel reduction for any continuous symmetric 2-tensor `h` on
`Metric.closedBall 0 R \ {0}` whose radial-gauge polar X-ray integrals vanish on every minimizing
Clairaut ray in `span {e₁, e₂}`: forces `h (r • u_e φ) (w_e φ) (w_e φ) = 0` on all of
`(0, R] × ℝ`. -/
theorem sym2Tensor_radial_gauge_plane_eq_zero {n : ℝ → ℝ} {R : ℝ} {e₁ e₂ : V}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hh_cont : ContinuousOn h (Metric.closedBall 0 R \ {0}))
    (hpolar : ∀ p ∈ Ioo 0 (rho n R), rayAngle n R p < π → ∀ φ₀ : ℝ,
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
    ∀ r ∈ Ioc 0 R, ∀ φ : ℝ, h (r • u_e φ) (w_e φ) (w_e φ) = 0 := by
  dsimp only
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := hH.exists_rho_deriv_lip
  have hn := hH.simple.cont
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  set P := rho n R
  have hP0 : 0 < P := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR; rwa [rho_zero] at this
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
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
  let g : ℝ → ℝ → ℝ := fun r φ => h (r • u_e φ) (w_e φ) (w_e φ)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  intro r_tgt hr_tgt
  -- Fix inner shell `r₀ = r_tgt / 2 ∈ (0, R)` so everything stays strictly away from `0`!
  let r₀ := r_tgt / 2
  have hr₀0 : 0 < r₀ := half_pos hr_tgt.1
  have hr₀R : r₀ < R := (half_lt_self hr_tgt.1).trans_le hr_tgt.2
  have hg_joint : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) (Icc r₀ R ×ˢ Icc 0 (2 * π)) := by
    have hray : Continuous (fun z : ℝ × ℝ => z.1 • u_e z.2) :=
      continuous_fst.smul (hu_cont.comp continuous_snd)
    have hh_j : ContinuousOn (fun z : ℝ × ℝ => h (z.1 • u_e z.2))
        (Icc r₀ R ×ˢ Icc 0 (2 * π)) :=
      hh_cont.comp hray.continuousOn fun z hz => by
        have hz0 : 0 < z.1 := hr₀0.trans_le hz.1.1
        have hnrm : ‖z.1 • u_e z.2‖ = z.1 := by
          rw [norm_smul, Real.norm_of_nonneg hz0.le, hu_norm, mul_one]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2
        · intro h0; have : ‖z.1 • u_e z.2‖ = 0 := by rw [h0, norm_zero]
          linarith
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
  -- For every Fourier mode `(k, isSin)`, show `mode r_tgt = 0` via `volterra_abel_cos_eq_zero`!
  have hmode_zero : ∀ (k : ℕ) (isSin : Bool),
      ∫ φ in (0 : ℝ)..2 * π,
        g r_tgt φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)) = 0 := by
    intro k isSin
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    have htrig_cont : Continuous trig := by
      unfold trig; split_ifs
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, g r φ * trig φ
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
    set ε := rho n r₀
    have hε0 : 0 < ε := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0; rwa [rho_zero] at this
    have hεP : ε < P := hm ⟨hr₀0.le, hr₀R.le⟩ ⟨hR.le, le_rfl⟩ hr₀R
    let H : ℝ → ℝ := fun u => (ρinv u) ^ 2 * mode (ρinv u) / (u ^ 2 * q u)
    have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw => by
      have hrw_pos : 0 < ρinv w := by
        have h0 : ρinv 0 = 0 := by simpa [rho_zero] using hρinv_left 0 ⟨le_rfl, hR.le⟩
        rw [← h0]; exact hρinv_mono ⟨le_rfl, hP0.le⟩ ⟨hε0.le.trans hw.1, hw.2⟩ (hε0.trans_le hw.1)
      exact mul_pos hrw_pos (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
    have hρinv_ge_r₀ : ∀ w ∈ Icc ε P, ρinv w ∈ Icc r₀ R := fun w hw => by
      refine ⟨?_, (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1.2⟩
      have h0 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
      rw [← h0]; exact hρinv_mono.monotoneOn ⟨hε0.le, hεP.le⟩ ⟨hε0.le.trans hw.1, hw.2⟩ hw.1
    have hH_cont : ContinuousOn H (Icc ε P) :=
      (((hρinv_cont.mono (Icc_subset_Icc_left hε0.le)).pow 2).mul
        (hmode_cont.comp (hρinv_cont.mono (Icc_subset_Icc_left hε0.le)) hρinv_ge_r₀)).div
        ((continuousOn_id.pow 2).mul (hq_cont.mono (Icc_subset_Icc_left hε0.le)))
        fun w hw => mul_ne_zero (pow_ne_zero 2 (hε0.trans_le hw.1).ne') (hq_pos_ε w hw).ne'
    have hVolt : ∀ p ∈ Ico ε P,
        ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
      intro p hp_ico
      have hp : p ∈ Ioo 0 P := ⟨hε0.trans_le hp_ico.1, hp_ico.2⟩
      have hπ : rayAngle n R p < π := ((hH.simple.exists_angle_inv hR).1 p hp).2
      obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
      have hr₀_le_rp : r₀ ≤ turn n R p := by
        set r_p := turn n R p
        have h1 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
        have h2 : ρinv p = r_p := by
          rw [← hρrp]; exact hρinv_left r_p ⟨hrp.1.le, hrp.2.le⟩
        rw [← h1, ← h2]
        exact hρinv_mono.monotoneOn ⟨hε0.le, hεP.le⟩ ⟨hp.1.le, hp.2.le⟩ hp_ico.1
      exact sym2Tensor_mode_volterra_eq_zero k isSin hR hn hρd hρ'c hρ'pos hm hρinv_left hu_norm
        hh_cont hMg_nn hMg_all hp hr₀_le_rp (hpolar p hp hπ)
    have hρtgt_mem : rho n r_tgt ∈ Icc ε P :=
      ⟨hm.monotoneOn ⟨hr₀0.le, hr₀R.le⟩ ⟨hr_tgt.1.le, hr_tgt.2⟩ (half_le_self hr_tgt.1.le),
       hm.monotoneOn ⟨hr_tgt.1.le, hr_tgt.2⟩ ⟨hR.le, le_rfl⟩ hr_tgt.2⟩
    have hH0 := volterra_abel_cos_eq_zero k hε0 hεP hLq_nn
      (hq_cont.mono (Icc_subset_Icc_left hε0.le)) hq_pos_ε
      (fun w₁ hw₁ w₂ hw₂ => hq_lip w₁ ⟨hε0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε0.le.trans hw₂.1, hw₂.2⟩)
      hH_cont hVolt (rho n r_tgt) hρtgt_mem
    dsimp only [H] at hH0
    rw [hρinv_left r_tgt ⟨hr_tgt.1.le, hr_tgt.2⟩] at hH0
    have hden_ne : rho n r_tgt ^ 2 * q (rho n r_tgt) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (hε0.trans_le hρtgt_mem.1).ne')
        (hq_pos_ε (rho n r_tgt) hρtgt_mem).ne'
    have hnum0 : r_tgt ^ 2 * mode r_tgt = 0 := (div_eq_zero_iff.1 hH0).resolve_right hden_ne
    exact (mul_eq_zero.1 hnum0).resolve_left (pow_ne_zero 2 hr_tgt.1.ne')
  -- Apply Parseval (`eq_zero_of_fourier_cos_sin_eq_zero`) on `[0, 2π]`!
  intro φ
  let k0 : ℤ := ⌊φ / (2 * π)⌋
  let φ' := φ - (k0 : ℝ) * (2 * π)
  have hφ' : φ' ∈ Icc 0 (2 * π) := by
    have hf1 := Int.floor_le (φ / (2 * π))
    have hf2 := Int.lt_floor_add_one (φ / (2 * π))
    exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
      by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
  have hper : g r_tgt φ = g r_tgt φ' := by
    simp only [g, u_e, w_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have hg_c : ContinuousOn (g r_tgt) (Icc 0 (2 * π)) :=
    hg_joint.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ =>
      ⟨⟨half_le_self hr_tgt.1.le, hr_tgt.2⟩, hθ⟩
  change g r_tgt φ = 0
  rw [hper]
  exact eq_zero_of_fourier_cos_sin_eq_zero hg_c
    (fun k => by simpa using hmode_zero k false) (fun k => by simpa using hmode_zero k true) φ' hφ'

/-- **Radial-gauge 3D curved-metric symmetric 2-tensor geodesic X-ray injectivity:**
if a continuous symmetric 2-tensor `h` on `Metric.closedBall 0 R \ {0}` satisfies radial gauge
`h x x w = 0` and has vanishing geodesic X-ray integral along every length-minimizing `C¹`
boundary-to-boundary curve in `(B_R, n(‖x‖)² |dx|²)`, then `h x u w = 0` for all
`x ∈ Metric.closedBall 0 R \ {0}` and all `u, w ∈ ℝ³`. -/
theorem curved_herglotz_radial_gauge_xray_injectivity_3D {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hh_cont : ContinuousOn h (Metric.closedBall 0 R \ {0}))
    (hh_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ u w, h x u w = h x w u)
    (hh_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ w, h x x w = 0)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        sym2TensorXRayIntegral n h c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = 0 := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  have hn := hH.simple.cont
  have hanti := hH.simple.angle_strictAnti.antitoneOn
  intro x hx u w
  have hx0 : x ≠ 0 := hx.2
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  refine sym2_eq_zero_of_radial_gauge_and_tan_diag hx0 (h x) (hh_sym x hx) (hh_rad x hx) ?_ u w
  intro z hz_orth
  by_cases hz0 : z = 0
  · simp [hz0]
  have hnz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  let e₁ : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
  let e₂ : EuclideanSpace ℝ (Fin 3) := ‖z‖⁻¹ • z
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx_pos.le),
      inv_mul_cancel₀ hnx_pos.ne']
  have he₂ : ‖e₂‖ = 1 := by
    dsimp only [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnz_pos.le),
      inv_mul_cancel₀ hnz_pos.ne']
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    dsimp only [e₁, e₂]; rw [inner_smul_left, inner_smul_right, hz_orth]; simp
  have hplane := sym2Tensor_radial_gauge_plane_eq_zero hR hH he₁ he₂ he₁₂ hh_cont ?_ ‖x‖
    ⟨hnx_pos, hnx_le⟩ 0
  · simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero, zero_add]
      at hplane
    have hx_eq : ‖x‖ • e₁ = x := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
    have hz_eq : z = ‖z‖ • e₂ := by
      dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hnz_pos.ne', one_smul]
    rw [hx_eq] at hplane
    rw [hz_eq]; simp only [map_smul, smul_apply, smul_eq_mul, hplane, mul_zero]
  · intro p hp hπ φ₀
    dsimp only
    let u_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → EuclideanSpace ℝ (Fin 3) := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    have hframe : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin 3),
        ‖v₁‖ = 1 → ‖v₂‖ = 1 → inner ℝ v₁ v₂ = 0 → ∀ φ : ℝ,
        ‖Real.cos φ • v₁ + Real.sin φ • v₂‖ = 1 ∧
        ‖(-Real.sin φ) • v₁ + Real.cos φ • v₂‖ = 1 ∧
        inner ℝ (Real.cos φ • v₁ + Real.sin φ • v₂)
          ((-Real.sin φ) • v₁ + Real.cos φ • v₂) = 0 := fun v₁ v₂ hv₁ hv₂ hv₁₂ φ => by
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
    have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (hframe e₁ e₂ he₁ he₂ he₁₂ φ).1
    have hw_norm : ∀ φ : ℝ, ‖w_e φ‖ = 1 := fun φ => (hframe e₁ e₂ he₁ he₂ he₁₂ φ).2.1
    have hu₁₂ : inner ℝ (u_e φ₀) (w_e φ₀) = 0 := (hframe e₁ e₂ he₁ he₂ he₁₂ φ₀).2.2
    obtain ⟨c, hmin, -, -, -, hrad_eval⟩ :=
      exists_minimizing_clairaut_sym2Tensor hR hn hρd hρ'c hρ'pos hanti hp hπ
        (hu_norm φ₀) (hw_norm φ₀) hu₁₂
    obtain ⟨hrp, -, -, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
    have hrot_u : ∀ a : ℝ, Real.cos a • u_e φ₀ + Real.sin a • w_e φ₀ = u_e (φ₀ + a) := fun a => by
      dsimp only [u_e, w_e]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    have hrot_w : ∀ a : ℝ,
        (-Real.sin a) • u_e φ₀ + Real.cos a • w_e φ₀ = w_e (φ₀ + a) := fun a => by
      dsimp only [u_e, w_e]; rw [Real.cos_add, Real.sin_add]
      simp only [smul_add, smul_smul]; module
    have hnx' : R • (Real.cos (-(rayAngle n R p / 2)) • u_e φ₀ +
        Real.sin (-(rayAngle n R p / 2)) • w_e φ₀) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [hrot_u, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
        hu_norm, mul_one]
    have hny' : R • (Real.cos (rayAngle n R p / 2) • u_e φ₀ +
        Real.sin (rayAngle n R p / 2) • w_e φ₀) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [hrot_u, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
        hu_norm, mul_one]
    have h0 := hxray _ hnx' _ hny' c hmin
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \
        Metric.ball 0 (turn n R p / 2) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} := fun z hz =>
      ⟨hz.1, fun h0' => hz.2 (by rw [h0', Metric.mem_ball, dist_self]; exact half_pos hrp.1)⟩
    have hev := hrad_eval (turn n R p / 2) (half_pos hrp.1) (half_lt_self hrp.1) h
      (hh_cont.mono hsub) (fun z hz => hh_sym z (hsub hz)) (fun z hz => hh_rad z (hsub hz))
    rw [hev] at h0
    have hint0 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 hp.1.ne')
    rw [← hint0]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    simp only [hrot_u, hrot_w, ← sub_eq_add_neg]; rfl

/-! ## Section 4a: Generic radial-tail Leibniz differentiation lemma on `B_R \ {0} ⊂ ℝ³` -/

omit [CompleteSpace V] in
/-- Exact Fréchet derivative of `x ↦ ‖x‖` at `x ≠ 0` in any real inner product space:
`HasFDerivAt (fun y : V => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x`. -/
theorem hasFDerivAt_norm_unit {x : V} (hx : x ≠ 0) :
    HasFDerivAt (fun y : V => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have h1 : HasFDerivAt (fun y : V => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have hsq := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have heq : (fun y : V => inner ℝ (id y) (id y)) = fun y => ‖y‖ ^ 2 := by
      ext y; exact real_inner_self_eq_norm_sq y
    rw [heq] at hsq
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      smul_eq_mul, id_eq]
    rw [real_inner_comm v x]; ring
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos hnx 2).ne').comp_hasFDerivAt x h1
  have heq : ((fun t : ℝ => √t) ∘ fun y : V => ‖y‖ ^ 2) = fun y => ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  rw [Real.sqrt_sq hnx.le]
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left, conj_trivial, smul_eq_mul]
  field_simp [hnx.ne']

omit [CompleteSpace V] in
/-- Exact Fréchet derivative of the unit radial direction `x ↦ ‖x‖⁻¹ • x` at `x ≠ 0`:
`dω(x)(u) = ‖x‖⁻¹ • (u - ⟨u, ω⟩ ω)`. -/
theorem hasFDerivAt_unitDir {x : V} (hx : x ≠ 0) :
    let ω : V := ‖x‖⁻¹ • x
    HasFDerivAt (fun y : V => ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V - (innerSL ℝ ω).smulRight ω)) x := by
  intro ω
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hinv : HasFDerivAt (fun y : V => ‖y‖⁻¹) ((-(‖x‖ ^ 2)⁻¹) • innerSL ℝ ω) x :=
    (hasDerivAt_inv hnx.ne').comp_hasFDerivAt x (hasFDerivAt_norm_unit hx)
  have hsm := hinv.smul (hasFDerivAt_id x)
  have hfun : ((fun y : V => ‖y‖⁻¹) • id) = fun y : V => ‖y‖⁻¹ • y := rfl
  rw [hfun] at hsm
  refine hsm.congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
  dsimp only [ω]
  rw [smul_sub, smul_smul, smul_smul]
  have h1 : -(‖x‖ ^ 2)⁻¹ * inner ℝ (‖x‖⁻¹ • x) v =
      -(‖x‖⁻¹ * inner ℝ (‖x‖⁻¹ • x) v * ‖x‖⁻¹) := by
    rw [sq, mul_inv]; ring
  rw [h1, neg_smul]; abel

/-- Generic radial-tail Leibniz differentiation lemma on `B_R \ {0} ⊂ ℝ³`:
for `F : ℝ → E3 → ℝ` continuous on `Ioc 0 R ×ˢ (univ \ {0})` with `HasFDerivAt (F t) (DF t x) x`
for all `t ∈ Ioo 0 R` and `x ≠ 0` and continuous `DF` on `Ioc 0 R ×ˢ (univ \ {0})`, the radial-tail
integral `J(x) = ∫ t in ‖x‖..R, F t x` is continuous on `Metric.closedBall 0 R \ {0}` and has
exact Fréchet derivative `DJ(x) = (-F ‖x‖ x) • innerSL ℝ (‖x‖⁻¹ • x) + ∫ t in ‖x‖..R, DF t x`
on `Metric.ball 0 R \ {0}`, with `DJ` continuous on `Metric.closedBall 0 R \ {0}`! -/
theorem hasFDerivAt_radialTailIntegral {R : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {DF : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R)
    (hF_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => F p.1 p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)))
    (hDF_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => DF p.1 p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)))
    (hF_diff : ∀ t ∈ Ioo 0 R, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      HasFDerivAt (F t) (DF t x) x) :
    let J : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∫ t in ‖x‖..R, F t x
    let DJ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun x =>
      (-F ‖x‖ x) • innerSL ℝ (‖x‖⁻¹ • x) + ∫ t in ‖x‖..R, DF t x
    ContinuousOn J (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn DJ (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt J (DJ x) x) := by
  dsimp only
  let J : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∫ t in ‖x‖..R, F t x
  let DJ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun x =>
    (-F ‖x‖ x) • innerSL ℝ (‖x‖⁻¹ • x) + ∫ t in ‖x‖..R, DF t x
  -- Generic continuity of `x ↦ ∫ t in ‖x‖..R, G t x` for any normed target `E`
  have hcont_tail : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (G : ℝ → EuclideanSpace ℝ (Fin 3) → E),
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => G p.1 p.2)
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) →
      ContinuousOn (fun x => ∫ t in ‖x‖..R, G t x) (Metric.closedBall 0 R \ {0}) := by
    intro E _ _ _ G hG_cont
    refine Metric.continuousOn_iff.2 fun x₀ hx₀ ε hε => ?_
    have hx₀_ne : x₀ ≠ 0 := hx₀.2
    have hr₀ : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀_ne
    have hr₀_le : ‖x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀.1
    let r_min := ‖x₀‖ / 2
    have hrmin_pos : 0 < r_min := half_pos hr₀
    have hrmin_le : r_min ≤ R := (half_le_self hr₀.le).trans hr₀_le
    let K_x := Metric.closedBall x₀ (‖x₀‖ / 2)
    have hKx_sub : K_x ⊆ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) := fun y hy h0 => by
      have hd : dist y x₀ ≤ ‖x₀‖ / 2 := Metric.mem_closedBall.1 hy
      rw [h0, dist_zero_left] at hd; linarith
    have hK_sub : Icc r_min R ×ˢ K_x ⊆ Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) :=
      fun p hp => ⟨⟨hrmin_pos.trans_le hp.1.1, hp.1.2⟩, hKx_sub hp.2⟩
    have hK_comp : IsCompact (Icc r_min R ×ˢ K_x) := isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨MG, hMG⟩ := hK_comp.exists_bound_of_continuousOn (hG_cont.mono hK_sub)
    have hMG_nn : 0 ≤ MG := (norm_nonneg _).trans
      (hMG (R, x₀) ⟨⟨hrmin_le, le_rfl⟩, Metric.mem_closedBall_self (by positivity)⟩)
    have huc := hK_comp.uniformContinuousOn_of_continuous (hG_cont.mono hK_sub)
    obtain ⟨η₁, hη₁pos, hη₁⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (R + 1)))
      (div_pos hε (by positivity))
    let δ := min (min (‖x₀‖ / 2) η₁) (ε / (2 * (MG + 1)))
    have hδpos : 0 < δ := lt_min (lt_min (half_pos hr₀) hη₁pos) (div_pos hε (by positivity))
    refine ⟨δ, hδpos, fun x hx hxx₀ => ?_⟩
    have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hdx_half : dist x x₀ ≤ ‖x₀‖ / 2 :=
      hxx₀.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hx_K : x ∈ K_x := Metric.mem_closedBall.2 hdx_half
    have hdiff_norm : |‖x‖ - ‖x₀‖| ≤ dist x x₀ := by
      simpa [dist_eq_norm] using abs_norm_sub_norm_le x x₀
    have hxr_ge : r_min ≤ ‖x‖ := by
      have h1 : ‖x₀‖ - ‖x‖ ≤ ‖x₀‖ / 2 := by
        calc ‖x₀‖ - ‖x‖ ≤ |‖x₀‖ - ‖x‖| := le_abs_self _
          _ = |‖x‖ - ‖x₀‖| := abs_sub_comm _ _
          _ ≤ dist x x₀ := hdiff_norm
          _ ≤ ‖x₀‖ / 2 := hdx_half
      dsimp only [r_min]; linarith
    have hGx_c : ContinuousOn (fun t => G t x) (Icc r_min R) :=
      (hG_cont.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, hx_K⟩
    have hGx₀_c : ContinuousOn (fun t => G t x₀) (Icc r_min R) :=
      (hG_cont.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Metric.mem_closedBall_self (by positivity)⟩
    have hi1 : IntervalIntegrable (fun t => G t x) volume ‖x‖ ‖x₀‖ := by
      refine (hGx_c.mono ?_).intervalIntegrable
      exact uIcc_subset_Icc ⟨hxr_ge, hx_le⟩ ⟨half_le_self hr₀.le, hr₀_le⟩
    have hi2 : IntervalIntegrable (fun t => G t x) volume ‖x₀‖ R :=
      (hGx_c.mono (Icc_subset_Icc_left (half_le_self hr₀.le))).intervalIntegrable_of_Icc
        (μ := volume) hr₀_le
    have hi3 : IntervalIntegrable (fun t => G t x₀) volume ‖x₀‖ R :=
      (hGx₀_c.mono (Icc_subset_Icc_left (half_le_self hr₀.le))).intervalIntegrable_of_Icc
        (μ := volume) hr₀_le
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [dist_eq_norm, ← hsp, add_sub_assoc, ← intervalIntegral.integral_sub hi2 hi3]
    have h1_bd : ‖∫ t in ‖x‖..‖x₀‖, G t x‖ ≤ MG * |‖x₀‖ - ‖x‖| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht_m : t ∈ Icc r_min R := by
        have hsub : uIoc ‖x‖ ‖x₀‖ ⊆ Icc r_min R :=
          Ioc_subset_Icc_self.trans (uIcc_subset_Icc ⟨hxr_ge, hx_le⟩ ⟨half_le_self hr₀.le, hr₀_le⟩)
        exact hsub ht
      exact hMG (t, x) ⟨ht_m, hx_K⟩
    have h1_lt : ‖∫ t in ‖x‖..‖x₀‖, G t x‖ < ε / 2 := by
      have hdm : |‖x₀‖ - ‖x‖| < ε / (2 * (MG + 1)) := by
        rw [abs_sub_comm]; exact hdiff_norm.trans_lt (hxx₀.trans_le (min_le_right _ _))
      calc ‖∫ t in ‖x‖..‖x₀‖, G t x‖ ≤ MG * |‖x₀‖ - ‖x‖| := h1_bd
        _ ≤ (MG + 1) * |‖x₀‖ - ‖x‖| := by nlinarith [abs_nonneg (‖x₀‖ - ‖x‖)]
        _ < (MG + 1) * (ε / (2 * (MG + 1))) := mul_lt_mul_of_pos_left hdm (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < MG + 1).ne']
    have h2_bd : ‖∫ t in ‖x₀‖..R, (G t x - G t x₀)‖ ≤ (ε / (2 * (R + 1))) * |R - ‖x₀‖| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le hr₀_le] at ht
      have ht_m : t ∈ Icc r_min R := ⟨(half_le_self hr₀.le).trans ht.1.le, ht.2⟩
      have hd : dist (t, x) (t, x₀) < η₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hxx₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hlt := hη₁ (t, x) ⟨ht_m, hx_K⟩ (t, x₀)
        ⟨ht_m, Metric.mem_closedBall_self (by positivity)⟩ hd
      rw [dist_eq_norm] at hlt; exact hlt.le
    have h2_lt : ‖∫ t in ‖x₀‖..R, (G t x - G t x₀)‖ < ε / 2 := by
      rw [abs_of_nonneg (sub_nonneg.2 hr₀_le)] at h2_bd
      calc ‖∫ t in ‖x₀‖..R, (G t x - G t x₀)‖
          ≤ (ε / (2 * (R + 1))) * (R - ‖x₀‖) := h2_bd
        _ < (ε / (2 * (R + 1))) * (R + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < R + 1).ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hJ_cont : ContinuousOn J (Metric.closedBall 0 R \ {0}) := hcont_tail F hF_cont
  have hDJ_cont : ContinuousOn DJ (Metric.closedBall 0 R \ {0}) := by
    have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => -F ‖x‖ x)
        (Metric.closedBall 0 R \ {0}) := by
      refine (hF_cont.comp (continuous_norm.prodMk continuous_id).continuousOn fun x hx => ?_).neg
      refine ⟨⟨norm_pos_iff.2 hx.2, ?_⟩, hx.2⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have h2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => innerSL ℝ (‖x‖⁻¹ • x))
        (Metric.closedBall 0 R \ {0}) :=
      (innerSL ℝ).continuous.continuousOn.comp
        ((continuous_norm.continuousOn.inv₀
          fun (x : EuclideanSpace ℝ (Fin 3))
            (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}) =>
              norm_ne_zero_iff.2 hx.2).smul
          continuousOn_id)
        (mapsTo_univ _ _)
    exact (h1.smul h2).add (hcont_tail DF hDF_cont)
  refine ⟨hJ_cont, hDJ_cont, ?_⟩
  -- Fréchet derivative at any `x₀ ∈ Metric.ball 0 R \ {0}`
  intro x₀ hx₀
  have hx₀_ne : x₀ ≠ 0 := hx₀.2
  have hr₀ : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀_ne
  have hr₀_lt : ‖x₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx₀.1
  let ρ0 := min (‖x₀‖ / 2) ((R - ‖x₀‖) / 2)
  have hρ0_pos : 0 < ρ0 := lt_min (half_pos hr₀) (half_pos (sub_pos.2 hr₀_lt))
  let B0 := Metric.ball x₀ ρ0
  have hB0_nhds : B0 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hρ0_pos
  have hB0_ne : ∀ x ∈ B0, x ≠ 0 := fun x hx h0 => by
    have hd : dist x x₀ < ‖x₀‖ / 2 := (Metric.mem_ball.1 hx).trans_le (min_le_left _ _)
    rw [h0, dist_zero_left] at hd; linarith
  have hB0_norm_bounds : ∀ x ∈ B0, ‖x₀‖ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ (‖x₀‖ + R) / 2 := fun x hx => by
    have hd : |‖x‖ - ‖x₀‖| ≤ ρ0 := by
      calc |‖x‖ - ‖x₀‖| ≤ ‖x - x₀‖ := abs_norm_sub_norm_le x x₀
        _ = dist x x₀ := (dist_eq_norm x x₀).symm
        _ ≤ ρ0 := (Metric.mem_ball.1 hx).le
    have h1 := abs_le.1 hd
    exact ⟨by linarith [min_le_left (‖x₀‖ / 2) ((R - ‖x₀‖) / 2)],
           by linarith [min_le_right (‖x₀‖ / 2) ((R - ‖x₀‖) / 2)]⟩
  -- Compact box `Icc (‖x₀‖ / 2) R × closedBall x₀ ρ0`
  have hK_sub : Icc (‖x₀‖ / 2) R ×ˢ Metric.closedBall x₀ ρ0 ⊆
      Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) := fun p hp => by
    refine ⟨⟨(half_pos hr₀).trans_le hp.1.1, hp.1.2⟩, fun h0 => ?_⟩
    have hd : dist p.2 x₀ ≤ ‖x₀‖ / 2 := (Metric.mem_closedBall.1 hp.2).trans (min_le_left _ _)
    rw [h0, dist_zero_left] at hd; linarith
  have hK_comp : IsCompact (Icc (‖x₀‖ / 2) R ×ˢ Metric.closedBall x₀ ρ0) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨MDF, hMDF⟩ := hK_comp.exists_bound_of_continuousOn (hDF_cont.mono hK_sub)
  -- Piece 1: fixed-interval derivative of `x ↦ ∫ t in ‖x₀‖..R, F t x`
  have hP1 : HasFDerivAt (fun x => ∫ t in ‖x₀‖..R, F t x) (∫ t in ‖x₀‖..R, DF t x₀) x₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (a := ‖x₀‖) (b := R) (F := fun x t => F t x) (F' := fun x t => DF t x)
      (bound := fun _ => MDF) hB0_nhds ?_ ?_ ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
    · filter_upwards [hB0_nhds] with x hx
      have hc : ContinuousOn (fun t => F t x) (Icc ‖x₀‖ R) :=
        (hF_cont.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht => ⟨⟨(half_le_self hr₀.le).trans ht.1, ht.2⟩, Metric.ball_subset_closedBall hx⟩
      rw [uIoc_of_le hr₀_lt.le]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · have hc : ContinuousOn (fun t => F t x₀) (Icc ‖x₀‖ R) :=
        (hF_cont.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht =>
            ⟨⟨(half_le_self hr₀.le).trans ht.1, ht.2⟩, Metric.mem_closedBall_self hρ0_pos.le⟩
      exact hc.intervalIntegrable_of_Icc (μ := volume) hr₀_lt.le
    · have hc : ContinuousOn (fun t => DF t x₀) (Icc ‖x₀‖ R) :=
        (hDF_cont.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht =>
            ⟨⟨(half_le_self hr₀.le).trans ht.1, ht.2⟩, Metric.mem_closedBall_self hρ0_pos.le⟩
      rw [uIoc_of_le hr₀_lt.le]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht x hx => ?_
      rw [uIoc_of_le hr₀_lt.le] at ht
      exact hMDF (t, x)
        ⟨⟨(half_le_self hr₀.le).trans ht.1.le, ht.2⟩, Metric.ball_subset_closedBall hx⟩
    · have hae : ∀ᵐ t ∂volume, t ≠ R := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton R
      filter_upwards [hae] with t ht_ne ht x hx
      rw [uIoc_of_le hr₀_lt.le] at ht
      exact hF_diff t ⟨hr₀.trans ht.1, lt_of_le_of_ne ht.2 ht_ne⟩ x (hB0_ne x hx)
  -- Piece 2: endpoint derivative of `x ↦ -∫ t in ‖x₀‖..‖x‖, F t x₀`
  have hP2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => -(∫ t in ‖x₀‖..‖x‖, F t x₀))
      ((-F ‖x₀‖ x₀) • innerSL ℝ (‖x₀‖⁻¹ • x₀)) x₀ := by
    have hc_F0 : ContinuousOn (fun t => F t x₀) (Icc (‖x₀‖ / 2) R) :=
      (hF_cont.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Metric.mem_closedBall_self hρ0_pos.le⟩
    have hprim : HasDerivAt (fun r => ∫ t in ‖x₀‖..r, F t x₀) (F ‖x₀‖ x₀) ‖x₀‖ :=
      intervalIntegral.integral_hasDerivAt_right
        (by exact intervalIntegrable_iff.2 (by simp))
        ((hc_F0.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo ‖x₀‖
          ⟨half_lt_self hr₀, hr₀_lt⟩)
        (hc_F0.continuousAt (Icc_mem_nhds (half_lt_self hr₀) hr₀_lt))
    exact (hprim.neg).comp_hasFDerivAt x₀ (hasFDerivAt_norm_unit hx₀_ne)
  -- Piece 3: remainder `x ↦ -∫ t in ‖x₀‖..‖x‖, (F t x - F t x₀)` has zero Fréchet derivative!
  have hP3 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => -(∫ t in ‖x₀‖..‖x‖, (F t x - F t x₀)))
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have huc := hK_comp.uniformContinuousOn_of_continuous (hF_cont.mono hK_sub)
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) (lt_min hρ0_pos hηpos)]
      with h hh
    have hh_ρ : ‖h‖ < ρ0 := by
      have := mem_ball_zero_iff.1 hh; exact this.trans_le (min_le_left _ _)
    have hh_η : ‖h‖ < η := by
      have := mem_ball_zero_iff.1 hh; exact this.trans_le (min_le_right _ _)
    have hxh_B0 : x₀ + h ∈ B0 := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh_ρ
    have hxh_bd := hB0_norm_bounds (x₀ + h) hxh_B0
    have hdiff_r : |‖x₀ + h‖ - ‖x₀‖| ≤ ‖h‖ := by
      simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (x₀ + h) x₀
    simp only [intervalIntegral.integral_same, neg_zero, sub_zero, zero_apply, norm_neg]
    have hbd : ‖∫ t in ‖x₀‖..‖x₀ + h‖, (F t (x₀ + h) - F t x₀)‖ ≤ c * |‖x₀ + h‖ - ‖x₀‖| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht_m : t ∈ Icc (‖x₀‖ / 2) R :=
        (Ioc_subset_Icc_self.trans (uIcc_subset_Icc ⟨half_le_self hr₀.le, hr₀_lt.le⟩
          ⟨hxh_bd.1, hxh_bd.2.trans (by linarith)⟩)) ht
      have hd : dist (t, x₀ + h) (t, x₀) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, add_sub_cancel_left]
        exact hh_η
      have hlt := hη (t, x₀ + h) ⟨ht_m, Metric.ball_subset_closedBall hxh_B0⟩
        (t, x₀) ⟨ht_m, Metric.mem_closedBall_self hρ0_pos.le⟩ hd
      rw [dist_eq_norm] at hlt; exact hlt.le
    exact hbd.trans (mul_le_mul_of_nonneg_left hdiff_r hc.le)
  -- Combine `hP2 + hP1 + hP3` and match `J` on `B0`!
  have hsum := (hP2.add hP1).add hP3
  have hev : J =ᶠ[𝓝 x₀] fun x =>
      (-(∫ t in ‖x₀‖..‖x‖, F t x₀) + ∫ t in ‖x₀‖..R, F t x) +
        -(∫ t in ‖x₀‖..‖x‖, (F t x - F t x₀)) := by
    filter_upwards [hB0_nhds] with x hx
    have hxb := hB0_norm_bounds x hx
    have hFx_c : ContinuousOn (fun t => F t x) (Icc (‖x₀‖ / 2) R) :=
      (hF_cont.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Metric.ball_subset_closedBall hx⟩
    have hFx₀_c : ContinuousOn (fun t => F t x₀) (Icc (‖x₀‖ / 2) R) :=
      (hF_cont.mono hK_sub).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Metric.mem_closedBall_self hρ0_pos.le⟩
    have hi1 : IntervalIntegrable (fun t => F t x) volume ‖x₀‖ ‖x‖ :=
      (hFx_c.mono (uIcc_subset_Icc ⟨half_le_self hr₀.le, hr₀_lt.le⟩
        ⟨hxb.1, hxb.2.trans (by linarith)⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t => F t x₀) volume ‖x₀‖ ‖x‖ :=
      (hFx₀_c.mono (uIcc_subset_Icc ⟨half_le_self hr₀.le, hr₀_lt.le⟩
        ⟨hxb.1, hxb.2.trans (by linarith)⟩)).intervalIntegrable
    have hi3 : IntervalIntegrable (fun t => F t x) volume ‖x‖ R :=
      (hFx_c.mono (Icc_subset_Icc_left hxb.1)).intervalIntegrable_of_Icc (μ := volume)
        (hxb.2.trans (by linarith))
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi3
    rw [intervalIntegral.integral_sub hi1 hi2]
    dsimp only [J]; linarith
  have hfinal := hsum.congr_of_eventuallyEq hev
  simpa [DJ, add_zero] using hfinal

/-! ## Section 4b: Explicit coordinate-free Fubini radial gauge on `B_R \ {0} ⊂ ℝ³` -/

/-- A twice continuously differentiable symmetric bilinear 2-tensor field `h` on
`Metric.closedBall 0 R ⊂ ℝ³`: for each fixed pair `(u, w)` of vectors, `y ↦ h y u w` has
continuous Fréchet derivative `Dh x u w : E3 →L[ℝ] ℝ` on `Metric.closedBall 0 R`, and for each
fixed triple `(d, u, w)`, `y ↦ Dh y u w d` has continuous Fréchet derivative
`D2h x d u w : E3 →L[ℝ] ℝ` on `Metric.closedBall 0 R`. -/
structure IsC2Sym2TensorOnBall
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (R : ℝ) : Prop where
  symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ u w, h x u w = h x w u
  cont_h : ContinuousOn h (Metric.closedBall 0 R)
  hasFDeriv_h : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ u w,
    HasFDerivWithinAt (fun y => h y u w) (Dh x u w) (Metric.closedBall 0 R) x
  hasFDeriv_Dh : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ d u w,
    HasFDerivWithinAt (fun y => Dh y u w d) (D2h x d u w) (Metric.closedBall 0 R) x
  cont_Dh : ∀ u w, ContinuousOn (fun x => Dh x u w) (Metric.closedBall 0 R)
  cont_D2h : ∀ d u w, ContinuousOn (fun x => D2h x d u w) (Metric.closedBall 0 R)

omit [CompleteSpace V] in
/-- Helper: `HasFDerivAt` of `x ↦ t • (‖x‖⁻¹ • x)` at `x ≠ 0` in any real inner product space. -/
private theorem hasFDerivAt_scale_unitDir {t : ℝ} {x : V} (hx : x ≠ 0) :
    let ω : V := ‖x‖⁻¹ • x
    let dω : V →L[ℝ] V :=
      ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V - (innerSL ℝ ω).smulRight ω)
    HasFDerivAt (fun y : V => t • (‖y‖⁻¹ • y)) (t • dω) x :=
  (hasFDerivAt_unitDir hx).const_smul t

omit [CompleteSpace V] in
/-- Helper: `HasFDerivAt` of the orthogonal projection `x ↦ e - ⟨e, ‖x‖⁻¹ • x⟩ • (‖x‖⁻¹ • x)`
at `x ≠ 0` in any real inner product space, factoring cleanly through `dω(x)`. -/
private theorem hasFDerivAt_orthProj_unitDir (e : V) {x : V} (hx : x ≠ 0) :
    let ω : V := ‖x‖⁻¹ • x
    let dω : V →L[ℝ] V :=
      ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V - (innerSL ℝ ω).smulRight ω)
    HasFDerivAt
      (fun y : V => e - inner ℝ e (‖y‖⁻¹ • y) • (‖y‖⁻¹ • y))
      (-((((innerSL ℝ e).comp dω).smulRight ω) + inner ℝ e ω • dω)) x := by
  intro ω dω
  have hω : HasFDerivAt (fun y : V => ‖y‖⁻¹ • y) dω x := hasFDerivAt_unitDir hx
  have hin : HasFDerivAt (fun y : V => inner ℝ e (‖y‖⁻¹ • y))
      ((innerSL ℝ e).comp dω) x :=
    (innerSL ℝ e).hasFDerivAt.comp x hω
  have hsm := hin.smul hω
  have hsub := (hasFDerivAt_const e x).sub hsm
  refine hsub.congr_fderiv ?_
  ext v
  simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  module

/-- Radial-tail weight `Φ_W(s) = ∫ u in s..R, 1 / (2 * u ^ 2 * n u)` on `(0, R]`. -/
def radialTailWeight (n : ℝ → ℝ) (R s : ℝ) : ℝ :=
  ∫ u in s..R, 1 / (2 * u ^ 2 * n u)

theorem radialTailWeight_self (n : ℝ → ℝ) (R : ℝ) : radialTailWeight n R R = 0 :=
  intervalIntegral.integral_same

theorem radialTailWeight_continuousOn_and_hasDerivAt {n : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ContinuousOn (radialTailWeight n R) (Ioc 0 R) ∧
      (∀ s ∈ Ioo 0 R, HasDerivAt (radialTailWeight n R) (-(1 / (2 * s ^ 2 * n s))) s) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  have hn := hH.simple.cont
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hn_pos : ∀ u ∈ Ioc 0 R, 0 < n u := fun u hu => by
    have hρu : 0 < rho n u := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hu.1.le, hu.2⟩ hu.1; rwa [rho_zero] at this
    exact (mul_pos_iff_of_pos_left hu.1).1 hρu
  have hf_cont : ContinuousOn (fun u : ℝ => 1 / (2 * u ^ 2 * n u)) (Ioc 0 R) :=
    continuousOn_const.div
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hn.mono Ioc_subset_Icc_self))
      fun u hu => mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu.1.ne')) (hn_pos u hu).ne'
  refine ⟨?_, ?_⟩
  · intro s₀ hs₀
    let a := s₀ / 2
    have ha0 : 0 < a := half_pos hs₀.1
    have haR : a ≤ R := (half_le_self hs₀.1.le).trans hs₀.2
    have hf_Icc : ContinuousOn (fun u : ℝ => 1 / (2 * u ^ 2 * n u)) (Icc a R) :=
      hf_cont.mono fun u hu => ⟨ha0.trans_le hu.1, hu.2⟩
    have hprim : ContinuousOn (fun s => ∫ u in a..s, 1 / (2 * u ^ 2 * n u)) (Icc a R) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := R)
        (f := fun u => 1 / (2 * u ^ 2 * n u))
        (by rw [uIcc_of_le haR]; exact hf_Icc.integrableOn_Icc)
      rwa [uIcc_of_le haR] at h1
    have htail_Icc : ContinuousOn (radialTailWeight n R) (Icc a R) := by
      refine ((continuousOn_const (c := ∫ u in a..R, 1 / (2 * u ^ 2 * n u))).sub hprim).congr
        fun s hs => ?_
      have hi1 := (hf_Icc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc
        (μ := volume) hs.1
      have hi2 := (hf_Icc.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc
        (μ := volume) hs.2
      have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      simp only [Pi.sub_apply, radialTailWeight]; linarith
    exact (htail_Icc s₀ ⟨half_le_self hs₀.1.le, hs₀.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, half_lt_self hs₀.1,
        fun s hs => ⟨hs.1.le, hs.2.2⟩⟩)
  · intro s hs
    have hf_Icc : ContinuousOn (fun u : ℝ => 1 / (2 * u ^ 2 * n u)) (Icc (s / 2) R) :=
      hf_cont.mono fun u hu => ⟨(half_pos hs.1).trans_le hu.1, hu.2⟩
    exact intervalIntegral.integral_hasDerivAt_left
      ((hf_Icc.mono (Icc_subset_Icc_left (half_le_self hs.1.le))).intervalIntegrable_of_Icc
        (μ := volume) hs.2.le)
      ((hf_Icc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
        ⟨half_lt_self hs.1, hs.2⟩)
      (hf_Icc.continuousAt (Icc_mem_nhds (half_lt_self hs.1) hs.2))

/-! ## Section 4b-2: Polymorphic continuity & basis-sum radial-tail C¹ helpers -/

omit [CompleteSpace V] in
private lemma unitDir_norm {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']

omit [CompleteSpace V] in
private lemma unitDir_dω_apply_self {x : V} (hx : x ≠ 0) :
    let ω : V := ‖x‖⁻¹ • x
    (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V - (innerSL ℝ ω).smulRight ω)) ω = 0 := by
  intro ω
  have h1 : inner ℝ ω ω = 1 := by
    rw [real_inner_self_eq_norm_sq, unitDir_norm hx, one_pow]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h1, one_smul, sub_self, smul_zero]

omit [CompleteSpace V] in
private lemma unitDir_dω_apply_orth {x z : V} (hz : inner ℝ z (‖x‖⁻¹ • x) = 0) :
    let ω : V := ‖x‖⁻¹ • x
    (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V - (innerSL ℝ ω).smulRight ω)) z = ‖x‖⁻¹ • z := by
  intro ω
  have hz' : inner ℝ ω z = 0 := by rw [real_inner_comm]; exact hz
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hz', zero_smul, sub_zero]

omit [CompleteSpace V] in
private lemma orthProj_d_apply_self (e : V) {x : V} (hx : x ≠ 0) :
    let ω : V := ‖x‖⁻¹ • x
    let dω : V →L[ℝ] V :=
      ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V - (innerSL ℝ ω).smulRight ω)
    (-((((innerSL ℝ e).comp dω).smulRight ω) + inner ℝ e ω • dω)) ω = 0 := by
  intro ω dω
  have h0 : dω ω = 0 := unitDir_dω_apply_self hx
  simp only [neg_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, smul_apply, h0, map_zero, zero_smul, smul_zero, add_zero,
    neg_zero]

omit [CompleteSpace V] in
private lemma continuous_smulRight_clm :
    Continuous (fun p : (V →L[ℝ] ℝ) × V => p.1.smulRight p.2) :=
  (ContinuousLinearMap.smulRightL ℝ V V).isBoundedBilinearMap.continuous

omit [CompleteSpace V] in
private lemma continuousOn_unitDir :
    ContinuousOn (fun x : V => ‖x‖⁻¹ • x) ({(0 : V)}ᶜ) :=
  (continuous_norm.continuousOn.inv₀ fun _ hx => norm_ne_zero_iff.2 hx).smul continuousOn_id

omit [CompleteSpace V] in
private lemma continuousOn_dω :
    ContinuousOn
      (fun x : V =>
        ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V -
          (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)))
      ({(0 : V)}ᶜ) := by
  have hω : ContinuousOn (fun x : V => ‖x‖⁻¹ • x) ({(0 : V)}ᶜ) := continuousOn_unitDir
  have hin : ContinuousOn (fun x : V => innerSL ℝ (‖x‖⁻¹ • x)) ({(0 : V)}ᶜ) :=
    (innerSL ℝ).continuous.continuousOn.comp hω (mapsTo_univ _ _)
  have hsr : ContinuousOn
      (fun x : V => (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)) ({(0 : V)}ᶜ) :=
    continuous_smulRight_clm.comp_continuousOn (hin.prodMk hω)
  exact (continuous_norm.continuousOn.inv₀ fun _ hx => norm_ne_zero_iff.2 hx).smul
    (continuousOn_const.sub hsr)

omit [CompleteSpace V] in
private lemma continuousOn_orthProj (e : V) :
    ContinuousOn (fun x : V => e - inner ℝ e (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)) ({(0 : V)}ᶜ) :=
  continuousOn_const.sub
    ((ContinuousOn.inner (𝕜 := ℝ) continuousOn_const continuousOn_unitDir).smul
      continuousOn_unitDir)

omit [CompleteSpace V] in
private lemma continuousOn_orthProj_d (e : V) :
    ContinuousOn
      (fun x : V =>
        let ω : V := ‖x‖⁻¹ • x
        let dω : V →L[ℝ] V :=
          ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V - (innerSL ℝ ω).smulRight ω);
        -((((innerSL ℝ e).comp dω).smulRight ω) + inner ℝ e ω • dω))
      ({(0 : V)}ᶜ) := by
  have hω : ContinuousOn (fun x : V => ‖x‖⁻¹ • x) ({(0 : V)}ᶜ) := continuousOn_unitDir
  have hdω : ContinuousOn
      (fun x : V =>
        ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V - (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)))
      ({(0 : V)}ᶜ) := continuousOn_dω
  have hc1 : ContinuousOn
      (fun x : V =>
        (innerSL ℝ e).comp (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ V -
          (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x))))
      ({(0 : V)}ᶜ) :=
    continuousOn_const.clm_comp hdω
  have hsr := continuous_smulRight_clm.comp_continuousOn (hc1.prodMk hω)
  exact (hsr.add ((ContinuousOn.inner (𝕜 := ℝ) continuousOn_const hω).smul hdω)).neg

private lemma euclideanSpace_sum_single (y : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) y •
      EuclideanSpace.single i (1 : ℝ) = y := by
  ext j
  simp only [EuclideanSpace.inner_single_left, one_mul, conj_trivial]
  change (∑ i : Fin 3, y.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp j = y.ofLp j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma orthProj_sum_eq (ω z : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z •
      (EuclideanSpace.single i (1 : ℝ) - inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω) =
    z - inner ℝ z ω • ω := by
  simp only [smul_sub, Finset.sum_sub_distrib, euclideanSpace_sum_single, smul_smul,
    ← Finset.sum_smul]
  congr 1
  have h1 : inner ℝ z ω =
      ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω := by
    conv_lhs => rw [← euclideanSpace_sum_single z]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, conj_trivial]
  rw [h1]

private lemma uniqueDiffOn_closedBall_E3 {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
  uniqueDiffOn_convex (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    ⟨0, mem_interior.2 ⟨Metric.ball 0 R, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self hR⟩⟩

private lemma h_basis_expand
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (x u w : EuclideanSpace ℝ (Fin 3)) :
    h x u w = ∑ j : Fin 3, ∑ l : Fin 3,
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) u *
        inner ℝ (EuclideanSpace.single l (1 : ℝ)) w *
        h x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
  conv_lhs => rw [← euclideanSpace_sum_single u, ← euclideanSpace_sum_single w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private lemma IsC2Sym2TensorOnBall.Dh_add_left
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 R)
    (u₁ u₂ w : EuclideanSpace ℝ (Fin 3)) :
    Dh x (u₁ + u₂) w = Dh x u₁ w + Dh x u₂ w := by
  have hsum := (hh.hasFDeriv_h x hx u₁ w).add (hh.hasFDeriv_h x hx u₂ w)
  have heq : ((fun y => h y u₁ w) + fun y => h y u₂ w) = fun y => h y (u₁ + u₂) w := by
    ext y; simp only [Pi.add_apply, map_add, add_apply]
  rw [heq] at hsum
  exact (uniqueDiffOn_closedBall_E3 hR).eq hx (hh.hasFDeriv_h x hx (u₁ + u₂) w) hsum

private lemma IsC2Sym2TensorOnBall.Dh_smul_left
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 R)
    (c : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    Dh x (c • u) w = c • Dh x u w := by
  have hsm := (hh.hasFDeriv_h x hx u w).const_smul c
  have heq : (c • fun y => h y u w) = fun y => h y (c • u) w := by
    ext y; simp only [Pi.smul_apply, map_smul, smul_apply]
  rw [heq] at hsm
  exact (uniqueDiffOn_closedBall_E3 hR).eq hx (hh.hasFDeriv_h x hx (c • u) w) hsm

private lemma IsC2Sym2TensorOnBall.Dh_add_right
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 R)
    (u w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    Dh x u (w₁ + w₂) = Dh x u w₁ + Dh x u w₂ := by
  have hsum := (hh.hasFDeriv_h x hx u w₁).add (hh.hasFDeriv_h x hx u w₂)
  have heq : ((fun y => h y u w₁) + fun y => h y u w₂) = fun y => h y u (w₁ + w₂) := by
    ext y; simp only [Pi.add_apply, map_add]
  rw [heq] at hsum
  exact (uniqueDiffOn_closedBall_E3 hR).eq hx (hh.hasFDeriv_h x hx u (w₁ + w₂)) hsum

private lemma IsC2Sym2TensorOnBall.Dh_smul_right
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 R)
    (c : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    Dh x u (c • w) = c • Dh x u w := by
  have hsm := (hh.hasFDeriv_h x hx u w).const_smul c
  have heq : (c • fun y => h y u w) = fun y => h y u (c • w) := by
    ext y; simp only [Pi.smul_apply, map_smul]
  rw [heq] at hsm
  exact (uniqueDiffOn_closedBall_E3 hR).eq hx (hh.hasFDeriv_h x hx u (c • w)) hsm

private lemma IsC2Sym2TensorOnBall.Dh_sum_left
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 R)
    {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) :
    Dh x (∑ i ∈ s, f i) w = ∑ i ∈ s, Dh x (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hh.Dh_smul_left hR hx 0 0 w
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hh.Dh_add_left hR hx, ih, Finset.sum_insert ha]

private lemma IsC2Sym2TensorOnBall.Dh_sum_right
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 R)
    (u : EuclideanSpace ℝ (Fin 3)) {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3)) :
    Dh x u (∑ i ∈ s, f i) = ∑ i ∈ s, Dh x u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hh.Dh_smul_right hR hx 0 u 0
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hh.Dh_add_right hR hx, ih, Finset.sum_insert ha]

private lemma IsC2Sym2TensorOnBall.Dh_basis_expand
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 R)
    (u w d : EuclideanSpace ℝ (Fin 3)) :
    Dh x u w d = ∑ j : Fin 3, ∑ l : Fin 3,
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) u *
        inner ℝ (EuclideanSpace.single l (1 : ℝ)) w *
        Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) d := by
  conv_lhs => rw [← euclideanSpace_sum_single u, ← euclideanSpace_sum_single w]
  rw [hh.Dh_sum_left hR hx]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hh.Dh_smul_left hR hx, hh.Dh_sum_right hR hx]
  simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hh.Dh_smul_right hR hx, smul_apply, smul_eq_mul, mul_assoc]

private lemma IsC2Sym2TensorOnBall.Dh_basis_expand3
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.closedBall 0 R)
    (u w d : EuclideanSpace ℝ (Fin 3)) :
    Dh x u w d = ∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      inner ℝ (EuclideanSpace.single k (1 : ℝ)) d *
        inner ℝ (EuclideanSpace.single j (1 : ℝ)) u *
        inner ℝ (EuclideanSpace.single l (1 : ℝ)) w *
        Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ)) := by
  conv_lhs => rw [← euclideanSpace_sum_single d]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, hh.Dh_basis_expand hR hx u w (EuclideanSpace.single k (1 : ℝ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

private lemma IsC2Sym2TensorOnBall.exists_h_bound
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R) :
    ∃ Mh : ℝ, 0 ≤ Mh ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ u w : EuclideanSpace ℝ (Fin 3), |h x u w| ≤ Mh * ‖u‖ * ‖w‖ := by
  have he_norm : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i => by
    rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  have hbd_pair : ∀ j l : Fin 3, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        |h x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))| ≤ M := by
    intro j l
    have hc : ContinuousOn
        (fun x => h x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)))
        (Metric.closedBall 0 R) :=
      (hh.cont_h.clm_apply (continuousOn_const (c := EuclideanSpace.single j (1 : ℝ)))).clm_apply
        (continuousOn_const (c := EuclideanSpace.single l (1 : ℝ)))
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).exists_bound_of_continuousOn hc
    exact ⟨M, (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hR.le)),
      fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩
  choose M hM_nn hM using hbd_pair
  refine ⟨∑ j : Fin 3, ∑ l : Fin 3, M j l,
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hM_nn j l, ?_⟩
  intro x hx u w
  rw [h_basis_expand h x u w]
  have h1 : |∑ j : Fin 3, ∑ l : Fin 3,
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) u *
        inner ℝ (EuclideanSpace.single l (1 : ℝ)) w *
        h x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))| ≤
      ∑ j : Fin 3, ∑ l : Fin 3, M j l * ‖u‖ * ‖w‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul]
    have hju : |inner ℝ (EuclideanSpace.single j (1 : ℝ)) u| ≤ ‖u‖ := by
      calc |inner ℝ (EuclideanSpace.single j (1 : ℝ)) u|
          ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = ‖u‖ := by rw [he_norm j, one_mul]
    have hlw : |inner ℝ (EuclideanSpace.single l (1 : ℝ)) w| ≤ ‖w‖ := by
      calc |inner ℝ (EuclideanSpace.single l (1 : ℝ)) w|
          ≤ ‖EuclideanSpace.single l (1 : ℝ)‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ = ‖w‖ := by rw [he_norm l, one_mul]
    have hprod1 : |inner ℝ (EuclideanSpace.single j (1 : ℝ)) u| *
        |inner ℝ (EuclideanSpace.single l (1 : ℝ)) w| ≤ ‖u‖ * ‖w‖ :=
      mul_le_mul hju hlw (abs_nonneg _) (norm_nonneg _)
    calc |inner ℝ (EuclideanSpace.single j (1 : ℝ)) u| *
          |inner ℝ (EuclideanSpace.single l (1 : ℝ)) w| *
          |h x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))|
        ≤ (‖u‖ * ‖w‖) * M j l :=
          mul_le_mul hprod1 (hM j l x hx) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M j l * ‖u‖ * ‖w‖ := by ring
  refine h1.trans_eq ?_
  simp only [← Finset.sum_mul]

private lemma IsC2Sym2TensorOnBall.exists_Dh_bound
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {R : ℝ}
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) (hR : 0 < R) :
    ∃ MDh : ℝ, 0 ≤ MDh ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ u w d : EuclideanSpace ℝ (Fin 3), |Dh x u w d| ≤ MDh * ‖u‖ * ‖w‖ * ‖d‖ := by
  have he_norm : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i => by
    rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  have hbd_pair : ∀ j l : Fin 3, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ‖Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))‖ ≤ M := by
    intro j l
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).exists_bound_of_continuousOn
      (hh.cont_Dh (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)))
    exact ⟨M, (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hR.le)), hM⟩
  choose M hM_nn hM using hbd_pair
  refine ⟨∑ j : Fin 3, ∑ l : Fin 3, M j l,
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hM_nn j l, ?_⟩
  intro x hx u w d
  rw [hh.Dh_basis_expand hR hx u w d]
  have h1 : |∑ j : Fin 3, ∑ l : Fin 3,
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) u *
        inner ℝ (EuclideanSpace.single l (1 : ℝ)) w *
        Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) d| ≤
      ∑ j : Fin 3, ∑ l : Fin 3, M j l * ‖u‖ * ‖w‖ * ‖d‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul]
    have hju : |inner ℝ (EuclideanSpace.single j (1 : ℝ)) u| ≤ ‖u‖ := by
      calc |inner ℝ (EuclideanSpace.single j (1 : ℝ)) u|
          ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = ‖u‖ := by rw [he_norm j, one_mul]
    have hlw : |inner ℝ (EuclideanSpace.single l (1 : ℝ)) w| ≤ ‖w‖ := by
      calc |inner ℝ (EuclideanSpace.single l (1 : ℝ)) w|
          ≤ ‖EuclideanSpace.single l (1 : ℝ)‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ = ‖w‖ := by rw [he_norm l, one_mul]
    have hDh : |Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) d| ≤
        M j l * ‖d‖ := by
      calc |Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) d|
          = ‖Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) d‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))‖ * ‖d‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M j l * ‖d‖ := mul_le_mul_of_nonneg_right (hM j l x hx) (norm_nonneg d)
    have hprod1 : |inner ℝ (EuclideanSpace.single j (1 : ℝ)) u| *
        |inner ℝ (EuclideanSpace.single l (1 : ℝ)) w| ≤ ‖u‖ * ‖w‖ :=
      mul_le_mul hju hlw (abs_nonneg _) (norm_nonneg _)
    calc |inner ℝ (EuclideanSpace.single j (1 : ℝ)) u| *
          |inner ℝ (EuclideanSpace.single l (1 : ℝ)) w| *
          |Dh x (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) d|
        ≤ (‖u‖ * ‖w‖) * (M j l * ‖d‖) :=
          mul_le_mul hprod1 hDh (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M j l * ‖u‖ * ‖w‖ * ‖d‖ := by ring
  refine h1.trans_eq ?_
  simp only [← Finset.sum_mul]

/-- Generic C¹ radial-tail differentiability for a bilinear 2-tensor evaluation
`F t x = α t * h (t • ω x) (u x) (w x)` via basis-sum expansion (depth-1 CLMs only). -/
private theorem radialTail_bilin_eval_c1 {R : ℝ} {α : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {u w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Du Dw : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hα : ContinuousOn α (Ioc 0 R)) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hu_cont : ContinuousOn u ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hw_cont : ContinuousOn w ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hDu_cont : ContinuousOn Du ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hDw_cont : ContinuousOn Dw ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hu_diff : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → HasFDerivAt u (Du x) x)
    (hw_diff : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → HasFDerivAt w (Dw x) x) :
    let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun t x => α t * h (t • (‖x‖⁻¹ • x)) (u x) (w x)
    ∃ DF : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => F p.1 p.2)
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => DF p.1 p.2)
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) ∧
      (∀ t ∈ Ioo 0 R, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → HasFDerivAt (F t) (DF t x) x) ∧
      (∀ t ∈ Ioc 0 R, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ∀ v : EuclideanSpace ℝ (Fin 3),
        let ω := ‖x‖⁻¹ • x
        let dω := ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
          (innerSL ℝ ω).smulRight ω)
        DF t x v = α t * (h (t • ω) (u x) (Dw x v) + h (t • ω) (Du x v) (w x) +
          Dh (t • ω) (u x) (w x) (t • dω v))) := by
  dsimp only
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ)
  let ωf : E3 → E3 := fun x => ‖x‖⁻¹ • x
  let dωf : E3 → E3 →L[ℝ] E3 := fun x =>
    ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (ωf x)).smulRight (ωf x))
  let DF : ℝ → E3 → E3 →L[ℝ] ℝ := fun t x =>
    α t • ∑ j : Fin 3, ∑ l : Fin 3,
      ((inner ℝ (e j) (u x) * inner ℝ (e l) (w x)) •
          ((Dh (t • ωf x) (e j) (e l)).comp (t • dωf x)) +
        (inner ℝ (e j) (u x) * h (t • ωf x) (e j) (e l)) • ((innerSL ℝ (e l)).comp (Dw x)) +
        (inner ℝ (e l) (w x) * h (t • ωf x) (e j) (e l)) • ((innerSL ℝ (e j)).comp (Du x)))
  have hmaps : MapsTo (fun p : ℝ × E3 => p.1 • ωf p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ))
      (Metric.closedBall 0 R) := fun p hp => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hp.1.1.le,
      unitDir_norm hp.2, mul_one]
    exact hp.1.2
  have hsc_cont : ContinuousOn (fun p : ℝ × E3 => p.1 • ωf p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    continuous_fst.continuousOn.smul (continuousOn_unitDir.comp continuous_snd.continuousOn
      fun _ hp => hp.2)
  have hh_p : ContinuousOn (fun p : ℝ × E3 => h (p.1 • ωf p.2)) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hh.cont_h.comp hsc_cont hmaps
  have hu_p : ContinuousOn (fun p : ℝ × E3 => u p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hu_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hw_p : ContinuousOn (fun p : ℝ × E3 => w p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hw_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hDu_p : ContinuousOn (fun p : ℝ × E3 => Du p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hDu_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hDw_p : ContinuousOn (fun p : ℝ × E3 => Dw p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hDw_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hdω_p : ContinuousOn (fun p : ℝ × E3 => p.1 • dωf p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    continuous_fst.continuousOn.smul (continuousOn_dω.comp continuous_snd.continuousOn
      fun _ hp => hp.2)
  have hα_p : ContinuousOn (fun p : ℝ × E3 => α p.1) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hα.comp continuous_fst.continuousOn fun _ hp => hp.1
  have hF_c : ContinuousOn (fun p : ℝ × E3 => α p.1 * h (p.1 • ωf p.2) (u p.2) (w p.2))
      (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hα_p.mul ((hh_p.clm_apply hu_p).clm_apply hw_p)
  have hDF_c : ContinuousOn (fun p : ℝ × E3 => DF p.1 p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) := by
    refine hα_p.smul (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ => ?_)
    have hju : ContinuousOn (fun p : ℝ × E3 => inner ℝ (e j) (u p.2)) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
      ContinuousOn.inner (𝕜 := ℝ) continuousOn_const hu_p
    have hlw : ContinuousOn (fun p : ℝ × E3 => inner ℝ (e l) (w p.2)) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
      ContinuousOn.inner (𝕜 := ℝ) continuousOn_const hw_p
    have hh_jl : ContinuousOn (fun p : ℝ × E3 => h (p.1 • ωf p.2) (e j) (e l))
        (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
      (hh_p.clm_apply continuousOn_const).clm_apply continuousOn_const
    have hDh_jl : ContinuousOn (fun p : ℝ × E3 => Dh (p.1 • ωf p.2) (e j) (e l))
        (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
      (hh.cont_Dh (e j) (e l)).comp hsc_cont hmaps
    exact (((hju.mul hlw).smul (hDh_jl.clm_comp hdω_p)).add
      ((hju.mul hh_jl).smul (continuousOn_const.clm_comp hDw_p))).add
      ((hlw.mul hh_jl).smul (continuousOn_const.clm_comp hDu_p))
  refine ⟨DF, hF_c, hDF_c, ?_, ?_⟩
  · intro t ht x hx
    have hball : t • ωf x ∈ Metric.ball (0 : E3) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
        unitDir_norm hx, mul_one]
      exact ht.2
    have hnhds : Metric.closedBall (0 : E3) R ∈ 𝓝 (t • ωf x) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball) Metric.ball_subset_closedBall
    have hterm : ∀ j l : Fin 3,
        HasFDerivAt (fun y : E3 => inner ℝ (e j) (u y) * inner ℝ (e l) (w y) *
          h (t • ωf y) (e j) (e l))
          ((inner ℝ (e j) (u x) * inner ℝ (e l) (w x)) •
              ((Dh (t • ωf x) (e j) (e l)).comp (t • dωf x)) +
            (inner ℝ (e j) (u x) * h (t • ωf x) (e j) (e l)) • ((innerSL ℝ (e l)).comp (Dw x)) +
            (inner ℝ (e l) (w x) * h (t • ωf x) (e j) (e l)) • ((innerSL ℝ (e j)).comp (Du x)))
          x := fun j l => by
      have hd1 : HasFDerivAt (fun y : E3 => inner ℝ (e j) (u y))
          ((innerSL ℝ (e j)).comp (Du x)) x :=
        (innerSL ℝ (e j)).hasFDerivAt.comp x (hu_diff x hx)
      have hd2 : HasFDerivAt (fun y : E3 => inner ℝ (e l) (w y))
          ((innerSL ℝ (e l)).comp (Dw x)) x :=
        (innerSL ℝ (e l)).hasFDerivAt.comp x (hw_diff x hx)
      have hd3_raw :=
        ((hh.hasFDeriv_h _ (Metric.ball_subset_closedBall hball) (e j) (e l)).hasFDerivAt
          hnhds).comp x (hasFDerivAt_scale_unitDir (t := t) hx)
      have hd3 : HasFDerivAt (fun y : E3 => h (t • ωf y) (e j) (e l))
          ((Dh (t • ωf x) (e j) (e l)).comp (t • dωf x)) x := hd3_raw
      refine ((hd1.mul hd2).mul hd3).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Pi.mul_apply, smul_eq_mul]
      dsimp only [ωf, dωf]; ring
    have hsum := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => hterm j l).const_mul (α t)
    have hfun : (fun y : E3 => α t * ∑ j : Fin 3, ∑ l : Fin 3,
        inner ℝ (e j) (u y) * inner ℝ (e l) (w y) * h (t • ωf y) (e j) (e l)) =
        fun y : E3 => α t * h (t • ωf y) (u y) (w y) := by
      ext y; rw [← h_basis_expand]
    rw [hfun] at hsum
    exact hsum
  · intro t ht x hx v
    have hball : t • ωf x ∈ Metric.closedBall (0 : E3) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
        unitDir_norm hx, mul_one]; exact ht.2
    dsimp only [DF]
    simp only [smul_apply, sum_apply, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    have h1 : ∑ j : Fin 3, ∑ l : Fin 3,
        inner ℝ (e j) (u x) * inner ℝ (e l) (w x) *
          Dh (t • ωf x) (e j) (e l) (t • dωf x v) =
        Dh (t • ωf x) (u x) (w x) (t • dωf x v) :=
      (hh.Dh_basis_expand hR hball (u x) (w x) (t • dωf x v)).symm
    have h2 : ∑ j : Fin 3, ∑ l : Fin 3,
        inner ℝ (e j) (u x) * h (t • ωf x) (e j) (e l) * inner ℝ (e l) (Dw x v) =
        h (t • ωf x) (u x) (Dw x v) := by
      rw [h_basis_expand h (t • ωf x) (u x) (Dw x v)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    have h3 : ∑ j : Fin 3, ∑ l : Fin 3,
        inner ℝ (e l) (w x) * h (t • ωf x) (e j) (e l) * inner ℝ (e j) (Du x v) =
        h (t • ωf x) (Du x v) (w x) := by
      rw [h_basis_expand h (t • ωf x) (Du x v) (w x)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, h3]
    dsimp only [E3, ωf, dωf]
    rw [smul_apply]; ring

/-- Generic C¹ radial-tail differentiability for a trilinear `Dh` evaluation
`F t x = α t * Dh (t • ω x) (b x) (c x) (a x)` via basis-sum expansion (depth-1 CLMs only). -/
private theorem radialTail_trilin_eval_c1 {R : ℝ} {α : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {a b c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Da Db Dc : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hα : ContinuousOn α (Ioc 0 R)) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (ha_cont : ContinuousOn a ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hb_cont : ContinuousOn b ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hc_cont : ContinuousOn c ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hDa_cont : ContinuousOn Da ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hDb_cont : ContinuousOn Db ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (hDc_cont : ContinuousOn Dc ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ))
    (ha_diff : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → HasFDerivAt a (Da x) x)
    (hb_diff : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → HasFDerivAt b (Db x) x)
    (hc_diff : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → HasFDerivAt c (Dc x) x) :
    let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun t x => α t * Dh (t • (‖x‖⁻¹ • x)) (b x) (c x) (a x)
    ∃ DF : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => F p.1 p.2)
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => DF p.1 p.2)
        (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) ∧
      (∀ t ∈ Ioo 0 R, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → HasFDerivAt (F t) (DF t x) x) ∧
      (∀ t : ℝ, ∀ x v : EuclideanSpace ℝ (Fin 3),
        let ω := ‖x‖⁻¹ • x
        let dω := ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
          (innerSL ℝ ω).smulRight ω)
        dω v = 0 → Da x v = 0 → Db x v = 0 → Dc x v = 0 → DF t x v = 0) := by
  dsimp only
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ)
  let ωf : E3 → E3 := fun x => ‖x‖⁻¹ • x
  let dωf : E3 → E3 →L[ℝ] E3 := fun x =>
    ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (ωf x)).smulRight (ωf x))
  let DF : ℝ → E3 → E3 →L[ℝ] ℝ := fun t x =>
    α t • ∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      ((inner ℝ (e k) (a x) * inner ℝ (e j) (b x) * inner ℝ (e l) (c x)) •
          ((D2h (t • ωf x) (e k) (e j) (e l)).comp (t • dωf x)) +
        (inner ℝ (e j) (b x) * inner ℝ (e l) (c x) * Dh (t • ωf x) (e j) (e l) (e k)) •
          ((innerSL ℝ (e k)).comp (Da x)) +
        (inner ℝ (e k) (a x) * inner ℝ (e l) (c x) * Dh (t • ωf x) (e j) (e l) (e k)) •
          ((innerSL ℝ (e j)).comp (Db x)) +
        (inner ℝ (e k) (a x) * inner ℝ (e j) (b x) * Dh (t • ωf x) (e j) (e l) (e k)) •
          ((innerSL ℝ (e l)).comp (Dc x)))
  have hmaps : MapsTo (fun p : ℝ × E3 => p.1 • ωf p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ))
      (Metric.closedBall 0 R) := fun p hp => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hp.1.1.le,
      unitDir_norm hp.2, mul_one]
    exact hp.1.2
  have hsc_cont : ContinuousOn (fun p : ℝ × E3 => p.1 • ωf p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    continuous_fst.continuousOn.smul (continuousOn_unitDir.comp continuous_snd.continuousOn
      fun _ hp => hp.2)
  have ha_p : ContinuousOn (fun p : ℝ × E3 => a p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    ha_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hb_p : ContinuousOn (fun p : ℝ × E3 => b p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hb_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hc_p : ContinuousOn (fun p : ℝ × E3 => c p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hc_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hDa_p : ContinuousOn (fun p : ℝ × E3 => Da p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hDa_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hDb_p : ContinuousOn (fun p : ℝ × E3 => Db p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hDb_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hDc_p : ContinuousOn (fun p : ℝ × E3 => Dc p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hDc_cont.comp continuous_snd.continuousOn fun _ hp => hp.2
  have hdω_p : ContinuousOn (fun p : ℝ × E3 => p.1 • dωf p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    continuous_fst.continuousOn.smul (continuousOn_dω.comp continuous_snd.continuousOn
      fun _ hp => hp.2)
  have hα_p : ContinuousOn (fun p : ℝ × E3 => α p.1) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
    hα.comp continuous_fst.continuousOn fun _ hp => hp.1
  have hF_c : ContinuousOn (fun p : ℝ × E3 => α p.1 * Dh (p.1 • ωf p.2) (b p.2) (c p.2) (a p.2))
      (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) := by
    have hsum_c : ContinuousOn
        (fun p : ℝ × E3 => α p.1 * ∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          inner ℝ (e k) (a p.2) * inner ℝ (e j) (b p.2) * inner ℝ (e l) (c p.2) *
            Dh (p.1 • ωf p.2) (e j) (e l) (e k))
        (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) := by
      refine hα_p.mul (continuousOn_finsetSum _ fun k _ =>
        continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ => ?_)
      have hka := ContinuousOn.inner (𝕜 := ℝ) (f := fun _ : ℝ × E3 => e k) continuousOn_const ha_p
      have hjb := ContinuousOn.inner (𝕜 := ℝ) (f := fun _ : ℝ × E3 => e j) continuousOn_const hb_p
      have hlc := ContinuousOn.inner (𝕜 := ℝ) (f := fun _ : ℝ × E3 => e l) continuousOn_const hc_p
      have hDh_kjl : ContinuousOn (fun p : ℝ × E3 => Dh (p.1 • ωf p.2) (e j) (e l) (e k))
          (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
        ((hh.cont_Dh (e j) (e l)).comp hsc_cont hmaps).clm_apply continuousOn_const
      exact ((hka.mul hjb).mul hlc).mul hDh_kjl
    exact hsum_c.congr fun p hp => by
      rw [hh.Dh_basis_expand3 hR (hmaps hp) (b p.2) (c p.2) (a p.2)]
  have hDF_c : ContinuousOn (fun p : ℝ × E3 => DF p.1 p.2) (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) := by
    refine hα_p.smul (continuousOn_finsetSum _ fun k _ =>
      continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ => ?_)
    have hka := ContinuousOn.inner (𝕜 := ℝ) (f := fun _ : ℝ × E3 => e k) continuousOn_const ha_p
    have hjb := ContinuousOn.inner (𝕜 := ℝ) (f := fun _ : ℝ × E3 => e j) continuousOn_const hb_p
    have hlc := ContinuousOn.inner (𝕜 := ℝ) (f := fun _ : ℝ × E3 => e l) continuousOn_const hc_p
    have hDh_kjl : ContinuousOn (fun p : ℝ × E3 => Dh (p.1 • ωf p.2) (e j) (e l) (e k))
        (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
      ((hh.cont_Dh (e j) (e l)).comp hsc_cont hmaps).clm_apply continuousOn_const
    have hD2h_kjl : ContinuousOn (fun p : ℝ × E3 => D2h (p.1 • ωf p.2) (e k) (e j) (e l))
        (Ioc 0 R ×ˢ ({(0 : E3)}ᶜ)) :=
      (hh.cont_D2h (e k) (e j) (e l)).comp hsc_cont hmaps
    exact (((((hka.mul hjb).mul hlc).smul (hD2h_kjl.clm_comp hdω_p)).add
      (((hjb.mul hlc).mul hDh_kjl).smul (continuousOn_const.clm_comp hDa_p))).add
      (((hka.mul hlc).mul hDh_kjl).smul (continuousOn_const.clm_comp hDb_p))).add
      (((hka.mul hjb).mul hDh_kjl).smul (continuousOn_const.clm_comp hDc_p))
  refine ⟨DF, hF_c, hDF_c, ?_, ?_⟩
  · intro t ht x hx
    have hball : t • ωf x ∈ Metric.ball (0 : E3) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
        unitDir_norm hx, mul_one]
      exact ht.2
    have hnhds : Metric.closedBall (0 : E3) R ∈ 𝓝 (t • ωf x) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball) Metric.ball_subset_closedBall
    have hterm : ∀ k j l : Fin 3,
        HasFDerivAt (fun y : E3 =>
          inner ℝ (e k) (a y) * inner ℝ (e j) (b y) * inner ℝ (e l) (c y) *
            Dh (t • ωf y) (e j) (e l) (e k))
          ((inner ℝ (e k) (a x) * inner ℝ (e j) (b x) * inner ℝ (e l) (c x)) •
              ((D2h (t • ωf x) (e k) (e j) (e l)).comp (t • dωf x)) +
            (inner ℝ (e j) (b x) * inner ℝ (e l) (c x) * Dh (t • ωf x) (e j) (e l) (e k)) •
              ((innerSL ℝ (e k)).comp (Da x)) +
            (inner ℝ (e k) (a x) * inner ℝ (e l) (c x) * Dh (t • ωf x) (e j) (e l) (e k)) •
              ((innerSL ℝ (e j)).comp (Db x)) +
            (inner ℝ (e k) (a x) * inner ℝ (e j) (b x) * Dh (t • ωf x) (e j) (e l) (e k)) •
              ((innerSL ℝ (e l)).comp (Dc x)))
          x := fun k j l => by
      have hd1 : HasFDerivAt (fun y : E3 => inner ℝ (e k) (a y))
          ((innerSL ℝ (e k)).comp (Da x)) x :=
        (innerSL ℝ (e k)).hasFDerivAt.comp x (ha_diff x hx)
      have hd2 : HasFDerivAt (fun y : E3 => inner ℝ (e j) (b y))
          ((innerSL ℝ (e j)).comp (Db x)) x :=
        (innerSL ℝ (e j)).hasFDerivAt.comp x (hb_diff x hx)
      have hd3 : HasFDerivAt (fun y : E3 => inner ℝ (e l) (c y))
          ((innerSL ℝ (e l)).comp (Dc x)) x :=
        (innerSL ℝ (e l)).hasFDerivAt.comp x (hc_diff x hx)
      have hd4_raw :=
        ((hh.hasFDeriv_Dh _ (Metric.ball_subset_closedBall hball) (e k) (e j) (e l)).hasFDerivAt
          hnhds).comp x (hasFDerivAt_scale_unitDir (t := t) hx)
      have hd4 : HasFDerivAt (fun y : E3 => Dh (t • ωf y) (e j) (e l) (e k))
          ((D2h (t • ωf x) (e k) (e j) (e l)).comp (t • dωf x)) x := hd4_raw
      refine (((hd1.mul hd2).mul hd3).mul hd4).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Pi.mul_apply, smul_eq_mul]
      dsimp only [ωf, dωf]; ring
    have hsum := (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => hterm k j l).const_mul (α t)
    have hopen : IsOpen ({(0 : E3)}ᶜ) := isClosed_singleton.isOpen_compl
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy_ball : t • ωf y ∈ Metric.closedBall (0 : E3) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
        unitDir_norm hy, mul_one]; exact ht.2.le
    rw [hh.Dh_basis_expand3 hR hy_ball (b y) (c y) (a y)]
  · intro t x v hdω hda hdb hdc
    dsimp only [E3, DF, dωf, ωf] at hdω ⊢
    simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      hdω, hda, hdb, hdc, smul_zero, map_zero, add_zero, Finset.sum_const_zero]

/-! ## Section 4b-3: Explicit Fubini radial-gauge potential `radialGaugePotential` & proof -/

/-- Radial-tail scalar integral `I_r(x) = ∫ t in ‖x‖..R, h (t • ω) ω ω / n t`. -/
def radialGaugeIr (n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let ω := ‖x‖⁻¹ • x
  ∫ t in ‖x‖..R, h (t • ω) ω ω / n t

/-- Transverse integrand `K_i(t, x)` along the radial ray `t • ω(x)`. -/
def radialGaugeKi (n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let ω := ‖x‖⁻¹ • x
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  let p := e - inner ℝ e ω • ω
  (t * Dh (t • ω) ω ω p + 2 * h (t • ω) p ω) / n t

/-- Radial-tail integral `I_K(i, x) = ∫ t in ‖x‖..R, K_i(t, x)`. -/
def radialGaugeIK (n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (R : ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ t in ‖x‖..R, radialGaugeKi n h Dh i t x

/-- Second radial-tail integral `I_M(i, x)` from the Fubini factorization of `W(r, t)`. -/
def radialGaugeIM (n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (R : ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let ω := ‖x‖⁻¹ • x
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  let p := e - inner ℝ e ω • ω
  ∫ t in ‖x‖..R,
    (h (t • ω) ω p / (t * n t ^ 2) - radialTailWeight n R t * radialGaugeKi n h Dh i t x)

/-- Explicit coordinate-free Fubini radial-gauge potential `v(x) = v_r(x) ω + v_⊥(x)` on
`B_R \ {0} ⊂ ℝ³`, vanishing on `S²_R` and satisfying `(L_v g₀)(x)(x, w) = h(x)(x, w)`. -/
def radialGaugePotential (n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ω := ‖x‖⁻¹ • x
  let vr := -(1 / (2 * n ‖x‖)) * radialGaugeIr n h R x
  let vperp := (-‖x‖) • ∑ i : Fin 3,
    (radialGaugeIM n h Dh R i x + radialTailWeight n R ‖x‖ * radialGaugeIK n h Dh R i x) •
      (EuclideanSpace.single i (1 : ℝ))
  vr • ω + vperp

private lemma herglotz_index_pos_on_Ioc {n : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∀ u ∈ Ioc 0 R, 0 < n u := fun u hu => by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hρu : 0 < rho n u := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hu.1.le, hu.2⟩ hu.1; rwa [rho_zero] at this
  exact (mul_pos_iff_of_pos_left hu.1).1 hρu

private lemma radialGaugeIr_c1 {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R) :
    ∃ DIr : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ContinuousOn (radialGaugeIr n h R) (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn DIr (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        HasFDerivAt (radialGaugeIr n h R) (DIr x) x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        DIr x (‖x‖⁻¹ • x) = -(h x (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) / n ‖x‖)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ z : EuclideanSpace ℝ (Fin 3), inner ℝ z (‖x‖⁻¹ • x) = 0 →
          DIr x z = ‖x‖⁻¹ * ∑ i : Fin 3,
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) z * radialGaugeIK n h Dh R i x) := by
  have hn_pos := herglotz_index_pos_on_Ioc hR hH
  have hα : ContinuousOn (fun t => (n t)⁻¹) (Ioc 0 R) :=
    (hH.simple.cont.mono Ioc_subset_Icc_self).inv₀ fun t ht => (hn_pos t ht).ne'
  obtain ⟨DF, hF_c, hDF_c, hF_d, hDF_eq⟩ := radialTail_bilin_eval_c1 hR hα hh
    continuousOn_unitDir continuousOn_unitDir continuousOn_dω continuousOn_dω
    (fun _ hx => hasFDerivAt_unitDir hx) (fun _ hx => hasFDerivAt_unitDir hx)
  have hF_eq : ∀ t x, (n t)⁻¹ * h (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) =
      h (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) / n t := fun _ _ => by ring
  obtain ⟨hJ_c, hDJ_c, hJ_d⟩ := hasFDerivAt_radialTailIntegral hR hF_c hDF_c hF_d
  have hJ_eq : (fun x => ∫ t in ‖x‖..R,
      (n t)⁻¹ * h (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)) = radialGaugeIr n h R := by
    ext x; dsimp only [radialGaugeIr]; refine intervalIntegral.integral_congr fun t _ => hF_eq t x
  rw [hJ_eq] at hJ_c hJ_d
  refine ⟨_, hJ_c, hDJ_c, hJ_d, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := hx.2
    have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hr_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hω_sq : inner ℝ (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = 1 := by
      rw [real_inner_self_eq_norm_sq, unitDir_norm hx0, one_pow]
    have hrx : ‖x‖ • (‖x‖⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    simp only [add_apply, smul_apply, innerSL_apply_apply, hω_sq, smul_eq_mul, mul_one, hrx]
    have hDF_c_x : ContinuousOn (fun t => DF t x) (Icc ‖x‖ R) :=
      hDF_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨⟨hr0.trans_le ht.1, ht.2⟩, hx0⟩
    have hint_apply : (∫ t in ‖x‖..R, DF t x) (‖x‖⁻¹ • x) =
        ∫ t in ‖x‖..R, DF t x (‖x‖⁻¹ • x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (‖x‖⁻¹ • x)).intervalIntegral_comp_comm
        (hDF_c_x.intervalIntegrable_of_Icc (μ := volume) hr_lt.le)).symm
    rw [hint_apply]
    have hzero : ∫ t in ‖x‖..R, DF t x (‖x‖⁻¹ • x) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hr_lt.le] at ht
      rw [hDF_eq t ⟨hr0.trans_le ht.1, ht.2⟩ x hx0 (‖x‖⁻¹ • x)]
      have hd0 := unitDir_dω_apply_self hx0
      dsimp only at hd0; simp only [hd0, smul_zero, map_zero, zero_apply, add_zero, mul_zero]
    rw [hzero, add_zero]; ring
  · intro x hx z hz
    have hx0 : x ≠ 0 := hx.2
    have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hr_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hz' : inner ℝ (‖x‖⁻¹ • x) z = 0 := by rw [real_inner_comm]; exact hz
    simp only [add_apply, smul_apply, innerSL_apply_apply, hz', smul_eq_mul, mul_zero, zero_add]
    have hDF_c_x : ContinuousOn (fun t => DF t x) (Icc ‖x‖ R) :=
      hDF_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨⟨hr0.trans_le ht.1, ht.2⟩, hx0⟩
    have hint_apply : (∫ t in ‖x‖..R, DF t x) z = ∫ t in ‖x‖..R, DF t x z :=
      ((ContinuousLinearMap.apply ℝ ℝ z).intervalIntegral_comp_comm
        (hDF_c_x.intervalIntegrable_of_Icc (μ := volume) hr_lt.le)).symm
    rw [hint_apply]
    have hKi_int : ∀ i : Fin 3, IntervalIntegrable (fun t => radialGaugeKi n h Dh i t x)
        volume ‖x‖ R := fun i => by
      have hsc : ContinuousOn (fun t : ℝ => t • (‖x‖⁻¹ • x)) (Icc ‖x‖ R) :=
        continuousOn_id.smul continuousOn_const
      have hmaps : MapsTo (fun t : ℝ => t • (‖x‖⁻¹ • x)) (Icc ‖x‖ R) (Metric.closedBall 0 R) :=
        fun t ht => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (hr0.le.trans ht.1), unitDir_norm hx0, mul_one]
          exact ht.2
      let p_i : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ) -
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)
      have hDh_t : ContinuousOn
          (fun t => Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) p_i) (Icc ‖x‖ R) :=
        ((hh.cont_Dh (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)).comp hsc hmaps).clm_apply
          (continuousOn_const (c := p_i))
      have hh_t : ContinuousOn (fun t => h (t • (‖x‖⁻¹ • x)) p_i (‖x‖⁻¹ • x)) (Icc ‖x‖ R) :=
        ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))).clm_apply
          (continuousOn_const (c := ‖x‖⁻¹ • x))
      have hc_ki : ContinuousOn (fun t => radialGaugeKi n h Dh i t x) (Icc ‖x‖ R) :=
        ((continuousOn_id.mul hDh_t).add (continuousOn_const.mul hh_t)).div
          (hH.simple.cont.mono (Icc_subset_Icc_left hr0.le))
          fun t ht => (hn_pos t ⟨hr0.trans_le ht.1, ht.2⟩).ne'
      exact hc_ki.intervalIntegrable_of_Icc (μ := volume) hr_lt.le
    rw [Finset.mul_sum]
    have hsum_int : ∑ i : Fin 3,
        ‖x‖⁻¹ * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) z * radialGaugeIK n h Dh R i x) =
        ∫ t in ‖x‖..R, ∑ i : Fin 3,
          ‖x‖⁻¹ * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) z * radialGaugeKi n h Dh i t x) := by
      rw [intervalIntegral.integral_finsetSum fun i _ =>
        ((hKi_int i).const_mul _).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [radialGaugeIK]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsum_int]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hr_lt.le] at ht
    have ht_ball : t • (‖x‖⁻¹ • x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (hr0.le.trans ht.1), unitDir_norm hx0, mul_one]
      exact ht.2
    rw [hDF_eq t ⟨hr0.trans_le ht.1, ht.2⟩ x hx0 z]
    have hd_z := unitDir_dω_apply_orth hz
    dsimp only at hd_z; rw [hd_z]
    have hsym1 : h (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • z) =
        ‖x‖⁻¹ * h (t • (‖x‖⁻¹ • x)) z (‖x‖⁻¹ • x) := by
      rw [map_smul, smul_eq_mul, hh.symm _ ht_ball (‖x‖⁻¹ • x) z]
    have hsym2 : h (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • z) (‖x‖⁻¹ • x) =
        ‖x‖⁻¹ * h (t • (‖x‖⁻¹ • x)) z (‖x‖⁻¹ • x) := by
      rw [hh.symm _ ht_ball, map_smul, smul_eq_mul, hh.symm _ ht_ball]
    have hsym3 : Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) (t • (‖x‖⁻¹ • z)) =
        t * ‖x‖⁻¹ * Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) z := by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [hsym1, hsym2, hsym3]
    have hsum_K : ∑ i : Fin 3,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) z * radialGaugeKi n h Dh i t x =
        (t * Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) z +
          2 * h (t • (‖x‖⁻¹ • x)) z (‖x‖⁻¹ • x)) / n t := by
      have hp_sum := orthProj_sum_eq (‖x‖⁻¹ • x) z
      rw [hz, zero_smul, sub_zero] at hp_sum
      dsimp only [radialGaugeKi]
      have h1 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
          Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)
            (EuclideanSpace.single i 1 -
              inner ℝ (EuclideanSpace.single i 1) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)) =
          Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) z := by
        conv_rhs => rw [← hp_sum]
        simp only [map_sum, map_smul, smul_eq_mul]
      have h2 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
          h (t • (‖x‖⁻¹ • x))
            (EuclideanSpace.single i 1 -
              inner ℝ (EuclideanSpace.single i 1) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x))
            (‖x‖⁻¹ • x) =
          h (t • (‖x‖⁻¹ • x)) z (‖x‖⁻¹ • x) := by
        have hstep : h (t • (‖x‖⁻¹ • x)) z (‖x‖⁻¹ • x) =
            h (t • (‖x‖⁻¹ • x))
              (∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z •
                (EuclideanSpace.single i 1 -
                  inner ℝ (EuclideanSpace.single i 1) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)))
              (‖x‖⁻¹ • x) :=
          congrArg (fun u => h (t • (‖x‖⁻¹ • x)) u (‖x‖⁻¹ • x)) hp_sum.symm
        rw [hstep, map_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(h (t • (‖x‖⁻¹ • x))).map_smul, smul_apply, smul_eq_mul]
      have h3 : ∀ i : Fin 3,
          inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
            ((t * Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)
                (EuclideanSpace.single i 1 -
                  inner ℝ (EuclideanSpace.single i 1) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)) +
              2 * h (t • (‖x‖⁻¹ • x))
                (EuclideanSpace.single i 1 -
                  inner ℝ (EuclideanSpace.single i 1) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x))
                (‖x‖⁻¹ • x)) / n t) =
          (t / n t) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
              Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)
                (EuclideanSpace.single i 1 -
                  inner ℝ (EuclideanSpace.single i 1) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x))) +
            (2 / n t) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
              h (t • (‖x‖⁻¹ • x))
                (EuclideanSpace.single i 1 -
                  inner ℝ (EuclideanSpace.single i 1) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x))
                (‖x‖⁻¹ • x)) := fun _ => by ring
      simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      ring
    rw [← Finset.mul_sum, hsum_K]
    ring

private lemma radialGaugeIK_c1 {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (i : Fin 3) :
    ∃ DIK : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ContinuousOn (radialGaugeIK n h Dh R i) (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn DIK (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        HasFDerivAt (radialGaugeIK n h Dh R i) (DIK x) x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        DIK x (‖x‖⁻¹ • x) = -radialGaugeKi n h Dh i ‖x‖ x) := by
  have hn_pos := herglotz_index_pos_on_Ioc hR hH
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have hα1 : ContinuousOn (fun t : ℝ => t / n t) (Ioc 0 R) :=
    continuousOn_id.div (hH.simple.cont.mono Ioc_subset_Icc_self)
      fun t ht => (hn_pos t ht).ne'
  have hα2 : ContinuousOn (fun t : ℝ => 2 / n t) (Ioc 0 R) :=
    continuousOn_const.div (hH.simple.cont.mono Ioc_subset_Icc_self)
      fun t ht => (hn_pos t ht).ne'
  obtain ⟨DF1, hF1_c, hDF1_c, hF1_d, hDF1_zero⟩ := radialTail_trilin_eval_c1 hR hα1 hh
    (continuousOn_orthProj e) continuousOn_unitDir continuousOn_unitDir
    (continuousOn_orthProj_d e) continuousOn_dω continuousOn_dω
    (fun _ hx => hasFDerivAt_orthProj_unitDir e hx)
    (fun _ hx => hasFDerivAt_unitDir hx) (fun _ hx => hasFDerivAt_unitDir hx)
  obtain ⟨DF2, hF2_c, hDF2_c, hF2_d, hDF2_eq⟩ := radialTail_bilin_eval_c1 hR hα2 hh
    (continuousOn_orthProj e) continuousOn_unitDir (continuousOn_orthProj_d e)
    continuousOn_dω (fun _ hx => hasFDerivAt_orthProj_unitDir e hx)
    (fun _ hx => hasFDerivAt_unitDir hx)
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x => radialGaugeKi n h Dh i t x
  let DF : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun t x => DF1 t x + DF2 t x
  have hFeq : ∀ t x, F t x =
      (t / n t) * Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)
        (e - inner ℝ e (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)) +
      (2 / n t) * h (t • (‖x‖⁻¹ • x)) (e - inner ℝ e (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x))
        (‖x‖⁻¹ • x) := fun t x => by dsimp only [F, radialGaugeKi, e]; ring
  have hF_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => F p.1 p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
    (hF1_c.add hF2_c).congr fun p _ => hFeq p.1 p.2
  have hDF_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => DF p.1 p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) := hDF1_c.add hDF2_c
  have hF_d : ∀ t ∈ Ioo 0 R, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      HasFDerivAt (F t) (DF t x) x := fun t ht x hx => by
    have hsum := (hF1_d t ht x hx).add (hF2_d t ht x hx)
    have hfun : F t = fun y =>
        (t / n t) * Dh (t • (‖y‖⁻¹ • y)) (‖y‖⁻¹ • y) (‖y‖⁻¹ • y)
          (e - inner ℝ e (‖y‖⁻¹ • y) • (‖y‖⁻¹ • y)) +
        (2 / n t) * h (t • (‖y‖⁻¹ • y)) (e - inner ℝ e (‖y‖⁻¹ • y) • (‖y‖⁻¹ • y))
          (‖y‖⁻¹ • y) := funext (hFeq t)
    rwa [hfun]
  obtain ⟨hJ_c, hDJ_c, hJ_d⟩ := hasFDerivAt_radialTailIntegral hR hF_c hDF_c hF_d
  refine ⟨_, hJ_c, hDJ_c, hJ_d, ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := hx.2
  have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hr_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hω_sq : inner ℝ (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = 1 := by
    rw [real_inner_self_eq_norm_sq, unitDir_norm hx0, one_pow]
  simp only [add_apply, smul_apply, innerSL_apply_apply, hω_sq, smul_eq_mul, mul_one]
  have hDF_c_x : ContinuousOn (fun t => DF t x) (Icc ‖x‖ R) :=
    hDF_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨⟨hr0.trans_le ht.1, ht.2⟩, hx0⟩
  have hint_apply : (∫ t in ‖x‖..R, DF t x) (‖x‖⁻¹ • x) =
      ∫ t in ‖x‖..R, DF t x (‖x‖⁻¹ • x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (‖x‖⁻¹ • x)).intervalIntegral_comp_comm
      (hDF_c_x.intervalIntegrable_of_Icc (μ := volume) hr_lt.le)).symm
  rw [hint_apply]
  have hzero : ∫ t in ‖x‖..R, DF t x (‖x‖⁻¹ • x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hr_lt.le] at ht
    dsimp only [DF]
    have hdω0 := unitDir_dω_apply_self hx0
    have hdp0 := orthProj_d_apply_self e hx0
    rw [add_apply, hDF1_zero t x (‖x‖⁻¹ • x) hdω0 hdp0 hdω0 hdω0,
      hDF2_eq t ⟨hr0.trans_le ht.1, ht.2⟩ x hx0 (‖x‖⁻¹ • x)]
    dsimp only at hdω0 hdp0
    rw [hdω0, hdp0]; simp
  rw [hzero, add_zero]

private lemma radialGaugeIM_c1 {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (i : Fin 3) :
    ∃ DIM : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ContinuousOn (radialGaugeIM n h Dh R i) (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn DIM (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        HasFDerivAt (radialGaugeIM n h Dh R i) (DIM x) x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        let ω := ‖x‖⁻¹ • x
        let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
        let p := e - inner ℝ e ω • ω
        DIM x ω = -(h x ω p / (‖x‖ * n ‖x‖ ^ 2) -
          radialTailWeight n R ‖x‖ * radialGaugeKi n h Dh i ‖x‖ x)) := by
  have hn_pos := herglotz_index_pos_on_Ioc hR hH
  have hΦW_c := (radialTailWeight_continuousOn_and_hasDerivAt hR hH).1
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have hα0 : ContinuousOn (fun t : ℝ => (t * n t ^ 2)⁻¹) (Ioc 0 R) :=
    (continuousOn_id.mul ((hH.simple.cont.mono Ioc_subset_Icc_self).pow 2)).inv₀
      fun t ht => mul_ne_zero ht.1.ne' (pow_ne_zero 2 (hn_pos t ht).ne')
  have hα1 : ContinuousOn (fun t : ℝ => -(radialTailWeight n R t * t / n t)) (Ioc 0 R) :=
    ((hΦW_c.mul continuousOn_id).div (hH.simple.cont.mono Ioc_subset_Icc_self)
      fun t ht => (hn_pos t ht).ne').neg
  have hα2 : ContinuousOn (fun t : ℝ => -(radialTailWeight n R t * 2 / n t)) (Ioc 0 R) :=
    ((hΦW_c.mul continuousOn_const).div (hH.simple.cont.mono Ioc_subset_Icc_self)
      fun t ht => (hn_pos t ht).ne').neg
  obtain ⟨DF0, hF0_c, hDF0_c, hF0_d, hDF0_eq⟩ := radialTail_bilin_eval_c1 hR hα0 hh
    continuousOn_unitDir (continuousOn_orthProj e) continuousOn_dω
    (continuousOn_orthProj_d e) (fun _ hx => hasFDerivAt_unitDir hx)
    (fun _ hx => hasFDerivAt_orthProj_unitDir e hx)
  obtain ⟨DF1, hF1_c, hDF1_c, hF1_d, hDF1_zero⟩ := radialTail_trilin_eval_c1 hR hα1 hh
    (continuousOn_orthProj e) continuousOn_unitDir continuousOn_unitDir
    (continuousOn_orthProj_d e) continuousOn_dω continuousOn_dω
    (fun _ hx => hasFDerivAt_orthProj_unitDir e hx)
    (fun _ hx => hasFDerivAt_unitDir hx) (fun _ hx => hasFDerivAt_unitDir hx)
  obtain ⟨DF2, hF2_c, hDF2_c, hF2_d, hDF2_eq⟩ := radialTail_bilin_eval_c1 hR hα2 hh
    (continuousOn_orthProj e) continuousOn_unitDir (continuousOn_orthProj_d e)
    continuousOn_dω (fun _ hx => hasFDerivAt_orthProj_unitDir e hx)
    (fun _ hx => hasFDerivAt_unitDir hx)
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x =>
    let ω := ‖x‖⁻¹ • x
    let p := e - inner ℝ e ω • ω
    h (t • ω) ω p / (t * n t ^ 2) - radialTailWeight n R t * radialGaugeKi n h Dh i t x
  let DF : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun t x => DF0 t x + DF1 t x + DF2 t x
  have hFeq : ∀ t x, F t x =
      (t * n t ^ 2)⁻¹ * h (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x)
        (e - inner ℝ e (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)) +
      (-(radialTailWeight n R t * t / n t)) *
        Dh (t • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)
          (e - inner ℝ e (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)) +
      (-(radialTailWeight n R t * 2 / n t)) *
        h (t • (‖x‖⁻¹ • x)) (e - inner ℝ e (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) :=
    fun t x => by dsimp only [F, radialGaugeKi, e]; ring
  have hF_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => F p.1 p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
    ((hF0_c.add hF1_c).add hF2_c).congr fun p _ => hFeq p.1 p.2
  have hDF_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => DF p.1 p.2)
      (Ioc 0 R ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) := (hDF0_c.add hDF1_c).add hDF2_c
  have hF_d : ∀ t ∈ Ioo 0 R, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      HasFDerivAt (F t) (DF t x) x := fun t ht x hx => by
    have hsum := ((hF0_d t ht x hx).add (hF1_d t ht x hx)).add (hF2_d t ht x hx)
    have hfun : F t = fun y =>
        (t * n t ^ 2)⁻¹ * h (t • (‖y‖⁻¹ • y)) (‖y‖⁻¹ • y)
          (e - inner ℝ e (‖y‖⁻¹ • y) • (‖y‖⁻¹ • y)) +
        (-(radialTailWeight n R t * t / n t)) *
          Dh (t • (‖y‖⁻¹ • y)) (‖y‖⁻¹ • y) (‖y‖⁻¹ • y)
            (e - inner ℝ e (‖y‖⁻¹ • y) • (‖y‖⁻¹ • y)) +
        (-(radialTailWeight n R t * 2 / n t)) *
          h (t • (‖y‖⁻¹ • y)) (e - inner ℝ e (‖y‖⁻¹ • y) • (‖y‖⁻¹ • y)) (‖y‖⁻¹ • y) :=
      funext (hFeq t)
    rwa [hfun]
  obtain ⟨hJ_c, hDJ_c, hJ_d⟩ := hasFDerivAt_radialTailIntegral hR hF_c hDF_c hF_d
  refine ⟨_, hJ_c, hDJ_c, hJ_d, ?_⟩
  intro x hx
  dsimp only
  have hx0 : x ≠ 0 := hx.2
  have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hr_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hω_sq : inner ℝ (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = 1 := by
    rw [real_inner_self_eq_norm_sq, unitDir_norm hx0, one_pow]
  have hrx : ‖x‖ • (‖x‖⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  simp only [add_apply, smul_apply, innerSL_apply_apply, hω_sq, smul_eq_mul, mul_one]
  have hDF_c_x : ContinuousOn (fun t => DF t x) (Icc ‖x‖ R) :=
    hDF_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨⟨hr0.trans_le ht.1, ht.2⟩, hx0⟩
  have hint_apply : (∫ t in ‖x‖..R, DF t x) (‖x‖⁻¹ • x) =
      ∫ t in ‖x‖..R, DF t x (‖x‖⁻¹ • x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (‖x‖⁻¹ • x)).intervalIntegral_comp_comm
      (hDF_c_x.intervalIntegrable_of_Icc (μ := volume) hr_lt.le)).symm
  rw [hint_apply]
  have hzero : ∫ t in ‖x‖..R, DF t x (‖x‖⁻¹ • x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hr_lt.le] at ht
    dsimp only [DF]
    have hdω0 := unitDir_dω_apply_self hx0
    have hdp0 := orthProj_d_apply_self e hx0
    rw [add_apply, add_apply, hDF0_eq t ⟨hr0.trans_le ht.1, ht.2⟩ x hx0 (‖x‖⁻¹ • x),
      hDF1_zero t x (‖x‖⁻¹ • x) hdω0 hdp0 hdω0 hdω0,
      hDF2_eq t ⟨hr0.trans_le ht.1, ht.2⟩ x hx0 (‖x‖⁻¹ • x)]
    dsimp only at hdω0 hdp0
    rw [hdω0, hdp0]; simp
  rw [hzero, add_zero]
  dsimp only [F, e]; rw [hrx]

private lemma radialGauge_vperp_orth {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}) :
    let ωf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ‖x‖⁻¹ • x
    let ΦW := radialTailWeight n R
    inner ℝ
      ((-‖y‖) • ∑ i : Fin 3,
        (radialGaugeIM n h Dh R i y + ΦW ‖y‖ * radialGaugeIK n h Dh R i y) •
          EuclideanSpace.single i (1 : ℝ))
      (ωf y) = 0 := by
  dsimp only
  let E3 := EuclideanSpace ℝ (Fin 3)
  let ωf : E3 → E3 := fun x => ‖x‖⁻¹ • x
  let ΦW := radialTailWeight n R
  have hn_pos := herglotz_index_pos_on_Ioc hR hH
  have hn_c := hH.simple.cont
  have hΦW_c := (radialTailWeight_continuousOn_and_hasDerivAt hR hH).1
  have hy0 : y ≠ 0 := hy.2
  have hr0 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hr_le : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1
  have hω_sq : inner ℝ (ωf y) (ωf y) = 1 := by
    rw [real_inner_self_eq_norm_sq, unitDir_norm hy0, one_pow]
  have hp_sum0 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) •
      (EuclideanSpace.single i (1 : ℝ) -
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) • ωf y) = 0 := by
    rw [orthProj_sum_eq, hω_sq, one_smul, sub_self]
  have hKi_orth : ∀ t : ℝ, ∑ i : Fin 3,
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) * radialGaugeKi n h Dh i t y = 0 := by
    intro t
    have h1 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
        Dh (t • ωf y) (ωf y) (ωf y)
          (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) • ωf y) = 0 := by
      have := congrArg (fun u => Dh (t • ωf y) (ωf y) (ωf y) u) hp_sum0
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
    have h2 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
        h (t • ωf y)
          (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) • ωf y)
          (ωf y) = 0 := by
      have := congrArg (fun u => h (t • ωf y) u (ωf y)) hp_sum0
      simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        map_zero, zero_apply] using this
    have h3 : ∀ i : Fin 3,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) * radialGaugeKi n h Dh i t y =
        (t / n t) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
          Dh (t • ωf y) (ωf y) (ωf y)
            (EuclideanSpace.single i (1 : ℝ) -
              inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) • ωf y)) +
        (2 / n t) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
          h (t • ωf y)
            (EuclideanSpace.single i (1 : ℝ) -
              inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) • ωf y)
            (ωf y)) := fun _ => by dsimp only [radialGaugeKi, ωf]; ring
    simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]; ring
  have hsc : ContinuousOn (fun t : ℝ => t • ωf y) (Icc ‖y‖ R) :=
    continuousOn_id.smul continuousOn_const
  have hmaps : MapsTo (fun t : ℝ => t • ωf y) (Icc ‖y‖ R) (Metric.closedBall 0 R) :=
    fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (hr0.le.trans ht.1), unitDir_norm hy0, mul_one]; exact ht.2
  have hKi_int : ∀ i : Fin 3, IntervalIntegrable (fun t => radialGaugeKi n h Dh i t y)
      volume ‖y‖ R := fun i => by
    let p_i : E3 := EuclideanSpace.single i (1 : ℝ) -
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) • ωf y
    have hDh_t : ContinuousOn (fun t : ℝ => Dh (t • ωf y) (ωf y) (ωf y) p_i) (Icc ‖y‖ R) :=
      ((hh.cont_Dh (ωf y) (ωf y)).comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))
    have hh_t : ContinuousOn (fun t : ℝ => h (t • ωf y) p_i (ωf y)) (Icc ‖y‖ R) :=
      ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))).clm_apply
        (continuousOn_const (c := ωf y))
    have hc : ContinuousOn (fun t => radialGaugeKi n h Dh i t y) (Icc ‖y‖ R) :=
      ((continuousOn_id.mul hDh_t).add (continuousOn_const.mul hh_t)).div
        (hn_c.mono (Icc_subset_Icc_left hr0.le))
        fun t ht => (hn_pos t ⟨hr0.trans_le ht.1, ht.2⟩).ne'
    exact hc.intervalIntegrable_of_Icc (μ := volume) hr_le
  have hMi_int : ∀ i : Fin 3, IntervalIntegrable
      (fun t => h (t • ωf y) (ωf y) (EuclideanSpace.single i 1 -
          inner ℝ (EuclideanSpace.single i 1) (ωf y) • ωf y) / (t * n t ^ 2) -
        ΦW t * radialGaugeKi n h Dh i t y) volume ‖y‖ R := fun i => by
    let p_i : E3 := EuclideanSpace.single i (1 : ℝ) -
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) • ωf y
    have hh_t : ContinuousOn (fun t : ℝ => h (t • ωf y) (ωf y) p_i) (Icc ‖y‖ R) :=
      ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := ωf y))).clm_apply
        (continuousOn_const (c := p_i))
    have hc1 : ContinuousOn
        (fun t => h (t • ωf y) (ωf y) (EuclideanSpace.single i 1 -
          inner ℝ (EuclideanSpace.single i 1) (ωf y) • ωf y) / (t * n t ^ 2)) (Icc ‖y‖ R) :=
      hh_t.div (continuousOn_id.mul ((hn_c.mono (Icc_subset_Icc_left hr0.le)).pow 2))
        fun t ht => mul_ne_zero (hr0.trans_le ht.1).ne'
          (pow_ne_zero 2 (hn_pos t ⟨hr0.trans_le ht.1, ht.2⟩).ne')
    have hDh_t : ContinuousOn (fun t : ℝ => Dh (t • ωf y) (ωf y) (ωf y) p_i) (Icc ‖y‖ R) :=
      ((hh.cont_Dh (ωf y) (ωf y)).comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))
    have hh2_t : ContinuousOn (fun t : ℝ => h (t • ωf y) p_i (ωf y)) (Icc ‖y‖ R) :=
      ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))).clm_apply
        (continuousOn_const (c := ωf y))
    have hsub_y : Icc ‖y‖ R ⊆ Ioc 0 R := fun t ht => ⟨hr0.trans_le ht.1, ht.2⟩
    have hc2 : ContinuousOn (fun t => ΦW t * radialGaugeKi n h Dh i t y) (Icc ‖y‖ R) :=
      (hΦW_c.mono hsub_y).mul
        (((continuousOn_id.mul hDh_t).add
          ((continuousOn_const (c := (2 : ℝ))).mul hh2_t)).div
          (hn_c.mono (Icc_subset_Icc_left hr0.le))
          fun t ht => (hn_pos t ⟨hr0.trans_le ht.1, ht.2⟩).ne')
    exact (hc1.sub hc2).intervalIntegrable_of_Icc (μ := volume) hr_le
  have hIK_sum0 : ∑ i : Fin 3,
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) * radialGaugeIK n h Dh R i y = 0 := by
    have hpull : ∑ i : Fin 3,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) * radialGaugeIK n h Dh R i y =
        ∫ t in ‖y‖..R, ∑ i : Fin 3,
          inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) * radialGaugeKi n h Dh i t y := by
      rw [intervalIntegral.integral_finsetSum fun i _ => (hKi_int i).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [radialGaugeIK]; rw [intervalIntegral.integral_const_mul]
    rw [hpull, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => hKi_orth t,
      intervalIntegral.integral_zero]
  have hIM_sum0 : ∑ i : Fin 3,
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) * radialGaugeIM n h Dh R i y = 0 := by
    have hpull : ∑ i : Fin 3,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) * radialGaugeIM n h Dh R i y =
        ∫ t in ‖y‖..R, ∑ i : Fin 3,
          inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
            (h (t • ωf y) (ωf y) (EuclideanSpace.single i 1 -
              inner ℝ (EuclideanSpace.single i 1) (ωf y) • ωf y) / (t * n t ^ 2) -
            ΦW t * radialGaugeKi n h Dh i t y) := by
      rw [intervalIntegral.integral_finsetSum fun i _ => (hMi_int i).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [radialGaugeIM, ΦW, ωf]; rw [intervalIntegral.integral_const_mul]
    rw [hpull, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_,
      intervalIntegral.integral_zero]
    have h1 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
        h (t • ωf y) (ωf y)
          (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) • ωf y) = 0 := by
      have := congrArg (fun u => h (t • ωf y) (ωf y) u) hp_sum0
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
    have hsplit : ∀ i : Fin 3,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
          (h (t • ωf y) (ωf y) (EuclideanSpace.single i 1 -
            inner ℝ (EuclideanSpace.single i 1) (ωf y) • ωf y) / (t * n t ^ 2) -
          ΦW t * radialGaugeKi n h Dh i t y) =
        (t * n t ^ 2)⁻¹ * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
          h (t • ωf y) (ωf y) (EuclideanSpace.single i 1 -
            inner ℝ (EuclideanSpace.single i 1) (ωf y) • ωf y)) -
        ΦW t * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) * radialGaugeKi n h Dh i t y) :=
      fun _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hKi_orth t]; ring
  rw [inner_smul_left, conj_trivial, sum_inner]
  have hterm : ∑ i : Fin 3, inner ℝ ((radialGaugeIM n h Dh R i y +
      ΦW ‖y‖ * radialGaugeIK n h Dh R i y) • EuclideanSpace.single i (1 : ℝ)) (ωf y) =
      (∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
        radialGaugeIM n h Dh R i y) +
      ΦW ‖y‖ * (∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf y) *
        radialGaugeIK n h Dh R i y) := by
    simp_rw [inner_smul_left, conj_trivial, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · congr 1; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hterm, hIM_sum0, hIK_sum0]; ring

private lemma radialGauge_extend_to_closedBall {n n' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R)
    (hn_x : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => n ‖x‖)
      (Metric.closedBall 0 R \ {0}))
    (hn'_x : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => n' ‖x‖)
      (Metric.closedBall 0 R \ {0}))
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hv_c : ContinuousOn v (Metric.closedBall 0 R \ {0}))
    (hDv_c : ContinuousOn Dv (Metric.closedBall 0 R \ {0}))
    (hgauge_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ w : EuclideanSpace ℝ (Fin 3), conformalLieDeriv n n' v Dv x x w = h x x w) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ w : EuclideanSpace ℝ (Fin 3), conformalLieDeriv n n' v Dv x x w = h x x w := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  intro x hx w
  have hx0 : x ≠ 0 := hx.2
  have hr_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  rcases lt_or_eq_of_le hr_le with hlt | heq
  · exact hgauge_ball x ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hlt, hx0⟩ w
  · have hLHS_c : ContinuousOn (fun y : E3 => conformalLieDeriv n n' v Dv y y w)
        (Metric.closedBall 0 R \ {0}) := by
      have h1 := ((((continuousOn_const (c := (2 : ℝ))).mul hn_x).mul hn'_x).mul
        ((ContinuousOn.inner (𝕜 := ℝ) hv_c continuousOn_id).div continuous_norm.continuousOn
          fun y hy => norm_ne_zero_iff.2 hy.2)).mul
        (ContinuousOn.inner (𝕜 := ℝ) continuousOn_id (continuousOn_const (c := w)))
      have h2 := (hn_x.pow 2).mul
        ((ContinuousOn.inner (𝕜 := ℝ) (hDv_c.clm_apply continuousOn_id)
            (continuousOn_const (c := w))).add
          (ContinuousOn.inner (𝕜 := ℝ) (hDv_c.clm_apply (continuousOn_const (c := w)))
            continuousOn_id))
      exact h1.add h2
    have hRHS_c : ContinuousOn (fun y : E3 => h y y w) (Metric.closedBall 0 R \ {0}) :=
      ((hh_c.mono (fun (_ : E3) (hy : _ ∈ Metric.closedBall (0 : E3) R \ {0}) =>
        hy.1)).clm_apply continuousOn_id).clm_apply (continuousOn_const (c := w))
    let seq : ℕ → E3 := fun m => (1 - (1 : ℝ) / ((m : ℝ) + 2)) • x
    have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝 x) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) Filter.atTop (𝓝 1) := by
        have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      have h2 := h1.smul (tendsto_const_nhds (x := x))
      simpa [seq] using h2
    have hseq_mem : ∀ m : ℕ, seq m ∈ Metric.ball (0 : E3) R \ {0} := fun m => by
      have hc_pos : 0 < (1 : ℝ) - 1 / ((m : ℝ) + 2) := by
        have h2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        rw [sub_pos, div_lt_one (by positivity)]; exact h2
      have hc_lt : (1 : ℝ) - 1 / ((m : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le, heq]
        nlinarith [hR]
      · exact smul_ne_zero hc_pos.ne' hx0
    have hseq_within : Filter.Tendsto seq Filter.atTop (𝓝[Metric.closedBall 0 R \ {0}] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
        (Filter.Eventually.of_forall fun m =>
          ⟨Metric.ball_subset_closedBall (hseq_mem m).1, (hseq_mem m).2⟩)
    have hL_lim := (hLHS_c x hx).tendsto.comp hseq_within
    have hR_lim := (hRHS_c x hx).tendsto.comp hseq_within
    exact tendsto_nhds_unique
      (hL_lim.congr fun m => hgauge_ball (seq m) (hseq_mem m) w) hR_lim

private lemma radialGauge_ball_identity {n n' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {vr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Dvr : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {S vperp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv Dvperp : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Dci : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hn_pos : ∀ r ∈ Ioc 0 R, 0 < n r)
    (hv_eq : ∀ x, radialGaugePotential n h Dh R x = vr x • (‖x‖⁻¹ • x) + vperp x)
    (hvperp_eq : ∀ x, vperp x = (-‖x‖) • S x)
    (hvperp_orth : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      inner ℝ (vperp y) (‖y‖⁻¹ • y) = 0)
    (hDvperp_d : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      HasFDerivAt vperp (Dvperp x) x)
    (hDv_apply : ∀ x u, Dv x u =
      vr x • (‖x‖⁻¹ • (u - inner ℝ (‖x‖⁻¹ • x) u • (‖x‖⁻¹ • x))) +
      Dvr x u • (‖x‖⁻¹ • x) + Dvperp x u)
    (hDvperp_apply : ∀ x u, Dvperp x u =
      (-‖x‖) • (∑ i : Fin 3, Dci i x u • EuclideanSpace.single i (1 : ℝ)) +
      (-inner ℝ (‖x‖⁻¹ • x) u) • S x)
    (hDvr_rad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      Dvr x (‖x‖⁻¹ • x) =
        h x (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) / (2 * n ‖x‖ ^ 2) - n' ‖x‖ / n ‖x‖ * vr x)
    (hDvr_orth : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ z : EuclideanSpace ℝ (Fin 3), inner ℝ z (‖x‖⁻¹ • x) = 0 →
        Dvr x z = -(1 / (2 * ‖x‖ * n ‖x‖)) *
          ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
            radialGaugeIK n h Dh R i x)
    (hDci_rad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, ∀ i : Fin 3,
      Dci i x (‖x‖⁻¹ • x) =
        -(h x (‖x‖⁻¹ • x) (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x)) /
          (‖x‖ * n ‖x‖ ^ 2)) -
        radialGaugeIK n h Dh R i x / (2 * ‖x‖ ^ 2 * n ‖x‖)) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, ∀ w : EuclideanSpace ℝ (Fin 3),
      conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x x w = h x x w := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let ωf : E3 → E3 := fun y => ‖y‖⁻¹ • y
  let dωf : E3 → E3 →L[ℝ] E3 := fun y =>
    ‖y‖⁻¹ • (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (ωf y)).smulRight (ωf y))
  intro x hx w
  have hx0 : x ≠ 0 := hx.2
  have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hr_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hnr_pos : 0 < n ‖x‖ := hn_pos ‖x‖ ⟨hr0, hr_lt.le⟩
  have hω_sq : inner ℝ (ωf x) (ωf x) = 1 := by
    rw [real_inner_self_eq_norm_sq, unitDir_norm hx0, one_pow]
  have hrx : x = ‖x‖ • ωf x := by
    dsimp only [ωf]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have hDvperp_orth_eq : ∀ u : E3,
      inner ℝ (vperp x) (dωf x u) + inner ℝ (Dvperp x u) (ωf x) = 0 := by
    have hopen : IsOpen (Metric.ball (0 : E3) R \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hev0 : (fun y => inner ℝ (vperp y) (ωf y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hvperp_orth y ⟨Metric.ball_subset_closedBall hy.1, hy.2⟩
    have hd0 : HasFDerivAt (fun y : E3 => inner ℝ (vperp y) (ωf y)) (0 : E3 →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) (x : E3)).congr_of_eventuallyEq hev0
    have hd1 := (hDvperp_d x hx).inner ℝ (hasFDerivAt_unitDir hx0)
    have heq := hd1.unique hd0
    intro u
    have hu := congrArg (fun L : E3 →L[ℝ] ℝ => L u) heq
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] using hu
  have hv_dot_ω : inner ℝ (radialGaugePotential n h Dh R x) (ωf x) = vr x := by
    rw [hv_eq x, inner_add_left, inner_smul_left, conj_trivial, hω_sq, mul_one,
      hvperp_orth x ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩, add_zero]
  have hωω : conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x (ωf x) (ωf x) =
      h x (ωf x) (ωf x) := by
    have hdω0 : dωf x (ωf x) = 0 := unitDir_dω_apply_self hx0
    have hDvperp_ωω : inner ℝ (Dvperp x (ωf x)) (ωf x) = 0 := by
      have h0 := hDvperp_orth_eq (ωf x); rw [hdω0, inner_zero_right, zero_add] at h0; exact h0
    have hDv_ωω : inner ℝ (Dv x (ωf x)) (ωf x) = Dvr x (ωf x) := by
      rw [hDv_apply x (ωf x)]
      have h0 : ωf x - inner ℝ (ωf x) (ωf x) • ωf x = 0 := by rw [hω_sq, one_smul, sub_self]
      dsimp only [ωf] at h0 ⊢
      rw [h0, smul_zero, smul_zero, zero_add, inner_add_left, inner_smul_left, conj_trivial,
        hω_sq, mul_one, hDvperp_ωω, add_zero]
    have hvx : inner ℝ (radialGaugePotential n h Dh R x) x = ‖x‖ * vr x := by
      calc inner ℝ (radialGaugePotential n h Dh R x) x
          = inner ℝ (radialGaugePotential n h Dh R x) (‖x‖ • ωf x) :=
            congrArg (inner ℝ (radialGaugePotential n h Dh R x)) hrx
        _ = ‖x‖ * vr x := by rw [inner_smul_right, hv_dot_ω]
    dsimp only [conformalLieDeriv]
    rw [hvx, hω_sq, hDv_ωω, hDvr_rad x hx]
    dsimp only [ωf]
    field_simp [hr0.ne', hnr_pos.ne']; ring
  have hωz : ∀ z : E3, inner ℝ z (ωf x) = 0 →
      conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x (ωf x) z = h x (ωf x) z := by
    intro z hz
    have hz' : inner ℝ (ωf x) z = 0 := by rw [real_inner_comm]; exact hz
    have hdωz : dωf x z = ‖x‖⁻¹ • z := unitDir_dω_apply_orth hz
    have hDvperp_zω : inner ℝ (Dvperp x z) (ωf x) = -‖x‖⁻¹ * inner ℝ (vperp x) z := by
      have h0 := hDvperp_orth_eq z
      rw [hdωz, inner_smul_right] at h0; linarith
    have hDv_zω : inner ℝ (Dv x z) (ωf x) =
        -(1 / (2 * ‖x‖ * n ‖x‖)) *
          (∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
            radialGaugeIK n h Dh R i x) -
        ‖x‖⁻¹ * inner ℝ (vperp x) z := by
      rw [hDv_apply x z]
      have hz0 : inner ℝ (‖x‖⁻¹ • x) z = 0 := hz'
      rw [hz0, zero_smul, sub_zero, inner_add_left, inner_add_left, inner_smul_left,
        inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, conj_trivial,
        hz, mul_zero, mul_zero, zero_add, hω_sq, mul_one, hDvr_orth x hx z hz, hDvperp_zω]
      ring
    have hDv_ωz : inner ℝ (Dv x (ωf x)) z =
        ‖x‖⁻¹ * inner ℝ (vperp x) z + h x (ωf x) z / n ‖x‖ ^ 2 +
        (1 / (2 * ‖x‖ * n ‖x‖)) *
          ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
            radialGaugeIK n h Dh R i x := by
      have h0 : ωf x - inner ℝ (ωf x) (ωf x) • ωf x = 0 := by rw [hω_sq, one_smul, sub_self]
      have hDv_eq_perp : inner ℝ (Dv x (ωf x)) z = inner ℝ (Dvperp x (ωf x)) z := by
        rw [hDv_apply x (ωf x)]
        dsimp only [ωf] at h0 ⊢
        rw [h0, smul_zero, smul_zero, zero_add, inner_add_left, inner_smul_left, conj_trivial,
          hz', mul_zero, zero_add]
      rw [hDv_eq_perp, hDvperp_apply x (ωf x), hω_sq, inner_add_left,
        inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, sum_inner]
      have hS_z : (-1 : ℝ) * inner ℝ (S x) z = ‖x‖⁻¹ * inner ℝ (vperp x) z := by
        rw [hvperp_eq x, inner_smul_left, conj_trivial]; field_simp [hr0.ne']
      have hp_sum_z : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z •
          (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf x) • ωf x) = z := by
        rw [orthProj_sum_eq, hz, zero_smul, sub_zero]
      have hh_sum_z : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
          h x (ωf x) (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf x) • ωf x) = h x (ωf x) z := by
        conv_rhs => rw [← hp_sum_z]
        simp only [map_sum, map_smul, smul_eq_mul]
      have hsum_term : -‖x‖ * ∑ i : Fin 3,
            inner ℝ (Dci i x (ωf x) • EuclideanSpace.single i (1 : ℝ)) z =
          h x (ωf x) z / n ‖x‖ ^ 2 +
          (1 / (2 * ‖x‖ * n ‖x‖)) *
            ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
              radialGaugeIK n h Dh R i x := by
        have h1 : ∀ i : Fin 3,
            inner ℝ (Dci i x (ωf x) • EuclideanSpace.single i (1 : ℝ)) z =
            -(1 / (‖x‖ * n ‖x‖ ^ 2)) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
              h x (ωf x) (EuclideanSpace.single i (1 : ℝ) -
                inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf x) • ωf x)) -
            (1 / (2 * ‖x‖ ^ 2 * n ‖x‖)) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) z *
              radialGaugeIK n h Dh R i x) := fun i => by
          rw [inner_smul_left, conj_trivial, hDci_rad x hx i]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hh_sum_z]
        field_simp [hr0.ne', hnr_pos.ne']; ring
      rw [hS_z, hsum_term]; ring
    dsimp only [conformalLieDeriv]
    rw [hz', mul_zero, zero_add, hDv_ωz, hDv_zω]
    field_simp [hr0.ne', hnr_pos.ne']; ring
  let c : ℝ := inner ℝ w (ωf x)
  let z : E3 := w - c • ωf x
  have hz : inner ℝ z (ωf x) = 0 := by
    dsimp only [z, c]; rw [inner_sub_left, inner_smul_left, conj_trivial, hω_sq, mul_one, sub_self]
  have hw_eq : w = c • ωf x + z := by dsimp only [z]; abel
  rw [hw_eq]
  have hL_lin : conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x x (c • ωf x + z) =
      ‖x‖ * (c * conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x (ωf x) (ωf x) +
        conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x (ωf x) z) := by
    rw [← conformalLieDerivCLM_apply, ← conformalLieDerivCLM_apply, ← conformalLieDerivCLM_apply]
    have h1 : conformalLieDerivCLM n n' (radialGaugePotential n h Dh R) Dv x x (c • ωf x + z) =
        conformalLieDerivCLM n n' (radialGaugePotential n h Dh R) Dv x (‖x‖ • ωf x)
          (c • ωf x + z) := congrArg (fun u =>
            conformalLieDerivCLM n n' (radialGaugePotential n h Dh R) Dv x u (c • ωf x + z)) hrx
    rw [h1]
    simp only [map_add, map_smul, smul_apply, smul_eq_mul]; ring
  have hh_lin : h x x (c • ωf x + z) = ‖x‖ * (c * h x (ωf x) (ωf x) + h x (ωf x) z) := by
    have h1 : h x x (c • ωf x + z) = h x (‖x‖ • ωf x) (c • ωf x + z) :=
      congrArg (fun u => h x u (c • ωf x + z)) hrx
    rw [h1]
    simp only [map_add, map_smul, smul_apply, smul_eq_mul]; ring
  rw [hL_lin, hh_lin, hωω, hωz z hz]

/-- **Explicit 3D curved-metric Fubini radial gauge:** for any `C²` symmetric 2-tensor `h` on
`Metric.closedBall 0 R ⊂ ℝ³` and any `C²` simple Herglotz radial index `n`, the explicit vector
field `v = radialGaugePotential n h Dh R` is `C¹` on `Metric.closedBall 0 R \ {0}`, vanishes on
`Metric.sphere 0 R`, and removes all radial components of `h`:
`(L_v g₀)(x)(x, w) = h(x)(x, w)` for all `x ∈ Metric.closedBall 0 R \ {0}` and `w ∈ ℝ³`. -/
theorem exists_radial_gauge_potential_3D {n ρ' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hh : IsC2Sym2TensorOnBall h Dh D2h R) :
    let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
    let v := radialGaugePotential n h Dh R
    ∃ Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ w : EuclideanSpace ℝ (Fin 3),
          conformalLieDeriv n n' v Dv x x w = h x x w) := by
  dsimp only
  let E3 := EuclideanSpace ℝ (Fin 3)
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  let ωf : E3 → E3 := fun x => ‖x‖⁻¹ • x
  let dωf : E3 → E3 →L[ℝ] E3 := fun x =>
    ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (ωf x)).smulRight (ωf x))
  let ΦW := radialTailWeight n R
  have hn_pos := herglotz_index_pos_on_Ioc hR hH
  have hn_c := hH.simple.cont
  obtain ⟨hΦW_c, hΦW_d⟩ := radialTailWeight_continuousOn_and_hasDerivAt hR hH
  obtain ⟨DIr, hIr_c, hDIr_c, hIr_d, hDIr_rad, hDIr_orth⟩ := radialGaugeIr_c1 hR hH hh
  have hIK_all : ∀ i : Fin 3, ∃ DIK : E3 → E3 →L[ℝ] ℝ,
      ContinuousOn (radialGaugeIK n h Dh R i) (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn DIK (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : E3) R \ {0}, HasFDerivAt (radialGaugeIK n h Dh R i) (DIK x) x) ∧
      (∀ x ∈ Metric.ball (0 : E3) R \ {0}, DIK x (ωf x) = -radialGaugeKi n h Dh i ‖x‖ x) :=
    fun i => radialGaugeIK_c1 hR hH hh i
  choose DIK hIK_c hDIK_c hIK_d hDIK_rad using hIK_all
  have hIM_all : ∀ i : Fin 3, ∃ DIM : E3 → E3 →L[ℝ] ℝ,
      ContinuousOn (radialGaugeIM n h Dh R i) (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn DIM (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : E3) R \ {0}, HasFDerivAt (radialGaugeIM n h Dh R i) (DIM x) x) ∧
      (∀ x ∈ Metric.ball (0 : E3) R \ {0},
        DIM x (ωf x) = -(h x (ωf x)
            (EuclideanSpace.single i (1 : ℝ) -
              inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ωf x) • ωf x) /
            (‖x‖ * n ‖x‖ ^ 2) -
          ΦW ‖x‖ * radialGaugeKi n h Dh i ‖x‖ x)) :=
    fun i => radialGaugeIM_c1 hR hH hh i
  choose DIM hIM_c hDIM_c hIM_d hDIM_rad using hIM_all
  -- Assemble `vr`, `vperp`, and their explicit continuous Fréchet derivatives `Dvr`, `Dvperp`!
  let vr : E3 → ℝ := fun x => -(1 / (2 * n ‖x‖)) * radialGaugeIr n h R x
  let Dvr : E3 → E3 →L[ℝ] ℝ := fun x =>
    (-(1 / (2 * n ‖x‖))) • DIr x +
      radialGaugeIr n h R x • ((n' ‖x‖ / (2 * n ‖x‖ ^ 2)) • innerSL ℝ (ωf x))
  let ci : Fin 3 → E3 → ℝ := fun i x =>
    radialGaugeIM n h Dh R i x + ΦW ‖x‖ * radialGaugeIK n h Dh R i x
  let Dci : Fin 3 → E3 → E3 →L[ℝ] ℝ := fun i x =>
    DIM i x + (ΦW ‖x‖ • DIK i x +
      radialGaugeIK n h Dh R i x • ((-(1 / (2 * ‖x‖ ^ 2 * n ‖x‖))) • innerSL ℝ (ωf x)))
  let S : E3 → E3 := fun x => ∑ i : Fin 3, ci i x • EuclideanSpace.single i (1 : ℝ)
  let DS : E3 → E3 →L[ℝ] E3 := fun x =>
    ∑ i : Fin 3, (Dci i x).smulRight (EuclideanSpace.single i (1 : ℝ))
  let vperp : E3 → E3 := fun x => (-‖x‖) • S x
  let Dvperp : E3 → E3 →L[ℝ] E3 := fun x =>
    (-‖x‖) • DS x + (-innerSL ℝ (ωf x)).smulRight (S x)
  let Dv : E3 → E3 →L[ℝ] E3 := fun x =>
    (vr x • dωf x + (Dvr x).smulRight (ωf x)) + Dvperp x
  have hmaps_Ioc : MapsTo (fun x : E3 => ‖x‖) (Metric.closedBall 0 R \ {0}) (Ioc 0 R) :=
    fun x hx => ⟨norm_pos_iff.2 hx.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hmaps_Icc : MapsTo (fun x : E3 => ‖x‖) (Metric.closedBall 0 R \ {0}) (Icc 0 R) :=
    fun x hx => ⟨norm_nonneg x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hn_x : ContinuousOn (fun x : E3 => n ‖x‖) (Metric.closedBall 0 R \ {0}) :=
    hn_c.comp continuous_norm.continuousOn hmaps_Icc
  have hn'_x : ContinuousOn (fun x : E3 => n' ‖x‖) (Metric.closedBall 0 R \ {0}) := by
    have hρ'_x := hρ'c.comp continuous_norm.continuousOn hmaps_Icc
    exact ((continuous_norm.continuousOn.mul hρ'_x).sub
      (continuous_norm.continuousOn.mul hn_x)).div
      (continuous_norm.continuousOn.pow 2) fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx.2)
  have hΦW_x : ContinuousOn (fun x : E3 => ΦW ‖x‖) (Metric.closedBall 0 R \ {0}) :=
    hΦW_c.comp continuous_norm.continuousOn hmaps_Ioc
  have hω_x : ContinuousOn ωf (Metric.closedBall 0 R \ {0}) :=
    continuousOn_unitDir.mono fun _ hx => hx.2
  have hdω_x : ContinuousOn dωf (Metric.closedBall 0 R \ {0}) :=
    continuousOn_dω.mono fun _ hx => hx.2
  have hin_ω : ContinuousOn (fun x : E3 => innerSL ℝ (ωf x)) (Metric.closedBall 0 R \ {0}) :=
    (innerSL ℝ).continuous.continuousOn.comp hω_x (mapsTo_univ _ _)
  have hsmulRight_c : Continuous
      (fun p : (E3 →L[ℝ] ℝ) × E3 => p.1.smulRight p.2) :=
    continuous_smulRight_clm
  have hvr_c : ContinuousOn vr (Metric.closedBall 0 R \ {0}) :=
    ((continuousOn_const.div (continuousOn_const.mul hn_x)
      fun x hx => mul_ne_zero two_ne_zero (hn_pos ‖x‖ (hmaps_Ioc hx)).ne').neg).mul hIr_c
  have hDvr_c : ContinuousOn Dvr (Metric.closedBall 0 R \ {0}) := by
    have hc1 : ContinuousOn (fun x : E3 => (-(1 / (2 * n ‖x‖))) • DIr x)
        (Metric.closedBall 0 R \ {0}) :=
      ((continuousOn_const.div (continuousOn_const.mul hn_x)
        fun x hx => mul_ne_zero two_ne_zero (hn_pos ‖x‖ (hmaps_Ioc hx)).ne').neg).smul hDIr_c
    have hc2 : ContinuousOn (fun x : E3 => (n' ‖x‖ / (2 * n ‖x‖ ^ 2)) • innerSL ℝ (ωf x))
        (Metric.closedBall 0 R \ {0}) :=
      (hn'_x.div (continuousOn_const.mul (hn_x.pow 2))
        fun x hx => mul_ne_zero two_ne_zero
          (pow_ne_zero 2 (hn_pos ‖x‖ (hmaps_Ioc hx)).ne')).smul hin_ω
    exact hc1.add (hIr_c.smul hc2)
  have hci_c : ∀ i : Fin 3, ContinuousOn (ci i) (Metric.closedBall 0 R \ {0}) := fun i =>
    (hIM_c i).add (hΦW_x.mul (hIK_c i))
  have hDci_c : ∀ i : Fin 3, ContinuousOn (Dci i) (Metric.closedBall 0 R \ {0}) := fun i => by
    have hc_wt : ContinuousOn (fun x : E3 => -(1 / (2 * ‖x‖ ^ 2 * n ‖x‖)))
        (Metric.closedBall 0 R \ {0}) :=
      (continuousOn_const.div
        ((continuousOn_const.mul (continuous_norm.continuousOn.pow 2)).mul hn_x)
        fun x hx => mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hx.2)))
          (hn_pos ‖x‖ (hmaps_Ioc hx)).ne').neg
    exact (hDIM_c i).add ((hΦW_x.smul (hDIK_c i)).add ((hIK_c i).smul (hc_wt.smul hin_ω)))
  have hS_c : ContinuousOn S (Metric.closedBall 0 R \ {0}) :=
    continuousOn_finsetSum _ fun i _ => (hci_c i).smul continuousOn_const
  have hDS_c : ContinuousOn DS (Metric.closedBall 0 R \ {0}) :=
    continuousOn_finsetSum _ fun i _ =>
      hsmulRight_c.comp_continuousOn ((hDci_c i).prodMk continuousOn_const)
  have hvperp_c : ContinuousOn vperp (Metric.closedBall 0 R \ {0}) :=
    continuous_norm.continuousOn.neg.smul hS_c
  have hDvperp_c : ContinuousOn Dvperp (Metric.closedBall 0 R \ {0}) :=
    (continuous_norm.continuousOn.neg.smul hDS_c).add
      (hsmulRight_c.comp_continuousOn (hin_ω.neg.prodMk hS_c))
  have hv_c : ContinuousOn (radialGaugePotential n h Dh R) (Metric.closedBall 0 R \ {0}) :=
    (hvr_c.smul hω_x).add hvperp_c
  have hDv_c : ContinuousOn Dv (Metric.closedBall 0 R \ {0}) :=
    ((hvr_c.smul hdω_x).add (hsmulRight_c.comp_continuousOn (hDvr_c.prodMk hω_x))).add hDvperp_c
  -- Differentiability of `vr`, `vperp`, and `v` on `Metric.ball 0 R \ {0}`
  have hDvr_d : ∀ x ∈ Metric.ball (0 : E3) R \ {0}, HasFDerivAt vr (Dvr x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hr_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hnr_pos : 0 < n ‖x‖ := hn_pos ‖x‖ ⟨hr0, hr_lt.le⟩
    have hn_at : HasDerivAt n (n' ‖x‖) ‖x‖ :=
      hasDerivAt_index_of_rho_deriv hr0 hr_lt hρd
    have hcoeff_1d : HasDerivAt (fun r => -(1 / (2 * n r))) (n' ‖x‖ / (2 * n ‖x‖ ^ 2)) ‖x‖ := by
      have h1 := ((hasDerivAt_const ‖x‖ (1 : ℝ)).div (hn_at.const_mul 2)
        (mul_ne_zero two_ne_zero hnr_pos.ne')).neg
      exact h1.congr_deriv (by field_simp [hnr_pos.ne']; ring)
    have hcoeff_d : HasFDerivAt (fun y : E3 => -(1 / (2 * n ‖y‖)))
        ((n' ‖x‖ / (2 * n ‖x‖ ^ 2)) • innerSL ℝ (ωf x)) x :=
      hcoeff_1d.comp_hasFDerivAt x (hasFDerivAt_norm_unit hx0)
    exact hcoeff_d.mul (hIr_d x hx)
  have hDvperp_d : ∀ x ∈ Metric.ball (0 : E3) R \ {0}, HasFDerivAt vperp (Dvperp x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hr_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hΦ_x_d : HasFDerivAt (fun y : E3 => ΦW ‖y‖)
        ((-(1 / (2 * ‖x‖ ^ 2 * n ‖x‖))) • innerSL ℝ (ωf x)) x :=
      (hΦW_d ‖x‖ ⟨hr0, hr_lt⟩).comp_hasFDerivAt x (hasFDerivAt_norm_unit hx0)
    have hci_d : ∀ i : Fin 3, HasFDerivAt (ci i) (Dci i x) x := fun i =>
      (hIM_d i x hx).add (hΦ_x_d.mul (hIK_d i x hx))
    have hS_d : HasFDerivAt S (DS x) x :=
      HasFDerivAt.fun_sum fun i _ => (hci_d i).smul_const (EuclideanSpace.single i (1 : ℝ))
    exact (hasFDerivAt_norm_unit hx0).neg.smul hS_d
  have hv_d : ∀ x ∈ Metric.ball (0 : E3) R \ {0},
      HasFDerivAt (radialGaugePotential n h Dh R) (Dv x) x := fun x hx =>
    ((hDvr_d x hx).smul (hasFDerivAt_unitDir hx.2)).add (hDvperp_d x hx)
  -- Boundary vanishing on `Metric.sphere 0 R`
  have hv_bdry : ∀ x ∈ Metric.sphere (0 : E3) R, radialGaugePotential n h Dh R x = 0 := by
    intro x hx
    have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp only [radialGaugePotential, radialGaugeIr, radialGaugeIK, radialGaugeIM, hnx,
      intervalIntegral.integral_same, mul_zero, add_zero, zero_smul, Finset.sum_const_zero,
      smul_zero, add_zero]
  have hvperp_orth : ∀ y ∈ Metric.closedBall (0 : E3) R \ {0}, inner ℝ (vperp y) (ωf y) = 0 :=
    fun _ hy => radialGauge_vperp_orth hR hH hh hy
  have hgauge_ball : ∀ x ∈ Metric.ball (0 : E3) R \ {0}, ∀ w : E3,
      conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x x w = h x x w := by
    refine radialGauge_ball_identity (vr := vr) (Dvr := Dvr) (S := S) (vperp := vperp)
      (Dvperp := Dvperp) (Dci := Dci) hn_pos (fun _ => rfl) (fun _ => rfl) hvperp_orth hDvperp_d
      (fun x u => by
        dsimp only [E3, Dv, dωf, ωf]
        simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply])
      (fun x u => by
        dsimp only [Dvperp, DS, ωf]
        simp only [add_apply, smul_apply, neg_apply, sum_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply])
      (fun x hx => by
        have hnr_pos : 0 < n ‖x‖ := hn_pos ‖x‖
          ⟨norm_pos_iff.2 hx.2,
            (by simpa [Metric.mem_ball, dist_zero_right] using hx.1 : ‖x‖ < R).le⟩
        have hω_sq : inner ℝ (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = 1 := by
          rw [real_inner_self_eq_norm_sq, unitDir_norm hx.2, one_pow]
        dsimp only [Dvr, vr, ωf]
        simp only [add_apply, smul_apply, innerSL_apply_apply, hω_sq, smul_eq_mul, mul_one]
        rw [hDIr_rad x hx]; field_simp [hnr_pos.ne']; ring)
      (fun x hx z hz => by
        have hz' : inner ℝ (ωf x) z = 0 := by rw [real_inner_comm]; exact hz
        dsimp only [Dvr]
        simp only [add_apply, smul_apply, innerSL_apply_apply, hz', smul_eq_mul, mul_zero, add_zero]
        rw [hDIr_orth x hx z hz]; ring)
      (fun x hx i => by
        have hω_sq : inner ℝ (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = 1 := by
          rw [real_inner_self_eq_norm_sq, unitDir_norm hx.2, one_pow]
        dsimp only [Dci, ωf]
        simp only [add_apply, smul_apply, innerSL_apply_apply, hω_sq, smul_eq_mul, mul_one]
        rw [hDIM_rad i x hx, hDIK_rad i x hx]; ring)
  have hgauge_cball :=
    radialGauge_extend_to_closedBall hR hn_x hn'_x hh.cont_h hv_c hDv_c hgauge_ball
  exact ⟨Dv, hv_c, hDv_c, hv_d, hv_bdry, hgauge_cball⟩


/-! ## Section 5a: Origin asymptotics of the Fubini radial-gauge potential -/

private lemma herglotz_index_zero_eq_rho_deriv_zero {n ρ' : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r) :
    n 0 = ρ' 0 ∧ 0 < n 0 ∧ ∃ c_n : ℝ, 0 < c_n ∧ ∀ u ∈ Icc 0 R, c_n ≤ n u := by
  have hn_c := hH.simple.cont
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 (hρd 0 ⟨le_rfl, hR.le⟩)
  have hmem_nhds : Ioo 0 R ∈ 𝓝[Ioi (0 : ℝ)] 0 := Ioo_mem_nhdsGT hR
  have hsub : Ioo 0 R ⊆ Icc 0 R \ {0} := fun r hr => ⟨⟨hr.1.le, hr.2.le⟩, hr.1.ne'⟩
  have hle : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝[Icc 0 R \ {0}] 0 :=
    nhdsWithin_le_iff.2 (Filter.mem_of_superset hmem_nhds hsub)
  have h2 : Filter.Tendsto (fun r : ℝ => n r) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (ρ' 0)) := by
    refine (hs.mono_left hle).congr' ?_
    filter_upwards [hmem_nhds] with r hr
    simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, rho]
    field_simp [hr.1.ne']; ring
  have h3 : Filter.Tendsto (fun r : ℝ => n r) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (n 0)) := by
    have hle2 : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝[Icc 0 R] 0 :=
      nhdsWithin_le_iff.2 (Filter.mem_of_superset hmem_nhds fun r hr => ⟨hr.1.le, hr.2.le⟩)
    exact (hn_c 0 ⟨le_rfl, hR.le⟩).tendsto.mono_left hle2
  have hn0_eq : n 0 = ρ' 0 := tendsto_nhds_unique h3 h2
  have hn0_pos : 0 < n 0 := by rw [hn0_eq]; exact hρ'pos 0 ⟨le_rfl, hR.le⟩
  have hn_pos_all : ∀ u ∈ Icc 0 R, 0 < n u := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · exact hn0_pos
    · exact herglotz_index_pos_on_Ioc hR hH u ⟨hpos, hu.2⟩
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, hR.le⟩⟩ hn_c
  exact ⟨hn0_eq, hn0_pos, n u₀, hn_pos_all u₀ hu₀, fun u hu => hmin hu⟩

private lemma intervalIntegral_inv_sq_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (1 : ℝ) / (2 * u ^ 2) = (1 / a - 1 / b) / 2 := by
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(1 / (2 * t))) (1 / (2 * u ^ 2)) u := by
    intro u hu
    rw [uIcc_of_le hab] at hu
    have hu0 : 0 < u := ha.trans_le hu.1
    have h1 := ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id' u).const_mul 2)
      (mul_ne_zero two_ne_zero hu0.ne')).neg
    exact h1.congr_deriv (by field_simp [hu0.ne']; ring)
  have hc : ContinuousOn (fun u : ℝ => (1 : ℝ) / (2 * u ^ 2)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      fun u hu => mul_ne_zero two_ne_zero (pow_ne_zero 2 (ha.trans_le hu.1).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc (μ := volume) hab)
  rw [hftc]; ring

private lemma tendsto_mul_radialTailWeight_zero {n ρ' : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r) :
    Filter.Tendsto (fun r => r * radialTailWeight n R r) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (1 / (2 * n 0))) := by
  obtain ⟨-, hn0_pos, c_n, hcn_pos, hcn_le⟩ :=
    herglotz_index_zero_eq_rho_deriv_zero hR hH hρd hρ'pos
  have hn_c := hH.simple.cont
  have hinv_c : ContinuousOn (fun u : ℝ => (n u)⁻¹ - (n 0)⁻¹) (Icc 0 R) :=
    (hn_c.inv₀ fun u hu => (hcn_pos.trans_le (hcn_le u hu)).ne').sub continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_c
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hR.le⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :=
    Metric.continuousOn_iff.1 hinv_c 0 ⟨le_rfl, hR.le⟩ (ε / 2) (half_pos hε)
  let δ₁ := min (R / 2) (δ₀ / 2)
  have hδ₁pos : 0 < δ₁ := lt_min (half_pos hR) (half_pos hδ₀pos)
  have hδ₁R : δ₁ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hsmall_u : ∀ u ∈ Icc 0 δ₁, |(n u)⁻¹ - (n 0)⁻¹| ≤ ε / 2 := fun u hu => by
    have hdu : dist u 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀pos))
    have hlt := hδ₀ u ⟨hu.1, hu.2.trans hδ₁R.le⟩ hdu
    simpa [Real.dist_eq, sub_self] using hlt.le
  let δ := min (min δ₁ (ε * δ₁ / (2 * (M + 1)))) (ε * R * n 0 / 2)
  have hδpos : 0 < δ :=
    lt_min (lt_min hδ₁pos (div_pos (mul_pos hε hδ₁pos) (by positivity)))
      (div_pos (mul_pos (mul_pos hε hR) hn0_pos) two_pos)
  filter_upwards [Ioo_mem_nhdsGT hδpos] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_δ₁ : r < δ₁ := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr_R : r < R := hr_δ₁.trans hδ₁R
  have hdiff_c : ContinuousOn (fun u : ℝ => ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)) (Icc r R) :=
    (hinv_c.mono (Icc_subset_Icc_left hr_pos.le)).div
      (continuousOn_const.mul (continuousOn_id.pow 2))
      fun u hu => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hr_pos.trans_le hu.1).ne')
  have h0_c : ContinuousOn (fun u : ℝ => (n 0)⁻¹ / (2 * u ^ 2)) (Icc r R) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      fun u hu => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hr_pos.trans_le hu.1).ne')
  have h0_int : IntervalIntegrable (fun u : ℝ => (n 0)⁻¹ / (2 * u ^ 2)) volume r R :=
    h0_c.intervalIntegrable_of_Icc (μ := volume) hr_R.le
  have hdecomp : radialTailWeight n R r =
      (n 0)⁻¹ * ((1 / r - 1 / R) / 2) +
        ∫ u in r..R, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2) := by
    have hadd := intervalIntegral.integral_add h0_int
      (hdiff_c.intervalIntegrable_of_Icc (μ := volume) hr_R.le)
    have hfun : (fun u : ℝ => (n 0)⁻¹ / (2 * u ^ 2) + ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)) =
        fun u => 1 / (2 * u ^ 2 * n u) := by
      ext u; field_simp; ring
    rw [hfun] at hadd
    have hpull : ∫ u in r..R, (n 0)⁻¹ / (2 * u ^ 2) =
        (n 0)⁻¹ * ∫ u in r..R, (1 : ℝ) / (2 * u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => by ring
    rw [radialTailWeight, hadd, hpull, intervalIntegral_inv_sq_eq hr_pos hr_R.le]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hdiff_c.mono (Icc_subset_Icc_right hδ₁R.le)).intervalIntegrable_of_Icc (μ := volume) hr_δ₁.le)
    ((hdiff_c.mono (Icc_subset_Icc_left hr_δ₁.le)).intervalIntegrable_of_Icc (μ := volume) hδ₁R.le)
  have hI1 : |∫ u in r..δ₁, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)| ≤
      (ε / 2) * ((1 / r - 1 / δ₁) / 2) := by
    have hinv_c1 : ContinuousOn (fun u : ℝ => (ε / 2) * (1 / (2 * u ^ 2))) (Icc r δ₁) :=
      continuousOn_const.mul
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun u hu => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hr_pos.trans_le hu.1).ne'))
    have hmon := intervalIntegral.integral_mono_on hr_δ₁.le
      ((hdiff_c.mono (Icc_subset_Icc_right hδ₁R.le)).abs.intervalIntegrable_of_Icc
        (μ := volume) hr_δ₁.le)
      (hinv_c1.intervalIntegrable_of_Icc (μ := volume) hr_δ₁.le)
      fun u hu => by
        have hu0 : 0 < u := hr_pos.trans_le hu.1
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * u ^ 2)]
        have hle := hsmall_u u ⟨hu0.le, hu.2⟩
        calc |(n u)⁻¹ - (n 0)⁻¹| / (2 * u ^ 2)
            ≤ (ε / 2) / (2 * u ^ 2) := div_le_div_of_nonneg_right hle (by positivity)
          _ = (ε / 2) * (1 / (2 * u ^ 2)) := by ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral_inv_sq_eq hr_pos hr_δ₁.le] at hmon
    exact (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hr_δ₁.le).trans hmon
  have hI2 : |∫ u in δ₁..R, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)| ≤
      M * ((1 / δ₁ - 1 / R) / 2) := by
    have hinv_c2 : ContinuousOn (fun u : ℝ => M * (1 / (2 * u ^ 2))) (Icc δ₁ R) :=
      continuousOn_const.mul
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun u hu => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hδ₁pos.trans_le hu.1).ne'))
    have hmon := intervalIntegral.integral_mono_on hδ₁R.le
      ((hdiff_c.mono (Icc_subset_Icc_left hr_δ₁.le)).abs.intervalIntegrable_of_Icc
        (μ := volume) hδ₁R.le)
      (hinv_c2.intervalIntegrable_of_Icc (μ := volume) hδ₁R.le)
      fun u hu => by
        have hu0 : 0 < u := hδ₁pos.trans_le hu.1
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * u ^ 2)]
        have hle : |(n u)⁻¹ - (n 0)⁻¹| ≤ M := by
          simpa [Real.norm_eq_abs] using hM u ⟨hu0.le, hu.2⟩
        calc |(n u)⁻¹ - (n 0)⁻¹| / (2 * u ^ 2)
            ≤ M / (2 * u ^ 2) := div_le_div_of_nonneg_right hle (by positivity)
          _ = M * (1 / (2 * u ^ 2)) := by ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral_inv_sq_eq hδ₁pos hδ₁R.le] at hmon
    exact (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hδ₁R.le).trans hmon
  have hmul1 : r * ((ε / 2) * ((1 / r - 1 / δ₁) / 2)) ≤ ε / 4 := by
    have h1 : 1 / r - 1 / δ₁ ≤ 1 / r := by linarith [div_pos one_pos hδ₁pos]
    calc r * ((ε / 2) * ((1 / r - 1 / δ₁) / 2))
        ≤ r * ((ε / 2) * ((1 / r) / 2)) := by gcongr
      _ = ε / 4 := by field_simp [hr_pos.ne']; ring
  have hmul2 : r * (M * ((1 / δ₁ - 1 / R) / 2)) < ε / 4 := by
    have hr_lt2 : r < ε * δ₁ / (2 * (M + 1)) :=
      hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h1 : 1 / δ₁ - 1 / R ≤ 1 / δ₁ := by linarith [div_pos one_pos hR]
    calc r * (M * ((1 / δ₁ - 1 / R) / 2))
        ≤ r * ((M + 1) * ((1 / δ₁) / 2)) := by
          have hstep : M * ((1 / δ₁ - 1 / R) / 2) ≤ (M + 1) * ((1 / δ₁) / 2) := by
            have h0 : 0 ≤ (1 / δ₁ - 1 / R) / 2 := by
              have : 1 / R ≤ 1 / δ₁ := one_div_le_one_div_of_le hδ₁pos hδ₁R.le
              linarith
            nlinarith
          exact mul_le_mul_of_nonneg_left hstep hr_pos.le
      _ < (ε * δ₁ / (2 * (M + 1))) * ((M + 1) * ((1 / δ₁) / 2)) :=
          mul_lt_mul_of_pos_right hr_lt2 (by positivity)
      _ = ε / 4 := by field_simp [hδ₁pos.ne', (by positivity : (0 : ℝ) < M + 1).ne']; ring
  have hmul3 : r / (2 * R * n 0) < ε / 4 := by
    have hr_lt3 : r < ε * R * n 0 / 2 := hr.2.trans_le (min_le_right _ _)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * R * n 0)]
    linarith
  rw [Real.dist_eq, hdecomp, ← hsplit]
  have halg : r * ((n 0)⁻¹ * ((1 / r - 1 / R) / 2) +
        ((∫ u in r..δ₁, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)) +
          ∫ u in δ₁..R, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2))) - 1 / (2 * n 0) =
      -(r / (2 * R * n 0)) +
        r * (∫ u in r..δ₁, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)) +
        r * (∫ u in δ₁..R, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)) := by
    field_simp [hr_pos.ne', hR.ne', hn0_pos.ne']; ring
  rw [halg]
  calc |-(r / (2 * R * n 0)) + r * (∫ u in r..δ₁, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)) +
          r * (∫ u in δ₁..R, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2))|
      ≤ |-(r / (2 * R * n 0)) + r * (∫ u in r..δ₁, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2))| +
          |r * (∫ u in δ₁..R, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2))| := abs_add_le _ _
    _ ≤ (|-(r / (2 * R * n 0))| + |r * (∫ u in r..δ₁, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2))|) +
          |r * (∫ u in δ₁..R, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2))| := by
        gcongr; exact abs_add_le _ _
    _ = r / (2 * R * n 0) +
          r * |∫ u in r..δ₁, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)| +
          r * |∫ u in δ₁..R, ((n u)⁻¹ - (n 0)⁻¹) / (2 * u ^ 2)| := by
        rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < r / (2 * R * n 0)),
          abs_mul, abs_mul, abs_of_pos hr_pos]
    _ ≤ r / (2 * R * n 0) + r * ((ε / 2) * ((1 / r - 1 / δ₁) / 2)) +
          r * (M * ((1 / δ₁ - 1 / R) / 2)) := by
        gcongr
    _ < ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

/-- Limiting value `v_lim(ω)` of `radialGaugePotential n h Dh R (r • ω)` as `r → 0⁺` along
unit direction `ω ∈ S²`. -/
def radialGaugeOriginLimit (n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (R : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let vr0 := -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t
  vr0 • ω - (1 / (2 * n 0)) • ∑ i : Fin 3,
    (∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω) • EuclideanSpace.single i (1 : ℝ)

private lemma inner_radialGaugeOriginLimit_self {n ρ' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    {ω : EuclideanSpace ℝ (Fin 3)} (hω : ‖ω‖ = 1) :
    inner ℝ (radialGaugeOriginLimit n h Dh R ω) ω =
      -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  obtain ⟨-, -, c_n, hcn_pos, hcn_le⟩ :=
    herglotz_index_zero_eq_rho_deriv_zero hR hH hρd hρ'pos
  have hn_c := hH.simple.cont
  have hω_sq : inner ℝ ω ω = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
  have hω_self : ‖ω‖⁻¹ • ω = ω := by rw [hω, inv_one, one_smul]
  have hp_sum0 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω •
      (EuclideanSpace.single i (1 : ℝ) - inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω) = 0 := by
    rw [orthProj_sum_eq, hω_sq, one_smul, sub_self]
  have hKi_orth : ∀ t : ℝ, ∑ i : Fin 3,
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω * radialGaugeKi n h Dh i t ω = 0 := by
    intro t
    have h1 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω *
        Dh (t • ω) ω ω
          (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω) = 0 := by
      have := congrArg (fun z => Dh (t • ω) ω ω z) hp_sum0
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
    have h2 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω *
        h (t • ω)
          (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω) ω = 0 := by
      have := congrArg (fun z => h (t • ω) z ω) hp_sum0
      simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        map_zero, zero_apply] using this
    have h3 : ∀ i : Fin 3,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω * radialGaugeKi n h Dh i t ω =
        (t / n t) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω *
          Dh (t • ω) ω ω (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω)) +
        (2 / n t) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω *
          h (t • ω) (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω) ω) := fun i => by
      dsimp only [radialGaugeKi]; rw [hω_self]; ring
    simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]; ring
  have hKi_int : ∀ i : Fin 3, IntervalIntegrable (fun t => radialGaugeKi n h Dh i t ω)
      volume 0 R := fun i => by
    have hsc : ContinuousOn (fun t : ℝ => t • ω) (Icc 0 R) :=
      continuousOn_id.smul continuousOn_const
    have hmaps : MapsTo (fun t : ℝ => t • ω) (Icc 0 R) (Metric.closedBall 0 R) := fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
        hω, mul_one]; exact ht.2
    let p_i : E3 := EuclideanSpace.single i (1 : ℝ) -
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω
    have hDh_t : ContinuousOn (fun t : ℝ => Dh (t • ω) ω ω p_i) (Icc 0 R) :=
      ((hh.cont_Dh ω ω).comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))
    have hh_t : ContinuousOn (fun t : ℝ => h (t • ω) p_i ω) (Icc 0 R) :=
      ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))).clm_apply
        (continuousOn_const (c := ω))
    have hc1 : ContinuousOn (fun t : ℝ => radialGaugeKi n h Dh i t ω) (Icc 0 R) :=
      (((continuousOn_id.mul hDh_t).add ((continuousOn_const (c := (2 : ℝ))).mul hh_t)).div hn_c
        fun t ht => (hcn_pos.trans_le (hcn_le t ht)).ne').congr fun t _ => by
          dsimp only [radialGaugeKi, p_i, Pi.div_apply, Pi.add_apply, Pi.mul_apply, id_eq]
          rw [hω_self]
    exact hc1.intervalIntegrable_of_Icc (μ := volume) hR.le
  dsimp only [radialGaugeOriginLimit]
  rw [inner_sub_left, inner_smul_left, conj_trivial, hω_sq, mul_one,
    inner_smul_left, conj_trivial, sum_inner]
  have hsum0 : ∑ i : Fin 3,
      inner ℝ ((∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω) •
        EuclideanSpace.single i (1 : ℝ)) ω = 0 := by
    have h1 : ∀ i : Fin 3,
        inner ℝ ((∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω) •
          EuclideanSpace.single i (1 : ℝ)) ω =
        ∫ t in (0 : ℝ)..R, inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω *
          radialGaugeKi n h Dh i t ω := fun i => by
      rw [inner_smul_left, conj_trivial, mul_comm, ← intervalIntegral.integral_const_mul]
    simp_rw [h1]
    rw [← intervalIntegral.integral_finsetSum fun i _ => (hKi_int i).const_mul _,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => hKi_orth t,
      intervalIntegral.integral_zero]
  rw [hsum0, mul_zero, sub_zero]

private lemma radialGauge_origin_IM_bound {n : ℝ → ℝ} {R c_n Mh C_K C_M ε r : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {ω : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hcn_pos : 0 < c_n) (hcn_le : ∀ u ∈ Icc 0 R, c_n ≤ n u)
    (hMh_nn : 0 ≤ Mh) (hMh : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), |h x u w| ≤ Mh * ‖u‖ * ‖w‖)
    (hCK_nn : 0 ≤ C_K) (hCM_eq : C_M = 2 * Mh / c_n ^ 2 + C_K / (2 * c_n))
    (hKi_bd : ∀ (i : Fin 3) (t : ℝ), t ∈ Icc 0 R → |radialGaugeKi n h Dh i t ω| ≤ C_K)
    (hKi_c : ∀ i : Fin 3, ContinuousOn (fun t : ℝ => radialGaugeKi n h Dh i t ω) (Icc 0 R))
    (hΦW_bd : ∀ t ∈ Ioc 0 R, |radialTailWeight n R t| ≤ 1 / (2 * c_n * t))
    (hε : 0 < ε) (hr_pos : 0 < r) (hr_R : r < R)
    (hr_CM : r < (ε / (24 * (C_M + 1) * (√R + 1))) ^ 2) (hω : ‖ω‖ = 1) (i : Fin 3) :
    r * |radialGaugeIM n h Dh R i (r • ω)| < ε / 12 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hn_c := hH.simple.cont
  have hCM_nn : 0 ≤ C_M := by
    rw [hCM_eq]; exact add_nonneg (div_nonneg (by positivity) (sq_nonneg _))
      (div_nonneg hCK_nn (by positivity))
  have hnrω : ‖r • ω‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω, mul_one]
  have hω_rω : ‖r • ω‖⁻¹ • (r • ω) = ω := by
    rw [hnrω, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
  have hω_self : ‖ω‖⁻¹ • ω = ω := by rw [hω, inv_one, one_smul]
  have hKi_eq : ∀ t : ℝ, radialGaugeKi n h Dh i t (r • ω) = radialGaugeKi n h Dh i t ω :=
    fun t => by dsimp only [radialGaugeKi]; rw [hω_rω, hω_self]
  have hp_norm : ‖EuclideanSpace.single i (1 : ℝ) -
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω‖ ≤ 2 := by
    have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    have hin : |inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω| ≤ 1 := by
      simpa [he1, hω] using abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) ω
    calc ‖EuclideanSpace.single i (1 : ℝ) - inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω‖
        ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ +
          ‖inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω‖ := norm_sub_le _ _
      _ = 1 + |inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω| := by
          rw [he1, norm_smul, Real.norm_eq_abs, hω, mul_one]
      _ ≤ 2 := by linarith
  have hΦW_c := (radialTailWeight_continuousOn_and_hasDerivAt hR hH).1
  let p_i : E3 := EuclideanSpace.single i (1 : ℝ) -
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω
  have hMi_c : ContinuousOn (fun t : ℝ =>
      h (t • ω) ω p_i / (t * n t ^ 2) - radialTailWeight n R t * radialGaugeKi n h Dh i t ω)
      (Icc r R) := by
    have hsc : ContinuousOn (fun t : ℝ => t • ω) (Icc r R) :=
      continuousOn_id.smul continuousOn_const
    have hmaps : MapsTo (fun t : ℝ => t • ω) (Icc r R) (Metric.closedBall 0 R) := fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (hr_pos.le.trans ht.1), hω, mul_one]; exact ht.2
    have hh_t : ContinuousOn (fun t : ℝ => h (t • ω) ω p_i) (Icc r R) :=
      ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := ω))).clm_apply
        (continuousOn_const (c := p_i))
    have hc1 := hh_t.div
      (continuousOn_id.mul ((hn_c.mono (Icc_subset_Icc_left hr_pos.le)).pow 2))
      fun t ht => mul_ne_zero (hr_pos.trans_le ht.1).ne'
        (pow_ne_zero 2 (hcn_pos.trans_le (hcn_le t ⟨(hr_pos.trans_le ht.1).le, ht.2⟩)).ne')
    have hsub_r : Icc r R ⊆ Ioc 0 R := fun t ht => ⟨hr_pos.trans_le ht.1, ht.2⟩
    have hc2 := (hΦW_c.mono hsub_r).mul ((hKi_c i).mono (Icc_subset_Icc_left hr_pos.le))
    exact hc1.sub hc2
  have hinv_c : ContinuousOn (fun t : ℝ => C_M * t⁻¹) (Icc r R) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => (hr_pos.trans_le ht.1).ne')
  have hmon := intervalIntegral.integral_mono_on hr_R.le
    (hMi_c.abs.intervalIntegrable_of_Icc (μ := volume) hr_R.le)
    (hinv_c.intervalIntegrable_of_Icc (μ := volume) hr_R.le)
    fun t ht => by
      have ht0 : 0 < t := hr_pos.trans_le ht.1
      have ht_ball : t • ω ∈ Metric.closedBall (0 : E3) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le,
          hω, mul_one]; exact ht.2
      have hnt : c_n ≤ n t := hcn_le t ⟨ht0.le, ht.2⟩
      have hnt_pos : 0 < n t := hcn_pos.trans_le hnt
      have h1 : |h (t • ω) ω p_i| ≤ 2 * Mh := by
        have hbd := hMh (t • ω) ht_ball ω p_i
        rw [hω, mul_one] at hbd
        calc |h (t • ω) ω p_i| ≤ Mh * ‖p_i‖ := hbd
          _ ≤ Mh * 2 := mul_le_mul_of_nonneg_left hp_norm hMh_nn
          _ = 2 * Mh := by ring
      have hb1 : |h (t • ω) ω p_i / (t * n t ^ 2)| ≤ (2 * Mh / c_n ^ 2) * t⁻¹ := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < t * n t ^ 2)]
        have hsq : c_n ^ 2 ≤ n t ^ 2 := by nlinarith
        have hdiv : |h (t • ω) ω p_i| / (t * n t ^ 2) ≤ (2 * Mh) / (t * c_n ^ 2) :=
          div_le_div₀ (by positivity) h1 (by positivity) (by nlinarith)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
      have hb2 : |radialTailWeight n R t * radialGaugeKi n h Dh i t ω| ≤
          (C_K / (2 * c_n)) * t⁻¹ := by
        rw [abs_mul]
        calc |radialTailWeight n R t| * |radialGaugeKi n h Dh i t ω|
            ≤ (1 / (2 * c_n * t)) * C_K :=
              mul_le_mul (hΦW_bd t ⟨ht0, ht.2⟩) (hKi_bd i t ⟨ht0.le, ht.2⟩)
                (abs_nonneg _) (by positivity)
          _ = (C_K / (2 * c_n)) * t⁻¹ := by field_simp [hcn_pos.ne', ht0.ne']
      calc |h (t • ω) ω p_i / (t * n t ^ 2) - radialTailWeight n R t * radialGaugeKi n h Dh i t ω|
          ≤ |h (t • ω) ω p_i / (t * n t ^ 2)| +
            |radialTailWeight n R t * radialGaugeKi n h Dh i t ω| := abs_sub _ _
        _ ≤ (2 * Mh / c_n ^ 2) * t⁻¹ + (C_K / (2 * c_n)) * t⁻¹ := add_le_add hb1 hb2
        _ = C_M * t⁻¹ := by rw [hCM_eq]; ring
  have hlog_eq : ∫ t in r..R, (t : ℝ)⁻¹ = Real.log (R / r) := integral_inv_of_pos hr_pos hR
  have hIM_eq : radialGaugeIM n h Dh R i (r • ω) =
      ∫ t in r..R, (h (t • ω) ω p_i / (t * n t ^ 2) -
        radialTailWeight n R t * radialGaugeKi n h Dh i t ω) := by
    dsimp only [radialGaugeIM]; rw [hω_rω, hnrω]
    exact intervalIntegral.integral_congr fun t _ => by rw [hKi_eq t]
  rw [hIM_eq]
  have habs_IM : |∫ t in r..R, (h (t • ω) ω p_i / (t * n t ^ 2) -
      radialTailWeight n R t * radialGaugeKi n h Dh i t ω)| ≤ C_M * Real.log (R / r) := by
    calc _ ≤ ∫ t in r..R, |h (t • ω) ω p_i / (t * n t ^ 2) -
          radialTailWeight n R t * radialGaugeKi n h Dh i t ω| :=
        intervalIntegral.abs_integral_le_integral_abs (μ := volume) hr_R.le
      _ ≤ ∫ t in r..R, C_M * t⁻¹ := hmon
      _ = C_M * Real.log (R / r) := by rw [intervalIntegral.integral_const_mul, hlog_eq]
  have hlog_bd : Real.log (R / r) ≤ 2 * √(R / r) := by
    have hsq : R / r = (√(R / r)) ^ 2 := (Real.sq_sqrt (div_pos hR hr_pos).le).symm
    conv_lhs => rw [hsq, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (sqrt_pos.2 (div_pos hR hr_pos))
    push_cast; linarith
  have hr_sqrt_lt : √r < ε / (24 * (C_M + 1) * (√R + 1)) := by
    rw [Real.sqrt_lt' (div_pos hε (by positivity))]; exact hr_CM
  calc r * |∫ t in r..R, (h (t • ω) ω p_i / (t * n t ^ 2) -
          radialTailWeight n R t * radialGaugeKi n h Dh i t ω)|
      ≤ r * (C_M * (2 * √(R / r))) := by
        gcongr; exact habs_IM.trans (mul_le_mul_of_nonneg_left hlog_bd hCM_nn)
    _ = 2 * C_M * √R * √r := by
        rw [Real.sqrt_div hR.le]
        have hsr : 0 < √r := sqrt_pos.2 hr_pos
        have hsq : √r ^ 2 = r := Real.sq_sqrt hr_pos.le
        field_simp [hsr.ne']
        rw [hsq]; ring
    _ ≤ 2 * (C_M + 1) * (√R + 1) * √r := by
        have : 0 ≤ √R := Real.sqrt_nonneg R
        have : 0 ≤ √r := Real.sqrt_nonneg r
        nlinarith
    _ < 2 * (C_M + 1) * (√R + 1) * (ε / (24 * (C_M + 1) * (√R + 1))) :=
        mul_lt_mul_of_pos_left hr_sqrt_lt (by positivity)
    _ = ε / 12 := by
        field_simp [(by positivity : (0 : ℝ) < C_M + 1).ne',
          (by positivity : (0 : ℝ) < √R + 1).ne']; ring

private lemma radialGauge_origin_uniform_limit {n ρ' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r) (hh : IsC2Sym2TensorOnBall h Dh D2h R) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ,
      ∀ ω : EuclideanSpace ℝ (Fin 3), ‖ω‖ = 1 →
      ‖radialGaugePotential n h Dh R (r • ω) - radialGaugeOriginLimit n h Dh R ω‖ < ε := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  obtain ⟨-, hn0_pos, c_n, hcn_pos, hcn_le⟩ :=
    herglotz_index_zero_eq_rho_deriv_zero hR hH hρd hρ'pos
  have hn_c := hH.simple.cont
  obtain ⟨Mh, hMh_nn, hMh⟩ := hh.exists_h_bound hR
  obtain ⟨MDh, hMDh_nn, hMDh⟩ := hh.exists_Dh_bound hR
  let C_r := Mh / c_n
  let C_K := (2 * R * MDh + 4 * Mh) / c_n
  let C_M := 2 * Mh / c_n ^ 2 + C_K / (2 * c_n)
  have hCr_nn : 0 ≤ C_r := div_nonneg hMh_nn hcn_pos.le
  have hCK_nn : 0 ≤ C_K := div_nonneg (by positivity) hcn_pos.le
  have hCM_nn : 0 ≤ C_M := add_nonneg (div_nonneg (by positivity) (sq_nonneg _))
    (div_nonneg hCK_nn (by positivity))
  have he_norm : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i => by
    rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  have hp_norm : ∀ (i : Fin 3) (ω : E3), ‖ω‖ = 1 →
      ‖EuclideanSpace.single i (1 : ℝ) - inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω‖ ≤ 2 :=
    fun i ω hω => by
      have hin : |inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω| ≤ 1 := by
        calc |inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω|
            ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖ω‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [he_norm i, hω, mul_one]
      calc ‖EuclideanSpace.single i (1 : ℝ) -
              inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω‖
          ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ +
              ‖inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω‖ := norm_sub_le _ _
        _ = 1 + |inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω| * 1 := by
            rw [he_norm i, norm_smul, Real.norm_eq_abs, hω]
        _ ≤ 2 := by linarith
  have hKi_bd : ∀ (i : Fin 3) (ω : E3), ‖ω‖ = 1 → ∀ t ∈ Icc 0 R,
      |radialGaugeKi n h Dh i t ω| ≤ C_K := fun i ω hω t ht => by
    have hω_eq : ‖ω‖⁻¹ • ω = ω := by rw [hω, inv_one, one_smul]
    have ht_ball : t • ω ∈ Metric.closedBall (0 : E3) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1, hω, mul_one]
      exact ht.2
    let p_i : E3 := EuclideanSpace.single i (1 : ℝ) -
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω
    have h1 : |Dh (t • ω) ω ω p_i| ≤ 2 * MDh := by
      have hbd := hMDh (t • ω) ht_ball ω ω p_i
      rw [hω, mul_one, mul_one] at hbd
      calc |Dh (t • ω) ω ω p_i| ≤ MDh * ‖p_i‖ := hbd
        _ ≤ MDh * 2 := mul_le_mul_of_nonneg_left (hp_norm i ω hω) hMDh_nn
        _ = 2 * MDh := by ring
    have h2 : |h (t • ω) p_i ω| ≤ 2 * Mh := by
      have hbd := hMh (t • ω) ht_ball p_i ω
      rw [hω, mul_one] at hbd
      calc |h (t • ω) p_i ω| ≤ Mh * ‖p_i‖ := hbd
        _ ≤ Mh * 2 := mul_le_mul_of_nonneg_left (hp_norm i ω hω) hMh_nn
        _ = 2 * Mh := by ring
    have hnt : c_n ≤ n t := hcn_le t ht
    have hnt_pos : 0 < n t := hcn_pos.trans_le hnt
    dsimp only [radialGaugeKi]
    rw [hω_eq, abs_div, abs_of_pos hnt_pos]
    have hnum : |t * Dh (t • ω) ω ω p_i + 2 * h (t • ω) p_i ω| ≤ 2 * R * MDh + 4 * Mh := by
      calc |t * Dh (t • ω) ω ω p_i + 2 * h (t • ω) p_i ω|
          ≤ |t * Dh (t • ω) ω ω p_i| + |2 * h (t • ω) p_i ω| := abs_add_le _ _
        _ = t * |Dh (t • ω) ω ω p_i| + 2 * |h (t • ω) p_i ω| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_two]
        _ ≤ R * (2 * MDh) + 2 * (2 * Mh) := by gcongr; exact ht.2
        _ = 2 * R * MDh + 4 * Mh := by ring
    exact div_le_div₀ (by positivity) hnum hcn_pos hnt
  have hΦW_bd : ∀ t ∈ Ioc 0 R, |radialTailWeight n R t| ≤ 1 / (2 * c_n * t) := fun t ht => by
    have hc_l : ContinuousOn (fun u : ℝ => 1 / (2 * u ^ 2 * n u)) (Icc t R) :=
      continuousOn_const.div
        ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
          (hn_c.mono (Icc_subset_Icc_left ht.1.le)))
        fun u hu => mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (ht.1.trans_le hu.1).ne'))
          (hcn_pos.trans_le (hcn_le u ⟨(ht.1.trans_le hu.1).le, hu.2⟩)).ne'
    have hc_r : ContinuousOn (fun u : ℝ => c_n⁻¹ * (1 / (2 * u ^ 2))) (Icc t R) :=
      continuousOn_const.mul
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun u hu => mul_ne_zero two_ne_zero (pow_ne_zero 2 (ht.1.trans_le hu.1).ne'))
    have hmon := intervalIntegral.integral_mono_on ht.2
      (hc_l.intervalIntegrable_of_Icc (μ := volume) ht.2)
      (hc_r.intervalIntegrable_of_Icc (μ := volume) ht.2)
      fun u hu => by
        have hu0 : 0 < u := ht.1.trans_le hu.1
        have hnu : c_n ≤ n u := hcn_le u ⟨hu0.le, hu.2⟩
        have h1 : 1 / (2 * u ^ 2 * n u) ≤ 1 / (2 * u ^ 2 * c_n) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        calc 1 / (2 * u ^ 2 * n u) ≤ 1 / (2 * u ^ 2 * c_n) := h1
          _ = c_n⁻¹ * (1 / (2 * u ^ 2)) := by ring
    have hnn : 0 ≤ radialTailWeight n R t :=
      intervalIntegral.integral_nonneg ht.2 fun u hu => by
        have hu0 : 0 < u := ht.1.trans_le hu.1
        have hnu : 0 < n u := hcn_pos.trans_le (hcn_le u ⟨hu0.le, hu.2⟩)
        positivity
    rw [abs_of_nonneg hnn]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_inv_sq_eq ht.1 ht.2] at hmon
    calc radialTailWeight n R t ≤ c_n⁻¹ * ((1 / t - 1 / R) / 2) := hmon
      _ ≤ c_n⁻¹ * ((1 / t) / 2) := by
          have : 0 < 1 / R := div_pos one_pos hR
          nlinarith [inv_pos.2 hcn_pos]
      _ = 1 / (2 * c_n * t) := by field_simp [hcn_pos.ne', ht.1.ne']
  -- Now prove the ε-δ uniform bound!
  intro ε hε
  have hΦ_lim := Metric.tendsto_nhds.1 (tendsto_mul_radialTailWeight_zero hR hH hρd hρ'pos)
    (ε / (12 * (R * C_K + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.1 hΦ_lim
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.continuousOn_iff.1
    ((continuousOn_const (c := (1 : ℝ))).div ((continuousOn_const (c := (2 : ℝ))).mul hn_c)
      fun u hu => mul_ne_zero two_ne_zero (hcn_pos.trans_le (hcn_le u hu)).ne')
    0 ⟨le_rfl, hR.le⟩ (ε / (8 * (R * C_r + 1))) (div_pos hε (by positivity))
  let δ := min (min (min R δ₁) δ₂)
    (min (min (ε * c_n / (4 * (C_r + 1))) (ε * n 0 / (6 * (C_K + 1))))
      ((ε / (24 * (C_M + 1) * (√R + 1))) ^ 2))
  have hδpos : 0 < δ := by
    refine lt_min (lt_min (lt_min hR hδ₁pos) hδ₂pos)
      (lt_min (lt_min (div_pos (mul_pos hε hcn_pos) (by positivity))
        (div_pos (mul_pos hε hn0_pos) (by positivity)))
        (pow_pos (div_pos hε (by positivity)) 2))
  refine ⟨δ, hδpos, fun r hr ω hω => ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_R : r < R :=
    hr.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr_δ₁ : r < δ₁ :=
    hr.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr_δ₂ : r < δ₂ := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr_Cr : r < ε * c_n / (4 * (C_r + 1)) :=
    hr.2.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr_CK : r < ε * n 0 / (6 * (C_K + 1)) :=
    hr.2.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr_CM : r < (ε / (24 * (C_M + 1) * (√R + 1))) ^ 2 :=
    hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hnrω : ‖r • ω‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω, mul_one]
  have hω_rω : ‖r • ω‖⁻¹ • (r • ω) = ω := by
    rw [hnrω, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
  have hω_self : ‖ω‖⁻¹ • ω = ω := by rw [hω, inv_one, one_smul]
  -- Bound 1: radial term `|vr(rω) - vr0(ω)| < ε / 4`
  have hIr_cont : ContinuousOn (fun t : ℝ => h (t • ω) ω ω / n t) (Icc 0 R) := by
    have hsc : ContinuousOn (fun t : ℝ => t • ω) (Icc 0 R) :=
      continuousOn_id.smul continuousOn_const
    have hmaps : MapsTo (fun t : ℝ => t • ω) (Icc 0 R) (Metric.closedBall 0 R) := fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1, hω, mul_one]
      exact ht.2
    have hh_t : ContinuousOn (fun t : ℝ => h (t • ω) ω ω) (Icc 0 R) :=
      ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := ω))).clm_apply
        (continuousOn_const (c := ω))
    exact hh_t.div hn_c fun t ht => (hcn_pos.trans_le (hcn_le t ht)).ne'
  have hIr_bd : ∀ t ∈ Icc 0 R, |h (t • ω) ω ω / n t| ≤ C_r := fun t ht => by
    have ht_ball : t • ω ∈ Metric.closedBall (0 : E3) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1, hω, mul_one]
      exact ht.2
    have h1 : ‖h (t • ω) ω ω‖ ≤ Mh := by
      rw [Real.norm_eq_abs]
      simpa [hω] using hMh (t • ω) ht_ball ω ω
    rw [abs_div, abs_of_pos (hcn_pos.trans_le (hcn_le t ht))]
    exact div_le_div₀ hMh_nn (by simpa [Real.norm_eq_abs] using h1) hcn_pos (hcn_le t ht)
  have hIr_total : |∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t| ≤ R * C_r := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => h (t • ω) ω ω / n t) (a := 0) (b := R) (C := C_r) fun t ht => by
        rw [uIoc_of_le hR.le] at ht
        rw [Real.norm_eq_abs]; exact hIr_bd t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hR] at h1; linarith
  have hIr_tail : |∫ t in (0 : ℝ)..r, h (t • ω) ω ω / n t| ≤ r * C_r := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => h (t • ω) ω ω / n t) (a := 0) (b := r) (C := C_r) fun t ht => by
        rw [uIoc_of_le hr_pos.le] at ht
        rw [Real.norm_eq_abs]; exact hIr_bd t ⟨ht.1.le, ht.2.trans hr_R.le⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr_pos] at h1; linarith
  have hIr_diff :
      |radialGaugeIr n h R (r • ω) - ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t| ≤ r * C_r := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((hIr_cont.mono (Icc_subset_Icc_right hr_R.le)).intervalIntegrable_of_Icc
        (μ := volume) hr_pos.le)
      ((hIr_cont.mono (Icc_subset_Icc_left hr_pos.le)).intervalIntegrable_of_Icc
        (μ := volume) hr_R.le)
    have heq : radialGaugeIr n h R (r • ω) - ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t =
        -(∫ t in (0 : ℝ)..r, h (t • ω) ω ω / n t) := by
      dsimp only [radialGaugeIr]; rw [hω_rω, hnrω]; linarith
    rw [heq, abs_neg]; exact hIr_tail
  have hvr_lt : |-(1 / (2 * n r)) * radialGaugeIr n h R (r • ω) -
      (-(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t)| < ε / 4 := by
    have hnr_ge : c_n ≤ n r := hcn_le r ⟨hr_pos.le, hr_R.le⟩
    have hnr_pos : 0 < n r := hcn_pos.trans_le hnr_ge
    have hc_diff : |1 / (2 * n r) - 1 / (2 * n 0)| < ε / (8 * (R * C_r + 1)) := by
      have hdr : dist r 0 < δ₂ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      simpa [Real.dist_eq] using hδ₂ r ⟨hr_pos.le, hr_R.le⟩ hdr
    have halg : -(1 / (2 * n r)) * radialGaugeIr n h R (r • ω) -
        (-(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t) =
        -(1 / (2 * n r)) * (radialGaugeIr n h R (r • ω) - ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t) -
        (1 / (2 * n r) - 1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t := by ring
    rw [halg]
    have ht1 : |-(1 / (2 * n r)) * (radialGaugeIr n h R (r • ω) -
        ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t)| < ε / 8 := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * n r))]
      have h1 : 1 / (2 * n r) ≤ 1 / (2 * c_n) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      calc 1 / (2 * n r) * |radialGaugeIr n h R (r • ω) - ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t|
          ≤ (1 / (2 * c_n)) * (r * C_r) := mul_le_mul h1 hIr_diff (abs_nonneg _) (by positivity)
        _ ≤ (1 / (2 * c_n)) * (r * (C_r + 1)) := by gcongr; linarith
        _ < (1 / (2 * c_n)) * ((ε * c_n / (4 * (C_r + 1))) * (C_r + 1)) := by
            have : r * (C_r + 1) < (ε * c_n / (4 * (C_r + 1))) * (C_r + 1) :=
              mul_lt_mul_of_pos_right hr_Cr (by positivity)
            exact mul_lt_mul_of_pos_left this (by positivity)
        _ = ε / 8 := by field_simp [hcn_pos.ne', (by positivity : (0 : ℝ) < C_r + 1).ne']; ring
    have ht2 : |(1 / (2 * n r) - 1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t| <
        ε / 8 := by
      rw [abs_mul]
      calc |1 / (2 * n r) - 1 / (2 * n 0)| * |∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t|
          ≤ |1 / (2 * n r) - 1 / (2 * n 0)| * (R * C_r + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (8 * (R * C_r + 1))) * (R * C_r + 1) :=
            mul_lt_mul_of_pos_right hc_diff (by positivity)
        _ = ε / 8 := by field_simp [(by positivity : (0 : ℝ) < R * C_r + 1).ne']
    calc |-(1 / (2 * n r)) * (radialGaugeIr n h R (r • ω) -
            ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t) -
          (1 / (2 * n r) - 1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t|
        ≤ |-(1 / (2 * n r)) * (radialGaugeIr n h R (r • ω) -
            ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t)| +
          |(1 / (2 * n r) - 1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t| :=
          abs_sub _ _
      _ < ε / 8 + ε / 8 := add_lt_add ht1 ht2
      _ = ε / 4 := by ring
  -- Bound 2: for each `i : Fin 3`, component error `< ε / 4`
  have hcomp_lt : ∀ i : Fin 3,
      |r * (radialGaugeIM n h Dh R i (r • ω) +
          radialTailWeight n R r * radialGaugeIK n h Dh R i (r • ω)) -
        (1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω| < ε / 4 := by
    intro i
    have hKi_eq : ∀ t : ℝ, radialGaugeKi n h Dh i t (r • ω) = radialGaugeKi n h Dh i t ω :=
      fun t => by dsimp only [radialGaugeKi]; rw [hω_rω, hω_self]
    have hKi_c : ContinuousOn (fun t : ℝ => radialGaugeKi n h Dh i t ω) (Icc 0 R) := by
      have hsc : ContinuousOn (fun t : ℝ => t • ω) (Icc 0 R) :=
        continuousOn_id.smul continuousOn_const
      have hmaps : MapsTo (fun t : ℝ => t • ω) (Icc 0 R) (Metric.closedBall 0 R) := fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1, hω,
          mul_one]
        exact ht.2
      let p_i : E3 := EuclideanSpace.single i (1 : ℝ) -
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) ω • ω
      have hDh_t : ContinuousOn (fun t : ℝ => Dh (t • ω) ω ω p_i) (Icc 0 R) :=
        ((hh.cont_Dh ω ω).comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))
      have hh_t : ContinuousOn (fun t : ℝ => h (t • ω) p_i ω) (Icc 0 R) :=
        ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))).clm_apply
          (continuousOn_const (c := ω))
      have hc1 : ContinuousOn (fun t : ℝ => (t * Dh (t • ω) ω ω p_i +
        2 * h (t • ω) p_i ω) / n t) (Icc 0 R) :=
        ((continuousOn_id.mul hDh_t).add (continuousOn_const.mul hh_t)).div hn_c
          fun t ht => (hcn_pos.trans_le (hcn_le t ht)).ne'
      refine hc1.congr fun t _ => ?_; dsimp only [radialGaugeKi]; rw [hω_self]
    have hIK_diff : |radialGaugeIK n h Dh R i (r • ω) -
        ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω| ≤ r * C_K := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hKi_c.mono (Icc_subset_Icc_right hr_R.le)).intervalIntegrable_of_Icc
          (μ := volume) hr_pos.le)
        ((hKi_c.mono (Icc_subset_Icc_left hr_pos.le)).intervalIntegrable_of_Icc
          (μ := volume) hr_R.le)
      have heq : radialGaugeIK n h Dh R i (r • ω) -
          ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω =
          -(∫ t in (0 : ℝ)..r, radialGaugeKi n h Dh i t ω) := by
        dsimp only [radialGaugeIK]; rw [hnrω]
        have hcg : ∫ t in r..R, radialGaugeKi n h Dh i t (r • ω) =
            ∫ t in r..R, radialGaugeKi n h Dh i t ω :=
          intervalIntegral.integral_congr fun t _ => hKi_eq t
        rw [hcg]; linarith
      rw [heq, abs_neg]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => radialGaugeKi n h Dh i t ω) (a := 0) (b := r) (C := C_K) fun t ht => by
          rw [uIoc_of_le hr_pos.le] at ht
          simpa [Real.norm_eq_abs] using hKi_bd i ω hω t ⟨ht.1.le, ht.2.trans hr_R.le⟩
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr_pos] at h1; linarith
    have hIM_lt : r * |radialGaugeIM n h Dh R i (r • ω)| < ε / 12 :=
      radialGauge_origin_IM_bound hR hH hh hcn_pos hcn_le hMh_nn hMh hCK_nn rfl
        (fun j t ht => hKi_bd j ω hω t ht)
        (fun j => by
          have hsc : ContinuousOn (fun t : ℝ => t • ω) (Icc 0 R) :=
            continuousOn_id.smul continuousOn_const
          have hmaps : MapsTo (fun t : ℝ => t • ω) (Icc 0 R) (Metric.closedBall 0 R) :=
            fun t ht => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
                hω, mul_one]; exact ht.2
          let p_j : E3 := EuclideanSpace.single j (1 : ℝ) -
            inner ℝ (EuclideanSpace.single j (1 : ℝ)) ω • ω
          have hDh_t : ContinuousOn (fun t : ℝ => Dh (t • ω) ω ω p_j) (Icc 0 R) :=
            ((hh.cont_Dh ω ω).comp hsc hmaps).clm_apply (continuousOn_const (c := p_j))
          have hh_t : ContinuousOn (fun t : ℝ => h (t • ω) p_j ω) (Icc 0 R) :=
            ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := p_j))).clm_apply
              (continuousOn_const (c := ω))
          exact (((continuousOn_id.mul hDh_t).add
            ((continuousOn_const (c := (2 : ℝ))).mul hh_t)).div hn_c
            fun t ht => (hcn_pos.trans_le (hcn_le t ht)).ne').congr fun t _ => by
              dsimp only [radialGaugeKi, p_j, Pi.div_apply, Pi.add_apply, Pi.mul_apply, id_eq]
              rw [hω_self])
        hΦW_bd hε hr_pos hr_R hr_CM hω i
    have hΦ_diff : |r * radialTailWeight n R r - 1 / (2 * n 0)| < ε / (12 * (R * C_K + 1)) := by
      have hmem := hδ₁
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_δ₁, hr_pos⟩
      simpa [Metric.mem_ball, Real.dist_eq] using hmem
    have hIK_bd_r : |radialGaugeIK n h Dh R i (r • ω)| ≤ R * C_K := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => radialGaugeKi n h Dh i t (r • ω)) (a := r) (b := R) (C := C_K)
        fun t ht => by
          rw [uIoc_of_le hr_R.le] at ht
          rw [hKi_eq t]
          simpa [Real.norm_eq_abs] using hKi_bd i ω hω t ⟨(hr_pos.trans ht.1).le, ht.2⟩
      dsimp only [radialGaugeIK]; rw [hnrω]
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hr_R)] at h1
      calc |∫ t in r..R, radialGaugeKi n h Dh i t (r • ω)| ≤ C_K * (R - r) := h1
        _ ≤ R * C_K := by nlinarith
    have hterm2 : |(r * radialTailWeight n R r - 1 / (2 * n 0)) *
        radialGaugeIK n h Dh R i (r • ω)| < ε / 12 := by
      rw [abs_mul]
      calc |r * radialTailWeight n R r - 1 / (2 * n 0)| * |radialGaugeIK n h Dh R i (r • ω)|
          ≤ |r * radialTailWeight n R r - 1 / (2 * n 0)| * (R * C_K + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (12 * (R * C_K + 1))) * (R * C_K + 1) :=
            mul_lt_mul_of_pos_right hΦ_diff (by positivity)
        _ = ε / 12 := by field_simp [(by positivity : (0 : ℝ) < R * C_K + 1).ne']
    have hterm3 : |(1 / (2 * n 0)) * (radialGaugeIK n h Dh R i (r • ω) -
        ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω)| < ε / 12 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * n 0))]
      calc (1 / (2 * n 0)) * |radialGaugeIK n h Dh R i (r • ω) -
              ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω|
          ≤ (1 / (2 * n 0)) * (r * (C_K + 1)) :=
            mul_le_mul_of_nonneg_left (hIK_diff.trans (by nlinarith [hr_pos])) (by positivity)
        _ < (1 / (2 * n 0)) * ((ε * n 0 / (6 * (C_K + 1))) * (C_K + 1)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hr_CK (by positivity)) (by positivity)
        _ = ε / 12 := by field_simp [hn0_pos.ne', (by positivity : (0 : ℝ) < C_K + 1).ne']; ring
    have halg : r * (radialGaugeIM n h Dh R i (r • ω) +
          radialTailWeight n R r * radialGaugeIK n h Dh R i (r • ω)) -
        (1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω =
        r * radialGaugeIM n h Dh R i (r • ω) +
          (r * radialTailWeight n R r - 1 / (2 * n 0)) * radialGaugeIK n h Dh R i (r • ω) +
          (1 / (2 * n 0)) * (radialGaugeIK n h Dh R i (r • ω) -
            ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω) := by ring
    rw [halg]
    calc |r * radialGaugeIM n h Dh R i (r • ω) +
            (r * radialTailWeight n R r - 1 / (2 * n 0)) * radialGaugeIK n h Dh R i (r • ω) +
            (1 / (2 * n 0)) * (radialGaugeIK n h Dh R i (r • ω) -
              ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω)|
        ≤ |r * radialGaugeIM n h Dh R i (r • ω) +
            (r * radialTailWeight n R r - 1 / (2 * n 0)) * radialGaugeIK n h Dh R i (r • ω)| +
          |(1 / (2 * n 0)) * (radialGaugeIK n h Dh R i (r • ω) -
            ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω)| := abs_add_le _ _
      _ ≤ (|r * radialGaugeIM n h Dh R i (r • ω)| +
            |(r * radialTailWeight n R r - 1 / (2 * n 0)) * radialGaugeIK n h Dh R i (r • ω)|) +
          |(1 / (2 * n 0)) * (radialGaugeIK n h Dh R i (r • ω) -
            ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω)| :=
          by gcongr; exact abs_add_le _ _
      _ < ε / 12 + ε / 12 + ε / 12 := by
          rw [abs_mul, abs_of_pos hr_pos]; linarith
      _ = ε / 4 := by ring
  -- Combine radial + 3 coordinate components: `ε / 4 + 3 * (ε / 4) = ε`!
  have hdiff_vec : radialGaugePotential n h Dh R (r • ω) - radialGaugeOriginLimit n h Dh R ω =
      (-(1 / (2 * n r)) * radialGaugeIr n h R (r • ω) -
        (-(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t)) • ω -
      ∑ i : Fin 3,
        (r * (radialGaugeIM n h Dh R i (r • ω) +
          radialTailWeight n R r * radialGaugeIK n h Dh R i (r • ω)) -
        (1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω) •
          EuclideanSpace.single i (1 : ℝ) := by
    dsimp only [radialGaugePotential, radialGaugeOriginLimit]
    rw [hω_rω, hnrω, sub_smul, Finset.smul_sum, Finset.smul_sum]
    simp_rw [smul_smul, sub_smul, neg_mul, neg_smul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    abel
  rw [hdiff_vec]
  have hsum_bd : ‖∑ i : Fin 3,
      (r * (radialGaugeIM n h Dh R i (r • ω) +
        radialTailWeight n R r * radialGaugeIK n h Dh R i (r • ω)) -
      (1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω) •
        EuclideanSpace.single i (1 : ℝ)‖ < 3 * (ε / 4) := by
    calc ‖∑ i : Fin 3, _‖
        ≤ ∑ i : Fin 3, ‖(r * (radialGaugeIM n h Dh R i (r • ω) +
            radialTailWeight n R r * radialGaugeIK n h Dh R i (r • ω)) -
          (1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω) •
            EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, |r * (radialGaugeIM n h Dh R i (r • ω) +
            radialTailWeight n R r * radialGaugeIK n h Dh R i (r • ω)) -
          (1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t ω| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, he_norm i, mul_one]
      _ < ∑ _i : Fin 3, (ε / 4) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcomp_lt i
      _ = 3 * (ε / 4) := by simp
  calc ‖_ - _‖ ≤ ‖(-(1 / (2 * n r)) * radialGaugeIr n h R (r • ω) -
          (-(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t)) • ω‖ +
        ‖∑ i : Fin 3, _‖ := norm_sub_le _ _
    _ = |-(1 / (2 * n r)) * radialGaugeIr n h R (r • ω) -
          (-(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t)| +
        ‖∑ i : Fin 3, _‖ := by rw [norm_smul, Real.norm_eq_abs, hω, mul_one]
    _ < ε / 4 + 3 * (ε / 4) := add_lt_add hvr_lt hsum_bd
    _ = ε := by ring

/-! ## Section 5b: Integrated-in-`θ` great-circle ODE & continuous origin extension -/

private lemma radialGauge_origin_great_circle_step1 {n ρ' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    let vr0 : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun ω => -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t
    ∀ φ : ℝ,
      HasDerivAt (fun θ => vr0 (Real.cos θ • u₁ + Real.sin θ • u₂))
        (inner ℝ (radialGaugeOriginLimit n h Dh R (Real.cos φ • u₁ + Real.sin φ • u₂))
          ((-Real.sin φ) • u₁ + Real.cos φ • u₂)) φ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ)
  let vlim : E3 → E3 := radialGaugeOriginLimit n h Dh R
  let vr0 : E3 → ℝ := fun ω => -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t
  let u : ℝ → E3 := fun θ => Real.cos θ • u₁ + Real.sin θ • u₂
  let w : ℝ → E3 := fun θ => (-Real.sin θ) • u₁ + Real.cos θ • u₂
  let f : ℝ → ℝ := fun θ => vr0 (u θ)
  let g : ℝ → ℝ := fun θ => inner ℝ (vlim (u θ)) (w θ)
  obtain ⟨-, -, c_n, hcn_pos, hcn_le⟩ :=
    herglotz_index_zero_eq_rho_deriv_zero hR hH hρd hρ'pos
  have hn_c := hH.simple.cont
  have hu₂₁ : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact hu₁₂
  have hu_norm : ∀ θ : ℝ, ‖u θ‖ = 1 := fun θ => by
    have hsq : ‖u θ‖ ^ 2 = 1 := by
      dsimp only [u]
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq θ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ = 1 := fun θ => by
    have hsq : ‖w θ‖ ^ 2 = 1 := by
      dsimp only [w]
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq θ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have huw_orth : ∀ θ : ℝ, inner ℝ (u θ) (w θ) = 0 := fun θ => by
    dsimp only [u, w]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
    simp only [conj_trivial]; ring
  have hu_d : ∀ θ : ℝ, HasDerivAt u (w θ) θ := fun θ => by
    dsimp only [u, w]
    exact ((Real.hasDerivAt_cos θ).smul_const u₁).add ((Real.hasDerivAt_sin θ).smul_const u₂)
  obtain ⟨Mh, hMh_nn, hMh⟩ := hh.exists_h_bound hR
  obtain ⟨MDh, hMDh_nn, hMDh⟩ := hh.exists_Dh_bound hR
  -- Step 1: `HasDerivAt f (g φ) φ` for all `φ : ℝ`
  have hf_deriv : ∀ φ : ℝ, HasDerivAt f (g φ) φ := by
    intro φ
    let F : ℝ → ℝ → ℝ := fun θ t => h (t • u θ) (u θ) (u θ) / n t
    let F' : ℝ → ℝ → ℝ := fun θ t =>
      (t * Dh (t • u θ) (u θ) (u θ) (w θ) + 2 * h (t • u θ) (w θ) (u θ)) / n t
    have hF_c : ∀ θ : ℝ, ContinuousOn (F θ) (Icc 0 R) := fun θ => by
      have hsc : ContinuousOn (fun t : ℝ => t • u θ) (Icc 0 R) :=
        continuousOn_id.smul continuousOn_const
      have hmaps : MapsTo (fun t : ℝ => t • u θ) (Icc 0 R) (Metric.closedBall 0 R) := fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
          hu_norm θ, mul_one]; exact ht.2
      have hh_t : ContinuousOn (fun t : ℝ => h (t • u θ) (u θ) (u θ)) (Icc 0 R) :=
        ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := u θ))).clm_apply
          (continuousOn_const (c := u θ))
      exact hh_t.div hn_c fun t ht => (hcn_pos.trans_le (hcn_le t ht)).ne'
    have hF'_c : ∀ θ : ℝ, ContinuousOn (F' θ) (Icc 0 R) := fun θ => by
      have hsc : ContinuousOn (fun t : ℝ => t • u θ) (Icc 0 R) :=
        continuousOn_id.smul continuousOn_const
      have hmaps : MapsTo (fun t : ℝ => t • u θ) (Icc 0 R) (Metric.closedBall 0 R) := fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
          hu_norm θ, mul_one]; exact ht.2
      have hDh_t : ContinuousOn (fun t : ℝ => Dh (t • u θ) (u θ) (u θ) (w θ)) (Icc 0 R) :=
        ((hh.cont_Dh (u θ) (u θ)).comp hsc hmaps).clm_apply (continuousOn_const (c := w θ))
      have hh_t : ContinuousOn (fun t : ℝ => h (t • u θ) (w θ) (u θ)) (Icc 0 R) :=
        ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := w θ))).clm_apply
          (continuousOn_const (c := u θ))
      exact ((continuousOn_id.mul hDh_t).add (continuousOn_const.mul hh_t)).div hn_c
        fun t ht => (hcn_pos.trans_le (hcn_le t ht)).ne'
    have hF'_bd : ∀ θ : ℝ, ∀ t ∈ Icc 0 R, ‖F' θ t‖ ≤ (R * MDh + 2 * Mh) / c_n := fun θ t ht => by
      have ht_ball : t • u θ ∈ Metric.closedBall (0 : E3) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
          hu_norm θ, mul_one]; exact ht.2
      have h1 : |Dh (t • u θ) (u θ) (u θ) (w θ)| ≤ MDh := by
        have hbd := hMDh (t • u θ) ht_ball (u θ) (u θ) (w θ)
        simpa [hu_norm θ, hw_norm θ] using hbd
      have h2 : ‖h (t • u θ) (w θ) (u θ)‖ ≤ Mh := by
        rw [Real.norm_eq_abs]
        simpa [hu_norm θ, hw_norm θ] using hMh (t • u θ) ht_ball (w θ) (u θ)
      have hnt_pos : 0 < n t := hcn_pos.trans_le (hcn_le t ht)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hnt_pos]
      have hnum : |t * Dh (t • u θ) (u θ) (u θ) (w θ) + 2 * h (t • u θ) (w θ) (u θ)| ≤
          R * MDh + 2 * Mh := by
        calc _ ≤ |t * Dh (t • u θ) (u θ) (u θ) (w θ)| + |2 * h (t • u θ) (w θ) (u θ)| :=
              abs_add_le _ _
          _ = t * |Dh (t • u θ) (u θ) (u θ) (w θ)| + 2 * ‖h (t • u θ) (w θ) (u θ)‖ := by
              rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_two, Real.norm_eq_abs]
          _ ≤ R * MDh + 2 * Mh := by gcongr; exact ht.2
      exact div_le_div₀ (by positivity) hnum hcn_pos (hcn_le t ht)
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := (0 : ℝ)) (b := R) (F := F) (F' := F') (bound := fun _ => (R * MDh + 2 * Mh) / c_n)
      (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun θ => by
        rw [uIoc_of_le hR.le]
        exact ((hF_c θ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hF_c φ).intervalIntegrable_of_Icc (μ := volume) hR.le)
      (by rw [uIoc_of_le hR.le]
          exact ((hF'_c φ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (Filter.Eventually.of_forall fun t ht θ _ => by
        rw [uIoc_of_le hR.le] at ht; exact hF'_bd θ t ⟨ht.1.le, ht.2⟩)
      (intervalIntegrable_const (μ := volume))
      (by
        have hae : ∀ᵐ t ∂volume, t ≠ R := by
          rw [ae_iff]; simp only [not_not]; exact measure_singleton R
        filter_upwards [hae] with t ht_ne ht θ _
        rw [uIoc_of_le hR.le] at ht
        have ht_lt : t < R := lt_of_le_of_ne ht.2 ht_ne
        have ht_ball : t • u θ ∈ Metric.ball (0 : E3) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
            hu_norm θ, mul_one]; exact ht_lt
        have ht_cball : t • u θ ∈ Metric.closedBall (0 : E3) R :=
          Metric.ball_subset_closedBall ht_ball
        have hnhds : Metric.closedBall (0 : E3) R ∈ 𝓝 (t • u θ) :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ht_ball) Metric.ball_subset_closedBall
        have hterm : ∀ j l : Fin 3,
            HasDerivAt (fun s : ℝ => inner ℝ (e j) (u s) * inner ℝ (e l) (u s) *
              h (t • u s) (e j) (e l))
              (inner ℝ (e j) (w θ) * inner ℝ (e l) (u θ) * h (t • u θ) (e j) (e l) +
                inner ℝ (e j) (u θ) * inner ℝ (e l) (w θ) * h (t • u θ) (e j) (e l) +
                inner ℝ (e j) (u θ) * inner ℝ (e l) (u θ) *
                  Dh (t • u θ) (e j) (e l) (t • w θ)) θ := fun j l => by
          have hd1 : HasDerivAt (fun s => inner ℝ (e j) (u s)) (inner ℝ (e j) (w θ)) θ :=
            ((hasDerivAt_const θ (e j)).inner ℝ (hu_d θ)).congr_deriv
              (by simp only [inner_zero_left, add_zero])
          have hd2 : HasDerivAt (fun s => inner ℝ (e l) (u s)) (inner ℝ (e l) (w θ)) θ :=
            ((hasDerivAt_const θ (e l)).inner ℝ (hu_d θ)).congr_deriv
              (by simp only [inner_zero_left, add_zero])
          have hd3_raw :=
            ((hh.hasFDeriv_h _ ht_cball (e j) (e l)).hasFDerivAt hnhds).comp_hasDerivAt θ
              ((hu_d θ).const_smul t)
          have hd3 : HasDerivAt (fun s => h (t • u s) (e j) (e l))
              (Dh (t • u θ) (e j) (e l) (t • w θ)) θ := hd3_raw
          exact ((hd1.mul hd2).mul hd3).congr_deriv (by simp only [Pi.mul_apply]; ring)
        have hsum := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
          HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => hterm j l).div_const (n t)
        have hfun : (fun s : ℝ => (∑ j : Fin 3, ∑ l : Fin 3,
            inner ℝ (e j) (u s) * inner ℝ (e l) (u s) * h (t • u s) (e j) (e l)) / n t) =
            fun s => F s t := by
          ext s; dsimp only [F]; rw [← h_basis_expand]
        rw [hfun] at hsum
        refine hsum.congr_deriv ?_
        dsimp only [F']
        congr 1
        simp only [Finset.sum_add_distrib]
        have h1 : ∑ j : Fin 3, ∑ l : Fin 3,
            inner ℝ (e j) (w θ) * inner ℝ (e l) (u θ) * h (t • u θ) (e j) (e l) =
            h (t • u θ) (w θ) (u θ) := (h_basis_expand h (t • u θ) (w θ) (u θ)).symm
        have h2 : ∑ j : Fin 3, ∑ l : Fin 3,
            inner ℝ (e j) (u θ) * inner ℝ (e l) (w θ) * h (t • u θ) (e j) (e l) =
            h (t • u θ) (u θ) (w θ) := (h_basis_expand h (t • u θ) (u θ) (w θ)).symm
        have h3 : ∑ j : Fin 3, ∑ l : Fin 3,
            inner ℝ (e j) (u θ) * inner ℝ (e l) (u θ) * Dh (t • u θ) (e j) (e l) (t • w θ) =
            Dh (t • u θ) (u θ) (u θ) (t • w θ) :=
          (hh.Dh_basis_expand hR ht_cball (u θ) (u θ) (t • w θ)).symm
        rw [h1, h2, h3, map_smul, smul_eq_mul, hh.symm _ ht_cball (u θ) (w θ)]
        ring)
    have hf_d1 := hdiff_int.2.const_mul (-(1 / (2 * n 0)))
    refine hf_d1.congr_deriv ?_
    have hKi_int : ∀ i : Fin 3, IntervalIntegrable (fun t => radialGaugeKi n h Dh i t (u φ))
        volume 0 R := fun i => by
      have hsc : ContinuousOn (fun t : ℝ => t • u φ) (Icc 0 R) :=
        continuousOn_id.smul continuousOn_const
      have hmaps : MapsTo (fun t : ℝ => t • u φ) (Icc 0 R) (Metric.closedBall 0 R) := fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1,
          hu_norm φ, mul_one]; exact ht.2
      let p_i : E3 := EuclideanSpace.single i (1 : ℝ) -
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (u φ) • u φ
      have hDh_t : ContinuousOn (fun t : ℝ => Dh (t • u φ) (u φ) (u φ) p_i) (Icc 0 R) :=
        ((hh.cont_Dh (u φ) (u φ)).comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))
      have hh_t : ContinuousOn (fun t : ℝ => h (t • u φ) p_i (u φ)) (Icc 0 R) :=
        ((hh.cont_h.comp hsc hmaps).clm_apply (continuousOn_const (c := p_i))).clm_apply
          (continuousOn_const (c := u φ))
      have hc1 : ContinuousOn (fun t : ℝ => radialGaugeKi n h Dh i t (u φ)) (Icc 0 R) := by
        have hω_self : ‖u φ‖⁻¹ • u φ = u φ := by rw [hu_norm φ, inv_one, one_smul]
        refine (((continuousOn_id.mul hDh_t).add
          ((continuousOn_const (c := (2 : ℝ))).mul hh_t)).div hn_c
          fun t ht => (hcn_pos.trans_le (hcn_le t ht)).ne').congr fun t _ => ?_
        dsimp only [radialGaugeKi, p_i, Pi.div_apply, Pi.add_apply, Pi.mul_apply, id_eq]
        rw [hω_self]
      exact hc1.intervalIntegrable_of_Icc (μ := volume) hR.le
    have hw_orth : inner ℝ (w φ) (u φ) = 0 := by rw [real_inner_comm]; exact huw_orth φ
    have hp_sum : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (w φ) •
        (EuclideanSpace.single i (1 : ℝ) -
          inner ℝ (EuclideanSpace.single i (1 : ℝ)) (u φ) • u φ) = w φ := by
      rw [orthProj_sum_eq, hw_orth, zero_smul, sub_zero]
    have hsum_F' : ∀ t : ℝ, ∑ i : Fin 3,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (w φ) * radialGaugeKi n h Dh i t (u φ) =
        F' φ t := fun t => by
      have hω_self : ‖u φ‖⁻¹ • u φ = u φ := by rw [hu_norm φ, inv_one, one_smul]
      have h1 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (w φ) *
          Dh (t • u φ) (u φ) (u φ) (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (u φ) • u φ) =
          Dh (t • u φ) (u φ) (u φ) (w φ) := by
        conv_rhs => rw [← hp_sum]
        simp only [map_sum, map_smul, smul_eq_mul]
      have h2 : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (w φ) *
          h (t • u φ) (EuclideanSpace.single i (1 : ℝ) -
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (u φ) • u φ) (u φ) =
          h (t • u φ) (w φ) (u φ) := by
        conv_rhs => rw [← hp_sum]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      have h3 : ∀ i : Fin 3,
          inner ℝ (EuclideanSpace.single i (1 : ℝ)) (w φ) * radialGaugeKi n h Dh i t (u φ) =
          (t / n t) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (w φ) *
            Dh (t • u φ) (u φ) (u φ) (EuclideanSpace.single i (1 : ℝ) -
              inner ℝ (EuclideanSpace.single i (1 : ℝ)) (u φ) • u φ)) +
          (2 / n t) * (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (w φ) *
            h (t • u φ) (EuclideanSpace.single i (1 : ℝ) -
              inner ℝ (EuclideanSpace.single i (1 : ℝ)) (u φ) • u φ) (u φ)) := fun i => by
        dsimp only [radialGaugeKi]; rw [hω_self]; ring
      simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      dsimp only [F']; ring
    dsimp only [g, vlim, radialGaugeOriginLimit]
    rw [inner_sub_left, inner_smul_left, conj_trivial, huw_orth φ, mul_zero, zero_sub,
      inner_smul_left, conj_trivial, sum_inner]
    have hsum_int : ∑ i : Fin 3,
        inner ℝ ((∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t (u φ)) •
          EuclideanSpace.single i (1 : ℝ)) (w φ) =
        ∫ t in (0 : ℝ)..R, F' φ t := by
      have h1 : ∀ i : Fin 3,
          inner ℝ ((∫ t in (0 : ℝ)..R, radialGaugeKi n h Dh i t (u φ)) •
            EuclideanSpace.single i (1 : ℝ)) (w φ) =
          ∫ t in (0 : ℝ)..R, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (w φ) *
            radialGaugeKi n h Dh i t (u φ) := fun i => by
        rw [inner_smul_left, conj_trivial, mul_comm, ← intervalIntegral.integral_const_mul]
      simp_rw [h1]
      rw [← intervalIntegral.integral_finsetSum fun i _ => (hKi_int i).const_mul _]
      exact intervalIntegral.integral_congr fun t _ => hsum_F' t
    rw [hsum_int]; ring
  exact hf_deriv

private lemma radialGauge_origin_great_circle_step2 {n ρ' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hv_d : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      HasFDerivAt (radialGaugePotential n h Dh R) (Dv x) x)
    (hLie : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        h x u w = conformalLieDeriv n (fun r => (r * ρ' r - rho n r) / r ^ 2)
          (radialGaugePotential n h Dh R) Dv x u w)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    let vr0 : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun ω => -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t
    let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => Real.cos θ • u₁ + Real.sin θ • u₂
    let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => (-Real.sin θ) • u₁ + Real.cos θ • u₂
    ∀ φ : ℝ, inner ℝ (radialGaugeOriginLimit n h Dh R (u φ)) (w φ) -
      inner ℝ (radialGaugeOriginLimit n h Dh R (u 0)) (w 0) +
      ∫ θ in (0 : ℝ)..φ, vr0 (u θ) = 0 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let v := radialGaugePotential n h Dh R
  let vlim := radialGaugeOriginLimit n h Dh R
  let vr0 : E3 → ℝ := fun ω => -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t
  let u : ℝ → E3 := fun θ => Real.cos θ • u₁ + Real.sin θ • u₂
  let w : ℝ → E3 := fun θ => (-Real.sin θ) • u₁ + Real.cos θ • u₂
  let f : ℝ → ℝ := fun θ => vr0 (u θ)
  let g : ℝ → ℝ := fun θ => inner ℝ (vlim (u θ)) (w θ)
  obtain ⟨hn0_eq, hn0_pos, c_n, hcn_pos, hcn_le⟩ :=
    herglotz_index_zero_eq_rho_deriv_zero hR hH hρd hρ'pos
  have hn_c := hH.simple.cont
  have hu_norm : ∀ θ : ℝ, ‖u θ‖ = 1 := fun θ => by
    have hsq : ‖u θ‖ ^ 2 = 1 := by
      dsimp only [u]
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq θ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ = 1 := fun θ => by
    have hsq : ‖w θ‖ ^ 2 = 1 := by
      dsimp only [w]
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq θ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hu_d : ∀ θ : ℝ, HasDerivAt u (w θ) θ := fun θ => by
    dsimp only [u, w]
    exact ((Real.hasDerivAt_cos θ).smul_const u₁).add ((Real.hasDerivAt_sin θ).smul_const u₂)
  have hw_d : ∀ θ : ℝ, HasDerivAt w (-(u θ)) θ := fun θ => by
    have h1 :=
      ((Real.hasDerivAt_sin θ).neg.smul_const u₁).add ((Real.hasDerivAt_cos θ).smul_const u₂)
    exact h1.congr_deriv (by dsimp only [u]; module)
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun θ => (hu_d θ).continuousAt
  have hw_cont : Continuous w := continuous_iff_continuousAt.2 fun θ => (hw_d θ).continuousAt
  obtain ⟨Mh, hMh_nn, hMh⟩ := hh.exists_h_bound hR
  have hf_deriv : ∀ φ : ℝ, HasDerivAt f (g φ) φ :=
    radialGauge_origin_great_circle_step1 hR hH hρd hρ'pos hh hu₁ hu₂ hu₁₂
  -- Step 2: Integrated-in-`θ` identity `g φ - g 0 + ∫ θ in 0..φ, f θ = 0` via `r → 0⁺`!
  have hg_int_id : ∀ φ : ℝ, g φ - g 0 + ∫ θ in (0 : ℝ)..φ, f θ = 0 := by
    intro φ
    have hlim_u := radialGauge_origin_uniform_limit hR hH hρd hρ'pos hh
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    rw [zero_add]
    suffices |g φ - g 0 + ∫ θ in (0 : ℝ)..φ, f θ| < ε from this.le
    have hM_vr : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ θ : ℝ, |f θ| ≤ Mv := by
      refine ⟨Mh * R / (2 * n 0 * c_n), by positivity, fun θ => ?_⟩
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => h (t • u θ) (u θ) (u θ) / n t) (a := 0) (b := R) (C := Mh / c_n)
        fun t ht => by
          rw [uIoc_of_le hR.le] at ht
          have ht_ball : t • u θ ∈ Metric.closedBall (0 : E3) R := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
              hu_norm θ, mul_one]; exact ht.2
          have hb : ‖h (t • u θ) (u θ) (u θ)‖ ≤ Mh := by
            rw [Real.norm_eq_abs]
            simpa [hu_norm θ] using hMh (t • u θ) ht_ball (u θ) (u θ)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (hcn_pos.trans_le (hcn_le t ⟨ht.1.le, ht.2⟩))]
          exact div_le_div₀ hMh_nn (by simpa [Real.norm_eq_abs] using hb) hcn_pos
            (hcn_le t ⟨ht.1.le, ht.2⟩)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hR] at h1
      dsimp only [f, vr0]
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * n 0))]
      calc 1 / (2 * n 0) * |∫ t in (0 : ℝ)..R, h (t • u θ) (u θ) (u θ) / n t|
          ≤ 1 / (2 * n 0) * (Mh / c_n * R) := by gcongr
        _ = Mh * R / (2 * n 0 * c_n) := by ring
    obtain ⟨Mv, hMv_nn, hMv⟩ := hM_vr
    let Lφ := |φ| + 1
    have hLφ_pos : 0 < Lφ := by positivity
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := hlim_u (min (ε / (4 * (Lφ + 2))) 1)
      (lt_min (div_pos hε (by positivity)) one_pos)
    have hdiff_c : ContinuousOn (fun r : ℝ => ρ' r - n r) (Icc 0 R) := hρ'c.sub hn_c
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.continuousOn_iff.1 hdiff_c 0 ⟨le_rfl, hR.le⟩
      (ε * c_n / (4 * Lφ * (Mv + 2))) (div_pos (mul_pos hε hcn_pos) (by positivity))
    let r := min (min (min (R / 2) (δ₁ / 2)) (δ₂ / 2))
      (ε * c_n ^ 2 / (2 * Lφ * (Mh + 1)))
    have hr_pos : 0 < r :=
      lt_min (lt_min (lt_min (half_pos hR) (half_pos hδ₁pos)) (half_pos hδ₂pos))
        (div_pos (mul_pos hε (pow_pos hcn_pos 2)) (by positivity))
    have hr_R : r < R :=
      (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans_lt
        (half_lt_self hR)
    have hr_δ₁ : r < δ₁ :=
      (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans_lt
        (half_lt_self hδ₁pos)
    have hr_δ₂ : r < δ₂ :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂pos)
    have hr_Mh : r ≤ ε * c_n ^ 2 / (2 * Lφ * (Mh + 1)) := min_le_right _ _
    have hvr_close : ∀ θ : ℝ, ‖v (r • u θ) - vlim (u θ)‖ < min (ε / (4 * (Lφ + 2))) 1 :=
      fun θ => hδ₁ r ⟨hr_pos, hr_δ₁⟩ (u θ) (hu_norm θ)
    let ψ_r : ℝ → ℝ := fun θ => inner ℝ (v (r • u θ)) (w θ)
    let rhs_r : ℝ → ℝ := fun θ =>
      r / (2 * n r ^ 2) * h (r • u θ) (w θ) (w θ) -
        ((ρ' r - n r) / n r) * inner ℝ (v (r • u θ)) (u θ)
    have hnr_ge : c_n ≤ n r := hcn_le r ⟨hr_pos.le, hr_R.le⟩
    have hnr_pos : 0 < n r := hcn_pos.trans_le hnr_ge
    have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ_r (rhs_r θ - inner ℝ (v (r • u θ)) (u θ)) θ := by
      intro θ
      have hpt : r • u θ ∈ Metric.ball (0 : E3) R \ {0} := by
        have hnr : ‖r • u θ‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm θ, mul_one]
        refine ⟨by rw [Metric.mem_ball, dist_zero_right, hnr]; exact hr_R,
          fun h0 => by rw [Set.mem_singleton_iff] at h0; rw [h0, norm_zero] at hnr; linarith⟩
      have hv_comp : HasDerivAt (fun s => v (r • u s)) (Dv (r • u θ) (r • w θ)) θ := by
        have hfun : (v ∘ (r • u)) = fun s => v (r • u s) := rfl
        rw [← hfun]
        exact (hv_d _ hpt).comp_hasDerivAt θ ((hu_d θ).const_smul r)
      have hin := hv_comp.inner ℝ (hw_d θ)
      refine hin.congr_deriv ?_
      have hlie := hLie (r • u θ) hpt (w θ) (w θ)
      have hnr : ‖r • u θ‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm θ, mul_one]
      have hw_sq : inner ℝ (w θ) (w θ) = 1 := by
        rw [real_inner_self_eq_norm_sq, hw_norm θ, one_pow]
      dsimp only [conformalLieDeriv] at hlie
      rw [hnr, hw_sq, inner_smul_right] at hlie
      rw [map_smul, inner_smul_left, conj_trivial, inner_neg_right]
      dsimp only [rhs_r]
      have hlie2 : 2 * n r ^ 2 * inner ℝ (Dv (r • u θ) (w θ)) (w θ) =
          h (r • u θ) (w θ) (w θ) -
            2 * n r * ((r * ρ' r - rho n r) / r ^ 2) * inner ℝ (v (r • u θ)) (u θ) := by
        have hcancel : r * inner ℝ (v (r • u θ)) (u θ) / r = inner ℝ (v (r • u θ)) (u θ) :=
          mul_div_cancel_left₀ _ hr_pos.ne'
        rw [hcancel] at hlie; linarith
      have hdv : r * inner ℝ (Dv (r • u θ) (w θ)) (w θ) =
          r / (2 * n r ^ 2) * h (r • u θ) (w θ) (w θ) -
            ((ρ' r - n r) / n r) * inner ℝ (v (r • u θ)) (u θ) := by
        have hstep := congrArg (fun z => r / (2 * n r ^ 2) * z) hlie2
        have hL : r / (2 * n r ^ 2) * (2 * n r ^ 2 * inner ℝ (Dv (r • u θ) (w θ)) (w θ)) =
            r * inner ℝ (Dv (r • u θ) (w θ)) (w θ) := by field_simp [hnr_pos.ne']
        rw [hL] at hstep; rw [hstep]
        have hR' : r / (2 * n r ^ 2) *
            (2 * n r * ((r * ρ' r - rho n r) / r ^ 2) * inner ℝ (v (r • u θ)) (u θ)) =
            ((ρ' r - n r) / n r) * inner ℝ (v (r • u θ)) (u θ) := by
          rw [rho]; field_simp [hr_pos.ne', hnr_pos.ne']
        linarith
      linarith
    have hv_u_cont : Continuous (fun θ => v (r • u θ)) := by
      have hpt_all : ∀ θ : ℝ, r • u θ ∈ Metric.ball (0 : E3) R \ {0} := fun θ => by
        have hnr : ‖r • u θ‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm θ, mul_one]
        exact ⟨by rw [Metric.mem_ball, dist_zero_right, hnr]; exact hr_R,
          fun h0 => by rw [Set.mem_singleton_iff] at h0; rw [h0, norm_zero] at hnr; linarith⟩
      have hru_c : Continuous (fun θ : ℝ => r • u θ) := hu_cont.const_smul r
      exact continuous_iff_continuousAt.2 fun θ =>
        ContinuousAt.comp (g := v) (f := fun s => r • u s)
          (hv_d _ (hpt_all θ)).continuousAt hru_c.continuousAt
    have hh_u_cont : Continuous (fun θ => h (r • u θ) (w θ) (w θ)) := by
      have hh_c : Continuous (fun θ => h (r • u θ)) :=
        hh.cont_h.comp_continuous (hu_cont.const_smul r) fun θ => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
            hu_norm θ, mul_one]; exact hr_R.le
      exact (hh_c.clm_apply hw_cont).clm_apply hw_cont
    have hrhs_cont : Continuous rhs_r :=
      (continuous_const.mul hh_u_cont).sub
        (continuous_const.mul (Continuous.inner (𝕜 := ℝ) hv_u_cont hu_cont))
    have hvu_in_cont : Continuous (fun θ => inner ℝ (v (r • u θ)) (u θ)) :=
      Continuous.inner (𝕜 := ℝ) hv_u_cont hu_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hψ_deriv θ)
      ((hrhs_cont.sub hvu_in_cont).intervalIntegrable 0 φ)
    rw [intervalIntegral.integral_sub (hrhs_cont.intervalIntegrable 0 φ)
      (hvu_in_cont.intervalIntegrable 0 φ)] at hftc
    have hft_cont : Continuous f :=
      continuous_iff_continuousAt.2 fun θ => (hf_deriv θ).continuousAt
    have hdiff_id : g φ - g 0 + ∫ θ in (0 : ℝ)..φ, f θ =
        (g φ - ψ_r φ) - (g 0 - ψ_r 0) +
          (∫ θ in (0 : ℝ)..φ, (f θ - inner ℝ (v (r • u θ)) (u θ))) +
          ∫ θ in (0 : ℝ)..φ, rhs_r θ := by
      rw [intervalIntegral.integral_sub (hft_cont.intervalIntegrable 0 φ)
        (hvu_in_cont.intervalIntegrable 0 φ)]
      linarith
    have hε_u : min (ε / (4 * (Lφ + 2))) 1 ≤ ε / (4 * (Lφ + 2)) := min_le_left _ _
    have h1_bd : |g φ - ψ_r φ| < ε / (4 * (Lφ + 2)) := by
      have heq : g φ - ψ_r φ = inner ℝ (vlim (u φ) - v (r • u φ)) (w φ) := by
        dsimp only [g, ψ_r]; rw [inner_sub_left]
      rw [heq]
      calc |inner ℝ (vlim (u φ) - v (r • u φ)) (w φ)|
          ≤ ‖vlim (u φ) - v (r • u φ)‖ * ‖w φ‖ := abs_real_inner_le_norm _ _
        _ = ‖v (r • u φ) - vlim (u φ)‖ := by rw [hw_norm φ, mul_one, norm_sub_rev]
        _ < min (ε / (4 * (Lφ + 2))) 1 := hvr_close φ
        _ ≤ ε / (4 * (Lφ + 2)) := hε_u
    have h2_bd : |g 0 - ψ_r 0| < ε / (4 * (Lφ + 2)) := by
      have heq : g 0 - ψ_r 0 = inner ℝ (vlim (u 0) - v (r • u 0)) (w 0) := by
        dsimp only [g, ψ_r]; rw [inner_sub_left]
      rw [heq]
      calc |inner ℝ (vlim (u 0) - v (r • u 0)) (w 0)|
          ≤ ‖vlim (u 0) - v (r • u 0)‖ * ‖w 0‖ := abs_real_inner_le_norm _ _
        _ = ‖v (r • u 0) - vlim (u 0)‖ := by rw [hw_norm 0, mul_one, norm_sub_rev]
        _ < min (ε / (4 * (Lφ + 2))) 1 := hvr_close 0
        _ ≤ ε / (4 * (Lφ + 2)) := hε_u
    have hf_eq_all : ∀ θ : ℝ, f θ = inner ℝ (vlim (u θ)) (u θ) := fun θ =>
      (inner_radialGaugeOriginLimit_self hR hH hρd hρ'pos hh (hu_norm θ)).symm
    have hfv_min : ∀ θ : ℝ, |f θ - inner ℝ (v (r • u θ)) (u θ)| ≤ min (ε / (4 * (Lφ + 2))) 1 :=
      fun θ => by
        rw [hf_eq_all θ, ← inner_sub_left]
        calc |inner ℝ (vlim (u θ) - v (r • u θ)) (u θ)|
            ≤ ‖vlim (u θ) - v (r • u θ)‖ * ‖u θ‖ := abs_real_inner_le_norm _ _
          _ = ‖v (r • u θ) - vlim (u θ)‖ := by rw [hu_norm θ, mul_one, norm_sub_rev]
          _ ≤ min (ε / (4 * (Lφ + 2))) 1 := (hvr_close θ).le
    have hfv_pt : ∀ θ : ℝ, |f θ - inner ℝ (v (r • u θ)) (u θ)| ≤ ε / (4 * (Lφ + 2)) := fun θ =>
      (hfv_min θ).trans hε_u
    have h3_bd : |∫ θ in (0 : ℝ)..φ, (f θ - inner ℝ (v (r • u θ)) (u θ))| ≤
        |φ| * (ε / (4 * (Lφ + 2))) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun θ => f θ - inner ℝ (v (r • u θ)) (u θ)) (a := 0) (b := φ)
        (C := ε / (4 * (Lφ + 2))) fun θ _ => by
          simpa [Real.norm_eq_abs] using hfv_pt θ
      rw [Real.norm_eq_abs, sub_zero] at h1; linarith
    have hrhs_pt : ∀ θ : ℝ, |rhs_r θ| ≤ ε / (2 * Lφ) := fun θ => by
      have hpt_ball : r • u θ ∈ Metric.closedBall (0 : E3) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
          hu_norm θ, mul_one]; exact hr_R.le
      have hh_bd : |h (r • u θ) (w θ) (w θ)| ≤ Mh := by
        simpa [hw_norm θ] using hMh (r • u θ) hpt_ball (w θ) (w θ)
      have hvu_bd : |inner ℝ (v (r • u θ)) (u θ)| ≤ Mv + 1 := by
        have h1 : |f θ - inner ℝ (v (r • u θ)) (u θ)| ≤ 1 :=
          (hfv_min θ).trans (min_le_right _ _)
        have h2 := hMv θ
        have hrev : |inner ℝ (v (r • u θ)) (u θ) - f θ| ≤ 1 := by
          rwa [abs_sub_comm]
        linarith [abs_sub_abs_le_abs_sub (inner ℝ (v (r • u θ)) (u θ)) (f θ)]
      have hρ_diff : |ρ' r - n r| < ε * c_n / (4 * Lφ * (Mv + 2)) := by
        have hdr : dist r 0 < δ₂ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
        have hlt := hδ₂ r ⟨hr_pos.le, hr_R.le⟩ hdr
        simpa [Real.dist_eq, hn0_eq, sub_self] using hlt
      have ht1 : |r / (2 * n r ^ 2) * h (r • u θ) (w θ) (w θ)| ≤ ε / (4 * Lφ) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r / (2 * n r ^ 2))]
        have hsq : c_n ^ 2 ≤ n r ^ 2 := by nlinarith
        have hdiv : r / (2 * n r ^ 2) ≤ r / (2 * c_n ^ 2) :=
          div_le_div_of_nonneg_left hr_pos.le (by positivity) (by nlinarith)
        calc r / (2 * n r ^ 2) * |h (r • u θ) (w θ) (w θ)|
            ≤ (r / (2 * c_n ^ 2)) * (Mh + 1) :=
              mul_le_mul hdiv (by linarith) (abs_nonneg _) (by positivity)
          _ ≤ ((ε * c_n ^ 2 / (2 * Lφ * (Mh + 1))) / (2 * c_n ^ 2)) * (Mh + 1) := by
              gcongr
          _ = ε / (4 * Lφ) := by
              field_simp [hcn_pos.ne', hLφ_pos.ne', (by positivity : (0 : ℝ) < Mh + 1).ne']; ring
      have ht2 : |((ρ' r - n r) / n r) * inner ℝ (v (r • u θ)) (u θ)| ≤ ε / (4 * Lφ) := by
        rw [abs_mul, abs_div, abs_of_pos hnr_pos]
        have hdiv : |ρ' r - n r| / n r ≤ |ρ' r - n r| / c_n :=
          div_le_div_of_nonneg_left (abs_nonneg _) hcn_pos hnr_ge
        calc |ρ' r - n r| / n r * |inner ℝ (v (r • u θ)) (u θ)|
            ≤ (|ρ' r - n r| / c_n) * (Mv + 2) :=
              mul_le_mul hdiv (by linarith) (abs_nonneg _) (by positivity)
          _ ≤ ((ε * c_n / (4 * Lφ * (Mv + 2))) / c_n) * (Mv + 2) := by
              gcongr
          _ = ε / (4 * Lφ) := by
              field_simp [hcn_pos.ne', hLφ_pos.ne', (by positivity : (0 : ℝ) < Mv + 2).ne']
      dsimp only [rhs_r]
      calc |r / (2 * n r ^ 2) * h (r • u θ) (w θ) (w θ) -
              ((ρ' r - n r) / n r) * inner ℝ (v (r • u θ)) (u θ)|
          ≤ |r / (2 * n r ^ 2) * h (r • u θ) (w θ) (w θ)| +
            |((ρ' r - n r) / n r) * inner ℝ (v (r • u θ)) (u θ)| := abs_sub _ _
        _ ≤ ε / (4 * Lφ) + ε / (4 * Lφ) := add_le_add ht1 ht2
        _ = ε / (2 * Lφ) := by field_simp [hLφ_pos.ne']; ring
    have h4_bd : |∫ θ in (0 : ℝ)..φ, rhs_r θ| ≤ |φ| * (ε / (2 * Lφ)) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := rhs_r) (a := 0) (b := φ) (C := ε / (2 * Lφ)) fun θ _ => by
          simpa [Real.norm_eq_abs] using hrhs_pt θ
      rw [Real.norm_eq_abs, sub_zero] at h1; linarith
    have hcomb1 : |g φ - ψ_r φ| + |g 0 - ψ_r 0| + |φ| * (ε / (4 * (Lφ + 2))) < ε / 4 := by
      have hstep : |g φ - ψ_r φ| + |g 0 - ψ_r 0| + |φ| * (ε / (4 * (Lφ + 2))) <
          (Lφ + 2) * (ε / (4 * (Lφ + 2))) := by
        have hc_pos : 0 < ε / (4 * (Lφ + 2)) := div_pos hε (by positivity)
        have hφ_le : |φ| ≤ Lφ := by dsimp only [Lφ]; linarith
        have h3 : |φ| * (ε / (4 * (Lφ + 2))) ≤ Lφ * (ε / (4 * (Lφ + 2))) :=
          mul_le_mul_of_nonneg_right hφ_le hc_pos.le
        linarith [h1_bd, h2_bd, h3]
      have heq : (Lφ + 2) * (ε / (4 * (Lφ + 2))) = ε / 4 := by
        field_simp [(by positivity : (0 : ℝ) < Lφ + 2).ne']
      linarith
    have hcomb2 : |φ| * (ε / (2 * Lφ)) < ε / 2 := by
      have h1 : |φ| < Lφ := by dsimp only [Lφ]; linarith
      calc |φ| * (ε / (2 * Lφ)) < Lφ * (ε / (2 * Lφ)) :=
            mul_lt_mul_of_pos_right h1 (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp [hLφ_pos.ne']
    rw [hdiff_id]
    calc |(g φ - ψ_r φ) - (g 0 - ψ_r 0) +
            (∫ θ in (0 : ℝ)..φ, (f θ - inner ℝ (v (r • u θ)) (u θ))) +
            ∫ θ in (0 : ℝ)..φ, rhs_r θ|
        ≤ |(g φ - ψ_r φ) - (g 0 - ψ_r 0) +
            ∫ θ in (0 : ℝ)..φ, (f θ - inner ℝ (v (r • u θ)) (u θ))| +
          |∫ θ in (0 : ℝ)..φ, rhs_r θ| := abs_add_le _ _
      _ ≤ (|(g φ - ψ_r φ) - (g 0 - ψ_r 0)| +
            |∫ θ in (0 : ℝ)..φ, (f θ - inner ℝ (v (r • u θ)) (u θ))|) +
          |∫ θ in (0 : ℝ)..φ, rhs_r θ| := by gcongr; exact abs_add_le _ _
      _ ≤ ((|g φ - ψ_r φ| + |g 0 - ψ_r 0|) +
            |∫ θ in (0 : ℝ)..φ, (f θ - inner ℝ (v (r • u θ)) (u θ))|) +
          |∫ θ in (0 : ℝ)..φ, rhs_r θ| := by
            have := abs_sub (g φ - ψ_r φ) (g 0 - ψ_r 0); linarith
      _ < ε / 4 + ε / 2 := by linarith [h3_bd, h4_bd, hcomb1, hcomb2]
      _ < ε := by linarith
  exact hg_int_id

private lemma radialGauge_origin_great_circle_ode {n ρ' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hv_d : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      HasFDerivAt (radialGaugePotential n h Dh R) (Dv x) x)
    (hLie : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        h x u w = conformalLieDeriv n (fun r => (r * ρ' r - rho n r) / r ^ 2)
          (radialGaugePotential n h Dh R) Dv x u w)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    let vr0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun ω =>
      -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t
    inner ℝ (radialGaugeOriginLimit n h Dh R u₁) u₂ = vr0 u₂ ∧
      ∀ φ : ℝ, vr0 (Real.cos φ • u₁ + Real.sin φ • u₂) =
        vr0 u₁ * Real.cos φ + vr0 u₂ * Real.sin φ := by
  dsimp only
  let E3 := EuclideanSpace ℝ (Fin 3)
  let vlim := radialGaugeOriginLimit n h Dh R
  let vr0 : E3 → ℝ := fun ω => -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t
  let u : ℝ → E3 := fun θ => Real.cos θ • u₁ + Real.sin θ • u₂
  let w : ℝ → E3 := fun θ => (-Real.sin θ) • u₁ + Real.cos θ • u₂
  let f : ℝ → ℝ := fun θ => vr0 (u θ)
  let g : ℝ → ℝ := fun θ => inner ℝ (vlim (u θ)) (w θ)
  have hf_deriv : ∀ φ : ℝ, HasDerivAt f (g φ) φ :=
    radialGauge_origin_great_circle_step1 hR hH hρd hρ'pos hh hu₁ hu₂ hu₁₂
  have hg_int_id : ∀ φ : ℝ, g φ - g 0 + ∫ θ in (0 : ℝ)..φ, f θ = 0 :=
    radialGauge_origin_great_circle_step2 hR hH hρd hρ'c hρ'pos hh hv_d hLie hu₁ hu₂ hu₁₂
  -- Step 3: Differentiate `g φ = g 0 - ∫₀^φ f θ` and apply `harmonic_oscillator_eq_cos_sin`!
  have hg_deriv : ∀ φ : ℝ, HasDerivAt g (-f φ) φ := by
    intro φ
    have hf_cont : Continuous f :=
      continuous_iff_continuousAt.2 fun θ => (hf_deriv θ).continuousAt
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 φ)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 φ)) hf_cont.continuousAt
    exact (h1.const_sub (g 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by linarith [hg_int_id x])
  have hosc := harmonic_oscillator_eq_cos_sin hf_deriv hg_deriv
  have hu0 : u 0 = u₁ := by
    dsimp only [u]; rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hw0 : w 0 = u₂ := by
    dsimp only [w]; rw [Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, one_smul, zero_add]
  have hg0_eq : g 0 = vr0 u₂ := by
    have hpi2 := hosc (π / 2)
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add] at hpi2
    have hu_pi2 : u (π / 2) = u₂ := by
      dsimp only [u]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
    dsimp only [f] at hpi2; rw [hu_pi2] at hpi2; exact hpi2.symm
  refine ⟨?_, ?_⟩
  · dsimp only [g] at hg0_eq; rwa [hu0, hw0] at hg0_eq
  · intro φ
    have h1 := hosc φ
    dsimp only [f] at h1
    rw [hu0, hg0_eq] at h1
    exact h1

private lemma exists_angle_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha_ge : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha_le : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb_sq : b ^ 2 = 1 - a ^ 2 := by linarith
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha_ge ha_le, ?_⟩
    rw [Real.sin_arccos, ← hb_sq, Real.sqrt_sq hb]
  · push Not at hb
    refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos ha_ge ha_le]
    · rw [Real.sin_neg, Real.sin_arccos, ← hb_sq, ← neg_sq b, Real.sqrt_sq (by linarith), neg_neg]

private lemma radialGauge_origin_continuous_ext {n ρ' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hv_d : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      HasFDerivAt (radialGaugePotential n h Dh R) (Dv x) x)
    (hLie : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        h x u w = conformalLieDeriv n (fun r => (r * ρ' r - rho n r) / r ^ 2)
          (radialGaugePotential n h Dh R) Dv x u w) :
    ∃ v₀ : EuclideanSpace ℝ (Fin 3),
      Filter.Tendsto (radialGaugePotential n h Dh R)
        (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}] 0) (𝓝 v₀) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ)
  let vr0 : E3 → ℝ := fun ω => -(1 / (2 * n 0)) * ∫ t in (0 : ℝ)..R, h (t • ω) ω ω / n t
  let v₀ : E3 := ∑ i : Fin 3, vr0 (e i) • e i
  have he_norm : ∀ i : Fin 3, ‖e i‖ = 1 := fun i => by
    dsimp only [e]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  have he_orth : ∀ i j : Fin 3, i ≠ j → inner ℝ (e i) (e j) = 0 := fun i j hij => by
    dsimp only [e]; rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single]
    simp [hij.symm]
  have hv₀_inner : ∀ ω : E3,
      inner ℝ v₀ ω =
        vr0 (e 0) * inner ℝ (e 0) ω + vr0 (e 1) * inner ℝ (e 1) ω +
        vr0 (e 2) * inner ℝ (e 2) ω := fun ω => by
    dsimp only [v₀]
    rw [sum_inner, Fin.sum_univ_three]
    simp only [inner_smul_left, conj_trivial]
  have hvr0_lin : ∀ ω : E3, ‖ω‖ = 1 → vr0 ω = inner ℝ v₀ ω := by
    intro ω hω
    let x₀ := inner ℝ (e 0) ω
    let x₁ := inner ℝ (e 1) ω
    let x₂ := inner ℝ (e 2) ω
    have hω_exp : ω = x₀ • e 0 + x₁ • e 1 + x₂ • e 2 := by
      have h := (euclideanSpace_sum_single ω).symm
      rw [Fin.sum_univ_three] at h
      exact h
    have hsq_sum : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1 := by
      have h1 : inner ℝ ω ω = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
      have h2 : inner ℝ ω ω = ∑ i : Fin 3, (inner ℝ (e i) ω) ^ 2 := by
        have hstep : inner ℝ ω ω =
            inner ℝ (∑ i : Fin 3, inner ℝ (e i) ω • e i) ω :=
          congrArg (fun z => inner ℝ z ω) (euclideanSpace_sum_single ω).symm
        rw [hstep, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, conj_trivial, sq]
      rw [Fin.sum_univ_three] at h2
      linarith
    rw [hv₀_inner ω]
    by_cases hρ0 : x₀ ^ 2 + x₁ ^ 2 = 0
    · have hx0 : x₀ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg x₁]
      have hx1 : x₁ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg x₁]
      have hx2_sq : x₂ ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.1 hx2_sq with hx2 | hx2
      · have hω2 : ω = e 2 := by rw [hω_exp, hx0, hx1, hx2]; simp
        dsimp only [x₀, x₁, x₂] at hx0 hx1 hx2
        rw [hx0, hx1, hx2, hω2]; ring
      · have hω2 : ω = -(e 2) := by rw [hω_exp, hx0, hx1, hx2]; simp
        have hode := (radialGauge_origin_great_circle_ode hR hH hρd hρ'c hρ'pos hh hv_d hLie
          (he_norm 2) (he_norm 0) (he_orth 2 0 (by decide))).2 π
        rw [Real.cos_pi, Real.sin_pi] at hode
        have hneg : (-1 : ℝ) • e 2 + (0 : ℝ) • e 0 = -(e 2) := by simp
        rw [hneg] at hode
        change vr0 (-(e 2)) = vr0 (e 2) * (-1) + vr0 (e 0) * 0 at hode
        dsimp only [x₀, x₁, x₂] at hx0 hx1 hx2
        rw [hx0, hx1, hx2, hω2, hode]; ring
    · have hρ2_pos : 0 < x₀ ^ 2 + x₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hρ0)
      let ρ := √(x₀ ^ 2 + x₁ ^ 2)
      have hρ_pos : 0 < ρ := sqrt_pos.2 hρ2_pos
      have hρ_sq : ρ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := Real.sq_sqrt hρ2_pos.le
      have hab1 : (x₀ / ρ) ^ 2 + (x₁ / ρ) ^ 2 = 1 := by
        field_simp [hρ_pos.ne']; linarith
      obtain ⟨α, hcosα, hsinα⟩ := exists_angle_of_sq_add_sq_eq_one hab1
      let e_xy : E3 := Real.cos α • e 0 + Real.sin α • e 1
      have hxy_norm : ‖e_xy‖ = 1 := by
        have hsq : ‖e_xy‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
            he_norm 0, he_norm 1, he_orth 0 1 (by decide), Real.norm_eq_abs, Real.norm_eq_abs]
          simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
          linarith [Real.sin_sq_add_cos_sq α]
        exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
      have hxy_orth : inner ℝ e_xy (e 2) = 0 := by
        dsimp only [e_xy]
        rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          he_orth 0 2 (by decide), he_orth 1 2 (by decide), mul_zero, mul_zero, add_zero]
      have hode1 := (radialGauge_origin_great_circle_ode hR hH hρd hρ'c hρ'pos hh hv_d hLie
        (he_norm 0) (he_norm 1) (he_orth 0 1 (by decide))).2 α
      have hvr_xy : vr0 e_xy = vr0 (e 0) * (x₀ / ρ) + vr0 (e 1) * (x₁ / ρ) := by
        change vr0 (Real.cos α • e 0 + Real.sin α • e 1) =
          vr0 (e 0) * Real.cos α + vr0 (e 1) * Real.sin α at hode1
        dsimp only [e_xy]; rw [hode1, hcosα, hsinα]
      have hab2 : ρ ^ 2 + x₂ ^ 2 = 1 := by linarith
      obtain ⟨β, hcosβ, hsinβ⟩ := exists_angle_of_sq_add_sq_eq_one hab2
      have hω_eq : Real.cos β • e_xy + Real.sin β • e 2 = ω := by
        calc Real.cos β • e_xy + Real.sin β • e 2
            = ρ • ((x₀ / ρ) • e 0 + (x₁ / ρ) • e 1) + x₂ • e 2 := by
              dsimp only [e_xy]; rw [hcosβ, hsinβ, hcosα, hsinα]
          _ = x₀ • e 0 + x₁ • e 1 + x₂ • e 2 := by
              rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ hρ_pos.ne', mul_div_cancel₀ _ hρ_pos.ne']
          _ = ω := hω_exp.symm
      have hode2 := (radialGauge_origin_great_circle_ode hR hH hρd hρ'c hρ'pos hh hv_d hLie
        hxy_norm (he_norm 2) hxy_orth).2 β
      change vr0 (Real.cos β • e_xy + Real.sin β • e 2) =
        vr0 e_xy * Real.cos β + vr0 (e 2) * Real.sin β at hode2
      rw [hω_eq, hcosβ, hsinβ, hvr_xy] at hode2
      rw [hode2]
      dsimp only [x₀, x₁, x₂]
      field_simp [hρ_pos.ne']
  -- Deduce `radialGaugeOriginLimit n h Dh R ω = v₀` for all unit `ω`!
  have hvlim_eq : ∀ ω : E3, ‖ω‖ = 1 → radialGaugeOriginLimit n h Dh R ω = v₀ := by
    intro ω hω
    have hω_sq : inner ℝ ω ω = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
    have hinner_eq : ∀ z : E3, inner ℝ (radialGaugeOriginLimit n h Dh R ω) z = inner ℝ v₀ z := by
      intro z
      let c := inner ℝ z ω
      let w := z - c • ω
      have hw_orth : inner ℝ ω w = 0 := by
        dsimp only [w, c]
        rw [inner_sub_right, inner_smul_right, hω_sq, real_inner_comm, mul_one, sub_self]
      have hz_eq : z = c • ω + w := by dsimp only [w]; abel
      have hself : inner ℝ (radialGaugeOriginLimit n h Dh R ω) ω = inner ℝ v₀ ω := by
        rw [inner_radialGaugeOriginLimit_self hR hH hρd hρ'pos hh hω, ← hvr0_lin ω hω]
      have horth : inner ℝ (radialGaugeOriginLimit n h Dh R ω) w = inner ℝ v₀ w := by
        by_cases hw0 : w = 0
        · rw [hw0, inner_zero_right, inner_zero_right]
        · have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
          let u₂ := ‖w‖⁻¹ • w
          have hu₂ : ‖u₂‖ = 1 := unitDir_norm hw0
          have hu₁₂ : inner ℝ ω u₂ = 0 := by
            dsimp only [u₂]; rw [inner_smul_right, hw_orth, mul_zero]
          have hode := (radialGauge_origin_great_circle_ode hR hH hρd hρ'c hρ'pos hh hv_d hLie
            hω hu₂ hu₁₂).1
          have hw_repr : w = ‖w‖ • u₂ := by
            dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]
          calc inner ℝ (radialGaugeOriginLimit n h Dh R ω) w
              = inner ℝ (radialGaugeOriginLimit n h Dh R ω) (‖w‖ • u₂) :=
                congrArg (inner ℝ (radialGaugeOriginLimit n h Dh R ω)) hw_repr
            _ = ‖w‖ * inner ℝ (radialGaugeOriginLimit n h Dh R ω) u₂ := inner_smul_right _ _ _
            _ = ‖w‖ * vr0 u₂ := by rw [hode]
            _ = ‖w‖ * inner ℝ v₀ u₂ := by rw [hvr0_lin u₂ hu₂]
            _ = inner ℝ v₀ (‖w‖ • u₂) := (inner_smul_right _ _ _).symm
            _ = inner ℝ v₀ w := congrArg (inner ℝ v₀) hw_repr.symm
      rw [hz_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        hself, horth]
    have hdiff0 : inner ℝ (radialGaugeOriginLimit n h Dh R ω - v₀)
        (radialGaugeOriginLimit n h Dh R ω - v₀) = 0 := by
      rw [inner_sub_left, hinner_eq, sub_self]
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hdiff0
    exact hdiff0
  -- Conclude `Tendsto` at `0` within `Metric.closedBall 0 R \ {0}` from uniform radial limit!
  refine ⟨v₀, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδpos, hδ⟩ := radialGauge_origin_uniform_limit hR hH hρd hρ'pos hh ε hε
  refine mem_nhdsWithin.2 ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδpos, ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := hx.2.2
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hnx_lt : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  let ω := ‖x‖⁻¹ • x
  have hω : ‖ω‖ = 1 := unitDir_norm hx0
  have hx_eq : ‖x‖ • ω = x := by
    dsimp only [ω]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
  have hlt := hδ ‖x‖ ⟨hnx_pos, hnx_lt⟩ ω hω
  rw [hx_eq, hvlim_eq ω hω] at hlt
  simpa [dist_eq_norm] using hlt

/-! ## Section 5c: Headline 3D Curved-Metric Symmetric 2-Tensor Rigidity & Concrete Witness -/

omit [CompleteSpace V] in
private lemma continuousOn_conformalLieDerivCLM {n n' : ℝ → ℝ} {s : Set V}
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

private lemma sym2TensorXRayIntegral_intervalIntegrable {n : ℝ → ℝ} {R r₀ : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)}
    {T : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hr₀ : 0 < r₀)
    (hn_c : ContinuousOn n (Icc 0 R)) (hH : IsC2SimpleHerglotzRadial n R)
    (hT_c : ContinuousOn T (Metric.closedBall 0 R \ {0}))
    (c : AdmissibleRadialCurve R x y) (hmin_r : ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) :
    IntervalIntegrable
      (fun t => T (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖)) volume 0 1 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ {0}) := fun t ht =>
    ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      fun h0 => by have := hmin_r t ht; rw [h0, norm_zero] at this; linarith⟩
  have hnum_c : ContinuousOn (fun t => T (c.γ t) (c.γ' t) (c.γ' t)) (Icc 0 1) :=
    ((hT_c.comp hγ_c hγ_maps).clm_apply c.cont_deriv).clm_apply c.cont_deriv
  have hden_c : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
    (hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩).mul c.cont_deriv.norm
  have hmeas : AEStronglyMeasurable
      (fun t => T (c.γ t) (c.γ' t) (c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖))
      (volume.restrict (Ioc 0 1)) :=
    (((hnum_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).div
      ((hden_c.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).aestronglyMeasurable
  have hT_bd : ∃ MT : ℝ, 0 ≤ MT ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u w : EuclideanSpace ℝ (Fin 3),
        |T (c.γ t) u w| ≤ MT * ‖u‖ * ‖w‖ := by
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i (1 : ℝ)
    have hcomp : ∀ j l : Fin 3, ∃ M : ℝ, 0 ≤ M ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |T (c.γ t) (e j) (e l)| ≤ M := fun j l => by
      have hc : ContinuousOn (fun t => T (c.γ t) (e j) (e l)) (Icc 0 1) :=
        ((hT_c.comp hγ_c hγ_maps).clm_apply (continuousOn_const (c := e j))).clm_apply
          (continuousOn_const (c := e l))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact ⟨max M 0, le_max_right _ _, fun t ht =>
        le_trans (by simpa [Real.norm_eq_abs] using hM t ht) (le_max_left _ _)⟩
    choose M hM_nn hM using hcomp
    refine ⟨∑ j : Fin 3, ∑ l : Fin 3, M j l,
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hM_nn j l, fun t ht u w => ?_⟩
    rw [h_basis_expand T (c.γ t) u w]
    have h1 := Finset.abs_sum_le_sum_abs
      (fun j : Fin 3 => ∑ l : Fin 3,
        inner ℝ (e j) u * inner ℝ (e l) w * T (c.γ t) (e j) (e l)) Finset.univ
    have h2 : ∑ j : Fin 3, |∑ l : Fin 3,
          inner ℝ (e j) u * inner ℝ (e l) w * T (c.γ t) (e j) (e l)| ≤
        ∑ j : Fin 3, ∑ l : Fin 3, M j l * ‖u‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun l _ => ?_
      have hej : ‖e j‖ = 1 := by
        dsimp only [e]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
      have hel : ‖e l‖ = 1 := by
        dsimp only [e]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
      have hiu : |inner ℝ (e j) u| ≤ ‖u‖ := by
        simpa [hej] using abs_real_inner_le_norm (e j) u
      have hiw : |inner ℝ (e l) w| ≤ ‖w‖ := by
        simpa [hel] using abs_real_inner_le_norm (e l) w
      rw [abs_mul, abs_mul]
      calc |inner ℝ (e j) u| * |inner ℝ (e l) w| * |T (c.γ t) (e j) (e l)|
          ≤ ‖u‖ * ‖w‖ * M j l :=
            mul_le_mul (mul_le_mul hiu hiw (abs_nonneg _) (norm_nonneg _)) (hM j l t ht)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = M j l * ‖u‖ * ‖w‖ := by ring
    refine h1.trans (h2.trans_eq ?_)
    simp_rw [← Finset.sum_mul]
  obtain ⟨MT, hMT_nn, hMT⟩ := hT_bd
  obtain ⟨Mγ', hMγ'⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cont_deriv.norm
  have hMγ'_nn : 0 ≤ Mγ' := (norm_nonneg _).trans (hMγ' 0 ⟨le_rfl, zero_le_one⟩)
  have hn_pos := herglotz_index_pos_on_Ioc hR hH
  have hr₀_le : r₀ ≤ R :=
    (hmin_r 0 ⟨le_rfl, zero_le_one⟩).trans (c.in_ball 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨u₀, hu₀, hmin_n⟩ :=
    isCompact_Icc.exists_isMinOn ⟨r₀, ⟨le_rfl, hr₀_le⟩⟩ (hn_c.mono (Icc_subset_Icc_left hr₀.le))
  have hcn_pos : 0 < n u₀ := hn_pos u₀ ⟨hr₀.trans_le hu₀.1, hu₀.2⟩
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
  refine Integrable.mono' (integrableOn_const (C := MT * Mγ' / n u₀)
    (hs := measure_Ioc_lt_top.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  by_cases h0 : c.γ' t = 0
  · simp only [h0, map_zero, norm_zero, mul_zero, div_zero]
    positivity
  · have hng : 0 < ‖c.γ' t‖ := norm_pos_iff.2 h0
    have hnt : n u₀ ≤ n ‖c.γ t‖ := hmin_n ⟨hmin_r t htI, c.in_ball t htI⟩
    have hnt_pos : 0 < n ‖c.γ t‖ := hcn_pos.trans_le hnt
    have hnum_bd : |T (c.γ t) (c.γ' t) (c.γ' t)| ≤ MT * ‖c.γ' t‖ * ‖c.γ' t‖ :=
      hMT t htI (c.γ' t) (c.γ' t)
    have hγ'_le : ‖c.γ' t‖ ≤ Mγ' := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMγ' t htI
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hnt_pos hng)]
    calc |T (c.γ t) (c.γ' t) (c.γ' t)| / (n ‖c.γ t‖ * ‖c.γ' t‖)
        ≤ (MT * ‖c.γ' t‖ * ‖c.γ' t‖) / (n u₀ * ‖c.γ' t‖) :=
          div_le_div₀ (by positivity) hnum_bd (mul_pos hcn_pos hng)
            (mul_le_mul_of_nonneg_right hnt hng.le)
      _ = MT * ‖c.γ' t‖ / n u₀ := by field_simp [hng.ne', hcn_pos.ne']
      _ ≤ MT * Mγ' / n u₀ := by gcongr

private lemma sym2Tensor_rem_tan_eq_zero {n ρ' : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hh_c : ContinuousOn h (Metric.closedBall 0 R))
    (hv_c : ContinuousOn v (Metric.closedBall 0 R \ {0}))
    (hDv_c : ContinuousOn Dv (Metric.closedBall 0 R \ {0}))
    (hv_d : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x)
    (hv_bdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0)
    (hLie_c : ContinuousOn
      (conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv)
      (Metric.closedBall 0 R \ {0}))
    (hrem_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ u w, (h x - conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv x) u w =
        (h x - conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv x) w u)
    (hrem_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      ∀ w, (h x - conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv x) x w = 0)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        sym2TensorXRayIntegral n h c.γ c.γ' = 0)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0})
    (w : EuclideanSpace ℝ (Fin 3)) (hxw : inner ℝ x w = 0) :
    (h x - conformalLieDerivCLM n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv x) w w = 0 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  let h_rem : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun y => h y - conformalLieDerivCLM n n' v Dv y
  have hn_c := hH.simple.cont
  have hanti := hH.simple.angle_strictAnti.antitoneOn
  have : ContinuousAdd (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ)).toContinuousAdd
  have : ContinuousNeg (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    (inferInstance : IsTopologicalAddGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ)).toContinuousNeg
  have hrem_c : ContinuousOn h_rem (Metric.closedBall 0 R \ {0}) :=
    ((hh_c.mono (fun (_ : E3) (hy : _ ∈ Metric.closedBall (0 : E3) R \ {0}) => hy.1)).add
      hLie_c.neg).congr fun y _ => by
        change h y - conformalLieDerivCLM n n' v Dv y =
          h y + -(conformalLieDerivCLM n n' v Dv y)
        exact sub_eq_add_neg (h y) (conformalLieDerivCLM n n' v Dv y)
  by_cases hw0 : w = 0
  · rw [hw0, map_zero]
  · have hx0 : x ≠ 0 := hx.2
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hnw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    let e₁ : E3 := ‖x‖⁻¹ • x
    let e₂ : E3 := ‖w‖⁻¹ • w
    have he₁ : ‖e₁‖ = 1 := unitDir_norm hx0
    have he₂ : ‖e₂‖ = 1 := unitDir_norm hw0
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by
      dsimp only [e₁, e₂]
      rw [inner_smul_left, inner_smul_right, conj_trivial, hxw, mul_zero, mul_zero]
    have hplane := sym2Tensor_radial_gauge_plane_eq_zero hR hH he₁ he₂ he₁₂ hrem_c
      (fun p hp hπ φ₀ => by
        dsimp only
        let u₁ : E3 := Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂
        let u₂ : E3 := (-Real.sin φ₀) • e₁ + Real.cos φ₀ • e₂
        have hrot_on : ∀ (v₁ v₂ : E3), ‖v₁‖ = 1 → ‖v₂‖ = 1 → inner ℝ v₁ v₂ = 0 →
            ‖Real.cos φ₀ • v₁ + Real.sin φ₀ • v₂‖ = 1 ∧
            ‖(-Real.sin φ₀) • v₁ + Real.cos φ₀ • v₂‖ = 1 ∧
            inner ℝ (Real.cos φ₀ • v₁ + Real.sin φ₀ • v₂)
              ((-Real.sin φ₀) • v₁ + Real.cos φ₀ • v₂) = 0 := fun v₁ v₂ hv₁ hv₂ hv₁₂ => by
          refine ⟨?_, ?_, ?_⟩
          · have hsq : ‖Real.cos φ₀ • v₁ + Real.sin φ₀ • v₂‖ ^ 2 = 1 := by
              rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
                hv₁, hv₂, hv₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
              simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
              linarith [Real.sin_sq_add_cos_sq φ₀]
            exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
          · have hsq : ‖(-Real.sin φ₀) • v₁ + Real.cos φ₀ • v₂‖ ^ 2 = 1 := by
              rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
                hv₁, hv₂, hv₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
              simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
              linarith [Real.sin_sq_add_cos_sq φ₀]
            exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
          · have hv₂₁ : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, hv₁₂]
            rw [inner_add_left, inner_add_right, inner_add_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv₁, hv₂, hv₁₂, hv₂₁]
            simp only [conj_trivial]; ring
        obtain ⟨hu₁, hu₂, hu₁₂⟩ := hrot_on e₁ e₂ he₁ he₂ he₁₂
        obtain ⟨hrp, -, -, -, -, -⟩ :=
          smooth_herglotz_integrability hR hn_c hρd hρ'c hρ'pos hp
        obtain ⟨c, hmin, hrp_le, -, hgauge_c, hrad_eval⟩ :=
          exists_minimizing_clairaut_sym2Tensor hR hn_c hρd hρ'c hρ'pos hanti hp hπ hu₁ hu₂ hu₁₂
        let r₀ := turn n R p / 2
        have hr₀_pos : 0 < r₀ := half_pos hrp.1
        have hr₀_lt : r₀ < turn n R p := half_lt_self hrp.1
        have hann_sub : Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ ⊆
            Metric.closedBall (0 : E3) R \ {0} := fun y hy =>
          ⟨hy.1, fun h0 => hy.2 (by rw [h0]; exact Metric.mem_ball_self hr₀_pos)⟩
        have hann_open_sub : Metric.ball (0 : E3) R \ Metric.closedBall 0 r₀ ⊆
            Metric.ball (0 : E3) R \ {0} := fun y hy =>
          ⟨hy.1, fun h0 => hy.2 (by rw [h0]; exact Metric.mem_closedBall_self hr₀_pos.le)⟩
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
        have hI_h : sym2TensorXRayIntegral n h c.γ c.γ' = 0 := hxray _ (hsph _) _ (hsph _) c hmin
        have hI_L : sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) c.γ c.γ' = 0 :=
          hgauge_c r₀ hr₀_pos hr₀_lt v Dv (hv_c.mono hann_sub) (hDv_c.mono hann_sub)
            (fun y hy => hv_d y (hann_open_sub hy)) hv_bdry
        have hI_rem : sym2TensorXRayIntegral n h_rem c.γ c.γ' = 0 := by
          have hint_h := sym2TensorXRayIntegral_intervalIntegrable hR hrp.1 hn_c hH
            (hh_c.mono fun _ hy => hy.1) c hrp_le
          have hint_L := sym2TensorXRayIntegral_intervalIntegrable hR hrp.1 hn_c hH
            hLie_c c hrp_le
          have hsub_eq : sym2TensorXRayIntegral n h_rem c.γ c.γ' =
              sym2TensorXRayIntegral n h c.γ c.γ' -
              sym2TensorXRayIntegral n (conformalLieDerivCLM n n' v Dv) c.γ c.γ' := by
            dsimp only [sym2TensorXRayIntegral, h_rem]
            rw [← intervalIntegral.integral_sub hint_h hint_L]
            refine intervalIntegral.integral_congr fun t _ => ?_
            simp only [sub_apply]; ring
          rw [hsub_eq, hI_h, hI_L, sub_zero]
        have heval := hrad_eval r₀ hr₀_pos hr₀_lt h_rem (hrem_c.mono hann_sub)
          (fun y hy => hrem_symm y (hann_sub hy)) (fun y hy => hrem_rad y (hann_sub hy))
        rw [hI_rem] at heval
        let ψr : ℝ → ℝ := fun r =>
          ∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))
        have hint_eq0 : ∫ r in Ioo (turn n R p) R,
            r * (h_rem (r • (Real.cos (ψr r) • u₁ + Real.sin (ψr r) • u₂))
              ((-Real.sin (ψr r)) • u₁ + Real.cos (ψr r) • u₂)
              ((-Real.sin (ψr r)) • u₁ + Real.cos (ψr r) • u₂) +
              h_rem (r • (Real.cos (-(ψr r)) • u₁ + Real.sin (-(ψr r)) • u₂))
              ((-Real.sin (-(ψr r))) • u₁ + Real.cos (-(ψr r)) • u₂)
              ((-Real.sin (-(ψr r))) • u₁ + Real.cos (-(ψr r)) • u₂)) /
              (rhoE n R r ^ 2 * √(rhoE n R r ^ 2 - p ^ 2)) = 0 :=
          (mul_eq_zero.1 heval.symm).resolve_left (pow_ne_zero 2 hp.1.ne')
        have hrot_u : ∀ a : ℝ,
            Real.cos a • u₁ + Real.sin a • u₂ =
            Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
          dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]; module
        have hrot_w : ∀ a : ℝ,
            (-Real.sin a) • u₁ + Real.cos a • u₂ =
            (-Real.sin (φ₀ + a)) • e₁ + Real.cos (φ₀ + a) • e₂ := fun a => by
          dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]; module
        convert hint_eq0 using 2
        ext r
        simp only [hrot_u, hrot_w, ← sub_eq_add_neg]; rfl)
    have h0 := hplane ‖x‖ ⟨hnx_pos, hnx_le⟩ 0
    dsimp only [h_rem, n'] at h0
    simp only [Real.cos_zero, Real.sin_zero, neg_zero, one_smul, zero_smul, add_zero,
      zero_add] at h0
    have hrx : ‖x‖ • e₁ = x := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
    have hrw : w = ‖w‖ • e₂ := by
      dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
    rw [hrx] at h0
    rw [hrw]
    simp only [map_smul, smul_apply, smul_eq_mul, h0, mul_zero]

/-- **Arbitrary-amplitude 3D curved-metric symmetric 2-tensor geodesic X-ray rigidity
(linearized boundary rigidity / s-injectivity of `I₂`, with a potential that is `C¹` away from
the origin and continuous at it):**
for any `C²` simple Herglotz radial refractive index `n` on `B_R ⊂ ℝ³` (`g₀ = n(‖x‖)² |dx|²`,
arbitrary amplitude — NOT restricted to near-flat metrics!) and any `C²` symmetric 2-tensor
field `h` on `Metric.closedBall 0 R`, if the geodesic X-ray integral `I₂ h(c) = 0` along every
length-minimizing `C¹` boundary-to-boundary curve `c` in `(B_R, g₀)`, then there exist a `C¹`
potential vector field `v` on `Metric.closedBall 0 R \ {0}` with continuous Fréchet derivative
`Dv` and a continuous origin limit `v₀ : ℝ³` such that:
1. `v` vanishes identically on the boundary sphere `Metric.sphere 0 R`,
2. `h = L_v g₀` pointwise on all of `Metric.closedBall 0 R \ {0}`, and
3. `v(x) → v₀` as `x → 0` within `Metric.closedBall 0 R \ {0}`! -/
theorem curved_herglotz_sym2Tensor_xray_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        sym2TensorXRayIntegral n h c.γ c.γ' = 0) :
    ∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (v₀ : EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = conformalLieDeriv n n' v Dv x u w) ∧
      Filter.Tendsto v (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}] 0) (𝓝 v₀) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  have hn_c := hH.simple.cont
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  let v : E3 → E3 := radialGaugePotential n h Dh R
  obtain ⟨Dv, hv_c, hDv_c, hv_d, hv_bdry, hgauge_cball⟩ :=
    exists_radial_gauge_potential_3D hR hH hρd hρ'c hh
  let h_rem : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun x => h x - conformalLieDerivCLM n n' v Dv x
  have hmaps_Icc : MapsTo (fun x : E3 => ‖x‖) (Metric.closedBall 0 R \ {0}) (Icc 0 R) :=
    fun x hx => ⟨norm_nonneg x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1⟩
  have hn_x : ContinuousOn (fun x : E3 => n ‖x‖) (Metric.closedBall 0 R \ {0}) :=
    hn_c.comp continuous_norm.continuousOn hmaps_Icc
  have hn'_x : ContinuousOn (fun x : E3 => n' ‖x‖) (Metric.closedBall 0 R \ {0}) := by
    have hρ'_x := hρ'c.comp continuous_norm.continuousOn hmaps_Icc
    exact ((continuous_norm.continuousOn.mul hρ'_x).sub
      (continuous_norm.continuousOn.mul hn_x)).div
      (continuous_norm.continuousOn.pow 2) fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx.2)
  have hLie_c : ContinuousOn (conformalLieDerivCLM n n' v Dv) (Metric.closedBall 0 R \ {0}) :=
    continuousOn_conformalLieDerivCLM (fun _ hx => hx.2) hn_x hn'_x hv_c hDv_c
  have hrem_symm : ∀ x ∈ Metric.closedBall (0 : E3) R \ {0}, ∀ u w, h_rem x u w = h_rem x w u :=
    fun x hx u w => by
      dsimp only [h_rem]
      simp only [sub_apply, conformalLieDerivCLM_apply]
      rw [hh.symm x hx.1 u w, conformalLieDeriv_symm]
  have hrem_rad : ∀ x ∈ Metric.closedBall (0 : E3) R \ {0}, ∀ w, h_rem x x w = 0 :=
    fun x hx w => by
      dsimp only [h_rem]
      simp only [sub_apply, conformalLieDerivCLM_apply]
      rw [hgauge_cball x hx w, sub_self]
  have hrem_tan : ∀ x ∈ Metric.closedBall (0 : E3) R \ {0}, ∀ w : E3,
      inner ℝ x w = 0 → h_rem x w w = 0 := fun x hx w hxw =>
    sym2Tensor_rem_tan_eq_zero hR hH hρd hρ'c hρ'pos hh.cont_h hv_c hDv_c hv_d hv_bdry
      hLie_c hrem_symm hrem_rad hxray hx w hxw
  -- Combine radial gauge + tangential vanishing via polarization!
  have hLie_eq : ∀ x ∈ Metric.closedBall (0 : E3) R \ {0}, ∀ u w : E3,
      h x u w = conformalLieDeriv n n' v Dv x u w := fun x hx u w => by
    have h0 := sym2_eq_zero_of_radial_gauge_and_tan_diag hx.2 (h_rem x)
      (hrem_symm x hx) (hrem_rad x hx) (hrem_tan x hx) u w
    dsimp only [h_rem] at h0
    simp only [sub_apply, conformalLieDerivCLM_apply] at h0
    linarith
  have hLie_ball : ∀ x ∈ Metric.ball (0 : E3) R \ {0}, ∀ u w : E3,
      h x u w = conformalLieDeriv n n' v Dv x u w := fun x hx u w =>
    hLie_eq x ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩ u w
  obtain ⟨v₀, hv₀⟩ :=
    radialGauge_origin_continuous_ext hR hH hρd hρ'c hρ'pos hh hv_d hLie_ball
  exact ⟨n', v, Dv, v₀,
    fun r hr => hasDerivAt_index_of_rho_deriv hr.1 hr.2 hρd,
    hv_c, hDv_c, hv_d, hv_bdry, hLie_eq, hv₀⟩

/-- Concrete strongly curved 3D witness: for `n(r) = quadIndex 1 10 r = 1 + 10 r²` on `B_R ⊂ ℝ³`
(`R > 0`, arbitrary amplitude — NOT near flat!), any `C²` symmetric 2-tensor `h` with vanishing
geodesic X-ray transform along all minimizing curves in `(B_R, (1 + 10 ‖x‖²)² |dx|²)` is a
conformal Lie derivative `h = L_v g₀` with `v|_{S²_R} = 0` and continuous extension to `0`. -/
theorem quadIndex_sym2Tensor_xray_rigidity_3D_example {R : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        sym2TensorXRayIntegral (quadIndex 1 10) h c.γ c.γ' = 0) :
    ∃ (n' : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (v₀ : EuclideanSpace ℝ (Fin 3)),
      (∀ r ∈ Ioo 0 R, HasDerivAt (quadIndex 1 10) (n' r) r) ∧
      ContinuousOn v (Metric.closedBall 0 R \ {0}) ∧
      ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, HasFDerivAt v (Dv x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, v x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          h x u w = conformalLieDeriv (quadIndex 1 10) n' v Dv x u w) ∧
      Filter.Tendsto v (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}] 0) (𝓝 v₀) :=
  curved_herglotz_sym2Tensor_xray_rigidity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hh hxray

end MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
