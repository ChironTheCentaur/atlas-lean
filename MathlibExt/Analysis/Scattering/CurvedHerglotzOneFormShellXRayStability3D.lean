/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D

/-! # Stability of the curved 1-form X-ray transform on a shell, for every `C¹` 1-form

(with size hypotheses on its shell-gauged form)

`CurvedHerglotzOneFormXRayStability3D` (D16e) proves stability for TANGENTIAL 1-forms on the
ball. On the ball that class does not cover every gauge class: D8's kernel is `dφ` with `φ = 0`
on the boundary, and for a constant form no continuous tangential form has the same data. On the
shell `r₀ ≤ ‖x‖ ≤ R`, which avoids the centre, it does. This file proves that and restates the
stability with every hypothesis on the shell.

## Main results

* `shellGauge`, `shellTangential`: for `ω` that is `C¹` near the shell, `φ(x)` is the line
  integral of `ω` along the radial segment from `x` out to `R x̂`
  (`= ∫_{‖x‖}^R ⟨ω(s x̂), x̂⟩ ds`), and `ω̃ = ω + ∇φ`.
  - `contDiffOn_shellGauge`: `φ` is `C¹` near the shell.
  - `oneFormXRayIntegral_shellTangential`: `φ = 0` on the sphere, so `ω̃` and `ω` have the SAME
    data on every curve that stays in the shell.
  - `shellTangential_tangential`: `ω̃` is tangential on the shell.
* `exists_minimizing_clairaut_oneForm_shell`: a copy of D8's Clairaut minimizer that records
  that the curve stays above its turning radius and needs the form only on that shell.
* `oneForm_plane_ray_le_shellData` and the `..._shellData` copies of D16e's whole-shell chain:
  data only on minimizing curves that stay in the shell.
* `curved_herglotz_oneForm_shell_gauge_stability`: for EVERY `C¹` 1-form `ω` near the shell (no
  tangency assumed) with data at most `ρ(r₀) δ` on the minimizing curves inside the shell and
  size hypotheses on `ω̃`: `‖ω̃ x‖ ≤ ε n(‖x‖)² ‖x‖` on the shell, i.e. `ω` is within
  `ε n² ‖x‖` of the exact form `-∇φ`. The size hypotheses on `ω̃` cost one angular derivative
  of `ω`: a finite Lipschitz bound on `ω̃` needs roughly `ω ∈ C^{1,1}`, and for a merely `C¹`
  form the hypotheses may fail, so the theorem then says nothing.
* `constForm_shell_gauge_example`: a witness on exactly the form D16e cannot reach. `ω ≡ t a`
  (constant) has gauge `φ = t (R - ‖x‖) ⟨x̂, a⟩`, which has an angular part, and gauged form
  `(t R/‖x‖)(a - ⟨x̂, a⟩ x̂)` (`shellTangential_const`), whose plane components are degree-one
  trigonometric polynomials on circles; it meets every hypothesis of the headline with a
  non-zero gauged form.
* `rotRadField_shell_gauge_example`: a second witness. `ω = ε (⟨x, a⟩ b - ⟨x, b⟩ a) + x` is NOT
  tangential (`⟨ω x, x⟩ = ‖x‖²`); its gauged form is the rotation, and it meets every
  hypothesis of the headline with `δ ≤ δ₀` and a non-zero gauged form.

The analytic statements are known on paper for the solenoidal part on simple manifolds
(Anikonov–Romanov 1997, Sharafutdinov 1994, Stefanov–Uhlmann 2004); this is a Lean formalization
of the radial Herglotz shell case. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## The shell gauge -/

/-- Radial direction to the sphere of radius `R`: `x + shellDir R x = R x̂`. -/
noncomputable def shellDir (R : ℝ) (x : V) : V := (R / ‖x‖ - 1) • x

/-- The shell gauge: the line integral of `ω` along the radial segment from `x` to `R x̂`. -/
noncomputable def shellGauge (ω : V → V) (R : ℝ) (x : V) : ℝ :=
  ∫ t in (0 : ℝ)..1, inner ℝ (ω (x + t • shellDir R x)) (shellDir R x)

/-- An open neighbourhood of the shell `r₀ ≤ ‖x‖ ≤ R`. -/
def shellNbhd (r₀ R : ℝ) : Set V := {x | r₀ / 2 < ‖x‖ ∧ ‖x‖ < 2 * R}

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem isOpen_shellNbhd (r₀ R : ℝ) : IsOpen (shellNbhd (V := V) r₀ R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

omit [CompleteSpace V] in
theorem add_smul_shellDir {R t : ℝ} {x : V} :
    x + t • shellDir R x = (1 + t * (R / ‖x‖ - 1)) • x := by
  simp only [shellDir, smul_smul]; module

omit [CompleteSpace V] in
theorem norm_add_smul_shellDir {R t : ℝ} {x : V} (hx : x ≠ 0) (hR : 0 < R)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x + t • shellDir R x‖ = ‖x‖ + t * (R - ‖x‖) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [add_smul_shellDir, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < 1 + t * (R / ‖x‖ - 1) := by
    have : 1 + t * (R / ‖x‖ - 1) = (1 - t) + t * (R / ‖x‖) := by ring
    rw [this]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; norm_num
    · have := div_pos hR hx0; nlinarith [ht.2]
  rw [abs_of_pos hpos]; field_simp

omit [CompleteSpace V] in
theorem mapsTo_shellNbhd {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) :
    MapsTo (fun p : V × ℝ => p.1 + p.2 • shellDir R p.1) (shellNbhd r₀ R ×ˢ Icc 0 1)
      (shellNbhd r₀ R) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by have := hx.1; linarith)
  simp only [shellNbhd, Set.mem_ofPred_eq] at hx ⊢
  rw [norm_add_smul_shellDir hx0 (hr₀.trans hR) ht]
  constructor <;> nlinarith [ht.1, ht.2, hx.1, hx.2]

omit [CompleteSpace V] in
theorem contDiffOn_shellDir {r₀ R : ℝ} (hr₀ : 0 < r₀) :
    ContDiffOn ℝ 1 (shellDir (V := V) R) (shellNbhd r₀ R) := by
  intro x hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by have := hx.1; linarith)
  refine ContDiffAt.contDiffWithinAt ?_
  unfold shellDir
  refine ContDiffAt.smul ?_ contDiffAt_id
  exact (contDiffAt_const.div (contDiffAt_norm ℝ hx0) (norm_ne_zero_iff.2 hx0)).sub contDiffAt_const

omit [CompleteSpace V] in
theorem contDiffOn_shellGauge {ω : V → V} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hω : ContDiffOn ℝ 1 ω (shellNbhd r₀ R)) :
    ContDiffOn ℝ 1 (shellGauge ω R) (shellNbhd r₀ R) := by
  unfold shellGauge
  refine ContDiffOn.parametric_intervalIntegral (isOpen_shellNbhd r₀ R) ?_
  rw [uIcc_of_le zero_le_one]
  have hd : ContDiffOn ℝ 1 (fun p : V × ℝ => shellDir R p.1) (shellNbhd r₀ R ×ˢ Icc 0 1) :=
    (contDiffOn_shellDir hr₀).comp contDiffOn_fst (fun p hp => hp.1)
  have hg : ContDiffOn ℝ 1 (fun p : V × ℝ => p.1 + p.2 • shellDir R p.1)
      (shellNbhd r₀ R ×ˢ Icc 0 1) := contDiffOn_fst.add (contDiffOn_snd.smul hd)
  exact (hω.comp hg (mapsTo_shellNbhd hr₀ hR)).inner ℝ hd

omit [CompleteSpace V] in
theorem shellGauge_eq_zero {ω : V → V} {R : ℝ} {x : V} (hx : ‖x‖ = R) (hR : 0 < R) :
    shellGauge ω R x = 0 := by
  have : shellDir R x = 0 := by
    rw [shellDir, hx, div_self hR.ne', sub_self, zero_smul]
  simp [shellGauge, this]

/-- The gauge-transformed 1-form `ω + ∇φ` with the shell gauge `φ`. -/
noncomputable def shellTangential (ω : V → V) (R : ℝ) (x : V) : V :=
  ω x + (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (shellGauge ω R) x)

theorem inner_shellTangential (ω : V → V) (R : ℝ) (x v : V) :
    inner ℝ (shellTangential ω R x) v = inner ℝ (ω x) v + fderiv ℝ (shellGauge ω R) x v := by
  rw [shellTangential, inner_add_left, InnerProductSpace.toDual_symm_apply]

/-- **The gauge does not change the data on curves inside the shell.** -/
theorem oneFormXRayIntegral_shellTangential {ω : V → V} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hω : ContDiffOn ℝ 1 ω (shellNbhd r₀ R)) {x y : V} (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (c : AdmissibleRadialCurve R x y) (hc : ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) :
    oneFormXRayIntegral (shellTangential ω R) c.γ c.γ' = oneFormXRayIntegral ω c.γ c.γ' := by
  have hR0 : 0 < R := hr₀.trans hR
  have hU := isOpen_shellNbhd (V := V) r₀ R
  have hφ := contDiffOn_shellGauge hr₀ hR hω
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, c.γ t ∈ shellNbhd r₀ R := fun t ht =>
    ⟨by linarith [hc t ht], by linarith [c.in_ball t ht]⟩
  have hγc : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hdiff : ∀ z ∈ shellNbhd r₀ R, HasFDerivAt (shellGauge ω R) (fderiv ℝ (shellGauge ω R) z) z :=
    fun z hz => ((hφ.differentiableOn one_ne_zero) z hz).differentiableAt (hU.mem_nhds hz)
      |>.hasFDerivAt
  have hfc : ContinuousOn (fderiv ℝ (shellGauge ω R)) (shellNbhd r₀ R) :=
    hφ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hint_g : ContinuousOn (fun t => fderiv ℝ (shellGauge ω R) (c.γ t) (c.γ' t)) (Icc 0 1) :=
    (hfc.comp hγc hin).clm_apply c.cont_deriv
  have hint_ω : ContinuousOn (fun t => inner ℝ (ω (c.γ t)) (c.γ' t)) (Icc 0 1) :=
    ((hω.continuousOn.comp hγc hin).inner c.cont_deriv)
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ (shellGauge ω R) (c.γ t) (c.γ' t) =
      shellGauge ω R (c.γ 1) - shellGauge ω R (c.γ 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((hφ.continuousOn).comp hγc hin) (fun t ht => ?_)
      (hint_g.intervalIntegrable_of_Icc zero_le_one)
    have h1 := (hdiff (c.γ t) (hin t ⟨ht.1.le, ht.2.le⟩)).comp_hasDerivWithinAt t
      (c.hasDeriv t ⟨ht.1.le, ht.2.le⟩)
    exact h1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [c.start_eq, c.end_eq, shellGauge_eq_zero hy hR0, shellGauge_eq_zero hx hR0, sub_zero]
    at hftc
  unfold oneFormXRayIntegral
  simp_rw [inner_shellTangential]
  rw [intervalIntegral.integral_add (hint_ω.intervalIntegrable_of_Icc zero_le_one)
    (hint_g.intervalIntegrable_of_Icc zero_le_one), hftc, add_zero]

/-- **The gauge-transformed form is tangential on the shell.** -/
theorem shellTangential_tangential {ω : V → V} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hω : ContDiffOn ℝ 1 ω (shellNbhd r₀ R)) {x : V} (hx : x ∈ shellNbhd r₀ R) :
    inner ℝ (shellTangential ω R x) x = 0 := by
  have hR0 : 0 < R := hr₀.trans hR
  have hx0 : 0 < ‖x‖ := by have := hx.1; linarith
  have hU := isOpen_shellNbhd (V := V) r₀ R
  have hφ := contDiffOn_shellGauge hr₀ hR hω
  set b := R / ‖x‖ with hb
  set G : ℝ → ℝ := fun s => inner ℝ (ω (s • x)) x with hG
  set I : Set ℝ := {s | r₀ / 2 < s * ‖x‖ ∧ s * ‖x‖ < 2 * R} with hI
  have hIo : IsOpen I :=
    (isOpen_lt continuous_const (continuous_id.mul continuous_const)).inter
      (isOpen_lt (continuous_id.mul continuous_const) continuous_const)
  have hsI : ∀ s ∈ I, s • x ∈ shellNbhd r₀ R := fun s hs => by
    have hs0 : 0 < s := by
      by_contra h; push Not at h; nlinarith [hs.1, hr₀]
    simp only [shellNbhd, Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hs0.le]
    exact hs
  have hGc : ContinuousOn G I :=
    ((hω.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hsI).inner
      continuousOn_const)
  have h1I : (1 : ℝ) ∈ I := by
    rw [hI]; simp only [Set.mem_ofPred_eq, one_mul]; exact hx
  have hseg : uIcc 1 b ⊆ I := by
    intro s hs
    have hb1 : b * ‖x‖ = R := by rw [hb]; field_simp
    rcases le_total 1 b with h | h
    · rw [uIcc_of_le h] at hs
      constructor <;> nlinarith [hs.1, hs.2, hx.1, hx.2]
    · rw [uIcc_of_ge h] at hs
      constructor <;> nlinarith [hs.1, hs.2, hx.1, hx.2]
  -- `φ(λ x) = ∫_λ^b G` for `λ > 0`
  have hrep : ∀ l : ℝ, 0 < l → shellGauge ω R (l • x) = ∫ s in l..b, G s := by
    intro l hl
    have hlx : ‖l • x‖ = l * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
    have hd : shellDir R (l • x) = (b - l) • x := by
      rw [shellDir, hlx, smul_smul, hb]; congr 1; field_simp
    have hpt : ∀ t : ℝ, l • x + t • (b - l) • x = (l + (b - l) * t) • x := by
      intro t; rw [smul_smul, ← add_smul]; ring_nf
    have := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) G (b - l) l
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
    rw [← this, shellGauge]
    simp only [hd, hpt, inner_smul_right, smul_eq_mul, hG]
    rw [← intervalIntegral.integral_const_mul]
  have hderiv : HasDerivAt (fun l : ℝ => ∫ s in l..b, G s) (-G 1) 1 :=
    intervalIntegral.integral_hasDerivAt_left
      ((hGc.mono hseg).intervalIntegrable)
      (hGc.stronglyMeasurableAtFilter hIo 1 h1I) (hGc.continuousAt (hIo.mem_nhds h1I))
  have hcomp : HasDerivAt (fun l : ℝ => shellGauge ω R (l • x))
      (fderiv ℝ (shellGauge ω R) x x) 1 := by
    have hF : HasFDerivAt (shellGauge ω R) (fderiv ℝ (shellGauge ω R) x) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact ((hφ.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx)
        |>.hasFDerivAt
    have hl : HasDerivAt (fun l : ℝ => l • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact hF.comp_hasDerivAt (x := (1 : ℝ)) hl
  have hev : (fun l : ℝ => shellGauge ω R (l • x)) =ᶠ[𝓝 1] fun l => ∫ s in l..b, G s :=
    (eventually_gt_nhds one_pos).mono fun l hl => hrep l hl
  have huniq := hcomp.unique (hderiv.congr_of_eventuallyEq hev)
  rw [inner_shellTangential, huniq]
  simp [hG]


/-- Copy of D8's `exists_minimizing_clairaut_oneForm` that records that the curve stays above
its turning radius (`turn n R p ≤ ‖c.γ t‖`), and needs `A` continuous only on the shell
`turn n R p ≤ ‖x‖ ≤ R` that the curve visits. -/
theorem exists_minimizing_clairaut_oneForm_shell {n ρ' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V} {A : V → V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hA : ContinuousOn A {x : V | turn n R p ≤ ‖x‖ ∧ ‖x‖ ≤ R}) :
    let r_p := turn n R p
    let Φ := rayAngle n R p / 2
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
    let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
    ∃ c : AdmissibleRadialCurve R (R • u_dir (-Φ)) (R • u_dir Φ),
      radialLen n c.γ c.γ' = radialBdryDist n R (R • u_dir (-Φ)) (R • u_dir Φ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, turn n R p ≤ ‖c.γ t‖) ∧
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
          rw [Set.mem_ofPred_eq, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg (hrp.1.trans_le (hRsym_mem a ha).1).le]
          exact hRsym_mem a ha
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
  have hshell : ∀ t ∈ Icc (0 : ℝ) 1, r_p ≤ ‖c.γ t‖ := fun t ht => by
    change r_p ≤ ‖γ t‖
    rw [hγ_rad t ht]; exact (hRsym_mem (α t) (hα_mem t ht)).1
  exact ⟨c, hlen, hball, hshell, heval⟩

/-- **1-form plane rays give plane data.** For a tangential 1-form (`⟨A x, x⟩ = 0`) whose
1-form X-ray integrals along every length-minimizing curve are at most `δ`, and a ray parameter
`p ∈ (ρ(r₀), ρ(R))`, the two-branch radial integrals of the plane component are at most `δ / p`
for every rotation `φ₀`: the radial terms vanish and the angular terms are `p` times them. 
(Shell-data copy of D16e's version: the data hypothesis is only on minimizing curves that
stay in the shell `r₀ ≤ ‖x‖`.) -/
theorem oneForm_plane_ray_le_shellData {n ρ' : ℝ → ℝ} {R r₀ p δ : ℝ} {e₁ e₂ : V} {A : V → V}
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
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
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
  obtain ⟨c, hmin, -, hsh, heval⟩ :=
    exists_minimizing_clairaut_oneForm_shell hR hn hρd hρ'c hρ'pos hanti hp' hπ hu₁ hu₂ hu₁₂
      (hA.mono fun x hx => mem_closedBall_zero_iff.2 hx.2)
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
  have h0 := hdata _ (hsph _) _ (hsph _) c hmin fun t ht => hrp₀.le.trans (hsh t ht)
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


section WholeShell

open Finset MathlibExt.Analysis.Scattering.CurvedHerglotzInfiniteModeXRayStability3D

/-- **Per-mode stability for tangential 1-forms, constants explicit in `k`.** As
`curved_herglotz_oneForm_mode_stability`, with constants `B, D ≥ 0`, `h₀ > 0` chosen before the
mode `k` and the plane, and the data bound normalised to `ρ(r₀) δ` (`ρ = r n(r)`): the `k`-th mode
of the plane component is at most `B e^{D k²} (δ/η + (L + G) η)`. 
(Shell-data copy of D16e's version: the data hypothesis is only on minimizing curves that
stay in the shell `r₀ ≤ ‖x‖`.) -/
theorem curved_herglotz_oneForm_mode_stability_uniform_shellData {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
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
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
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
      have hray := fun φ₀ => oneForm_plane_ray_le_shellData hR hsimple.cont hρd hρ'c hρ'pos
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
the plane. 
(Shell-data copy of D16e's version: the data hypothesis is only on minimizing curves that
stay in the shell `r₀ ≤ ‖x‖`.) -/
theorem curved_herglotz_oneForm_mode_holder_uniform_shellData {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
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
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
            |oneFormXRayIntegral A c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ r ∈ Icc r₀ R, |planeMode (planeComp n r₀ A e₁ e₂) e₁ e₂ k isSin r| ≤
          2 * B * Real.exp (D * (k : ℝ) ^ 2) * √(δ * (L + G)) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain0⟩ :=
    curved_herglotz_oneForm_mode_stability_uniform_shellData (V := V) hR h hr₀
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



/-- **Truncation estimate for tangential 1-forms.** For a simple Herglotz radial medium
and `0 < r₀ < R` there are `C, D ≥ 0`, `h₀ > 0` depending only on `n`, `R`, `r₀` such that every
tangential 1-form `ω` continuous on the ball, whose plane components are bounded by `G` and
`L`-Lipschitz on the shell in every plane, with `HasOneFormJacksonBound n ω A σ r₀ R` and 1-form
X-ray data at most `ρ(r₀) δ` on all minimizing curves (`S = L + G > 0`, `0 ≤ δ ≤ h₀² S`),
satisfies, on every circle of radius `r ∈ [r₀, R]` in every plane and for EVERY cut-off `K`,
`|planeComp n r₀ ω e₁ e₂| ≤ C (K + 1) e^{D K²} √(δ S) + 5 A (K + 1)^{1 - σ}`. 
(Shell-data copy of D16e's version: the data hypothesis is only on minimizing curves that
stay in the shell `r₀ ≤ ‖x‖`.) -/
theorem curved_herglotz_oneForm_angular_approx_bound_shellData {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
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
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
            |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ (φ : ℝ) (K : ℕ),
          |planeComp n r₀ ω e₁ e₂ (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤
            C * ((K : ℝ) + 1) * Real.exp (D * (K : ℝ) ^ 2) * √(δ * (L + G)) +
              5 * A * ((K : ℝ) + 1) ^ (1 - σ) := by
  obtain ⟨B, D, h₀, hB, hD, hh₀, hmain⟩ :=
    curved_herglotz_oneForm_mode_holder_uniform_shellData (V := V) hR h hr₀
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
formalized). 
(Shell-data copy of D16e's version: the data hypothesis is only on minimizing curves that
stay in the shell `r₀ ≤ ‖x‖`.) -/
theorem curved_herglotz_oneForm_angular_approx_stability_shellData {n : ℝ → ℝ} {R r₀ : ℝ}
    (hR : 0 < R)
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
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
            |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ φ : ℝ,
          |planeComp n r₀ ω e₁ e₂ (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤ ε := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hmain⟩ :=
    curved_herglotz_oneForm_angular_approx_bound_shellData (V := V) hR h hr₀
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
the hypotheses of `curved_herglotz_oneForm_angular_approx_stability_shellData` (with the bounds
`G`, `L`
and the Jackson bound holding in every plane), for every `ε > 0` there is `δ₀ > 0` such that
X-ray data at most `ρ(r₀) δ` with `δ ≤ δ₀` forces `‖ω x‖ ≤ ε n(‖x‖)² ‖x‖` at every point of the
shell `r₀ ≤ ‖x‖ ≤ R`. (Apply the circle estimate in the plane spanned by `x` and `ω x`, which are
orthogonal because `ω` is tangential; no finite-dimension assumption is used.) 
(Shell-data copy of D16e's version: the data hypothesis is only on minimizing curves that
stay in the shell `r₀ ≤ ‖x‖`.) -/
theorem curved_herglotz_oneForm_stability_shell_shellData {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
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
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
            |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → ‖ω x‖ ≤ ε * (n ‖x‖ ^ 2 * ‖x‖) := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    curved_herglotz_oneForm_angular_approx_stability_shellData (V := V) hR h hr₀ G L A σ hσ hS ε hε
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



/-! ### Extension from the shell into the ball -/

/-- A continuous ramp, `0` below `r₀/2` and `1` from `r₀` on. -/
noncomputable def shellRamp (r₀ s : ℝ) : ℝ := max 0 (min 1 (2 * s / r₀ - 1))

/-- Extension of a field `W` given on the shell into the ball: `W` on the shell, radially
constant direction and ramped to `0` near the centre inside. -/
noncomputable def shellExt (r₀ : ℝ) (W : V → V) (x : V) : V :=
  shellRamp r₀ ‖x‖ • W ((max ‖x‖ r₀ / ‖x‖) • x)

omit [CompleteSpace V] in
theorem shellExt_eq {r₀ : ℝ} {W : V → V} {x : V} (hr₀ : 0 < r₀) (hx : r₀ ≤ ‖x‖) :
    shellExt r₀ W x = W x := by
  have hx0 : 0 < ‖x‖ := hr₀.trans_le hx
  have h1 : shellRamp r₀ ‖x‖ = 1 := by
    have : 1 ≤ 2 * ‖x‖ / r₀ - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hr₀]; linarith
    simp [shellRamp, min_eq_left this]
  rw [shellExt, h1, max_eq_left hx, div_self hx0.ne', one_smul, one_smul]

omit [CompleteSpace V] in
theorem continuousOn_shellExt {r₀ R : ℝ} {W : V → V} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hW : ContinuousOn W {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R}) :
    ContinuousOn (shellExt r₀ W) (Metric.closedBall 0 R) := by
  intro x hx
  rcases lt_or_ge ‖x‖ (r₀ / 2) with hsm | hbig
  · refine (continuousAt_const (y := (0 : V))).congr ?_ |>.continuousWithinAt
    have hev : ∀ᶠ y in 𝓝 x, ‖y‖ < r₀ / 2 :=
      (continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hsm
    filter_upwards [hev] with y hy
    have : shellRamp r₀ ‖y‖ = 0 := by
      have : 2 * ‖y‖ / r₀ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hr₀]; linarith
      simp only [shellRamp]
      exact max_eq_left ((min_le_right _ _).trans this)
    simp [shellExt, this]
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
    have hWx := hW _ (hmaps ⟨hx, hx0⟩)
    have hc := ContinuousWithinAt.comp (g := W) (f := fun y : V => (max ‖y‖ r₀ / ‖y‖) • y) hWx
      hm.continuousWithinAt hmaps
    exact hramp.continuousAt.continuousWithinAt.smul hc

omit [CompleteSpace V] in
theorem shellExt_tangential {r₀ R : ℝ} {W : V → V} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hWt : ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → inner ℝ (W x) x = 0) :
    ∀ x ∈ Metric.closedBall (0 : V) R, inner ℝ (shellExt r₀ W x) x = 0 := by
  intro x hx
  rcases eq_or_ne x 0 with h0 | hx0
  · rw [h0, inner_zero_right]
  have hy : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set c := max ‖x‖ r₀ / ‖x‖
  have hc : 0 < c := div_pos (lt_max_of_lt_right hr₀) hy
  have hn : ‖c • x‖ = max ‖x‖ r₀ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]; exact div_mul_cancel₀ _ hy.ne'
  rw [mem_closedBall_zero_iff] at hx
  have h := hWt (c • x) (by rw [hn]; exact le_max_right _ _) (by rw [hn]; exact max_le hx hr₀R)
  rw [inner_smul_right] at h
  have h' : inner ℝ (W (c • x)) x = 0 := (mul_eq_zero.1 h).resolve_left hc.ne'
  rw [shellExt, inner_smul_left, h', mul_zero]

/-! ### Stability for every `C¹` 1-form on the shell -/

theorem continuousOn_shellTangential {ω : V → V} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hω : ContDiffOn ℝ 1 ω (shellNbhd r₀ R)) :
    ContinuousOn (shellTangential ω R) (shellNbhd r₀ R) := by
  have hφ := contDiffOn_shellGauge hr₀ hR hω
  have hfc := hφ.continuousOn_fderiv_of_isOpen (isOpen_shellNbhd r₀ R) le_rfl
  exact hω.continuousOn.add
    ((InnerProductSpace.toDual ℝ V).symm.continuous.comp_continuousOn hfc)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem shell_subset_shellNbhd {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : 0 < R) :
    {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R} ⊆ shellNbhd r₀ R := fun x hx =>
  ⟨by have := hx.1; linarith, by have := hx.2; linarith⟩

/-- **Stability on the shell for every `C¹` 1-form.** For a simple Herglotz radial medium,
`0 < r₀ < R`, bounds `G`, `L` (`L + G > 0`), a tail constant `A` and `σ > 1`: for every
`ε > 0` there is `δ₀ > 0` such that for EVERY 1-form `ω` that is `C¹` near the shell
`r₀ ≤ ‖x‖ ≤ R` (no tangency assumed), whose 1-form X-ray integrals along the length-minimizing
curves that stay in the shell are at most `ρ(r₀) δ` with `δ ≤ δ₀`, and whose gauge-transformed
form `ω̃ = shellTangential ω R = ω + ∇φ` (`φ` the shell gauge, `φ = 0` on the sphere, so `ω̃` has
the same data) has plane components bounded by `G`, `L`-Lipschitz and of Jackson class
`(A, σ)` in every plane: `‖ω̃ x‖ ≤ ε n(‖x‖)² ‖x‖` on the shell. So on the shell `ω` is within
`ε n² ‖x‖` of the exact form `-∇φ`. The size hypotheses are on `ω̃`, which involves one angular
derivative of `ω`: a finite Lipschitz constant `L` for `ω̃` needs the first angular derivatives
of `ω` to be Lipschitz (roughly `ω ∈ C^{1,1}`), and for a merely `C¹` form the hypotheses can
fail, so the theorem then says nothing. -/
theorem curved_herglotz_oneForm_shell_gauge_stability {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A σ : ℝ) (hσ : 1 < σ)
    (hS : 0 < L + G) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (ω : V → V) (δ : ℝ), ContDiffOn ℝ 1 ω (shellNbhd r₀ R) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |planeComp n r₀ (shellTangential ω R) e₁ e₂ x| ≤ G) →
        (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp n r₀ (shellTangential ω R) e₁ e₂ x -
              planeComp n r₀ (shellTangential ω R) e₁ e₂ y| ≤ L * ‖x - y‖) →
        HasOneFormJacksonBound n (shellTangential ω R) A σ r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
            |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho n r₀ * δ) →
        0 ≤ δ → δ ≤ δ₀ →
        ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → ‖shellTangential ω R x‖ ≤ ε * (n ‖x‖ ^ 2 * ‖x‖) := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmain⟩ := curved_herglotz_oneForm_stability_shell_shellData (V := V) hR h hr₀
    G L A σ hσ hS ε hε
  refine ⟨δ₀, hδ₀, fun ω δ hω hG hL hJ hdata hδ hδδ₀ x hx1 hx2 => ?_⟩
  have h0 := hr₀.1
  set W := shellTangential ω R
  have hWc : ContinuousOn W {x : V | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R} :=
    (continuousOn_shellTangential h0 hr₀.2 hω).mono (shell_subset_shellNbhd h0 hR)
  have hpc : ∀ e₁ e₂ y, r₀ ≤ ‖y‖ → planeComp n r₀ (shellExt r₀ W) e₁ e₂ y =
      planeComp n r₀ W e₁ e₂ y := fun e₁ e₂ y hy => by
    simp only [planeComp, shellExt_eq h0 hy]
  have hext := hmain (shellExt r₀ W) δ (continuousOn_shellExt h0 hr₀.2.le hWc)
    (shellExt_tangential h0 hr₀.2.le fun y hy1 hy2 =>
      shellTangential_tangential h0 hr₀.2 hω (shell_subset_shellNbhd h0 hR ⟨hy1, hy2⟩))
    (fun e₁ e₂ he₁ he₂ he₁₂ y hy1 hy2 => by
      rw [hpc e₁ e₂ y hy1]; exact hG e₁ e₂ he₁ he₂ he₁₂ y hy1 hy2)
    (fun e₁ e₂ he₁ he₂ he₁₂ y z hy1 hy2 hz1 hz2 => by
      rw [hpc e₁ e₂ y hy1, hpc e₁ e₂ z hz1]
      exact hL e₁ e₂ he₁ he₂ he₁₂ y z hy1 hy2 hz1 hz2)
    (fun e₁ e₂ he₁ he₂ he₁₂ r hr K => by
      obtain ⟨a, b, hab⟩ := hJ e₁ e₂ he₁ he₂ he₁₂ r hr K
      refine ⟨a, b, fun φ => ?_⟩
      have hn : r ≤ ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ := by
        rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
          Real.norm_of_nonneg (h0.le.trans hr.1)]
      rw [hpc e₁ e₂ _ (hr.1.trans hn)]; exact hab φ)
    (fun y hy z hz c hmin hc => by
      have hyR : ‖y‖ = R := by simpa using hy
      have hzR : ‖z‖ = R := by simpa using hz
      have heq : oneFormXRayIntegral (shellExt r₀ W) c.γ c.γ' = oneFormXRayIntegral W c.γ c.γ' := by
        unfold oneFormXRayIntegral
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        simp only [shellExt_eq h0 (hc t ht)]
      rw [heq, oneFormXRayIntegral_shellTangential h0 hr₀.2 hω hyR hzR c hc]
      exact hdata y hy z hz c hmin hc)
    hδ hδδ₀ x hx1 hx2
  rwa [shellExt_eq h0 hx1] at hext

/-! ### Witness -/

omit [CompleteSpace V] in
theorem shellGauge_rotField (ε : ℝ) (a b : V) (R : ℝ) : shellGauge (rotField ε a b) R = 0 := by
  funext x
  simp only [shellGauge, Pi.zero_apply]
  have : ∀ t : ℝ, inner ℝ (rotField ε a b (x + t • shellDir R x)) (shellDir R x) = 0 := by
    intro t
    rw [add_smul_shellDir, rotField_smul, shellDir, inner_smul_left, inner_smul_right,
      rotField_tangential]
    simp
  simp [this]

theorem shellTangential_rotField (ε : ℝ) (a b : V) (R : ℝ) :
    shellTangential (rotField ε a b) R = rotField ε a b := by
  funext x
  simp [shellTangential, shellGauge_rotField]

omit [CompleteSpace V] in
theorem contDiff_rotField (ε : ℝ) (a b : V) : ContDiff ℝ 1 (rotField ε a b) := by
  unfold rotField
  exact contDiff_const.smul (((contDiff_id.inner ℝ contDiff_const).smul contDiff_const).sub
    ((contDiff_id.inner ℝ contDiff_const).smul contDiff_const))

/-- The non-tangential witness field: a rotation plus the radial field `κ x = ∇(κ‖x‖²/2)`. -/
noncomputable def rotRadField (ε κ : ℝ) (a b : V) (x : V) : V := rotField ε a b x + κ • x

omit [CompleteSpace V] in
theorem shellGauge_rotRadField {ε κ R : ℝ} {a b x : V} (hx : x ≠ 0) :
    shellGauge (rotRadField ε κ a b) R x = κ / 2 * (R ^ 2 - ‖x‖ ^ 2) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set k := R / ‖x‖ - 1 with hk
  have hpt : ∀ t : ℝ, inner ℝ (rotRadField ε κ a b (x + t • shellDir R x)) (shellDir R x) =
      κ * k * ‖x‖ ^ 2 + (κ * k ^ 2 * ‖x‖ ^ 2) * t := by
    intro t
    have hd : shellDir R x = k • x := rfl
    rw [add_smul_shellDir, hd, ← hk, rotRadField, rotField_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, rotField_tangential, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hI : ∀ c₁ c₂ : ℝ, ∫ t in (0 : ℝ)..1, (c₁ + c₂ * t) = c₁ + c₂ / 2 := by
    intro c₁ c₂
    rw [intervalIntegral.integral_add (f := fun _ => c₁) (g := fun t => c₂ * t)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
    simp; ring
  simp only [shellGauge, hpt]
  rw [hI]
  have hm : k * ‖x‖ = R - ‖x‖ := by rw [hk]; field_simp
  clear_value k
  linear_combination (κ / 2) * (k * ‖x‖ + R + ‖x‖) * hm

theorem shellTangential_rotRadField {ε κ r₀ R : ℝ} (hr₀ : 0 < r₀) {a b x : V}
    (hx : x ∈ shellNbhd r₀ R) :
    shellTangential (rotRadField ε κ a b) R x = rotField ε a b x := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by have := hx.1; linarith)
  have hev : shellGauge (rotRadField ε κ a b) R =ᶠ[𝓝 x]
      fun y : V => κ / 2 * (R ^ 2 - ‖y‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    exact shellGauge_rotRadField hy
  have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (R ^ 2)).const_mul (κ / 2)
  have hf := hev.fderiv_eq.trans hd.fderiv
  refine ext_inner_right ℝ fun v => ?_
  have hL : ((κ / 2) • -(2 • innerSL ℝ x)) v = -(κ * inner ℝ x v) := by
    simp [two_smul]; ring
  rw [inner_shellTangential, hf, hL, rotRadField, inner_add_left, real_inner_smul_left]
  ring

omit [CompleteSpace V] in
theorem contDiff_rotRadField (ε κ : ℝ) (a b : V) : ContDiff ℝ 1 (rotRadField ε κ a b) := by
  unfold rotRadField
  exact (contDiff_rotField ε a b).add (contDiff_const.smul contDiff_id)

/-- **Witness for the every-1-form headline, with a NON-tangential form.** In the homogeneous
ball (`n ≡ 1`), `0 < r₀ < R`, `G = L = 1`, `A = 0`, `σ = 2`: for every `ε' > 0` there are the
`δ₀ > 0` of `curved_herglotz_oneForm_shell_gauge_stability`, `ε > 0` and `δ ≤ δ₀` such that
`ω = ε (⟨x, a⟩ b - ⟨x, b⟩ a) + x` (a rotation plus a radial field, so `⟨ω x, x⟩ = ‖x‖² ≠ 0`)
meets EVERY hypothesis of that theorem: its gauge-transformed form is the rotation
(`shellTangential_rotRadField`, the radial part is the gradient of `(‖x‖² - R²)/2`), whose
plane components are bounded, Lipschitz and constant on circles in every plane, and its data on
curves in the shell are at most `ρ(r₀) δ`. The conclusion holds and the gauged form is not zero. -/
theorem rotRadField_shell_gauge_example {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R) {a b : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ∀ ε' > 0, ∃ δ₀ > 0, ∃ ε > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
      ContDiffOn ℝ 1 (rotRadField ε 1 a b) (shellNbhd r₀ R) ∧
      inner ℝ (rotRadField ε 1 a b (r₀ • a)) (r₀ • a) ≠ 0 ∧
      (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
          |planeComp (quadIndex 1 0) r₀ (shellTangential (rotRadField ε 1 a b) R) e₁ e₂ x| ≤ 1) ∧
      (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp (quadIndex 1 0) r₀ (shellTangential (rotRadField ε 1 a b) R) e₁ e₂ x -
            planeComp (quadIndex 1 0) r₀ (shellTangential (rotRadField ε 1 a b) R) e₁ e₂ y| ≤
            1 * ‖x - y‖) ∧
      HasOneFormJacksonBound (quadIndex 1 0) (shellTangential (rotRadField ε 1 a b) R) 0 2 r₀ R ∧
      (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
        ∀ c : AdmissibleRadialCurve R x y,
          radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
          |oneFormXRayIntegral (rotRadField ε 1 a b) c.γ c.γ'| ≤ rho (quadIndex 1 0) r₀ * δ) ∧
      ‖shellTangential (rotRadField ε 1 a b) R (r₀ • a)‖ = ε * r₀ ∧
      ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        ‖shellTangential (rotRadField ε 1 a b) R x‖ ≤ ε' * (quadIndex 1 0 ‖x‖ ^ 2 * ‖x‖) := by
  intro ε' hε'
  have hr0 := hr₀.1
  obtain ⟨δ₀, hδ₀, hmain⟩ := curved_herglotz_oneForm_shell_gauge_stability (V := V) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 0) hR one_pos le_rfl) hr₀ 1 1 0 2
    (by norm_num) (by norm_num) ε' hε'
  set ε := min (min (1 / 16) (r₀ / 16)) (δ₀ * r₀ / (4 * R ^ 2)) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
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
  set ω := rotRadField ε 1 a b
  have hsub := shell_subset_shellNbhd (V := V) hr0 hR
  have hW : ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → shellTangential ω R x = rotField ε a b x :=
    fun x h1 h2 => shellTangential_rotRadField hr0 (hsub ⟨h1, h2⟩)
  have hpc : ∀ e₁ e₂ x, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      planeComp (quadIndex 1 0) r₀ (shellTangential ω R) e₁ e₂ x =
        planeComp (quadIndex 1 0) r₀ (rotField ε a b) e₁ e₂ x := fun e₁ e₂ x h1 h2 => by
    simp only [planeComp, hW x h1 h2]
  have hcd : ContDiffOn ℝ 1 ω (shellNbhd r₀ R) := (contDiff_rotRadField ε 1 a b).contDiffOn
  have hG : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        |planeComp (quadIndex 1 0) r₀ (shellTangential ω R) e₁ e₂ x| ≤ 1 := by
    intro e₁ e₂ he₁ he₂ _ x hx1 hx2
    rw [hpc e₁ e₂ x hx1 hx2]
    have := (planeComp_rotField_any_bound_lip (ε := ε) (R := R) ha hb he₁ he₂ hr0).1 x hx1 hx2
    rw [abs_of_pos hε] at this; linarith
  have hL : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
        |planeComp (quadIndex 1 0) r₀ (shellTangential ω R) e₁ e₂ x -
          planeComp (quadIndex 1 0) r₀ (shellTangential ω R) e₁ e₂ y| ≤ 1 * ‖x - y‖ := by
    intro e₁ e₂ he₁ he₂ _ x y hx1 hx2 hy1 hy2
    rw [hpc e₁ e₂ x hx1 hx2, hpc e₁ e₂ y hy1 hy2]
    have := (planeComp_rotField_any_bound_lip (ε := ε) (R := R) ha hb he₁ he₂ hr0).2 x y
      hx1 hx2 hy1 hy2
    rw [abs_of_pos hε] at this
    have h16 : 16 * ε / r₀ ≤ 1 := by rw [div_le_iff₀ hr0]; linarith
    exact this.trans (mul_le_mul_of_nonneg_right h16 (norm_nonneg _))
  have hJk : HasOneFormJacksonBound (quadIndex 1 0) (shellTangential ω R) 0 2 r₀ R := by
    intro e₁ e₂ he₁ he₂ he₁₂ r hr K
    obtain ⟨u, v, huv⟩ := rotField_hasOneFormJacksonBound (ε := ε) (R := R) (σ := 2) a b hr0
      e₁ e₂ he₁ he₂ he₁₂ r hr K
    refine ⟨u, v, fun φ => ?_⟩
    have hn : ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r := by
      rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
        Real.norm_of_nonneg (hr0.le.trans hr.1)]
    rw [hpc e₁ e₂ _ (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)]; exact huv φ
  have hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
        |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho (quadIndex 1 0) r₀ * δ := by
    intro x hx y hy c hmin hc
    have hxR : ‖x‖ = R := by simpa using hx
    have hyR : ‖y‖ = R := by simpa using hy
    rw [← oneFormXRayIntegral_shellTangential hr0 hr₀.2 hcd hxR hyR c hc]
    have heq : oneFormXRayIntegral (shellTangential ω R) c.γ c.γ' =
        oneFormXRayIntegral (rotField ε a b) c.γ c.γ' := by
      unfold oneFormXRayIntegral
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [hW _ (hc t ht) (c.in_ball t ht)]
    rw [heq, hrho]
    have := rotField_oneForm_data_le (ε := ε) ha hb hx hy c hmin
    rwa [abs_of_pos hε] at this
  have hra : ‖r₀ • a‖ = r₀ := by rw [norm_smul, ha, mul_one, Real.norm_of_nonneg hr0.le]
  have hnt : inner ℝ (ω (r₀ • a)) (r₀ • a) ≠ 0 := by
    simp only [ω, rotRadField, inner_add_left, rotField_tangential, one_smul, zero_add,
      real_inner_self_eq_norm_sq, hra]
    positivity
  have hnorm : ‖shellTangential ω R (r₀ • a)‖ = ε * r₀ := by
    rw [hW _ (by rw [hra]) (by rw [hra]; exact hr₀.2.le)]
    have : rotField ε a b (r₀ • a) = (ε * r₀) • b := by
      simp only [rotField, real_inner_smul_left, real_inner_self_eq_norm_sq, ha, hab]
      module
    rw [this, norm_smul, hb, mul_one, Real.norm_of_nonneg (by positivity)]
  exact ⟨δ₀, hδ₀, ε, hε, δ, hδ, hδδ₀, hcd, hnt, hG, hL, hJk, hdata, hnorm,
    hmain ω δ hcd hG hL hJk hdata hδ hδδ₀⟩

/-! ### A constant-form witness: the gauge's angular derivative is used -/

omit [CompleteSpace V] in
theorem shellGauge_const {e : V} {R : ℝ} (x : V) :
    shellGauge (fun _ : V => e) R x = (R / ‖x‖ - 1) * inner ℝ e x := by
  simp only [shellGauge, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [shellDir, real_inner_smul_right, one_mul]

omit [CompleteSpace V] in
theorem hasFDerivAt_shellGauge_const {e : V} {R : ℝ} {x : V} (hx : x ≠ 0) :
    HasFDerivAt (shellGauge (fun _ : V => e) R)
      ((R / ‖x‖ - 1) • innerSL ℝ e +
        (inner ℝ e x) • ((-(R / ‖x‖ ^ 3)) • innerSL ℝ x)) x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : (0 : ℝ) < ‖x‖ ^ 2 := by positivity
  have hsq : √(‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  have hd1 : HasDerivAt (fun s : ℝ => R * (√s)⁻¹ - 1)
      (R * (-(1 / (2 * √(‖x‖ ^ 2))) / (√(‖x‖ ^ 2)) ^ 2)) (‖x‖ ^ 2) :=
    (((Real.hasDerivAt_sqrt hs.ne').inv (by rw [hsq]; exact hx0.ne')).const_mul R).sub_const 1
  have hk0 := hd1.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hfun : ((fun s : ℝ => R * (√s)⁻¹ - 1) ∘ fun y : V => ‖y‖ ^ 2) =
      fun y : V => R / ‖y‖ - 1 := funext fun y => by
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg y), div_eq_mul_inv]
  rw [hfun, hsq] at hk0
  have hl : HasFDerivAt (fun y : V => inner ℝ e y) (innerSL ℝ e) x :=
    (innerSL ℝ e).hasFDerivAt
  have hp := hk0.mul hl
  have heq : shellGauge (fun _ : V => e) R = fun y => (R / ‖y‖ - 1) * inner ℝ e y :=
    funext fun y => shellGauge_const y
  rw [heq]
  refine hp.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  field_simp
  ring

/-- The gauged form of the constant form `t e`: `(t R/‖x‖)(e - ⟨x̂, e⟩ x̂)`. -/
theorem shellTangential_const {t R : ℝ} {e x : V} (hx : x ≠ 0) :
    shellTangential (fun _ : V => t • e) R x =
      (t * R / ‖x‖) • (e - (inner ℝ x e / ‖x‖ ^ 2) • x) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hf := (hasFDerivAt_shellGauge_const (e := t • e) (R := R) hx).fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_shellTangential, hf]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, inner_smul_left, inner_sub_left, real_inner_comm e x,
    conj_trivial]
  field_simp
  ring


theorem planeComp_constGauged {t R r₀ : ℝ} {e f₁ f₂ x : V} (hr₀ : 0 < r₀) (hx : r₀ ≤ ‖x‖) :
    planeComp (quadIndex 1 0) r₀ (shellTangential (fun _ : V => t • e) R) f₁ f₂ x =
      t * R * inner ℝ e (rotField 1 f₁ f₂ (‖x‖⁻¹ • x)) * (‖x‖ ^ 2)⁻¹ := by
  have hx0 : 0 < ‖x‖ := hr₀.trans_le hx
  rw [planeComp, planeDen_eq hx, shellTangential_const (norm_pos_iff.1 hx0), rotField_smul]
  have hJ : inner ℝ x f₁ • f₂ - inner ℝ x f₂ • f₁ = rotField 1 f₁ f₂ x := by simp [rotField]
  have hT := rotField_tangential 1 f₁ f₂ x
  have hT' : inner ℝ x (rotField 1 f₁ f₂ x) = 0 := by rw [real_inner_comm]; exact hT
  rw [hJ, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hT',
    real_inner_smul_right]
  simp only [quadIndex]
  field_simp
  ring

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem abs_inv_sq_sub_le {r₀ : ℝ} {x y : V} (hr₀ : 0 < r₀) (hx : r₀ ≤ ‖x‖) (hy : r₀ ≤ ‖y‖) :
    |(‖x‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹| ≤ 2 / r₀ ^ 3 * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := hr₀.trans_le hx
  have hy0 : 0 < ‖y‖ := hr₀.trans_le hy
  have hd : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have he : (‖x‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹ =
      (‖y‖ - ‖x‖) * (1 / (‖x‖ * ‖y‖ ^ 2) + 1 / (‖x‖ ^ 2 * ‖y‖)) := by
    field_simp; ring
  have h1 : 1 / (‖x‖ * ‖y‖ ^ 2) ≤ 1 / r₀ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : r₀ ^ 3 ≤ ‖x‖ * ‖y‖ ^ 2 := by
      calc r₀ ^ 3 = r₀ * r₀ ^ 2 := by ring
        _ ≤ ‖x‖ * ‖y‖ ^ 2 := by gcongr
    linarith
  have h2 : 1 / (‖x‖ ^ 2 * ‖y‖) ≤ 1 / r₀ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : r₀ ^ 3 ≤ ‖x‖ ^ 2 * ‖y‖ := by
      calc r₀ ^ 3 = r₀ ^ 2 * r₀ := by ring
        _ ≤ ‖x‖ ^ 2 * ‖y‖ := by gcongr
    linarith
  rw [he, abs_mul, abs_sub_comm (‖y‖),
    abs_of_pos (a := 1 / (‖x‖ * ‖y‖ ^ 2) + 1 / (‖x‖ ^ 2 * ‖y‖)) (by positivity)]
  calc |‖x‖ - ‖y‖| * (1 / (‖x‖ * ‖y‖ ^ 2) + 1 / (‖x‖ ^ 2 * ‖y‖))
      ≤ ‖x - y‖ * (2 / r₀ ^ 3) := by
        have h3 : 2 / r₀ ^ 3 = 1 / r₀ ^ 3 + 1 / r₀ ^ 3 := by ring
        apply mul_le_mul hd (by linarith) (by positivity) (norm_nonneg _)
    _ = 2 / r₀ ^ 3 * ‖x - y‖ := by ring

/-- The plane components of the gauged constant form are bounded by `2|t|R/r₀²` and
`8|t|R/r₀³`-Lipschitz on the shell. -/
theorem planeComp_constGauged_bound_lip {t R r₀ : ℝ} {e f₁ f₂ : V} (he : ‖e‖ = 1)
    (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1) (hr₀ : 0 < r₀) (hR : 0 ≤ R) :
    (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      |planeComp (quadIndex 1 0) r₀ (shellTangential (fun _ : V => t • e) R) f₁ f₂ x| ≤
        2 * |t| * R / r₀ ^ 2) ∧
    (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
      |planeComp (quadIndex 1 0) r₀ (shellTangential (fun _ : V => t • e) R) f₁ f₂ x -
        planeComp (quadIndex 1 0) r₀ (shellTangential (fun _ : V => t • e) R) f₁ f₂ y| ≤
        8 * |t| * R / r₀ ^ 3 * ‖x - y‖) := by
  have hunit : ∀ x : V, r₀ ≤ ‖x‖ → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (hr₀.trans_le hx).ne']
  have hJ : ∀ u : V, |inner ℝ e (rotField 1 f₁ f₂ u)| ≤ 2 * ‖u‖ := fun u => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, one_mul]
    simpa using norm_rotField_le (ε := 1) hf₁ hf₂ u
  have hinv : ∀ x : V, r₀ ≤ ‖x‖ → (‖x‖ ^ 2)⁻¹ ≤ 1 / r₀ ^ 2 := fun x hx => by
    rw [one_div]; exact inv_anti₀ (by positivity) (by gcongr)
  refine ⟨fun x hx _ => ?_, fun x y hx _ hy _ => ?_⟩
  · rw [planeComp_constGauged hr₀ hx, abs_mul, abs_mul, abs_mul, abs_of_nonneg hR,
      abs_of_pos (a := (‖x‖ ^ 2)⁻¹) (inv_pos.2 (pow_pos (hr₀.trans_le hx) 2))]
    have h1 := hJ (‖x‖⁻¹ • x); rw [hunit x hx] at h1
    have h2 := hinv x hx
    calc |t| * R * |inner ℝ e (rotField 1 f₁ f₂ (‖x‖⁻¹ • x))| * (‖x‖ ^ 2)⁻¹
        ≤ |t| * R * 2 * (1 / r₀ ^ 2) := by gcongr; linarith
      _ = 2 * |t| * R / r₀ ^ 2 := by ring
  · rw [planeComp_constGauged hr₀ hx, planeComp_constGauged hr₀ hy]
    set u := ‖x‖⁻¹ • x; set v := ‖y‖⁻¹ • y
    have hv := hunit y hy
    have huv := norm_normalize_sub_le hr₀ hx hy
    have e1 : t * R * inner ℝ e (rotField 1 f₁ f₂ u) * (‖x‖ ^ 2)⁻¹ -
        t * R * inner ℝ e (rotField 1 f₁ f₂ v) * (‖y‖ ^ 2)⁻¹ =
        t * R * (inner ℝ e (rotField 1 f₁ f₂ (u - v)) * (‖x‖ ^ 2)⁻¹ +
          inner ℝ e (rotField 1 f₁ f₂ v) * ((‖x‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹)) := by
      rw [rotField_sub, inner_sub_right]; ring
    rw [e1, abs_mul, abs_mul, abs_of_nonneg hR]
    have k1 := hJ (u - v); have k2 := hJ v; rw [hv] at k2
    have k3 := hinv x hx
    have k4 := abs_inv_sq_sub_le hr₀ hx hy
    have hA : |inner ℝ e (rotField 1 f₁ f₂ (u - v)) * (‖x‖ ^ 2)⁻¹ +
        inner ℝ e (rotField 1 f₁ f₂ v) * ((‖x‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹)| ≤
        8 / r₀ ^ 3 * ‖x - y‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul,
        abs_of_pos (a := (‖x‖ ^ 2)⁻¹) (inv_pos.2 (pow_pos (hr₀.trans_le hx) 2))]
      have m1 : |inner ℝ e (rotField 1 f₁ f₂ (u - v))| * (‖x‖ ^ 2)⁻¹ ≤
          2 * (2 / r₀ * ‖x - y‖) * (1 / r₀ ^ 2) :=
        mul_le_mul (k1.trans (by linarith)) k3 (by positivity) (by positivity)
      have m2 : |inner ℝ e (rotField 1 f₁ f₂ v)| * |(‖x‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹| ≤
          2 * (2 / r₀ ^ 3 * ‖x - y‖) :=
        mul_le_mul (by linarith) k4 (abs_nonneg _) (by norm_num)
      have : 2 * (2 / r₀ * ‖x - y‖) * (1 / r₀ ^ 2) + 2 * (2 / r₀ ^ 3 * ‖x - y‖) =
          8 / r₀ ^ 3 * ‖x - y‖ := by field_simp; ring
      linarith
    calc |t| * R * |inner ℝ e (rotField 1 f₁ f₂ (u - v)) * (‖x‖ ^ 2)⁻¹ +
          inner ℝ e (rotField 1 f₁ f₂ v) * ((‖x‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹)|
        ≤ |t| * R * (8 / r₀ ^ 3 * ‖x - y‖) := by gcongr
      _ = 8 * |t| * R / r₀ ^ 3 * ‖x - y‖ := by ring

/-- On every circle of the shell the plane component of the gauged constant form is a
trigonometric polynomial of degree one: the angular derivative the gauge costs is visible here. -/
theorem planeComp_constGauged_circle {t R r₀ r φ : ℝ} {e f₁ f₂ : V} (hf₁ : ‖f₁‖ = 1)
    (hf₂ : ‖f₂‖ = 1) (hf₁₂ : inner ℝ f₁ f₂ = 0) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    planeComp (quadIndex 1 0) r₀ (shellTangential (fun _ : V => t • e) R) f₁ f₂
        (r • (Real.cos φ • f₁ + Real.sin φ • f₂)) =
      t * R * inner ℝ e f₂ / r ^ 2 * Real.cos φ - t * R * inner ℝ e f₁ / r ^ 2 * Real.sin φ := by
  have hr0 : 0 < r := hr₀.trans_le hr
  have hn : ‖r • (Real.cos φ • f₁ + Real.sin φ • f₂)‖ = r := by
    rw [norm_smul, norm_cos_smul_add_sin_smul hf₁ hf₂ hf₁₂, Real.norm_of_nonneg hr0.le, mul_one]
  rw [planeComp_constGauged hr₀ (by rw [hn]; exact hr), hn, smul_smul, inv_mul_cancel₀ hr0.ne',
    one_smul]
  have hf₂₁ : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, hf₁₂]
  simp only [rotField, one_smul, inner_add_left, inner_smul_left, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hf₁, hf₂, hf₁₂, hf₂₁, conj_trivial]
  field_simp
  ring

/-- The gauged constant form is in the Jackson class with tail constant `2|t|R/r₀²`, any `σ`. -/
theorem constGauged_hasOneFormJacksonBound {t R r₀ σ : ℝ} {e : V} (he : ‖e‖ = 1)
    (hr₀ : 0 < r₀) (hR : 0 ≤ R) :
    HasOneFormJacksonBound (quadIndex 1 0) (shellTangential (fun _ : V => t • e) R)
      (2 * |t| * R / r₀ ^ 2) σ r₀ R := by
  intro f₁ f₂ hf₁ hf₂ hf₁₂ r hr K
  have hr0 : 0 < r := hr₀.trans_le hr.1
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    refine ⟨fun _ => 0, fun _ => 0, fun φ => ?_⟩
    have hn : ‖r • (Real.cos φ • f₁ + Real.sin φ • f₂)‖ = r := by
      rw [norm_smul, norm_cos_smul_add_sin_smul hf₁ hf₂ hf₁₂, Real.norm_of_nonneg hr0.le,
        mul_one]
    have hb := (planeComp_constGauged_bound_lip (t := t) he hf₁ hf₂ hr₀ hR).1 _
      (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)
    simpa using hb
  · refine ⟨fun j => if j = 1 then t * R * inner ℝ e f₂ / r ^ 2 else 0,
      fun j => if j = 1 then -(t * R * inner ℝ e f₁ / r ^ 2) else 0, fun φ => ?_⟩
    rw [planeComp_constGauged_circle hf₁ hf₂ hf₁₂ hr₀ hr.1]
    have h1 : (1 : ℕ) ∈ range (K + 1) := by simp; omega
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun j _ hj => by simp [hj])]
    simp only [↓reduceIte, Nat.cast_one, one_mul]
    have : (0 : ℝ) ≤ 2 * |t| * R / r₀ ^ 2 * ((K : ℝ) + 1) ^ (-σ) := by positivity
    rw [show t * R * inner ℝ e f₂ / r ^ 2 * Real.cos φ - t * R * inner ℝ e f₁ / r ^ 2 *
        Real.sin φ - (t * R * inner ℝ e f₂ / r ^ 2 * Real.cos φ +
          -(t * R * inner ℝ e f₁ / r ^ 2) * Real.sin φ) = 0 by ring, abs_zero]
    exact this

omit [CompleteSpace V] in
theorem constForm_oneForm_data_le {t R : ℝ} {e : V} (he : ‖e‖ = 1)
    {x y : V} (hx : x ∈ Metric.sphere (0 : V) R) (hy : y ∈ Metric.sphere (0 : V) R)
    (c : AdmissibleRadialCurve R x y)
    (hmin : radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y) :
    |oneFormXRayIntegral (fun _ : V => t • e) c.γ c.γ'| ≤ 2 * |t| * R := by
  have hxR : ‖x‖ = R := by simpa using hx
  have hyR : ‖y‖ = R := by simpa using hy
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
  have hint : IntervalIntegrable (fun s => |t| * ‖c.γ' s‖) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul c.cont_deriv.norm
  have hb : ∀ s ∈ Ioc (0 : ℝ) 1, ‖inner ℝ (t • e) (c.γ' s)‖ ≤ |t| * ‖c.γ' s‖ := by
    intro s _
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hb) hint
  rw [intervalIntegral.integral_const_mul] at h1
  rw [oneFormXRayIntegral, ← Real.norm_eq_abs]
  refine h1.trans ?_
  calc |t| * ∫ s in (0 : ℝ)..1, ‖c.γ' s‖ ≤ |t| * (2 * R) :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = 2 * |t| * R := by ring

/-- **Witness with a constant form, which no continuous tangential form on the ball matches.**
In the homogeneous ball (`n ≡ 1`), `0 < r₀ < R`, `G = L = A = 1`, `σ = 2`: for every `ε' > 0`
there are the `δ₀ > 0` of `curved_herglotz_oneForm_shell_gauge_stability`, `t > 0` and
`δ ≤ δ₀` such that `ω ≡ t a` meets EVERY hypothesis of that theorem. Its gauge is
`φ = t (R - ‖x‖) ⟨x̂, a⟩`, which has an angular part, so the gauged form
`(t R/‖x‖)(a - ⟨x̂, a⟩ x̂)` is the angular derivative of the data (`shellTangential_const`) and its
plane components are degree-one trigonometric polynomials on circles. The gauged form is not
zero (`‖ω̃ (r₀ b)‖ = t R/r₀`) and the conclusion holds. -/
theorem constForm_shell_gauge_example {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R) {a b : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ∀ ε' > 0, ∃ δ₀ > 0, ∃ t > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
      ContDiffOn ℝ 1 (fun _ : V => t • a) (shellNbhd r₀ R) ∧
      inner ℝ ((fun _ : V => t • a) (r₀ • a)) (r₀ • a) ≠ 0 ∧
      (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
          |planeComp (quadIndex 1 0) r₀ (shellTangential (fun _ : V => t • a) R) e₁ e₂ x| ≤ 1) ∧
      (∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |planeComp (quadIndex 1 0) r₀ (shellTangential (fun _ : V => t • a) R) e₁ e₂ x -
            planeComp (quadIndex 1 0) r₀ (shellTangential (fun _ : V => t • a) R) e₁ e₂ y| ≤
            1 * ‖x - y‖) ∧
      HasOneFormJacksonBound (quadIndex 1 0) (shellTangential (fun _ : V => t • a) R) 1 2 r₀ R ∧
      (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
        ∀ c : AdmissibleRadialCurve R x y,
          radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
          (∀ s ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ s‖) →
          |oneFormXRayIntegral (fun _ : V => t • a) c.γ c.γ'| ≤ rho (quadIndex 1 0) r₀ * δ) ∧
      ‖shellTangential (fun _ : V => t • a) R (r₀ • b)‖ = t * R / r₀ ∧
      ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        ‖shellTangential (fun _ : V => t • a) R x‖ ≤ ε' * (quadIndex 1 0 ‖x‖ ^ 2 * ‖x‖) := by
  intro ε' hε'
  have hr0 := hr₀.1
  obtain ⟨δ₀, hδ₀, hmain⟩ := curved_herglotz_oneForm_shell_gauge_stability (V := V) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 0) hR one_pos le_rfl) hr₀ 1 1 1 2
    (by norm_num) (by norm_num) ε' hε'
  set t := min (min (r₀ ^ 2 / (8 * R)) (r₀ ^ 3 / (8 * R))) (δ₀ * r₀ / (2 * R)) with htdef
  have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ht1 : t ≤ r₀ ^ 2 / (8 * R) := (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : t ≤ r₀ ^ 3 / (8 * R) := (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : t ≤ δ₀ * r₀ / (2 * R) := min_le_right _ _
  set δ := 2 * t * R / r₀ with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδdef, div_le_iff₀ hr0]
    rw [le_div_iff₀ (by positivity)] at ht3
    linarith
  have hrho : rho (quadIndex 1 0) r₀ * δ = 2 * t * R := by
    simp only [rho, quadIndex, hδdef]; field_simp; ring
  set ω : V → V := fun _ => t • a
  have hcd : ContDiffOn ℝ 1 ω (shellNbhd r₀ R) := contDiffOn_const
  have hGc : 2 * |t| * R / r₀ ^ 2 ≤ 1 := by
    rw [abs_of_pos ht, div_le_one (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ht1; nlinarith [mul_pos ht hR]
  have hLc : 8 * |t| * R / r₀ ^ 3 ≤ 1 := by
    rw [abs_of_pos ht, div_le_one (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ht2; nlinarith [mul_pos ht hR]
  have hG : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        |planeComp (quadIndex 1 0) r₀ (shellTangential ω R) e₁ e₂ x| ≤ 1 :=
    fun e₁ e₂ he₁ he₂ _ x hx1 hx2 =>
      ((planeComp_constGauged_bound_lip (t := t) ha he₁ he₂ hr0 hR.le).1 x hx1 hx2).trans hGc
  have hL : ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
        |planeComp (quadIndex 1 0) r₀ (shellTangential ω R) e₁ e₂ x -
          planeComp (quadIndex 1 0) r₀ (shellTangential ω R) e₁ e₂ y| ≤ 1 * ‖x - y‖ :=
    fun e₁ e₂ he₁ he₂ _ x y hx1 hx2 hy1 hy2 =>
      ((planeComp_constGauged_bound_lip (t := t) ha he₁ he₂ hr0 hR.le).2 x y hx1 hx2 hy1
        hy2).trans (mul_le_mul_of_nonneg_right hLc (norm_nonneg _))
  have hJk : HasOneFormJacksonBound (quadIndex 1 0) (shellTangential ω R) 1 2 r₀ R := by
    intro e₁ e₂ he₁ he₂ he₁₂ r hr K
    obtain ⟨u, v, huv⟩ := constGauged_hasOneFormJacksonBound (t := t) (σ := 2) ha hr0 hR.le
      e₁ e₂ he₁ he₂ he₁₂ r hr K
    exact ⟨u, v, fun φ => (huv φ).trans
      (mul_le_mul_of_nonneg_right hGc (by positivity))⟩
  have hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
        (∀ s ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ s‖) →
        |oneFormXRayIntegral ω c.γ c.γ'| ≤ rho (quadIndex 1 0) r₀ * δ := by
    intro x hx y hy c hmin _
    rw [hrho]
    have := constForm_oneForm_data_le (t := t) ha hx hy c hmin
    rwa [abs_of_pos ht] at this
  have hra : ‖r₀ • a‖ = r₀ := by rw [norm_smul, ha, mul_one, Real.norm_of_nonneg hr0.le]
  have hrb : ‖r₀ • b‖ = r₀ := by rw [norm_smul, hb, mul_one, Real.norm_of_nonneg hr0.le]
  have hnt : inner ℝ (ω (r₀ • a)) (r₀ • a) ≠ 0 := by
    simp only [ω, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
    positivity
  have hnorm : ‖shellTangential ω R (r₀ • b)‖ = t * R / r₀ := by
    have hb0 : r₀ • b ≠ 0 := norm_pos_iff.1 (by rw [hrb]; exact hr0)
    rw [shellTangential_const hb0, hrb]
    have : inner ℝ (r₀ • b) a = 0 := by rw [real_inner_smul_left, real_inner_comm, hab, mul_zero]
    rw [this, zero_div, zero_smul, sub_zero, norm_smul, ha, mul_one,
      Real.norm_of_nonneg (by positivity)]
  exact ⟨δ₀, hδ₀, t, ht, δ, hδ, hδδ₀, hcd, hnt, hG, hL, hJk, hdata, hnorm,
    hmain ω δ hcd hG hL hJk hdata hδ hδδ₀⟩

end WholeShell

end MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D
