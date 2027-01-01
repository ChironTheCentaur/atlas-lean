/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D

/-!
# The (S) row: a launch kept by the cut is shallow for the confinement lemma (tensor rigidity)

Row "`W′ ≠ 0 ⇒ (S)`" of REVIEW_L_CONFINE (PAPER_L_CONFINE step 3, C-c). At a cap point `w`
(height `x = xc w > 0`, `ρ = ρc w`, `q = qc w`) the scattering launch `a = Σ vᵢ Vᵢ(w)`,
`v = (λ, cos θ, sin θ)`, has physical velocity `V = DΨ_w a`. With the unit normal
`n = O û(w)` (the gradient of `X = ‖· + d x₀‖ − s₀` at `Ψ w`):

* `inner_n_fderiv_launch`: the normal speed is `⟪n, V⟫ = x² λ` (exact);
* `norm_tan_launch_ge`: the tangential part has `‖V − ⟪n, V⟫ n‖ ≥ ρ q² x`;
* `shallow_sq_lt`: the algebra. If `x λ² < 3κ` with `κ = ρ² q⁴ m / 2` (this is
  `BendPositivity3D.kappaBend`, with `m` its `margin`), then `N² < (3/2) m x T²` for the normal and
  tangential speeds `N = x² λ`, `T ≥ ρ q² x`, and the same after any rescaling `V ↦ s V`;
* `hasDerivAt_X`: the wiring fact `X′(0) = ⟪n, γ′(0)⟫` for any curve through `Ψ w`;
* `shallowS_of_cut`: **the row.** If the cut weight keeps the launch (`W′ ≠ 0`), then for every
  `s > 0` (take `s = G(V, V)^{-1/2}`, the unit-speed launch `γ′ 0 = s V`):
  `⟪n, s V⟫² < (3/2) · m · x · ‖s V − ⟪n, s V⟫ n‖²`.

This is the form of (S) that the cut delivers: `X′(0)² < (3/2) m x ‖γ′_tan(0)‖²`, with the
Euclidean tangential part of the launch and no ellipticity constant. It is NOT the paper's
`X′(0)² < m v₀² x` with `v₀ = 1/√B`: that form loses `2 c_G / (3 B) < 1` and does not follow from
the cut (`S_ROW.md`, end/unitfam). For the confinement lemma's `hS : u² < 2 m' x` take
`m' = (3/4) m ‖γ′_tan(0)‖²`; its bend side then needs `X″ ≥ (3/4) m ‖γ′_tan(0)‖²` on the
confinement interval (the 25% slack absorbs the speed drift and the cross terms).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnitFamShallow3D

open Real
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D (qc qc_pos qc_le_one frame_launch_apply
  fderiv_Ψ_apply norm_fderiv_Ψ_ge)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeightCut)
open MathlibExt.Analysis.Scattering.LaunchStayPositive3D (shallow_of_ownBendWeightCut_ne_zero)

/-- **The algebra of the row.** `x λ² < 3κ`, `κ = A² m / 2` and `x A ≤ T` (`A ≥ 0`) give
`(s x² λ)² < (3/2) m x (s T)²` for every `s > 0`. -/
theorem shallow_sq_lt {x lam κ m A T s : ℝ} (hx : 0 < x) (hA : 0 ≤ A) (hκ : κ = A ^ 2 * m / 2)
    (hT : x * A ≤ T) (hW : x * lam ^ 2 < 3 * κ) (hs : 0 < s) :
    (s * (x ^ 2 * lam)) ^ 2 < 3 / 2 * m * x * (s * T) ^ 2 := by
  have hκpos : 0 < κ := by nlinarith [sq_nonneg lam]
  have hm : 0 < m := by
    by_contra h; push Not at h
    have : A ^ 2 * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) h
    linarith
  have hxA : 0 ≤ x * A := mul_nonneg hx.le hA
  have hT2 : (x * A) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hxA hT 2
  -- `x⁴ λ² = x³ (x λ²) < 3 κ x³ = (3/2) m x (x A)²`
  have h1 : (x ^ 2 * lam) ^ 2 < 3 / 2 * m * x * (x * A) ^ 2 := by
    have hx3 : 0 < x ^ 3 := by positivity
    have := mul_lt_mul_of_pos_left hW hx3
    rw [hκ] at this
    nlinarith
  have h2 : 3 / 2 * m * x * (x * A) ^ 2 ≤ 3 / 2 * m * x * T ^ 2 := by
    have : 0 ≤ 3 / 2 * m * x := by positivity
    exact mul_le_mul_of_nonneg_left hT2 this
  have hs2 : 0 < s ^ 2 := by positivity
  calc (s * (x ^ 2 * lam)) ^ 2 = s ^ 2 * (x ^ 2 * lam) ^ 2 := by ring
    _ < s ^ 2 * (3 / 2 * m * x * T ^ 2) := mul_lt_mul_of_pos_left (h1.trans_le h2) hs2
    _ = 3 / 2 * m * x * (s * T) ^ 2 := by ring

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-- The scattering launch vector in box coordinates. -/
abbrev launchVec (w : E3) (lam θ : ℝ) : E3 :=
  ∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i

lemma inner_uhat_lift (w : E3) : inner ℝ (uhat w) (lift w) = √(1 + w 1 ^ 2 + w 2 ^ 2) := by
  have hS := sqrt_one_add_pos w
  have : uhat w = (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ • lift w := rfl
  rw [this, inner_smul_left, real_inner_self_eq_norm_sq, norm_lift]
  simp only [conj_trivial]
  field_simp

lemma inner_uhat_tan (w : E3) (a1 a2 : ℝ) :
    inner ℝ (uhat w) (a1 • e 1 + a2 • e 2) =
      (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ * (w 1 * a1 + w 2 * a2) := by
  have : uhat w = (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ • lift w := rfl
  rw [this, inner_smul_left]
  simp [lift, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, e,
    EuclideanSpace.inner_single_right]
  left; ring

/-- `DΨ_w a` splits into the normal part `ρ a₀ n` and a part orthogonal to `n = O û(w)`. -/
lemma inner_n_fderiv (w a : E3) :
    inner ℝ (O (uhat w)) (fderiv ℝ (Ψ O r d η) w a) = ρc r d η w * a 0 := by
  rw [fderiv_Ψ_apply, LinearIsometryEquiv.inner_map_map]
  set S := √(1 + w 1 ^ 2 + w 2 ^ 2)
  have hS : 0 < S := sqrt_one_add_pos w
  have hq : qc w = S⁻¹ := rfl
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_uhat,
    inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, inner_uhat_tan,
    inner_uhat_lift, hq]
  have hS2 : S ^ 2 = 1 + w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (one_add_sq_pos w).le
  field_simp
  rw [hS2]; ring

/-- **The normal speed of a scattering launch**: `⟪n, DΨ_w a⟫ = x² λ`. -/
theorem inner_n_fderiv_launch (hs : 0 < s₀ r d η) (w : E3) (lam θ : ℝ) :
    inner ℝ (O (uhat w)) (fderiv ℝ (Ψ O r d η) w (launchVec (r := r) (d := d) (η := η) w lam θ)) =
      xc r d η w ^ 2 * lam := by
  rw [inner_n_fderiv, launchVec, frame_launch_apply]
  have hρ := ρc_pos hs w
  simp only [Matrix.cons_val_zero]
  field_simp

/-- **The tangential speed of a scattering launch**: `‖V − ⟪n, V⟫ n‖ ≥ ρ q² x` for
`V = DΨ_w a`. -/
theorem norm_tan_launch_ge (hs : 0 < s₀ r d η) (w : E3) (lam θ : ℝ) :
    ρc r d η w * qc w ^ 2 * xc r d η w ≤
      ‖fderiv ℝ (Ψ O r d η) w (launchVec (r := r) (d := d) (η := η) w lam θ) -
        inner ℝ (O (uhat w)) (fderiv ℝ (Ψ O r d η) w (launchVec (r := r) (d := d) (η := η) w lam θ)) •
          O (uhat w)‖ := by
  set a := launchVec (r := r) (d := d) (η := η) w lam θ
  set L := fderiv ℝ (Ψ O r d η) w
  set a' : E3 := a - a 0 • e 0
  have hnorm : L (e 0) = ρc r d η w • O (uhat w) := by
    rw [fderiv_Ψ_apply]; simp [e, e_apply]
  have hsplit : L a - inner ℝ (O (uhat w)) (L a) • O (uhat w) = L a' := by
    rw [inner_n_fderiv]
    simp only [a', map_sub, map_smul, hnorm, smul_smul]
    ring_nf
  rw [hsplit]
  have ha : a = WithLp.toLp 2 ![xc r d η w ^ 2 / ρc r d η w * lam, xc r d η w * Real.cos θ,
      xc r d η w * Real.sin θ] := frame_launch_apply w lam θ
  have ha' : xc r d η w ≤ ‖a'‖ := by
    rw [EuclideanSpace.norm_eq]
    apply Real.le_sqrt_of_sq_le
    simp only [a', ha, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e,
      e_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    norm_num
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hρq : 0 ≤ ρc r d η w * qc w ^ 2 := by
    have := ρc_pos hs w; have := qc_pos w; positivity
  calc ρc r d η w * qc w ^ 2 * xc r d η w ≤ ρc r d η w * qc w ^ 2 * ‖a'‖ :=
        mul_le_mul_of_nonneg_left ha' hρq
    _ ≤ ‖L a'‖ := norm_fderiv_Ψ_ge hs w a'

/-- **The wiring row `X′(0) = ⟪n, γ′(0)⟫`.** Along any curve through `Ψ w` with `γ′(0) = v`, the
boundary function `X = ‖· + d x₀‖ − s₀` has derivative `⟪O û(w), v⟫` at `0` (`∇X = n` there). -/
theorem hasDerivAt_X {γ : ℝ → E3} {v : E3} (hs : 0 < s₀ r d η) {w : E3}
    (h0 : γ 0 = Ψ O r d η w) (hγ : HasDerivAt γ v 0) :
    HasDerivAt (fun t => ‖γ t + d • x₀ O r‖ - s₀ r d η) (inner ℝ (O (uhat w)) v) 0 := by
  have hne : γ 0 + d • x₀ O r ≠ 0 := by
    rw [h0, Ψ_add]; intro h
    have := congrArg norm h
    rw [norm_smul, LinearIsometryEquiv.norm_map, norm_uhat, norm_zero, mul_one,
      Real.norm_of_nonneg (ρc_pos hs w).le] at this
    exact (ρc_pos hs w).ne' this
  have hpos : 0 < ‖γ 0 + d • x₀ O r‖ ^ 2 := by positivity
  have h1 := ((hγ.add_const (d • x₀ O r)).norm_sq).sqrt hpos.ne'
  have h2 := h1.sub_const (s₀ r d η)
  have hfun : (fun t => ‖γ t + d • x₀ O r‖ - s₀ r d η) =
      fun t => √(‖γ t + d • x₀ O r‖ ^ 2) - s₀ r d η := by
    funext t; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  convert h2 using 1
  have hρ := ρc_pos hs w
  rw [Real.sqrt_sq (norm_nonneg _), h0, Ψ_add, norm_smul, LinearIsometryEquiv.norm_map, norm_uhat,
    mul_one, Real.norm_of_nonneg hρ.le, inner_smul_left]
  simp only [conj_trivial]
  field_simp

/-- **The (S) row.** A launch at height `x = xc w > 0` that the cut weight keeps, with bend
`κ = ρ² / (1 + |y|²)² · m / 2` (`BendPositivity3D.kappaBend`, `m` its margin), is shallow in the
form `X′(0)² < (3/2) m x ‖γ′_tan(0)‖²` for the launch velocity `s V` at any speed `s > 0`. -/
theorem shallowS_of_cut {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    (hs : 0 < s₀ r d η) {w : E3} (hx : 0 < xc r d η w) {lam θ κ m sp : ℝ} (hm : 0 < m)
    (hκ : κ = ρc r d η w ^ 2 / (1 + w 1 ^ 2 + w 2 ^ 2) ^ 2 * m / 2)
    (hW : ownBendWeightCut F S χ ζ (xc r d η w) κ lam ≠ 0) (hsp : 0 < sp) :
    inner ℝ (O (uhat w)) (sp • fderiv ℝ (Ψ O r d η) w (launchVec (r := r) (d := d) (η := η) w lam θ)) ^ 2 <
      3 / 2 * m * xc r d η w *
        ‖sp • fderiv ℝ (Ψ O r d η) w (launchVec (r := r) (d := d) (η := η) w lam θ) -
          inner ℝ (O (uhat w))
              (sp • fderiv ℝ (Ψ O r d η) w (launchVec (r := r) (d := d) (η := η) w lam θ)) •
            O (uhat w)‖ ^ 2 := by
  set V := fderiv ℝ (Ψ O r d η) w (launchVec (r := r) (d := d) (η := η) w lam θ)
  set A := ρc r d η w * qc w ^ 2
  have hA : 0 ≤ A := by have := ρc_pos hs w; have := qc_pos w; positivity
  have hq4 : qc w ^ 4 = ((1 + w 1 ^ 2 + w 2 ^ 2) ^ 2)⁻¹ := by
    have hS2 : √(1 + w 1 ^ 2 + w 2 ^ 2) ^ 2 = 1 + w 1 ^ 2 + w 2 ^ 2 :=
      Real.sq_sqrt (one_add_sq_pos w).le
    simp only [qc, inv_pow]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hS2]
  have hκA : κ = A ^ 2 * m / 2 := by
    rw [hκ]; simp only [A, mul_pow, ← pow_mul, hq4]; ring
  have hκpos : 0 < κ := by
    rw [hκA]
    have : 0 < A := by have := ρc_pos hs w; have := qc_pos w; positivity
    positivity
  have hsh := shallow_of_ownBendWeightCut_ne_zero hζ hκpos hW
  have hT := norm_tan_launch_ge (O := O) hs w lam θ
  have hN : inner ℝ (O (uhat w)) (sp • V) = sp * (xc r d η w ^ 2 * lam) := by
    rw [inner_smul_right, inner_n_fderiv_launch hs]
  have hTs : ‖sp • V - inner ℝ (O (uhat w)) (sp • V) • O (uhat w)‖ =
      sp * ‖V - inner ℝ (O (uhat w)) V • O (uhat w)‖ := by
    rw [inner_smul_right, ← smul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hsp.le]
  rw [hTs, hN]
  exact shallow_sq_lt hx hA hκA (by linarith [hT]) hsh hsp
