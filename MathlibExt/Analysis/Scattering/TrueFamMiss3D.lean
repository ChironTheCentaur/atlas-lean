/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D
public import MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D

/-!
# The miss condition of the witness chart (5d step 6, witness family)

On the witness charts `chart₁ η`, `η ∈ (0, 1/40]`, the affine geodesic (a straight line after
`Ψ`) of every launch with `|λ| < 1/2` from a base point with `x > 0`, `‖Ψ z‖ ≤ 1 + 4η` misses
the closed inner ball `‖· + d x₀‖ ≤ s₀` (`missη`), and while it is in the closed ball
`‖·‖ ≤ 1 + 4η` it stays in the half-space `capH` where `Φ = Ψ⁻¹` is defined
(`capH_of_shellη`). This is the miss condition (A3 of
REVIEW_FAMILY_PLAN_SECOND) in the witness form `(2 s₀ + x) q⁴ > x λ²`, `q` the gnomonic cosine
(`HANDOFF_FAMILY.md`, herglotz-d1/t3-scat-4f/5d/step6).

`qc`, `inner_e0_uhat`, `norm_Ψ_sq`, `fderiv_Ψ_apply` and `norm_fderiv_Ψ_ge` are copied verbatim from
`ShellLaunchSlopeCap3D` (atlas-lean draft #1785, thread "Prove exit slopes for tensor rigidity"),
which is not on this branch; they should be deduplicated when both land.

No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.TrueFamMiss3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-! ## Copied from `ShellLaunchSlopeCap3D` (#1785) -/

/-- `q = (1 + y₁² + y₂²)^{-1/2}`, the cosine of the gnomonic angle. -/
def qc (w : E3) : ℝ := (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹

lemma qc_pos (w : E3) : 0 < qc w := inv_pos.2 (Real.sqrt_pos.2 (one_add_sq_pos w))

lemma qc_le_one (w : E3) : qc w ≤ 1 := by
  unfold qc
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)])

/-- **The derivative of `Ψ` along `a`**: `DΨ_w a = O(ρ a₀ û + ρ û′)` with
`û′ = q (0, a₁, a₂) - q³ (y₁ a₁ + y₂ a₂) (1, y₁, y₂)`. -/
theorem fderiv_Ψ_apply (w a : E3) :
    fderiv ℝ (Ψ O r d η) w a = O ((ρc r d η w * a 0) • uhat w + ρc r d η w •
      (qc w • (a 1 • e 1 + a 2 • e 2) +
        (-(qc w ^ 3 * (w 1 * a 1 + w 2 * a 2))) • lift w)) := by
  have hℓ : HasDerivAt (fun t : ℝ => w + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add w
  have hΨd : HasFDerivAt (Ψ O r d η) (fderiv ℝ (Ψ O r d η) w) (w + (0 : ℝ) • a) := by
    simpa using ((contDiff_Ψ (O := O) (r := r) (d := d) (η := η) (n := 1)).differentiable
      one_ne_zero w).hasFDerivAt
  have h1 := hΨd.comp_hasDerivAt (0 : ℝ) hℓ
  -- the pieces along the line
  have hSd : HasDerivAt (fun t : ℝ => 1 + (w 1 + t * a 1) ^ 2 + (w 2 + t * a 2) ^ 2)
      (2 * w 1 * a 1 + 2 * w 2 * a 2) 0 := by
    have h1' := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 1)).const_add (w 1)).fun_pow' 2
    have h2' := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 2)).const_add (w 2)).fun_pow' 2
    convert (h1'.const_add 1).add h2' using 1
    norm_num [Finset.sum_range_succ]
    ring
  set S : ℝ → ℝ := fun t => 1 + (w 1 + t * a 1) ^ 2 + (w 2 + t * a 2) ^ 2 with hSdef
  have hS0 : S 0 = 1 + w 1 ^ 2 + w 2 ^ 2 := by simp [hSdef]
  have hSpos : 0 < S 0 := by rw [hS0]; exact one_add_sq_pos w
  have hsq0 : 0 < √(S 0) := Real.sqrt_pos.2 hSpos
  have hq : HasDerivAt (fun t => (√(S t))⁻¹)
      (-((2 * w 1 * a 1 + 2 * w 2 * a 2) / (2 * √(S 0))) / √(S 0) ^ 2) 0 :=
    (hSd.sqrt hSpos.ne').inv hsq0.ne'
  have hlift : HasDerivAt (fun t : ℝ => lift (w + t • a)) (a 1 • e 1 + a 2 • e 2) 0 := by
    have : (fun t : ℝ => lift (w + t • a)) =
        fun t : ℝ => lift w + t • (a 1 • e 1 + a 2 • e 2) := by
      funext t
      simp only [lift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, smul_add,
        mul_smul]
      abel
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a 1 • e 1 + a 2 • e 2)).const_add (lift w)
  have hu : HasDerivAt (fun t : ℝ => uhat (w + t • a))
      ((√(S 0))⁻¹ • (a 1 • e 1 + a 2 • e 2) +
        (-((2 * w 1 * a 1 + 2 * w 2 * a 2) / (2 * √(S 0))) / √(S 0) ^ 2) • lift w) 0 := by
    have := hq.smul hlift
    convert this using 1
    · funext t; simp [uhat, hSdef]
    · simp
  have hOu := O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hu
  have hρl : HasDerivAt (fun t : ℝ => ρc r d η (w + t • a)) (ρc r d η w * a 0) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).mul_const (a 0)).const_add (w 0)).exp.const_mul
      (s₀ r d η)
    convert this using 1
    · funext t; simp [ρc]
    · simp only [zero_mul, add_zero, one_mul, ρc]; ring
  have h2 := (hρl.smul hOu).const_add (-(d • x₀ O r))
  have heq : (fun t : ℝ => Ψ O r d η (w + t • a)) = fun t : ℝ =>
      -(d • x₀ O r) + ρc r d η (w + t • a) •
        (O.toContinuousLinearEquiv.toContinuousLinearMap ∘ fun t => uhat (w + t • a)) t := by
    funext t; simp [Ψ]
  have h1' : HasDerivAt (fun t : ℝ => Ψ O r d η (w + t • a)) (fderiv ℝ (Ψ O r d η) w a) 0 := h1
  rw [heq] at h1'
  rw [h1'.unique h2]
  have hqS : qc w = (√(S 0))⁻¹ := by rw [hS0]; rfl
  simp only [Function.comp_apply, zero_smul, add_zero,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_add,
    map_smul, hqS, smul_add, smul_smul]
  set σ := √(S 0)
  have hσ : σ ≠ 0 := hsq0.ne'
  module

/-- **The inverse Lipschitz bound of `Ψ`**: `ρ q² ‖a‖ ≤ ‖DΨ_w a‖` (`q = qc w`). -/
theorem norm_fderiv_Ψ_ge (hs : 0 < s₀ r d η) (w a : E3) :
    ρc r d η w * qc w ^ 2 * ‖a‖ ≤ ‖fderiv ℝ (Ψ O r d η) w a‖ := by
  rw [fderiv_Ψ_apply, LinearIsometryEquiv.norm_map]
  set ρ := ρc r d η w
  set q := qc w
  have hρ : 0 < ρ := ρc_pos hs w
  have hq0 : 0 < q := qc_pos w
  have hq1 : q ≤ 1 := qc_le_one w
  have hS := one_add_sq_pos w
  have hq2 : q ^ 2 * (1 + w 1 ^ 2 + w 2 ^ 2) = 1 := by
    simp only [q, qc, inv_pow, Real.sq_sqrt hS.le]; field_simp
  have huq : uhat w = q • lift w := rfl
  set B := w 1 * a 1 + w 2 * a 2
  -- the squared norm in coordinates
  have hN : ‖(ρ * a 0) • uhat w + ρ • (q • (a 1 • e 1 + a 2 • e 2) + (-(q ^ 3 * B)) • lift w)‖ ^ 2
      = ρ ^ 2 * (a 0 ^ 2 - q ^ 4 * B ^ 2 + q ^ 2 * (a 1 ^ 2 + a 2 ^ 2)) := by
    rw [huq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_apply_zero, lift_apply_one,
      lift_apply_two, e_apply, Real.norm_eq_abs, sq_abs]
    norm_num
    linear_combination (ρ ^ 2 * (a 0 - q ^ 2 * B) ^ 2) * hq2
  have hcs : B ^ 2 ≤ (w 1 ^ 2 + w 2 ^ 2) * (a 1 ^ 2 + a 2 ^ 2) := by
    nlinarith [sq_nonneg (w 1 * a 2 - w 2 * a 1)]
  have hqw : q ^ 4 * (w 1 ^ 2 + w 2 ^ 2) = q ^ 2 - q ^ 4 := by linear_combination q ^ 2 * hq2
  have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hA : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hlow : (ρ * q ^ 2 * ‖a‖) ^ 2 ≤
      ‖(ρ * a 0) • uhat w + ρ • (q • (a 1 • e 1 + a 2 • e 2) + (-(q ^ 3 * B)) • lift w)‖ ^ 2 := by
    rw [hN, mul_pow, mul_pow, hA]
    have h4 : q ^ 4 * B ^ 2 ≤ (q ^ 2 - q ^ 4) * (a 1 ^ 2 + a 2 ^ 2) := by
      rw [← hqw, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have ha0 : q ^ 4 * a 0 ^ 2 ≤ a 0 ^ 2 := by nlinarith [sq_nonneg (a 0)]
    have : (q ^ 2) ^ 2 = q ^ 4 := by ring
    rw [this]
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    nlinarith [mul_le_mul_of_nonneg_left h4 hρ2, mul_le_mul_of_nonneg_left ha0 hρ2]
  exact (abs_le_of_sq_le_sq' hlow (norm_nonneg _)).2

lemma inner_e0_uhat (w : E3) : inner ℝ (e 0) (uhat w) = qc w := by
  simp [uhat, inner_smul_right, lift, inner_add_right, e, qc, EuclideanSpace.inner_single_left]

/-- **The centred radius on a polar cap**: `‖Ψ w‖² = ρ² - 2 d r ρ q + d² r²`. -/
theorem norm_Ψ_sq (hs : 0 < s₀ r d η) (hr : 0 ≤ r) (w : E3) :
    ‖Ψ O r d η w‖ ^ 2 =
      ρc r d η w ^ 2 - 2 * d * r * ρc r d η w * qc w + d ^ 2 * r ^ 2 := by
  have hρ := ρc_pos hs w
  have hx := norm_x₀ (O := O) hr
  have hin : inner ℝ (x₀ O r) (O (uhat w)) = r * qc w := by
    rw [x₀, inner_smul_left, LinearIsometryEquiv.inner_map_map, inner_e0_uhat]; simp
  have hu : ‖O (uhat w)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_uhat]
  have hin' : inner ℝ (O (uhat w)) (x₀ O r) = r * qc w := by rw [real_inner_comm]; exact hin
  rw [Ψ, neg_add_eq_sub, ← neg_sub, norm_neg, norm_sub_sq_real, norm_smul, norm_smul, hu,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ, inner_smul_left, inner_smul_right]
  rw [hin, hx]
  simp only [RCLike.conj_to_real, mul_one]
  rw [mul_pow, sq_abs]
  ring


/-! ## The radial row against the centre of the inner sphere -/

/-- `⟪Ψ w + d x₀, DΨ_w a⟫ = ρ² a₀` (the inner sphere is a level set of `w₀`). -/
theorem inner_q_fderiv (hs : 0 < s₀ r d η) (w a : E3) :
    inner ℝ (Ψ O r d η w + d • x₀ O r) (fderiv ℝ (Ψ O r d η) w a) = ρc r d η w ^ 2 * a 0 := by
  have hℓ : HasDerivAt (fun t : ℝ => w + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add w
  have hΨd : HasFDerivAt (Ψ O r d η) (fderiv ℝ (Ψ O r d η) w) (w + (0 : ℝ) • a) := by
    simpa using ((contDiff_Ψ (O := O) (r := r) (d := d) (η := η) (n := 1)).differentiable
      one_ne_zero w).hasFDerivAt
  have h1 := ((hΨd.comp_hasDerivAt (0 : ℝ) hℓ).add_const (d • x₀ O r)).norm_sq
  have hf : (fun t : ℝ => ‖(Ψ O r d η ∘ fun t => w + t • a) t + d • x₀ O r‖ ^ 2) =
      fun t : ℝ => s₀ r d η ^ 2 * rexp (2 * (w 0 + t * a 0)) := by
    funext t
    simp only [Function.comp_apply]
    rw [norm_Ψ_add hs, ρc, mul_pow, ← Real.exp_nat_mul]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hf] at h1
  have h2 : HasDerivAt (fun t : ℝ => s₀ r d η ^ 2 * rexp (2 * (w 0 + t * a 0)))
      (s₀ r d η ^ 2 * (rexp (2 * w 0) * (2 * a 0))) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a 0)).const_add (w 0)).const_mul 2).exp
    simpa using this.const_mul (s₀ r d η ^ 2)
  have := h1.unique h2
  simp only [Function.comp_apply, zero_smul, add_zero] at this
  rw [ρc, mul_pow, ← Real.exp_nat_mul]
  push_cast
  linarith

/-- The box velocity of a scattering-frame launch: `Σ vᵢ Vᵢ(w)` with `v = (λ, cos θ, sin θ)`. -/
lemma frame_launch_apply (w : E3) (lam θ : ℝ) :
    (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i • frame r d η w i) =
      WithLp.toLp 2 ![xc r d η w ^ 2 / ρc r d η w * lam, xc r d η w * Real.cos θ,
        xc r d η w * Real.sin θ] := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_three, frame, scale, e, mul_comm]


/-! ## The witness charts `chart₁ η`, `η ∈ (0, 1/40]` -/

open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (O₁)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (capH)

/-- The outer radius `r + η₂ = 1 + 4η` of the witness chart `chart₁ η`. -/
abbrev Rη (η : ℝ) : ℝ := 1 + 4 * η

/-- The outer radius at `η = 1/40`. -/
abbrev R40 : ℝ := Rη (1 / 40)

lemma x₀_O₁ : x₀ O₁ 1 = e 0 := by simp [x₀, O₁]

lemma norm_e0 : ‖e 0‖ = 1 := by simp [e]

lemma s₀η (η : ℝ) : s₀ 1 (1 / 5) η = 6 / 5 - η := by norm_num [s₀]

section AnyHeight

variable {η : ℝ} (hη : η ∈ Ioc 0 (1 / 40))
include hη

lemma s₀η_ge : 47 / 40 ≤ s₀ 1 (1 / 5) η := by rw [s₀η η]; linarith [hη.2]

lemma hsη : 0 < s₀ 1 (1 / 5) η := by linarith [s₀η_ge hη]

/-- On `‖Ψ‖ ≤ 1 + 4η` the centred radius is at most `13/10`. -/
lemma ρc_leη {w : E3} (hn : ‖Ψ O₁ 1 (1 / 5) η w‖ ≤ Rη η) :
    ρc 1 (1 / 5) η w ≤ 13 / 10 := by
  have h := norm_add_le (Ψ O₁ 1 (1 / 5) η w) ((1 / 5 : ℝ) • x₀ O₁ 1)
  rw [norm_Ψ_add (hsη hη), norm_smul, x₀_O₁, norm_e0, Real.norm_of_nonneg (by norm_num)] at h
  linarith [hη.2]

lemma xc_leη {w : E3} (hn : ‖Ψ O₁ 1 (1 / 5) η w‖ ≤ Rη η) :
    xc 1 (1 / 5) η w ≤ 1 / 8 := by
  have h := norm_add_le (Ψ O₁ 1 (1 / 5) η w) ((1 / 5 : ℝ) • x₀ O₁ 1)
  rw [norm_Ψ_add (hsη hη), norm_smul, x₀_O₁, norm_e0, Real.norm_of_nonneg (by norm_num),
    ρc_eq, s₀η η] at h
  linarith [hη.2]

/-- The gnomonic cosine on the closed cap is at least `2/5`. -/
lemma qc_geη {w : E3} (hx : 0 < xc 1 (1 / 5) η w)
    (hn : ‖Ψ O₁ 1 (1 / 5) η w‖ ≤ Rη η) : 2 / 5 ≤ qc w := by
  have hsq := norm_Ψ_sq (O := O₁) (hsη hη) zero_le_one w
  have hρ : ρc 1 (1 / 5) η w = 6 / 5 - η + xc 1 (1 / 5) η w := by
    rw [ρc_eq, s₀η η]
  have hn2 : ‖Ψ O₁ 1 (1 / 5) η w‖ ^ 2 ≤ Rη η ^ 2 := by
    have := norm_nonneg (Ψ O₁ 1 (1 / 5) η w)
    nlinarith
  rw [hsq, hρ] at hn2
  have hq0 := qc_pos w
  have h1 := hη.1
  have h2 := hη.2
  by_contra hlt
  have hlt := not_le.1 hlt
  have hρp : (0 : ℝ) < 6 / 5 - η + xc 1 (1 / 5) η w := by linarith
  nlinarith [mul_lt_mul_of_pos_left hlt hρp]

/-- **The miss condition of the witness chart `chart₁ η`, `η ∈ (0, 1/40]`.** A launch with
`|λ| < 1/2` from a base point with `x > 0`, `‖Ψ z‖ ≤ 1 + 4η` has a straight line after `Ψ` that
misses the closed inner ball: `‖Ψ z + x₀/5 + s u‖ > s₀` for every `s`,
`u = DΨ_z (Σ launch_i V_i(z))`. -/
theorem missη {z : E3} {lam θ : ℝ} (hx : 0 < xc 1 (1 / 5) η z)
    (hn : ‖Ψ O₁ 1 (1 / 5) η z‖ ≤ Rη η) (hlam : |lam| < 1 / 2) (s : ℝ) :
    s₀ 1 (1 / 5) η < ‖Ψ O₁ 1 (1 / 5) η z + (1 / 5 : ℝ) • x₀ O₁ 1 +
      s • fderiv ℝ (Ψ O₁ 1 (1 / 5) η) z
        (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i •
          frame 1 (1 / 5) η z i)‖ := by
  set W := ∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i •
    frame 1 (1 / 5) η z i with hWdef
  set u := fderiv ℝ (Ψ O₁ 1 (1 / 5) η) z W
  set q := Ψ O₁ 1 (1 / 5) η z + (1 / 5 : ℝ) • x₀ O₁ 1
  set S := s₀ 1 (1 / 5) η with hSdef
  set ρ := ρc 1 (1 / 5) η z
  set x := xc 1 (1 / 5) η z
  have hS : 47 / 40 ≤ S := s₀η_ge hη
  have hρ : ρ = S + x := by simp only [ρ, x, S]; rw [ρc_eq]
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hq : ‖q‖ = ρ := norm_Ψ_add (hsη hη) z
  -- the radial row
  have hW0 : W 0 = x ^ 2 / ρ * lam := by
    rw [hWdef, frame_launch_apply]; rfl
  have hB : inner ℝ q u = ρ * x ^ 2 * lam := by
    rw [inner_q_fderiv (hsη hη), hW0]
    change ρ ^ 2 * (x ^ 2 / ρ * lam) = _
    field_simp
  -- the speed
  have hWn : x ≤ ‖W‖ := by
    rw [hWdef, frame_launch_apply, EuclideanSpace.norm_eq]
    apply Real.le_sqrt_of_sq_le
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (x ^ 2 / ρ * lam)]
  have hqc := qc_geη hη hx hn
  have hu := norm_fderiv_Ψ_ge (O := O₁) (hsη hη) z W
  have hA : ρ * (2 / 5) ^ 2 * x ≤ ‖u‖ := by
    calc ρ * (2 / 5) ^ 2 * x ≤ ρ * qc z ^ 2 * ‖W‖ := by gcongr
      _ ≤ ‖u‖ := hu
  have hxle := xc_leη hη hn
  have hl2 : lam ^ 2 < 1 / 4 := by
    have := abs_lt.1 hlam; nlinarith
  -- `‖q + s u‖² = ρ² + 2 s B + s² A`
  have hexp : ‖q + s • u‖ ^ 2 = ρ ^ 2 + 2 * s * (ρ * x ^ 2 * lam) + s ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, hB, norm_smul, hq, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  set A := ‖u‖ ^ 2
  have hApos : ρ ^ 2 * (4 / 25) ^ 2 * x ^ 2 ≤ A := by
    have h0 : 0 ≤ ρ * (2 / 5) ^ 2 * x := by positivity
    have := pow_le_pow_left₀ h0 hA 2
    nlinarith
  have hAp : 0 < A := lt_of_lt_of_le (by positivity) hApos
  -- `A (ρ² - s₀²) > B²`
  have hkey : (ρ * x ^ 2 * lam) ^ 2 < A * (ρ ^ 2 - S ^ 2) := by
    have hd : ρ ^ 2 - S ^ 2 = x * (2 * S + x) := by rw [hρ]; ring
    rw [hd]
    have h1 : (ρ * x ^ 2 * lam) ^ 2 = ρ ^ 2 * x ^ 3 * (x * lam ^ 2) := by ring
    have h2 : x * lam ^ 2 < (4 / 25) ^ 2 * (2 * S + x) := by nlinarith
    have h3 : 0 < ρ ^ 2 * x ^ 3 := by positivity
    calc (ρ * x ^ 2 * lam) ^ 2 = ρ ^ 2 * x ^ 3 * (x * lam ^ 2) := h1
      _ < ρ ^ 2 * x ^ 3 * ((4 / 25) ^ 2 * (2 * S + x)) := mul_lt_mul_of_pos_left h2 h3
      _ = (ρ ^ 2 * (4 / 25) ^ 2 * x ^ 2) * (x * (2 * S + x)) := by ring
      _ ≤ A * (x * (2 * S + x)) := by gcongr
  have hsq : S ^ 2 < ‖q + s • u‖ ^ 2 := by
    rw [hexp]
    have : A * (ρ ^ 2 + 2 * s * (ρ * x ^ 2 * lam) + s ^ 2 * A) =
        (A * s + ρ * x ^ 2 * lam) ^ 2 + (A * ρ ^ 2 - (ρ * x ^ 2 * lam) ^ 2) := by ring
    by_contra hle
    have hle := not_lt.1 hle
    have := mul_le_mul_of_nonneg_left hle hAp.le
    nlinarith [sq_nonneg (A * s + ρ * x ^ 2 * lam)]
  have hn0 := norm_nonneg (q + s • u)
  nlinarith

/-- **The shell lies in the half-space of `Φ`.** -/
lemma capH_of_shellη {p : E3} (hn : ‖p‖ ≤ Rη η)
    (hs : s₀ 1 (1 / 5) η < ‖p + (1 / 5 : ℝ) • x₀ O₁ 1‖) : p ∈ capH O₁ 1 (1 / 5) := by
  have hexp : ‖p + (1 / 5 : ℝ) • x₀ O₁ 1‖ ^ 2 = ‖p‖ ^ 2 + 2 / 5 * p 0 + 1 / 25 := by
    rw [norm_add_sq_real, x₀_O₁, inner_smul_right, norm_smul, norm_e0]
    simp [e, EuclideanSpace.inner_single_right]
    ring
  have hS := s₀η_ge hη
  have h1 : (47 / 40 : ℝ) ^ 2 < ‖p + (1 / 5 : ℝ) • x₀ O₁ 1‖ ^ 2 := by
    have := norm_nonneg (p + (1 / 5 : ℝ) • x₀ O₁ 1); nlinarith
  have hR : Rη η ≤ 11 / 10 := by unfold Rη; linarith [hη.2]
  have h2 : ‖p‖ ^ 2 ≤ (11 / 10) ^ 2 := by have := norm_nonneg p; nlinarith
  have hp0 : 0 < p 0 := by rw [hexp] at h1; nlinarith
  change 0 < (p + (1 / 5 : ℝ) • x₀ O₁ 1) 0
  rw [x₀_O₁]
  simp [e]
  linarith

end AnyHeight

/-! ## The case `η = 1/40` -/

lemma hη40' : (1 / 40 : ℝ) ∈ Ioc 0 (1 / 40) := ⟨by norm_num, le_rfl⟩

lemma s₀40 : s₀ 1 (1 / 5) (1 / 40) = 47 / 40 := by norm_num [s₀]

lemma hs40' : 0 < s₀ 1 (1 / 5) (1 / 40) := hsη hη40'

lemma qc_ge40 {w : E3} (hx : 0 < xc 1 (1 / 5) (1 / 40) w)
    (hn : ‖Ψ O₁ 1 (1 / 5) (1 / 40) w‖ ≤ R40) : 2 / 5 ≤ qc w := qc_geη hη40' hx hn

/-- The miss condition at `η = 1/40` (`missη`). -/
theorem miss40 {z : E3} {lam θ : ℝ} (hx : 0 < xc 1 (1 / 5) (1 / 40) z)
    (hn : ‖Ψ O₁ 1 (1 / 5) (1 / 40) z‖ ≤ R40) (hlam : |lam| < 1 / 2) (s : ℝ) :
    47 / 40 < ‖Ψ O₁ 1 (1 / 5) (1 / 40) z + (1 / 5 : ℝ) • x₀ O₁ 1 +
      s • fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) z
        (∑ i, (WithLp.toLp 2 ![lam, Real.cos θ, Real.sin θ] : E3) i •
          frame 1 (1 / 5) (1 / 40) z i)‖ := by
  rw [← s₀40]; exact missη hη40' hx hn hlam s

end MathlibExt.Analysis.Scattering.TrueFamMiss3D
