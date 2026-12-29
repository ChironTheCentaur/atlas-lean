/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

/-! # Radial lens rigidity for Snell-parametrized angle data

A radial medium `n(r)` on the ball of radius `R`, `ρ(r) = r n(r)`. On paper, a geodesic of
`n(‖x‖)² |dx|²` entering the sphere `‖x‖ = R` at inclination `α ∈ (0, π/2)` to the inward normal
has ray parameter `p = ρ(R) sin α` (Snell–Clairaut) and leaves the sphere at the angle
`rayAngle n R (ρ(R) sin α)` from its entry point. Here that is the DEFINITION of the data:
`scatAngle n R α := rayAngle n R (ρ(R) sin α)` and the boundary relation
`lensRel n R x α y :⇔ angle x y = scatAngle n R α` on the sphere. Nothing below derives it from the
curves of `HerglotzRadialBoundaryRigidity3D`; so "equal scattering relations" here means equal
angle data in Snell's variable (`scatAngle_eq_of_lensRel`).

* `rayAngle_scaleIdx`: `rayAngle (c n) R (c p) = rayAngle n R p` for `c > 0`, so
  `scatAngle_scaleIdx`: the Snell-parametrized angle data cannot see a constant factor of `n`
  (`lens_data_scaling_ambiguity`, `quadIndex_lens_ambiguity`).
* `lens_rigidity_normalized`: if `n₁(R) = n₂(R)` and the scattering angles agree on
  `(0, π/2)`, then `n₁ = n₂` on `[0, R]`. This is `rayAngle_determines_index`
  (Herglotz–Wiechert uniqueness) in Snell's variable.
* `lens_rigidity_up_to_scale`: equal scattering angles alone give `n₁ = c n₂`, `c > 0`.
* `lens_rigidity_3D`, `lens_rigidity_3D_normalized`: the same, stated for `lensRel` on the sphere
  of a real inner product space of dimension at least `2`.
* `lens_rigidity_3D_of_one_distance`: one equal Riemannian boundary distance (`radialBdryDist`, a
  genuinely geometric quantity from `HerglotzRadialBoundaryRigidity3D`) pins `c = 1`.

The new content beyond `rayAngle_determines_index` is the scale ambiguity and its resolution by
one boundary distance. Classical on paper (Herglotz 1907, Wiechert–Geiger 1910; the lens and
boundary rigidity question in general: Michel 1981, Croke, Wen, Stefanov–Uhlmann). Not covered: the
Snell–Clairaut law for the minimizing curves (their entry inclination), and the uniqueness of
minimizers with a given entry direction that a geometric scattering relation would need. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Scaling -/

/-- The index `c n`. -/
def scaleIdx (c : ℝ) (n : ℝ → ℝ) : ℝ → ℝ := fun r => c * n r

theorem rho_scaleIdx (c : ℝ) (n : ℝ → ℝ) (r : ℝ) : rho (scaleIdx c n) r = c * rho n r := by
  simp only [rho, scaleIdx]; ring

theorem turn_scaleIdx {c : ℝ} (hc : 0 < c) (n : ℝ → ℝ) (R p : ℝ) :
    turn (scaleIdx c n) R (c * p) = turn n R p := by
  unfold turn
  congr 1
  ext r
  simp only [mem_ofPred_eq, rho_scaleIdx, mul_le_mul_iff_right₀ hc]

theorem sqrt_scale_sub {c a b : ℝ} (hc : 0 < c) :
    √((c * a) ^ 2 - (c * b) ^ 2) = c * √(a ^ 2 - b ^ 2) := by
  rw [show (c * a) ^ 2 - (c * b) ^ 2 = c ^ 2 * (a ^ 2 - b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- **Scaling invariance of the angle data.** -/
theorem rayAngle_scaleIdx {c : ℝ} (hc : 0 < c) (n : ℝ → ℝ) (R p : ℝ) :
    rayAngle (scaleIdx c n) R (c * p) = rayAngle n R p := by
  unfold rayAngle
  rw [turn_scaleIdx hc]
  have hfun : ∀ r, 1 / (r * √(rho (scaleIdx c n) r ^ 2 - (c * p) ^ 2)) =
      c⁻¹ * (1 / (r * √(rho n r ^ 2 - p ^ 2))) := by
    intro r
    rw [rho_scaleIdx, sqrt_scale_sub hc]
    simp only [one_div, mul_inv]; ring
  simp_rw [hfun, integral_const_mul]
  field_simp

/-- The time data scale by `c`. -/
theorem rayTime_scaleIdx {c : ℝ} (hc : 0 < c) (n : ℝ → ℝ) (R p : ℝ) :
    rayTime (scaleIdx c n) R (c * p) = c * rayTime n R p := by
  unfold rayTime
  rw [turn_scaleIdx hc]
  have hfun : ∀ r, rho (scaleIdx c n) r ^ 2 / (r * √(rho (scaleIdx c n) r ^ 2 - (c * p) ^ 2)) =
      c * (rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2))) := by
    intro r
    rw [rho_scaleIdx, sqrt_scale_sub hc]
    rcases eq_or_ne (r * √(rho n r ^ 2 - p ^ 2)) 0 with h0 | h0
    · have : r * (c * √(rho n r ^ 2 - p ^ 2)) = 0 := by
        rw [mul_left_comm, h0, mul_zero]
      rw [this, h0, div_zero, div_zero, mul_zero]
    · field_simp
  simp_rw [hfun, integral_const_mul]
  ring

/-! ## The data only see `n` on `[0, R]` -/

theorem turn_congr {n₁ n₂ : ℝ → ℝ} {R : ℝ} (h : EqOn n₁ n₂ (Icc 0 R)) (p : ℝ) :
    turn n₁ R p = turn n₂ R p := by
  unfold turn
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨hr, hle⟩ => ⟨hr, by simpa [rho, h hr] using hle⟩,
    fun ⟨hr, hle⟩ => ⟨hr, by simpa [rho, h hr] using hle⟩⟩

theorem rayAngle_congr {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (h : EqOn n₁ n₂ (Icc 0 R))
    {p : ℝ} (hp : 0 ≤ p) : rayAngle n₁ R p = rayAngle n₂ R p := by
  unfold rayAngle
  rw [turn_congr h]
  refine congrArg (2 * p * ·) (setIntegral_congr_fun measurableSet_Ioo fun r hr => by
    have hrI : r ∈ Icc 0 R := ⟨(turn_nonneg hR hp).trans hr.1.le, hr.2.le⟩
    simp only [rho, h hrI])

theorem rayTime_congr {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (h : EqOn n₁ n₂ (Icc 0 R))
    {p : ℝ} (hp : 0 ≤ p) : rayTime n₁ R p = rayTime n₂ R p := by
  unfold rayTime
  rw [turn_congr h]
  refine congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioo fun r hr => by
    have hrI : r ∈ Icc 0 R := ⟨(turn_nonneg hR hp).trans hr.1.le, hr.2.le⟩
    simp only [rho, h hrI])

/-! ## Scattering angle -/

/-- The scattering angle in Snell's variable: `rayAngle n R (ρ(R) sin α)`, the boundary angle that
the Snell–Clairaut law predicts for the ray entering at inclination `α` (a definition, not derived
from curves). -/
def scatAngle (n : ℝ → ℝ) (R α : ℝ) : ℝ := rayAngle n R (rho n R * Real.sin α)

/-- **The scattering angle cannot see a constant factor.** -/
theorem scatAngle_scaleIdx {c : ℝ} (hc : 0 < c) (n : ℝ → ℝ) (R α : ℝ) :
    scatAngle (scaleIdx c n) R α = scatAngle n R α := by
  unfold scatAngle
  rw [rho_scaleIdx, mul_assoc, rayAngle_scaleIdx hc]

/-- The ray parameters `(0, ρ(R))` are exactly the `ρ(R) sin α` for `α ∈ (0, π/2)`. -/
theorem exists_incl_of_mem {P p : ℝ} (hp : p ∈ Ioo 0 P) :
    ∃ α ∈ Ioo 0 (π / 2), P * Real.sin α = p := by
  have hP : 0 < P := hp.1.trans hp.2
  have hq : p / P ∈ Ioo 0 1 := ⟨div_pos hp.1 hP, (div_lt_one hP).2 hp.2⟩
  refine ⟨Real.arcsin (p / P), ⟨Real.arcsin_pos.2 hq.1, ?_⟩, ?_⟩
  · exact (Real.arcsin_lt_pi_div_two).2 hq.2
  · rw [Real.sin_arcsin (by linarith [hq.1]) hq.2.le]; field_simp

/-- **Normalized lens rigidity.** Two continuous radial indices satisfying Herglotz's condition
with the same boundary value `n(R)` and the same scattering angles agree on `[0, R]`. -/
theorem lens_rigidity_normalized {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hRR : n₁ R = n₂ R)
    (hdata : ∀ α ∈ Ioo 0 (π / 2), scatAngle n₁ R α = scatAngle n₂ R α) :
    EqOn n₁ n₂ (Icc 0 R) := by
  have hrho : rho n₁ R = rho n₂ R := by simp [rho, hRR]
  refine rayAngle_determines_index hR hn₁ hn₂ hm₁ hm₂ hrho fun p hp => ?_
  obtain ⟨α, hα, hαp⟩ := exists_incl_of_mem hp
  have h := hdata α hα
  unfold scatAngle at h
  rwa [← hrho, hαp] at h

theorem scaleIdx_continuousOn {c : ℝ} {n : ℝ → ℝ} {s : Set ℝ} (h : ContinuousOn n s) :
    ContinuousOn (scaleIdx c n) s :=
  continuousOn_const.mul h

theorem scaleIdx_strictMonoOn {c : ℝ} (hc : 0 < c) {n : ℝ → ℝ} {s : Set ℝ}
    (h : StrictMonoOn (rho n) s) : StrictMonoOn (rho (scaleIdx c n)) s := by
  intro a ha b hb hab
  simp only [rho_scaleIdx]
  exact mul_lt_mul_of_pos_left (h ha hb hab) hc

theorem index_R_pos {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hm : StrictMonoOn (rho n) (Icc 0 R)) :
    0 < n R := by
  have := hm ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR
  rw [rho_zero, rho] at this
  exact pos_of_mul_pos_right this hR.le

/-- **Lens rigidity up to scale.** Equal scattering angles determine the index up to a positive
constant factor: `n₁ = c n₂` on `[0, R]` with `c = n₁(R) / n₂(R)`. -/
theorem lens_rigidity_up_to_scale {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hdata : ∀ α ∈ Ioo 0 (π / 2), scatAngle n₁ R α = scatAngle n₂ R α) :
    ∃ c : ℝ, 0 < c ∧ EqOn n₁ (scaleIdx c n₂) (Icc 0 R) := by
  have h₁ := index_R_pos hR hm₁
  have h₂ := index_R_pos hR hm₂
  set c := n₁ R / n₂ R with hcdef
  have hc : 0 < c := div_pos h₁ h₂
  refine ⟨c, hc, lens_rigidity_normalized hR hn₁ (scaleIdx_continuousOn hn₂) hm₁
    (scaleIdx_strictMonoOn hc hm₂) ?_ fun α hα => ?_⟩
  · simp only [scaleIdx, hcdef]; field_simp
  · rw [scatAngle_scaleIdx hc]; exact hdata α hα

/-- **The constant factor is a true ambiguity**: the homogeneous media `n = 1` and `n = 2` have
the same scattering angles but differ. -/
theorem lens_data_scaling_ambiguity (R : ℝ) :
    (∀ α, scatAngle (fun _ => (1 : ℝ)) R α = scatAngle (fun _ => (2 : ℝ)) R α) ∧
      (fun _ : ℝ => (1 : ℝ)) R ≠ (fun _ : ℝ => (2 : ℝ)) R := by
  refine ⟨fun α => ?_, by norm_num⟩
  have h : (fun _ : ℝ => (2 : ℝ)) = scaleIdx 2 (fun _ => (1 : ℝ)) := by
    funext r; simp [scaleIdx]
  rw [h, scatAngle_scaleIdx two_pos]

/-! ## The scattering relation on the sphere -/

/-- The boundary relation PREDICTED by the Snell–Clairaut law: `x, y` on the sphere `‖x‖ = R`
with `y` at angle `rayAngle n R (ρ(R) sin α)` from `x`. Defined by this formula in `n`, not from
the curves of `HerglotzRadialBoundaryRigidity3D`; no travel times. -/
def lensRel (n : ℝ → ℝ) (R : ℝ) (x : V) (α : ℝ) (y : V) : Prop :=
  ‖x‖ = R ∧ ‖y‖ = R ∧ angle x y = scatAngle n R α

omit [CompleteSpace V] in
/-- Two points of the sphere of radius `R` at angle `θ ∈ (0, π)`. -/
theorem exists_sphere_pair_angle' {R θ : ℝ} (hR : 0 < R) (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0) (hθ : θ ∈ Ioo 0 π) :
    ∃ x y : V, ‖x‖ = R ∧ ‖y‖ = R ∧ angle x y = θ := by
  set x₀ : V := R • e₁
  set yθ : V := R • (Real.cos θ • e₁ + Real.sin θ • e₂)
  have hx₀ : ‖x₀‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, he₁, mul_one]
  have hyθ : ‖yθ‖ = R := by
    have hu : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 := by
      have hsq : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          he₁, he₂, he₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
        linarith [Real.sin_sq_add_cos_sq θ]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
    rw [norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one]
  refine ⟨x₀, yθ, hx₀, hyθ, ?_⟩
  have hcos : Real.cos (angle x₀ yθ) = Real.cos θ := by
    rw [cos_angle, hx₀, hyθ, inner_smul_left, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁, he₁₂]
    simp only [conj_trivial, one_pow, mul_one, mul_zero, add_zero]
    field_simp
  exact Real.injOn_cos ⟨angle_nonneg x₀ yθ, angle_le_pi x₀ yθ⟩ ⟨hθ.1.le, hθ.2.le⟩ hcos

theorem incl_param_mem {n : ℝ → ℝ} {R α : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    (hα : α ∈ Ioo 0 (π / 2)) : rho n R * Real.sin α ∈ Ioo 0 (rho n R) := by
  have hP := h.rho_R_pos hR
  have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
  have hs1 : Real.sin α < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hα.1, pi_pos]) le_rfl hα.2
  exact ⟨mul_pos hP hs0, by nlinarith⟩

theorem scatAngle_mem {n : ℝ → ℝ} {R α : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    (hα : α ∈ Ioo 0 (π / 2)) : scatAngle n R α ∈ Ioo 0 π :=
  (h.exists_angle_inv hR).1 _ (incl_param_mem hR h hα)

omit [CompleteSpace V] in
/-- Agreeing scattering relations give agreeing scattering angles. -/
theorem scatAngle_eq_of_lensRel {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (h₁ : IsSimpleHerglotzRadial n₁ R)
    (hrel : ∀ x y : V, ∀ α ∈ Ioo 0 (π / 2), lensRel n₁ R x α y → lensRel n₂ R x α y) :
    ∀ α ∈ Ioo 0 (π / 2), scatAngle n₁ R α = scatAngle n₂ R α := by
  intro α hα
  obtain ⟨x, y, hx, hy, hang⟩ :=
    exists_sphere_pair_angle' hR e₁ e₂ he₁ he₂ he₁₂ (scatAngle_mem hR h₁ hα)
  obtain ⟨-, -, h2⟩ := hrel x y α hα ⟨hx, hy, hang⟩
  rw [← hang, h2]

omit [CompleteSpace V] in
/-- **3D lens rigidity up to scale.** In a real inner product space of dimension at least `2`
(an orthonormal pair `e₁, e₂`), two simple Herglotz radial media whose scattering relations agree
on the sphere `‖x‖ = R` satisfy `n₁ = c n₂` on `[0, R]` for a constant `c > 0`.
Here the scattering relation is `lensRel` (Snell–Clairaut
parametrization of the angle data), equivalent to equal angle data by `scatAngle_eq_of_lensRel`. -/
theorem lens_rigidity_3D {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R)
    (hrel : ∀ x y : V, ∀ α ∈ Ioo 0 (π / 2), lensRel n₁ R x α y → lensRel n₂ R x α y) :
    ∃ c : ℝ, 0 < c ∧ EqOn n₁ (scaleIdx c n₂) (Icc 0 R) :=
  lens_rigidity_up_to_scale hR h₁.cont h₂.cont (h₁.strictMono hR) (h₂.strictMono hR)
    (scatAngle_eq_of_lensRel hR e₁ e₂ he₁ he₂ he₁₂ h₁ hrel)

omit [CompleteSpace V] in
/-- **3D lens rigidity with the boundary value.** With `n₁(R) = n₂(R)` the scattering relation
determines the index on `[0, R]`.
Here the scattering relation is `lensRel` (Snell–Clairaut
parametrization of the angle data), equivalent to equal angle data by `scatAngle_eq_of_lensRel`. -/
theorem lens_rigidity_3D_normalized {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R) (hRR : n₁ R = n₂ R)
    (hrel : ∀ x y : V, ∀ α ∈ Ioo 0 (π / 2), lensRel n₁ R x α y → lensRel n₂ R x α y) :
    EqOn n₁ n₂ (Icc 0 R) :=
  lens_rigidity_normalized hR h₁.cont h₂.cont (h₁.strictMono hR) (h₂.strictMono hR) hRR
    (scatAngle_eq_of_lensRel hR e₁ e₂ he₁ he₂ he₁₂ h₁ hrel)

theorem rayTime_pos {n : ℝ → ℝ} {R p : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    (hp : p ∈ Ioo 0 (rho n R)) : 0 < rayTime n R p := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  obtain ⟨-, -, -, -, hfin, hA⟩ := smooth_herglotz_integrability hR h.cont hρd hρ'c hρ'pos hp
  have h1 := (rayTime_div_rayAngle_mem hR h.cont (h.strictMono hR) hp hfin hA).1
  rw [le_div_iff₀ hA] at h1
  exact lt_of_lt_of_le (mul_pos hp.1 hA) h1

theorem boundaryDist_eq_rayTime {n : ℝ → ℝ} {R α : ℝ} {x y : V} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) (hα : α ∈ Ioo 0 (π / 2)) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hang : angle x y = scatAngle n R α) :
    radialBdryDist n R x y = rayTime n R (rho n R * Real.sin α) := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := h.exists_rho_deriv
  exact radialBdryDist_eq_rayTime hR h.cont hρd hρ'c hρ'pos h.angle_strictAnti.antitoneOn
    (incl_param_mem hR h hα) (scatAngle_mem hR h hα).2 hx hy hang

/-- **One boundary distance pins the scale.** If the scattering relations agree and the
Riemannian boundary distances agree for one pair `x, y` with `lensRel n₁ R x α₀ y`, then
`n₁ = n₂` on `[0, R]`.
Here the scattering relation is `lensRel` (Snell–Clairaut
parametrization of the angle data), equivalent to equal angle data by `scatAngle_eq_of_lensRel`. -/
theorem lens_rigidity_3D_of_one_distance {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R)
    (hrel : ∀ x y : V, ∀ α ∈ Ioo 0 (π / 2), lensRel n₁ R x α y → lensRel n₂ R x α y)
    {α₀ : ℝ} (hα₀ : α₀ ∈ Ioo 0 (π / 2)) {x₀ y₀ : V} (h₀ : lensRel n₁ R x₀ α₀ y₀)
    (hdist : radialBdryDist n₁ R x₀ y₀ = radialBdryDist n₂ R x₀ y₀) :
    EqOn n₁ n₂ (Icc 0 R) := by
  obtain ⟨c, hc, hEq⟩ := lens_rigidity_3D hR e₁ e₂ he₁ he₂ he₁₂ h₁ h₂ hrel
  obtain ⟨hx, hy, hang₁⟩ := h₀
  obtain ⟨-, -, hang₂⟩ := hrel x₀ y₀ α₀ hα₀ ⟨hx, hy, hang₁⟩
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have hρR : rho n₁ R = c * rho n₂ R := by
    rw [← rho_scaleIdx]; simp only [rho, hEq hRmem]
  set p₂ := rho n₂ R * Real.sin α₀ with hp₂def
  have hp₂ := incl_param_mem hR h₂ hα₀
  have hT₁ : rayTime n₁ R (rho n₁ R * Real.sin α₀) = c * rayTime n₂ R p₂ := by
    rw [hρR, mul_assoc, rayTime_congr hR.le hEq (by nlinarith [hp₂.1]), rayTime_scaleIdx hc]
  have hd := hdist
  rw [boundaryDist_eq_rayTime hR h₁ hα₀ hx hy hang₁, boundaryDist_eq_rayTime hR h₂ hα₀ hx hy hang₂,
    hT₁] at hd
  have hTpos := rayTime_pos hR h₂ hp₂
  have hc1 : c = 1 := by
    have : (c - 1) * rayTime n₂ R p₂ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hTpos.ne'
  intro r hr
  rw [hEq hr, hc1]; simp [scaleIdx]

/-! ## A strongly curved witness -/

theorem scaleIdx_quadIndex (c a b : ℝ) :
    scaleIdx c (quadIndex a b) = quadIndex (c * a) (c * b) := by
  funext r; simp only [scaleIdx, quadIndex]; ring

omit [CompleteSpace V] in
/-- **Sharp ambiguity for a strongly curved medium**: `n = 1 + 10 r²` and `3 n = 3 + 30 r²`
are both simple Herglotz media, have the same scattering relation on every sphere, and differ. -/
theorem quadIndex_lens_ambiguity {R : ℝ} (hR : 0 < R) :
    IsSimpleHerglotzRadial (quadIndex 1 10) R ∧ IsSimpleHerglotzRadial (quadIndex 3 30) R ∧
      (∀ (x y : V) (α : ℝ),
        lensRel (quadIndex 1 10) R x α y ↔ lensRel (quadIndex 3 30) R x α y) ∧
      quadIndex 1 10 R ≠ quadIndex 3 30 R := by
  refine ⟨quadIndex_isSimpleHerglotzRadial hR one_pos (by norm_num),
    quadIndex_isSimpleHerglotzRadial hR (by norm_num) (by norm_num), fun x y α => ?_, ?_⟩
  · have h : quadIndex 3 30 = scaleIdx 3 (quadIndex 1 10) := by
      rw [scaleIdx_quadIndex]; norm_num
    simp only [lensRel, h, scatAngle_scaleIdx three_pos]
  · simp only [quadIndex]
    nlinarith [sq_nonneg R]

/-- **Concrete 3D lens rigidity**: a simple Herglotz radial medium on the ball of radius `R` in
`ℝ³` with the scattering relation of `n₀(r) = 1 + 10 r²` and the same boundary value is `n₀`.
Here the scattering relation is `lensRel` (Snell–Clairaut
parametrization of the angle data), equivalent to equal angle data by `scatAngle_eq_of_lensRel`. -/
theorem quadIndex_lens_rigidity_3D_example {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) (hRR : n R = 1 + 10 * R ^ 2)
    (hrel : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ α ∈ Ioo 0 (π / 2),
      lensRel n R x α y → lensRel (quadIndex 1 10) R x α y) :
    ∀ r ∈ Icc 0 R, n r = 1 + 10 * r ^ 2 := fun r hr =>
  lens_rigidity_3D_normalized hR (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left]) h
    (quadIndex_isSimpleHerglotzRadial hR one_pos (by norm_num)) (by simp [quadIndex, hRR])
    hrel hr

end MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D
