/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BendFloorChart3D
public import MathlibExt.Analysis.Scattering.TrueFamMiss3D

/-!
# The tangential speed floor from the `G`-energy (5d step 6, `hspeed` of the bend floor)

The frame ODE of a polar cap chart is the geodesic equation of `Ψ^*G`, so along a geodesic the
`G`-energy `E = G(Ψ γ)(DΨ W, DΨ W)` of `W = Σ vᵢ Vᵢ(γ)` is constant; the frame speed is not
(REVIEW_1799 / reviewer 03:13Z). This file turns a constant energy into the lower bound
`|μ|² = v₁² + v₂² ≥ m` that `BendFloorChart3D.bend_floor_class` takes as `hspeed`:

* `norm_fderiv_Ψ_le`: `‖DΨ_w a‖ ≤ ρ ‖a‖`.
* `norm_frame_sum_sq`: `‖Σ vᵢ Vᵢ(w)‖² = x⁴ v₀² / ρ² + x² (v₁² + v₂²)`.
* `energy_le` / `energy_launch_ge`: `E ≤ B (x⁴ v₀² + x² ρ² |μ|²)` where `G ≤ B`, and at a launch
  `v = (λ, cos θ, sin θ)`: `E ≥ c ρ² x² / (1 + |y|²)²` where `G ≥ c`.
* `speed_floor_real`: if `E` at time `t` equals `E` at the launch, `x(t) ≤ x(0)` and the normal
  `G`-speed `x⁴ v₀² ≤ N` has `B N ≤ c a₀ x₀² / 2`, then `c a₀ ≤ 2 B ρ(t)² |μ(t)|²`.
* `speed_floor`: the chart statement, `|μ|² ≥ m := c ρlo² / (2 Q B P²)`. The hypothesis is on the
  normal `G`-speed `x⁴ v₀²`, not on `v₀` (REVIEW_1799_SECOND N1: `v₀` is unbounded deep in a dip).

The energy identity itself (constancy along the family) is a hypothesis here: it is a property of
the family (`UnitFamChr3D.energy_const` of #1800 in ambient coordinates). No mathematical novelty
is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set

noncomputable section

namespace MathlibExt.Analysis.Scattering.SpeedFloor3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.TrueFamMiss3D (qc qc_pos qc_le_one fderiv_Ψ_apply)
open MathlibExt.Analysis.Scattering.BendPositivity3D (norm_fderiv_Ψ_tan_ge)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-- **`DΨ` is at most `ρ`**: `‖DΨ_w a‖ ≤ ρ(w) ‖a‖`. -/
theorem norm_fderiv_Ψ_le (w a : E3) :
    ‖fderiv ℝ (Ψ O r d η) w a‖ ^ 2 ≤ ρc r d η w ^ 2 * ‖a‖ ^ 2 := by
  rw [fderiv_Ψ_apply, LinearIsometryEquiv.norm_map]
  set ρ := ρc r d η w
  set q := qc w
  have hq0 : 0 < q := qc_pos w
  have hq1 : q ≤ 1 := qc_le_one w
  have hS : 0 < 1 + w 1 ^ 2 + w 2 ^ 2 := by positivity
  have hq2 : q ^ 2 * (1 + w 1 ^ 2 + w 2 ^ 2) = 1 := by
    simp only [q, qc, inv_pow, Real.sq_sqrt hS.le]; field_simp
  have huq : uhat w = q • lift w := rfl
  set B := w 1 * a 1 + w 2 * a 2
  have hN : ‖(ρ * a 0) • uhat w + ρ • (q • (a 1 • e 1 + a 2 • e 2) + (-(q ^ 3 * B)) • lift w)‖ ^ 2
      = ρ ^ 2 * (a 0 ^ 2 - q ^ 4 * B ^ 2 + q ^ 2 * (a 1 ^ 2 + a 2 ^ 2)) := by
    rw [huq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_apply_zero, lift_apply_one,
      lift_apply_two, e_apply, Real.norm_eq_abs, sq_abs]
    norm_num
    linear_combination (ρ ^ 2 * (a 0 - q ^ 2 * B) ^ 2) * hq2
  have hA : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hN, hA]
  have hq2' : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1
  have h1 : q ^ 2 * (a 1 ^ 2 + a 2 ^ 2) ≤ a 1 ^ 2 + a 2 ^ 2 := by
    nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
  have h2 : 0 ≤ q ^ 4 * B ^ 2 := by positivity
  have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  nlinarith [mul_le_mul_of_nonneg_left h1 hρ2, mul_nonneg hρ2 h2]

/-- The frame combination in coordinates. -/
lemma frame_sum_apply (w v : E3) (k : Fin 3) :
    (∑ i, v i • frame r d η w i) k = v k * scale r d η w k := by
  fin_cases k <;> simp [Fin.sum_univ_three, frame, e]

/-- **The Euclidean size of a frame combination**:
`‖Σ vᵢ Vᵢ(w)‖² = x⁴ v₀² / ρ² + x² (v₁² + v₂²)`. -/
theorem norm_frame_sum_sq (w v : E3) :
    ‖∑ i, v i • frame r d η w i‖ ^ 2 =
      xc r d η w ^ 4 * v 0 ^ 2 / ρc r d η w ^ 2 + xc r d η w ^ 2 * (v 1 ^ 2 + v 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, frame_sum_apply, scale]
  norm_num
  ring

/-- **Upper bound of the energy**: where `G ≤ B`, `E ≤ B (x⁴ v₀² + x² ρ² |μ|²)`. -/
theorem energy_le (hs : 0 < s₀ r d η) {G : E3 →L[ℝ] E3 →L[ℝ] ℝ} {B : ℝ}
    (hB : ∀ a, G a a ≤ B * ‖a‖ ^ 2) (hB0 : 0 ≤ B) (w v : E3) :
    G (fderiv ℝ (Ψ O r d η) w (∑ i, v i • frame r d η w i))
        (fderiv ℝ (Ψ O r d η) w (∑ i, v i • frame r d η w i)) ≤
      B * (xc r d η w ^ 4 * v 0 ^ 2 + xc r d η w ^ 2 * ρc r d η w ^ 2 * (v 1 ^ 2 + v 2 ^ 2)) := by
  refine (hB _).trans (mul_le_mul_of_nonneg_left ?_ hB0)
  refine (norm_fderiv_Ψ_le (O := O) w _).trans (le_of_eq ?_)
  rw [norm_frame_sum_sq]
  have hρ : 0 < ρc r d η w := ρc_pos hs w
  field_simp

/-- **Lower bound of the energy at a launch** `v = (λ, cos θ, sin θ)`: where `G ≥ c`,
`E ≥ c ρ² x² / (1 + |y|²)²`. -/
theorem energy_launch_ge {G : E3 →L[ℝ] E3 →L[ℝ] ℝ} {c : ℝ}
    (hc : ∀ a, c * ‖a‖ ^ 2 ≤ G a a) (hc0 : 0 ≤ c) (w v : E3) (hv : v 1 ^ 2 + v 2 ^ 2 = 1) :
    c * (ρc r d η w ^ 2 * xc r d η w ^ 2 / (1 + w 1 ^ 2 + w 2 ^ 2) ^ 2) ≤
      G (fderiv ℝ (Ψ O r d η) w (∑ i, v i • frame r d η w i))
        (fderiv ℝ (Ψ O r d η) w (∑ i, v i • frame r d η w i)) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0) (hc _)
  have h := norm_fderiv_Ψ_tan_ge (O := O) (r := r) (d := d) (η := η) w
    (∑ i, v i • frame r d η w i)
  have h1 : (∑ i, v i • frame r d η w i) 1 = v 1 * xc r d η w := by
    rw [frame_sum_apply]; simp [scale]
  have h2 : (∑ i, v i • frame r d η w i) 2 = v 2 * xc r d η w := by
    rw [frame_sum_apply]; simp [scale]
  rw [h1, h2] at h
  have hS : 0 < (1 + w 1 ^ 2 + w 2 ^ 2) ^ 2 := by positivity
  rw [div_le_iff₀ hS]
  have : ρc r d η w ^ 2 * ((v 1 * xc r d η w) ^ 2 + (v 2 * xc r d η w) ^ 2) =
      ρc r d η w ^ 2 * xc r d η w ^ 2 := by
    linear_combination (ρc r d η w ^ 2 * xc r d η w ^ 2) * hv
  rw [this] at h
  linarith

/-- **The speed floor, real form.** If the energy at time `t` equals the launch energy,
`E ≥ c a₀ x₀²`, `E ≤ B (N + x² ρ² M)` with the normal part `x⁴ v₀² ≤ N`, `0 < x ≤ x₀`, and
`B N ≤ c a₀ x₀² / 2`, then `c a₀ ≤ 2 B ρ² M`. -/
theorem speed_floor_real {E c B a₀ x x₀ ρ N M : ℝ} (hx : 0 < x) (hxx : x ≤ x₀)
    (hlo : c * (a₀ * x₀ ^ 2) ≤ E) (hhi : E ≤ B * (N + x ^ 2 * ρ ^ 2 * M))
    (hN : B * N ≤ c * a₀ * x₀ ^ 2 / 2) (ha : 0 ≤ c * a₀) (hM : 0 ≤ B * ρ ^ 2 * M) :
    c * a₀ ≤ 2 * (B * ρ ^ 2 * M) := by
  have hx2 : x ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ hx.le hxx 2
  have hx0 : 0 < x₀ ^ 2 := by have := hx.trans_le hxx; positivity
  -- `c a₀ x₀² / 2 ≤ x² B ρ² M ≤ x₀² B ρ² M`
  have h1 : c * a₀ * x₀ ^ 2 / 2 ≤ x ^ 2 * (B * ρ ^ 2 * M) := by nlinarith
  have h2 : x ^ 2 * (B * ρ ^ 2 * M) ≤ x₀ ^ 2 * (B * ρ ^ 2 * M) :=
    mul_le_mul_of_nonneg_right hx2 hM
  nlinarith

/-- **The speed floor on a chart** (REVIEW_1799_SECOND N1: the hypothesis is on the NORMAL
`G`-speed `x⁴ v₀²`, which stays bounded in a dip, not on the frame normal speed `v₀`). Along a
curve `γ` with frame velocity `vel`, launched at `z = γ 0` with `vel 0 = (λ, cos θ, sin θ)`: if the
`G`-energy of `DΨ W` at time `t` equals its launch value, `G ≥ c` at `Ψ z`, `G ≤ B` at `Ψ (γ t)`,
`0 < x(γ t) ≤ x(z)`, `x(γ t)⁴ v₀(t)² ≤ N` with `B N ≤ c ρlo² x(z)² / (2 Q)`, `ρlo ≤ ρ(z)`,
`ρ(γ t) ≤ P`, `(1 + |y(z)|²)² ≤ Q`, then `|μ(t)|² ≥ c ρlo² / (2 Q B P²)`. -/
theorem speed_floor (hs : 0 < s₀ r d η) {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {γ : ℝ → E3}
    {vel : ℝ → E3} {t c B N ρlo P Q : ℝ}
    (hE : G (Ψ O r d η (γ t)) (fderiv ℝ (Ψ O r d η) (γ t) (∑ i, vel t i • frame r d η (γ t) i))
        (fderiv ℝ (Ψ O r d η) (γ t) (∑ i, vel t i • frame r d η (γ t) i)) =
      G (Ψ O r d η (γ 0)) (fderiv ℝ (Ψ O r d η) (γ 0) (∑ i, vel 0 i • frame r d η (γ 0) i))
        (fderiv ℝ (Ψ O r d η) (γ 0) (∑ i, vel 0 i • frame r d η (γ 0) i)))
    (hc : ∀ a, c * ‖a‖ ^ 2 ≤ G (Ψ O r d η (γ 0)) a a) (hc0 : 0 < c)
    (hB : ∀ a, G (Ψ O r d η (γ t)) a a ≤ B * ‖a‖ ^ 2) (hB0 : 0 < B)
    (hlaunch : vel 0 1 ^ 2 + vel 0 2 ^ 2 = 1)
    (hx : 0 < xc r d η (γ t)) (hxx : xc r d η (γ t) ≤ xc r d η (γ 0))
    (hnorm : xc r d η (γ t) ^ 4 * vel t 0 ^ 2 ≤ N)
    (hN : B * N ≤ c * ρlo ^ 2 * xc r d η (γ 0) ^ 2 / (2 * Q))
    (hρlo : 0 < ρlo) (hρ0 : ρlo ≤ ρc r d η (γ 0))
    (hP : ρc r d η (γ t) ≤ P) (hQ : (1 + γ 0 1 ^ 2 + γ 0 2 ^ 2) ^ 2 ≤ Q) :
    c * ρlo ^ 2 / (2 * Q * B * P ^ 2) ≤ vel t 1 ^ 2 + vel t 2 ^ 2 := by
  set x := xc r d η (γ t)
  set x₀ := xc r d η (γ 0)
  set ρ := ρc r d η (γ t)
  set ρ₀ := ρc r d η (γ 0)
  set S := (1 + γ 0 1 ^ 2 + γ 0 2 ^ 2) ^ 2
  set M := vel t 1 ^ 2 + vel t 2 ^ 2
  have hS : 0 < S := by positivity
  have hQ0 : 0 < Q := hS.trans_le hQ
  have hρ : 0 < ρ := ρc_pos hs _
  have hP0 : 0 < P := hρ.trans_le hP
  have hM : 0 ≤ M := by positivity
  have hlo := energy_launch_ge (O := O) (r := r) (d := d) (η := η) (hc) hc0.le (γ 0) (vel 0)
    hlaunch
  have hhi := energy_le (O := O) hs (hB) hB0.le (γ t) (vel t)
  have hhi' : G (Ψ O r d η (γ t)) (fderiv ℝ (Ψ O r d η) (γ t) (∑ i, vel t i • frame r d η (γ t) i))
        (fderiv ℝ (Ψ O r d η) (γ t) (∑ i, vel t i • frame r d η (γ t) i)) ≤
      B * (N + x ^ 2 * ρ ^ 2 * M) :=
    hhi.trans (mul_le_mul_of_nonneg_left (by linarith) hB0.le)
  have hlo' : c * (ρ₀ ^ 2 / S * x₀ ^ 2) ≤
      G (Ψ O r d η (γ t)) (fderiv ℝ (Ψ O r d η) (γ t) (∑ i, vel t i • frame r d η (γ t) i))
        (fderiv ℝ (Ψ O r d η) (γ t) (∑ i, vel t i • frame r d η (γ t) i)) := by
    rw [hE]; convert hlo using 2; ring
  -- `ρ₀² / S ≥ ρlo² / Q`
  have ha : ρlo ^ 2 / Q ≤ ρ₀ ^ 2 / S := by
    have h1 : ρlo ^ 2 ≤ ρ₀ ^ 2 := pow_le_pow_left₀ hρlo.le hρ0 2
    calc ρlo ^ 2 / Q ≤ ρ₀ ^ 2 / Q := div_le_div_of_nonneg_right h1 hQ0.le
      _ ≤ ρ₀ ^ 2 / S := div_le_div_of_nonneg_left (sq_nonneg _) hS hQ
  have hN' : B * N ≤ c * (ρ₀ ^ 2 / S) * x₀ ^ 2 / 2 := by
    refine hN.trans ?_
    have h3 : c * (ρlo ^ 2 / Q) ≤ c * (ρ₀ ^ 2 / S) := mul_le_mul_of_nonneg_left ha hc0.le
    have h4 : c * ρlo ^ 2 * x₀ ^ 2 / (2 * Q) = c * (ρlo ^ 2 / Q) * x₀ ^ 2 / 2 := by
      field_simp
    rw [h4]
    have := sq_nonneg x₀
    nlinarith
  have hkey := speed_floor_real hx hxx hlo' hhi' hN'
    (mul_nonneg hc0.le (div_nonneg (sq_nonneg _) hS.le)) (by positivity)
  -- `c ρlo² / Q ≤ 2 B ρ² M ≤ 2 B P² M`
  have h3 : c * (ρlo ^ 2 / Q) ≤ c * (ρ₀ ^ 2 / S) := mul_le_mul_of_nonneg_left ha hc0.le
  have hρP : B * ρ ^ 2 * M ≤ B * P ^ 2 * M := by
    have := pow_le_pow_left₀ hρ.le hP 2
    have : B * ρ ^ 2 ≤ B * P ^ 2 := mul_le_mul_of_nonneg_left this hB0.le
    exact mul_le_mul_of_nonneg_right this hM
  have h5 : c * ρlo ^ 2 / Q ≤ 2 * (B * P ^ 2 * M) := by
    have : c * ρlo ^ 2 / Q = c * (ρlo ^ 2 / Q) := by ring
    linarith
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hQ0] at h5
  nlinarith

end MathlibExt.Analysis.Scattering.SpeedFloor3D
