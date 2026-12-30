/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D

/-!
# A grazing geodesic whose two exit times differ (BR-8d)

`IsNonRadialGrazingGeodesic3D` (`NC-5`) asks a grazing geodesic to exit `S²_R` at the SAME time
forward and backward. This file gives an explicit metric and geodesic where that fails.

* `shearMetric`: the pullback of the Euclidean metric by the polynomial shear
  `Φ(x) = x + x₁² e₀`, so `g_x(u, u) = ‖u + 2 x₁ u₁ e₀‖²` (`shearMetric_self`). It is symmetric and
  positive definite everywhere (`shearMetric_symm`, `shearMetric_pos`), and `shearMetricDeriv` is
  its exact Fréchet derivative (`hasFDerivAt_shearMetric`).
* `γs t = (-(1 + t)², t - 2, 0)` is `Φ⁻¹` of the straight line `(3 - 6t, t - 2, 0)`, hence a
  geodesic: `ode_γs` checks the Euler–Lagrange equation in the form `NC-5` uses. Its squared norm
  is `t⁴ + 4t³ + 7t² + 5`, strictly convex in `t`, equal to `5` at the tangency time `0`.
* `isTwoSided_γs`: `γs` is a two-sided grazing geodesic on `outerShell3D 2 √17` with backward exit
  time `tm = 2` and forward exit time `tp = 1`.
* `not_symmetric_γs`: for EVERY `r₀`, `R`, `τ`, `γs` is not an `IsNonRadialGrazingGeodesic3D`:
  equal exit times would force `‖γs τ‖² = ‖γs (-τ)‖²`, i.e. `8 τ³ = 0`.

This metric lies outside `NC-5`'s convexity class, and `hconv` fails badly for it: at
`x = (0, -4, 0)`, `u = (8, 1, 0)` one has `g(u, u) = 1` while `‖u‖² = 65`, so `c₀ ≤ 1/65`, and
`|Dg x e₁ e₁ e₁| = 32`, so `(3 / (2c₀)) M R > 10⁴`. The point here is only that the
equal-exit-time interface excludes genuine geodesics of a smooth metric. `γs` has `g`-speed `√37`,
not `1`; at unit speed its exit times are `2√37` and `√37`.
-/

@[expose] public section

open Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D

namespace MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The first standard basis vector. -/
noncomputable abbrev e0 : E3 := EuclideanSpace.single 0 1
/-- The second standard basis vector. -/
noncomputable abbrev e1 : E3 := EuclideanSpace.single 1 1

lemma inner_e0_e0 : inner ℝ e0 e0 = 1 := by simp
lemma inner_e1_e1 : inner ℝ e1 e1 = 1 := by simp
lemma inner_e0_e1 : inner ℝ e0 e1 = 0 := by simp [EuclideanSpace.inner_single_left]
lemma inner_e1_e0 : inner ℝ e1 e0 = 0 := by simp [EuclideanSpace.inner_single_left]

/-- `P u w = u₁ w₁`. -/
noncomputable def shearP : E3 →L[ℝ] E3 →L[ℝ] ℝ := (innerSL ℝ e1).smulRight (innerSL ℝ e1)

lemma shearP_apply (u w : E3) : shearP u w = inner ℝ e1 u * inner ℝ e1 w := by
  simp [shearP]

/-- Pullback of the Euclidean metric by the shear `Φ(x) = x + x₁² e₀`. -/
noncomputable def shearMetric (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  conformalMetric (fun _ => 1) x + (2 * inner ℝ e1 x) • anisoShear01 +
    (4 * inner ℝ e1 x ^ 2) • shearP

/-- Exact derivative of `shearMetric`: `Dg x u w h = (2 S(u, w) + 8 x₁ u₁ w₁) h₁`. -/
noncomputable def shearMetricDeriv (x u w : E3) : E3 →L[ℝ] ℝ :=
  (2 * anisoShear01 u w + 8 * inner ℝ e1 x * shearP u w) • innerSL ℝ e1

lemma shearMetric_apply (x u w : E3) : shearMetric x u w = inner ℝ u w +
    2 * inner ℝ e1 x * anisoShear01 u w + 4 * inner ℝ e1 x ^ 2 * shearP u w := by
  simp [shearMetric, conformalMetric_apply]

/-- The asymmetric grazing geodesic `γs t = (-(1 + t)², t - 2, 0)`. -/
noncomputable def γs (t : ℝ) : E3 := (-(1 + t) ^ 2) • e0 + (t - 2) • e1
/-- Velocity of `γs`. -/
noncomputable def γs' (t : ℝ) : E3 := (-2 * (1 + t)) • e0 + (1 : ℝ) • e1
/-- Acceleration of `γs` (constant). -/
noncomputable def γs'' (_ : ℝ) : E3 := (-2 : ℝ) • e0

lemma norm_sq_comb (a b : ℝ) : ‖a • e0 + b • e1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0]
  ring

lemma norm_sq_γs (t : ℝ) : ‖γs t‖ ^ 2 = t ^ 4 + 4 * t ^ 3 + 7 * t ^ 2 + 5 := by
  rw [γs, norm_sq_comb]; ring

lemma hasDerivAt_γs (t : ℝ) : HasDerivAt γs (γs' t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(1 + s) ^ 2) (-2 * (1 + t)) t := by
    have h0 := (((hasDerivAt_id t).const_add 1).pow 2).neg
    convert h0 using 1
    · funext s; simp
    · simp
  have h2 : HasDerivAt (fun s : ℝ => s - 2) 1 t := (hasDerivAt_id t).sub_const 2
  exact (h1.smul_const e0).add (h2.smul_const e1)

lemma hasDerivAt_γs' (t : ℝ) : HasDerivAt γs' (γs'' t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -2 * (1 + s)) (-2) t := by
    simpa using ((hasDerivAt_id t).const_add 1).const_mul (-2)
  have := (h1.smul_const e0).add (hasDerivAt_const t ((1 : ℝ) • e1))
  convert this using 1
  · funext s; simp [γs']
  · simp [γs'']

lemma ode_γs (t : ℝ) (w : E3) :
    shearMetric (γs t) (γs'' t) w + koszulForm shearMetricDeriv (γs t) (γs' t) w = 0 := by
  simp only [koszulForm, shearMetricDeriv, shearMetric_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, anisoShear01_apply, shearP_apply, γs, γs', γs'',
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0]
  ring

lemma norm_γs (t : ℝ) : ‖γs t‖ = √(t ^ 4 + 4 * t ^ 3 + 7 * t ^ 2 + 5) := by
  rw [← norm_sq_γs, Real.sqrt_sq (norm_nonneg _)]

/-- `γs` is a two-sided grazing geodesic of `shearMetric` on `outerShell3D 2 √17`, with
backward exit time `2` and forward exit time `1`. -/
theorem isTwoSided_γs :
    IsTwoSidedGrazingGeodesic3D shearMetric shearMetricDeriv γs γs' γs'' 2 (√17) 2 1 where
  htm := by norm_num
  htp := by norm_num
  in_shell := fun t ht => by
    obtain ⟨h1, h2⟩ := ht
    refine ⟨?_, ?_⟩
    · rw [norm_γs, Real.le_sqrt (by norm_num)
        (by nlinarith [sq_nonneg (t ^ 2 + 2 * t), sq_nonneg t])]
      nlinarith [sq_nonneg (t ^ 2 + 2 * t), sq_nonneg t]
    · rw [norm_γs]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (by linarith : 0 ≤ t + 2))
        (by nlinarith [sq_nonneg (t + 3 / 2)] : (0 : ℝ) ≤ t ^ 2 + 3 * t + 6)]
  hasDeriv_γ := fun t _ => (hasDerivAt_γs t).hasDerivWithinAt
  hasDeriv_γ' := fun t _ => (hasDerivAt_γs' t).hasDerivWithinAt
  cont_γ' := fun t _ => (hasDerivAt_γs' t).continuousAt.continuousWithinAt
  cont_γ'' := continuousOn_const
  ode := fun t _ w => ode_γs t w
  tan_zero := by
    simp only [γs, γs', inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0]
    norm_num
  bdry_pos := by rw [norm_γs]; norm_num
  bdry_neg := by rw [norm_γs]; norm_num
  interior := fun t ht => by
    obtain ⟨h1, h2⟩ := ht
    rw [norm_γs]
    apply Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg (t ^ 2 + 2 * t), sq_nonneg t])
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 - t) (by linarith : 0 < t + 2))
      (by nlinarith [sq_nonneg (t + 3 / 2)] : (0 : ℝ) < t ^ 2 + 3 * t + 6)]

/-- No choice of `r₀`, `R`, `τ` makes `γs` a symmetric (`NC-5`) grazing geodesic. -/
theorem not_symmetric_γs (r₀ R τ : ℝ) :
    ¬ IsNonRadialGrazingGeodesic3D shearMetric shearMetricDeriv γs γs' γs'' r₀ R τ := by
  intro h
  have hp := h.bdry_pos
  have hn := h.bdry_neg
  have e : ‖γs τ‖ ^ 2 = ‖γs (-τ)‖ ^ 2 := by rw [hp, hn]
  rw [norm_sq_γs, norm_sq_γs] at e
  have : τ ^ 3 = 0 := by nlinarith
  have hτ := h.hτ
  have : τ = 0 := pow_eq_zero_iff (by norm_num) |>.1 this
  linarith

lemma shearMetric_self (x u : E3) :
    shearMetric x u u = ‖u + (2 * inner ℝ e1 x * inner ℝ e1 u) • e0‖ ^ 2 := by
  rw [shearMetric_apply, ← real_inner_self_eq_norm_sq]
  simp only [anisoShear01_apply, shearP_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_e0_e0, real_inner_comm e0 u]
  ring

lemma shearMetric_symm (x u w : E3) : shearMetric x u w = shearMetric x w u := by
  rw [shearMetric_apply, shearMetric_apply, anisoShear01_symm w u, shearP_apply, shearP_apply,
    real_inner_comm w u]
  ring

lemma shearMetric_pos (x : E3) {u : E3} (hu : u ≠ 0) : 0 < shearMetric x u u := by
  rw [shearMetric_self]
  refine pow_pos (norm_pos_iff.2 fun h0 => hu ?_) 2
  have h1 : u = -((2 * inner ℝ e1 x * inner ℝ e1 u) • e0) := eq_neg_of_add_eq_zero_left h0
  have h2 : inner ℝ e1 u = 0 := by
    rw [h1, inner_neg_right, real_inner_smul_right, inner_e1_e0]; ring
  rw [h1, h2]; simp

lemma hasFDerivAt_shearMetric (x a b : E3) :
    HasFDerivAt (fun y => shearMetric y a b) (shearMetricDeriv x a b) x := by
  have hL := (innerSL ℝ e1).hasFDerivAt (x := x)
  have h := ((hL.const_mul (2 * anisoShear01 a b)).add
    ((hL.mul hL).const_mul (4 * shearP a b))).const_add (inner ℝ a b)
  convert h using 1
  · funext y; simp only [shearMetric_apply, innerSL_apply_apply, Pi.add_apply, Pi.mul_apply]; ring
  · ext h'
    simp only [shearMetricDeriv, smul_apply, innerSL_apply_apply, smul_eq_mul,
      add_apply]
    ring

/-- **The two exit times of a grazing geodesic can differ.** There is a smooth symmetric
positive-definite metric on `ℝ³` with its exact derivative, and a two-sided grazing geodesic of it
on an outer shell, whose exit times are `tm = 2 ≠ tp = 1`; this geodesic is not an
`IsNonRadialGrazingGeodesic3D` for any `r₀`, `R`, `τ`. -/
theorem exists_twoSided_grazing_geodesic_distinct_exit_times :
    ∃ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
      (γ γ' γ'' : ℝ → E3) (r₀ R tm tp : ℝ),
      (∀ x u w, g x u w = g x w u) ∧ (∀ x u, u ≠ 0 → 0 < g x u u) ∧
      (∀ x a b, HasFDerivAt (fun y => g y a b) (Dg x a b) x) ∧
      IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp ∧ tm ≠ tp ∧
      ∀ r₀' R' τ, ¬ IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀' R' τ :=
  ⟨shearMetric, shearMetricDeriv, γs, γs', γs'', 2, √17, 2, 1, shearMetric_symm,
    fun x _ hu => shearMetric_pos x hu, hasFDerivAt_shearMetric, isTwoSided_γs, by norm_num,
    not_symmetric_γs⟩

end MathlibExt.Analysis.Scattering.TwoSidedGrazingAsymmetricExit3D
