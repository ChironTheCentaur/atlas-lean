/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzSlopeStability
public import MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

/-! # Stability of 3D radial boundary rigidity

For two simple Herglotz radial media (`IsSimpleHerglotzRadial`, from
`HerglotzRadialBoundaryRigidity3D`) with the same `ρ(R)`, Riemannian boundary distances
`radialBdryDist` on the sphere `‖x‖ = R` that differ by at most `δ` give
`|log (r₂ / r₁)| ≤ √(4 √(M δ) / p) = 2 (M δ)^{1/4} / √p` for the radii with
`ρ₁(r₁) = ρ₂(r₂) = p` (`abs_log_le_of_radialBdryDist`), and the matching bound on the index on
every interior shell (`abs_index_sub_le_of_radialBdryDist`). Here `M` bounds the slope of the
inverse angle map: `|q - q'| ≤ M |ΔΘ(q) - ΔΘ(q')|`, and `16 δ < M π²`.

The proof feeds the travel-time curves `D(θ) = rayTime (p(θ))` of `HerglotzRadialBoundaryRigidity3D`
(with `D' = p` by Benndorf's law) into the Landau squeeze and the dual Herglotz–Wiechert identity of
`HerglotzSlopeStability`. The construction of two boundary points at a given angle follows
`radial_boundary_rigidity` there.

Not covered: different boundary values `ρ₁(R) ≠ ρ₂(R)` (the squeeze bounds them by `2 √(M δ)`
but the dual identity is used with equal `P`). -/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzWiechertStability
open MathlibExt.Analysis.Scattering.HerglotzSlopeStability
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- Two points of the sphere of radius `R` at angle `θ ∈ (0, π)`. -/
theorem exists_sphere_pair_angle {R θ : ℝ} (hR : 0 < R) (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1)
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

/-- The inverse angle map of a simple Herglotz medium is in the order relation with the angles. -/
theorem isAngleSlope_of_inv {n p_inv : ℝ → ℝ} {R : ℝ} (h : IsSimpleHerglotzRadial n R)
    (hspec : ∀ θ ∈ Ioo 0 π, p_inv θ ∈ Ioo 0 (rho n R) ∧ rayAngle n R (p_inv θ) = θ) :
    IsAngleSlope n R p_inv := by
  intro q hq θ hθ
  obtain ⟨hpI, hpθ⟩ := hspec θ hθ
  conv_lhs => rw [← hpθ]
  exact h.angle_strictAnti.lt_iff_gt hpI hq

/-- **Stability of the radii from noisy 3D boundary distances.** In any real inner product space
of dimension `≥ 2` (an orthonormal pair `e₁, e₂` is given): if two simple Herglotz radial media
with the same `ρ(R)` and `M`-Lipschitz inverse angle maps have boundary distances within `δ` for
all pairs of points of the sphere `‖x‖ = R`, then radii at the same level
`ρ₁(r₁) = ρ₂(r₂) = p` satisfy `|log (r₂ / r₁)| ≤ √(4 √(M δ) / p)`. The homogeneous ball
`n ≡ 1` meets the slope hypothesis with `M = R / 2` (`angle_lipschitz_one`). -/
theorem abs_log_le_of_radialBdryDist {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ M δ : ℝ} (hR : 0 < R)
    (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R)
    (hP : rho n₁ R = rho n₂ R)
    (hM : 0 < M) (hδ : 0 < δ) (hsmall : 16 * δ < M * π ^ 2)
    (hL₁ : ∀ q ∈ Ioo 0 (rho n₁ R), ∀ q' ∈ Ioo 0 (rho n₁ R),
      |q - q'| ≤ M * |rayAngle n₁ R q - rayAngle n₁ R q'|)
    (hL₂ : ∀ q ∈ Ioo 0 (rho n₂ R), ∀ q' ∈ Ioo 0 (rho n₂ R),
      |q - q'| ≤ M * |rayAngle n₂ R q - rayAngle n₂ R q'|)
    (hdist : ∀ x : V, ‖x‖ = R → ∀ y : V, ‖y‖ = R →
      |radialBdryDist n₁ R x y - radialBdryDist n₂ R x y| ≤ δ)
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂) :
    |Real.log (r₂ / r₁)| ≤ √(2 * (2 * √(M * δ)) / rho n₁ r₁) := by
  obtain ⟨ρ₁', hρ₁d, hρ₁'c, hρ₁'pos⟩ := h₁.exists_rho_deriv
  obtain ⟨ρ₂', hρ₂d, hρ₂'c, hρ₂'pos⟩ := h₂.exists_rho_deriv
  obtain ⟨hmaps₁, p₁, hp₁_spec, -, hp₁_anti, hp₁_cont, -⟩ := h₁.exists_angle_inv hR
  obtain ⟨hmaps₂, p₂, hp₂_spec, -, hp₂_anti, hp₂_cont, -⟩ := h₂.exists_angle_inv hR
  have hclose : ∀ θ ∈ Ioo 0 π, |rayTime n₁ R (p₁ θ) - rayTime n₂ R (p₂ θ)| ≤ δ := by
    intro θ hθ
    obtain ⟨x, y, hx, hy, hang⟩ := exists_sphere_pair_angle hR e₁ e₂ he₁ he₂ he₁₂ hθ
    have hd1 := radialBdryDist_eq_rayTime hR h₁.cont hρ₁d hρ₁'c hρ₁'pos
      h₁.angle_strictAnti.antitoneOn (hp₁_spec θ hθ).1 ((hp₁_spec θ hθ).2.symm ▸ hθ.2)
      hx hy (hang.trans (hp₁_spec θ hθ).2.symm)
    have hd2 := radialBdryDist_eq_rayTime hR h₂.cont hρ₂d hρ₂'c hρ₂'pos
      h₂.angle_strictAnti.antitoneOn (hp₂_spec θ hθ).1 ((hp₂_spec θ hθ).2.symm ▸ hθ.2)
      hx hy (hang.trans (hp₂_spec θ hθ).2.symm)
    rw [← hd1, ← hd2]; exact hdist x hx y hy
  have hLip : ∀ {n p_inv : ℝ → ℝ},
      (∀ θ ∈ Ioo 0 π, p_inv θ ∈ Ioo 0 (rho n R) ∧ rayAngle n R (p_inv θ) = θ) →
      (∀ q ∈ Ioo 0 (rho n R), ∀ q' ∈ Ioo 0 (rho n R),
        |q - q'| ≤ M * |rayAngle n R q - rayAngle n R q'|) →
      ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π, |p_inv x - p_inv y| ≤ M * |x - y| := by
    intro n p_inv hspec hL x hx y hy
    have := hL _ (hspec x hx).1 _ (hspec y hy).1
    rwa [(hspec x hx).2, (hspec y hy).2] at this
  exact abs_log_le_of_travelTime h₁.cont h₂.cont (h₁.strictMono hR) (h₂.strictMono hR) hr₁ hr₂
    hs hP (isAngleSlope_of_inv h₁ hp₁_spec) (isAngleSlope_of_inv h₂ hp₂_spec)
    (fun q hq => (hmaps₁ q hq).2.le) (fun q hq => (hmaps₂ q hq).2.le) hM hδ hsmall
    (fun t ht => hasDerivAt_travelTime_of_benndorf hR h₁ hp₁_spec hp₁_anti hp₁_cont ht)
    (fun t ht => hasDerivAt_travelTime_of_benndorf hR h₂ hp₂_spec hp₂_anti hp₂_cont ht)
    hp₁_anti.antitoneOn hp₂_anti.antitoneOn (hLip hp₁_spec hL₁) (hLip hp₂_spec hL₂) hclose

/-- **Stability of the index on interior shells from noisy 3D boundary distances**, in `ℝ³`:
with `ρ₂` `L`-Lipschitz, `|n₁(r₁) - n₂(r₁)| ≤ L R √(4 √(M δ) / ρ₁(r₁)) / r₁`. -/
theorem abs_index_sub_le_of_radialBdryDist {n₁ n₂ : ℝ → ℝ} {R r₁ r₂ M δ L : ℝ} (hR : 0 < R)
    (h₁ : IsSimpleHerglotzRadial n₁ R) (h₂ : IsSimpleHerglotzRadial n₂ R)
    (hP : rho n₁ R = rho n₂ R)
    (hM : 0 < M) (hδ : 0 < δ) (hsmall : 16 * δ < M * π ^ 2)
    (hL₁ : ∀ q ∈ Ioo 0 (rho n₁ R), ∀ q' ∈ Ioo 0 (rho n₁ R),
      |q - q'| ≤ M * |rayAngle n₁ R q - rayAngle n₁ R q'|)
    (hL₂ : ∀ q ∈ Ioo 0 (rho n₂ R), ∀ q' ∈ Ioo 0 (rho n₂ R),
      |q - q'| ≤ M * |rayAngle n₂ R q - rayAngle n₂ R q'|)
    (hdist : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = R → ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = R →
      |radialBdryDist n₁ R x y - radialBdryDist n₂ R x y| ≤ δ)
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |rho n₂ x - rho n₂ y| ≤ L * |x - y|) :
    |n₁ r₁ - n₂ r₁| ≤ L * R * √(2 * (2 * √(M * δ)) / rho n₁ r₁) / r₁ := by
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
  have hlog := abs_log_le_of_radialBdryDist hR e₁ e₂ he₁ he₂ he₁₂ h₁ h₂ hP hM hδ hsmall hL₁ hL₂
    hdist hr₁ hr₂ hs
  have hr := abs_sub_le_mul_abs_log hr₁.1 hr₂.1 hr₁.2.le hr₂.2.le
  have hρ := hL r₂ ⟨hr₂.1.le, hr₂.2.le⟩ r₁ ⟨hr₁.1.le, hr₁.2.le⟩
  rw [← hs] at hρ
  have hn : n₁ r₁ - n₂ r₁ = (rho n₁ r₁ - rho n₂ r₁) / r₁ := by
    rw [rho, rho]; field_simp [hr₁.1.ne']
  rw [hn, abs_div, abs_of_pos hr₁.1]
  refine div_le_div_of_nonneg_right ?_ hr₁.1.le
  calc |rho n₁ r₁ - rho n₂ r₁| ≤ L * |r₂ - r₁| := hρ
    _ ≤ L * (R * |Real.log (r₂ / r₁)|) := mul_le_mul_of_nonneg_left hr hL0
    _ ≤ L * R * √(2 * (2 * √(M * δ)) / rho n₁ r₁) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hL0 hR.le)

/-! ## Witness: the homogeneous ball -/

/-- `|a - b| ≤ |arccos a - arccos b|` on `[-1, 1]`. -/
theorem abs_sub_le_abs_arccos_sub {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    |a - b| ≤ |arccos a - arccos b| := by
  have h := Real.abs_sin_sub_sin_le (arcsin a) (arcsin b)
  rw [Real.sin_arcsin ha.1 ha.2, Real.sin_arcsin hb.1 hb.2] at h
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin,
    show π / 2 - arcsin a - (π / 2 - arcsin b) = -(arcsin a - arcsin b) by ring, abs_neg]
  exact h

/-- The homogeneous ball `n ≡ 1` is a simple Herglotz radial medium. -/
theorem isSimpleHerglotzRadial_one {R : ℝ} (hR : 0 < R) :
    IsSimpleHerglotzRadial (fun _ => (1 : ℝ)) R := by
  have hfun : quadIndex 1 0 = fun _ => (1 : ℝ) := by funext r; simp [quadIndex]
  exact hfun ▸ quadIndex_isSimpleHerglotzRadial hR one_pos le_rfl

/-- For the homogeneous ball the inverse angle map is `R/2`-Lipschitz: the slope hypothesis of
`abs_log_le_of_radialBdryDist` holds with `M = R / 2`. -/
theorem angle_lipschitz_one {R : ℝ} (hR : 0 < R) :
    ∀ q ∈ Ioo 0 (rho (fun _ => (1 : ℝ)) R), ∀ q' ∈ Ioo 0 (rho (fun _ => (1 : ℝ)) R),
      |q - q'| ≤ R / 2 * |rayAngle (fun _ => (1 : ℝ)) R q - rayAngle (fun _ => (1 : ℝ)) R q'| := by
  intro q hq q' hq'
  rw [rho_one] at hq hq'
  rw [rayAngle_one hq, rayAngle_one hq', ← mul_sub, abs_mul, abs_two, ← mul_assoc,
    div_mul_cancel₀ R two_ne_zero]
  have hmem : ∀ x ∈ Ioo 0 R, x / R ∈ Icc (-1 : ℝ) 1 := fun x hx =>
    ⟨by have := div_pos hx.1 hR; linarith, (div_le_one hR).2 hx.2.le⟩
  have h := abs_sub_le_abs_arccos_sub (hmem q hq) (hmem q' hq')
  calc |q - q'| = R * |q / R - q' / R| := by
        rw [← sub_div, abs_div, abs_of_pos hR]; field_simp
    _ ≤ R * |arccos (q / R) - arccos (q' / R)| := mul_le_mul_of_nonneg_left h hR.le

end MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D
