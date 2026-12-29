/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D

/-! # Hölder stability of the curved geodesic X-ray transform for sources of finite angular degree

The medium `n(‖x‖)² |dx|²` on the ball of radius `R` (simple Herglotz radial index with a
Lipschitz `ρ'`, `IsC2SimpleHerglotzRadial`) and the X-ray integrals `geodesicXRayIntegral` along
length-minimizing boundary-to-boundary curves come from `CurvedHerglotzGeodesicXRayRigidity3D`
(D6). `CurvedHerglotzNonRadialXRayStability3D` (D16) bounds one angular mode at a time. This file
sums those bounds for sources of FINITE angular degree, giving a bound on the whole source.

* `integral_cos_mul_cos_nat`, `integral_sin_mul_sin_nat`, `integral_sin_mul_cos_nat`: Fourier
  orthogonality on `[0, 2π]`.
* `planeMode_of_trigPoly`, `abs_le_of_trigPoly`: a trigonometric polynomial of degree `≤ K` on a
  circle is bounded by `Σ_{k ≤ K} (|cos-mode k| + |sin-mode k|)/π`.
* `HasAngularDegreeLE f K r₀ R`: on every circle of radius `r ∈ [r₀, R]` in every plane through
  the origin, `f` is a trigonometric polynomial of degree `≤ K`; `hasAngularDegreeLE_radial`
  (radial sources, `K = 0`) and `hasAngularDegreeLE_inner` (`x ↦ ⟪x, v⟫`, `K = 1`, not radial).
* `curved_herglotz_xray_finite_degree_holder`: X-ray data at most `δ` on all minimizing curves,
  `|f| ≤ G` and `f` `L`-Lipschitz on the shell, angular degree `≤ K`, give
  `|f| ≤ C_K √(δ (L + G))` on every such circle; `curved_herglotz_xray_finite_degree_holder_shell`:
  on the whole shell `r₀ ≤ ‖x‖ ≤ R` in dimension `≥ 2`;
  `quadIndex_xray_finite_degree_holder_example`: for `n = 1 + 10 r²` in `ℝ³`.

Known on paper in stronger forms: sharp linear Sobolev stability for ALL sources on smooth simple
manifolds (Stefanov–Uhlmann 2004; Assylbekov–Stefanov 2020), and mode-wise inversion on
spherically symmetric manifolds (de Hoop–Ilmavirta 2017; Ilmavirta–Mönkkönen et al., arXiv
2203.16886). The estimate here is weaker: only sources of finite angular degree `K`, Hölder
`1/2`, sup norms, with a constant `C_K` that grows with `K`. Not covered: sources of infinite
angular degree (general continuous `f`), the behaviour near the centre `r₀ → 0`. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry Finset
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D

/-! ## Fourier orthogonality on `[0, 2π]` -/

theorem integral_cos_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..2 * π, Real.cos ((m : ℝ) * x) = if m = 0 then 2 * π else 0 := by
  split_ifs with hm
  · simp [hm]
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm', integral_cos,
      mul_zero, Real.sin_zero, sub_zero, show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by
        push_cast; ring, Real.sin_int_mul_pi, smul_zero]

theorem integral_sin_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..2 * π, Real.sin ((m : ℝ) * x) = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hm', integral_sin,
      mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi, sub_self, smul_zero]

theorem integral_cos_mul_cos_nat (j k : ℕ) :
    ∫ x in (0 : ℝ)..2 * π, Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x) =
      if j = k then (if k = 0 then 2 * π else π) else 0 := by
  have h : ∀ x : ℝ, Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x) =
      (1 / 2) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * x) +
        (1 / 2) * Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * x) := fun x => by
    push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul, integral_cos_int_mul]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj : j = 0
    · subst hj; simp; ring
    · have : ((j : ℤ) + j) ≠ 0 := by omega
      simp [hj, this]
  · have h1 : ((j : ℤ) - k) ≠ 0 := by omega
    have h2 : ((j : ℤ) + k) ≠ 0 := by omega
    simp [hjk, h1, h2]

theorem integral_sin_mul_sin_nat (j k : ℕ) :
    ∫ x in (0 : ℝ)..2 * π, Real.sin ((j : ℝ) * x) * Real.sin ((k : ℝ) * x) =
      if j = k then (if k = 0 then 0 else π) else 0 := by
  have h : ∀ x : ℝ, Real.sin ((j : ℝ) * x) * Real.sin ((k : ℝ) * x) =
      (1 / 2) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * x) -
        (1 / 2) * Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * x) := fun x => by
    push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul, integral_cos_int_mul]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj : j = 0
    · subst hj; simp
    · have : ((j : ℤ) + j) ≠ 0 := by omega
      simp [hj, this]
  · have h1 : ((j : ℤ) - k) ≠ 0 := by omega
    have h2 : ((j : ℤ) + k) ≠ 0 := by omega
    simp [hjk, h1, h2]

theorem integral_sin_mul_cos_nat (j k : ℕ) :
    ∫ x in (0 : ℝ)..2 * π, Real.sin ((j : ℝ) * x) * Real.cos ((k : ℝ) * x) = 0 := by
  have h : ∀ x : ℝ, Real.sin ((j : ℝ) * x) * Real.cos ((k : ℝ) * x) =
      (1 / 2) * Real.sin ((((j : ℤ) + k : ℤ) : ℝ) * x) +
        (1 / 2) * Real.sin ((((j : ℤ) - k : ℤ) : ℝ) * x) := fun x => by
    push_cast; rw [sub_mul, add_mul, Real.sin_sub, Real.sin_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_int_mul, integral_sin_int_mul]
  ring

/-! ## Modes of a trigonometric polynomial -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A circle restriction that is a trigonometric polynomial of degree `≤ K` has cosine modes
`2π a₀`, `π a_k` and sine modes `π b_k` (`k ≥ 1`). -/
theorem planeMode_of_trigPoly {f : V → ℝ} {e₁ e₂ : V} {r : ℝ} {K : ℕ} {a b : ℕ → ℝ}
    (hf : ∀ φ : ℝ, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) =
      ∑ j ∈ range (K + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ)))
    {k : ℕ} (hk : k ≤ K) :
    planeMode f e₁ e₂ k false r = (if k = 0 then 2 * π else π) * a k ∧
      planeMode f e₁ e₂ k true r = (if k = 0 then 0 else π) * b k := by
  have hkm : k ∈ range (K + 1) := mem_range.2 (by omega)
  have hint : ∀ (g : ℝ → ℝ), Continuous g → ∀ j : ℕ, IntervalIntegrable
      (fun x => (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x)) * g x)
      volume 0 (2 * π) := fun g hg j => by
    apply Continuous.intervalIntegrable; fun_prop
  constructor
  · have hterm : ∀ j : ℕ, ∫ x in (0 : ℝ)..2 * π,
        (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x)) * Real.cos ((k : ℝ) * x) =
        if j = k then a j * (if k = 0 then 2 * π else π) else 0 := fun j => by
      simp_rw [add_mul, mul_assoc]
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_mul_cos_nat, integral_sin_mul_cos_nat]
      split_ifs <;> ring
    simp only [planeMode, hf, Bool.false_eq_true, ↓reduceIte]
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop) j]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' _ _ _, ite_eq_left_iff.mpr (fun h => absurd hkm h), mul_comm]
  · have hterm : ∀ j : ℕ, ∫ x in (0 : ℝ)..2 * π,
        (a j * Real.cos ((j : ℝ) * x) + b j * Real.sin ((j : ℝ) * x)) * Real.sin ((k : ℝ) * x) =
        if j = k then b j * (if k = 0 then 0 else π) else 0 := fun j => by
      simp_rw [add_mul, mul_assoc]
      have hcs : ∫ x in (0 : ℝ)..2 * π, Real.cos ((j : ℝ) * x) * Real.sin ((k : ℝ) * x) = 0 := by
        simp_rw [mul_comm (Real.cos _)]; exact integral_sin_mul_cos_nat k j
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hcs, integral_sin_mul_sin_nat]
      split_ifs <;> ring
    simp only [planeMode, hf, ↓reduceIte]
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop) j]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' _ _ _, ite_eq_left_iff.mpr (fun h => absurd hkm h), mul_comm]

/-- Hence the value of such an `f` on the circle is bounded by the sum of its mode sizes
over `π`. -/
theorem abs_le_of_trigPoly {f : V → ℝ} {e₁ e₂ : V} {r : ℝ} {K : ℕ} {a b : ℕ → ℝ}
    (hf : ∀ φ : ℝ, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) =
      ∑ j ∈ range (K + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ)))
    (φ : ℝ) :
    |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤
      ∑ j ∈ range (K + 1), (|planeMode f e₁ e₂ j false r| + |planeMode f e₁ e₂ j true r|) / π := by
  rw [hf φ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjK : j ≤ K := by have := mem_range.1 hj; omega
  obtain ⟨hc, hs⟩ := planeMode_of_trigPoly hf hjK
  rw [hc, hs]
  have hpi := pi_pos
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have h1 : |a j| ≤ |(if j = 0 then 2 * π else π)| * |a j| / π := by
    split_ifs
    · rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * π), le_div_iff₀ hpi]
      nlinarith [abs_nonneg (a j)]
    · rw [abs_of_pos hpi, mul_div_cancel_left₀ _ hpi.ne']
  have h2 : |b j| * |Real.sin ((j : ℝ) * φ)| ≤ |(if j = 0 then 0 else π)| * |b j| / π := by
    split_ifs with hj0
    · subst hj0; simp
    · rw [abs_of_pos hpi, mul_div_cancel_left₀ _ hpi.ne']
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : |a j| * |Real.cos ((j : ℝ) * φ)| ≤ |a j| :=
    mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [add_div]
  linarith

/-! ## Sources of finite angular degree -/

/-- `f` has angular degree at most `K` on the shell `r₀ ≤ ‖x‖ ≤ R`: on every circle of radius
`r ∈ [r₀, R]` in every plane through the origin, `f` is a trigonometric polynomial of degree
`≤ K` in the angle. (For example `g(‖x‖) P(x / ‖x‖)` with `P` a polynomial of degree `≤ K`.) -/
def HasAngularDegreeLE (f : V → ℝ) (K : ℕ) (r₀ R : ℝ) : Prop :=
  ∀ e₁ e₂ : V, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → ∀ r ∈ Icc r₀ R,
    ∃ a b : ℕ → ℝ, ∀ φ : ℝ, f (r • (Real.cos φ • e₁ + Real.sin φ • e₂)) =
      ∑ j ∈ range (K + 1), (a j * Real.cos ((j : ℝ) * φ) + b j * Real.sin ((j : ℝ) * φ))

/-- Radial sources have angular degree `0`. -/
theorem hasAngularDegreeLE_radial (g : ℝ → ℝ) {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) :
    HasAngularDegreeLE (fun x : V => g ‖x‖) 0 r₀ R := by
  intro e₁ e₂ he₁ he₂ he₁₂ r hr
  refine ⟨fun _ => g r, fun _ => 0, fun φ => ?_⟩
  simp only [zero_add, range_one, sum_singleton, CharP.cast_eq_zero, zero_mul, Real.cos_zero,
    mul_one, add_zero]
  rw [norm_smul, Real.norm_of_nonneg (hr₀.trans hr.1),
    norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one]

/-- Linear sources `x ↦ ⟪x, v⟫` have angular degree `1`; for `v ≠ 0` they are not radial. -/
theorem hasAngularDegreeLE_inner (v : V) (r₀ R : ℝ) :
    HasAngularDegreeLE (fun x : V => inner ℝ x v) 1 r₀ R := by
  intro e₁ e₂ _ _ _ r _
  refine ⟨fun j => if j = 1 then r * inner ℝ e₁ v else 0,
    fun j => if j = 1 then r * inner ℝ e₂ v else 0, fun φ => ?_⟩
  simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one, zero_mul,
    one_mul, Real.cos_zero, Real.sin_zero, mul_zero, add_zero, zero_add, ↓reduceIte,
    zero_ne_one, mul_one]
  rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]; ring

/-- Every unit vector of a space of dimension `≥ 2` has an orthonormal partner. -/
theorem exists_orthonormal_partner [FiniteDimensional ℝ V] (hV : 2 ≤ Module.finrank ℝ V)
    {e₁ : V} (he₁ : ‖e₁‖ = 1) : ∃ e₂ : V, ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 := by
  have he₁0 : e₁ ≠ 0 := by rintro rfl; simp at he₁
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₁)
  rw [finrank_span_singleton he₁0] at hsum
  have hne : (ℝ ∙ e₁)ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]

/-! ## Hölder stability for sources of finite angular degree -/

variable [CompleteSpace V]

/-- **Whole-source stability, finite angular degree, plane form.** For a simple Herglotz radial
medium, `0 < r₀ < R` and `K : ℕ`, there are `C ≥ 0`, `h₀ > 0` depending only on `n`, `R`, `r₀`,
`K` such that every source `f` of angular degree `≤ K` on the shell, continuous on the ball,
bounded by `G` and `L`-Lipschitz on the shell, with X-ray data at most `δ` on all minimizing
curves (`S = L + G > 0`, `0 ≤ δ ≤ h₀² S`), satisfies `|f| ≤ C √(δ S)` on every circle of radius
`r ∈ [r₀, R]` in every plane through the origin. `C` grows with `K`. -/
theorem curved_herglotz_xray_finite_degree_holder {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (K : ℕ) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (f : V → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularDegreeLE f K r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ (e₁ e₂ : V), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        ∀ r ∈ Icc r₀ R, ∀ φ : ℝ,
          |f (r • (Real.cos φ • e₁ + Real.sin φ • e₂))| ≤ C * √(δ * (L + G)) := by
  have hk := fun (k : ℕ) (s : Bool) => curved_herglotz_xray_mode_holder (V := V) hR h hr₀ k s
  choose Cf hf hCf hhf hmain using hk
  have hne : (range (K + 1)).Nonempty := ⟨0, mem_range.2 (Nat.succ_pos K)⟩
  set h₀ := (range (K + 1)).inf' hne (fun k => min (hf k false) (hf k true)) with hh₀
  have hh₀pos : 0 < h₀ := by
    rw [hh₀, Finset.lt_inf'_iff]
    exact fun k _ => lt_min (hhf k false) (hhf k true)
  have hh₀le : ∀ k ∈ range (K + 1), ∀ s : Bool, h₀ ≤ hf k s := by
    intro k hk s
    have h1 := Finset.inf'_le (fun k => min (hf k false) (hf k true)) hk
    cases s
    · exact h1.trans (min_le_left _ _)
    · exact h1.trans (min_le_right _ _)
  refine ⟨∑ k ∈ range (K + 1), (Cf k false + Cf k true) / π, h₀,
    Finset.sum_nonneg fun k _ => div_nonneg (add_nonneg (hCf k false) (hCf k true)) pi_pos.le,
    hh₀pos, ?_⟩
  intro f G L δ hfc hG hL hdeg hdata hS hδ hδh e₁ e₂ he₁ he₂ he₁₂ r hr φ
  obtain ⟨a, b, hab⟩ := hdeg e₁ e₂ he₁ he₂ he₁₂ r hr
  refine (abs_le_of_trigPoly hab φ).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hδk : ∀ s : Bool, δ ≤ hf k s ^ 2 * (L + G) := fun s => hδh.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh₀pos.le (hh₀le k hk s) 2) hS.le)
  have h1 := hmain k false e₁ e₂ he₁ he₂ he₁₂ f G L δ hfc hG hL hdata hS hδ (hδk false) r hr
  have h2 := hmain k true e₁ e₂ he₁ he₂ he₁₂ f G L δ hfc hG hL hdata hS hδ (hδk true) r hr
  rw [div_mul_eq_mul_div, add_mul]
  exact div_le_div_of_nonneg_right (add_le_add h1 h2) pi_pos.le

/-- **Whole-shell form.** In a finite-dimensional space of dimension `≥ 2` (e.g. `ℝ³`), under the
hypotheses of `curved_herglotz_xray_finite_degree_holder`, `|f x| ≤ C √(δ (L + G))` for every
`x` in the shell `r₀ ≤ ‖x‖ ≤ R`. -/
theorem curved_herglotz_xray_finite_degree_holder_shell [FiniteDimensional ℝ V]
    (hV : 2 ≤ Module.finrank ℝ V) {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (h : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (K : ℕ) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (f : V → ℝ) (G L δ : ℝ), ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R → |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularDegreeLE f K r₀ R →
        (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            |geodesicXRayIntegral n f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ x : V, r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ C * √(δ * (L + G)) := by
  obtain ⟨C, h₀, hC, hh₀, hmain⟩ := curved_herglotz_xray_finite_degree_holder (V := V) hR h hr₀ K
  refine ⟨C, h₀, hC, hh₀, ?_⟩
  intro f G L δ hfc hG hL hdeg hdata hS hδ hδh x hx1 hx2
  have hx0 : ‖x‖ ≠ 0 := (hr₀.1.trans_le hx1).ne'
  have he₁ : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
  obtain ⟨e₂, he₂, he₁₂⟩ := exists_orthonormal_partner hV he₁
  have hb := hmain f G L δ hfc hG hL hdeg hdata hS hδ hδh _ e₂ he₁ he₂ he₁₂ ‖x‖ ⟨hx1, hx2⟩ 0
  rwa [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, smul_smul,
    mul_inv_cancel₀ hx0, one_smul] at hb

/-- **Concrete strongly curved instance in `ℝ³`**: `n(r) = 1 + 10 r²`, sources of angular degree
`≤ K`, bound on the whole shell. -/
theorem quadIndex_xray_finite_degree_holder_example {R r₀ : ℝ} (hR : 0 < R)
    (hr₀ : r₀ ∈ Ioo 0 R) (K : ℕ) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (G L δ : ℝ),
        ContinuousOn f (Metric.closedBall 0 R) →
        (∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ G) →
        (∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
          |f x - f y| ≤ L * ‖x - y‖) →
        HasAngularDegreeLE f K r₀ R →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ c : AdmissibleRadialCurve R x y,
            radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
            |geodesicXRayIntegral (quadIndex 1 10) f c.γ c.γ'| ≤ δ) →
        0 < L + G → 0 ≤ δ → δ ≤ h₀ ^ 2 * (L + G) →
        ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ C * √(δ * (L + G)) :=
  curved_herglotz_xray_finite_degree_holder_shell (by simp) hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 10) hR one_pos (by norm_num)) hr₀ K

end MathlibExt.Analysis.Scattering.CurvedHerglotzFiniteHarmonicXRayStability3D
