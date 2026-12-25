/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariationBall3D
public import MathlibExt.Analysis.Scattering.LensStabilityPure3D

/-!
# Arrival covectors from close boundary distances (BR-STAB-3D, S3a-4 part 1)

In rigidity, equal boundary distances give equal arrival covectors on the sphere
(`metricFlow_eq_of_boundaryDist_eq`). Here the distances are only `η`-close, and the covectors
come out `O(√η)`-close.

Fix `x` on the sphere `‖x‖ = ρ`, and two functions `D, D₀` (in use, `d_g(·, y)` and
`d_{g₀}(·, y)`) that are `η`-close on the sphere. Suppose `D` has an upper second-order bound
along every great circle through `x` with first-order term `⟨ξ, v⟩` (the S3a-3 shape, uniform
over the metric) and `D₀` a two-sided one with first-order term `⟨ξ₀, v⟩`
(`exists_riemDist_taylor2_sphere`, S3a-2).

* `abs_inner_sub_le_of_sphere`: the tangential parts of `ξ` and `ξ₀` are `ε`-close,
  `ε = 2 √(2 (A + A₀) η) / ρ`.
* `norm_sub_le_of_sphere`: if moreover both are unit for a self-adjoint `S` (the cometric at `x`,
  where `g = g₀`), `ξ₀` points outwards with margin `m` and `ξ` points outwards, then
  `‖ξ - ξ₀‖ ≤ (1 + 2 ρ ‖S‖ (2K + 1) / m) ε`, an `O(√η)` bound.

No novelty is claimed: this is the lens step of the Stefanov–Uhlmann stability argument.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.LensStabilityPure3D

variable {d : ℕ}

/-- **Tangential covector error on a sphere.** An upper Taylor bound for `D` along the great
circles through `x` (first-order term `⟨ξ, v⟩`), a lower one for `D₀` (term `⟨ξ₀, v⟩`) and
`|D - D₀| ≤ η` on the sphere give `|⟨ξ - ξ₀, w⟩| ≤ (2 √(2 (A + A₀) η) / ρ) ‖w‖` for every `w`
tangent at `x`. -/
theorem abs_inner_sub_le_of_sphere {D D₀ : Ed d → ℝ} {x ξ ξ₀ : Ed d} {ρ A A₀ η h₀ : ℝ}
    (hρ : 0 < ρ) (hx : ‖x‖ = ρ) (hAA : 0 < A + A₀) (hη : 0 ≤ η) (hh₀ : 0 < h₀)
    (hηh : 2 * η ≤ (A + A₀) * h₀ ^ 2)
    (hup : ∀ v : Ed d, ⟪x, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      D (sphereCurve x v h) ≤ D x + h * ⟪ξ, v⟫ + A * h ^ 2)
    (hlow : ∀ v : Ed d, ⟪x, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      |D₀ (sphereCurve x v h) - D₀ x - h * ⟪ξ₀, v⟫| ≤ A₀ * h ^ 2)
    (hclose : ∀ z : Ed d, ‖z‖ = ρ → |D z - D₀ z| ≤ η) :
    ∀ w : Ed d, ⟪x, w⟫ = 0 →
      |⟪ξ - ξ₀, w⟫| ≤ 2 * sqrt (2 * (A + A₀) * η) / ρ * ‖w‖ := by
  intro w hxw
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set c : ℝ := ρ / ‖w‖ with hc
  have hc0 : 0 < c := div_pos hρ hwn
  set v : Ed d := c • w with hv
  have hxv : ⟪x, v⟫ = 0 := by rw [hv, real_inner_smul_right, hxw, mul_zero]
  have hvn : ‖v‖ = ρ := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc]; field_simp
  have hsph : ∀ h : ℝ, ‖sphereCurve x v h‖ = ρ := fun h => by
    rw [norm_sphereCurve hxv (by rw [hvn, hx]), hx]
  have key := abs_sub_le_of_upper_lower (F := fun h => D (sphereCurve x v h))
    (F₀ := fun h => D₀ (sphereCurve x v h)) (a := ⟪ξ, v⟫) (a₀ := ⟪ξ₀, v⟫)
    hAA hη hh₀ hηh
    (fun h hh => by simpa only [sphereCurve_zero] using hup v hxv hvn h hh)
    (fun h hh => by
      have := (abs_le.1 (hlow v hxv hvn h hh)).1
      simp only [sphereCurve_zero]; linarith)
    (fun h _ => hclose _ (hsph h))
  have hin : ⟪ξ - ξ₀, v⟫ = c * ⟪ξ - ξ₀, w⟫ := by rw [hv, real_inner_smul_right]
  have hin' : ⟪ξ₀, v⟫ - ⟪ξ, v⟫ = -(c * ⟪ξ - ξ₀, w⟫) := by
    rw [← hin, inner_sub_left]; ring
  rw [hin', abs_neg, abs_mul, abs_of_pos hc0] at key
  have hcw : c * ‖w‖ = ρ := by rw [hc]; field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  have hs : 0 ≤ 2 * sqrt (2 * (A + A₀) * η) := by positivity
  calc |⟪ξ - ξ₀, w⟫| * ρ = c * |⟪ξ - ξ₀, w⟫| * ‖w‖ := by rw [← hcw]; ring
    _ ≤ 2 * sqrt (2 * (A + A₀) * η) * ‖w‖ := by gcongr

/-- **Covector error on a sphere.** Under the hypotheses of `abs_inner_sub_le_of_sphere`, if
`ξ` and `ξ₀` are unit for a self-adjoint `S` (the cometric at `x`), `ξ₀` points outwards with
margin `m` and `ξ` points outwards, then `‖ξ - ξ₀‖ ≤ (1 + 2 ρ ‖S‖ (2K + 1) / m) ε` with
`ε = 2 √(2 (A + A₀) η) / ρ`, once `ε ≤ 1` and `‖S‖ ρ ε ≤ m / 2`. -/
theorem norm_sub_le_of_sphere {D D₀ : Ed d → ℝ} {x ξ ξ₀ : Ed d} {ρ A A₀ η h₀ m K : ℝ}
    {S : Ed d →L[ℝ] Ed d}
    (hρ : 0 < ρ) (hx : ‖x‖ = ρ) (hAA : 0 < A + A₀) (hη : 0 ≤ η) (hh₀ : 0 < h₀)
    (hηh : 2 * η ≤ (A + A₀) * h₀ ^ 2)
    (hup : ∀ v : Ed d, ⟪x, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      D (sphereCurve x v h) ≤ D x + h * ⟪ξ, v⟫ + A * h ^ 2)
    (hlow : ∀ v : Ed d, ⟪x, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      |D₀ (sphereCurve x v h) - D₀ x - h * ⟪ξ₀, v⟫| ≤ A₀ * h ^ 2)
    (hclose : ∀ z : Ed d, ‖z‖ = ρ → |D z - D₀ z| ≤ η)
    (hS : ∀ a b, ⟪a, S b⟫ = ⟪S a, b⟫) (hSx : 0 ≤ ⟪x, S x⟫) (hm : 0 < m) (hK : ‖ξ₀‖ ≤ K)
    (hξ₀ : ⟪ξ₀, S ξ₀⟫ = 1) (hξ : ⟪ξ, S ξ⟫ = 1) (hout₀ : m ≤ ⟪x, S ξ₀⟫) (hout : 0 ≤ ⟪x, S ξ⟫)
    (hε1 : 2 * sqrt (2 * (A + A₀) * η) / ρ ≤ 1)
    (hsmall : ‖S‖ * ρ * (2 * sqrt (2 * (A + A₀) * η) / ρ) ≤ m / 2) :
    ‖ξ - ξ₀‖ ≤ (1 + 2 * ρ * ‖S‖ * (2 * K + 1) / m) * (2 * sqrt (2 * (A + A₀) * η) / ρ) := by
  have htan := abs_inner_sub_le_of_sphere hρ hx hAA hη hh₀ hηh hup hlow hclose
  have := norm_sub_le_of_tangential (x := x) (ξ := ξ₀) (η := ξ) hS hm (by positivity) hε1 hK
    (by rw [hx]; exact hsmall) hSx hξ₀ hξ hout₀ hout htan
  rwa [hx] at this

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
