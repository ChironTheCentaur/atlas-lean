/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D

/-!
# Chords do not come back near a point of the sphere (`BR-13c-V2`, no re-entry)

Along a unit chord of the shell `r_in ≤ ‖x‖ ≤ R`, with the collar bounds and the convexity
condition `3 M R / (2 c₀) < 1` at `R` only, `‖γ‖² / 2` has second derivative at least
`κ = convexConst c₀ C M R` (`IsUnitShellGeodesic3D.second_deriv_ge`), so it lies above its Taylor
parabola of curvature `κ` at every time. A chord that passes within `ε` of a point `p ∈ S_r` with
small radial velocity is therefore within `ε` of `p` again only for times close to the first
pass. This is the no-re-entry step of `V2`: the global chord through a chart launch meets the
preimage of the chart cap only on its chart part.

## Main results

* `norm_sq_chord_ge`: `‖γ t‖²/2 ≥ ‖γ s‖²/2 + ⟪γ s, γ' s⟫ (t - s) + κ (t - s)²/2`.
* `chord_noReentry`: if `‖γ t₀ - p‖ ≤ ε`, `‖γ t - p‖ ≤ ε`, `‖p‖ = r`, `ε ≤ r` and
  `|⟪γ t₀, γ' t₀⟫| ≤ s`, then `|t - t₀| ≤ 2 s / κ + 2 √(r ε / κ)`.

## Scope

Unlike `CurvedNoReturnChords3D.noReturnChords_of_bounds`, no convexity beyond `R` and no bound on
a larger shell is used, which is what `V2`'s `CapSetting` provides. The bound is in time; the
chart part of the chord is long enough to contain it once `ε` and `s` are small.
-/

@[expose] public section

open Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordNoReentry3D

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
  {r_in R c₀ C M T : ℝ}

/-- **The radius grows quadratically away from any time.** Along a unit chord of the shell
`r_in ≤ ‖x‖ ≤ R` with the collar bounds and the convexity condition at `R`,
`‖γ t‖² / 2 ≥ ‖γ t₀‖² / 2 + ⟪γ t₀, γ' t₀⟫ (t - t₀) + κ (t - t₀)² / 2` with `κ = convexConst`. -/
theorem norm_sq_chord_ge (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r_in R c₀ C M)
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r_in R T) {s t : ℝ} (hs : s ∈ Icc (-T) T)
    (ht : t ∈ Icc (-T) T) :
    ‖γ s‖ ^ 2 / 2 + inner ℝ (γ s) (γ' s) * (t - s) +
      convexConst c₀ C M R / 2 * (t - s) ^ 2 ≤ ‖γ t‖ ^ 2 / 2 := by
  refine taylor_ge (φ := fun u => ‖γ u‖ ^ 2 / 2) (φ' := fun u => inner ℝ (γ u) (γ' u))
    (φ'' := fun u => ‖γ' u‖ ^ 2 + inner ℝ (γ u) (γ'' u)) (fun u hu => ?_) (fun u hu => ?_)
    (fun u hu => hγ.second_deriv_ge hc₀ hC hM hconv hg hu) hs ht
  · have := ((hγ.hasDeriv_γ u hu).norm_sq).div_const 2
    convert this using 1; rw [real_inner_comm]; ring
  · have := (hγ.hasDeriv_γ u hu).inner ℝ (hγ.hasDeriv_γ' u hu)
    convert this using 1; rw [real_inner_self_eq_norm_sq]; ring

/-- **No re-entry near a point of the sphere.** If a unit chord passes within `ε` of a point `p`
of `S_r` at time `t₀` with radial velocity `|⟪γ t₀, γ' t₀⟫| ≤ s`, then every time `t` at which it
is again within `ε` of `p` satisfies `|t - t₀| ≤ 2 s / κ + 2 √(r ε / κ)`. -/
theorem chord_noReentry (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r_in R c₀ C M)
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r_in R T) {p : E3} {r ε s t₀ t : ℝ}
    (hp : ‖p‖ = r) (hε : 0 ≤ ε) (hεr : ε ≤ r) (ht₀ : t₀ ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T)
    (h₀ : ‖γ t₀ - p‖ ≤ ε) (h₁ : ‖γ t - p‖ ≤ ε) (hs : |inner ℝ (γ t₀) (γ' t₀)| ≤ s) :
    |t - t₀| ≤ 2 * s / convexConst c₀ C M R + 2 * √(r * ε / convexConst c₀ C M R) := by
  set κ := convexConst c₀ C M R with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) hC
  have hq := norm_sq_chord_ge hc₀ hC hM hconv hg hγ ht₀ ht
  rw [← hκ] at hq
  -- radii
  have hlo : r - ε ≤ ‖γ t₀‖ := by
    have := norm_sub_norm_le p (p - γ t₀)
    rw [sub_sub_cancel, hp, norm_sub_rev] at this; linarith
  have hhi : ‖γ t‖ ≤ r + ε := by
    have := norm_le_norm_add_norm_sub' (γ t) p
    rw [hp] at this; linarith
  have hlo2 : (r - ε) ^ 2 ≤ ‖γ t₀‖ ^ 2 := pow_le_pow_left₀ (by linarith) hlo 2
  have hhi2 : ‖γ t‖ ^ 2 ≤ (r + ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhi 2
  set x := |t - t₀| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have hlin : -(s * x) ≤ inner ℝ (γ t₀) (γ' t₀) * (t - t₀) := by
    have := abs_mul (inner ℝ (γ t₀) (γ' t₀)) (t - t₀)
    have h2 : |inner ℝ (γ t₀) (γ' t₀) * (t - t₀)| ≤ s * x := by
      rw [this, ← hx]; exact mul_le_mul_of_nonneg_right hs hx0
    linarith [neg_abs_le (inner ℝ (γ t₀) (γ' t₀) * (t - t₀))]
  have hsq : (t - t₀) ^ 2 = x ^ 2 := by rw [hx, sq_abs]
  -- `κ x² ≤ 4 r ε + 2 s x`
  have hkey : κ * x ^ 2 ≤ 4 * r * ε + 2 * s * x := by
    rw [hsq] at hq; nlinarith
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs
  set B := 2 * √(r * ε / κ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hB2 : κ * B ^ 2 = 4 * r * ε := by
    rw [hB, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hε) hκ0.le)]
    field_simp; ring
  by_contra hcon
  rw [not_le] at hcon
  have hA : κ * (2 * s / κ) = 2 * s := by field_simp
  have hAs : 0 ≤ 2 * s / κ := by positivity
  have hxB : B ≤ x := by linarith
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hB0 with h | h
    · rcases eq_or_lt_of_le hAs with h' | h'
      · rw [← h, ← h'] at hcon; linarith
      · linarith
    · linarith
  have h1 : 0 < κ * x - 2 * s - κ * B := by
    have := mul_lt_mul_of_pos_left hcon hκ0
    rw [mul_add, hA] at this; linarith
  have h2 : 0 < (κ * x - 2 * s - κ * B) * x := mul_pos h1 hxpos
  have h3 : κ * B * B ≤ κ * B * x := mul_le_mul_of_nonneg_left hxB (by positivity)
  have h4 : (κ * x - 2 * s - κ * B) * x = κ * x ^ 2 - 2 * s * x - κ * B * x := by ring
  have h5 : κ * B ^ 2 = κ * B * B := by ring
  linarith

end MathlibExt.Analysis.Scattering.ChordNoReentry3D
