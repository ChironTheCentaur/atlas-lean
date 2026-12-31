/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KernelToBox3D

/-!
# Weighted launches stay inside `{x > 0}` (tensor rigidity, K2B-3)

The cut weight `W′ = ownBendWeightCut` of `KernelToBox3D.normalFn` vanishes on steep launches
(`x λ² ≥ 3κ`). Along a launch with `W′ ≠ 0`, the boundary distance `X(s)` of the true curve has
`X(0) = x`, `X′(0) = c x² λ` and `X″ ≥ 2 c x² (κ - B x)`: `c` is the chart factor (`≤ 1`), and the
true bend dips below the frozen one by at most `B x` (`B` = bend-variation bound). Then `X > 0` on
the whole launch as soon as `4 B x ≤ κ`, i.e. for `x(z) ≤ δ₀ = κ_min / (4B)`.

## Main results

* `taylor_lower`: `X″ ≥ m` on `[-T, T]` gives `X(s) ≥ X(0) + X′(0) s + m s² / 2` there.
* `shallow_of_ownBendWeightCut_ne_zero`: `W′ ≠ 0 ⇒ x λ² < 3κ`.
* `stays_pos_of_weight`: the headline, `W′ ≠ 0`, `4 B x ≤ κ`, `c ≤ 1` give `X > 0` on `[-T, T]`.
* Controls: `exit_of_bend_dip` (a launch at `x λ² / (4κ) = 0.7`, kept by `W′`, on a curve whose
  bend dips by `B x = κ / 2`, leaves `{x > 0}`; the same launch on the frozen curve stays inside,
  `frozen_stays_of_seven_tenths`) and `exit_of_no_cut` (without the cut, a steep launch with
  positive Gaussian weight leaves `{x > 0}` even on the frozen curve).

No mathematical novelty is claimed: completing the square along a parabola.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchStayPositive3D

open Real Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeightCut ownBendWeightCut_eq_zero
  ownBendWeight launchMoment)

/-- **Second-order lower Taylor bound.** If `X″ ≥ m` on `[-T, T]`, then
`X(s) ≥ X(0) + X′(0) s + m s² / 2` for `s ∈ [-T, T]`. -/
theorem taylor_lower {X X' X'' : ℝ → ℝ} {T m : ℝ}
    (hX : ∀ s ∈ Icc (-T) T, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc (-T) T, HasDerivAt X' (X'' s) s)
    (hm : ∀ s ∈ Icc (-T) T, m ≤ X'' s) :
    ∀ s ∈ Icc (-T) T, X 0 + X' 0 * s + m / 2 * s ^ 2 ≤ X s := by
  intro s hs
  have hT : 0 ≤ T := by linarith [hs.1, hs.2]
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  set g : ℝ → ℝ := fun t => X t - X 0 - X' 0 * t - m / 2 * t ^ 2 with hg
  set g' : ℝ → ℝ := fun t => X' t - X' 0 - m * t with hg'
  have hgd : ∀ t ∈ Icc (-T) T, HasDerivAt g (g' t) t := by
    intro t ht
    have := (((hX t ht).sub_const (X 0)).sub ((hasDerivAt_id' t).const_mul (X' 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (m / 2))
    exact this.congr_deriv (by simp only [hg']; push_cast; ring)
  have hgd' : ∀ t ∈ Icc (-T) T, HasDerivAt g' (X'' t - m) t := by
    intro t ht
    have := ((hX' t ht).sub_const (X' 0)).sub ((hasDerivAt_id' t).const_mul m)
    exact this.congr_deriv (by ring)
  -- `g'` is monotone on `[-T, T]`
  have hmono : MonotoneOn g' (Icc (-T) T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun t ht => (hgd' t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hgd' t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hgd' t (Ioo_subset_Icc_self ht)).deriv]
      linarith [hm t (Ioo_subset_Icc_self ht)]
  have hg'0 : g' 0 = 0 := by simp [hg']
  have hg0 : g 0 = 0 := by simp [hg]
  have hgs : 0 ≤ g s := by
    rcases le_total 0 s with h | h
    · -- `g` is monotone on `[0, T]`
      have hm' : MonotoneOn g (Icc 0 T) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · exact fun t ht => (hgd t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          exact fun t ht =>
            (hgd t ⟨by linarith [ht.1], ht.2.le⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          rw [(hgd t ⟨by linarith [ht.1], ht.2.le⟩).deriv, ← hg'0]
          exact hmono h0 ⟨by linarith [ht.1], ht.2.le⟩ ht.1.le
      have := hm' ⟨le_rfl, hT⟩ ⟨h, hs.2⟩ h
      linarith
    · -- `g` is antitone on `[-T, 0]`
      have ha : AntitoneOn g (Icc (-T) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · exact fun t ht => (hgd t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          exact fun t ht =>
            (hgd t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          rw [(hgd t ⟨ht.1.le, by linarith [ht.2]⟩).deriv, ← hg'0]
          exact hmono ⟨ht.1.le, by linarith [ht.2]⟩ h0 ht.2.le
      have := ha ⟨hs.1, h⟩ ⟨by linarith, le_rfl⟩ h
      linarith
  simp only [hg] at hgs
  linarith

/-- A launch kept by the cut weight is shallow: `W′ ≠ 0 ⇒ x λ² < 3κ`. -/
theorem shallow_of_ownBendWeightCut_ne_zero {F S : ℝ} {χ ζ : ℝ → ℝ}
    (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0) {x κ μ : ℝ} (hκ : 0 < κ)
    (hW : ownBendWeightCut F S χ ζ x κ μ ≠ 0) : x * μ ^ 2 < 3 * κ := by
  by_contra h
  exact hW (ownBendWeightCut_eq_zero hζ hκ (not_lt.1 h))

/-- **The parabola bound.** `x + c x² (μ s + κ' s²) > 0` for all `s` when `x μ² < 4κ'/c`; here in
the form used below: `x μ² < 3κ`, `κ' = κ - B x ≥ 3κ/4`, `0 < c ≤ 1`. -/
theorem parabola_pos {x μ κ B c : ℝ} (hx : 0 < x) (hκ : 0 < κ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hsmall : 4 * B * x ≤ κ) (hW : x * μ ^ 2 < 3 * κ) (s : ℝ) :
    0 < x + c * x ^ 2 * (μ * s + (κ - B * x) * s ^ 2) := by
  set k := κ - B * x with hk
  have hk34 : 3 * κ ≤ 4 * k := by rw [hk]; nlinarith
  have hkpos : 0 < k := by linarith
  -- complete the square: 4k (x + c x² (μ s + k s²)) = 4 k x - c x² μ² + c x² (2 k s + μ)²
  have hsq : 4 * k * (x + c * x ^ 2 * (μ * s + k * s ^ 2)) =
      x * (4 * k - c * (x * μ ^ 2)) + c * x ^ 2 * (2 * k * s + μ) ^ 2 := by ring
  have h1 : c * (x * μ ^ 2) < 4 * k := by
    have hxm : 0 ≤ x * μ ^ 2 := by positivity
    calc c * (x * μ ^ 2) ≤ 1 * (x * μ ^ 2) := by gcongr
      _ < 3 * κ := by linarith
      _ ≤ 4 * k := hk34
  have h2 : 0 < 4 * k * (x + c * x ^ 2 * (μ * s + k * s ^ 2)) := by
    rw [hsq]
    have : 0 < x * (4 * k - c * (x * μ ^ 2)) := mul_pos hx (by linarith)
    positivity
  exact pos_of_mul_pos_right h2 (by linarith)

/-- **K2B-3, the curve stays in `{x > 0}`.** Along a launch with cut weight `W′ ≠ 0`, a boundary
distance `X` with `X(0) = x > 0`, `X′(0) = c x² μ` and `X″ ≥ 2 c x² (κ - B x)` on `[-T, T]` stays
positive there, provided `4 B x ≤ κ` (`x ≤ δ₀ = κ / (4B)`) and `0 < c ≤ 1`. -/
theorem stays_pos_of_weight {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {x κ μ B c T : ℝ} (hx : 0 < x) (hκ : 0 < κ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hsmall : 4 * B * x ≤ κ) (hW : ownBendWeightCut F S χ ζ x κ μ ≠ 0)
    {X X' X'' : ℝ → ℝ} (hX : ∀ s ∈ Icc (-T) T, HasDerivAt X (X' s) s)
    (hX' : ∀ s ∈ Icc (-T) T, HasDerivAt X' (X'' s) s)
    (hX0 : X 0 = x) (hX'0 : X' 0 = c * x ^ 2 * μ)
    (hbend : ∀ s ∈ Icc (-T) T, 2 * c * x ^ 2 * (κ - B * x) ≤ X'' s) :
    ∀ s ∈ Icc (-T) T, 0 < X s := by
  intro s hs
  have ht := taylor_lower hX hX' hbend s hs
  have hp := parabola_pos hx hκ hc hc1 hsmall
    (shallow_of_ownBendWeightCut_ne_zero hζ hκ hW) s
  rw [hX0, hX'0] at ht
  nlinarith

/-! ## Controls -/

/-- **Plant: the bend dip matters.** A launch at `x λ² / (4κ) = 0.7` (`x = 7/10`, `λ = 2`,
`κ = 1`: kept by `W′`, since `0.7 < 3/4`) on a curve whose bend dips by `B x = 1/2 > κ/4` leaves
`{x > 0}`: `X(s) = x + x² (λ s + (κ - B x) s²)` is negative at `s = -2`. -/
theorem exit_of_bend_dip :
    (7 / 10 : ℝ) * 2 ^ 2 / (4 * 1) = 7 / 10 ∧ ¬ (4 * (5 / 7 : ℝ) * (7 / 10) ≤ 1) ∧
      (7 / 10 : ℝ) + (7 / 10) ^ 2 * (2 * (-2) + (1 - 5 / 7 * (7 / 10)) * (-2) ^ 2) < 0 := by
  norm_num

/-- Control for the plant: the same launch on the frozen curve (`B = 0`) stays inside. -/
theorem frozen_stays_of_seven_tenths (s : ℝ) :
    0 < (7 / 10 : ℝ) + 1 * (7 / 10) ^ 2 * (2 * s + (1 - 0 * (7 / 10)) * s ^ 2) :=
  parabola_pos (x := 7 / 10) (μ := 2) (κ := 1) (B := 0) (by norm_num) (by norm_num) one_pos le_rfl
    (by norm_num) (by norm_num) s

/-- **Leak control: the cut is what keeps curves inside.** The Gaussian weight without the cut is
positive at the steep launch `x = 1`, `λ = 4`, `κ = 1` (whenever `launchMoment > 0`), and the frozen
curve `X(s) = 1 + (4 s + s²)` of that launch leaves `{x > 0}` at `s = -2`. -/
theorem exit_of_no_cut {F S : ℝ} {χ : ℝ → ℝ} (hm : 0 < launchMoment F S χ 1) :
    0 < ownBendWeight F S χ 1 4 ∧ (1 : ℝ) + 1 ^ 2 * (4 * (-2) + (1 - 0 * 1) * (-2) ^ 2) < 0 := by
  refine ⟨?_, by norm_num⟩
  unfold ownBendWeight
  positivity

end MathlibExt.Analysis.Scattering.LaunchStayPositive3D
