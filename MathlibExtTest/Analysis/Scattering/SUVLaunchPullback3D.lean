/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SUVLaunchPullback3D

/-!
# Tests for `SUVLaunchPullback3D`

* Non-vacuity: the flat curve `x + λ t + t²` with the identity launch map (`σ = scaleS`,
  `Φt (s, P') = P'`) meets every hypothesis of `launch_weight_bounds`, `launch_bridge` and
  `curve_weight_edgeC_bound_sqrt`, with the weight `W(p, t) = t` (so `a_δ = τ_δ`).
* `x_c` with `c = 0` is the plain edge word (`edgeWordC_zero_shift`).
* The vanishing hypothesis is load-bearing: a launch weight `≡ 1` is not `≤ C s`.
* Axiom audits.
-/

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.SUVCurveWeights3D
open MathlibExt.Analysis.Scattering.SUVLaunchPullback3D

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.SUVLaunchPullback3D

/-- `α ≡ 1`: the level function along the curve is `x + λ t + t²`. -/
def αflat : Coord ℝ → ℝ → ℝ := fun _ _ => 1

lemma exitTimeHyp_flat : ExitTimeHyp αflat univ 1 1 1 where
  smooth := contDiff_const
  isOpen := isOpen_univ
  r₀_pos := one_pos
  t₁_pos := one_pos
  κ_pos := one_pos
  lower _ _ _ _ := le_rfl
  convex p _ := by
    refine ⟨convex_Icc _ _, fun x _ y _ hxy a b ha hb hab => ?_⟩
    simp only [geodX, αflat, smul_eq_mul, mul_one]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have : 0 < a * (1 - a) * (x - y) ^ 2 := by
      have : 0 < 1 - a := hb
      have : 0 < (x - y) ^ 2 := by positivity [sub_ne_zero.2 hxy]
      positivity
    nlinarith

/-- The identity launch map: launch variables are the curve coordinates, the box scaling is the
curve scaling itself. -/
lemma launchRescaled_id :
    LaunchRescaled (E := Coord ℝ) (Q := ℝ) id (fun s P => scaleS s P) (fun z => z.2) univ where
  isOpen := isOpen_univ
  smooth := contDiff_snd.contDiffOn
  eq _ _ _ := rfl

/-- The ruled box `X ∈ [-½, ½]`, `q ∈ [-1, 1]`, `|Λ| ≤ 1`. -/
abbrev Kflat : Set (Coord ℝ) := curveK (Icc (-1) 1) 1 (1 / 2)

lemma Kflat_compact : IsCompact Kflat := isCompact_curveK isCompact_Icc 1 (1 / 2)

lemma Kflat_convex : Convex ℝ Kflat :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

lemma Kflat_box : Kflat ⊆ curveBox univ 1 := curveK_subset (subset_univ _) (by norm_num)

lemma s₀_lt : sC 1 1 1 1 / 2 < sC 1 1 1 1 := by
  have := sC_pos (Λ₀ := 1) exitTimeHyp_flat zero_le_one
  linarith

/-- Non-vacuity of `launch_weight_bounds`: `a_δ = τ_δ` on the flat curve, read through the identity
launch map, is `≤ C √δ` with its first two box-unit derivatives. -/
example : ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc 0 (sC 1 1 1 1 / 2), ∀ P' ∈ Kflat,
    ‖launchWeight αflat (fun _ t => t) 0 id (s ^ 2) (scaleS s P')‖ ≤ C * s ∧
    ‖fderiv ℝ (fun P'' => launchWeight αflat (fun _ t => t) 0 id (s ^ 2) (scaleS s P'')) P'‖ ≤
      C * s ∧
    ‖fderiv ℝ (fun P₁ => fderiv ℝ
      (fun P'' => launchWeight αflat (fun _ t => t) 0 id (s ^ 2) (scaleS s P'')) P₁) P'‖ ≤
      C * s :=
  launch_weight_bounds exitTimeHyp_flat zero_le_one contDiff_snd 0 (fun _ => rfl)
    launchRescaled_id Kflat_compact s₀_lt (subset_univ _) fun _ hz => Kflat_box hz.2

/-- Non-vacuity of `launch_bridge` (true = frozen launch map, so the comparison is exact). -/
example : ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc 0 (sC 1 1 1 1 / 2), ∀ P' ∈ Kflat,
    ‖launchWeight αflat (fun _ t => t) 0 id (s ^ 2) (scaleS s P') -
        launchWeight αflat (fun _ t => t) 0 id (s ^ 2) (scaleS s P')‖ ≤
      C * s * ‖(s, P').2 - (s, P').2‖ ∧
    ‖fderiv ℝ (fun P'' => launchWeight αflat (fun _ t => t) 0 id (s ^ 2) (scaleS s P'') -
        launchWeight αflat (fun _ t => t) 0 id (s ^ 2) (scaleS s P'')) P'‖ ≤
      C * s * (‖(s, P').2 - (s, P').2‖ +
        ‖fderiv ℝ (fun P'' => ((s, P'') : ℝ × Coord ℝ).2) P' -
          fderiv ℝ (fun P'' => ((s, P'') : ℝ × Coord ℝ).2) P'‖) :=
  launch_bridge exitTimeHyp_flat zero_le_one contDiff_snd 0 (fun _ => rfl) launchRescaled_id
    launchRescaled_id Kflat_compact s₀_lt (subset_univ _) Kflat_compact Kflat_convex Kflat_box
    (fun _ hz => hz.2) (fun _ hz => hz.2)

/-- Non-vacuity of `curve_bridge_pts` (points given directly). -/
example : ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc 0 (sC 1 1 1 1 / 2), ∀ (p pf : ℝ → Coord ℝ) (u : ℝ),
    p u ∈ Kflat → pf u ∈ Kflat → DifferentiableAt ℝ p u → DifferentiableAt ℝ pf u →
    ‖(exitTime αflat (s ^ 2) (scaleS s (p u)) - 0) -
        (exitTime αflat (s ^ 2) (scaleS s (pf u)) - 0)‖ ≤
      C * s * ‖p u - pf u‖ ∧
    ‖fderiv ℝ (fun u' => (exitTime αflat (s ^ 2) (scaleS s (p u')) - 0) -
        (exitTime αflat (s ^ 2) (scaleS s (pf u')) - 0)) u‖ ≤
      C * s * (‖p u - pf u‖ * ‖fderiv ℝ p u‖ + ‖fderiv ℝ p u - fderiv ℝ pf u‖) :=
  curve_bridge_pts (W := fun _ t => t) exitTimeHyp_flat zero_le_one contDiff_snd 0 (fun _ => rfl)
    Kflat_compact Kflat_convex Kflat_box s₀_lt

/-- Non-vacuity of the `x_c` bound: `c ≤ δ / 2`. -/
example (w : List (EdgeOp ℝ)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ c ∈ Icc 0 ((1 / 2) * δ), ∀ p,
      CurveRegion (Icc (-1) 1) 1 (1 / 2) δ p →
      ‖edgeWordC c w (fun p => exitTime αflat δ p - 0) p‖ ≤ C * Real.sqrt δ :=
  curve_weight_edgeC_bound_sqrt (W := fun _ t => t) exitTimeHyp_flat zero_le_one isCompact_Icc
    (subset_univ _) (by norm_num) contDiff_snd 0 (fun _ => rfl) (1 / 2) w

/-- `x_c` with `c = 0` is SUV's plain-`x` edge word. -/
example (w : List (EdgeOp ℝ)) (f : Coord ℝ → ℝ) : edgeWordC 0 w f = edgeWord w f :=
  edgeWordC_zero_shift w f

/-- **Control.** Without the vanishing `W(p, 0) = w₀`, a launch weight `≡ 1` (`W ≡ 1`, `w₀ = 0`)
is not `≤ C s` on any `(0, s₀]`. -/
theorem launch_bound_needs_vanishing {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ¬ ∃ C, ∀ s ∈ Ioc 0 s₀,
      ‖launchWeight αflat (fun _ _ => (1 : ℝ)) 0 (id : Coord ℝ → Coord ℝ) (s ^ 2)
        (scaleS s 0)‖ ≤ C * s := by
  rintro ⟨C, hC⟩
  set s := min s₀ (1 / (|C| + 1))
  have hpos : 0 < 1 / (|C| + 1) := by positivity
  have hs : s ∈ Ioc 0 s₀ := ⟨lt_min hs₀ hpos, min_le_left _ _⟩
  have h1 := hC s hs
  simp only [launchWeight, sub_zero, norm_one] at h1
  have h2 : C * s ≤ |C| * (1 / (|C| + 1)) :=
    (le_abs_self C |>.trans (le_refl _)) |> fun _ =>
      calc C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) hs.1.le
        _ ≤ |C| * (1 / (|C| + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
  have h3 : |C| * (1 / (|C| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

/-! ## Axiom audits -/

/-- info: 'MathlibExt.Analysis.Scattering.SUVLaunchPullback3D.slice_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slice_bounds

/-- info: 'MathlibExt.Analysis.Scattering.SUVLaunchPullback3D.launch_weight_bounds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launch_weight_bounds

/-- info: 'MathlibExt.Analysis.Scattering.SUVLaunchPullback3D.launch_bridge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launch_bridge

/-- info: 'MathlibExt.Analysis.Scattering.SUVLaunchPullback3D.curve_bridge_pts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curve_bridge_pts

/-- info: 'MathlibExt.Analysis.Scattering.SUVLaunchPullback3D.curve_weight_edgeC_bound_sqrt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curve_weight_edgeC_bound_sqrt

end MathlibExtTest.Analysis.Scattering.SUVLaunchPullback3D
