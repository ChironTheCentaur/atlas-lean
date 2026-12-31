/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# From injectivity on lenses to injectivity on a collar shell

The local injectivity theorems of Uhlmann–Vasy and Stefanov–Uhlmann–Vasy live on a LENS at a point
`p` of a strictly convex level sphere `S_{r_c} = {‖z‖ = r_c}`, and the lens depth `c₀(p)` they give
depends on `p`. This file does the covering step that turns those lens statements into a statement
on a whole shell `{r_c − δ' ≤ ‖z‖ ≤ r_c}`, by compactness of the sphere alone: NO lower bound on
`c₀(p)` uniform in `p` is assumed.

* `exists_shell_subset_of_cover`: if open sets `U p ∋ p` are given for the points of the sphere,
  then finitely many of them cover a whole shell `{r_c − δ' ≤ ‖z‖ ≤ r_c}`, `δ' > 0`.
* `exists_shell_eq_zero_of_lenses` (headline): let `Zero δ` say "the data vanish on every chord in
  depth at most `δ`", monotone in `δ`. If at each point `p` of the sphere some lens `O p` (open,
  containing `p`) has a depth `c p > 0` such that `Zero (c p)` forces `w = 0` on `O p` inside the
  ball, then there are `δ > 0` and `δ' ∈ (0, δ]` with: `Zero δ` forces `w = 0` on the shell
  `{r_c − δ' ≤ ‖z‖ ≤ r_c}`.

## Scope (read before using)

* ABSTRACT TOPOLOGY ONLY: `Zero`, the lenses `O p` and the field `w` are arbitrary. No metric, no
  geodesics, no lens theorem is proved here; the lens injectivity is the per-point hypothesis.
* The data width `δ` and the conclusion width `δ'` DIFFER in general: `δ` is the largest depth among
  finitely many chosen lenses, `δ'` the width they cover. Getting `δ' = δ` needs a depth bound
  uniform in `p`, which is not assumed. It is rung S8'' of `herglotz-d1/br12c2-step2/` (project
  files), for the per-pair hypothesis `CollarGradInjectivity` of BR-12c-2 (atlas-lean draft #1579),
  whose owner agreed (2026-12-30) to state it with `δ' ∈ (0, δ]` in this form.
* The lens statement (rung S8', and its proof S8''') and the chord/ray definitions it must use are
  NOT here; `Zero'` stands for "the chord data vanish on every chord that stays in depth `≤ δ`".

## References

No mathematical novelty is claimed: this is the compactness (tube-lemma) argument.

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332 (layer stripping from local lens injectivity).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial projection of `z ≠ 0` to the sphere of radius `r` is at distance `|r − ‖z‖|`. -/
theorem dist_radial (r : ℝ) (hr : 0 ≤ r) {z : E} (hz : z ≠ 0) :
    dist z ((r / ‖z‖) • z) = |r - ‖z‖| ∧ (r / ‖z‖) • z ∈ sphere (0 : E) r := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm]
    have : z - (r / ‖z‖) • z = (1 - r / ‖z‖) • z := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    rw [show (1 - r / ‖z‖) = (‖z‖ - r) / ‖z‖ by field_simp]
    rw [abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne', abs_sub_comm]
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hr,
      abs_of_pos hn, div_mul_cancel₀ _ hn.ne']

/-- **Covering by finitely many open sets.** Open sets `U p ∋ p` at the points of the sphere `S_r`
contain, through finitely many of them, a whole shell `{r − δ' ≤ ‖z‖ ≤ r}`. -/
theorem exists_shell_subset_of_cover [ProperSpace E] {r : ℝ} (hr : 0 < r) (U : E → Set E)
    (hU : ∀ p ∈ sphere (0 : E) r, IsOpen (U p) ∧ p ∈ U p) :
    ∃ t : Finset E, (∀ p ∈ t, p ∈ sphere (0 : E) r) ∧ ∃ δ' > 0, δ' < r ∧
      ∀ z : E, r - δ' ≤ ‖z‖ → ‖z‖ ≤ r → ∃ p ∈ t, z ∈ U p := by
  have hK : IsCompact (sphere (0 : E) r) := isCompact_sphere 0 r
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover_image (b := sphere (0 : E) r) (c := U)
    (fun p hp => (hU p hp).1) (fun p hp => mem_biUnion hp (hU p hp).2)
  obtain ⟨htS, htfin, hcov⟩ := ht
  set V : Set E := ⋃ p ∈ t, U p
  have hV : IsOpen V := isOpen_biUnion fun p hp => (hU p (htS hp)).1
  obtain ⟨ε, hε, hth⟩ := hK.exists_thickening_subset_open hV hcov
  refine ⟨htfin.toFinset, fun p hp => htS (htfin.mem_toFinset.1 hp), min (ε / 2) (r / 2),
    by positivity, by linarith [min_le_right (ε / 2) (r / 2)], fun z hz1 hz2 => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz1; linarith [min_le_right (ε / 2) (r / 2)]
  obtain ⟨hd, hq⟩ := dist_radial r hr.le hz0
  have hmem : z ∈ thickening ε (sphere (0 : E) r) := by
    rw [mem_thickening_iff]
    refine ⟨_, hq, ?_⟩
    rw [hd, abs_of_nonneg (by linarith)]
    linarith [min_le_left (ε / 2) (r / 2)]
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (hth hmem)
  exact ⟨p, htfin.mem_toFinset.2 hp, hzp⟩

/-- **From lenses to a shell (headline).** If at every point `p` of `S_r` a lens `O p` (open,
containing `p`) and a depth `c p > 0` are given such that zero data down to depth `c p` force
`w = 0` on the lens inside the ball, then for some `δ > 0` and `δ' ∈ (0, δ]`, zero data down to
depth `δ` force `w = 0` on the shell `{r − δ' ≤ ‖z‖ ≤ r}`. No uniformity in `p` is assumed. -/
theorem exists_shell_eq_zero_of_lenses [ProperSpace E] {F : Type*} [Zero F] {r : ℝ} (hr : 0 < r)
    (Zero' : ℝ → Prop) (hmono : ∀ a b, a ≤ b → Zero' b → Zero' a) (w : E → F)
    (O : E → Set E) (c : E → ℝ)
    (hlens : ∀ p ∈ sphere (0 : E) r, IsOpen (O p) ∧ p ∈ O p ∧ 0 < c p ∧
      (Zero' (c p) → ∀ z ∈ O p, ‖z‖ ≤ r → w z = 0)) :
    ∃ δ > 0, ∃ δ' > 0, δ' ≤ δ ∧
      (Zero' δ → ∀ z : E, r - δ' ≤ ‖z‖ → ‖z‖ ≤ r → w z = 0) := by
  obtain ⟨t, htS, δ', hδ', -, hcov⟩ :=
    exists_shell_subset_of_cover hr O fun p hp => ⟨(hlens p hp).1, (hlens p hp).2.1⟩
  set δ : ℝ := δ' + ∑ p ∈ t, c p
  have hsum : 0 ≤ ∑ p ∈ t, c p :=
    Finset.sum_nonneg fun p hp => (hlens p (htS p hp)).2.2.1.le
  refine ⟨δ, by positivity, δ', hδ', by linarith, fun hZ z hz1 hz2 => ?_⟩
  obtain ⟨p, hp, hzp⟩ := hcov z hz1 hz2
  have hcp : c p ≤ δ := by
    have := Finset.single_le_sum (f := c)
      (fun q hq => (hlens q (htS q hq)).2.2.1.le) hp
    linarith
  exact (hlens p (htS p hp)).2.2.2 (hmono _ _ hcp hZ) z hzp hz2

end MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D
