/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Cases/Pairs/StepsClose.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Vertex

@[expose] public section

set_option autoImplicit false

-- Style linters off for this verbatim port (listed in the PR):
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The closing through Lemma 6.3

If a certificate excludes the system of Lemma 6.3, then `L > 1` (the sentence after the proof of
Lemma 6.3).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- Lemma 6.3 as used here: a configuration with `L ≤ 1` solves the system of Lemma 6.3. -/
theorem stepSolvable_of {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (y : Fin n → E4)
    (cls : Fin n → κ)
    (a v d : κ → ℝ) (hY : Classes y cls a v) (hd : ∀ r, 0 < d r)
    (hn : 1 ≤ ∑ i, stepH a v d (cls i)) (hL : stepL y cls a d ≤ 1) : StepSolvable cls a v d := by
  have hn' : 1 ≤ ∑ r, (ncl cls r : ℝ) * min 1 ((v r - a r) / d r) := by
    rw [sum_ncl cls (fun r => min 1 ((v r - a r) / d r))]; exact hn
  obtain ⟨u, hu, hu1, hcap⟩ := lem_steps y cls a v hY d hd (fun r => min 1 ((v r - a r) / d r))
    (fun r => ⟨le_rfl, min_le_left _ _⟩) hn' hL
  have hy0 : ∀ i, y i ≠ 0 := by
    intro i h0; have := hY.mem_lo i; have := hY.win_lo (cls i); rw [h0, norm_zero] at *; linarith
  exact ⟨fun i => dir (y i), fun i => norm_dir (hy0 i), u, ⟨hu, hu1⟩,
      fun i j hij => (hcap i j hij).2⟩

/-- If the system of Lemma 6.3 has no solution, then `L > 1`. -/
theorem steps_close {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (y : Fin n → E4)
    (cls : Fin n → κ)
    (a v d : κ → ℝ) (hY : Classes y cls a v) (hd : ∀ r, 0 < d r)
    (hn : 1 ≤ ∑ i, stepH a v d (cls i)) (hcheck : ¬ StepSolvable cls a v d) : 1 <
        stepL y cls a d := by
  by_contra h; push Not at h
  exact hcheck (stepSolvable_of y cls a v d hY hd hn h)

end D4Packing.CasePairs
