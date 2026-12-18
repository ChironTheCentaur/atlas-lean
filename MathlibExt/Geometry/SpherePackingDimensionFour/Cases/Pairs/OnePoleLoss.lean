/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Cases/Pairs/OnePoleLoss.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.OnePole

@[expose] public section

set_option autoImplicit false

/-!
# Lemma 6.7 (b): the loss at `S_*`

The second inequality of Lemma 6.7 (b), `𝓛(S_*) > 0.065` (`lossL_Sstar_gt_065`), and part (b) with
both of its inequalities (`onepole_b_chain`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The second inequality of Lemma 6.7 (b): `𝓛(S_*) > 0.065`. -/
theorem lossL_Sstar_gt_065 : (0.065 : ℝ) < lossL Sstar := by
  unfold lossL Sstar
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

/-- **Lemma 6.7 (b).** Let 24 points of `ℝ⁴` have norms `s_1, …, s_24 ∈ [2, 2.11525]` and one more
have norm `p ∈ [2.115246, 2.64]`, all at mutual distances at least `2`. Then
`Σ_{i ≤ 24} 𝓛(s_i − 2) > 𝓛(S_*) > 0.065`, with `S_*` as in Lemma 5.8. (From Lemma 5.8 restricted,
the hypothesis `hstab`.) -/
theorem onepole_b_chain (hstab : LemStabpoleRestricted) (y : Fin 24 → E4) (ys : E4)
    (hsep : Sep 2 y) (hsep' : ∀ i, 2 ≤ dist (y i) ys) (hy : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hp : 2.115246 ≤ ‖ys‖ ∧ ‖ys‖ ≤ 2.64) :
    lossL Sstar < ∑ i, lossL (‖y i‖ - 2) ∧ (0.065 : ℝ) < lossL Sstar :=
  ⟨onepole_b hstab y ys hsep hsep' hy hp, lossL_Sstar_gt_065⟩

end D4Packing.CasePairs
