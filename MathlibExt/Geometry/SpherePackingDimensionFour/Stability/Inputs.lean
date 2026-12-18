/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Bridge/Inputs.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Defs

@[expose] public section

set_option autoImplicit false

/-!
# Proposition 5.3 and Lemma D.4 as statements

Proposition 5.3 and Lemma D.4 as propositions. The first is a hypothesis of Proposition 5.5 here
(`thm_bridge_of_lemC26`); the second is proved as `lemGramframe`. In both, the minimum over
`Q ∈ O(4)` is `tsig`, an infimum, which is attained (`tsig_attained`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- **Proposition 5.3.** Let `W` be 24 unit vectors of `ℝ⁴` and `σ` a labeling with
`⟨w_i, w_j⟩ ≤ 318/625` whenever `u_σ(i)` and `u_σ(j)` are adjacent. If `t_σ(W) ≤ 3/4`, then
`t_σ(W) < 0.0598`. -/
def PropCapture : Prop :=
  ∀ (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)), (∀ i, ‖W i‖ = 1) →
    (∀ i j, Adjacent (σ i) (σ j) → inner ℝ (W i) (W j) ≤ (318 / 625 : ℝ)) →
    tsig W σ ≤ 3 / 4 → tsig W σ < 0.0598

/-- **Lemma D.4.** Let `W` and `Û` be `24 × 4` matrices, the rows of `W` unit vectors and those of
`Û` the roots of `D₄` in some order. If `Γ = ‖WWᵗ − ÛÛᵗ‖_F² ≤ 36`, then
`min_{Q ∈ O(4)} ‖W − ÛQ‖_F² ≤ 6 − √(36 − Γ)`. (The order is given by a labeling `σ`.) -/
def LemGramframe : Prop :=
  ∀ (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)), (∀ i, ‖W i‖ = 1) →
    (∑ i, ∑ j, (inner ℝ (W i) (W j) - inner ℝ (root (σ i)) (root (σ j))) ^ 2) ≤ 36 →
    tsig W σ ≤
        6 - Real.sqrt (36 - ∑ i, ∑ j, (inner ℝ (W i) (W j) - inner ℝ (root (σ i)) (root (σ j))) ^ 2)

end

end D4Packing.Bridge
