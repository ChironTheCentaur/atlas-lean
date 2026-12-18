/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Rigidity/CaptureHypothesis.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Labeling

@[expose] public section

set_option autoImplicit false

/-!
# Proposition 5.3 as a proposition

`PropCapture` is the statement of Proposition 5.3. The results of this folder that need it take it
as a hypothesis; it is proved from the certificates of Section D.6 in
`D4Packing.Capture.Coordinates`.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-- **Proposition 5.3.** Let `W` be `24` unit vectors of `ℝ⁴` and `σ` a labeling with
`⟨w_i, w_j⟩ ≤ 318/625` whenever `u_{σ(i)}` and `u_{σ(j)}` are adjacent. If `t_σ(W) ≤ 3/4`, then
`t_σ(W) < 0.0598`. (Adjacent roots are those with inner product `1/2`; `t_σ(W)` is `tsig w σ`.) -/
def PropCapture : Prop :=
  ∀ (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24)), (∀ i, w i ⬝ᵥ w i = 1) →
    (∀ i j, u (σ i) ⬝ᵥ u (σ j) = 1 / 2 → w i ⬝ᵥ w j ≤ 318 / 625) →
    tsig w σ ≤ 3 / 4 → tsig w σ < 0.0598

end D4Packing.Rigidity
