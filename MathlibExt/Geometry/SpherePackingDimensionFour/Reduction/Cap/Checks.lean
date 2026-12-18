/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Reduction/Cap/Checks.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Cap.CapData

@[expose] public section

set_option autoImplicit false

/-!
# The finite check of the proof of Lemma 3.2

`CapTreeCheck` states that the branch and bound of the proof of Lemma 3.2 closes: for each number
of terms from 1 to 9, the tree of the certificate passes the checker `check` on the initial box.
It is proved in `D4Packing.Reduction.Cap.TreeProof` by evaluation in the kernel.
-/

namespace D4Packing.CapLemma

/-- The finite check of the proof of Lemma 3.2: for each `ν = 1, …, 9`, the checker `check` accepts
the tree `capTree ν` on the initial box `[L₀, E]^ν`, with `L₀ = ⌊607E/1000⌋ = 636485` and
`E = 2^20`, so that every leaf box obtained from the splits is empty or passes its test, (V) for
`top`, (X) for `norm` and `square` and (D) for `taylor`, with the bound `61T/10` (the trees are
those of the certificate of Lemma 3.2 listed in Section 8). -/
def CapTreeCheck : Prop :=
  ∀ ν : ℕ, 1 ≤ ν → ν ≤ 9 → check ν (capTree ν) (fun _ => Lg) (fun _ => Bg) = true

end D4Packing.CapLemma
