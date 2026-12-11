/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PPSubsetPSPACE

/-!
# Tests for the enumerate-and-count machine

The counter visits every word of its length once before it overflows, the tally starts so that
its last bit reads `2 c > 2 ^ m`, and the containments are stated for the canonical classes.
-/

namespace Cslib.Complexity.Counting.Tests

open Cslib.Complexity.Classes

/-- Three bits count `0, …, 7` and overflow exactly at the last one. -/
example : (List.range 8).map (fun k => bval (cnt 3 k)) = List.range 8 := by decide

example : (incrList (cnt 3 7)).2 = true ∧ (incrList (cnt 3 6)).2 = false := by decide

/-- The tally starts at `2 ^ (m - 1) - 1`, written with `m + 1` bits. -/
example : accInit 3 = [true, true, false, false] ∧ accInit 0 = [false] := by decide

/-- With `m = 2`, three acceptances out of four set the verdict bit and two do not. -/
example : (incr^[3] (accInit 2)).getLast? = some true ∧
    (incr^[2] (accInit 2)).getLast? = some false := by decide

example : MetaMathlibExt.ComplexityTheory.NP ⊆ PSPACE ∧ BPP ⊆ PSPACE ∧ PP ⊆ PSPACE :=
  ⟨MetaMathlibExt.Complexity.KeyTheorems.NPSubsetPSPACE.np_subset_pspace,
    MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetPSPACE.bpp_subset_pspace,
    MetaMathlibExt.Complexity.KeyTheorems.PPSubsetPSPACE.pp_subset_pspace⟩

end Cslib.Complexity.Counting.Tests
