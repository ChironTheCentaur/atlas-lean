/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import WantedExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted

/-!
# Tests for the Fomin–Zelevinsky Laurent phenomenon
-/

open MathlibExt.RingTheory.ClusterAlgebra
open MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted

example {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) (hB : IsSkewSymmetrizable B) (w : List n) (i : n) :
    (mutateSeq w (initialCluster n, B)).1 i ∈ laurentSubalgebra n :=
  laurent_phenomenon B hB w i

/-- info: 'MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted.laurent_phenomenon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.RingTheory.ClusterAlgebra.LaurentPhenomenonWanted.laurent_phenomenon
