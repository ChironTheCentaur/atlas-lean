/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleRussoBK

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleRussoBK`

* The BK bound for a pivotal edge instantiates on `ℤ²` in the box `Λ_3`.
* The pivotal inclusion instantiates on `ℤ³` for an arbitrary set `S`.
-/

@[expose] public section

open Set StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal

namespace MathlibExtTest.Probability.Percolation.TriangleRussoBK

/-- The BK bound for the edge `{0, e₁}` and the event `{0 ↔ x inside Λ_3}` on `ℤ²`. -/
example (p : ℝ≥0) (hp : p ≤ 1) (x : Site 2) :
    (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
        {ω | IsPivotal s(origin 2, ![1, 0])
          (withinConnEvent 2 (boxFinset 2 3 : Set (Site 2)) (origin 2) x) ω} ≤
      (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
          (withinConnEvent 2 (boxFinset 2 3 : Set (Site 2)) (origin 2) (origin 2)) *
        (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
          (withinConnEvent 2 (boxFinset 2 3 : Set (Site 2)) ![1, 0] x) +
      (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
          (withinConnEvent 2 (boxFinset 2 3 : Set (Site 2)) (origin 2) ![1, 0]) *
        (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
          (withinConnEvent 2 (boxFinset 2 3 : Set (Site 2)) (origin 2) x) :=
  trb_pivotal_prob_le p hp (boxFinset 2 3) (origin 2) x (origin 2) ![1, 0]

/-- A pivotal edge always splits the connection (statement instance on `ℤ³`). -/
example (S : Set (Site 3)) (o x : Site 3) (e : Sym2 (Site 3))
    (ω : ConfigSpace (Sym2 (Site 3))) (h : IsPivotal e (withinConnEvent 3 S o x) ω) :
    ∃ u v : Site 3, e = s(u, v) ∧
      ω ∈ disjointOccurrence (withinConnEvent 3 S o u) (withinConnEvent 3 S v x) :=
  trb_pivotal_subset h

end MathlibExtTest.Probability.Percolation.TriangleRussoBK
