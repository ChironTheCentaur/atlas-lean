/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PerfectMatchingPolytope
import Mathlib.Tactic.NormNum

/-!
# Tests for the perfect matching polytope
-/

open Finset MathlibExt.Combinatorics.MatchingPolytopeWanted

namespace MathlibExtTest.Combinatorics.PerfectMatchingPolytope

/--
info: 'MathlibExt.Combinatorics.MatchingPolytopeWanted.perfectMatchingPolytope_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Combinatorics.MatchingPolytopeWanted.perfectMatchingPolytope_eq

private abbrev triangle := (⊤ : SimpleGraph (Fin 3))

example : (fun _ : triangle.edgeSet => (1 / 2 : ℝ)) ∉ perfectMatchingPolytope triangle := by
  rw [perfectMatchingPolytope_eq]
  intro hx
  have h := hx.2.2 univ (by decide)
  have hs : univ.filter (fun e : triangle.edgeSet =>
      (e : Sym2 (Fin 3)) ∉ (univ : Finset (Fin 3)).sym2 ∧
        (e : Sym2 (Fin 3)) ∉ (univ \ univ).sym2) = ∅ := by simp
  rw [hs, sum_empty] at h
  norm_num at h

end MathlibExtTest.Combinatorics.PerfectMatchingPolytope
