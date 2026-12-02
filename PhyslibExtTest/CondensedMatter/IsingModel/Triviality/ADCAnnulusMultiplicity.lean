/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusMultiplicity
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusMultiplicity`

* `U_4(x, x, x, x) = -2` and `⟨σ_x σ_x⟩ = 1` on a two-vertex path graph.
* The dyadic shell count on `ℤ⁴` at scale `0`.
* The sup-distance vanishes exactly on the diagonal.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusMultiplicity

open StatMech.Ising.Triviality

-- Diagonal Ursell value on the complete graph on two vertices.
example (β : ℝ) (J : Sym2 (Fin 2) → ℝ) (x : Fin 2) :
    ursell4 (⊤ : SimpleGraph (Fin 2)) β J x x x x = -2 :=
  ursell4_diag _ β J x

example (β : ℝ) (J : Sym2 (Fin 2) → ℝ) (x : Fin 2) :
    twoPt (⊤ : SimpleGraph (Fin 2)) β J x x = 1 :=
  twoPt_self _ β J x

-- Scale `0` of the 4D dyadic shell count: at most `625` sites.
example (S : Finset (StatMech.Lattice.Site 4)) (x : StatMech.Lattice.Site 4) :
    ((dyadicAnnulus S (supDist x) 0).card : ℝ) ≤ 625 := by
  simpa using card_dyadicAnnulus_supDist_le S x 0

-- The sup-distance vanishes exactly on the diagonal.
example (x : StatMech.Lattice.Site 4) : supDist x x = 0 := supDist_eq_zero_iff.mpr rfl

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAnnulusMultiplicity
