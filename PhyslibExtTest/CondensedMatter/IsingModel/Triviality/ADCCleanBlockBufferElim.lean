/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCleanBlockBufferElim
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCleanBlockBufferElim`

* Rank and cardinality shifts when at most `D` elements are dropped.
* At most four blocks are unclean for a point, on the geometric blocks.
* The near-source Prop holds with `ε ≡ 1`, and the headline runs on its trivial value only as a
  type check (its content is `ε' → 0`).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCCleanBlockBufferElim

open StatMech.Ising.Triviality Filter

example : ((Finset.range 10).filter (· < 7)).card ≤
    (((Finset.range 10).filter (· ≠ 3)).filter (· < 7)).card + 1 :=
  card_filter_lt_le_add_of_sdiff (by decide) 7

example : (0.5 : ℝ) ^ 2 * (0.5 : ℝ) ^ 3 ≤ (0.5 : ℝ) ^ 5 :=
  pow_mul_pow_le_of_le (by norm_num) (by norm_num) (by norm_num)

open Classical in
example (m : ℕ) (hm : 1 ≤ m) (T : Finset ℕ) (xs : Fin 4 → StatMech.Lattice.Site 4)
    (u : StatMech.Lattice.Site 4) :
    (T \ T.filter fun j => IvClean (ivGeoLo m) (ivGeoOut m) xs u j).card ≤ 4 :=
  card_sdiff_filter_ivClean_le (fun j j' h => ivGeo_annuli_ordered hm j j' h) T xs u

example : ivGeoOut 4 0 ≤ ivGeoLo 4 1 := ivGeo_annuli_ordered (by norm_num) 0 1 (by norm_num)

/-- A source at distance `0` is near, hence clean for every block with `0 < rlo`. -/
example (rlo ρout : ℕ → ℕ) (h : ∀ j, 0 < rlo j) (u : StatMech.Lattice.Site 4) (j : ℕ) :
    IvClean rlo ρout (fun _ => u) u j := by
  intro i ⟨h1, _⟩
  have : supDist u ((fun _ => u) i) = 0 := supDist_eq_zero_iff.2 rfl
  have := h j
  omega

example (T : ℕ → Finset ℕ) (rlo ρin ρout : ℕ → ℕ → ℕ) :
    InfVol4NearSingleCurrentBoxMixing T rlo ρin ρout fun _ => 1 :=
  nearSingleCurrentBoxMixing_one T rlo ρin ρout

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCCleanBlockBufferElim
