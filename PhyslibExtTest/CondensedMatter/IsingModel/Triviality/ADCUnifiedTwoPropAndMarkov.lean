/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCUnifiedTwoPropAndMarkov
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCUnifiedTwoPropAndMarkov`

* The current split `m ↦ (m|_Q, m|_{¬Q})` round-trips, and its two parts have disjoint support.
* #134's sub-radii are monotone, and edges leaving the outer ball leave every smaller ball.
* The half-open merge Prop holds trivially with `η = c₀ M`, and the reduction runs on it.
* A uniform finite-ball bound at `c₀ = 0` (always true) gives `η ≡ 0`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCUnifiedTwoPropAndMarkov

open StatMech.Ising.Triviality Filter
open StatMech.Lattice StatMech.Sharpness StatMech.Ising StatMech.Ising.Criticality

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Sym2 V → Prop) (m : ↥G.edgeFinset → ℕ) : (curSplit G Q).symm (curSplit G Q m) = m :=
  (curSplit G Q).symm_apply_apply m

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Sym2 V → Prop) (a : CurOn G Q) (b : CurOn G fun e => ¬ Q e) (e : ↥G.edgeFinset) :
    a.1 e = 0 ∨ b.1 e = 0 :=
  curOn_disjoint G a b e

example : ivSubR (fun _ => 4) 0 0 1 ≤ ivSubR (fun _ => 4) 0 0 2 :=
  ivSubR_mono (fun _ => 4) 0 0 (by norm_num)

example (n : ℕ) (u : {v // v ∈ StatMech.Ising.boxFinset 4 n})
    (e : Sym2 {v // v ∈ StatMech.Ising.boxFinset 4 n}) (he : ivOuterEdge n u 5 e) :
    ¬ ivInnerEdge n u 3 e :=
  not_ivInnerEdge_of_ivOuterEdge (by norm_num) e he

example (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (r : ℕ → ℕ → ℕ → ℕ) :
    InfVol4SubAnnulusCondMergeD T ρout M r (1 / 2) fun R => 1 / 2 * M R :=
  subAnnulusCondMergeD_trivial T ρout M r (by norm_num)

/-- The reduction applied to the trivial value gives a (trivially true) crossing bound. -/
example (T : ℕ → Finset ℕ) :
    InfVol4BufferTwoDisjointCrossings T (fun _ j => ivGeoHi 4 j) (fun _ j => ivGeoOut 4 j)
      fun R => (1 - 1 / 2) ^ ivSubM (fun _ => 4) R + 1 / 2 * ivSubM (fun _ => 4) R :=
  bufferTwoCrossings_geo_of_subAnnulusCondMergeD (m := fun _ => 4) (fun _ => by norm_num)
    (by norm_num) (by norm_num) (subAnnulusCondMergeD_trivial _ _ _ _ (by norm_num))

/-- At `c₀ = 0` the finite-ball bound always holds, so the corollary gives `η ≡ 0`. -/
example (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ) :
    InfVol4SubAnnulusCondMergeD T ρout M (ivSubR fun _ => 4) 0 fun _ => 0 := by
  classical
  refine subAnnulusCondMergeD_zero_of_ball le_rfl (fun R j => ivSubR_mono _ R j)
    (Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ i _ a => ?_)
  rw [zero_mul]
  refine wInt_nonneg (fun b => ?_) fun b => by split_ifs <;> norm_num
  exact StatMech.Ising.Triviality.pairW_nonneg _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCUnifiedTwoPropAndMarkov
