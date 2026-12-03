/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceGenericTwoPoint

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceGenericTwoPoint`

* Both models are instances of the generic two-point function.
* Translation invariance and summability below `p_T` for the spread-out graph.
-/

@[expose] public section

open StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.LaceGenericTwoPoint

example : tri_conn 3 = lce_conn (hypercubicLattice 3) := lce_conn_hyper

example : htc_soConn 3 2 = lce_conn (htc_soGraph 3 2) := lce_soConn_eq 2

example (p : ℝ) (x y : Site 7) :
    lce_conn (htc_soGraph 7 5) p x y = lce_conn (htc_soGraph 7 5) p (origin 7) (y - x) :=
  lce_conn_sub (lce_transInv_so 5) p x y

example {p : ℝ} (hp0 : 0 ≤ p) (hp : p < lce_pT (htc_soGraph 7 5)) :
    Summable fun x : Site 7 => lce_conn (htc_soGraph 7 5) p (origin 7) x :=
  lce_summable_of_lt_pT hp0 hp

example (x : Site 2) : lce_conn (htc_soGraph 2 1) (1 / 2) x x = 1 :=
  lce_conn_self _ (by norm_num) x

end MathlibExtTest.Probability.Percolation.LaceGenericTwoPoint
