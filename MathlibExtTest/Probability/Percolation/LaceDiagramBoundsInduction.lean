/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceDiagramBoundsInduction

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceDiagramBoundsInduction`

* The middle-copy diagram event holds on a five-site set, with no hypothesis.
* The `N`-step diagram bound and the bound on `Π^{(N+1)}` instantiate for bond probabilities in
  `[0, 1]`.
* The contraction input holds at `q = 0`, and the convergence theorem instantiates under it.
-/

@[expose] public section

namespace StatMech.Percolation

open Finset Filter Topology

example (ω : LeiCfg (Fin 5)) (A : Set (Fin 5)) (h1 : lei_thru ω A 0 3) (h2 : lei_conn ω 0 4) :
    ∃ y' ∈ A, ∃ m, ω ∈ ldi_ev4 0 m y' 3 m 4 ∨ ω ∈ ldi_ev4 0 y' m 3 m 4 :=
  ldi_thru_conn_do h1 h2

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (A : Set (Fin 5)) :
    lei_P q (fun ω => lei_thru ω A 0 3 ∧ lei_conn ω 0 4) ≤
      ∑ y', lei_ind (y' ∈ A) * ldi_mid q 0 3 y' 4 :=
  ldi_thru_conn_le hq A 0 3 4

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (B : Set (Fin 5)) (N : ℕ) :
    lei_F q 2 N B 1 ≤ ∑ y, lei_ind (y ∈ B) * ldi_H q 2 N 1 y :=
  ldi_F_le hq 2 N B 1

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (N : ℕ) :
    lei_Pi q 0 4 (N + 1) ≤ ldi_top q (ldi_H q 4 N) 0 :=
  ldi_Pi_le hq 0 4 N

example : ldi_Contraction (V := Fin 5) (fun _ => 0) 0 := ldi_contraction_zero

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1)
    (hC : ldi_Contraction q β) :
    Tendsto (fun M => lei_R q 0 4 M) atTop (𝓝 0) ∧
      lei_tau q 0 4 = lei_delta 0 4 + ldi_Pi_inf q 0 4 +
        ∑ u, ∑ v, q s(u, v) * (lei_delta 0 u + ldi_Pi_inf q 0 u) * lei_tau q v 4 :=
  ⟨(ldi_laceExpansion_converges hq h0 h1 hC).2.1 0 4,
    (ldi_laceExpansion_converges hq h0 h1 hC).2.2.2 0 4⟩

/-- At `q = 0` the whole expansion converges, with `β = 0`. -/
example : Tendsto (fun M => lei_R (V := Fin 5) (fun _ => 0) 0 4 M) atTop (𝓝 0) :=
  (ldi_laceExpansion_converges (fun _ => ⟨le_rfl, zero_le_one⟩) le_rfl zero_lt_one
    ldi_contraction_zero).2.1 0 4

end StatMech.Percolation
