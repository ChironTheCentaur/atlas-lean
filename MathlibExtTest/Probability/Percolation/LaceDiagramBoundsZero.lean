/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceDiagramBoundsZero

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceDiagramBoundsZero`

* Menger's theorem and the `E'` diagram event hold on a five-site set, with no hypothesis.
* The `N = 0` and `N = 1` bounds instantiate for bond probabilities in `[0, 1]`, also on the
  complete graph with bond density `p`.
* The weighted and split-weight forms instantiate.
-/

@[expose] public section

namespace StatMech.Percolation

open Finset

example : ldz_Menger2 (Fin 5) := ldz_menger2

example : ldz_EpDiagram (Fin 5) := ldz_epDiagram

example (ω : LeiCfg (Fin 5)) (h : lei_dbl ω 0 3) :
    ∃ W₁ W₂ : (ldz_G ω).Walk 0 3, W₁.edges.Disjoint W₂.edges :=
  ldz_menger2 ω 0 3 (by decide) h

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    lei_P q (fun ω => lei_dbl ω 0 4) ≤ lei_tau q 0 4 ^ 2 :=
  ldz_dbl_le_tau_sq hq (by decide)

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    lei_tau q 1 2 ≤ ∑ v, q s(1, v) * lei_tau q v 2 :=
  ldz_tau_le_step hq (by decide)

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : Fin 5) :
    0 ≤ lei_Pi q o x 0 ∧ lei_Pi q o x 0 ≤ (1 - lei_delta o x) * lei_tau q o x ^ 2 :=
  ⟨(ldz_Pi0_bound hq o x).1, (ldz_Pi0_bound hq o x).2.2⟩

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : Fin 5) :
    0 ≤ lei_Pi q o x 1 ∧ lei_Pi q o x 1 ≤ ldz_diag1 q o x :=
  ldz_Pi1_bound hq o x

example (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (o x : Fin 5) :
    lei_Pi (lei_graphQ (⊤ : SimpleGraph (Fin 5)) p) o x 1 ≤
      ldz_diag1 (lei_graphQ ⊤ p) o x := by
  refine (ldz_Pi1_bound (fun e => ?_) o x).2
  unfold lei_graphQ
  split_ifs
  · exact hp
  · exact ⟨le_rfl, zero_le_one⟩

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o : Fin 5) :
    ∑ x, (1 : ℝ) * lei_Pi q o x 0 ≤
      ∑ v, q s(o, v) * ∑ x ∈ univ.erase o, (1 : ℝ) * lei_tau q o x * lei_tau q v x :=
  ldz_sum_Pi0_bound hq o (fun _ => 1) (fun _ => zero_le_one)

example (q : Sym2 (Fin 5) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o : Fin 5) :
    ∑ x, (0 : ℝ) * lei_Pi q o x 1 ≤ 4 * ∑ x, ldz_diag1C q (fun _ _ => 0) o x :=
  ldz_sum_Pi1_split hq (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ _ _ _ _ => by norm_num) o

end StatMech.Percolation
