/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.LaceExpansionIdentity

/-!
# Tests for `MathlibExt.Probability.Percolation.LaceExpansionIdentity`

* The `M`-step identity instantiates at `M = 0, 3` on a four-site graph, with no hypothesis.
* The remainder bounds and `Π^{(N)} ≥ 0` instantiate for bond probabilities in `[0, 1]`.
* The graph form, with the `p D` convolution, instantiates on the complete graph on `Fin 4`.
* `Π^{(0)} = ℙ(o ⇔ x) - δ`, and the cutting-bond decomposition holds for every configuration.
-/

@[expose] public section

namespace StatMech.Percolation

open Finset

example (q : Sym2 (Fin 4) → ℝ) (x : Fin 4) :
    lei_tau q 0 x = lei_delta 0 x + lei_PiM q 0 x 0 +
      ∑ u, ∑ v, q s(u, v) * (lei_delta 0 u + lei_PiM q 0 u 0) * lei_tau q v x +
      (-1) ^ (0 + 1) * lei_R q 0 x 0 :=
  lei_laceExpansionIdentity q 0 x 0

example (q : Sym2 (Fin 4) → ℝ) (o x : Fin 4) :
    lei_tau q o x = lei_delta o x + lei_PiM q o x 3 +
      ∑ u, ∑ v, q s(u, v) * (lei_delta o u + lei_PiM q o u 3) * lei_tau q v x +
      (-1) ^ (3 + 1) * lei_R q o x 3 :=
  lei_laceExpansionIdentity q o x 3

example (q : Sym2 (Fin 4) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : Fin 4) :
    0 ≤ lei_R q o x 2 ∧ lei_R q o x 2 ≤
      lei_Pi q o x 3 + ∑ u, ∑ v, q s(u, v) * lei_Pi q o u 3 * lei_tau q v x :=
  ⟨lei_R_nonneg hq o x 2, lei_R_le hq o x 2⟩

example (q : Sym2 (Fin 4) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : Fin 4) :
    0 ≤ lei_Pi q o x 2 := lei_Pi_nonneg hq o x (by norm_num)

example (p : ℝ) (o x : Fin 4) :
    lei_tau (lei_graphQ (⊤ : SimpleGraph (Fin 4)) p) o x = lei_delta o x +
      lei_PiM (lei_graphQ ⊤ p) o x 1 +
      p * ∑ u, ∑ v ∈ (⊤ : SimpleGraph (Fin 4)).neighborFinset u,
        (lei_delta o u + lei_PiM (lei_graphQ ⊤ p) o u 1) * lei_tau (lei_graphQ ⊤ p) v x +
      (-1) ^ (1 + 1) * lei_R (lei_graphQ ⊤ p) o x 1 :=
  lei_laceExpansionIdentity_graph ⊤ p o x 1

example (q : Sym2 (Fin 4) → ℝ) (o x : Fin 4) :
    lei_Pi q o x 0 = lei_P q (fun ω => lei_dbl ω o x) - lei_delta o x := lei_Pi_zero q o x

example (ω : LeiCfg (Fin 4)) (A : Set (Fin 4)) (w x : Fin 4) :
    lei_ind (lei_thru ω A w x) =
      lei_ind (lei_Ep ω A w x) + ∑ u, ∑ v, lei_ind (lei_Ep ω A w u ∧ lei_piv ω w x u v) :=
  lei_ind_cut ω A w x

example : lei_OneStep (fun _ : Sym2 (Fin 4) => (1 / 3 : ℝ)) := lei_oneStep _

end StatMech.Percolation
