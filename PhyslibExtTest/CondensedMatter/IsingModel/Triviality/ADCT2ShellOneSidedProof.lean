/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedProof
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedProof`

* Lemma 1.4 with `H` = all edges is the ordinary two-source switching.
* The per-pair Prop feeds #170's tower-2 one-sided Prop.
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedProof

open Filter Topology
open scoped symmDiff
open StatMech.Ising StatMech.Ising.Triviality

/-- Lemma 1.4 on the triangle with equal couplings and `H` = all edges. -/
example (β : ℝ) (J : Sym2 (Fin 3) → ℝ) (A B : Finset (Fin 3)) :
    t2osTwoCoupSum (⊤ : SimpleGraph (Fin 3)) β J J A B
        (t2osHEvent (⊤ : SimpleGraph (Fin 3)) (fun _ => True) (fun _ _ _ => True) 0 1) =
      t2osTwoCoupSum (⊤ : SimpleGraph (Fin 3)) β J J (A ∆ pairSrc 0 1) (B ∆ pairSrc 0 1)
        (t2osHEvent (⊤ : SimpleGraph (Fin 3)) (fun _ => True) (fun _ _ _ => True) 0 1) :=
  t2os_twoCoup_switch _ β J J _ (fun _ _ => rfl) A B _ 0 1

/-- The per-pair Prop on tower 2 gives `InfVol4T2ShellOneSided5` with twice the rate. -/
example {θ' : ℕ → ℝ} (hθ' : ∀ R, 0 ≤ θ' R)
    (hP : InfVol4PairOneSidedOn adL t2T t2Rlo (fun j => mwWlo (t2Win j))
      (fun j => mwWhi (t2Win j)) t2Rhi θ') :
    InfVol4T2ShellOneSided5 (fun R => 2 * θ' R) :=
  infVol4T2ShellOneSided5_of_pair hθ' hP

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedProof
