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

#print axioms t2osCoupOn
#print axioms t2osRes
#print axioms t2osRes_add_compl
#print axioms t2os_weight_split
#print axioms t2osRes_eq_of_weight_ne_zero
#print axioms t2os_symmDiff_eq_iff
#print axioms t2osTwoCoupSum
#print axioms t2osSum
#print axioms t2osHEvent
#print axioms t2os_twoCoup_rep
#print axioms t2os_twoCoup_switch
#print axioms t2os_singleW_nonneg
#print axioms t2os_twoCoup_conn_le
#print axioms t2os_sources_congr_parity
#print axioms t2osDelta
#print axioms t2os_ofEdgeFun_delta
#print axioms t2os_sources_delta
#print axioms T2osTrailState
#print axioms t2osCand
#print axioms t2osOther
#print axioms t2osOther_spec
#print axioms t2osStep
#print axioms t2osRun
#print axioms t2osTrail
#print axioms t2osRun_succ
#print axioms t2osStep_cases
#print axioms t2osStep_of_cur_eq
#print axioms t2osStep_expl_sub
#print axioms t2osRun_expl_mono
#print axioms t2osRun_pattern
#print axioms t2osStep_congr
#print axioms t2osRun_congr
#print axioms t2osUsedInd
#print axioms t2os_sources_zero
#print axioms t2osRun_src
#print axioms t2os_sources_explored
#print axioms t2osRun_cand_nonempty
#print axioms t2osStep_expl_of_cand
#print axioms t2osRun_card
#print axioms t2osTrail_cur
#print axioms t2osTrail_eq_iff
#print axioms t2osExplSym
#print axioms t2os_mem_explSym
#print axioms t2osTrailWeight
#print axioms t2os_trail_factor_gen
#print axioms t2os_trail_factor
#print axioms InfVol4PairOneSidedOn
#print axioms wInt_ivRW_oneSided_le_of_pair
#print axioms shellOneSidedOn_of_pairOneSided
#print axioms infVol4T2ShellOneSided5_of_pair
#print axioms t2os_box4G_ge_half

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedProof
