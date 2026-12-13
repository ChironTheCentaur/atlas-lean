/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedClose
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedClose`

* `InfVol4PairOneSidedOn` holds on tower 2 with an explicit rate.
* The tower-2 one-sided shell bound holds at 0 Props.
* The tower-2 rate bound and the scale gaps at block `0`.
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedClose

open Filter Topology
open StatMech.Ising StatMech.Ising.Triviality

/-- `InfVol4PairOneSidedOn` on tower 2, from the box infrared bound alone. -/
example : ∃ C : ℝ, 0 < C ∧ InfVol4PairOneSidedOn adL t2T t2Rlo (fun j => mwWlo (t2Win j))
    (fun j => mwWhi (t2Win j)) t2Rhi (fun R => 8 * t2ocK C * (1 / 4) ^ (t2J R / 2)) := by
  obtain ⟨C, hC0, hC⟩ := box4IR_exists
  exact ⟨C, hC0, t2oc_pairOneSidedOn hC0 hC⟩

/-- The tower-2 one-sided shell bound, with no hypothesis. -/
example : ∃ θ : ℕ → ℝ, (∀ R, 0 ≤ θ R) ∧ Tendsto θ atTop (𝓝 0) ∧ InfVol4T2ShellOneSided5 θ :=
  exists_infVol4T2ShellOneSided5

/-- The rate at block `0`. -/
example (C : ℝ) :
    t2ocTheta C (t2Rlo 0) (t2ocD 0) (mwWlo (t2Win 0)) (mwWhi (t2Win 0)) (t2ocD' 0) (t2Rhi 0) ≤
      8 * t2ocK C := by
  simpa using t2oc_theta_le C 0

/-- The scale gaps at block `0`. -/
example : 2 * t2Rlo 0 ≤ t2ocD 0 ∧ 2 * t2ocD' 0 ≤ t2Rhi 0 :=
  ⟨(t2oc_gaps 0).2.1, (t2oc_gaps 0).2.2.2.2.2⟩

#print axioms t2ocStateEquiv
#print axioms t2ocRest
#print axioms t2ocCoup
#print axioms t2oc_trail_factor_ev
#print axioms t2oc_tsum_split
#print axioms t2oc_trailWeight_nonneg
#print axioms t2oc_coupOn_nonneg
#print axioms t2oc_expectationJ_coupOn_le
#print axioms t2oc_currentSum_eq
#print axioms t2oc_twoCoup_le
#print axioms t2oc_single_conn_le
#print axioms t2oc_summable_ind
#print axioms t2oc_summable_nn
#print axioms t2oc_currentSum_eq_tsum
#print axioms t2oc_return_le
#print axioms t2oc_single_split
#print axioms t2oc_res_rest
#print axioms t2ocReorder
#print axioms t2oc_pair_factor
#print axioms t2ocH
#print axioms t2oc_M_eq
#print axioms t2oc_rest_conn_le
#print axioms t2ocRun_expl_mono_le
#print axioms t2ocRun_step
#print axioms t2ocRun_expl_vis
#print axioms t2ocRun_agree
#print axioms t2ocRun_frozen
#print axioms t2ocTrail_firstHit
#print axioms t2oc_conn_of_edge
#print axioms t2oc_adj_of_edge
#print axioms t2oc_ofEdgeFun_apply
#print axioms t2ocRun_conn_rest
#print axioms t2oc_walk_exits_inward
#print axioms t2oc_walk_entered_outward
#print axioms t2oc_path_firstHit
#print axioms t2oc_level
#print axioms t2ocLevelSet
#print axioms t2ocRestEv
#print axioms t2ocRetEv
#print axioms t2oc_shell_of_conn
#print axioms t2oc_firstHit_level
#print axioms t2oc_retEv_of_visit
#print axioms t2oc_run_end
#print axioms t2ocPairCur
#print axioms t2oc_oneSided_cases
#print axioms t2ocSph
#print axioms t2ocBall
#print axioms t2ocRestSum
#print axioms t2ocRetSum
#print axioms t2oc_ind_le_sum
#print axioms t2oc_tsum_mul_sum
#print axioms t2oc_pair_oneSided_le
#print axioms t2oc_restSum_le
#print axioms t2oc_retSum_le
#print axioms t2ocDist
#print axioms t2oc_sep
#print axioms t2oc_box4G_le_of
#print axioms t2oc_card_sph
#print axioms t2oc_card_ball
#print axioms t2oc_card_sph_real
#print axioms t2oc_card_ball_real
#print axioms t2ocK
#print axioms t2ocTheta
#print axioms t2oc_mul3_le
#print axioms t2oc_box_pair_le
#print axioms t2oc_four_div_le
#print axioms t2ocD
#print axioms t2ocD'
#print axioms t2oc_gaps
#print axioms t2oc_theta_le
#print axioms t2oc_pairOneSidedOn
#print axioms exists_infVol4T2ShellOneSided5
#print axioms adc_4d_master_of_derivZero_singleMix

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCT2ShellOneSidedClose
