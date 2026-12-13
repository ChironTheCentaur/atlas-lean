/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2SingleCurrentMixing
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCT2SingleCurrentMixing`

* The tower-2 headline: an explicit `ε ≥ 0`, `ε → 0`, with single-current box mixing.
* A slab at scale `0` is one point; slab points sit at distance `[4^K, 2·4^K]`.
* The variance-budget arithmetic `(1 + 2s)/(1 - s)³ ≤ 1 + 20 s` at `s = 0`.
* The final algebra with no error terms.
* The axioms of every declaration.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCT2SingleCurrentMixing

open Filter Topology
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality

/-- The headline, with its `ε` nonnegative and tending to `0`. -/
example : ∃ ε : ℕ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (nhds 0) ∧
    InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j) t2Good1 ε :=
  exists_infVol4SingleCurrentBoxMixingGood_t2

/-- A slab at scale `0` has one point. -/
example (u : Site 4) : (slabPts u 0).card = 1 := by
  rw [card_slabPts]; norm_num

/-- Slab points sit at sup-distance between `4^K` and `2·4^K` from the centre. -/
example (u w : Site 4) (K : ℕ) (hw : w ∈ slabPts u K) : 4 ^ K ≤ supDist u w :=
  (slabPts_supDist hw).1

/-- The budget arithmetic at `s = 0`. -/
example : (1 + 0) / (1 - 0 : ℝ) ^ 3 + 0 / (1 - 0 : ℝ) ^ 3 ≤ 1 + 2 * (10 * 0) :=
  one_add_two_div_cube_le le_rfl (by norm_num)

/-- The final algebra with exact steps gives an exact product. -/
example (PAB PA PB : ℝ) (hPA0 : 0 ≤ PA) (hPA1 : PA ≤ 1)
    (h2 : |PAB - ∑ _i ∈ ({0} : Finset ℕ), (1 : ℝ) * (PA * PB)| ≤ 0)
    (h2' : |PB - ∑ _i ∈ ({0} : Finset ℕ), (1 : ℝ) * PB| ≤ 0) (hPB0 : 0 ≤ PB) (hPB1 : PB ≤ 1) :
    |PAB - PA * PB| ≤ 2 * 0 + 2 * 0 :=
  mix_algebra ({0} : Finset ℕ) (fun _ => 1) (fun _ => PA) (fun _ => PB)
    (fun _ _ => zero_le_one) (by simp) (fun _ _ => hPB0) (fun _ _ => hPB1) hPA0 hPA1 h2 h2'
    (fun _ _ => by simp)

#print axioms pairEventSum_swap
#print axioms pairEventSum_prod
#print axioms summable_pairEventSum_ind
#print axioms pairEventSum_mono
#print axioms pairEventSum_nonneg
#print axioms pairEventSum_split
#print axioms pairEventSum_le_add
#print axioms pairEventSum_le_one
#print axioms mix_currentSum_empty_pos
#print axioms pairW_sources_of_ne_zero
#print axioms pairEventSum_le_add_on
#print axioms MixCross
#print axioms pairEventSum_not_witness_le
#print axioms pairEventSum_conn_AB_approx
#print axioms pairEventSum_conn_eq
#print axioms pairEventSum_conn_conn_le
#print axioms mixAlpha
#print axioms mixR
#print axioms mixEta
#print axioms pairEventSum_L2
#print axioms sprob
#print axioms pairEventSum_left
#print axioms sprob_nonneg
#print axioms sprob_le_one
#print axioms finite_mix
#print axioms blockW
#print axioms blockW_nonneg
#print axioms sum_blockW
#print axioms mixEta_block_le
#print axioms sprob_summable
#print axioms sprob_den_nonneg
#print axioms sprob_mono
#print axioms sprob_or_le
#print axioms sprob_conn_le
#print axioms sprob_offCluster_le
#print axioms slabMap
#print axioms slabMap_injective
#print axioms slabPts
#print axioms card_slabPts
#print axioms slabPts_supDist
#print axioms slabPts_sub_mem
#print axioms slabPts_abs_le
#print axioms slabPts_mem_box
#print axioms slabSub
#print axioms mem_slabSub
#print axioms card_slabSub
#print axioms DRHarn
#print axioms DRBox
#print axioms doubleRegular4_DRHarn
#print axioms doubleRegular4_DRBox
#print axioms one_le_box_sum_Gc
#print axioms one_le_slab_Gc
#print axioms Gc_slab_pos
#print axioms mixR4
#print axioms mixR4_eq
#print axioms mixR4_le_ratio
#print axioms four_mul_le_of_gap
#print axioms box4G_near_far_le
#print axioms box4G_far_near_le
#print axioms sum_box4G_slab_le
#print axioms one_add_two_div_cube_le
#print axioms mixR4_pair_le
#print axioms mixEta_slabs_le
#print axioms ballIn
#print axioms ballOut
#print axioms mem_ballIn
#print axioms mem_ballOut
#print axioms cross_hβ
#print axioms cross_hJ
#print axioms currentSum_pairSrc_pos4
#print axioms offCluster_pair_spheres
#print axioms sprob_cross_near_le
#print axioms sprob_cross_far_le
#print axioms sprob_cross_pt_near_le
#print axioms sprob_cross_pt_far_le
#print axioms box4G_le_of_far
#print axioms inv_box4G_slab_le
#print axioms sum_near_inCluster_le
#print axioms sum_sq_spheres_le
#print axioms sum_far_inCluster_le
#print axioms near_pt_term_le
#print axioms sum_sq_sphere_pt_le
#print axioms HarnFlat
#print axioms HarnFlat.lower
#print axioms HarnFlat.mono
#print axioms harnFlat_of_goodHarnackPt
#print axioms harnFlat_of_DRHarn
#print axioms sprob_true
#print axioms ivInnerEdge_hPin
#print axioms ivOuterEdge_hPout
#print axioms slab_pos
#print axioms step1_le
#print axioms step2_le
#print axioms mix_algebra
#print axioms innerOuterDefect_eq_sprob
#print axioms four_pow_mono_of_gap
#print axioms defect_fixed
#print axioms eventually_box4G_ge
#print axioms t2Rhi_ge
#print axioms four_mul_le_pow8
#print axioms real_cube_div_le
#print axioms real_quart_div_le
#print axioms small_div
#print axioms defect_t2
#print axioms t2MixS
#print axioms t2MixEps
#print axioms t2MixS_nonneg
#print axioms tendsto_t2MixS
#print axioms t2MixEps_nonneg
#print axioms tendsto_t2MixEps
#print axioms exists_infVol4SingleCurrentBoxMixingGood_t2

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCT2SingleCurrentMixing
