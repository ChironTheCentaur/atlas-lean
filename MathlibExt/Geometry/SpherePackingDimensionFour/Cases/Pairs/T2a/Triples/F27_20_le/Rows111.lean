/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.CutTab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Cut.L111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_000_jn_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_00h_jn_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_00m_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_00m_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_00m_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0h0_jn_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0hm_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0hm_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0hm_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0hm_j3_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0m0_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0m0_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0m0_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mh_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mh_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mh_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mh_j3_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j01_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j01_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j02_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j02_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j03_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j12_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j12_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j13_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_0mm_j23_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_h00_jn_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_h0m_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_h0m_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_h0m_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_h0m_j3_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hm0_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hm0_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hm0_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hm0_j3_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hmm_j01_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hmm_j02_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hmm_j03_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hmm_j12_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hmm_j13_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_hmm_j23_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m00_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m00_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m00_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0h_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0h_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0h_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0h_j3_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j01_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j01_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j02_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j02_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j03_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j12_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j12_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j13_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_m0m_j23_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mh0_j0_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mh0_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mh0_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mh0_j3_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mhm_j01_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mhm_j02_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mhm_j03_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mhm_j12_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mhm_j13_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mhm_j23_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j01_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j01_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j02_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j02_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j03_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j12_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j12_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j13_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mm0_j23_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmh_j01_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmh_j02_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmh_j03_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmh_j12_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmh_j13_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmh_j23_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j012_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j012_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j012_c2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j013_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j013_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j023_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j023_c1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j123_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.K111_mmm_j123_c1

/-!
# Triple row `111` of `F27_20_le` on the cut box

Generated by `gen_rows.py`: `tripleBound_rowT_cut` with the cut table `L111` (its `tab`, `hcomp`, `hcov`,
`hfit`), and its hypothesis `H` from the 91 cut cells, each by the theorem `cell` of its own module.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D4Packing.CasePairs.T2a.Triples.F27_20_le.Rows111

open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.F27_20_le

/-- The triple of the row. -/
abbrev tt : Fin 2 × Fin 2 × Fin 2 := D4Packing.CasePairs.T2a.F27_20_le.tab.ts.getD 3 (0, 0, 0)

theorem H : ∀ q ∈ D4Packing.CasePairs.T2aCut.L111.tab, ∀ cl ∈ q.2.2, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
    0 ≤ Charts.gram (fun e => (chartXC (CutTab.bq tt) (CutTab.wq tt) q.2.1 cl e).ev z) →
      0 ≤ ((rowPiecesC tab ubar tt (CutTab.L tt) (CutTab.bq tt) (CutTab.wq tt) q.2.1 cl).map (QE.ev z)).sum := by
  unfold D4Packing.CasePairs.T2aCut.L111.tab
  exact List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c000_jn, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_000_jn_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c00h_jn, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_00h_jn_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c00m_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_00m_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c00m_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_00m_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c00m_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_00m_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_c00m_j3] at hc),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0h0_jn, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0h0_jn_c0.cell),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_c0hh_jn] at hc),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0hm_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0hm_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0hm_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0hm_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0hm_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0hm_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0hm_j3, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0hm_j3_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0m0_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0m0_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0m0_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0m0_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0m0_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0m0_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_c0m0_j3] at hc),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mh_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mh_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mh_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mh_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mh_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mh_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mh_j3, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mh_j3_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mm_j01, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j01_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j01_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mm_j02, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j02_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j02_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mm_j03, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j03_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mm_j12, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j12_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j12_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mm_j13, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j13_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_c0mm_j23, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_0mm_j23_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_ch00_jn, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_h00_jn_c0.cell),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_ch0h_jn] at hc),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_ch0m_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_h0m_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_ch0m_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_h0m_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_ch0m_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_h0m_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_ch0m_j3, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_h0m_j3_c0.cell),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chh0_jn] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chhh_jn] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chhm_j0] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chhm_j1] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chhm_j2] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chhm_j3] at hc),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chm0_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hm0_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chm0_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hm0_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chm0_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hm0_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chm0_j3, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hm0_j3_c0.cell),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chmh_j0] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chmh_j1] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chmh_j2] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_chmh_j3] at hc),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chmm_j01, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hmm_j01_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chmm_j02, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hmm_j02_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chmm_j03, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hmm_j03_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chmm_j12, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hmm_j12_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chmm_j13, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hmm_j13_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_chmm_j23, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_hmm_j23_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm00_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m00_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm00_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m00_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm00_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m00_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_cm00_j3] at hc),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0h_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0h_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0h_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0h_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0h_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0h_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0h_j3, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0h_j3_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0m_j01, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j01_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j01_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0m_j02, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j02_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j02_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0m_j03, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j03_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0m_j12, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j12_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j12_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0m_j13, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j13_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cm0m_j23, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_m0m_j23_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmh0_j0, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mh0_j0_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmh0_j1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mh0_j1_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmh0_j2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mh0_j2_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmh0_j3, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mh0_j3_c0.cell),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_cmhh_j0] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_cmhh_j1] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_cmhh_j2] at hc),
    List.forall_mem_cons.2 ⟨(by intro cl hc; simp [D4Packing.CasePairs.T2aCut.L111.cells_cmhh_j3] at hc),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmhm_j01, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mhm_j01_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmhm_j02, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mhm_j02_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmhm_j03, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mhm_j03_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmhm_j12, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mhm_j12_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmhm_j13, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mhm_j13_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmhm_j23, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mhm_j23_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmm0_j01, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j01_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j01_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmm0_j02, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j02_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j02_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmm0_j03, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j03_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmm0_j12, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j12_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j12_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmm0_j13, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j13_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmm0_j23, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mm0_j23_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmh_j01, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmh_j01_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmh_j02, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmh_j02_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmh_j03, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmh_j03_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmh_j12, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmh_j12_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmh_j13, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmh_j13_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmh_j23, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmh_j23_c0.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmm_j012, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j012_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j012_c1.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j012_c2.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmm_j013, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j013_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j013_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmm_j023, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j023_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j023_c1.cell),
    List.forall_mem_cons.2 ⟨(by
      intro cl hc
      simp only [D4Packing.CasePairs.T2aCut.L111.cells_cmmm_j123, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j123_c0.cell
      · exact D4Packing.CasePairs.T2a.Triples.F27_20_le.K111_mmm_j123_c1.cell),
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **Triple row `111` of `F27_20_le`**: its `TripleBound` on the cut box, for every System of the file. -/
theorem row {ι : Type} [Fintype ι] (S : System (Fin 2) ι) (hh : ∀ r, S.h r = ubar r)
    (hn : ∀ r, ncl S.cls r = tab.n.getD r 0) :
    Charts.TripleBound (D4Packing.CasePairs.T2aCut.L111.hA 0) (D4Packing.CasePairs.T2aCut.L111.hA 1) (D4Packing.CasePairs.T2aCut.L111.hA 2) (CutTab.bq tt 0) (CutTab.bq tt 1) (CutTab.bq tt 2)
      (CutTab.wq tt 0 0) (CutTab.wq tt 0 1) (CutTab.wq tt 1 0) (CutTab.wq tt 1 2) (CutTab.wq tt 2 1)
      (CutTab.wq tt 2 2) (CutTab.L tt) (rowT S tab.fd tab.md tt) :=
  tripleBound_rowT_cut tab ubar S hh hn tt (CutTab.L tt) D4Packing.CasePairs.T2aCut.L111.hA (CutTab.bq tt) (CutTab.wq tt) D4Packing.CasePairs.T2aCut.L111.tab
    D4Packing.CasePairs.T2aCut.L111.hcomp D4Packing.CasePairs.T2aCut.L111.hcov D4Packing.CasePairs.T2aCut.L111.hfit H

end D4Packing.CasePairs.T2a.Triples.F27_20_le.Rows111
