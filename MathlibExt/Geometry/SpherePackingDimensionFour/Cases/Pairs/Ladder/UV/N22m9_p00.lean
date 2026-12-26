/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.P30
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVSplit

@[expose] public section

/-!
# Pair charts for the row `N22m9_p00` (generated, split form)

Data in `MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.Row`, sign tests in `P*`.
-/

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

/-! Strip tests assembled from their pieces (`ChartsUVSplit`). -/
theorem s_0 : row.stripOK ⟨0, 8552259, 0, 8⟩ = true :=
  row.stripOK_k0 _ (by decide +kernel) rfl
    (chk2_x (chk2_y (chk2_x s_0_0 s_0_1) (chk2_x s_0_2 s_0_3)) (chk2_y (chk2_x s_0_4 s_0_5) (chk2_x s_0_6 s_0_7)))

theorem s_1 : row.stripOK ⟨8552259, 1, 1, 8⟩ = true :=
  row.stripOK_k1 _ (by decide +kernel) (by decide +kernel) rfl
    (chk2_x (chk2_y (chk2_x s_1_0 s_1_1) (chk2_x s_1_2 s_1_3)) (chk2_y (chk2_x s_1_4 s_1_5) (chk2_x s_1_6 s_1_7)))

theorem s_2 : row.stripOK ⟨8552260, 1634940, 1, 8⟩ = true :=
  row.stripOK_k1 _ (by decide +kernel) (by decide +kernel) rfl
    (chk2_x (chk2_y (chk2_x s_2_0 s_2_1) (chk2_x s_2_2 s_2_3)) (chk2_y (chk2_x s_2_4 s_2_5) (chk2_x s_2_6 s_2_7)))

theorem ok : row.ok k00 k02 k10 k12 strips = true :=
  row.ok_of_pieces k00 k02 k10 k12 strips base
    (by intro p hp; simp only [k00, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c00_0, c00_1, c00_2, c00_3, c00_4, c00_5, c00_6, c00_7, c00_8, c00_9, c00_10, c00_11, c00_12, c00_13, c00_14, c00_15, c00_16, c00_17, c00_18, c00_19, c00_20, c00_21, c00_22])
    (by intro p hp; simp only [k02, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c02_0, c02_1, c02_2, c02_3, c02_4, c02_5])
    (by intro p hp; simp only [k10, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c10_0, c10_1, c10_2, c10_3, c10_4, c10_5])
    (by intro p hp; simp only [k12, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c12_0, c12_1, c12_2, c12_3, c12_4, c12_5, c12_6, c12_7, c12_8, c12_9, c12_10, c12_11, c12_12, c12_13])
    (by intro p hp; simp only [strips, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl
        exacts [s_0, s_1, s_2])

/-- **The pair charts of the row.** -/
theorem charts : Charts.PairChartsUVK ((row.H1 : ℝ) / row.E) ((row.H2 : ℝ) / row.E)
    ((row.C : ℝ) / row.E) ((row.W1 : ℝ) / row.E) ((row.W2 : ℝ) / row.E)
    ((row.K : ℝ) / (row.E : ℝ) ^ 2) ((row.Lz : ℝ) / row.q) row.R :=
  row.pairChartsUVK_of k00 k02 k10 k12 strips ok

theorem round : UVRow.roundOK row0 row 1427247692705959881058285969449495136382746624 = true := by decide +kernel

/-- **The pair charts of the row as given.** -/
theorem charts0 : Charts.PairChartsUVK ((row0.H1 : ℝ) / row0.E) ((row0.H2 : ℝ) / row0.E)
    ((row0.C : ℝ) / row0.E) ((row0.W1 : ℝ) / row0.E) ((row0.W2 : ℝ) / row0.E)
    ((row0.K : ℝ) / (row0.E : ℝ) ^ 2) ((row0.Lz : ℝ) / row0.q) row0.R :=
  UVRow.pairChartsUVK_of_round row0 row 1427247692705959881058285969449495136382746624 round charts

end D4Packing.CasePairs.Ladder.UV.N22m9_p00
