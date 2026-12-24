/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.P10

@[expose] public section

/-!
# Pair charts for the row `N23m3_p00` (generated, split form)

Data in `MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.Row`, sign tests in `P*`.
-/

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem ok : row.ok k00 k02 k10 k12 strips = true :=
  row.ok_of_pieces k00 k02 k10 k12 strips base
    (by intro p hp; simp only [k00, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c00_0, c00_1, c00_2, c00_3, c00_4, c00_5, c00_6, c00_7, c00_8, c00_9, c00_10, c00_11, c00_12, c00_13, c00_14, c00_15, c00_16])
    (by intro p hp; simp only [k02, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c02_0, c02_1, c02_2, c02_3, c02_4, c02_5, c02_6, c02_7, c02_8, c02_9, c02_10, c02_11, c02_12, c02_13, c02_14, c02_15, c02_16, c02_17, c02_18, c02_19])
    (by intro p hp; simp only [k10, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c10_0, c10_1, c10_2, c10_3, c10_4, c10_5, c10_6, c10_7, c10_8, c10_9, c10_10, c10_11, c10_12, c10_13, c10_14, c10_15, c10_16, c10_17, c10_18, c10_19])
    (by intro p hp; simp only [k12, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c12_0, c12_1, c12_2, c12_3, c12_4, c12_5, c12_6])
    (by intro p hp; simp only [strips, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl
        exacts [s_0, s_1, s_2])

/-- **The pair charts of the row.** -/
theorem charts : Charts.PairChartsUVK ((row.H1 : ℝ) / row.E) ((row.H2 : ℝ) / row.E)
    ((row.C : ℝ) / row.E) ((row.W1 : ℝ) / row.E) ((row.W2 : ℝ) / row.E)
    ((row.K : ℝ) / (row.E : ℝ) ^ 2) ((row.Lz : ℝ) / row.q) row.R :=
  row.pairChartsUVK_of k00 k02 k10 k12 strips ok

theorem round : UVRow.roundOK row0 row 713623846352979940529142984724747568191373312 = true := by decide +kernel

/-- **The pair charts of the row as given.** -/
theorem charts0 : Charts.PairChartsUVK ((row0.H1 : ℝ) / row0.E) ((row0.H2 : ℝ) / row0.E)
    ((row0.C : ℝ) / row0.E) ((row0.W1 : ℝ) / row0.E) ((row0.W2 : ℝ) / row0.E)
    ((row0.K : ℝ) / (row0.E : ℝ) ^ 2) ((row0.Lz : ℝ) / row0.q) row0.R :=
  UVRow.pairChartsUVK_of_round row0 row 713623846352979940529142984724747568191373312 round charts

end D4Packing.CasePairs.Ladder.UV.N23m3_p00
