/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.P0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.P1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.P2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.P3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.P4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.P5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.P6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.P7

@[expose] public section

/-!
# Pair charts for the row `N23m3_p01` (generated, split form)

Data in `MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.Row`, sign tests in `P*`.
-/

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

/-- **The bound of the row on the marks with `a + b ≤ 1`.** -/
theorem charts : Charts.PairBoundS ((row.H1 : ℝ) / row.E) ((row.H2 : ℝ) / row.E)
    ((row.C : ℝ) / row.E) ((row.W1 : ℝ) / row.E) ((row.W2 : ℝ) / row.E)
    ((row.K : ℝ) / (row.E : ℝ) ^ 2) ((row.Lz : ℝ) / row.q) row.R :=
  row.pairBoundS_of k00 k02 k10 kE strips base
    (by intro p hp; simp only [k00, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c00_0, c00_1, c00_2, c00_3, c00_4, c00_5, c00_6, c00_7])
    (by intro p hp; simp only [k02, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c02_0, c02_1, c02_2, c02_3, c02_4, c02_5, c02_6])
    (by intro p hp; simp only [k10, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c10_0, c10_1, c10_2, c10_3, c10_4, c10_5, c10_6, c10_7, c10_8, c10_9])
    (by intro p hp; simp only [kE, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [cE_0, cE_1, cE_2, cE_3, cE_4, cE_5])
    (by intro p hp; simp only [strips, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        exacts [s_0, s_1, s_2, s_3])

theorem round : UVRow.roundOK row0 row 87112285931760246646623899502532662132736 = true := by decide +kernel

/-- **The bound of the row as given.** -/
theorem charts0 : Charts.PairBoundS ((row0.H1 : ℝ) / row0.E) ((row0.H2 : ℝ) / row0.E)
    ((row0.C : ℝ) / row0.E) ((row0.W1 : ℝ) / row0.E) ((row0.W2 : ℝ) / row0.E)
    ((row0.K : ℝ) / (row0.E : ℝ) ^ 2) ((row0.Lz : ℝ) / row0.q) row0.R :=
  UVRow.pairBoundS_of_round row0 row 87112285931760246646623899502532662132736 round charts

end D4Packing.CasePairs.Ladder.UV.N23m3_p01
