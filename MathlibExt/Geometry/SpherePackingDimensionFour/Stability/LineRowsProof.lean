/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow2458n26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRow3564n17

/-!
# The line tables the boxes use: `LineRowsCheck` holds

The hypothesis `lines` of the Jaswal package (`Hypotheses.PoleChecks.lines`, `HYPOTHESES.md` row
`lines`), proved: every pattern of each of the ten rows of the line tables has a `DEAD`, `ALIVE`
or `D4` certificate, checked by the kernel in the generated modules `LineRow*` (one per row, data
from the deposit's `lines_<c>_<n>.cert`). This file only sorts the 64 certificates into the
statement.

## Main result

* `lineRowsCheck : LineRowsCheck`.
-/

@[expose] public section

namespace D4Packing.Bridge


/-- The row `(2458/4096, 26/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow2458 :
    LineRowCheck classQ (2458 / 4096) (26 / 100) (573281 / 10 ^ 6) := by
  intro k
  fin_cases k
  · exact Or.inr (Or.inl r2458n26k0_alive)
  · exact Or.inr (Or.inl r2458n26k1_alive)
  · exact Or.inl r2458n26k2_dead
  · exact Or.inr (Or.inl r2458n26k3_alive)
  · exact Or.inl r2458n26k4_dead
  · exact Or.inl r2458n26k5_dead
  · exact Or.inr (Or.inl r2458n26k6_alive)
  · exact Or.inr (Or.inl r2458n26k7_alive)
  · exact Or.inr (Or.inl r2458n26k8_alive)
  · exact Or.inl r2458n26k9_dead
  · exact Or.inl r2458n26k10_dead
  · exact Or.inl r2458n26k11_dead
  · exact Or.inr (Or.inl r2458n26k12_alive)
  · exact Or.inl r2458n26k13_dead
  · exact Or.inr (Or.inr r2458n26k14_d4)
  · exact Or.inl r2458n26k15_dead
  · exact Or.inl r2458n26k16_dead
  · exact Or.inl r2458n26k17_dead
  · exact Or.inl r2458n26k18_dead
  · exact Or.inl r2458n26k19_dead
  · exact Or.inr (Or.inl r2458n26k20_alive)
  · exact Or.inr (Or.inl r2458n26k21_alive)
  · exact Or.inr (Or.inl r2458n26k22_alive)
  · exact Or.inr (Or.inl r2458n26k23_alive)
  · exact Or.inl r2458n26k24_dead
  · exact Or.inl r2458n26k25_dead
  · exact Or.inl r2458n26k26_dead
  · exact Or.inl r2458n26k27_dead

/-- The row `(3564/4096, 7/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n7 :
    LineRowCheck classQ18 (3564 / 4096) (((7 : ℕ) : ℚ) / 100) (lineX 7) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n7k0_dead
  · exact Or.inr (Or.inr r3564n7k1_d4)
  · exact Or.inl r3564n7k2_dead
  · exact Or.inl r3564n7k3_dead

/-- The row `(3564/4096, 10/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n10 :
    LineRowCheck classQ18 (3564 / 4096) (((10 : ℕ) : ℚ) / 100) (lineX 10) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n10k0_dead
  · exact Or.inr (Or.inr r3564n10k1_d4)
  · exact Or.inl r3564n10k2_dead
  · exact Or.inl r3564n10k3_dead

/-- The row `(3564/4096, 11/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n11 :
    LineRowCheck classQ18 (3564 / 4096) (((11 : ℕ) : ℚ) / 100) (lineX 11) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n11k0_dead
  · exact Or.inr (Or.inr r3564n11k1_d4)
  · exact Or.inl r3564n11k2_dead
  · exact Or.inl r3564n11k3_dead

/-- The row `(3564/4096, 12/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n12 :
    LineRowCheck classQ18 (3564 / 4096) (((12 : ℕ) : ℚ) / 100) (lineX 12) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n12k0_dead
  · exact Or.inr (Or.inr r3564n12k1_d4)
  · exact Or.inr (Or.inl r3564n12k2_alive)
  · exact Or.inl r3564n12k3_dead

/-- The row `(3564/4096, 13/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n13 :
    LineRowCheck classQ18 (3564 / 4096) (((13 : ℕ) : ℚ) / 100) (lineX 13) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n13k0_dead
  · exact Or.inr (Or.inr r3564n13k1_d4)
  · exact Or.inr (Or.inl r3564n13k2_alive)
  · exact Or.inl r3564n13k3_dead

/-- The row `(3564/4096, 14/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n14 :
    LineRowCheck classQ18 (3564 / 4096) (((14 : ℕ) : ℚ) / 100) (lineX 14) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n14k0_dead
  · exact Or.inr (Or.inr r3564n14k1_d4)
  · exact Or.inr (Or.inl r3564n14k2_alive)
  · exact Or.inr (Or.inl r3564n14k3_alive)

/-- The row `(3564/4096, 15/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n15 :
    LineRowCheck classQ18 (3564 / 4096) (((15 : ℕ) : ℚ) / 100) (lineX 15) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n15k0_dead
  · exact Or.inr (Or.inr r3564n15k1_d4)
  · exact Or.inr (Or.inl r3564n15k2_alive)
  · exact Or.inr (Or.inl r3564n15k3_alive)

/-- The row `(3564/4096, 16/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n16 :
    LineRowCheck classQ18 (3564 / 4096) (((16 : ℕ) : ℚ) / 100) (lineX 16) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n16k0_dead
  · exact Or.inr (Or.inr r3564n16k1_d4)
  · exact Or.inr (Or.inl r3564n16k2_alive)
  · exact Or.inr (Or.inl r3564n16k3_alive)

/-- The row `(3564/4096, 17/100)` of the line tables has a certificate for every pattern. -/
theorem lineRow3564n17 :
    LineRowCheck classQ18 (3564 / 4096) (((17 : ℕ) : ℚ) / 100) (lineX 17) := by
  intro k
  fin_cases k
  · exact Or.inl r3564n17k0_dead
  · exact Or.inr (Or.inr r3564n17k1_d4)
  · exact Or.inr (Or.inl r3564n17k2_alive)
  · exact Or.inr (Or.inl r3564n17k3_alive)

/-- The check `lines` of the Jaswal package (Section D.6, "Line tables"). -/
theorem lineRowsCheck : LineRowsCheck := by
  refine ⟨lineRow2458, fun n hn => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lineRow3564n7
  · exact lineRow3564n10
  · exact lineRow3564n11
  · exact lineRow3564n12
  · exact lineRow3564n13
  · exact lineRow3564n14
  · exact lineRow3564n15
  · exact lineRow3564n16
  · exact lineRow3564n17

end D4Packing.Bridge
