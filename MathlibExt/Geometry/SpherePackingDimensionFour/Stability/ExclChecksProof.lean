/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.ExclGap0b
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.ExclGap1b
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.ExclGap2b
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.ExclGap3b
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.ExclGap4b
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.ExclGap5b

/-!
# The gaps by exclusion: `ExclChecks` holds

The hypothesis `exclusions` of the Jaswal package (`HYPOTHESES.md` row `exclusions`), proved: for
each of the six gaps `(Σ̄, E)` of Section D.6 the far limit `c`, the limit `t` and every one of the
28 patterns carry a certificate (`HalfFrameCert` capture or `ExclCert` exclusion), checked by the
kernel in the generated modules `ExclGap*` (data from the deposit's `budgets/A_*.cert.gz`). This
file only sorts the 168 certificates into the statement.

## Main result

* `exclChecks : ExclChecks`.
-/

@[expose] public section

namespace D4Packing.Bridge

/-- The gap `Σ̄ = 1 / 25`, `E = 13 / 50` has a certificate for every pattern. -/
theorem exclCheck0 : ExclCheck (1 / 25) (13 / 50) := by
  refine ⟨g0c, g0t, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun k => ?_⟩
  fin_cases k
  · exact Or.inr g0k0_excl
  · exact Or.inr g0k1_excl
  · exact Or.inr g0k2_excl
  · exact Or.inr g0k3_excl
  · exact Or.inr g0k4_excl
  · exact Or.inr g0k5_excl
  · exact Or.inr g0k6_excl
  · exact Or.inr g0k7_excl
  · exact Or.inr g0k8_excl
  · exact Or.inr g0k9_excl
  · exact Or.inr g0k10_excl
  · exact Or.inr g0k11_excl
  · exact Or.inr g0k12_excl
  · exact Or.inr g0k13_excl
  · exact Or.inl g0k14_hf
  · exact Or.inr g0k15_excl
  · exact Or.inr g0k16_excl
  · exact Or.inr g0k17_excl
  · exact Or.inr g0k18_excl
  · exact Or.inr g0k19_excl
  · exact Or.inr g0k20_excl
  · exact Or.inr g0k21_excl
  · exact Or.inr g0k22_excl
  · exact Or.inr g0k23_excl
  · exact Or.inr g0k24_excl
  · exact Or.inr g0k25_excl
  · exact Or.inr g0k26_excl
  · exact Or.inr g0k27_excl

/-- The gap `Σ̄ = 1 / 20`, `E = 23 / 100` has a certificate for every pattern. -/
theorem exclCheck1 : ExclCheck (1 / 20) (23 / 100) := by
  refine ⟨g1c, g1t, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun k => ?_⟩
  fin_cases k
  · exact Or.inr g1k0_excl
  · exact Or.inr g1k1_excl
  · exact Or.inr g1k2_excl
  · exact Or.inr g1k3_excl
  · exact Or.inr g1k4_excl
  · exact Or.inr g1k5_excl
  · exact Or.inr g1k6_excl
  · exact Or.inr g1k7_excl
  · exact Or.inr g1k8_excl
  · exact Or.inr g1k9_excl
  · exact Or.inr g1k10_excl
  · exact Or.inr g1k11_excl
  · exact Or.inr g1k12_excl
  · exact Or.inr g1k13_excl
  · exact Or.inl g1k14_hf
  · exact Or.inr g1k15_excl
  · exact Or.inr g1k16_excl
  · exact Or.inr g1k17_excl
  · exact Or.inr g1k18_excl
  · exact Or.inr g1k19_excl
  · exact Or.inr g1k20_excl
  · exact Or.inr g1k21_excl
  · exact Or.inr g1k22_excl
  · exact Or.inr g1k23_excl
  · exact Or.inr g1k24_excl
  · exact Or.inr g1k25_excl
  · exact Or.inr g1k26_excl
  · exact Or.inr g1k27_excl

/-- The gap `Σ̄ = 3 / 50`, `E = 21 / 100` has a certificate for every pattern. -/
theorem exclCheck2 : ExclCheck (3 / 50) (21 / 100) := by
  refine ⟨g2c, g2t, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun k => ?_⟩
  fin_cases k
  · exact Or.inr g2k0_excl
  · exact Or.inr g2k1_excl
  · exact Or.inr g2k2_excl
  · exact Or.inr g2k3_excl
  · exact Or.inr g2k4_excl
  · exact Or.inr g2k5_excl
  · exact Or.inr g2k6_excl
  · exact Or.inr g2k7_excl
  · exact Or.inr g2k8_excl
  · exact Or.inr g2k9_excl
  · exact Or.inr g2k10_excl
  · exact Or.inr g2k11_excl
  · exact Or.inr g2k12_excl
  · exact Or.inr g2k13_excl
  · exact Or.inl g2k14_hf
  · exact Or.inr g2k15_excl
  · exact Or.inr g2k16_excl
  · exact Or.inr g2k17_excl
  · exact Or.inr g2k18_excl
  · exact Or.inr g2k19_excl
  · exact Or.inr g2k20_excl
  · exact Or.inr g2k21_excl
  · exact Or.inr g2k22_excl
  · exact Or.inr g2k23_excl
  · exact Or.inr g2k24_excl
  · exact Or.inr g2k25_excl
  · exact Or.inr g2k26_excl
  · exact Or.inr g2k27_excl

/-- The gap `Σ̄ = 17 / 200`, `E = 19 / 100` has a certificate for every pattern. -/
theorem exclCheck3 : ExclCheck (17 / 200) (19 / 100) := by
  refine ⟨g3c, g3t, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun k => ?_⟩
  fin_cases k
  · exact Or.inr g3k0_excl
  · exact Or.inr g3k1_excl
  · exact Or.inr g3k2_excl
  · exact Or.inr g3k3_excl
  · exact Or.inr g3k4_excl
  · exact Or.inr g3k5_excl
  · exact Or.inr g3k6_excl
  · exact Or.inr g3k7_excl
  · exact Or.inr g3k8_excl
  · exact Or.inr g3k9_excl
  · exact Or.inr g3k10_excl
  · exact Or.inr g3k11_excl
  · exact Or.inr g3k12_excl
  · exact Or.inr g3k13_excl
  · exact Or.inl g3k14_hf
  · exact Or.inr g3k15_excl
  · exact Or.inr g3k16_excl
  · exact Or.inr g3k17_excl
  · exact Or.inr g3k18_excl
  · exact Or.inr g3k19_excl
  · exact Or.inr g3k20_excl
  · exact Or.inr g3k21_excl
  · exact Or.inr g3k22_excl
  · exact Or.inr g3k23_excl
  · exact Or.inr g3k24_excl
  · exact Or.inr g3k25_excl
  · exact Or.inr g3k26_excl
  · exact Or.inr g3k27_excl

/-- The gap `Σ̄ = 19 / 200`, `E = 9 / 50` has a certificate for every pattern. -/
theorem exclCheck4 : ExclCheck (19 / 200) (9 / 50) := by
  refine ⟨g4c, g4t, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun k => ?_⟩
  fin_cases k
  · exact Or.inr g4k0_excl
  · exact Or.inr g4k1_excl
  · exact Or.inr g4k2_excl
  · exact Or.inr g4k3_excl
  · exact Or.inr g4k4_excl
  · exact Or.inr g4k5_excl
  · exact Or.inr g4k6_excl
  · exact Or.inr g4k7_excl
  · exact Or.inr g4k8_excl
  · exact Or.inr g4k9_excl
  · exact Or.inr g4k10_excl
  · exact Or.inr g4k11_excl
  · exact Or.inr g4k12_excl
  · exact Or.inr g4k13_excl
  · exact Or.inl g4k14_hf
  · exact Or.inr g4k15_excl
  · exact Or.inr g4k16_excl
  · exact Or.inr g4k17_excl
  · exact Or.inr g4k18_excl
  · exact Or.inr g4k19_excl
  · exact Or.inr g4k20_excl
  · exact Or.inr g4k21_excl
  · exact Or.inr g4k22_excl
  · exact Or.inr g4k23_excl
  · exact Or.inr g4k24_excl
  · exact Or.inr g4k25_excl
  · exact Or.inr g4k26_excl
  · exact Or.inr g4k27_excl

/-- The gap `Σ̄ = 23 / 100`, `E = 2 / 25` has a certificate for every pattern. -/
theorem exclCheck5 : ExclCheck (23 / 100) (2 / 25) := by
  refine ⟨g5c, g5t, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun k => ?_⟩
  fin_cases k
  · exact Or.inr g5k0_excl
  · exact Or.inr g5k1_excl
  · exact Or.inr g5k2_excl
  · exact Or.inr g5k3_excl
  · exact Or.inr g5k4_excl
  · exact Or.inr g5k5_excl
  · exact Or.inr g5k6_excl
  · exact Or.inr g5k7_excl
  · exact Or.inr g5k8_excl
  · exact Or.inr g5k9_excl
  · exact Or.inr g5k10_excl
  · exact Or.inr g5k11_excl
  · exact Or.inr g5k12_excl
  · exact Or.inr g5k13_excl
  · exact Or.inl g5k14_hf
  · exact Or.inr g5k15_excl
  · exact Or.inr g5k16_excl
  · exact Or.inr g5k17_excl
  · exact Or.inr g5k18_excl
  · exact Or.inr g5k19_excl
  · exact Or.inr g5k20_excl
  · exact Or.inr g5k21_excl
  · exact Or.inr g5k22_excl
  · exact Or.inr g5k23_excl
  · exact Or.inr g5k24_excl
  · exact Or.inr g5k25_excl
  · exact Or.inr g5k26_excl
  · exact Or.inr g5k27_excl

/-- The six gaps by exclusion of Section D.6 (`HYPOTHESES.md` row `exclusions`). -/
theorem exclChecks : ExclChecks :=
  ⟨exclCheck0, exclCheck1, exclCheck2, exclCheck3, exclCheck4, exclCheck5⟩

end D4Packing.Bridge
