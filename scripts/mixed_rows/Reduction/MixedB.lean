/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB28.Row
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB29.Row
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB30.Row
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB31.Row
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB32.Row

/-!
# Proposition 3.7 (b) of Jaswal (2026): the check `MixedBCheck`, proved

`mixedBCheck : MixedBCheck` (the row `reduction.mixedB` of the BB1-R2 check definitions). For each
row `(|𝒵|, n₀, R)` of `(28, 19, 1.32)`, `(29, 19, 1.32)`, `(30, 20, 1.32)`, `(31, 20, 1.32)`,
`(32, 21, 1.32)`, the data are the deposit file `certificates/mixed/b_n|𝒵|_n0-n₀_R1.320.json`: the
radial data `radialOfInt q mats`, the three-point data `tripleOfInt q d R U`,
`H = hPoly hs q En Ed`, `S = Sfun q P R`, `F` and `Q` from `fq`, `β₀ = beta₀ / q` and
`β₁ = beta₁ / q`. The tests are
`MixedB|𝒵|.tests` (`mixedB_tests_of` from the kernel-checked pair pieces and cap-credit charts, the
one-point tests, `LDLᵀ` certificates and triple charts); `β₁ ≤ β₀` is `MixedB|𝒵|.beta_le` and the
bound is `MixedB|𝒵|.c_bound`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction.Mixed

open D4Packing.PackingBounds

/-- One row of `MixedBCheck` from its tests at a radius written as a fraction. -/
theorem rowB_of {q : ℕ} {mats : List (List (List ℤ))} {U : List (List (List ℤ))}
    {P fq hs : List ℤ} {d N n0 : ℕ} {En Ed b0 b1 : ℤ} {R R' : ℝ} (hR : R = R')
    (h : MixedTests (radialOfInt q mats) (tripleOfInt q d R' U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P R') (Ffun q (fq.getD 0 0) (fq.getD 1 0))
      (Ffun q (fq.getD 2 0) (fq.getD 3 0)) g (tauf R') (xif R') R' N 24 (Lf N R') (1 / 10 ^ 6)
      ((b0 : ℝ) / q) ((b1 : ℝ) / q))
    (hb : (b1 : ℝ) / q ≤ (b0 : ℝ) / q)
    (hc : (radialOfInt q mats).c + (n0 : ℝ) * ((b0 : ℝ) / q) + ((N : ℝ) - n0) * ((b1 : ℝ) / q) +
      1 / 10 ^ 6 * ((N : ℝ) * ((N : ℝ) - 1)) < 24) :
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (β0 β1 : ℝ) (d : ℕ)
      (Jstar : Matrix (Fin 2) (Fin 2) ℝ) (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a => H.eval a) S F Q g (tauf R) (xif R)
        R N 24 (Lf N R) (1 / 10 ^ 6) β0 β1 ∧
      β1 ≤ β0 ∧
      X.c + n0 * β0 + ((N : ℝ) - n0) * β1 + 1 / 10 ^ 6 * ((N : ℝ) * ((N : ℝ) - 1)) < 24 := by
  subst hR
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, h, hb, hc⟩

/-- **Proposition 3.7 (b)'s check.** -/
theorem mixedBCheck : MixedBCheck := by
  intro k a R hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact rowB_of (by norm_num [MixedB28.Rn, MixedB28.Rd]) MixedB28.tests MixedB28.beta_le
      MixedB28.c_bound
  · exact rowB_of (by norm_num [MixedB29.Rn, MixedB29.Rd]) MixedB29.tests MixedB29.beta_le
      MixedB29.c_bound
  · exact rowB_of (by norm_num [MixedB30.Rn, MixedB30.Rd]) MixedB30.tests MixedB30.beta_le
      MixedB30.c_bound
  · exact rowB_of (by norm_num [MixedB31.Rn, MixedB31.Rd]) MixedB31.tests MixedB31.beta_le
      MixedB31.c_bound
  · exact rowB_of (by norm_num [MixedB32.Rn, MixedB32.Rd]) MixedB32.tests MixedB32.beta_le
      MixedB32.c_bound

end D4Packing.Reduction.Mixed
