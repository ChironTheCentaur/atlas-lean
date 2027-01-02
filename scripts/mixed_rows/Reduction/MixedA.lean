/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA25.Row
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA26.Row
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA27.Row

/-!
# Proposition 3.7 (a) of Jaswal (2026): the check `MixedACheck`, proved

`mixedACheck : MixedACheck` (the row `reduction.mixedA` of the BB1-R2 check definitions). For each
row `(|𝒵|, R)` of `(25, 1.021)`, `(26, 1.070)`, `(27, 1.100)`, the data are the deposit file
`certificates/mixed/a_n|𝒵|_R*.json`: the radial data `radialOfInt q mats`, the three-point data
`tripleOfInt q d R U`, `H = hPoly hs q En Ed`, `S = Sfun q P R`, `F` and `Q` from `fq`, and
`β = beta / q`. The tests are `MixedA|𝒵|.tests` (`mixedA_tests_of` from the kernel-checked pair
pieces, one-point test, `LDLᵀ` certificates and triple charts), and `c + |𝒵|β < 24` is
`MixedA|𝒵|.c_bound`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction.Mixed

open D4Packing.PackingBounds

/-- One row of `MixedACheck` from its tests at a radius written as a fraction. -/
theorem rowA_of {q : ℕ} {mats : List (List (List ℤ))} {U : List (List (List ℤ))}
    {P fq hs : List ℤ} {d N : ℕ} {En Ed β : ℤ} {R R' : ℝ} (hR : R = R')
    (h : MixedTests (radialOfInt q mats) (tripleOfInt q d R' U)
      (fun a => (hPoly hs q En Ed).eval a) (Sfun q P R') (Ffun q (fq.getD 0 0) (fq.getD 1 0))
      (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1) (tauf R') (xif R') R' N N (Lf N R') 0
      ((β : ℝ) / q) ((β : ℝ) / q))
    (hc : (radialOfInt q mats).c + (N : ℝ) * ((β : ℝ) / q) < 24) :
    ∃ (X : RadialData) (H : Polynomial ℝ) (S F Q : ℝ → ℝ) (b : ℝ) (d : ℕ)
      (Jstar : Matrix (Fin 2) (Fin 2) ℝ) (Jstar0 : Matrix (Fin 2) (Fin (sizeB d 0)) ℝ)
      (Jb : (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ),
      MixedTests X (tripleB d R Jstar Jstar0 Jb) (fun a => H.eval a) S F Q (fun _ => 1)
        (tauf R) (xif R) R N N (Lf N R) 0 b b ∧ X.c + N * b < 24 := by
  subst hR
  exact ⟨_, _, _, _, _, _, _, _, _, _, h, hc⟩

/-- **Proposition 3.7 (a)'s check.** -/
theorem mixedACheck : MixedACheck := by
  intro k R hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rowA_of (by norm_num [MixedA25.Rn, MixedA25.Rd]) MixedA25.tests MixedA25.c_bound
  · exact rowA_of (by norm_num [MixedA26.Rn, MixedA26.Rd]) MixedA26.tests MixedA26.c_bound
  · exact rowA_of (by norm_num [MixedA27.Rn, MixedA27.Rd]) MixedA27.tests MixedA27.c_bound

end D4Packing.Reduction.Mixed
