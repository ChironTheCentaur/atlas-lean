/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvatureDecomposition3D

/-!
# Cotton tensor components of a conformally rescaled 3D metric (AH83, rung N4)

`cotton32_conformal_01`, `_02`, `_12`: for `g' = u g` with `u v = 1`, the components
`cotton32 g' i j k = cotton32 g i j k` for `i < j` and every `k`. Assembled into
`cotton32_conformal` in `CottonConformal3D`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-! Generated certificates: each component `cotton32 (u g) i j k - cotton32 g i j k` (`i < j`) is a
linear combination of the 3D Weyl identity `weyl3`, metric compatibility (`two_mul_d_g_x`,
`two_mul_d_ginv_x`), `g⁻¹ g = 1` and `d v = -v² d u`. -/
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 40000000 in
-- The generated `linear_combination` certificates are large.
theorem cotton32_conformal_01 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (k : Fin 3) :
    cotton32 (M.conformal u v huv) 0 1 k = cotton32 M 0 1 k := by
  fin_cases k
  · change cotton32 (M.conformal u v huv) 0 1 0 = cotton32 M 0 1 0
    have w001 := weyl3 M hd hg (fun a => M.d a u) 0 0 1
    have f2000 := two_mul_d_ginv_x M hg 0 0 0
    have f1001 := two_mul_d_g_x M hg 0 0 1
    have f2001 := two_mul_d_ginv_x M hg 0 0 1
    have f2002 := two_mul_d_ginv_x M hg 0 0 2
    have f2011 := two_mul_d_ginv_x M hg 0 1 1
    have f2012 := two_mul_d_ginv_x M hg 0 1 2
    have f2022 := two_mul_d_ginv_x M hg 0 2 2
    have f1100 := two_mul_d_g_x M hg 1 0 0
    have f2100 := two_mul_d_ginv_x M hg 1 0 0
    have f2101 := two_mul_d_ginv_x M hg 1 0 1
    have f2102 := two_mul_d_ginv_x M hg 1 0 2
    have f2111 := two_mul_d_ginv_x M hg 1 1 1
    have f2112 := two_mul_d_ginv_x M hg 1 1 2
    have f2122 := two_mul_d_ginv_x M hg 1 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w001
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2000
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1001
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2001
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2011
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2022
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1100
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2100
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2101
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2111
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2112
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2122
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w001 + (- 2 * (M.g 0 1) * v^2 * (M.d 0 u)^2) * f2000
      + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1001
      + (- 4 * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * v^2) * f2001
      + (- 4 * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * f2002
      + (- 2 * (M.g 0 1) * v^2 * (M.d 1 u)^2) * f2011
      + (- 4 * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^2) * f2012
      + (- 2 * (M.g 0 1) * v^2 * (M.d 2 u)^2) * f2022 + (- 16 * (M.d 0 (M.d 1 u))
      + 8 * (M.d 0 u) * (chr2 M 0 0 1) + 8 * (chr2 M 1 0 1) * (M.d 1 u)
      + 8 * (chr2 M 2 0 1) * (M.d 2 u) + 48 * v * (M.d 0 u) * (M.d 1 u)
      - 8 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 0 1) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u)
      - 16 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u)
      - 16 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u)) * (d_inv (M.d 0) u v huv)
      + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1100
      + (2 * (M.g 0 0) * v^2 * (M.d 0 u)^2) * f2100
      + (4 * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * v^2) * f2101
      + (4 * (M.d 0 u) * (M.g 0 0) * (M.d 2 u) * v^2) * f2102
      + (2 * (M.g 0 0) * v^2 * (M.d 1 u)^2) * f2111
      + (4 * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2) * f2112
      + (2 * (M.g 0 0) * v^2 * (M.d 2 u)^2) * f2122 + (16 * (M.d 0 (M.d 0 u))
      - 48 * v * (M.d 0 u)^2 - 8 * (M.d 0 u) * (chr2 M 0 0 0) - 8 * (chr2 M 1 0 0) * (M.d 1 u)
      - 8 * (chr2 M 2 0 0) * (M.d 2 u) + 8 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 0 0) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 0 0) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u)
      + 16 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 0) * (M.d 2 u)
      + 16 * v * (M.ginv 1 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u)) * (d_inv (M.d 1) u v huv)
      + (v * (sch16 M 0 0) * (M.d 1 u) - 12 * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.d 0 (M.d 0 u)) * (M.d 1 u) * v^2 - 8 * (chr2 M 0 0 1) * v^2 * (M.d 0 u)^2
      - 2 * v * (M.d 0 u) * (sch16 M 0 1) + 4 * (chr2 M 1 0 0) * v^2 * (M.d 1 u)^2
      + 16 * (M.d 0 u) * (M.d 0 (M.d 1 u)) * v^2 - 8 * (M.d 0 u) * (chr2 M 1 0 1) * (M.d 1 u) * v^2
      - 8 * (M.d 0 u) * (chr2 M 2 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 0 0) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 0 u) * (chr2 M 0 0 0) * (M.d 1 u) * v^2
      + 4 * (chr2 M 2 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 6 * (M.ginv 1 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 6 * (M.ginv 2 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2) * t00
      + (8 * v^3 * (M.d 0 u)^3 + v * (M.d 0 u) * (sch16 M 0 0)
      - 8 * (M.d 0 u) * (M.d 0 (M.d 0 u)) * v^2 + 4 * (chr2 M 0 0 0) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 0 1) * (M.g 0 1) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 0 2) * (M.g 0 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 1 1) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 1 2) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 0 u) * (chr2 M 1 0 0) * (M.d 1 u) * v^2
      + 4 * (M.d 0 u) * (chr2 M 2 0 0) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 2 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^3) * t01
      + (- 4 * (M.ginv 0 2) * (M.g 0 1) * v^3 * (M.d 0 u)^3
      - 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 2 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^3) * t02
      + (v * (M.d 1 u) * (sch16 M 0 1) - 8 * (M.d 0 (M.d 1 u)) * (M.d 1 u) * v^2
      - 8 * (chr2 M 0 1 1) * v^2 * (M.d 0 u)^2 - 4 * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 2 * v * (M.d 0 u) * (sch16 M 1 1) + 4 * (chr2 M 1 0 1) * v^2 * (M.d 1 u)^2
      + 16 * (M.d 0 u) * (M.d 1 (M.d 1 u)) * v^2 - 8 * (M.d 0 u) * (chr2 M 1 1 1) * (M.d 1 u) * v^2
      - 8 * (M.d 0 u) * (chr2 M 2 1 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 0 u) * (chr2 M 0 0 1) * (M.d 1 u) * v^2
      + 4 * (chr2 M 2 0 1) * (M.d 1 u) * (M.d 2 u) * v^2
      - 10 * (M.ginv 1 1) * (M.d 0 u) * (M.g 1 1) * v^3 * (M.d 1 u)^2
      - 8 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 2 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.d 0 u) * (M.g 1 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^3) * t10
      + (v * (M.d 0 u) * (sch16 M 0 1) - 8 * (M.d 0 u) * (M.d 0 (M.d 1 u)) * v^2
      + 4 * (chr2 M 0 0 1) * v^2 * (M.d 0 u)^2 + 12 * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      - 2 * (M.ginv 1 1) * (M.g 0 0) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 0 u) * (chr2 M 1 0 1) * (M.d 1 u) * v^2
      + 4 * (M.d 0 u) * (chr2 M 2 0 1) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 2 2) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 1) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 12 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3
      + 12 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3) * t11
      + (- 4 * (M.ginv 0 2) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      - 10 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 1 u)^2
      - 6 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 2 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 2 2) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 1 u)^2) * t12
      + (v * (M.d 1 u) * (sch16 M 0 2) - 8 * (M.d 0 (M.d 2 u)) * (M.d 1 u) * v^2
      - 8 * (chr2 M 0 1 2) * v^2 * (M.d 0 u)^2 - 2 * v * (M.d 0 u) * (sch16 M 1 2)
      + 4 * (chr2 M 1 0 2) * v^2 * (M.d 1 u)^2 + 16 * (M.d 0 u) * (M.d 1 (M.d 2 u)) * v^2
      - 8 * (M.d 0 u) * (chr2 M 1 1 2) * (M.d 1 u) * v^2
      - 8 * (M.d 0 u) * (chr2 M 2 1 2) * (M.d 2 u) * v^2
      - 4 * (M.d 0 u) * (M.d 1 u) * (M.d 2 u) * v^3
      - 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      - 2 * (M.ginv 1 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 0 u) * (M.d 1 u) * (chr2 M 0 0 2) * v^2
      + 4 * (M.d 1 u) * (chr2 M 2 0 2) * (M.d 2 u) * v^2
      - 6 * (M.ginv 2 2) * (M.d 0 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 1 1) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 0 2) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 6 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 10 * (M.ginv 1 2) * (M.d 0 u) * (M.g 2 2) * v^3 * (M.d 1 u)^2
      - 12 * (M.ginv 1 2) * (M.d 0 u) * (M.g 1 2) * (M.d 1 u) * (M.d 2 u) * v^3
      - 8 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 2 2) * (M.d 0 u) * (M.d 1 u) * (M.d 2 u) * (M.g 2 2) * v^3) * t20
      + (v * (M.d 0 u) * (sch16 M 0 2) - 8 * (M.d 0 (M.d 2 u)) * (M.d 0 u) * v^2
      + 4 * (chr2 M 0 0 2) * v^2 * (M.d 0 u)^2 + 4 * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 0) * v^3 * (M.d 2 u)^3
      + 4 * (M.ginv 0 0) * (M.g 0 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 0 2) * (M.g 2 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 0 u) * (M.d 1 u) * (chr2 M 1 0 2) * v^2
      + 4 * (M.d 0 u) * (chr2 M 2 0 2) * (M.d 2 u) * v^2
      - 6 * (M.ginv 1 1) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.d 2 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 0 1) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 0 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^3
      + 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t21
      + (- 4 * (M.ginv 0 2) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      - 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t22
  · change cotton32 (M.conformal u v huv) 0 1 1 = cotton32 M 0 1 1
    have w101 := weyl3 M hd hg (fun a => M.d a u) 1 0 1
    have f2000 := two_mul_d_ginv_x M hg 0 0 0
    have f2001 := two_mul_d_ginv_x M hg 0 0 1
    have f2002 := two_mul_d_ginv_x M hg 0 0 2
    have f1011 := two_mul_d_g_x M hg 0 1 1
    have f2011 := two_mul_d_ginv_x M hg 0 1 1
    have f2012 := two_mul_d_ginv_x M hg 0 1 2
    have f2022 := two_mul_d_ginv_x M hg 0 2 2
    have f2100 := two_mul_d_ginv_x M hg 1 0 0
    have f1101 := two_mul_d_g_x M hg 1 0 1
    have f2101 := two_mul_d_ginv_x M hg 1 0 1
    have f2102 := two_mul_d_ginv_x M hg 1 0 2
    have f2111 := two_mul_d_ginv_x M hg 1 1 1
    have f2112 := two_mul_d_ginv_x M hg 1 1 2
    have f2122 := two_mul_d_ginv_x M hg 1 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w101
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2000
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2001
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1011
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2011
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2022
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2100
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1101
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2101
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2111
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2112
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2122
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w101 + (- 2 * (M.g 1 1) * v^2 * (M.d 0 u)^2) * f2000
      + (- 4 * (M.g 1 1) * (M.d 1 u) * (M.d 0 u) * v^2) * f2001
      + (- 4 * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * f2002
      + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.d 0 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1011
      + (- 2 * (M.g 1 1) * v^2 * (M.d 1 u)^2) * f2011
      + (- 4 * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^2) * f2012
      + (- 2 * (M.g 1 1) * v^2 * (M.d 2 u)^2) * f2022 + (- 16 * (M.d 1 (M.d 1 u))
      + 8 * (M.d 1 u) * (chr2 M 1 1 1) + 8 * (chr2 M 0 1 1) * (M.d 0 u)
      + 8 * (chr2 M 2 1 1) * (M.d 2 u) + 48 * v * (M.d 1 u)^2
      - 8 * v * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 1 1) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.d 0 u)
      - 16 * v * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u)
      - 16 * v * (M.ginv 1 2) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u)) * (d_inv (M.d 0) u v huv)
      + (2 * (M.g 0 1) * v^2 * (M.d 0 u)^2) * f2100 + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.d 0 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1101
      + (4 * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * v^2) * f2101
      + (4 * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^2) * f2102
      + (2 * (M.g 0 1) * v^2 * (M.d 1 u)^2) * f2111
      + (4 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * f2112
      + (2 * (M.g 0 1) * v^2 * (M.d 2 u)^2) * f2122 + (16 * (M.d 0 (M.d 1 u))
      - 8 * (M.d 1 u) * (chr2 M 1 0 1) - 8 * (chr2 M 0 0 1) * (M.d 0 u)
      - 8 * (chr2 M 2 0 1) * (M.d 2 u) - 48 * v * (M.d 1 u) * (M.d 0 u)
      + 8 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 0 1) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u)
      + 16 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u)
      + 16 * v * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u)) * (d_inv (M.d 1) u v huv)
      + (- v * (M.d 1 u) * (sch16 M 0 1) - 12 * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (chr2 M 1 0 1) * v^2 * (M.d 1 u)^2 + 8 * (M.d 1 u) * (M.d 0 (M.d 1 u)) * v^2
      - 4 * (M.d 1 u) * (chr2 M 0 0 1) * (M.d 0 u) * v^2
      - 4 * (M.d 1 u) * (chr2 M 2 0 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 0 0) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      - 4 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 2 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t00
      + (- v * (sch16 M 0 1) * (M.d 0 u) - 16 * (M.d 1 u) * (M.d 0 (M.d 0 u)) * v^2
      - 4 * (chr2 M 0 0 1) * v^2 * (M.d 0 u)^2 + 2 * v * (M.d 1 u) * (sch16 M 0 0)
      + 8 * (M.d 0 (M.d 1 u)) * (M.d 0 u) * v^2 + 8 * (chr2 M 1 0 0) * v^2 * (M.d 1 u)^2
      + 12 * (M.d 1 u) * v^3 * (M.d 0 u)^2 - 4 * (M.d 1 u) * (chr2 M 1 0 1) * (M.d 0 u) * v^2
      - 4 * (chr2 M 2 0 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 8 * (M.d 1 u) * (M.d 0 u) * (chr2 M 0 0 0) * v^2
      + 8 * (M.d 1 u) * (chr2 M 2 0 0) * (M.d 2 u) * v^2
      - 8 * (M.ginv 2 2) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 1) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 2 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^3
      + 8 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t01
      + (- 4 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 2) * (M.g 0 0) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 2 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 2 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 2 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t02
      + (- 12 * v^3 * (M.d 1 u)^3 - v * (sch16 M 1 1) * (M.d 1 u)
      - 4 * (chr2 M 1 1 1) * v^2 * (M.d 1 u)^2 + 8 * (M.d 1 u) * (M.d 1 (M.d 1 u)) * v^2
      - 4 * (M.d 1 u) * (chr2 M 0 1 1) * (M.d 0 u) * v^2
      - 4 * (M.d 1 u) * (chr2 M 2 1 1) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 0) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 0) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2) * t10
      + (- v * (sch16 M 1 1) * (M.d 0 u) - 16 * (M.d 1 u) * (M.d 0 (M.d 1 u)) * v^2
      - 4 * (chr2 M 0 1 1) * v^2 * (M.d 0 u)^2 + 2 * v * (M.d 1 u) * (sch16 M 0 1)
      + 8 * (M.d 1 (M.d 1 u)) * (M.d 0 u) * v^2 + 8 * (chr2 M 1 0 1) * v^2 * (M.d 1 u)^2
      + 12 * (M.d 0 u) * v^3 * (M.d 1 u)^2 - 4 * (M.d 1 u) * (M.d 0 u) * (chr2 M 1 1 1) * v^2
      - 4 * (M.d 0 u) * (chr2 M 2 1 1) * (M.d 2 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 0 0) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      + 8 * (M.d 1 u) * (chr2 M 0 0 1) * (M.d 0 u) * v^2
      + 8 * (M.d 1 u) * (chr2 M 2 0 1) * (M.d 2 u) * v^2
      - 10 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 1) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t11
      + (- 2 * (M.ginv 0 2) * (M.g 0 0) * v^3 * (M.d 1 u)^3
      - 2 * (M.ginv 1 2) * (M.g 0 1) * v^3 * (M.d 1 u)^3
      - 2 * (M.ginv 2 2) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      - 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 1 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 2 2) * (M.g 1 1) * (M.d 1 u) * (M.d 0 u) * (M.d 2 u) * v^3) * t12
      + (- v * (M.d 1 u) * (sch16 M 1 2) - 12 * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (chr2 M 1 1 2) * v^2 * (M.d 1 u)^2 + 8 * (M.d 1 u) * (M.d 1 (M.d 2 u)) * v^2
      - 4 * (M.d 1 u) * (M.d 0 u) * (chr2 M 0 1 2) * v^2
      - 4 * (M.d 1 u) * (chr2 M 2 1 2) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 1 2) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 2 2) * (M.g 1 1) * v^3 * (M.d 2 u)^3
      - 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 0) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.g 2 2) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 6 * (M.ginv 0 0) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 0 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * (M.d 0 u) * (M.d 2 u) * v^3) * t20
      + (- v * (sch16 M 1 2) * (M.d 0 u) - 16 * (M.d 0 (M.d 2 u)) * (M.d 1 u) * v^2
      - 4 * (chr2 M 0 1 2) * v^2 * (M.d 0 u)^2 + 2 * v * (M.d 1 u) * (sch16 M 0 2)
      + 8 * (M.d 0 u) * (M.d 1 (M.d 2 u)) * v^2 + 8 * (chr2 M 1 0 2) * v^2 * (M.d 1 u)^2
      - 4 * (M.d 1 u) * (M.d 0 u) * (chr2 M 1 1 2) * v^2
      - 4 * (M.d 0 u) * (chr2 M 2 1 2) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 1 u) * (M.d 0 u) * (M.d 2 u) * v^3
      + 8 * (M.d 1 u) * (M.d 0 u) * (chr2 M 0 0 2) * v^2
      + 8 * (M.d 1 u) * (chr2 M 2 0 2) * (M.d 2 u) * v^2
      - 6 * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 2) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 2) * (M.d 0 u) * (M.g 2 2) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 2) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u) * (M.d 0 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 2 2) * (M.d 1 u) * (M.d 0 u) * (M.d 2 u) * (M.g 2 2) * v^3
      + 8 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t21
      + (4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 2 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t22
  · change cotton32 (M.conformal u v huv) 0 1 2 = cotton32 M 0 1 2
    have w201 := weyl3 M hd hg (fun a => M.d a u) 2 0 1
    have f2000 := two_mul_d_ginv_x M hg 0 0 0
    have f2001 := two_mul_d_ginv_x M hg 0 0 1
    have f2002 := two_mul_d_ginv_x M hg 0 0 2
    have f2011 := two_mul_d_ginv_x M hg 0 1 1
    have f1012 := two_mul_d_g_x M hg 0 1 2
    have f2012 := two_mul_d_ginv_x M hg 0 1 2
    have f2022 := two_mul_d_ginv_x M hg 0 2 2
    have f2100 := two_mul_d_ginv_x M hg 1 0 0
    have f2101 := two_mul_d_ginv_x M hg 1 0 1
    have f1102 := two_mul_d_g_x M hg 1 0 2
    have f2102 := two_mul_d_ginv_x M hg 1 0 2
    have f2111 := two_mul_d_ginv_x M hg 1 1 1
    have f2112 := two_mul_d_ginv_x M hg 1 1 2
    have f2122 := two_mul_d_ginv_x M hg 1 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2000
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2001
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2011
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2022
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2100
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2101
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2111
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2112
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2122
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w201 + (- 2 * (M.g 1 2) * v^2 * (M.d 0 u)^2) * f2000
      + (- 4 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * f2001
      + (- 4 * (M.g 1 2) * (M.d 2 u) * (M.d 0 u) * v^2) * f2002
      + (- 2 * (M.g 1 2) * v^2 * (M.d 1 u)^2) * f2011 + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 2 u) * (M.d 0 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f1012
      + (- 4 * (M.g 1 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f2012
      + (- 2 * (M.g 1 2) * v^2 * (M.d 2 u)^2) * f2022 + (- 16 * (M.d 1 (M.d 2 u))
      + 8 * (M.d 2 u) * (chr2 M 2 1 2) + 8 * (chr2 M 0 1 2) * (M.d 0 u)
      + 8 * (chr2 M 1 1 2) * (M.d 1 u) + 48 * v * (M.d 2 u) * (M.d 1 u)
      - 8 * v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 1 2) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u)
      - 16 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u) * (M.d 0 u)
      - 16 * v * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * (M.d 1 u)) * (d_inv (M.d 0) u v huv)
      + (2 * (M.g 0 2) * v^2 * (M.d 0 u)^2) * f2100
      + (4 * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2) * f2101
      + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 2 u) * (M.d 0 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f1102
      + (4 * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * v^2) * f2102
      + (2 * (M.g 0 2) * v^2 * (M.d 1 u)^2) * f2111
      + (4 * (M.d 2 u) * (M.g 0 2) * (M.d 1 u) * v^2) * f2112
      + (2 * (M.g 0 2) * v^2 * (M.d 2 u)^2) * f2122 + (16 * (M.d 0 (M.d 2 u))
      - 8 * (M.d 2 u) * (chr2 M 2 0 2) - 8 * (chr2 M 0 0 2) * (M.d 0 u)
      - 8 * (chr2 M 1 0 2) * (M.d 1 u) - 48 * v * (M.d 2 u) * (M.d 0 u)
      + 8 * v * (M.ginv 0 0) * (M.g 0 2) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 0 2) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 0 2) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u)
      + 16 * v * (M.ginv 0 2) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u)
      + 16 * v * (M.ginv 1 2) * (M.d 2 u) * (M.g 0 2) * (M.d 1 u)) * (d_inv (M.d 1) u v huv)
      + (- v * (M.d 2 u) * (sch16 M 0 1) - 4 * (chr2 M 2 0 1) * v^2 * (M.d 2 u)^2
      + 8 * (M.d 2 u) * (M.d 0 (M.d 1 u)) * v^2 - 12 * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3
      - 4 * (M.d 2 u) * (chr2 M 0 0 1) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 0 1) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      - 4 * (M.ginv 1 2) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3) * t00
      + (v * (M.d 2 u) * (sch16 M 0 0) - 8 * (M.d 0 (M.d 0 u)) * (M.d 2 u) * v^2
      + 4 * (M.d 2 u) * v^3 * (M.d 0 u)^2 + 4 * (chr2 M 2 0 0) * v^2 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 2 u) * (M.d 0 u) * (chr2 M 0 0 0) * v^2
      + 4 * (M.d 2 u) * (M.d 1 u) * (chr2 M 1 0 0) * v^2
      + 2 * (M.ginv 1 2) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 1 1) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2) * t01
      + (v * (M.d 1 u) * (sch16 M 0 0) - v * (M.d 0 u) * (sch16 M 0 1)
      - 8 * (M.d 0 (M.d 0 u)) * (M.d 1 u) * v^2 - 8 * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (chr2 M 0 0 1) * v^2 * (M.d 0 u)^2 + 4 * (chr2 M 1 0 0) * v^2 * (M.d 1 u)^2
      + 8 * (M.d 0 (M.d 1 u)) * (M.d 0 u) * v^2 - 4 * (M.d 2 u) * (M.d 0 u) * (chr2 M 2 0 1) * v^2
      - 4 * (chr2 M 1 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 1) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 2 u) * (M.d 1 u) * (chr2 M 2 0 0) * v^2
      + 4 * (M.d 0 u) * (M.d 1 u) * (chr2 M 0 0 0) * v^2
      + 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.d 2 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 1 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 1) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.d 2 u) * (M.g 0 1) * (M.d 0 u) * (M.d 1 u) * v^3
      + 4 * (M.ginv 2 2) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t02
      + (- v * (M.d 2 u) * (sch16 M 1 1) - 12 * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (chr2 M 2 1 1) * v^2 * (M.d 2 u)^2 + 8 * (M.d 2 u) * (M.d 1 (M.d 1 u)) * v^2
      - 4 * (M.d 2 u) * (M.d 0 u) * (chr2 M 0 1 1) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 1 1) * (M.d 1 u) * v^2
      - 6 * (M.ginv 0 0) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 0) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2) * t10
      + (v * (M.d 2 u) * (sch16 M 0 1) - 8 * (M.d 2 u) * (M.d 0 (M.d 1 u)) * v^2
      + 4 * (chr2 M 2 0 1) * v^2 * (M.d 2 u)^2 - 2 * (M.ginv 1 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 2 u) * (chr2 M 0 0 1) * (M.d 0 u) * v^2
      + 4 * (M.d 2 u) * (chr2 M 1 0 1) * (M.d 1 u) * v^2
      + 12 * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3
      - 12 * (M.ginv 0 1) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 10 * (M.ginv 0 0) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 2) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 2) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t11
      + (v * (M.d 1 u) * (sch16 M 0 1) - v * (sch16 M 1 1) * (M.d 0 u)
      - 8 * (M.d 0 (M.d 1 u)) * (M.d 1 u) * v^2 - 4 * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (chr2 M 0 1 1) * v^2 * (M.d 0 u)^2 + 4 * (chr2 M 1 0 1) * v^2 * (M.d 1 u)^2
      + 8 * (M.d 1 (M.d 1 u)) * (M.d 0 u) * v^2 - 4 * (M.d 2 u) * (M.d 0 u) * (chr2 M 2 1 1) * v^2
      - 4 * (M.d 0 u) * (chr2 M 1 1 1) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 2 u) * (chr2 M 2 0 1) * (M.d 1 u) * v^2
      + 4 * (chr2 M 0 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 0) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 2) * (M.d 2 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 1 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.d 2 u) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^3) * t12
      + (- v * (sch16 M 1 2) * (M.d 2 u) - 12 * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (chr2 M 2 1 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 2 u) * (M.d 1 (M.d 2 u)) * v^2
      - 4 * (M.d 2 u) * (chr2 M 0 1 2) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 1 2) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 2 2) * (M.g 1 2) * v^3 * (M.d 2 u)^3
      - 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.d 2 u) * (M.g 2 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 6 * (M.ginv 0 0) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3
      - 4 * (M.ginv 0 2) * (M.d 2 u) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^3
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3) * t20
      + (v * (M.d 2 u) * (sch16 M 0 2) - 8 * (M.d 0 (M.d 2 u)) * (M.d 2 u) * v^2
      + 4 * (chr2 M 2 0 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 2) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 2 u) * (chr2 M 0 0 2) * (M.d 0 u) * v^2
      + 4 * (M.d 2 u) * (chr2 M 1 0 2) * (M.d 1 u) * v^2
      - 6 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 1 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.d 2 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t21
      + (v * (sch16 M 0 2) * (M.d 1 u) - v * (sch16 M 1 2) * (M.d 0 u)
      - 8 * (M.d 0 (M.d 2 u)) * (M.d 1 u) * v^2 - 4 * (chr2 M 0 1 2) * v^2 * (M.d 0 u)^2
      + 4 * (chr2 M 1 0 2) * v^2 * (M.d 1 u)^2 + 8 * (M.d 1 (M.d 2 u)) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (M.d 0 u) * (chr2 M 2 1 2) * v^2
      - 4 * (M.d 0 u) * (chr2 M 1 1 2) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 2 u) * (chr2 M 2 0 2) * (M.d 1 u) * v^2
      + 4 * (chr2 M 0 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 2) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3
      + 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3) * t22

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 40000000 in
-- The generated `linear_combination` certificates are large.
theorem cotton32_conformal_02 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (k : Fin 3) :
    cotton32 (M.conformal u v huv) 0 2 k = cotton32 M 0 2 k := by
  fin_cases k
  · change cotton32 (M.conformal u v huv) 0 2 0 = cotton32 M 0 2 0
    have w002 := weyl3 M hd hg (fun a => M.d a u) 0 0 2
    have f2000 := two_mul_d_ginv_x M hg 0 0 0
    have f2001 := two_mul_d_ginv_x M hg 0 0 1
    have f1002 := two_mul_d_g_x M hg 0 0 2
    have f2002 := two_mul_d_ginv_x M hg 0 0 2
    have f2011 := two_mul_d_ginv_x M hg 0 1 1
    have f2012 := two_mul_d_ginv_x M hg 0 1 2
    have f2022 := two_mul_d_ginv_x M hg 0 2 2
    have f1200 := two_mul_d_g_x M hg 2 0 0
    have f2200 := two_mul_d_ginv_x M hg 2 0 0
    have f2201 := two_mul_d_ginv_x M hg 2 0 1
    have f2202 := two_mul_d_ginv_x M hg 2 0 2
    have f2211 := two_mul_d_ginv_x M hg 2 1 1
    have f2212 := two_mul_d_ginv_x M hg 2 1 2
    have f2222 := two_mul_d_ginv_x M hg 2 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w002
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2000
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2001
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2011
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2022
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1200
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2200
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2202
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2211
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2212
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2222
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w002 + (- 2 * (M.g 0 2) * v^2 * (M.d 0 u)^2) * f2000
      + (- 4 * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * v^2) * f2001
      + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1002
      + (- 4 * (M.d 0 u) * (M.g 0 2) * (M.d 2 u) * v^2) * f2002
      + (- 2 * (M.g 0 2) * v^2 * (M.d 1 u)^2) * f2011
      + (- 4 * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f2012
      + (- 2 * (M.g 0 2) * v^2 * (M.d 2 u)^2) * f2022 + (- 16 * (M.d 0 (M.d 2 u))
      + 8 * (M.d 0 u) * (chr2 M 0 0 2) + 8 * (chr2 M 1 0 2) * (M.d 1 u)
      + 8 * (chr2 M 2 0 2) * (M.d 2 u) + 48 * v * (M.d 0 u) * (M.d 2 u)
      - 8 * v * (M.ginv 0 0) * (M.g 0 2) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 0 2) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 0 2) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u)
      - 16 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * (M.d 2 u)
      - 16 * v * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u)) * (d_inv (M.d 0) u v huv)
      + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1200
      + (2 * (M.g 0 0) * v^2 * (M.d 0 u)^2) * f2200
      + (4 * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * v^2) * f2201
      + (4 * (M.d 0 u) * (M.g 0 0) * (M.d 2 u) * v^2) * f2202
      + (2 * (M.g 0 0) * v^2 * (M.d 1 u)^2) * f2211
      + (4 * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^2) * f2212
      + (2 * (M.g 0 0) * v^2 * (M.d 2 u)^2) * f2222 + (16 * (M.d 0 (M.d 0 u))
      - 48 * v * (M.d 0 u)^2 - 8 * (M.d 0 u) * (chr2 M 0 0 0) - 8 * (chr2 M 1 0 0) * (M.d 1 u)
      - 8 * (chr2 M 2 0 0) * (M.d 2 u) + 8 * v * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 0 0) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 0 0) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u)
      + 16 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 0) * (M.d 2 u)
      + 16 * v * (M.ginv 1 2) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u)) * (d_inv (M.d 2) u v huv)
      + (v * (sch16 M 0 0) * (M.d 2 u) - 10 * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.d 0 (M.d 0 u)) * (M.d 2 u) * v^2 - 8 * (chr2 M 0 0 2) * v^2 * (M.d 0 u)^2
      - 2 * v * (M.d 0 u) * (sch16 M 0 2) + 4 * (chr2 M 2 0 0) * v^2 * (M.d 2 u)^2
      + 16 * (M.d 0 u) * (M.d 0 (M.d 2 u)) * v^2 - 8 * (M.d 0 u) * (chr2 M 1 0 2) * (M.d 1 u) * v^2
      - 8 * (M.d 0 u) * (chr2 M 2 0 2) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 0) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 0 u) * (chr2 M 0 0 0) * (M.d 2 u) * v^2
      + 4 * (chr2 M 1 0 0) * (M.d 1 u) * (M.d 2 u) * v^2
      - 6 * (M.ginv 1 1) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 6 * (M.ginv 1 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 2) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2) * t00
      + (4 * (M.ginv 0 1) * (M.g 0 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 1 1) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 1 2) * (M.g 2 2) * v^3 * (M.d 0 u)^3
      - 2 * (M.ginv 0 1) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^3) * t01
      + (8 * v^3 * (M.d 0 u)^3 + v * (M.d 0 u) * (sch16 M 0 0)
      - 8 * (M.d 0 u) * (M.d 0 (M.d 0 u)) * v^2 + 4 * (chr2 M 0 0 0) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 0) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 0 2) * (M.g 0 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 1 2) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 2 2) * (M.g 2 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 0 u) * (chr2 M 1 0 0) * (M.d 1 u) * v^2
      + 4 * (M.d 0 u) * (chr2 M 2 0 0) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 2) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^3) * t02
      + (v * (sch16 M 0 1) * (M.d 2 u) - 8 * (M.d 0 (M.d 1 u)) * (M.d 2 u) * v^2
      - 8 * (chr2 M 0 1 2) * v^2 * (M.d 0 u)^2 - 2 * v * (M.d 0 u) * (sch16 M 1 2)
      + 4 * (chr2 M 2 0 1) * v^2 * (M.d 2 u)^2 + 16 * (M.d 0 u) * (M.d 1 (M.d 2 u)) * v^2
      - 8 * (M.d 0 u) * (M.d 1 u) * (chr2 M 1 1 2) * v^2
      - 8 * (M.d 0 u) * (M.d 2 u) * (chr2 M 2 1 2) * v^2
      - 4 * (M.d 0 u) * (M.d 1 u) * (M.d 2 u) * v^3
      - 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      - 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 1 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 0 u) * (chr2 M 0 0 1) * (M.d 2 u) * v^2
      + 4 * (M.d 1 u) * (chr2 M 1 0 1) * (M.d 2 u) * v^2
      - 6 * (M.ginv 1 1) * (M.d 0 u) * (M.g 1 2) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 2 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.g 1 1) * (M.ginv 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.d 0 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      + 4 * (M.g 1 1) * (M.ginv 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 6 * (M.ginv 2 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 12 * (M.ginv 1 2) * (M.d 0 u) * (M.d 1 u) * (M.d 2 u) * (M.g 1 2) * v^3
      - 8 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^3
      - 4 * (M.g 1 1) * (M.ginv 1 1) * (M.d 0 u) * (M.d 1 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 2 2) * (M.d 0 u) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t10
      + (- 4 * (M.ginv 1 2) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t11
      + (v * (M.d 0 u) * (sch16 M 0 1) - 8 * (M.d 0 u) * (M.d 0 (M.d 1 u)) * v^2
      + 4 * (M.d 1 u) * v^3 * (M.d 0 u)^2 + 4 * (chr2 M 0 0 1) * v^2 * (M.d 0 u)^2
      - 4 * (M.g 1 1) * (M.ginv 0 1) * v^3 * (M.d 0 u)^3
      - 4 * (M.ginv 0 2) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      - 2 * (M.ginv 1 1) * (M.g 0 0) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 0 u) * (M.d 1 u) * (chr2 M 1 0 1) * v^2
      + 4 * (M.d 0 u) * (chr2 M 2 0 1) * (M.d 2 u) * v^2
      - 6 * (M.g 1 1) * (M.ginv 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 6 * (M.ginv 2 2) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 6 * (M.ginv 2 2) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.g 1 1) * (M.ginv 1 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 0) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 2 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 0 1) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 0 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 1 u)^2
      - 8 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 0) * (M.d 1 u) * (M.d 2 u) * v^3
      + 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3) * t12
      + (v * (sch16 M 0 2) * (M.d 2 u) - 8 * (M.d 0 (M.d 2 u)) * (M.d 2 u) * v^2
      - 8 * (chr2 M 0 2 2) * v^2 * (M.d 0 u)^2 - 4 * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * v * (M.d 0 u) * (sch16 M 2 2) + 4 * (chr2 M 2 0 2) * v^2 * (M.d 2 u)^2
      + 16 * (M.d 0 u) * (M.d 2 (M.d 2 u)) * v^2 - 8 * (M.d 0 u) * (chr2 M 1 2 2) * (M.d 1 u) * v^2
      - 8 * (M.d 0 u) * (chr2 M 2 2 2) * (M.d 2 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 2 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 0 u) * (chr2 M 0 0 2) * (M.d 2 u) * v^2
      + 4 * (chr2 M 1 0 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 10 * (M.ginv 2 2) * (M.d 0 u) * (M.g 2 2) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 1) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.d 0 u) * (M.g 2 2) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t20
      + (- 8 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 1) * (M.g 0 0) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 6 * (M.ginv 0 1) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 1 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2) * t21
      + (v * (M.d 0 u) * (sch16 M 0 2) - 8 * (M.d 0 u) * (M.d 0 (M.d 2 u)) * v^2
      + 4 * (chr2 M 0 0 2) * v^2 * (M.d 0 u)^2 + 10 * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      - 4 * (M.ginv 0 2) * (M.g 2 2) * v^3 * (M.d 0 u)^3
      - 2 * (M.ginv 2 2) * (M.g 0 0) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 0 u) * (chr2 M 1 0 2) * (M.d 1 u) * v^2
      + 4 * (M.d 0 u) * (chr2 M 2 0 2) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 1) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 1 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 12 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 1) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3
      + 12 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t22
  · change cotton32 (M.conformal u v huv) 0 2 1 = cotton32 M 0 2 1
    have w102 := weyl3 M hd hg (fun a => M.d a u) 1 0 2
    have f2000 := two_mul_d_ginv_x M hg 0 0 0
    have f2001 := two_mul_d_ginv_x M hg 0 0 1
    have f2002 := two_mul_d_ginv_x M hg 0 0 2
    have f2011 := two_mul_d_ginv_x M hg 0 1 1
    have f1012 := two_mul_d_g_x M hg 0 1 2
    have f2012 := two_mul_d_ginv_x M hg 0 1 2
    have f2022 := two_mul_d_ginv_x M hg 0 2 2
    have f2200 := two_mul_d_ginv_x M hg 2 0 0
    have f1201 := two_mul_d_g_x M hg 2 0 1
    have f2201 := two_mul_d_ginv_x M hg 2 0 1
    have f2202 := two_mul_d_ginv_x M hg 2 0 2
    have f2211 := two_mul_d_ginv_x M hg 2 1 1
    have f2212 := two_mul_d_ginv_x M hg 2 1 2
    have f2222 := two_mul_d_ginv_x M hg 2 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2000
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2001
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2011
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2022
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2200
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2202
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2211
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2212
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2222
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w102 + (- 2 * (M.g 1 2) * v^2 * (M.d 0 u)^2) * f2000
      + (- 4 * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * v^2) * f2001
      + (- 4 * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * f2002
      + (- 2 * (M.g 1 2) * v^2 * (M.d 1 u)^2) * f2011 + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.d 0 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1012
      + (- 4 * (M.d 1 u) * (M.g 1 2) * (M.d 2 u) * v^2) * f2012
      + (- 2 * (M.g 1 2) * v^2 * (M.d 2 u)^2) * f2022 + (- 16 * (M.d 1 (M.d 2 u))
      + 8 * (M.d 1 u) * (chr2 M 1 1 2) + 8 * (M.d 0 u) * (chr2 M 0 1 2)
      + 8 * (M.d 2 u) * (chr2 M 2 1 2) + 48 * v * (M.d 1 u) * (M.d 2 u)
      - 8 * v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 1 2) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u)
      - 16 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u)
      - 16 * v * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * (M.d 2 u)) * (d_inv (M.d 0) u v huv)
      + (2 * (M.g 0 1) * v^2 * (M.d 0 u)^2) * f2200 + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.d 0 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1201
      + (4 * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * v^2) * f2201
      + (4 * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^2) * f2202
      + (2 * (M.g 0 1) * v^2 * (M.d 1 u)^2) * f2211
      + (4 * (M.d 1 u) * (M.g 0 1) * (M.d 2 u) * v^2) * f2212
      + (2 * (M.g 0 1) * v^2 * (M.d 2 u)^2) * f2222 + (16 * (M.d 0 (M.d 1 u))
      - 8 * (M.d 1 u) * (chr2 M 1 0 1) - 8 * (chr2 M 0 0 1) * (M.d 0 u)
      - 8 * (chr2 M 2 0 1) * (M.d 2 u) - 48 * v * (M.d 1 u) * (M.d 0 u)
      + 8 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 0 1) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u)
      + 16 * v * (M.ginv 0 2) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u)
      + 16 * v * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * (M.d 2 u)) * (d_inv (M.d 2) u v huv)
      + (- v * (M.d 1 u) * (sch16 M 0 2) - 4 * (chr2 M 1 0 2) * v^2 * (M.d 1 u)^2
      + 8 * (M.d 1 u) * (M.d 0 (M.d 2 u)) * v^2 - 12 * (M.d 1 u) * (M.d 0 u) * (M.d 2 u) * v^3
      - 4 * (M.d 1 u) * (chr2 M 0 0 2) * (M.d 0 u) * v^2
      - 4 * (M.d 1 u) * (chr2 M 2 0 2) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 6 * (M.ginv 2 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t00
      + (v * (sch16 M 0 0) * (M.d 2 u) - v * (M.d 0 u) * (sch16 M 0 2)
      - 8 * (M.d 0 (M.d 0 u)) * (M.d 2 u) * v^2 - 4 * (chr2 M 0 0 2) * v^2 * (M.d 0 u)^2
      + 4 * (chr2 M 2 0 0) * v^2 * (M.d 2 u)^2 + 4 * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.d 0 (M.d 2 u)) * (M.d 0 u) * v^2 - 4 * (M.d 1 u) * (chr2 M 1 0 2) * (M.d 0 u) * v^2
      - 4 * (M.d 0 u) * (chr2 M 2 0 2) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 0) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 1 u) * (chr2 M 1 0 0) * (M.d 2 u) * v^2
      + 4 * (M.d 0 u) * (chr2 M 0 0 0) * (M.d 2 u) * v^2
      - 8 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 6 * (M.ginv 1 1) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 0) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 0) * (M.d 0 u) * (M.d 2 u) * v^3) * t01
      + (v * (M.d 1 u) * (sch16 M 0 0) - 8 * (M.d 0 (M.d 0 u)) * (M.d 1 u) * v^2
      + 4 * (chr2 M 1 0 0) * v^2 * (M.d 1 u)^2 + 12 * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.d 1 u) * (M.d 0 u) * (chr2 M 0 0 0) * v^2
      + 4 * (M.d 1 u) * (chr2 M 2 0 0) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 2 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2) * t02
      + (- v * (M.d 1 u) * (sch16 M 1 2) - 12 * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (chr2 M 1 1 2) * v^2 * (M.d 1 u)^2 + 8 * (M.d 1 u) * (M.d 1 (M.d 2 u)) * v^2
      - 4 * (M.d 1 u) * (M.d 0 u) * (chr2 M 0 1 2) * v^2
      - 4 * (M.d 1 u) * (M.d 2 u) * (chr2 M 2 1 2) * v^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 2 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 6 * (M.ginv 0 0) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2) * t10
      + (v * (sch16 M 0 1) * (M.d 2 u) - v * (M.d 0 u) * (sch16 M 1 2)
      - 8 * (M.d 0 (M.d 1 u)) * (M.d 2 u) * v^2 - 4 * (chr2 M 0 1 2) * v^2 * (M.d 0 u)^2
      + 4 * (chr2 M 2 0 1) * v^2 * (M.d 2 u)^2 + 8 * (M.d 0 u) * (M.d 1 (M.d 2 u)) * v^2
      - 4 * (M.d 1 u) * (M.d 0 u) * (chr2 M 1 1 2) * v^2
      - 4 * (M.d 0 u) * (M.d 2 u) * (chr2 M 2 1 2) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 1 u) * (chr2 M 1 0 1) * (M.d 2 u) * v^2
      + 4 * (chr2 M 0 0 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t11
      + (v * (M.d 1 u) * (sch16 M 0 1) - 8 * (M.d 0 (M.d 1 u)) * (M.d 1 u) * v^2
      + 4 * (chr2 M 1 0 1) * v^2 * (M.d 1 u)^2 + 12 * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 0 0) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 1 u) * (chr2 M 0 0 1) * (M.d 0 u) * v^2
      + 4 * (M.d 1 u) * (chr2 M 2 0 1) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 1) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 6 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 0 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 2 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t12
      + (- v * (M.d 1 u) * (sch16 M 2 2) - 12 * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (chr2 M 1 2 2) * v^2 * (M.d 1 u)^2 + 8 * (M.d 1 u) * (M.d 2 (M.d 2 u)) * v^2
      - 4 * (M.d 1 u) * (M.d 0 u) * (chr2 M 0 2 2) * v^2
      - 4 * (M.d 1 u) * (chr2 M 2 2 2) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 2) * (M.g 1 2) * v^3 * (M.d 2 u)^3
      - 4 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      + 6 * (M.ginv 0 0) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t20
      + (v * (sch16 M 0 2) * (M.d 2 u) - v * (M.d 0 u) * (sch16 M 2 2)
      - 8 * (M.d 0 (M.d 2 u)) * (M.d 2 u) * v^2 - 4 * (chr2 M 0 2 2) * v^2 * (M.d 0 u)^2
      + 4 * (chr2 M 2 0 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 0 u) * (M.d 2 (M.d 2 u)) * v^2
      + 8 * (M.d 0 u) * v^3 * (M.d 2 u)^2 - 4 * (M.d 1 u) * (M.d 0 u) * (chr2 M 1 2 2) * v^2
      - 4 * (M.d 0 u) * (chr2 M 2 2 2) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 2) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 1 u) * (chr2 M 1 0 2) * (M.d 2 u) * v^2
      + 4 * (chr2 M 0 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 8 * (M.ginv 0 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 0) * (M.g 0 0) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 0) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 2) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 2 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 2) * (M.d 0 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t21
      + (v * (M.d 1 u) * (sch16 M 0 2) - 8 * (M.d 1 u) * (M.d 0 (M.d 2 u)) * v^2
      + 4 * (chr2 M 1 0 2) * v^2 * (M.d 1 u)^2 - 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 1 u) * (chr2 M 0 0 2) * (M.d 0 u) * v^2
      + 4 * (M.d 1 u) * (chr2 M 2 0 2) * (M.d 2 u) * v^2
      + 12 * (M.d 1 u) * (M.d 0 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 2 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3
      + 8 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t22
  · change cotton32 (M.conformal u v huv) 0 2 2 = cotton32 M 0 2 2
    have w202 := weyl3 M hd hg (fun a => M.d a u) 2 0 2
    have f2000 := two_mul_d_ginv_x M hg 0 0 0
    have f2001 := two_mul_d_ginv_x M hg 0 0 1
    have f2002 := two_mul_d_ginv_x M hg 0 0 2
    have f2011 := two_mul_d_ginv_x M hg 0 1 1
    have f2012 := two_mul_d_ginv_x M hg 0 1 2
    have f1022 := two_mul_d_g_x M hg 0 2 2
    have f2022 := two_mul_d_ginv_x M hg 0 2 2
    have f2200 := two_mul_d_ginv_x M hg 2 0 0
    have f2201 := two_mul_d_ginv_x M hg 2 0 1
    have f1202 := two_mul_d_g_x M hg 2 0 2
    have f2202 := two_mul_d_ginv_x M hg 2 0 2
    have f2211 := two_mul_d_ginv_x M hg 2 1 1
    have f2212 := two_mul_d_ginv_x M hg 2 1 2
    have f2222 := two_mul_d_ginv_x M hg 2 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w202
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2000
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2001
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2011
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1022
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2022
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2200
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1202
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2202
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2211
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2212
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2222
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w202 + (- 2 * (M.g 2 2) * v^2 * (M.d 0 u)^2) * f2000
      + (- 4 * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * f2001
      + (- 4 * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * v^2) * f2002
      + (- 2 * (M.g 2 2) * v^2 * (M.d 1 u)^2) * f2011
      + (- 4 * (M.g 2 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f2012
      + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 2 u) * (M.d 0 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f1022
      + (- 2 * (M.g 2 2) * v^2 * (M.d 2 u)^2) * f2022 + (- 16 * (M.d 2 (M.d 2 u))
      + 8 * (M.d 2 u) * (chr2 M 2 2 2) + 8 * (chr2 M 0 2 2) * (M.d 0 u)
      + 8 * (chr2 M 1 2 2) * (M.d 1 u) + 48 * v * (M.d 2 u)^2
      - 8 * v * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 2 2) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u)
      - 16 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u)
      - 16 * v * (M.ginv 1 2) * (M.g 2 2) * (M.d 2 u) * (M.d 1 u)) * (d_inv (M.d 0) u v huv)
      + (2 * (M.g 0 2) * v^2 * (M.d 0 u)^2) * f2200
      + (4 * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^2) * f2201
      + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 2 u) * (M.d 0 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f1202
      + (4 * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * v^2) * f2202
      + (2 * (M.g 0 2) * v^2 * (M.d 1 u)^2) * f2211
      + (4 * (M.d 2 u) * (M.g 0 2) * (M.d 1 u) * v^2) * f2212
      + (2 * (M.g 0 2) * v^2 * (M.d 2 u)^2) * f2222 + (16 * (M.d 0 (M.d 2 u))
      - 8 * (M.d 2 u) * (chr2 M 2 0 2) - 8 * (chr2 M 0 0 2) * (M.d 0 u)
      - 8 * (chr2 M 1 0 2) * (M.d 1 u) - 48 * v * (M.d 2 u) * (M.d 0 u)
      + 8 * v * (M.ginv 0 0) * (M.g 0 2) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 0 2) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 0 2) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u)
      + 16 * v * (M.ginv 0 2) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u)
      + 16 * v * (M.ginv 1 2) * (M.d 2 u) * (M.g 0 2) * (M.d 1 u)) * (d_inv (M.d 2) u v huv)
      + (- v * (M.d 2 u) * (sch16 M 0 2) - 12 * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (chr2 M 2 0 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 0 (M.d 2 u)) * (M.d 2 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 0 0 2) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 0 2) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 2) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 0 0) * (M.g 2 2) * v^3 * (M.d 0 u)^3
      - 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t00
      + (- 4 * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 1 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 1 1) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t01
      + (- v * (sch16 M 0 2) * (M.d 0 u) - 16 * (M.d 0 (M.d 0 u)) * (M.d 2 u) * v^2
      - 4 * (chr2 M 0 0 2) * v^2 * (M.d 0 u)^2 + 2 * v * (M.d 2 u) * (sch16 M 0 0)
      + 4 * (M.d 2 u) * v^3 * (M.d 0 u)^2 + 8 * (M.d 0 (M.d 2 u)) * (M.d 0 u) * v^2
      + 8 * (chr2 M 2 0 0) * v^2 * (M.d 2 u)^2 - 4 * (M.d 2 u) * (chr2 M 2 0 2) * (M.d 0 u) * v^2
      - 4 * (chr2 M 1 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 8 * (M.d 2 u) * (M.d 0 u) * (chr2 M 0 0 0) * v^2
      + 8 * (M.d 2 u) * (M.d 1 u) * (chr2 M 1 0 0) * v^2
      + 4 * (M.ginv 0 1) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 2 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 2 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 2) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 1 2) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 8 * (M.ginv 1 2) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t02
      + (- v * (M.d 2 u) * (sch16 M 1 2) - 12 * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (chr2 M 2 1 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 2 u) * (M.d 1 (M.d 2 u)) * v^2
      - 4 * (M.d 2 u) * (chr2 M 0 1 2) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 1 2) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 1 2) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 1 1) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      - 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 6 * (M.ginv 0 0) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3
      - 4 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t10
      + (4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3
      + 4 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t11
      + (- v * (sch16 M 1 2) * (M.d 0 u) - 16 * (M.d 2 u) * (M.d 0 (M.d 1 u)) * v^2
      - 4 * (chr2 M 0 1 2) * v^2 * (M.d 0 u)^2 + 2 * v * (M.d 2 u) * (sch16 M 0 1)
      + 8 * (M.d 1 (M.d 2 u)) * (M.d 0 u) * v^2 + 8 * (chr2 M 2 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.d 2 u) * (chr2 M 2 1 2) * (M.d 0 u) * v^2
      - 4 * (chr2 M 1 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 1 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3
      + 8 * (M.d 2 u) * (M.d 0 u) * (chr2 M 0 0 1) * v^2
      + 8 * (M.d 2 u) * (M.d 1 u) * (chr2 M 1 0 1) * v^2
      - 6 * (M.ginv 0 0) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 2) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 2 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 1) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * (M.g 1 1) * v^3
      + 4 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 0) * (M.d 0 u) * (M.d 1 u) * v^3
      + 4 * (M.ginv 2 2) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3
      + 8 * (M.ginv 1 2) * (M.d 2 u) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t12
      + (- 12 * v^3 * (M.d 2 u)^3 - v * (sch16 M 2 2) * (M.d 2 u)
      - 4 * (chr2 M 2 2 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 2 u) * (M.d 2 (M.d 2 u)) * v^2
      - 4 * (M.d 2 u) * (chr2 M 0 2 2) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 2 2) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 0) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 0) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3) * t20
      + (- 4 * (M.ginv 0 1) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 1 1) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3) * t21
      + (- v * (sch16 M 2 2) * (M.d 0 u) - 16 * (M.d 0 (M.d 2 u)) * (M.d 2 u) * v^2
      - 4 * (chr2 M 0 2 2) * v^2 * (M.d 0 u)^2 + 2 * v * (M.d 2 u) * (sch16 M 0 2)
      + 8 * (M.d 2 (M.d 2 u)) * (M.d 0 u) * v^2 + 8 * (chr2 M 2 0 2) * v^2 * (M.d 2 u)^2
      + 12 * (M.d 0 u) * v^3 * (M.d 2 u)^2 - 4 * (M.d 2 u) * (M.d 0 u) * (chr2 M 2 2 2) * v^2
      - 4 * (M.d 0 u) * (chr2 M 1 2 2) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 2) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 0 0) * (M.g 2 2) * v^3 * (M.d 0 u)^3
      + 8 * (M.d 2 u) * (chr2 M 0 0 2) * (M.d 0 u) * v^2
      + 8 * (M.d 2 u) * (chr2 M 1 0 2) * (M.d 1 u) * v^2
      - 10 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 12 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3
      - 8 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t22

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 40000000 in
-- The generated `linear_combination` certificates are large.
theorem cotton32_conformal_12 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (u v : R)
    (huv : u * v = 1) (k : Fin 3) :
    cotton32 (M.conformal u v huv) 1 2 k = cotton32 M 1 2 k := by
  fin_cases k
  · change cotton32 (M.conformal u v huv) 1 2 0 = cotton32 M 1 2 0
    have w012 := weyl3 M hd hg (fun a => M.d a u) 0 1 2
    have f2100 := two_mul_d_ginv_x M hg 1 0 0
    have f2101 := two_mul_d_ginv_x M hg 1 0 1
    have f1102 := two_mul_d_g_x M hg 1 0 2
    have f2102 := two_mul_d_ginv_x M hg 1 0 2
    have f2111 := two_mul_d_ginv_x M hg 1 1 1
    have f2112 := two_mul_d_ginv_x M hg 1 1 2
    have f2122 := two_mul_d_ginv_x M hg 1 2 2
    have f2200 := two_mul_d_ginv_x M hg 2 0 0
    have f1201 := two_mul_d_g_x M hg 2 0 1
    have f2201 := two_mul_d_ginv_x M hg 2 0 1
    have f2202 := two_mul_d_ginv_x M hg 2 0 2
    have f2211 := two_mul_d_ginv_x M hg 2 1 1
    have f2212 := two_mul_d_ginv_x M hg 2 1 2
    have f2222 := two_mul_d_ginv_x M hg 2 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w012
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2100
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2101
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2111
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2112
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2122
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2200
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2202
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2211
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2212
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2222
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w012 + (- 2 * (M.g 0 2) * v^2 * (M.d 0 u)^2) * f2100
      + (- 4 * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * v^2) * f2101
      + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1102
      + (- 4 * (M.d 0 u) * (M.g 0 2) * (M.d 2 u) * v^2) * f2102
      + (- 2 * (M.g 0 2) * v^2 * (M.d 1 u)^2) * f2111
      + (- 4 * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f2112
      + (- 2 * (M.g 0 2) * v^2 * (M.d 2 u)^2) * f2122 + (- 16 * (M.d 0 (M.d 2 u))
      + 8 * (chr2 M 0 0 2) * (M.d 0 u) + 8 * (M.d 1 u) * (chr2 M 1 0 2)
      + 8 * (M.d 2 u) * (chr2 M 2 0 2) + 48 * v * (M.d 0 u) * (M.d 2 u)
      - 8 * v * (M.ginv 0 0) * (M.g 0 2) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 0 2) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 0 2) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u)
      - 16 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * (M.d 2 u)
      - 16 * v * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u)) * (d_inv (M.d 1) u v huv)
      + (2 * (M.g 0 1) * v^2 * (M.d 0 u)^2) * f2200 + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1201
      + (4 * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * v^2) * f2201
      + (4 * (M.d 0 u) * (M.g 0 1) * (M.d 2 u) * v^2) * f2202
      + (2 * (M.g 0 1) * v^2 * (M.d 1 u)^2) * f2211
      + (4 * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^2) * f2212
      + (2 * (M.g 0 1) * v^2 * (M.d 2 u)^2) * f2222 + (16 * (M.d 0 (M.d 1 u))
      - 8 * (chr2 M 2 0 1) * (M.d 2 u) - 8 * (M.d 0 u) * (chr2 M 0 0 1)
      - 8 * (M.d 1 u) * (chr2 M 1 0 1) - 48 * v * (M.d 0 u) * (M.d 1 u)
      + 8 * v * (M.ginv 0 0) * (M.g 0 1) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 0 1) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 0 1) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u)
      + 16 * v * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * (M.d 2 u)
      + 16 * v * (M.ginv 1 2) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u)) * (d_inv (M.d 2) u v huv)
      + (v * (sch16 M 0 1) * (M.d 2 u) - v * (M.d 1 u) * (sch16 M 0 2)
      - 8 * (M.d 2 u) * (M.d 0 (M.d 1 u)) * v^2 - 4 * (chr2 M 1 0 2) * v^2 * (M.d 1 u)^2
      + 4 * (chr2 M 2 0 1) * v^2 * (M.d 2 u)^2 + 8 * (M.d 1 u) * (M.d 0 (M.d 2 u)) * v^2
      - 4 * (chr2 M 0 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.d 1 u) * (M.d 2 u) * (chr2 M 2 0 2) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 1 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 0 u) * (M.d 2 u) * (chr2 M 0 0 1) * v^2
      + 4 * (M.d 1 u) * (M.d 2 u) * (chr2 M 1 0 1) * v^2
      - 8 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3
      + 8 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t00
      + (- v * (M.d 0 u) * (sch16 M 0 2) - 12 * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 4 * (chr2 M 0 0 2) * v^2 * (M.d 0 u)^2 + 8 * (M.d 0 u) * (M.d 0 (M.d 2 u)) * v^2
      - 4 * (M.d 0 u) * (M.d 1 u) * (chr2 M 1 0 2) * v^2
      - 4 * (M.d 0 u) * (M.d 2 u) * (chr2 M 2 0 2) * v^2
      + 2 * (M.ginv 0 0) * (M.g 0 2) * v^3 * (M.d 0 u)^3
      - 4 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 2 u)^2
      + 12 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t01
      + (v * (sch16 M 0 1) * (M.d 0 u) - 8 * (M.d 0 u) * (M.d 0 (M.d 1 u)) * v^2
      + 4 * (chr2 M 0 0 1) * v^2 * (M.d 0 u)^2 + 12 * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 1) * v^3 * (M.d 0 u)^3
      + 4 * (chr2 M 2 0 1) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.d 0 u) * (M.d 1 u) * (chr2 M 1 0 1) * v^2
      - 10 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 1 2) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 2 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t02
      + (v * (sch16 M 1 1) * (M.d 2 u) - v * (M.d 1 u) * (sch16 M 1 2)
      - 8 * (M.d 1 (M.d 1 u)) * (M.d 2 u) * v^2 - 4 * (chr2 M 1 1 2) * v^2 * (M.d 1 u)^2
      + 4 * (chr2 M 2 1 1) * v^2 * (M.d 2 u)^2 + 8 * (M.d 1 (M.d 2 u)) * (M.d 1 u) * v^2
      - 4 * (M.d 0 u) * (chr2 M 0 1 2) * (M.d 1 u) * v^2
      - 4 * (chr2 M 2 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 1 1) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 1 1) * (M.g 1 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 0 u) * (chr2 M 0 1 1) * (M.d 2 u) * v^2
      + 4 * (M.d 1 u) * (chr2 M 1 1 1) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.d 0 u) * (M.g 2 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 1 2) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 1 1) * (M.d 1 u) * (M.d 2 u) * v^3) * t10
      + (- v * (M.d 0 u) * (sch16 M 1 2) - 4 * (chr2 M 0 1 2) * v^2 * (M.d 0 u)^2
      + 8 * (M.d 0 u) * (M.d 1 (M.d 2 u)) * v^2 - 12 * (M.d 0 u) * (M.d 1 u) * (M.d 2 u) * v^3
      - 4 * (M.d 0 u) * (chr2 M 1 1 2) * (M.d 1 u) * v^2
      - 4 * (M.d 0 u) * (chr2 M 2 1 2) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 6 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t11
      + (v * (M.d 0 u) * (sch16 M 1 1) - 8 * (M.d 0 u) * (M.d 1 (M.d 1 u)) * v^2
      + 4 * (chr2 M 0 1 1) * v^2 * (M.d 0 u)^2 + 12 * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 0 u) * (M.d 1 u) * (chr2 M 1 1 1) * v^2
      + 4 * (M.d 0 u) * (chr2 M 2 1 1) * (M.d 2 u) * v^2
      - 6 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 1 2) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2) * t12
      + (v * (sch16 M 1 2) * (M.d 2 u) - v * (sch16 M 2 2) * (M.d 1 u)
      - 8 * (M.d 1 (M.d 2 u)) * (M.d 2 u) * v^2 - 4 * (chr2 M 1 2 2) * v^2 * (M.d 1 u)^2
      + 4 * (chr2 M 2 1 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 2 (M.d 2 u)) * (M.d 1 u) * v^2
      - 4 * (M.d 0 u) * (chr2 M 0 2 2) * (M.d 1 u) * v^2
      - 4 * (chr2 M 2 2 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 1 2) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 1 1) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 0 u) * (chr2 M 0 1 2) * (M.d 2 u) * v^2
      + 4 * (chr2 M 1 1 2) * (M.d 1 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 1 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 1 2) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 6 * (M.ginv 0 1) * (M.d 0 u) * (M.g 2 2) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.g 2 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t20
      + (- v * (M.d 0 u) * (sch16 M 2 2) - 12 * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (chr2 M 0 2 2) * v^2 * (M.d 0 u)^2 + 8 * (M.d 0 u) * (M.d 2 (M.d 2 u)) * v^2
      - 4 * (M.d 0 u) * (chr2 M 1 2 2) * (M.d 1 u) * v^2
      - 4 * (M.d 0 u) * (chr2 M 2 2 2) * (M.d 2 u) * v^2
      + 2 * (M.ginv 2 2) * (M.g 0 2) * v^3 * (M.d 2 u)^3
      - 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t21
      + (v * (M.d 0 u) * (sch16 M 1 2) - 8 * (M.d 0 u) * (M.d 1 (M.d 2 u)) * v^2
      + 4 * (chr2 M 0 1 2) * v^2 * (M.d 0 u)^2 - 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 0 u) * (chr2 M 1 1 2) * (M.d 1 u) * v^2
      + 4 * (M.d 0 u) * (chr2 M 2 1 2) * (M.d 2 u) * v^2
      + 12 * (M.d 0 u) * (M.d 1 u) * (M.d 2 u) * v^3
      - 6 * (M.ginv 1 2) * (M.g 0 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 1) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * (M.d 1 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * (M.d 1 u) * (M.d 2 u) * v^3) * t22
  · change cotton32 (M.conformal u v huv) 1 2 1 = cotton32 M 1 2 1
    have w112 := weyl3 M hd hg (fun a => M.d a u) 1 1 2
    have f2100 := two_mul_d_ginv_x M hg 1 0 0
    have f2101 := two_mul_d_ginv_x M hg 1 0 1
    have f2102 := two_mul_d_ginv_x M hg 1 0 2
    have f2111 := two_mul_d_ginv_x M hg 1 1 1
    have f1112 := two_mul_d_g_x M hg 1 1 2
    have f2112 := two_mul_d_ginv_x M hg 1 1 2
    have f2122 := two_mul_d_ginv_x M hg 1 2 2
    have f2200 := two_mul_d_ginv_x M hg 2 0 0
    have f2201 := two_mul_d_ginv_x M hg 2 0 1
    have f2202 := two_mul_d_ginv_x M hg 2 0 2
    have f1211 := two_mul_d_g_x M hg 2 1 1
    have f2211 := two_mul_d_ginv_x M hg 2 1 1
    have f2212 := two_mul_d_ginv_x M hg 2 1 2
    have f2222 := two_mul_d_ginv_x M hg 2 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w112
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2100
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2101
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2111
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1112
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2112
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2122
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2200
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2202
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1211
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2211
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2212
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2222
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w112 + (- 2 * (M.g 1 2) * v^2 * (M.d 0 u)^2) * f2100
      + (- 4 * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * v^2) * f2101
      + (- 4 * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^2) * f2102
      + (- 2 * (M.g 1 2) * v^2 * (M.d 1 u)^2) * f2111 + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.d 0 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1112
      + (- 4 * (M.d 1 u) * (M.g 1 2) * (M.d 2 u) * v^2) * f2112
      + (- 2 * (M.g 1 2) * v^2 * (M.d 2 u)^2) * f2122 + (- 16 * (M.d 1 (M.d 2 u))
      + 8 * (M.d 1 u) * (chr2 M 1 1 2) + 8 * (chr2 M 0 1 2) * (M.d 0 u)
      + 8 * (chr2 M 2 1 2) * (M.d 2 u) + 48 * v * (M.d 1 u) * (M.d 2 u)
      - 8 * v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 1 2) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u)
      - 16 * v * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u)
      - 16 * v * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * (M.d 2 u)) * (d_inv (M.d 1) u v huv)
      + (2 * (M.g 1 1) * v^2 * (M.d 0 u)^2) * f2200
      + (4 * (M.d 1 u) * (M.g 1 1) * (M.d 0 u) * v^2) * f2201
      + (4 * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^2) * f2202
      + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.d 0 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.d 2 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.d 2 u) * v^2) * f1211
      + (2 * (M.g 1 1) * v^2 * (M.d 1 u)^2) * f2211
      + (4 * (M.d 1 u) * (M.g 1 1) * (M.d 2 u) * v^2) * f2212
      + (2 * (M.g 1 1) * v^2 * (M.d 2 u)^2) * f2222 + (16 * (M.d 1 (M.d 1 u))
      - 48 * v * (M.d 1 u)^2 - 8 * (M.d 1 u) * (chr2 M 1 1 1) - 8 * (chr2 M 0 1 1) * (M.d 0 u)
      - 8 * (chr2 M 2 1 1) * (M.d 2 u) + 8 * v * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 1 1) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 1) * (M.d 0 u)
      + 16 * v * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u)
      + 16 * v * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 1) * (M.d 2 u)) * (d_inv (M.d 2) u v huv)
      + (2 * (M.ginv 0 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      - 8 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 8 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^3
      + 8 * (M.ginv 0 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t00
      + (v * (sch16 M 0 1) * (M.d 2 u) - 8 * (M.d 0 (M.d 1 u)) * (M.d 2 u) * v^2
      - 8 * (chr2 M 1 0 2) * v^2 * (M.d 1 u)^2 - 2 * v * (M.d 1 u) * (sch16 M 0 2)
      + 4 * (chr2 M 2 0 1) * v^2 * (M.d 2 u)^2 + 16 * (M.d 1 u) * (M.d 0 (M.d 2 u)) * v^2
      - 12 * (M.d 1 u) * (M.d 0 u) * (M.d 2 u) * v^3
      - 8 * (M.d 1 u) * (M.d 0 u) * (chr2 M 0 0 2) * v^2
      - 8 * (M.d 1 u) * (M.d 2 u) * (chr2 M 2 0 2) * v^2
      - 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.d 1 u) * (chr2 M 1 0 1) * (M.d 2 u) * v^2
      + 4 * (chr2 M 0 0 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 10 * (M.ginv 1 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 10 * (M.ginv 1 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 6 * (M.ginv 0 2) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 2 2) * (M.d 1 u) * (M.g 0 2) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 2 2) * (M.d 1 u) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 0 2) * (M.d 1 u) * (M.d 0 u) * (M.g 0 2) * (M.d 2 u) * v^3
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3
      + 12 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t01
      + (v * (M.d 1 u) * (sch16 M 0 1) - 8 * (M.d 1 u) * (M.d 0 (M.d 1 u)) * v^2
      + 4 * (chr2 M 1 0 1) * v^2 * (M.d 1 u)^2 + 4 * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 0) * v^3 * (M.d 1 u)^3
      - 2 * (M.ginv 0 0) * (M.g 1 1) * v^3 * (M.d 0 u)^3
      - 2 * (M.ginv 1 2) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 1 u) * (chr2 M 0 0 1) * (M.d 0 u) * v^2
      + 4 * (M.d 1 u) * (chr2 M 2 0 1) * (M.d 2 u) * v^2
      - 10 * (M.ginv 2 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 2) * (M.d 2 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      - 8 * (M.ginv 2 2) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 1) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 1 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 20 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^3
      - 8 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t02
      + (2 * (M.ginv 0 0) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.ginv 0 1) * (M.g 1 2) * v^3 * (M.d 1 u)^3
      - 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.d 1 u) * (M.g 1 1) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 0) * (M.d 1 u) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t10
      + (v * (sch16 M 1 1) * (M.d 2 u) - 12 * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 8 * (M.d 1 (M.d 1 u)) * (M.d 2 u) * v^2 - 8 * (chr2 M 1 1 2) * v^2 * (M.d 1 u)^2
      - 2 * v * (M.d 1 u) * (sch16 M 1 2) + 4 * (chr2 M 2 1 1) * v^2 * (M.d 2 u)^2
      + 16 * (M.d 1 u) * (M.d 1 (M.d 2 u)) * v^2 - 8 * (M.d 1 u) * (chr2 M 0 1 2) * (M.d 0 u) * v^2
      - 8 * (M.d 1 u) * (chr2 M 2 1 2) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      - 2 * (M.ginv 0 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      - 2 * (M.ginv 2 2) * (M.g 1 1) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 1 u) * (chr2 M 1 1 1) * (M.d 2 u) * v^2
      + 4 * (chr2 M 0 1 1) * (M.d 0 u) * (M.d 2 u) * v^2
      - 6 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 8 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3
      - 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t11
      + (8 * v^3 * (M.d 1 u)^3 + v * (M.d 1 u) * (sch16 M 1 1)
      - 8 * (M.d 1 u) * (M.d 1 (M.d 1 u)) * v^2 + 4 * (chr2 M 1 1 1) * v^2 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 1 1) * (M.g 1 1) * v^3 * (M.d 1 u)^3
      + 4 * (M.ginv 1 2) * (M.g 1 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 1 u) * (chr2 M 0 1 1) * (M.d 0 u) * v^2
      + 4 * (M.d 1 u) * (chr2 M 2 1 1) * (M.d 2 u) * v^2
      + 2 * (M.ginv 0 0) * (M.d 1 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 1 2) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 2) * (M.d 1 u) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t12
      + (4 * (M.ginv 0 1) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      - 8 * (M.ginv 0 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      - 6 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 0) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 0) * (M.g 0 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 1) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 10 * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 8 * (M.ginv 0 0) * (M.d 1 u) * (M.g 1 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t20
      + (v * (sch16 M 1 2) * (M.d 2 u) - 16 * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 8 * (M.d 1 (M.d 2 u)) * (M.d 2 u) * v^2 - 8 * (chr2 M 1 2 2) * v^2 * (M.d 1 u)^2
      - 2 * v * (M.d 1 u) * (sch16 M 2 2) + 4 * (chr2 M 2 1 2) * v^2 * (M.d 2 u)^2
      + 16 * (M.d 1 u) * (M.d 2 (M.d 2 u)) * v^2 - 8 * (M.d 1 u) * (M.d 0 u) * (chr2 M 0 2 2) * v^2
      - 8 * (M.d 1 u) * (chr2 M 2 2 2) * (M.d 2 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.d 1 u) * (chr2 M 1 1 2) * (M.d 2 u) * v^2
      + 4 * (chr2 M 0 1 2) * (M.d 0 u) * (M.d 2 u) * v^2
      - 4 * (M.ginv 1 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.d 1 u) * (M.g 1 1) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.d 1 u) * (M.g 2 2) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 2) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 2 u)^2
      + 6 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 10 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 0) * (M.d 1 u) * (M.d 0 u) * (M.g 0 2) * (M.d 2 u) * v^3
      + 12 * (M.ginv 0 2) * (M.d 1 u) * (M.g 2 2) * (M.d 0 u) * (M.d 2 u) * v^3) * t21
      + (v * (M.d 1 u) * (sch16 M 1 2) - 8 * (M.d 1 u) * (M.d 1 (M.d 2 u)) * v^2
      + 4 * (chr2 M 1 1 2) * v^2 * (M.d 1 u)^2 + 12 * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      - 2 * (M.ginv 2 2) * (M.g 1 1) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 1 u) * (chr2 M 0 1 2) * (M.d 0 u) * v^2
      + 4 * (M.d 1 u) * (chr2 M 2 1 2) * (M.d 2 u) * v^2
      - 8 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 6 * (M.ginv 1 2) * (M.d 1 u) * (M.g 1 1) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 0) * (M.d 1 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 1 2) * (M.g 1 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.d 1 u) * (M.g 1 1) * (M.d 0 u) * (M.d 2 u) * v^3
      + 8 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * (M.d 0 u) * (M.d 2 u) * v^3) * t22
  · change cotton32 (M.conformal u v huv) 1 2 2 = cotton32 M 1 2 2
    have w212 := weyl3 M hd hg (fun a => M.d a u) 2 1 2
    have f2100 := two_mul_d_ginv_x M hg 1 0 0
    have f2101 := two_mul_d_ginv_x M hg 1 0 1
    have f2102 := two_mul_d_ginv_x M hg 1 0 2
    have f2111 := two_mul_d_ginv_x M hg 1 1 1
    have f2112 := two_mul_d_ginv_x M hg 1 1 2
    have f1122 := two_mul_d_g_x M hg 1 2 2
    have f2122 := two_mul_d_ginv_x M hg 1 2 2
    have f2200 := two_mul_d_ginv_x M hg 2 0 0
    have f2201 := two_mul_d_ginv_x M hg 2 0 1
    have f2202 := two_mul_d_ginv_x M hg 2 0 2
    have f2211 := two_mul_d_ginv_x M hg 2 1 1
    have f1212 := two_mul_d_g_x M hg 2 1 2
    have f2212 := two_mul_d_ginv_x M hg 2 1 2
    have f2222 := two_mul_d_ginv_x M hg 2 2 2
    have t00 := rhoT_diag M 0
    have t01 := rhoT_off M 0 1 (by decide)
    have t02 := rhoT_off M 0 2 (by decide)
    have t10 := rhoT_off M 1 0 (by decide)
    have t11 := rhoT_diag M 1
    have t12 := rhoT_off M 1 2 (by decide)
    have t20 := rhoT_off M 2 0 (by decide)
    have t21 := rhoT_off M 2 1 (by decide)
    have t22 := rhoT_diag M 2
    simp only [riem4, Fin.sum_univ_three, hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm
      hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2
      1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0,
      chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0,
      sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1] at w212
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2100
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2101
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2102
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2111
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2112
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1122
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2122
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2200
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2201
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2202
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2211
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f1212
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2212
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at f2222
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t00
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t01
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t10
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t11
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t12
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t20
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t21
    simp only [hg 1 0, hg 2 0, hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1,
      chr2_symm M hg 0 1 0, chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0,
      chr2_symm M hg 1 2 0, chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0,
      chr2_symm M hg 2 2 1, hd 1 0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2
      0, sch16_symm M hd hg 2 1] at t22
    simp only [cotton32, covSch32, sch16_conformal M hd hg u v huv, chr2_conformal,
      Metric3.conformal_d, schA, hess2, gradSq, cov2, tconf, Fin.sum_univ_three, map_add, map_sub,
      map_neg, Derivation.leibniz, smul_eq_mul, derivation_ofNat, derivation_two, hg 1 0, hg 2 0,
      hg 2 1, M.ginv_symm hg 1 0, M.ginv_symm hg 2 0, M.ginv_symm hg 2 1, chr2_symm M hg 0 1 0,
      chr2_symm M hg 0 2 0, chr2_symm M hg 0 2 1, chr2_symm M hg 1 1 0, chr2_symm M hg 1 2 0,
      chr2_symm M hg 1 2 1, chr2_symm M hg 2 1 0, chr2_symm M hg 2 2 0, chr2_symm M hg 2 2 1, hd 1
      0, hd 2 0, hd 2 1, sch16_symm M hd hg 1 0, sch16_symm M hd hg 2 0, sch16_symm M hd hg 2 1]
    linear_combination (exp := 1) (v) * w212 + (- 2 * (M.g 2 2) * v^2 * (M.d 0 u)^2) * f2100
      + (- 4 * (M.g 2 2) * (M.d 0 u) * (M.d 1 u) * v^2) * f2101
      + (- 4 * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * v^2) * f2102
      + (- 2 * (M.g 2 2) * v^2 * (M.d 1 u)^2) * f2111
      + (- 4 * (M.g 2 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f2112
      + (- 2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2 - 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2
      - 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2 - 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      - 4 * (M.ginv 0 2) * (M.d 2 u) * (M.d 0 u) * v^2
      - 4 * (M.ginv 1 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f1122
      + (- 2 * (M.g 2 2) * v^2 * (M.d 2 u)^2) * f2122 + (- 16 * (M.d 2 (M.d 2 u))
      + 8 * (M.d 2 u) * (chr2 M 2 2 2) + 8 * (chr2 M 0 2 2) * (M.d 0 u)
      + 8 * (chr2 M 1 2 2) * (M.d 1 u) + 48 * v * (M.d 2 u)^2
      - 8 * v * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u)^2
      - 8 * v * (M.ginv 1 1) * (M.g 2 2) * (M.d 1 u)^2
      - 8 * v * (M.ginv 2 2) * (M.g 2 2) * (M.d 2 u)^2
      - 16 * v * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * (M.d 1 u)
      - 16 * v * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u)
      - 16 * v * (M.ginv 1 2) * (M.g 2 2) * (M.d 2 u) * (M.d 1 u)) * (d_inv (M.d 1) u v huv)
      + (2 * (M.g 1 2) * v^2 * (M.d 0 u)^2) * f2200
      + (4 * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^2) * f2201
      + (4 * (M.d 2 u) * (M.g 1 2) * (M.d 0 u) * v^2) * f2202
      + (2 * (M.g 1 2) * v^2 * (M.d 1 u)^2) * f2211 + (2 * (M.ginv 0 0) * v^2 * (M.d 0 u)^2
      + 2 * (M.ginv 1 1) * v^2 * (M.d 1 u)^2 + 2 * (M.ginv 2 2) * v^2 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.d 0 u) * (M.d 1 u) * v^2
      + 4 * (M.ginv 0 2) * (M.d 2 u) * (M.d 0 u) * v^2
      + 4 * (M.ginv 1 2) * (M.d 2 u) * (M.d 1 u) * v^2) * f1212
      + (4 * (M.d 2 u) * (M.g 1 2) * (M.d 1 u) * v^2) * f2212
      + (2 * (M.g 1 2) * v^2 * (M.d 2 u)^2) * f2222 + (16 * (M.d 1 (M.d 2 u))
      - 8 * (M.d 2 u) * (chr2 M 2 1 2) - 8 * (chr2 M 0 1 2) * (M.d 0 u)
      - 8 * (chr2 M 1 1 2) * (M.d 1 u) - 48 * v * (M.d 2 u) * (M.d 1 u)
      + 8 * v * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u)^2
      + 8 * v * (M.ginv 1 1) * (M.g 1 2) * (M.d 1 u)^2
      + 8 * v * (M.ginv 2 2) * (M.g 1 2) * (M.d 2 u)^2
      + 16 * v * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u)
      + 16 * v * (M.ginv 0 2) * (M.d 2 u) * (M.g 1 2) * (M.d 0 u)
      + 16 * v * (M.ginv 1 2) * (M.d 2 u) * (M.g 1 2) * (M.d 1 u)) * (d_inv (M.d 2) u v huv)
      + (2 * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 2) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3
      - 4 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t00
      + (- v * (M.d 2 u) * (sch16 M 0 2) - 4 * (chr2 M 2 0 2) * v^2 * (M.d 2 u)^2
      - 4 * (M.d 0 u) * v^3 * (M.d 2 u)^2 + 8 * (M.d 2 u) * (M.d 0 (M.d 2 u)) * v^2
      - 4 * (M.d 2 u) * (chr2 M 0 0 2) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 0 2) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * v^3 * (M.d 0 u)^3
      + 4 * (M.ginv 0 2) * (M.g 0 0) * v^3 * (M.d 2 u)^3
      + 4 * (M.ginv 1 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      - 8 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 0 u)^2
      - 8 * (M.ginv 0 2) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 1 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 1 2) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 6 * (M.ginv 0 1) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      - 4 * (M.ginv 1 1) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 2) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 6 * (M.ginv 1 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 1 1) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3
      + 8 * (M.ginv 1 2) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3) * t01
      + (- v * (sch16 M 0 2) * (M.d 1 u) - 16 * (M.d 2 u) * (M.d 0 (M.d 1 u)) * v^2
      - 4 * (chr2 M 1 0 2) * v^2 * (M.d 1 u)^2 + 2 * v * (M.d 2 u) * (sch16 M 0 1)
      + 8 * (M.d 0 (M.d 2 u)) * (M.d 1 u) * v^2 + 8 * (chr2 M 2 0 1) * v^2 * (M.d 2 u)^2
      - 4 * (M.d 2 u) * (chr2 M 2 0 2) * (M.d 1 u) * v^2
      - 4 * (chr2 M 0 0 2) * (M.d 0 u) * (M.d 1 u) * v^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * v^3 * (M.d 0 u)^3
      + 2 * (M.ginv 1 1) * (M.g 0 2) * v^3 * (M.d 1 u)^3
      + 2 * (M.ginv 2 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 4 * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3
      + 8 * (M.d 2 u) * (M.d 0 u) * (chr2 M 0 0 1) * v^2
      + 8 * (M.d 2 u) * (M.d 1 u) * (chr2 M 1 0 1) * v^2
      - 6 * (M.ginv 1 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 0) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 2) * (M.d 1 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 1) * (M.d 2 u) * (M.g 0 1) * v^3 * (M.d 1 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 2) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 6 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 1) * v^3 * (M.d 0 u)^2
      + 4 * (M.ginv 0 0) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * (M.g 0 0) * v^3
      + 4 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^3
      + 4 * (M.ginv 2 2) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3
      + 8 * (M.ginv 0 2) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3
      + 12 * (M.ginv 0 1) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * (M.g 0 1) * v^3) * t02
      + (- 8 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 2) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 0) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2) * t10
      + (- v * (M.d 2 u) * (sch16 M 1 2) - 12 * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (chr2 M 2 1 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 1 (M.d 2 u)) * (M.d 2 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 0 1 2) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 1 2) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      + 4 * (M.ginv 0 2) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      + 4 * (M.ginv 1 2) * (M.g 1 1) * v^3 * (M.d 2 u)^3
      - 12 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 1 u)^2
      - 8 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 2) * v^3 * (M.d 1 u)^2
      - 8 * (M.ginv 1 2) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 0) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.d 1 u) * (M.g 0 0) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 8 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 12 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 2) * (M.d 0 u) * (M.d 1 u) * v^3
      - 4 * (M.ginv 0 0) * (M.d 2 u) * (M.g 0 2) * (M.d 0 u) * (M.d 1 u) * v^3) * t11
      + (- v * (sch16 M 1 2) * (M.d 1 u) - 16 * (M.d 1 (M.d 1 u)) * (M.d 2 u) * v^2
      - 4 * (chr2 M 1 1 2) * v^2 * (M.d 1 u)^2 + 2 * v * (M.d 2 u) * (sch16 M 1 1)
      + 4 * (M.d 2 u) * v^3 * (M.d 1 u)^2 + 8 * (M.d 1 (M.d 2 u)) * (M.d 1 u) * v^2
      + 8 * (chr2 M 2 1 1) * v^2 * (M.d 2 u)^2 - 4 * (M.d 2 u) * (chr2 M 2 1 2) * (M.d 1 u) * v^2
      - 4 * (chr2 M 0 1 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 2 2) * (M.g 1 1) * v^3 * (M.d 2 u)^3
      + 8 * (M.d 2 u) * (M.d 0 u) * (chr2 M 0 1 1) * v^2
      + 8 * (M.d 2 u) * (M.d 1 u) * (chr2 M 1 1 1) * v^2
      + 2 * (M.ginv 0 0) * (M.d 2 u) * (M.g 1 1) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 1 2) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 0) * (M.g 0 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 2) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 2 2) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 0 1) * (M.d 2 u) * (M.g 0 1) * v^3 * (M.d 1 u)^2
      + 8 * (M.ginv 1 2) * (M.d 2 u) * (M.g 1 2) * v^3 * (M.d 1 u)^2
      + 10 * (M.ginv 1 1) * (M.d 2 u) * (M.g 1 1) * v^3 * (M.d 1 u)^2
      + 4 * (M.ginv 0 1) * (M.d 2 u) * (M.g 1 1) * (M.d 0 u) * (M.d 1 u) * v^3) * t12
      + (- 4 * (M.ginv 0 0) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      - 4 * (M.ginv 0 1) * (M.g 1 1) * v^3 * (M.d 2 u)^3
      - 4 * (M.ginv 0 2) * (M.g 1 2) * v^3 * (M.d 2 u)^3
      - 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 2 * (M.ginv 0 0) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 0) * (M.g 0 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 4 * (M.ginv 0 0) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3) * t20
      + (- 8 * v^3 * (M.d 2 u)^3 - v * (sch16 M 2 2) * (M.d 2 u)
      - 4 * (chr2 M 2 2 2) * v^2 * (M.d 2 u)^2 + 8 * (M.d 2 u) * (M.d 2 (M.d 2 u)) * v^2
      - 4 * (M.ginv 0 1) * (M.g 0 1) * v^3 * (M.d 2 u)^3
      - 4 * (M.ginv 1 1) * (M.g 1 1) * v^3 * (M.d 2 u)^3
      - 4 * (M.ginv 1 2) * (M.g 1 2) * v^3 * (M.d 2 u)^3
      - 4 * (M.d 2 u) * (chr2 M 0 2 2) * (M.d 0 u) * v^2
      - 4 * (M.d 2 u) * (chr2 M 1 2 2) * (M.d 1 u) * v^2
      - 2 * (M.ginv 2 2) * (M.g 2 2) * v^3 * (M.d 2 u)^3
      - 6 * (M.ginv 1 1) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 1 u)^2
      - 4 * (M.ginv 0 2) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 2 u) * v^3 * (M.d 0 u)^2
      - 2 * (M.ginv 0 1) * (M.g 1 2) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      - 2 * (M.ginv 1 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      - 8 * (M.ginv 0 1) * (M.g 2 2) * (M.d 2 u) * (M.d 0 u) * (M.d 1 u) * v^3) * t21
      + (- v * (sch16 M 2 2) * (M.d 1 u) - 16 * (M.d 1 (M.d 2 u)) * (M.d 2 u) * v^2
      - 4 * (chr2 M 1 2 2) * v^2 * (M.d 1 u)^2 + 2 * v * (M.d 2 u) * (sch16 M 1 2)
      + 8 * (M.d 2 (M.d 2 u)) * (M.d 1 u) * v^2 + 8 * (chr2 M 2 1 2) * v^2 * (M.d 2 u)^2
      + 10 * (M.d 1 u) * v^3 * (M.d 2 u)^2 - 4 * (M.d 2 u) * (M.d 1 u) * (chr2 M 2 2 2) * v^2
      - 4 * (chr2 M 0 2 2) * (M.d 0 u) * (M.d 1 u) * v^2
      + 2 * (M.ginv 1 1) * (M.g 2 2) * v^3 * (M.d 1 u)^3
      + 8 * (M.d 2 u) * (chr2 M 0 1 2) * (M.d 0 u) * v^2
      + 8 * (M.d 2 u) * (chr2 M 1 1 2) * (M.d 1 u) * v^2
      + 2 * (M.ginv 0 0) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 0 u)^2
      + 2 * (M.ginv 0 0) * (M.d 0 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.g 1 1) * (M.d 0 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 0 1) * (M.d 1 u) * (M.g 0 1) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 1 1) * (M.g 1 1) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 2 * (M.ginv 2 2) * (M.g 2 2) * (M.d 1 u) * v^3 * (M.d 2 u)^2
      + 4 * (M.ginv 0 1) * (M.g 2 2) * (M.d 0 u) * v^3 * (M.d 1 u)^2) * t22

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
