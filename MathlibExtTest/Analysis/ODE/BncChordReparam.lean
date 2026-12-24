/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.BncChordReparam

@[expose] public section

open MathlibExt.Analysis.ODE.BncGeodesicField MathlibExt.Analysis.ODE.BncChordReparam
open scoped RealInnerProductSpace

namespace MathlibExtTest.Analysis.ODE.BncChordReparam

/-- Uniqueness of geodesics of a 3D metric in boundary normal form (`V = ℝ²`). -/
example {H : EuclideanSpace ℝ (Fin 2) → ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2))} (hH : IsBncMetric H) {S : ℝ}
    {γ c : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hγ : IsGeodesicOn H γ S) (hc : IsGeodesicOn H c S) (h0 : γ 0 = c 0) :
    Set.EqOn γ c (Set.Icc 0 S) :=
  eqOn_of_geodesic hH hγ hc h0

/-- Doubling the speed halves the time. -/
example {H : EuclideanSpace ℝ (Fin 2) → ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2))} {S : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hγ : IsGeodesicOn H γ S) : IsGeodesicOn H (timeScale 2 γ) (S / 2) :=
  hasDerivAt_timeScale two_pos hγ

/-- The accelerations are quadratic in the velocity. -/
example {H : EuclideanSpace ℝ (Fin 2) → ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2))} (a b : EuclideanSpace ℝ (Fin 2)) (x v : ℝ) :
    geoP H a x ((3 : ℝ) • b) (3 * v) = 9 * geoP H a x b v := by
  rw [geoP_smul]; norm_num

end MathlibExtTest.Analysis.ODE.BncChordReparam
