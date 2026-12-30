/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D

open MeasureTheory InnerProductSpace Laplacian Metric
open MathlibExt.Analysis.PDE.SchrodingerCarleman3D
open MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D

-- The consumer's statement `CubeSchrodingerUCP3D L`, written out with `cubeBox L` in place of
-- `boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L`, holds for every `L`.
example (L : ℝ) :
    ∀ (q w : EuclideanSpace ℝ (Fin 3) → ℂ), Continuous q → ContDiff ℝ 2 w →
      (∀ x ∈ cubeBox L, laplacian w x = q x * w x) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r → Metric.ball x₀ r ⊆ cubeBox L →
      (∀ x ∈ Metric.ball x₀ r, w x = 0) → ∀ x ∈ cubeBox L, w x = 0 :=
  cube_unique_continuation L

-- `cubeBox L` is literally the set `boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L`.
example (L : ℝ) : cubeBox L =
    {x : EuclideanSpace ℝ (Fin 3) | ∀ j : Fin 3,
      inner ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ) j) x ∈ Set.Ioc (-L / 2) (L / 2)} := rfl

-- General connected open sets, any continuous potential on `Ω`.
example {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    {w q : EuclideanSpace ℝ (Fin 3) → ℂ} (hw : ContDiff ℝ 2 w) (hq : ContinuousOn q Ω)
    (heq : ∀ x ∈ Ω, laplacian w x = q x * w x) {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hr : 0 < r) (hb : ball x₀ r ⊆ Ω) (hz : ∀ x ∈ ball x₀ r, w x = 0) :
    ∀ x ∈ Ω, w x = 0 :=
  unique_continuation hΩ hc hw hq heq hr hb hz

-- The Carleman constant grows: with `a² = 1`, `b² = 4/3`, `c² = 7/5` it is positive at `τ = 10⁴`.
example : 0 < carlemanK 1 (4 / 3) (7 / 5) 10000 := by norm_num [carlemanK]
