/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.BncGeodesicField

@[expose] public section

open MathlibExt.Analysis.ODE.BncGeodesicField
open scoped RealInnerProductSpace

namespace MathlibExtTest.Analysis.ODE.BncGeodesicField

/-- The Euclidean metric `dx₃² + |dx'|²` on `ℝ² × ℝ` is in boundary normal form. -/
theorem isBncMetric_flat :
    IsBncMetric (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) =>
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨contDiff_const, fun _ _ u v => rfl, fun _ _ u hu => ?_⟩
  simpa [real_inner_self_eq_norm_sq] using pow_pos (norm_pos_iff.mpr hu) 2

/-- For the Euclidean metric the normal acceleration vanishes: the boundary `{x₃ = 0}` is not
strictly convex, so the jet theorem does not apply to it. -/
example (a b : EuclideanSpace ℝ (Fin 2)) (x v : ℝ) :
    geoP (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) =>
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) a x b v = 0 := by
  have hc : (unc2 fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) =>
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
      fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := rfl
  simp [geoP, dNor, MathlibExt.Analysis.Calculus.HadamardDivision.normalDeriv, hc]

/-- The Euler–Lagrange characterisation, on `ℝ²`. -/
example {H : EuclideanSpace ℝ (Fin 2) → ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2))} (hH : IsBncMetric H) (a b z : EuclideanSpace ℝ (Fin 2))
    (x v : ℝ) :
    ⟪H a x (geoA H a x b v), z⟫ =
      (1 / 2 : ℝ) * ⟪dTan H a x z b, b⟫ - ⟪dTan H a x b b, z⟫ - v * ⟪dNor H a x b, z⟫ :=
  geoA_spec hH a x b v z

end MathlibExtTest.Analysis.ODE.BncGeodesicField
