/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.BncJetDetermination

@[expose] public section

open MathlibExt.Analysis.Calculus.HadamardDivision MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.ODE.BncJetDetermination
open scoped RealInnerProductSpace

namespace MathlibExtTest.Analysis.ODE.BncJetDetermination

/-- The jet theorem for 3D metrics (`V = ℝ²`), with the data on the whole boundary chart. -/
example {H Hh : EuclideanSpace ℝ (Fin 2) → ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2))} (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    (h0 : ∀ a, Hh a 0 = H a 0) (hconv : ∀ a w, w ≠ 0 → ⟪dNor H a 0 w, w⟫ < 0)
    (hlens : ∀ a w, w ≠ 0 → ReturnTimesAgree H Hh a w) (k : ℕ) (a : EuclideanSpace ℝ (Fin 2)) :
    jetCoeff (unc2 Hh - unc2 H) k a = 0 :=
  jetCoeff_eq_zero_of_returnTimes hH hHh isOpen_univ (fun a _ => h0 a) (fun a _ => hconv a)
    (fun a _ => hlens a) k a (Set.mem_univ a)

end MathlibExtTest.Analysis.ODE.BncJetDetermination
