/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.FlatGlue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set MathlibExt.Analysis.Calculus.FlatGlue
open scoped ContDiff

-- Gluing a smooth map to itself across the unit circle of `ℝ × ℝ` gives it back, smooth.
example : ContDiff ℝ ∞
    (fun x : ℝ × ℝ => if dist x 0 ≤ 1 then Real.sin x.1 else Real.sin x.1) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ => Real.sin x.1) := Real.contDiff_sin.comp contDiff_fst
  exact contDiff_glue_closedBall one_ne_zero isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) h.contDiffOn h.contDiffOn fun _ _ _ => rfl

-- The frontier form with `V` a proper open set: `F = 0` on `Iic 0`, `H = 0` on `Ioi (-1)`.
example : ContDiff ℝ ∞ ((Iic (0 : ℝ)).piecewise (fun _ => (0 : ℝ)) (fun _ => 0)) := by
  classical
  refine contDiff_piecewise_of_jets_eq_on_frontier isOpen_univ (isOpen_Ioi (a := (-1 : ℝ)))
    (subset_univ _) ?_
    contDiffOn_const contDiffOn_const fun _ _ _ => rfl
  rw [closure_compl, interior_Iic, compl_Iio]
  exact fun x hx => lt_of_lt_of_le (by norm_num) (mem_Ici.1 hx)

-- The consumer shape of boundary determination (`JetGlueStatement`, centre `0`, `V = univ`),
-- with the codomain in an arbitrary universe and no sign condition on `R`.
example (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ℝ) :
    ∀ (f h : EuclideanSpace ℝ (Fin 3) → F) (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U →
      Metric.closedBall 0 R ⊆ U → ContDiffOn ℝ ∞ f U → ContDiff ℝ ∞ h →
      (∀ k : ℕ, ∀ z, ‖z‖ = R → iteratedFDeriv ℝ k f z = iteratedFDeriv ℝ k h z) →
      ContDiff ℝ ∞ (fun z => if ‖z‖ ≤ R then f z else h z) :=
  fun _ _ _ hU hBU hf hh hjet => contDiff_glue_norm_le hU hBU hf hh hjet
