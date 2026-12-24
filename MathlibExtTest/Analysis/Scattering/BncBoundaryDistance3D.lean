/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BncBoundaryDistance3D

@[expose] public section

open MathlibExt.Analysis.ODE.BncGeodesicField MathlibExt.Analysis.ODE.BncJetDetermination
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open scoped RealInnerProductSpace

namespace MathlibExtTest.Analysis.Scattering.BncBoundaryDistance3D

/-- Boundary distances on the closed upper half-space, between points of a disc of the boundary,
determine the induced boundary metric on the disc. -/
example {H Hh : V2 → ℝ → (V2 →L[ℝ] V2)} (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    {y : V2} {δ : ℝ} (hdist : ∀ a ∈ Metric.ball y δ, ∀ b ∈ Metric.ball y δ,
      bdist {p | 0 ≤ p 0} H a b = bdist {p | 0 ≤ p 0} Hh a b) :
    ∀ a ∈ Metric.ball y δ, Hh a 0 = H a 0 :=
  boundary_eq_of_bdist_eq (convex_halfSpace_ge (f := fun p : Rd 3 => p 0)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) Metric.isOpen_ball (fun a _ => by simp) hH hHh hdist

/-- Local rigidity on the closed upper half-space from boundary distances on a disc, for
real-analytic boundary normal forms and minimizing local chords. -/
example {H Hh : V2 → ℝ → (V2 →L[ℝ] V2)} (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    {y : V2} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ a ∈ Metric.ball y δ, ∀ b ∈ Metric.ball y δ,
      bdist {p | 0 ≤ p 0} H a b = bdist {p | 0 ≤ p 0} Hh a b)
    (hconv : ∀ a ∈ Metric.ball y δ, ∀ w : V2, w ≠ 0 → ⟪dNor H a 0 w, w⟫ < 0)
    (hcH : LocalChordsMinimize {p | 0 ≤ p 0} H (Metric.ball y δ))
    (hcHh : LocalChordsMinimize {p | 0 ≤ p 0} Hh (Metric.ball y δ))
    (hHa : AnalyticAt ℝ (unc2 H) (y, 0)) (hHha : AnalyticAt ℝ (unc2 Hh) (y, 0)) :
    ∃ r > 0, ∀ a : V2, dist a y < r → ∀ x : ℝ, |x| < r → Hh a x = H a x :=
  eq_near_of_analytic_of_bdist_eq (convex_halfSpace_ge (f := fun p : Rd 3 => p 0)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) Metric.isOpen_ball (fun a _ => by simp) hH hHh hdist
    hconv hcH hcHh (Metric.mem_ball_self hδ) hHa hHha

end MathlibExtTest.Analysis.Scattering.BncBoundaryDistance3D
