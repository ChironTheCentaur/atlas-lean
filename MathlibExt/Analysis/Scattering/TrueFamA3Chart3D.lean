/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.TrueFamA3Core3D
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-!
# A3 on the class's charts: kept launches do not reach `x = 0` (5d step 6, W2)

On every chart `c : ChartAt K` the height `x = x_c` along a curve of a family with frame
velocity `vel` obeys `x' = x² vel₀` (`hasDerivAt_xc_curve`: `V₀ = (x²/ρ) e₀`, `dx = ρ dw₀`). So the
chart-free comparison `TrueFamA3Core3D.xfloor_of_bend` applies: if the normal frame velocity of a
kept launch (`|λ| ≤ Λχ`, `x(z) > 0`) has a bend floor `vel₀' ≥ κ > 0` on the approach phase
`vel₀ < 0` of a time interval, then `x(γ t) ≥ (1/x(z) + Λχ²/(2κ))⁻¹` on all of it
(`xc_floor_of_bend`). This is A3 (REVIEW_1791_WITNESS W2) as a lemma, not a `ChartClass` field.

What is NOT proved here: the floor `vel₀' ≥ κ` itself for a `G`-geodesic, from the class's bend
bound `κ_ch = ρ² κ_min c_G / 4` (the "Close box data" positivity lemma) with the deviation
`O(‖Γ‖ x ρ)` beaten by taking `η` small. It is the hypothesis `hbend`. Its supplier must also
know the geodesic equation at those times: the family is a `G`-geodesic only on region times
(`IsGeodesicOn`), so the supplier states that the approach phase of a kept launch stays in the
region, or uses the no-reentry window (REVIEW_1791_WITNESS_SECOND F2).

Route: `HANDOFF_FAMILY.md` (herglotz-d1/t3-scat-4f/5d/step6). No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace MathlibExt.Analysis.Scattering.TrueFamA3Chart3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.TrueFamA3Core3D

variable {r d η : ℝ}

/-- The normal row of a frame combination: `(Σ vᵢ Vᵢ(w))₀ = v₀ x²/ρ`. -/
lemma frame_sum_zero (w v : E3) :
    (∑ i, v i • frame r d η w i) 0 = v 0 * (xc r d η w ^ 2 / ρc r d η w) := by
  simp [Fin.sum_univ_three, frame, scale, e]

/-- **The height law**: along a curve with frame velocity `vel`, `x' = x² vel₀`. -/
theorem hasDerivAt_xc_curve (hs : 0 < s₀ r d η) {γ : ℝ → E3} {vel : E3} {t : ℝ}
    (hγ : HasDerivAt γ (∑ i, vel i • frame r d η (γ t) i) t) :
    HasDerivAt (fun s => xc r d η (γ s)) (xc r d η (γ t) ^ 2 * vel 0) t := by
  have hX : HasFDerivAt (xc r d η) (fderiv ℝ (xc r d η) (γ t)) (γ t) :=
    ((contDiff_xc (n := 1)).differentiable one_ne_zero (γ t)).hasFDerivAt
  have h := hX.comp_hasDerivAt t hγ
  refine h.congr_deriv ?_
  rw [fderiv_xc, frame_sum_zero]
  have hρ : ρc r d η (γ t) ≠ 0 := (ρc_pos hs _).ne'
  field_simp

/-- **A3 from a bend floor on a chart of the class.** For a family on `c.ch` and a kept launch
`(z, λ, θ)` (`|λ| ≤ Λχ`, `x(z) > 0`), if the normal frame velocity has the floor `vel₀' ≥ κ > 0`
at the times of `[0, T]` where `vel₀ < 0` (the approach phase), then
`x(γ t) ≥ (1/x(z) + Λχ²/(2κ))⁻¹ > 0` on `[0, T]`. -/
theorem xc_floor_of_bend {K : ChartClass} (c : ChartAt K) (fam : CurveFamily c.ch)
    {z : E3} {lam θ T κ : ℝ} {a : ℝ → ℝ} (hκ : 0 < κ) (hlaunch : fam.vel z lam θ 0 0 = lam)
    (hlam : |lam| ≤ K.Λχ) (hx0 : 0 < xc c.rr c.d c.η z)
    (hvel : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => fam.vel z lam θ s 0) (a t) t)
    (hbend : ∀ t ∈ Icc 0 T, fam.vel z lam θ t 0 < 0 → κ ≤ a t) :
    ∀ t ∈ Icc 0 T,
      floorC (xc c.rr c.d c.η z) κ K.Λχ ≤ xc c.rr c.d c.η (fam.γ z lam θ t) := by
  have hx : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => xc c.rr c.d c.η (fam.γ z lam θ s))
      (xc c.rr c.d c.η (fam.γ z lam θ t) ^ 2 * fam.vel z lam θ t 0) t :=
    fun t _ => hasDerivAt_xc_curve c.s₀_pos (fam.hasDerivAt_γ z lam θ t)
  have h := xfloor_of_bend (x := fun s => xc c.rr c.d c.η (fam.γ z lam θ s))
    (lam := fun s => fam.vel z lam θ s 0) (lam' := a) hκ hx hvel hbend
    (by simpa [fam.start] using hx0) (by simpa [hlaunch] using hlam)
  simpa [fam.start] using h

/-- The same floor in backward time. -/
theorem xc_floor_of_bend_neg {K : ChartClass} (c : ChartAt K) (fam : CurveFamily c.ch)
    {z : E3} {lam θ T κ : ℝ} {a : ℝ → ℝ} (hκ : 0 < κ) (hlaunch : fam.vel z lam θ 0 0 = lam)
    (hlam : |lam| ≤ K.Λχ) (hx0 : 0 < xc c.rr c.d c.η z)
    (hvel : ∀ t ∈ Icc (-T) 0, HasDerivAt (fun s => fam.vel z lam θ s 0) (a t) t)
    (hbend : ∀ t ∈ Icc (-T) 0, 0 < fam.vel z lam θ t 0 → κ ≤ a t) :
    ∀ t ∈ Icc (-T) 0,
      floorC (xc c.rr c.d c.η z) κ K.Λχ ≤ xc c.rr c.d c.η (fam.γ z lam θ t) := by
  have hx : ∀ t ∈ Icc (-T) 0, HasDerivAt (fun s => xc c.rr c.d c.η (fam.γ z lam θ s))
      (xc c.rr c.d c.η (fam.γ z lam θ t) ^ 2 * fam.vel z lam θ t 0) t :=
    fun t _ => hasDerivAt_xc_curve c.s₀_pos (fam.hasDerivAt_γ z lam θ t)
  have h := xfloor_of_bend_neg (x := fun s => xc c.rr c.d c.η (fam.γ z lam θ s))
    (lam := fun s => fam.vel z lam θ s 0) (lam' := a) hκ hx hvel hbend
    (by simpa [fam.start] using hx0) (by simpa [hlaunch] using hlam)
  simpa [fam.start] using h

end MathlibExt.Analysis.Scattering.TrueFamA3Chart3D
