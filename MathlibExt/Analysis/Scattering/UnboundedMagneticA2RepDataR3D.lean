/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D

/-!
# The represented Step 0 `q`-data of a pair at any `A`-support radius `0 < R < 1`

`repD0R`, `repDR`, `stepZeroRep_a2R`: `repD0`, `repD`, `stepZeroRep_a2` with `a2Sq` vanishing off
`closedBall 0 R` and the representation `a2RepR` (cutoff `bump((R+1)/2, (R+3)/4)`). The originals
(`R = 1/2`) are unchanged.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D

open MeasureTheory Filter Metric LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The represented scalar `q`-datum: `a2RepD0R hR0 hR1 (a2Sq) + (g₀₁ − g₀₂)`. -/
def repD0R {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (P₁ P₂ : MagPot) (x : R3) : ℂ := a2RepD0R hR0 hR1 (a2Sq P₁ P₂) x + (P₁.g0 x - P₂.g0 x)

/-- The represented vector `q`-data: `(g₁ⱼ − g₂ⱼ) + a2RepDR hR0 hR1 j (a2Sq)`. -/
def repDR {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (P₁ P₂ : MagPot) (j : Fin 3) (x : R3) : ℂ :=
  (P₁.g j x - P₂.g j x) + a2RepDR hR0 hR1 j (a2Sq P₁ P₂) x

theorem measurable_a2RepD0R {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {f : R3 → ℂ} (hf : Measurable f) : Measurable (a2RepD0R hR0 hR1 f) := by
  have h : ∀ j : Fin 3, Measurable fun x => pd j (a2ChiR hR0 hR1) x * newtConv j f x := fun j =>
    (contDiff_pd_a2ChiR hR0 hR1 j).continuous.measurable.mul (stronglyMeasurable_newtConv j hf).measurable
  exact (Finset.measurable_sum Finset.univ fun j _ => h j).neg

theorem measurable_a2RepDR {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) :
    Measurable (a2RepDR hR0 hR1 j f) :=
  (contDiff_a2ChiR hR0 hR1).continuous.measurable.mul (stronglyMeasurable_newtConv j hf).measurable

theorem a2Sq_farR {R : ℝ} {P₁ P₂ : MagPot} (h₁ : ∀ j x, R < ‖x‖ → P₁.A j x = 0)
    (h₂ : ∀ j x, R < ‖x‖ → P₂.A j x = 0) :
    ∀ x, x ∉ closedBall (0 : R3) R → a2Sq P₁ P₂ x = 0 := by
  intro x hx
  have hx' : R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hx
  simp [a2Sq, h₁ _ x hx', h₂ _ x hx']

/-- **The represented Step 0 data of a pair.** For `3/2 < r < 3` and `0 < t < 2 − 3/r` there is
`C ≠ ⊤` such that for every pair whose `a2Sq` is measurable, in `L^r`, integrable and vanishes off
`closedBall 0 R`, and whose `g`-differences are integrable and measurable, `(repD0, repD)`
represent the Step 0 data, with `‖repD0‖_{W^{t,3}} ≤ C ‖a2Sq‖_r + ‖g₀₁ − g₀₂‖_{W^{t,3}}` and
`‖repD j‖_{W^{t,3}} ≤ ‖g₁ⱼ − g₂ⱼ‖_{W^{t,3}} + C ‖a2Sq‖_r`. -/
theorem stepZeroRep_a2R {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t)
    (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {P₁ P₂ : MagPot}, Measurable (a2Sq P₁ P₂) →
      MemLp (a2Sq P₁ P₂) (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) R → a2Sq P₁ P₂ x = 0) →
      Integrable (a2Sq P₁ P₂) → Integrable (fun x => P₁.g0 x - P₂.g0 x) →
      (∀ j, Integrable (fun x => P₁.g j x - P₂.g j x)) →
      Measurable (fun x => P₁.g0 x - P₂.g0 x) →
      (∀ j, Measurable (fun x => P₁.g j x - P₂.g j x)) →
      StepZeroRep P₁ P₂ (repD0R hR0 hR1 P₁ P₂) (repDR hR0 hR1 P₁ P₂) ∧
      slobNorm t (repD0R hR0 hR1 P₁ P₂) ≤ C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume +
        slobNorm t (fun x => P₁.g0 x - P₂.g0 x) ∧
      ∀ j, slobNorm t (repDR hR0 hR1 P₁ P₂ j) ≤ slobNorm t (fun x => P₁.g j x - P₂.g j x) +
        C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := by
  obtain ⟨C, hC, h⟩ := a2RepR hR0 hR1 hr hr3 ht htr
  refine ⟨C, hC, fun {P₁ P₂} hfm hfr hf0 hfi hh0 hg hh0m hgm => ?_⟩
  obtain ⟨hid, ⟨hD0i, _, hDi⟩, _, hsl⟩ := h _ hfm hfr hf0
  have hS : slobNorm t (a2RepD0R hR0 hR1 (a2Sq P₁ P₂)) ≤
      C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := le_self_add.trans hsl
  have hSj : ∀ j, slobNorm t (a2RepDR hR0 hR1 j (a2Sq P₁ P₂)) ≤
      C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := fun j =>
    ((Finset.single_le_sum (f := fun i => slobNorm t (a2RepDR hR0 hR1 i (a2Sq P₁ P₂)))
      (fun i _ => zero_le) (Finset.mem_univ j)).trans le_add_self).trans hsl
  refine ⟨⟨hD0i.add hh0, fun j => (hg j).add (hDi j).1, fun u v => ?_⟩, ?_, fun j => ?_⟩
  · exact u2Pair_a2Rep hfi hh0 hD0i hg (fun j => (hDi j).1) hid u v
  · calc slobNorm t (repD0R hR0 hR1 P₁ P₂)
        = slobNorm t (fun x => a2RepD0R hR0 hR1 (a2Sq P₁ P₂) x + (P₁.g0 x - P₂.g0 x)) := rfl
      _ ≤ _ := slobNorm_add_le' (measurable_a2RepD0R hR0 hR1 hfm) hh0m t
      _ ≤ _ := add_le_add_left hS _
  · calc slobNorm t (repDR hR0 hR1 P₁ P₂ j)
        = slobNorm t (fun x => (P₁.g j x - P₂.g j x) + a2RepDR hR0 hR1 j (a2Sq P₁ P₂) x) := rfl
      _ ≤ _ := slobNorm_add_le' (hgm j) (measurable_a2RepDR hR0 hR1 j hfm) t
      _ ≤ _ := add_le_add_right (hSj j) _

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D
