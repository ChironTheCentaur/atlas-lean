/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Flows preserving a measure with a positive finite density

`InvariantFlow M` bundles a measurable flow `Φ` on a measure space `M` (group law in time) with a
density `ρ` (measurable, `0 < ρ < ∞` everywhere) whose measure `μ = ρ · volume` every time map
`Φ t` preserves (Liouville). It is the shared structure of the tensor-rigidity rungs that change
variables along the curves of a family: rung 5c-I (`CurveTransformL2F3D`, the ray transform is
bounded on `L2F`) and rung 4d0 (`TrueKernelFlow3D.FlowCurveFamily`, whose flow fields carry the
same names).

* `InvariantFlow.Φ_neg_Φ`: `Φ (-t) ∘ Φ t = id`.
* `InvariantFlow.lintegral_comp_div`: for measurable `w, G ≥ 0`,
  `∫ w(m) G(Φ_t m) dm = ∫ ρ(n) · (w/ρ)(Φ_{-t} n) · G(n) dn` (Lebesgue measure on both sides).

The positivity of `ρ` matters: with `ρ = 0` every map preserves `μ = 0`.

No mathematical novelty is claimed; this is bookkeeping for the method of P. Stefanov,
G. Uhlmann, A. Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathlibExt.Analysis.Scattering

/-- A measurable flow on `M` preserving `ρ · volume`, with `ρ` measurable, positive and finite. -/
structure InvariantFlow (M : Type*) [MeasureSpace M] where
  /-- The flow. -/
  Φ : ℝ → M → M
  /-- `Φ_0` is the identity. -/
  Φ_zero : ∀ m, Φ 0 m = m
  /-- `Φ` is a flow. -/
  Φ_add : ∀ s t m, Φ s (Φ t m) = Φ (t + s) m
  /-- `Φ` is jointly measurable. -/
  measurable_Φ : Measurable fun p : ℝ × M => Φ p.1 p.2
  /-- The invariant density. -/
  ρ : M → ENNReal
  /-- The density is measurable. -/
  measurable_ρ : Measurable ρ
  /-- The density is positive (so `ρ = 0`, which every map preserves, is excluded). -/
  ρ_pos : ∀ m, 0 < ρ m
  /-- The density is finite. -/
  ρ_lt_top : ∀ m, ρ m < ⊤
  /-- Liouville: every `Φ_t` preserves `ρ · volume`. -/
  liouville : ∀ t, MeasurePreserving (Φ t) ((volume : Measure M).withDensity ρ)
    ((volume : Measure M).withDensity ρ)

namespace InvariantFlow

variable {M : Type*} [MeasureSpace M] (fl : InvariantFlow M)

/-- The invariant measure `ρ · volume`. -/
abbrev μ : Measure M := (volume : Measure M).withDensity fl.ρ

/-- Going back along the flow undoes it. -/
theorem Φ_neg_Φ (t : ℝ) (m : M) : fl.Φ (-t) (fl.Φ t m) = m := by
  rw [fl.Φ_add, add_neg_cancel, fl.Φ_zero]

/-- Going forward undoes going back. -/
theorem Φ_Φ_neg (t : ℝ) (m : M) : fl.Φ t (fl.Φ (-t) m) = m := by
  rw [fl.Φ_add, neg_add_cancel, fl.Φ_zero]

/-- The density never vanishes: an `InvariantFlow` with `ρ = 0` (where every map would preserve
`μ = 0`) cannot be built. -/
theorem ρ_ne_zero (m : M) : fl.ρ m ≠ 0 := (fl.ρ_pos m).ne'

theorem measurable_Φ_apply (t : ℝ) : Measurable (fl.Φ t) :=
  fl.measurable_Φ.comp (measurable_const.prodMk measurable_id)

/-- **Change of variables along the flow, Lebesgue form.** For measurable `w, G ≥ 0` and any
time `t`, `∫ w(m) G(Φ_t m) dm = ∫ ρ(n) · (w / ρ)(Φ_{-t} n) · G(n) dn`. -/
theorem lintegral_comp_div {w G : M → ENNReal} (hw : Measurable w) (hG : Measurable G) (t : ℝ) :
    ∫⁻ m, w m * G (fl.Φ t m) =
      ∫⁻ n, fl.ρ n * (w (fl.Φ (-t) n) / fl.ρ (fl.Φ (-t) n) * G n) := by
  set f : M → ENNReal := fun n => w (fl.Φ (-t) n) / fl.ρ (fl.Φ (-t) n) * G n with hf
  have hfm : Measurable f :=
    ((hw.comp (fl.measurable_Φ_apply _)).div
      (fl.measurable_ρ.comp (fl.measurable_Φ_apply _))).mul hG
  have hc := lintegral_withDensity_eq_lintegral_mul (volume : Measure M) fl.measurable_ρ
    (hfm.comp (fl.measurable_Φ_apply t))
  have h1 : ∫⁻ m, w m * G (fl.Φ t m) = ∫⁻ m, f (fl.Φ t m) ∂fl.μ := by
    rw [show (fun m => f (fl.Φ t m)) = f ∘ fl.Φ t from rfl, hc]
    refine lintegral_congr fun m => ?_
    simp only [Pi.mul_apply, Function.comp_apply, hf, fl.Φ_neg_Φ]
    rw [← mul_assoc, ENNReal.mul_div_cancel (fl.ρ_pos m).ne' (fl.ρ_lt_top m).ne]
  rw [h1, (fl.liouville t).lintegral_comp hfm,
    lintegral_withDensity_eq_lintegral_mul _ fl.measurable_ρ hfm]
  rfl

end InvariantFlow

end MathlibExt.Analysis.Scattering
