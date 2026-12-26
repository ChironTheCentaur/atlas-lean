/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D

/-!
# The represented Step 0 `q`-data of a pair, from `a2Rep`

For a pair `(P₁, P₂)` the `q`-datum of Step 0 is `stepZeroD0 P₁ P₂ = a2Sq P₁ P₂ + (g₀₁ − g₀₂)`
with `a2Sq P₁ P₂ = Σⱼ (A₁ⱼ² − A₂ⱼ²)`. `stepZeroRep_a2` trades `a2Sq` for the data of the `A²`
representation (`a2Rep`): `repD0 = a2RepD0 (a2Sq) + (g₀₁ − g₀₂)`,
`repD j = (g₁ⱼ − g₂ⱼ) + a2RepD j (a2Sq)`. These satisfy `StepZeroRep`, and their `W^{t,3}` norms are
bounded by `C ‖a2Sq‖_{L^r}` plus the norms of the `g`-differences, with `C` chosen before the
pair. This discharges the represented-data inputs of `habStep2Bound_rate_rep` (the three pairs are
`(P₁, P₂)`, `(conjPot P₁, zeroPot)` and `(conjPot P₂.negA, zeroPot)`), given `A ∈ L^{2r}` with
`A` vanishing off `closedBall 0 (1/2)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D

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

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The `A²` part of the Step 0 `q`-datum: `Σⱼ (A₁ⱼ² − A₂ⱼ²)`. -/
def a2Sq (P₁ P₂ : MagPot) (x : R3) : ℂ := ∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2)

/-- The represented scalar `q`-datum: `a2RepD0 (a2Sq) + (g₀₁ − g₀₂)`. -/
def repD0 (P₁ P₂ : MagPot) (x : R3) : ℂ := a2RepD0 (a2Sq P₁ P₂) x + (P₁.g0 x - P₂.g0 x)

/-- The represented vector `q`-data: `(g₁ⱼ − g₂ⱼ) + a2RepD j (a2Sq)`. -/
def repD (P₁ P₂ : MagPot) (j : Fin 3) (x : R3) : ℂ :=
  (P₁.g j x - P₂.g j x) + a2RepD j (a2Sq P₁ P₂) x

theorem stepZeroD0_eq (P₁ P₂ : MagPot) (x : R3) :
    stepZeroD0 P₁ P₂ x = a2Sq P₁ P₂ x + (P₁.g0 x - P₂.g0 x) := rfl

theorem measurable_a2RepD0 {f : R3 → ℂ} (hf : Measurable f) : Measurable (a2RepD0 f) := by
  have h : ∀ j : Fin 3, Measurable fun x => pd j a2Chi x * newtConv j f x := fun j =>
    (contDiff_pd_a2Chi j).continuous.measurable.mul (stronglyMeasurable_newtConv j hf).measurable
  exact (Finset.measurable_sum Finset.univ fun j _ => h j).neg

theorem measurable_a2RepD (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) :
    Measurable (a2RepD j f) :=
  contDiff_a2Chi.continuous.measurable.mul (stronglyMeasurable_newtConv j hf).measurable

theorem measurable_a2Sq {P₁ P₂ : MagPot} (h₁ : ∀ j, Measurable (P₁.A j))
    (h₂ : ∀ j, Measurable (P₂.A j)) : Measurable (a2Sq P₁ P₂) :=
  Finset.measurable_sum Finset.univ fun j _ =>
    ((Complex.measurable_ofReal.comp (h₁ j)).pow_const 2).sub
      ((Complex.measurable_ofReal.comp (h₂ j)).pow_const 2)

theorem memLp_sq {a : R3 → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : MemLp a (ENNReal.ofReal (2 * r)) volume) :
    MemLp (fun x => a x ^ 2) (ENNReal.ofReal r) volume := by
  haveI : ENNReal.HolderTriple (ENNReal.ofReal (2 * r)) (ENNReal.ofReal (2 * r))
      (ENNReal.ofReal r) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hr,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring⟩
  simpa only [sq] using ha.fun_mul ha

theorem memLp_a2Sq {P₁ P₂ : MagPot} {r : ℝ} (hr : 0 < r)
    (h₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume)
    (h₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume) :
    MemLp (a2Sq P₁ P₂) (ENNReal.ofReal r) volume :=
  memLp_finsetSum Finset.univ fun j _ => (memLp_sq hr (h₁ j)).sub (memLp_sq hr (h₂ j))

theorem a2Sq_far {P₁ P₂ : MagPot} (h₁ : ∀ j x, 1 / 2 < ‖x‖ → P₁.A j x = 0)
    (h₂ : ∀ j x, 1 / 2 < ‖x‖ → P₂.A j x = 0) :
    ∀ x, x ∉ closedBall (0 : R3) (1 / 2) → a2Sq P₁ P₂ x = 0 := by
  intro x hx
  have hx' : 1 / 2 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hx
  simp [a2Sq, h₁ _ x hx', h₂ _ x hx']

theorem one_le_three_halves : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num

theorem integrable_a2Sq {P₁ P₂ : MagPot} {R₁ R₂ : ℝ} (hP₁ : MagCoeff P₁ R₁)
    (hP₂ : MagCoeff P₂ R₂) : Integrable (a2Sq P₁ P₂) :=
  integrable_finsetSum Finset.univ fun j _ =>
    (memLp_one_iff_integrable.1 (hP₁.memLp_A2 one_le_three_halves j)).sub
      (memLp_one_iff_integrable.1 (hP₂.memLp_A2 one_le_three_halves j))

/-- **The represented Step 0 data of a pair.** For `3/2 < r < 3` and `0 < t < 2 − 3/r` there is
`C ≠ ⊤` such that for every pair whose `a2Sq` is measurable, in `L^r`, integrable and vanishes off
`closedBall 0 (1/2)`, and whose `g`-differences are integrable and measurable, `(repD0, repD)`
represent the Step 0 data, with `‖repD0‖_{W^{t,3}} ≤ C ‖a2Sq‖_r + ‖g₀₁ − g₀₂‖_{W^{t,3}}` and
`‖repD j‖_{W^{t,3}} ≤ ‖g₁ⱼ − g₂ⱼ‖_{W^{t,3}} + C ‖a2Sq‖_r`. -/
theorem stepZeroRep_a2 {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t)
    (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {P₁ P₂ : MagPot}, Measurable (a2Sq P₁ P₂) →
      MemLp (a2Sq P₁ P₂) (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) (1 / 2) → a2Sq P₁ P₂ x = 0) →
      Integrable (a2Sq P₁ P₂) → Integrable (fun x => P₁.g0 x - P₂.g0 x) →
      (∀ j, Integrable (fun x => P₁.g j x - P₂.g j x)) →
      Measurable (fun x => P₁.g0 x - P₂.g0 x) →
      (∀ j, Measurable (fun x => P₁.g j x - P₂.g j x)) →
      StepZeroRep P₁ P₂ (repD0 P₁ P₂) (repD P₁ P₂) ∧
      slobNorm t (repD0 P₁ P₂) ≤ C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume +
        slobNorm t (fun x => P₁.g0 x - P₂.g0 x) ∧
      ∀ j, slobNorm t (repD P₁ P₂ j) ≤ slobNorm t (fun x => P₁.g j x - P₂.g j x) +
        C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := by
  obtain ⟨C, hC, h⟩ := a2Rep hr hr3 ht htr
  refine ⟨C, hC, fun {P₁ P₂} hfm hfr hf0 hfi hh0 hg hh0m hgm => ?_⟩
  obtain ⟨hid, ⟨hD0i, _, hDi⟩, _, hsl⟩ := h _ hfm hfr hf0
  have hS : slobNorm t (a2RepD0 (a2Sq P₁ P₂)) ≤
      C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := le_self_add.trans hsl
  have hSj : ∀ j, slobNorm t (a2RepD j (a2Sq P₁ P₂)) ≤
      C * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume := fun j =>
    ((Finset.single_le_sum (f := fun i => slobNorm t (a2RepD i (a2Sq P₁ P₂)))
      (fun i _ => zero_le) (Finset.mem_univ j)).trans le_add_self).trans hsl
  refine ⟨⟨hD0i.add hh0, fun j => (hg j).add (hDi j).1, fun u v => ?_⟩, ?_, fun j => ?_⟩
  · exact u2Pair_a2Rep hfi hh0 hD0i hg (fun j => (hDi j).1) hid u v
  · calc slobNorm t (repD0 P₁ P₂)
        = slobNorm t (fun x => a2RepD0 (a2Sq P₁ P₂) x + (P₁.g0 x - P₂.g0 x)) := rfl
      _ ≤ _ := slobNorm_add_le' (measurable_a2RepD0 hfm) hh0m t
      _ ≤ _ := add_le_add_left hS _
  · calc slobNorm t (repD P₁ P₂ j)
        = slobNorm t (fun x => (P₁.g j x - P₂.g j x) + a2RepD j (a2Sq P₁ P₂) x) := rfl
      _ ≤ _ := slobNorm_add_le' (hgm j) (measurable_a2RepD j hfm) t
      _ ≤ _ := add_le_add_right (hSj j) _

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
