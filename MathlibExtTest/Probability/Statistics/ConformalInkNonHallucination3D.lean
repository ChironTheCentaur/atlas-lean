/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Probability.Statistics.ConformalInkNonHallucination3D
import Mathlib.Algebra.Group.Action.End

/-!
# Tests for `ConformalInkNonHallucination3D`: axiom guards and non-vacuity checks

Confirms that all main exports of `ConformalInkNonHallucination3D` depend only on the standard
axioms `[propext, Classical.choice, Quot.sound]`, and checks concrete non-vacuity on finite
probability spaces and stratified `Bool × Bool` patches under `Equiv.Perm Bool`.
-/

set_option autoImplicit false

namespace MathlibExtTest.Probability.Statistics.ConformalInkNonHallucination3D

open MeasureTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Probability.Statistics.ConformalInkNonHallucination3D
open MathlibExt.Probability.TotalVariationDistance

private theorem touch {P : Prop} (_ : P) : True := trivial

/-! ### Concrete non-vacuity checks -/

/-- Non-vacuity: Markov Type-I bound applies concretely to the constant `1` e-value on `Bool`. -/
example :
    (Measure.dirac true) {_b : Bool | 1 / (1 / 2 : ℝ) ≤ (1 : ℝ)} ≤ ENNReal.ofReal (1 / 2) :=
  measure_ge_inv_le_of_isEValue (isEValue_const_one (Measure.dirac true)) (by norm_num)

/-- Non-vacuity: convex merging applies concretely to two valid e-values on `Bool`. -/
example :
    IsEValue (Measure.dirac true)
      (fun _ : Bool => ∑ _j ∈ (Finset.univ : Finset (Fin 2)), (1 / 2 : ℝ) * 1) :=
  isEValue_convexComb (Finset.univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) (by simp) (fun _ _ => (1 : ℝ))
    (fun _ _ => isEValue_const_one (Measure.dirac true))

/-- Non-vacuity: arbitrary-dependence e-BH FDR bound applies concretely on `Fin 2`. -/
example :
    Integrable (fun _ : Bool => falseDiscoveryProportion (Finset.univ : Finset (Fin 2))
      (eBHRejections (1 / 4 : ℝ) fun _ : Fin 2 => (1 : ℝ))) (Measure.dirac true) ∧
    ∫ _ : Bool, falseDiscoveryProportion (Finset.univ : Finset (Fin 2))
      (eBHRejections (1 / 4 : ℝ) fun _ : Fin 2 => (1 : ℝ)) ∂(Measure.dirac true) ≤
      (1 / 4 : ℝ) * (Finset.univ : Finset (Fin 2)).card / 2 :=
  integral_fdp_eBH_le_card_div (by norm_num) (fun _ _ => (1 : ℝ)) Finset.univ
    (fun _ _ => isEValue_const_one (Measure.dirac true))
    (fun _ hi => absurd (Finset.mem_univ _) hi)

/-- Non-vacuity: bounded TV-shift rejection bound applies concretely between Dirac laws. -/
example :
    (Measure.dirac false) {_b : Bool | 1 / (1 / 2 : ℝ) ≤ (1 : ℝ)} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 + 1 * 1)) :=
  tv_shift_eValue_bound (Measure.dirac true) (Measure.dirac false)
    (isEValue_const_one (Measure.dirac true)) (B := 1) (Δ := 1) (α := 1 / 2)
    zero_le_one (fun _ => le_rfl) zero_le_one totalVariationDist_le_one (by norm_num)

/-- Non-vacuity: additive TV-shift bound applies concretely between Dirac laws. -/
example :
    (Measure.dirac false).real {_b : Bool | 1 / (1 / 2 : ℝ) ≤ (1 : ℝ)} ≤
      (1 / 2 : ℝ) + totalVariationDist (Measure.dirac true) (Measure.dirac false) :=
  measureReal_ge_inv_le_add_tv_of_isEValue (Measure.dirac true) (Measure.dirac false)
    (isEValue_const_one (Measure.dirac true)) (α := 1 / 2) (by norm_num)

/-- Concrete pure-context hallucinator depending only on `p.ctx`. -/
private def hallDetector (p : StratifiedPatch Bool Bool) : ℝ :=
  if p.ctx then 10 else 3

/-- Concrete subsurface ink detector depending on the local slab `p.loc`. -/
private def inkDetector (p : StratifiedPatch Bool Bool) : ℝ :=
  if p.loc then 5 else 0

private theorem isPureContextHallucinator_hallDetector :
    IsPureContextHallucinator hallDetector :=
  ⟨fun c => if c then 10 else 3, fun _ => rfl⟩

private theorem perm_bool_true_eq_false {σ : Equiv.Perm Bool} (hσ : σ ≠ 1) :
    σ true = false := by
  cases h : σ true with
  | false => rfl
  | true =>
    exfalso
    apply hσ
    ext b
    cases b with
    | true => exact h
    | false =>
      cases hf : σ false with
      | false => rfl
      | true =>
        have hinj : (false : Bool) = true := σ.injective (hf.trans h.symm)
        cases hinj

/-- Non-vacuity: pure-context hallucinator collapses to `E ≡ 1` identically. -/
example : orbitPermEValue (Equiv.Perm Bool) hallDetector ⟨true, true⟩ = 1 :=
  pureContextHallucinator_orbitPermEValue_eq_one isPureContextHallucinator_hallDetector
    ⟨true, true⟩

/-- Non-vacuity: pure-context hallucinator has exact zero false-discovery probability. -/
example :
    (Measure.dirac (⟨true, true⟩ : StratifiedPatch Bool Bool))
      {p | 1 / (1 / 2 : ℝ) ≤ orbitPermEValue (Equiv.Perm Bool) hallDetector p} = 0 :=
  pureContextHallucinator_zero_false_discovery _ isPureContextHallucinator_hallDetector
    ⟨by norm_num, by norm_num⟩

/-- Non-vacuity: pure-context hallucinators produce an empty e-BH rejection set. -/
example :
    eBHRejections (1 / 2 : ℝ)
      (fun _ : Fin 2 => orbitPermEValue (Equiv.Perm Bool) hallDetector ⟨true, true⟩) = ∅ :=
  pureContextHallucinator_eBH_empty (G := fun _ : Fin 2 => Equiv.Perm Bool)
    (T := fun _ => hallDetector) (fun _ => isPureContextHallucinator_hallDetector)
    (by norm_num) ⟨true, true⟩

/-- Non-vacuity: true local-slab ink signal strictly separates from the pure hallucinator. -/
example :
    orbitPermEValue (Equiv.Perm Bool) hallDetector ⟨true, true⟩ < 1 / (1 / 2 : ℝ) ∧
      1 / (1 / 2 : ℝ) ≤ orbitPermEValue (Equiv.Perm Bool) inkDetector ⟨true, true⟩ := by
  refine positive_signal_separation_witness (G := Equiv.Perm Bool)
    isPureContextHallucinator_hallDetector (p := ⟨true, true⟩)
    (by norm_num [inkDetector]) (fun σ hσ => ?_) ⟨by norm_num, by norm_num⟩ ?_
  · change (if σ true then (5 : ℝ) else 0) = 0
    rw [perm_bool_true_eq_false hσ]
    rfl
  · have hcard : Fintype.card (Equiv.Perm Bool) = 2 := by
      simp [Fintype.card_perm, Fintype.card_bool]
    rw [hcard]
    norm_num

/-! ### Consolidated axiom guard -/

/-- Combined axiom guard covering all main exports of `ConformalInkNonHallucination3D` in one
traversal. -/
public theorem all_exports_axiom_guard :
    (True ∧ True ∧ True) ∧
    (True ∧ True ∧ True ∧ True ∧ True) ∧
    (True ∧ True ∧ True ∧ True) ∧
    (True ∧ True ∧ True ∧ True ∧ True ∧ True) ∧
    (True ∧ True ∧ True ∧ True ∧ True ∧ True) ∧
    (True ∧ True ∧ True ∧ True ∧ True ∧ True) :=
  ⟨⟨touch @measure_ge_inv_le_of_isEValue.{0},
    touch @isEValue_const_one.{0},
    touch @isEValue_convexComb.{0, 0}⟩,
   ⟨touch @sum_orbitPermEValue_smul.{0, 0},
    touch @lintegral_orbitPermEValue_eq_one.{0, 0},
    touch @isEValue_orbitPermEValue.{0, 0},
    touch @lintegral_mcPermEValue_eq_one.{0, 0},
    touch @isEValue_mcPermEValue.{0, 0}⟩,
   ⟨touch @lintegral_splitConformalSoftRankEValue_eq_one.{0},
    touch @isEValue_splitConformalSoftRankEValue.{0},
    touch @integral_fdp_eBH_le_card_div.{0},
    touch @integral_fdp_eBH_orbitPerm_le.{0, 0}⟩,
   ⟨touch @isTestSupermartingale_scrollProductEProcess.{0},
    touch @isEProcess_scrollProductEProcess.{0},
    touch @crossScroll_product_eProcess_anytime_valid.{0},
    touch @crossScroll_product_eProcess_anytime_valid_real.{0},
    touch @crossScroll_product_confSeq_anytime_coverage.{0, 0},
    touch @crossScroll_product_eBH_stopped_fdr.{0}⟩,
   ⟨touch @measureReal_ge_inv_le_add_tv_of_isEValue.{0},
    touch @integral_le_add_mul_tv_of_bdd.{0},
    touch @isEValue_div_tvShift.{0},
    touch @tv_shift_eValue_bound.{0},
    touch @isEValue_importanceReweighted.{0},
    touch @isEValue_rnDeriv_reweighted.{0}⟩,
   ⟨touch @isEValue_stratifiedLocalSlab.{0, 0, 0},
    touch @pureContextHallucinator_orbitPermEValue_eq_one.{0, 0, 0},
    touch @pureContextHallucinator_zero_false_discovery.{0, 0, 0},
    touch @pureContextHallucinator_eBH_empty.{0, 0, 0},
    touch @orbitPermEValue_eq_card_of_unique_spike.{0, 0},
    touch @positive_signal_separation_witness.{0, 0, 0}⟩⟩

/--
info: 'MathlibExtTest.Probability.Statistics.ConformalInkNonHallucination3D.all_exports_axiom_guard'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_exports_axiom_guard

end MathlibExtTest.Probability.Statistics.ConformalInkNonHallucination3D
