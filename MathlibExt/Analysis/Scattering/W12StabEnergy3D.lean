/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12LogRatioTest3D

/-!
# The energy identity and the truncation of `|a₁|² − |a₂|²` (SB5a)

CAL-STAB-ROUGH-W12-3D, rung SB5a (paper `PAPER_STABILITY.md` §4.7, Q9). The qualitative back end
`W12LogRatioTest3D.ae_eq_of_habPotHat_eq_W12` tests `q_{a₁} − q_{a₂}` against the Alessandrini test
`g = e^S d` (`S = f₁ + f₂`, `d = f₁ − f₂`, `fᵢ = ½ log γᵢ`, `aᵢ = ∇fᵢ`). This file makes the
identity behind it exact and splits off the non-`L²` part of the potential.

* `energy_identity`: `∫ e^S |a₁ − a₂|² = −(∫ w g − ∫ ⟨∇g, a₁ − a₂⟩)`, `w = |a₁|² − |a₂|²`,
  with all three integrals finite (`integrable_wSq_mul_testG`, `integrable_inner_testDG_dA`).
* `sq_norm_dA_integral_le`: `e^{-K} ‖a₁ − a₂‖₂² ≤ ∫ e^S |a₁ − a₂|²` (`|S| ≤ K`).
* The test: `abs_testG_le` (`|g| ≤ e^K K`), `norm_testDG_le` (`|∇g| ≤ e^K (K+1)(|a₁| + |a₂|)`),
  `testG_out`, `testDG_out` (both vanish off the ball), `hasWeakGrad_testG` (RC1's product rule).
* Truncation at height `λ`: `wLow λ w = 1_{|w| ≤ λ} w`, `wHigh λ w = 1_{|w| > λ} w`,
  `wLow_add_wHigh`, `abs_wLow_le`, `integral_sq_wLow_le` (`‖w_λ‖₂² ≤ λ ‖w‖₁`),
  `abs_integral_wHigh_mul_le` (`|∫ w^λ g| ≤ M ∫ |w^λ|` for `|g| ≤ M`).

Route (handoff `sb5/HANDOFF_SB5.md`, simpler than the paper's §4.7): no mollifier, no modulus of
`∇g`. The remaining pieces are in `W12StabEnergyFourier3D` (Plancherel split, SB5b) and
`W12StabEnergyBound3D` (assembly, SB5c).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabEnergy3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The test and its pieces -/

section Defs

/-- `a₁ − a₂ = ∇d`. -/
def dA (γ₁ : R3 → ℝ) (dγ₁ : R3 → R3) (γ₂ : R3 → ℝ) (dγ₂ : R3 → R3) (x : R3) : R3 :=
  habA γ₁ dγ₁ x - habA γ₂ dγ₂ x

/-- `w = |a₁|² − |a₂|² = ∇S · ∇d` (in `L¹` only). -/
def wSq (γ₁ : R3 → ℝ) (dγ₁ : R3 → R3) (γ₂ : R3 → ℝ) (dγ₂ : R3 → R3) (x : R3) : ℝ :=
  ‖habA γ₁ dγ₁ x‖ ^ 2 - ‖habA γ₂ dγ₂ x‖ ^ 2

/-- The Alessandrini test `g = e^S d`. -/
def testG (γ₁ γ₂ : R3 → ℝ) (x : R3) : ℝ := habG γ₁ γ₂ x * habH γ₁ γ₂ x

/-- Its weak gradient `∇g = e^S (d (a₁ + a₂) + (a₁ − a₂))`. -/
def testDG (γ₁ : R3 → ℝ) (dγ₁ : R3 → R3) (γ₂ : R3 → ℝ) (dγ₂ : R3 → R3) (x : R3) : R3 :=
  habG γ₁ γ₂ x • (habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
    (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))

/-- The bound `K = K₁ + K₂` on `|S|` and `|d|`. -/
def energyK (c₁ C₁ c₂ C₂ : ℝ) : ℝ := habK c₁ C₁ + habK c₂ C₂

theorem energyK_nonneg (c₁ C₁ c₂ C₂ : ℝ) : 0 ≤ energyK c₁ C₁ c₂ C₂ :=
  add_nonneg (habK_nonneg _ _) (habK_nonneg _ _)

end Defs

section Test

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
  (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R) (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)

include hγ₁ hγ₂

theorem abs_S_le (x : R3) : |habF γ₁ x + habF γ₂ x| ≤ energyK c₁ C₁ c₂ C₂ :=
  (abs_add_le _ _).trans (add_le_add (hγ₁.abs_habF_le x) (hγ₂.abs_habF_le x))

theorem abs_habH_le (x : R3) : |habH γ₁ γ₂ x| ≤ energyK c₁ C₁ c₂ C₂ :=
  (abs_sub _ _).trans (add_le_add (hγ₁.abs_habF_le x) (hγ₂.abs_habF_le x))

theorem habG_le (x : R3) : habG γ₁ γ₂ x ≤ Real.exp (energyK c₁ C₁ c₂ C₂) :=
  Real.exp_le_exp.2 (abs_le.1 (abs_S_le hγ₁ hγ₂ x)).2

theorem exp_neg_le_habG (x : R3) : Real.exp (-energyK c₁ C₁ c₂ C₂) ≤ habG γ₁ γ₂ x :=
  Real.exp_le_exp.2 (abs_le.1 (abs_S_le hγ₁ hγ₂ x)).1

theorem measurable_habG : Measurable (habG γ₁ γ₂) :=
  Real.measurable_exp.comp (hγ₁.measurable_habF.add hγ₂.measurable_habF)

theorem measurable_habH : Measurable (habH γ₁ γ₂) :=
  hγ₁.measurable_habF.sub hγ₂.measurable_habF

theorem measurable_testG : Measurable (testG γ₁ γ₂) :=
  (measurable_habG hγ₁ hγ₂).mul (measurable_habH hγ₁ hγ₂)

theorem measurable_dA : Measurable (dA γ₁ dγ₁ γ₂ dγ₂) :=
  hγ₁.measurable_habA.sub hγ₂.measurable_habA

theorem measurable_wSq : Measurable (wSq γ₁ dγ₁ γ₂ dγ₂) :=
  (hγ₁.measurable_habA.norm.pow_const 2).sub (hγ₂.measurable_habA.norm.pow_const 2)

theorem measurable_testDG : Measurable (testDG γ₁ dγ₁ γ₂ dγ₂) :=
  (measurable_habG hγ₁ hγ₂).smul (((measurable_habH hγ₁ hγ₂).smul
    (hγ₁.measurable_habA.add hγ₂.measurable_habA)).add (measurable_dA hγ₁ hγ₂))

/-- `|g| ≤ e^K K`. -/
theorem abs_testG_le (x : R3) :
    |testG γ₁ γ₂ x| ≤ Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂ := by
  rw [testG, abs_mul, abs_of_pos (show 0 < habG γ₁ γ₂ x from Real.exp_pos _)]
  exact mul_le_mul (habG_le hγ₁ hγ₂ x) (abs_habH_le hγ₁ hγ₂ x) (abs_nonneg _) (Real.exp_pos _).le

theorem testG_out (x : R3) (hx : R < ‖x‖) : testG γ₁ γ₂ x = 0 := by
  simp [testG, habH, hγ₁.habF_out x hx, hγ₂.habF_out x hx]

theorem dA_out (x : R3) (hx : R < ‖x‖) : dA γ₁ dγ₁ γ₂ dγ₂ x = 0 := by
  simp [dA, hγ₁.habA_out x hx, hγ₂.habA_out x hx]

theorem testDG_out (x : R3) (hx : R < ‖x‖) : testDG γ₁ dγ₁ γ₂ dγ₂ x = 0 := by
  simp [testDG, hγ₁.habA_out x hx, hγ₂.habA_out x hx]

/-- `|∇g| ≤ e^K (K + 1)(|a₁| + |a₂|)`. -/
theorem norm_testDG_le (x : R3) :
    ‖testDG γ₁ dγ₁ γ₂ dγ₂ x‖ ≤ Real.exp (energyK c₁ C₁ c₂ C₂) * (energyK c₁ C₁ c₂ C₂ + 1) *
      (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖) := by
  set K := energyK c₁ C₁ c₂ C₂
  have hh := abs_habH_le hγ₁ hγ₂ x
  have n1 : ‖habA γ₁ dγ₁ x + habA γ₂ dγ₂ x‖ ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ :=
    norm_add_le _ _
  have n2 : ‖habA γ₁ dγ₁ x - habA γ₂ dγ₂ x‖ ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ :=
    norm_sub_le _ _
  have n3 : ‖habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
      (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x)‖ ≤ (K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg (habH γ₁ γ₂ x), norm_nonneg (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x)]
  rw [testDG, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < habG γ₁ γ₂ x from Real.exp_pos _)]
  calc habG γ₁ γ₂ x * ‖habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
        (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x)‖
      ≤ Real.exp K * ((K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖)) :=
        mul_le_mul (habG_le hγ₁ hγ₂ x) n3 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp K * (K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖) := by ring

theorem memLp_dA : MemLp (dA γ₁ dγ₁ γ₂ dγ₂) 2 volume :=
  (hγ₁.memLp_habA (p := 2) (by norm_num)).sub (hγ₂.memLp_habA (p := 2) (by norm_num))

theorem integrable_dA : Integrable (dA γ₁ dγ₁ γ₂ dγ₂) volume :=
  hγ₁.integrable_habA.sub hγ₂.integrable_habA

theorem memLp_testDG : MemLp (testDG γ₁ dγ₁ γ₂ dγ₂) 2 volume :=
  ((hγ₁.memLp_habA (p := 2) (by norm_num)).norm.add
      (hγ₂.memLp_habA (p := 2) (by norm_num)).norm).of_le_mul
    (c := Real.exp (energyK c₁ C₁ c₂ C₂) * (energyK c₁ C₁ c₂ C₂ + 1))
    (measurable_testDG hγ₁ hγ₂).aestronglyMeasurable (Eventually.of_forall fun x => by
      have h := norm_testDG_le hγ₁ hγ₂ x
      have hs : 0 ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ := by positivity
      rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hs]
      exact h)

theorem integrable_testDG : Integrable (testDG γ₁ dγ₁ γ₂ dγ₂) volume :=
  ((hγ₁.integrable_habA.norm.add hγ₂.integrable_habA.norm).const_mul
    (Real.exp (energyK c₁ C₁ c₂ C₂) * (energyK c₁ C₁ c₂ C₂ + 1))).mono'
    (measurable_testDG hγ₁ hγ₂).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_testDG_le hγ₁ hγ₂ x)

theorem memLp_testG (p : ℝ≥0∞) : MemLp (testG γ₁ γ₂) p volume :=
  memLp_of_bound_out (testG_out hγ₁ hγ₂) (measurable_testG hγ₁ hγ₂).aestronglyMeasurable
    (fun x => by rw [Real.norm_eq_abs]; exact abs_testG_le hγ₁ hγ₂ x) p

theorem integrable_testG : Integrable (testG γ₁ γ₂) volume :=
  memLp_one_iff_integrable.1 (memLp_testG hγ₁ hγ₂ 1)

/-- RC1's weak product rule for the test. -/
theorem hasWeakGrad_testG : HasWeakGrad (testG γ₁ γ₂) (testDG γ₁ dγ₁ γ₂ dγ₂) :=
  hasWeakGrad_habW12 hγ₁ hγ₂

theorem integrable_wSq : Integrable (wSq γ₁ dγ₁ γ₂ dγ₂) volume :=
  hγ₁.integrable_norm_habA_sq.sub hγ₂.integrable_norm_habA_sq

theorem integrable_wSq_mul_testG :
    Integrable (fun x => wSq γ₁ dγ₁ γ₂ dγ₂ x * testG γ₁ γ₂ x) volume := by
  refine ((integrable_wSq hγ₁ hγ₂).norm.mul_const
    (Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂)).mono'
    ((measurable_wSq hγ₁ hγ₂).mul (measurable_testG hγ₁ hγ₂)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (testG γ₁ γ₂ x)]
  exact mul_le_mul_of_nonneg_left (abs_testG_le hγ₁ hγ₂ x) (norm_nonneg _)

theorem integrable_inner_testDG_dA :
    Integrable (fun x => inner ℝ (testDG γ₁ dγ₁ γ₂ dγ₂ x) (dA γ₁ dγ₁ γ₂ dγ₂ x)) volume :=
  (HabermanBrownProduct3D.integrable_mul_of_memLp_two (memLp_testDG hγ₁ hγ₂).norm (memLp_dA hγ₁ hγ₂).norm).mono'
    (Measurable.inner (measurable_testDG hγ₁ hγ₂) (measurable_dA hγ₁ hγ₂)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

omit hγ₁ hγ₂ in
/-- Pointwise: `w g − ⟨∇g, a₁ − a₂⟩ = −e^S |a₁ − a₂|²`. -/
theorem wSq_mul_testG_sub_inner (x : R3) :
    wSq γ₁ dγ₁ γ₂ dγ₂ x * testG γ₁ γ₂ x -
      inner ℝ (testDG γ₁ dγ₁ γ₂ dγ₂ x) (dA γ₁ dγ₁ γ₂ dγ₂ x) =
      -(habG γ₁ γ₂ x * ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) := by
  rw [dA, ← alessandrini_pointwise (habA γ₁ dγ₁ x) (habA γ₂ dγ₂ x) (habG γ₁ γ₂ x)
    (habH γ₁ γ₂ x), wSq, testG, testDG, inner_sub_right]
  ring

/-- **Energy identity (SB5a, paper (Q9), exact).** With `g = e^S d`:
`∫ e^S |a₁ − a₂|² = −(∫ (|a₁|² − |a₂|²) g − ∫ ⟨∇g, a₁ − a₂⟩)`. -/
theorem energy_identity :
    ∫ x, habG γ₁ γ₂ x * ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 =
      -((∫ x, wSq γ₁ dγ₁ γ₂ dγ₂ x * testG γ₁ γ₂ x) -
        ∫ x, inner ℝ (testDG γ₁ dγ₁ γ₂ dγ₂ x) (dA γ₁ dγ₁ γ₂ dγ₂ x)) := by
  rw [← integral_sub (integrable_wSq_mul_testG hγ₁ hγ₂) (integrable_inner_testDG_dA hγ₁ hγ₂),
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [wSq_mul_testG_sub_inner x, neg_neg]

theorem integrable_habG_mul_sq_dA :
    Integrable (fun x => habG γ₁ γ₂ x * ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) volume := by
  have := ((integrable_wSq_mul_testG hγ₁ hγ₂).sub (integrable_inner_testDG_dA hγ₁ hγ₂)).neg
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.neg_apply, Pi.sub_apply, wSq_mul_testG_sub_inner x, neg_neg]

/-- `e^{-K} ‖a₁ − a₂‖₂² ≤ ∫ e^S |a₁ − a₂|²`. -/
theorem sq_norm_dA_integral_le :
    Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 ≤
      ∫ x, habG γ₁ γ₂ x * ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
    (integrable_habG_mul_sq_dA hγ₁ hγ₂) (Eventually.of_forall fun x => ?_)
  exact mul_le_mul_of_nonneg_right (exp_neg_le_habG hγ₁ hγ₂ x) (sq_nonneg _)

/-- **SB5a headline.** `e^{-K} ‖a₁ − a₂‖₂² ≤ ∫ ⟨∇g, a₁ − a₂⟩ − ∫ (|a₁|² − |a₂|²) g`. -/
theorem sq_norm_dA_le_pairing :
    Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 ≤
      (∫ x, inner ℝ (testDG γ₁ dγ₁ γ₂ dγ₂ x) (dA γ₁ dγ₁ γ₂ dγ₂ x)) -
        ∫ x, wSq γ₁ dγ₁ γ₂ dγ₂ x * testG γ₁ γ₂ x := by
  have h := sq_norm_dA_integral_le hγ₁ hγ₂
  rw [energy_identity hγ₁ hγ₂, neg_sub] at h
  exact h

end Test

/-! ## Truncation of `w` at height `λ` -/

section Trunc

variable {w : R3 → ℝ} {lam : ℝ}

/-- `w_λ = 1_{|w| ≤ λ} w`. -/
def wLow (lam : ℝ) (w : R3 → ℝ) : R3 → ℝ := {x | |w x| ≤ lam}.indicator w

/-- `w^λ = 1_{|w| > λ} w`. -/
def wHigh (lam : ℝ) (w : R3 → ℝ) : R3 → ℝ := {x | lam < |w x|}.indicator w

theorem wLow_add_wHigh (lam : ℝ) (w : R3 → ℝ) (x : R3) : wLow lam w x + wHigh lam w x = w x := by
  by_cases h : |w x| ≤ lam
  · have h' : ¬ lam < |w x| := not_lt.2 h
    simp [wLow, wHigh, indicator, h, h']
  · have h' : lam < |w x| := lt_of_not_ge h
    simp [wLow, wHigh, indicator, h, h']

theorem abs_wLow_le (hlam : 0 ≤ lam) (x : R3) : |wLow lam w x| ≤ lam := by
  by_cases h : |w x| ≤ lam
  · simp [wLow, indicator, h]
  · simp [wLow, indicator, h, hlam]

theorem abs_wLow_le_abs (x : R3) : |wLow lam w x| ≤ |w x| := by
  by_cases h : |w x| ≤ lam
  · simp [wLow, indicator, h]
  · simp [wLow, indicator, h]

theorem abs_wHigh_le_abs (x : R3) : |wHigh lam w x| ≤ |w x| := by
  by_cases h : lam < |w x|
  · simp [wHigh, indicator, h]
  · simp [wHigh, indicator, h]

theorem measurable_wLow (hw : Measurable w) : Measurable (wLow lam w) :=
  hw.indicator (measurableSet_le (_root_.continuous_abs.measurable.comp hw) measurable_const)

theorem measurable_wHigh (hw : Measurable w) : Measurable (wHigh lam w) :=
  hw.indicator (measurableSet_lt measurable_const (_root_.continuous_abs.measurable.comp hw))

theorem integrable_wLow (hw : Measurable w) (hi : Integrable w) : Integrable (wLow lam w) :=
  hi.norm.mono' (measurable_wLow hw).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_wLow_le_abs x)

theorem integrable_wHigh (hw : Measurable w) (hi : Integrable w) : Integrable (wHigh lam w) :=
  hi.norm.mono' (measurable_wHigh hw).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_wHigh_le_abs x)

/-- `w_λ² ≤ λ |w|`. -/
theorem sq_wLow_le (hlam : 0 ≤ lam) (x : R3) : wLow lam w x ^ 2 ≤ lam * |w x| := by
  rw [← sq_abs]
  calc |wLow lam w x| ^ 2 = |wLow lam w x| * |wLow lam w x| := sq _
    _ ≤ lam * |w x| :=
      mul_le_mul (abs_wLow_le hlam x) (abs_wLow_le_abs x) (abs_nonneg _) hlam

theorem memLp_wLow (hw : Measurable w) (hi : Integrable w) (hlam : 0 ≤ lam) :
    MemLp (wLow lam w) 2 volume := by
  refine (memLp_two_iff_integrable_sq (measurable_wLow hw).aestronglyMeasurable).2 ?_
  refine (hi.norm.const_mul lam).mono' ((measurable_wLow hw).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact sq_wLow_le hlam x

/-- `‖w_λ‖₂² ≤ λ ‖w‖₁`. -/
theorem integral_sq_wLow_le (hi : Integrable w) (hlam : 0 ≤ lam) :
    ∫ x, wLow lam w x ^ 2 ≤ lam * ∫ x, |w x| := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (hi.abs.const_mul lam) (Eventually.of_forall fun x => sq_wLow_le hlam x)

/-- `|∫ w^λ g| ≤ M ∫ |w^λ|` for `|g| ≤ M`. -/
theorem abs_integral_wHigh_mul_le (hw : Measurable w) (hi : Integrable w) {g : R3 → ℝ}
    {M : ℝ} (hgM : ∀ x, |g x| ≤ M) :
    |∫ x, wHigh lam w x * g x| ≤ M * ∫ x, |wHigh lam w x| := by
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _) ((integrable_wHigh hw hi).abs.const_mul M)
    (Eventually.of_forall fun x => ?_))
  dsimp only
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hgM x) (abs_nonneg _)

/-- `∫ w g = ∫ w_λ g + ∫ w^λ g`. -/
theorem integral_mul_eq_wLow_add_wHigh (hw : Measurable w) (hi : Integrable w) {g : R3 → ℝ}
    (hg : Measurable g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) :
    ∫ x, w x * g x = (∫ x, wLow lam w x * g x) + ∫ x, wHigh lam w x * g x := by
  have hb : ∀ {u : R3 → ℝ}, Measurable u → Integrable u → Integrable (fun x => u x * g x) :=
    fun {u} hu hui => (hui.norm.mul_const M).mono' (hu.mul hg).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs (g x)]
        exact mul_le_mul_of_nonneg_left (hgM x) (norm_nonneg _))
  rw [← integral_add (hb (measurable_wLow hw) (integrable_wLow hw hi))
    (hb (measurable_wHigh hw) (integrable_wHigh hw hi))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← add_mul, wLow_add_wHigh]

end Trunc

end MathlibExt.Analysis.Scattering.W12StabEnergy3D
