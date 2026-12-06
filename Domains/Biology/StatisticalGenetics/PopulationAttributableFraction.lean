/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Levin's formula with a population-standardized risk ratio

There is a two-stratum model with positive stratum weights summing to one, exposure probabilities
strictly between zero and one, and exposed and unexposed risks in $(0, 1]$. The exposure
probabilities and the unexposed risks both differ between strata. In this model, Levin's formula
using the population exposure prevalence and the risk ratio standardized to the total population
is $1/7$, while the causal population attributable fraction is $1/13$. Under consistency and
conditional exchangeability within strata, the stratum-specific risks give the corresponding
observed and counterfactual population risks. The example is about two population quantities,
not the bias of a statistical estimator.

## References

* Ahmad Khosravi, Maryam Nazemipour, Tomohiro Shinozaki, and Mohammad Ali Mansournia,
  *Population attributable fraction in textbooks: Time to revise*, Global Epidemiology 3 (2021),
  article 100062, equation (3) and the “Confounding adjustment” section. The two-stratum
  counterexample is derived, not an example from the article.
* M. L. Levin, *The occurrence of lung cancer in man*, Acta Unio Internationalis Contra Cancrum
  9(3) (1953), pp. 531–541, the original source of Levin's formula.
* K. J. Rothman, S. Greenland, and T. L. Lash (eds.), *Modern Epidemiology*, 3rd ed.,
  Lippincott Williams & Wilkins, 2008, cited by Khosravi et al. on confounding.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

variable {𝒵 : Type*} [Fintype 𝒵]

/-- Levin's formula `Pe (RR - 1) / (1 + Pe (RR - 1))`. It is meaningful when `1 + Pe (RR - 1) ≠ 0`,
which holds for `Pe ∈ [0, 1)` and `RR ≥ 0` or for `Pe ∈ [0, 1]` and `RR > 0`; a zero denominator
gives `0` by Lean's convention `x / 0 = 0`. -/
noncomputable def levin (Pe RR : ℝ) : ℝ :=
  Pe * (RR - 1) / (1 + Pe * (RR - 1))

/-- The exposure prevalence `Pe = ∑_z P(z) e(z)`. -/
def exposurePrevalence (pz e : 𝒵 → ℝ) : ℝ :=
  ∑ z, pz z * e z

/-- The observed risk `P(Y = 1) = ∑_z P(z) (e(z) r₁(z) + (1 - e(z)) r₀(z))`. -/
def observedRisk (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  ∑ z, pz z * (e z * r₁ z + (1 - e z) * r₀ z)

/-- The causal attributable fraction `1 - P(Y(0) = 1) / P(Y = 1)`, with
`P(Y(0) = 1) = ∑_z P(z) r₀(z)`: the net proportional change in population risk had the exposure been
absent (negative when the exposure is protective). It is meaningful when `P(Y = 1) > 0`; if
`P(Y = 1) = 0`, Lean's convention `x / 0 = 0` makes the quotient `0` and the value `1`. -/
noncomputable def causalPAF (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  1 - (∑ z, pz z * r₀ z) / observedRisk pz e r₀ r₁

/-- The risk ratio standardized to the total population, `∑_z P(z) r₁(z) / ∑_z P(z) r₀(z)`. It is
meaningful when `∑_z P(z) r₀(z) > 0`; a zero denominator gives `0` by Lean's convention `x / 0 = 0`.
-/
noncomputable def totalStandardizedRR (pz r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * r₁ z) / ∑ z, pz z * r₀ z

/-- **Levin's formula with an adjusted risk ratio can disagree with the PAF.** There is a
nondegenerate confounded finite strata model with two strata, `P(z) > 0`, `∑_z P(z) = 1`,
`0 < e(z) < 1`, strictly positive risks `0 < r₀(z), r₁(z) ≤ 1` (hence positive observed and
counterfactual risks), and confounding (`e 0 ≠ e 1` and `r₀ 0 ≠ r₀ 1`), in which Levin's formula
with `Pe` and the risk ratio standardized to the total population differs from the causal
attributable fraction (Khosravi et al. 2021). This is a counterexample: it shows that the two can
disagree in one confounded model, not that they disagree in every confounded model, and it is not
a statement about the bias of an estimator.

Source: Khosravi et al. (2021), who call Levin's formula "biased in the presence of confounding
even if the adjusted RR is used"; the counterexample is derived. -/
theorem exists_levin_totalRR_ne_causalPAF :
    ∃ pz e r₀ r₁ : Fin 2 → ℝ, (∀ z, 0 < pz z) ∧ ∑ z, pz z = 1 ∧ (∀ z, 0 < e z) ∧
      (∀ z, e z < 1) ∧ (∀ z, 0 < r₀ z) ∧ (∀ z, r₀ z ≤ 1) ∧ (∀ z, 0 < r₁ z) ∧ (∀ z, r₁ z ≤ 1) ∧
      e 0 ≠ e 1 ∧ r₀ 0 ≠ r₀ 1 ∧
      levin (exposurePrevalence pz e) (totalStandardizedRR pz r₀ r₁) ≠ causalPAF pz e r₀ r₁ := by
  let pz : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let e : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let r₀ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  let r₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hLevin : levin (exposurePrevalence pz e) (totalStandardizedRR pz r₀ r₁) = 1 / 7 := by
    norm_num [levin, exposurePrevalence, totalStandardizedRR, Fin.sum_univ_two, pz, e, r₀, r₁]
  have hPAF : causalPAF pz e r₀ r₁ = 1 / 13 := by
    norm_num [causalPAF, observedRisk, Fin.sum_univ_two, pz, e, r₀, r₁]
  refine ⟨pz, e, r₀, r₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    fin_cases z <;> norm_num [pz]
  · norm_num [Fin.sum_univ_two, pz]
  · intro z
    fin_cases z <;> norm_num [e]
  · intro z
    fin_cases z <;> norm_num [e]
  · intro z
    fin_cases z <;> norm_num [r₀]
  · intro z
    fin_cases z <;> norm_num [r₀]
  · intro z
    fin_cases z <;> norm_num [r₁]
  · intro z
    fin_cases z <;> norm_num [r₁]
  · norm_num [e]
  · norm_num [r₀]
  · rw [hLevin, hPAF]
    norm_num

/-- Miettinen's formula `Pc (RR - 1) / RR`. It is meaningful for `RR ≠ 0`; at `RR = 0`, Lean's
convention `x / 0 = 0` makes the value `0`. -/
noncomputable def miettinen (Pc RR : ℝ) : ℝ :=
  Pc * (RR - 1) / RR

/-- The risk among the exposed, `P(Y = 1 | E = 1) = ∑_z P(z) e(z) r₁(z) / Pe`. It is meaningful when
`Pe > 0`; if `Pe = 0`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def riskExposed (pz e r₁ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * e z * r₁ z) / exposurePrevalence pz e

/-- The risk among the unexposed, `P(Y = 1 | E = 0) = ∑_z P(z) (1 - e(z)) r₀(z) / (1 - Pe)`. It is
meaningful when `Pe < 1`; if `Pe = 1`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def riskUnexposed (pz e r₀ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * (1 - e z) * r₀ z) / (1 - exposurePrevalence pz e)

/-- The crude risk ratio `P(Y = 1 | E = 1) / P(Y = 1 | E = 0)`. It is meaningful when `0 < Pe < 1`
and the risk among the unexposed is positive; a zero denominator gives `0` by Lean's convention
`x / 0 = 0`. -/
noncomputable def crudeRR (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  riskExposed pz e r₁ / riskUnexposed pz e r₀

/-- The risk ratio standardized to the exposed, `∑_z P(z) e(z) r₁(z) / ∑_z P(z) e(z) r₀(z)`. It is
meaningful when `∑_z P(z) e(z) r₀(z) > 0`; a zero denominator gives `0` by Lean's convention
`x / 0 = 0`. -/
noncomputable def exposedStandardizedRR (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * e z * r₁ z) / ∑ z, pz z * e z * r₀ z

/-- The exposure prevalence among cases, `Pc = P(E = 1 | Y = 1) = ∑_z P(z) e(z) r₁(z) / P(Y = 1)`.
It is meaningful when `P(Y = 1) > 0`; if `P(Y = 1) = 0`, Lean's convention `x / 0 = 0` makes the
value `0`. -/
noncomputable def casePrevalence (pz e r₀ r₁ : 𝒵 → ℝ) : ℝ :=
  (∑ z, pz z * e z * r₁ z) / observedRisk pz e r₀ r₁

private lemma univ_nonempty_of_sum_eq_one (pz : 𝒵 → ℝ) (hsum : ∑ z, pz z = 1) :
    (Finset.univ : Finset 𝒵).Nonempty := by
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset 𝒵) with h | h
  · rw [h, Finset.sum_empty] at hsum
    exact absurd hsum zero_ne_one
  · exact h

private lemma exposurePrevalence_pos (pz e : 𝒵 → ℝ) (hpz : ∀ z, 0 < pz z)
    (hsum : ∑ z, pz z = 1) (he0 : ∀ z, 0 < e z) :
    0 < exposurePrevalence pz e :=
  Finset.sum_pos (fun z _ => mul_pos (hpz z) (he0 z)) (univ_nonempty_of_sum_eq_one pz hsum)

private lemma one_sub_exposurePrevalence_eq (pz e : 𝒵 → ℝ) (hsum : ∑ z, pz z = 1) :
    1 - exposurePrevalence pz e = ∑ z, pz z * (1 - e z) := by
  have h : 1 - exposurePrevalence pz e = (∑ z, pz z) - ∑ z, pz z * e z := by
    rw [hsum, exposurePrevalence]
  rw [h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

private lemma exposurePrevalence_lt_one (pz e : 𝒵 → ℝ) (hpz : ∀ z, 0 < pz z)
    (hsum : ∑ z, pz z = 1) (he1 : ∀ z, e z < 1) :
    exposurePrevalence pz e < 1 := by
  rw [← sub_pos, one_sub_exposurePrevalence_eq pz e hsum]
  exact Finset.sum_pos (fun z _ => mul_pos (hpz z) (sub_pos.mpr (he1 z)))
    (univ_nonempty_of_sum_eq_one pz hsum)

private lemma observedRisk_eq_add (pz e r₀ r₁ : 𝒵 → ℝ) :
    observedRisk pz e r₀ r₁ = (∑ z, pz z * e z * r₁ z) + ∑ z, pz z * (1 - e z) * r₀ z := by
  rw [observedRisk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

private lemma counterfactualRisk_eq_add (pz e r₀ : 𝒵 → ℝ) :
    ∑ z, pz z * r₀ z = (∑ z, pz z * e z * r₀ z) + ∑ z, pz z * (1 - e z) * r₀ z := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- **Levin's formula without confounding** (Levin 1953; Khosravi et al. 2021). In the finite
strata model, let `P(z) > 0` with `∑_z P(z) = 1`, `0 < e(z) < 1` and `0 ≤ r₀(z), r₁(z) ≤ 1`,
let the risk among the unexposed be positive, and assume no confounding: the mean of `r₀` among
the exposed equals its mean among the unexposed,
`∑_z P(z) e(z) r₀(z) / Pe = ∑_z P(z) (1 - e(z)) r₀(z) / (1 - Pe)`. Then Levin's formula with
`Pe` and the crude risk ratio equals the causal attributable fraction.

Source: Khosravi et al. (2021), on Levin's formula "assuming no confounding". -/
public theorem levin_crudeRR_eq_causalPAF (pz e r₀ r₁ : 𝒵 → ℝ) (hpz : ∀ z, 0 < pz z)
    (hsum : ∑ z, pz z = 1) (he0 : ∀ z, 0 < e z) (he1 : ∀ z, e z < 1) (hr₀ : ∀ z, 0 ≤ r₀ z)
    (hr₀' : ∀ z, r₀ z ≤ 1) (hr₁ : ∀ z, 0 ≤ r₁ z) (hr₁' : ∀ z, r₁ z ≤ 1)
    (hunexp : 0 < riskUnexposed pz e r₀)
    (hnoconf : (∑ z, pz z * e z * r₀ z) / exposurePrevalence pz e = riskUnexposed pz e r₀) :
    levin (exposurePrevalence pz e) (crudeRR pz e r₀ r₁) = causalPAF pz e r₀ r₁ := by
  have _ := hr₀
  have _ := hr₀'
  have _ := hr₁'
  set Pe := exposurePrevalence pz e
  set S₁ := ∑ z, pz z * e z * r₁ z
  set S₀ := ∑ z, pz z * (1 - e z) * r₀ z
  set E₀ := ∑ z, pz z * e z * r₀ z
  have hPe0 : 0 < Pe := exposurePrevalence_pos pz e hpz hsum he0
  have hPe1 : 0 < 1 - Pe := sub_pos.mpr (exposurePrevalence_lt_one pz e hpz hsum he1)
  have hS₁ : 0 ≤ S₁ :=
    Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hpz z).le (he0 z).le) (hr₁ z)
  have hS₀ : 0 < S₀ := (div_pos_iff_of_pos_right hPe1).mp hunexp
  have hobs : 0 < S₁ + S₀ := by linarith
  have hS₀div : 0 < S₀ / (1 - Pe) := div_pos hS₀ hPe1
  have hE₀ : E₀ = Pe * (S₀ / (1 - Pe)) :=
    ((div_eq_iff hPe0.ne').mp hnoconf).trans (mul_comm _ _)
  unfold levin crudeRR riskExposed riskUnexposed causalPAF
  rw [observedRisk_eq_add, counterfactualRisk_eq_add pz e r₀]
  change Pe * (S₁ / Pe / (S₀ / (1 - Pe)) - 1) / (1 + Pe * (S₁ / Pe / (S₀ / (1 - Pe)) - 1)) =
    1 - (E₀ + S₀) / (S₁ + S₀)
  rw [hE₀]
  have hden : 1 + Pe * (S₁ / Pe / (S₀ / (1 - Pe)) - 1) = (S₁ + S₀) * (1 - Pe) / S₀ := by
    field_simp [hPe0.ne', hPe1.ne', hS₀.ne', hS₀div.ne']
    ring
  rw [hden]
  field_simp [hPe0.ne', hPe1.ne', hS₀.ne', hobs.ne', hS₀div.ne']
  ring

/-- **Levin equals Miettinen for the crude risk ratio** (Miettinen 1974; Khosravi et al. 2021,
(4)–(5)). For real `Pe ∈ (0, 1)` and `RR > 0`, with `Pc = Pe RR / (Pe RR + 1 - Pe)`, Levin's
formula `levin Pe RR` equals Miettinen's formula `miettinen Pc RR`. In the finite strata model
with `P(z) > 0`, `∑_z P(z) = 1`, `0 < e(z) < 1`, `0 ≤ r₀(z), r₁(z) ≤ 1` and positive risks among
the exposed and among the unexposed, the exposure prevalence among cases satisfies
`Pc = Pe RR_c / (Pe RR_c + 1 - Pe)` for the crude risk ratio `RR_c`.

Source: Khosravi et al. (2021), (4) and (5). -/
public theorem levin_eq_miettinen :
    (∀ Pe RR : ℝ, 0 < Pe → Pe < 1 → 0 < RR →
      levin Pe RR = miettinen (Pe * RR / (Pe * RR + 1 - Pe)) RR) ∧
    ∀ pz e r₀ r₁ : 𝒵 → ℝ, (∀ z, 0 < pz z) → ∑ z, pz z = 1 → (∀ z, 0 < e z) → (∀ z, e z < 1) →
      (∀ z, 0 ≤ r₀ z) → (∀ z, r₀ z ≤ 1) → (∀ z, 0 ≤ r₁ z) → (∀ z, r₁ z ≤ 1) →
      0 < riskExposed pz e r₁ → 0 < riskUnexposed pz e r₀ →
      casePrevalence pz e r₀ r₁ =
        exposurePrevalence pz e * crudeRR pz e r₀ r₁ /
          (exposurePrevalence pz e * crudeRR pz e r₀ r₁ + 1 - exposurePrevalence pz e) := by
  constructor
  · intro Pe RR hPe0 hPe1 hRR
    unfold levin miettinen
    have h1 : 0 < Pe * RR + 1 - Pe := by nlinarith
    have h2 : 0 < 1 + Pe * (RR - 1) := by nlinarith
    field_simp [h1.ne', h2.ne', hRR.ne']
    ring
  · intro pz e r₀ r₁ hpz hsum he0 he1 _ _ _ _ hrE hrU
    set Pe := exposurePrevalence pz e
    set S₁ := ∑ z, pz z * e z * r₁ z
    set S₀ := ∑ z, pz z * (1 - e z) * r₀ z
    have hPe0 : 0 < Pe := exposurePrevalence_pos pz e hpz hsum he0
    have hPe1 : 0 < 1 - Pe := sub_pos.mpr (exposurePrevalence_lt_one pz e hpz hsum he1)
    have hS₁ : 0 < S₁ := (div_pos_iff_of_pos_right hPe0).mp hrE
    have hS₀ : 0 < S₀ := (div_pos_iff_of_pos_right hPe1).mp hrU
    have hobs : 0 < S₁ + S₀ := by linarith
    have hS₀div : 0 < S₀ / (1 - Pe) := div_pos hS₀ hPe1
    unfold casePrevalence crudeRR riskExposed riskUnexposed
    rw [observedRisk_eq_add]
    change S₁ / (S₁ + S₀) =
      Pe * (S₁ / Pe / (S₀ / (1 - Pe))) / (Pe * (S₁ / Pe / (S₀ / (1 - Pe))) + 1 - Pe)
    have hden : Pe * (S₁ / Pe / (S₀ / (1 - Pe))) + 1 - Pe = (S₁ + S₀) * (1 - Pe) / S₀ := by
      field_simp [hPe0.ne', hPe1.ne', hS₀.ne', hS₀div.ne']
      ring
    rw [hden]
    field_simp [hPe0.ne', hPe1.ne', hS₀.ne', hobs.ne', hS₀div.ne']

/-- **Miettinen's formula under confounding** (Miettinen 1974; Khosravi et al. 2021). In the finite
strata model, let `P(z) > 0` with `∑_z P(z) = 1`, `0 < e(z) < 1` and `0 ≤ r₀(z), r₁(z) ≤ 1`, and
let `∑_z P(z) e(z) r₀(z) > 0` and `∑_z P(z) e(z) r₁(z) > 0`. With no assumption on confounding,
Miettinen's formula with the exposure prevalence among cases and the risk ratio standardized to
the exposed equals the causal attributable fraction.

Source: Khosravi et al. (2021), on plugging in the risk ratio standardized to the exposed. -/
public theorem miettinen_exposedRR_eq_causalPAF (pz e r₀ r₁ : 𝒵 → ℝ)
    (hpz : ∀ z, 0 < pz z) (hsum : ∑ z, pz z = 1) (he0 : ∀ z, 0 < e z) (he1 : ∀ z, e z < 1)
    (hr₀ : ∀ z, 0 ≤ r₀ z) (hr₀' : ∀ z, r₀ z ≤ 1) (hr₁ : ∀ z, 0 ≤ r₁ z) (hr₁' : ∀ z, r₁ z ≤ 1)
    (h₀ : 0 < ∑ z, pz z * e z * r₀ z) (h₁ : 0 < ∑ z, pz z * e z * r₁ z) :
    miettinen (casePrevalence pz e r₀ r₁) (exposedStandardizedRR pz e r₀ r₁) =
      causalPAF pz e r₀ r₁ := by
  have _ := hsum
  have _ := he0
  have _ := hr₀'
  have _ := hr₁
  have _ := hr₁'
  set S₁ := ∑ z, pz z * e z * r₁ z
  set S₀ := ∑ z, pz z * (1 - e z) * r₀ z
  set E₀ := ∑ z, pz z * e z * r₀ z
  have hS₀ : 0 ≤ S₀ :=
    Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hpz z).le (sub_nonneg.mpr (he1 z).le)) (hr₀ z)
  have hobs : 0 < S₁ + S₀ := by linarith
  have hRR : 0 < S₁ / E₀ := div_pos h₁ h₀
  unfold miettinen casePrevalence exposedStandardizedRR causalPAF
  rw [observedRisk_eq_add, counterfactualRisk_eq_add pz e r₀]
  change (S₁ / (S₁ + S₀)) * (S₁ / E₀ - 1) / (S₁ / E₀) = 1 - (E₀ + S₀) / (S₁ + S₀)
  field_simp [hobs.ne', h₀.ne', hRR.ne']
  ring

end WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
