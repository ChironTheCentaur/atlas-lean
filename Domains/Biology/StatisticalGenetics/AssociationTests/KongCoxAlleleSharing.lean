/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Kong–Cox linear allele-sharing model

For a finite set of inheritance vectors, a null mass function of total mass one, and a score
with positive null variance, `likelihood_eq` gives the exact single-pedigree likelihood in the
linear model. The conditional observation likelihoods are fixed as the parameter varies, and
the likelihood at zero must be nonzero. The algebra allows nonuniform null masses, unlike the
uniform null in Appendix A, and all real weights and parameters, including those outside the
probability model's admissible range.

For a finite set of pedigrees and arbitrary real weights and null posterior mean scores,
`hasDerivAt_sum_log_zero` gives the derivative at zero of the sum of the log-affine terms.

## References

* Augustine Kong and Nancy J. Cox, *Allele-Sharing Models: LOD Scores and Accurate Linkage Tests*,
  American Journal of Human Genetics **61** (1997), 1179–1188, model (1) and Appendix A.
-/

namespace WantedExt.Biology.StatisticalGenetics.KongCoxAlleleSharingWanted

section

variable {V : Type*} [Fintype V]

@[expose] public section

/-- The null mean `μ = ∑_v P₀(v) S(v)` of the allele-sharing score. -/
def nullMean (P₀ S : V → ℝ) : ℝ :=
  ∑ v, P₀ v * S v

/-- The null variance `σ² = ∑_v P₀(v) (S(v) - μ)²` of the allele-sharing score. -/
def nullVariance (P₀ S : V → ℝ) : ℝ :=
  ∑ v, P₀ v * (S v - nullMean P₀ S) ^ 2

/-- The normalized score `Z(v) = (S(v) - μ) / σ`. It is meaningful when the null variance `σ²` is
positive; if `σ² = 0`, Lean's convention `x / 0 = 0` makes `Z(v) = 0`. -/
noncomputable def normalizedScore (P₀ S : V → ℝ) (v : V) : ℝ :=
  (S v - nullMean P₀ S) / Real.sqrt (nullVariance P₀ S)

/-- Kong and Cox's linear allele-sharing model `P_δ(v) = P₀(v) (1 + δ γ Z(v))`. -/
noncomputable def linearModel (P₀ S : V → ℝ) (γ δ : ℝ) (v : V) : ℝ :=
  P₀ v * (1 + δ * γ * normalizedScore P₀ S v)

/-- The likelihood `L(δ) = ∑_v ℓ(v) P_δ(v)` of observed marker data, where `ℓ(v)` is the
probability of the data given the inheritance vector `v`. -/
noncomputable def likelihood (P₀ S ℓ : V → ℝ) (γ δ : ℝ) : ℝ :=
  ∑ v, ℓ v * linearModel P₀ S γ δ v

/-- The null posterior mean `Z̄ = ∑_v ℓ(v) P₀(v) Z(v) / ∑_v ℓ(v) P₀(v)` of the normalized score
given the observed data. It is meaningful when `∑_v ℓ(v) P₀(v) ≠ 0`; otherwise Lean's convention
`x / 0 = 0` makes the value `0`. -/
noncomputable def posteriorMeanScore (P₀ S ℓ : V → ℝ) : ℝ :=
  (∑ v, ℓ v * P₀ v * normalizedScore P₀ S v) / ∑ v, ℓ v * P₀ v

end

/-- **Likelihood under the null.** At `δ = 0`, integrating the conditional observation
likelihood against the linear model is the same as integrating it against the null masses. -/
public theorem likelihood_zero (P₀ S ℓ : V → ℝ) (γ : ℝ) :
    likelihood P₀ S ℓ γ 0 = ∑ v, ℓ v * P₀ v := by
  simp only [likelihood, linearModel, zero_mul, add_zero, mul_one]

/-- **Exact likelihood under missing data** (Kong and Cox 1997, Appendix A). Let `V` be a finite
set, `P₀ : V → ℝ` with `∑_v P₀(v) = 1`, `S : V → ℝ` a score with positive null variance
`σ² > 0`, and `ℓ : V → ℝ` the probability of
the observed marker data given each inheritance vector (it does not depend on `δ`), with
`L(0) = ∑_v ℓ(v) P₀(v) ≠ 0`. Then for every weight `γ` and every `δ`,
`L(δ) = L(0) (1 + δ γ Z̄)`, where `Z̄` is the null posterior mean of `Z` given the data.

Source: Kong and Cox (1997), Appendix A. -/
public theorem likelihood_eq (P₀ S ℓ : V → ℝ) (hsum : ∑ v, P₀ v = 1)
    (hvar : 0 < nullVariance P₀ S) (hL : ∑ v, ℓ v * P₀ v ≠ 0) (γ δ : ℝ) :
    likelihood P₀ S ℓ γ δ =
      likelihood P₀ S ℓ γ 0 * (1 + δ * γ * posteriorMeanScore P₀ S ℓ) := by
  -- Retain the model hypotheses even though the algebra only needs the nonzero baseline.
  have _ := hsum
  have _ := hvar
  rw [likelihood_zero, posteriorMeanScore, mul_add, mul_one, mul_left_comm _ (δ * γ),
    mul_div_cancel₀ _ hL, Finset.mul_sum, ← Finset.sum_add_distrib, likelihood]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold linearModel
  ring

end

-- Evaluate the model itself here, without unfolding its definitions in a client module.
example :
    let P₀ : Fin 2 → ℝ := fun _ => 1 / 2
    let S : Fin 2 → ℝ := ![-1, 1]
    let ℓ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    likelihood P₀ S ℓ 1 0 = 1 / 2 ∧
      posteriorMeanScore P₀ S ℓ = 1 / 2 ∧
      likelihood P₀ S ℓ 1 (1 / 2) = 5 / 8 := by
  norm_num [likelihood, linearModel, posteriorMeanScore, normalizedScore, nullVariance, nullMean,
    Fin.sum_univ_two]

/-- **The score at `δ = 0`** (Kong and Cox 1997). Let `ι` be a finite set of independent
pedigrees with weights `γᵢ` and null posterior mean scores `Z̄ᵢ` (real numbers). The function
`δ ↦ ∑ᵢ log (1 + δ γᵢ Z̄ᵢ)` has derivative `∑ᵢ γᵢ Z̄ᵢ` at `δ = 0`.

Source: Kong and Cox (1997). -/
public theorem hasDerivAt_sum_log_zero {ι : Type*} [Fintype ι] (γ Zbar : ι → ℝ) :
    HasDerivAt (fun δ => ∑ i, Real.log (1 + δ * (γ i * Zbar i))) (∑ i, γ i * Zbar i) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have ha : HasDerivAt (fun δ : ℝ => 1 + δ * (γ i * Zbar i)) (γ i * Zbar i) 0 := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (γ i * Zbar i)).const_add 1)
  have hne : (1 : ℝ) + 0 * (γ i * Zbar i) ≠ 0 := by simp
  simpa only [zero_mul, add_zero, div_one] using ha.log hne

/-- **The linear model has total mass one** (Kong and Cox 1997, model (1)). Let `V` be a finite
set and `P₀ : V → ℝ` with `∑_v P₀(v) = 1`, and let `S : V → ℝ` be a score with positive null
variance `σ² > 0`. Then for every weight `γ` and every `δ`, `∑_v P₀(v) (1 + δ γ Z(v)) = 1`.

Source: Kong and Cox (1997), model (1). -/
public theorem sum_linearModel {V : Type*} [Fintype V] (P₀ S : V → ℝ) (hsum : ∑ v, P₀ v = 1)
    (hvar : 0 < nullVariance P₀ S) (γ δ : ℝ) :
    ∑ v, linearModel P₀ S γ δ v = 1 := by
  have _ := hvar
  have h1 : ∑ v, linearModel P₀ S γ δ v =
      (∑ v, P₀ v) + (δ * γ / Real.sqrt (nullVariance P₀ S)) *
        ((∑ v, P₀ v * S v) - nullMean P₀ S * ∑ v, P₀ v) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold linearModel normalizedScore
    ring
  rw [h1, hsum]
  change 1 + δ * γ / Real.sqrt (nullVariance P₀ S) * (nullMean P₀ S - nullMean P₀ S * 1) = 1
  ring

/-- **Admissible range of `δ`** (Kong and Cox 1997, bound on `δ`). Let `V` be a finite set, let
`P₀ : V → ℝ` be nonnegative with `∑_v P₀(v) = 1`, and let the score `S : V → ℝ` have positive null
variance `σ² > 0` and null mean `μ`. Let `a` be a lower bound for `S` on the support of `P₀`
(`a ≤ S(v)` whenever `P₀(v) > 0`), and let `γ > 0` and `δ ≥ 0` satisfy `δ γ (μ - a) ≤ σ`. Then
`P₀(v) (1 + δ γ Z(v)) ≥ 0` for every `v`.

Source: Kong and Cox (1997), the bound `δ ≤ σ / (γ (μ - a))`. -/
public theorem linearModel_nonneg {V : Type*} [Fintype V] (P₀ S : V → ℝ) (hP₀ : ∀ v, 0 ≤ P₀ v)
    (hsum : ∑ v, P₀ v = 1) (hvar : 0 < nullVariance P₀ S) (a γ δ : ℝ)
    (ha : ∀ v, 0 < P₀ v → a ≤ S v) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hb : δ * γ * (nullMean P₀ S - a) ≤ Real.sqrt (nullVariance P₀ S)) (v : V) :
    0 ≤ linearModel P₀ S γ δ v := by
  have _ := hsum
  rcases eq_or_lt_of_le (hP₀ v) with hv0 | hvpos
  · simp [linearModel, ← hv0]
  · refine mul_nonneg (hP₀ v) ?_
    have hσ : 0 < Real.sqrt (nullVariance P₀ S) := Real.sqrt_pos.mpr hvar
    have hav : a ≤ S v := ha v hvpos
    have hle : δ * γ * (nullMean P₀ S - S v) ≤ Real.sqrt (nullVariance P₀ S) := by
      have hdg : 0 ≤ δ * γ := mul_nonneg hδ hγ.le
      nlinarith
    have hrew : 1 + δ * γ * normalizedScore P₀ S v =
        (Real.sqrt (nullVariance P₀ S) - δ * γ * (nullMean P₀ S - S v)) /
          Real.sqrt (nullVariance P₀ S) := by
      unfold normalizedScore
      field_simp [hσ.ne']
      ring
    rw [hrew]
    exact div_nonneg (by linarith) hσ.le

/-- **The bound on `δ` is sharp** (Kong and Cox 1997). Let `V` be a finite set, let `P₀ : V → ℝ`
be nonnegative with `∑_v P₀(v) = 1`, let the score `S : V → ℝ` have positive null variance
`σ² > 0` and null mean `μ`, and let `v₀` be an inheritance vector with `P₀(v₀) > 0` and
`S(v₀) = a < μ`. If `γ > 0` and `δ γ (μ - a) > σ`, then `P₀(v₀) (1 + δ γ Z(v₀)) < 0`, so the
linear model is not a probability distribution.

Source: Kong and Cox (1997), the bound `δ ≤ σ / (γ (μ - a))`. -/
public theorem linearModel_neg_of_gt {V : Type*} [Fintype V] (P₀ S : V → ℝ) (hP₀ : ∀ v, 0 ≤ P₀ v)
    (hsum : ∑ v, P₀ v = 1) (hvar : 0 < nullVariance P₀ S) (v₀ : V) (hv₀ : 0 < P₀ v₀)
    (hlt : S v₀ < nullMean P₀ S) (γ δ : ℝ) (hγ : 0 < γ)
    (hb : Real.sqrt (nullVariance P₀ S) < δ * γ * (nullMean P₀ S - S v₀)) :
    linearModel P₀ S γ δ v₀ < 0 := by
  have _ := hP₀
  have _ := hsum
  have _ := hlt
  have _ := hγ
  have hσ : 0 < Real.sqrt (nullVariance P₀ S) := Real.sqrt_pos.mpr hvar
  refine mul_neg_of_pos_of_neg hv₀ ?_
  have hrew : 1 + δ * γ * normalizedScore P₀ S v₀ =
      (Real.sqrt (nullVariance P₀ S) - δ * γ * (nullMean P₀ S - S v₀)) /
        Real.sqrt (nullVariance P₀ S) := by
    unfold normalizedScore
    field_simp [hσ.ne']
    ring
  rw [hrew]
  exact div_neg_of_neg_of_pos (by linarith) hσ

/-- **Concavity of the pedigree-summed log-likelihood ratio** (Kong and Cox 1997). Let `ι` be a
finite set of independent pedigrees with weights `γᵢ` and null posterior mean scores `Z̄ᵢ`
(real numbers), and let `D = {δ | 1 + δ γᵢ Z̄ᵢ > 0 for every i}`. Then
`δ ↦ ∑ᵢ log (1 + δ γᵢ Z̄ᵢ)` is concave on `D`, and strictly concave on `D` if `γᵢ Z̄ᵢ ≠ 0` for
some `i`; so it has at most one maximizer in `D` in that case.

Source: Kong and Cox (1997). -/
public theorem concaveOn_sum_log {ι : Type*} [Fintype ι] (γ Zbar : ι → ℝ) :
    ConcaveOn ℝ {δ : ℝ | ∀ i, 0 < 1 + δ * (γ i * Zbar i)}
        (fun δ => ∑ i, Real.log (1 + δ * (γ i * Zbar i))) ∧
      ((∃ i, γ i * Zbar i ≠ 0) →
        StrictConcaveOn ℝ {δ : ℝ | ∀ i, 0 < 1 + δ * (γ i * Zbar i)}
          (fun δ => ∑ i, Real.log (1 + δ * (γ i * Zbar i)))) := by
  let D : Set ℝ := {δ : ℝ | ∀ i, 0 < 1 + δ * (γ i * Zbar i)}
  have hconv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab i
    have haff : 1 + (a * x + b * y) * (γ i * Zbar i) =
        a * (1 + x * (γ i * Zbar i)) + b * (1 + y * (γ i * Zbar i)) := by
      linear_combination -hab
    change 0 < 1 + (a * x + b * y) * (γ i * Zbar i)
    rw [haff]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)
  have hterm_le : ∀ {x y a b : ℝ}, x ∈ D → y ∈ D → 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ i,
      a * Real.log (1 + x * (γ i * Zbar i)) + b * Real.log (1 + y * (γ i * Zbar i)) ≤
        Real.log (1 + (a * x + b * y) * (γ i * Zbar i)) := by
    intro x y a b hx hy ha hb hab i
    have haff : 1 + (a * x + b * y) * (γ i * Zbar i) =
        a * (1 + x * (γ i * Zbar i)) + b * (1 + y * (γ i * Zbar i)) := by
      linear_combination -hab
    rw [haff]
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 (hx i) (hy i) ha hb hab
  refine ⟨⟨hconv, fun x hx y hy a b ha hb hab => ?_⟩, fun ⟨i₀, hi₀⟩ => ⟨hconv, fun x hx y hy hxy
      a b ha hb hab => ?_⟩⟩
  · simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hterm_le hx hy ha hb hab i
  · simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ => hterm_le hx hy ha.le hb.le hab i)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have haff : 1 + (a * x + b * y) * (γ i₀ * Zbar i₀) =
        a * (1 + x * (γ i₀ * Zbar i₀)) + b * (1 + y * (γ i₀ * Zbar i₀)) := by
      linear_combination -hab
    have hne : 1 + x * (γ i₀ * Zbar i₀) ≠ 1 + y * (γ i₀ * Zbar i₀) := by
      intro heq
      have hmul : (x - y) * (γ i₀ * Zbar i₀) = 0 := by linarith
      exact hxy (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hi₀))
    rw [haff]
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.2 (hx i₀) (hy i₀) hne ha hb hab

end WantedExt.Biology.StatisticalGenetics.KongCoxAlleleSharingWanted
