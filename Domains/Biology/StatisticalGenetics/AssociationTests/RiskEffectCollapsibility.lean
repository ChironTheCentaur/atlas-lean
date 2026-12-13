/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Collapsibility of risk differences and risk ratios

For a nonnegative joint mass function of binary treatment, response and covariate with total
mass $1$, suppose treatment and covariate are independent, every treatment–covariate cell has
positive mass, and the crude control risk is positive. Then each crude risk is the mixture of
its stratum risks with weights from the marginal covariate distribution. The risk ratio
standardized to those weights equals the crude risk ratio. This gives a sufficient condition for
the observed-data equality illustrated in Table 1; it does not assert causal exchangeability.

For a weight $q \in [0,1]$ and real stratum risks $r(x,z)$, a common-weight mixture of the two
strata preserves an additive or multiplicative relation between the treatment and control risks
when that relation holds in both strata. By contrast, a constant odds ratio $\psi \neq 1$ is
noncollapsible: under covariate–outcome association the marginal odds ratio lies strictly between
$1$ and $\psi$, while under no association it equals $\psi$.

## References

* Sander Greenland, James M. Robins and Judea Pearl, *Confounding and Collapsibility in Causal
  Inference*, Statistical Science **14** (1), 1999, pp. 29–46, §4.1, pp. 37–39 and Tables 1–2.
-/

public section

namespace WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted

@[expose] section

/-- The marginal mass `P(X = x)` of a joint mass function `p x y z` of binary `X, Y, Z`. -/
def massX (p : Bool → Bool → Bool → ℝ) (x : Bool) : ℝ :=
  ∑ y, ∑ z, p x y z

/-- The marginal mass `P(Z = z)`. -/
def massZ (p : Bool → Bool → Bool → ℝ) (z : Bool) : ℝ :=
  ∑ x, ∑ y, p x y z

/-- The joint mass `P(X = x, Z = z)`. -/
def massXZ (p : Bool → Bool → Bool → ℝ) (x z : Bool) : ℝ :=
  ∑ y, p x y z

/-- The crude risk `P(Y = 1 | X = x)`. It is meaningful when `P(X = x) > 0`; if `P(X = x) = 0`,
Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def crudeRisk (p : Bool → Bool → Bool → ℝ) (x : Bool) : ℝ :=
  (∑ z, p x true z) / massX p x

/-- The stratum risk `P(Y = 1 | X = x, Z = z)`. It is meaningful when `P(X = x, Z = z) > 0`; if that
mass is `0`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def stratumRisk (p : Bool → Bool → Bool → ℝ) (x z : Bool) : ℝ :=
  p x true z / massXZ p x z

/-- The odds `t / (1 - t)` of a probability `t`. It is meaningful for `t ≠ 1` (a probability in
`[0, 1)`); at `t = 1`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def odds (t : ℝ) : ℝ :=
  t / (1 - t)

end

/-- **Common-weight mixture identity under `X ⊥ Z`** (Greenland, Robins and Pearl 1999, p. 38).
Let `p x y z ≥ 0` be a joint mass function of binary `X, Y, Z` with total mass `1`, with observed
independence `X ⊥ Z` (`P(X = x, Z = z) = P(X = x) P(Z = z)` for all `x, z`) and
`P(X = x, Z = z) > 0` for all `x, z`, and suppose the crude risk for `X = 0` is positive,
`P(Y = 1 | X = 0) > 0`. Then for each `x`,
`P(Y = 1 | X = x) = ∑_z P(Z = z) P(Y = 1 | X = x, Z = z)` (a common-weight mixture over `Z`), and
the risk ratio standardized to `P(Z)`,
`∑_z P(z) P(Y = 1 | 1, z) / ∑_z P(z) P(Y = 1 | 0, z)`, equals the crude risk ratio
`P(Y = 1 | X = 1) / P(Y = 1 | X = 0)` (an observed-data identity; causal exchangeability is not
assumed or implied). By the mixture identity both denominators equal `P(Y = 1 | X = 0)`, so
neither is zero.

Source: Greenland, Robins and Pearl (1999), pp. 37–38. -/
public theorem crudeRisk_eq_mixture (p : Bool → Bool → Bool → ℝ) (hp : ∀ x y z, 0 ≤ p x y z)
    (hsum : ∑ x, ∑ y, ∑ z, p x y z = 1) (hind : ∀ x z, massXZ p x z = massX p x * massZ p z)
    (hpos : ∀ x z, 0 < massXZ p x z) (hrisk : 0 < crudeRisk p false) :
    (∀ x, crudeRisk p x = ∑ z, massZ p z * stratumRisk p x z) ∧
      (∑ z, massZ p z * stratumRisk p true z) / (∑ z, massZ p z * stratumRisk p false z) =
        crudeRisk p true / crudeRisk p false := by
  -- Nonnegativity and normalization make `p` a mass function; `hrisk` makes the ratio meaningful.
  -- The equalities themselves only use the factorization and nonzero cell masses.
  have _ := hp
  have _ := hsum
  have _ := hrisk
  have hmix (x : Bool) : crudeRisk p x = ∑ z, massZ p z * stratumRisk p x z := by
    rw [crudeRisk, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    have hne : massX p x * massZ p z ≠ 0 := hind x z ▸ (hpos x z).ne'
    have hz : massZ p z ≠ 0 := (mul_ne_zero_iff.mp hne).2
    rw [stratumRisk, hind x z, ← div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hz]
  exact ⟨hmix, by rw [← hmix true, ← hmix false]⟩

/-- **Constant risk differences and risk ratios collapse** (Greenland, Robins and Pearl 1999,
pp. 37–38). Let `q ∈ [0, 1]` be `P(Z = 1)`, let `r x z` be the risk of response given `X = x`
and `Z = z`, and let `m x = q r(x, 1) + (1 - q) r(x, 0)` be the marginal risk (the mixture that
holds when `X` is independent of `Z`). If `r(1, z) - r(0, z) = δ` for both `z`, then
`m 1 - m 0 = δ`; if `r(1, z) = ρ r(0, z)` for both `z`, then `m 1 = ρ m 0`.

Source: Greenland, Robins and Pearl (1999), pp. 37–38, Table 1. -/
public theorem riskDifference_riskRatio_collapse (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (r : Bool → Bool → ℝ) (δ ρ : ℝ) :
    ((∀ z, r true z - r false z = δ) →
        (q * r true true + (1 - q) * r true false) -
          (q * r false true + (1 - q) * r false false) = δ) ∧
      ((∀ z, r true z = ρ * r false z) →
        q * r true true + (1 - q) * r true false =
          ρ * (q * r false true + (1 - q) * r false false)) := by
  -- The bounds describe a mixture weight; the algebraic identities hold without them.
  have _hq : 0 ≤ q ∧ q ≤ 1 := ⟨hq₀, hq₁⟩
  constructor
  · intro h
    linear_combination q * h true + (1 - q) * h false
  · intro h
    rw [h true, h false]
    ring

/-- **Noncollapsibility of the odds ratio** (Greenland, Robins and Pearl 1999, p. 39; Gail 1986).
Let `q ∈ (0, 1)` be `P(Z = 1)`, let every stratum risk `r x z` lie in `(0, 1)`, and let
`m x = q r(x, 1) + (1 - q) r(x, 0)` be the marginal risk (the mixture that holds when `X` is
independent of `Z`). Suppose the stratum odds ratio is constant,
`odds (r 1 z) = ψ · odds (r 0 z)` for both `z`, with `ψ ≠ 1`, and that `Z` is associated with the
response given treatment, `r(0, 1) ≠ r(0, 0)`. Then the marginal odds ratio
`ω = odds (m 1) / odds (m 0)` lies strictly between `1` and `ψ`: `1 < ω < ψ` if `ψ > 1`, and
`ψ < ω < 1` if `ψ < 1`.

Source: Greenland, Robins and Pearl (1999), p. 39 and Table 2, crediting Gail (1986). -/
public theorem marginalOddsRatio_strictly_between (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (r : Bool → Bool → ℝ) (hr0 : ∀ x z, 0 < r x z) (hr1 : ∀ x z, r x z < 1) (ψ : ℝ)
    (hψ : ∀ z, odds (r true z) = ψ * odds (r false z)) (hψ1 : ψ ≠ 1)
    (hassoc : r false true ≠ r false false) :
    let ω := odds (q * r true true + (1 - q) * r true false) /
      odds (q * r false true + (1 - q) * r false false)
    (1 < ψ → 1 < ω ∧ ω < ψ) ∧ (ψ < 1 → ψ < ω ∧ ω < 1) := by
  have _ := hψ1
  dsimp only
  set p₁ := r false true
  set p₀ := r false false
  set r₁ := r true true
  set r₀ := r true false
  set m₁ := q * r₁ + (1 - q) * r₀
  set m₀ := q * p₁ + (1 - q) * p₀
  have hp₁0 : 0 < p₁ := hr0 false true
  have hp₁1 : 0 < 1 - p₁ := sub_pos.mpr (hr1 false true)
  have hp₀0 : 0 < p₀ := hr0 false false
  have hp₀1 : 0 < 1 - p₀ := sub_pos.mpr (hr1 false false)
  have hr₁0 : 0 < r₁ := hr0 true true
  have hr₁1 : 0 < 1 - r₁ := sub_pos.mpr (hr1 true true)
  have hr₀0 : 0 < r₀ := hr0 true false
  have hr₀1 : 0 < 1 - r₀ := sub_pos.mpr (hr1 true false)
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hψ0 : 0 < ψ := by
    have h : r₀ / (1 - r₀) = ψ * (p₀ / (1 - p₀)) := hψ false
    exact (mul_pos_iff_of_pos_right (div_pos hp₀0 hp₀1)).mp (h ▸ div_pos hr₀0 hr₀1)
  set D₁ := 1 - p₁ + ψ * p₁
  set D₀ := 1 - p₀ + ψ * p₀
  have hD₁ : 0 < D₁ := add_pos hp₁1 (mul_pos hψ0 hp₁0)
  have hD₀ : 0 < D₀ := add_pos hp₀1 (mul_pos hψ0 hp₀0)
  have hr₁_eq : r₁ = ψ * p₁ / D₁ := by
    have h : r₁ / (1 - r₁) = ψ * (p₁ / (1 - p₁)) := hψ true
    rw [← mul_div_assoc, div_eq_div_iff hr₁1.ne' hp₁1.ne'] at h
    refine (eq_div_iff hD₁.ne').mpr ?_
    calc
      r₁ * D₁ = r₁ * (1 - p₁) + ψ * p₁ * r₁ := by dsimp only [D₁]; ring
      _ = ψ * p₁ * (1 - r₁) + ψ * p₁ * r₁ := by rw [h]
      _ = ψ * p₁ := by ring
  have hr₀_eq : r₀ = ψ * p₀ / D₀ := by
    have h : r₀ / (1 - r₀) = ψ * (p₀ / (1 - p₀)) := hψ false
    rw [← mul_div_assoc, div_eq_div_iff hr₀1.ne' hp₀1.ne'] at h
    refine (eq_div_iff hD₀.ne').mpr ?_
    calc
      r₀ * D₀ = r₀ * (1 - p₀) + ψ * p₀ * r₀ := by dsimp only [D₀]; ring
      _ = ψ * p₀ * (1 - r₀) + ψ * p₀ * r₀ := by rw [h]
      _ = ψ * p₀ := by ring
  have hm₀0 : 0 < m₀ := add_pos (mul_pos hq0 hp₁0) (mul_pos hq1' hp₀0)
  have hm₀1 : 0 < 1 - m₀ := by
    have : 1 - m₀ = q * (1 - p₁) + (1 - q) * (1 - p₀) := by dsimp only [m₀]; ring
    rw [this]
    exact add_pos (mul_pos hq0 hp₁1) (mul_pos hq1' hp₀1)
  have hm₁1 : 0 < 1 - m₁ := by
    have : 1 - m₁ = q * (1 - r₁) + (1 - q) * (1 - r₀) := by dsimp only [m₁]; ring
    rw [this]
    exact add_pos (mul_pos hq0 hr₁1) (mul_pos hq1' hr₀1)
  have hω : odds m₁ / odds m₀ = m₁ * (1 - m₀) / (m₀ * (1 - m₁)) := by
    unfold odds
    field_simp [hm₀0.ne', hm₀1.ne', hm₁1.ne']
  have hdiff1 : m₁ * (1 - m₀) - m₀ * (1 - m₁) =
      (ψ - 1) * (q * p₁ * (1 - p₁) / D₁ + (1 - q) * p₀ * (1 - p₀) / D₀) := by
    dsimp only [m₁, m₀]
    rw [hr₁_eq, hr₀_eq]
    field_simp [hD₁.ne', hD₀.ne']
    dsimp only [D₁, D₀]
    ring
  have hdiffψ : ψ * (m₀ * (1 - m₁)) - m₁ * (1 - m₀) =
      (ψ - 1) * (q * (1 - q) * ψ * (p₁ - p₀) ^ 2 / (D₁ * D₀)) := by
    dsimp only [m₁, m₀]
    rw [hr₁_eq, hr₀_eq]
    field_simp [hD₁.ne', hD₀.ne']
    dsimp only [D₁, D₀]
    ring
  have hden : 0 < m₀ * (1 - m₁) := mul_pos hm₀0 hm₁1
  have hA : 0 < q * p₁ * (1 - p₁) / D₁ + (1 - q) * p₀ * (1 - p₀) / D₀ :=
    add_pos (div_pos (mul_pos (mul_pos hq0 hp₁0) hp₁1) hD₁)
      (div_pos (mul_pos (mul_pos hq1' hp₀0) hp₀1) hD₀)
  have hB : 0 < q * (1 - q) * ψ * (p₁ - p₀) ^ 2 / (D₁ * D₀) :=
    div_pos (mul_pos (mul_pos (mul_pos hq0 hq1') hψ0)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hassoc))) (mul_pos hD₁ hD₀)
  refine ⟨fun hgt => ?_, fun hlt => ?_⟩
  · have h1 : 0 < ψ - 1 := sub_pos.mpr hgt
    refine ⟨?_, ?_⟩
    · rw [hω, one_lt_div hden]
      have := mul_pos h1 hA
      linarith
    · rw [hω, div_lt_iff₀ hden]
      have := mul_pos h1 hB
      linarith
  · have h1 : ψ - 1 < 0 := sub_neg.mpr hlt
    refine ⟨?_, ?_⟩
    · rw [hω, lt_div_iff₀ hden]
      have := mul_neg_of_neg_of_pos h1 hB
      linarith
    · rw [hω, div_lt_one hden]
      have := mul_neg_of_neg_of_pos h1 hA
      linarith

/-- **No association, no change** (Greenland, Robins and Pearl 1999, p. 39). Let `q ∈ [0, 1]` be
`P(Z = 1)`, let every stratum risk `r x z` lie in `(0, 1)`, and let
`m x = q r(x, 1) + (1 - q) r(x, 0)` be the marginal risk. If `Z` is not associated with the
response given treatment, `r(x, 1) = r(x, 0)` for both `x`, and the stratum odds ratio is `ψ` in
each stratum, then the marginal odds ratio `odds (m 1) / odds (m 0)` equals `ψ`.

Source: Greenland, Robins and Pearl (1999), p. 39. -/
public theorem marginalOddsRatio_eq_of_no_assoc (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (r : Bool → Bool → ℝ) (hr0 : ∀ x z, 0 < r x z) (hr1 : ∀ x z, r x z < 1) (ψ : ℝ)
    (hψ : ∀ z, odds (r true z) = ψ * odds (r false z)) (hno : ∀ x, r x true = r x false) :
    odds (q * r true true + (1 - q) * r true false) /
      odds (q * r false true + (1 - q) * r false false) = ψ := by
  have _ := hq0
  have _ := hq1
  have hm (x : Bool) : q * r x true + (1 - q) * r x false = r x false := by
    rw [hno x]
    ring
  rw [hm true, hm false, hψ false]
  have hodd : 0 < odds (r false false) :=
    div_pos (hr0 false false) (sub_pos.mpr (hr1 false false))
  exact mul_div_cancel_right₀ ψ hodd.ne'

end WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted
