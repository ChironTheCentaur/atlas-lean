/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D

/-!
# Tests for `QuantitativeCarlemanCapStability3D`

Axiom audit, negative controls (a load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), a check that zero data is a special case, and
a numeric check of the choice of the Carleman parameter.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds convexConst)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D
open MeasureTheory Set

/-! ## Negative controls -/

section Controls

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ z v : E3}
  {r₀ R r c₀ C M d η κ ε : ℝ} {F : E3 → ℝ}

example (hε : 0 ≤ ε) (hz : z ∈ lensCap x₀ d r η) (hcone : InCapCone x₀ d r η κ z v)
    (hI : ConeDataLE g Dg r₀ R x₀ d r η κ F ε) :
    |chordIntegral g Dg r₀ R F z v| ≤ ε := by
  fail_if_success
    (clear hI; exact abs_chordIntegral_le_of_data hε hz hcone (by assumption))
  fail_if_success
    (clear hε; exact abs_chordIntegral_le_of_data (by assumption) hz hcone hI)
  exact abs_chordIntegral_le_of_data hε hz hcone hI

example (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hco : LensCapCoercivity g Dg r₀ R x₀ d r η) : True := by
  fail_if_success
    (clear hco
     have := exists_pairing_sq_le_of_data hc₀ hC hM hg hd hx hrR hconv (by assumption))
  fail_if_success
    (clear hconv
     have := exists_pairing_sq_le_of_data hc₀ hC hM hg hd hx hrR (by assumption) hco)
  have := exists_pairing_sq_le_rpow_of_data hc₀ hC hM hg hd hx hrR hconv hco
  trivial

/-- The smallness condition on `ε` (it makes `h = 2T / log(1/ε)` admissible) is load-bearing. -/
example {X c A₁ A₂ P Q T δ' h₀ : ℝ} (k : ℕ) (hT : 0 < T) (hε : 0 < ε)
    (hεh : 2 * T / h₀ < -Real.log ε) (hh₀ : 0 < h₀)
    (H : ∀ h ∈ Ioo 0 h₀, c * h ^ k * X ≤
      Real.exp (-δ' / h) ^ 2 * (A₁ + A₂ * (1 / h) ^ 2) * (P + Q * (Real.exp (2 * T / h) * ε))) :
    c * (2 * T / -Real.log ε) ^ k * X ≤
      ε ^ (δ' / T) * (A₁ + A₂ * (-Real.log ε / (2 * T)) ^ 2) * (P + Q) := by
  fail_if_success
    (clear hεh; exact le_rpow_of_forall_lt k hT hε (by assumption) hh₀ H)
  fail_if_success
    (clear H; exact le_rpow_of_forall_lt k hT hε hεh hh₀ (by assumption))
  exact le_rpow_of_forall_lt k hT hε hεh hh₀ H

end Controls

/-! ## Special cases and numbers -/

/-- Vanishing data are data at most `0`. -/
example {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R d r η κ : ℝ} {x₀ : E3}
    {F : E3 → ℝ}
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η κ (γ s) (γ' s) → ∫ t in a..b, F (γ t) = 0) :
    ConeDataLE g Dg r₀ R x₀ d r η κ F 0 := by
  intro γ γ' γ'' a b s hab hγ ha hb hs hsc hcone
  rw [hI γ γ' γ'' a b s hab hγ ha hb hs hsc hcone, abs_zero]

/-- `capTop` for the unit cap `d = 1`, `r = 1`, `η = 1/4`: `(4 - 49/16) / 2 = 15/32`. -/
example : capTop 1 1 (1 / 4) = 15 / 32 := by norm_num [capTop]

/-- The Carleman choice with nothing to absorb: `X ≤ 0` data give nothing. Sanity check that the
parameter choice lemma is usable with concrete numbers (`T = 1`, `h₀ = 1`, `ε = e^{-3}`). -/
example (X : ℝ) (H : ∀ h ∈ Ioo (0 : ℝ) 1, 1 * h ^ 0 * X ≤
      Real.exp (-1 / h) ^ 2 * (1 + 0 * (1 / h) ^ 2) * (0 + 1 * (Real.exp (2 * 1 / h) *
        Real.exp (-3)))) :
    1 * (2 * 1 / -Real.log (Real.exp (-3))) ^ 0 * X ≤
      Real.exp (-3) ^ ((1 : ℝ) / 1) * (1 + 0 * (-Real.log (Real.exp (-3)) / (2 * 1)) ^ 2) *
        (0 + 1) := by
  refine le_rpow_of_forall_lt 0 one_pos (Real.exp_pos _) ?_ one_pos H
  rw [Real.log_exp]; norm_num

/-! ## Axiom audit -/

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D.capDepth_le_capTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capDepth_le_capTop

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D.abs_chordIntegral_le_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_chordIntegral_le_of_data

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D.abs_capForm_le_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_capForm_le_of_data

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D.exists_pairing_sq_le_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_pairing_sq_le_of_data

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D.le_rpow_of_forall_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_rpow_of_forall_lt

/-- info: 'MathlibExt.Analysis.Scattering.QuantitativeCarlemanCapStability3D.exists_pairing_sq_le_rpow_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_pairing_sq_le_rpow_of_data
