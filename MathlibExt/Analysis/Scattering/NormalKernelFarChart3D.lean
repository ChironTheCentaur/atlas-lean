/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FarInteractions3D

/-!
# K5d: pointwise far decay gives `TrueNormalKernelDecay` (tensor rigidity, K2B-5)

K5c (`NormalKernelFarDecay3D`) bounds the near kernel and its `z`-derivative pointwise by
`A₁ e^{-r dsc}` with `r = 2F/13` at the ruled slack. #1704's consumer
`FarInteractions3D.TrueNormalKernelDecay R (farτ R 48) K K' A κ c` asks, for every far box pair,
the chart-side class `CExpKernel`: `|K| ≤ A e^{-κ dscB} e^{-c|ΔZ|}|ΔZ|⁻¹` and
`‖K'‖ ≤ A e^{-κ dscB} e^{-c|ΔZ|}|ΔZ|⁻²`. On far pairs #1704 proves `dsc ≥ dscB/4`
(`chart_ge_dscB_phiOf`) and `|ΔZ| ≤ L dsc` with `L = 4 + 4 D_Y` (`chart_le_dsc`).

## Main results

* `far_profile_le` (pure real): `d^m e^{-r d} ≤ C e^{-(r/8) D} e^{-(r/(4L)) ρ} ρ^{-k}` whenever
  `D/4 ≤ d` and `0 < ρ ≤ L d`, with `C = (m+k)! (4/r)^{m+k} L^k`. The polynomial `d^m` is the
  invChart Jacobian and any polynomial prefactor.
* `cExpKernel_of_far` : a kernel whose every value (and derivative) is `0` or is bounded by
  `B d^m e^{-r d}` for some `d` with `D/4 ≤ d`, `0 < |x - y| ≤ L d`, is in
  `CExpKernel K K' (C B e^{-(r/8) D}) (r/(4L))`.
* `trueNormalKernelDecay_of_far`: the same for every far pair, with `D = dscB(i, j)`, gives
  `TrueNormalKernelDecay R far K K' (C B) (r/8) (r/(4L))`. At `r = 2F/13` the pair rate is
  `r/8 = F/52`, the ruled rate.
-/

@[expose] public section

noncomputable section

open Real

namespace MathlibExt.Analysis.Scattering.NormalKernelFarChart3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (Idx baseOf)
open MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D (dscB)
open MathlibExt.Analysis.Scattering.FarInteractions3D

/-- The constant of `far_profile_le`. -/
def farConst (r L : ℝ) (m k : ℕ) : ℝ := (m + k).factorial * (4 / r) ^ (m + k) * L ^ k

theorem farConst_nonneg {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (m k : ℕ) : 0 ≤ farConst r L m k := by
  unfold farConst; positivity

/-- **Pure real core of K5d.** For `r > 0`, `D/4 ≤ d` and `0 < ρ ≤ L d`:
`d^m e^{-r d} ≤ farConst · e^{-(r/8) D} · e^{-(r/(4L)) ρ} / ρ^k`. -/
theorem far_profile_le {r L D d ρ : ℝ} (m k : ℕ) (hr : 0 < r) (hL : 0 < L) (hd : D / 4 ≤ d)
    (hρ : 0 < ρ) (hρL : ρ ≤ L * d) :
    d ^ m * exp (-r * d) ≤
      farConst r L m k * exp (-(r / 8) * D) * exp (-(r / (4 * L)) * ρ) / ρ ^ k := by
  have hd0 : 0 < d := by
    have : 0 < L * d := hρ.trans_le hρL
    exact pos_of_mul_pos_right this hL.le
  rw [le_div_iff₀ (by positivity)]
  -- split `r d = r d/2 + r d/4 + r d/4`
  have hsplit : exp (-r * d) = exp (-(r / 2) * d) * exp (-(r / 4) * d) * exp (-(r / 4) * d) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have h1 : exp (-(r / 2) * d) ≤ exp (-(r / 8) * D) := exp_le_exp.2 (by nlinarith)
  have h2 : exp (-(r / 4) * d) ≤ exp (-(r / (4 * L)) * ρ) := by
    refine exp_le_exp.2 ?_
    have : r / (4 * L) * ρ ≤ r / 4 * d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  -- `d^(m+k) e^{-r d/4} ≤ (m+k)! (4/r)^(m+k)`
  have h3 : d ^ (m + k) * exp (-(r / 4) * d) ≤ (m + k).factorial * (4 / r) ^ (m + k) := by
    have hx : 0 ≤ r / 4 * d := by positivity
    have := Real.pow_div_factorial_le_exp (r / 4 * d) hx (m + k)
    rw [div_le_iff₀ (by positivity)] at this
    have e : d ^ (m + k) = (4 / r) ^ (m + k) * (r / 4 * d) ^ (m + k) := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e]
    calc (4 / r) ^ (m + k) * (r / 4 * d) ^ (m + k) * exp (-(r / 4) * d)
        ≤ (4 / r) ^ (m + k) * (exp (r / 4 * d) * (m + k).factorial) * exp (-(r / 4) * d) := by
          gcongr
      _ = (m + k).factorial * (4 / r) ^ (m + k) * (exp (r / 4 * d) * exp (-(r / 4) * d)) := by
          ring
      _ = _ := by rw [← exp_add]; ring_nf; simp
  have hρk : ρ ^ k ≤ L ^ k * d ^ k := by rw [← mul_pow]; exact pow_le_pow_left₀ hρ.le hρL k
  calc d ^ m * exp (-r * d) * ρ ^ k
      ≤ d ^ m * exp (-r * d) * (L ^ k * d ^ k) := by gcongr
    _ = L ^ k * (d ^ (m + k) * exp (-(r / 4) * d)) * (exp (-(r / 2) * d) * exp (-(r / 4) * d)) := by
        rw [hsplit, pow_add]; ring
    _ ≤ L ^ k * ((m + k).factorial * (4 / r) ^ (m + k)) *
          (exp (-(r / 8) * D) * exp (-(r / (4 * L)) * ρ)) := by gcongr
    _ = _ := by simp only [farConst]; ring

/-- `decayProf c k v` for natural `k` and `v ≠ 0`. -/
theorem decayProf_nat {c : ℝ} (v : E3) (k : ℕ) :
    decayProf c k v = exp (-c * ‖v‖) / ‖v‖ ^ k := by
  rw [decayProf, rpow_neg (norm_nonneg _), rpow_natCast, div_eq_mul_inv]

/-- The far-pointwise shape of one kernel value: zero, or bounded by `B d^m e^{-r d}` at a
pair whose `dsc = d` is at least `D/4` and whose chart distance `‖x - y‖` is in `(0, L d]`. -/
def FarPointwise (D B r L : ℝ) (m : ℕ) (x y : E3) (a : ℝ) : Prop :=
  a = 0 ∨ ∃ d, D / 4 ≤ d ∧ 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ L * d ∧ a ≤ B * (d ^ m * exp (-r * d))

/-- **K5d for one pair.** A kernel whose values are `FarPointwise` (with `m` for `K` and `m'` for
`K'`), measurable and differentiable off the diagonal is in `CExpKernel` with constant
`max (farConst r L m 1) (farConst r L m' 2) · B · e^{-(r/8) D}` and rate `r/(4L)`. -/
theorem cExpKernel_of_far {K : E3 → E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {D B r L : ℝ}
    {m m' : ℕ} (hr : 0 < r) (hL : 0 < L) (hB : 0 ≤ B)
    (hmeas : Measurable fun p : E3 × E3 => K p.1 p.2)
    (hmeas' : ∀ v, Measurable fun p : E3 × E3 => K' p.1 p.2 v)
    (hderiv : ∀ x y, x ≠ y → HasFDerivAt (fun x => K x y) (K' x y) x)
    (hK : ∀ x y, FarPointwise D B r L m x y ‖K x y‖)
    (hK' : ∀ x y, FarPointwise D B r L m' x y ‖K' x y‖) :
    CExpKernel K K' (max (farConst r L m 1) (farConst r L m' 2) * B * exp (-(r / 8) * D))
      (r / (4 * L)) := by
  have hC0 : 0 ≤ max (farConst r L m 1) (farConst r L m' 2) :=
    (farConst_nonneg hr hL.le m 1).trans (le_max_left _ _)
  have hA0 : 0 ≤ max (farConst r L m 1) (farConst r L m' 2) * B * exp (-(r / 8) * D) := by
    positivity
  have key : ∀ (k n : ℕ) (a : ℝ) (x y : E3), farConst r L n k ≤
      max (farConst r L m 1) (farConst r L m' 2) → FarPointwise D B r L n x y a →
      a ≤ max (farConst r L m 1) (farConst r L m' 2) * B * exp (-(r / 8) * D) *
        decayProf (r / (4 * L)) k (x - y) := by
    intro k n a x y hCk h
    rcases h with h0 | ⟨d, hd, hρ, hρL, ha⟩
    · rw [h0]; exact mul_nonneg hA0 (decayProf_nonneg _ _ _)
    · rw [decayProf_nat]
      have hp := far_profile_le n k hr hL hd hρ hρL
      calc a ≤ B * (d ^ n * exp (-r * d)) := ha
        _ ≤ B * (farConst r L n k * exp (-(r / 8) * D) *
              exp (-(r / (4 * L)) * ‖x - y‖) / ‖x - y‖ ^ k) := by gcongr
        _ ≤ B * (max (farConst r L m 1) (farConst r L m' 2) * exp (-(r / 8) * D) *
              exp (-(r / (4 * L)) * ‖x - y‖) / ‖x - y‖ ^ k) := by gcongr
        _ = _ := by ring
  refine ⟨by positivity, hA0, hmeas, hmeas', hderiv, fun x y => ?_, fun x y _ => ?_⟩
  · have := key 1 m _ x y (le_max_left _ _) (hK x y)
    simpa using this
  · have := key 2 m' _ x y (le_max_right _ _) (hK' x y)
    simpa using this

/-- **K5d (headline).** If for every far pair `(i, j)` the chart kernel `K i j` and its derivative
are `FarPointwise` with `D = dscB(i, j)` (from `chart_ge_dscB_phiOf`, `chart_le_dsc`) and are
measurable and differentiable off the diagonal, then
`TrueNormalKernelDecay R far K K' (max … · B) (r/8) (r/(4L))`. -/
theorem trueNormalKernelDecay_of_far {R : ℝ} {far : Idx → Idx → Prop}
    {K : Idx → Idx → E3 → E3 → ℂ} {K' : Idx → Idx → E3 → E3 → (E3 →L[ℝ] ℂ)} {B r L : ℝ}
    {m m' : ℕ} (hr : 0 < r) (hL : 0 < L) (hB : 0 ≤ B)
    (hmeas : ∀ i j, far i j → Measurable fun p : E3 × E3 => K i j p.1 p.2)
    (hmeas' : ∀ i j, far i j → ∀ v, Measurable fun p : E3 × E3 => K' i j p.1 p.2 v)
    (hderiv : ∀ i j, far i j → ∀ x y, x ≠ y → HasFDerivAt (fun x => K i j x y) (K' i j x y) x)
    (hK : ∀ i j, far i j → ∀ x y, FarPointwise (dscB (baseOf (4 * R / 3) i)
      (baseOf (4 * R / 3) j)) B r L m x y ‖K i j x y‖)
    (hK' : ∀ i j, far i j → ∀ x y, FarPointwise (dscB (baseOf (4 * R / 3) i)
      (baseOf (4 * R / 3) j)) B r L m' x y ‖K' i j x y‖) :
    TrueNormalKernelDecay R far K K' (max (farConst r L m 1) (farConst r L m' 2) * B) (r / 8)
      (r / (4 * L)) := by
  intro i j hij
  have h := cExpKernel_of_far hr hL hB (hmeas i j hij) (hmeas' i j hij) (hderiv i j hij)
    (hK i j hij) (hK' i j hij)
  simpa [wK, mul_assoc] using h

/-- At the ruled rate `r = 2F/13` (K5c derivative, `SlackRuled`), the pair rate is `F/52`. -/
theorem ruled_pair_rate (F : ℝ) : 2 * F / 13 / 8 = F / 52 := by ring

end MathlibExt.Analysis.Scattering.NormalKernelFarChart3D
