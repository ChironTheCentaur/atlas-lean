/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Debye–Smoluchowski diffusion-limited rate constant

Let `D`, `kT` and the contact radius `R` be positive. Given a differentiable interaction potential
`U` on `[R, ∞)` with `U(r) → 0` as `r → ∞` and `e^{U(r)/kT} r^{-2}` integrable on `(R, ∞)`:

* `current_eq_smoluchowski`: for `U = 0`, every steady radial profile with `n(R) = 0` and
  `n(r) → n₀` satisfies `J = 4π D R n₀`.
* `current_eq`: for general `U`, there exists a steady radial profile with `n(R) = 0` and
  `n(r) → n₀`, and every such profile satisfies `J = 4π D n₀ / invBeta kT R U` where
  `invBeta kT R U = ∫ r in Ioi R, exp (U r / kT) / r ^ 2`.

## References

* P. Debye, *Reaction Rates in Ionic Solutions*, Transactions of The Electrochemical Society
  82 (1942), 265–272, equations (4′), (5) and Appendix (p. 270).
* M. v. Smoluchowski, *Versuch einer mathematischen Theorie der Koagulationskinetik kolloider
  Lösungen*, Zeitschrift für Physikalische Chemie 92, 129–168 (cited as 1917 by Debye;
  publisher metadata dates the volume to 1918).
-/

namespace WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted

open MeasureTheory Filter Topology Set

/-- `n` is a **steady radial profile** with current `J` outside the contact distance `R`, for
diffusion coefficient `D`, thermal energy `kT` and potential derivative `U'`: at every
`r ≥ R`, `n` has a derivative `n'(r)` within `[R, ∞)` and
`4π r² D (n'(r) + n(r) U'(r) / kT) = J`. -/
@[expose] public def IsSteadyProfile (D kT R : ℝ) (U' n : ℝ → ℝ) (J : ℝ) : Prop :=
  ∃ n' : ℝ → ℝ, ∀ r, R ≤ r → HasDerivWithinAt n (n' r) (Ici R) r ∧
    4 * Real.pi * r ^ 2 * D * (n' r + n r * U' r / kT) = J

/-- `1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr`. -/
@[expose] public noncomputable def invBeta (kT R : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi R, Real.exp (U r / kT) / r ^ 2

/-- **Smoluchowski's steady radial current** (Smoluchowski 1917; Debye 1942, equation (4′)): for
`D, kT, R > 0`, no interaction (`U = 0`, `U' = 0`), and any real `n₀`, every steady radial
profile `n` with current `J`, `n(R) = 0` and `n(r) → n₀` satisfies `J = 4π D R n₀` (giving
`J = 0` when `n₀ = 0`, and rate constant `k_D = J / n₀ = 4π D R` for a nonnegative density with
positive bulk density `n₀ > 0`).

Source: Debye (1942), equation (4′); Smoluchowski (1917). -/
public theorem current_eq_smoluchowski (D kT R : ℝ) (hD : 0 < D) (hkT : 0 < kT)
    (hR : 0 < R) (n₀ : ℝ) (n : ℝ → ℝ) (J : ℝ)
    (hn : IsSteadyProfile D kT R (fun _ => 0) n J) (hnR : n R = 0)
    (hlim : Tendsto n atTop (𝓝 n₀)) :
    J = 4 * Real.pi * D * R * n₀ := by
  obtain ⟨n', hn'⟩ := hn
  let A : ℝ := 4 * Real.pi * D
  have hA : A ≠ 0 := ne_of_gt (by dsimp [A]; positivity)
  let C : ℝ := J / A
  let g (r : ℝ) : ℝ := C * (R⁻¹ - r⁻¹)
  have hnDeriv (r : ℝ) (hr : r ∈ Ici R) : HasDerivWithinAt n (C / r ^ 2) (Ici R) r := by
    obtain ⟨hd, hcurrent⟩ := hn' r hr
    have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
    have hzero : n r * 0 / kT = 0 := (div_eq_iff hkT.ne').2 (by simp)
    have hscaled : n' r * (A * r ^ 2) = J := by
      calc
        _ = 4 * Real.pi * r ^ 2 * D * (n' r + n r * 0 / kT) := by
          rw [hzero, add_zero]
          dsimp [A]
          ring
        _ = J := hcurrent
    have hvalue : n' r = C / r ^ 2 := by
      dsimp [C]
      rw [div_div]
      exact (eq_div_iff (mul_ne_zero hA (pow_ne_zero 2 hr0))).2 hscaled
    simpa only [hvalue] using hd
  have hgDeriv (r : ℝ) (hr : r ∈ Ici R) : HasDerivWithinAt g (C / r ^ 2) (Ici R) r := by
    have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
    simpa only [g, neg_neg, div_eq_mul_inv] using
      ((hasDerivWithinAt_inv hr0 (Ici R)).const_sub R⁻¹).const_mul C
  have heq : EqOn n g (Ici R) := by
    refine (convex_Ici R).eqOn_of_fderivWithin_eq
      (fun r hr => (hnDeriv r hr).differentiableWithinAt)
      (fun r hr => (hgDeriv r hr).differentiableWithinAt) (uniqueDiffOn_Ici R) ?_ (le_refl R) ?_
    · intro r hr
      have hu := uniqueDiffOn_Ici R r hr
      rw [(hnDeriv r hr).hasFDerivWithinAt.fderivWithin hu,
        (hgDeriv r hr).hasFDerivWithinAt.fderivWithin hu]
    · simp [g, hnR]
  have hglim : Tendsto g atTop (𝓝 (C * R⁻¹)) := by
    simpa [g] using (tendsto_const_nhds.sub tendsto_inv_atTop_zero).const_mul C
  have hlim' : Tendsto g atTop (𝓝 n₀) :=
    hlim.congr' ((eventually_ge_atTop R).mono fun _ hr => heq hr)
  have hbulk : J / (A * R) = n₀ := by
    simpa only [C, ← div_eq_mul_inv, div_div] using tendsto_nhds_unique hglim hlim'
  calc
    J = n₀ * (A * R) := (div_eq_iff (mul_ne_zero hA hR.ne')).1 hbulk
    _ = 4 * Real.pi * D * R * n₀ := mul_comm _ _

/-- **Steady radial current with an interaction potential** (Debye 1942): let `D, kT, R > 0`, let
`U` have derivative `U'(r)` within `[R, ∞)` at every `r ≥ R`, let `U(r) → 0` as `r → ∞`, and let
`r ↦ e^{U(r)/kT} r^{-2}` be integrable on `(R, ∞)`. For every real asymptotic value `n₀` (without
restricting `n` to be nonnegative), there is a steady radial profile `n` with some current `J`,
`n(R) = 0` and `n(r) → n₀`, and every such profile satisfies `J = 4π D β n₀` with
`1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr` (so `J = 0` at `n₀ = 0`). When `n` is a nonnegative density
with positive bulk density `n₀ > 0`, the quotient `k_D = J / n₀ = 4π D β` is the
diffusion-limited rate constant.

Source: Debye (1942), equation (5) and Appendix. -/
public theorem current_eq (D kT R : ℝ) (hD : 0 < D) (hkT : 0 < kT) (hR : 0 < R)
    (U U' : ℝ → ℝ) (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r)
    (hU0 : Tendsto U atTop (𝓝 0))
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) (n₀ : ℝ) :
    (∃ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile D kT R U' n J ∧ n R = 0 ∧
        Tendsto n atTop (𝓝 n₀)) ∧
      ∀ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile D kT R U' n J → n R = 0 →
        Tendsto n atTop (𝓝 n₀) → J = 4 * Real.pi * D * n₀ / invBeta kT R U := by
  let f (r : ℝ) : ℝ := Real.exp (U r / kT) / r ^ 2
  let F (r : ℝ) : ℝ := ∫ t in R..r, f t
  let A : ℝ := 4 * Real.pi * D
  have hA_pos : 0 < A := by dsimp [A]; positivity
  -- Continuity of `f` on `[R, ∞)` and strict positivity of `invBeta`.
  have hU_cont : ContinuousOn U (Ici R) := fun r hr => (hU r hr).continuousWithinAt
  have hf_cont : ContinuousOn f (Ici R) := by
    have h1 : ContinuousOn (fun r => Real.exp (U r / kT)) (Ici R) :=
      Real.continuous_exp.comp_continuousOn (hU_cont.div_const kT)
    have h2 : ContinuousOn (fun r : ℝ => r ^ 2) (Ici R) :=
      (continuous_id.pow 2).continuousOn
    exact h1.div h2 fun r hr => pow_ne_zero 2 (hR.trans_le hr).ne'
  have hinvBeta_pos : 0 < invBeta kT R U := by
    unfold invBeta
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi R)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      dsimp [f]
      positivity
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    have hsupp : Function.support f ∩ Ioi R = Ioi R := by
      ext r
      simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro hr
      have hr0 : 0 < r := lt_trans hR hr
      dsimp [f]
      exact (div_pos (Real.exp_pos _) (sq_pos_of_pos hr0)).ne'
    rw [hsupp, Real.volume_Ioi]
    simp
  -- Derivative and improper limit of the antiderivative `F r = ∫ t in R..r, f t`.
  have hF_deriv : ∀ r, R ≤ r → HasDerivWithinAt F (f r) (Ici R) r := by
    intro r hr
    have hint_rr : IntervalIntegrable f volume R r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
        (hint.mono_set Ioc_subset_Ioi_self)
    rcases eq_or_lt_of_le hr with rfl | hlt
    · have hmeas : StronglyMeasurableAtFilter f (𝓝[>] R) volume :=
        ⟨Ioi R, self_mem_nhdsWithin, hint.aestronglyMeasurable⟩
      have hcont_gt : ContinuousWithinAt f (Ioi R) R :=
        (hf_cont R (le_refl R)).mono Ioi_subset_Ici_self
      exact intervalIntegral.integral_hasDerivWithinAt_right hint_rr hmeas hcont_gt
    · have hmeas : StronglyMeasurableAtFilter f (𝓝 r) volume :=
        ⟨Ioi R, Ioi_mem_nhds hlt, hint.aestronglyMeasurable⟩
      have hcont_at : ContinuousAt f r :=
        (hf_cont r hr).continuousAt (Ici_mem_nhds hlt)
      exact (intervalIntegral.integral_hasDerivAt_right hint_rr hmeas hcont_at).hasDerivWithinAt
  have hF_lim : Tendsto F atTop (𝓝 (invBeta kT R U)) :=
    intervalIntegral_tendsto_integral_Ioi R hint tendsto_id
  -- Limit of `exp (U r / kT)` and `exp (-(U r / kT))` as `r → ∞`.
  have hexp_pos_lim : Tendsto (fun r => Real.exp (U r / kT)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r => U r / kT) atTop (𝓝 0) := by
      simpa using hU0.div_const kT
    have h2 : Tendsto (fun r => Real.exp (U r / kT)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp h1
    rwa [Real.exp_zero] at h2
  have hexp_neg_lim : Tendsto (fun r => Real.exp (-(U r / kT))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r => -(U r / kT)) atTop (𝓝 0) := by
      simpa using (hU0.div_const kT).neg
    have h2 : Tendsto (fun r => Real.exp (-(U r / kT))) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp h1
    rwa [Real.exp_zero] at h2
  constructor
  · -- Existence: `J = A * n₀ / invBeta`, `n r = (n₀ / invBeta) * F r * exp (-(U r / kT))`.
    let J : ℝ := A * n₀ / invBeta kT R U
    let c : ℝ := n₀ / invBeta kT R U
    let n (r : ℝ) : ℝ := c * F r * Real.exp (-(U r / kT))
    let n' (r : ℝ) : ℝ := c / r ^ 2 - n r * U' r / kT
    refine ⟨n, J, ⟨n', fun r hr => ?_⟩, ?_, ?_⟩
    · have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      have hd_exp : HasDerivWithinAt (fun t => Real.exp (-(U t / kT)))
          (Real.exp (-(U r / kT)) * (-(U' r / kT))) (Ici R) r :=
        ((hU r hr).div_const kT).neg.exp
      have hd_cF : HasDerivWithinAt (fun t => c * F t) (c * f r) (Ici R) r :=
        (hF_deriv r hr).const_mul c
      have hd_n := hd_cF.mul hd_exp
      have hval : c * f r * Real.exp (-(U r / kT)) +
          c * F r * (Real.exp (-(U r / kT)) * -(U' r / kT)) = n' r := by
        dsimp [n', n, f]
        have hmul_exp : Real.exp (U r / kT) * Real.exp (-(U r / kT)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h1 : c * (Real.exp (U r / kT) / r ^ 2) * Real.exp (-(U r / kT)) = c / r ^ 2 := by
          calc
            c * (Real.exp (U r / kT) / r ^ 2) * Real.exp (-(U r / kT))
                = c * (Real.exp (U r / kT) * Real.exp (-(U r / kT))) / r ^ 2 := by ring
            _ = c * 1 / r ^ 2 := by rw [hmul_exp]
            _ = c / r ^ 2 := by ring
        rw [h1]
        ring
      rw [hval] at hd_n
      refine ⟨hd_n, ?_⟩
      dsimp [n', J, c, A]
      field_simp [hr0, hinvBeta_pos.ne']
      ring
    · simp [n, F]
    · have h1 : Tendsto (fun r => c * F r) atTop (𝓝 (c * invBeta kT R U)) :=
        hF_lim.const_mul c
      have h2 := h1.mul hexp_neg_lim
      have hval : c * invBeta kT R U * 1 = n₀ := by
        dsimp [c]
        field_simp [hinvBeta_pos.ne']
      rw [hval] at h2
      exact h2
  · -- Uniqueness via integrating factor `w r = n r * exp (U r / kT)`.
    intro n J ⟨n', hn'⟩ hnR hlim
    let w (r : ℝ) : ℝ := n r * Real.exp (U r / kT)
    let g (r : ℝ) : ℝ := J / A * F r
    have hw_deriv : ∀ r, R ≤ r → HasDerivWithinAt w (J / A * f r) (Ici R) r := by
      intro r hr
      obtain ⟨hdn, hcurr⟩ := hn' r hr
      have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      have hd_exp : HasDerivWithinAt (fun t => Real.exp (U t / kT))
          (Real.exp (U r / kT) * (U' r / kT)) (Ici R) r :=
        ((hU r hr).div_const kT).exp
      have hdw := hdn.mul hd_exp
      have hsum_eq : n' r + n r * U' r / kT = J / (A * r ^ 2) := by
        apply (eq_div_iff (mul_ne_zero hA_pos.ne' (pow_ne_zero 2 hr0))).2
        calc
          (n' r + n r * U' r / kT) * (A * r ^ 2)
              = 4 * Real.pi * r ^ 2 * D * (n' r + n r * U' r / kT) := by dsimp [A]; ring
          _ = J := hcurr
      have hval : n' r * Real.exp (U r / kT) + n r * (Real.exp (U r / kT) * (U' r / kT)) =
          J / A * f r := by
        have h1 : n' r * Real.exp (U r / kT) + n r * (Real.exp (U r / kT) * (U' r / kT)) =
            (n' r + n r * U' r / kT) * Real.exp (U r / kT) := by ring
        rw [h1, hsum_eq]
        dsimp [f]
        field_simp [hA_pos.ne', hr0]
      rwa [hval] at hdw
    have hg_deriv : ∀ r, R ≤ r → HasDerivWithinAt g (J / A * f r) (Ici R) r :=
      fun r hr => (hF_deriv r hr).const_mul (J / A)
    have heq : EqOn w g (Ici R) := by
      refine (convex_Ici R).eqOn_of_fderivWithin_eq
        (fun r hr => (hw_deriv r hr).differentiableWithinAt)
        (fun r hr => (hg_deriv r hr).differentiableWithinAt) (uniqueDiffOn_Ici R) ?_ (le_refl R) ?_
      · intro r hr
        have hu := uniqueDiffOn_Ici R r hr
        rw [(hw_deriv r hr).hasFDerivWithinAt.fderivWithin hu,
          (hg_deriv r hr).hasFDerivWithinAt.fderivWithin hu]
      · simp [w, g, F, hnR]
    have hw_lim : Tendsto w atTop (𝓝 n₀) := by
      simpa [w] using hlim.mul hexp_pos_lim
    have hg_lim : Tendsto g atTop (𝓝 (J / A * invBeta kT R U)) :=
      hF_lim.const_mul (J / A)
    have hw_lim' : Tendsto g atTop (𝓝 n₀) :=
      hw_lim.congr' ((eventually_ge_atTop R).mono fun _ hr => heq hr)
    have hbulk : J / A * invBeta kT R U = n₀ := tendsto_nhds_unique hg_lim hw_lim'
    dsimp [A] at hbulk ⊢
    apply (eq_div_iff hinvBeta_pos.ne').2
    have hA_ne : 4 * Real.pi * D ≠ 0 := hA_pos.ne'
    have hmul : J * invBeta kT R U / (4 * Real.pi * D) = n₀ := by
      rwa [div_mul_eq_mul_div] at hbulk
    have hmul2 := (div_eq_iff hA_ne).1 hmul
    linarith

end WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted
