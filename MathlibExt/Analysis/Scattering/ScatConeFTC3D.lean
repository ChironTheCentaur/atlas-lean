/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The contracting FTC on segments of fixed scattering length (rung 5b, part 1)

This is the one-dimensional part of the collar Poincaré estimate (lemma 5b of the tensor
rigidity plan). It does not use any scattering definitions.

## Main results

* `cone_ftc`: if `w' = h + b w` on `[0, L]` with `b` continuous and `κ ≤ Re b`, then
  `‖w 0‖ ≤ e^{-κ L} ‖w L‖ + ∫₀ᴸ e^{-κ s} ‖h s‖ ds`. Here `b = F γ_x + a` is the conjugation weight
  plus the acceleration term, so `κ` is the cone margin minus the acceleration bound. The ODE
  grows toward larger `s`, which is the contraction toward larger `x`.
* `cone_ftc_sq`: the squared form, `‖w 0‖² ≤ 2e^{-2κL}‖w L‖² + (2/κ) ∫₀ᴸ e^{-κ s}‖h s‖² ds`, for
  `κ > 0`.
* `cone_l2_of_pointwise` and `cone_l2`: the `L²` form over a set `S` and shift maps `T s` whose
  pushforward of `μ|S` is at most `J • μ|S`:
  `∫⁻_S ‖W‖² ≤ 2J e^{-2κL} ∫⁻_S ‖W‖² + (2J/κ²) ∫⁻_S ‖H‖²`.
* `cone_l2_absorb`: when `2J e^{-2κL} ≤ 1/2` and `∫⁻_S ‖W‖² < ∞`, `∫⁻_S ‖W‖² ≤ (4J/κ²) ∫⁻_S ‖H‖²`.

## Controls

* `cone_ftc_wrong_sign`: with the opposite sign, `w' = h − b w`, the bound fails (`w = e^{-s}`).
* `cone_ftc_margin_needed`: the first term cannot be `e^{-(κ + c)L}` for any `c > 0` when
  `Re b ≥ κ` is all that is known (`w = e^{κ s}`). So with an acceleration term `|a| ≤ C_acc`, the
  rate is `κ_cone − C_acc`.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

open MeasureTheory Set Real intervalIntegral
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.ScatConeFTC3D

/-- The integrating factor `E s = exp (-∫₀ˢ b)`. -/
noncomputable def intFactor (b : ℝ → ℂ) (s : ℝ) : ℂ := Complex.exp (-∫ t in (0 : ℝ)..s, b t)

theorem hasDerivAt_intFactor {b : ℝ → ℂ} (hb : Continuous b) (s : ℝ) :
    HasDerivAt (intFactor b) (intFactor b s * -b s) s := by
  have h1 : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, b t) (b s) s :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  exact (h1.neg).cexp

theorem continuous_intFactor {b : ℝ → ℂ} (hb : Continuous b) : Continuous (intFactor b) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_intFactor hb s).continuousAt

theorem intFactor_zero (b : ℝ → ℂ) : intFactor b 0 = 1 := by simp [intFactor]

theorem norm_intFactor_le {b : ℝ → ℂ} {κ L : ℝ} (hb : Continuous b)
    (hbκ : ∀ s ∈ Icc (0 : ℝ) L, κ ≤ (b s).re) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) L) :
    ‖intFactor b s‖ ≤ Real.exp (-(κ * s)) := by
  rw [intFactor, Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, neg_le_neg_iff]
  have hre : (∫ t in (0 : ℝ)..s, b t).re = ∫ t in (0 : ℝ)..s, (b t).re := by
    have := (Complex.reCLM).intervalIntegral_comp_comm (hb.intervalIntegrable (μ := volume) 0 s)
    simpa using this.symm
  rw [hre]
  have hmono : ∫ t in (0 : ℝ)..s, κ ≤ ∫ t in (0 : ℝ)..s, (b t).re :=
    intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const
      ((Complex.continuous_re.comp hb).intervalIntegrable _ _)
      (fun t ht => hbκ t ⟨ht.1, ht.2.trans hs.2⟩)
  simpa [mul_comm] using hmono

/-- **The contracting FTC on a segment.** If `w' = h + b w` on `(0, L)`, with `w` and `h`
continuous on `[0, L]`, `b` continuous and `κ ≤ Re b` on `[0, L]`, then
`‖w 0‖ ≤ e^{-κ L}‖w L‖ + ∫₀ᴸ e^{-κ s}‖h s‖ ds`. -/
theorem cone_ftc {w h b : ℝ → ℂ} {κ L : ℝ} (hL : 0 ≤ L) (hb : Continuous b)
    (hbκ : ∀ s ∈ Icc (0 : ℝ) L, κ ≤ (b s).re) (hw : ContinuousOn w (Icc 0 L))
    (hh : ContinuousOn h (Icc 0 L)) (hd : ∀ s ∈ Ioo (0 : ℝ) L, HasDerivAt w (h s + b s * w s) s) :
    ‖w 0‖ ≤ Real.exp (-(κ * L)) * ‖w L‖ + ∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖h s‖ := by
  set E := intFactor b
  have hE := continuous_intFactor hb
  -- (E w)' = E h
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) L,
      HasDerivWithinAt (fun s => E s * w s) (E s * h s) (Ioi s) s := by
    intro s hs
    have := (hasDerivAt_intFactor hb s).mul (hd s hs)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    ring
  have hint : IntervalIntegrable (fun s => E s * h s) volume 0 L :=
    ((hE.continuousOn).mul hh).intervalIntegrable_of_Icc hL
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hL
    ((hE.continuousOn).mul hw) hderiv hint
  have hw0 : w 0 = E L * w L - ∫ s in (0 : ℝ)..L, E s * h s := by
    rw [hftc]; simp [E, intFactor_zero]
  have hEL := norm_intFactor_le hb hbκ ⟨hL, le_rfl⟩
  have hnorm : ‖∫ s in (0 : ℝ)..L, E s * h s‖ ≤ ∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖h s‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hL).trans ?_
    refine intervalIntegral.integral_mono_on hL ?_ ?_ ?_
    · exact ((hE.continuousOn.mul hh).norm).intervalIntegrable_of_Icc hL
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
        hh.norm).intervalIntegrable_of_Icc hL
    · intro s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_intFactor_le hb hbκ hs) (norm_nonneg _)
  rw [hw0]
  calc ‖E L * w L - ∫ s in (0 : ℝ)..L, E s * h s‖
      ≤ ‖E L * w L‖ + ‖∫ s in (0 : ℝ)..L, E s * h s‖ := norm_sub_le _ _
    _ ≤ Real.exp (-(κ * L)) * ‖w L‖ + ∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖h s‖ := by
        rw [norm_mul]
        gcongr

/-- Cauchy–Schwarz with a nonnegative weight on `[0, L]`, by the discriminant. -/
theorem sq_integral_mul_le {f g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ContinuousOn f (Icc 0 L))
    (hg : ContinuousOn g (Icc 0 L)) (hf0 : ∀ s ∈ Icc (0 : ℝ) L, 0 ≤ f s) :
    (∫ s in (0 : ℝ)..L, f s * g s) ^ 2 ≤
      (∫ s in (0 : ℝ)..L, f s) * ∫ s in (0 : ℝ)..L, f s * g s ^ 2 := by
  have i1 : IntervalIntegrable f volume 0 L := hf.intervalIntegrable_of_Icc hL
  have i2 : IntervalIntegrable (fun s => f s * g s) volume 0 L :=
    (hf.mul hg).intervalIntegrable_of_Icc hL
  have i3 : IntervalIntegrable (fun s => f s * g s ^ 2) volume 0 L :=
    (hf.mul (hg.pow 2)).intervalIntegrable_of_Icc hL
  have key : ∀ t : ℝ, 0 ≤ (∫ s in (0 : ℝ)..L, f s) * (t * t) +
      (-2 * ∫ s in (0 : ℝ)..L, f s * g s) * t + ∫ s in (0 : ℝ)..L, f s * g s ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..L, f s * (g s - t) ^ 2 :=
      intervalIntegral.integral_nonneg hL fun s hs => mul_nonneg (hf0 s hs) (sq_nonneg _)
    have hexp : ∫ s in (0 : ℝ)..L, f s * (g s - t) ^ 2 =
        (∫ s in (0 : ℝ)..L, f s * g s ^ 2) - 2 * t * (∫ s in (0 : ℝ)..L, f s * g s) +
          t ^ 2 * ∫ s in (0 : ℝ)..L, f s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub i3 (i2.const_mul _),
        ← intervalIntegral.integral_add (i3.sub (i2.const_mul _)) (i1.const_mul _)]
      congr 1; funext s; ring
    rw [hexp] at hnn
    nlinarith [hnn]
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith [hd]

theorem integral_exp_neg_le {κ L : ℝ} (hκ : 0 < κ) :
    ∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) ≤ 1 / κ := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun s => -Real.exp (-(κ * s)) / κ) (Real.exp (-(κ * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -(κ * s)) (-κ) s := by
      convert (hasDerivAt_id s).const_mul (-κ) using 1
      · funext x; simp
      · simp
    have h3 := (h1.exp.neg).div_const κ
    convert h3 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable _ _)]
  have := Real.exp_pos (-(κ * L))
  simp only [mul_zero, neg_zero, Real.exp_zero]
  rw [div_sub_div_same, div_le_div_iff_of_pos_right hκ]
  linarith

theorem continuous_exp_neg_mul (κ : ℝ) : Continuous fun s : ℝ => Real.exp (-(κ * s)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id).neg

/-- **The contracting FTC, squared.** For `κ > 0`,
`‖w 0‖² ≤ 2 e^{-2κL}‖w L‖² + (2/κ) ∫₀ᴸ e^{-κ s}‖h s‖² ds`. -/
theorem cone_ftc_sq {w h b : ℝ → ℂ} {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) (hb : Continuous b)
    (hbκ : ∀ s ∈ Icc (0 : ℝ) L, κ ≤ (b s).re) (hw : ContinuousOn w (Icc 0 L))
    (hh : ContinuousOn h (Icc 0 L)) (hd : ∀ s ∈ Ioo (0 : ℝ) L, HasDerivAt w (h s + b s * w s) s) :
    ‖w 0‖ ^ 2 ≤ 2 * Real.exp (-(2 * κ * L)) * ‖w L‖ ^ 2 +
      2 / κ * ∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖h s‖ ^ 2 := by
  have h1 := cone_ftc hL hb hbκ hw hh hd
  set A := Real.exp (-(κ * L)) * ‖w L‖
  set X := ∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖h s‖
  set Y := ∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖h s‖ ^ 2
  have hcs : X ^ 2 ≤ (∫ s in (0 : ℝ)..L, Real.exp (-(κ * s))) * Y :=
    sq_integral_mul_le hL (continuous_exp_neg_mul κ).continuousOn hh.norm
      (fun s _ => (Real.exp_pos _).le)
  have hI := integral_exp_neg_le (L := L) hκ
  have hY : 0 ≤ Y := intervalIntegral.integral_nonneg hL fun s _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hX2 : X ^ 2 ≤ 1 / κ * Y := hcs.trans (mul_le_mul_of_nonneg_right hI hY)
  have hA2 : A ^ 2 = Real.exp (-(2 * κ * L)) * ‖w L‖ ^ 2 := by
    simp only [A, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have h0 : 0 ≤ ‖w 0‖ := norm_nonneg _
  have hsq : ‖w 0‖ ^ 2 ≤ (A + X) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have : (A + X) ^ 2 ≤ 2 * A ^ 2 + 2 * X ^ 2 := by nlinarith [sq_nonneg (A - X)]
  have e : 2 / κ * Y = 2 * (1 / κ * Y) := by ring
  rw [e]
  nlinarith [hA2]

/-! ### The `L²` form over a shift-invariant set -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **`L²` form, from the pointwise squared bound.** `T s` are the shift maps
`p ↦ p + s γ̇(p)`. The Jacobian hypothesis is that the pushforward of `μ|S` under each `T s`,
`s ∈ [0, L]`, is at most `J • μ|S`; it holds when `S` is invariant under the shifts and their
Jacobian is at most `J`. -/
theorem cone_l2_of_pointwise [SFinite μ] {S : Set X} (hS : MeasurableSet S) {T : ℝ → X → X}
    (hT : Measurable fun q : ℝ × X => T q.1 q.2) {W H : X → ℂ} (hW : Measurable W)
    (hH : Measurable H) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) {J : ℝ≥0∞}
    (hJ : ∀ s ∈ Icc (0 : ℝ) L, (μ.restrict S).map (T s) ≤ J • μ.restrict S)
    (hpt : ∀ p ∈ S, ‖W p‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ‖W (T L p)‖ₑ ^ 2 +
      ENNReal.ofReal (2 / κ) *
        ∫⁻ s in Ioc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-(κ * s))) * ‖H (T s p)‖ₑ ^ 2) :
    ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ ≤
      J * ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ +
        J * ENNReal.ofReal (2 / κ ^ 2) * ∫⁻ p in S, ‖H p‖ₑ ^ 2 ∂μ := by
  have hTs : ∀ s, Measurable (T s) := fun s => hT.comp (measurable_const.prodMk measurable_id)
  have hW2 : Measurable fun p => ‖W p‖ₑ ^ 2 := hW.eNorm.pow_const 2
  have hH2 : Measurable fun p => ‖H p‖ₑ ^ 2 := hH.eNorm.pow_const 2
  -- the shift bound for a measurable nonnegative function
  have shift : ∀ s ∈ Icc (0 : ℝ) L, ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ p in S, g (T s p) ∂μ ≤ J * ∫⁻ p in S, g p ∂μ := by
    intro s hs g hg
    rw [← lintegral_map hg (hTs s)]
    calc ∫⁻ p, g p ∂(μ.restrict S).map (T s) ≤ ∫⁻ p, g p ∂(J • μ.restrict S) :=
          lintegral_mono' (hJ s hs) le_rfl
      _ = J * ∫⁻ p in S, g p ∂μ := by rw [lintegral_smul_measure, smul_eq_mul]
  set a := ENNReal.ofReal (2 * Real.exp (-(2 * κ * L)))
  set c := ENNReal.ofReal (2 / κ)
  set e : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(κ * s)))
  have he : Measurable e := ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul κ).measurable
  have hjoint : Measurable fun q : X × ℝ => e q.2 * ‖H (T q.2 q.1)‖ₑ ^ 2 :=
    (he.comp measurable_snd).mul (hH2.comp (hT.comp measurable_swap))
  calc ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ p in S, (a * ‖W (T L p)‖ₑ ^ 2 +
          c * ∫⁻ s in Ioc (0 : ℝ) L, e s * ‖H (T s p)‖ₑ ^ 2) ∂μ := setLIntegral_mono' hS hpt
    _ = a * ∫⁻ p in S, ‖W (T L p)‖ₑ ^ 2 ∂μ +
          c * ∫⁻ p in S, (∫⁻ s in Ioc (0 : ℝ) L, e s * ‖H (T s p)‖ₑ ^ 2) ∂μ := by
        have hWT : Measurable fun p => ‖W (T L p)‖ₑ ^ 2 := hW2.comp (hTs L)
        rw [lintegral_add_left (hWT.const_mul a), lintegral_const_mul a hWT,
          lintegral_const_mul c hjoint.lintegral_prod_right']
    _ = a * ∫⁻ p in S, ‖W (T L p)‖ₑ ^ 2 ∂μ +
          c * ∫⁻ s in Ioc (0 : ℝ) L, (∫⁻ p in S, e s * ‖H (T s p)‖ₑ ^ 2 ∂μ) := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
    _ ≤ a * (J * ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ) +
          c * ∫⁻ s in Ioc (0 : ℝ) L, e s * (J * ∫⁻ p in S, ‖H p‖ₑ ^ 2 ∂μ) := by
        gcongr a * ?_ + c * ?_
        · exact shift L ⟨hL, le_rfl⟩ _ hW2
        · refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hHT : Measurable fun p => ‖H (T s p)‖ₑ ^ 2 := hH2.comp (hTs s)
          rw [lintegral_const_mul _ hHT]
          gcongr
          exact shift s ⟨hs.1.le, hs.2⟩ _ hH2
    _ ≤ a * (J * ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ) +
          c * (ENNReal.ofReal (1 / κ) * (J * ∫⁻ p in S, ‖H p‖ₑ ^ 2 ∂μ)) := by
        gcongr
        rw [lintegral_mul_const _ he]
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hL]
        · exact ENNReal.ofReal_le_ofReal (integral_exp_neg_le hκ)
        · exact (continuous_exp_neg_mul κ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact Filter.Eventually.of_forall fun s => (Real.exp_pos _).le
    _ = J * a * ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ +
          J * ENNReal.ofReal (2 / κ ^ 2) * ∫⁻ p in S, ‖H p‖ₑ ^ 2 ∂μ := by
        have hc : c * ENNReal.ofReal (1 / κ) = ENNReal.ofReal (2 / κ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
        rw [← hc]; ring

/-- **Absorption.** If the first coefficient is at most `1/2` and `∫⁻_S ‖W‖² < ∞`, then
`∫⁻_S ‖W‖² ≤ 2 B`, where `B` is the second term. -/
theorem absorb {Q a B : ℝ≥0∞} (hQ : Q ≠ ∞) (ha : a ≤ 2⁻¹) (h : Q ≤ a * Q + B) : Q ≤ 2 * B := by
  have h2 : Q + Q ≤ Q + 2 * B := by
    calc Q + Q = 2 * Q := (two_mul Q).symm
      _ ≤ 2 * (a * Q + B) := by gcongr
      _ ≤ 2 * (2⁻¹ * Q + B) := by gcongr
      _ = Q + 2 * B := by
        rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]
  exact ENNReal.le_of_add_le_add_left hQ h2

/-- **The `L²` contracting FTC over a shift-invariant set.** Along each segment
`s ↦ T s p`, `p ∈ S`, the field `W` satisfies `d/ds W(T s p) = H(T s p) + b p s · W(T s p)` with
`κ ≤ Re (b p s)`. Then
`∫⁻_S ‖W‖² ≤ 2J e^{-2κL} ∫⁻_S ‖W‖² + (2J/κ²) ∫⁻_S ‖H‖²`. -/
theorem cone_l2 [SFinite μ] {S : Set X} (hS : MeasurableSet S) {T : ℝ → X → X}
    (hT : Measurable fun q : ℝ × X => T q.1 q.2) (hT0 : ∀ p, T 0 p = p) {W H : X → ℂ}
    (hW : Measurable W) (hH : Measurable H) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) {J : ℝ≥0∞}
    (hJ : ∀ s ∈ Icc (0 : ℝ) L, (μ.restrict S).map (T s) ≤ J • μ.restrict S)
    (b : X → ℝ → ℂ) (hb : ∀ p ∈ S, Continuous (b p))
    (hbκ : ∀ p ∈ S, ∀ s ∈ Icc (0 : ℝ) L, κ ≤ (b p s).re)
    (hWc : ∀ p ∈ S, ContinuousOn (fun s => W (T s p)) (Icc 0 L))
    (hHc : ∀ p ∈ S, ContinuousOn (fun s => H (T s p)) (Icc 0 L))
    (hd : ∀ p ∈ S, ∀ s ∈ Ioo (0 : ℝ) L,
      HasDerivAt (fun s => W (T s p)) (H (T s p) + b p s * W (T s p)) s) :
    ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ ≤
      J * ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ +
        J * ENNReal.ofReal (2 / κ ^ 2) * ∫⁻ p in S, ‖H p‖ₑ ^ 2 ∂μ := by
  refine cone_l2_of_pointwise hS hT hW hH hκ hL hJ fun p hp => ?_
  have hr := cone_ftc_sq hκ hL (hb p hp) (hbκ p hp) (hWc p hp) (hHc p hp) (hd p hp)
  simp only [hT0] at hr
  have hint : IntegrableOn (fun s => Real.exp (-(κ * s)) * ‖H (T s p)‖ ^ 2) (Ioc 0 L) :=
    (((continuous_exp_neg_mul κ).continuousOn.mul
      ((hHc p hp).norm.pow 2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hlin : ∫⁻ s in Ioc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-(κ * s))) * ‖H (T s p)‖ₑ ^ 2 =
      ENNReal.ofReal (∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖H (T s p)‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hL, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    congr 1; funext s
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlin, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)]
  · exact ENNReal.ofReal_le_ofReal hr
  · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun s _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- **Absorbed `L²` form.** Under the hypotheses of `cone_l2`, if `2J e^{-2κL} ≤ 1/2` and
`∫⁻_S ‖W‖² < ∞`, then `∫⁻_S ‖W‖² ≤ 2 · (2J/κ²) ∫⁻_S ‖H‖²`. -/
theorem cone_l2_absorb [SFinite μ] {S : Set X} (hS : MeasurableSet S) {T : ℝ → X → X}
    (hT : Measurable fun q : ℝ × X => T q.1 q.2) (hT0 : ∀ p, T 0 p = p) {W H : X → ℂ}
    (hW : Measurable W) (hH : Measurable H) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) {J : ℝ≥0∞}
    (hJ : ∀ s ∈ Icc (0 : ℝ) L, (μ.restrict S).map (T s) ≤ J • μ.restrict S)
    (b : X → ℝ → ℂ) (hb : ∀ p ∈ S, Continuous (b p))
    (hbκ : ∀ p ∈ S, ∀ s ∈ Icc (0 : ℝ) L, κ ≤ (b p s).re)
    (hWc : ∀ p ∈ S, ContinuousOn (fun s => W (T s p)) (Icc 0 L))
    (hHc : ∀ p ∈ S, ContinuousOn (fun s => H (T s p)) (Icc 0 L))
    (hd : ∀ p ∈ S, ∀ s ∈ Ioo (0 : ℝ) L,
      HasDerivAt (fun s => W (T s p)) (H (T s p) + b p s * W (T s p)) s)
    (hsmall : J * ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) ≤ 2⁻¹)
    (hfin : ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∫⁻ p in S, ‖W p‖ₑ ^ 2 ∂μ ≤ 2 * (J * ENNReal.ofReal (2 / κ ^ 2) * ∫⁻ p in S, ‖H p‖ₑ ^ 2 ∂μ) :=
  absorb hfin hsmall (cone_l2 hS hT hT0 hW hH hκ hL hJ b hb hbκ hWc hHc hd)

/-! ### Controls -/

/-- **Control: the sign matters.** With `w' = h − b w` (`b = 1`, `h = 0`, `w = e^{-s}`), the
bound of `cone_ftc` fails for every `L > 0`. -/
theorem cone_ftc_wrong_sign {L : ℝ} (hL : 0 < L) :
    ¬ (‖Complex.exp (-(0 : ℝ))‖ ≤ Real.exp (-(1 * L)) * ‖Complex.exp (-(L : ℂ))‖ +
      ∫ s in (0 : ℝ)..L, Real.exp (-(1 * s)) * ‖(0 : ℂ)‖) := by
  rw [Complex.norm_exp, Complex.norm_exp]
  simp only [Complex.ofReal_zero, neg_zero, Complex.zero_re, Real.exp_zero, Complex.neg_re,
    Complex.ofReal_re, one_mul, norm_zero, mul_zero, intervalIntegral.integral_zero, add_zero]
  rw [← Real.exp_add, not_le, Real.exp_lt_one_iff]
  linarith

/-- The ODE of the wrong-sign control: `w = e^{-s}` solves `w' = 0 − 1 · w`. -/
theorem cone_ftc_wrong_sign_ode (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ))) (0 - 1 * Complex.exp (-(s : ℂ))) s := by
  have := (((hasDerivAt_id s).ofReal_comp).neg).cexp
  simpa using this

/-- **Control: the rate is the lower bound of `Re b`, no better.** `w = e^{κ s}` solves
`w' = 0 + κ w`, so `Re b = κ`. For every `c > 0` and `L > 0`, the bound with `e^{-(κ + c)L}` in
place of `e^{-κ L}` fails. So an acceleration term `|a| ≤ C_acc` costs `C_acc` in the rate. -/
theorem cone_ftc_margin_needed {κ c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    HasDerivAt (fun s : ℝ => Complex.exp ((κ : ℂ) * s))
      (0 + κ * Complex.exp ((κ : ℂ) * (0 : ℝ))) 0 ∧
    ¬ (‖Complex.exp ((κ : ℂ) * (0 : ℝ))‖ ≤
      Real.exp (-((κ + c) * L)) * ‖Complex.exp ((κ : ℂ) * L)‖ +
      ∫ s in (0 : ℝ)..L, Real.exp (-((κ + c) * s)) * ‖(0 : ℂ)‖) := by
  constructor
  · have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (κ : ℂ)).cexp
    simpa [mul_comm] using this
  · rw [Complex.norm_exp, Complex.norm_exp]
    simp only [Complex.ofReal_zero, mul_zero, Complex.zero_re, Real.exp_zero, norm_zero,
      intervalIntegral.integral_zero, add_zero, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← Real.exp_add, not_le, Real.exp_lt_one_iff]
    nlinarith

end MathlibExt.Analysis.Scattering.ScatConeFTC3D
