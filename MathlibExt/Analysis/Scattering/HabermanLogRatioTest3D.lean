/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Haberman `W^{1,3}` Calderón (AH93): the log-ratio test from `γ ∈ W^{1,3}`

The AH93 capstone takes `f_i = ½ log γ_i` with weak gradient `a_i`, and the Alessandrini test
`w = G h` (`G = g₁g₂`, `h = log g₁ - log g₂`, `g_i = γ_i^{1/2}`) through a list of regularity
hypotheses. This file derives all of them from the conductivities themselves.

## Hypotheses on a conductivity (`HabConductivityW13 γ dγ c C R`)

`γ` measurable, `c ≤ γ ≤ C` with `0 < c`, `γ = 1` and `dγ = 0` outside the ball of radius `R`
(Haberman extends `γ` by `1` off `Ω`), `dγ` measurable with `dγ ∈ L³`, and `dγ` a weak gradient
of `γ`. (In `ℝ³`, `W^{1,3}` does not embed in `L^∞`; the bound `γ ≤ C` is the standing
assumption under which the DtN map is defined.)

## Main results (0 hypotheses beyond the above)

* `hasWeakGrad_comp_Icc`: the weak chain rule `∇(S ∘ f) = S'(f) ∇f` when `f` takes values in
  `[lo, hi]` and `S` is smooth on an open set containing `[lo, hi]` (so `S = log` is allowed).
* `HabConductivityW13.hasWeakGrad_habF`: `∇(½ log γ) = (2γ)⁻¹ ∇γ` weakly, plus the `L¹`, `L²`,
  `L³` and support facts for `a = (2γ)⁻¹ ∇γ`.
* `hasWeakGrad_habW`: `∇(G h) = G (h (a₁ + a₂) + (a₁ - a₂))` weakly, from the chain rule for
  `exp` and the weak product rule of `HabermanBrownProduct3D`.
* `habermanLogRatioTest_of_W13`: every regularity hypothesis of the AH93 capstone
  (`HabermanLogRatioTestData`), with `G = exp (f₁ + f₂) = √γ₁ √γ₂` (`habG_eq_sqrt_mul_sqrt`).
* `HabConductivityW13.habCond`: the data link's `HabCond` (`g = 1 + (√γ - 1)`) for the same
  `a`, via `HabermanBrownConductivity3D.habCond_of_exp`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal Convolution

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the weak chain rule on an interval -/

section Chain

open ContinuousLinearMap

/-- A pointwise upper bound passes to the mollification. -/
theorem molT_le {g : R3 → ℝ} (hg : LocallyIntegrable g volume) {b : ℝ} (hb : ∀ x, g x ≤ b)
    (φ : ContDiffBump (0 : R3)) (x : R3) : molT φ g x ≤ b := by
  have hex := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    φ.continuous_normed hg x
  have hint : Integrable (fun t => φ.normed volume t * g (x - t)) volume := by
    simpa [lsmul_apply] using hex.integrable
  rw [molT, convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  calc ∫ t, φ.normed volume t * g (x - t) ≤ ∫ t, φ.normed volume t * b :=
      integral_mono hint (φ.integrable_normed.mul_const b) fun t =>
        mul_le_mul_of_nonneg_left (hb _) (φ.nonneg_normed t)
    _ = b := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- **Weak chain rule on an interval.** If `lo ≤ f ≤ hi`, `f, ∇f ∈ L²`, and `S` is smooth on an
open `U ⊇ [lo, hi]` with `|S| ≤ M`, `|S'| ≤ L` on `[lo, hi]`, then `∇(S ∘ f) = S'(f) ∇f`
weakly. -/
theorem hasWeakGrad_comp_Icc {S : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {lo hi : ℝ}
    (hsub : Icc lo hi ⊆ U) (hS : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S U) {M L : ℝ}
    (hSb : ∀ t ∈ Icc lo hi, |S t| ≤ M) (hS' : ∀ t ∈ Icc lo hi, |deriv S t| ≤ L)
    {f : R3 → ℝ} {df : R3 → R3} (hf : MemLp f 2 volume) (hdf : MemLp df 2 volume)
    (hfw : HasWeakGrad f df) (hlo : ∀ x, lo ≤ f x) (hhi : ∀ x, f x ≤ hi) :
    HasWeakGrad (fun x => S (f x)) (fun x => deriv S (f x) • df x) := by
  intro φ hφ hφc e
  set m : ℕ → R3 → ℝ := fun n => molT (bumpSeq n) f with hm_def
  set G : ℕ → R3 → R3 := fun n => molG (bumpSeq n) df with hG_def
  have hfl : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hdfl : LocallyIntegrable df volume := hdf.locallyIntegrable (by norm_num)
  have hmc : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m n) := fun n => contDiff_molT _ hfl
  have hmd : ∀ n x, fderiv ℝ (m n) x e = inner ℝ (G n x) e := fun n x =>
    fderiv_molT_apply _ hfl hdfl hfw x e
  have hmI : ∀ n x, m n x ∈ Icc lo hi := fun n x =>
    ⟨le_molT hfl hlo _ x, molT_le hfl hhi _ x⟩
  have hfI : ∀ x, f x ∈ Icc lo hi := fun x => ⟨hlo x, hhi x⟩
  have hSd : ∀ t ∈ U, DifferentiableAt ℝ S t := fun t ht =>
    ((hS t ht).contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
  have hS'c : ContinuousOn (deriv S) U := hS.continuousOn_deriv_of_isOpen hU (by simp)
  have hScU : ContinuousOn S U := hS.continuousOn
  set h : ℕ → R3 → ℝ := fun n x => S (m n x) with hh_def
  have hhc : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h n) := fun n =>
    hS.comp_contDiff (hmc n) fun x => hsub (hmI n x)
  have hhd : ∀ n x, fderiv ℝ (h n) x e = deriv S (m n x) * inner ℝ (G n x) e := by
    intro n x
    have h1 : HasFDerivAt (m n) (fderiv ℝ (m n) x) x :=
      ((hmc n).differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (h n) (deriv S (m n x) • fderiv ℝ (m n) x) x :=
      ((hSd _ (hsub (hmI n x))).hasDerivAt).comp_hasFDerivAt x h1
    rw [h2.fderiv, smul_apply, smul_eq_mul, hmd]
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  have hid : ∀ n, ∫ x, h n x * fderiv ℝ φ x e =
      -∫ x, inner ℝ (G n x) e * (deriv S (m n x) * φ x) := by
    intro n
    have hdc : Continuous fun x => fderiv ℝ (h n) x e := continuous_fderiv_apply (hhc n) e
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hdc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (((hhc n).continuous.mul hφ1).integrable_of_hasCompactSupport hφ1c.mul_left)
      (((hhc n).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hhc n).differentiable (by simp) x)
      (fun x _ => hφ.differentiable (by simp) x)]
    congr 2; funext x; rw [hhd]; ring
  have hae := ae_tendsto_molT hfl
  have hdSm : ∀ n, Continuous fun x => deriv S (m n x) := fun n =>
    hS'c.comp_continuous (hmc n).continuous fun x => hsub (hmI n x)
  have hL : Tendsto (fun n => ∫ x, h n x * fderiv ℝ φ x e) atTop
      (𝓝 (∫ x, S (f x) * fderiv ℝ φ x e)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * |fderiv ℝ φ x e|)
      (fun n => ((hhc n).continuous.mul hφ1).aestronglyMeasurable) ?_ (fun n => ?_) ?_
    · have hc1 : HasCompactSupport fun x => |fderiv ℝ φ x e| :=
        hφ1c.comp_left (g := fun t : ℝ => |t|) abs_zero
      exact (hφ1.abs.const_mul _).integrable_of_hasCompactSupport hc1.mul_left
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hSb _ (hmI n x)) (abs_nonneg _)
    · filter_upwards [hae] with x hx
      have hc : ContinuousAt S (f x) := hScU.continuousAt (hU.mem_nhds (hsub (hfI x)))
      exact (hc.tendsto.comp hx).mul_const _
  have hφL : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hR := tendsto_integral_mul_of_L2
    (F := fun n x => inner ℝ (G n x) e) (f := fun x => inner ℝ (df x) e)
    (H := fun n x => deriv S (m n x) * φ x) (h := fun x => deriv S (f x) * φ x)
    (B := fun x => L * |φ x|)
    (fun n => ((continuous_molG hdfl n).inner continuous_const).aestronglyMeasurable)
    (memLp_inner_const hdf e) (tendsto_lintegral_inner_molG_sub hdf e)
    (fun n => ((hdSm n).mul hφ.continuous).aestronglyMeasurable)
    (hφL.abs.const_mul L)
    (fun n => Eventually.of_forall fun x => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hS' _ (hmI n x)) (abs_nonneg _))
    (by
      filter_upwards [hae] with x hx
      have hc : ContinuousAt (deriv S) (f x) := hS'c.continuousAt (hU.mem_nhds (hsub (hfI x)))
      exact (hc.tendsto.comp hx).mul_const _)
  have hlim := tendsto_nhds_unique hL (hR.neg.congr fun n => (hid n).symm)
  rw [hlim]
  congr 2; funext x
  rw [real_inner_smul_left]; ring

end Chain

/-! ## Section 2: linear algebra of weak gradients -/

section Linear

/-- Weak gradients are invariant under pointwise rewriting. -/
theorem HasWeakGrad.congr' {f f' : R3 → ℝ} {a a' : R3 → R3} (h : HasWeakGrad f a)
    (hf : ∀ x, f x = f' x) (ha : ∀ x, a x = a' x) : HasWeakGrad f' a' := by
  have e1 : f = f' := funext hf
  have e2 : a = a' := funext ha
  subst e1; subst e2; exact h

theorem HasWeakGrad.const_mul {f : R3 → ℝ} {a : R3 → R3} (h : HasWeakGrad f a) (k : ℝ) :
    HasWeakGrad (fun x => k * f x) (fun x => k • a x) := by
  intro φ hφ hφc e
  have := h φ hφ hφc e
  calc ∫ x, k * f x * fderiv ℝ φ x e = k * ∫ x, f x * fderiv ℝ φ x e := by
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ = -∫ x, inner ℝ (k • a x) e * φ x := by
        rw [this, mul_neg, ← integral_const_mul]
        congr 2; funext x; rw [real_inner_smul_left]; ring

theorem HasWeakGrad.add {f g : R3 → ℝ} {a b : R3 → R3} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hfw : HasWeakGrad f a) (hgw : HasWeakGrad g b) :
    HasWeakGrad (fun x => f x + g x) (fun x => a x + b x) := by
  intro φ hφ hφc e
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  have I1 := (HabermanBrownProduct3D.MemLp.memL2Loc hf).integrable hφ1 hφ1c
  have I2 := (HabermanBrownProduct3D.MemLp.memL2Loc hg).integrable hφ1 hφ1c
  have I3 := (HabermanBrownProduct3D.MemLp.memL2Loc (memLp_inner_const ha e)).integrable
    hφ.continuous hφc
  have I4 := (HabermanBrownProduct3D.MemLp.memL2Loc (memLp_inner_const hb e)).integrable
    hφ.continuous hφc
  have e1 : ∫ x, (f x + g x) * fderiv ℝ φ x e =
      (∫ x, f x * fderiv ℝ φ x e) + ∫ x, g x * fderiv ℝ φ x e := by
    rw [← integral_add I1 I2]; congr 1; funext x; ring
  have e2 : ∫ x, inner ℝ (a x + b x) e * φ x =
      (∫ x, inner ℝ (a x) e * φ x) + ∫ x, inner ℝ (b x) e * φ x := by
    rw [← integral_add I3 I4]; congr 1; funext x; rw [inner_add_left]; ring
  rw [e1, e2, hfw φ hφ hφc e, hgw φ hφ hφc e]; ring

theorem HasWeakGrad.sub {f g : R3 → ℝ} {a b : R3 → R3} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hfw : HasWeakGrad f a) (hgw : HasWeakGrad g b) :
    HasWeakGrad (fun x => f x - g x) (fun x => a x - b x) := by
  intro φ hφ hφc e
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  have I1 := (HabermanBrownProduct3D.MemLp.memL2Loc hf).integrable hφ1 hφ1c
  have I2 := (HabermanBrownProduct3D.MemLp.memL2Loc hg).integrable hφ1 hφ1c
  have I3 := (HabermanBrownProduct3D.MemLp.memL2Loc (memLp_inner_const ha e)).integrable
    hφ.continuous hφc
  have I4 := (HabermanBrownProduct3D.MemLp.memL2Loc (memLp_inner_const hb e)).integrable
    hφ.continuous hφc
  have e1 : ∫ x, (f x - g x) * fderiv ℝ φ x e =
      (∫ x, f x * fderiv ℝ φ x e) - ∫ x, g x * fderiv ℝ φ x e := by
    rw [← integral_sub I1 I2]; congr 1; funext x; ring
  have e2 : ∫ x, inner ℝ (a x - b x) e * φ x =
      (∫ x, inner ℝ (a x) e * φ x) - ∫ x, inner ℝ (b x) e * φ x := by
    rw [← integral_sub I3 I4]; congr 1; funext x; rw [inner_sub_left]; ring
  rw [e1, e2, hfw φ hφ hφc e, hgw φ hφ hφc e]; ring

/-- Subtracting a constant does not change a weak gradient. -/
theorem HasWeakGrad.sub_const {f : R3 → ℝ} {a : R3 → R3} (k : ℝ)
    (hf : MemLp (fun x => f x - k) 2 volume) (hfw : HasWeakGrad f a) :
    HasWeakGrad (fun x => f x - k) a := by
  intro φ hφ hφc e
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  have I1 := (HabermanBrownProduct3D.MemLp.memL2Loc hf).integrable hφ1 hφ1c
  have I2 : Integrable (fun x => k * fderiv ℝ φ x e) volume :=
    (hφ1.integrable_of_hasCompactSupport hφ1c).const_mul k
  have I3 : Integrable (fun x => f x * fderiv ℝ φ x e) volume :=
    (I1.add I2).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have e1 : ∫ x, (f x - k) * fderiv ℝ φ x e =
      (∫ x, f x * fderiv ℝ φ x e) - ∫ x, k * fderiv ℝ φ x e := by
    rw [← integral_sub I3 I2]; congr 1; funext x; ring
  rw [e1, integral_const_mul, integral_fderiv_apply_eq_zero hφ hφc e, mul_zero, sub_zero,
    hfw φ hφ hφc e]

end Linear

/-! ## Section 3: functions vanishing outside a ball -/

section Ball

variable {E : Type*} [NormedAddCommGroup E]

theorem eq_indicator_of_out {u : R3 → E} {R : ℝ} (hR : ∀ x, R < ‖x‖ → u x = 0) :
    u = (closedBall (0 : R3) R).indicator u := by
  funext x
  by_cases hx : x ∈ closedBall (0 : R3) R
  · simp [hx]
  · have hx' : R < ‖x‖ := by simpa using hx
    simp [hx, hR x hx']

/-- Vanishing outside a ball lowers the exponent. -/
theorem memLp_of_out {u : R3 → E} {R : ℝ} (hR : ∀ x, R < ‖x‖ → u x = 0) {p q : ℝ≥0∞}
    (hpq : p ≤ q) (hu : MemLp u q volume) : MemLp u p volume := by
  have hK := eq_indicator_of_out hR
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : R3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  rw [hK] at hu ⊢
  rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet] at hu ⊢
  exact hu.mono_exponent hpq

/-- A bounded measurable function vanishing outside a ball is in every `Lᵖ`. -/
theorem memLp_of_bound_out {u : R3 → E} {R : ℝ} (hR : ∀ x, R < ‖x‖ → u x = 0)
    (hm : AEStronglyMeasurable u volume) {K : ℝ} (hK : ∀ x, ‖u x‖ ≤ K) (p : ℝ≥0∞) :
    MemLp u p volume :=
  memLp_of_out hR le_top (memLp_top_of_bound hm K (Eventually.of_forall hK))

theorem hasCompactSupport_of_out {u : R3 → E} {R : ℝ} (hR : ∀ x, R < ‖x‖ → u x = 0) :
    HasCompactSupport u :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx =>
    hR x (by simpa using hx)

end Ball

/-! ## Section 4: one conductivity, `f = ½ log γ` -/

section One

/-- `f = ½ log γ`. -/
def habF (γ : R3 → ℝ) (x : R3) : ℝ := 1 / 2 * Real.log (γ x)

/-- `a = ∇f = (2γ)⁻¹ ∇γ`. -/
def habA (γ : R3 → ℝ) (dγ : R3 → R3) (x : R3) : R3 := (2 * γ x)⁻¹ • dγ x

/-- The bound `|log c| + |log C|` for `log` on `[c, C]`. -/
def habK (c C : ℝ) : ℝ := |Real.log c| + |Real.log C|

theorem abs_log_le_habK {c C y : ℝ} (hc : 0 < c) (h1 : c ≤ y) (h2 : y ≤ C) :
    |Real.log y| ≤ habK c C := by
  have hy : 0 < y := lt_of_lt_of_le hc h1
  have l1 : Real.log c ≤ Real.log y := Real.log_le_log hc h1
  have l2 : Real.log y ≤ Real.log C := Real.log_le_log hy h2
  unfold habK
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
  · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]

theorem habK_nonneg (c C : ℝ) : 0 ≤ habK c C := by unfold habK; positivity

/-- A `W^{1,3}` conductivity in Haberman's setting: measurable, `c ≤ γ ≤ C`, `γ = 1` off the
ball of radius `R` (with gradient representative `0` there), `∇γ ∈ L³` a weak gradient. -/
structure HabConductivityW13 (γ : R3 → ℝ) (dγ : R3 → R3) (c C R : ℝ) : Prop where
  meas : Measurable γ
  meas_grad : Measurable dγ
  pos : 0 < c
  lower : ∀ x, c ≤ γ x
  upper : ∀ x, γ x ≤ C
  out : ∀ x, R < ‖x‖ → γ x = 1
  out_grad : ∀ x, R < ‖x‖ → dγ x = 0
  grad3 : MemLp dγ 3 volume
  weak : HasWeakGrad γ dγ

namespace HabConductivityW13

variable {γ : R3 → ℝ} {dγ : R3 → R3} {c C R : ℝ} (hγ : HabConductivityW13 γ dγ c C R)
include hγ

theorem pos_at (x : R3) : 0 < γ x := lt_of_lt_of_le hγ.pos (hγ.lower x)

theorem exp_two_habF (x : R3) : γ x = Real.exp (2 * habF γ x) := by
  unfold habF
  rw [show 2 * (1 / 2 * Real.log (γ x)) = Real.log (γ x) by ring, Real.exp_log (hγ.pos_at x)]

theorem abs_habF_le (x : R3) : |habF γ x| ≤ habK c C := by
  have h := abs_log_le_habK hγ.pos (hγ.lower x) (hγ.upper x)
  unfold habF
  rw [abs_mul]
  have : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
  rw [this]
  linarith [abs_nonneg (Real.log (γ x))]

theorem habF_out (x : R3) (hx : R < ‖x‖) : habF γ x = 0 := by
  simp [habF, hγ.out x hx]

theorem habA_out (x : R3) (hx : R < ‖x‖) : habA γ dγ x = 0 := by
  simp [habA, hγ.out_grad x hx]

theorem measurable_habF : Measurable (habF γ) :=
  (Real.measurable_log.comp hγ.meas).const_mul _

theorem measurable_habA : Measurable (habA γ dγ) :=
  ((hγ.meas.const_mul 2).inv).smul hγ.meas_grad

theorem norm_habA_le (x : R3) : ‖habA γ dγ x‖ ≤ (2 * c)⁻¹ * ‖dγ x‖ := by
  unfold habA
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := hγ.pos_at x; positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact inv_anti₀ (by have := hγ.pos; positivity) (by linarith [hγ.lower x])

theorem memLp_habA_three : MemLp (habA γ dγ) 3 volume :=
  hγ.grad3.of_le_mul (c := (2 * c)⁻¹) hγ.measurable_habA.aestronglyMeasurable
    (Eventually.of_forall hγ.norm_habA_le)

theorem memLp_habA {p : ℝ≥0∞} (hp : p ≤ 3) : MemLp (habA γ dγ) p volume :=
  memLp_of_out hγ.habA_out hp hγ.memLp_habA_three

theorem integrable_habA : Integrable (habA γ dγ) volume :=
  memLp_one_iff_integrable.1 (hγ.memLp_habA (by norm_num))

theorem integrable_norm_habA_sq : Integrable (fun x => ‖habA γ dγ x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm hγ.measurable_habA.aestronglyMeasurable).1
    (hγ.memLp_habA (by norm_num))

theorem memLp_habF (p : ℝ≥0∞) : MemLp (habF γ) p volume :=
  memLp_of_bound_out hγ.habF_out hγ.measurable_habF.aestronglyMeasurable
    (fun x => by rw [Real.norm_eq_abs]; exact hγ.abs_habF_le x) p

theorem integrable_habF : Integrable (habF γ) volume :=
  memLp_one_iff_integrable.1 (hγ.memLp_habF 1)

theorem memLp_grad_two : MemLp dγ 2 volume :=
  memLp_of_out hγ.out_grad (by norm_num) hγ.grad3

theorem memLp_sub_one : MemLp (fun x => γ x - 1) 2 volume := by
  refine memLp_of_bound_out (R := R) (K := C + 1) (fun x (hx : R < ‖x‖) => by simp [hγ.out x hx])
    (hγ.meas.sub_const 1).aestronglyMeasurable (fun x => ?_) 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hγ.pos_at x, hγ.upper x]

/-- **Weak chain rule for `log`:** `∇(½ log γ) = (2γ)⁻¹ ∇γ`. -/
theorem hasWeakGrad_habF : HasWeakGrad (habF γ) (habA γ dγ) := by
  set S : ℝ → ℝ := fun t => 1 / 2 * Real.log (1 + t) with hS_def
  have hpos : ∀ t : ℝ, -1 < t → 0 < 1 + t := fun t ht => by linarith
  have hder : ∀ t : ℝ, -1 < t → HasDerivAt S (1 / 2 * (1 / (1 + t))) t := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 t := (hasDerivAt_id' t).const_add 1
    exact (h1.log (hpos t ht).ne').const_mul (1 / 2)
  have hc := hγ.pos
  have hcC : c ≤ C := (hγ.lower 0).trans (hγ.upper 0)
  have hsub : Icc (c - 1) (C - 1) ⊆ Ioi (-1 : ℝ) := fun t ht => by
    simp only [mem_Ioi]; linarith [ht.1]
  have hSc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S (Ioi (-1 : ℝ)) :=
    contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_id).log fun t ht =>
      (hpos t ht).ne')
  have key := hasWeakGrad_comp_Icc isOpen_Ioi hsub hSc (M := habK c C)
    (L := 1 / 2 * (1 / c))
    (fun t ht => by
      have h := abs_log_le_habK hc (by linarith [ht.1] : c ≤ 1 + t) (by linarith [ht.2])
      simp only [hS_def, abs_mul]
      have : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
      rw [this]; linarith [abs_nonneg (Real.log (1 + t))])
    (fun t ht => by
      have ht' : -1 < t := hsub ht
      rw [(hder t ht').deriv, abs_of_pos (by have := hpos t ht'; positivity)]
      have : 1 / (1 + t) ≤ 1 / c := one_div_le_one_div_of_le hc (by linarith [ht.1])
      linarith)
    hγ.memLp_sub_one hγ.memLp_grad_two (HasWeakGrad.sub_const 1 hγ.memLp_sub_one hγ.weak)
    (fun x => by linarith [hγ.lower x]) (fun x => by linarith [hγ.upper x])
  refine HasWeakGrad.congr' key (fun x => ?_) (fun x => ?_)
  · simp only [hS_def, habF]
    rw [show 1 + (γ x - 1) = γ x by ring]
  · have hx : -1 < γ x - 1 := by linarith [hγ.pos_at x]
    rw [(hder _ hx).deriv, habA, show 1 + (γ x - 1) = γ x by ring]
    congr 1
    have := hγ.pos_at x
    field_simp

end HabConductivityW13

end One

/-! ## Section 5: two conductivities, the test `w = G h` -/

section Two

/-- `G = exp (f₁ + f₂) = g₁ g₂`. -/
def habG (γ₁ γ₂ : R3 → ℝ) (x : R3) : ℝ := Real.exp (habF γ₁ x + habF γ₂ x)

/-- `h = f₁ - f₂ = log g₁ - log g₂`. -/
def habH (γ₁ γ₂ : R3 → ℝ) (x : R3) : ℝ := habF γ₁ x - habF γ₂ x

/-- Every regularity hypothesis of the AH93 capstone
`haberman_w13_calderon_3D_of_cgo_brown_L2_conditional`, with the same names. -/
structure HabermanLogRatioTestData (γ₁ γ₂ f₁ f₂ : R3 → ℝ) (a₁ a₂ : R3 → R3) (G h : R3 → ℝ)
    (R : ℝ) : Prop where
  hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)
  hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x)
  hf₁ : Integrable f₁
  hf₂ : Integrable f₂
  hw₁ : HasWeakGrad f₁ a₁
  hw₂ : HasWeakGrad f₂ a₂
  ha₁ : Integrable a₁
  ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2
  ha₂ : Integrable a₂
  ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2
  hm₁ : Measurable a₁
  hm₂ : Measurable a₂
  ha₁3 : MemLp a₁ 3
  ha₂3 : MemLp a₂ 3
  hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0
  hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0
  hGpos : ∀ x, 0 < G x
  hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x)
  hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x)
  hwi : Integrable (fun x => G x * h x) volume
  hM : ∃ M, ∀ x, |G x * h x| ≤ M
  hwc : HasCompactSupport fun x => G x * h x
  hdw : MemLp (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) 2 volume
  hwg : HasWeakGrad (fun x => G x * h x)
      (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x)))

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

theorem habG_eq_sqrt_mul_sqrt (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R) (x : R3) :
    habG γ₁ γ₂ x = Real.sqrt (γ₁ x) * Real.sqrt (γ₂ x) := by
  have e : ∀ y : ℝ, 0 < y → Real.exp (1 / 2 * Real.log y) = Real.sqrt y := fun y hy => by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, mul_comm]
  rw [habG, Real.exp_add, habF, habF, e _ (hγ₁.pos_at x), e _ (hγ₂.pos_at x)]

theorem habH_eq_log_sqrt (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R) (x : R3) :
    habH γ₁ γ₂ x = Real.log (Real.sqrt (γ₁ x)) - Real.log (Real.sqrt (γ₂ x)) := by
  rw [habH, habF, habF, Real.log_sqrt (hγ₁.pos_at x).le, Real.log_sqrt (hγ₂.pos_at x).le]
  ring

/-- **The log-ratio test.** `∇(G h) = G (h (a₁ + a₂) + (a₁ - a₂))` weakly. -/
theorem hasWeakGrad_habW (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R) :
    HasWeakGrad (fun x => habG γ₁ γ₂ x * habH γ₁ γ₂ x)
      (fun x => habG γ₁ γ₂ x • (habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
        (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))) := by
  set K := habK c₁ C₁ + habK c₂ C₂ with hK
  have hF₁ := hγ₁.memLp_habF 2
  have hF₂ := hγ₂.memLp_habF 2
  have hA₁ := hγ₁.memLp_habA (p := 2) (by norm_num)
  have hA₂ := hγ₂.memLp_habA (p := 2) (by norm_num)
  have hu : ∀ x, |habF γ₁ x + habF γ₂ x| ≤ K := fun x =>
    (abs_add_le _ _).trans (add_le_add (hγ₁.abs_habF_le x) (hγ₂.abs_habF_le x))
  have huw := HasWeakGrad.add hF₁ hF₂ hA₁ hA₂ hγ₁.hasWeakGrad_habF hγ₂.hasWeakGrad_habF
  -- chain rule for `exp - 1`
  have hder : ∀ t : ℝ, HasDerivAt (fun s => Real.exp s - 1) (Real.exp t) t := fun t =>
    (Real.hasDerivAt_exp t).sub_const 1
  have hSc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => Real.exp s - 1) univ :=
    (Real.contDiff_exp.sub contDiff_const).contDiffOn
  have key := hasWeakGrad_comp_Icc isOpen_univ (subset_univ (Icc (-K) K)) hSc
    (M := Real.exp K + 1) (L := Real.exp K)
    (fun t ht => by
      have : Real.exp t ≤ Real.exp K := Real.exp_le_exp.2 ht.2
      rw [abs_le]; constructor <;> linarith [Real.exp_pos t])
    (fun t ht => by
      rw [(hder t).deriv, abs_of_pos (Real.exp_pos t)]; exact Real.exp_le_exp.2 ht.2)
    (hF₁.add hF₂) (hA₁.add hA₂) huw (fun x => (abs_le.1 (hu x)).1) (fun x => (abs_le.1 (hu x)).2)
  have hgw : HasWeakGrad (fun x => habG γ₁ γ₂ x - 1)
      (fun x => habG γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x)) :=
    HasWeakGrad.congr' key (fun x => rfl) (fun x => by rw [(hder _).deriv]; rfl)
  -- the factors
  have hGm : Measurable (habG γ₁ γ₂) :=
    Real.measurable_exp.comp (hγ₁.measurable_habF.add hγ₂.measurable_habF)
  have hGb : ∀ x, habG γ₁ γ₂ x ≤ Real.exp K := fun x =>
    Real.exp_le_exp.2 (abs_le.1 (hu x)).2
  have hg2 : MemLp (fun x => habG γ₁ γ₂ x - 1) 2 volume := by
    refine memLp_of_bound_out (R := R) (K := Real.exp K + 1)
      (fun x (hx : R < ‖x‖) => by simp [habG, hγ₁.habF_out x hx, hγ₂.habF_out x hx])
      (hGm.sub_const 1).aestronglyMeasurable (fun x => ?_) 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hGb x, Real.exp_pos (habF γ₁ x + habF γ₂ x), show
      habG γ₁ γ₂ x = Real.exp (habF γ₁ x + habF γ₂ x) from rfl]
  have hdg2 : MemLp (fun x => habG γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x)) 2 volume :=
    (hA₁.add hA₂).of_le_mul (c := Real.exp K)
      (hGm.smul (hγ₁.measurable_habA.add hγ₂.measurable_habA)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (show 0 < habG γ₁ γ₂ x from Real.exp_pos _), Pi.add_apply]
        exact mul_le_mul_of_nonneg_right (hGb x) (norm_nonneg _))
  have hH2 : MemLp (habH γ₁ γ₂) 2 volume := hF₁.sub hF₂
  have hv := HabermanBrownProduct3D.MemLp.memL2Loc hH2
  have hdv : ∀ e, MemL2Loc fun x => inner ℝ (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x) e := fun e =>
    HabermanBrownProduct3D.MemLp.memL2Loc (memLp_inner_const (hA₁.sub hA₂) e)
  have hvw := HasWeakGrad.sub hF₁ hF₂ hA₁ hA₂ hγ₁.hasWeakGrad_habF hγ₂.hasWeakGrad_habF
  have hP := hasWeakGrad_const_add_mul 1 hg2 hdg2 hgw hv hdv hvw
  refine HasWeakGrad.congr' hP (fun x => ?_) (fun x => ?_)
  · simp only [habH]; ring
  · simp only [add_sub_cancel]
    module

/-- **Every regularity hypothesis of the AH93 capstone, from `γ_i ∈ W^{1,3}`.** -/
theorem habermanLogRatioTest_of_W13 (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R) :
    HabermanLogRatioTestData γ₁ γ₂ (habF γ₁) (habF γ₂) (habA γ₁ dγ₁) (habA γ₂ dγ₂)
      (habG γ₁ γ₂) (habH γ₁ γ₂) R := by
  set K := habK c₁ C₁ + habK c₂ C₂ with hK
  have hK0 : 0 ≤ K := add_nonneg (habK_nonneg _ _) (habK_nonneg _ _)
  have hA₁ := hγ₁.memLp_habA (p := 2) (by norm_num)
  have hA₂ := hγ₂.memLp_habA (p := 2) (by norm_num)
  have hu : ∀ x, |habF γ₁ x + habF γ₂ x| ≤ K := fun x =>
    (abs_add_le _ _).trans (add_le_add (hγ₁.abs_habF_le x) (hγ₂.abs_habF_le x))
  have hh : ∀ x, |habH γ₁ γ₂ x| ≤ K := fun x =>
    (abs_sub _ _).trans (add_le_add (hγ₁.abs_habF_le x) (hγ₂.abs_habF_le x))
  have hGm : Measurable (habG γ₁ γ₂) :=
    Real.measurable_exp.comp (hγ₁.measurable_habF.add hγ₂.measurable_habF)
  have hHm : Measurable (habH γ₁ γ₂) := hγ₁.measurable_habF.sub hγ₂.measurable_habF
  have hGb : ∀ x, habG γ₁ γ₂ x ≤ Real.exp K := fun x =>
    Real.exp_le_exp.2 (abs_le.1 (hu x)).2
  have hGp : ∀ x, 0 < habG γ₁ γ₂ x := fun x => Real.exp_pos _
  have hwb : ∀ x, |habG γ₁ γ₂ x * habH γ₁ γ₂ x| ≤ Real.exp K * K := fun x => by
    rw [abs_mul, abs_of_pos (hGp x)]
    exact mul_le_mul (hGb x) (hh x) (abs_nonneg _) (Real.exp_pos _).le
  have hwout : ∀ x, R < ‖x‖ → habG γ₁ γ₂ x * habH γ₁ γ₂ x = 0 := fun x hx => by
    simp [habH, hγ₁.habF_out x hx, hγ₂.habF_out x hx]
  have hwm : Measurable fun x => habG γ₁ γ₂ x * habH γ₁ γ₂ x := hGm.mul hHm
  have hAm : Measurable fun x => habA γ₁ dγ₁ x + habA γ₂ dγ₂ x :=
    hγ₁.measurable_habA.add hγ₂.measurable_habA
  have hBm : Measurable fun x => habA γ₁ dγ₁ x - habA γ₂ dγ₂ x :=
    hγ₁.measurable_habA.sub hγ₂.measurable_habA
  have hdwm : Measurable fun x => habG γ₁ γ₂ x • (habH γ₁ γ₂ x •
      (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) + (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x)) :=
    hGm.smul ((hHm.smul hAm).add hBm)
  -- `‖∇w‖ ≤ e^K (K + 1) (‖a₁‖ + ‖a₂‖)`
  have hdw : MemLp (fun x => habG γ₁ γ₂ x • (habH γ₁ γ₂ x •
      (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) + (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))) 2 volume := by
    refine (hA₁.norm.add hA₂.norm).of_le_mul (c := Real.exp K * (K + 1))
      hdwm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have n1 : ‖habA γ₁ dγ₁ x + habA γ₂ dγ₂ x‖ ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ :=
      norm_add_le _ _
    have n2 : ‖habA γ₁ dγ₁ x - habA γ₂ dγ₂ x‖ ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ :=
      norm_sub_le _ _
    have hs : 0 ≤ ‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖ := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hGp x), Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg hs]
    have n3 : ‖habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
        (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x)‖ ≤ (K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [hh x, abs_nonneg (habH γ₁ γ₂ x), norm_nonneg (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x)]
    calc habG γ₁ γ₂ x * ‖habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
          (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x)‖
        ≤ Real.exp K * ((K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖)) :=
          mul_le_mul (hGb x) n3 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp K * (K + 1) * (‖habA γ₁ dγ₁ x‖ + ‖habA γ₂ dγ₂ x‖) := by ring
  -- the two pairings
  have hpair : ∀ {a : R3 → R3}, Measurable a → MemLp a 2 volume →
      Integrable (fun x => ‖a x‖ ^ 2) volume →
      Integrable (fun x => ‖a x‖ ^ 2 * (habG γ₁ γ₂ x * habH γ₁ γ₂ x) -
        inner ℝ (habG γ₁ γ₂ x • (habH γ₁ γ₂ x • (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) +
          (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))) (a x)) volume := by
    intro a ham ha2 hsq
    have I1 : Integrable (fun x => ‖a x‖ ^ 2 * (habG γ₁ γ₂ x * habH γ₁ γ₂ x)) volume := by
      refine (hsq.const_mul (Real.exp K * K)).mono'
        ((ham.norm.pow_const 2).mul hwm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hwb x) (by positivity)
    have I2 : Integrable (fun x => inner ℝ (habG γ₁ γ₂ x • (habH γ₁ γ₂ x •
        (habA γ₁ dγ₁ x + habA γ₂ dγ₂ x) + (habA γ₁ dγ₁ x - habA γ₂ dγ₂ x))) (a x)) volume := by
      refine (integrable_mul_of_memLp_two hdw.norm ha2.norm).mono'
        (Measurable.inner hdwm ham).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    exact I1.sub I2
  refine
    { hγ₁ := hγ₁.exp_two_habF
      hγ₂ := hγ₂.exp_two_habF
      hf₁ := hγ₁.integrable_habF
      hf₂ := hγ₂.integrable_habF
      hw₁ := hγ₁.hasWeakGrad_habF
      hw₂ := hγ₂.hasWeakGrad_habF
      ha₁ := hγ₁.integrable_habA
      ha₁' := hγ₁.integrable_norm_habA_sq
      ha₂ := hγ₂.integrable_habA
      ha₂' := hγ₂.integrable_norm_habA_sq
      hm₁ := hγ₁.measurable_habA
      hm₂ := hγ₂.measurable_habA
      ha₁3 := hγ₁.memLp_habA_three
      ha₂3 := hγ₂.memLp_habA_three
      hR₁ := hγ₁.habA_out
      hR₂ := hγ₂.habA_out
      hGpos := hGp
      hi₁ := hpair hγ₁.measurable_habA hA₁ hγ₁.integrable_norm_habA_sq
      hi₂ := hpair hγ₂.measurable_habA hA₂ hγ₂.integrable_norm_habA_sq
      hwi := memLp_one_iff_integrable.1 (memLp_of_bound_out hwout hwm.aestronglyMeasurable
        (fun x => by rw [Real.norm_eq_abs]; exact hwb x) 1)
      hM := ⟨_, hwb⟩
      hwc := hasCompactSupport_of_out hwout
      hdw := hdw
      hwg := hasWeakGrad_habW hγ₁ hγ₂ }

end Two

/-! ## Section 6: the data link's `HabCond` -/

section Cond

open MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D

namespace HabConductivityW13

variable {γ : R3 → ℝ} {dγ : R3 → R3} {c C R : ℝ} (hγ : HabConductivityW13 γ dγ c C R)
include hγ

theorem exp_habF_eq_sqrt (x : R3) : Real.exp (habF γ x) = Real.sqrt (γ x) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hγ.pos_at x), habF, mul_comm]

/-- `g = √γ = 1 + (e^f - 1)` satisfies the data link's `HabCond` with the same `a`. -/
theorem habCond :
    HabCond 1 (Real.exp (-habK c C)) (Real.exp (habK c C))
      (fun x => Real.exp (habF γ x) - 1) (fun x => Real.exp (habF γ x) • habA γ dγ x)
      (habA γ dγ) :=
  habCond_of_exp hγ.abs_habF_le (hγ.memLp_habF 2) (hγ.memLp_habA (by norm_num))
    hγ.hasWeakGrad_habF

end HabConductivityW13

end Cond

end MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
