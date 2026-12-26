/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: gauge invariance (rung M5b)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), Lemma 3.1 role: if
`A₁ - A₂ = ∇ψ` with `ψ` bounded and `0` off `closedBall 0 R`, then `u ↦ e^{-iψ} u` maps weak
solutions for `(A₂, q)` to weak solutions for `(A₁, q)` and does not change them off the ball.
This is published mathematics; the file is a formalization.

Route: `e^{-iψ} φ` is a global `H¹` function for every test `φ` (mollify `ψ`, then pass to the
limit in `L²`); the weak identities of a solution extend from smooth tests to such functions by
mollification (rung M1's `tendsto_magForm_mollify`); and the gauge identities
`(-iG' + A₁ v) = e^{-iψ}(-iG + A₂ u)`, `e^{-iψ}(i∂φ + A₁φ) = i∂χ + A₂χ` hold pointwise.

## Main results

* `isGlobalH1_eψ_mul`: `e^{-iψ} φ ∈ H¹` with gradient `e^{-iψ}(∂φ - iWφ)`.
* `isMagSol_gauge` (headline): `IsMagSol R' A₂ q u → IsMagSol R' A₁ q (e^{-iψ} u)`.
* `exteriorMagDataSubset_gauge`: data inclusion `(A₁, q₁) ⊆ (A₂, q₂)` gives `(A₁, q₁) ⊆ (A₁, q₂)`.
* `exteriorMagDataSubset_common_of_curl`: the same, from `CurlEqDistr A₁ A₂` via rung M5a.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D

open MeasureTheory Metric Real Filter Topology Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D (pd_cexp)

section Aux

theorem memLp_two_of_bdd {R B : ℝ} {f : R3 → ℂ} (hm : AEStronglyMeasurable f volume)
    (hb : ∀ x, ‖f x‖ ≤ B) (hs : ∀ x, x ∉ closedBall (0 : R3) R → f x = 0) :
    MemLp f 2 volume := by
  have h : f = (closedBall (0 : R3) R).indicator f := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hs x hx]
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : R3) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  rw [h]
  exact (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
    (MemLp.of_bound hm.restrict B (Eventually.of_forall hb))

theorem norm_mollify_le {B : ℝ} (hB : 0 ≤ B) {f : R3 → ℂ} (hb : ∀ x, ‖f x‖ ≤ B) (n : ℕ)
    (x : R3) : ‖mollify n f x‖ ≤ B := by
  have h := enorm_mollify_le n f x
  have h2 : ∫⁻ t, ‖(bump3 n).normed volume t‖ₑ * ‖f (x - t)‖ₑ ≤
      ∫⁻ t, ‖(bump3 n).normed volume t‖ₑ * ENNReal.ofReal B := by
    refine lintegral_mono fun t ↦ ?_
    gcongr
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb _)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_enorm_bump, one_mul] at h2
  have h3 := h.trans h2
  rw [← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h3

theorem norm_exp_sub_exp_le {B : ℝ} {a b : ℂ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp (3 * B) * ‖a - b‖ := by
  have h1 : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a - b) - 1) := by
    rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
  have h2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (a - b) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at h2
  have hab : ‖a - b‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith)
  rw [h1, norm_mul]
  calc ‖Complex.exp b‖ * ‖Complex.exp (a - b) - 1‖
      ≤ Real.exp B * (‖a - b‖ * Real.exp (2 * B)) := by
        refine mul_le_mul ((Complex.norm_exp_le_exp_norm b).trans (Real.exp_le_exp.2 hb))
          (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hab) (norm_nonneg _)))
          (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (3 * B) * ‖a - b‖ := by
        rw [show 3 * B = B + 2 * B by ring, Real.exp_add]; ring

/-- A smooth compactly supported function is in `H¹` with its classical gradient. -/
theorem isGlobalH1_of_test {f : R3 → ℂ} (hf : IsTest f) : IsGlobalH1 f fun j ↦ pd j f := by
  refine ⟨memLp_two_of_test hf.1.continuous hf.2, fun j ↦ memLp_two_of_test
    (continuous_pd hf.1 j) (hasCompactSupport_pd hf.2 j), fun η hη j ↦ ?_⟩
  have hfd := hf.1.differentiable (by simp)
  have hηd := hη.1.differentiable (by simp)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((continuous_pd hf.1 j).mul hη.1.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hf.2 j).mul_right)
    ((hf.1.continuous.mul (continuous_pd hη.1 j)).integrable_of_hasCompactSupport
      hf.2.mul_right)
    ((hf.1.continuous.mul hη.1.continuous).integrable_of_hasCompactSupport hf.2.mul_right)
    (fun x _ ↦ hfd x) (fun x _ ↦ hηd x)

/-- `L²` convergence from a pointwise bound `‖Sₙ - s‖ ≤ C ‖Tₙ - t‖` with `Tₙ → t` in `L²`. -/
theorem tendsto_eLpNorm_of_le {S T : ℕ → R3 → ℂ} {s t : R3 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hSm : ∀ n, AEStronglyMeasurable (S n - s) volume)
    (hle : ∀ n x, ‖S n x - s x‖ ≤ C * ‖T n x - t x‖)
    (hT : Tendsto (fun n ↦ eLpNorm (T n - t) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (S n - s) 2 volume) atTop (𝓝 0) := by
  have hb : ∀ n, eLpNorm (S n - s) 2 volume ≤ ENNReal.ofReal C * eLpNorm (T n - t) 2 volume := by
    intro n
    have h := eLpNorm_mono (μ := volume) (p := 2) (f := S n - s)
      (g := fun x ↦ (C : ℂ) * (T n - t) x) (hSm n) fun x ↦ by
        simp only [Pi.sub_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
        exact hle n x
    refine h.trans (le_of_eq ?_)
    rw [show (fun x ↦ (C : ℂ) * (T n - t) x) = (C : ℂ) • (T n - t) from rfl,
      eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC]
  have h0 : Tendsto (fun n ↦ ENNReal.ofReal C * eLpNorm (T n - t) 2 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hT (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) hb

end Aux

section Psi

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D (exists_bound_test)

/-- The gauge data: `ψ` bounded, measurable, `0` off the ball, with weak gradient `W`; `W` bounded,
measurable and `0` off the ball. -/
structure IsGaugePot (R B : ℝ) (ψ : R3 → ℂ) (W : Fin 3 → R3 → ℂ) : Prop where
  meas : StronglyMeasurable ψ
  bound : ∀ x, ‖ψ x‖ ≤ B
  zero : ∀ x, R < ‖x‖ → ψ x = 0
  wmeas : ∀ j, StronglyMeasurable (W j)
  wbound : ∀ j x, ‖W j x‖ ≤ B
  wzero : ∀ j x, x ∉ closedBall (0 : R3) R → W j x = 0
  grad : ∀ φ, IsTest φ → ∀ k, ∫ x, ψ x * pd k φ x = -∫ x, W k x * φ x

variable {R B : ℝ} {ψ : R3 → ℂ} {W : Fin 3 → R3 → ℂ}

theorem IsGaugePot.nonneg (h : IsGaugePot R B ψ W) : 0 ≤ B := (norm_nonneg _).trans (h.bound 0)

theorem IsGaugePot.zero' (h : IsGaugePot R B ψ W) (x : R3) (hx : x ∉ closedBall (0 : R3) R) :
    ψ x = 0 := h.zero x (by simpa using hx)

theorem IsGaugePot.isGlobalH1 (h : IsGaugePot R B ψ W) : IsGlobalH1 ψ W :=
  ⟨memLp_two_of_bdd h.meas.aestronglyMeasurable h.bound h.zero',
    fun j ↦ memLp_two_of_bdd (h.wmeas j).aestronglyMeasurable (h.wbound j) (h.wzero j),
    fun φ hφ j ↦ h.grad φ hφ j⟩

/-- The gauge factor `e^{-iψ}`. -/
def eψ (ψ : R3 → ℂ) (x : R3) : ℂ := Complex.exp (-Complex.I * ψ x)

theorem norm_eψ_le (hψ : ∀ x, ‖ψ x‖ ≤ B) (x : R3) : ‖eψ ψ x‖ ≤ Real.exp B := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hψ x

theorem norm_eψ_sub_le {ψ' : R3 → ℂ} (hψ : ∀ x, ‖ψ x‖ ≤ B) (hψ' : ∀ x, ‖ψ' x‖ ≤ B) (x : R3) :
    ‖eψ ψ' x - eψ ψ x‖ ≤ Real.exp (3 * B) * ‖ψ' x - ψ x‖ := by
  have hb : ∀ (f : R3 → ℂ), (∀ x, ‖f x‖ ≤ B) → ‖-Complex.I * f x‖ ≤ B := fun f hf ↦ by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hf x
  have := norm_exp_sub_exp_le (hb ψ' hψ') (hb ψ hψ)
  rwa [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul] at this

theorem stronglyMeasurable_eψ (hm : StronglyMeasurable ψ) : StronglyMeasurable (eψ ψ) :=
  Complex.continuous_exp.comp_stronglyMeasurable (hm.const_mul _)

theorem memLp_top_eψ (hm : StronglyMeasurable ψ) (hψ : ∀ x, ‖ψ x‖ ≤ B) :
    MemLp (eψ ψ) ⊤ volume :=
  memLp_top_of_bound (stronglyMeasurable_eψ hm).aestronglyMeasurable _
    (Eventually.of_forall (norm_eψ_le hψ))

theorem pd_const_mul {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℂ) (j : Fin 3) (x : R3) :
    pd j (fun y ↦ c * g y) x = c * pd j g x := by
  have h := ((hg.differentiable (by simp)) x).hasFDerivAt.const_mul c
  rw [pd, h.fderiv]; simp [pd]

theorem pd_eψ_mul {g φ : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (j : Fin 3) (x : R3) :
    pd j (fun y ↦ eψ g y * φ y) x = eψ g x * (pd j φ x - Complex.I * pd j g x * φ x) := by
  have he : ContDiff ℝ (⊤ : ℕ∞) (eψ g) :=
    Complex.contDiff_exp.comp (contDiff_const.mul hg)
  rw [pd_mul he hφ, show eψ g = fun y ↦ Complex.exp (-Complex.I * g y) from rfl,
    pd_cexp (contDiff_const.mul hg), pd_const_mul hg]
  ring

/-- `e^{-iψ} φ` is a global `H¹` function with gradient `e^{-iψ}(∂φ - iWφ)`. -/
theorem isGlobalH1_eψ_mul (h : IsGaugePot R B ψ W) {φ : R3 → ℂ} (hφ : IsTest φ) :
    IsGlobalH1 (fun x ↦ eψ ψ x * φ x)
      (fun j x ↦ eψ ψ x * (pd j φ x - Complex.I * W j x * φ x)) := by
  have hB := h.nonneg
  have hH := h.isGlobalH1
  obtain ⟨M, hM0, hM⟩ := exists_bound_test hφ
  have hloc : LocallyIntegrable ψ volume := hH.1.locallyIntegrable (by norm_num)
  set ψn : ℕ → R3 → ℂ := fun n ↦ mollify n ψ with hψn
  have hψnc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψn n) := fun n ↦ contDiff_mollify n hloc
  have hψnb : ∀ n x, ‖ψn n x‖ ≤ B := fun n x ↦ norm_mollify_le hB h.bound n x
  have hlim := tendsto_mollify_H1 hH
  have hφc := hφ.1.continuous
  have hpc := fun j ↦ continuous_pd hφ.1 j
  have hem := stronglyMeasurable_eψ h.meas
  have heT := memLp_top_eψ h.meas h.bound
  have hφ2 := memLp_two_of_test hφc hφ.2
  have hWT : ∀ j, MemLp (W j) ⊤ volume := fun j ↦ memLp_top_of_bound
    (h.wmeas j).aestronglyMeasurable _ (Eventually.of_forall (h.wbound j))
  have hIW : ∀ j, MemLp (fun x ↦ Complex.I * W j x * φ x) 2 volume := fun j ↦ by
    have : (fun x ↦ Complex.I * W j x * φ x) = fun x ↦ Complex.I * (W j x * φ x) := by
      funext x; ring
    rw [this]; exact (memLp_top_mul_two (hWT j) hφ2).const_mul Complex.I
  have hpd2 := fun j ↦ memLp_two_of_test (hpc j) (hasCompactSupport_pd hφ.2 j)
  have hK2 : ∀ j, MemLp (fun x ↦ eψ ψ x * (pd j φ x - Complex.I * W j x * φ x)) 2 volume :=
    fun j ↦ memLp_top_mul_two heT ((hpd2 j).sub (hIW j))
  set χn : ℕ → R3 → ℂ := fun n x ↦ eψ (ψn n) x * φ x with hχn
  have hχnT : ∀ n, IsTest (χn n) := fun n ↦
    ⟨(Complex.contDiff_exp.comp (contDiff_const.mul (hψnc n))).mul hφ.1, hφ.2.mul_left⟩
  have hpdχn : ∀ n j x, pd j (χn n) x =
      eψ (ψn n) x * (pd j φ x - Complex.I * pd j (ψn n) x * φ x) :=
    fun n j x ↦ pd_eψ_mul (hψnc n) hφ.1 j x
  have hχm : AEStronglyMeasurable (fun x ↦ eψ ψ x * φ x) volume :=
    (hem.mul hφc.stronglyMeasurable).aestronglyMeasurable
  have hχlim : Tendsto (fun n ↦ eLpNorm (χn n - fun x ↦ eψ ψ x * φ x) 2 volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_le (C := Real.exp (3 * B) * M) (by positivity)
      (fun n ↦ (hχnT n).1.continuous.aestronglyMeasurable.sub hχm) (fun n x ↦ ?_) hlim.1
    simp only [hχn, ← sub_mul, norm_mul]
    calc ‖eψ (ψn n) x - eψ ψ x‖ * ‖φ x‖ ≤ (Real.exp (3 * B) * ‖ψn n x - ψ x‖) * M :=
          mul_le_mul (norm_eψ_sub_le h.bound (hψnb n) x) (hM x).1 (norm_nonneg _)
            (by positivity)
      _ = Real.exp (3 * B) * M * ‖mollify n ψ x - ψ x‖ := by ring
  refine ⟨memLp_top_mul_two heT hφ2, hK2, fun η hη j ↦ ?_⟩
  have hηc := hη.1.continuous
  have hη2 := memLp_two_of_test hηc hη.2
  have hpη2 := memLp_two_of_test (continuous_pd hη.1 j) (hasCompactSupport_pd hη.2 j)
  have hL : Tendsto (fun n ↦ ∫ x, χn n x * pd j η x) atTop
      (𝓝 (∫ x, eψ ψ x * φ x * pd j η x)) := by
    have := tendsto_integral_mul_of_tendsto (c := pd j η) (s := fun x ↦ eψ ψ x * φ x) (S := χn)
      hpη2 (memLp_top_mul_two heT hφ2)
      (fun n ↦ memLp_two_of_test (hχnT n).1.continuous (hχnT n).2) hχlim
    simpa only [mul_comm (pd j η _)] using this
  -- the gradients
  set K : R3 → ℂ := fun x ↦ eψ ψ x * (pd j φ x - Complex.I * W j x * φ x) with hK
  set Mn : ℕ → R3 → ℂ := fun n x ↦ eψ (ψn n) x * (pd j φ x - Complex.I * W j x * φ x) with hMn
  have hKm : AEStronglyMeasurable K volume := (hK2 j).aestronglyMeasurable
  have hMnm : ∀ n, AEStronglyMeasurable (Mn n) volume := fun n ↦
    ((Complex.continuous_exp.comp (continuous_const.mul (hψnc n).continuous)
      ).aestronglyMeasurable).mul
      ((hpc j).aestronglyMeasurable.sub (hIW j).aestronglyMeasurable)
  have hpχm : ∀ n, AEStronglyMeasurable (pd j (χn n)) volume := fun n ↦
    (continuous_pd (hχnT n).1 j).aestronglyMeasurable
  have h1 : Tendsto (fun n ↦ eLpNorm ((fun x ↦ pd j (χn n) x - Mn n x) - 0) 2 volume) atTop
      (𝓝 0) := by
    refine tendsto_eLpNorm_of_le (C := Real.exp B * M) (by positivity)
      (fun n ↦ ((hpχm n).sub (hMnm n)).sub aestronglyMeasurable_const) (fun n x ↦ ?_)
      (hlim.2 j)
    have : pd j (χn n) x - Mn n x = eψ (ψn n) x * (-Complex.I) * (pd j (ψn n) x - W j x) * φ x := by
      rw [hpdχn]; simp only [hMn]; ring
    simp only [Pi.zero_apply, sub_zero, this, norm_mul, norm_neg, Complex.norm_I,
      mul_one]
    calc ‖eψ (ψn n) x‖ * ‖pd j (ψn n) x - W j x‖ * ‖φ x‖
        ≤ Real.exp B * ‖pd j (ψn n) x - W j x‖ * M := by
          gcongr
          · exact norm_eψ_le (hψnb n) x
          · exact (hM x).1
      _ = Real.exp B * M * ‖pd j (mollify n ψ) x - W j x‖ := by ring
  have h2 : Tendsto (fun n ↦ eLpNorm (Mn n - K) 2 volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_le (C := Real.exp (3 * B) * (M + B * M)) (by positivity)
      (fun n ↦ (hMnm n).sub hKm) (fun n x ↦ ?_) hlim.1
    simp only [hMn, hK, ← sub_mul, norm_mul]
    have hb : ‖pd j φ x - Complex.I * W j x * φ x‖ ≤ M + B * M := by
      refine (norm_sub_le _ _).trans (add_le_add ((hM x).2 j) ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul (h.wbound j x) (hM x).1 (norm_nonneg _) (by positivity)
    calc ‖eψ (ψn n) x - eψ ψ x‖ * ‖pd j φ x - Complex.I * W j x * φ x‖
        ≤ (Real.exp (3 * B) * ‖ψn n x - ψ x‖) * (M + B * M) :=
          mul_le_mul (norm_eψ_sub_le h.bound (hψnb n) x) hb (norm_nonneg _) (by positivity)
      _ = Real.exp (3 * B) * (M + B * M) * ‖mollify n ψ x - ψ x‖ := by ring
  have h3 : Tendsto (fun n ↦ eLpNorm (pd j (χn n) - K) 2 volume) atTop (𝓝 0) := by
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun n ↦ ?_
    have he : pd j (χn n) - K = ((fun x ↦ pd j (χn n) x - Mn n x) - 0) + (Mn n - K) := by
      funext x; simp
    rw [he]
    exact eLpNorm_add_le (by norm_num)
  have hR : Tendsto (fun n ↦ ∫ x, pd j (χn n) x * η x) atTop (𝓝 (∫ x, K x * η x)) := by
    have := tendsto_integral_mul_of_tendsto (c := η) (s := K) (S := fun n ↦ pd j (χn n))
      hη2 (hK2 j) (fun n ↦ memLp_two_of_test (continuous_pd (hχnT n).1 j)
        (hasCompactSupport_pd (hχnT n).2 j)) h3
    simpa only [mul_comm (η _)] using this
  have hclass : ∀ n, ∫ x, χn n x * pd j η x = -∫ x, pd j (χn n) x * η x := fun n ↦
    (isGlobalH1_of_test (hχnT n)).2.2 η hη j
  exact tendsto_nhds_unique hL (hR.neg.congr fun n ↦ (hclass n).symm)

end Psi

section Extend

variable {R' r : ℝ}

theorem integral_indicator_ball_mul {u S : R3 → ℂ} (hS : ∀ x, x ∉ ball (0 : R3) R' → S x = 0) :
    ∫ x, (ball (0 : R3) R').indicator u x * S x = ∫ x, u x * S x := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ ball (0 : R3) R'
  · simp [indicator_of_mem hx]
  · simp [hS x hx]

theorem zero_off_ball_of_closedBall (hr : r < R') {f : R3 → ℂ}
    (hf0 : ∀ x, x ∉ closedBall (0 : R3) r → f x = 0) (x : R3) (hx : x ∉ ball (0 : R3) R') :
    f x = 0 :=
  hf0 x fun h ↦ hx (closedBall_subset_ball hr h)

theorem pd_mollify_zero_off {f : R3 → ℂ} (hf0 : ∀ x, x ∉ closedBall (0 : R3) r → f x = 0)
    {n : ℕ} (hn : r + 1 / ((n : ℝ) + 1) < R') (j : Fin 3) (x : R3) (hx : x ∉ ball (0 : R3) R') :
    pd j (mollify n f) x = 0 :=
  pd_eq_zero_of_notMem_tsupport (fun h ↦ hx (closedBall_subset_ball hn
    (tsupport_mollify_subset (ae_of_all _ hf0) n h))) j

theorem mollify_zero_off {f : R3 → ℂ} (hf0 : ∀ x, x ∉ closedBall (0 : R3) r → f x = 0)
    {n : ℕ} (hn : r + 1 / ((n : ℝ) + 1) < R') (x : R3) (hx : x ∉ ball (0 : R3) R') :
    mollify n f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (closedBall_subset_ball hn
    (tsupport_mollify_subset (ae_of_all _ hf0) n h))

/-- The weak-gradient identity of `u ∈ H¹(ball R')` holds against `H¹` functions supported in a
smaller closed ball. -/
theorem integral_mul_H1_eq (hr : r < R') {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hu : HasWeakGradIn R' u G) {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hf : IsGlobalH1 f g)
    (hf0 : ∀ x, x ∉ closedBall (0 : R3) r → f x = 0)
    (hg0 : ∀ j x, x ∉ closedBall (0 : R3) r → g j x = 0) (j : Fin 3) :
    ∫ x, u x * g j x = -∫ x, G j x * f x := by
  have hloc : LocallyIntegrable f volume := hf.1.locallyIntegrable (by norm_num)
  have hL := tendsto_integral_mul_of_tendsto (c := (ball (0 : R3) R').indicator u)
    (s := g j) (S := fun n ↦ pd j (mollify n f)) (memLp_indicator_ball hu.1) (hf.2.1 j)
    (fun n ↦ memLp_pd_mollify hf n j) ((tendsto_mollify_H1 hf).2 j)
  have hR := tendsto_integral_mul_of_tendsto (c := (ball (0 : R3) R').indicator (G j))
    (s := f) (S := fun n ↦ mollify n f) (memLp_indicator_ball (hu.2.1 j)) hf.1
    (fun n ↦ memLp_mollify n (by norm_num) (by norm_num) hf.1) (tendsto_mollify_H1 hf).1
  rw [integral_indicator_ball_mul (zero_off_ball_of_closedBall hr (hg0 j))] at hL
  rw [integral_indicator_ball_mul (zero_off_ball_of_closedBall hr hf0)] at hR
  refine lim_eq_of_eventually hL hR.neg ((eventually_lt_radius hr).mono fun n hn ↦ ?_)
  rw [integral_indicator_ball_mul (pd_mollify_zero_off hf0 hn j),
    integral_indicator_ball_mul (mollify_zero_off hf0 hn)]
  exact hu.2.2 _ (isTestIn_mollify hloc (ae_of_all _ hf0) hn) j

/-- The weak equation of `u` holds against `H¹` functions supported in a smaller closed ball. -/
theorem magForm_eq_zero_of_H1 (hr : r < R') {A : Fin 3 → R3 → ℂ} {q u : R3 → ℂ}
    {G : Fin 3 → R3 → ℂ} (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume)
    (hu : HasWeakGradIn R' u G)
    (heq : ∀ φ, IsTestIn R' φ → magForm A q u G φ (fun j ↦ pd j φ) = 0)
    {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hf : IsGlobalH1 f g)
    (hf0 : ∀ x, x ∉ closedBall (0 : R3) r → f x = 0)
    (hg0 : ∀ j x, x ∉ closedBall (0 : R3) r → g j x = 0) :
    magForm A q u G f g = 0 := by
  have hloc : LocallyIntegrable f volume := hf.1.locallyIntegrable (by norm_num)
  have hlim := tendsto_magForm_mollify hA hq (memLp_indicator_ball hu.1)
    (fun j ↦ memLp_indicator_ball (hu.2.1 j)) hf
  have hev : ∀ᶠ n : ℕ in atTop, magForm A q ((ball (0 : R3) R').indicator u)
      (fun j ↦ (ball (0 : R3) R').indicator (G j)) (mollify n f)
      (fun j ↦ pd j (mollify n f)) = 0 :=
    (eventually_lt_radius hr).mono fun n hn ↦
      (magForm_indicator A q u G (isTestIn_mollify hloc (ae_of_all _ hf0) hn)).trans
        (heq _ (isTestIn_mollify hloc (ae_of_all _ hf0) hn))
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun n h ↦ h.symm))
  rw [← h0]
  exact magForm_congr_ae (S := ball (0 : R3) R')
    (ae_of_all _ fun x hx ↦ ⟨(indicator_of_mem hx _).symm, fun j ↦ (indicator_of_mem hx _).symm⟩)
    (ae_of_all _ (zero_off_ball_of_closedBall hr hf0))
    fun j ↦ ae_of_all _ (zero_off_ball_of_closedBall hr (hg0 j))

end Extend

section Gauge

variable {R R' B : ℝ} {ψ : R3 → ℂ} {W : Fin 3 → R3 → ℂ}

theorem exists_radius_of_isTestIn {φ : R3 → ℂ} (hφ : IsTestIn R' φ) :
    ∃ r < R', ∀ x, x ∉ closedBall (0 : R3) r → x ∉ tsupport φ := by
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball (isClosed_tsupport φ) hφ.2.2
  exact ⟨r, hr, fun x hx hxs ↦ hx (ball_subset_closedBall (hsub hxs))⟩

theorem memLp_ball_top_mul {a b : R3 → ℂ} (ha : MemLp a ⊤ volume)
    (hb : MemLp b 2 (volume.restrict (ball (0 : R3) R'))) :
    MemLp (fun x ↦ a x * b x) 2 (volume.restrict (ball (0 : R3) R')) :=
  (ha.restrict _).mul (r := 2) hb

/-- **Gauge invariance.** If `A₁ - A₂ = ∇ψ` (gauge data `ψ`), then `e^{-iψ} u` solves the
`(A₁, q)` equation whenever `u` solves the `(A₂, q)` equation. -/
theorem isMagSol_gauge (h : IsGaugePot R B ψ W) {A₁ A₂ : Fin 3 → R3 → ℂ}
    (hA₂ : ∀ j, MemLp (A₂ j) ⊤ volume)
    (hW : ∀ j x, W j x = A₁ j x - A₂ j x) {q : R3 → ℂ} (hq : MemLp q ⊤ volume) {u : R3 → ℂ}
    (hu : IsMagSol R' A₂ q u) : IsMagSol R' A₁ q (fun x ↦ eψ ψ x * u x) := by
  obtain ⟨G, hG, heq⟩ := hu
  have heT := memLp_top_eψ h.meas h.bound
  have hWT : ∀ j, MemLp (W j) ⊤ volume := fun j ↦ memLp_top_of_bound
    (h.wmeas j).aestronglyMeasurable _ (Eventually.of_forall (h.wbound j))
  have hWu : ∀ j, MemLp (fun x ↦ Complex.I * W j x * u x) 2
      (volume.restrict (ball (0 : R3) R')) := fun j ↦ by
    have : (fun x ↦ Complex.I * W j x * u x) = fun x ↦ (Complex.I * W j x) * u x := rfl
    rw [this]; exact memLp_ball_top_mul ((hWT j).const_mul _) hG.1
  refine ⟨fun j x ↦ eψ ψ x * (G j x - Complex.I * W j x * u x),
    ⟨memLp_ball_top_mul heT hG.1, fun j ↦ memLp_ball_top_mul heT ((hG.2.1 j).sub (hWu j)),
      fun φ hφ j ↦ ?_⟩, fun φ hφ ↦ ?_⟩
  all_goals
    obtain ⟨r, hr, hsupp⟩ := exists_radius_of_isTestIn hφ
    have hφT : IsTest φ := ⟨hφ.1, hφ.2.1⟩
    have hH := isGlobalH1_eψ_mul h hφT
    have hf0 : ∀ x, x ∉ closedBall (0 : R3) r → eψ ψ x * φ x = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hsupp x hx), mul_zero]
    have hg0 : ∀ j x, x ∉ closedBall (0 : R3) r →
        eψ ψ x * (pd j φ x - Complex.I * W j x * φ x) = 0 := fun j x hx ↦ by
      rw [pd_eq_zero_of_notMem_tsupport (hsupp x hx) j,
        image_eq_zero_of_notMem_tsupport (hsupp x hx)]; ring
  · -- the weak gradient
    have hId := integral_mul_H1_eq hr hG hH hf0 hg0 j
    have hball := fun {f : R3 → ℂ} (hf : ∀ x, x ∉ closedBall (0 : R3) r → f x = 0) ↦
      zero_off_ball_of_closedBall hr hf
    have hi1 : Integrable (fun x ↦ u x * (eψ ψ x * (pd j φ x - Complex.I * W j x * φ x))) volume :=
      integrable_ball_mul hG.1 (hH.2.1 j) (hball (hg0 j))
    have hIWχ : MemLp (fun x ↦ Complex.I * W j x * (eψ ψ x * φ x)) 2 volume := by
      have : (fun x ↦ Complex.I * W j x * (eψ ψ x * φ x)) =
          fun x ↦ (Complex.I * W j x) * (eψ ψ x * φ x) := rfl
      rw [this]; exact memLp_top_mul_two ((hWT j).const_mul _) hH.1
    have hi2 : Integrable (fun x ↦ u x * (Complex.I * W j x * (eψ ψ x * φ x))) volume :=
      integrable_ball_mul hG.1 hIWχ (hball fun x hx ↦ by rw [hf0 x hx, mul_zero])
    have hi3 : Integrable (fun x ↦ G j x * (eψ ψ x * φ x)) volume :=
      integrable_ball_mul (hG.2.1 j) hH.1 (hball hf0)
    have e1 : ∫ x, eψ ψ x * u x * pd j φ x =
        ∫ x, (u x * (eψ ψ x * (pd j φ x - Complex.I * W j x * φ x)) +
          u x * (Complex.I * W j x * (eψ ψ x * φ x))) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have e2 : ∫ x, eψ ψ x * (G j x - Complex.I * W j x * u x) * φ x =
        ∫ x, (G j x * (eψ ψ x * φ x) - u x * (Complex.I * W j x * (eψ ψ x * φ x))) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [e1, e2, integral_add hi1 hi2, integral_sub hi3 hi2, hId]
    ring
  · -- the equation
    have h0 := magForm_eq_zero_of_H1 hr hA₂ hq hG (fun φ hφ ↦ heq φ hφ) hH hf0 hg0
    refine Eq.trans ?_ h0
    unfold magForm
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [hW]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      ring_nf
      simp only [Complex.I_sq, hI3]
      ring
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

theorem eψ_eq_one (h : IsGaugePot R B ψ W) {x : R3} (hx : R < ‖x‖) : eψ ψ x = 1 := by
  simp [eψ, h.zero x hx]

/-- **Gauge step for the data.** If `A₁ - A₂ = ∇ψ` with gauge data `ψ`, the data of `(A₁, q₁)`
contained in those of `(A₂, q₂)` are contained in those of `(A₁, q₂)`. -/
theorem exteriorMagDataSubset_gauge (h : IsGaugePot R B ψ W) {A₁ A₂ : Fin 3 → R3 → ℂ}
    (hA₂ : ∀ j, MemLp (A₂ j) ⊤ volume)
    (hW : ∀ j x, W j x = A₁ j x - A₂ j x) {q₁ q₂ : R3 → ℂ} (hq₂ : MemLp q₂ ⊤ volume)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    ExteriorMagDataSubset R R' A₁ q₁ A₁ q₂ := by
  intro u₁ hu₁
  obtain ⟨u₂, hu₂, hagree⟩ := hdata u₁ hu₁
  refine ⟨fun x ↦ eψ ψ x * u₂ x, isMagSol_gauge h hA₂ hW hq₂ hu₂, ?_⟩
  filter_upwards [hagree] with x hx hxb hxc
  rw [eψ_eq_one h (by simpa using hxc), one_mul, hx hxb hxc]

end Gauge

section Bridge

/-- **M5 gauge bridge.** Equal curls give gauge data for `A₁ - A₂` (from M5a), hence the data of
`(A₁, q₁)` inside those of `(A₂, q₂)` are inside those of `(A₁, q₂)`: after the gauge the two
problems share the potential `A₁`. -/
theorem exteriorMagDataSubset_common_of_curl {R R' a : ℝ} (hR : 0 ≤ R)
    {A₁ A₂ : Fin 3 → R3 → ℂ}
    (hm₁ : ∀ j, StronglyMeasurable (A₁ j)) (hm₂ : ∀ j, StronglyMeasurable (A₂ j))
    (hb₁ : ∀ j x, ‖A₁ j x‖ ≤ a) (hb₂ : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hs₁ : ∀ j x, x ∉ closedBall (0 : R3) R → A₁ j x = 0)
    (hs₂ : ∀ j x, x ∉ closedBall (0 : R3) R → A₂ j x = 0)
    (hcurl : CurlEqDistr A₁ A₂) {q₁ q₂ : R3 → ℂ} (hq₂ : MemLp q₂ ⊤ volume)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    ExteriorMagDataSubset R R' A₁ q₁ A₁ q₂ := by
  obtain ⟨ψ, hψm, hψb, hψ0, hψg⟩ :=
    BoundedMagneticCalderonPoincare3D.exists_gradient_of_curlEqDistr hR hm₁ hm₂ hb₁ hb₂ hs₁ hs₂
      hcurl
  have ha : 0 ≤ a := (norm_nonneg _).trans (hb₁ 0 0)
  set B := max (3 * (2 * a) * R) (2 * a)
  have h : IsGaugePot R B ψ (fun j x ↦ A₁ j x - A₂ j x) :=
    { meas := hψm
      bound := fun x ↦ (hψb x).trans (le_max_left _ _)
      zero := hψ0
      wmeas := fun j ↦ (hm₁ j).sub (hm₂ j)
      wbound := fun j x ↦ ((norm_sub_le _ _).trans (by linarith [hb₁ j x, hb₂ j x])).trans
        (le_max_right _ _)
      wzero := fun j x hx ↦ by simp [hs₁ j x hx, hs₂ j x hx]
      grad := hψg }
  have hA₂ : ∀ j, MemLp (A₂ j) ⊤ volume := fun j ↦
    memLp_top_of_bound (hm₂ j).aestronglyMeasurable _ (Eventually.of_forall (hb₂ j))
  exact exteriorMagDataSubset_gauge h hA₂ (fun _ _ ↦ rfl) hq₂ hdata

end Bridge

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D
