/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.RamanujanMaster.Continuation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Mellin transform of the line integral

Write `K = kernel φ m` and `H_c(y) = lineInt φ m c (log y) = ∫ K(c + it) y^{-(c + it)} dt`. For
`0 < c₁ < Re s < c₂ < b`:

* on `(0, 1]`, Fubini and `∫₀¹ y^{s - 1 - z} dy = 1/(s - z)` give
  `∫₀¹ y^{s-1} H_{c₁}(y) dy = ∫ K(c₁ + it)/(s - c₁ - it) dt`;
* on `(1, ∞)`, `∫₁^∞ y^{s - 1 - z} dy = -1/(s - z)` gives
  `∫₁^∞ y^{s-1} H_{c₂}(y) dy = ∫ K(c₂ + it)/(c₂ + it - s) dt`;
* Cauchy's formula on the rectangles `[c₁, c₂] × [-T, T]` and `T → ∞` (`Hyp.cauchy_strip`):
  `∫ K(c₂ + it)/(c₂ + it - s) dt - ∫ K(c₁ + it)/(c₁ + it - s) dt = 2π K(s)`.

Since `H_c(y) = 2π G(y)` for every `c` (`RamanujanMaster.Continuation`), this gives
`∫₀^∞ y^{s-1} 2π G(y) dy = 2π K(s)` (`Hyp.integral_cpow_mul_two_pi_Gfun`).
-/

open Complex Set Real MeasureTheory Filter Metric
open scoped Topology Interval

@[expose] public section

noncomputable section

namespace MetaMathlibExt.RamanujanMaster

open MetaMathlibExt.RectCauchy

variable {φ : ℂ → ℂ} {F : ℝ → ℂ} {b C P : ℝ} {m : ℕ}

lemma integrand_zero : integrand φ m 0 = kernel φ m := by
  funext z; simp [integrand]

/-- `y^{s-1} e^{-z log y} = y^{s - 1 - z}` for `y > 0`. -/
lemma cpow_mul_exp_log {y : ℝ} (hy : 0 < y) (s z : ℂ) :
    (y : ℂ) ^ (s - 1) * Complex.exp (-(z * (Real.log y : ℂ))) = (y : ℂ) ^ (s - 1 - z) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [show s - 1 - z = (s - 1) + -z by ring, Complex.cpow_add _ _ hy',
    Complex.cpow_def_of_ne_zero hy' (-z), ← Complex.ofReal_log hy.le]
  ring_nf

/-- **One piece of the Mellin transform**, by Fubini. -/
theorem Hyp.piece (H : Hyp φ b C P) (hm : b ≤ m) {S : Set ℝ} (hS : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) {c : ℝ} (hc : 0 < c) (hcb : c < b) (s : ℂ)
    (hyint : IntegrableOn (fun y : ℝ => y ^ (s.re - 1 - c)) S)
    (J : ℝ → ℂ) (hJ : ∀ t : ℝ, ∫ y in S, (y : ℂ) ^ (s - 1 - (c + t * I)) = J t) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * lineInt φ m c (Real.log y)) S ∧
      ∫ y in S, (y : ℂ) ^ (s - 1) * lineInt φ m c (Real.log y) =
        ∫ t : ℝ, kernel φ m (c + t * I) * J t := by
  have hpole : ∀ n : ℕ, c ≠ -n := pos_ne_neg_nat hc
  have hKc : Continuous fun t : ℝ => kernel φ m (c + t * I) := by
    have := H.continuous_line hm 0 hcb hpole
    rwa [integrand_zero] at this
  have hKi : Integrable fun t : ℝ => kernel φ m (c + t * I) := by
    have := H.integrable_line hm (u := 0) (by simp; linarith [H.hP]) hcb hpole
    rwa [integrand_zero] at this
  set μ := volume.restrict S
  set f : ℝ → ℝ → ℂ := fun y t => (y : ℂ) ^ (s - 1 - (c + t * I)) * kernel φ m (c + t * I)
  have hfe : ∀ y ∈ S, (y : ℂ) ^ (s - 1) * lineInt φ m c (Real.log y) = ∫ t, f y t := by
    intro y hy
    have hy0 : 0 < y := hSpos hy
    unfold lineInt
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [f, integrand]
    rw [← cpow_mul_exp_log hy0]
    ring
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    refine ContinuousOn.aestronglyMeasurable ?_ (hS.prod MeasurableSet.univ)
    intro p hp
    have h1 : 0 < p.1 := hSpos hp.1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul ?_ (hKc.continuousAt.comp continuous_snd.continuousAt)
    exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
      (by simpa using Complex.ofReal_mem_slitPlane.mpr h1)
  have hfi : Integrable (Function.uncurry f) (μ.prod volume) := by
    refine Integrable.mono' (hyint.mul_prod hKi.norm) hmeas ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    refine (ae_restrict_iff' (hS.prod MeasurableSet.univ)).mpr (Eventually.of_forall fun p hp => ?_)
    have h1 : 0 < p.1 := hSpos hp.1
    simp only [Function.uncurry, f, norm_mul]
    rw [norm_cpow_eq_rpow_re_of_pos h1]
    simp
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun (hfi.integral_prod_left) (fun y hy => (hfe y hy).symm) hS
  · rw [setIntegral_congr_fun hS hfe]
    rw [integral_integral_swap hfi]
    congr 1; funext t
    simp only [f]
    rw [integral_mul_const, hJ t, mul_comm]

lemma integral_Ioc_cpow {r : ℂ} (hr : -1 < r.re) :
    ∫ y in Ioc (0 : ℝ) 1, (y : ℂ) ^ r = 1 / (r + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hr)]
  have hr1 : r + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hr1, sub_zero]

lemma integral_Ioi_one_cpow {r : ℂ} (hr : r.re < -1) :
    ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ r = -1 / (r + 1) := by
  rw [integral_Ioi_cpow_of_lt hr zero_lt_one, Complex.ofReal_one, Complex.one_cpow]

/-- **Cauchy's formula on the strip** `c₁ ≤ Re z ≤ c₂`. -/
theorem Hyp.cauchy_strip (H : Hyp φ b C P) (hm : b ≤ m) {s : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h₁ : c₁ < s.re) (h₂ : s.re < c₂) (hc₂ : c₂ < b) :
    (∫ t : ℝ, kernel φ m (c₂ + t * I) / ((c₂ + t * I) - s)) -
      (∫ t : ℝ, kernel φ m (c₁ + t * I) / ((c₁ + t * I) - s)) = 2 * π * kernel φ m s := by
  have hu : |(0 : ℂ).im| < π - P := by simp; linarith [H.hP]
  set f : ℂ → ℂ := fun z => kernel φ m z / (z - s)
  have hline : ∀ c : ℝ, 0 < c → c < b → c ≠ s.re → Integrable fun t : ℝ => f (c + t * I) := by
    intro c hc hcb hcs
    have hKi := H.integrable_line hm hu hcb (pos_ne_neg_nat hc)
    rw [integrand_zero] at hKi
    have hKc := H.continuous_line hm 0 hcb (pos_ne_neg_nat hc)
    rw [integrand_zero] at hKc
    have hd : 0 < |c - s.re| := abs_pos.mpr (sub_ne_zero.mpr hcs)
    have hne : ∀ t : ℝ, (c : ℂ) + t * I - s ≠ 0 := fun t h => by
      have := congrArg Complex.re h; simp at this; exact hcs (by linarith)
    refine Integrable.mono' (hKi.norm.div_const |c - s.re|)
      ((hKc.div (by fun_prop) hne).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    simp only [f, norm_div]
    have h1 : |c - s.re| ≤ ‖(c : ℂ) + t * I - s‖ := by
      have := abs_re_le_norm ((c : ℂ) + t * I - s); simpa using this
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd h1
  have hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| → ‖f (x + t * I)‖ ≤ ε := by
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := H.strip_decay (m := m) hu hc₂ (x₁ := c₁) ε hε
    refine ⟨max T₀ (|s.im| + 1), fun x hx t ht => ?_⟩
    have hK := hT₀ x hx t (le_trans (le_max_left _ _) ht)
    rw [integrand_zero] at hK
    have h1 : 1 ≤ ‖(x : ℂ) + t * I - s‖ := by
      have := abs_im_le_norm ((x : ℂ) + t * I - s)
      simp at this
      have := abs_sub_abs_le_abs_sub t s.im
      linarith [le_trans (le_max_right _ _) ht]
    simp only [f, norm_div]
    calc ‖kernel φ m (x + t * I)‖ / ‖(x : ℂ) + t * I - s‖ ≤ ‖kernel φ m (x + t * I)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) one_pos h1
      _ ≤ ε := by rw [div_one]; exact hK
  have hlim := tendsto_rectInt_strip (f := f) (by linarith) (hline c₁ hc₁ (by linarith) h₁.ne)
    (hline c₂ (by linarith) hc₂ h₂.ne') hdec
  have hev : (fun T : ℝ => rectInt f ⟨c₁, -T⟩ ⟨c₂, T⟩) =ᶠ[atTop]
      fun _ => 2 * π * I * kernel φ m s := by
    refine (eventually_gt_atTop |s.im|).mono fun T hT => ?_
    have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < b} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have hK : DifferentiableOn ℂ (kernel φ m) {z : ℂ | 0 < z.re ∧ z.re < b} := by
      intro z hz
      have := H.differentiableAt_integrand hm 0 hz.2 (ne_neg_nat_of_re fun n => pos_ne_neg_nat hz.1 n)
      rw [integrand_zero] at this
      exact this.differentiableWithinAt
    refine rectInt_div_sub hU hK ?_ (by simpa using h₁) (by simpa using h₂) ?_ ?_
    · intro z hz
      rw [mem_reProdIm] at hz
      obtain ⟨hre, -⟩ := hz
      rw [Set.uIcc_of_le (by simp; linarith)] at hre
      simp only [Set.mem_Icc] at hre
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    · simp; linarith [neg_abs_le s.im]
    · simp; linarith [le_abs_self s.im]
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have hI : I ≠ 0 := I_ne_zero
  apply mul_left_cancel₀ hI
  simp only [f] at h
  rw [h]; ring

/-- **Mellin transform of the line integral** (R5b): `∫₀^∞ y^{s-1} 2π G(y) dy = 2π K(s)`. -/
theorem Hyp.integral_cpow_mul_two_pi_Gfun (H : Hyp φ b C P) (hm : b ≤ m)
    (hF : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ => φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)) (F x))
    {σ : ℝ} (hσ : σ ≤ m + 1) (hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hFi : IntegrableOn (fun x : ℝ => x ^ (σ - 1) * ‖F x‖) (Ioi 0))
    {s : ℂ} (hs0 : 0 < s.re) (hsb : s.re < b) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * (2 * π * Gfun F m y) = 2 * π * kernel φ m s := by
  set c₁ := s.re / 2
  set c₂ := (s.re + b) / 2
  have hc₁ : 0 < c₁ := by positivity
  have h₁ : c₁ < s.re := by simp only [c₁]; linarith
  have h₂ : s.re < c₂ := by simp only [c₂]; linarith
  have hc₂ : c₂ < b := by simp only [c₂]; linarith
  have hGH : ∀ c : ℝ, 0 < c → c < b → ∀ y ∈ Ioi (0 : ℝ),
      (y : ℂ) ^ (s - 1) * (2 * π * Gfun F m y) = (y : ℂ) ^ (s - 1) * lineInt φ m c (Real.log y) :=
    fun c hc hcb y hy => by rw [H.lineInt_log_eq_Gfun_of_pos hm hF hσ hFm hFi hc hcb hy]
  obtain ⟨hi₁, he₁⟩ := H.piece hm measurableSet_Ioc (fun y hy => hy.1) hc₁ (by linarith) s
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
    (fun t => 1 / (s - (c₁ + t * I))) (fun t => by
      rw [integral_Ioc_cpow (by simp; linarith)]; congr 1; ring)
  obtain ⟨hi₂, he₂⟩ := H.piece hm measurableSet_Ioi (fun y hy => lt_trans zero_lt_one hy)
    (by linarith) hc₂ s (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
    (fun t => -1 / (s - (c₂ + t * I))) (fun t => by
      rw [integral_Ioi_one_cpow (by simp; linarith)]; congr 1; ring)
  have hsub₁ : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun y hy => hy.1
  have hsub₂ : Ioi (1 : ℝ) ⊆ Ioi 0 := fun y hy => lt_trans zero_lt_one hy
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi₁.congr_fun (fun y hy => (hGH c₁ hc₁ (by linarith) y (hsub₁ hy)).symm) measurableSet_Ioc)
      (hi₂.congr_fun (fun y hy => (hGH c₂ (by linarith) hc₂ y (hsub₂ hy)).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc (fun y hy => hGH c₁ hc₁ (by linarith) y (hsub₁ hy)),
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => hGH c₂ (by linarith) hc₂ y (hsub₂ hy)),
    he₁, he₂, ← H.cauchy_strip hm hc₁ h₁ h₂ hc₂]
  have hne : ∀ c : ℝ, c ≠ s.re → ∀ t : ℝ, (c : ℂ) + t * I - s ≠ 0 := fun c hcs t h => by
    have := congrArg Complex.re h; simp at this; exact hcs (by linarith)
  have e₁ : (fun t : ℝ => kernel φ m (c₁ + t * I) * (1 / (s - (c₁ + t * I)))) =
      fun t : ℝ => -(kernel φ m (c₁ + t * I) / ((c₁ + t * I) - s)) := by
    funext t
    have h := hne c₁ h₁.ne t
    have h' : s - (c₁ + t * I) ≠ 0 := fun h2 => h (by linear_combination -h2)
    field_simp
    ring
  have e₂ : (fun t : ℝ => kernel φ m (c₂ + t * I) * (-1 / (s - (c₂ + t * I)))) =
      fun t : ℝ => kernel φ m (c₂ + t * I) / ((c₂ + t * I) - s) := by
    funext t
    have h := hne c₂ h₂.ne' t
    have h' : s - (c₂ + t * I) ≠ 0 := fun h2 => h (by linear_combination -h2)
    field_simp
    ring
  rw [e₁, e₂, integral_neg]
  ring

end MetaMathlibExt.RamanujanMaster
