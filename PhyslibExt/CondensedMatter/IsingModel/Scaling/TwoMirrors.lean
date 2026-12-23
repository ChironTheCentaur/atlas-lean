/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Two-Mirror Lemma: Hilbert-Space Core

This file proves the Hilbert-space core of the two-reflection-plane lemma of Z. Qiu,
*Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section 3, Lemma "Two reflection planes" (`lem:two-mirrors`). The proof follows Qiu's.

In Qiu's argument, after the angular-mode elimination (`AngularModes`), an even-order moment
density has the angular form `c₀ + c₄ e^{4iθ} + cm₄ e^{-4iθ}`. Reflection positivity across the
coordinate plane and across the face-diagonal plane gives two positive semidefinite kernels; the
half-sum of their Gram realizations is a vector `V_A(x)` whose Gram kernel depends on `x + y`
only, and the half-difference, at `x = -u, y = u`, is `c₄ e^{4iu} + cm₄ e^{-4iu}`. Continuing in
`u` to the imaginary axis gives a bounded function, which forces `c₄ = cm₄ = 0`.

Here the vectors are assumed holomorphic on the vertical strip `|Re z| < r`
(the existence of that continuation from a smooth kernel is Qiu's Lemma `lem:wide`, Taylor
argument, and is not proved here). We prove:

* `norm_eq_norm_zero_of_gram_add`: if `V` is holomorphic on the strip and `⟪V x, V y⟫ = g (x + y)`
  for real `x, y`, then `‖V (Y I)‖ = ‖V 0‖` for every real `Y`;
* `two_mirror_core`: if moreover `⟪V_P (-u), S (V_Q u)⟫ = c₄ e^{4iu} + cm₄ e^{-4iu}` for real `u`
  in the strip, with `S` any bounded operator (Qiu's `S = diag(I, -I)`), then `c₄ = cm₄ = 0`;
* `eq_zero_of_bounded_on_imAxis`: the final scalar step.

Auxiliary: `differentiableAt_inner_conj` (`z ↦ ⟪A (conj z), B z⟫` is holomorphic when `A` and
`B` are) and `eqOn_of_eq_on_real` (identity theorem from agreement on real points).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TwoMirrors

open Complex Filter Topology Set ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- The vertical strip `|Re z| < r`. -/
def vStrip (r : ℝ) : Set ℂ := Complex.re ⁻¹' Ioo (-r) r

theorem mem_vStrip {r : ℝ} {z : ℂ} : z ∈ vStrip r ↔ |z.re| < r := by
  simp [vStrip, abs_lt]

theorem isOpen_vStrip (r : ℝ) : IsOpen (vStrip r) :=
  isOpen_Ioo.preimage continuous_re

theorem convex_vStrip (r : ℝ) : Convex ℝ (vStrip r) :=
  (convex_Ioo (-r) r).linear_preimage reLm

theorem ofReal_mem_vStrip {r x : ℝ} : (x : ℂ) ∈ vStrip r ↔ |x| < r := by
  simp [mem_vStrip]

theorem mul_I_mem_vStrip {r : ℝ} (hr : 0 < r) (Y : ℝ) : (Y * I : ℂ) ∈ vStrip r := by
  simp [mem_vStrip, hr]

theorem conj_mem_vStrip {r : ℝ} {z : ℂ} : conj z ∈ vStrip r ↔ z ∈ vStrip r := by
  simp [mem_vStrip]

theorem neg_mem_vStrip {r : ℝ} {z : ℂ} : -z ∈ vStrip r ↔ z ∈ vStrip r := by
  simp [mem_vStrip, abs_neg]

/-- Identity theorem from agreement at real points: two holomorphic functions on a connected
open set that agree at its real points (with at least one real point) agree on it. -/
theorem eqOn_of_eq_on_real {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U)
    (heq : ∀ x : ℝ, (x : ℂ) ∈ U → f x = g x) : EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hc
    hx₀ ?_
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] x₀, f x = g x := by
    have : ∀ᶠ x : ℝ in 𝓝 x₀, (x : ℂ) ∈ U :=
      continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀)
    exact (eventually_nhdsWithin_of_eventually_nhds this).mono fun x hx => heq x hx
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => by
        simpa [Set.mem_compl_singleton_iff, ofReal_inj] using hx)
  exact ht.frequently hev.frequently

/-- If `A` and `B` are holomorphic, `z ↦ ⟪A (conj z), B z⟫` is holomorphic (the inner product is
conjugate-linear in its first entry, which undoes the conjugation). -/
theorem differentiableAt_inner_conj {A B : ℂ → E} {z : ℂ}
    (hA : DifferentiableAt ℂ A (conj z)) (hB : DifferentiableAt ℂ B z) :
    DifferentiableAt ℂ (fun w => ⟪A (conj w), B w⟫) z := by
  have hA' : HasFDerivAt (fun w => A (conj w))
      (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv A (conj z))).restrictScalars ℝ ∘L
        conjCLE.toContinuousLinearMap) z := by
    have h1 := (hA.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have h2 : HasFDerivAt (fun w : ℂ => conj w) conjCLE.toContinuousLinearMap z :=
      conjCLE.toContinuousLinearMap.hasFDerivAt
    exact h1.comp z h2
  have hB' := hB.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hI := hA'.inner ℂ hB'
  refine (hasFDerivAt_of_restrictScalars ℝ hI
    (f' := (1 : ℂ →L[ℂ] ℂ).smulRight (⟪A (conj z), deriv B z⟫ + ⟪deriv A (conj z), B z⟫)) ?_)
    |>.differentiableAt
  ext
  simp [inner_smul_left, inner_smul_right]
  ring

theorem differentiableOn_inner_conj {A B : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hA : DifferentiableOn ℂ A (conj '' U)) (hB : DifferentiableOn ℂ B U)
    (hUc : IsOpen (conj '' U)) :
    DifferentiableOn ℂ (fun w => ⟪A (conj w), B w⟫) U := fun z hz =>
  (differentiableAt_inner_conj ((hA _ ⟨z, hz, rfl⟩).differentiableAt (hUc.mem_nhds ⟨z, hz, rfl⟩))
    ((hB z hz).differentiableAt (hU.mem_nhds hz))).differentiableWithinAt

theorem conj_image_vStrip (r : ℝ) : conj '' vStrip r = vStrip r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩; exact conj_mem_vStrip.2 hw
  · intro hz; exact ⟨conj z, conj_mem_vStrip.2 hz, by simp⟩

/-- **Constant norm on the imaginary axis.** If `V` is holomorphic on the strip `|Re z| < r` and
its Gram kernel on real points depends only on `x + y`, then `‖V (Y I)‖ = ‖V 0‖` for all real
`Y`. (Qiu, arXiv:2612.26587, proof of `lem:two-mirrors`: "a holomorphic vector on `Re z ∈ I`
with `‖V_A(iY)‖ = ‖V_A(0)‖`".) -/
theorem norm_eq_norm_zero_of_gram_add {V : ℂ → E} {r : ℝ} (hr : 0 < r)
    (hV : DifferentiableOn ℂ V (vStrip r))
    (hG : ∃ g : ℝ → ℂ, ∀ x y : ℝ, |x| < r → |y| < r → ⟪V x, V y⟫ = g (x + y)) (Y : ℝ) :
    ‖V (Y * I)‖ = ‖V 0‖ := by
  obtain ⟨g, hg⟩ := hG
  have hS := isOpen_vStrip r
  have hSc : IsPreconnected (vStrip r) := (convex_vStrip r).isPreconnected
  -- Step 1: for real `x` and `w` with `Re w = 0`, `⟪V x, V w⟫ = ⟪V 0, V (w + x)⟫`.
  have step1 : ∀ x : ℝ, |x| < r → ∀ w : ℂ, w.re = 0 → ⟪V x, V w⟫ = ⟪V 0, V (w + x)⟫ := by
    intro x hx
    set D : Set ℂ := Complex.re ⁻¹' (Ioo (-r) r ∩ Ioo (-r - x) (r - x)) with hD
    have hDo : IsOpen D := (isOpen_Ioo.inter isOpen_Ioo).preimage continuous_re
    have hDc : IsPreconnected D :=
      (((convex_Ioo _ _).inter (convex_Ioo _ _)).linear_preimage reLm).isPreconnected
    have hDS : ∀ w ∈ D, w ∈ vStrip r := fun w hw => hw.1
    have hDS' : ∀ w ∈ D, w + x ∈ vStrip r := fun w hw => by
      simp only [vStrip, mem_preimage, add_re, ofReal_re, mem_Ioo]
      exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hf : DifferentiableOn ℂ (fun w => ⟪V x, V w⟫) D :=
      ((innerSL ℂ (V x)).differentiable.comp_differentiableOn (hV.mono hDS))
    have hg' : DifferentiableOn ℂ (fun w => ⟪V 0, V (w + x)⟫) D := by
      have : DifferentiableOn ℂ (fun w => V (w + x)) D :=
        hV.comp (differentiableOn_id.add_const _) (fun w hw => hDS' w hw)
      exact (innerSL ℂ (V 0)).differentiable.comp_differentiableOn this
    have h0 : ((0 : ℝ) : ℂ) ∈ D := by
      simp only [hD, mem_preimage, ofReal_re, mem_Ioo, mem_inter_iff]
      have := abs_lt.1 hx
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have key := eqOn_of_eq_on_real hDo hDc hf hg' h0 (fun y hy => by
      have hy1 : |y| < r := by
        have := hy.1; simp only [ofReal_re, mem_Ioo] at this; exact abs_lt.2 this
      have hyx : |y + x| < r := by
        have := hy.2; simp only [ofReal_re, mem_Ioo] at this
        exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩
      have h0 := hg 0 (y + x) (by simp [hr]) hyx
      rw [ofReal_zero] at h0
      rw [hg x y hx hy1, ← ofReal_add, h0, zero_add, add_comm])
    intro w hw
    apply key
    simp only [hD, mem_preimage, mem_Ioo, mem_inter_iff, hw]
    have := abs_lt.1 hx
    exact ⟨⟨by linarith, hr⟩, by linarith, by linarith⟩
  -- Step 2: fix `w = Y I` and continue in the first slot.
  set w : ℂ := Y * I with hw
  have hwre : w.re = 0 := by simp [hw]
  have hF1 : DifferentiableOn ℂ (fun z => ⟪V (conj z), V w⟫) (vStrip r) :=
    differentiableOn_inner_conj hS (by rwa [conj_image_vStrip]) (differentiableOn_const _)
      (by rw [conj_image_vStrip]; exact hS)
  have hF2 : DifferentiableOn ℂ (fun z => ⟪V 0, V (z + w)⟫) (vStrip r) := by
    have : DifferentiableOn ℂ (fun z => V (z + w)) (vStrip r) :=
      hV.comp (differentiableOn_id.add_const _) (fun z hz => by
        simpa [mem_vStrip, hwre] using hz)
    exact (innerSL ℂ (V 0)).differentiable.comp_differentiableOn this
  have key := eqOn_of_eq_on_real hS hSc hF1 hF2 (x₀ := 0) (by simp [mem_vStrip, hr])
    (fun x hx => by
      simp only [conj_ofReal]
      rw [step1 x (ofReal_mem_vStrip.1 hx) w hwre, add_comm])
  have hm : (-(Y : ℂ) * I) ∈ vStrip r := by simpa [neg_mul] using mul_I_mem_vStrip hr (-Y)
  have := key hm
  simp only [map_mul, map_neg, conj_ofReal, conj_I, neg_mul, mul_neg, neg_neg, hw] at this
  have h2 : -((Y : ℂ) * I) + (Y : ℂ) * I = 0 := by ring
  rw [h2] at this
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have h3 : ‖V (Y * I)‖ ^ 2 = ‖V 0‖ ^ 2 := by exact_mod_cast this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- **Scalar step.** If `c₄ e^{-4Y} + cm₄ e^{4Y}` (the fourth harmonic `c₄ e^{4iz} + cm₄ e^{-4iz}`
at `z = Y I`) is bounded in `Y ∈ ℝ`, both coefficients vanish. -/
theorem eq_zero_of_bounded_on_imAxis {c₄ cm₄ : ℂ} {M : ℝ}
    (hb : ∀ Y : ℝ, ‖c₄ * exp (4 * I * (Y * I)) + cm₄ * exp (-4 * I * (Y * I))‖ ≤ M) :
    c₄ = 0 ∧ cm₄ = 0 := by
  have hnorm : ∀ Y : ℝ, ‖c₄‖ * Real.exp (-4 * Y) ≤ M + ‖cm₄‖ * Real.exp (4 * Y) ∧
      ‖cm₄‖ * Real.exp (4 * Y) ≤ M + ‖c₄‖ * Real.exp (-4 * Y) := by
    intro Y
    have e1 : ‖c₄ * exp (4 * I * (Y * I))‖ = ‖c₄‖ * Real.exp (-4 * Y) := by
      rw [norm_mul, norm_exp]; congr 2; simp
    have e2 : ‖cm₄ * exp (-4 * I * (Y * I))‖ = ‖cm₄‖ * Real.exp (4 * Y) := by
      rw [norm_mul, norm_exp]; congr 2; simp
    have h := hb Y
    constructor
    · have := norm_sub_le (c₄ * exp (4 * I * (Y * I)) + cm₄ * exp (-4 * I * (Y * I)))
        (cm₄ * exp (-4 * I * (Y * I)))
      simp only [add_sub_cancel_right] at this
      linarith
    · have := norm_sub_le (c₄ * exp (4 * I * (Y * I)) + cm₄ * exp (-4 * I * (Y * I)))
        (c₄ * exp (4 * I * (Y * I)))
      simp only [add_sub_cancel_left] at this
      linarith
  -- a positive multiple of `exp (4 T)` bounded by a constant for all `T ≥ 0` is impossible
  have kill : ∀ {a b : ℝ}, 0 ≤ b → (∀ T : ℝ, 0 ≤ T → a * Real.exp (4 * T) ≤ M + b) → a ≤ 0 := by
    intro a b hb0 h
    by_contra ha
    push Not at ha
    have hM : 0 ≤ M + b := le_trans (by positivity) (h 0 le_rfl)
    set T := (M + b) / a / 4 + 1 with hT
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    have h1 := h T hT0
    have h2 : 4 * T + 1 ≤ Real.exp (4 * T) := by linarith [Real.add_one_le_exp (4 * T)]
    have h3 : a * (4 * T + 1) ≤ M + b := le_trans (mul_le_mul_of_nonneg_left h2 ha.le) h1
    have h4 : a * (4 * T + 1) = (M + b) + 5 * a := by rw [hT]; field_simp; ring
    linarith
  constructor
  · have := kill (a := ‖c₄‖) (b := ‖cm₄‖) (norm_nonneg _) (fun T hT => by
      have h := (hnorm (-T)).1
      have : Real.exp (4 * -T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h' : ‖cm₄‖ * Real.exp (4 * -T) ≤ ‖cm₄‖ := by
        simpa using mul_le_mul_of_nonneg_left this (norm_nonneg cm₄)
      have : -4 * -T = 4 * T := by ring
      rw [this] at h
      linarith)
    exact norm_le_zero_iff.1 this
  · have := kill (a := ‖cm₄‖) (b := ‖c₄‖) (norm_nonneg _) (fun T hT => by
      have h := (hnorm T).2
      have : Real.exp (-4 * T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h' : ‖c₄‖ * Real.exp (-4 * T) ≤ ‖c₄‖ := by
        simpa using mul_le_mul_of_nonneg_left this (norm_nonneg c₄)
      linarith)
    exact norm_le_zero_iff.1 this

/-- **Two-mirror lemma, Hilbert-space core** (Qiu, arXiv:2612.26587, `lem:two-mirrors`).

Let `V_P, V_Q` be holomorphic on the strip `|Re z| < r`, each with Gram kernel on real points
depending only on `x + y` (Qiu: the half-sum of the two reflection-positive kernels is
`c₀(Θ R_b A, R_b B)`, `b = (x + y)/2`). Let `S` be a bounded operator (Qiu: `S = diag(I, -I)`) with
`⟪V_P (-u), S (V_Q u)⟫ = c₄ e^{4iu} + cm₄ e^{-4iu}` for real `|u| < r` (Qiu: the half-difference
of the kernels). Then `c₄ = cm₄ = 0`. -/
theorem two_mirror_core {VP VQ : ℂ → E} {S : E →L[ℂ] E} {r : ℝ} (hr : 0 < r)
    (hP : DifferentiableOn ℂ VP (vStrip r)) (hQ : DifferentiableOn ℂ VQ (vStrip r))
    (hgP : ∃ g : ℝ → ℂ, ∀ x y : ℝ, |x| < r → |y| < r → ⟪VP x, VP y⟫ = g (x + y))
    (hgQ : ∃ g : ℝ → ℂ, ∀ x y : ℝ, |x| < r → |y| < r → ⟪VQ x, VQ y⟫ = g (x + y))
    {c₄ cm₄ : ℂ}
    (hmix : ∀ u : ℝ, |u| < r →
      ⟪VP (-(u : ℂ)), S (VQ u)⟫ = c₄ * exp (4 * I * u) + cm₄ * exp (-4 * I * u)) :
    c₄ = 0 ∧ cm₄ = 0 := by
  have hS := isOpen_vStrip r
  have hSc : IsPreconnected (vStrip r) := (convex_vStrip r).isPreconnected
  -- `H z = ⟪V_P (-conj z), S (V_Q z)⟫` is holomorphic on the strip
  have hA : DifferentiableOn ℂ (fun u => VP (-u)) (conj '' vStrip r) := by
    rw [conj_image_vStrip]
    exact hP.comp (differentiableOn_neg _) (fun u hu => neg_mem_vStrip.2 hu)
  have hB : DifferentiableOn ℂ (fun z => S (VQ z)) (vStrip r) :=
    S.differentiable.comp_differentiableOn hQ
  have hH := differentiableOn_inner_conj hS hA hB (by rw [conj_image_vStrip]; exact hS)
  have hh : DifferentiableOn ℂ (fun z => c₄ * exp (4 * I * z) + cm₄ * exp (-4 * I * z))
      (vStrip r) := by fun_prop
  have key := eqOn_of_eq_on_real hS hSc hH hh (x₀ := 0) (by simp [mem_vStrip, hr])
    (fun u hu => by simpa [conj_ofReal] using hmix u (ofReal_mem_vStrip.1 hu))
  refine eq_zero_of_bounded_on_imAxis (M := ‖VP 0‖ * ‖S‖ * ‖VQ 0‖) fun Y => ?_
  have h := key (mul_I_mem_vStrip hr Y)
  simp only [map_mul, conj_ofReal, conj_I, mul_neg, neg_neg] at h
  rw [← h]
  calc ‖⟪VP (Y * I), S (VQ (Y * I))⟫‖ ≤ ‖VP (Y * I)‖ * ‖S (VQ (Y * I))‖ := norm_inner_le_norm _ _
    _ ≤ ‖VP (Y * I)‖ * (‖S‖ * ‖VQ (Y * I)‖) :=
        mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
    _ = ‖VP 0‖ * ‖S‖ * ‖VQ 0‖ := by
        rw [norm_eq_norm_zero_of_gram_add hr hP hgP, norm_eq_norm_zero_of_gram_add hr hQ hgQ]
        ring

end StatMech.Ising.Scaling.TwoMirrors
