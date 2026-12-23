/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.InverseSemigroup
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral Tails on a Strip (Qiu, Lemma `lem:wide`, eq. `(en)`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Lemma `lem:wide`: for the strip continuation `V_F` of an outer group and `|x| ≤ a`, `L ≥ 0`,
`‖𝟙_{[L,∞)}(H) V_F(x+iY)‖ ≤ C exp{-c L cos(λx) e^{-λ|Y|}}`, `λ = π/(2a)`.
Qiu's proof: "On the real interval a free time `c_F` gives the bound `Ce^{-c_F L}` for the spectral
tail. On the sides and in the strip the bound is `C`. ... apply the maximum principle ... Let
`T → ∞` and use the reflected argument below the real axis."

Here, with the continuous cutoffs `ψ_L(S) = cfc (cut L) S` of `InverseSemigroup` in place of
`𝟙_{[L,∞)}(H)`:

* `norm_le_strip_upper`, `norm_le_strip`: the abstract three-sided maximum principle for a vector
  valued `g`, holomorphic on the open strip `|Re z| < a`, continuous and bounded by `C` on the
  closed strip, with `‖g x‖ ≤ C e^{-K}` on the real segment:
  `‖g(x+iY)‖ ≤ C e^{-K cos(λx) e^{-λ|Y|}}`.
  The majorant is `Re(K e^{iλw}) = K cos(λx) e^{-λY}`; on the top edge of the rectangle of height
  `T` the error `e^{K e^{-λT}}` tends to `1` (Qiu's `sinh(λ(T-Y))/sinh(λT) → e^{-λY}`).
* `norm_cut_le_strip`, `cutDecay_strip`: eq. `(en)` for `ψ_L(S) V`, i.e. `V(x+iY)` has spectral
  decay (`CutDecay`) at the rate `c cos(λx) e^{-λ|Y|}`, the input of `InverseSemigroup`.
* `norm_cut_hol_apply_le`: the free-time real-line input, `‖ψ_L(S) S^c W‖ ≤ ‖W‖ e^{-cL}`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.ReflectionSemigroup

open Filter Topology Complex Set Bornology
open scoped NNReal ComplexOrder Real

/-! ## The scalar majorant -/

theorem re_ofReal_mul_exp_I_mul (K l : ℝ) (w : ℂ) :
    ((K : ℂ) * Complex.exp (I * (l : ℂ) * w)).re =
      K * (Real.exp (-(l * w.im)) * Real.cos (l * w.re)) := by
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  congr 2 <;> simp [Complex.mul_re, Complex.mul_im]

theorem norm_exp_majorant (K l : ℝ) (w : ℂ) :
    ‖Complex.exp ((K : ℂ) * Complex.exp (I * (l : ℂ) * w))‖ =
      Real.exp (K * (Real.exp (-(l * w.im)) * Real.cos (l * w.re))) := by
  rw [Complex.norm_exp, re_ofReal_mul_exp_I_mul]

theorem cos_strip_edge {a : ℝ} (ha : 0 < a) : Real.cos (π / (2 * a) * a) = 0 := by
  rw [show π / (2 * a) * a = π / 2 by field_simp]; exact Real.cos_pi_div_two

theorem cos_strip_edge_neg {a : ℝ} (ha : 0 < a) : Real.cos (π / (2 * a) * -a) = 0 := by
  rw [mul_neg, Real.cos_neg]; exact cos_strip_edge ha

/-! ## The three-sided maximum principle on the half-strip -/

section Strip

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Maximum principle on the upper half-strip** with harmonic majorant `K cos(λx) e^{-λY}`. -/
theorem norm_le_strip_upper {a C K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) {g : ℂ → F}
    (hd : DifferentiableOn ℂ g (Ioo (-a) a ×ℂ univ))
    (hc : ContinuousOn g (Icc (-a) a ×ℂ univ))
    (hbd : ∀ z ∈ Icc (-a) a ×ℂ univ, ‖g z‖ ≤ C)
    (hreal : ∀ x ∈ Icc (-a) a, ‖g x‖ ≤ C * Real.exp (-K))
    {x Y : ℝ} (hx : x ∈ Icc (-a) a) (hY : 0 ≤ Y) :
    ‖g (x + Y * I)‖ ≤
      C * Real.exp (-(K * (Real.exp (-(π / (2 * a) * Y)) * Real.cos (π / (2 * a) * x)))) := by
  set l := π / (2 * a) with hl
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbd 0 (by simp [mem_reProdIm, ha.le]))
  set E : ℂ → ℂ := fun w => Complex.exp ((K : ℂ) * Complex.exp (I * (l : ℂ) * w))
  have hE : Differentiable ℂ E := by fun_prop
  have hEn : ∀ w, ‖E w‖ = Real.exp (K * (Real.exp (-(l * w.im)) * Real.cos (l * w.re))) :=
    norm_exp_majorant K l
  set z0 : ℂ := x + Y * I
  have hz0re : z0.re = x := by simp [z0]
  have hz0im : z0.im = Y := by simp [z0]
  have key : ∀ T : ℝ, Y < T → ‖E z0‖ * ‖g z0‖ ≤ C * Real.exp (K * Real.exp (-(l * T))) := by
    intro T hT
    have hT0 : 0 < T := hY.trans_lt hT
    set U : Set ℂ := Ioo (-a) a ×ℂ Ioo 0 T
    have hsub : closure U ⊆ Icc (-a) a ×ℂ univ := by
      rw [closure_reProdIm, closure_Ioo (by linarith), closure_Ioo hT0.ne]
      exact reProdIm_subset_iff'.2 (Or.inl ⟨subset_rfl, subset_univ _⟩)
    have hUo : U ⊆ Ioo (-a) a ×ℂ univ :=
      reProdIm_subset_iff'.2 (Or.inl ⟨subset_rfl, subset_univ _⟩)
    have hdc : DiffContOnCl ℂ (fun w => E w • g w) U :=
      ⟨(hE.differentiableOn.smul (hd.mono hUo)),
        (hE.continuous.continuousOn.smul (hc.mono hsub))⟩
    have hbdd : IsBounded U := (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
    have hB : ∀ w ∈ frontier U, ‖E w • g w‖ ≤ C * Real.exp (K * Real.exp (-(l * T))) := by
      intro w hw
      have hwS : w ∈ Icc (-a) a ×ℂ univ := hsub (frontier_subset_closure hw)
      rw [norm_smul, hEn]
      have hcos1 : Real.cos (l * w.re) ≤ 1 := Real.cos_le_one _
      rw [frontier_reProdIm, closure_Ioo (by linarith), closure_Ioo hT0.ne,
        frontier_Ioo (a := -a) (b := a) (by linarith), frontier_Ioo hT0] at hw
      rcases hw with ⟨hre, him⟩ | ⟨hre, him⟩
      · rcases him with him | him
        · -- bottom edge: the real segment
          have him0 : w.im = 0 := him
          have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him0])
          have hg := hreal w.re hre
          rw [← hw'] at hg
          rw [him0, mul_zero, neg_zero, Real.exp_zero, one_mul]
          calc Real.exp (K * Real.cos (l * w.re)) * ‖g w‖ ≤ Real.exp K * (C * Real.exp (-K)) :=
                mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) hg (norm_nonneg _)
                  (Real.exp_pos _).le
            _ = C * 1 := by rw [mul_left_comm, ← Real.exp_add]; simp
            _ ≤ C * Real.exp (K * Real.exp (-(l * T))) :=
                mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) hC
        · -- top edge
          have himT : w.im = T := him
          rw [himT]
          have h1 : Real.exp (K * (Real.exp (-(l * T)) * Real.cos (l * w.re))) ≤
              Real.exp (K * Real.exp (-(l * T))) := by
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK)
            calc Real.exp (-(l * T)) * Real.cos (l * w.re) ≤ Real.exp (-(l * T)) * 1 :=
                  mul_le_mul_of_nonneg_left hcos1 (Real.exp_pos _).le
              _ = _ := mul_one _
          calc _ ≤ Real.exp (K * Real.exp (-(l * T))) * C :=
                mul_le_mul h1 (hbd w hwS) (norm_nonneg _) (Real.exp_pos _).le
            _ = _ := mul_comm _ _
      · -- the vertical sides `Re w = ± a`
        have hcos0 : Real.cos (l * w.re) = 0 := by
          rcases hre with hre | hre
          · have : w.re = -a := hre
            rw [this, hl]; exact cos_strip_edge_neg ha
          · have : w.re = a := hre
            rw [this, hl]; exact cos_strip_edge ha
        rw [hcos0, mul_zero, mul_zero, Real.exp_zero, one_mul]
        exact (hbd w hwS).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by positivity)))
    have hz0U : z0 ∈ closure U := by
      rw [closure_reProdIm, closure_Ioo (by linarith), closure_Ioo hT0.ne, mem_reProdIm,
        hz0re, hz0im]
      exact ⟨hx, hY, hT.le⟩
    have := norm_le_of_forall_mem_frontier_norm_le hbdd hdc hB hz0U
    rwa [norm_smul] at this
  have hEpos : 0 < ‖E z0‖ := by rw [hEn]; exact Real.exp_pos _
  have hlim : Tendsto (fun T : ℝ => C * Real.exp (K * Real.exp (-(l * T))) / ‖E z0‖) atTop
      (𝓝 (C * Real.exp (K * 0) / ‖E z0‖)) := by
    have hl0 : 0 < l := by positivity
    have h1 : Tendsto (fun T : ℝ => Real.exp (-(l * T))) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hl0)
      simpa [Function.comp_def] using this
    exact (((h1.const_mul K).rexp).const_mul C).div_const _
  have hfin : ‖g z0‖ ≤ C * Real.exp (K * 0) / ‖E z0‖ := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop Y] with T hT
    rw [le_div_iff₀ hEpos, mul_comm]
    exact key T hT
  calc ‖g z0‖ ≤ C * Real.exp (K * 0) / ‖E z0‖ := hfin
    _ = C * Real.exp (-(K * (Real.exp (-(l * Y)) * Real.cos (l * x)))) := by
      rw [hEn, hz0re, hz0im, mul_zero, Real.exp_zero, mul_one, div_eq_mul_inv, ← Real.exp_neg]

/-- **Maximum principle on the strip**, both halves (Qiu: "use the reflected argument below the
real axis"): `‖g(x+iY)‖ ≤ C exp{-K cos(λx) e^{-λ|Y|}}`. -/
theorem norm_le_strip {a C K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) {g : ℂ → F}
    (hd : DifferentiableOn ℂ g (Ioo (-a) a ×ℂ univ))
    (hc : ContinuousOn g (Icc (-a) a ×ℂ univ))
    (hbd : ∀ z ∈ Icc (-a) a ×ℂ univ, ‖g z‖ ≤ C)
    (hreal : ∀ x ∈ Icc (-a) a, ‖g x‖ ≤ C * Real.exp (-K))
    {x : ℝ} (hx : x ∈ Icc (-a) a) (Y : ℝ) :
    ‖g (x + Y * I)‖ ≤
      C * Real.exp (-(K * (Real.exp (-(π / (2 * a) * |Y|)) * Real.cos (π / (2 * a) * x)))) := by
  rcases le_or_gt 0 Y with hY | hY
  · rw [abs_of_nonneg hY]; exact norm_le_strip_upper ha hK hd hc hbd hreal hx hY
  · -- reflect: `h w = g (-w)`
    have hneg : ∀ {s : Set ℝ}, (∀ t, t ∈ s ↔ -t ∈ s) → ∀ w, w ∈ s ×ℂ univ → -w ∈ s ×ℂ univ := by
      intro s hs w hw
      simp only [mem_reProdIm, mem_univ, and_true, Complex.neg_re] at hw ⊢
      exact (hs _).1 hw
    have hIoo : ∀ t, t ∈ Ioo (-a) a ↔ -t ∈ Ioo (-a) a := fun t => by
      simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hIcc : ∀ t, t ∈ Icc (-a) a ↔ -t ∈ Icc (-a) a := fun t => by
      simp only [mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    set h : ℂ → F := fun w => g (-w)
    have hd' : DifferentiableOn ℂ h (Ioo (-a) a ×ℂ univ) :=
      hd.comp differentiable_neg.differentiableOn (fun w hw => hneg hIoo w hw)
    have hc' : ContinuousOn h (Icc (-a) a ×ℂ univ) :=
      hc.comp continuous_neg.continuousOn (fun w hw => hneg hIcc w hw)
    have hbd' : ∀ z ∈ Icc (-a) a ×ℂ univ, ‖h z‖ ≤ C := fun z hz => hbd _ (hneg hIcc z hz)
    have hreal' : ∀ t ∈ Icc (-a) a, ‖h t‖ ≤ C * Real.exp (-K) := fun t ht => by
      simpa [h] using hreal (-t) ((hIcc t).1 ht)
    have := norm_le_strip_upper ha hK hd' hc' hbd' hreal' ((hIcc x).1 hx) (neg_nonneg.2 hY.le)
    have he : -((((-x : ℝ)) : ℂ) + ((-Y : ℝ) : ℂ) * I) = (x : ℂ) + (Y : ℂ) * I := by
      push_cast; ring
    simp only [h, he] at this
    rw [abs_of_neg hY]
    convert this using 6
    rw [mul_neg, Real.cos_neg]

end Strip

/-! ## Eq. `(en)` for the continuous cutoffs -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →L[ℂ] H}

/-- **Free-time real-line input**: `‖ψ_L(S) S^c W‖ ≤ ‖W‖ e^{-cL}` (Qiu: "a free time `c_F` gives
the bound `Ce^{-c_F L}`"). -/
theorem norm_cut_hol_apply_le (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {c : ℝ} (hc : 0 < c) (L : ℝ)
    (W : H) : ‖cfc (cut L) S (hol S (c : ℂ) W)‖ ≤ ‖W‖ * Real.exp (-(c * L)) := by
  have h := norm_cfc_mul_hol_le hS hS1 (ψ := cut L) (continuous_cut L).continuousOn
    (fun x _ _ => by
      rw [cut, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutR_nonneg _ _)]
      exact cutR_le_one _ _)
    (L := L) (fun x hx _ => by rw [cut, Complex.ofReal_re, cutR_eq_zero hx.le, Complex.ofReal_zero])
    hc
  calc ‖cfc (cut L) S (hol S (c : ℂ) W)‖ = ‖(cfc (cut L) S * hol S (c : ℂ)) W‖ := rfl
    _ ≤ ‖cfc (cut L) S * hol S (c : ℂ)‖ * ‖W‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp (-(c * L)) * ‖W‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- **Eq. `(en)`**: if `V` is holomorphic on the open strip `|Re z| < a`, continuous and bounded by
`C` on the closed strip, and its spectral tails on the real segment satisfy
`‖ψ_L(S) V(x)‖ ≤ C e^{-cL}`, then `‖ψ_L(S) V(x+iY)‖ ≤ C exp{-c L cos(λx) e^{-λ|Y|}}`. -/
theorem norm_cut_le_strip {a C c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {V : ℂ → H}
    (hd : DifferentiableOn ℂ V (Ioo (-a) a ×ℂ univ))
    (hcont : ContinuousOn V (Icc (-a) a ×ℂ univ))
    (hbd : ∀ z ∈ Icc (-a) a ×ℂ univ, ‖V z‖ ≤ C)
    (hreal : ∀ x ∈ Icc (-a) a, ∀ L : ℝ, 0 ≤ L → ‖cfc (cut L) S (V x)‖ ≤ C * Real.exp (-(c * L)))
    {x : ℝ} (hx : x ∈ Icc (-a) a) (Y : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ‖cfc (cut L) S (V (x + Y * I))‖ ≤
      C * Real.exp (-(c * L * (Real.exp (-(π / (2 * a) * |Y|)) * Real.cos (π / (2 * a) * x)))) := by
  refine norm_le_strip (g := fun z => cfc (cut L) S (V z)) ha (mul_nonneg hc hL)
    ((cfc (cut L) S).differentiable.comp_differentiableOn hd)
    ((cfc (cut L) S).continuous.comp_continuousOn hcont) (fun z hz => ?_)
    (fun t ht => hreal t ht L hL) hx Y
  calc ‖cfc (cut L) S (V z)‖ ≤ ‖cfc (cut L) S‖ * ‖V z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * C := mul_le_mul (norm_cfc_cut_le S L) (hbd z hz) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

/-- **Eq. `(en)` as `CutDecay`**: `V(x+iY)` has spectral decay at the rate
`κ = c cos(λx) e^{-λ|Y|}`, ready for the inverse semigroup (`invSemi`). -/
theorem cutDecay_strip {a C c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {V : ℂ → H}
    (hd : DifferentiableOn ℂ V (Ioo (-a) a ×ℂ univ))
    (hcont : ContinuousOn V (Icc (-a) a ×ℂ univ))
    (hbd : ∀ z ∈ Icc (-a) a ×ℂ univ, ‖V z‖ ≤ C)
    (hreal : ∀ x ∈ Icc (-a) a, ∀ L : ℝ, 0 ≤ L → ‖cfc (cut L) S (V x)‖ ≤ C * Real.exp (-(c * L)))
    {x : ℝ} (hx : x ∈ Icc (-a) a) (Y : ℝ) :
    CutDecay S C (c * Real.cos (π / (2 * a) * x) * Real.exp (-(π / (2 * a) * |Y|)))
      (V (x + Y * I)) := by
  refine ⟨hbd _ ?_, fun L hL => (norm_cut_le_strip ha hc hd hcont hbd hreal hx Y hL).trans_eq ?_⟩
  · simp [mem_reProdIm, Complex.add_re, hx.1, hx.2]
  · congr 2; ring

end Operators

end StatMech.Ising.Scaling.ReflectionSemigroup
