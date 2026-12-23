/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrder
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.StripTail
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.InverseSemigroupUniform
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# One Center in Odd Order: the Outer Vectors of Eq. `(move)` and Eq. `(one)` (piece 2d-5C)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, eq. `(move)`: for groups `F₋, F₊` in the negative and positive sectors and offsets
`hA, hB` relative to the slab,
`W⁻(A,z) = e^{(2+A_t)hH} U(hA_y) V_{ΘF₋}(-z)`, `W⁺(B,z) = e^{(2-B_t)hH} U(hB_y) V_{F₊}(z)`.

This file wires the concrete objects of pieces 2d-1..2d-3 into eq. `(one)`:
* `moveR`, `moveL`: the vectors of eq. `(move)`, with `e^{bH} = invSemi` (2d-3), `S = e^{-H}`, `U` a
  tangential shift commuting with the spectral cutoffs, and `V` the strip extension of `lem:wide`
  (2d-1, `WideStrip.lem_wide_closed`).
* `cutDecay_rect`: on the closed rectangle `|Re z| ≤ a₁`, `|Im z| ≤ Y₀` the strip extension has
  spectral decay at the uniform rate `κ = c cos(λa₁) e^{-λY₀}` (from eq. `(en)`, 2d-2).
* `differentiableOn_moveR`, `differentiableOn_moveL`: for `3h < κ` the outer vectors are holomorphic
  on the rectangle; `hol_moveR`: at every angle `P(b) W⁺ = U(hB_y)V(z)` (Qiu: "its shifted
  representative maps to `UV` under `P(b)`").
* `offsetCoeff`: the Fourier coefficient in the offset (normalized Haar measure on the torus of
  period four, `[-2,2]²`) of `χ(A) W(A,z)`, `χ` the cutoff equal to one on `supp ρ`.

The two inputs that are not yet proved are named and taken as hypotheses:
* `OffsetFourierDecay` (step (ii)): the coefficients are holomorphic on the rectangle, continuous on
  its closure, with `‖W_i(z)‖ ≤ C (1 + |i|)^{-4}` uniformly (Qiu: "integration by parts in the
  offset"; "the same argument applies to rotated derivatives"). This also carries the
  height-independent size of the coefficients: `ReflectionSemigroup.norm_invSemi_le` alone gives a
  constant of order `κ⁻¹`, which grows with `Y₀`.
* `RealAxisPairing` (step (iv)): on the real chart the paired Fourier sum equals the moment
  `Q(α + x)` (stationarity + representative formula, Lemma `slab`).
* `CostRealInput` is the real-axis input of `lem:cost` (eq. `(polar)` and the `L⁴` representative
  bounds), already a hypothesis of `SlabCost.norm_apply_le_cost` (2d-4).

`eq_one_of_move` is eq. `(one)` for these concrete coefficients.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.OddOrder

open Complex Set Filter Topology MeasureTheory
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.ReflectionSemigroup
open scoped Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →L[ℂ] H}

/-! ### Spectral decay on the rectangle -/

/-- Spectral decay at rate `κ` implies decay at every smaller rate. -/
theorem CutDecay.mono_rate {C κ κ' : ℝ} (hκ : κ' ≤ κ) {v : H} (hv : CutDecay S C κ v) :
    CutDecay S C κ' v := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hv.1
  refine ⟨hv.1, fun L hL => (hv.2 L hL).trans ?_⟩
  gcongr

/-- A contraction commuting with the spectral cutoffs (Qiu: "`U` commutes with the spectral
projections") preserves spectral decay. -/
theorem CutDecay.apply {T : H →L[ℂ] H} (hT : ∀ w, ‖T w‖ ≤ ‖w‖)
    (hcomm : ∀ L : ℝ, T * cfc (cut L) S = cfc (cut L) S * T) {C κ : ℝ} {v : H}
    (hv : CutDecay S C κ v) : CutDecay S C κ (T v) := by
  refine ⟨(hT v).trans hv.1, fun L hL => ?_⟩
  have : cfc (cut L) S (T v) = T (cfc (cut L) S v) := by
    rw [← opMul_apply, ← hcomm L, opMul_apply]
  rw [this]
  exact (hT _).trans (hv.2 L hL)

/-- The uniform spectral rate on the closed rectangle `|Re z| ≤ a₁ ≤ a`, `|Im z| ≤ Y₀`. -/
noncomputable def rectRate (a a₁ c Y₀ : ℝ) : ℝ :=
  c * Real.cos (π / (2 * a) * a₁) * Real.exp (-(π / (2 * a) * Y₀))

/-- **Eq. `(en)` on the rectangle**: the strip extension of `lem:wide` has spectral decay at the
uniform rate `κ = c cos(λa₁) e^{-λY₀}` on `|Re z| ≤ a₁`, `|Im z| ≤ Y₀`. -/
theorem cutDecay_rect {a a₁ C c Y₀ : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁)
    (ha₁a : a₁ ≤ a) {V : ℂ → H}
    (hd : DifferentiableOn ℂ V (Ioo (-a) a ×ℂ univ))
    (hcont : ContinuousOn V (Icc (-a) a ×ℂ univ))
    (hbd : ∀ z ∈ Icc (-a) a ×ℂ univ, ‖V z‖ ≤ C)
    (hreal : ∀ x ∈ Icc (-a) a, ∀ L : ℝ, 0 ≤ L → ‖cfc (cut L) S (V x)‖ ≤ C * Real.exp (-(c * L)))
    {z : ℂ} (hzre : |z.re| ≤ a₁) (hzim : |z.im| ≤ Y₀) :
    CutDecay S C (rectRate a a₁ c Y₀) (V z) := by
  have hx : z.re ∈ Icc (-a) a := ⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re]⟩
  have h := cutDecay_strip (S := S) ha hc hd hcont hbd hreal hx z.im
  rw [re_add_im] at h
  refine CutDecay.mono_rate ?_ h
  have hlam : 0 < π / (2 * a) := by positivity
  have hpi2 : π / (2 * a) * a₁ ≤ π / 2 := by
    calc π / (2 * a) * a₁ ≤ π / (2 * a) * a := by gcongr
      _ = π / 2 := by field_simp
  have hcos : Real.cos (π / (2 * a) * a₁) ≤ Real.cos (π / (2 * a) * z.re) := by
    rw [← Real.cos_abs (π / (2 * a) * z.re), abs_mul, abs_of_pos hlam]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by gcongr)
  have hcos0 : 0 ≤ Real.cos (π / (2 * a) * a₁) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) hpi2
  have hexp : Real.exp (-(π / (2 * a) * Y₀)) ≤ Real.exp (-(π / (2 * a) * |z.im|)) := by
    gcongr
  unfold rectRate
  gcongr
  exact mul_nonneg hc (hcos0.trans hcos)

/-! ### The outer vectors of eq. `(move)` -/

/-- The right outer vector `W⁺(B,z) = e^{(2-B_t)hH} U(hB_y) V_{F₊}(z)`. -/
noncomputable def moveR (S : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) (V : ℂ → H) (h : ℝ) (B : ℝ × ℝ)
    (z : ℂ) : H :=
  invSemi S ((2 - B.1) * h) (U (h * B.2) (V z))

/-- The left outer vector `W⁻(A,z) = e^{(2+A_t)hH} U(hA_y) V_{ΘF₋}(-z)` (`ΘR_z = R_{-z}Θ`). -/
noncomputable def moveL (S : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) (V : ℂ → H) (h : ℝ) (A : ℝ × ℝ)
    (z : ℂ) : H :=
  invSemi S ((2 + A.1) * h) (U (h * A.2) (V (-z)))

theorem neg_mem_rect {a Y : ℝ} {z : ℂ} (hz : z ∈ rect a Y) : -z ∈ rect a Y := by
  simp only [rect, mem_reProdIm, mem_Ioo, neg_re, neg_im] at hz ⊢
  exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩

theorem rect_subset_strip {a a₁ Y : ℝ} (ha₁ : a₁ ≤ a) :
    rect a₁ Y ⊆ Ioo (-a) a ×ℂ univ := by
  intro z hz
  simp only [rect, mem_reProdIm, mem_Ioo] at hz ⊢
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩

/-- The hypotheses of `lem:wide` + eq. `(en)` on the strip `|Re z| ≤ a` (the output shape of
`WideStrip.lem_wide_closed`, with the free-time real input of `norm_cut_hol_apply_le`). -/
structure StripVector (S : H →L[ℂ] H) (a C c : ℝ) (V : ℂ → H) : Prop where
  hd : DifferentiableOn ℂ V (Ioo (-a) a ×ℂ univ)
  hcont : ContinuousOn V (Icc (-a) a ×ℂ univ)
  hbd : ∀ z ∈ Icc (-a) a ×ℂ univ, ‖V z‖ ≤ C
  hreal : ∀ x ∈ Icc (-a) a, ∀ L : ℝ, 0 ≤ L → ‖cfc (cut L) S (V x)‖ ≤ C * Real.exp (-(c * L))

/-- Tangential shifts: contractions commuting with the spectral cutoffs. -/
structure TangentialShift (S : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) : Prop where
  contr : ∀ y w, ‖U y w‖ ≤ ‖w‖
  comm : ∀ y (L : ℝ), U y * cfc (cut L) S = cfc (cut L) S * U y

variable {U : ℝ → H →L[ℂ] H} {V : ℂ → H} {a a₁ C c Y₀ h : ℝ}

theorem StripVector.cutDecay_shift (hV : StripVector S a C c V) (hU : TangentialShift S U)
    (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (y : ℝ) {z : ℂ}
    (hzre : |z.re| ≤ a₁) (hzim : |z.im| ≤ Y₀) :
    CutDecay S C (rectRate a a₁ c Y₀) (U y (V z)) :=
  CutDecay.apply (hU.contr y) (hU.comm y)
    (cutDecay_rect ha hc ha₁ ha₁a hV.hd hV.hcont hV.hbd hV.hreal hzre hzim)

/-- **The right outer vector is holomorphic** on `|Re z| < a₁`, `|Im z| < Y₀` once the shortening
`(2 - B_t)h ≤ 3h` is below the rate `κ` (Qiu: "choose `c_*` so that ... `3h ≤ κ/2`"). -/
theorem differentiableOn_moveR (hV : StripVector S a C c V) (hU : TangentialShift S U)
    (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (hh : 0 ≤ h)
    (h3 : 3 * h < rectRate a a₁ c Y₀) {B : ℝ × ℝ} (hB : |B.1| ≤ 1) :
    DifferentiableOn ℂ (moveR S U V h B) (rect a₁ Y₀) := by
  have hb0 : 0 ≤ (2 - B.1) * h := mul_nonneg (by linarith [le_abs_self B.1]) hh
  have hbκ : (2 - B.1) * h < rectRate a a₁ c Y₀ := by
    have : (2 - B.1) * h ≤ 3 * h := by nlinarith [neg_abs_le B.1]
    linarith
  refine differentiableOn_invSemi (C := C) hb0 hbκ (isOpen_Ioo.reProdIm isOpen_Ioo)
    ((U (h * B.2)).differentiable.comp_differentiableOn (hV.hd.mono (rect_subset_strip ha₁a)))
    (fun z hz => ?_)
  obtain ⟨hre, him⟩ := ChartPairing.abs_le_of_mem_rect hz
  exact hV.cutDecay_shift hU ha hc ha₁ ha₁a _ hre him

/-- **The left outer vector is holomorphic** on the same rectangle. -/
theorem differentiableOn_moveL (hV : StripVector S a C c V) (hU : TangentialShift S U)
    (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (hh : 0 ≤ h)
    (h3 : 3 * h < rectRate a a₁ c Y₀) {A : ℝ × ℝ} (hA : |A.1| ≤ 1) :
    DifferentiableOn ℂ (moveL S U V h A) (rect a₁ Y₀) := by
  have hb0 : 0 ≤ (2 + A.1) * h := mul_nonneg (by linarith [neg_abs_le A.1]) hh
  have hbκ : (2 + A.1) * h < rectRate a a₁ c Y₀ := by
    have : (2 + A.1) * h ≤ 3 * h := by nlinarith [le_abs_self A.1]
    linarith
  have hneg : DifferentiableOn ℂ (fun z => V (-z)) (rect a₁ Y₀) :=
    (hV.hd.mono (rect_subset_strip ha₁a)).comp differentiable_neg.differentiableOn
      (fun z hz => neg_mem_rect hz)
  refine differentiableOn_invSemi (C := C) hb0 hbκ (isOpen_Ioo.reProdIm isOpen_Ioo)
    ((U (h * A.2)).differentiable.comp_differentiableOn hneg) (fun z hz => ?_)
  obtain ⟨hre, him⟩ := ChartPairing.abs_le_of_mem_rect (neg_mem_rect hz)
  exact hV.cutDecay_shift hU ha hc ha₁ ha₁a _ hre him

/-- **Real-angle identification** (Qiu: "its shifted representative maps to `UV` under `P(b)`, so
injectivity of `P(b)` identifies it with the displayed vector"): `S^b W⁺(B,z) = U(hB_y)V(z)` for
`b = (2 - B_t)h > 0`, at every point of the closed rectangle. -/
theorem hol_moveR (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hV : StripVector S a C c V)
    (hU : TangentialShift S U) (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a)
    (hh : 0 < h) (h3 : 3 * h < rectRate a a₁ c Y₀) {B : ℝ × ℝ} (hB : |B.1| ≤ 1) {z : ℂ}
    (hzre : |z.re| ≤ a₁) (hzim : |z.im| ≤ Y₀) :
    hol S (((2 - B.1) * h : ℝ) : ℂ) (moveR S U V h B z) = U (h * B.2) (V z) := by
  have hb0 : 0 < (2 - B.1) * h := mul_pos (by linarith [le_abs_self B.1]) hh
  have hbκ : (2 - B.1) * h < rectRate a a₁ c Y₀ := by
    have : (2 - B.1) * h ≤ 3 * h := by nlinarith [neg_abs_le B.1]
    linarith
  exact hol_invSemi hS hS1 hb0 hbκ (hV.cutDecay_shift hU ha hc ha₁ ha₁a _ hzre hzim)

/-- The (height-dependent) norm bound of the inverse semigroup: `‖W⁺(B,z)‖ ≤
C e^{b+2κ}(1 - e^{-(κ-b)})⁻¹`. The uniform bound used in eq. `(one)` is part of
`OffsetFourierDecay`. -/
theorem norm_moveR_le (hV : StripVector S a C c V) (hU : TangentialShift S U)
    (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (hh : 0 ≤ h)
    (h3 : 3 * h < rectRate a a₁ c Y₀) {B : ℝ × ℝ} (hB : |B.1| ≤ 1) {z : ℂ}
    (hzre : |z.re| ≤ a₁) (hzim : |z.im| ≤ Y₀) :
    ‖moveR S U V h B z‖ ≤ C * Real.exp ((2 - B.1) * h + 2 * rectRate a a₁ c Y₀) *
      (1 - Real.exp (-(rectRate a a₁ c Y₀ - (2 - B.1) * h)))⁻¹ := by
  have hb0 : 0 ≤ (2 - B.1) * h := mul_nonneg (by linarith [le_abs_self B.1]) hh
  have hbκ : (2 - B.1) * h < rectRate a a₁ c Y₀ := by
    have : (2 - B.1) * h ≤ 3 * h := by nlinarith [neg_abs_le B.1]
    linarith
  exact norm_invSemi_le hb0 hbκ (hV.cutDecay_shift hU ha hc ha₁ ha₁a _ hzre hzim)

/-- **Height-independent size of the right outer vector** (2d-5D-1): for `6h ≤ κ`,
`‖W⁺(B,z)‖ ≤ C (1 + e^{κ + 3h})` on the closed rectangle (`norm_invSemi_le_uniform`). -/
theorem norm_moveR_le_uniform (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hV : StripVector S a C c V)
    (hU : TangentialShift S U) (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a)
    (hh : 0 ≤ h) (hκ : 0 < rectRate a a₁ c Y₀) (h6 : 6 * h ≤ rectRate a a₁ c Y₀) {B : ℝ × ℝ}
    (hB : |B.1| ≤ 1) {z : ℂ} (hzre : |z.re| ≤ a₁) (hzim : |z.im| ≤ Y₀) :
    ‖moveR S U V h B z‖ ≤ C * (1 + Real.exp (rectRate a a₁ c Y₀ + 3 * h)) := by
  have hb0 : 0 ≤ (2 - B.1) * h := mul_nonneg (by linarith [le_abs_self B.1]) hh
  have hb3 : (2 - B.1) * h ≤ 3 * h := by nlinarith [neg_abs_le B.1]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hV.hbd 0 (by simp [mem_reProdIm, ha.le]))
  refine (norm_invSemi_le_uniform hS hS1 hb0 hκ (by linarith)
    (hV.cutDecay_shift hU ha hc ha₁ ha₁a _ hzre hzim)).trans ?_
  gcongr

/-- **Height-independent size of the left outer vector** (2d-5D-1). -/
theorem norm_moveL_le_uniform (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hV : StripVector S a C c V)
    (hU : TangentialShift S U) (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a)
    (hh : 0 ≤ h) (hκ : 0 < rectRate a a₁ c Y₀) (h6 : 6 * h ≤ rectRate a a₁ c Y₀) {A : ℝ × ℝ}
    (hA : |A.1| ≤ 1) {z : ℂ} (hzre : |z.re| ≤ a₁) (hzim : |z.im| ≤ Y₀) :
    ‖moveL S U V h A z‖ ≤ C * (1 + Real.exp (rectRate a a₁ c Y₀ + 3 * h)) := by
  have hb0 : 0 ≤ (2 + A.1) * h := mul_nonneg (by linarith [neg_abs_le A.1]) hh
  have hb3 : (2 + A.1) * h ≤ 3 * h := by nlinarith [le_abs_self A.1]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hV.hbd 0 (by simp [mem_reProdIm, ha.le]))
  have hre : |(-z).re| ≤ a₁ := by rwa [neg_re, abs_neg]
  have him : |(-z).im| ≤ Y₀ := by rwa [neg_im, abs_neg]
  refine (norm_invSemi_le_uniform hS hS1 hb0 hκ (by linarith)
    (hV.cutDecay_shift hU ha hc ha₁ ha₁a _ hre him)).trans ?_
  gcongr

/-! ### Fourier coefficients in the offset and the two inputs -/

/-- The Fourier coefficient in the offset `A` of `χ(A) W(A,z)`, with normalized Haar measure on the
torus of period four (`[-2,2]²`, extending by zero), phase `e^{-iπ i·A/2}`. -/
noncomputable def offsetCoeff (χ : ℝ × ℝ → ℝ) (W : ℝ × ℝ → ℂ → H) (i : ℤ × ℤ) (z : ℂ) : H :=
  ((1 : ℂ) / 16) • ∫ A in Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
    Complex.exp (-(π * I / 2) * ((i.1 : ℂ) * A.1 + (i.2 : ℂ) * A.2)) • ((χ A : ℂ) • W A z)

/-- **Input (ii): Fourier decay in the offset** (Qiu: "integration by parts in the offset", "the
same argument applies to rotated derivatives"). Every coefficient is holomorphic on `|Re z| < a`,
`|Im z| < Y`, continuous on the closure, and `‖W_i(z)‖ ≤ C fourierWeight i =
C ((1 + |i₁|)(1 + |i₂|))^{-2}` there, uniformly in the height. (Restated in 2d-5D-2 from
`C (1 + |i₁| + |i₂|)^{-4}`, which is stronger than what `ChartPairing` uses and would need
derivatives of order four; this form needs only the mixed `(2,2)` derivative.) Proved from
derivative data of the cutoff product in `OffsetFourierDecay.offsetFourierDecay_of_derivs`. -/
def OffsetFourierDecay (χ : ℝ × ℝ → ℝ) (W : ℝ × ℝ → ℂ → H) (a Y C : ℝ) : Prop :=
  ∀ i : ℤ × ℤ, DiffContOnCl ℂ (offsetCoeff χ W i) (rect a Y) ∧
    ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ Y → ‖offsetCoeff χ W i z‖ ≤ C * fourierWeight i

/-- **The real-axis input of `lem:cost`** (eq. `(polar)` + `L⁴` representatives, as in 2d-4):
`‖Q_n^N W_q(x)‖ ≤ C₁ (1 + |q|)^{-4} M^N` for every block `n`. -/
def CostRealInput (D : ℤ × ℤ → H →L[ℂ] H) (Wc : ℤ × ℤ → ℂ → H) (a : ℝ) (N : ℕ) (M C₁ : ℝ) :
    Prop :=
  ∀ n q, ∀ x : ℝ, |x| ≤ a →
    ‖((slabAbs (D n)) ^ N : H →L[ℂ] H) (Wc q x)‖ ≤
      C₁ * ((1 + (|(q.1 : ℝ)| + |(q.2 : ℝ)|)) ^ 4)⁻¹ * M ^ N

/-- **Input (iv): the real-axis identity** (not yet proved; stationarity + the representative
formula of Lemma `slab`): on the real chart the paired Fourier sum is the moment `Q(α + x)`. -/
def RealAxisPairing (Q : ℝ → ℂ) (α : ℝ) (B : H →L[ℂ] H →L[ℂ] ℂ) (D : ℤ × ℤ → H →L[ℂ] H)
    (Wm Wp : ℤ × ℤ → ℂ → H) (a₀ : ℝ) : Prop :=
  ∀ x ∈ Ioo (-a₀) a₀,
    ∑' pq : (ℤ × ℤ) × (ℤ × ℤ), B (Wm pq.1 x) (D (pq.1 + pq.2) (Wp pq.2 x)) = Q (α + x)

/-- The chart data of `OddOrder.ChartPairing` built from the two Fourier families. -/
noncomputable def chartPairingOf {μ a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hM : 0 ≤ M) (ha₀ : a₀ ≤ π / (2 * μ))
    (B : H →L[ℂ] H →L[ℂ] ℂ) (hB : ‖B‖ ≤ 1) (D : ℤ × ℤ → H →L[ℂ] H) (Wm Wp : ℤ × ℤ → ℂ → H)
    (hm : ∀ i, DiffContOnCl ℂ (Wm i) (rect (π / (2 * μ)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μ) →
      |z.im| ≤ Y → ‖Wm i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ i, DiffContOnCl ℂ (Wp i) (rect (π / (2 * μ)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μ) →
      |z.im| ≤ Y → ‖Wp i z‖ ≤ C₀ * fourierWeight i)
    (hcost : CostRealInput D Wp (π / (2 * μ)) N M C₁) :
    ChartPairing H μ a₀ K₀ Y N M Cm C₀ C₁ where
  B := B
  norm_B := hB
  D := D
  Wm := Wm
  Wp := Wp
  hWm i := (hm i).1.differentiableOn.mono (ChartPairing.rect_subset ha₀)
  norm_Wm i z hz := by
    obtain ⟨hre, him⟩ := ChartPairing.abs_le_of_mem_rect hz
    exact (hm i).2 z (hre.trans ha₀) (by linarith)
  hWp i := (hp i).1
  norm_Wp i z hre him := (hp i).2 z hre him
  cost_real n q x hx := (hcost n q x hx).trans (by
    gcongr
    exact inv_pow_four_le_fourierWeight q)

/-- **Eq. `(one)` for the outer vectors of eq. `(move)`** (Qiu `sec:odd`). Per frame `α` the
groups give strip vectors `Vm α`, `Vp α` (`lem:wide`, `W⁻` built from `V_{ΘF₋}`, `W⁺` from
`V_{F₊}`); per height `k` the slab width is `h_k = c_* e^{-μY₀(k)}` and the slab actions `D α k n`
come with the `lem:cost` real input at cost `M_k = C h_k^{-2} a_k`, `log a_k = o(Y₀(k))`. Given
input (ii) (`OffsetFourierDecay`, constants uniform in `α, k`) and input (iv)
(`RealAxisPairing`), the moment `Q` is entire and `|Q(θ)| ≤ exp((2μ + o(1))Y)` on
`|Im θ| = Y = Y₀ - 2`. -/
theorem eq_one_of_move {Q : ℝ → ℂ} {μ a₀ K₀ : ℝ} (hμ : 0 < μ) (ha₀ : π / 8 < a₀)
    (ha₀μ : a₀ ≤ π / (2 * μ)) (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {cs C : ℝ} (hcs : 0 < cs) (hC : 0 < C) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0)) {Cm C₀ C₁ : ℝ} (hCm : 0 < Cm)
    (_hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (S : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) (Vm Vp : ℝ → ℂ → H) (χ : ℝ × ℝ → ℝ)
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1) (D : ℝ → ℕ → ℤ × ℤ → H →L[ℂ] H)
    (hdm : ∀ α k, OffsetFourierDecay χ (moveL S U (Vm α) (cs * Real.exp (-(μ * Y₀ k))))
      (π / (2 * μ)) (Y₀ k) Cm)
    (hdp : ∀ α k, OffsetFourierDecay χ (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k))))
      (π / (2 * μ)) (Y₀ k) C₀)
    (hcost : ∀ α k, CostRealInput (D α k)
      (offsetCoeff χ (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k))))) (π / (2 * μ)) (N k)
      (C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k) C₁)
    (hreal : ∀ α ∈ frames, ∀ k, RealAxisPairing Q α (B α) (D α k)
      (offsetCoeff χ (moveL S U (Vm α) (cs * Real.exp (-(μ * Y₀ k)))))
      (offsetCoeff χ (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k))))) a₀) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μ + ε k) * (Y₀ k - 2)) := by
  have hM : ∀ k, 0 ≤ C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k := fun k => by
    have := ha k; positivity
  exact eq_one hμ ha₀ ha₀μ hK hY₀2 hY₀ hN hcs hC ha hlog hCm
    (fun α k => chartPairingOf hC₁ (hM k) ha₀μ (B α) (hB α) (D α k) _ _
      (hdm α k) (hdp α k) (hcost α k))
    (fun α hα k x hx => hreal α hα k x hx)

end StatMech.Ising.Scaling.OddOrder
