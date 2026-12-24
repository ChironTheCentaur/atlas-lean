/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ShiftOrbitTests
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.StripDerivative

/-!
# Weighted Strip Vectors

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd` step (ii). The tangential derivatives `V₁, V₂` of a rotated chart vector
`V₀(s) = [R_s F]` carry one factor `cos s` or `sin s` per derivative, because the tangent turns
with the chart. On the strip these factors grow like `e^{|Im z|}`, so `V_j` is not bounded on the
infinite strip and the hypothesis `StripVector` of `eq_one_of_tests` (one bound for `j ≤ 2`) asks
too much for `j = 1, 2`. The offset derivatives carry the compensating factor `h^j`, and
`h e^{Y₀}` stays bounded for `h = c_s e^{-μ Y₀}`, `μ ≥ 1`. This file does the bookkeeping.

* `WStripVector S a c j C V`: holomorphic on the open strip, continuous on the closed one, and on
  `|Re z| ≤ a₁`, `|Im z| ≤ Y` the value `V z` has spectral decay at the rate `rectRate a a₁ c Y`
  with constant `C e^{jY}`.
* `StripVector.weighted` (weight `0`), `WStripVector.add`, `.neg`, `.sum`, and `.cos_smul`,
  `.sin_smul`, which raise the weight by one.
* `not_stripVector_cos_smul`: the unweighted statement fails: `z ↦ cos z • v` is a `StripVector`
  only for `v = 0`.
* `norm_moveData_le_weighted`, `offsetFourierDecay_moveR_of_weighted`,
  `offsetFourierDecay_moveL_of_weighted`: input (ii) for the eq. `(move)` vectors from weighted
  strip vectors `V_j` of weight `j`, with a constant that does not depend on the height once
  `h e^Y ≤ 1`.
* `derivPair_of_real`: a derivative pair of holomorphic vectors on the real segment is a
  derivative pair on the open strip (the generator graph is closed, and the identity theorem).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.WeightedStrip

open Complex Set Filter Topology
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.OffsetFourierDecay StatMech.Ising.Scaling.OffsetDerivsMove
open StatMech.Ising.Scaling.ShiftOrbitTests StatMech.Ising.Scaling.WideStrip
open scoped Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →L[ℂ] H} {U : ℝ → H →L[ℂ] H}

/-! ### Spectral decay is linear -/

theorem cutDecay_add {C C' κ : ℝ} {v w : H} (hv : CutDecay S C κ v) (hw : CutDecay S C' κ w) :
    CutDecay S (C + C') κ (v + w) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hv.1 hw.1), fun L hL => ?_⟩
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hv.2 L hL) (hw.2 L hL))

theorem cutDecay_smul {C κ : ℝ} {v : H} (hv : CutDecay S C κ v) {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) :
    CutDecay S (T * C) κ (t • v) := by
  have hT : 0 ≤ T := (norm_nonneg _).trans ht
  refine ⟨?_, fun L hL => ?_⟩
  · rw [norm_smul]; exact mul_le_mul ht hv.1 (norm_nonneg _) hT
  · rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul ht (hv.2 L hL) (norm_nonneg _) hT

/-! ### Growth of `cos` and `sin` on the strip -/

theorem norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖cexp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simpa using neg_le_abs z.im
  have h2 : ‖cexp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simpa using le_abs_self z.im
  rw [Complex.cos, norm_div, Complex.norm_two]
  linarith [norm_add_le (cexp (z * I)) (cexp (-z * I))]

theorem norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖cexp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simpa using neg_le_abs z.im
  have h2 : ‖cexp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; gcongr; simpa using le_abs_self z.im
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  linarith [norm_sub_le (cexp (-z * I)) (cexp (z * I))]

/-! ### Weighted strip vectors -/

/-- **A strip vector of weight `j`**: holomorphic on `|Re z| < a`, continuous on `|Re z| ≤ a`,
with spectral decay on every rectangle `|Re z| ≤ a₁`, `|Im z| ≤ Y` at the rate of eq. `(en)` and
the constant `C e^{jY}`. -/
structure WStripVector (S : H →L[ℂ] H) (a c : ℝ) (j : ℕ) (C : ℝ) (V : ℂ → H) : Prop where
  hd : DifferentiableOn ℂ V (Ioo (-a) a ×ℂ univ)
  hcont : ContinuousOn V (Icc (-a) a ×ℂ univ)
  hdecay : ∀ a₁ Y : ℝ, 0 ≤ a₁ → a₁ ≤ a → ∀ z : ℂ, |z.re| ≤ a₁ → |z.im| ≤ Y →
    CutDecay S (C * Real.exp (j * Y)) (rectRate a a₁ c Y) (V z)

variable {a c C C' : ℝ} {j : ℕ} {V W : ℂ → H}

/-- A strip vector has weight `0`. -/
theorem _root_.StatMech.Ising.Scaling.OddOrder.StripVector.weighted (hV : StripVector S a C c V)
    (ha : 0 < a) (hc : 0 ≤ c) : WStripVector S a c 0 C V where
  hd := hV.hd
  hcont := hV.hcont
  hdecay a₁ Y h0 h1 z hre him := by
    simpa using cutDecay_rect ha hc h0 h1 hV.hd hV.hcont hV.hbd hV.hreal hre him

namespace WStripVector

theorem zero (S : H →L[ℂ] H) (a c : ℝ) (j : ℕ) : WStripVector S a c j 0 (fun _ => 0) where
  hd := differentiableOn_const _
  hcont := continuousOn_const
  hdecay _ _ _ _ _ _ _ := ⟨by simp, fun L _ => by simp⟩

theorem add (hV : WStripVector S a c j C V) (hW : WStripVector S a c j C' W) :
    WStripVector S a c j (C + C') (fun z => V z + W z) where
  hd := hV.hd.add hW.hd
  hcont := hV.hcont.add hW.hcont
  hdecay a₁ Y h0 h1 z hre him := by
    rw [add_mul]
    exact cutDecay_add (hV.hdecay a₁ Y h0 h1 z hre him) (hW.hdecay a₁ Y h0 h1 z hre him)

theorem neg (hV : WStripVector S a c j C V) : WStripVector S a c j C (fun z => -V z) where
  hd := hV.hd.neg
  hcont := hV.hcont.neg
  hdecay a₁ Y h0 h1 z hre him := by
    simpa using cutDecay_smul (hV.hdecay a₁ Y h0 h1 z hre him) (t := -1) (T := 1) (by simp)

theorem sum {ι : Type*} (F : Finset ι) {C : ι → ℝ} {V : ι → ℂ → H}
    (hV : ∀ i ∈ F, WStripVector S a c j (C i) (V i)) :
    WStripVector S a c j (∑ i ∈ F, C i) (fun z => ∑ i ∈ F, V i z) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using zero S a c j
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hV i (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hV k (Finset.mem_insert_of_mem hk))

theorem mono (hV : WStripVector S a c j C V) (hC : C ≤ C') : WStripVector S a c j C' V where
  hd := hV.hd
  hcont := hV.hcont
  hdecay a₁ Y h0 h1 z hre him := by
    obtain ⟨p, q⟩ := hV.hdecay a₁ Y h0 h1 z hre him
    refine ⟨p.trans (by gcongr), fun L hL => (q L hL).trans (by gcongr)⟩

/-- An entire factor of size `e^{|Im z|}` raises the weight by one. -/
theorem entire_smul (hV : WStripVector S a c j C V) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hge : ∀ z, ‖g z‖ ≤ Real.exp |z.im|) : WStripVector S a c (j + 1) C (fun z => g z • V z) where
  hd := hg.differentiableOn.smul hV.hd
  hcont := hg.continuous.continuousOn.smul hV.hcont
  hdecay a₁ Y h0 h1 z hre him := by
    have := cutDecay_smul (hV.hdecay a₁ Y h0 h1 z hre him)
      ((hge z).trans (Real.exp_le_exp.2 him))
    have e : Real.exp Y * (C * Real.exp (j * Y)) = C * Real.exp ((j + 1 : ℕ) * Y) := by
      rw [show ((j + 1 : ℕ) : ℝ) * Y = Y + j * Y by push_cast; ring, Real.exp_add]; ring
    rwa [e] at this

theorem cos_smul (hV : WStripVector S a c j C V) :
    WStripVector S a c (j + 1) C (fun z => Complex.cos z • V z) :=
  hV.entire_smul Complex.differentiable_cos norm_cos_le_exp

theorem sin_smul (hV : WStripVector S a c j C V) :
    WStripVector S a c (j + 1) C (fun z => Complex.sin z • V z) :=
  hV.entire_smul Complex.differentiable_sin norm_sin_le_exp

end WStripVector

/-- **The unweighted hypothesis fails for the tangential derivatives**: already `z ↦ cos z • v` is
a strip vector (bounded on the infinite strip) only for `v = 0`. -/
theorem not_stripVector_cos_smul (ha : 0 ≤ a) {v : H} (hv : v ≠ 0) :
    ¬ StripVector S a C c (fun z => Complex.cos z • v) := by
  intro h
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hb : ∀ y : ℝ, Real.cosh y * ‖v‖ ≤ C := fun y => by
    have := h.hbd (y * I) (by simp [mem_reProdIm, ha])
    rwa [Complex.cos_mul_I, norm_smul, ← Complex.ofReal_cosh, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos _).le] at this
  have ht : Tendsto (fun y : ℝ => Real.exp y / 2 * ‖v‖) atTop atTop :=
    (Real.tendsto_exp_atTop.atTop_div_const (by norm_num)).atTop_mul_const hv0
  obtain ⟨y, hy⟩ := (ht.eventually_gt_atTop C).exists
  have : Real.exp y / 2 ≤ Real.cosh y := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-y)]
  linarith [hb y, mul_le_mul_of_nonneg_right this hv0.le]

/-! ### Input (ii) with weights -/

/-- `norm_moveData_le` with the factor `h^j` spent on the size of `w_j`. -/
theorem norm_moveData_le_weighted (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hT : TangentialShift S U)
    {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 < h) {w : ℕ → H} {Nw : ℝ}
    (hw : ∀ j ≤ 2, h ^ j * ‖w j‖ ≤ Nw) {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) {A : ℝ × ℝ}
    (hA : |A.1| ≤ 1) : ‖moveData S U σ h w i j A‖ ≤ 8 * Nw := by
  have hs1 : 1 ≤ 2 + σ * A.1 := by
    have := neg_abs_le (σ * A.1); rw [abs_mul, hσ, one_mul] at this; linarith
  have hpos : 0 < (expo σ h A.1).re := by rw [expo_re]; positivity
  have hD := norm_iteratedDeriv_hol_le hS hS1 hpos i
  rw [expo_re] at hD
  have hN0 : 0 ≤ Nw := (by positivity : (0:ℝ) ≤ h ^ 0 * ‖w 0‖).trans (hw 0 (by norm_num))
  have hkey : h ^ i * (2 / ((2 + σ * A.1) * h)) ^ i ≤ 2 ^ i := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [show h * (2 / ((2 + σ * A.1) * h)) = 2 / (2 + σ * A.1) by field_simp]
    exact div_le_self (by norm_num) hs1
  have hfac : (i.factorial : ℝ) * 2 ^ i ≤ 8 := by
    interval_cases i <;> norm_num [Nat.factorial]
  have hr : ‖(σ * h) ^ i * h ^ j‖ = h ^ i * h ^ j := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_mul, hσ, one_mul, abs_of_pos hh]
  calc ‖moveData S U σ h w i j A‖
      = h ^ i * h ^ j * ‖iteratedDeriv i (hol S) (expo σ h A.1) (U (h * A.2) (w j))‖ := by
        rw [moveData, norm_smul, hr]
    _ ≤ h ^ i * h ^ j * (i.factorial * (2 / ((2 + σ * A.1) * h)) ^ i * ‖w j‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hD (hT.contr _ _)
          (norm_nonneg _) (by positivity))
    _ = (i.factorial * (h ^ i * (2 / ((2 + σ * A.1) * h)) ^ i)) * (h ^ j * ‖w j‖) := by ring
    _ ≤ (i.factorial * 2 ^ i) * Nw := by
        gcongr
        exact hw j hj
    _ ≤ 8 * Nw := by gcongr

variable {a₁ Y h : ℝ}

/-- The constant of `offsetFourierDecay_moveR_of_weighted`. -/
noncomputable def weightedConst (K C c : ℝ) : ℝ :=
  4 * (16 * K ^ 2 * (8 * (C * (1 + Real.exp (c + 4)))))

/-- `e^{4hH} V_j(z)`, times `h^j`, is bounded uniformly in the height once `h e^Y ≤ 1`. -/
theorem pow_mul_norm_invSemi_le (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hV : WStripVector S a c j C V)
    (hC : 0 ≤ C) (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (hY : 0 ≤ Y)
    (hh : 0 < h) (h8 : 8 * h ≤ rectRate a a₁ c Y) (hhY : h * Real.exp Y ≤ 1) {z : ℂ}
    (hzre : |z.re| ≤ a₁) (hzim : |z.im| ≤ Y) :
    h ^ j * ‖invSemi S (4 * h) (V z)‖ ≤ C * (1 + Real.exp (c + 4)) := by
  have hv := hV.hdecay a₁ Y ha₁ ha₁a z hzre hzim
  have h1 : h ≤ 1 := by
    refine le_trans ?_ hhY
    exact le_mul_of_one_le_right hh.le (Real.one_le_exp hY)
  have hr := rectRate_le (a₁ := a₁) ha hc hY
  have hb := norm_invSemi_le_uniform hS hS1 (b := 4 * h) (by positivity)
    (by linarith) (by linarith) hv
  have hb' : ‖invSemi S (4 * h) (V z)‖ ≤ C * Real.exp (j * Y) * (1 + Real.exp (c + 4)) := by
    refine hb.trans ?_
    gcongr
    linarith
  calc h ^ j * ‖invSemi S (4 * h) (V z)‖
      ≤ h ^ j * (C * Real.exp (j * Y) * (1 + Real.exp (c + 4))) := by gcongr
    _ = (h * Real.exp Y) ^ j * (C * (1 + Real.exp (c + 4))) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring
    _ ≤ 1 * (C * (1 + Real.exp (c + 4))) := by
        gcongr
        exact pow_le_one₀ (by positivity) hhY
    _ = _ := one_mul _

section Move

variable {V : ℕ → ℂ → H} {C₀ : ℝ}

/-- **Input (ii) for the right outer vector from weighted strip vectors.** `V 0` is a strip vector,
`V j` has weight `j` and constant `C`, and `(V j z, V (j+1) z)` are derivative pairs of the
tangential shift on `|Re z| < a₁`. If `8h ≤ rectRate a a₁ c Y` and `h e^Y ≤ 1`, the offset
coefficients of `W⁺` decay with the constant `weightedConst K C c`, which does not see `h`, `Y`. -/
theorem offsetFourierDecay_moveR_of_weighted (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1)
    (hT : TangentialShift S U) (hU : ShiftCommutes S U) (hUc : ∀ w, Continuous fun y => U y w)
    (hV0 : StripVector S a C₀ c (V 0)) (hV : ∀ j ≤ 2, WStripVector S a c j C (V j)) (hC : 0 ≤ C)
    (hdV : ∀ j < 2, ∀ z : ℂ, |z.re| < a₁ → DerivPair U (V j z) (V (j + 1) z))
    (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (hY : 0 ≤ Y) (hh : 0 < h)
    (h8 : 8 * h ≤ rectRate a a₁ c Y) (hhY : h * Real.exp Y ≤ 1)
    {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ} (hK0 : 0 ≤ K)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {a' Y' : ℝ} (ha' : a' < a₁) (hY' : Y' < Y) :
    OffsetFourierDecay (fun A => c₁ 0 A.1 * c₂ 0 A.2) (moveR S U (V 0) h) a' Y'
      (weightedConst K C c) := by
  have h4 : 4 * h < rectRate a a₁ c Y := by linarith
  refine offsetFourierDecay_moveR hV0 hT ha hc ha₁ ha₁a hh.le (by linarith)
    (cutoff_ne_zero_abs_le hc₁) ha' hY' (fun z hz => ?_)
  have hzre : |z.re| ≤ a₁ := by linarith [hz.1]
  have hzre' : |z.re| < a₁ := by linarith [hz.1]
  have hzim : |z.im| ≤ Y := by linarith [hz.2]
  have hE : ∀ j : ℕ, j ≤ 2 → C * Real.exp (j * Y) ≤ C * Real.exp (2 * Y) := fun j hj => by
    have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    gcongr
  have hdec : ∀ j ≤ 2, CutDecay S (C * Real.exp (2 * Y)) (rectRate a a₁ c Y) (V j z) :=
    fun j hj => by
      obtain ⟨p, q⟩ := (hV j hj).hdecay a₁ Y ha₁ ha₁a z hzre hzim
      exact ⟨p.trans (hE j hj), fun L hL => (q L hL).trans
        (mul_le_mul_of_nonneg_right (hE j hj) (Real.exp_pos _).le)⟩
  have horb := shiftOrbit_invSemi hT hU (b := 4 * h) (by positivity) h4 (v := fun j => V j z) hdec
    (fun j hj y => hdV j hj z hzre' y) (hUc _)
  have hv := cutDecay_rect ha hc ha₁ ha₁a hV0.hd hV0.hcont hV0.hbd hV0.hreal hzre hzim
  refine offsetDerivs_cutoff hc₁ hc₂ (mixedDerivs_moveData hS hS1 (σ := 1) (by norm_num) hh
    horb) hK0 (by positivity) hK₁ hK₂
    (fun i hi j hj A hA => norm_moveData_le_weighted hS hS1 hT (by norm_num) hh
      (fun j hj => pow_mul_norm_invSemi_le hS hS1 (hV j hj) hC ha hc ha₁ ha₁a hY hh h8 hhY
        hzre hzim) hi hj hA)
    (fun B hB => ?_)
  rw [moveR_eq_hol hS hS1 hT hU hh h4 hv (by linarith : |B.1| < 2)]
  simp [moveData, expo]

/-- **Input (ii) for the left outer vector from weighted strip vectors** (as
`offsetFourierDecay_moveR_of_weighted`, at the reflected angle `-z`). -/
theorem offsetFourierDecay_moveL_of_weighted (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1)
    (hT : TangentialShift S U) (hU : ShiftCommutes S U) (hUc : ∀ w, Continuous fun y => U y w)
    (hV0 : StripVector S a C₀ c (V 0)) (hV : ∀ j ≤ 2, WStripVector S a c j C (V j)) (hC : 0 ≤ C)
    (hdV : ∀ j < 2, ∀ z : ℂ, |z.re| < a₁ → DerivPair U (V j z) (V (j + 1) z))
    (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (hY : 0 ≤ Y) (hh : 0 < h)
    (h8 : 8 * h ≤ rectRate a a₁ c Y) (hhY : h * Real.exp Y ≤ 1)
    {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ} (hK0 : 0 ≤ K)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {a' Y' : ℝ} (ha' : a' < a₁) (hY' : Y' < Y) :
    OffsetFourierDecay (fun A => c₁ 0 A.1 * c₂ 0 A.2) (moveL S U (V 0) h) a' Y'
      (weightedConst K C c) := by
  have h4 : 4 * h < rectRate a a₁ c Y := by linarith
  refine offsetFourierDecay_moveL hV0 hT ha hc ha₁ ha₁a hh.le (by linarith)
    (cutoff_ne_zero_abs_le hc₁) ha' hY' (fun z hz => ?_)
  have hzre' : |(-z).re| < a₁ := by rw [neg_re, abs_neg]; linarith [hz.1]
  have hzre := hzre'.le
  have hzim : |(-z).im| ≤ Y := by rw [neg_im, abs_neg]; linarith [hz.2]
  have hE : ∀ j : ℕ, j ≤ 2 → C * Real.exp (j * Y) ≤ C * Real.exp (2 * Y) := fun j hj => by
    have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    gcongr
  have hdec : ∀ j ≤ 2, CutDecay S (C * Real.exp (2 * Y)) (rectRate a a₁ c Y) (V j (-z)) :=
    fun j hj => by
      obtain ⟨p, q⟩ := (hV j hj).hdecay a₁ Y ha₁ ha₁a (-z) hzre hzim
      exact ⟨p.trans (hE j hj), fun L hL => (q L hL).trans
        (mul_le_mul_of_nonneg_right (hE j hj) (Real.exp_pos _).le)⟩
  have horb := shiftOrbit_invSemi hT hU (b := 4 * h) (by positivity) h4 (v := fun j => V j (-z))
    hdec (fun j hj y => hdV j hj (-z) hzre' y) (hUc _)
  have hv := cutDecay_rect ha hc ha₁ ha₁a hV0.hd hV0.hcont hV0.hbd hV0.hreal hzre hzim
  refine offsetDerivs_cutoff hc₁ hc₂ (mixedDerivs_moveData hS hS1 (σ := -1) (by norm_num) hh
    horb) hK0 (by positivity) hK₁ hK₂
    (fun i hi j hj A hA => norm_moveData_le_weighted hS hS1 hT (by norm_num) hh
      (fun j hj => pow_mul_norm_invSemi_le hS hS1 (hV j hj) hC ha hc ha₁ ha₁a hY hh h8 hhY
        hzre hzim) hi hj hA)
    (fun B hB => ?_)
  rw [moveL_eq_hol hS hS1 hT hU hh h4 hv (by linarith : |B.1| < 2)]
  simp [moveData, expo, sub_eq_add_neg]

end Move

/-- The step `h ≤ 2 c_s e^{-μ Y₀}` of the chosen heights satisfies `h e^{Y₀ + 1} ≤ 1` when
`μ ≥ 1` and `c_s ≤ 1/8`. -/
theorem step_mul_exp_le_one {μ cs Y₀ : ℝ} (hμ : 1 ≤ μ) (hcs8 : cs ≤ 1 / 8)
    (hY : 0 ≤ Y₀) (hh : h ≤ 2 * (cs * Real.exp (-(μ * Y₀)))) : h * Real.exp (Y₀ + 1) ≤ 1 := by
  have h1 : Real.exp (-(μ * Y₀)) * Real.exp (Y₀ + 1) ≤ Real.exp 1 := by
    rw [← Real.exp_add]; gcongr; nlinarith
  calc h * Real.exp (Y₀ + 1) ≤ 2 * (cs * Real.exp (-(μ * Y₀))) * Real.exp (Y₀ + 1) := by gcongr
    _ = 2 * cs * (Real.exp (-(μ * Y₀)) * Real.exp (Y₀ + 1)) := by ring
    _ ≤ 2 * (1 / 8) * Real.exp 1 := by gcongr
    _ ≤ 1 := by linarith [Real.exp_one_lt_three]

/-! ### The derivative law off the real axis -/

/-- The generator graph of `U` as a submodule of `H × H`. -/
def derivGraph (U : ℝ → H →L[ℂ] H) : Submodule ℂ (H × H) where
  carrier := {p | DerivPair U p.1 p.2}
  add_mem' h h' := DerivPair.add h h'
  zero_mem' := DerivPair.zero
  smul_mem' c _ h := DerivPair.smul h c

theorem isClosed_derivGraph (hU : ∀ w, Continuous fun y => U y w)
    (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖) : IsClosed (derivGraph U : Set (H × H)) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hp
  exact DerivPair.of_tendsto hU hcontr ((continuous_fst.tendsto _).comp hl)
    ((continuous_snd.tendsto _).comp hl) hu

/-- **The derivative law continues off the real axis**: if `V`, `W` are holomorphic on the open
strip `|Re z| < a` and `(V x, W x)` is a derivative pair for real `x`, then `(V z, W z)` is one
for every `z` of the strip. -/
theorem derivPair_of_real (hU : ∀ w, Continuous fun y => U y w)
    (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖) (hV : DifferentiableOn ℂ V (Ioo (-a) a ×ℂ univ))
    (hW : DifferentiableOn ℂ W (Ioo (-a) a ×ℂ univ))
    (h : ∀ x : ℝ, |x| < a → DerivPair U (V x) (W x)) {z : ℂ} (hz : |z.re| < a) :
    DerivPair U (V z) (W z) := by
  have hcl := isClosed_derivGraph hU hcontr
  have : IsClosed ((derivGraph U : Submodule ℂ (H × H)) : Set (H × H)) := hcl
  have hopen : IsOpen (Ioo (-a) a ×ℂ (univ : Set ℝ)) := isOpen_Ioo.reProdIm isOpen_univ
  have hconv : Convex ℝ (Ioo (-a) a ×ℂ (univ : Set ℝ)) :=
    ((convex_Ioo (-a) a).linear_preimage Complex.reLm).inter
      ((convex_univ (𝕜 := ℝ)).linear_preimage Complex.imLm)
  set q : H × H →L[ℂ] (H × H) ⧸ derivGraph U := (derivGraph U).mkQL with hq
  have hf : DifferentiableOn ℂ (fun z => q (V z, W z)) (Ioo (-a) a ×ℂ univ) :=
    q.differentiable.comp_differentiableOn (hV.prodMk hW)
  have ha : 0 < a := (abs_nonneg _).trans_lt hz
  have h0 : (0 : ℂ) ∈ Ioo (-a) a ×ℂ (univ : Set ℝ) := by simp [mem_reProdIm, ha]
  have hreal : ∀ x : ℝ, |x| < a → q (V x, W x) = 0 := fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2 (h x hx)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), q (V w, W w) = 0 := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    refine ht.frequently (Eventually.frequently ?_)
    have : ∀ᶠ x : ℝ in 𝓝 0, |x| < a :=
      (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simpa using ha))
    filter_upwards [nhdsWithin_le_nhds this] with x hx using hreal x hx
  have hz' : z ∈ Ioo (-a) a ×ℂ (univ : Set ℝ) := by
    simpa [mem_reProdIm] using abs_lt.1 hz
  have := (hf.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected h0 hfreq hz'
  exact (Submodule.Quotient.mk_eq_zero (derivGraph U)).1 this

end StatMech.Ising.Scaling.WeightedStrip
