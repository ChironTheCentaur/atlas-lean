/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffsetDerivsMove
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The Shift Inputs from the Tests (piece 2d-5D-4)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd` step (ii): the displacement derivative "falls on the tests". This file
discharges the two named inputs of `OffsetDerivsMove.eq_one_of_orbit`:

* `shiftCommutes_of_commute`: `ShiftCommutes S U` (each `U(y)` commutes with every `cfc f S`)
  follows from `U(y) S = S U(y)`, since `S ≥ 0` is selfadjoint (Mathlib's
  `IsSelfAdjoint.commute_cfc`); likewise `tangentialShift_of_commute`.
* `shiftOrbit_invSemi`: if the test orbit `y ↦ U(y) v₀` is `C²` with derivatives `U(y) v₁`,
  `U(y) v₂` and the `v_j` have spectral decay at rate `κ > b`, then the orbit of
  `w_j = e^{bH} v_j` is `C²` with derivatives `U(y) w₁`, `U(y) w₂` (`ShiftOrbit`): the series
  `e^{bH} = ∑ₖ P_k` is differentiated term by term, with the summable bound
  `‖P_k U(y) v‖ ≤ ‖P_k v‖` uniform in `y`.
* `norm_invSemi_rect_le`: the height-uniform bound `‖e^{4hH} V(z)‖ ≤ C(1 + e^{c+4})` for strip
  vectors on the rectangle, when `8h ≤ rectRate ≤ c` and `h ≤ 1`.
* `eq_one_of_tests`: eq. `(one)` with the offset Fourier decay inputs reduced to the
  differentiated tests: strip vectors `V_j` (`j ≤ 2`) of the differentiated tests, the
  derivative law `∂_y U(y) V_j(z) = U(y) V_{j+1}(z)`, and `U(y) S = S U(y)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.ShiftOrbitTests

open Complex Set Filter Topology
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.OffsetFourierDecay StatMech.Ising.Scaling.OffsetDerivsMove
open scoped Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →L[ℂ] H} {U : ℝ → H →L[ℂ] H}

/-! ### Commutation -/

/-- `U(y) S = S U(y)` gives commutation with the whole functional calculus of `S ≥ 0`. -/
theorem shiftCommutes_of_commute (hS : 0 ≤ S) (hc : ∀ y, Commute S (U y)) :
    ShiftCommutes S U :=
  ⟨fun y f => (IsSelfAdjoint.commute_cfc (IsSelfAdjoint.of_nonneg hS) (hc y) f).eq.symm⟩

/-- A family of contractions commuting with `S ≥ 0` is a tangential shift. -/
theorem tangentialShift_of_commute (hS : 0 ≤ S) (hc : ∀ y, Commute S (U y))
    (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖) : TangentialShift S U :=
  ⟨hcontr, fun y _ => (shiftCommutes_of_commute hS hc).comm y _⟩

/-! ### The orbit of `e^{bH} v` -/

/-- The shell bound for a shifted vector, uniform in the shift. -/
theorem norm_cfc_piece_shift_le (hT : TangentialShift S U) (hU : ShiftCommutes S U) {b C κ : ℝ}
    (hb : 0 ≤ b) (hκ : 0 ≤ κ) {v : H} (hv : CutDecay S C κ v) (y : ℝ) (k : ℕ) :
    ‖cfc (piece b k) S (U y v)‖ ≤ C * Real.exp (b + 2 * κ) * Real.exp (-(κ - b)) ^ k := by
  rw [← hU.apply_cfc]
  exact (hT.contr _ _).trans (norm_cfc_piece_apply_le hb hκ hv k)

/-- **The orbit of `e^{bH} v` is differentiable** when the test orbit is. -/
theorem hasDerivAt_shift_invSemi (hT : TangentialShift S U) (hU : ShiftCommutes S U)
    {b C κ : ℝ} (hb : 0 ≤ b) (hbκ : b < κ) {v v' : H} (hv : CutDecay S C κ v)
    (hv' : CutDecay S C κ v') (hd : ∀ y, HasDerivAt (fun y => U y v) (U y v') y) (y : ℝ) :
    HasDerivAt (fun y => U y (invSemi S b v)) (U y (invSemi S b v')) y := by
  have hκ : 0 ≤ κ := by linarith
  have e : ∀ (u : H), CutDecay S C κ u → ∀ y, U y (invSemi S b u) =
      ∑' k : ℕ, cfc (piece b k) S (U y u) := fun u hu y => by
    rw [hU.apply_invSemi y hb hbκ hu, invSemi]
  simp_rw [e v hv, e v' hv' y]
  exact hasDerivAt_tsum (summable_norm_cfc_piece_apply hbκ C)
    (fun k y => ((cfc (piece b k) S).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hd y))
    (fun k y => norm_cfc_piece_shift_le hT hU hb hκ hv' y k)
    ((summable_invSemi hb hbκ (CutDecay.apply (hT.contr 0) (hT.comm 0) hv))) y

/-- **The orbit of `e^{bH} v` is continuous** (uniform convergence of the shell series). -/
theorem continuous_shift_invSemi (hT : TangentialShift S U) (hU : ShiftCommutes S U)
    {b C κ : ℝ} (hb : 0 ≤ b) (hbκ : b < κ) {v : H} (hv : CutDecay S C κ v)
    (hc : Continuous fun y => U y v) : Continuous fun y => U y (invSemi S b v) := by
  have hκ : 0 ≤ κ := by linarith
  have e : ∀ y, U y (invSemi S b v) = ∑' k : ℕ, cfc (piece b k) S (U y v) := fun y => by
    rw [hU.apply_invSemi y hb hbκ hv, invSemi]
  simp_rw [e]
  exact continuous_tsum (fun k => (cfc (piece b k) S).continuous.comp hc)
    (summable_norm_cfc_piece_apply hbκ C) (fun k y => norm_cfc_piece_shift_le hT hU hb hκ hv y k)

/-- **`ShiftOrbit` from the differentiated tests**: if `y ↦ U(y) v₀` is `C²` with derivatives
`U(y) v₁`, `U(y) v₂`, and the `v_j` have spectral decay at a rate `κ > b`, then so is the orbit
of `w_j = e^{bH} v_j`. -/
theorem shiftOrbit_invSemi (hT : TangentialShift S U) (hU : ShiftCommutes S U) {b C κ : ℝ}
    (hb : 0 ≤ b) (hbκ : b < κ) {v : ℕ → H} (hv : ∀ j ≤ 2, CutDecay S C κ (v j))
    (hd : ∀ j < 2, ∀ y, HasDerivAt (fun y => U y (v j)) (U y (v (j + 1))) y)
    (hc : Continuous fun y => U y (v 2)) :
    ShiftOrbit U (fun j => invSemi S b (v j)) where
  deriv j hj y := hasDerivAt_shift_invSemi hT hU hb hbκ (hv j (by omega)) (hv (j + 1) (by omega))
    (hd j hj) y
  cont2 := continuous_shift_invSemi hT hU hb hbκ (hv 2 le_rfl) hc

/-! ### The height-uniform bound -/

theorem rectRate_le {a a₁ c Y : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hY : 0 ≤ Y) :
    rectRate a a₁ c Y ≤ c := by
  rw [rectRate]
  have h1 : Real.cos (π / (2 * a) * a₁) ≤ 1 := Real.cos_le_one _
  have h2 : Real.exp (-(π / (2 * a) * Y)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ π / (2 * a) * Y := by positivity
    linarith)
  have h3 : Real.cos (π / (2 * a) * a₁) * Real.exp (-(π / (2 * a) * Y)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (by rw [one_mul]; exact h2)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h3 hc).trans_eq (mul_one c)

/-- **Height-uniform bound** for `e^{4hH} V(z)` on the rectangle: `‖e^{4hH} V(z)‖ ≤ C(1 + e^{c+4})`
once `8h ≤ rectRate` and `h ≤ 1` (the rate is at most `c`). -/
theorem norm_invSemi_rect_le (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {aV CV cV a₁ Y h : ℝ} {V : ℂ → H}
    (hV : StripVector S aV CV cV V) (haV : 0 < aV) (hcV : 0 ≤ cV) (ha₁ : 0 ≤ a₁)
    (ha₁a : a₁ ≤ aV) (hY : 0 ≤ Y) (hh : 0 < h) (h1 : h ≤ 1) (h8 : 8 * h ≤ rectRate aV a₁ cV Y)
    {z : ℂ} (hzre : |z.re| ≤ a₁) (hzim : |z.im| ≤ Y) :
    ‖invSemi S (4 * h) (V z)‖ ≤ CV * (1 + Real.exp (cV + 4)) := by
  have hv := cutDecay_rect haV hcV ha₁ ha₁a hV.hd hV.hcont hV.hbd hV.hreal hzre hzim
  have hCV : 0 ≤ CV := (norm_nonneg _).trans hv.1
  refine (norm_invSemi_le_uniform hS hS1 (by positivity) (by linarith) (by linarith) hv).trans ?_
  have := rectRate_le (a₁ := a₁) haV hcV hY
  gcongr
  linarith

/-! ### Eq. `(one)` from the differentiated tests -/

/-- **Eq. `(one)` from the differentiated tests** (Qiu, arXiv:2612.26587, sec:odd): as
`eq_one_of_orbit`, with `ShiftCommutes` and `ShiftOrbit` discharged. The inputs are now: `U(y)`
contractions commuting with `S`; strip vectors `V_j` (`j ≤ 2`, `V₀` the test vector) of the
differentiated tests, all on one strip with the same constants; the derivative law
`∂_y U(y) V_j(z) = U(y) V_{j+1}(z)` (the shift derivative falls on the tests) and continuity of
`y ↦ U(y) V₂(z)`; and the margin `8h_k ≤ rectRate a_V a₁ c_V (Y₀(k)+1)` (eventually true).

**Not usable for rotated tests**: `hVm`, `hVp` at `j = 1, 2` ask for vectors bounded on the strip,
but the differentiated tests of a rotated tuple grow like `e^{j|Im z|}` (model case:
`WeightedStrip.not_stripVector_cos_smul`, #1243). Use
`WeightedStrip.offsetFourierDecay_moveR_of_weighted` / `_moveL_of_weighted` or
`LawStripRep.exists_vectorInputs_heights` (#1243). -/
theorem eq_one_of_tests {Q : ℝ → ℂ} {μ a₀ K₀ : ℝ} (hμ : 0 < μ) (ha₀ : π / 8 < a₀)
    (ha₀μ : a₀ ≤ π / (2 * μ)) (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {cs C : ℝ} (hcs : 0 < cs) (hC : 0 < C) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hcomm : ∀ y, Commute S (U y))
    (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖)
    {Vm Vp : ℝ → ℕ → ℂ → H} {aV CV cV a₁ : ℝ}
    (hVm : ∀ α, ∀ j ≤ 2, StripVector S aV CV cV (Vm α j))
    (hVp : ∀ α, ∀ j ≤ 2, StripVector S aV CV cV (Vp α j)) (hCV : 0 < CV) (haV : 0 < aV)
    (hcV : 0 ≤ cV) (ha₁ : π / (2 * μ) < a₁) (ha₁a : a₁ ≤ aV)
    (hdm : ∀ α, ∀ j < 2, ∀ z y, HasDerivAt (fun y => U y (Vm α j z)) (U y (Vm α (j + 1) z)) y)
    (hdp : ∀ α, ∀ j < 2, ∀ z y, HasDerivAt (fun y => U y (Vp α j z)) (U y (Vp α (j + 1) z)) y)
    (hcm : ∀ α z, Continuous fun y => U y (Vm α 2 z))
    (hcp : ∀ α z, Continuous fun y => U y (Vp α 2 z))
    (hh1 : ∀ k, cs * Real.exp (-(μ * Y₀ k)) ≤ 1)
    (h8 : ∀ k, 8 * (cs * Real.exp (-(μ * Y₀ k))) ≤ rectRate aV a₁ cV (Y₀ k + 1))
    {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ} (hK0 : 0 < K)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1) (D : ℝ → ℕ → ℤ × ℤ → H →L[ℂ] H)
    (hcost : ∀ α k, CostRealInput (D α k)
      (offsetCoeff (fun A => c₁ 0 A.1 * c₂ 0 A.2)
        (moveR S U (Vp α 0) (cs * Real.exp (-(μ * Y₀ k))))) (π / (2 * μ)) (N k)
      (C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k) C₁)
    (hreal : ∀ α ∈ frames, ∀ k, RealAxisPairing Q α (B α) (D α k)
      (offsetCoeff (fun A => c₁ 0 A.1 * c₂ 0 A.2)
        (moveL S U (Vm α 0) (cs * Real.exp (-(μ * Y₀ k)))))
      (offsetCoeff (fun A => c₁ 0 A.1 * c₂ 0 A.2)
        (moveR S U (Vp α 0) (cs * Real.exp (-(μ * Y₀ k))))) a₀) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μ + ε k) * (Y₀ k - 2)) := by
  have hU := shiftCommutes_of_commute hS hcomm
  have hT := tangentialShift_of_commute hS hcomm hcontr
  have hpi : 0 < π / (2 * μ) := by positivity
  have ha₁0 : 0 ≤ a₁ := le_trans hpi.le ha₁.le
  have hh : ∀ k, 0 < cs * Real.exp (-(μ * Y₀ k)) := fun k => by positivity
  have hY : ∀ k, 0 ≤ Y₀ k + 1 := fun k => by linarith [hY₀2 k]
  have h4 : ∀ k, 4 * (cs * Real.exp (-(μ * Y₀ k))) < rectRate aV a₁ cV (Y₀ k + 1) :=
    fun k => by linarith [hh k, h8 k]
  have hin : ∀ k, ∀ z ∈ closedRect (π / (2 * μ)) (Y₀ k), |z.re| ≤ a₁ ∧ |z.im| ≤ Y₀ k + 1 :=
    fun k z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hin' : ∀ k, ∀ z ∈ closedRect (π / (2 * μ)) (Y₀ k), |(-z).re| ≤ a₁ ∧
      |(-z).im| ≤ Y₀ k + 1 := fun k z hz => by
    rw [neg_re, neg_im, abs_neg, abs_neg]; exact hin k z hz
  refine eq_one_of_orbit hμ ha₀ ha₀μ hK hY₀2 hY₀ hN hcs hC ha hlog hC₁ hS hS1 hT hU
    (Vm := fun α => Vm α 0) (Vp := fun α => Vp α 0) (fun α => hVm α 0 (by norm_num))
    (fun α => hVp α 0 (by norm_num)) haV hcV ha₁ ha₁a hh1 h4 hc₁ hc₂ hK0 hK₁ hK₂
    (Nw := CV * (1 + Real.exp (cV + 4))) (by positivity)
    (wm := fun α k z j => invSemi S (4 * (cs * Real.exp (-(μ * Y₀ k)))) (Vm α j (-z)))
    (wp := fun α k z j => invSemi S (4 * (cs * Real.exp (-(μ * Y₀ k)))) (Vp α j z))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ B hB D hcost hreal
  · intro α k z hz
    exact shiftOrbit_invSemi hT hU (by linarith [hh k]) (h4 k)
      (fun j hj => cutDecay_rect haV hcV ha₁0 ha₁a (hVm α j hj).hd (hVm α j hj).hcont
        (hVm α j hj).hbd (hVm α j hj).hreal (hin' k z hz).1 (hin' k z hz).2)
      (fun j hj y => hdm α j hj (-z) y) (hcm α (-z))
  · intro α k z hz
    exact shiftOrbit_invSemi hT hU (by linarith [hh k]) (h4 k)
      (fun j hj => cutDecay_rect haV hcV ha₁0 ha₁a (hVp α j hj).hd (hVp α j hj).hcont
        (hVp α j hj).hbd (hVp α j hj).hreal (hin k z hz).1 (hin k z hz).2)
      (fun j hj y => hdp α j hj z y) (hcp α z)
  · intro α k z hz j hj
    exact norm_invSemi_rect_le hS hS1 (hVm α j hj) haV hcV ha₁0 ha₁a (hY k) (hh k) (hh1 k) (h8 k)
      (hin' k z hz).1 (hin' k z hz).2
  · intro α k z hz j hj
    exact norm_invSemi_rect_le hS hS1 (hVp α j hj) haV hcV ha₁0 ha₁a (hY k) (hh k) (hh1 k) (h8 k)
      (hin k z hz).1 (hin k z hz).2

/-- **The margin of `eq_one_of_tests` is eventually free** (`eventually_four_mul_lt_rectRate`
with `2c_s` in place of `c_s`). -/
theorem eventually_eight_mul_le_rectRate {μ cs aV a₁ cV : ℝ} (hcs : 0 < cs) (hcV : 0 < cV)
    (ha₁ : π / (2 * μ) < a₁) (ha₁a : a₁ < aV) (hμ : 0 < μ) {Y₀ : ℕ → ℝ}
    (hY₀ : Tendsto Y₀ atTop atTop) :
    ∀ᶠ k in atTop, 8 * (cs * Real.exp (-(μ * Y₀ k))) ≤ rectRate aV a₁ cV (Y₀ k + 1) := by
  filter_upwards [eventually_four_mul_lt_rectRate (cs := 2 * cs) (by positivity) hcV ha₁ ha₁a hμ
    hY₀] with k hk
  linarith

end StatMech.Ising.Scaling.ShiftOrbitTests
