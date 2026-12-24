/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffsetFourierDecay

/-!
# Derivatives of the Outer Vectors in the Offset (piece 2d-5D-3)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd` step (ii): "each displacement derivative is `h` times the sum of the
corresponding derivatives on the original tests". This file supplies the derivative data
`OffsetFourierDecay.OffsetDerivs` of `χ(B) W^±(B,z)` used by `offsetFourierDecay_of_derivs`.

* `hol_invSemi_eq`: the semigroup identity `S^s e^{cH} v = e^{(c-s)H} v` (`0 < s`, `0 ≤ c < κ`).
* `moveR_eq_hol`, `moveL_eq_hol`: for `|B_t| < 2` and `4h < κ`,
  `W⁺(B,z) = S^{(2+B_t)h} U(hB_y) e^{4hH} V(z)` (and `W⁻` with `2 - A_t`), when the tangential
  shift commutes with the functional calculus of `S` (`ShiftCommutes`).
* So the `B_t`-derivatives are `h^i (d/ds)^i S^s` at `s = (2+B_t)h ≥ h`, of norm at most
  `h^i i! (2/s)^i ≤ i! 2^i`: **height-independent** (the `h^i` cancels the Cauchy estimate).
* The `B_y`-derivatives are the named physics input `ShiftOrbit`: `y ↦ U(y) w₀` is `C²` with
  derivatives `U(y) w₁`, `U(y) w₂` (Qiu: the shift derivative falls on the tests).
* `MixedDerivs`, `leibP`, `offsetDerivs_cutoff`: product rule with a product cutoff
  `χ(A) = χ₁(A_t) χ₂(A_y)` (`Cutoff1`, supported in `[-1,1]²`) builds `OffsetDerivs` with the
  bound `16 K² N` from bounds `K` on `χ₁^{(i)}, χ₂^{(i)}` and `N` on the nine mixed derivatives.
* `moveData`, `mixedDerivs_moveData`, `norm_moveData_le`: the nine mixed derivatives of
  `S^{(2+σA_t)h} U(hA_y) w₀`, bounded by `8 N_w` for `0 < h ≤ 1`.
* `offsetFourierDecay_moveR_of_orbit`, `offsetFourierDecay_moveL_of_orbit`: input (ii) for the
  eq. `(move)` vectors from `ShiftCommutes` + `ShiftOrbit` only, with constant `4·16K²·8N`.
* `eventually_four_mul_lt_rectRate` (the height margin: strip vectors used at height `Y₀ + 1`,
  width `a_V > a₁ > π/(2μ)`) and `eq_one_of_orbit`: #1070's `eq_one_of_move` with `hdm`, `hdp`
  discharged.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.OffsetDerivsMove

open Complex Set Filter Topology MeasureTheory
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.OffsetFourierDecay
open scoped Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →L[ℂ] H}

/-! ### The semigroup identity -/

theorem rpow_mul_pieceR {c s : ℝ} (k : ℕ) {x : ℝ} :
    x ^ s * pieceR c k x = pieceR (c - s) k x := by
  by_cases h : x ≤ Real.exp (-((k : ℝ) + 1))
  · rw [pieceR, pieceR, difR_eq_zero_of_le h]; ring
  · push Not at h
    have hpos : 0 < x := (Real.exp_pos _).trans h
    rw [pieceR, pieceR, max_eq_left h.le, ← mul_assoc, ← Real.rpow_add hpos]
    congr 2; ring

theorem hol_mul_cfc_piece_sub (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {s : ℝ} (hs : 0 < s) (c : ℝ)
    (k : ℕ) : hol S (s : ℂ) * cfc (piece c k) S = cfc (piece (c - s) k) S := by
  have hsr : 0 < ((s : ℂ)).re := by simpa using hs
  rw [hol, ← cfc_mul (cpowRe (s : ℂ)) (piece c k) S (continuous_cpowRe hsr).continuousOn
    (continuous_piece c k).continuousOn]
  refine cfc_congr (fun w hw => ?_)
  obtain ⟨-, h0, -⟩ := mem_spectrum_facts hS hS1 hw
  simp only [cpowRe, piece]
  rw [← Complex.ofReal_cpow h0, ← Complex.ofReal_mul, rpow_mul_pieceR k]

/-- **Semigroup identity** `S^s e^{cH} v = e^{(c-s)H} v`. -/
theorem hol_invSemi_eq (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {s c C κ : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (hcκ : c < κ) {v : H} (hv : CutDecay S C κ v) :
    hol S (s : ℂ) (invSemi S c v) = invSemi S (c - s) v := by
  rw [invSemi, (hol S (s : ℂ)).map_tsum (summable_invSemi hc hcκ hv), invSemi]
  congr 1; funext k
  rw [← opMul_apply, hol_mul_cfc_piece_sub hS hS1 hs c k]

/-- Tangential shifts commuting with the whole functional calculus of `S` (Qiu: `U` commutes with
the spectral projections of `H`). -/
structure ShiftCommutes (S : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) : Prop where
  comm : ∀ y (f : ℂ → ℂ), U y * cfc f S = cfc f S * U y

theorem ShiftCommutes.apply_cfc {U : ℝ → H →L[ℂ] H} (hU : ShiftCommutes S U) (y : ℝ)
    (f : ℂ → ℂ) (v : H) : U y (cfc f S v) = cfc f S (U y v) := by
  rw [← opMul_apply, hU.comm y f, opMul_apply]

theorem ShiftCommutes.apply_invSemi {U : ℝ → H →L[ℂ] H} (hU : ShiftCommutes S U) (y : ℝ)
    {b C κ : ℝ} (hb : 0 ≤ b) (hbκ : b < κ) {v : H} (hv : CutDecay S C κ v) :
    U y (invSemi S b v) = invSemi S b (U y v) := by
  rw [invSemi, (U y).map_tsum (summable_invSemi hb hbκ hv), invSemi]
  simp_rw [hU.apply_cfc]

theorem ShiftCommutes.apply_hol {U : ℝ → H →L[ℂ] H} (hU : ShiftCommutes S U) (y : ℝ) (s : ℂ)
    (v : H) : U y (hol S s v) = hol S s (U y v) := hU.apply_cfc y _ v

variable {U : ℝ → H →L[ℂ] H} {V : ℂ → H} {C κ h : ℝ}

/-- **Representation of the right outer vector**: `W⁺(B,z) = S^{(2+B_t)h} U(hB_y) e^{4hH} V(z)`. -/
theorem moveR_eq_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hT : TangentialShift S U)
    (hU : ShiftCommutes S U) (hh : 0 < h) (h4 : 4 * h < κ) {z : ℂ}
    (hv : CutDecay S C κ (V z)) {B : ℝ × ℝ} (hB : |B.1| < 2) :
    moveR S U V h B z =
      hol S (((2 + B.1) * h : ℝ) : ℂ) (U (h * B.2) (invSemi S (4 * h) (V z))) := by
  have hUv : CutDecay S C κ (U (h * B.2) (V z)) := CutDecay.apply (hT.contr _) (hT.comm _) hv
  have hs : 0 < (2 + B.1) * h := mul_pos (by linarith [neg_abs_le B.1]) hh
  rw [hU.apply_invSemi _ (by linarith) h4 hv,
    hol_invSemi_eq hS hS1 hs (by linarith) h4 hUv, moveR]
  congr 1; ring

/-- **Representation of the left outer vector**: `W⁻(A,z) = S^{(2-A_t)h} U(hA_y) e^{4hH} V(-z)`. -/
theorem moveL_eq_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hT : TangentialShift S U)
    (hU : ShiftCommutes S U) (hh : 0 < h) (h4 : 4 * h < κ) {z : ℂ}
    (hv : CutDecay S C κ (V (-z))) {A : ℝ × ℝ} (hA : |A.1| < 2) :
    moveL S U V h A z =
      hol S (((2 - A.1) * h : ℝ) : ℂ) (U (h * A.2) (invSemi S (4 * h) (V (-z)))) := by
  have hUv : CutDecay S C κ (U (h * A.2) (V (-z))) :=
    CutDecay.apply (hT.contr _) (hT.comm _) hv
  have hs : 0 < (2 - A.1) * h := mul_pos (by linarith [le_abs_self A.1]) hh
  rw [hU.apply_invSemi _ (by linarith) h4 hv,
    hol_invSemi_eq hS hS1 hs (by linarith) h4 hUv, moveL]
  congr 1; ring

/-! ### Derivatives of `s ↦ S^s` along a real line -/

theorem analyticOnNhd_iteratedDeriv_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (i : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv i (hol S)) {z : ℂ | 0 < z.re} := by
  rw [iteratedDeriv_eq_iterate]
  exact ((differentiableOn_hol hS hS1).analyticOnNhd
    (isOpen_lt continuous_const continuous_re)).iterated_deriv i

theorem hasDerivAt_iteratedDeriv_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (i : ℕ) {z : ℂ}
    (hz : 0 < z.re) :
    HasDerivAt (iteratedDeriv i (hol S)) (iteratedDeriv (i + 1) (hol S) z) z := by
  rw [iteratedDeriv_succ]
  exact ((analyticOnNhd_iteratedDeriv_hol hS hS1 i z hz).differentiableAt).hasDerivAt

/-- The exponent `s(x) = (2 + σx)h` as a complex number. -/
noncomputable def expo (σ h x : ℝ) : ℂ := (((2 + σ * x) * h : ℝ) : ℂ)

theorem expo_re (σ h x : ℝ) : (expo σ h x).re = (2 + σ * x) * h := by simp [expo]

theorem hasDerivAt_iteratedDeriv_hol_expo (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (i : ℕ) {σ h x : ℝ}
    (hx : 0 < (2 + σ * x) * h) :
    HasDerivAt (fun t : ℝ => iteratedDeriv i (hol S) (expo σ h t))
      (((σ * h : ℝ) : ℂ) • iteratedDeriv (i + 1) (hol S) (expo σ h x)) x := by
  have hz : 0 < (expo σ h x).re := by rw [expo_re]; exact hx
  have hin : HasDerivAt (fun t : ℝ => ((((2 + σ * t) * h : ℝ)) : ℂ)) (((σ * h : ℝ)) : ℂ) x := by
    have : HasDerivAt (fun t : ℝ => (2 + σ * t) * h) (σ * h) x := by
      have := (((hasDerivAt_id x).const_mul σ).const_add 2).mul_const h
      simpa using this
    exact this.ofReal_comp
  have := (hasDerivAt_iteratedDeriv_hol hS hS1 i hz).scomp x hin
  simpa [expo, Function.comp_def] using this

/-! ### Cutoffs and the Leibniz rule -/

/-- A one-variable cutoff with two continuous derivatives, `c 0` supported in `[-1,1]`. -/
structure Cutoff1 (c : ℕ → ℝ → ℝ) : Prop where
  deriv : ∀ i < 2, ∀ x, HasDerivAt (c i) (c (i + 1) x) x
  cont2 : Continuous (c 2)
  supp : ∀ x, 1 < |x| → c 0 x = 0

theorem Cutoff1.continuous {c : ℕ → ℝ → ℝ} (hc : Cutoff1 c) {i : ℕ} (hi : i ≤ 2) :
    Continuous (c i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact continuous_iff_continuousAt.2 fun x => (hc.deriv 0 (by norm_num) x).continuousAt
  · exact continuous_iff_continuousAt.2 fun x => (hc.deriv 1 (by norm_num) x).continuousAt
  · exact hc.cont2

theorem isOpen_one_lt_abs : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs

/-- Off `[-1,1]` the cutoff and its derivatives vanish. -/
theorem Cutoff1.eq_zero {c : ℕ → ℝ → ℝ} (hc : Cutoff1 c) {i : ℕ} (hi : i ≤ 2) {x : ℝ}
    (hx : 1 < |x|) : c i x = 0 := by
  have hnhds : {x : ℝ | 1 < |x|} ∈ 𝓝 x := isOpen_one_lt_abs.mem_nhds hx
  have h0 : ∀ x : ℝ, 1 < |x| → c 0 x = 0 := hc.supp
  have h1 : ∀ x : ℝ, 1 < |x| → c 1 x = 0 := fun x hx => by
    have hn : {x : ℝ | 1 < |x|} ∈ 𝓝 x := isOpen_one_lt_abs.mem_nhds hx
    have hz : HasDerivAt (c 0) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hn fun y hy => h0 y hy)
    exact (hc.deriv 0 (by norm_num) x).unique hz
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact h0 x hx
  · exact h1 x hx
  · have hz : HasDerivAt (c 1) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun y hy => h1 y hy)
    exact (hc.deriv 1 (by norm_num) x).unique hz

section Leibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The nine mixed derivatives `W i j = ∂₁^i ∂₂^j W` (`i, j ≤ 2`), along coordinate lines, on the
strip `|x| < 3/2`. -/
structure MixedDerivs (W : ℕ → ℕ → ℝ × ℝ → E) : Prop where
  dx : ∀ i j, i < 2 → j ≤ 2 → ∀ x y, |x| < 3 / 2 →
    HasDerivAt (fun s => W i j (s, y)) (W (i + 1) j (x, y)) x
  dy : ∀ i j, i ≤ 2 → j < 2 → ∀ x y, |x| < 3 / 2 →
    HasDerivAt (fun t => W i j (x, t)) (W i (j + 1) (x, y)) y
  cont : ∀ i j, i ≤ 2 → j ≤ 2 → ContinuousOn (W i j) {A | |A.1| < 3 / 2}

/-- The Leibniz expansion in the first variable: `Q m j = ∂₁^m (c₁ ∂₂^j W)`. -/
noncomputable def leibQ (c : ℕ → ℝ → ℝ) (W : ℕ → ℕ → ℝ × ℝ → E) (m j : ℕ) (A : ℝ × ℝ) : E :=
  match m with
  | 0 => c 0 A.1 • W 0 j A
  | 1 => c 1 A.1 • W 0 j A + c 0 A.1 • W 1 j A
  | _ => c 2 A.1 • W 0 j A + (2 * c 1 A.1) • W 1 j A + c 0 A.1 • W 2 j A

/-- The Leibniz expansion in the second variable: `P m n = ∂₂^n (c₂ Q m 0)`. -/
noncomputable def leibP (c₁ c₂ : ℕ → ℝ → ℝ) (W : ℕ → ℕ → ℝ × ℝ → E) (m n : ℕ) (A : ℝ × ℝ) :
    E :=
  match n with
  | 0 => c₂ 0 A.2 • leibQ c₁ W m 0 A
  | 1 => c₂ 1 A.2 • leibQ c₁ W m 0 A + c₂ 0 A.2 • leibQ c₁ W m 1 A
  | _ => c₂ 2 A.2 • leibQ c₁ W m 0 A + (2 * c₂ 1 A.2) • leibQ c₁ W m 1 A +
      c₂ 0 A.2 • leibQ c₁ W m 2 A

variable {c₁ c₂ : ℕ → ℝ → ℝ} {W : ℕ → ℕ → ℝ × ℝ → E}

theorem leibQ_eq_zero (hc : Cutoff1 c₁) {m : ℕ} (hm : m ≤ 2) (j : ℕ) {A : ℝ × ℝ}
    (hA : 1 < |A.1|) : leibQ c₁ W m j A = 0 := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;>
    simp [leibQ, hc.eq_zero (i := 0) (by norm_num) hA, hc.eq_zero (i := 1) (by norm_num) hA,
      hc.eq_zero (i := 2) (by norm_num) hA]

theorem leibP_eq_zero_fst (hc : Cutoff1 c₁) {m n : ℕ} (hm : m ≤ 2) {A : ℝ × ℝ}
    (hA : 1 < |A.1|) : leibP c₁ c₂ W m n A = 0 := by
  rcases (show n = 0 ∨ n = 1 ∨ n ≥ 2 by omega) with rfl | rfl | hn
  · simp [leibP, leibQ_eq_zero hc hm _ hA]
  · simp [leibP, leibQ_eq_zero hc hm _ hA]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [leibP, leibQ_eq_zero hc hm _ hA]

theorem leibP_eq_zero_snd (hc : Cutoff1 c₂) (m : ℕ) {n : ℕ} (hn : n ≤ 2) {A : ℝ × ℝ}
    (hA : 1 < |A.2|) : leibP c₁ c₂ W m n A = 0 := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;>
    simp [leibP, hc.eq_zero (i := 0) (by norm_num) hA, hc.eq_zero (i := 1) (by norm_num) hA,
      hc.eq_zero (i := 2) (by norm_num) hA]

theorem eventually_one_lt_abs_fst {A : ℝ × ℝ} (hA : 1 < |A.1|) :
    ∀ᶠ B in 𝓝 A, 1 < |B.1| :=
  (isOpen_one_lt_abs.preimage continuous_fst).mem_nhds hA

theorem isOpen_strip : IsOpen {A : ℝ × ℝ | |A.1| < 3 / 2} :=
  isOpen_lt (continuous_abs.comp continuous_fst) continuous_const

theorem leibQ_dx (hc : Cutoff1 c₁) (hW : MixedDerivs W) {m : ℕ} (hm : m < 2) {j : ℕ}
    (hj : j ≤ 2) (x y : ℝ) :
    HasDerivAt (fun s => leibQ c₁ W m j (s, y)) (leibQ c₁ W (m + 1) j (x, y)) x := by
  by_cases hx : |x| < 3 / 2
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · have := (hc.deriv 0 (by norm_num) x).smul (hW.dx 0 j (by norm_num) hj x y hx)
      refine this.congr_deriv ?_
      change _ = c₁ 1 x • W 0 j (x, y) + c₁ 0 x • W 1 j (x, y)
      abel
    · have := ((hc.deriv 1 (by norm_num) x).smul (hW.dx 0 j (by norm_num) hj x y hx)).add
        ((hc.deriv 0 (by norm_num) x).smul (hW.dx 1 j (by norm_num) hj x y hx))
      refine this.congr_deriv ?_
      change _ = c₁ 2 x • W 0 j (x, y) + (2 * c₁ 1 x) • W 1 j (x, y) + c₁ 0 x • W 2 j (x, y)
      module
  · push Not at hx
    have hx1 : 1 < |x| := by linarith
    rw [leibQ_eq_zero hc (by omega) j (A := (x, y)) hx1]
    refine (hasDerivAt_const x (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_one_lt_abs.mem_nhds hx1] with s hs
    exact leibQ_eq_zero hc (by omega) j (A := (s, y)) hs

theorem leibQ_dy (hc : Cutoff1 c₁) (hW : MixedDerivs W) {m : ℕ} (hm : m ≤ 2) {j : ℕ}
    (hj : j < 2) (x y : ℝ) :
    HasDerivAt (fun t => leibQ c₁ W m j (x, t)) (leibQ c₁ W m (j + 1) (x, y)) y := by
  by_cases hx : |x| < 3 / 2
  · rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · exact (hW.dy 0 j (by norm_num) hj x y hx).const_smul (c₁ 0 x)
    · exact ((hW.dy 0 j (by norm_num) hj x y hx).const_smul (c₁ 1 x)).add
        ((hW.dy 1 j (by norm_num) hj x y hx).const_smul (c₁ 0 x))
    · exact (((hW.dy 0 j (by norm_num) hj x y hx).const_smul (c₁ 2 x)).add
        ((hW.dy 1 j (by norm_num) hj x y hx).const_smul (2 * c₁ 1 x))).add
        ((hW.dy 2 j (by norm_num) hj x y hx).const_smul (c₁ 0 x))
  · push Not at hx
    have hx1 : 1 < |x| := by linarith
    rw [leibQ_eq_zero hc hm (j + 1) (A := (x, y)) hx1]
    have : (fun t => leibQ c₁ W m j (x, t)) = fun _ => 0 := by
      funext t; exact leibQ_eq_zero hc hm j (A := (x, t)) hx1
    rw [this]; exact hasDerivAt_const y 0

theorem leibQ_continuous (hc : Cutoff1 c₁) (hW : MixedDerivs W) {m : ℕ} (hm : m ≤ 2) {j : ℕ}
    (hj : j ≤ 2) : Continuous (leibQ c₁ W m j) := by
  rw [continuous_iff_continuousAt]
  intro A
  by_cases hA : |A.1| < 3 / 2
  · have hc' : ∀ i ≤ 2, ContinuousOn (fun B : ℝ × ℝ => c₁ i B.1) {B | |B.1| < 3 / 2} :=
      fun i hi => ((hc.continuous hi).comp continuous_fst).continuousOn
    have hon : ContinuousOn (leibQ c₁ W m j) {B | |B.1| < 3 / 2} := by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
      · exact (hc' 0 (by norm_num)).smul (hW.cont 0 j (by norm_num) hj)
      · exact ((hc' 1 (by norm_num)).smul (hW.cont 0 j (by norm_num) hj)).add
          ((hc' 0 (by norm_num)).smul (hW.cont 1 j (by norm_num) hj))
      · exact (((hc' 2 (by norm_num)).smul (hW.cont 0 j (by norm_num) hj)).add
          ((continuousOn_const.mul (hc' 1 (by norm_num))).smul
            (hW.cont 1 j (by norm_num) hj))).add
          ((hc' 0 (by norm_num)).smul (hW.cont 2 j (by norm_num) hj))
    exact hon.continuousAt (isOpen_strip.mem_nhds hA)
  · push Not at hA
    have hA1 : 1 < |A.1| := by linarith
    refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [eventually_one_lt_abs_fst hA1] with B hB
    exact (leibQ_eq_zero hc hm j hB).symm

theorem leibP_dx (hc₁ : Cutoff1 c₁) (hW : MixedDerivs W) {m : ℕ} (hm : m < 2) (x y : ℝ) :
    HasDerivAt (fun s => leibP c₁ c₂ W m 0 (s, y)) (leibP c₁ c₂ W (m + 1) 0 (x, y)) x :=
  (leibQ_dx hc₁ hW hm (by norm_num) x y).const_smul (c₂ 0 y)

theorem leibP_dy (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) (hW : MixedDerivs W) {m : ℕ}
    (hm : m ≤ 2) {n : ℕ} (hn : n < 2) (x y : ℝ) :
    HasDerivAt (fun t => leibP c₁ c₂ W m n (x, t)) (leibP c₁ c₂ W m (n + 1) (x, y)) y := by
  have hQ0 := leibQ_dy hc₁ hW hm (j := 0) (by norm_num) x y
  have hQ1 := leibQ_dy hc₁ hW hm (j := 1) (by norm_num) x y
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · have := (hc₂.deriv 0 (by norm_num) y).smul hQ0
    refine this.congr_deriv ?_
    change _ = c₂ 1 y • leibQ c₁ W m 0 (x, y) + c₂ 0 y • leibQ c₁ W m 1 (x, y)
    abel
  · have := ((hc₂.deriv 1 (by norm_num) y).smul hQ0).add ((hc₂.deriv 0 (by norm_num) y).smul hQ1)
    refine this.congr_deriv ?_
    change _ = c₂ 2 y • leibQ c₁ W m 0 (x, y) + (2 * c₂ 1 y) • leibQ c₁ W m 1 (x, y) +
      c₂ 0 y • leibQ c₁ W m 2 (x, y)
    module

theorem leibP_continuous (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) (hW : MixedDerivs W) {m : ℕ}
    (hm : m ≤ 2) {n : ℕ} (hn : n ≤ 2) : Continuous (leibP c₁ c₂ W m n) := by
  have hc : ∀ i ≤ 2, Continuous (fun B : ℝ × ℝ => c₂ i B.2) :=
    fun i hi => (hc₂.continuous hi).comp continuous_snd
  have hQ : ∀ j ≤ 2, Continuous (leibQ c₁ W m j) := fun j hj => leibQ_continuous hc₁ hW hm hj
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact (hc 0 (by norm_num)).smul (hQ 0 (by norm_num))
  · exact ((hc 1 (by norm_num)).smul (hQ 0 (by norm_num))).add
      ((hc 0 (by norm_num)).smul (hQ 1 (by norm_num)))
  · exact (((hc 2 (by norm_num)).smul (hQ 0 (by norm_num))).add
      ((continuous_const.mul (hc 1 (by norm_num))).smul (hQ 1 (by norm_num)))).add
      ((hc 0 (by norm_num)).smul (hQ 2 (by norm_num)))

theorem leibQ_norm_le (hc : Cutoff1 c₁) {K N : ℝ} (hK0 : 0 ≤ K) (hN0 : 0 ≤ N)
    (hK : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K)
    (hN : ∀ i ≤ 2, ∀ j ≤ 2, ∀ A : ℝ × ℝ, |A.1| ≤ 1 → ‖W i j A‖ ≤ N) {m : ℕ} (hm : m ≤ 2)
    {j : ℕ} (hj : j ≤ 2) (A : ℝ × ℝ) : ‖leibQ c₁ W m j A‖ ≤ 4 * K * N := by
  by_cases hA : |A.1| ≤ 1
  · have t : ∀ i ≤ 2, ∀ i' ≤ 2, ‖c₁ i A.1 • W i' j A‖ ≤ K * N := fun i hi i' hi' => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hK i hi _) (hN i' hi' j hj A hA) (norm_nonneg _) hK0
    have hKN : 0 ≤ K * N := mul_nonneg hK0 hN0
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · simp only [leibQ]; linarith [t 0 (by norm_num) 0 (by norm_num)]
    · simp only [leibQ]
      linarith [norm_add_le (c₁ 1 A.1 • W 0 j A) (c₁ 0 A.1 • W 1 j A),
        t 1 (by norm_num) 0 (by norm_num), t 0 (by norm_num) 1 (by norm_num)]
    · simp only [leibQ]
      have h2 : ‖(2 * c₁ 1 A.1) • W 1 j A‖ = 2 * ‖c₁ 1 A.1 • W 1 j A‖ := by
        rw [mul_smul, norm_smul, Real.norm_two]
      linarith [norm_add₃_le (a := c₁ 2 A.1 • W 0 j A) (b := (2 * c₁ 1 A.1) • W 1 j A)
        (c := c₁ 0 A.1 • W 2 j A), t 2 (by norm_num) 0 (by norm_num),
        t 1 (by norm_num) 1 (by norm_num), t 0 (by norm_num) 2 (by norm_num)]
  · push Not at hA
    rw [leibQ_eq_zero hc hm j hA, norm_zero]; positivity

theorem leibP_norm_le (hc₁ : Cutoff1 c₁) {K N : ℝ} (hK0 : 0 ≤ K) (hN0 : 0 ≤ N)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    (hN : ∀ i ≤ 2, ∀ j ≤ 2, ∀ A : ℝ × ℝ, |A.1| ≤ 1 → ‖W i j A‖ ≤ N) {m : ℕ} (hm : m ≤ 2)
    {n : ℕ} (hn : n ≤ 2) (A : ℝ × ℝ) : ‖leibP c₁ c₂ W m n A‖ ≤ 16 * K ^ 2 * N := by
  have hQ : ∀ j ≤ 2, ‖leibQ c₁ W m j A‖ ≤ 4 * K * N :=
    fun j hj => leibQ_norm_le hc₁ hK0 hN0 hK₁ hN hm hj A
  have t : ∀ i ≤ 2, ∀ j ≤ 2, ‖c₂ i A.2 • leibQ c₁ W m j A‖ ≤ K * (4 * K * N) := fun i hi j hj => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hK₂ i hi _) (hQ j hj) (norm_nonneg _) hK0
  have hKN : 0 ≤ K * (4 * K * N) := by positivity
  have e : 16 * K ^ 2 * N = 4 * (K * (4 * K * N)) := by ring
  rw [e]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · simp only [leibP]; linarith [t 0 (by norm_num) 0 (by norm_num)]
  · simp only [leibP]
    linarith [norm_add_le (c₂ 1 A.2 • leibQ c₁ W m 0 A) (c₂ 0 A.2 • leibQ c₁ W m 1 A),
      t 1 (by norm_num) 0 (by norm_num), t 0 (by norm_num) 1 (by norm_num)]
  · simp only [leibP]
    have h2 : ‖(2 * c₂ 1 A.2) • leibQ c₁ W m 1 A‖ = 2 * ‖c₂ 1 A.2 • leibQ c₁ W m 1 A‖ := by
      rw [mul_smul, norm_smul, Real.norm_two]
    linarith [norm_add₃_le (a := c₂ 2 A.2 • leibQ c₁ W m 0 A)
      (b := (2 * c₂ 1 A.2) • leibQ c₁ W m 1 A) (c := c₂ 0 A.2 • leibQ c₁ W m 2 A),
      t 2 (by norm_num) 0 (by norm_num), t 1 (by norm_num) 1 (by norm_num),
      t 0 (by norm_num) 2 (by norm_num)]

/-- **Product rule with the cutoff**: derivative data of `χ₁(A_t) χ₂(A_y) g(A)` from the nine
mixed derivatives of `W` on `|A_t| < 3/2`, `g = W 0 0` on `|A_t| ≤ 1`, with bound `16 K² N`. -/
theorem offsetDerivs_cutoff (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) (hW : MixedDerivs W)
    {K N : ℝ} (hK0 : 0 ≤ K) (hN0 : 0 ≤ N) (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K)
    (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    (hN : ∀ i ≤ 2, ∀ j ≤ 2, ∀ A : ℝ × ℝ, |A.1| ≤ 1 → ‖W i j A‖ ≤ N) {g : ℝ × ℝ → E}
    (hg : ∀ A : ℝ × ℝ, |A.1| ≤ 1 → g A = W 0 0 A) :
    ∃ d : OffsetDerivs (fun A => (((c₁ 0 A.1 * c₂ 0 A.2 : ℝ)) : ℂ) • g A),
      d.Bound (16 * K ^ 2 * N) := by
  have hf : (fun A => (((c₁ 0 A.1 * c₂ 0 A.2 : ℝ)) : ℂ) • g A) = leibP c₁ c₂ W 0 0 := by
    funext A
    by_cases hA : |A.1| ≤ 1
    · rw [hg A hA, Complex.coe_smul]
      simp only [leibP, leibQ]
      rw [mul_comm, mul_smul]
    · push Not at hA
      rw [leibP_eq_zero_fst hc₁ (by norm_num) hA]
      simp [hc₁.eq_zero (i := 0) (by norm_num) hA]
  rw [hf]
  have hoff : ∀ A ∉ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2, 1 < |A.1| ∨ 1 < |A.2| := fun A hA => by
    by_contra hc
    push Not at hc
    exact hA ⟨⟨by linarith [neg_abs_le A.1], by linarith [le_abs_self A.1]⟩,
      ⟨by linarith [neg_abs_le A.2], by linarith [le_abs_self A.2]⟩⟩
  have hz : ∀ m ≤ 2, ∀ n ≤ 2, ∀ A ∉ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2,
      leibP c₁ c₂ W m n A = 0 := fun m hm n hn A hA => by
    rcases hoff A hA with h | h
    · exact leibP_eq_zero_fst hc₁ hm h
    · exact leibP_eq_zero_snd hc₂ m hn h
  refine ⟨{ f1 := leibP c₁ c₂ W 1 0, f11 := leibP c₁ c₂ W 2 0, f2 := leibP c₁ c₂ W 0 1,
            f22 := leibP c₁ c₂ W 0 2, f112 := leibP c₁ c₂ W 2 1, f1122 := leibP c₁ c₂ W 2 2,
            cont := leibP_continuous hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont1 := leibP_continuous hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont11 := leibP_continuous hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont2 := leibP_continuous hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont22 := leibP_continuous hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont112 := leibP_continuous hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont1122 := leibP_continuous hc₁ hc₂ hW (by norm_num) (by norm_num)
            d1 := leibP_dx hc₁ hW (m := 0) (by norm_num)
            d11 := leibP_dx hc₁ hW (m := 1) (by norm_num)
            d2 := leibP_dy hc₁ hc₂ hW (m := 0) (by norm_num) (n := 0) (by norm_num)
            d22 := leibP_dy hc₁ hc₂ hW (m := 0) (by norm_num) (n := 1) (by norm_num)
            d112 := leibP_dy hc₁ hc₂ hW (m := 2) (by norm_num) (n := 0) (by norm_num)
            d1122 := leibP_dy hc₁ hc₂ hW (m := 2) (by norm_num) (n := 1) (by norm_num)
            vanish := fun A hA => ⟨hz 0 (by norm_num) 0 (by norm_num) A hA,
              hz 1 (by norm_num) 0 (by norm_num) A hA, hz 0 (by norm_num) 1 (by norm_num) A hA,
              hz 2 (by norm_num) 0 (by norm_num) A hA, hz 2 (by norm_num) 1 (by norm_num) A hA⟩ },
    fun A => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact leibP_norm_le hc₁ hK0 hN0 hK₁ hK₂ hN (m := 0) (by norm_num) (n := 0) (by norm_num) A
  · exact leibP_norm_le hc₁ hK0 hN0 hK₁ hK₂ hN (m := 2) (by norm_num) (n := 0) (by norm_num) A
  · exact leibP_norm_le hc₁ hK0 hN0 hK₁ hK₂ hN (m := 0) (by norm_num) (n := 2) (by norm_num) A
  · exact leibP_norm_le hc₁ hK0 hN0 hK₁ hK₂ hN (m := 2) (by norm_num) (n := 2) (by norm_num) A

end Leibniz

/-! ### The nine mixed derivatives of the outer vectors -/

/-- The `B_y`-derivative input (Qiu: the displacement derivative falls on the tests): the
tangential-shift orbit `y ↦ U(y) w₀` is `C²` with derivatives `U(y) w₁`, `U(y) w₂`. -/
structure ShiftOrbit (U : ℝ → H →L[ℂ] H) (w : ℕ → H) : Prop where
  deriv : ∀ j < 2, ∀ y, HasDerivAt (fun y => U y (w j)) (U y (w (j + 1))) y
  cont2 : Continuous fun y => U y (w 2)

omit [CompleteSpace H] in
theorem ShiftOrbit.continuous {w : ℕ → H} (hO : ShiftOrbit U w) {j : ℕ} (hj : j ≤ 2) :
    Continuous fun y => U y (w j) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact continuous_iff_continuousAt.2 fun y => (hO.deriv 0 (by norm_num) y).continuousAt
  · exact continuous_iff_continuousAt.2 fun y => (hO.deriv 1 (by norm_num) y).continuousAt
  · exact hO.cont2

/-- `∂₁^i ∂₂^j` of `(A_t, A_y) ↦ S^{(2+σA_t)h} U(hA_y) w₀`, namely
`(σh)^i h^j (d/ds)^i S^s U(hA_y) w_j`. -/
noncomputable def moveData (S : H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) (σ h : ℝ) (w : ℕ → H) (i j : ℕ)
    (A : ℝ × ℝ) : H :=
  ((σ * h) ^ i * h ^ j) • iteratedDeriv i (hol S) (expo σ h A.1) (U (h * A.2) (w j))

theorem expo_pos {σ h x : ℝ} (hσ : |σ| = 1) (hh : 0 < h) (hx : |x| < 2) :
    0 < (2 + σ * x) * h := by
  have : -|x| ≤ σ * x := by
    have := neg_abs_le (σ * x); rwa [abs_mul, hσ, one_mul] at this
  exact mul_pos (by linarith) hh

theorem mixedDerivs_moveData (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {σ : ℝ} (hσ : |σ| = 1) (hh : 0 < h)
    {w : ℕ → H} (hO : ShiftOrbit U w) : MixedDerivs (moveData S U σ h w) where
  dx i j hi _ x y hx := by
    have hpos := expo_pos hσ hh (show |x| < 2 by linarith)
    have hD := ((ContinuousLinearMap.apply ℂ H (U (h * y) (w j))).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_iteratedDeriv_hol_expo hS hS1 i hpos)
    have := hD.const_smul ((σ * h) ^ i * h ^ j)
    refine this.congr_deriv ?_
    simp only [moveData, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, smul_apply, Complex.coe_smul,
      smul_smul]
    congr 1; ring
  dy i j _ hj x y _ := by
    have hO' := (hO.deriv j hj (h * y)).scomp y ((hasDerivAt_id y).const_mul h)
    have hD := ((iteratedDeriv i (hol S) (expo σ h x)).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt y hO'
    have := hD.const_smul ((σ * h) ^ i * h ^ j)
    refine this.congr_deriv ?_
    simp only [moveData, mul_one, ContinuousLinearMap.map_smul_of_tower,
      smul_smul]
    congr 1; ring
  cont i j _ hj := by
    have hDc : ContinuousOn (fun A : ℝ × ℝ => iteratedDeriv i (hol S) (expo σ h A.1))
        {A | |A.1| < 3 / 2} := by
      refine ((analyticOnNhd_iteratedDeriv_hol hS hS1 i).continuousOn).comp
        (Continuous.continuousOn (by unfold expo; fun_prop)) (fun A hA => ?_)
      change 0 < (expo σ h A.1).re
      rw [expo_re]; exact expo_pos hσ hh (by simp only [Set.mem_ofPred_eq] at hA; linarith)
    have hUc : ContinuousOn (fun A : ℝ × ℝ => U (h * A.2) (w j)) {A | |A.1| < 3 / 2} :=
      ((hO.continuous hj).comp (continuous_const.mul continuous_snd)).continuousOn
    exact (hDc.clm_apply hUc).const_smul _

theorem norm_moveData_le (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hT : TangentialShift S U) {σ : ℝ}
    (hσ : |σ| = 1) (hh : 0 < h) (h1 : h ≤ 1) {w : ℕ → H} {Nw : ℝ}
    (hw : ∀ j ≤ 2, ‖w j‖ ≤ Nw) {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) {A : ℝ × ℝ}
    (hA : |A.1| ≤ 1) : ‖moveData S U σ h w i j A‖ ≤ 8 * Nw := by
  have hs1 : 1 ≤ 2 + σ * A.1 := by
    have := neg_abs_le (σ * A.1); rw [abs_mul, hσ, one_mul] at this; linarith
  have hpos : 0 < (expo σ h A.1).re := by rw [expo_re]; positivity
  have hD := norm_iteratedDeriv_hol_le hS hS1 hpos i
  rw [expo_re] at hD
  have hN0 : 0 ≤ Nw := (norm_nonneg _).trans (hw 0 (by norm_num))
  have hv : ‖U (h * A.2) (w j)‖ ≤ Nw := (hT.contr _ _).trans (hw j hj)
  have hkey : h ^ i * (2 / ((2 + σ * A.1) * h)) ^ i ≤ 2 ^ i := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [show h * (2 / ((2 + σ * A.1) * h)) = 2 / (2 + σ * A.1) by field_simp]
    exact div_le_self (by norm_num) hs1
  have hfac : (i.factorial : ℝ) * 2 ^ i ≤ 8 := by
    interval_cases i <;> norm_num [Nat.factorial]
  have hhj : h ^ j ≤ 1 := pow_le_one₀ hh.le h1
  have hr : ‖(σ * h) ^ i * h ^ j‖ = h ^ i * h ^ j := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_mul, hσ, one_mul, abs_of_pos hh]
  calc ‖moveData S U σ h w i j A‖
      = h ^ i * h ^ j * ‖iteratedDeriv i (hol S) (expo σ h A.1) (U (h * A.2) (w j))‖ := by
        rw [moveData, norm_smul, hr]
    _ ≤ h ^ i * h ^ j * (i.factorial * (2 / ((2 + σ * A.1) * h)) ^ i * Nw) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hD hv (norm_nonneg _)
          (by positivity))
    _ = h ^ j * (i.factorial * (h ^ i * (2 / ((2 + σ * A.1) * h)) ^ i)) * Nw := by ring
    _ ≤ 1 * (i.factorial * 2 ^ i) * Nw := by gcongr
    _ ≤ 8 * Nw := by nlinarith

/-! ### Input (ii) for the eq. `(move)` vectors -/

variable {a a₁ c Y₀ : ℝ}

theorem cutoff_ne_zero_abs_le {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (A : ℝ × ℝ)
    (hA : c₁ 0 A.1 * c₂ 0 A.2 ≠ 0) : |A.1| ≤ 1 := by
  by_contra h
  push Not at h
  exact hA (by rw [hc₁.supp _ h, zero_mul])

/-- **Input (ii) for the right outer vector from the shift-orbit input**: with a product cutoff
`χ₁(B_t)χ₂(B_y)` in `[-1,1]²` (derivatives bounded by `K`), `4h < κ`, `h ≤ 1`, and the orbit of
`w₀(z) = e^{4hH} V(z)` under the tangential shift `C²` with `‖w_j(z)‖ ≤ N`, the coefficients
of `χ W⁺` satisfy `OffsetFourierDecay` with the height-independent constant `4·16K²·8N`. -/
theorem offsetFourierDecay_moveR_of_orbit (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1)
    (hV : StripVector S a C c V) (hT : TangentialShift S U) (hU : ShiftCommutes S U)
    (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (hh : 0 < h) (h1 : h ≤ 1)
    (h4 : 4 * h < rectRate a a₁ c Y₀) {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂)
    {K : ℝ} (hK0 : 0 ≤ K) (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {a' Y' : ℝ} (ha' : a' < a₁) (hY' : Y' < Y₀) {w : ℂ → ℕ → H} {N : ℝ}
    (hw0 : ∀ z, w z 0 = invSemi S (4 * h) (V z))
    (horb : ∀ z ∈ closedRect a' Y', ShiftOrbit U (w z))
    (hwN : ∀ z ∈ closedRect a' Y', ∀ j ≤ 2, ‖w z j‖ ≤ N) :
    OffsetFourierDecay (fun A => c₁ 0 A.1 * c₂ 0 A.2) (moveR S U V h) a' Y'
      (4 * (16 * K ^ 2 * (8 * N))) := by
  refine offsetFourierDecay_moveR hV hT ha hc ha₁ ha₁a hh.le (by linarith)
    (cutoff_ne_zero_abs_le hc₁) ha' hY' (fun z hz => ?_)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hwN z hz 0 (by norm_num))
  have hzre : |z.re| ≤ a₁ := by linarith [hz.1]
  have hzim : |z.im| ≤ Y₀ := by linarith [hz.2]
  have hv := cutDecay_rect ha hc ha₁ ha₁a hV.hd hV.hcont hV.hbd hV.hreal hzre hzim
  refine offsetDerivs_cutoff hc₁ hc₂ (mixedDerivs_moveData hS hS1 (σ := 1) (by norm_num) hh
    (horb z hz)) hK0 (by positivity) hK₁ hK₂
    (fun i hi j hj A hA => norm_moveData_le hS hS1 hT (by norm_num) hh h1 (hwN z hz) hi hj hA)
    (fun B hB => ?_)
  rw [moveR_eq_hol hS hS1 hT hU hh h4 hv (by linarith : |B.1| < 2)]
  simp [moveData, expo, hw0]

/-- **Input (ii) for the left outer vector from the shift-orbit input** (as
`offsetFourierDecay_moveR_of_orbit`, with `w₀(z) = e^{4hH} V(-z)` and exponent `(2 - A_t)h`). -/
theorem offsetFourierDecay_moveL_of_orbit (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1)
    (hV : StripVector S a C c V) (hT : TangentialShift S U) (hU : ShiftCommutes S U)
    (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a) (hh : 0 < h) (h1 : h ≤ 1)
    (h4 : 4 * h < rectRate a a₁ c Y₀) {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂)
    {K : ℝ} (hK0 : 0 ≤ K) (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {a' Y' : ℝ} (ha' : a' < a₁) (hY' : Y' < Y₀) {w : ℂ → ℕ → H} {N : ℝ}
    (hw0 : ∀ z, w z 0 = invSemi S (4 * h) (V (-z)))
    (horb : ∀ z ∈ closedRect a' Y', ShiftOrbit U (w z))
    (hwN : ∀ z ∈ closedRect a' Y', ∀ j ≤ 2, ‖w z j‖ ≤ N) :
    OffsetFourierDecay (fun A => c₁ 0 A.1 * c₂ 0 A.2) (moveL S U V h) a' Y'
      (4 * (16 * K ^ 2 * (8 * N))) := by
  refine offsetFourierDecay_moveL hV hT ha hc ha₁ ha₁a hh.le (by linarith)
    (cutoff_ne_zero_abs_le hc₁) ha' hY' (fun z hz => ?_)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hwN z hz 0 (by norm_num))
  have hzre : |(-z).re| ≤ a₁ := by rw [neg_re, abs_neg]; linarith [hz.1]
  have hzim : |(-z).im| ≤ Y₀ := by rw [neg_im, abs_neg]; linarith [hz.2]
  have hv := cutDecay_rect ha hc ha₁ ha₁a hV.hd hV.hcont hV.hbd hV.hreal hzre hzim
  refine offsetDerivs_cutoff hc₁ hc₂ (mixedDerivs_moveData hS hS1 (σ := -1) (by norm_num) hh
    (horb z hz)) hK0 (by positivity) hK₁ hK₂
    (fun i hi j hj A hA => norm_moveData_le hS hS1 hT (by norm_num) hh h1 (hwN z hz) hi hj hA)
    (fun B hB => ?_)
  rw [moveL_eq_hol hS hS1 hT hU hh h4 hv (by linarith : |B.1| < 2)]
  simp [moveData, expo, hw0, sub_eq_add_neg]

/-! ### The height margin, and the wiring into eq. `(one)` -/

/-- **The height margin is eventually free**: for strip vectors of width `a_V > a₁ > π/(2μ)`, the
step `h_k = c_s e^{-μY₀(k)}` eventually satisfies `4h_k < rectRate a_V a₁ c_V (Y₀(k)+1)`, since
the rate decays like `e^{-πY/(2a_V)}` and `π/(2a_V) < μ`. -/
theorem eventually_four_mul_lt_rectRate {μ cs aV a₁ cV : ℝ} (hcs : 0 < cs) (hcV : 0 < cV)
    (ha₁ : π / (2 * μ) < a₁) (ha₁a : a₁ < aV) (hμ : 0 < μ) {Y₀ : ℕ → ℝ}
    (hY₀ : Tendsto Y₀ atTop atTop) :
    ∀ᶠ k in atTop, 4 * (cs * Real.exp (-(μ * Y₀ k))) < rectRate aV a₁ cV (Y₀ k + 1) := by
  have haV : 0 < aV := lt_trans (lt_trans (by positivity) ha₁) ha₁a
  set l := π / (2 * aV) with hl
  have hlμ : l < μ := by
    rw [hl, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * μ)).1 ha₁
    nlinarith
  have hcos : 0 < Real.cos (l * a₁) := by
    apply Real.cos_pos_of_mem_Ioo
    have hl0 : 0 < l := by positivity
    have ha₁0 : 0 < a₁ := lt_trans (by positivity) ha₁
    constructor
    · nlinarith [Real.pi_pos]
    · rw [hl, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  set A := cV * Real.cos (l * a₁) * Real.exp (-l) with hA
  have hA0 : 0 < A := by positivity
  have ht : Tendsto (fun k => Real.exp (-(μ - l) * Y₀ k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hY₀.const_mul_atTop_of_neg (by linarith))
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos hA0 (by positivity : (0:ℝ) < 4 * cs)))]
    with k hk
  have e1 : Real.exp (-(μ * Y₀ k)) = Real.exp (-(μ - l) * Y₀ k) * Real.exp (-(l * Y₀ k)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : rectRate aV a₁ cV (Y₀ k + 1) = A * Real.exp (-(l * Y₀ k)) := by
    rw [rectRate, ← hl, hA, show -(l * (Y₀ k + 1)) = -l + -(l * Y₀ k) by ring, Real.exp_add]
    ring
  rw [e1, e2]
  have h4 : 0 < 4 * cs := by positivity
  calc 4 * (cs * (Real.exp (-(μ - l) * Y₀ k) * Real.exp (-(l * Y₀ k))))
      = 4 * cs * Real.exp (-(μ - l) * Y₀ k) * Real.exp (-(l * Y₀ k)) := by ring
    _ < 4 * cs * (A / (4 * cs)) * Real.exp (-(l * Y₀ k)) := by gcongr
    _ = A * Real.exp (-(l * Y₀ k)) := by field_simp

open StatMech.Ising.Scaling.OddOrder in
/-- **Eq. `(one)` from the shift-orbit input** (Qiu, arXiv:2612.26587, sec:odd): the
conditional assembly `eq_one_of_move` of #1070 with its offset Fourier decay inputs `hdm`, `hdp`
discharged by `offsetFourierDecay_moveL/R_of_orbit`. The strip vectors live on a strip of width
`a_V ≥ a₁ > π/(2μ)` and are used at height `Y₀(k) + 1` (the height margin), the steps
`h_k = c_s e^{-μY₀(k)}` satisfy `h_k ≤ 1` and `4h_k < rectRate a_V a₁ c_V (Y₀(k)+1)` (eventually
true, `eventually_four_mul_lt_rectRate`), and the cutoff is a product `χ₁(A_t)χ₂(A_y)`. Both
decay constants are `4·16K²·8N`, uniform in `α` and `k`. -/
theorem eq_one_of_orbit {Q : ℝ → ℂ} {μ a₀ K₀ : ℝ} (hμ : 0 < μ) (ha₀ : π / 8 < a₀)
    (ha₀μ : a₀ ≤ π / (2 * μ)) (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {cs C : ℝ} (hcs : 0 < cs) (hC : 0 < C) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (hT : TangentialShift S U) (hU : ShiftCommutes S U)
    {Vm Vp : ℝ → ℂ → H} {aV CV cV a₁ : ℝ} (hVm : ∀ α, StripVector S aV CV cV (Vm α))
    (hVp : ∀ α, StripVector S aV CV cV (Vp α)) (haV : 0 < aV) (hcV : 0 ≤ cV)
    (ha₁ : π / (2 * μ) < a₁) (ha₁a : a₁ ≤ aV)
    (hh1 : ∀ k, cs * Real.exp (-(μ * Y₀ k)) ≤ 1)
    (h4 : ∀ k, 4 * (cs * Real.exp (-(μ * Y₀ k))) < rectRate aV a₁ cV (Y₀ k + 1))
    {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ} (hK0 : 0 < K)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K) {Nw : ℝ} (hNw : 0 < Nw)
    {wm wp : ℝ → ℕ → ℂ → ℕ → H}
    (hwm0 : ∀ α k z, wm α k z 0 = invSemi S (4 * (cs * Real.exp (-(μ * Y₀ k)))) (Vm α (-z)))
    (hwp0 : ∀ α k z, wp α k z 0 = invSemi S (4 * (cs * Real.exp (-(μ * Y₀ k)))) (Vp α z))
    (horbm : ∀ α k, ∀ z ∈ closedRect (π / (2 * μ)) (Y₀ k), ShiftOrbit U (wm α k z))
    (horbp : ∀ α k, ∀ z ∈ closedRect (π / (2 * μ)) (Y₀ k), ShiftOrbit U (wp α k z))
    (hwmN : ∀ α k, ∀ z ∈ closedRect (π / (2 * μ)) (Y₀ k), ∀ j ≤ 2, ‖wm α k z j‖ ≤ Nw)
    (hwpN : ∀ α k, ∀ z ∈ closedRect (π / (2 * μ)) (Y₀ k), ∀ j ≤ 2, ‖wp α k z j‖ ≤ Nw)
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1) (D : ℝ → ℕ → ℤ × ℤ → H →L[ℂ] H)
    (hcost : ∀ α k, CostRealInput (D α k)
      (offsetCoeff (fun A => c₁ 0 A.1 * c₂ 0 A.2)
        (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k))))) (π / (2 * μ)) (N k)
      (C * (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * a k) C₁)
    (hreal : ∀ α ∈ frames, ∀ k, RealAxisPairing Q α (B α) (D α k)
      (offsetCoeff (fun A => c₁ 0 A.1 * c₂ 0 A.2)
        (moveL S U (Vm α) (cs * Real.exp (-(μ * Y₀ k)))))
      (offsetCoeff (fun A => c₁ 0 A.1 * c₂ 0 A.2)
        (moveR S U (Vp α) (cs * Real.exp (-(μ * Y₀ k))))) a₀) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μ + ε k) * (Y₀ k - 2)) := by
  have ha₁0 : 0 ≤ a₁ := le_trans (by positivity) ha₁.le
  have hh : ∀ k, 0 < cs * Real.exp (-(μ * Y₀ k)) := fun k => by positivity
  have hC0 : 0 < 4 * (16 * K ^ 2 * (8 * Nw)) := by positivity
  exact eq_one_of_move hμ ha₀ ha₀μ hK hY₀2 hY₀ hN hcs hC ha hlog hC0 hC0.le hC₁ S U Vm Vp
    (fun A => c₁ 0 A.1 * c₂ 0 A.2) B hB D
    (fun α k => offsetFourierDecay_moveL_of_orbit hS hS1 (hVm α) hT hU haV hcV ha₁0 ha₁a (hh k)
      (hh1 k) (h4 k) hc₁ hc₂ hK0.le hK₁ hK₂ ha₁ (lt_add_one _) (hwm0 α k) (horbm α k)
      (hwmN α k))
    (fun α k => offsetFourierDecay_moveR_of_orbit hS hS1 (hVp α) hT hU haV hcV ha₁0 ha₁a (hh k)
      (hh1 k) (h4 k) hc₁ hc₂ hK0.le hK₁ hK₂ ha₁ (lt_add_one _) (hwp0 α k) (horbp α k)
      (hwpN α k))
    hcost hreal

end StatMech.Ising.Scaling.OffsetDerivsMove
