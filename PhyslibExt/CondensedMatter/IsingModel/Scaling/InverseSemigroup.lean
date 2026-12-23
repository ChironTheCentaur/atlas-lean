/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.HolomorphicSemigroup
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The Inverse Semigroup on Vectors with Spectral Decay

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:ang`, eq. `(move)`: the outer-group vector `e^{(2-A_t)hH} U(hA_y) V_F(z)` applies the
*inverse* semigroup `e^{bH}` to a vector `w = U V` whose spectral tails decay,
`‖𝟙_{[L,∞)}(H) w‖ ≤ C e^{-κL}`, and Qiu justifies it by bounded spectral cutoffs:
"`‖e^{bH} 𝟙_{[L,∞)}(H) U V‖² ≤ 2C² e^{-κL}` ... Bounded spectral cutoffs thus converge uniformly on
each fixed rectangle and give a holomorphic vector inside ... injectivity of `P(b)` identifies it".

Mathlib has no unbounded generator and no Borel functional calculus, so everything is a function of
the positive contraction `S = P(1) = e^{-H}` through the continuous functional calculus, following
the design fixed in `HANDOFF_R6b4.md`:

* `cutR L`: the continuous cutoff `ψ_L`, `1` on `(-∞, e^{-L-1}]`, `0` on `[e^{-L}, ∞)`, linear
  between; `ψ_L(S)` replaces `𝟙_{[L,∞)}(H) = 𝟙_{[0,e^{-L}]}(S)`.
* `difR k = ψ_{k-1} - ψ_k`: a continuous dyadic partition of unity of `(0, 1]`,
  `∑_{k<n} difR k = 1 - ψ_{n-1}` on `[0,1]` (`sum_difR`).
* `pieceR b k x = x^{-b} difR k x` (written with `max x e^{-(k+1)}` so that it is continuous on all
  of `ℝ`), `|pieceR b k| ≤ e^{b(k+1)}`, `pieceR b k · x^b = difR k`.
* `invSemi S b v = ∑' k, pieceR b k (S) v`: the vector `e^{bH} v`.

Hypothesis `CutDecay S C κ v`: `‖v‖ ≤ C` and `‖ψ_L(S) v‖ ≤ C e^{-κL}` for `L ≥ 0`.

Results (for `0 ≤ b < κ`):
* `summable_invSemi`, `norm_invSemi_le`: the series converges absolutely,
  `‖e^{bH} v‖ ≤ C e^{b+2κ} / (1 - e^{-(κ-b)})`;
* `norm_cut_invSemi_le`, `cutDecay_invSemi`: its spectral tails decay at the rate `κ - b`
  (Qiu's `‖e^{bH}𝟙_{[L,∞)}UV‖ ≤ √2 C e^{-κL/2}` with `b ≤ κ/2`; here the rate is `κ - b ≥ κ/2`);
* `hol_invSemi`: `S^b (e^{bH} v) = v` (`b > 0`);
* `invSemi_hol`: `e^{bH} (S^b u) = u` for every `u` with spectral decay (any `κ > 0`): the
  identification "by injectivity of `P(b)`";
* `differentiableOn_invSemi`: for a holomorphic family `w(z)` with decay uniform on an open set,
  `z ↦ e^{bH} w(z)` is holomorphic there;
* `RPSemigroup.Q_invSemi`, `RPSemigroup.invSemi_Q`: the same identities for the reflection-positive
  semigroup `Q b` of `ReflectionSemigroup`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.ReflectionSemigroup

open Filter Topology Complex
open scoped NNReal ComplexOrder

/-! ## Scalar cutoffs -/

/-- The continuous cutoff `ψ_L`: `1` on `(-∞, e^{-L-1}]`, `0` on `[e^{-L}, ∞)`, linear between. -/
noncomputable def cutR (L x : ℝ) : ℝ :=
  max 0 (min 1 ((Real.exp (-L) - x) / (Real.exp (-L) - Real.exp (-L - 1))))

theorem cutR_gap_pos (L : ℝ) : 0 < Real.exp (-L) - Real.exp (-L - 1) :=
  sub_pos.2 (Real.exp_lt_exp.2 (by linarith))

theorem continuous_cutR (L : ℝ) : Continuous (cutR L) := by
  unfold cutR; fun_prop

theorem cutR_nonneg (L x : ℝ) : 0 ≤ cutR L x := le_max_left _ _

theorem cutR_le_one (L x : ℝ) : cutR L x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutR_eq_one {L x : ℝ} (hx : x ≤ Real.exp (-L - 1)) : cutR L x = 1 := by
  have hg := cutR_gap_pos L
  have h1 : 1 ≤ (Real.exp (-L) - x) / (Real.exp (-L) - Real.exp (-L - 1)) := by
    rw [le_div_iff₀ hg]; linarith
  rw [cutR, min_eq_left h1, max_eq_right zero_le_one]

theorem cutR_eq_zero {L x : ℝ} (hx : Real.exp (-L) ≤ x) : cutR L x = 0 := by
  have hg := cutR_gap_pos L
  have h1 : (Real.exp (-L) - x) / (Real.exp (-L) - Real.exp (-L - 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
  rw [cutR]
  exact max_eq_left ((min_le_right _ _).trans h1)

/-- The dyadic piece `ψ_{k-1} - ψ_k`, supported in `(e^{-(k+1)}, e^{-(k-1)})`. -/
noncomputable def difR (k : ℕ) (x : ℝ) : ℝ := cutR ((k : ℝ) - 1) x - cutR k x

theorem continuous_difR (k : ℕ) : Continuous (difR k) :=
  (continuous_cutR _).sub (continuous_cutR _)

theorem difR_eq_zero_of_le {k : ℕ} {x : ℝ} (hx : x ≤ Real.exp (-((k : ℝ) + 1))) :
    difR k x = 0 := by
  have h1 : x ≤ Real.exp (-((k : ℝ) - 1) - 1) :=
    hx.trans (Real.exp_le_exp.2 (by linarith))
  have h2 : x ≤ Real.exp (-(k : ℝ) - 1) := hx.trans_eq (by ring_nf)
  rw [difR, cutR_eq_one h1, cutR_eq_one h2, sub_self]

theorem difR_eq_zero_of_ge {k : ℕ} {x : ℝ} (hx : Real.exp (-((k : ℝ) - 1)) ≤ x) :
    difR k x = 0 := by
  have h2 : Real.exp (-(k : ℝ)) ≤ x := (Real.exp_le_exp.2 (by linarith)).trans hx
  rw [difR, cutR_eq_zero hx, cutR_eq_zero h2, sub_self]

theorem abs_difR_le_one (k : ℕ) (x : ℝ) : |difR k x| ≤ 1 := by
  rw [difR, abs_le]
  have := cutR_nonneg ((k : ℝ) - 1) x; have := cutR_le_one ((k : ℝ) - 1) x
  have := cutR_nonneg (k : ℝ) x; have := cutR_le_one (k : ℝ) x
  constructor <;> linarith

/-- **Telescoping**: `∑_{k<n} (ψ_{k-1} - ψ_k) = 1 - ψ_{n-1}` on `(-∞, 1]`. -/
theorem sum_difR {x : ℝ} (hx : x ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, difR k x = 1 - cutR ((n : ℝ) - 1) x := by
  induction n with
  | zero =>
    have : x ≤ Real.exp (-((0 : ℕ) - 1 : ℝ) - 1) := by simpa using hx
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [cutR_eq_one this, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, difR]
    push_cast
    ring_nf

/-- The piece of `x ↦ x^{-b}` on the `k`-th dyadic shell. -/
noncomputable def pieceR (b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (max x (Real.exp (-((k : ℝ) + 1)))) ^ (-b) * difR k x

theorem continuous_pieceR (b : ℝ) (k : ℕ) : Continuous (pieceR b k) := by
  refine Continuous.mul ?_ (continuous_difR k)
  exact (continuous_id.max continuous_const).rpow_const
    (fun x => Or.inl (ne_of_gt (lt_max_of_lt_right (Real.exp_pos _))))

theorem pieceR_zero (k : ℕ) : pieceR 0 k = difR k := by
  funext x; simp [pieceR]

theorem abs_pieceR_le {b : ℝ} (hb : 0 ≤ b) (k : ℕ) (x : ℝ) :
    |pieceR b k x| ≤ Real.exp (b * ((k : ℝ) + 1)) := by
  have hc := Real.exp_pos (-((k : ℝ) + 1))
  have hm : 0 < max x (Real.exp (-((k : ℝ) + 1))) := lt_max_of_lt_right hc
  rw [pieceR, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm _)]
  have h1 : (max x (Real.exp (-((k : ℝ) + 1)))) ^ (-b) ≤ Real.exp (b * ((k : ℝ) + 1)) := by
    calc (max x (Real.exp (-((k : ℝ) + 1)))) ^ (-b)
        ≤ (Real.exp (-((k : ℝ) + 1))) ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos hc (le_max_right _ _) (by linarith)
      _ = Real.exp (b * ((k : ℝ) + 1)) := by rw [← Real.exp_mul]; ring_nf
  calc _ ≤ Real.exp (b * ((k : ℝ) + 1)) * 1 :=
        mul_le_mul h1 (abs_difR_le_one k x) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_one _

theorem pieceR_mul_rpow (b : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    pieceR b k x * x ^ b = difR k x := by
  by_cases h : x ≤ Real.exp (-((k : ℝ) + 1))
  · rw [pieceR, difR_eq_zero_of_le h]; ring
  · push Not at h
    have hpos : 0 < x := (Real.exp_pos _).trans h
    rw [pieceR, max_eq_left h.le, mul_comm, ← mul_assoc, Real.rpow_neg hx,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos b).ne', one_mul]

/-- The piece is unchanged by the coarser cutoff `ψ_{k-2}`. -/
theorem pieceR_mul_cutR (b : ℝ) (k : ℕ) (x : ℝ) :
    pieceR b k x * cutR ((k : ℝ) - 2) x = pieceR b k x := by
  by_cases h : x ≤ Real.exp (-((k : ℝ) - 2) - 1)
  · rw [cutR_eq_one h, mul_one]
  · push Not at h
    have h' : Real.exp (-((k : ℝ) - 1)) ≤ x := le_of_lt (by convert h using 2; ring)
    rw [pieceR, difR_eq_zero_of_ge h']; ring

/-- Cutoffs above the shell kill the piece. -/
theorem cutR_mul_pieceR {L b : ℝ} {k : ℕ} (hk : (k : ℝ) + 1 ≤ L) (x : ℝ) :
    cutR L x * pieceR b k x = 0 := by
  by_cases h : x ≤ Real.exp (-((k : ℝ) + 1))
  · rw [pieceR, difR_eq_zero_of_le h]; ring
  · push Not at h
    have h' : Real.exp (-L) ≤ x := (Real.exp_le_exp.2 (by linarith)).trans h.le
    rw [cutR_eq_zero h', zero_mul]

/-! ## Lifts to `ℂ → ℂ` (functions of the real part, as for `hol`) -/

/-- `ψ_L` as a function on `ℂ`. -/
noncomputable def cut (L : ℝ) : ℂ → ℂ := fun w => (cutR L w.re : ℂ)

/-- `ψ_{k-1} - ψ_k` as a function on `ℂ`. -/
noncomputable def dif (k : ℕ) : ℂ → ℂ := fun w => (difR k w.re : ℂ)

/-- `x^{-b}(ψ_{k-1} - ψ_k)(x)` as a function on `ℂ`. -/
noncomputable def piece (b : ℝ) (k : ℕ) : ℂ → ℂ := fun w => (pieceR b k w.re : ℂ)

theorem continuous_cut (L : ℝ) : Continuous (cut L) :=
  Complex.continuous_ofReal.comp ((continuous_cutR L).comp Complex.continuous_re)

theorem continuous_dif (k : ℕ) : Continuous (dif k) :=
  Complex.continuous_ofReal.comp ((continuous_difR k).comp Complex.continuous_re)

theorem continuous_piece (b : ℝ) (k : ℕ) : Continuous (piece b k) :=
  Complex.continuous_ofReal.comp ((continuous_pieceR b k).comp Complex.continuous_re)

theorem piece_zero (k : ℕ) : piece 0 k = dif k := by
  funext w; simp [piece, dif, pieceR_zero]

/-! ## Operators -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem opMul_apply (A B : H →L[ℂ] H) (v : H) : (A * B) v = A (B v) := rfl

omit [CompleteSpace H] in
theorem opZero_apply (v : H) : (0 : H →L[ℂ] H) v = 0 := rfl

omit [CompleteSpace H] in
theorem opSum_apply {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) (v : H) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

/-- **Spectral decay** of `v` relative to `S = e^{-H}`: `‖v‖ ≤ C` and
`‖ψ_L(S) v‖ ≤ C e^{-κL}` for `L ≥ 0` (Qiu's `‖𝟙_{[L,∞)}(H) v‖ ≤ C e^{-κL}`). -/
def CutDecay (S : H →L[ℂ] H) (C κ : ℝ) (v : H) : Prop :=
  ‖v‖ ≤ C ∧ ∀ L : ℝ, 0 ≤ L → ‖cfc (cut L) S v‖ ≤ C * Real.exp (-(κ * L))

/-- `e^{bH} v := ∑' k, (x^{-b}(ψ_{k-1} - ψ_k))(S) v`. -/
noncomputable def invSemi (S : H →L[ℂ] H) (b : ℝ) (v : H) : H :=
  ∑' k : ℕ, cfc (piece b k) S v

theorem norm_cfc_cut_le (S : H →L[ℂ] H) (L : ℝ) : ‖cfc (cut L) S‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one (fun w hw => ?_)
  rw [cut, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutR_nonneg _ _)]
  exact cutR_le_one _ _

theorem norm_cfc_piece_le (S : H →L[ℂ] H) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    ‖cfc (piece b k) S‖ ≤ Real.exp (b * ((k : ℝ) + 1)) := by
  refine norm_cfc_le (Real.exp_pos _).le (fun w hw => ?_)
  rw [piece, Complex.norm_real, Real.norm_eq_abs]
  exact abs_pieceR_le hb k _

theorem cfc_piece_eq_mul_cut (S : H →L[ℂ] H) (b : ℝ) (k : ℕ) :
    cfc (piece b k) S = cfc (piece b k) S * cfc (cut ((k : ℝ) - 2)) S := by
  rw [← cfc_mul (piece b k) (cut ((k : ℝ) - 2)) S (continuous_piece b k).continuousOn
    (continuous_cut _).continuousOn]
  refine cfc_congr (fun w _ => ?_)
  simp only [piece, cut]
  rw [← Complex.ofReal_mul, pieceR_mul_cutR]

theorem cfc_cut_mul_piece (S : H →L[ℂ] H) {L b : ℝ} {k : ℕ}
    (hk : (k : ℝ) + 1 ≤ L) : cfc (cut L) S * cfc (piece b k) S = 0 := by
  rw [← cfc_mul (cut L) (piece b k) S (continuous_cut L).continuousOn
    (continuous_piece b k).continuousOn]
  rw [← cfc_zero ℂ S]
  refine cfc_congr (fun w _ => ?_)
  simp only [piece, cut]
  rw [← Complex.ofReal_mul, cutR_mul_pieceR hk, Complex.ofReal_zero]
  rfl

theorem hol_mul_cfc_piece (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    hol S (b : ℂ) * cfc (piece b k) S = cfc (dif k) S := by
  have hbr : 0 < ((b : ℂ)).re := by simpa using hb
  rw [hol, ← cfc_mul (cpowRe (b : ℂ)) (piece b k) S (continuous_cpowRe hbr).continuousOn
    (continuous_piece b k).continuousOn]
  refine cfc_congr (fun w hw => ?_)
  obtain ⟨-, h0, -⟩ := mem_spectrum_facts hS hS1 hw
  simp only [cpowRe, piece, dif]
  rw [← Complex.ofReal_cpow h0, ← Complex.ofReal_mul, mul_comm, pieceR_mul_rpow b k h0]

theorem cfc_piece_mul_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    cfc (piece b k) S * hol S (b : ℂ) = cfc (dif k) S := by
  have hbr : 0 < ((b : ℂ)).re := by simpa using hb
  rw [← hol_mul_cfc_piece hS hS1 hb k, hol,
    ← cfc_mul (piece b k) (cpowRe (b : ℂ)) S (continuous_piece b k).continuousOn
      (continuous_cpowRe hbr).continuousOn,
    ← cfc_mul (cpowRe (b : ℂ)) (piece b k) S (continuous_cpowRe hbr).continuousOn
      (continuous_piece b k).continuousOn]
  exact cfc_congr (fun w _ => mul_comm _ _)

theorem sum_cfc_dif (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, cfc (dif k) S = 1 - cfc (cut ((n : ℝ) - 1)) S := by
  rw [← cfc_sum dif S (Finset.range n) (fun k _ => (continuous_dif k).continuousOn),
    ← cfc_const_one ℂ S, ← cfc_sub (fun _ : ℂ => (1 : ℂ)) (cut ((n : ℝ) - 1)) S
      continuousOn_const (continuous_cut _).continuousOn]
  refine cfc_congr (fun w hw => ?_)
  obtain ⟨-, -, h1⟩ := mem_spectrum_facts hS hS1 hw
  simp only [Finset.sum_apply, dif, cut]
  rw [← Complex.ofReal_sum, sum_difR h1 n]
  push_cast; ring

/-- The basic shell estimate: `‖(x^{-b}(ψ_{k-1}-ψ_k))(S) v‖ ≤ C e^{b+2κ} (e^{-(κ-b)})^k`. -/
theorem norm_cfc_piece_apply_le {b C κ : ℝ} (hb : 0 ≤ b)
    (hκ : 0 ≤ κ) {v : H} (hv : CutDecay S C κ v) (k : ℕ) :
    ‖cfc (piece b k) S v‖ ≤ C * Real.exp (b + 2 * κ) * Real.exp (-(κ - b)) ^ k := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hv.1
  have hcut : ‖cfc (cut ((k : ℝ) - 2)) S v‖ ≤ C * Real.exp (-(κ * ((k : ℝ) - 2))) := by
    by_cases hk : 2 ≤ k
    · exact hv.2 _ (by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                       linarith)
    · push Not at hk
      have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk.le
      calc ‖cfc (cut ((k : ℝ) - 2)) S v‖ ≤ ‖cfc (cut ((k : ℝ) - 2)) S‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * C := mul_le_mul (norm_cfc_cut_le S _) hv.1 (norm_nonneg _) zero_le_one
        _ ≤ C * Real.exp (-(κ * ((k : ℝ) - 2))) := by
          rw [one_mul]
          exact le_mul_of_one_le_right hC (Real.one_le_exp (by nlinarith))
  rw [cfc_piece_eq_mul_cut S b k, opMul_apply]
  calc ‖cfc (piece b k) S (cfc (cut ((k : ℝ) - 2)) S v)‖
      ≤ ‖cfc (piece b k) S‖ * ‖cfc (cut ((k : ℝ) - 2)) S v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp (b * ((k : ℝ) + 1)) * (C * Real.exp (-(κ * ((k : ℝ) - 2)))) :=
        mul_le_mul (norm_cfc_piece_le S hb k) hcut (norm_nonneg _) (Real.exp_pos _).le
    _ = C * Real.exp (b + 2 * κ) * Real.exp (-(κ - b)) ^ k := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
        congr 2; ring

theorem summable_norm_cfc_piece_apply {b κ : ℝ} (hκb : b < κ) (C : ℝ) :
    Summable (fun k : ℕ => C * Real.exp (b + 2 * κ) * Real.exp (-(κ - b)) ^ k) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith))).mul_left _

/-- **Absolute convergence** of the cutoff series for `e^{bH} v`, `0 ≤ b < κ`. -/
theorem summable_invSemi {b C κ : ℝ} (hb : 0 ≤ b) (hκb : b < κ)
    {v : H} (hv : CutDecay S C κ v) : Summable (fun k : ℕ => cfc (piece b k) S v) :=
  Summable.of_norm_bounded (summable_norm_cfc_piece_apply hκb C)
    (norm_cfc_piece_apply_le hb (by linarith) hv)

/-- **Norm bound** `‖e^{bH} v‖ ≤ C e^{b+2κ} / (1 - e^{-(κ-b)})`. -/
theorem norm_invSemi_le {b C κ : ℝ} (hb : 0 ≤ b) (hκb : b < κ)
    {v : H} (hv : CutDecay S C κ v) :
    ‖invSemi S b v‖ ≤ C * Real.exp (b + 2 * κ) * (1 - Real.exp (-(κ - b)))⁻¹ :=
  tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith))).mul_left _)
    (norm_cfc_piece_apply_le hb (by linarith) hv)

/-- **Spectral tails of `e^{bH} v`** decay at the rate `κ - b`:
`‖ψ_L(S) e^{bH} v‖ ≤ C e^{b+2κ} (1 - e^{-(κ-b)})⁻¹ e^{-(κ-b)(L-1)}` for `L ≥ 0`. -/
theorem norm_cut_invSemi_le {b C κ : ℝ} (hb : 0 ≤ b)
    (hκb : b < κ) {v : H} (hv : CutDecay S C κ v) {L : ℝ} (hL : 0 ≤ L) :
    ‖cfc (cut L) S (invSemi S b v)‖ ≤
      C * Real.exp (b + 2 * κ) * (1 - Real.exp (-(κ - b)))⁻¹ * Real.exp (-((κ - b) * (L - 1))) := by
  set r := Real.exp (-(κ - b))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set A := C * Real.exp (b + 2 * κ)
  have hA : 0 ≤ A := mul_nonneg ((norm_nonneg _).trans hv.1) (Real.exp_pos _).le
  have hs := summable_invSemi hb hκb hv
  set f : ℕ → H := fun k => cfc (cut L) S (cfc (piece b k) S v)
  have hfs : Summable f := (cfc (cut L) S).summable hs
  have hmap : cfc (cut L) S (invSemi S b v) = ∑' k, f k :=
    (cfc (cut L) S).map_tsum hs
  set m := ⌊L⌋₊
  have hzero : ∀ k < m, f k = 0 := by
    intro k hk
    have hkL : (k : ℝ) + 1 ≤ L := by
      have : k + 1 ≤ m := hk
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
      push_cast at h2
      exact h2.trans (Nat.floor_le hL)
    simp only [f]
    rw [← opMul_apply, cfc_cut_mul_piece S hkL,
      opZero_apply]
  have hsplit := hfs.sum_add_tsum_nat_add m
  rw [Finset.sum_eq_zero (fun k hk => hzero k (Finset.mem_range.1 hk)), zero_add] at hsplit
  rw [hmap, ← hsplit]
  have hbound : ∀ j : ℕ, ‖f (j + m)‖ ≤ A * r ^ m * r ^ j := by
    intro j
    calc ‖f (j + m)‖ ≤ ‖cfc (cut L) S‖ * ‖cfc (piece b (j + m)) S v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (A * r ^ (j + m)) := mul_le_mul (norm_cfc_cut_le S L)
          (norm_cfc_piece_apply_le hb (by linarith) hv _) (norm_nonneg _) zero_le_one
      _ = A * r ^ m * r ^ j := by rw [one_mul, pow_add]; ring
  have hsum := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (A * r ^ m)
  refine (tsum_of_norm_bounded hsum hbound).trans ?_
  have hrm : r ^ m ≤ Real.exp (-((κ - b) * (L - 1))) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have := Nat.lt_floor_add_one L
    nlinarith
  have hinv : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
  calc A * r ^ m * (1 - r)⁻¹ = A * (1 - r)⁻¹ * r ^ m := by ring
    _ ≤ A * (1 - r)⁻¹ * Real.exp (-((κ - b) * (L - 1))) :=
        mul_le_mul_of_nonneg_left hrm (mul_nonneg hA hinv)

/-- `e^{bH} v` again has spectral decay, at the rate `κ - b`. -/
theorem cutDecay_invSemi {b C κ : ℝ} (hb : 0 ≤ b) (hκb : b < κ)
    {v : H} (hv : CutDecay S C κ v) :
    CutDecay S (C * Real.exp (b + 2 * κ) * (1 - Real.exp (-(κ - b)))⁻¹ * Real.exp (κ - b))
      (κ - b) (invSemi S b v) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hv.1
  have hr1 : Real.exp (-(κ - b)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hB : 0 ≤ C * Real.exp (b + 2 * κ) * (1 - Real.exp (-(κ - b)))⁻¹ :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (inv_nonneg.2 (by linarith))
  refine ⟨?_, fun L hL => ?_⟩
  · exact (norm_invSemi_le hb hκb hv).trans
      (le_mul_of_one_le_right hB (Real.one_le_exp (by linarith)))
  · refine (norm_cut_invSemi_le hb hκb hv hL).trans_eq ?_
    rw [mul_assoc _ (Real.exp (κ - b)), ← Real.exp_add]
    congr 2; ring

/-- **The partition of unity sums to the vector** when its tails decay (`κ > 0`). -/
theorem hasSum_cfc_dif (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {C κ : ℝ} (hκ : 0 < κ) {u : H}
    (hu : CutDecay S C κ u) : HasSum (fun k : ℕ => cfc (dif k) S u) u := by
  have hs : Summable (fun k : ℕ => cfc (dif k) S u) := by
    have := summable_invSemi le_rfl hκ hu
    simpa [piece_zero] using this
  rw [hs.hasSum_iff_tendsto_nat]
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, cfc (dif k) S u =
      u - cfc (cut ((n : ℝ) - 1)) S u := by
    intro n
    rw [← opSum_apply, sum_cfc_dif hS hS1 n]
    rfl
  simp_rw [hpart]
  have htail : Tendsto (fun n : ℕ => cfc (cut ((n : ℝ) - 1)) S u) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => C * Real.exp κ * Real.exp (-κ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-κ)).le
        (Real.exp_lt_one_iff.2 (by linarith))).const_mul (C * Real.exp κ)
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine (hu.2 _ hn').trans_eq ?_
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  simpa using tendsto_const_nhds.sub htail

/-- **`S^b e^{bH} v = v`**. -/
theorem hol_invSemi (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {b C κ : ℝ} (hb : 0 < b) (hκb : b < κ)
    {v : H} (hv : CutDecay S C κ v) : hol S (b : ℂ) (invSemi S b v) = v := by
  rw [invSemi, (hol S (b : ℂ)).map_tsum (summable_invSemi hb.le hκb hv)]
  have : ∀ k : ℕ, hol S (b : ℂ) (cfc (piece b k) S v) = cfc (dif k) S v := fun k => by
    rw [← opMul_apply, hol_mul_cfc_piece hS hS1 hb k]
  simp_rw [this]
  exact (hasSum_cfc_dif hS hS1 (hb.trans hκb) hv).tsum_eq

/-- **`e^{bH} S^b u = u`** for every `u` with spectral decay (Qiu: "injectivity of `P(b)`
identifies it with the displayed vector"). -/
theorem invSemi_hol (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {b C κ : ℝ} (hb : 0 < b) (hκ : 0 < κ)
    {u : H} (hu : CutDecay S C κ u) : invSemi S b (hol S (b : ℂ) u) = u := by
  rw [invSemi]
  have : ∀ k : ℕ, cfc (piece b k) S (hol S (b : ℂ) u) = cfc (dif k) S u := fun k => by
    rw [← opMul_apply, cfc_piece_mul_hol hS hS1 hb k]
  simp_rw [this]
  exact (hasSum_cfc_dif hS hS1 hκ hu).tsum_eq

/-- **Holomorphy**: for a holomorphic family `w(z)` with spectral decay uniform on an open set,
`z ↦ e^{bH} w(z)` is holomorphic there (Qiu: "bounded spectral cutoffs thus converge uniformly ...
and give a holomorphic vector inside"). -/
theorem differentiableOn_invSemi {b C κ : ℝ} (hb : 0 ≤ b)
    (hκb : b < κ) {U : Set ℂ} (hU : IsOpen U) {w : ℂ → H} (hw : DifferentiableOn ℂ w U)
    (hdec : ∀ z ∈ U, CutDecay S C κ (w z)) :
    DifferentiableOn ℂ (fun z => invSemi S b (w z)) U := by
  by_cases hne : U.Nonempty
  · obtain ⟨z0, hz0⟩ := hne
    exact differentiableOn_tsum_of_summable_norm
      (summable_norm_cfc_piece_apply hκb C)
      (fun k => (cfc (piece b k) S).differentiable.comp_differentiableOn hw) hU
      (fun k z hz => norm_cfc_piece_apply_le hb (by linarith) (hdec z hz) k)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact differentiableOn_empty

end Operators

/-! ## The reflection-positive semigroup -/

namespace RPSemigroup

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] (G : RPSemigroup E)

open UniformSpace

/-- `Q b (e^{bH} v) = v` for `0 < b < κ`. -/
theorem Q_invSemi {b : ℝ≥0} (hb : 0 < b) {C κ : ℝ} (hκb : (b : ℝ) < κ) {v : Completion E}
    (hv : CutDecay (G.Q 1) C κ v) : G.Q b (invSemi (G.Q 1) b v) = v := by
  rw [G.Q_eq_Qc b hb, Qc]
  exact hol_invSemi (G.nonneg_Q 1) (G.norm_Q_le 1) (by exact_mod_cast hb) hκb hv

/-- `e^{bH} (Q b u) = u` for `b > 0` and any `u` with spectral decay. -/
theorem invSemi_Q {b : ℝ≥0} (hb : 0 < b) {C κ : ℝ} (hκ : 0 < κ) {u : Completion E}
    (hu : CutDecay (G.Q 1) C κ u) : invSemi (G.Q 1) b (G.Q b u) = u := by
  rw [G.Q_eq_Qc b hb, Qc]
  exact invSemi_hol (G.nonneg_Q 1) (G.norm_Q_le 1) (by exact_mod_cast hb) hκ hu

end RPSemigroup

end StatMech.Ising.Scaling.ReflectionSemigroup
