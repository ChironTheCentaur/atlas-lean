/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootPath
public import MathlibExt.RingTheory.MvPolynomial.BernsteinSubdivision
import Mathlib.Tactic.FieldSimp

/-!
# The scalar test: from leaf tests to `VPos`

Jaswal's field `scalar` is used only through `VPos` (package `Flags/Scalar/Ineq25IntegralTest.lean`,
restated here with `Sr`, `Edep` and `Vdep` of `Flags/Scalar/Ineq25PolyE.lean`): for `ξ, B ∈ [0, 1]`
and every continuous `η` with `0 ≤ η(ω) ≤ 1 − ϑω²`, `ϑ = Bξ/(2+B+2Bξ)`,
`∫₀¹ (2+B+Bξ)⁴² E(η(2+B)/(2+B+Bξ), ξ, B) dω ≥ 0`. This file proves `VPos` from one statement per
leaf of a subdivision tree of `[0, 1]²`:

* `LeafSound path p θ`: every column `(x, b)` of the exact subdivided Bernstein tensor
  `mLeaf path p E0` passes Jaswal's column integral at `θ` (the conclusion of `leaf0_sound`;
  `leafSound_of_blocks` gives it from 40 `leafPass` block checks on `leafP path p`).
* `rep_mLeaf`: the Bernstein expansion of `mLeaf path p E0` is `E` on the box of the path
  (`walkBox`; `B` halved at even depth, `ξ` at odd depth), with `r` scaled by `p / 2¹²`.
* `vdep_nonneg_of_leaf`: on that box, `LeafSound path p θ` gives `∫ Vdep ≥ 0` when the box's lower
  corner `(ξ₀, B₀)` satisfies `(2+B₀)/(2+B₀+B₀ξ₀) ≤ p/2¹²` and `θ ≤ B₀ξ₀/(2+B₀+2B₀ξ₀)` (both
  sides are monotone in `(ξ, B)`, so the corner suffices).
* `LeafTree`, `LeafTree.cover`: the boxes of the leaves of any binary tree cover the root box.
* **`vPos_of_tree`**: if every leaf of a tree satisfies the corner conditions (a Boolean check,
  `LeafTree.cornersOK`) and `LeafSound`, then `VPos`. `tree0` is the 215-leaf tree of the R5
  certificate run; `tree0_corners` checks its corners in the kernel, so **`vPos_of_tree0`** leaves
  exactly one `LeafSound` per leaf (`leaf0_sound` is one of them, `tree0_leaf0`).
-/

@[expose] public section

set_option autoImplicit false

open MvPolynomial Finset intervalIntegral MeasureTheory

namespace D4Packing.Scalar

open Dep

/-- `S_j(r) = 1 + r + ⋯ + rʲ` (package `Ineq25PolyE.lean`). -/
noncomputable def Sr (j : ℕ) (r : ℝ) : ℝ := ∑ k ∈ range (j + 1), r ^ k

/-- The value `Σ p(B) ξˣ S_j(r)` of a list of terms `(j, x, p)` (package `Ineq25PolyE.lean`). -/
noncomputable def Edep (ts : List Term) (r ξ B : ℝ) : ℝ :=
  (ts.map fun t => evZ t.2.2 B * ξ ^ t.2.1 * Sr t.1 r).sum

/-- The certificate package's cleared second integrand of Appendix A.3 in `(η, ξ, B)`
(package `Ineq25IntegralTest.lean`). -/
noncomputable def Vdep (η ξ B : ℝ) : ℝ :=
  (2 + B + B * ξ) ^ 42 * Edep (Dep.termsB 42) (η * (2 + B) / (2 + B + B * ξ)) ξ B

/-- The conclusion of the integral test of Appendix A.5 for the second integral
(package `Ineq25IntegralTest.lean`). -/
def VPos : Prop := ∀ ξ B : ℝ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ B → B ≤ 1 → ∀ η : ℝ → ℝ, Continuous η →
  (∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - B * ξ / (2 + B + 2 * B * ξ) * ω ^ 2) →
  0 ≤ ∫ ω in (0 : ℝ)..1, Vdep (η ω) ξ B

end D4Packing.Scalar

namespace D4Packing.Scalar.Dep.Root

/-! ## `E` as a polynomial and as its Bernstein expansion -/

theorem evZ_eq_sum : ∀ (l : List ℤ) (B : ℝ),
    evZ l B = ∑ b ∈ range l.length, (coef l b : ℝ) * B ^ b
  | [], _ => by simp
  | c :: l, B => by
    rw [evZ_cons, evZ_eq_sum l B, List.length_cons, sum_range_succ', mul_sum]
    simp only [coef, List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun b _ => by ring

/-- The polynomial `Edep ts` evaluates to the package's `Edep ts`. -/
theorem eval_Edep_pkg (ts : List Term) (r ξ B : ℝ) :
    eval ![r, ξ, B] (Edep ts) = D4Packing.Scalar.Edep ts r ξ B := by
  rw [eval_Edep, D4Packing.Scalar.Edep]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, D4Packing.Scalar.Sr, evZ_eq_sum]
  ring

theorem support_sum_list {σ : Type*} (P : (σ →₀ ℕ) → Prop) :
    ∀ l : List (MvPolynomial σ ℝ), (∀ q ∈ l, ∀ m ∈ q.support, P m) →
      ∀ m ∈ l.sum.support, P m
  | [], _ => by simp
  | q :: l, h => by
    classical
    intro m hm
    rw [List.sum_cons] at hm
    rcases Finset.mem_union.mp (support_add hm) with hm | hm
    · exact h q List.mem_cons_self m hm
    · exact support_sum_list P l (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) m hm

/-- The degrees of `Edep ts` are at most `(42, 44, 86)` when the terms fit. -/
theorem degreeOf_Edep {ts : List Term} (hts : termsOK ts = true) (i : Fin 3) :
    (Edep ts).degreeOf i ≤ nDeg i := by
  rw [degreeOf_le_iff]
  refine support_sum_list (fun m => m i ≤ nDeg i) _ ?_
  intro q hq m hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  have hok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hts).2 t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hok
  have hm' := support_sum hm
  simp only [Finset.mem_biUnion, Finset.mem_range] at hm'
  obtain ⟨l, hl, hm'⟩ := hm'
  have hm'' := support_sum hm'
  simp only [Finset.mem_biUnion, Finset.mem_range] at hm''
  obtain ⟨b, hb, hm''⟩ := hm''
  have := Finset.mem_singleton.mp (support_monomial_subset hm'')
  subst this
  fin_cases i <;> simp [mono3, nDeg] <;> omega

/-- `E` is its own Bernstein expansion in degrees `(42, 44, 86)`. -/
theorem bernsteinExpansion_E0 :
    bernsteinExpansion nDeg E0 = Edep (termsB 42) :=
  (eq_sum_bernstein (degreeOf_Edep (by rw [termsB_42]; exact termsOK_lit))).symm

/-! ## The box of a path -/

/-- A box `[x, x + dx] × [B, B + dB]` in `(ξ, B)`, as `(x, B, dx, dB)`. -/
abbrev Box := ℚ × ℚ × ℚ × ℚ

/-- One halving of a box at depth `k` (`B` at even depth, `ξ` at odd depth; `true`: the upper
half), matching `mStep`. -/
def stepBox (k : ℕ) (dir : Bool) (b : Box) : Box :=
  if k % 2 = 0 then (b.1, if dir then b.2.1 + b.2.2.2 / 2 else b.2.1, b.2.2.1, b.2.2.2 / 2)
  else (if dir then b.1 + b.2.2.1 / 2 else b.1, b.2.1, b.2.2.1 / 2, b.2.2.2)

/-- The box of a path from depth `k`. -/
def walkBox : ℕ → List Bool → Box → Box
  | _, [], b => b
  | k, dir :: ds, b => walkBox (k + 1) ds (stepBox k dir b)

/-- `Rep b d`: the Bernstein expansion of `d` is `E` on the box `b`, at every point. -/
def Rep (b : Box) (d : (Fin 3 → ℕ) → ℝ) : Prop :=
  ∀ y : Fin 3 → ℝ, eval y (bernsteinExpansion nDeg d) =
    eval ![y 0, (b.1 : ℝ) + b.2.2.1 * y 1, (b.2.1 : ℝ) + b.2.2.2 * y 2] (Edep (termsB 42))

theorem rep_E0 : Rep (0, 0, 1, 1) E0 := by
  intro y
  have hy : (![y 0, ((0 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * y 1, ((0 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * y 2] :
      Fin 3 → ℝ) = y := by
    funext i; fin_cases i <;> simp
  rw [bernsteinExpansion_E0, hy]

theorem rep_mStep {b : Box} {d : (Fin 3 → ℕ) → ℝ} (h : Rep b d) (k : ℕ) (dir : Bool) :
    Rep (stepBox k dir b) (mStep k dir d) := by
  intro y
  obtain ⟨x, B, dx, dB⟩ := b
  by_cases hk : k % 2 = 0 <;> cases dir
  all_goals
    simp only [mStep, mHalf, hk, ↓reduceIte, Bool.false_eq_true]
    first
      | rw [eval_bernsteinExpansion_subdivideLeft, h]
      | rw [eval_bernsteinExpansion_subdivideRight, h]
    refine congrArg (fun v => eval v (Edep (termsB 42))) ?_
    funext i
    fin_cases i <;> simp [stepBox, hk, Function.update]; ring

theorem rep_mWalk : ∀ (k : ℕ) (path : List Bool) {b : Box} {d : (Fin 3 → ℕ) → ℝ}, Rep b d →
    Rep (walkBox k path b) (mWalk k path d)
  | _, [], _, _, h => h
  | k, dir :: ds, _, _, h => rep_mWalk (k + 1) ds (rep_mStep h k dir)

/-- **The leaf tensor represents `E` on the box of its path**, with `r` scaled by `p / 2¹²`. -/
theorem rep_mLeaf (path : List Bool) (p : ℕ) (y : Fin 3 → ℝ) :
    eval y (bernsteinExpansion nDeg (mLeaf path p E0)) =
      eval ![(p : ℝ) / 2 ^ 12 * y 0, ((walkBox 0 path (0, 0, 1, 1)).1 : ℝ) +
          (walkBox 0 path (0, 0, 1, 1)).2.2.1 * y 1,
        ((walkBox 0 path (0, 0, 1, 1)).2.1 : ℝ) + (walkBox 0 path (0, 0, 1, 1)).2.2.2 * y 2]
        (Edep (termsB 42)) := by
  rw [mLeaf, eval_bernsteinExpansion_subdivideLeft, rep_mWalk 0 path rep_E0]
  simp [Function.update]

/-! ## A tensor's expansion as a sum of `r`-columns -/

/-- The tensor index `(i, x, b)`. -/
theorem sum_pi_three (f : ((i : Fin 3) → Fin (nDeg i + 1)) → ℝ) :
    ∑ k, f k = ∑ i : Fin 43, ∑ x : Fin 45, ∑ b : Fin 87,
      f (Fin.cons i (Fin.cons x (Fin.cons b finZeroElim))) := by
  rw [← (Fin.consEquiv fun i : Fin 3 => Fin (nDeg i + 1)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Fin.consEquiv fun i : Fin 2 => Fin (nDeg i.succ + 1)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv fun i : Fin 1 => Fin (nDeg i.succ.succ + 1)).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique]
  congr 2


/-- The Bernstein basis value `C(n,k) tᵏ(1−t)ⁿ⁻ᵏ`. -/
theorem eval_bernsteinPolynomial (n k : ℕ) (t : ℝ) :
    (bernsteinPolynomial ℝ n k).eval t = (n.choose k : ℝ) * bb n k t := by
  simp [bernsteinPolynomial, bb]; ring

/-- **The expansion of a tensor, column by column**: a sum over `(x, b)` of nonnegative weights on
the box times the `r`-column `bnorm 42`. -/
theorem eval_bernsteinExpansion_cols (d : (Fin 3 → ℕ) → ℝ) (y : Fin 3 → ℝ) :
    eval y (bernsteinExpansion nDeg d) = ∑ x ∈ range 45, ∑ b ∈ range 87,
      ((44 : ℕ).choose x * bb 44 x (y 1)) * ((86 : ℕ).choose b * bb 86 b (y 2)) *
        bnorm 42 (fun i => d ![i, x, b]) (y 0) := by
  simp only [bernsteinExpansion, map_sum, map_mul, eval_C, eval_bernstein]
  rw [sum_pi_three]
  simp only [Fin.prod_univ_three, bnorm, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_bernsteinPolynomial]
  have : (fun j => ((Fin.cons i (Fin.cons x (Fin.cons b finZeroElim)) :
      (j : Fin 3) → Fin (nDeg j + 1)) j : ℕ)) = ![(i : ℕ), x, b] := by
    funext j; fin_cases j <;> rfl
  have h0 := congrFun this 0
  have h1 := congrFun this 1
  have h2 := congrFun this 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rw [this, h0, h1, h2]
  simp only [nDeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring


/-! ## One box: column integrals give `∫ Vdep ≥ 0` -/

/-- `(2+B)/(2+B+Bξ)` decreases in `(ξ, B)` on the nonnegative quadrant. -/
theorem cut_anti {x0 B0 ξ B : ℝ} (hx0 : 0 ≤ x0) (hB0 : 0 ≤ B0) (hξ : x0 ≤ ξ) (hB : B0 ≤ B) :
    (2 + B) / (2 + B + B * ξ) ≤ (2 + B0) / (2 + B0 + B0 * x0) := by
  have h1 : 0 < 2 + B + B * ξ := by nlinarith
  have h2 : 0 < 2 + B0 + B0 * x0 := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_le_mul hB hξ hx0 (by linarith : (0 : ℝ) ≤ B),
    mul_nonneg hB0 (mul_nonneg (by linarith : (0 : ℝ) ≤ B) (by linarith : (0 : ℝ) ≤ ξ - x0)),
    mul_nonneg hB0 (mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ B - B0))]

/-- `Bξ/(2+B+2Bξ)` increases in `(ξ, B)` on the nonnegative quadrant. -/
theorem theta_mono {x0 B0 ξ B : ℝ} (hx0 : 0 ≤ x0) (hB0 : 0 ≤ B0) (hξ : x0 ≤ ξ) (hB : B0 ≤ B) :
    B0 * x0 / (2 + B0 + 2 * B0 * x0) ≤ B * ξ / (2 + B + 2 * B * ξ) := by
  have h1 : 0 < 2 + B + 2 * B * ξ := by nlinarith
  have h2 : 0 < 2 + B0 + 2 * B0 * x0 := by nlinarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [mul_le_mul hB hξ hx0 (by linarith : (0 : ℝ) ≤ B),
    mul_nonneg hB0 (mul_nonneg (by linarith : (0 : ℝ) ≤ B) (by linarith : (0 : ℝ) ≤ ξ - x0)),
    mul_nonneg hB0 (mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ B - B0))]

/-- **One box.** If a tensor `D` represents `E` on `[x₀, x₀+dx] × [B₀, B₀+dB]` with `r` scaled by
`P`, every column of `D` passes the column integral at `θ`, and the lower corner satisfies
`(2+B₀) ≤ P(2+B₀+B₀x₀)` and `θ(2+B₀+2B₀x₀) ≤ B₀x₀`, then `∫₀¹ Vdep ≥ 0` at every `(ξ, B)` of the
box. -/
theorem vdep_nonneg_of_box {D : (Fin 3 → ℕ) → ℝ} {x0 B0 dx dB P θ : ℝ}
    (hrep : ∀ y : Fin 3 → ℝ, eval y (bernsteinExpansion nDeg D) =
      eval ![P * y 0, x0 + dx * y 1, B0 + dB * y 2] (Edep (termsB 42)))
    (hcol : ∀ x b : ℕ, x ≤ 44 → b ≤ 86 → ∀ η : ℝ → ℝ, Continuous η →
      (∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - θ * ω ^ 2) →
      0 ≤ ∫ ω in (0 : ℝ)..1, bnorm 42 (fun i => D ![i, x, b]) (η ω))
    (hx0 : 0 ≤ x0) (hB0 : 0 ≤ B0) (hdx : 0 < dx) (hdB : 0 < dB) (hP : 0 < P)
    (hcP : 2 + B0 ≤ P * (2 + B0 + B0 * x0)) (hθ : θ * (2 + B0 + 2 * B0 * x0) ≤ B0 * x0)
    {ξ B : ℝ} (hξ0 : x0 ≤ ξ) (hξ1 : ξ ≤ x0 + dx) (hB0' : B0 ≤ B) (hB1 : B ≤ B0 + dB)
    {η : ℝ → ℝ} (hηc : Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - B * ξ / (2 + B + 2 * B * ξ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1, Vdep (η ω) ξ B := by
  have hBn : 0 ≤ B := le_trans hB0 hB0'
  have hξn : 0 ≤ ξ := le_trans hx0 hξ0
  have hden : 0 < 2 + B + B * ξ := by positivity
  set c : ℝ := (2 + B) / (2 + B + B * ξ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcP' : c ≤ P := by
    refine (cut_anti hx0 hB0 hξ0 hB0').trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact hcP
  set y1 : ℝ := (ξ - x0) / dx
  set y2 : ℝ := (B - B0) / dB
  have hy1 : 0 ≤ y1 ∧ y1 ≤ 1 := ⟨div_nonneg (by linarith) hdx.le,
    (div_le_one hdx).2 (by linarith)⟩
  have hy2 : 0 ≤ y2 ∧ y2 ≤ 1 := ⟨div_nonneg (by linarith) hdB.le,
    (div_le_one hdB).2 (by linarith)⟩
  set s : ℝ → ℝ := fun ω => c / P * η ω with hs
  have hsc : Continuous s := continuous_const.mul hηc
  have hθθ : θ ≤ B * ξ / (2 + B + 2 * B * ξ) := by
    refine le_trans ?_ (theta_mono hx0 hB0 hξ0 hB0')
    rw [le_div_iff₀ (by positivity)]
    exact hθ
  have hsη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ s ω ∧ s ω ≤ 1 - θ * ω ^ 2 := by
    intro ω h0 h1
    obtain ⟨hη0, hη1⟩ := hη ω h0 h1
    have hcP1 : c / P ≤ 1 := (div_le_one hP).2 hcP'
    refine ⟨mul_nonneg (div_nonneg hc0 hP.le) hη0, ?_⟩
    calc s ω ≤ η ω := by
          simp only [hs]; nlinarith [mul_le_mul_of_nonneg_right hcP1 hη0]
      _ ≤ 1 - B * ξ / (2 + B + 2 * B * ξ) * ω ^ 2 := hη1
      _ ≤ 1 - θ * ω ^ 2 := by nlinarith [sq_nonneg ω]
  have hpt : ∀ ω, Vdep (η ω) ξ B = (2 + B + B * ξ) ^ 42 * ∑ x ∈ range 45, ∑ b ∈ range 87,
      ((44 : ℕ).choose x * bb 44 x y1) * ((86 : ℕ).choose b * bb 86 b y2) *
        bnorm 42 (fun i => D ![i, x, b]) (s ω) := by
    intro ω
    have h := (eval_bernsteinExpansion_cols D ![s ω, y1, y2]).symm.trans (hrep _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    have e0 : P * s ω = η ω * (2 + B) / (2 + B + B * ξ) := by
      simp only [hs, hc]; field_simp
    have e1 : x0 + dx * y1 = ξ := by simp only [y1]; field_simp; ring
    have e2 : B0 + dB * y2 = B := by simp only [y2]; field_simp; ring
    rw [e0, e1, e2] at h
    rw [Vdep, ← eval_Edep_pkg, h]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  refine mul_nonneg (by positivity) ?_
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_nonneg fun x hx => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_nonneg fun b hb => ?_
      rw [intervalIntegral.integral_const_mul]
      refine mul_nonneg (mul_nonneg ?_ ?_) (hcol x b (by simpa [Nat.lt_succ_iff] using hx)
        (by simpa [Nat.lt_succ_iff] using hb) s hsc hsη)
      · exact mul_nonneg (by positivity)
          (mul_nonneg (pow_nonneg hy1.1 _) (pow_nonneg (by linarith [hy1.2]) _))
      · exact mul_nonneg (by positivity)
          (mul_nonneg (pow_nonneg hy2.1 _) (pow_nonneg (by linarith [hy2.2]) _))
    · intro b _
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (by unfold bnorm bb; fun_prop)
  · intro x _
    apply Continuous.intervalIntegrable
    unfold bnorm bb; fun_prop


/-! ## Leaves and trees -/

/-- The leaf statement: every column `(x, b)` of `mLeaf path p E0` passes the column integral at
`θ` (the form of `leaf0_sound`). -/
def LeafSound (path : List Bool) (p : ℕ) (θ : ℚ) : Prop :=
  ∀ x b : ℕ, x ≤ 44 → b ≤ 86 → ∀ η : ℝ → ℝ, Continuous η →
    (∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - (θ : ℝ) * ω ^ 2) →
    0 ≤ ∫ ω in (0 : ℝ)..1, bnorm 42 (fun i => mLeaf path p E0 ![i, x, b]) (η ω)

/-- The corner conditions of a leaf on its box (checked by evaluation): the box lies in the
nonnegative quadrant and is nondegenerate, `0 < p ≤ 2¹²`, `0 ≤ θ ≤ 1`, the cut covers
`(2+B₀)/(2+B₀+B₀ξ₀)` and `θ ≤ B₀ξ₀/(2+B₀+2B₀ξ₀)` at the lower corner. -/
def cornerOK (b : Box) (p : ℕ) (θ : ℚ) : Bool :=
  decide (0 ≤ b.1 ∧ 0 ≤ b.2.1 ∧ 0 < b.2.2.1 ∧ 0 < b.2.2.2 ∧ 0 < p ∧ p ≤ 2 ^ 12 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
    (2 + b.2.1) * 2 ^ 12 ≤ (p : ℚ) * (2 + b.2.1 + b.2.1 * b.1) ∧
    θ * (2 + b.2.1 + 2 * b.2.1 * b.1) ≤ b.2.1 * b.1)

/-- The closed box `[x, x + dx] × [B, B + dB]` contains `(ξ, B)`. -/
def InBox (b : Box) (ξ B : ℝ) : Prop :=
  (b.1 : ℝ) ≤ ξ ∧ ξ ≤ b.1 + b.2.2.1 ∧ (b.2.1 : ℝ) ≤ B ∧ B ≤ b.2.1 + b.2.2.2

/-- The root box of a path. -/
abbrev boxOf (path : List Bool) : Box := walkBox 0 path (0, 0, 1, 1)

/-- **One leaf**: its `LeafSound` and its corner conditions give `∫ Vdep ≥ 0` on its box. -/
theorem vdep_nonneg_of_leaf {path : List Bool} {p : ℕ} {θ : ℚ} (hs : LeafSound path p θ)
    (hc : cornerOK (boxOf path) p θ = true) {ξ B : ℝ} (hbox : InBox (boxOf path) ξ B)
    {η : ℝ → ℝ} (hηc : Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - B * ξ / (2 + B + 2 * B * ξ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1, Vdep (η ω) ξ B := by
  simp only [cornerOK, decide_eq_true_eq] at hc
  obtain ⟨hx0, hB0, hdx, hdB, hp0, -, -, -, hcP, hθ⟩ := hc
  obtain ⟨h1, h2, h3, h4⟩ := hbox
  have hcPR : ((2 + ((boxOf path).2.1 : ℝ)) * 2 ^ 12) ≤
      (p : ℝ) * (2 + (boxOf path).2.1 + (boxOf path).2.1 * (boxOf path).1) := by
    exact_mod_cast hcP
  have hθR : (θ : ℝ) * (2 + (boxOf path).2.1 + 2 * (boxOf path).2.1 * (boxOf path).1) ≤
      (boxOf path).2.1 * (boxOf path).1 := by exact_mod_cast hθ
  refine vdep_nonneg_of_box (D := mLeaf path p E0) (P := (p : ℝ) / 2 ^ 12) (θ := (θ : ℝ))
    (rep_mLeaf path p) hs (by exact_mod_cast hx0) (by exact_mod_cast hB0)
    (by exact_mod_cast hdx) (by exact_mod_cast hdB) (by positivity) ?_ hθR h1 h2 h3 h4 hηc hη
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact hcPR

/-- Halving a box at any depth: one of the two closed halves contains the point. -/
theorem inBox_stepBox {ξ B : ℝ} {b : Box} (h : InBox b ξ B) (k : ℕ) :
    ∃ dir, InBox (stepBox k dir b) ξ B := by
  obtain ⟨x, B0, dx, dB⟩ := b
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases hk : k % 2 = 0
  · by_cases hB : B ≤ (B0 : ℝ) + dB / 2
    · refine ⟨false, ?_⟩
      simp only [InBox, stepBox, hk]; push_cast; exact ⟨h1, h2, h3, by linarith⟩
    · refine ⟨true, ?_⟩
      simp only [InBox, stepBox, hk]; push_cast; exact ⟨h1, h2, by linarith, by linarith⟩
  · by_cases hx : ξ ≤ (x : ℝ) + dx / 2
    · refine ⟨false, ?_⟩
      simp only [InBox, stepBox, hk]; push_cast; exact ⟨h1, by linarith, h3, h4⟩
    · refine ⟨true, ?_⟩
      simp only [InBox, stepBox, hk]; push_cast; exact ⟨by linarith, by linarith, h3, h4⟩

/-- A binary subdivision tree; a leaf carries its `r` cut `p` (in units of `2⁻¹²`) and its `θ`. -/
inductive LeafTree where
  | leaf (p : ℕ) (θ : ℚ)
  | node (l r : LeafTree)

/-- The leaves of a tree with their paths (`false`: lower half, `true`: upper half). -/
def LeafTree.leaves : LeafTree → List (List Bool × ℕ × ℚ)
  | .leaf p θ => [([], p, θ)]
  | .node l r => l.leaves.map (fun e => (false :: e.1, e.2)) ++
      r.leaves.map (fun e => (true :: e.1, e.2))

/-- **Tree cover.** Every point of a closed box lies in the box of some leaf, for any tree. -/
theorem LeafTree.cover {ξ B : ℝ} : ∀ (t : LeafTree) (k : ℕ) (b : Box), InBox b ξ B →
    ∃ e ∈ t.leaves, InBox (walkBox k e.1 b) ξ B
  | .leaf p θ, _, _, h => ⟨([], p, θ), by simp [LeafTree.leaves], h⟩
  | .node l r, k, b, h => by
    obtain ⟨dir, hd⟩ := inBox_stepBox h k
    cases dir
    · obtain ⟨e, he, hb⟩ := LeafTree.cover l (k + 1) _ hd
      refine ⟨(false :: e.1, e.2), ?_, hb⟩
      simp only [LeafTree.leaves, List.mem_append, List.mem_map]
      exact Or.inl ⟨e, he, rfl⟩
    · obtain ⟨e, he, hb⟩ := LeafTree.cover r (k + 1) _ hd
      refine ⟨(true :: e.1, e.2), ?_, hb⟩
      simp only [LeafTree.leaves, List.mem_append, List.mem_map]
      exact Or.inr ⟨e, he, rfl⟩

/-- The corner conditions at every leaf of a tree. -/
def LeafTree.cornersOK (t : LeafTree) : Bool :=
  t.leaves.all fun e => cornerOK (boxOf e.1) e.2.1 e.2.2

/-- **`VPos` from a tree**: corner conditions (a Boolean check) and `LeafSound` at every leaf. -/
theorem vPos_of_tree (t : LeafTree) (hc : t.cornersOK = true)
    (hs : ∀ e ∈ t.leaves, LeafSound e.1 e.2.1 e.2.2) : VPos := by
  intro ξ B hξ0 hξ1 hB0 hB1 η hηc hη
  obtain ⟨e, he, hb⟩ := LeafTree.cover (ξ := ξ) (B := B) t 0 (0, 0, 1, 1)
    (by simp only [InBox]; push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  exact vdep_nonneg_of_leaf (hs e he) (List.all_eq_true.1 hc e he) hb hηc hη

/-- The blocks of 100 columns of a leaf (the last one has 15). -/
def kBlk (j : ℕ) : ℕ := min 100 (3915 - 100 * j)

/-- **`LeafSound` from 40 block checks** on the packed leaf tensor `leafP path p` (each a
`leafPass` on a slice of 100 columns, as in `RootLeaf0`). -/
theorem leafSound_of_blocks {path : List Bool} {p : ℕ} {θ : ℚ} (hp : p ≤ 2 ^ 12) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1)
    (h : ∀ j, j < 40 → leafPass 66 (kBlk j) 42 (2 ^ 50) θ
      ((leafP path p >>> (66 * ((42 + 1) * (100 * j)))) % 2 ^ (66 * ((42 + 1) * kBlk j))) = true) :
    LeafSound path p θ := by
  intro x b hx hb η hηc hη
  have hj : (b + 87 * x) / 100 < 40 := by omega
  exact leafP_chunk_sound path hp hθ0 hθ1 (by unfold kBlk; omega) (h _ hj) hx hb (by omega)
    (by unfold kBlk; omega) hηc hη


end D4Packing.Scalar.Dep.Root
