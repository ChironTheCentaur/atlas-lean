/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqOne

/-!
# One base for Qiu's blocks at every height, and the polar constants of eq. `(one)`

`eq_one_law` takes **one** countable base and **one** chart mirror for every frame `α` and every
height `k`. Qiu's blocks (`angle.tex`, eq.(block)) live at a slab scale `h_k` that changes with the
height, so `qiuBlockData` (one profile, one scale) cannot be used for all `k` at once. This file
puts the blocks of all heights into one base and discharges the inputs of `eq_one_law` that
concern only the blocks.

* `qiuTowerBase base₀ P E`: the base `base₀ ⊕ (ℕ × ((ℤ × ℤ) × Bool))`, whose `inr (k, n, re)`
  is Qiu's shifted test at height `k` (profile `P k`); countable when `B₀` is;
* `qiuTowerData … k`: Qiu's blocks at height `k` as `SlabBlockData` over that one base
  (`w = 4 h_k`, `v_k = 4 h_k e`); its base tests are `qiuShifted (P k) E re n` by `rfl`;
* `tests_subset_qiuTower`: every test of `suppFamily base₀` (with its box) is a test of
  `suppFamily (sumBase (qiuTowerBase base₀ P E))`, i.e. the `hsub` of
  `LawL4.IsSuppDense.of_tests_subset`, so supported density of `suppFamily suppPolyBase` passes to
  the family of the tower;
* `polarConst_qiuTower_le`: **the polar constants are at most the chart constant**
  `C (c_s e^{-μ Y_k})^{-2}`, uniformly in `k`, provided `h_k ≥ c_s e^{-μ Y_k}` and `N_k h_k ≤ H`.
  The chain of `2 N_k` translates by `v_k` spans `N_k |v_k| ≤ 4 N_k h_k`, so its box stays bounded
  only while `N_k h_k` is; the sup bound `h_k⁻² Bρ Bf` gives the factor `(c_s e^{-μ Y_k})^{-2}`;
* `exists_qiuHeights`, `natCeil_mul_le`: rational heights `h_k ∈ (c_s e^{-μY_k}, 2 c_s e^{-μY_k}]`
  exist, and with `N_k = ⌈K₀ e^{μ Y_k}⌉₊` (which meets `hN` of `eq_one_law`)
  `N_k h_k ≤ 2 c_s (K₀+1)`; so both conditions above can be met together with `hN`
  (`exists_qiuHeights_N`);
* `eq_one_qiu`: **`eq_one_law` for Qiu's blocks**, with `hA₀`, `hB0`, `hAr`, `hAs`, `hBr`, `hBs`,
  `hM2`, `hM4` and `hlog` discharged (`a k = 1`). Left open: the strip vectors `Wm`, `Wp` with
  `hm`, `hp`, their `L⁴` representatives `hrep`, and `hdata` (real-axis representatives and
  `SepBlockIdentity` for `qiuTowerData`);
* `qiuH`, `qiuProfileAt`, `qiuN`, `qiuShiftAt`, `eq_one_qiuAt`: **the heights chosen**: rational
  `h_k ∈ (c_s e^{-μY_k}, 2c_s e^{-μY_k})`, `N_k = ⌈K₀ e^{μ Y_k}⌉₊`, `v_k = 4 h_k e₀`; `eq_one_qiuAt`
  is `eq_one_qiu` with no hypothesis on the heights (`hN`, `hN1`, the window and `N_k h_k` proved);
* `qiuFamBase`, `qiuFamData`, `tests_subset_qiuFam`, `polarConst_qiuFam_le`, `qiuHw`,
  `natCeil_mul_le_of_window`: the same for blocks with any countable set of labels, for eq. `(two)`
  (labels height, dyadic scale, side; scale window `hEven ≤ h ≤ 2 hEven`; bound in `costM` form).

Why the window `h_k ≍ e^{-μ Y_k}` is forced: `hN` asks `N_k ≥ K₀ e^{μ Y_k}`, and the polar constant
grows like `(N_k h_k)^{d/2}` through the chain box (`boxConst` is a polynomial of degree `2d` in the
box), while the chart constant allows only `h_k⁻² e^{o(Y_k)}`. With `h_k` much larger than
`e^{-μ Y_k}` the box grows like a power of `e^{μ Y_k}` and `hlog` fails; with `h_k` much smaller the
sup bound `h_k⁻²` exceeds `e^{2μ Y_k + o(Y_k)}`.

Credit: Qiu, arXiv:2612.26587 (eq.(block), eq.(polar), `lem:cost`, `sec:odd`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate Real
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.OddOrder

variable {d : ℕ}

/-! ## Monotonicity of the polar constant -/

theorem boxConst_mono (d : ℕ) {A A' : ℕ} (h : A ≤ A') : boxConst d A ≤ boxConst d A' := by
  unfold boxConst
  have h1 : ((4 * (2 * A) + 2 : ℕ) : ℝ) ≤ ((4 * (2 * A') + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 4 * (2 * A) + 2 ≤ 4 * (2 * A') + 2)
  have h2 : ((2 * A + 1 : ℕ) : ℝ) ≤ ((2 * A' + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * A + 1 ≤ 2 * A' + 1)
  gcongr

theorem polarConst_mono {A A' r r' : ℕ} {Bd : ℝ} (hB : 0 ≤ Bd) (hA : A ≤ A') (hr : r ≤ r') :
    polarConst d A r Bd ≤ polarConst d A' r' Bd := by
  unfold polarConst
  have h0 := boxConst_nonneg d A
  have h0' := boxConst_nonneg d A'
  have h1 := boxConst_mono d hA
  have hr' : (r : ℝ) ≤ r' := by exact_mod_cast hr
  gcongr

theorem polarConst_mul (d A r : ℕ) (s Bd : ℝ) :
    polarConst d A r (s * Bd) = s * polarConst d A r Bd := by
  unfold polarConst; ring

/-! ## The tower base -/

section Tower

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d}

/-- **One base for every height**: `base₀` together with Qiu's shifted tests of every height
`k` (profile `P k`). -/
noncomputable def qiuTowerBase (base₀ : B₀ → SuppBase d) (P : ℕ → QiuProfile d)
    (E : QiuNormal c) : B₀ ⊕ (ℕ × ((ℤ × ℤ) × Bool)) → SuppBase d
  | .inl b => base₀ b
  | .inr p => qiuSuppBase (P p.1) E p.2.2 p.2.1

instance : Countable (B₀ ⊕ (ℕ × ((ℤ × ℤ) × Bool))) := inferInstance

/-- **Qiu's blocks at height `k` over the tower base**: `re n`, `im n` are Qiu's shifted tests of
profile `P k`, width `w = 4 h_k`, shift `v_k` with `v_k = 4 h_k e` (rational). -/
noncomputable def qiuTowerData (base₀ : B₀ → SuppBase d) (P : ℕ → QiuProfile d)
    (E : QiuNormal c) (v : ℕ → Fin d → ℚ) (hv : ∀ k, realVec (v k) = (4 * (P k).h) • E.e)
    (k : ℕ) : SlabBlockData (qiuTowerBase base₀ P E) c where
  re n := Sum.inr (k, (n, true))
  im n := Sum.inr (k, (n, false))
  w := 4 * (P k).h
  v := v k
  hw0 := by linarith [(P k).h_pos]
  hw := by rw [hv k, c.L_smul, E.L_e, mul_one]
  slab_re n z hz := qiuSupp_slab (P k) E (re := true) (n := n) (z := z) hz
  slab_im n z hz := qiuSupp_slab (P k) E (re := false) (n := n) (z := z) hz

variable (base₀ : B₀ → SuppBase d) (P : ℕ → QiuProfile d) (E : QiuNormal c) (v : ℕ → Fin d → ℚ)
  (hv : ∀ k, realVec (v k) = (4 * (P k).h) • E.e)

omit [Countable B₀] in
theorem qiuTowerData_re_f (k : ℕ) (n : ℤ × ℤ) :
    (qiuTowerBase base₀ P E ((qiuTowerData base₀ P E v hv k).re n)).f =
      qiuShifted (P k) E true n := rfl

omit [Countable B₀] in
theorem qiuTowerData_im_f (k : ℕ) (n : ℤ × ℤ) :
    (qiuTowerBase base₀ P E ((qiuTowerData base₀ P E v hv k).im n)).f =
      qiuShifted (P k) E false n := rfl

omit [Countable B₀] in
theorem qiuTowerData_re_A (k : ℕ) (n : ℤ × ℤ) :
    (qiuTowerBase base₀ P E ((qiuTowerData base₀ P E v hv k).re n)).A = (P k).A + 1 := rfl

omit [Countable B₀] in
theorem qiuTowerData_im_A (k : ℕ) (n : ℤ × ℤ) :
    (qiuTowerBase base₀ P E ((qiuTowerData base₀ P E v hv k).im n)).A = (P k).A + 1 := rfl

omit [Countable B₀] in
theorem qiuTowerData_w (k : ℕ) : (qiuTowerData base₀ P E v hv k).w = 4 * (P k).h := rfl

omit [Countable B₀] in
theorem qiuTowerData_v (k : ℕ) : (qiuTowerData base₀ P E v hv k).v = v k := rfl

omit [Countable B₀] in
/-- The base tests of `base₀` are base tests of the tower, unchanged. -/
theorem qiuTowerBase_inl (b : B₀) : qiuTowerBase base₀ P E (.inl b) = base₀ b := rfl

omit [Countable B₀] in
/-- The sup bound of every block test at height `k`. -/
theorem abs_qiuTower_le (k : ℕ) {Bρf : ℝ} (hBρf : (P k).Bρ * (P k).Bf ≤ Bρf) (re : Bool)
    (n : ℤ × ℤ) (z : Fin d → ℝ) :
    |(qiuTowerBase base₀ P E (.inr (k, (n, re)))).f z| ≤ ((P k).h ^ 2)⁻¹ * Bρf := by
  have h := abs_qiuShifted_le (P k) E re n z
  have hh : 0 ≤ ((P k).h ^ 2)⁻¹ := by have := (P k).h_pos; positivity
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hBρf hh

/-! ## Supported density passes to the tower family -/

/-- **Every test of `suppFamily base₀` is a test of the tower family with the same box**: the
`hsub` of `LawL4.IsSuppDense.of_tests_subset`. -/
theorem tests_subset_qiuTower (j : ℕ) :
    ∃ j', (suppFamily (sumBase (qiuTowerBase base₀ P E))).A j' = (suppFamily base₀).A j ∧
      (suppFamily (sumBase (qiuTowerBase base₀ P E))).f j' = (suppFamily base₀).f j := by
  set base := qiuTowerBase base₀ P E
  -- step 1: `suppFamily base₀ ⊆ suppFamily base` (orbit index `(b, g) ↦ (inl b, g)`)
  obtain ⟨j₁, hA₁, hf₁⟩ : ∃ j₁, (suppFamily base).A j₁ = (suppFamily base₀).A j ∧
      (suppFamily base).f j₁ = (suppFamily base₀).f j := by
    simp only [suppFamily, orbitFamily_A, orbitFamily_f]
    rcases orbitEquiv (symGroup d) B₀ j with ⟨b, g⟩ | n
    · refine ⟨(orbitEquiv (symGroup d) (B₀ ⊕ (ℕ × ((ℤ × ℤ) × Bool)))).symm (.inl (.inl b, g)),
        ?_, ?_⟩ <;> simp [orbitA, orbitF, base, qiuTowerBase]
    · refine ⟨(orbitEquiv (symGroup d) (B₀ ⊕ (ℕ × ((ℤ × ℤ) × Bool)))).symm (.inr n), ?_, ?_⟩ <;>
        simp [orbitA, orbitF]
  -- step 2: `suppFamily base ⊆ suppFamily (sumBase base)`
  obtain ⟨j', hA', hf'⟩ := exists_index_of_suppFamily base j₁
  exact ⟨j', hA'.trans hA₁, hf'.trans hf₁⟩

end Tower

/-! ## The heights: rational, in the window `h_k ≍ e^{-μ Y_k}` -/

/-- **Rational heights in the window**: for `0 < c_s ≤ 1/8` and `Y_k ≥ 0` there are rational
`h_k` with `c_s e^{-μ Y_k} < h_k ≤ 2 c_s e^{-μ Y_k}` (so `0 < h_k ≤ 1/4`). -/
theorem exists_qiuHeights {μ cs : ℝ} (hμ : 0 < μ) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
    (Y₀ : ℕ → ℝ) (hY : ∀ k, 0 ≤ Y₀ k) :
    ∃ h : ℕ → ℚ, ∀ k, cs * Real.exp (-(μ * Y₀ k)) < (h k : ℝ) ∧
      (h k : ℝ) ≤ 2 * (cs * Real.exp (-(μ * Y₀ k))) ∧ (h k : ℝ) ≤ 1 / 4 := by
  have hex : ∀ k, ∃ q : ℚ, cs * Real.exp (-(μ * Y₀ k)) < (q : ℝ) ∧
      (q : ℝ) < 2 * (cs * Real.exp (-(μ * Y₀ k))) := fun k => by
    have : 0 < cs * Real.exp (-(μ * Y₀ k)) := by positivity
    exact exists_rat_btwn (by linarith)
  choose h hh using hex
  refine ⟨h, fun k => ⟨(hh k).1, (hh k).2.le, ?_⟩⟩
  have he : Real.exp (-(μ * Y₀ k)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := hY k; nlinarith
  have := (hh k).2
  nlinarith [Real.exp_pos (-(μ * Y₀ k))]

/-- **`N_k = ⌈K₀ e^{μ Y_k}⌉₊` keeps `N_k h_k` bounded** when `h_k ≤ 2 c_s e^{-μ Y_k}`:
`N_k h_k ≤ 2 c_s (K₀ + 1)` (for `Y_k ≥ 0`). -/
theorem natCeil_mul_le {μ cs K₀ Y h : ℝ} (hμ : 0 < μ) (hcs : 0 < cs) (hK₀ : 0 ≤ K₀) (hY : 0 ≤ Y)
    (h0 : 0 ≤ h) (hh : h ≤ 2 * (cs * Real.exp (-(μ * Y)))) :
    (⌈K₀ * Real.exp (μ * Y)⌉₊ : ℝ) * h ≤ 2 * cs * (K₀ + 1) := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ K₀ * Real.exp (μ * Y) by positivity)
  have he : Real.exp (μ * Y) * Real.exp (-(μ * Y)) = 1 := by
    rw [← Real.exp_add]; simp
  have he1 : Real.exp (-(μ * Y)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have hN0 : (0 : ℝ) ≤ ⌈K₀ * Real.exp (μ * Y)⌉₊ := Nat.cast_nonneg _
  calc (⌈K₀ * Real.exp (μ * Y)⌉₊ : ℝ) * h
      ≤ (K₀ * Real.exp (μ * Y) + 1) * (2 * (cs * Real.exp (-(μ * Y)))) :=
        mul_le_mul hc.le hh h0 (by positivity)
    _ = 2 * cs * (K₀ * (Real.exp (μ * Y) * Real.exp (-(μ * Y))) + Real.exp (-(μ * Y))) := by ring
    _ ≤ 2 * cs * (K₀ + 1) := by rw [he, mul_one]; gcongr

/-- **The height conditions of `eq_one_qiu` can be met together with `hN`**: rational heights
`h_k ∈ (c_s e^{-μ Y_k}, 2 c_s e^{-μ Y_k}]` (so `0 < h_k ≤ 1/4`) and `N_k = ⌈K₀ e^{μ Y_k}⌉₊` satisfy
`K₀ e^{μ Y_k} ≤ N_k`, `h_k ≥ c_s e^{-μ Y_k}` and `N_k h_k ≤ 2 c_s (K₀ + 1)`, uniformly in `k`. -/
theorem exists_qiuHeights_N {μ cs K₀ : ℝ} (hμ : 0 < μ) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
    (hK₀ : 0 ≤ K₀) (Y₀ : ℕ → ℝ) (hY : ∀ k, 0 ≤ Y₀ k) :
    ∃ h : ℕ → ℚ, ∀ k, 0 < (h k : ℝ) ∧ (h k : ℝ) ≤ 1 / 4 ∧
      cs * Real.exp (-(μ * Y₀ k)) ≤ (h k : ℝ) ∧
      K₀ * Real.exp (μ * Y₀ k) ≤ (⌈K₀ * Real.exp (μ * Y₀ k)⌉₊ : ℝ) ∧
      (⌈K₀ * Real.exp (μ * Y₀ k)⌉₊ : ℝ) * (h k : ℝ) ≤ 2 * cs * (K₀ + 1) := by
  obtain ⟨h, hh⟩ := exists_qiuHeights hμ hcs hcs8 Y₀ hY
  refine ⟨h, fun k => ⟨?_, (hh k).2.2, (hh k).1.le, Nat.le_ceil _, ?_⟩⟩
  · exact lt_trans (by positivity) (hh k).1
  · exact natCeil_mul_le hμ hcs hK₀ (hY k) ((by positivity : (0 : ℝ) ≤ _).trans (hh k).1.le)
      (hh k).2.1

/-- The rational shifts `v_k = 4 h_k e₀` for a rational normal `e = e₀` and rational heights. -/
theorem realVec_qiuShift {c : ChartMirror d} (E : QiuNormal c) (e₀ : Fin d → ℚ)
    (he : E.e = realVec e₀) (q : ℚ) : realVec ((4 * q) • e₀) = (4 * (q : ℝ)) • E.e := by
  rw [he]; funext i; simp [realVec]

/-! ## The polar constants against the chart constant -/

section Polar

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d}
variable (base₀ : B₀ → SuppBase d) (P : ℕ → QiuProfile d) (E : QiuNormal c) (v : ℕ → Fin d → ℚ)
  (hv : ∀ k, realVec (v k) = (4 * (P k).h) • E.e)

omit [Countable B₀] in
/-- The chain box of the blocks at height `k` is at most `A₀ + ⌈8 H⌉₊` when `N h_k ≤ H`. -/
theorem chainBox_qiuTower_le (k A₀ N : ℕ) {H : ℝ} (hNh : (N : ℝ) * (P k).h ≤ H) :
    (qiuTowerData base₀ P E v hv k).chainBox A₀ N ≤ A₀ + ⌈8 * H⌉₊ := by
  unfold SlabBlockData.chainBox
  refine Nat.add_le_add_left (Nat.ceil_mono ?_) _
  rw [qiuTowerData_v, hv k, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(P k).h_pos])]
  have he := E.norm_e
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hh := (P k).h_pos
  calc 2 * (N : ℝ) * (4 * (P k).h * ‖E.e‖) ≤ 2 * (N : ℝ) * (4 * (P k).h * 1) := by gcongr
    _ = 8 * ((N : ℝ) * (P k).h) := by ring
    _ ≤ 8 * H := by linarith

omit [Countable B₀] in
/-- **The polar constants of Qiu's blocks are at most the chart constant, uniformly in the
height** (`hM2`, `hM4` of `eq_one_law` with `a k = 1`): for `r ≤ 4`, `h_k ≥ c_s e^{-μ Y_k}` and
`N_k h_k ≤ H`,
`polarConst d (chainBox (A₁+1) N_k) r (h_k⁻² Bρf) ≤ C (c_s e^{-μ Y_k})^{-2}` with the constant
`C = polarConst d (A₁ + 1 + ⌈8H⌉₊) 4 Bρf + 1`, independent of `k`. -/
theorem polarConst_qiuTower_le {μ cs H Bρf : ℝ} {Y₀ : ℕ → ℝ} {N : ℕ → ℕ} {A₁ r : ℕ}
    (hcs : 0 < cs) (hBρf : 0 ≤ Bρf) (hr : r ≤ 4) (k : ℕ)
    (hh : cs * Real.exp (-(μ * Y₀ k)) ≤ (P k).h) (hNh : (N k : ℝ) * (P k).h ≤ H) :
    polarConst d ((qiuTowerData base₀ P E v hv k).chainBox (A₁ + 1) (N k)) r
        (((P k).h ^ 2)⁻¹ * Bρf) ≤
      (polarConst d (A₁ + 1 + ⌈8 * H⌉₊) 4 Bρf + 1) *
        (cs * Real.exp (-(μ * Y₀ k))) ^ (-2 : ℤ) * 1 := by
  set x := cs * Real.exp (-(μ * Y₀ k)) with hx
  have hx0 : 0 < x := by positivity
  have hP0 := polarConst_nonneg d (A₁ + 1 + ⌈8 * H⌉₊) 4 hBρf
  rw [polarConst_mul, mul_one, zpow_neg, zpow_two]
  have h1 : ((P k).h ^ 2)⁻¹ ≤ (x * x)⁻¹ := by
    rw [sq]; exact inv_anti₀ (by positivity) (mul_le_mul hh hh hx0.le (hx0.le.trans hh))
  have h2 : polarConst d ((qiuTowerData base₀ P E v hv k).chainBox (A₁ + 1) (N k)) r Bρf ≤
      polarConst d (A₁ + 1 + ⌈8 * H⌉₊) 4 Bρf + 1 :=
    (polarConst_mono hBρf (chainBox_qiuTower_le base₀ P E v hv k _ _ hNh) hr).trans
      (by linarith)
  have h3 := polarConst_nonneg d ((qiuTowerData base₀ P E v hv k).chainBox (A₁ + 1) (N k)) r
    hBρf
  calc ((P k).h ^ 2)⁻¹ *
        polarConst d ((qiuTowerData base₀ P E v hv k).chainBox (A₁ + 1) (N k)) r Bρf
      ≤ (x * x)⁻¹ * (polarConst d (A₁ + 1 + ⌈8 * H⌉₊) 4 Bρf + 1) :=
        mul_le_mul h1 h2 h3 (by positivity)
    _ = _ := by ring

end Polar

/-! ## Eq. `(one)` for Qiu's blocks -/

section EqOne

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d} [hd' : Fact (2 < d)]

/-- **Eq. `(one)` on the 3D Ising limit law for Qiu's blocks** (`eq_one_law` with
`D α k = qiuTowerData … k` for every frame `α`, one base `qiuTowerBase base₀ P E`, one mirror
`c`). Discharged here: `hA₀`, `hB0`, `hAr`, `hAs`, `hBr`, `hBs` (box `A₁ + 1`, sup bound
`h_k⁻² Bρf`), `hM2`, `hM4` (`polarConst_qiuTower_le`, chart constant
`C = polarConst d (A₁ + 1 + ⌈8H⌉₊) 4 Bρf + 1`, `a k = 1`) and `hlog` (`log 1 = 0`). The profile
conditions `hh` (`h_k ≥ c_s e^{-μ Y_k}`) and `hNh` (`N_k h_k ≤ H`) can be met together with `hN`
(`exists_qiuHeights`, `natCeil_mul_le`). Open: `Wm`, `Wp`, `hm`, `hp`, `hrep`, `hdata`. The
conclusion is verbatim that of `eq_one_of_truncations`. -/
theorem eq_one_qiu [MomentScales d]
    {Q : ℝ → ℂ} {μc a₀ K₀ : ℝ} (hμ : 0 < μc) (ha₀ : π / 8 < a₀) (ha₀μ : a₀ ≤ π / (2 * μc))
    (hK : 1 ≤ K₀ * Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN : ∀ k, K₀ * Real.exp (μc * Y₀ k) ≤ N k) (hN1 : ∀ k, 1 ≤ N k)
    {cs : ℝ} (hcs : 0 < cs) {Cm C₀ C₁ : ℝ} (hCm : 0 < Cm) (hC₁ : 0 ≤ C₁)
    (base₀ : B₀ → SuppBase d) (P : ℕ → QiuProfile d) (E : QiuNormal c) (v : ℕ → Fin d → ℚ)
    (hv : ∀ k, realVec (v k) = (4 * (P k).h) • E.e)
    {A₁ : ℕ} (hA₁ : ∀ k, (P k).A ≤ A₁) {Bρf : ℝ} (hBρf0 : 0 ≤ Bρf)
    (hBρf : ∀ k, (P k).Bρ * (P k).Bf ≤ Bρf)
    (hh : ∀ k, cs * Real.exp (-(μc * Y₀ k)) ≤ (P k).h)
    {H : ℝ} (hNh : ∀ k, (N k : ℝ) * (P k).h ≤ H)
    (Wm Wp : ℝ → ℕ → ℤ × ℤ → ℂ → lawE (suppRefl (sumBase (qiuTowerBase base₀ P E)) c))
    (hm : ∀ α k i, DiffContOnCl ℂ (Wm α k i) (rect (π / (2 * μc)) (Y₀ k)) ∧
      ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k → ‖Wm α k i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ α k i, DiffContOnCl ℂ (Wp α k i) (rect (π / (2 * μc)) (Y₀ k)) ∧
      ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k → ‖Wp α k i z‖ ≤ C₀ * fourierWeight i)
    (hrep : ∀ α k q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ∃ W : OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase base₀ P E)) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase base₀ P E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase base₀ P E))) c.real) hd'.out),
        (W : lawE (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)) = Wp α k q x ∧
        MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀ P E))) hd'.out :
            Measure (ℕ → ℝ)) ∧
        eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀ P E))) hd'.out :
            Measure (ℕ → ℝ)) ≤
          ENNReal.ofReal (C₁ * fourierWeight q))
    (hdata : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
      ∃ (A C' : ℤ × ℤ → OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase base₀ P E)) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase base₀ P E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase base₀ P E))) c.real) hd'.out))
        (Cm' C₁' : ℝ), 0 ≤ Cm' ∧ 0 ≤ C₁' ∧
        (∀ p, (A p : lawE (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)) = Wm α k p x) ∧
        (∀ q, (C' q : lawE (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)) = Wp α k q x) ∧
        (∀ p, eLpNorm ((A p).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀ P E))) hd'.out :
            Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (Cm' * fourierWeight p)) ∧
        (∀ q, eLpNorm ((C' q).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀ P E))) hd'.out :
            Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (C₁' * fourierWeight q)) ∧
        SepBlockIdentity (suppRefl (sumBase (qiuTowerBase base₀ P E)) c) Q α x
          (qiuTowerData base₀ P E v hv k).toContBlocks A C') :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μc + ε k) * (Y₀ k - 2)) := by
  have hC : 0 < polarConst d (A₁ + 1 + ⌈8 * H⌉₊) 4 Bρf + 1 := by
    have := polarConst_nonneg d (A₁ + 1 + ⌈8 * H⌉₊) 4 hBρf0; linarith
  have hBd0 : ∀ k, 0 ≤ ((P k).h ^ 2)⁻¹ * Bρf := fun k => by
    have := (P k).h_pos; positivity
  have hlog : Tendsto (fun k => Real.log ((fun _ : ℕ => (1 : ℝ)) k) / Y₀ k) atTop (𝓝 0) := by
    simp only [Real.log_one, zero_div]; exact tendsto_const_nhds
  exact eq_one_law (base := qiuTowerBase base₀ P E) (c := c) hμ ha₀ ha₀μ hK hY₀2 hY₀ hN hN1 hcs
    hC (a := fun _ => 1) (fun _ => one_pos) hlog hCm hC₁
    (fun _ k => qiuTowerData base₀ P E v hv k) (A₀ := fun k => A₁ + 1)
    (fun _ => le_add_left le_rfl) (Bd := fun k => ((P k).h ^ 2)⁻¹ * Bρf) hBd0
    (fun _ k n => Nat.add_le_add_right (hA₁ k) 1) (fun _ k n => Nat.add_le_add_right (hA₁ k) 1)
    (fun _ k n z => abs_qiuTower_le base₀ P E k (hBρf k) true n z)
    (fun _ k n z => abs_qiuTower_le base₀ P E k (hBρf k) false n z)
    (fun _ k => polarConst_qiuTower_le base₀ P E v hv hcs hBρf0 (by norm_num) k (hh k) (hNh k))
    (fun _ k => polarConst_qiuTower_le base₀ P E v hv hcs hBρf0 le_rfl k (hh k) (hNh k))
    Wm Wp hm hp hrep hdata

end EqOne

/-! ## The concrete heights -/

section Heights

/-- **The chosen rational height** `h_k ∈ (c_s e^{-μ Y_k}, 2 c_s e^{-μ Y_k})` (`Classical.epsilon`;
`qiuH_spec` for `c_s > 0`). -/
noncomputable def qiuH (μ cs : ℝ) (Y₀ : ℕ → ℝ) (k : ℕ) : ℚ :=
  Classical.epsilon fun q : ℚ =>
    cs * Real.exp (-(μ * Y₀ k)) < (q : ℝ) ∧ (q : ℝ) < 2 * (cs * Real.exp (-(μ * Y₀ k)))

theorem qiuH_spec {μ cs : ℝ} (hcs : 0 < cs) (Y₀ : ℕ → ℝ) (k : ℕ) :
    cs * Real.exp (-(μ * Y₀ k)) < (qiuH μ cs Y₀ k : ℝ) ∧
      (qiuH μ cs Y₀ k : ℝ) < 2 * (cs * Real.exp (-(μ * Y₀ k))) := by
  have : 0 < cs * Real.exp (-(μ * Y₀ k)) := by positivity
  exact Classical.epsilon_spec (exists_rat_btwn (by linarith))

theorem qiuH_pos {μ cs : ℝ} (hcs : 0 < cs) (Y₀ : ℕ → ℝ) (k : ℕ) : 0 < (qiuH μ cs Y₀ k : ℝ) :=
  lt_trans (by positivity) (qiuH_spec hcs Y₀ k).1

theorem qiuH_le {μ cs : ℝ} (hμ : 0 < μ) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) {Y₀ : ℕ → ℝ}
    (hY : ∀ k, 0 ≤ Y₀ k) (k : ℕ) : (qiuH μ cs Y₀ k : ℝ) ≤ 1 / 4 := by
  have he : Real.exp (-(μ * Y₀ k)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := hY k; nlinarith
  have := (qiuH_spec (μ := μ) hcs Y₀ k).2
  nlinarith [Real.exp_pos (-(μ * Y₀ k))]

/-- **Qiu's profile at the chosen height `h_k`**: `P₀` with its scale replaced by `qiuH`. -/
noncomputable def qiuProfileAt (P₀ : QiuProfile d) {μ cs : ℝ} (hμ : 0 < μ) (hcs : 0 < cs)
    (hcs8 : cs ≤ 1 / 8) {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) (k : ℕ) : QiuProfile d :=
  { P₀ with
    h := qiuH μ cs Y₀ k
    h_pos := qiuH_pos hcs Y₀ k
    h_le := qiuH_le hμ hcs hcs8 hY k }

/-- The chain length `N_k = ⌈K₀ e^{μ Y_k}⌉₊`. -/
noncomputable def qiuN (μ K₀ : ℝ) (Y₀ : ℕ → ℝ) (k : ℕ) : ℕ := ⌈K₀ * Real.exp (μ * Y₀ k)⌉₊

/-- The rational shift `v_k = 4 h_k e₀`. -/
noncomputable def qiuShiftAt (μ cs : ℝ) (Y₀ : ℕ → ℝ) (e₀ : Fin d → ℚ) (k : ℕ) : Fin d → ℚ :=
  (4 * qiuH μ cs Y₀ k) • e₀

end Heights

/-! ## Eq. `(one)` for Qiu's blocks at the chosen heights -/

section EqOneAt

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d} [hd' : Fact (2 < d)]

/-- `K₀ > 0` follows from `hK` (`cos (μ a₀) ≥ 0` for `0 < a₀ ≤ π/(2μ)`). -/
theorem K₀_pos_of_hK {μc a₀ K₀ : ℝ} (hμ : 0 < μc) (ha₀ : π / 8 < a₀) (ha₀μ : a₀ ≤ π / (2 * μc))
    (hK : 1 ≤ K₀ * Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc)))) : 0 < K₀ := by
  have hc : 0 ≤ Real.cos (μc * a₀) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have : 0 < μc * a₀ := mul_pos hμ (lt_trans (by positivity) ha₀)
      linarith [Real.pi_pos]
    · have := mul_le_mul_of_nonneg_left ha₀μ hμ.le
      rwa [show μc * (π / (2 * μc)) = π / 2 by field_simp] at this
  have he : 0 < 1 - Real.exp (-(2 * μc)) := by
    have : Real.exp (-(2 * μc)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  by_contra h
  have : K₀ * Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hc) he.le
  linarith

/-- **Eq. `(one)` on the 3D Ising limit law for Qiu's blocks at the chosen heights**: `eq_one_qiu`
with `P k = qiuProfileAt P₀ … k` (scale `h_k = qiuH`, rational, in
`(c_s e^{-μY_k}, 2c_s e^{-μY_k})`),
`N k = qiuN = ⌈K₀ e^{μ Y_k}⌉₊` and `v k = 4 h_k e₀` for a rational normal `E.e = e₀`. Nothing is
assumed on the heights: `hN`, `hN1`, the window and `N_k h_k ≤ 2 c_s (K₀ + 1)` are proved. Open:
`Wm`, `Wp`, `hm`, `hp`, `hrep`, `hdata`. -/
theorem eq_one_qiuAt [MomentScales d]
    {Q : ℝ → ℂ} {μc a₀ K₀ : ℝ} (hμ : 0 < μc) (ha₀ : π / 8 < a₀) (ha₀μ : a₀ ≤ π / (2 * μc))
    (hK : 1 ≤ K₀ * Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    (hY : ∀ k, 0 ≤ Y₀ k) {cs : ℝ} (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) {Cm C₀ C₁ : ℝ}
    (hCm : 0 < Cm) (hC₁ : 0 ≤ C₁)
    (base₀ : B₀ → SuppBase d) (P₀ : QiuProfile d) (E : QiuNormal c) (e₀ : Fin d → ℚ)
    (he : E.e = realVec e₀)
    (Wm Wp : ℝ → ℕ → ℤ × ℤ → ℂ → lawE (suppRefl (sumBase (qiuTowerBase base₀
      (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c))
    (hm : ∀ α k i, DiffContOnCl ℂ (Wm α k i) (rect (π / (2 * μc)) (Y₀ k)) ∧
      ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k → ‖Wm α k i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ α k i, DiffContOnCl ℂ (Wp α k i) (rect (π / (2 * μc)) (Y₀ k)) ∧
      ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k → ‖Wp α k i z‖ ≤ C₀ * fourierWeight i)
    (hrep : ∀ α k q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ∃ W : OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) c.real) hd'.out),
        (W : lawE (suppRefl (sumBase (qiuTowerBase base₀
          (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)) = Wp α k q x ∧
        MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ∧
        eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ≤
          ENNReal.ofReal (C₁ * fourierWeight q))
    (hdata : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
      ∃ (A C' : ℤ × ℤ → OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) c.real) hd'.out))
        (Cm' C₁' : ℝ), 0 ≤ Cm' ∧ 0 ≤ C₁' ∧
        (∀ p, (A p : lawE (suppRefl (sumBase (qiuTowerBase base₀
          (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)) = Wm α k p x) ∧
        (∀ q, (C' q : lawE (suppRefl (sumBase (qiuTowerBase base₀
          (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)) = Wp α k q x) ∧
        (∀ p, eLpNorm ((A p).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (Cm' * fourierWeight p)) ∧
        (∀ q, eLpNorm ((C' q).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (C₁' * fourierWeight q)) ∧
        SepBlockIdentity (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c) Q α x
          (qiuTowerData base₀ (qiuProfileAt P₀ hμ hcs hcs8 hY) E
            (qiuShiftAt μc cs Y₀ e₀)
            (fun k => realVec_qiuShift E e₀ he (qiuH μc cs Y₀ k)) k).toContBlocks A C') :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μc + ε k) * (Y₀ k - 2)) := by
  have hK₀ := K₀_pos_of_hK hμ ha₀ ha₀μ hK
  have hρ0 : 0 ≤ P₀.Bρ := (abs_nonneg _).trans (P₀.ρ_bdd (0, 0))
  have hf0 : 0 ≤ P₀.Bf := (abs_nonneg _).trans (P₀.f_bdd 0)
  refine eq_one_qiu hμ ha₀ ha₀μ hK hY₀2 hY₀ (N := qiuN μc K₀ Y₀)
    (fun k => Nat.le_ceil _)
    (fun k => Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity))))
    hcs hCm hC₁ base₀ (qiuProfileAt P₀ hμ hcs hcs8 hY) E (qiuShiftAt μc cs Y₀ e₀)
    (fun k => realVec_qiuShift E e₀ he (qiuH μc cs Y₀ k)) (A₁ := P₀.A) (fun _ => le_rfl)
    (Bρf := P₀.Bρ * P₀.Bf) (mul_nonneg hρ0 hf0) (fun _ => le_rfl)
    (fun k => (qiuH_spec hcs Y₀ k).1.le) (H := 2 * cs * (K₀ + 1))
    (fun k => natCeil_mul_le hμ hcs hK₀.le (hY k) (qiuH_pos hcs Y₀ k).le
      (qiuH_spec hcs Y₀ k).2.le)
    Wm Wp hm hp hrep hdata

end EqOneAt

/-! ## A base for blocks with any countable set of labels (eq. `(two)`: height, scale, side) -/

section Fam

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d} {ι : Type*} [Countable ι]

/-- **One base for blocks with labels `ι`** (eq. `(two)`: `ι = ℕ × ℤ × Bool`, height `k`, dyadic
scale `j`, side): `base₀` together with Qiu's shifted tests of profile `P i` and normal `E i`. -/
noncomputable def qiuFamBase (base₀ : B₀ → SuppBase d) (P : ι → QiuProfile d)
    (E : ι → QiuNormal c) : B₀ ⊕ (ι × ((ℤ × ℤ) × Bool)) → SuppBase d
  | .inl b => base₀ b
  | .inr p => qiuSuppBase (P p.1) (E p.1) p.2.2 p.2.1

/-- **Qiu's blocks with label `i`** over `qiuFamBase`: width `4 h_i`, shift `v_i = 4 h_i e_i`. -/
noncomputable def qiuFamData (base₀ : B₀ → SuppBase d) (P : ι → QiuProfile d)
    (E : ι → QiuNormal c) (v : ι → Fin d → ℚ) (hv : ∀ i, realVec (v i) = (4 * (P i).h) • (E i).e)
    (i : ι) : SlabBlockData (qiuFamBase base₀ P E) c where
  re n := Sum.inr (i, (n, true))
  im n := Sum.inr (i, (n, false))
  w := 4 * (P i).h
  v := v i
  hw0 := by linarith [(P i).h_pos]
  hw := by rw [hv i, c.L_smul, (E i).L_e, mul_one]
  slab_re n z hz := qiuSupp_slab (P i) (E i) (re := true) (n := n) (z := z) hz
  slab_im n z hz := qiuSupp_slab (P i) (E i) (re := false) (n := n) (z := z) hz

variable (base₀ : B₀ → SuppBase d) (P : ι → QiuProfile d) (E : ι → QiuNormal c)
  (v : ι → Fin d → ℚ) (hv : ∀ i, realVec (v i) = (4 * (P i).h) • (E i).e)

omit [Countable B₀] [Countable ι] in
theorem qiuFamData_re_f (i : ι) (n : ℤ × ℤ) :
    (qiuFamBase base₀ P E ((qiuFamData base₀ P E v hv i).re n)).f =
      qiuShifted (P i) (E i) true n := rfl

omit [Countable B₀] [Countable ι] in
theorem qiuFamData_im_f (i : ι) (n : ℤ × ℤ) :
    (qiuFamBase base₀ P E ((qiuFamData base₀ P E v hv i).im n)).f =
      qiuShifted (P i) (E i) false n := rfl

omit [Countable B₀] [Countable ι] in
theorem qiuFamData_re_A (i : ι) (n : ℤ × ℤ) :
    (qiuFamBase base₀ P E ((qiuFamData base₀ P E v hv i).re n)).A = (P i).A + 1 := rfl

omit [Countable B₀] [Countable ι] in
theorem qiuFamData_im_A (i : ι) (n : ℤ × ℤ) :
    (qiuFamBase base₀ P E ((qiuFamData base₀ P E v hv i).im n)).A = (P i).A + 1 := rfl

omit [Countable B₀] [Countable ι] in
/-- The sup bound of every block test with label `i`. -/
theorem abs_qiuFam_le (i : ι) {Bρf : ℝ} (hBρf : (P i).Bρ * (P i).Bf ≤ Bρf) (re : Bool)
    (n : ℤ × ℤ) (z : Fin d → ℝ) :
    |(qiuFamBase base₀ P E (.inr (i, (n, re)))).f z| ≤ ((P i).h ^ 2)⁻¹ * Bρf := by
  have h := abs_qiuShifted_le (P i) (E i) re n z
  have hh : 0 ≤ ((P i).h ^ 2)⁻¹ := by have := (P i).h_pos; positivity
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hBρf hh

/-- **Every test of `suppFamily base₀` is a test of the family of `qiuFamBase`**, same box
(`hsub` of `LawL4.IsSuppDense.of_tests_subset`). -/
theorem tests_subset_qiuFam (j : ℕ) :
    ∃ j', (suppFamily (sumBase (qiuFamBase base₀ P E))).A j' = (suppFamily base₀).A j ∧
      (suppFamily (sumBase (qiuFamBase base₀ P E))).f j' = (suppFamily base₀).f j := by
  set base := qiuFamBase base₀ P E
  obtain ⟨j₁, hA₁, hf₁⟩ : ∃ j₁, (suppFamily base).A j₁ = (suppFamily base₀).A j ∧
      (suppFamily base).f j₁ = (suppFamily base₀).f j := by
    simp only [suppFamily, orbitFamily_A, orbitFamily_f]
    rcases orbitEquiv (symGroup d) B₀ j with ⟨b, g⟩ | n
    · refine ⟨(orbitEquiv (symGroup d) (B₀ ⊕ (ι × ((ℤ × ℤ) × Bool)))).symm (.inl (.inl b, g)),
        ?_, ?_⟩ <;> simp [orbitA, orbitF, base, qiuFamBase]
    · refine ⟨(orbitEquiv (symGroup d) (B₀ ⊕ (ι × ((ℤ × ℤ) × Bool)))).symm (.inr n), ?_, ?_⟩ <;>
        simp [orbitA, orbitF]
  obtain ⟨j', hA', hf'⟩ := exists_index_of_suppFamily base j₁
  exact ⟨j', hA'.trans hA₁, hf'.trans hf₁⟩

omit [Countable B₀] [Countable ι] in
/-- The chain box of the blocks with label `i` is at most `A₀ + ⌈8 H⌉₊` when `N h_i ≤ H`. -/
theorem chainBox_qiuFam_le (i : ι) (A₀ N : ℕ) {H : ℝ} (hNh : (N : ℝ) * (P i).h ≤ H) :
    (qiuFamData base₀ P E v hv i).chainBox A₀ N ≤ A₀ + ⌈8 * H⌉₊ := by
  unfold SlabBlockData.chainBox
  refine Nat.add_le_add_left (Nat.ceil_mono ?_) _
  change 2 * (N : ℝ) * ‖realVec (v i)‖ ≤ 8 * H
  rw [hv i, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(P i).h_pos])]
  have he := (E i).norm_e
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hh := (P i).h_pos
  calc 2 * (N : ℝ) * (4 * (P i).h * ‖(E i).e‖) ≤ 2 * (N : ℝ) * (4 * (P i).h * 1) := by gcongr
    _ = 8 * ((N : ℝ) * (P i).h) := by ring
    _ ≤ 8 * H := by linarith

omit [Countable B₀] [Countable ι] in
/-- **The polar constants of the blocks with label `i` against a scale `x ≤ h_i`** (the form of
eq. `(two)`'s `costM C cs μ' Y₀ 1 j = C (hEven …)⁻¹ ^ 2 * 1` with `x = hEven …`): for `r ≤ 4` and
`N h_i ≤ H`, `polarConst d (chainBox (A₁+1) N) r (h_i⁻² Bρf) ≤ C x⁻¹ ^ 2 * 1` with
`C = polarConst d (A₁ + 1 + ⌈8H⌉₊) 4 Bρf + 1`, independent of `i`. -/
theorem polarConst_qiuFam_le {x H Bρf : ℝ} {N A₁ r : ℕ} (hx : 0 < x) (hBρf : 0 ≤ Bρf)
    (hr : r ≤ 4) (i : ι) (hxh : x ≤ (P i).h) (hNh : (N : ℝ) * (P i).h ≤ H) :
    polarConst d ((qiuFamData base₀ P E v hv i).chainBox (A₁ + 1) N) r
        (((P i).h ^ 2)⁻¹ * Bρf) ≤
      (polarConst d (A₁ + 1 + ⌈8 * H⌉₊) 4 Bρf + 1) * x⁻¹ ^ 2 * 1 := by
  have hP0 := polarConst_nonneg d (A₁ + 1 + ⌈8 * H⌉₊) 4 hBρf
  rw [polarConst_mul, mul_one, inv_pow]
  have h1 : ((P i).h ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le hxh 2)
  have h2 : polarConst d ((qiuFamData base₀ P E v hv i).chainBox (A₁ + 1) N) r Bρf ≤
      polarConst d (A₁ + 1 + ⌈8 * H⌉₊) 4 Bρf + 1 :=
    (polarConst_mono hBρf (chainBox_qiuFam_le base₀ P E v hv i _ _ hNh) hr).trans
      (by linarith)
  have h3 := polarConst_nonneg d ((qiuFamData base₀ P E v hv i).chainBox (A₁ + 1) N) r hBρf
  calc ((P i).h ^ 2)⁻¹ *
        polarConst d ((qiuFamData base₀ P E v hv i).chainBox (A₁ + 1) N) r Bρf
      ≤ (x ^ 2)⁻¹ * (polarConst d (A₁ + 1 + ⌈8 * H⌉₊) 4 Bρf + 1) :=
        mul_le_mul h1 h2 h3 (by positivity)
    _ = _ := by ring

end Fam

/-! ## Rational heights in a window `(x, 2x)` -/

/-- **A rational height in `(x, 2x)`** (`Classical.epsilon`; `qiuHw_spec` for `x > 0`). For
eq. `(two)`, `x = hEven cs μ' (Y₀ k - 2) 2^j`. -/
noncomputable def qiuHw (x : ℝ) : ℚ :=
  Classical.epsilon fun q : ℚ => x < (q : ℝ) ∧ (q : ℝ) < 2 * x

theorem qiuHw_spec {x : ℝ} (hx : 0 < x) : x < (qiuHw x : ℝ) ∧ (qiuHw x : ℝ) < 2 * x :=
  Classical.epsilon_spec (exists_rat_btwn (by linarith))

theorem qiuHw_pos {x : ℝ} (hx : 0 < x) : 0 < (qiuHw x : ℝ) := hx.trans (qiuHw_spec hx).1

theorem qiuHw_le {x : ℝ} (hx : 0 < x) (hx8 : x ≤ 1 / 8) : (qiuHw x : ℝ) ≤ 1 / 4 := by
  have := (qiuHw_spec hx).2; linarith

/-- **`N_k h ≤ 2 c_s (K₀ + 1)`** for `N_k = ⌈K₀ e^{μ Y}⌉₊` and any `h ≤ 2x` with
`x ≤ c_s e^{-μ Y}` (for eq. `(two)`, `hEven ≤ c_s e^{-μ' Y₀}` by `min_le_left`). -/
theorem natCeil_mul_le_of_window {μ cs K₀ Y x h : ℝ} (hμ : 0 < μ) (hcs : 0 < cs) (hK₀ : 0 ≤ K₀)
    (hY : 0 ≤ Y) (h0 : 0 ≤ h) (hh : h ≤ 2 * x) (hx : x ≤ cs * Real.exp (-(μ * Y))) :
    (⌈K₀ * Real.exp (μ * Y)⌉₊ : ℝ) * h ≤ 2 * cs * (K₀ + 1) :=
  natCeil_mul_le hμ hcs hK₀ hY h0 (hh.trans (by linarith))

end StatMech.Ising.Scaling.Law
