/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularFinal
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqTwo
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuTower
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepPair
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenFrame

/-!
# Eq. `(two)` for the 3D Ising limit from the strip vectors, one mirror per frame

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`. `LawEqTwo.eq_two_law` treats every frame `α ∈ (π/4)ℤ` with one chart mirror,
while the frame condition `R_{α+x} e = cos x n + sin x m` makes the mirror normal equal to `R_α e`.
Here the coordinate mirror `x_i = 0` serves `α = 0`, the diagonal mirror `x_i = x_j` serves
`α = -π/4`, each on its own reflection space, and the period `π/2` of `Q_g` gives the other frames
(`TruncatedEvenFrame.eq_two_of_hasEvenChart`).

* `EvenScales`: heights, rate and the constant `c_*` shared by the two frames; `EvenScales.t` is a
  rational number in `(h, 2h)` for `h = hEven` of eq. `(heven)`, and `EvenScales.h M` the slab
  scale at the mirror of `M`;
* `evenBase`, `evenL`, `evenR`: Qiu's blocks of all heights, dyadic scales and sides over one
  countable base; the family is supported-dense (`isSuppDense_evenBase`);
* `polarConst_evenRaw_le`, `eLpNorm_signed_le`, `evenK₄_le`: **the cost bounds and the `L⁴`
  bounds of the blocks**, which are inputs of `eq_two_law`, proved;
* `IsStripInput`: the outer vectors of one side on the strip: Fourier decay in the offset
  (`CoeffDecay`), `L⁴` representatives on the real axis (`RealL4`), and the value of the vector at
  real angles;
* `hasEvenChart_of_strip`: **the chart of eq. `(two)` at one frame from the strip vectors**;
* `eqTwo_of_strip`: **eq. `(two)` for `Q_g`** from the strip vectors at the two mirrors, in the form
  of the field `eqTwo` of `AngularInduction.PinnedOpen`;
* `eqTwo_of_strip_pinned`: the same with the angles, the heights and `μ = 6/5` chosen;
* `eqTwo_all_of_strip`: the field `eqTwo` of `AngularInduction.PinnedEq` when the strip vectors
  exist for every configuration, given rotation invariance at the lower order.

The outer tests of the configurations are assumed smooth. The lower-order rotation invariance is
only handed on to the strip vectors; nothing else here uses rotation invariance.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology Set Function
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.TruncatedEvenLawReal
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.KernelWiring StatMech.Ising.Scaling.OffsetDerivsMove
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.TorusInversion StatMech.Ising.Scaling.BlockCost
open StatMech.Ising.Scaling.KernelSum StatMech.Ising.Scaling.TorusFourierDecay
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.DyadicGaussianSum
open StatMech.Ising.Scaling.TruncatedEvenFrame StatMech.Ising.Scaling.TruncatedEvenLawPolar
open scoped ContDiff Real

/-! ## The scales -/

/-- **The scales shared by the two frames**: heights `Y₀ k`, rate `μ`, constant `c_*`. -/
structure EvenScales where
  /-- The constant `c_*` of eq. `(heven)`. -/
  cs : ℝ
  /-- The rate. -/
  μ : ℝ
  /-- The heights. -/
  Y₀ : ℕ → ℝ
  cs_pos : 0 < cs
  cs_le : cs ≤ 1 / 8
  one_le_μ : 1 ≤ μ
  two_le : ∀ k, 2 ≤ Y₀ k

namespace EvenScales

variable (G : EvenScales)

/-- `h = c_* min(e^{-μ Y₀}, 2^j e^{-2 Y₀})`, eq. `(heven)`. -/
noncomputable def x (k : ℕ) (j : ℤ) : ℝ := hEven G.cs G.μ (G.Y₀ k - 2) ((2 : ℝ) ^ j)

theorem x_pos (k : ℕ) (j : ℤ) : 0 < G.x k j := hEven_pos G.cs_pos (zpow_pos two_pos j)

theorem x_le_exp (k : ℕ) (j : ℤ) : G.x k j ≤ G.cs * Real.exp (-(G.μ * G.Y₀ k)) := by
  unfold x hEven
  rw [sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) G.cs_pos.le

theorem x_le_scale (k : ℕ) (j : ℤ) :
    G.x k j ≤ G.cs * ((2 : ℝ) ^ j * Real.exp (-(2 * G.Y₀ k))) := by
  unfold x hEven
  rw [sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) G.cs_pos.le

theorem x_le (k : ℕ) (j : ℤ) : G.x k j ≤ G.cs := by
  refine (G.x_le_exp k j).trans (mul_le_of_le_one_right G.cs_pos.le (Real.exp_le_one_iff.2 ?_))
  have := mul_nonneg (zero_le_one.trans G.one_le_μ) (zero_le_two.trans (G.two_le k))
  linarith

/-- A rational number in `(h, 2h)`. -/
noncomputable def t (k : ℕ) (j : ℤ) : ℚ := qiuHw (G.x k j)

theorem t_pos (k : ℕ) (j : ℤ) : 0 < (G.t k j : ℝ) := qiuHw_pos (G.x_pos k j)

theorem x_le_t (k : ℕ) (j : ℤ) : G.x k j ≤ G.t k j := (qiuHw_spec (G.x_pos k j)).1.le

theorem t_le (k : ℕ) (j : ℤ) : (G.t k j : ℝ) ≤ 2 * G.x k j := (qiuHw_spec (G.x_pos k j)).2.le

section Frame

variable {c : ChartMirror 3} {i j : Fin 3} {hij : i ≠ j} {Fr : ShiftFrame c.real}
  (M : MirrorFrame c hij Fr)

/-- The slab scale at the mirror of `M`: `κ h = t`. -/
noncomputable def h (k : ℕ) (j : ℤ) : ℝ := G.t k j / M.κ

theorem κ_mul_h (k : ℕ) (j : ℤ) : M.κ * G.h M k j = G.t k j := mul_div_cancel₀ _ M.κ_pos.ne'

theorem h_pos (k : ℕ) (j : ℤ) : 0 < G.h M k j := div_pos (G.t_pos k j) M.κ_pos

theorem κh_pos (k : ℕ) (j : ℤ) : 0 < M.κ * G.h M k j := by rw [G.κ_mul_h]; exact G.t_pos k j

theorem κh_le (k : ℕ) (j : ℤ) : M.κ * G.h M k j ≤ 1 / 4 := by
  rw [G.κ_mul_h]; exact qiuHw_le (G.x_pos k j) ((G.x_le k j).trans G.cs_le)

/-- `h` is small against a constant when `c_*` is. -/
theorem h_le {s : ℝ} (hs : 2 * G.cs ≤ M.κ * s) (k : ℕ) (j : ℤ) : G.h M k j ≤ s := by
  rw [h, div_le_iff₀ M.κ_pos]
  linarith [G.t_le k j, G.x_le k j]

/-- `h` is small against the dyadic scale at the height `Y₀` when `c_*` is small. -/
theorem h_le_scale {s : ℝ} (hs : 64 * G.cs ≤ M.κ * s) (k : ℕ) (j : ℤ) :
    32 * G.h M k j ≤ s * Real.exp (-(2 * (G.Y₀ k - 1))) * (2 : ℝ) ^ j := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  have he : Real.exp (-(2 * G.Y₀ k)) ≤ Real.exp (-(2 * (G.Y₀ k - 1))) :=
    Real.exp_le_exp.2 (by linarith)
  have hs0 : 0 < s := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos M.κ_pos.le (not_lt.1 hcon)
    linarith [G.cs_pos]
  have h1 : 32 * (G.t k j : ℝ) ≤ M.κ * s * ((2 : ℝ) ^ j * Real.exp (-(2 * G.Y₀ k))) := by
    have h3 := mul_le_mul_of_nonneg_right hs
      (mul_pos h2 (Real.exp_pos (-(2 * G.Y₀ k)))).le
    linarith [G.t_le k j, G.x_le_scale k j]
  have h4 : 32 * G.h M k j ≤ s * ((2 : ℝ) ^ j * Real.exp (-(2 * G.Y₀ k))) := by
    rw [h, mul_div_assoc', div_le_iff₀ M.κ_pos]
    linarith
  refine h4.trans ?_
  rw [mul_assoc, mul_comm (Real.exp _)]
  gcongr

end Frame

end EvenScales

/-! ## The blocks of all heights, scales and sides -/

section Blocks

variable {n : ℕ} {i j : Fin 3} {c : ChartMirror 3} {hij : i ≠ j} {Fr : ShiftFrame c.real}
  (M : MirrorFrame c hij Fr) (cfg : TwoConfig 3 n i j) {r : ℝ} (hr : r < 1) (P : PlanarDensity r)
  (G : EvenScales)

/-- The block data of a side: `true` is the right side. -/
noncomputable def sideOf : Bool → SideData 3
  | true => M.right cfg hr P
  | false => M.left cfg hr P

/-- The profiles of Qiu's blocks: height `k`, dyadic scale `2^j`, side. -/
noncomputable def evenProfile (a : ℕ × ℤ × Bool) : QiuProfile 3 :=
  (sideOf M cfg hr P a.2.2).profile (G.κh_pos M a.1 a.2.1) (G.κh_le M a.1 a.2.1)

/-- The rational slab shifts. -/
noncomputable def evenShift (a : ℕ × ℤ × Bool) : Fin 3 → ℚ := (4 * G.t a.1 a.2.1) • M.w

theorem realVec_evenShift (a : ℕ × ℤ × Bool) :
    realVec (evenShift M G a) = (4 * (evenProfile M cfg hr P G a).h) • M.E.e :=
  M.realVec_shift (G.κ_mul_h M a.1 a.2.1)

/-- **One countable base for the blocks of all heights, scales and sides** at one mirror. -/
noncomputable def evenBase : SuppPolyData 3 ⊕ ((ℕ × ℤ × Bool) × ((ℤ × ℤ) × Bool)) → SuppBase 3 :=
  qiuFamBase suppPolyBase (evenProfile M cfg hr P G) fun _ => M.E

theorem isSuppDense_evenBase :
    IsSuppDense (suppFamily (sumBase (evenBase M cfg hr P G))) c.real :=
  (isSuppDense_suppPoly c).of_tests_subset
    (tests_subset_qiuFam suppPolyBase (evenProfile M cfg hr P G) fun _ => M.E)

/-- The blocks with label `a` before the sign. -/
noncomputable def evenRaw (a : ℕ × ℤ × Bool) : SlabBlockData (evenBase M cfg hr P G) c :=
  qiuFamData suppPolyBase (evenProfile M cfg hr P G) (fun _ => M.E) (evenShift M G)
    (realVec_evenShift M cfg hr P G) a

/-- The blocks of the left side. -/
noncomputable def evenL (k : ℕ) (j : ℤ) : SlabBlockData (evenBase M cfg hr P G) c :=
  (evenRaw M cfg hr P G (k, j, false)).signed (-1)

/-- The blocks of the right side. -/
noncomputable def evenR (k : ℕ) (j : ℤ) : SlabBlockData (evenBase M cfg hr P G) c :=
  (evenRaw M cfg hr P G (k, j, true)).signed 1

theorem isQiuBlock_evenL (k : ℕ) (j : ℤ) :
    IsQiuBlock M (M.left cfg hr P) (-1) (G.h M k j) (evenL M cfg hr P G k j) :=
  isQiuBlock_qiuFamData M (M.left cfg hr P) (-1) (G.κh_pos M k j) (G.κh_le M k j) suppPolyBase
    (evenProfile M cfg hr P G) (evenShift M G) (realVec_evenShift M cfg hr P G)
    (a := (k, j, false)) rfl

theorem isQiuBlock_evenR (k : ℕ) (j : ℤ) :
    IsQiuBlock M (M.right cfg hr P) 1 (G.h M k j) (evenR M cfg hr P G k j) :=
  isQiuBlock_qiuFamData M (M.right cfg hr P) 1 (G.κh_pos M k j) (G.κh_le M k j) suppPolyBase
    (evenProfile M cfg hr P G) (evenShift M G) (realVec_evenShift M cfg hr P G)
    (a := (k, j, true)) rfl

/-- The box of the blocks, the same for all heights and scales. -/
noncomputable def evenA : ℕ := max (M.left cfg hr P).exists_F_box.choose
  (M.right cfg hr P).exists_F_box.choose

/-- The sup bound of the blocks before the normalisation `h⁻²`. -/
noncomputable def evenBd : ℝ :=
  max ((M.left cfg hr P).exists_ρ₀_bdd.choose * (M.left cfg hr P).exists_F_bdd.choose)
    ((M.right cfg hr P).exists_ρ₀_bdd.choose * (M.right cfg hr P).exists_F_bdd.choose)

theorem evenBd_nonneg : 0 ≤ evenBd M cfg hr P :=
  (mul_nonneg ((abs_nonneg _).trans ((M.left cfg hr P).exists_ρ₀_bdd.choose_spec (0, 0)))
    ((abs_nonneg _).trans ((M.left cfg hr P).exists_F_bdd.choose_spec 0))).trans (le_max_left _ _)

theorem evenProfile_A_le (a : ℕ × ℤ × Bool) :
    (evenProfile M cfg hr P G a).A ≤ evenA M cfg hr P := by
  obtain ⟨k, j, _ | _⟩ := a
  exacts [le_max_left _ _, le_max_right _ _]

theorem evenProfile_B_le (a : ℕ × ℤ × Bool) :
    (evenProfile M cfg hr P G a).Bρ * (evenProfile M cfg hr P G a).Bf ≤ evenBd M cfg hr P := by
  obtain ⟨k, j, _ | _⟩ := a
  exacts [le_max_left _ _, le_max_right _ _]

/-- The sup bound at height `k` and scale `2^j`. -/
noncomputable def evenSup (k : ℕ) (j : ℤ) : ℝ := ((G.t k j : ℝ) ^ 2)⁻¹ * evenBd M cfg hr P

theorem evenSup_nonneg (k : ℕ) (j : ℤ) : 0 ≤ evenSup M cfg hr P G k j :=
  mul_nonneg (by positivity) (evenBd_nonneg M cfg hr P)

theorem abs_evenBase_le (a : ℕ × ℤ × Bool) (b : Bool) (m : ℤ × ℤ) (z : Fin 3 → ℝ) :
    |(evenBase M cfg hr P G (.inr (a, (m, b)))).f z| ≤ evenSup M cfg hr P G a.1 a.2.1 := by
  have h := abs_qiuFam_le suppPolyBase (evenProfile M cfg hr P G) (fun _ => M.E) a
    (evenProfile_B_le M cfg hr P G a) b m z
  have e : (evenProfile M cfg hr P G a).h = G.t a.1 a.2.1 := G.κ_mul_h M a.1 a.2.1
  rwa [e] at h

/-- The chart constant of the blocks. -/
noncomputable def evenC (H : ℝ) : ℝ :=
  polarConst 3 (evenA M cfg hr P + 1 + ⌈8 * H⌉₊) 4 (evenBd M cfg hr P) + 1

theorem evenC_pos (H : ℝ) : 0 < evenC M cfg hr P H := by
  have := polarConst_nonneg 3 (evenA M cfg hr P + 1 + ⌈8 * H⌉₊) 4 (evenBd_nonneg M cfg hr P)
  unfold evenC; linarith

/-- **The cost bound of the blocks** (`hcm`, `hcp` of `eq_two_law`), for `N ≥ K₀ e^{μ Y₀}` rounded
up. -/
theorem polarConst_evenRaw_le {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (a : ℕ × ℤ × Bool) :
    polarConst 3 ((evenRaw M cfg hr P G a).chainBox (evenA M cfg hr P + 1) (qiuN G.μ K₀ G.Y₀ a.1)) 4
      (evenSup M cfg hr P G a.1 a.2.1) ≤
      costM (evenC M cfg hr P (2 * G.cs * (K₀ + 1))) G.cs G.μ (G.Y₀ a.1) 1 a.2.1 := by
  have e : (evenProfile M cfg hr P G a).h = G.t a.1 a.2.1 := G.κ_mul_h M a.1 a.2.1
  have h := polarConst_qiuFam_le (d := 3) suppPolyBase (evenProfile M cfg hr P G) (fun _ => M.E)
    (evenShift M G) (realVec_evenShift M cfg hr P G) (H := 2 * G.cs * (K₀ + 1))
    (N := qiuN G.μ K₀ G.Y₀ a.1) (A₁ := evenA M cfg hr P) (r := 4) (G.x_pos a.1 a.2.1)
    (evenBd_nonneg M cfg hr P) le_rfl a (by rw [e]; exact G.x_le_t _ _) (by
      rw [e]
      exact natCeil_mul_le_of_window (zero_lt_one.trans_le G.one_le_μ) G.cs_pos hK₀
        (zero_le_two.trans (G.two_le _)) (G.t_pos _ _).le (G.t_le _ _) (G.x_le_exp _ _))
  rw [e] at h
  exact h

/-- The `L⁴` constant of the blocks. -/
noncomputable def evenK₄ (k : ℕ) (j : ℤ) : ℝ :=
  polarConst 3 (evenA M cfg hr P + 1) 4 (evenSup M cfg hr P G k j) + 1

theorem evenK₄_pos (k : ℕ) (j : ℤ) : 0 < evenK₄ M cfg hr P G k j := by
  have := polarConst_nonneg 3 (evenA M cfg hr P + 1) 4 (evenSup_nonneg M cfg hr P G k j)
  unfold evenK₄; linarith

/-- **The `L⁴` constants grow like `h⁻²`** (`hK₄h` of `eq_two_law`, `p = 2`). -/
theorem evenK₄_le (k : ℕ) (j : ℤ) : evenK₄ M cfg hr P G k j ≤
    (polarConst 3 (evenA M cfg hr P + 1) 4 (evenBd M cfg hr P) + G.cs ^ 2) *
      (hEven G.cs G.μ (G.Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 2 := by
  change _ ≤ _ * (G.x k j)⁻¹ ^ 2
  have hx := G.x_pos k j
  have hP := polarConst_nonneg 3 (evenA M cfg hr P + 1) 4 (evenBd_nonneg M cfg hr P)
  have h1 : ((G.t k j : ℝ) ^ 2)⁻¹ ≤ (G.x k j)⁻¹ ^ 2 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le (G.x_le_t k j) 2)
  have h2 : 1 ≤ G.cs ^ 2 * (G.x k j)⁻¹ ^ 2 := by
    rw [← mul_pow]
    refine one_le_pow₀ ?_
    rw [← div_eq_mul_inv, one_le_div hx]
    exact G.x_le k j
  unfold evenK₄ evenSup
  rw [polarConst_mul, add_mul]
  have := mul_le_mul_of_nonneg_right h1 hP
  linarith

/-- **`LawPolarData` for the signed blocks.** -/
theorem lawPolarData_signed [MomentScales 3] (a : ℕ × ℤ × Bool) (s : ℤˣ) (N : ℕ) :
    LawPolarData (suppFamily (sumBase (evenBase M cfg hr P G))) (Fact.out : 2 < 3)
      ((evenRaw M cfg hr P G a).signed s).toTruncBlocks N
      ((evenRaw M cfg hr P G a).chainBox (evenA M cfg hr P + 1) N)
      (evenSup M cfg hr P G a.1 a.2.1) :=
  ((evenRaw M cfg hr P G a).signed s).lawPolarData (Nat.le_add_left _ _)
    (evenSup_nonneg M cfg hr P G _ _)
    (fun _ => Nat.add_le_add_right (evenProfile_A_le M cfg hr P G a) 1)
    (fun _ => Nat.add_le_add_right (evenProfile_A_le M cfg hr P G a) 1)
    (fun _ z => abs_evenBase_le M cfg hr P G a _ _ z)
    (fun _ z => abs_evenBase_le M cfg hr P G a _ _ z) N

/-- **The `L⁴` bound of the signed blocks** (`hm4`, `hp4` of `eq_two_law`). -/
theorem eLpNorm_signed_le [MomentScales 3] (a : ℕ × ℤ × Bool) (s : ℤˣ) (m : ℤ × ℤ) :
    eLpNorm (((evenRaw M cfg hr P G a).signed s).toTruncBlocks.B m) 4
      (isingLaw (suppFamily (sumBase (evenBase M cfg hr P G))) (Fact.out : 2 < 3) :
        Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (evenK₄ M cfg hr P G a.1 a.2.1) :=
  ((evenRaw M cfg hr P G a).signed s).eLpNorm_B_le_four (Nat.le_add_left _ _)
    (evenSup_nonneg M cfg hr P G _ _)
    (fun _ => Nat.add_le_add_right (evenProfile_A_le M cfg hr P G a) 1)
    (fun _ => Nat.add_le_add_right (evenProfile_A_le M cfg hr P G a) 1)
    (fun _ z => abs_evenBase_le M cfg hr P G a _ _ z)
    (fun _ z => abs_evenBase_le M cfg hr P G a _ _ z) m

end Blocks

/-! ## The strip vectors -/

section Strip

variable {n : ℕ} {i j : Fin 3} {c : ChartMirror 3} {hij : i ≠ j} {Fr : ShiftFrame c.real}
  {B : Type*} [Countable B] {base : B → SuppBase 3}

/-- **The outer vectors of one side of eq. `(two)` on the strip**, for the outer tests `g`, the
sign `s` of the normal offset and the map `τ` of the side (the reflection on the left, the identity
on the right). At every height `Y₀ k` and dyadic scale `2^j` a family `Wf k j A` of vectors, `A` the
offset, whose offset coefficients are holomorphic with Fourier decay in the offset on
`|Re z| ≤ π/(2μ)`, `|Im z| ≤ Y₀ k`, have `L⁴` representatives on the real axis, and which at the
real angles `x ∈ [b, a₀]` are the chart vectors of the rotated and moved tests. The constants do not
depend on the height and the scale. -/
structure IsStripInput [MomentScales 3] (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
    (M : MirrorFrame c hij Fr) (G : EvenScales) {r : ℝ} (X : OffsetCut r) (b a₀ : ℝ) (s : ℤˣ)
    {τ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hτ : ContDiff ℝ ∞ τ) {g : Fin n → (Fin 3 → ℝ) → ℝ}
    (hg : ∀ l, ContDiff ℝ ∞ (g l)) (R : Fin n → ℕ)
    (Wf : ℕ → ℤ → ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)) (C₀ C₁ : ℝ) : Prop where
  one_le : ∀ l, 1 ≤ R l
  box : ∀ k j', ∀ x ∈ Icc b a₀, OffsetBox c.real (fun l => rotTests i j g (M.α + x) l ∘ τ)
    ((2 * G.h M k j') • Fr.n) ((G.h M k j' * -((s : ℤ) : ℝ)) • Fr.n) (-(G.h M k j' • Fr.m)) R
  value : ∀ k j', ∀ x ∈ Icc b a₀,
    ∀ hB : OffsetBox c.real (fun l => rotTests i j g (M.α + x) l ∘ τ) ((2 * G.h M k j') • Fr.n)
      ((G.h M k j' * -((s : ℤ) : ℝ)) • Fr.n) (-(G.h M k j' • Fr.m)) R,
    ∀ A, cut2 X.q A ≠ 0 → Wf k j' A x =
      offW (suppRefl (sumBase base) c) hT (contDiff_rotTests hg hτ (M.α + x)) hB A
  C₀_pos : 0 < C₀
  decay : ∀ k j', CoeffDecay (offsetCoeff (cut2 X.q) (Wf k j')) (π / (2 * G.μ)) (G.Y₀ k) C₀
  C₁_nonneg : 0 ≤ C₁
  real4 : ∀ k j', RealL4 (offsetCoeff (cut2 X.q) (Wf k j')) (π / (2 * G.μ)) C₁

/-- **The strip vectors of one side exist**: `IsStripInput` for some boxes, vectors and
constants. -/
def HasStripInput [MomentScales 3] (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
    (M : MirrorFrame c hij Fr) (G : EvenScales) {r : ℝ} (X : OffsetCut r) (b a₀ : ℝ) (s : ℤˣ)
    {τ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hτ : ContDiff ℝ ∞ τ) {g : Fin n → (Fin 3 → ℝ) → ℝ}
    (hg : ∀ l, ContDiff ℝ ∞ (g l)) : Prop :=
  ∃ (R : Fin n → ℕ) (Wf : ℕ → ℤ → ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)) (C₀ C₁ : ℝ),
    IsStripInput hT M G X b a₀ s hτ hg R Wf C₀ C₁

end Strip

/-! ## One frame -/

section Frame

variable {n : ℕ} {i j : Fin 3} {c : ChartMirror 3} {hij : i ≠ j} {Fr : ShiftFrame c.real}

/-- The decay is monotone in the constant. -/
theorem _root_.StatMech.Ising.Scaling.BlockInputs.CoeffDecay.mono {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : ℤ × ℤ → ℂ → H} {a Y C C' : ℝ}
    (h : CoeffDecay W a Y C) (hC : C ≤ C') : CoeffDecay W a Y C' := fun q =>
  ⟨(h q).1, fun z h1 h2 => ((h q).2 z h1 h2).trans
    (mul_le_mul_of_nonneg_right hC (AngleCharts.fourierWeight_nonneg q))⟩

/-- The `L⁴` bound on the real axis is monotone in the constant. -/
theorem realL4_mono [MomentScales 3] {B : Type*} [Countable B] {base : B → SuppBase 3}
    {W : ℤ × ℤ → ℂ → lawRS (suppRefl (sumBase base) c)} {a C C' : ℝ} (h : RealL4 W a C)
    (hC : C ≤ C') : RealL4 W a C' := by
  obtain ⟨Wl, h1, h2⟩ := h
  exact ⟨Wl, h1, fun q x hx => ⟨(h2 q x hx).1, (h2 q x hx).2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hC (AngleCharts.fourierWeight_nonneg q)))⟩⟩

/-- **The chart of eq. `(two)` at one frame, from the strip vectors** (Qiu, `sec:two`, dimension 3).
The blocks are Qiu's blocks at the mirror of `M`; their cost and `L⁴` bounds, the transfer kernel,
the two-block identity and the summability of the four-index sums are proved. The constant `c_*` is
small against the separation `δ` of the configuration and the angles. -/
theorem hasEvenChart_of_strip [MomentScales 3] (M : MirrorFrame c hij Fr) (cfg : TwoConfig 3 n i j)
    (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l)) (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l))
    {S : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ} (hS : ∀ n, IsSepDensity (by norm_num : 2 < 3) n (S n))
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport cfg.fm)
      ((coordFrame hij).perp '' tsupport cfg.fp))
    {σ : ℝ} (hvar : (cfg.var : ℝ) = σ ^ 2) {r : ℝ} (hr : r < 1) (P : PlanarDensity r)
    (X : OffsetCut r) {b a₀ : ℝ} (hb : 0 < b) (hba : b < a₀) (G : EvenScales)
    (ha₀ : a₀ < π / (2 * G.μ)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ θ ρ : ℝ, 0 ≤ ρ → ∀ a b, a ≠ b → ∀ p ∈ slotSet hij cfg θ ρ a,
      ∀ q ∈ slotSet hij cfg θ ρ b, δ ≤ dist p q)
    (hcδ : 2 * G.cs ≤ M.κ * (δ / (16 * (‖Fr.n‖ + ‖Fr.m‖) + 1)))
    (hcs : 64 * G.cs ≤ M.κ * (Real.sin b * Real.cos a₀))
    {Rm Rp : Fin n → ℕ}
    {Wfm Wfp : ℕ → ℤ → ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase (evenBase M cfg hr P G)) c)}
    {Cm₀ Cp₀ Cm₁ Cp₁ : ℝ}
    (Hm : IsStripInput (isSuppDense_evenBase M cfg hr P G) M G X b a₀ (-1) M.contDiff_τ hgm Rm Wfm
      Cm₀ Cm₁)
    (Hp : IsStripInput (isSuppDense_evenBase M cfg hr P G) M G X b a₀ 1 contDiff_id hgp Rp Wfp
      Cp₀ Cp₁) :
    HasEvenChart (evenQ hij S n cfg) M.α G.μ b a₀ G.cs (1 / (8 * σ ^ 2)) G.Y₀ fun _ => 1 := by
  have hπ := Real.pi_pos
  have hμ0 : 0 < G.μ := zero_lt_one.trans_le G.one_le_μ
  have ha₀π : a₀ < π / 2 := ha₀.trans_le
    (div_le_div_of_nonneg_left hπ.le two_pos (by linarith [G.one_le_μ]))
  have hσ : σ ≠ 0 := fun h0 => cfg.var_ne (NNReal.coe_eq_zero.1 (by rw [hvar, h0]; simp))
  -- the chain length
  have hcos : 0 < Real.cos (G.μ * a₀) := by
    refine Real.cos_pos_of_mem_Ioo ⟨by nlinarith [mul_pos hμ0 (hb.trans hba)], ?_⟩
    rw [lt_div_iff₀ (by positivity)] at ha₀
    linarith
  have hexp : 0 < 1 - Real.exp (-(2 * G.μ)) := by
    have : Real.exp (-(2 * G.μ)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  set K₀ := (Real.cos (G.μ * a₀) * (1 - Real.exp (-(2 * G.μ))))⁻¹ with hK₀
  have hK₀p : 0 < K₀ := inv_pos.2 (mul_pos hcos hexp)
  have hK : 1 ≤ K₀ * Real.cos (G.μ * a₀) * (1 - Real.exp (-(2 * G.μ))) := by
    rw [mul_assoc, hK₀, inv_mul_cancel₀ (mul_pos hcos hexp).ne']
  set N := qiuN G.μ K₀ G.Y₀
  have hN1 : ∀ k, 1 ≤ N k := fun k =>
    Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))
  have hNK : ∀ k, K₀ * Real.exp (G.μ * G.Y₀ k) ≤ N k := fun k => Nat.le_ceil _
  -- the slab scales
  have hh : ∀ k j', 0 ≤ G.h M k j' := fun k j' => (G.h_pos M k j').le
  have hhR := G.h_le_scale M hcs
  have hhR' : ∀ k j', 32 * G.h M k j' ≤ Real.sin b * Real.cos a₀ * (2 : ℝ) ^ j' := fun k j' => by
    refine (hhR k j').trans (mul_le_mul_of_nonneg_right ?_ (zpow_pos two_pos j').le)
    have : 0 ≤ Real.sin b * Real.cos a₀ := mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hb.le (by linarith))
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha₀π.le⟩)
    exact mul_le_of_le_one_right this
      (Real.exp_le_one_iff.2 (by linarith [G.two_le k]))
  have hhδ : ∀ k j', 16 * G.h M k j' * (‖Fr.n‖ + ‖Fr.m‖) ≤ δ := fun k j' => by
    have h1 := G.h_le M hcδ k j'
    rw [le_div_iff₀ (by positivity)] at h1
    linarith [hh k j']
  -- the kernel
  have hT := isSuppDense_evenBase M cfg hr P G
  have hχbox : tsupport (X.ker σ) ⊆ torusBox 4 :=
    (closure_minimal (X.support_ker σ) isClosed_Icc).trans
      (Icc_subset_Icc (fun _ => by norm_num) (fun _ => by norm_num))
  have h8 : ((8 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hχ : ContDiff ℝ (8 : ℕ) (X.ker σ) := (X.contDiff_ker σ).of_le h8
  obtain ⟨Mχ, hMχ⟩ := exists_bound_iteratedFDeriv hχ
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχbox)
  obtain ⟨Mη, hMη⟩ := exists_bound_iteratedFDeriv_dyadicBumpC 8
  have hC := evenC_pos M cfg hr P (2 * G.cs * (K₀ + 1))
  have hC₁ : 0 ≤ max Cm₁ Cp₁ := Hm.C₁_nonneg.trans (le_max_left _ _)
  have hWm := fun k j' => (Hm.decay k j').mono (le_max_left _ Cp₀)
  have hWp := fun k j' => (Hp.decay k j').mono (le_max_right Cm₀ _)
  have hWm4 := fun k j' => realL4_mono (Hm.real4 k j') (le_max_left _ Cp₁)
  have hWp4 := fun k j' => realL4_mono (Hp.real4 k j') (le_max_right Cm₁ _)
  have hcm := fun k j' => polarConst_evenRaw_le M cfg hr P G hK₀p.le (k, j', false)
  have hcp := fun k j' => polarConst_evenRaw_le M cfg hr P G hK₀p.le (k, j', true)
  have hdm := fun k j' => lawPolarData_signed M cfg hr P G (k, j', false) (-1) (N k)
  have hdp := fun k j' => lawPolarData_signed M cfg hr P G (k, j', true) 1 (N k)
  have hm4 := fun k j' => eLpNorm_signed_le M cfg hr P G (k, j', false) (-1)
  have hp4 := fun k j' => eLpNorm_signed_le M cfg hr P G (k, j', true) 1
  have hA₄ : 0 ≤ polarConst 3 (evenA M cfg hr P + 1) 4 (evenBd M cfg hr P) + G.cs ^ 2 :=
    add_nonneg (polarConst_nonneg _ _ _ (evenBd_nonneg M cfg hr P)) (sq_nonneg _)
  refine hasEvenChart_of_lawPolar_sepTwo (hd := Fact.out) (l := 8) (m := cfg.mean)
    G.one_le_μ hb ha₀π (by linarith) hba ha₀.le G.cs_pos hC (lt_max_of_lt_left Hm.C₀_pos) hC₁
    (by norm_num) hK G.two_le hN1 hNK (a := fun _ => 1) (fun _ => one_pos)
    (lawPairRS (suppRefl (sumBase (evenBase M cfg hr P G)) c)) (norm_lawPairRS_le _)
    (fun k j' => (evenL M cfg hr P G k j').toTruncBlocks)
    (fun k j' => (evenR M cfg hr P G k j').toTruncBlocks)
    (fun k j' => offsetCoeff (cut2 X.q) (Wfm k j'))
    (fun k j' => offsetCoeff (cut2 X.q) (Wfp k j'))
    hWm hWp hWm4 hWp4 _ _ _ _ (evenSup_nonneg M cfg hr P G) (evenSup_nonneg M cfg hr P G) hdm hdp
    (evenK₄ M cfg hr P G) (evenK₄_pos M cfg hr P G) (fun _ => hA₄) (evenK₄_le M cfg hr P G) hm4 hp4
    hcm hcp (fun _ _ => lawP (suppRefl (sumBase (evenBase M cfg hr P G)) c) hT Fr)
    (fun _ _ => differentiableOn_lawP _ hT Fr) (fun _ _ w hw => norm_lawP_le _ hT Fr hw) hχ
    (contDiff_dyadicBumpC (n := 8)) hMχ hMη hχbox tsupport_dyadicBumpC_subset hσ (G.h M) hh hhR
    (fun _ _ => lawU (suppRefl (sumBase (evenBase M cfg hr P G)) c) hT Fr)
    (fun _ _ => norm_lawU_le _ hT Fr) (fun _ _ => continuous_lawU_apply _ hT Fr) ?_
  intro k x hx
  have hxI : x ∈ Icc b a₀ := Ioo_subset_Icc_self hx
  -- the edge data of every dyadic block
  choose Em₁ Ep₁ Em₂ Ep₂ Q using fun j' => exists_isQiuPair hT M cfg hgm hgp hr P X (hh k j')
    (isQiuBlock_evenL M cfg hr P G k j') (isQiuBlock_evenR M cfg hr P G k j') Hm.one_le Hp.one_le
    (Hm.box k j' x hxI) (Hp.box k j' x hxI) (Hm.value k j' x hxI _) (Hp.value k j' x hxI _) (σ := σ)
    (hhδ k j') (hhR' k j')
  refine twoSepIdentity_evenQ_of_blocks_sep hij (hS _).1 (SepUniform.sepUniformBound_holds S hS) cfg
    hperp hvar (hb.trans hx.1) (by linarith [hx.2]) fun j' =>
      blockFn_qiu_eq_qgProfile hT hS hperp M.τperp hσ hδ (hsep _) hb ha₀π hxI (by positivity)
        (M.frame x) (Q j') fun v hv => ?_
  have hpol : ∀ (a : ℕ × ℤ × Bool) (s : ℤˣ),
      (((evenRaw M cfg hr P G a).signed s).toTruncBlocks).Polar (N a.1)
        (costM (evenC M cfg hr P (2 * G.cs * (K₀ + 1))) G.cs G.μ (G.Y₀ a.1) 1 a.2.1) := fun a s =>
    polar_of_lawPolarData _ (hN1 _) (evenSup_nonneg M cfg hr P G _ _)
      (lawPolarData_signed M cfg hr P G a s _)
      ((polarConst_mono_r 3 _ (evenSup_nonneg M cfg hr P G _ _) (by norm_num)).trans
        (polarConst_evenRaw_le M cfg hr P G hK₀p.le a))
  exact summable_term_of_isQiuPair hT hσ (Q j') G.one_le_μ hb ha₀π (by linarith) ha₀.le hC₁ hK
    (G.two_le k) (hNK k) (hWm k j') (hWp k j') (hWm4 k j') (hWp4 k j')
    (costM_pos hC G.cs_pos one_pos j') (costM_pos hC G.cs_pos one_pos j') (hpol (k, j', false) (-1))
    (hpol (k, j', true) 1) (fun m => (hm4 k j' m).trans_lt ENNReal.ofReal_lt_top)
    (fun m => (hp4 k j' m).trans_lt ENNReal.ofReal_lt_top) (by positivity) (hhR k j') hx hv

end Frame

/-! ## The two mirrors together -/

section Two

variable {n : ℕ} {i j : Fin 3}

/-- **The strip vectors that eq. `(two)` still needs** for one configuration: both sides, at the
coordinate and at the diagonal mirror. -/
structure EvenStrips [MomentScales 3] {hij : i ≠ j} (cfg : TwoConfig 3 n i j)
    (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l)) (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l)) {r : ℝ}
    (hr : r < 1) (P : PlanarDensity r) (X : OffsetCut r) (b a₀ : ℝ) (G : EvenScales) : Prop where
  coordL : HasStripInput (isSuppDense_evenBase (mirrorCoord hij) cfg hr P G) (mirrorCoord hij) G X
    b a₀ (-1) (mirrorCoord hij).contDiff_τ hgm
  coordR : HasStripInput (isSuppDense_evenBase (mirrorCoord hij) cfg hr P G) (mirrorCoord hij) G X
    b a₀ 1 contDiff_id hgp
  diagL : HasStripInput (isSuppDense_evenBase (mirrorDiag hij) cfg hr P G) (mirrorDiag hij) G X
    b a₀ (-1) (mirrorDiag hij).contDiff_τ hgm
  diagR : HasStripInput (isSuppDense_evenBase (mirrorDiag hij) cfg hr P G) (mirrorDiag hij) G X
    b a₀ 1 contDiff_id hgp

/-- **Eq. `(two)` for `Q_g` with the coordinate and the diagonal mirror** (Qiu, `sec:two`,
dimension 3): for a configuration with smooth outer tests there is a bound for `c_*` such that at
all scales below it the strip vectors at the two mirrors give an entire extension `F` of `Q_g` with
growth `exp((4μ + o(1)) Y)` along the contours. -/
theorem eqTwo_of_strip [MomentScales 3] (hij : i ≠ j) (cfg : TwoConfig 3 n i j)
    (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l)) (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l))
    {S : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ} (hS : ∀ n, IsSepDensity (by norm_num : 2 < 3) n (S n))
    {r : ℝ} (hr : r < 1) (P : PlanarDensity r) (X : OffsetCut r) {b a₀ : ℝ} (hb : 0 < b)
    (hba : π / 4 < a₀ - b) (ha₀ : a₀ < π / 2) :
    ∃ cs₀ > 0, ∀ G : EvenScales, G.cs ≤ cs₀ → a₀ < π / (2 * G.μ) → Tendsto G.Y₀ atTop atTop →
      EvenStrips (hij := hij) cfg hgm hgp hr P X b a₀ G →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = evenQ hij S n cfg x) ∧
        ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (4 * G.μ) Y := by
  have hπ := Real.pi_pos
  have hperp : Disjoint ((coordFrame hij).perp '' tsupport cfg.fm)
      ((coordFrame hij).perp '' tsupport cfg.fp) := by
    rw [show (coordFrame hij).perp = axisPart i j from funext (coordFrame_perp hij)]
    exact cfg.f_perp
  have hvar : (cfg.var : ℝ) = √(cfg.var : ℝ) ^ 2 := (Real.sq_sqrt cfg.var.2).symm
  have hσ : √(cfg.var : ℝ) ≠ 0 := fun h0 => cfg.var_ne (NNReal.coe_eq_zero.1 (by
    rw [hvar, h0]; simp))
  obtain ⟨δ, hδ, hsep⟩ := exists_slotSet_sep hij cfg hperp
  have hsc : 0 < Real.sin b * Real.cos a₀ := mul_pos
    (Real.sin_pos_of_pos_of_lt_pi hb (by linarith))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, ha₀⟩)
  -- the smallness of `c_*` at one mirror
  have hsmall : ∀ {c : ChartMirror 3} {Fr : ShiftFrame c.real} (M : MirrorFrame c hij Fr),
      ∃ s > 0, ∀ t ≤ s, 2 * t ≤ M.κ * (δ / (16 * (‖Fr.n‖ + ‖Fr.m‖) + 1)) ∧
        64 * t ≤ M.κ * (Real.sin b * Real.cos a₀) := fun {c Fr} M => by
    have h1 : 0 < M.κ * (δ / (16 * (‖Fr.n‖ + ‖Fr.m‖) + 1)) := mul_pos M.κ_pos (by positivity)
    have h2 := mul_pos M.κ_pos hsc
    refine ⟨min (M.κ * (δ / (16 * (‖Fr.n‖ + ‖Fr.m‖) + 1)) / 2)
      (M.κ * (Real.sin b * Real.cos a₀) / 64), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
    have h3 := ht.trans (min_le_left _ _)
    have h4 := ht.trans (min_le_right _ _)
    constructor <;> linarith
  obtain ⟨s₀, hs₀, H₀⟩ := hsmall (mirrorCoord hij)
  obtain ⟨s₁, hs₁, H₁⟩ := hsmall (mirrorDiag hij)
  refine ⟨min s₀ s₁, lt_min hs₀ hs₁, fun G hG ha hY W => ?_⟩
  obtain ⟨⟨_, _, _, _, W1⟩, ⟨_, _, _, _, W2⟩, ⟨_, _, _, _, W3⟩, ⟨_, _, _, _, W4⟩⟩ := W
  obtain ⟨h1, h2⟩ := H₀ _ (hG.trans (min_le_left _ _))
  obtain ⟨h3, h4⟩ := H₁ _ (hG.trans (min_le_right _ _))
  have hba' : b < a₀ := by linarith
  obtain ⟨F, hF, hFQ, hg⟩ := eq_two_of_hasEvenChart hba G.cs_pos (by positivity) hY
    (fun _ => one_pos) (by simp only [Real.log_one, zero_div]; exact tendsto_const_nhds)
    (perEven_holds hij _ hS n cfg)
    (hasEvenChart_of_strip (mirrorCoord hij) cfg hgm hgp hS hperp hvar hr P X hb hba' G ha hδ hsep
      h1 h2 W1 W2)
    (hasEvenChart_of_strip (mirrorDiag hij) cfg hgm hgp hS hperp hvar hr P X hb hba' G ha hδ hsep
      h3 h4 W3 W4)
  exact ⟨F, hF, hFQ, G.Y₀, hY, hg⟩

/-- The scales with `μ = 6/5` and heights `k + 2`. -/
noncomputable def pinnedScales {cs : ℝ} (h0 : 0 < cs) (h8 : cs ≤ 1 / 8) : EvenScales where
  cs := cs
  μ := qiuμ
  Y₀ k := k + 2
  cs_pos := h0
  cs_le := h8
  one_le_μ := one_le_qiuμ
  two_le k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- **The field `eqTwo` of `AngularInduction.PinnedOpen` for one configuration with smooth outer
tests, from the strip vectors**: real angles `[π/24, 3π/8]`, `μ = 6/5`, heights `k + 2`, and any
small constant `c_*`. The strip vectors `EvenStrips` are the only input. -/
theorem eqTwo_of_strip_pinned [MomentScales 3] (hij : i ≠ j) (cfg : TwoConfig 3 n i j)
    (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l)) (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l)) {r : ℝ}
    (hr : r < 1) (P : PlanarDensity r) (X : OffsetCut r) :
    ∃ cs₀ > 0, ∀ {cs : ℝ} (h0 : 0 < cs) (h8 : cs ≤ 1 / 8), cs ≤ cs₀ →
      EvenStrips (hij := hij) cfg hgm hgp hr P X (π / 24) (3 * π / 8) (pinnedScales h0 h8) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = evenQ hij isingSepDensity n cfg x) ∧
        ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (4 * qiuμ) Y := by
  have hπ := Real.pi_pos
  obtain ⟨cs₀, hc, H⟩ := eqTwo_of_strip hij cfg hgm hgp isSepDensity_isingSepDensity hr P X
    (b := π / 24) (a₀ := 3 * π / 8) (by positivity) (by linarith) (by linarith)
  refine ⟨cs₀, hc, fun h0 h8 hle W => H (pinnedScales h0 h8) hle ?_ ?_ W⟩
  · change 3 * π / 8 < π / (2 * (6 / 5))
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- **The field `eqTwo` of `AngularInduction.PinnedEq` from the strip vectors**, for the
configurations with smooth outer tests. The hypothesis asks, for every such configuration and
given rotation invariance at the lower order `2m`, for one choice of the block density, the offset cutoff and arbitrarily small `c_*` at which the strip vectors exist. -/
theorem eqTwo_all_of_strip [MomentScales 3] (hij : i ≠ j)
    (W : ∀ m : ℕ, RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m) →
      ∀ (cfg : TwoConfig 3 m i j) (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l))
        (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l)),
        ∃ (r : ℝ) (hr : r < 1) (P : PlanarDensity r) (X : OffsetCut r),
        ∀ s > 0, ∃ (cs : ℝ) (h0 : 0 < cs) (h8 : cs ≤ 1 / 8), cs ≤ s ∧
          EvenStrips (hij := hij) cfg hgm hgp hr P X (π / 24) (3 * π / 8)
            (pinnedScales h0 h8)) :
    ∀ m : ℕ, RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m) →
      ∀ c : TwoConfig 3 m i j, (∀ l, ContDiff ℝ ∞ (c.gm.g l)) → (∀ l, ContDiff ℝ ∞ (c.gp.g l)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = evenQ hij isingSepDensity m c x) ∧
        ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (4 * qiuμ) Y := by
  intro m hm c hgm hgp
  obtain ⟨r, hr, P, X, H⟩ := W m hm c hgm hgp
  obtain ⟨cs₀, hc, H'⟩ := eqTwo_of_strip_pinned hij c hgm hgp hr P X
  obtain ⟨cs, h0, h8, hle, E⟩ := H cs₀ hc
  exact H' h0 h8 hle E

end Two

end StatMech.Ising.Scaling.Law.TwoSep
