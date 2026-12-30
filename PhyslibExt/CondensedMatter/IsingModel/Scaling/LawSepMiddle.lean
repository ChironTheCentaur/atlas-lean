/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepProfile

/-!
# The middle tests of `sepBlockIdentity_of_sep` for slab block data

For any `SlabBlockData D` (in particular `qiuTowerData … k`), the middle factor of the block
identity is `X(r_n) + i X(s_n)` with `X(j)` the coordinate `ω ↦ ω j`. This file supplies the
middle inputs of `sepBlockIdentity_of_sep` (`k₂ = 1`):

* `coordL2 T j`: the coordinate `ω ↦ ω j` as an `L²` class, `coordL2_ae`;
* `D.gre n`, `D.gim n`, `D.gblk n = gre n + i • gim n`: its `g`, `gre`, `gim`; `D.gblk_eq` is
  `hg` and `D.gblk_ae` is `hgB` (`g n = blk n ∘ restr` a.e.);
* `D.abre R hR n`, `D.abim R hR n`: the `MonoApprox` (`abre`, `abim`) with tests the base tests
  `(base (D.re n)).f`, `(base (D.im n)).f` and box `R` (any `R` above all the boxes);
* for Qiu's tower: `qiuTower_A_re`/`_im` (all boxes are `A_k + 1`, uniform in `n`), and
  `qiuTower_hcb` (the `hcb` with `R = A_k + 1`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Complex Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.LawL4 StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.Law.Polar
open scoped ENNReal Real

variable {d : ℕ} [hd' : Fact (2 < d)]

/-- The coordinate `ω ↦ ω j` as an `L²` class (the monomial of the one-element list `[j]`). -/
noncomputable def coordL2 [MomentScales d] (T : TestFamily d) (j : ℕ) :
    Lp ℂ 2 (isingLaw T hd'.out : Measure (ℕ → ℝ)) :=
  (memLp_monoFun (T := T) hd'.out (fun _ : Fin 1 => j)).toLp _

theorem coordL2_ae [MomentScales d] (T : TestFamily d) (j : ℕ) :
    (coordL2 T j : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))]
      fun ω => ((ω j : ℝ) : ℂ) := by
  filter_upwards [MemLp.coeFn_toLp (memLp_monoFun (T := T) hd'.out (fun _ : Fin 1 => j))]
    with ω h
  rw [coordL2, h]
  simp [monoFun]

omit hd' in
theorem supportedIn_mono {A A' : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : SupportedIn A f) (h : A ≤ A') :
    SupportedIn A' f := fun y hy i => (hf y hy i).trans h

section Slab

variable {B : Type*} [Countable B] {base : B → SuppBase d} {c : ChartMirror d}
  (D : SlabBlockData base c)

/-- The middle real part `X(r_n)`. -/
noncomputable def _root_.StatMech.Ising.Scaling.Law.SlabBlockData.gre [MomentScales d] (n : ℤ × ℤ) :
    Lp ℂ 2 (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) :=
  coordL2 (suppFamily (sumBase base)) (D.rIdx n)

/-- The middle imaginary part `X(s_n)`. -/
noncomputable def _root_.StatMech.Ising.Scaling.Law.SlabBlockData.gim [MomentScales d] (n : ℤ × ℤ) :
    Lp ℂ 2 (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) :=
  coordL2 (suppFamily (sumBase base)) (D.sIdx n)

/-- The middle factor `X(r_n) + i X(s_n)`. -/
noncomputable def _root_.StatMech.Ising.Scaling.Law.SlabBlockData.gblk [MomentScales d]
    (n : ℤ × ℤ) :
    Lp ℂ 2 (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) :=
  D.gre n + Complex.I • D.gim n

/-- **`hg`** of `sepBlockIdentity_of_sep`. -/
theorem _root_.StatMech.Ising.Scaling.Law.SlabBlockData.gblk_eq [MomentScales d] (n : ℤ × ℤ) :
    D.gblk n = D.gre n + Complex.I • D.gim n := rfl

/-- **`hgB`** of `sepBlockIdentity_of_sep`: the middle factor is the block on the half. -/
theorem _root_.StatMech.Ising.Scaling.Law.SlabBlockData.gblk_ae [MomentScales d] (n : ℤ × ℤ) :
    (D.gblk n : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw (suppFamily (sumBase base)) hd'.out :
      Measure (ℕ → ℝ))]
      fun ω => D.toContBlocks.blk n (restr (posIdx (suppFamily (sumBase base)) c.real) ω) := by
  filter_upwards [Lp.coeFn_add (D.gre n) (Complex.I • D.gim n),
    Lp.coeFn_smul Complex.I (D.gim n), coordL2_ae (suppFamily (sumBase base)) (D.rIdx n),
    coordL2_ae (suppFamily (sumBase base)) (D.sIdx n)] with ω h1 h2 h3 h4
  rw [SlabBlockData.gblk, h1, Pi.add_apply, h2, Pi.smul_apply]
  rw [SlabBlockData.gre, SlabBlockData.gim] at *
  rw [h3, h4]
  simp [SlabBlockData.toContBlocks, restr, smul_eq_mul]

/-- A base test of the slab data as a `MonoApprox` of its own coordinate. -/
noncomputable def _root_.StatMech.Ising.Scaling.Law.SlabBlockData.monoApproxIdx [MomentScales d]
    (b : B) (R : ℕ)
    (hR : (base b).A ≤ R) :
    MonoApprox (suppFamily (sumBase base)) hd'.out id
      (coordL2 (suppFamily (sumBase base)) (SlabBlockData.idx (base := base) b))
      (fun _ : Fin 1 => (base b).f) (fun _ => R) where
  j _ _ := SlabBlockData.idx (base := base) b
  v _ := coordL2 (suppFamily (sumBase base)) (SlabBlockData.idx (base := base) b)
  hv _ := MemLp.coeFn_toLp _
  lim := tendsto_const_nhds
  supp_own _ _ := by
    simp only [id, SlabBlockData.idx_A, SlabBlockData.idx_f]
    exact (base b).supp
  supp_R _ _ := by
    simp only [id, SlabBlockData.idx_f]
    exact supportedIn_mono (base b).supp (by exact_mod_cast hR)
  Mb := Classical.choose (base b).bdd
  bound _ _ z := by
    simp only [id, SlabBlockData.idx_f]
    exact Classical.choose_spec (base b).bdd z
  unif ε hε := Eventually.of_forall fun _ _ z => by
    simp only [id, SlabBlockData.idx_f, sub_self, abs_zero]
    exact hε.le

/-- **`abre`** of `sepBlockIdentity_of_sep`: one box `R` above every real-part box. -/
noncomputable def _root_.StatMech.Ising.Scaling.Law.SlabBlockData.abre [MomentScales d] (R : ℕ)
    (hR : ∀ n, (base (D.re n)).A ≤ R) (n : ℤ × ℤ) :
    MonoApprox (suppFamily (sumBase base)) hd'.out id (D.gre n)
      (fun _ : Fin 1 => (base (D.re n)).f) (fun _ => R) :=
  SlabBlockData.monoApproxIdx (D.re n) R (hR n)

/-- **`abim`** of `sepBlockIdentity_of_sep`. -/
noncomputable def _root_.StatMech.Ising.Scaling.Law.SlabBlockData.abim [MomentScales d] (R : ℕ)
    (hR : ∀ n, (base (D.im n)).A ≤ R) (n : ℤ × ℤ) :
    MonoApprox (suppFamily (sumBase base)) hd'.out id (D.gim n)
      (fun _ : Fin 1 => (base (D.im n)).f) (fun _ => R) :=
  SlabBlockData.monoApproxIdx (D.im n) R (hR n)

end Slab

/-! ## Qiu's tower -/

section Tower

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d} (base₀ : B₀ → SuppBase d)
  (P : ℕ → QiuProfile d) (E : QiuNormal c) (v : ℕ → Fin d → ℚ)
  (hv : ∀ k, realVec (v k) = (4 * (P k).h) • E.e)

omit [Countable B₀] hd' in
/-- Every real-part box of Qiu's blocks at height `k` is `A_k + 1`. -/
theorem qiuTower_A_re (k : ℕ) (n : ℤ × ℤ) :
    (qiuTowerBase base₀ P E ((qiuTowerData base₀ P E v hv k).re n)).A = (P k).A + 1 := rfl

omit [Countable B₀] hd' in
theorem qiuTower_A_im (k : ℕ) (n : ℤ × ℤ) :
    (qiuTowerBase base₀ P E ((qiuTowerData base₀ P E v hv k).im n)).A = (P k).A + 1 := rfl

omit [Countable B₀] hd' in
/-- **`hcb`** of `sepBlockIdentity_of_sep` for Qiu's middle tests, `R = A_k + 1`. -/
theorem qiuTower_hcb (k : ℕ) (n : ℤ × ℤ) (i : Fin 1) :
    SupportedIn (((P k).A + 1 : ℕ) : ℝ) ((fun _ : Fin 1 => qiuShifted (P k) E true n) i) ∧
      SupportedIn (((P k).A + 1 : ℕ) : ℝ) ((fun _ : Fin 1 => qiuShifted (P k) E false n) i) :=
  ⟨qiuSupp_box (P k) E, qiuSupp_box (P k) E⟩

end Tower

end StatMech.Ising.Scaling.Law.SepBlock
