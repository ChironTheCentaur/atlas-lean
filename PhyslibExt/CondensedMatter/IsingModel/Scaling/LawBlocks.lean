/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPairingHalf
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSignedSums

/-!
# Concrete slab blocks from the signed-sum family (input of S-real SR3b)

For a chart mirror `c` and the signed-sum family `T = suppFamily (sumBase base)` we build a
`ContBlocks (suppRefl (sumBase base) c)` (`LawPairingHalf.lean`) whose block at height `n` is
`B_n(ω) = X(r_n)(ω) + i X(s_n)(ω)`, the real and imaginary parts being two base tests
`re n`, `im n` supported in the open slab `{0 < L < w}` over the mirror. The index shifts are
**the same for every `n`** (SR3b's `hτ`): `σ = orbitσ g` for one rational translation `g = v`
with `w ≤ L(v)`, and `π = orbitσ (m g⁻¹ m)` (`m` the mirror), so `π θ σ = θ`.

The point of the construction is Qiu's eq.(polar) for these blocks (`polar_slabBlocks`): the
`2N` factors of `chainProd` are coordinates of tests supported in the pairwise disjoint slabs
`{ℓ h ≤ L < (ℓ+1) h}`, `h = L(v)`, so **the disjointness required by `hsum_of_sumFamily` is
proved from the slab support and `w ≤ h`, not assumed**. All `2N` tests sit in the box
`A₀ + ⌈2N ‖v‖⌉`; it stays bounded in `N` when `N ‖v‖` is.

## Main results
* `ChartMirror.L_add`, `L_tau`, `tau_add`: the chart mirrors are linear, `L ∘ τ = -L`;
* `SlabBlockData`: the block data (two slab tests per height, one translation);
* `SlabBlockData.toContBlocks`: the `ContBlocks`, with `σ`, `π` independent of `n`;
* `chainFactor_slabBlocks`: the `ℓ`-th chain factor is `X(a_ℓ) ± i X(b_ℓ)` exactly;
* `supp_chainIdx`: the `ℓ`-th factor's tests live in `{ℓ h ≤ L < (ℓ+1) h}`;
* `hsum_slabBlocks`, `polar_slabBlocks`: `polar_law`'s `hsum` and conclusion for every block;
* `exists_slabBlockData_coord`: non-vacuity, a nonzero slab test for every coordinate mirror.

Credit: Qiu, arXiv:2612.26587 (`lem:slab`, `lem:cost`, eq.(polar)).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.SlabInsertion

variable {d : ℕ}

/-! ## The chart mirrors are linear -/

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.L_add (c : ChartMirror d)
    (z w : Fin d → ℝ) : c.real.L (z + w) = c.real.L z + c.real.L w := by
  cases c with
  | coord i => simp [ChartMirror.real, coordReal]
  | diag i j hij => simp [ChartMirror.real, diagReal]; ring

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.L_neg (c : ChartMirror d)
    (z : Fin d → ℝ) : c.real.L (-z) = -c.real.L z := by
  cases c with
  | coord i => simp [ChartMirror.real, coordReal]
  | diag i j hij => simp [ChartMirror.real, diagReal]; ring

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.L_sub (c : ChartMirror d)
    (z w : Fin d → ℝ) : c.real.L (z - w) = c.real.L z - c.real.L w := by
  rw [sub_eq_add_neg, c.L_add, c.L_neg, sub_eq_add_neg]

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.L_tau (c : ChartMirror d)
    (z : Fin d → ℝ) : c.real.L (c.real.τ z) = -c.real.L z := by
  cases c with
  | coord i => simp [ChartMirror.real, coordReal]
  | diag i j hij =>
    simp [ChartMirror.real, diagReal, Function.comp_def, Equiv.swap_apply_left,
      Equiv.swap_apply_right]

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.tau_add (c : ChartMirror d)
    (z w : Fin d → ℝ) : c.real.τ (z + w) = c.real.τ z + c.real.τ w := by
  cases c with
  | coord i => funext k; simp only [ChartMirror.real, coordReal, Pi.add_apply]; ring
  | diag i j hij => funext k; simp [ChartMirror.real, diagReal]

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.tau_sub (c : ChartMirror d)
    (z w : Fin d → ℝ) : c.real.τ (z - w) = c.real.τ z - c.real.τ w := by
  have h := c.tau_add (z - w) w
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-! ## The group elements -/

section Elements

/-- The rational translation `z ↦ z + v` as an element of `symGroup`. -/
noncomputable def trG (v : Fin d → ℚ) : symGroup d :=
  ⟨transl (fun i => (v i : ℝ)), transl_mem_symGroup v⟩

/-- The mirror as an element of `symGroup`. -/
noncomputable def mirG (c : ChartMirror d) : symGroup d :=
  ⟨mirrorElt c, mirrorElt_mem_symGroup c⟩

/-- The real vector of a rational vector. -/
def realVec (v : Fin d → ℚ) : Fin d → ℝ := fun i => (v i : ℝ)

/-- The backward shift `π = m g⁻¹ m`. -/
noncomputable def backG (c : ChartMirror d) (v : Fin d → ℚ) : symGroup d :=
  mirG c * (trG v)⁻¹ * mirG c

/-- One step of the chain, `π ∘ σ`: the group element `m g⁻¹ m g`. -/
noncomputable def stepG (c : ChartMirror d) (v : Fin d → ℚ) : symGroup d :=
  backG c v * trG v

/-- The group element of the `ℓ`-th chain factor (applied to the block indices). -/
noncomputable def chainG (c : ChartMirror d) (v : Fin d → ℚ) (ℓ : ℕ) : symGroup d :=
  if ℓ % 2 = 0 then stepG c v ^ (ℓ / 2) * backG c v * mirG c else stepG c v ^ (ℓ / 2) * backG c v

theorem trG_apply (v : Fin d → ℚ) (z : Fin d → ℝ) :
    ((trG v : symGroup d) : Equiv.Perm (Fin d → ℝ)) z = z + realVec v := rfl

theorem trG_inv_apply (v : Fin d → ℚ) (z : Fin d → ℝ) :
    (((trG v)⁻¹ : symGroup d) : Equiv.Perm (Fin d → ℝ)) z = z - realVec v := by
  rw [Subgroup.coe_inv]; exact transl_inv_apply _ z

theorem mirG_apply (c : ChartMirror d) (z : Fin d → ℝ) :
    ((mirG c : symGroup d) : Equiv.Perm (Fin d → ℝ)) z = c.real.τ z := rfl

theorem mirG_mul_self (c : ChartMirror d) : mirG c * mirG c = 1 :=
  Subtype.ext (mirrorElt_mul_self c)

theorem backG_apply (c : ChartMirror d) (v : Fin d → ℚ) (z : Fin d → ℝ) :
    ((backG c v : symGroup d) : Equiv.Perm (Fin d → ℝ)) z = c.real.τ (c.real.τ z - realVec v) := by
  simp only [backG, Subgroup.coe_mul, Equiv.Perm.mul_apply, mirG_apply, trG_inv_apply]

theorem L_trG (c : ChartMirror d) (v : Fin d → ℚ) (z : Fin d → ℝ) :
    c.real.L (((trG v : symGroup d) : Equiv.Perm (Fin d → ℝ)) z) =
      c.real.L z + c.real.L (realVec v) := by
  rw [trG_apply, c.L_add]

theorem L_mirG (c : ChartMirror d) (z : Fin d → ℝ) :
    c.real.L (((mirG c : symGroup d) : Equiv.Perm (Fin d → ℝ)) z) = -c.real.L z := by
  rw [mirG_apply, c.L_tau]

theorem L_backG (c : ChartMirror d) (v : Fin d → ℚ) (z : Fin d → ℝ) :
    c.real.L (((backG c v : symGroup d) : Equiv.Perm (Fin d → ℝ)) z) =
      c.real.L z + c.real.L (realVec v) := by
  rw [backG_apply, c.L_tau, c.L_sub, c.L_tau]; ring

theorem L_stepG_pow (c : ChartMirror d) (v : Fin d → ℚ) (k : ℕ) (z : Fin d → ℝ) :
    c.real.L ((((stepG c v) ^ k : symGroup d) : Equiv.Perm (Fin d → ℝ)) z) =
      c.real.L z + 2 * k * c.real.L (realVec v) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, stepG, Subgroup.coe_mul,
      Equiv.Perm.mul_apply, L_backG, L_trG]
    push_cast; ring

/-- **The `ℓ`-th factor's group element moves the slab `{0 < L < w}` into
`{ℓ h ≤ L < (ℓ+1) h}`**, `h = L(v) ≥ w ≥ 0`. -/
theorem L_chainG_mem (c : ChartMirror d) (v : Fin d → ℚ) {w : ℝ}
    (hw : w ≤ c.real.L (realVec v)) (ℓ : ℕ) {z : Fin d → ℝ} (hz : 0 < c.real.L z ∧ c.real.L z < w) :
    ℓ * c.real.L (realVec v) ≤ c.real.L (((chainG c v ℓ : symGroup d) : Equiv.Perm (Fin d → ℝ)) z) ∧
      c.real.L (((chainG c v ℓ : symGroup d) : Equiv.Perm (Fin d → ℝ)) z) <
        (ℓ + 1) * c.real.L (realVec v) := by
  set h := c.real.L (realVec v)
  have hℓ := Nat.div_add_mod ℓ 2
  unfold chainG
  split_ifs with he
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      L_stepG_pow, L_backG, L_mirG]
    have hℓ' : (ℓ : ℝ) = 2 * ((ℓ / 2 : ℕ) : ℝ) := by
      rw [he, add_zero] at hℓ; exact_mod_cast hℓ.symm
    rw [hℓ']
    constructor <;> nlinarith [hz.1, hz.2]
  · have he1 : ℓ % 2 = 1 := by omega
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, L_stepG_pow, L_backG]
    have hℓ' : (ℓ : ℝ) = 2 * ((ℓ / 2 : ℕ) : ℝ) + 1 := by
      rw [he1] at hℓ; exact_mod_cast hℓ.symm
    rw [hℓ']
    constructor <;> nlinarith [hz.1, hz.2]

/-- `‖(a b) 0‖ ≤ ‖a 0‖ + ‖b 0‖` in `symGroup`. -/
theorem norm_mul_apply_zero_le (a b : symGroup d) :
    ‖(((a * b : symGroup d)) : Equiv.Perm (Fin d → ℝ)) 0‖ ≤
      ‖((a : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ +
        ‖((b : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ := by
  have hm : (((a * b : symGroup d)) : Equiv.Perm (Fin d → ℝ)) 0 =
      ((a : symGroup d) : Equiv.Perm (Fin d → ℝ)) (((b : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0) :=
    rfl
  have h := isNormIso_of_mem_symGroup a.2 (((b : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0) 0
  have h2 := norm_sub_norm_le
    (((a : symGroup d) : Equiv.Perm (Fin d → ℝ)) (((b : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0))
    (((a : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0)
  rw [h, sub_zero] at h2
  rw [hm]
  linarith

theorem norm_mirG_zero (c : ChartMirror d) :
    ‖((mirG c : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ = 0 := by
  rw [mirG_apply, ← mirrorElt_apply, norm_mirrorElt, norm_zero]

theorem norm_trG_zero (v : Fin d → ℚ) :
    ‖((trG v : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ = ‖realVec v‖ := by
  rw [trG_apply, zero_add]

theorem norm_trG_inv_zero (v : Fin d → ℚ) :
    ‖(((trG v)⁻¹ : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ = ‖realVec v‖ := by
  rw [trG_inv_apply, zero_sub, norm_neg]

theorem norm_backG_zero (c : ChartMirror d) (v : Fin d → ℚ) :
    ‖((backG c v : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ ≤ ‖realVec v‖ := by
  have h1 := norm_mul_apply_zero_le (mirG c * (trG v)⁻¹) (mirG c)
  have h2 := norm_mul_apply_zero_le (mirG c) (trG v)⁻¹
  rw [norm_mirG_zero] at h1 h2
  rw [norm_trG_inv_zero] at h2
  change ‖(((mirG c * (trG v)⁻¹ * mirG c : symGroup d)) : Equiv.Perm (Fin d → ℝ)) 0‖ ≤ _
  linarith

theorem norm_stepG_pow_zero (c : ChartMirror d) (v : Fin d → ℚ) (k : ℕ) :
    ‖(((stepG c v) ^ k : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ ≤ 2 * k * ‖realVec v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ‖((stepG c v : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ ≤ 2 * ‖realVec v‖ := by
      refine (norm_mul_apply_zero_le _ _).trans ?_
      rw [norm_trG_zero]; linarith [norm_backG_zero c v]
    have h3 := norm_mul_apply_zero_le (stepG c v ^ k) (stepG c v)
    rw [← pow_succ] at h3
    rw [Nat.cast_succ]
    linarith

theorem norm_chainG_zero (c : ChartMirror d) (v : Fin d → ℚ) (ℓ : ℕ) :
    ‖((chainG c v ℓ : symGroup d) : Equiv.Perm (Fin d → ℝ)) 0‖ ≤ (ℓ + 1) * ‖realVec v‖ := by
  have hv := norm_nonneg (realVec v)
  have hk : (2 * ((ℓ / 2 : ℕ) : ℝ)) ≤ ℓ := by
    have h : ((2 * (ℓ / 2) : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 2 * (ℓ / 2) ≤ ℓ)
    rwa [Nat.cast_mul, Nat.cast_two] at h
  have h1 := norm_stepG_pow_zero c v (ℓ / 2)
  have h2 := norm_backG_zero c v
  have h3 := norm_mul_apply_zero_le (stepG c v ^ (ℓ / 2)) (backG c v)
  have h4 := norm_mul_apply_zero_le (stepG c v ^ (ℓ / 2) * backG c v) (mirG c)
  rw [norm_mirG_zero] at h4
  have hk' : 2 * ((ℓ / 2 : ℕ) : ℝ) * ‖realVec v‖ ≤ ℓ * ‖realVec v‖ :=
    mul_le_mul_of_nonneg_right hk hv
  unfold chainG
  split_ifs
  · linarith
  · linarith

end Elements

/-! ## Moved indices of an orbit family -/

section Orbit

variable {B : Type*} [Countable B] (base : B → SuppBase d)

theorem orbitσ_mul_apply (g h : symGroup d) (j : ℕ) :
    orbitσ B (g * h) j = orbitσ B g (orbitσ B h j) := by
  rw [orbitσ_mul]; rfl

/-- **Translating an index costs at most `⌈‖g 0‖⌉` in the box**. -/
theorem suppFamily_A_σ_le (g : symGroup d) (j : ℕ) :
    (suppFamily base).A (orbitσ B g j) ≤
      (suppFamily base).A j + ⌈‖(g : Equiv.Perm (Fin d → ℝ)) 0‖⌉₊ := by
  simp only [suppFamily, orbitFamily_A, orbitσ, Equiv.apply_symm_apply]
  rcases orbitEquiv (symGroup d) B j with ⟨b, h⟩ | n
  · simp only [orbitAct, orbitA]
    rw [add_assoc]
    refine Nat.add_le_add_left ?_ _
    refine (Nat.ceil_mono ?_).trans (Nat.ceil_add_le _ _)
    have := norm_mul_apply_zero_le g h
    linarith
  · simp [orbitAct, orbitA]

/-- **Moved index, moved test.** -/
theorem suppFamily_f_σ_apply (g : symGroup d) (j : ℕ) (z : Fin d → ℝ) :
    (suppFamily base).f (orbitσ B g j) z =
      (suppFamily base).f j (((g : Equiv.Perm (Fin d → ℝ)))⁻¹ z) := by
  rw [suppFamily_f_σ]

end Orbit

/-! ## The block data -/

section Blocks

variable {B : Type*} [Countable B]

/-- **Slab block data** over a supported base and a chart mirror: per height `n` two base
tests `re n`, `im n` (Qiu's block `B_n = X(re n) + i X(im n)`), both supported in the open slab
`{0 < L < w}` over the mirror, and one rational translation `v` with `w ≤ L(v)`. The slab
support is a hypothesis **on the test data**; the disjointness of the chain tests is proved
from it. -/
structure SlabBlockData (base : B → SuppBase d) (c : ChartMirror d) where
  /-- The base test of the real part of the block at height `n`. -/
  re : ℤ × ℤ → B
  /-- The base test of the imaginary part of the block at height `n`. -/
  im : ℤ × ℤ → B
  /-- The slab width. -/
  w : ℝ
  /-- The translation of `σ` (the same for every `n`). -/
  v : Fin d → ℚ
  hw0 : 0 ≤ w
  hw : w ≤ c.real.L (realVec v)
  slab_re : ∀ n z, (base (re n)).f z ≠ 0 → 0 < c.real.L z ∧ c.real.L z < w
  slab_im : ∀ n z, (base (im n)).f z ≠ 0 → 0 < c.real.L z ∧ c.real.L z < w

variable {base : B → SuppBase d} {c : ChartMirror d}

namespace SlabBlockData

variable (D : SlabBlockData base c)

/-- The family `T = suppFamily (sumBase base)`. -/
noncomputable abbrev T (_D : SlabBlockData base c) : TestFamily d := suppFamily (sumBase base)

/-- The family index of a base test (`exists_index_single`). -/
noncomputable def idx (b : B) : ℕ := (exists_index_single base b).choose

theorem idx_A (b : B) : (suppFamily (sumBase base)).A (idx (base := base) b) = (base b).A :=
  (exists_index_single base b).choose_spec.1

theorem idx_f (b : B) : (suppFamily (sumBase base)).f (idx (base := base) b) = (base b).f :=
  (exists_index_single base b).choose_spec.2

/-- The index of the real part at height `n`. -/
noncomputable def rIdx (n : ℤ × ℤ) : ℕ := idx (base := base) (D.re n)

/-- The index of the imaginary part at height `n`. -/
noncomputable def sIdx (n : ℤ × ℤ) : ℕ := idx (base := base) (D.im n)

/-- The index map `σ = orbitσ g` (translation by `v`). -/
noncomputable def σB : ℕ → ℕ := orbitσ (SumIdx base) (trG D.v)

/-- The index map `π = orbitσ (m g⁻¹ m)`. -/
noncomputable def πB : ℕ → ℕ := orbitσ (SumIdx base) (backG c D.v)

/-- The index of the `ℓ`-th chain factor built from a block index `j`. -/
noncomputable def chainIdx (ℓ : ℕ) (j : ℕ) : ℕ := orbitσ (SumIdx base) (chainG c D.v ℓ) j

/-- **The tests of the chain live in disjoint slabs**: a block test moved to factor `ℓ` is
supported in `{ℓ h ≤ L < (ℓ+1) h}`. -/
theorem supp_chainIdx {b : B} (hb : ∀ z, (base b).f z ≠ 0 → 0 < c.real.L z ∧ c.real.L z < D.w)
    (ℓ : ℕ) (z : Fin d → ℝ)
    (hz : (suppFamily (sumBase base)).f (D.chainIdx ℓ (idx (base := base) b)) z ≠ 0) :
    ℓ * c.real.L (realVec D.v) ≤ c.real.L z ∧ c.real.L z < (ℓ + 1) * c.real.L (realVec D.v) := by
  rw [chainIdx, suppFamily_f_σ_apply, idx_f] at hz
  have h := L_chainG_mem c D.v D.hw ℓ (hb _ hz)
  rwa [perm_apply_inv] at h

theorem supp_r (n : ℤ × ℤ) (ℓ : ℕ) (z : Fin d → ℝ)
    (hz : (suppFamily (sumBase base)).f (D.chainIdx ℓ (D.rIdx n)) z ≠ 0) :
    ℓ * c.real.L (realVec D.v) ≤ c.real.L z ∧ c.real.L z < (ℓ + 1) * c.real.L (realVec D.v) :=
  D.supp_chainIdx (D.slab_re n) ℓ z hz

theorem supp_s (n : ℤ × ℤ) (ℓ : ℕ) (z : Fin d → ℝ)
    (hz : (suppFamily (sumBase base)).f (D.chainIdx ℓ (D.sIdx n)) z ≠ 0) :
    ℓ * c.real.L (realVec D.v) ≤ c.real.L z ∧ c.real.L z < (ℓ + 1) * c.real.L (realVec D.v) :=
  D.supp_chainIdx (D.slab_im n) ℓ z hz

/-- **Disjoint slabs give disjoint supports.** -/
theorem disjoint_of_slabs {h : ℝ} (hh : 0 ≤ h) {f : ℕ → (Fin d → ℝ) → ℝ}
    (hf : ∀ ℓ z, f ℓ z ≠ 0 → ℓ * h ≤ c.real.L z ∧ c.real.L z < (ℓ + 1) * h)
    (ℓ ℓ' : ℕ) (z : Fin d → ℝ) (hne : ℓ ≠ ℓ') (hz : f ℓ z ≠ 0) : f ℓ' z = 0 := by
  by_contra hz'
  have h1 := hf ℓ z hz
  have h2 := hf ℓ' z hz'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : ((ℓ + 1 : ℕ) : ℝ) ≤ ℓ' := by exact_mod_cast hlt
    push_cast at this; nlinarith
  · have : ((ℓ' + 1 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast hlt
    push_cast at this; nlinarith

omit [Countable B] in
theorem h_nonneg : 0 ≤ c.real.L (realVec D.v) := D.hw0.trans D.hw

/-- `σ` keeps the half-space indices. -/
theorem σB_mem {j : ℕ} (hj : j ∈ posIdx (suppFamily (sumBase base)) c.real) :
    D.σB j ∈ posIdx (suppFamily (sumBase base)) c.real := by
  intro z hz
  rw [σB, suppFamily_f_σ_apply] at hz
  have h1 := hj _ hz
  have h2 := L_trG c D.v (((trG D.v : symGroup d) : Equiv.Perm (Fin d → ℝ))⁻¹ z)
  rw [perm_apply_inv] at h2
  linarith [D.h_nonneg]

/-- `π` keeps the half-space indices. -/
theorem πB_mem {j : ℕ} (hj : j ∈ posIdx (suppFamily (sumBase base)) c.real) :
    D.πB j ∈ posIdx (suppFamily (sumBase base)) c.real := by
  intro z hz
  rw [πB, suppFamily_f_σ_apply] at hz
  have h1 := hj _ hz
  have h2 := L_backG c D.v (((backG c D.v : symGroup d) : Equiv.Perm (Fin d → ℝ))⁻¹ z)
  rw [perm_apply_inv] at h2
  linarith [D.h_nonneg]

/-- Every chain index of a block test is a half-space index. -/
theorem chainIdx_mem {b : B} (hb : ∀ z, (base b).f z ≠ 0 → 0 < c.real.L z ∧ c.real.L z < D.w)
    (ℓ : ℕ) : D.chainIdx ℓ (idx (base := base) b) ∈ posIdx (suppFamily (sumBase base)) c.real := by
  intro z hz
  have := D.supp_chainIdx hb ℓ z hz
  have h0 : (0 : ℝ) ≤ ℓ * c.real.L (realVec D.v) := mul_nonneg (Nat.cast_nonneg ℓ) D.h_nonneg
  linarith [this.1]

theorem rIdx_mem (n : ℤ × ℤ) : D.rIdx n ∈ posIdx (suppFamily (sumBase base)) c.real := by
  intro z hz
  rw [rIdx, idx_f] at hz
  exact (D.slab_re n z hz).1.le

theorem sIdx_mem (n : ℤ × ℤ) : D.sIdx n ∈ posIdx (suppFamily (sumBase base)) c.real := by
  intro z hz
  rw [sIdx, idx_f] at hz
  exact (D.slab_im n z hz).1.le

theorem θ_eq : (suppRefl (sumBase base) c).θ = orbitσ (SumIdx base) (mirG c) := rfl

/-- `π ∘ θ` is the `0`-th chain index. -/
theorem πB_θ (j : ℕ) : D.πB ((suppRefl (sumBase base) c).θ j) = D.chainIdx 0 j := by
  rw [θ_eq, πB, chainIdx, ← orbitσ_mul_apply]
  simp [chainG]

/-- **`π θ σ = θ`** (`hrel`). -/
theorem hrel (j : ℕ) :
    D.πB ((suppRefl (sumBase base) c).θ (D.σB j)) = (suppRefl (sumBase base) c).θ j := by
  rw [θ_eq, πB, σB, ← orbitσ_mul_apply, ← orbitσ_mul_apply]
  congr 1
  have hm := mirG_mul_self c
  calc backG c D.v * mirG c * trG D.v
      = mirG c * (trG D.v)⁻¹ * (mirG c * mirG c) * trG D.v := by simp only [backG]; group
    _ = mirG c := by rw [hm]; group

/-- The real-part coordinate of the half-space variables. -/
theorem continuous_coordC (j : ↥(posIdx (suppFamily (sumBase base)) c.real)) :
    Continuous fun y : ↥(posIdx (suppFamily (sumBase base)) c.real) → ℝ => ((y j : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_apply j)

variable [hd' : Fact (2 < d)]

/-- **The concrete `ContBlocks`**: `B_n = X(r_n) + i X(s_n)`, `B'_n = X(πθ r_n) - i X(πθ s_n)`,
`σ = orbitσ g`, `π = orbitσ (m g⁻¹ m)` for every `n`. -/
noncomputable def toContBlocks [MomentScales d] :
    ContBlocks (T := suppFamily (sumBase base)) (suppRefl (sumBase base) c) where
  blk n y := ((y ⟨D.rIdx n, D.rIdx_mem n⟩ : ℝ) : ℂ) +
    Complex.I * ((y ⟨D.sIdx n, D.sIdx_mem n⟩ : ℝ) : ℂ)
  blk' n y := ((y ⟨D.chainIdx 0 (D.rIdx n), D.chainIdx_mem (D.slab_re n) 0⟩ : ℝ) : ℂ) +
    Complex.I * (((-1 : ℤ) : ℂ) *
      ((y ⟨D.chainIdx 0 (D.sIdx n), D.chainIdx_mem (D.slab_im n) 0⟩ : ℝ) : ℂ))
  hblk n := (continuous_coordC _).add (continuous_const.mul (continuous_coordC _))
  hblk' n := (continuous_coordC _).add
    (continuous_const.mul (continuous_const.mul (continuous_coordC _)))
  σ _ := D.σB
  π _ := D.πB
  hσP _ _ hj := D.σB_mem hj
  hπP _ _ hj := D.πB_mem hj
  hσ _ := measurePreserving_suppσ hd'.out (sumBase base) (trG D.v)
  hπ _ := measurePreserving_suppσ hd'.out (sumBase base) (backG c D.v)
  hrel _ j := D.hrel j
  hblk_rel n x := by
    simp only [restr, lawRefl]
    rw [D.πB_θ, D.πB_θ]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

theorem toContBlocks_σ [MomentScales d] (n : ℤ × ℤ) : D.toContBlocks.σ n = D.σB := rfl

theorem toContBlocks_π [MomentScales d] (n : ℤ × ℤ) : D.toContBlocks.π n = D.πB := rfl

/-- The fixed shift of SR3b's `hτ`: `lawRefl (σ n)` does not depend on `n`. -/
theorem lawRefl_toContBlocks_σ [MomentScales d] (n n' : ℤ × ℤ) :
    lawRefl (D.toContBlocks.σ n) = lawRefl (D.toContBlocks.σ n') := rfl

/-! ## The chain factors -/

omit hd' in
theorem iterate_lawRefl (k : ℕ) :
    (lawRefl D.σB ∘ lawRefl D.πB)^[k] = lawRefl (orbitσ (SumIdx base) (stepG c D.v ^ k)) := by
  induction k with
  | zero => funext x; rw [pow_zero, orbitσ_one]; rfl
  | succ k ih =>
    rw [Function.iterate_succ', ih]
    funext x j
    simp only [Function.comp_apply, lawRefl, σB, πB, pow_succ, orbitσ_mul_apply, stepG]

/-- The block as a function on the law space. -/
noncomputable def β [MomentScales d] (n : ℤ × ℤ) : (ℕ → ℝ) → ℂ := fun x =>
  D.toContBlocks.blk n (restr (posIdx (suppFamily (sumBase base)) c.real) x)

/-- The reflected block as a function on the law space. -/
noncomputable def β' [MomentScales d] (n : ℤ × ℤ) : (ℕ → ℝ) → ℂ := fun x =>
  D.toContBlocks.blk' n (restr (posIdx (suppFamily (sumBase base)) c.real) x)

/-- The sign of the imaginary part of the `ℓ`-th factor (`-1` for reflected blocks). -/
def chainSign (ℓ : ℕ) : ℤ := if ℓ % 2 = 0 then -1 else 1

/-- **The `ℓ`-th chain factor is `X(a_ℓ) ± i X(b_ℓ)` exactly**, `a_ℓ`, `b_ℓ` the chain
indices of the block tests. -/
theorem chainFactor_slabBlocks [MomentScales d] (n : ℤ × ℤ) (ℓ : ℕ) (x : ℕ → ℝ) :
    chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ x =
      ((1 : ℤ) : ℂ) * (x (D.chainIdx ℓ (D.rIdx n)) : ℂ) +
        Complex.I * ((chainSign ℓ : ℂ) * (x (D.chainIdx ℓ (D.sIdx n)) : ℂ)) := by
  unfold chainFactor
  rw [D.iterate_lawRefl]
  split_ifs with he
  · simp only [β', toContBlocks, restr, lawRefl, chainSign, he, ite_true, chainIdx, chainG,
      ← orbitσ_mul_apply, pow_zero, one_mul, mul_assoc, Nat.zero_mod, Nat.zero_div]
    push_cast; ring_nf
  · simp only [β, toContBlocks, restr, lawRefl, chainSign, he, ite_false, chainIdx, chainG, πB,
      ← orbitσ_mul_apply, mul_assoc]
    push_cast; ring_nf

/-! ## eq.(polar) for the slab blocks -/

/-- The common box of the `2N` chain tests. -/
noncomputable def chainBox (A₀ N : ℕ) : ℕ := A₀ + ⌈2 * (N : ℝ) * ‖realVec D.v‖⌉₊

omit hd' in
theorem chainIdx_A_le {A₀ : ℕ} {b : B} (hA : (base b).A ≤ A₀) (N : ℕ) (ℓ : Fin (2 * N)) :
    (suppFamily (sumBase base)).A (D.chainIdx ℓ (idx (base := base) b)) ≤ D.chainBox A₀ N := by
  refine (suppFamily_A_σ_le (sumBase base) _ _).trans ?_
  rw [idx_A, chainBox]
  refine Nat.add_le_add hA (Nat.ceil_mono ?_)
  refine (norm_chainG_zero c D.v ℓ).trans ?_
  have : ((ℓ : ℕ) : ℝ) + 1 ≤ 2 * N := by
    have := ℓ.2; exact_mod_cast (by omega : (ℓ : ℕ) + 1 ≤ 2 * N)
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

omit hd' in
theorem chainIdx_abs_le {Bd : ℝ} {b : B} (hB : ∀ z, |(base b).f z| ≤ Bd) (ℓ : ℕ) (z : Fin d → ℝ) :
    |(suppFamily (sumBase base)).f (D.chainIdx ℓ (idx (base := base) b)) z| ≤ Bd := by
  rw [chainIdx, suppFamily_f_σ_apply, idx_f]; exact hB _

/-- **`polar_law`'s `hsum` for every slab block**: each signed sum of the `2N` chain factors is
`X(a) + i X(b)` a.e. for tests of box `chainBox A₀ N` and sup bound `Bd`. Disjointness of the
chain tests is proved (`supp_chainIdx`), not assumed. -/
theorem hsum_slabBlocks [MomentScales d] {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd) (n : ℤ × ℤ)
    (hAr : (base (D.re n)).A ≤ A₀) (hAs : (base (D.im n)).A ≤ A₀)
    (hBr : ∀ z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ z, |(base (D.im n)).f z| ≤ Bd) (N : ℕ) :
    ∀ ε : Fin (2 * N) → Bool, ∃ a b : ℕ, (suppFamily (sumBase base)).A a = D.chainBox A₀ N ∧
      (suppFamily (sumBase base)).A b = D.chainBox A₀ N ∧
      (∀ y, |(suppFamily (sumBase base)).f a y| ≤ Bd) ∧
      (∀ y, |(suppFamily (sumBase base)).f b y| ≤ Bd) ∧
      (fun x => ∑ ℓ, sgn (ε ℓ) *
          chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ x) =ᵐ[(isingLaw
            (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ))]
        fun x => (x a : ℂ) + Complex.I * x b := by
  have hsign : ∀ ℓ : Fin (2 * N), |chainSign (ℓ : ℕ)| ≤ 1 := fun ℓ => by
    unfold chainSign; split_ifs <;> simp
  exact hsum_of_sumFamily base hd'.out
    (fun ℓ : Fin (2 * N) => chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ)
    (fun ℓ => D.chainIdx ℓ (D.rIdx n)) (fun ℓ => D.chainIdx ℓ (D.sIdx n))
    (fun _ => 1) (fun ℓ => chainSign ℓ) (fun _ => by simp) hsign
    (le_add_right hA₀) hB0
    (fun ℓ => D.chainIdx_A_le hAr N ℓ) (fun ℓ => D.chainIdx_A_le hAs N ℓ)
    (fun ℓ y => D.chainIdx_abs_le hBr ℓ y) (fun ℓ y => D.chainIdx_abs_le hBs ℓ y)
    (fun ℓ ℓ' y hne hy => disjoint_of_slabs D.h_nonneg
      (f := fun k => (suppFamily (sumBase base)).f (D.chainIdx k (D.rIdx n)))
      (fun k z hz => D.supp_r n k z hz) ℓ ℓ' y (Fin.val_ne_of_ne hne) hy)
    (fun ℓ ℓ' y hne hy => disjoint_of_slabs D.h_nonneg
      (f := fun k => (suppFamily (sumBase base)).f (D.chainIdx k (D.sIdx n)))
      (fun k z hz => D.supp_s n k z hz) ℓ ℓ' y (Fin.val_ne_of_ne hne) hy)
    (fun ℓ => Eventually.of_forall fun x => D.chainFactor_slabBlocks n ℓ x)

/-- **Qiu's eq.(polar) for the slab blocks** (`hpolar` of `cost_real_of_polar`, with
`β = B.blk n ∘ restr`, which dominates the truncated block by `norm_truncBlocks_le`):
`‖chainProd‖₂ ≤ M^{2N}`, `M = polarConst d (chainBox A₀ N) 2 Bd`. -/
theorem polar_slabBlocks [MomentScales d]
    {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd) (n : ℤ × ℤ)
    (hAr : (base (D.re n)).A ≤ A₀) (hAs : (base (D.im n)).A ≤ A₀)
    (hBr : ∀ z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ z, |(base (D.im n)).f z| ≤ Bd)
    (N : ℕ) (hN : 1 ≤ N) :
    MemLp (chainProd (D.β n) (D.β' n) (lawRefl (D.toContBlocks.σ n))
        (lawRefl (D.toContBlocks.π n)) N) 2
        (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ∧
      eLpNorm (chainProd (D.β n) (D.β' n) (lawRefl (D.toContBlocks.σ n))
          (lawRefl (D.toContBlocks.π n)) N) 2
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal (polarConst d (D.chainBox A₀ N) 2 Bd ^ (2 * N)) := by
  refine polar_law (suppFamily (sumBase base)) hd'.out (D.β n) (D.β' n) _ _ N hN hB0
    (fun ℓ => ?_) (D.hsum_slabBlocks hA₀ hB0 n hAr hAs hBr hBs N)
  have : chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ = fun x =>
      ((1 : ℤ) : ℂ) * (x (D.chainIdx ℓ (D.rIdx n)) : ℂ) +
        Complex.I * ((chainSign ℓ : ℂ) * (x (D.chainIdx ℓ (D.sIdx n)) : ℂ)) :=
    funext (D.chainFactor_slabBlocks n ℓ)
  change AEStronglyMeasurable (chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ) _
  rw [this]
  exact (Continuous.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _)))
    (continuous_const.mul (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply _))))).aestronglyMeasurable

end SlabBlockData

/-! ## Non-vacuity: slab tests exist for every coordinate mirror -/

/-- The centre `½ e_i` of the tent test. -/
noncomputable def tentCentre (i : Fin d) : Fin d → ℝ := Pi.single i (1 / 2 : ℝ)

theorem abs_tentCentre_le (i k : Fin d) : |tentCentre i k| ≤ 1 / 2 := by
  by_cases hki : k = i
  · subst hki; rw [tentCentre, Pi.single_eq_same]; norm_num
  · rw [tentCentre, Pi.single_eq_of_ne hki]; norm_num

theorem tentCentre_self (i : Fin d) : tentCentre i i = 1 / 2 := by
  rw [tentCentre, Pi.single_eq_same]

/-- A tent test centred at `½ e_i`: `max 0 (¼ - ‖z - ½ e_i‖)`. -/
noncomputable def slabTentF (i : Fin d) (z : Fin d → ℝ) : ℝ := max 0 (1 / 4 - ‖z - tentCentre i‖)

theorem norm_lt_of_slabTentF_ne (i : Fin d) {z : Fin d → ℝ} (hz : slabTentF i z ≠ 0) :
    ‖z - tentCentre i‖ < 1 / 4 := by
  by_contra h
  push Not at h
  exact hz (max_eq_left (by linarith))

theorem abs_sub_lt_of_slabTentF_ne (i k : Fin d) {z : Fin d → ℝ} (hz : slabTentF i z ≠ 0) :
    |z k - tentCentre i k| < 1 / 4 := by
  have h := (norm_le_pi_norm (z - tentCentre i) k).trans_lt (norm_lt_of_slabTentF_ne i hz)
  rwa [Pi.sub_apply, Real.norm_eq_abs] at h

/-- The tent as a supported base test (box `1`). -/
noncomputable def slabTent (i : Fin d) : SuppBase d where
  A := 1
  f := slabTentF i
  one_le := le_rfl
  cont := continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  bdd := ⟨1 / 4, fun y => by
    unfold slabTentF
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [norm_nonneg (y - tentCentre i)])⟩
  supp := by
    intro y hy k
    have h1 := abs_sub_lt_of_slabTentF_ne i k hy
    have h2 := abs_tentCentre_le i k
    have h3 := abs_sub_abs_le_abs_sub (y k) (tentCentre i k)
    push_cast
    linarith

theorem slabTent_ne_zero (i : Fin d) : (slabTent i).f (tentCentre i) ≠ 0 := by
  change slabTentF i (tentCentre i) ≠ 0
  unfold slabTentF
  rw [sub_self, norm_zero, sub_zero]
  norm_num

theorem slabTent_slab (i : Fin d) (z : Fin d → ℝ) (hz : (slabTent i).f z ≠ 0) :
    0 < (ChartMirror.coord i).real.L z ∧ (ChartMirror.coord i).real.L z < 1 := by
  have hk := abs_sub_lt_of_slabTentF_ne i i hz
  rw [tentCentre_self] at hk
  change 0 < z i ∧ z i < 1
  constructor <;> linarith [abs_lt.1 hk]

/-- **Non-vacuity**: for every coordinate mirror there is `SlabBlockData` whose block tests are
the (nonzero) tent `slabTent i`, slab width `1`, translation `e_i`. -/
noncomputable def slabBlockData_coord (i : Fin d) :
    SlabBlockData (fun _ : Unit => slabTent i) (ChartMirror.coord i) where
  re _ := ()
  im _ := ()
  w := 1
  v := Pi.single i 1
  hw0 := zero_le_one
  hw := by simp [ChartMirror.real, coordReal, realVec]
  slab_re _ z hz := slabTent_slab i z hz
  slab_im _ z hz := slabTent_slab i z hz

end Blocks

end StatMech.Ising.Scaling.Law
