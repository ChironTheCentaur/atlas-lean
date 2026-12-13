/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.NewmanGaussianity
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.TorusBlockQuantitative
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.TorusSparseGreenDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unconditional Critical Block-Spin Scaling, Mean-Field `γ ≥ 1`, and Critical Gaussianity

Building on the random-current switching / tree-graph bounds (`UrsellSwitching`), infrared bubble
and Fourier infrastructure (`BubbleTriviality`, `TorusBlockQuantitative`, `CriticalFreeAxisDecay`),
critical Simon mass (`CriticalSimonMass`), and Lee–Yang / Newman Gaussianity (`NewmanGaussianity`),
this module proves **unconditional** critical-point scaling bounds and critical Gaussianity
theorems directly for the nearest-neighbour ferromagnetic Ising model on `ℤ^d`:

1. **Box combinatorics & free-correlation monotonicity/translation (`Section A`):**
   exact cardinality `(boxFinset d R).card = (2 * R + 1) ^ d`, subset monotonicity
   `freeCorr_mono_subset`, translation invariance `freeCorr_translate`, and domination
   `freeCorr_le_freePhysTwoPoint_sub` by the infinite-volume free two-point function.

2. **Unconditional critical infrared upper bounds (`d ≥ 3`, `Section B`):**
   using `isingTorusTwoPoint_blockDifferenceAverage_le_green` and
   `exists_finiteTorusBlockDifferenceAverage_zeroModeGreen_le_power` with cutoff
   `M_k = ⌊L_k / (2 (2 R + 1))⌋`, letting `k → ∞` and `β ↑ β_c(d)`:
   * `critical_ising_ball_susceptibility_le_dim_ge_three`:
     `∑ z ∈ boxFinset d R, freePhysTwoPoint d (Ising.betaC d) z ≤ C_ball(d) / β_c(d) · (2 R + 1)²`
     (unconditional integrated anomalous-dimension bound `η ≥ 0` in all `d ≥ 3`).
   * `critical_ising_box_secondMoment_le_dim_ge_three`:
     `⟨(∑_{x ∈ B_R} σ_x)²⟩_{B_R, β_c(d)} ≤ C(d) / β_c(d) · (2 R + 1)^(d + 2)`.

3. **Unconditional critical lower bounds (`d ≥ 2`, `Section C`):**
   summing the Duminil-Copin–Tassion critical mass bound `phiIsing_ge_one_at_isingFK_betaC`
   (`φ_{β_c}(B_r) ≥ 1`) over pairwise disjoint `ℓ∞`-shells `boxShell d r` (`r = 0, ..., R`):
   * `critical_ising_ball_susceptibility_ge`:
     `(R + 1) / (2 d tanh β_c(d)) ≤ ∑_{B_R} corrOriginInner ≤ ∑_{B_R} G_{β_c}`
     (unconditional integrated anomalous-dimension bound `η ≤ 1` in all `d ≥ 2`).
   * `critical_ising_box_secondMoment_ge`:
     `(2 R + 1)^d (R + 1) / (2 d tanh β_c(d)) ≤ ⟨(∑_{x ∈ B_{2R}} σ_x)²⟩_{B_{2R}, β_c(d)}`.

4. **Unconditional critical tree-graph bound, critical Gaussian CLT, and `γ ≥ 1` (`Section D`):**
   * `critical_ising_box_fourth_cumulant_numerator_le` (`d ≥ 3`, **unconditional**):
     `0 ≤ 3 ⟨M_{B_R}²⟩² - ⟨M_{B_R}⁴⟩ ≤ C(d) · (2 R + 1)^(d + 8)` at **exact** `β = β_c(d)`.
   * `critical_ising_box_fourth_cumulant_tendsto_zero_dim_ge_seven` and
     `critical_ising_box_gaussian_clt_dim_ge_seven` (`d ≥ 7`, **unconditional at `β = β_c(d)`**):
     the normalized 4th cumulant on critical free-boundary boxes `B_{2R}` vanishes at rate
     `O(R^{-(d - 6)}) → 0` and
     `⟨cos (t M_{B_{2R}} / √⟨M_{B_{2R}}²⟩)⟩_{B_{2R}, β_c(d)} → exp (-t² / 2)`.
   * `critical_ising_box_gaussian_clt_dim_ge_five_of_doubling` (`d ≥ 5`): under box-doubling
     regularity `∑_{B_{4R}} G_{β_c} ≤ C_dbl ∑_{B_R} G_{B_R, β_c}` (with no exponent assumption),
     the normalized 4th cumulant vanishes at rate `O(R^{-(d - 4)}) → 0` and the rescaled critical
     box spin converges to `N(0, 1)`.
   * `isingTorus_susceptibility_betaC_tendsto_atTop` and
     `isingTorus_susceptibility_meanfield_lower_bound` (`d ≥ 2`, **100% unconditional**):
     differentiating `χ_{T_k}(β)` via Lebowitz (`χ'_{T_k} ≤ 2 d χ_{T_k}²`) and integrating to
     `β_c(d)` (where `χ_{T_k}(β_c(d)) → +∞`) proves the mean-field susceptibility exponent bound
     `γ ≥ 1`: for every `0 ≤ β < β_c(d)` and `ε > 0`, eventually
     `1 / (2 d (β_c(d) - β) + ε) ≤ χ_{T_k}(β)`.
-/

@[expose] public section

open Filter Finset MeasureTheory SimpleGraph Topology
open scoped BigOperators Interval

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. Box Combinatorics & Free-Correlation Monotonicity / Translation -/

section BoxCombinatorics

private lemma tendsto_finset_sum_cb {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ x ∈ s, Tendsto (f x) atTop (nhds (g x))) :
    Tendsto (fun n => ∑ x ∈ s, f x n) atTop (nhds (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : ∀ n, ∑ x ∈ insert a s, f x n = f a n + ∑ x ∈ s, f x n :=
        fun n => Finset.sum_insert ha
      simp_rw [h1, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private def boxFinsetEquivCB (d n : ℕ) : sctBox d n ≃ {x // x ∈ Ising.boxFinset d n} where
  toFun x := ⟨x.1, Ising.mem_boxFinset.mpr x.2⟩
  invFun x := ⟨x.1, Ising.mem_boxFinset.mp x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma freeBoxTwoPoint_eq_freeCorr_cb {d : ℕ} (beta : ℝ) (n : ℕ) (x y : Site d)
    (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    freeBoxTwoPoint d n beta x y =
      freeCorr d beta (Ising.boxFinset d n)
        ⟨x, Ising.mem_boxFinset.mpr hx⟩ ⟨y, Ising.mem_boxFinset.mpr hy⟩ := by
  let a : sctBox d n := ⟨x, hx⟩
  let b : sctBox d n := ⟨y, hy⟩
  let _ : Fintype {z // z ∈ Ising.boxFinset d n} :=
    Finset.Subtype.fintype (Ising.boxFinset d n)
  have hsub : (↑({x, y} : Finset (Site d)) : Set (Site d)) ⊆ box d n := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [freeBoxTwoPoint, integral_freeMeasure_spinProd d n beta 0 ({x, y} : Finset (Site d)) hsub]
  have hsupp : boxSpinSupport d n ({x, y} : Finset (Site d)) = ({a, b} : Finset (sctBox d n)) := by
    ext z
    simp only [boxSpinSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hz | hz)
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr (Subtype.ext hz)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hrel := Ising.isingExpectation_spinProd_relabel
    (sctBoxGraph d n) (graphS d (Ising.boxFinset d n))
    (boxFinsetEquivCB d n) (fun _ _ => Iff.rfl) beta 0 ({a, b} : Finset (sctBox d n))
  have hmap : ({a, b} : Finset (sctBox d n)).map (boxFinsetEquivCB d n).toEmbedding =
      ({⟨x, Ising.mem_boxFinset.mpr hx⟩,
        ⟨y, Ising.mem_boxFinset.mpr hy⟩} : Finset {z // z ∈ Ising.boxFinset d n}) := by
    ext z
    simp [a, b, boxFinsetEquivCB]
  rw [hsupp, hrel, hmap, freeCorr, ite_eq_right]
  intro h
  exact hxy (congrArg Subtype.val h)

/-- Exact cardinality of the `d`-dimensional lattice box `B_R = [-R, R]^d`: `(2 R + 1)^d`. -/
theorem boxFinset_card (d R : ℕ) : (boxFinset d R).card = (2 * R + 1) ^ d := by
  let e : {x : Site d // x ∈ boxFinset d R} ≃ (Fin d → Fin (2 * R + 1)) :=
    { toFun := fun x i =>
        ⟨(x.1 i + (R : ℤ)).toNat, by
          have hx : (x.1 i).natAbs ≤ R := (mem_boxFinset.mp x.2) i
          omega⟩
      invFun := fun f =>
        ⟨fun i => ((f i : ℕ) : ℤ) - (R : ℤ), by
          rw [mem_boxFinset]
          intro i
          have hf : (f i : ℕ) < 2 * R + 1 := (f i).2
          change (((f i : ℕ) : ℤ) - (R : ℤ)).natAbs ≤ R
          omega⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        have hx : (x.1 i).natAbs ≤ R := (mem_boxFinset.mp x.2) i
        dsimp only
        omega
      right_inv := fun f => by
        funext i
        apply Fin.ext
        have hf : (f i : ℕ) < 2 * R + 1 := (f i).2
        dsimp only
        omega }
  have h1 : Fintype.card {x : Site d // x ∈ boxFinset d R} =
      Fintype.card (Fin d → Fin (2 * R + 1)) := Fintype.card_congr e
  simpa [Fintype.card_coe] using h1

lemma boxFinset_mono {d m n : ℕ} (hmn : m ≤ n) : boxFinset d m ⊆ boxFinset d n := by
  intro x hx
  rw [mem_boxFinset] at hx ⊢
  exact box_mono d hmn hx

lemma origin_mem_boxFinset (d R : ℕ) : Percolation.origin d ∈ boxFinset d R :=
  mem_boxFinset.mpr (origin_mem_box' R)

lemma sub_mem_boxFinset_two_mul {d R : ℕ} {x y : Site d}
    (hx : x ∈ boxFinset d R) (hy : y ∈ boxFinset d R) :
    y - x ∈ boxFinset d (2 * R) := by
  rw [mem_boxFinset] at hx hy ⊢
  intro i
  have h1 : (y i - x i).natAbs ≤ (y i).natAbs + (x i).natAbs := Int.natAbs_sub_le _ _
  have h2 := hx i
  have h3 := hy i
  change (y i - x i).natAbs ≤ 2 * R
  omega

lemma add_mem_boxFinset_two_mul {d R : ℕ} {x z : Site d}
    (hx : x ∈ boxFinset d R) (hz : z ∈ boxFinset d R) :
    x + z ∈ boxFinset d (2 * R) := by
  rw [mem_boxFinset] at hx hz ⊢
  intro i
  have h1 : (x i + z i).natAbs ≤ (x i).natAbs + (z i).natAbs := Int.natAbs_add_le _ _
  have h2 := hx i
  have h3 := hz i
  change (x i + z i).natAbs ≤ 2 * R
  omega

/-- Monotonicity of finite-volume free two-point correlations under subset enlargement (`β ≥ 0`). -/
theorem freeCorr_mono_subset {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {S T : Finset (Site d)} (hST : S ⊆ T) (a b : {v // v ∈ S}) :
    freeCorr d β S a b ≤ freeCorr d β T ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := by
  classical
  by_cases hab : a = b
  · subst hab
    simp [freeCorr]
  have habT : (⟨a.1, hST a.2⟩ : {v // v ∈ T}) ≠ ⟨b.1, hST b.2⟩ := by
    intro h
    exact hab (Subtype.ext (congrArg (Subtype.val : {v // v ∈ T} → Site d) h))
  rw [freeCorr, ite_eq_right hab, freeCorr, ite_eq_right habT]
  let P : {v // v ∈ T} → Prop := fun v => v.1 ∈ S
  let e : {v // v ∈ S} ≃ {u : {v // v ∈ T} // P u} :=
    { toFun := fun v => ⟨⟨v.1, hST v.2⟩, v.2⟩
      invFun := fun u => ⟨u.1.1, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hadj : ∀ x y : {v // v ∈ S},
      (graphS d S).Adj x y ↔ ((graphS d T).comap Subtype.val).Adj (e x) (e y) := fun _ _ => Iff.rfl
  have hrel := isingExpectation_spinProd_relabel (graphS d S)
    ((graphS d T).comap (Subtype.val : {u : {v // v ∈ T} // P u} → {v // v ∈ T}))
    e hadj β 0 ({a, b} : Finset {v // v ∈ S})
  have hind := isingExpectation_spinProd_induce_le (graphS d T) P β 0 hβ le_rfl
    (({a, b} : Finset {v // v ∈ S}).map e.toEmbedding)
  have hmap :
      ((({a, b} : Finset {v // v ∈ S}).map e.toEmbedding).map (Function.Embedding.subtype P)) =
        ({⟨a.1, hST a.2⟩, ⟨b.1, hST b.2⟩} : Finset {v // v ∈ T}) := by
    ext u
    simp [e]
  rw [hmap] at hind
  exact hrel.le.trans hind

/-- Translation invariance of finite-volume free two-point correlations on `ℤ^d`. -/
theorem freeCorr_translate {d : ℕ} (β : ℝ) (S : Finset (Site d)) (v : Site d)
    (a b : {x // x ∈ S}) :
    freeCorr d β (S.image (fun x => x + v))
        ⟨a.1 + v, Finset.mem_image_of_mem _ a.2⟩
        ⟨b.1 + v, Finset.mem_image_of_mem _ b.2⟩ =
      freeCorr d β S a b := by
  classical
  by_cases hab : a = b
  · subst hab
    simp [freeCorr]
  have hab' : (⟨a.1 + v, Finset.mem_image_of_mem _ a.2⟩ :
      {x // x ∈ S.image (fun x => x + v)}) ≠
      ⟨b.1 + v, Finset.mem_image_of_mem _ b.2⟩ := by
    intro h
    have hval : a.1 + v = b.1 + v := congrArg Subtype.val h
    exact hab (Subtype.ext (add_right_cancel hval))
  rw [freeCorr, ite_eq_right hab', freeCorr, ite_eq_right hab]
  let e : {x // x ∈ S} ≃ {y // y ∈ S.image (fun x => x + v)} :=
    { toFun := fun x => ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun y =>
        ⟨y.1 - v, by
          rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxv⟩
          rw [← hxv, add_sub_cancel_right]
          exact hx⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right x.1 v)
      right_inv := fun y => Subtype.ext (sub_add_cancel y.1 v) }
  have hadj : ∀ x y : {x // x ∈ S},
      (graphS d S).Adj x y ↔ (graphS d (S.image (fun z => z + v))).Adj (e x) (e y) := by
    intro x y
    change (hypercubicLattice d).Adj x.1 y.1 ↔ (hypercubicLattice d).Adj (x.1 + v) (y.1 + v)
    simp only [hypercubicLattice_adj]
    have hsub : ∀ i : Fin d, ((x.1 + v) i - (y.1 + v) i) = x.1 i - y.1 i := by
      intro i; change (x.1 i + v i) - (y.1 i + v i) = x.1 i - y.1 i; ring
    simp_rw [hsub]
  have hrel := isingExpectation_spinProd_relabel (graphS d S)
    (graphS d (S.image (fun z => z + v))) e hadj β 0 ({a, b} : Finset {x // x ∈ S})
  have hmap : ({a, b} : Finset {x // x ∈ S}).map e.toEmbedding =
      ({⟨a.1 + v, Finset.mem_image_of_mem _ a.2⟩,
        ⟨b.1 + v, Finset.mem_image_of_mem _ b.2⟩} :
        Finset {y // y ∈ S.image (fun z => z + v)}) := by
    ext y
    simp [e]
  rw [hmap] at hrel
  exact hrel.symm

/-- Domination of any finite-subset free correlation `⟨σ_a σ_b⟩_S` by the infinite-volume
free-boundary two-point function `freePhysTwoPoint d β (b - a)` (`β ≥ 0`). -/
theorem freeCorr_le_freePhysTwoPoint_sub {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Site d)) (a b : {x // x ∈ S}) :
    freeCorr d β S a b ≤ freePhysTwoPoint d β (b.1 - a.1) := by
  classical
  by_cases hab : a = b
  · subst hab
    have hsub : a.1 - a.1 = Percolation.origin d := by
      funext i; change a.1 i - a.1 i = 0; ring
    rw [freeCorr_self, hsub]
    simp [freePhysTwoPoint]
  have hne : b.1 - a.1 ≠ Percolation.origin d := by
    intro h
    apply hab
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    change b.1 i - a.1 i = 0 at hi
    omega
  -- Translate `S` by `-a.1` so `a.1` maps to `origin d` and `b.1` maps to `b.1 - a.1`.
  let T : Finset (Site d) := S.image (fun x => x + (-a.1))
  have h0T : Percolation.origin d ∈ T := by
    have h0 : a.1 + (-a.1) = Percolation.origin d := by
      funext i; change a.1 i + -(a.1 i) = 0; ring
    rw [← h0]
    exact Finset.mem_image_of_mem _ a.2
  have hzT : b.1 - a.1 ∈ T := by
    rw [sub_eq_add_neg]
    exact Finset.mem_image_of_mem _ b.2
  have htrans : freeCorr d β S a b =
      freeCorr d β T ⟨Percolation.origin d, h0T⟩ ⟨b.1 - a.1, hzT⟩ := by
    have h := freeCorr_translate β S (-a.1) a b
    have h1 : (⟨a.1 + (-a.1), Finset.mem_image_of_mem _ a.2⟩ : {x // x ∈ T}) =
        ⟨Percolation.origin d, h0T⟩ := by
      apply Subtype.ext; funext i; change a.1 i + -(a.1 i) = 0; ring
    have h2 : (⟨b.1 + (-a.1), Finset.mem_image_of_mem _ b.2⟩ : {x // x ∈ T}) =
        ⟨b.1 - a.1, hzT⟩ := by
      apply Subtype.ext; funext i; change b.1 i + -(a.1 i) = b.1 i - a.1 i; ring
    rw [h1, h2] at h
    exact h.symm
  obtain ⟨R, hTR⟩ := Lattice.finite_subset_box (↑T : Set (Site d)) T.finite_toSet
  have hlim : Tendsto (fun n => freeBoxTwoPoint d n β (Percolation.origin d) (b.1 - a.1))
      atTop (nhds (freeTwoPoint d β (Percolation.origin d) (b.1 - a.1))) := by
    simpa [freeBoxTwoPoint, freeTwoPoint] using
      integral_freeMeasure_spinProd_tendsto_freeState d β hβ {Percolation.origin d, b.1 - a.1}
  have hphys : freePhysTwoPoint d β (b.1 - a.1) =
      freeTwoPoint d β (Percolation.origin d) (b.1 - a.1) := by
    simp [freePhysTwoPoint, hne]
  rw [hphys]
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop R] with n hn
  have hTsub : T ⊆ boxFinset d n := by
    intro x hx
    exact mem_boxFinset.mpr (box_mono d hn (hTR hx))
  have h0n : Percolation.origin d ∈ box d n := origin_mem_box' n
  have hzn : b.1 - a.1 ∈ box d n := mem_boxFinset.mp (hTsub hzT)
  rw [freeBoxTwoPoint_eq_freeCorr_cb β n _ _ h0n hzn hne.symm, htrans]
  exact freeCorr_mono_subset hβ hTsub ⟨Percolation.origin d, h0T⟩ ⟨b.1 - a.1, hzT⟩

/-- Exact formula for the total-spin second moment on `graphS d S` as a double sum of `freeCorr`. -/
theorem freeBox_totalSpin_secondMoment_eq_sum_freeCorr (d : ℕ) (S : Finset (Site d)) (β : ℝ) :
    isingExpectation (graphS d S) β 0
        (fun s => (∑ x : {v // v ∈ S}, spin s x) ^ 2) =
      ∑ a : {v // v ∈ S}, ∑ b : {v // v ∈ S}, freeCorr d β S a b := by
  classical
  have hsq : ∀ s : ConfigSpace {v // v ∈ S},
      (∑ x : {v // v ∈ S}, spin s x) ^ 2 =
        ∑ a : {v // v ∈ S}, ∑ b : {v // v ∈ S}, spin s a * spin s b := fun s => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  unfold isingExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp only [freeCorr_self]
    have h1 : ∀ s : ConfigSpace {v // v ∈ S}, spin s a * spin s a = 1 := fun s => by
      have h := spin_sq s a; simpa [sq] using h
    simp_rw [h1, mul_one]
    exact isingProb_sum_eq_one (graphS d S) β 0
  · rw [freeCorr, ite_eq_right hab]
    unfold isingExpectation
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [spinProd, Finset.prod_pair hab]

/-- Identification of `twoPt (graphS d S) β (unitEdgeCoupling _) a b` with `freeCorr d β S a b`. -/
lemma twoPt_graphS_unitEdge_eq_freeCorr (d : ℕ) (S : Finset (Site d)) (β : ℝ)
    (a b : {v // v ∈ S}) :
    twoPt (graphS d S) β (unitEdgeCoupling (graphS d S)) a b = freeCorr d β S a b := by
  classical
  unfold twoPt
  by_cases hab : a = b
  · subst hab
    have hsp : pairSrc a a = (∅ : Finset {v // v ∈ S}) := by simp [pairSrc]
    rw [hsp, freeCorr_self]
    unfold expectationJ
    simp only [spinProd_empty, one_mul]
    exact div_self (partitionJ_pos (graphS d S) β _).ne'
  · rw [freeCorr, ite_eq_right hab]
    have hsp : pairSrc a b = ({a, b} : Finset {v // v ∈ S}) := pairSrc_of_ne hab
    rw [hsp]
    have h1 := isingExpectation_eq_expectationObsJ_unitEdge (graphS d S) β
      (spinProd ({a, b} : Finset {v // v ∈ S}))
    rw [h1]
    rfl

end BoxCombinatorics

/-! ## B. Unconditional Critical Infrared Block-Variance & Ball-Susceptibility Upper Bounds -/

section CriticalInfraredUpper

/-- Torus box-average infrared bound (`d ≥ 3`): for `4 (2 R + 1) ≤ L_k`, the double sum of
`isingTorusTwoPoint` over the image of `boxFinset d R` is bounded by the zero mode plus
`((C + 1/4) / β) · (2 R + 1)^(d + 2)`. -/
lemma isingTorus_box_doubleSum_le_ir {d : ℕ} (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R k : ℕ) {β : ℝ}, 0 < β →
      4 * (2 * R + 1) ≤ isingDyadicSide k →
      ∑ a ∈ isingTorusImageFinset k (boxFinset d R),
        ∑ b ∈ isingTorusImageFinset k (boxFinset d R),
          isingTorusTwoPoint (d := d) (k := k) β a b ≤
        ((2 * R + 1 : ℝ) ^ d) ^ 2 *
          ((∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z) /
            (Fintype.card (IsingDyadicTorus d k) : ℝ)) +
        (C + 1 / 4) / β * ((2 * R + 1 : ℝ) ^ (d + 2)) := by
  obtain ⟨C, hCpos, hgreen⟩ :=
    exists_finiteTorusBlockDifferenceAverage_zeroModeGreen_le_power (d := d) hd
  refine ⟨C, hCpos, ?_⟩
  intro R k β hβ hside
  let B := isingTorusImageFinset k (boxFinset d R)
  have h2R : 2 * R < isingDyadicSide k := by omega
  have hinj : Set.InjOn (isingSiteToDyadicTorus k) (↑(boxFinset d R) : Set (Site d)) := by
    refine (isingSiteToDyadicTorus_injectiveOn_box h2R).mono ?_
    intro x hx
    exact mem_boxFinset.mp hx
  have hBcard_nat : B.card = (2 * R + 1) ^ d := by
    dsimp [B]
    unfold isingTorusImageFinset
    rw [Finset.card_image_iff.mpr (fun x hx y hy hxy => hinj hx hy hxy), boxFinset_card]
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : B.card = 0 := by rw [hemp, Finset.card_empty]
    rw [hBcard_nat] at h0
    have hpos : 0 < (2 * R + 1) ^ d := pow_pos (by omega) d
    omega
  have hBcardR : (B.card : ℝ) = (2 * R + 1 : ℝ) ^ d := by exact_mod_cast hBcard_nat
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by rw [hBcardR]; positivity
  -- Cutoff M = L_k / (2 * (2 R + 1)), so 1 ≤ M ≤ L_k / 2 and L_k ≤ 2 (2 R + 1) (M + 1).
  set L : ℕ := isingDyadicSide k
  let M : ℕ := L / (2 * (2 * R + 1))
  have hM1 : 1 ≤ M := by
    dsimp [M]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * (2 * R + 1))).mpr (by omega)
  have hMhalf : M ≤ L / 2 := by
    dsimp [M]
    exact Nat.div_le_div_left (by omega : 2 ≤ 2 * (2 * R + 1)) (by norm_num)
  have hM_mul_le : M * (2 * (2 * R + 1)) ≤ L :=
    Nat.div_mul_le_self L (2 * (2 * R + 1))
  have hL_le : L ≤ 2 * (2 * R + 1) * (M + 1) := by
    have hlt := Nat.lt_mul_div_succ L (by omega : 0 < 2 * (2 * R + 1))
    dsimp [M]
    omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast isingDyadicSide_pos k
  have hRpos : (0 : ℝ) < (2 * R + 1 : ℝ) := by positivity
  have hMratio : (M : ℝ) / (L : ℝ) ≤ 1 / (2 * R + 1 : ℝ) := by
    rw [div_le_div_iff₀ hLpos hRpos, one_mul]
    have hR : (M : ℝ) * (2 * (2 * R + 1 : ℝ)) ≤ (L : ℝ) := by
      exact_mod_cast hM_mul_le
    nlinarith
  have hlow_term : C * ((M : ℝ) / (L : ℝ)) ^ (d - 2) ≤
      C / ((2 * R + 1 : ℝ) ^ (d - 2)) := by
    have hpow : ((M : ℝ) / (L : ℝ)) ^ (d - 2) ≤
        1 / ((2 * R + 1 : ℝ) ^ (d - 2)) := by
      simpa only [one_div_pow] using pow_le_pow_left₀ (by positivity) hMratio (d - 2)
    calc C * ((M : ℝ) / (L : ℝ)) ^ (d - 2)
        ≤ C * (1 / ((2 * R + 1 : ℝ) ^ (d - 2))) := mul_le_mul_of_nonneg_left hpow hCpos.le
      _ = C / ((2 * R + 1 : ℝ) ^ (d - 2)) := by ring
  have hhigh_term : (L : ℝ) ^ 2 /
        (16 * (((M + 1 : ℕ) : ℝ)) ^ 2 * (B.card : ℝ)) ≤
      (1 / 4 : ℝ) / ((2 * R + 1 : ℝ) ^ (d - 2)) := by
    have hLR : (L : ℝ) ≤ 2 * (2 * R + 1 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
      exact_mod_cast hL_le
    have hLsq : (L : ℝ) ^ 2 ≤
        4 * (2 * R + 1 : ℝ) ^ 2 * (((M + 1 : ℕ) : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ hLpos.le hLR 2
      linarith [show (2 * (2 * R + 1 : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ 2 =
        4 * (2 * R + 1 : ℝ) ^ 2 * (((M + 1 : ℕ) : ℝ)) ^ 2 by ring]
    have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    rw [hBcardR]
    calc (L : ℝ) ^ 2 / (16 * (((M + 1 : ℕ) : ℝ)) ^ 2 * (2 * R + 1 : ℝ) ^ d)
        ≤ (4 * (2 * R + 1 : ℝ) ^ 2 * (((M + 1 : ℕ) : ℝ)) ^ 2) /
            (16 * (((M + 1 : ℕ) : ℝ)) ^ 2 * (2 * R + 1 : ℝ) ^ d) :=
          div_le_div_of_nonneg_right hLsq (by positivity)
      _ = (1 / 4 : ℝ) / ((2 * R + 1 : ℝ) ^ (d - 2)) := by
          have hpow_d : (2 * R + 1 : ℝ) ^ d = (2 * R + 1 : ℝ) ^ 2 * (2 * R + 1 : ℝ) ^ (d - 2) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_d]
          have h1 : (((M + 1 : ℕ) : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hM1pos.ne'
          have h2 : (2 * R + 1 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hRpos.ne'
          have h3 : (2 * R + 1 : ℝ) ^ (d - 2) ≠ 0 := pow_ne_zero _ hRpos.ne'
          field_simp [h1, h2, h3]
          ring
  have havg := isingTorusTwoPoint_blockDifferenceAverage_le_green (d := d) (k := k) β hβ B hBne
  have hgB := hgreen k B hBne M hM1 hMhalf
  have hzero_eq : (finiteTorusFourierCoeff
        (fun z : IsingDyadicTorus d k => isingTorusTwoPoint (d := d) (k := k) β 0 z) 0).re =
      ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z := by
    simp [finiteTorusFourierCoeff]
  rw [hzero_eq] at havg
  have hsum_terms : C * ((M : ℝ) / (L : ℝ)) ^ (d - 2) +
        (L : ℝ) ^ 2 / (16 * (((M + 1 : ℕ) : ℝ)) ^ 2 * (B.card : ℝ)) ≤
      (C + 1 / 4) / ((2 * R + 1 : ℝ) ^ (d - 2)) := by
    calc C * ((M : ℝ) / (L : ℝ)) ^ (d - 2) +
          (L : ℝ) ^ 2 / (16 * (((M + 1 : ℕ) : ℝ)) ^ 2 * (B.card : ℝ))
        ≤ C / ((2 * R + 1 : ℝ) ^ (d - 2)) + (1 / 4 : ℝ) / ((2 * R + 1 : ℝ) ^ (d - 2)) :=
          add_le_add hlow_term hhigh_term
      _ = (C + 1 / 4) / ((2 * R + 1 : ℝ) ^ (d - 2)) := by ring
  have hcomb : finiteTorusBlockDifferenceAverage
        (fun z : IsingDyadicTorus d k => isingTorusTwoPoint (d := d) (k := k) β 0 z) B ≤
      (∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z) /
        (Fintype.card (IsingDyadicTorus d k) : ℝ) +
      (1 / β) * ((C + 1 / 4) / ((2 * R + 1 : ℝ) ^ (d - 2))) := by
    calc finiteTorusBlockDifferenceAverage
            (fun z : IsingDyadicTorus d k => isingTorusTwoPoint (d := d) (k := k) β 0 z) B
        ≤ _ := havg
      _ ≤ (∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z) /
            (Fintype.card (IsingDyadicTorus d k) : ℝ) +
          (1 / β) * (C * ((M : ℝ) / (L : ℝ)) ^ (d - 2) +
            (L : ℝ) ^ 2 / (16 * (((M + 1 : ℕ) : ℝ)) ^ 2 * (B.card : ℝ))) := by
          gcongr
      _ ≤ (∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z) /
            (Fintype.card (IsingDyadicTorus d k) : ℝ) +
          (1 / β) * ((C + 1 / 4) / ((2 * R + 1 : ℝ) ^ (d - 2))) := by
          gcongr
  -- Multiply by `B.card ^ 2 = ((2 R + 1)^d)^2` and rewrite `G(b - a) = G(a, b)`.
  have hsum_eq : ∑ a ∈ B, ∑ b ∈ B, isingTorusTwoPoint (d := d) (k := k) β a b =
      (B.card : ℝ) ^ 2 * finiteTorusBlockDifferenceAverage
        (fun z : IsingDyadicTorus d k => isingTorusTwoPoint (d := d) (k := k) β 0 z) B := by
    unfold finiteTorusBlockDifferenceAverage
    have htr : ∑ a ∈ B, ∑ b ∈ B, isingTorusTwoPoint (d := d) (k := k) β a b =
        ∑ a ∈ B, ∑ b ∈ B, isingTorusTwoPoint (d := d) (k := k) β 0 (b - a) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        isingTorusTwoPoint_eq_origin_displacement a b β
    rw [htr, ← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hBpos.ne'), one_mul]
  rw [hsum_eq]
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (B.card : ℝ))
  refine hmul.trans_eq ?_
  rw [hBcardR, mul_add]
  congr 1
  have hpow_eq : ((2 * R + 1 : ℝ) ^ d) ^ 2 =
      (2 * R + 1 : ℝ) ^ (d + 2) * (2 * R + 1 : ℝ) ^ (d - 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hden : (2 * R + 1 : ℝ) ^ (d - 2) ≠ 0 := pow_ne_zero _ hRpos.ne'
  rw [hpow_eq]
  field_simp [hden, hβ.ne']

/-- Subcritical ball susceptibility upper bound (`d ≥ 3`, `0 < β < β_c(d)`). -/
lemma subcritical_ising_ball_susceptibility_le_dim_ge_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) {β : ℝ}, 0 < β →
      β < IsingFK.betaC (StatMech.Ising.magnetization d) →
      ∑ z ∈ boxFinset d R, freePhysTwoPoint d β z ≤ C / β * ((2 * R + 1 : ℝ) ^ 2) := by
  obtain ⟨C0, hC0pos, htorus⟩ := isingTorus_box_doubleSum_le_ir (d := d) (by omega : 2 < d)
  let C : ℝ := (2 : ℝ) ^ (d + 2) * (C0 + 1 / 4)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro R β hβ hlt
  -- Obtain eventual subcritical susceptibility bound on `T_k`.
  obtain ⟨Mchi, hMchi_pos, hchi_ev⟩ :=
    isingTorus_susceptibility_eventually_bounded_subcritical (d := d) (by omega : 2 ≤ d)
      β hβ.le hlt
  -- Show for any `n ≥ R`, `∑ z ∈ B_R, freeCorr d β (boxFinset d n) 0 z ≤ C / β * (2 R + 1)^2`.
  have hbox_le : ∀ n : ℕ, R ≤ n →
      ∑ z ∈ boxFinset d R,
        (if z = Percolation.origin d then (1 : ℝ) else
          freeBoxTwoPoint d n β (Percolation.origin d) z) ≤
      C / β * ((2 * R + 1 : ℝ) ^ 2) := by
    intro n hn
    -- Pass to `T_k` as `k → ∞`: `∑ z ∈ B_R^k, G_{T_k}(0, z) ≤ err(k) + C / β * (2 R + 1)^2`.
    have hside_atTop : Tendsto isingDyadicSide atTop atTop := by
      unfold isingDyadicSide
      rw [Filter.tendsto_add_atTop_iff_nat]
      exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
    have hcard_atTop : Tendsto (fun k : ℕ => (Fintype.card (IsingDyadicTorus d k) : ℝ))
        atTop atTop := by
      have h1 : ∀ k, (isingDyadicSide k : ℝ) ≤ (Fintype.card (IsingDyadicTorus d k) : ℝ) := by
        intro k
        rw [isingDyadicTorus_card, Nat.cast_pow]
        have hge1 : (1 : ℝ) ≤ isingDyadicSide k := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (isingDyadicSide_pos k).ne')
        simpa only [pow_one] using pow_le_pow_right₀ hge1 (by omega : 1 ≤ d)
      exact tendsto_atTop_mono h1 (tendsto_natCast_atTop_atTop.comp hside_atTop)
    let Kconst : ℝ := (2 : ℝ) ^ (2 * d) * ((2 * R + 1 : ℝ) ^ d) * Mchi
    have hlim : Tendsto
        (fun k : ℕ => Kconst / (Fintype.card (IsingDyadicTorus d k) : ℝ) +
          C / β * ((2 * R + 1 : ℝ) ^ 2))
        atTop (nhds (C / β * ((2 * R + 1 : ℝ) ^ 2))) := by
      simpa using (tendsto_const_nhds.div_atTop hcard_atTop).add tendsto_const_nhds
    refine ge_of_tendsto hlim ?_
    let thresh : ℕ := max (4 * (2 * (2 * R) + 1)) (2 * (n + 1) + 1)
    filter_upwards [hchi_ev, hside_atTop.eventually_ge_atTop thresh] with k hchi_k hk_side
    have hk_ir : 4 * (2 * (2 * R) + 1) ≤ isingDyadicSide k :=
      le_trans (le_max_left _ _) hk_side
    have hk_n : 2 * (n + 1) < isingDyadicSide k := by
      have : 2 * (n + 1) + 1 ≤ isingDyadicSide k := le_trans (le_max_right _ _) hk_side
      omega
    -- Step 1: dominate finite-box correlation sum by torus sum over `B_R^k`.
    have hdom_k :
        ∑ z ∈ boxFinset d R,
          (if z = Percolation.origin d then (1 : ℝ) else
            freeBoxTwoPoint d n β (Percolation.origin d) z) ≤
        ∑ z ∈ isingTorusImageFinset k (boxFinset d R),
          isingTorusTwoPoint (d := d) (k := k) β 0 z := by
      have hinjR : Set.InjOn (isingSiteToDyadicTorus k) (↑(boxFinset d R) : Set (Site d)) := by
        refine (isingSiteToDyadicTorus_injectiveOn_box
          (by omega : 2 * R < isingDyadicSide k)).mono ?_
        intro x hx; exact mem_boxFinset.mp hx
      unfold isingTorusImageFinset
      rw [Finset.sum_image (f := fun w => isingTorusTwoPoint (d := d) (k := k) β 0 w)
        (fun x hx y hy hxy => hinjR hx hy hxy)]
      refine Finset.sum_le_sum fun z hz => ?_
      by_cases hz0 : z = Percolation.origin d
      · subst hz0
        simp only [↓reduceIte, isingSiteToDyadicTorus_origin, isingTorusTwoPoint_zero_zero, le_rfl]
      · simp only [ite_eq_right hz0]
        have h0n : Percolation.origin d ∈ box d n := origin_mem_box' n
        have hzn : z ∈ box d n := box_mono d hn (mem_boxFinset.mp hz)
        rw [freeBoxTwoPoint_eq_freeCorr_cb β n _ _ h0n hzn (Ne.symm hz0)]
        have hle := freeCorr_le_isingTorusTwoPoint (d := d) (k := k) (R := n) (boxFinset d n)
          (fun x hx => mem_boxFinset.mp hx) hk_n β hβ.le
          ⟨Percolation.origin d, mem_boxFinset.mpr h0n⟩ ⟨z, mem_boxFinset.mpr hzn⟩
        simpa [isingSiteToDyadicTorus_origin] using hle
    -- Step 2: average over `x ∈ B_R^k` so `x + z ∈ B_{2R}^k`, then apply `htorus` at `2 * R`.
    let BR := isingTorusImageFinset k (boxFinset d R)
    let B2R := isingTorusImageFinset k (boxFinset d (2 * R))
    have hinjR : Set.InjOn (isingSiteToDyadicTorus k) (↑(boxFinset d R) : Set (Site d)) := by
      refine (isingSiteToDyadicTorus_injectiveOn_box (by omega : 2 * R < isingDyadicSide k)).mono ?_
      intro x hx; exact mem_boxFinset.mp hx
    have hBR_card : (BR.card : ℝ) = (2 * R + 1 : ℝ) ^ d := by
      dsimp [BR]; unfold isingTorusImageFinset
      rw [Finset.card_image_iff.mpr (fun x hx y hy hxy => hinjR hx hy hxy), boxFinset_card]
      exact_mod_cast rfl
    have hBR_sub : BR ⊆ B2R := by
      intro w hw
      rcases mem_isingTorusImageFinset.mp hw with ⟨x, hx, rfl⟩
      exact mem_isingTorusImageFinset.mpr ⟨x, boxFinset_mono (by omega : R ≤ 2 * R) hx, rfl⟩
    have hshift_mem : ∀ x ∈ BR, ∀ z ∈ BR, x + z ∈ B2R := by
      intro x hx z hz
      rcases mem_isingTorusImageFinset.mp hx with ⟨x0, hx0, rfl⟩
      rcases mem_isingTorusImageFinset.mp hz with ⟨z0, hz0, rfl⟩
      refine mem_isingTorusImageFinset.mpr ⟨x0 + z0, add_mem_boxFinset_two_mul hx0 hz0, ?_⟩
      funext i
      change (((x0 i + z0 i : ℤ) : ZMod (2 ^ (k + 2)))) =
        (x0 i : ZMod (2 ^ (k + 2))) + (z0 i : ZMod (2 ^ (k + 2)))
      exact Int.cast_add _ _
    have hnonneg_T : ∀ a b : IsingDyadicTorus d k,
        0 ≤ isingTorusTwoPoint (d := d) (k := k) β a b := fun a b => by
      rw [isingTorusTwoPoint_eq_twoPointJ_unitEdge]
      exact twoPointJ_nonneg (isingTorusGraph d k) β _ hβ.le
        (unitEdgeCoupling_nonneg (isingTorusGraph d k)) a b
    have havg_le : (BR.card : ℝ) * ∑ z ∈ BR, isingTorusTwoPoint (d := d) (k := k) β 0 z ≤
        ∑ a ∈ B2R, ∑ b ∈ B2R, isingTorusTwoPoint (d := d) (k := k) β a b := by
      calc (BR.card : ℝ) * ∑ z ∈ BR, isingTorusTwoPoint (d := d) (k := k) β 0 z
          = ∑ _a ∈ BR, ∑ z ∈ BR, isingTorusTwoPoint (d := d) (k := k) β 0 z := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ a ∈ BR, ∑ z ∈ BR, isingTorusTwoPoint (d := d) (k := k) β a (a + z) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
              rw [isingTorusTwoPoint_eq_origin_displacement a (a + z) β, add_sub_cancel_left]
        _ ≤ ∑ a ∈ BR, ∑ b ∈ B2R, isingTorusTwoPoint (d := d) (k := k) β a b := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hsub : BR.image (fun z => a + z) ⊆ B2R := by
                intro b hb
                rcases Finset.mem_image.mp hb with ⟨z, hz, rfl⟩
                exact hshift_mem a ha z hz
              have heq : ∑ z ∈ BR, isingTorusTwoPoint (d := d) (k := k) β a (a + z) =
                  ∑ b ∈ BR.image (fun z => a + z),
                    isingTorusTwoPoint (d := d) (k := k) β a b := by
                rw [Finset.sum_image (f := fun b => isingTorusTwoPoint (d := d) (k := k) β a b)
                  (fun _ _ _ _ h => add_left_cancel h)]
              rw [heq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hnonneg_T a b
        _ ≤ ∑ a ∈ B2R, ∑ b ∈ B2R, isingTorusTwoPoint (d := d) (k := k) β a b := by
              exact Finset.sum_le_sum_of_subset_of_nonneg hBR_sub fun a _ _ =>
                Finset.sum_nonneg fun b _ => hnonneg_T a b
    have hir := htorus (2 * R) k hβ hk_ir
    push_cast at hir
    have h4R_le : (2 * (2 * (R : ℝ)) + 1 : ℝ) ≤ 2 * (2 * (R : ℝ) + 1 : ℝ) := by linarith
    have hBR_pos : (0 : ℝ) < (BR.card : ℝ) := by rw [hBR_card]; positivity
    have h2R_pow_d : (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ d ≤ (2 : ℝ) ^ d * (2 * (R : ℝ) + 1 : ℝ) ^ d := by
      calc (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ d
          ≤ (2 * (2 * (R : ℝ) + 1 : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) h4R_le d
        _ = (2 : ℝ) ^ d * (2 * (R : ℝ) + 1 : ℝ) ^ d := mul_pow _ _ _
    have h2R_pow_d2 : (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ (d + 2) ≤
        (2 : ℝ) ^ (d + 2) * (2 * (R : ℝ) + 1 : ℝ) ^ (d + 2) := by
      calc (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ (d + 2)
          ≤ (2 * (2 * (R : ℝ) + 1 : ℝ)) ^ (d + 2) :=
            pow_le_pow_left₀ (by positivity) h4R_le (d + 2)
        _ = (2 : ℝ) ^ (d + 2) * (2 * (R : ℝ) + 1 : ℝ) ^ (d + 2) := mul_pow _ _ _
    have htot_le : (BR.card : ℝ) * ∑ z ∈ BR, isingTorusTwoPoint (d := d) (k := k) β 0 z ≤
        (BR.card : ℝ) * (Kconst / (Fintype.card (IsingDyadicTorus d k) : ℝ) +
          C / β * ((2 * R + 1 : ℝ) ^ 2)) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (IsingDyadicTorus d k) : ℝ) := by
        rw [isingDyadicTorus_card, Nat.cast_pow]
        have : (0 : ℝ) < isingDyadicSide k := by exact_mod_cast isingDyadicSide_pos k
        positivity
      have hterm1 : ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ d) ^ 2 *
            ((∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z) /
              (Fintype.card (IsingDyadicTorus d k) : ℝ)) ≤
          (BR.card : ℝ) * (Kconst / (Fintype.card (IsingDyadicTorus d k) : ℝ)) := by
        have hsq_le : ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ d) ^ 2 ≤
            (2 : ℝ) ^ (2 * d) * ((2 * (R : ℝ) + 1 : ℝ) ^ d) ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) h2R_pow_d 2
          calc ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ d) ^ 2
              ≤ ((2 : ℝ) ^ d * (2 * (R : ℝ) + 1 : ℝ) ^ d) ^ 2 := h
            _ = (2 : ℝ) ^ (2 * d) * ((2 * (R : ℝ) + 1 : ℝ) ^ d) ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm d 2]
        have hchi_nn : 0 ≤ ∑ z : IsingDyadicTorus d k,
            isingTorusTwoPoint (d := d) (k := k) β 0 z :=
          Finset.sum_nonneg fun z _ => hnonneg_T 0 z
        calc ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ d) ^ 2 *
              ((∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z) /
                (Fintype.card (IsingDyadicTorus d k) : ℝ))
            ≤ ((2 : ℝ) ^ (2 * d) * ((2 * (R : ℝ) + 1 : ℝ) ^ d) ^ 2) *
                (Mchi / (Fintype.card (IsingDyadicTorus d k) : ℝ)) :=
              mul_le_mul hsq_le (div_le_div_of_nonneg_right hchi_k hcard_pos.le)
                (div_nonneg hchi_nn hcard_pos.le) (by positivity)
          _ = (BR.card : ℝ) * (Kconst / (Fintype.card (IsingDyadicTorus d k) : ℝ)) := by
              rw [hBR_card]; dsimp [Kconst]; ring
      have hterm2 : (C0 + 1 / 4) / β * ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ (d + 2)) ≤
          (BR.card : ℝ) * (C / β * ((2 * R + 1 : ℝ) ^ 2)) := by
        calc (C0 + 1 / 4) / β * ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ (d + 2))
            ≤ (C0 + 1 / 4) / β * ((2 : ℝ) ^ (d + 2) * (2 * (R : ℝ) + 1 : ℝ) ^ (d + 2)) :=
              mul_le_mul_of_nonneg_left h2R_pow_d2 (by positivity)
          _ = (BR.card : ℝ) * (C / β * ((2 * R + 1 : ℝ) ^ 2)) := by
              rw [hBR_card, pow_add]; dsimp [C]; ring
      calc (BR.card : ℝ) * ∑ z ∈ BR, isingTorusTwoPoint (d := d) (k := k) β 0 z
          ≤ ∑ a ∈ B2R, ∑ b ∈ B2R, isingTorusTwoPoint (d := d) (k := k) β a b := havg_le
        _ ≤ _ := hir
        _ ≤ (BR.card : ℝ) * (Kconst / (Fintype.card (IsingDyadicTorus d k) : ℝ)) +
            (BR.card : ℝ) * (C / β * ((2 * R + 1 : ℝ) ^ 2)) := add_le_add hterm1 hterm2
        _ = (BR.card : ℝ) * (Kconst / (Fintype.card (IsingDyadicTorus d k) : ℝ) +
            C / β * ((2 * R + 1 : ℝ) ^ 2)) := by ring
    exact hdom_k.trans (le_of_mul_le_mul_left htot_le hBR_pos)
  -- Pass `n → ∞` to obtain `freePhysTwoPoint d β z`.
  have hlim_n : Tendsto
      (fun n => ∑ z ∈ boxFinset d R,
        (if z = Percolation.origin d then (1 : ℝ) else
          freeBoxTwoPoint d n β (Percolation.origin d) z))
      atTop (nhds (∑ z ∈ boxFinset d R, freePhysTwoPoint d β z)) := by
    refine tendsto_finset_sum_cb (boxFinset d R) fun z _ => ?_
    by_cases hz0 : z = Percolation.origin d
    · subst hz0
      simp only [↓reduceIte, freePhysTwoPoint]
      exact tendsto_const_nhds
    · simp only [ite_eq_right hz0, freePhysTwoPoint]
      simpa [freeBoxTwoPoint, freeTwoPoint] using
        integral_freeMeasure_spinProd_tendsto_freeState d β hβ.le {Percolation.origin d, z}
  exact le_of_tendsto hlim_n (eventually_ge_atTop R |>.mono hbox_le)

/-- **Unconditional critical ball susceptibility upper bound (`d ≥ 3`, integrated `η ≥ 0`):**
for every dimension `d ≥ 3`, there exists `C > 0` such that for every radius `R : ℕ`,
`∑ z ∈ boxFinset d R, freePhysTwoPoint d (Ising.betaC d) z ≤ C / β_c(d) · (2 R + 1)²`. -/
theorem critical_ising_ball_susceptibility_le_dim_ge_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
      ∑ z ∈ boxFinset d R, freePhysTwoPoint d (Ising.betaC d) z ≤
        C / Ising.betaC d * ((2 * R + 1 : ℝ) ^ 2) := by
  obtain ⟨C, hCpos, hsub⟩ := subcritical_ising_ball_susceptibility_le_dim_ge_three hd
  refine ⟨C, hCpos, ?_⟩
  intro R
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d)]
  let betaC := IsingFK.betaC (StatMech.Ising.magnetization d)
  have hbetaC : 0 < betaC := by
    dsimp [betaC]
    rw [isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ d)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ d)
  let b : ℕ → ℝ := fun n => betaC - 1 / (n + 1 : ℝ)
  have hb : Tendsto b atTop (nhds betaC) := by
    simpa [b] using (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (nhds 0)))
  have hlim_lhs : Tendsto (fun n => ∑ z ∈ boxFinset d R, freePhysTwoPoint d (b n) z)
      atTop (nhds (∑ z ∈ boxFinset d R, freePhysTwoPoint d betaC z)) := by
    refine tendsto_finset_sum_cb (boxFinset d R) fun z _ => ?_
    by_cases hz0 : z = Percolation.origin d
    · subst hz0
      simp only [freePhysTwoPoint, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [freePhysTwoPoint, ite_eq_right hz0]
      exact freeTwoPoint_tendsto_fromBelow (d := d) betaC hbetaC (Percolation.origin d) z
  have hlim_rhs : Tendsto (fun n => C / (b n) * ((2 * R + 1 : ℝ) ^ 2))
      atTop (nhds (C / betaC * ((2 * R + 1 : ℝ) ^ 2))) :=
    (tendsto_const_nhds.div hb hbetaC.ne').mul_const _
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [(tendsto_order.mp hb).1 0 hbetaC] with n hbn
  have hlt : b n < betaC := by
    dsimp [b]
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  exact hsub R hbn hlt

/-- **Unconditional critical box total-spin variance upper bound (`d ≥ 3`):**
`⟨(∑_{x ∈ B_R} σ_x)²⟩_{B_R, β_c(d)} ≤ C / β_c(d) · (2 R + 1)^(d + 2)`. -/
theorem critical_ising_box_secondMoment_le_dim_ge_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
      isingExpectation (graphS d (boxFinset d R)) (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d R}, spin s x) ^ 2) ≤
        C / Ising.betaC d * ((2 * R + 1 : ℝ) ^ (d + 2)) := by
  obtain ⟨C0, hC0pos, hball⟩ := critical_ising_ball_susceptibility_le_dim_ge_three hd
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ d)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ d)
  refine ⟨4 * C0, by positivity, ?_⟩
  intro R
  rw [freeBox_totalSpin_secondMoment_eq_sum_freeCorr]
  have hrow : ∀ a : {v // v ∈ boxFinset d R},
      ∑ b : {v // v ∈ boxFinset d R}, freeCorr d (Ising.betaC d) (boxFinset d R) a b ≤
        4 * C0 / Ising.betaC d * ((2 * R + 1 : ℝ) ^ 2) := by
    intro a
    have hsub : (Finset.univ : Finset {v // v ∈ boxFinset d R}).image (fun b => b.1 - a.1) ⊆
        boxFinset d (2 * R) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
      exact sub_mem_boxFinset_two_mul a.2 b.2
    have hphys_nn : ∀ z : Site d, 0 ≤ freePhysTwoPoint d (Ising.betaC d) z := by
      intro z
      by_cases hz : z = Percolation.origin d
      · simp [freePhysTwoPoint, hz]
      · simp only [freePhysTwoPoint, ite_eq_right hz]
        have hlim : Tendsto (fun n => freeBoxTwoPoint d n (Ising.betaC d) (Percolation.origin d) z)
            atTop (nhds (freeTwoPoint d (Ising.betaC d) (Percolation.origin d) z)) := by
          simpa [freeBoxTwoPoint, freeTwoPoint] using
            integral_freeMeasure_spinProd_tendsto_freeState d (Ising.betaC d) hβc_pos.le
              {Percolation.origin d, z}
        obtain ⟨R0, hR0⟩ := Lattice.finite_subset_box ({z} : Set (Site d)) (Set.finite_singleton z)
        refine ge_of_tendsto hlim ?_
        filter_upwards [eventually_ge_atTop R0] with n hn
        have h0n : Percolation.origin d ∈ box d n := origin_mem_box' n
        have hzn : z ∈ box d n := box_mono d hn (hR0 rfl)
        rw [freeBoxTwoPoint_eq_freeCorr_cb _ n _ _ h0n hzn (Ne.symm hz)]
        exact freeCorr_nonneg d hβc_pos.le (boxFinset d n) _ _
    have hball2 := hball (2 * R)
    push_cast at hball2
    calc ∑ b : {v // v ∈ boxFinset d R}, freeCorr d (Ising.betaC d) (boxFinset d R) a b
        ≤ ∑ b : {v // v ∈ boxFinset d R}, freePhysTwoPoint d (Ising.betaC d) (b.1 - a.1) :=
          Finset.sum_le_sum fun b _ =>
            freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset d R) a b
      _ = ∑ z ∈ (Finset.univ : Finset {v // v ∈ boxFinset d R}).image (fun b => b.1 - a.1),
            freePhysTwoPoint d (Ising.betaC d) z := by
          rw [Finset.sum_image (f := fun z => freePhysTwoPoint d (Ising.betaC d) z)]
          intro b₁ _ b₂ _ heq
          exact Subtype.ext (sub_left_inj.mp heq)
      _ ≤ ∑ z ∈ boxFinset d (2 * R), freePhysTwoPoint d (Ising.betaC d) z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hphys_nn z
      _ ≤ C0 / Ising.betaC d * ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 2) := hball2
      _ ≤ 4 * C0 / Ising.betaC d * ((2 * R + 1 : ℝ) ^ 2) := by
          have h1 : (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 2 ≤ 4 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2) := by
            have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
            nlinarith
          calc C0 / Ising.betaC d * ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 2)
              ≤ C0 / Ising.betaC d * (4 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * C0 / Ising.betaC d * ((2 * R + 1 : ℝ) ^ 2) := by ring
  calc ∑ a : {v // v ∈ boxFinset d R},
          ∑ b : {v // v ∈ boxFinset d R}, freeCorr d (Ising.betaC d) (boxFinset d R) a b
      ≤ ∑ _a : {v // v ∈ boxFinset d R},
          (4 * C0 / Ising.betaC d * ((2 * R + 1 : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = ((boxFinset d R).card : ℝ) * (4 * C0 / Ising.betaC d * ((2 * R + 1 : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ = 4 * C0 / Ising.betaC d * ((2 * R + 1 : ℝ) ^ (d + 2)) := by
        rw [boxFinset_card, Nat.cast_pow, pow_add]; push_cast; ring

end CriticalInfraredUpper

/-! ## C. Unconditional Critical Ball-Susceptibility & Box-Variance Lower Bounds (`d ≥ 2`) -/

section CriticalLowerBounds

/-- The `ℓ∞`-shell of radius `r` in `ℤ^d`: `{0}` for `r = 0`, and `B_r \ B_{r-1}` for `r ≥ 1`. -/
noncomputable def boxShell (d r : ℕ) : Finset (Site d) :=
  if r = 0 then {Percolation.origin d} else boxFinset d r \ boxFinset d (r - 1)

lemma boxShell_subset_boxFinset (d r : ℕ) : boxShell d r ⊆ boxFinset d r := by
  unfold boxShell
  split_ifs with hr
  · subst hr
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact origin_mem_boxFinset d 0
  · exact Finset.sdiff_subset

lemma boxShell_disjoint {d r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (boxShell d r₁) (boxShell d r₂) := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact (this hne.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 : x ∈ boxFinset d r₁ := boxShell_subset_boxFinset d r₁ hx1
  have hr2 : r₂ ≠ 0 := by omega
  unfold boxShell at hx2
  rw [ite_eq_right hr2, Finset.mem_sdiff] at hx2
  exact hx2.2 (boxFinset_mono (by omega : r₁ ≤ r₂ - 1) h1)

lemma boundaryEdge_fst_mem_boxShell {d r : ℕ} {e : Site d × Site d}
    (he : e ∈ Percolation.boundaryEdges d (boxFinset d r)) :
    e.1 ∈ boxShell d r := by
  obtain ⟨he1, he2, hadj⟩ := shk_mem_boundaryEdges_iff.mp he
  unfold boxShell
  split_ifs with hr
  · subst hr
    rw [Finset.mem_singleton]
    funext i
    have h := (mem_boxFinset.mp he1) i
    change e.1 i = 0
    omega
  · rw [Finset.mem_sdiff]
    refine ⟨he1, fun hprev => he2 ?_⟩
    obtain ⟨i, b, hib⟩ := adj_exists_dir hadj
    rw [hib, mem_boxFinset]
    have hstep := coordShift_mem_box_succ (mem_boxFinset.mp hprev) i b
    have hle : r - 1 + 1 = r := by omega
    rwa [hle] at hstep

/-- Every site in `ℤ^d` has at most `2 * d` outgoing boundary edges from any set `S`. -/
lemma boundaryEdges_fiber_card_le (d : ℕ) (S : Finset (Site d)) (x : Site d) :
    ((Percolation.boundaryEdges d S).filter (fun e => e.1 = x)).card ≤ 2 * d := by
  let f : Fin d × Bool → Site d × Site d := fun p => (x, coordShift x p.1 (stepSign p.2))
  have hsub : (Percolation.boundaryEdges d S).filter (fun e => e.1 = x) ⊆
      (Finset.univ : Finset (Fin d × Bool)).image f := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨_, _, hadj⟩ := shk_mem_boundaryEdges_iff.mp he.1
    rw [he.2] at hadj
    obtain ⟨i, b, hib⟩ := adj_exists_dir hadj
    refine Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, ?_⟩
    exact Prod.ext he.2.symm hib.symm
  calc ((Percolation.boundaryEdges d S).filter (fun e => e.1 = x)).card
      ≤ ((Finset.univ : Finset (Fin d × Bool)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_image_le
    _ = 2 * d := by simp [mul_comm]

/-- **Unconditional critical shell lower bound (`d ≥ 2`):**
on every shell `boxShell d r`, the sum of finite-box correlations at `β_c(d)` is at least
`1 / (2 d tanh β_c(d))`. -/
theorem critical_ising_shell_sum_ge {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    1 / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) ≤
      ∑ x ∈ boxShell d r, corrOriginInner d (Ising.betaC d) (boxFinset d r) x := by
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd, isingFK_betaC_eq_tildeBetaCIsing hd]
    exact tildeBetaCIsing_pos hd
  have htanh_pos : 0 < Real.tanh (Ising.betaC d) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
  have hphi : 1 ≤ phiIsing d (Ising.betaC d) (boxFinset d r) := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd]
    exact phiIsing_ge_one_at_isingFK_betaC hd (boxFinset d r) (origin_mem_boxFinset d r)
  have hsum_le :
      ∑ e ∈ Percolation.boundaryEdges d (boxFinset d r),
          corrOriginInner d (Ising.betaC d) (boxFinset d r) e.1 ≤
        (2 * d : ℝ) * ∑ x ∈ boxShell d r,
          corrOriginInner d (Ising.betaC d) (boxFinset d r) x := by
    have hfib : ∑ x ∈ boxShell d r,
          ∑ e ∈ (Percolation.boundaryEdges d (boxFinset d r)).filter (fun e => e.1 = x),
            corrOriginInner d (Ising.betaC d) (boxFinset d r) e.1 =
        ∑ e ∈ Percolation.boundaryEdges d (boxFinset d r),
          corrOriginInner d (Ising.betaC d) (boxFinset d r) e.1 :=
      Finset.sum_fiberwise_of_maps_to (fun e he => boundaryEdge_fst_mem_boxShell he) _
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hconst : ∑ e ∈ (Percolation.boundaryEdges d (boxFinset d r)).filter (fun e => e.1 = x),
          corrOriginInner d (Ising.betaC d) (boxFinset d r) e.1 =
        (((Percolation.boundaryEdges d (boxFinset d r)).filter (fun e => e.1 = x)).card : ℝ) *
          corrOriginInner d (Ising.betaC d) (boxFinset d r) x := by
      have hcongr : ∀ e ∈ (Percolation.boundaryEdges d (boxFinset d r)).filter (fun e => e.1 = x),
          corrOriginInner d (Ising.betaC d) (boxFinset d r) e.1 =
            corrOriginInner d (Ising.betaC d) (boxFinset d r) x := fun e he => by
        rw [(Finset.mem_filter.mp he).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcardR :
        (((Percolation.boundaryEdges d (boxFinset d r)).filter (fun e => e.1 = x)).card : ℝ) ≤
          (2 * d : ℝ) := by
      exact_mod_cast boundaryEdges_fiber_card_le d (boxFinset d r) x
    exact mul_le_mul_of_nonneg_right hcardR (corrOriginInner_nonneg d hβc_pos.le _ _)
  unfold phiIsing at hphi
  have hbound : 1 ≤ ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) *
      ∑ x ∈ boxShell d r, corrOriginInner d (Ising.betaC d) (boxFinset d r) x := by
    calc (1 : ℝ)
        ≤ Real.tanh (Ising.betaC d) *
            ∑ e ∈ Percolation.boundaryEdges d (boxFinset d r),
              corrOriginInner d (Ising.betaC d) (boxFinset d r) e.1 := hphi
      _ ≤ Real.tanh (Ising.betaC d) *
            ((2 * d : ℝ) * ∑ x ∈ boxShell d r,
              corrOriginInner d (Ising.betaC d) (boxFinset d r) x) :=
          mul_le_mul_of_nonneg_left hsum_le htanh_pos.le
      _ = ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) *
            ∑ x ∈ boxShell d r, corrOriginInner d (Ising.betaC d) (boxFinset d r) x := by ring
  have hd_pos : (0 : ℝ) < (2 * d : ℝ) * Real.tanh (Ising.betaC d) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  exact (div_le_iff₀ hd_pos).mpr (by linarith)

/-- **Unconditional critical finite-box & infinite-volume ball susceptibility lower bound
(`d ≥ 2`, integrated `η ≤ 1`):**
for every dimension `d ≥ 2` and every radius `R : ℕ`,
`(R + 1) / (2 d tanh β_c(d)) ≤ ∑ z ∈ B_R, corrOriginInner d β_c(d) B_R z ≤ ∑ z ∈ B_R, G_{β_c}(z)`.
-/
theorem critical_ising_ball_susceptibility_ge {d : ℕ} (hd : 2 ≤ d) (R : ℕ) :
    ((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) ≤
      ∑ z ∈ boxFinset d R, corrOriginInner d (Ising.betaC d) (boxFinset d R) z ∧
    ∑ z ∈ boxFinset d R, corrOriginInner d (Ising.betaC d) (boxFinset d R) z ≤
      ∑ z ∈ boxFinset d R, freePhysTwoPoint d (Ising.betaC d) z := by
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd, isingFK_betaC_eq_tildeBetaCIsing hd]
    exact tildeBetaCIsing_pos hd
  constructor
  · have hdisj : Set.PairwiseDisjoint (↑(Finset.range (R + 1)) : Set ℕ) (boxShell d) := by
      intro r₁ _ r₂ _ hne
      exact boxShell_disjoint hne
    have hsub : (Finset.range (R + 1)).biUnion (boxShell d) ⊆ boxFinset d R := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩
      exact boxFinset_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
        (boxShell_subset_boxFinset d r hxr)
    calc ((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d))
        = ∑ _r ∈ Finset.range (R + 1), 1 / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; ring
      _ ≤ ∑ r ∈ Finset.range (R + 1),
            ∑ x ∈ boxShell d r, corrOriginInner d (Ising.betaC d) (boxFinset d r) x :=
          Finset.sum_le_sum fun r _ => critical_ising_shell_sum_ge hd r
      _ ≤ ∑ r ∈ Finset.range (R + 1),
            ∑ x ∈ boxShell d r, corrOriginInner d (Ising.betaC d) (boxFinset d R) x := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun x hxr => ?_
          have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hxr' : x ∈ boxFinset d r := boxShell_subset_boxFinset d r hxr
          have hxR : x ∈ boxFinset d R := boxFinset_mono hrR hxr'
          unfold corrOriginInner
          rw [dite_eq_left (origin_mem_boxFinset d r), dite_eq_left hxr',
            dite_eq_left (origin_mem_boxFinset d R), dite_eq_left hxR]
          exact freeCorr_mono_subset hβc_pos.le (boxFinset_mono hrR)
            ⟨Percolation.origin d, origin_mem_boxFinset d r⟩ ⟨x, hxr'⟩
      _ = ∑ x ∈ (Finset.range (R + 1)).biUnion (boxShell d),
            corrOriginInner d (Ising.betaC d) (boxFinset d R) x :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ z ∈ boxFinset d R, corrOriginInner d (Ising.betaC d) (boxFinset d R) z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
            corrOriginInner_nonneg d hβc_pos.le _ _
  · refine Finset.sum_le_sum fun z hz => ?_
    unfold corrOriginInner
    rw [dite_eq_left (origin_mem_boxFinset d R), dite_eq_left hz]
    have hle := freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset d R)
      ⟨Percolation.origin d, origin_mem_boxFinset d R⟩ ⟨z, hz⟩
    have hsub : z - Percolation.origin d = z := by
      funext i; change z i - 0 = z i; ring
    simpa [hsub] using hle

/-- **Unconditional critical box total-spin variance lower bound (`d ≥ 2`):**
on the critical free-boundary box `B_{2 R}` at exact `β = β_c(d)`,
`((2 R + 1)^d * (R + 1)) / (2 d tanh β_c(d)) ≤ ⟨(∑_{x ∈ B_{2R}} σ_x)²⟩_{B_{2R}, β_c(d)}`. -/
theorem critical_ising_box_secondMoment_ge {d : ℕ} (hd : 2 ≤ d) (R : ℕ) :
    ((2 * R + 1 : ℝ) ^ d * ((R : ℝ) + 1)) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) ≤
      isingExpectation (graphS d (boxFinset d (2 * R))) (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2) := by
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd, isingFK_betaC_eq_tildeBetaCIsing hd]
    exact tildeBetaCIsing_pos hd
  have hinner_ge : ((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) ≤
      ∑ z : {v // v ∈ boxFinset d R},
        freeCorr d (Ising.betaC d) (boxFinset d R)
          ⟨Percolation.origin d, origin_mem_boxFinset d R⟩ z := by
    have h1 := (critical_ising_ball_susceptibility_ge hd R).1
    refine h1.trans_eq ?_
    rw [← Finset.sum_coe_sort (boxFinset d R)]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold corrOriginInner
    rw [dite_eq_left (origin_mem_boxFinset d R), dite_eq_left z.2]
  rw [freeBox_totalSpin_secondMoment_eq_sum_freeCorr]
  -- Restrict outer sum to `a ∈ B_R ⊆ B_{2R}` and inner sum to `b ∈ a + B_R ⊆ B_{2R}`.
  let inner : Finset {v // v ∈ boxFinset d (2 * R)} :=
    Finset.univ.filter fun a => a.1 ∈ boxFinset d R
  have hinner_card : inner.card = (2 * R + 1) ^ d := by
    have hbij : inner.card = (boxFinset d R).card := by
      refine Finset.card_bij (fun a _ => a.1) (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a₁ _ a₂ _ h => Subtype.ext h) ?_
      intro x hx
      exact ⟨⟨x, boxFinset_mono (by omega : R ≤ 2 * R) hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [hbij, boxFinset_card]
  have hrow_ge : ∀ a ∈ inner,
      ∑ z : {v // v ∈ boxFinset d R},
        freeCorr d (Ising.betaC d) (boxFinset d R)
          ⟨Percolation.origin d, origin_mem_boxFinset d R⟩ z ≤
      ∑ b : {v // v ∈ boxFinset d (2 * R)},
        freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b := by
    intro a ha
    have haR : a.1 ∈ boxFinset d R := (Finset.mem_filter.mp ha).2
    let f : {v // v ∈ boxFinset d R} → {v // v ∈ boxFinset d (2 * R)} :=
      fun z => ⟨z.1 + a.1, by
        rw [add_comm]; exact add_mem_boxFinset_two_mul haR z.2⟩
    have hfinj : Function.Injective f := fun z₁ z₂ h => by
      have hv : z₁.1 + a.1 = z₂.1 + a.1 := congrArg Subtype.val h
      exact Subtype.ext (add_right_cancel hv)
    have hsub_tr : (boxFinset d R).image (fun x => x + a.1) ⊆ boxFinset d (2 * R) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [add_comm]; exact add_mem_boxFinset_two_mul haR hx
    calc ∑ z : {v // v ∈ boxFinset d R},
            freeCorr d (Ising.betaC d) (boxFinset d R)
              ⟨Percolation.origin d, origin_mem_boxFinset d R⟩ z
        = ∑ z : {v // v ∈ boxFinset d R},
            freeCorr d (Ising.betaC d) ((boxFinset d R).image (fun x => x + a.1))
              ⟨Percolation.origin d + a.1, Finset.mem_image_of_mem _ (origin_mem_boxFinset d R)⟩
              ⟨z.1 + a.1, Finset.mem_image_of_mem _ z.2⟩ := by
            refine Finset.sum_congr rfl fun z _ =>
              (freeCorr_translate (Ising.betaC d) (boxFinset d R) a.1 _ z).symm
      _ ≤ ∑ z : {v // v ∈ boxFinset d R},
            freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a (f z) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have hle := freeCorr_mono_subset hβc_pos.le hsub_tr
              ⟨Percolation.origin d + a.1, Finset.mem_image_of_mem _ (origin_mem_boxFinset d R)⟩
              ⟨z.1 + a.1, Finset.mem_image_of_mem _ z.2⟩
            have ha_eq : (⟨Percolation.origin d + a.1,
                hsub_tr (Finset.mem_image_of_mem _ (origin_mem_boxFinset d R))⟩ :
                {v // v ∈ boxFinset d (2 * R)}) = a := by
              apply Subtype.ext; funext i; change 0 + a.1 i = a.1 i; ring
            simpa only [ha_eq, f] using hle
      _ = ∑ b ∈ Finset.univ.image f,
            freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b := by
            rw [Finset.sum_image (f := fun b =>
                freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b)
              (fun _ _ _ _ h => hfinj h)]
      _ ≤ ∑ b : {v // v ∈ boxFinset d (2 * R)},
            freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
              freeCorr_nonneg d hβc_pos.le _ _ _
  calc ((2 * R + 1 : ℝ) ^ d * ((R : ℝ) + 1)) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d))
      = (inner.card : ℝ) * (((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d))) := by
          rw [hinner_card, Nat.cast_pow]; push_cast; ring
    _ = ∑ _a ∈ inner, (((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ inner, ∑ b : {v // v ∈ boxFinset d (2 * R)},
          freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b :=
          Finset.sum_le_sum fun a ha => hinner_ge.trans (hrow_ge a ha)
    _ ≤ ∑ a : {v // v ∈ boxFinset d (2 * R)}, ∑ b : {v // v ∈ boxFinset d (2 * R)},
          freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
            Finset.sum_nonneg fun b _ => freeCorr_nonneg d hβc_pos.le _ _ _

end CriticalLowerBounds

/-! ## D. Unconditional Critical Box Tree-Graph Bound, Critical Gaussian CLT & Mean-Field `γ ≥ 1` -/

section CriticalTrivialityAndGamma

/-- **Unconditional critical box 4th-cumulant numerator bound (`d ≥ 3`):**
for every `d ≥ 3`, there exists `C > 0` such that at **exact** criticality `β = β_c(d)` and for
every radius `R : ℕ`, the unnormalized 4th cumulant of the total spin `M_{B_R}` on `boxFinset d R`
obeys `0 ≤ 3 ⟨M_{B_R}²⟩² - ⟨M_{B_R}⁴⟩ ≤ C · (2 R + 1)^(d + 8)`. -/
theorem critical_ising_box_fourth_cumulant_numerator_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
      let G := graphS d (boxFinset d R)
      let m2 := isingExpectation G (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d R}, spin s x) ^ 2)
      let m4 := isingExpectation G (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d R}, spin s x) ^ 4)
      0 ≤ 3 * m2 ^ 2 - m4 ∧
      3 * m2 ^ 2 - m4 ≤ C * ((2 * R + 1 : ℝ) ^ (d + 8)) := by
  obtain ⟨C0, hC0pos, hball⟩ := critical_ising_ball_susceptibility_le_dim_ge_three hd
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ d)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ d)
  let K : ℝ := 4 * C0 / Ising.betaC d
  have hKpos : 0 < K := by dsimp [K]; positivity
  refine ⟨2 * K ^ 4, by positivity, ?_⟩
  intro R
  dsimp only
  let G := graphS d (boxFinset d R)
  have hblk := block_spin_fourth_cumulant_le_treeGraph G hβc_pos.le
    (fun e _ => unitEdgeCoupling_nonneg G e) (f := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [one_mul, ← isingExpectation_eq_expectationObsJ_unitEdge] at hblk
  refine ⟨hblk.1, ?_⟩
  have hrow : ∀ u : {v // v ∈ boxFinset d R},
      ∑ x : {v // v ∈ boxFinset d R}, twoPt G (Ising.betaC d) (unitEdgeCoupling G) x u ≤
        K * ((2 * R + 1 : ℝ) ^ 2) := by
    intro u
    dsimp only [G]
    simp_rw [twoPt_graphS_unitEdge_eq_freeCorr]
    have hsub : (Finset.univ : Finset {v // v ∈ boxFinset d R}).image (fun x => u.1 - x.1) ⊆
        boxFinset d (2 * R) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      exact sub_mem_boxFinset_two_mul x.2 u.2
    have hphys_nn : ∀ z : Site d, 0 ≤ freePhysTwoPoint d (Ising.betaC d) z := by
      intro z
      by_cases hz : z = Percolation.origin d
      · simp [freePhysTwoPoint, hz]
      · simp only [freePhysTwoPoint, ite_eq_right hz]
        have hlim : Tendsto (fun n => freeBoxTwoPoint d n (Ising.betaC d) (Percolation.origin d) z)
            atTop (nhds (freeTwoPoint d (Ising.betaC d) (Percolation.origin d) z)) := by
          simpa [freeBoxTwoPoint, freeTwoPoint] using
            integral_freeMeasure_spinProd_tendsto_freeState d (Ising.betaC d) hβc_pos.le
              {Percolation.origin d, z}
        obtain ⟨R0, hR0⟩ := Lattice.finite_subset_box ({z} : Set (Site d)) (Set.finite_singleton z)
        refine ge_of_tendsto hlim ?_
        filter_upwards [eventually_ge_atTop R0] with n hn
        have h0n : Percolation.origin d ∈ box d n := origin_mem_box' n
        have hzn : z ∈ box d n := box_mono d hn (hR0 rfl)
        rw [freeBoxTwoPoint_eq_freeCorr_cb _ n _ _ h0n hzn (Ne.symm hz)]
        exact freeCorr_nonneg d hβc_pos.le (boxFinset d n) _ _
    have hball2 := hball (2 * R)
    push_cast at hball2
    calc ∑ x : {v // v ∈ boxFinset d R}, freeCorr d (Ising.betaC d) (boxFinset d R) x u
        ≤ ∑ x : {v // v ∈ boxFinset d R}, freePhysTwoPoint d (Ising.betaC d) (u.1 - x.1) :=
          Finset.sum_le_sum fun x _ =>
            freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset d R) x u
      _ = ∑ z ∈ (Finset.univ : Finset {v // v ∈ boxFinset d R}).image (fun x => u.1 - x.1),
            freePhysTwoPoint d (Ising.betaC d) z := by
          rw [Finset.sum_image (f := fun z => freePhysTwoPoint d (Ising.betaC d) z)]
          intro x₁ _ x₂ _ heq
          exact Subtype.ext (sub_right_inj.mp heq)
      _ ≤ ∑ z ∈ boxFinset d (2 * R), freePhysTwoPoint d (Ising.betaC d) z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hphys_nn z
      _ ≤ C0 / Ising.betaC d * ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 2) := hball2
      _ ≤ K * ((2 * R + 1 : ℝ) ^ 2) := by
          have h1 : (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 2 ≤ 4 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2) := by
            have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
            nlinarith
          calc C0 / Ising.betaC d * ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 2)
              ≤ C0 / Ising.betaC d * (4 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = K * ((2 * R + 1 : ℝ) ^ 2) := by dsimp [K]; ring
  have hrow_nn : ∀ u : {v // v ∈ boxFinset d R},
      0 ≤ ∑ x : {v // v ∈ boxFinset d R}, twoPt G (Ising.betaC d) (unitEdgeCoupling G) x u :=
    fun u => Finset.sum_nonneg fun x _ => by
      rw [twoPt_graphS_unitEdge_eq_freeCorr]
      exact freeCorr_nonneg d hβc_pos.le _ _ _
  calc _ ≤ 2 * ∑ u : {v // v ∈ boxFinset d R},
            (∑ x : {v // v ∈ boxFinset d R},
              twoPt G (Ising.betaC d) (unitEdgeCoupling G) x u) ^ 4 := hblk.2
    _ ≤ 2 * ∑ _u : {v // v ∈ boxFinset d R}, (K * ((2 * R + 1 : ℝ) ^ 2)) ^ 4 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by norm_num)
          exact pow_le_pow_left₀ (hrow_nn u) (hrow u) 4
    _ = 2 * (((boxFinset d R).card : ℝ) * (K * ((2 * R + 1 : ℝ) ^ 2)) ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ = (2 * K ^ 4) * ((2 * R + 1 : ℝ) ^ (d + 8)) := by
          rw [boxFinset_card, Nat.cast_pow, pow_add]; push_cast; ring

/-- **100% Unconditional `d ≥ 7` critical free-box 4th-cumulant vanishing (`O(R^{-(d-6)}) → 0`):**
at **exact** criticality `β = β_c(d)` in every dimension `d ≥ 7`, the normalized 4th cumulant of
the total spin on critical free-boundary boxes `B_{2 R}` vanishes at rate `O((2 R + 1)^{-(d-6)})`.
-/
theorem critical_ising_box_fourth_cumulant_tendsto_zero_dim_ge_seven {d : ℕ} (hd : 7 ≤ d) :
    (∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
      let G := graphS d (boxFinset d (2 * R))
      let m2 := isingExpectation G (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
      let m4 := isingExpectation G (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 4)
      0 ≤ (3 * m2 ^ 2 - m4) / m2 ^ 2 ∧
      (3 * m2 ^ 2 - m4) / m2 ^ 2 ≤ C / ((2 * R + 1 : ℝ) ^ (d - 6))) ∧
    Tendsto
      (fun R : ℕ =>
        let G := graphS d (boxFinset d (2 * R))
        let m2 := isingExpectation G (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
  obtain ⟨Cnum, hCnum, hnum⟩ := critical_ising_box_fourth_cumulant_numerator_le (d := d) (by omega)
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ d)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ d)
  have htanh_pos : 0 < Real.tanh (Ising.betaC d) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
  let c0 : ℝ := 1 / (4 * (d : ℝ) * Real.tanh (Ising.betaC d))
  have hc0_pos : 0 < c0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    dsimp [c0]; positivity
  let C : ℝ := (Cnum * (2 : ℝ) ^ (d + 8)) / c0 ^ 2
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hpt : ∀ R : ℕ,
      let G := graphS d (boxFinset d (2 * R))
      let m2 := isingExpectation G (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
      let m4 := isingExpectation G (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 4)
      0 ≤ (3 * m2 ^ 2 - m4) / m2 ^ 2 ∧
      (3 * m2 ^ 2 - m4) / m2 ^ 2 ≤ C / ((2 * R + 1 : ℝ) ^ (d - 6)) := by
    intro R
    dsimp only
    set G := graphS d (boxFinset d (2 * R))
    set m2 := isingExpectation G (Ising.betaC d) 0
      (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
    set m4 := isingExpectation G (Ising.betaC d) 0
      (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 4)
    have hN := hnum (2 * R)
    push_cast at hN
    refine ⟨div_nonneg hN.1 (sq_nonneg _), ?_⟩
    -- Lower bound `m2 ≥ c0 * (2 R + 1)^(d + 1)` using `2 R + 1 ≤ 2 (R + 1)`.
    have hm2_ge : c0 * ((2 * R + 1 : ℝ) ^ (d + 1)) ≤ m2 := by
      have h1 := critical_ising_box_secondMoment_ge (d := d) (by omega : 2 ≤ d) R
      have h2R1 : (2 * R + 1 : ℝ) / 2 ≤ (R : ℝ) + 1 := by linarith
      calc c0 * ((2 * R + 1 : ℝ) ^ (d + 1))
          = ((2 * R + 1 : ℝ) ^ d * ((2 * R + 1 : ℝ) / 2)) /
              ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) := by
              rw [pow_succ]; dsimp [c0]; ring
        _ ≤ ((2 * R + 1 : ℝ) ^ d * ((R : ℝ) + 1)) /
              ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) := by
              have hden : 0 < (2 * d : ℝ) * Real.tanh (Ising.betaC d) := by
                have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
                positivity
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2R1 (by positivity)) hden.le
        _ ≤ m2 := h1
    have h4R_le : (2 * (2 * (R : ℝ)) + 1 : ℝ) ≤ 2 * (2 * (R : ℝ) + 1 : ℝ) := by linarith
    have hnum_le : 3 * m2 ^ 2 - m4 ≤ (Cnum * (2 : ℝ) ^ (d + 8)) * ((2 * R + 1 : ℝ) ^ (d + 8)) := by
      have hpow : (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ (d + 8) ≤
          (2 : ℝ) ^ (d + 8) * ((2 * (R : ℝ) + 1 : ℝ) ^ (d + 8)) := by
        calc (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ (d + 8)
            ≤ (2 * (2 * (R : ℝ) + 1 : ℝ)) ^ (d + 8) := pow_le_pow_left₀ (by positivity) h4R_le _
          _ = (2 : ℝ) ^ (d + 8) * ((2 * (R : ℝ) + 1 : ℝ) ^ (d + 8)) := mul_pow _ _ _
      calc 3 * m2 ^ 2 - m4
          ≤ Cnum * ((2 * (2 * (R : ℝ)) + 1 : ℝ) ^ (d + 8)) := hN.2
        _ ≤ Cnum * ((2 : ℝ) ^ (d + 8) * ((2 * (R : ℝ) + 1 : ℝ) ^ (d + 8))) :=
            mul_le_mul_of_nonneg_left hpow hCnum.le
        _ = (Cnum * (2 : ℝ) ^ (d + 8)) * ((2 * R + 1 : ℝ) ^ (d + 8)) := by ring
    have hlow_pos : 0 < c0 * ((2 * R + 1 : ℝ) ^ (d + 1)) := by positivity
    have hsq_ge : (c0 * ((2 * R + 1 : ℝ) ^ (d + 1))) ^ 2 ≤ m2 ^ 2 :=
      pow_le_pow_left₀ hlow_pos.le hm2_ge 2
    calc (3 * m2 ^ 2 - m4) / m2 ^ 2
        ≤ ((Cnum * (2 : ℝ) ^ (d + 8)) * ((2 * R + 1 : ℝ) ^ (d + 8))) /
            (c0 * ((2 * R + 1 : ℝ) ^ (d + 1))) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hlow_pos) hsq_ge
      _ = C / ((2 * R + 1 : ℝ) ^ (d - 6)) := by
          have hpow_eq : ((2 * R + 1 : ℝ) ^ (d + 1)) ^ 2 =
              (2 * R + 1 : ℝ) ^ (d + 8) * (2 * R + 1 : ℝ) ^ (d - 6) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          have hRne : (2 * R + 1 : ℝ) ≠ 0 := by positivity
          rw [mul_pow, hpow_eq]
          dsimp [C]
          field_simp [hc0_pos.ne', pow_ne_zero (d + 8) hRne, pow_ne_zero (d - 6) hRne]
  refine ⟨⟨C, hCpos, hpt⟩, ?_⟩
  have h2R_atTop : Tendsto (fun R : ℕ => (2 * R + 1 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun R : ℕ => (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun R => by linarith : ∀ R : ℕ, (R : ℝ) ≤ (2 * R + 1 : ℝ)) h1
  have hpow_atTop : Tendsto (fun R : ℕ => (2 * R + 1 : ℝ) ^ (d - 6)) atTop atTop :=
    (tendsto_pow_atTop (by omega : d - 6 ≠ 0)).comp h2R_atTop
  exact squeeze_zero' (Eventually.of_forall fun R => (hpt R).1)
    (Eventually.of_forall fun R => (hpt R).2)
    (tendsto_const_nhds.div_atTop hpow_atTop)

private lemma critical_ising_box_secondMoment_tendsto_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto
      (fun R : ℕ => isingExpectation (graphS d (boxFinset d (2 * R))) (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2))
      atTop atTop := by
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd, isingFK_betaC_eq_tildeBetaCIsing hd]
    exact tildeBetaCIsing_pos hd
  have htanh_pos : 0 < Real.tanh (Ising.betaC d) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
  have hden_pos : 0 < (2 * d : ℝ) * Real.tanh (Ising.betaC d) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hlin : Tendsto (fun R : ℕ => ((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)))
      atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hden_pos
  refine tendsto_atTop_mono (fun R => ?_) hlin
  have h1 : (1 : ℝ) ≤ (2 * R + 1 : ℝ) ^ d := one_le_pow₀ (by linarith)
  have hge : ((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) ≤
      ((2 * R + 1 : ℝ) ^ d * ((R : ℝ) + 1)) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) :=
    div_le_div_of_nonneg_right
      (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (R : ℝ) + 1))
      hden_pos.le
  exact hge.trans (critical_ising_box_secondMoment_ge hd R)

/-- **100% Unconditional `d ≥ 7` critical Ising Gaussian Central Limit Theorem at `β = β_c(d)`:**
for every dimension `d ≥ 7` and every `t : ℝ`, the rescaled total spin
`M_{B_{2R}} / √⟨M_{B_{2R}}²⟩` on critical free-boundary boxes `B_{2 R}` at **exact**
`β = Ising.betaC d` converges in characteristic function to the exact standard Gaussian `N(0, 1)`:
`⟨cos (t · M_{B_{2R}} / √⟨M_{B_{2R}}²⟩)⟩_{B_{2R}, β_c(d)} → exp (-t² / 2)` as `R → ∞`. -/
theorem critical_ising_box_gaussian_clt_dim_ge_seven {d : ℕ} (hd : 7 ≤ d) (t : ℝ) :
    Tendsto
      (fun R : ℕ =>
        let G := graphS d (boxFinset d (2 * R))
        let m2 := isingExpectation G (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
        totalSpinCharFun G (Ising.betaC d) (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ d)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ d)
  have : ∀ R : ℕ, Nonempty {v // v ∈ boxFinset d (2 * R)} :=
    fun R => ⟨⟨Percolation.origin d, origin_mem_boxFinset d (2 * R)⟩⟩
  exact newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero
    (fun R => {v // v ∈ boxFinset d (2 * R)}) (fun R => graphS d (boxFinset d (2 * R)))
    (fun _ => Ising.betaC d) (fun _ => hβc_pos.le)
    (critical_ising_box_secondMoment_tendsto_atTop (by omega))
    (critical_ising_box_fourth_cumulant_tendsto_zero_dim_ge_seven hd).2 t

/-- **Sharp `d ≥ 5` critical Ising box Gaussian CLT under box-doubling regularity:**
for every `d ≥ 5`, if the critical infinite-volume ball susceptibility on `B_{4 R}` is bounded by a
constant multiple `C_dbl` of the finite-box ball susceptibility on `B_R` (no lower bound on the
anomalous-dimension exponent is needed!), then at **exact** `β = Ising.betaC d`:
1. The normalized 4th cumulant vanishes at rate `O((2 R + 1)^{-(d - 4)}) → 0`, and
2. For every `t : ℝ`, `⟨cos (t · M_{B_{2R}} / √⟨M_{B_{2R}}²⟩)⟩_{B_{2R}, β_c(d)} → exp (-t² / 2)`. -/
theorem critical_ising_box_gaussian_clt_dim_ge_five_of_doubling {d : ℕ} (hd : 5 ≤ d)
    {C_dbl : ℝ} (hCdbl : 0 < C_dbl)
    (hdbl : ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset d (4 * R), freePhysTwoPoint d (Ising.betaC d) z ≤
        C_dbl * ∑ z ∈ boxFinset d R,
          corrOriginInner d (Ising.betaC d) (boxFinset d R) z) :
    Tendsto
      (fun R : ℕ =>
        let G := graphS d (boxFinset d (2 * R))
        let m2 := isingExpectation G (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) ∧
    ∀ t : ℝ, Tendsto
      (fun R : ℕ =>
        let G := graphS d (boxFinset d (2 * R))
        let m2 := isingExpectation G (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
        totalSpinCharFun G (Ising.betaC d) (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  obtain ⟨C0, hC0pos, hball⟩ :=
    critical_ising_ball_susceptibility_le_dim_ge_three (d := d) (by omega)
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ d)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ d)
  have : ∀ R : ℕ, Nonempty {v // v ∈ boxFinset d (2 * R)} :=
    fun R => ⟨⟨Percolation.origin d, origin_mem_boxFinset d (2 * R)⟩⟩
  have hcum_zero : Tendsto
      (fun R : ℕ =>
        let G := graphS d (boxFinset d (2 * R))
        let m2 := isingExpectation G (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC d) 0
          (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
    let K : ℝ := 2 * (2 : ℝ) ^ d * C_dbl ^ 2 * (16 * C0 / Ising.betaC d) ^ 2
    have h2R_atTop : Tendsto (fun R : ℕ => (2 * R + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun R => by linarith : ∀ R : ℕ, (R : ℝ) ≤ (2 * R + 1 : ℝ))
        tendsto_natCast_atTop_atTop
    have hpow_atTop : Tendsto (fun R : ℕ => (2 * R + 1 : ℝ) ^ (d - 4)) atTop atTop :=
      (tendsto_pow_atTop (by omega : d - 4 ≠ 0)).comp h2R_atTop
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop hpow_atTop :
        Tendsto (fun R : ℕ => K / ((2 * R + 1 : ℝ) ^ (d - 4))) atTop (nhds 0))
    · refine Eventually.of_forall fun R => ?_
      dsimp only
      let G := graphS d (boxFinset d (2 * R))
      have hblk := block_spin_fourth_cumulant_le_treeGraph G hβc_pos.le
        (fun e _ => unitEdgeCoupling_nonneg G e) (f := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      simp only [one_mul, ← isingExpectation_eq_expectationObsJ_unitEdge] at hblk
      exact div_nonneg hblk.1 (sq_nonneg _)
    · filter_upwards [hdbl] with R hR
      dsimp only
      set G := graphS d (boxFinset d (2 * R))
      set m2 := isingExpectation G (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 2)
      set m4 := isingExpectation G (Ising.betaC d) 0
        (fun s => (∑ x : {v // v ∈ boxFinset d (2 * R)}, spin s x) ^ 4)
      set α := ∑ z ∈ boxFinset d (4 * R), freePhysTwoPoint d (Ising.betaC d) z
      set βR := ∑ z ∈ boxFinset d R, corrOriginInner d (Ising.betaC d) (boxFinset d R) z
      have hβR_pos : 0 < βR := by
        have h1 := (critical_ising_ball_susceptibility_ge (d := d) (by omega) R).1
        have htanh_pos : 0 < Real.tanh (Ising.betaC d) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
        have hd_pos : (0 : ℝ) < (2 * d : ℝ) * Real.tanh (Ising.betaC d) := by
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          positivity
        exact lt_of_lt_of_le (by positivity) h1
      -- Step 1: `m2 ≥ (2 R + 1)^d * βR` by translating `B_R` inside `B_{2 R}`.
      have hm2_ge : ((2 * R + 1 : ℝ) ^ d) * βR ≤ m2 := by
        rw [show m2 = ∑ a : {v // v ∈ boxFinset d (2 * R)},
            ∑ b : {v // v ∈ boxFinset d (2 * R)},
              freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b from
          freeBox_totalSpin_secondMoment_eq_sum_freeCorr d (boxFinset d (2 * R)) (Ising.betaC d)]
        let inner : Finset {v // v ∈ boxFinset d (2 * R)} :=
          Finset.univ.filter fun a => a.1 ∈ boxFinset d R
        have hinner_card : inner.card = (2 * R + 1) ^ d := by
          have hbij : inner.card = (boxFinset d R).card := by
            refine Finset.card_bij (fun a _ => a.1) (fun a ha => (Finset.mem_filter.mp ha).2)
              (fun a₁ _ a₂ _ h => Subtype.ext h) ?_
            intro x hx
            exact ⟨⟨x, boxFinset_mono (by omega : R ≤ 2 * R) hx⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          rw [hbij, boxFinset_card]
        have hβR_eq : βR = ∑ z : {v // v ∈ boxFinset d R},
            freeCorr d (Ising.betaC d) (boxFinset d R)
              ⟨Percolation.origin d, origin_mem_boxFinset d R⟩ z := by
          dsimp [βR]
          rw [← Finset.sum_coe_sort (boxFinset d R)]
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold corrOriginInner
          rw [dite_eq_left (origin_mem_boxFinset d R), dite_eq_left z.2]
        have hrow_ge : ∀ a ∈ inner, βR ≤
            ∑ b : {v // v ∈ boxFinset d (2 * R)},
              freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b := by
          intro a ha
          rw [hβR_eq]
          have haR : a.1 ∈ boxFinset d R := (Finset.mem_filter.mp ha).2
          let f : {v // v ∈ boxFinset d R} → {v // v ∈ boxFinset d (2 * R)} :=
            fun z => ⟨z.1 + a.1, by rw [add_comm]; exact add_mem_boxFinset_two_mul haR z.2⟩
          have hfinj : Function.Injective f := fun z₁ z₂ h =>
            Subtype.ext (add_right_cancel (congrArg Subtype.val h))
          have hsub_tr : (boxFinset d R).image (fun x => x + a.1) ⊆ boxFinset d (2 * R) := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            rw [add_comm]; exact add_mem_boxFinset_two_mul haR hx
          calc ∑ z : {v // v ∈ boxFinset d R},
                  freeCorr d (Ising.betaC d) (boxFinset d R)
                    ⟨Percolation.origin d, origin_mem_boxFinset d R⟩ z
              = ∑ z : {v // v ∈ boxFinset d R},
                  freeCorr d (Ising.betaC d) ((boxFinset d R).image (fun x => x + a.1))
                    ⟨Percolation.origin d + a.1,
                      Finset.mem_image_of_mem _ (origin_mem_boxFinset d R)⟩
                    ⟨z.1 + a.1, Finset.mem_image_of_mem _ z.2⟩ :=
                  Finset.sum_congr rfl fun z _ =>
                    (freeCorr_translate (Ising.betaC d) (boxFinset d R) a.1 _ z).symm
            _ ≤ ∑ z : {v // v ∈ boxFinset d R},
                  freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a (f z) := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  have hle := freeCorr_mono_subset hβc_pos.le hsub_tr
                    ⟨Percolation.origin d + a.1,
                      Finset.mem_image_of_mem _ (origin_mem_boxFinset d R)⟩
                    ⟨z.1 + a.1, Finset.mem_image_of_mem _ z.2⟩
                  have ha_eq : (⟨Percolation.origin d + a.1,
                      hsub_tr (Finset.mem_image_of_mem _ (origin_mem_boxFinset d R))⟩ :
                      {v // v ∈ boxFinset d (2 * R)}) = a := by
                    apply Subtype.ext; funext i; change 0 + a.1 i = a.1 i; ring
                  simpa only [ha_eq, f] using hle
            _ = ∑ b ∈ Finset.univ.image f,
                  freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b :=
                  (Finset.sum_image (f := fun b =>
                    freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b)
                    (fun _ _ _ _ h => hfinj h)).symm
            _ ≤ ∑ b : {v // v ∈ boxFinset d (2 * R)},
                  freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
                    freeCorr_nonneg d hβc_pos.le _ _ _
        calc ((2 * R + 1 : ℝ) ^ d) * βR
            = (inner.card : ℝ) * βR := by rw [hinner_card, Nat.cast_pow]; push_cast; rfl
          _ = ∑ _a ∈ inner, βR := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ inner, ∑ b : {v // v ∈ boxFinset d (2 * R)},
                freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) a b :=
              Finset.sum_le_sum hrow_ge
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
              Finset.sum_nonneg fun b _ => freeCorr_nonneg d hβc_pos.le _ _ _
      -- Step 2: numerator `≤ 2 * (4 R + 1)^d * α^4`.
      have hblk := block_spin_fourth_cumulant_le_treeGraph G hβc_pos.le
        (fun e _ => unitEdgeCoupling_nonneg G e) (f := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      simp only [one_mul, ← isingExpectation_eq_expectationObsJ_unitEdge] at hblk
      have hrow_le_α : ∀ u : {v // v ∈ boxFinset d (2 * R)},
          ∑ x : {v // v ∈ boxFinset d (2 * R)},
            twoPt G (Ising.betaC d) (unitEdgeCoupling G) x u ≤ α := by
        intro u
        dsimp only [G]
        simp_rw [twoPt_graphS_unitEdge_eq_freeCorr]
        have hsub : (Finset.univ : Finset {v // v ∈ boxFinset d (2 * R)}).image
            (fun x => u.1 - x.1) ⊆ boxFinset d (4 * R) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
          simpa [show 2 * (2 * R) = 4 * R by omega] using sub_mem_boxFinset_two_mul x.2 u.2
        have hphys_nn : ∀ z : Site d, 0 ≤ freePhysTwoPoint d (Ising.betaC d) z := by
          intro z
          by_cases hz : z = Percolation.origin d
          · simp [freePhysTwoPoint, hz]
          · simp only [freePhysTwoPoint, ite_eq_right hz]
            have hlim : Tendsto
                (fun n => freeBoxTwoPoint d n (Ising.betaC d) (Percolation.origin d) z)
                atTop (nhds (freeTwoPoint d (Ising.betaC d) (Percolation.origin d) z)) := by
              simpa [freeBoxTwoPoint, freeTwoPoint] using
                integral_freeMeasure_spinProd_tendsto_freeState d (Ising.betaC d) hβc_pos.le
                  {Percolation.origin d, z}
            obtain ⟨R0, hR0⟩ :=
              Lattice.finite_subset_box ({z} : Set (Site d)) (Set.finite_singleton z)
            refine ge_of_tendsto hlim ?_
            filter_upwards [eventually_ge_atTop R0] with n hn
            have h0n : Percolation.origin d ∈ box d n := origin_mem_box' n
            have hzn : z ∈ box d n := box_mono d hn (hR0 rfl)
            rw [freeBoxTwoPoint_eq_freeCorr_cb _ n _ _ h0n hzn (Ne.symm hz)]
            exact freeCorr_nonneg d hβc_pos.le (boxFinset d n) _ _
        calc ∑ x : {v // v ∈ boxFinset d (2 * R)},
                freeCorr d (Ising.betaC d) (boxFinset d (2 * R)) x u
            ≤ ∑ x : {v // v ∈ boxFinset d (2 * R)},
                freePhysTwoPoint d (Ising.betaC d) (u.1 - x.1) :=
              Finset.sum_le_sum fun x _ =>
                freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset d (2 * R)) x u
          _ = ∑ z ∈ (Finset.univ : Finset {v // v ∈ boxFinset d (2 * R)}).image
                (fun x => u.1 - x.1), freePhysTwoPoint d (Ising.betaC d) z := by
              rw [Finset.sum_image (f := fun z => freePhysTwoPoint d (Ising.betaC d) z)]
              intro x₁ _ x₂ _ heq
              exact Subtype.ext (sub_right_inj.mp heq)
          _ ≤ α := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hphys_nn z
      have hα_nn : 0 ≤ α := by
        have h0 := hrow_le_α ⟨Percolation.origin d, origin_mem_boxFinset d (2 * R)⟩
        have hnn : 0 ≤ ∑ x : {v // v ∈ boxFinset d (2 * R)},
            twoPt G (Ising.betaC d) (unitEdgeCoupling G) x
              ⟨Percolation.origin d, origin_mem_boxFinset d (2 * R)⟩ :=
          Finset.sum_nonneg fun x _ => by
            dsimp only [G]
            rw [twoPt_graphS_unitEdge_eq_freeCorr]
            exact freeCorr_nonneg d hβc_pos.le _ _ _
        exact hnn.trans h0
      have hnum_le : 3 * m2 ^ 2 - m4 ≤ 2 * (2 : ℝ) ^ d * ((2 * R + 1 : ℝ) ^ d) * α ^ 4 := by
        have h4R : (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ d ≤
            (2 : ℝ) ^ d * ((2 * (R : ℝ) + 1 : ℝ) ^ d) := by
          calc (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ d
              ≤ (2 * (2 * (R : ℝ) + 1 : ℝ)) ^ d :=
                pow_le_pow_left₀ (by positivity) (by linarith) d
            _ = (2 : ℝ) ^ d * ((2 * (R : ℝ) + 1 : ℝ) ^ d) := mul_pow _ _ _
        calc 3 * m2 ^ 2 - m4
            ≤ 2 * ∑ u : {v // v ∈ boxFinset d (2 * R)},
                (∑ x : {v // v ∈ boxFinset d (2 * R)},
                  twoPt G (Ising.betaC d) (unitEdgeCoupling G) x u) ^ 4 := hblk.2
          _ ≤ 2 * ∑ _u : {v // v ∈ boxFinset d (2 * R)}, α ^ 4 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by norm_num)
              exact pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => by
                rw [twoPt_graphS_unitEdge_eq_freeCorr]; exact freeCorr_nonneg d hβc_pos.le _ _ _)
                (hrow_le_α u) 4
          _ = 2 * (((boxFinset d (2 * R)).card : ℝ) * α ^ 4) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ ≤ 2 * ((2 : ℝ) ^ d * ((2 * R + 1 : ℝ) ^ d) * α ^ 4) := by
              rw [boxFinset_card, Nat.cast_pow]; push_cast
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h4R (pow_nonneg hα_nn 4)) (by norm_num)
          _ = 2 * (2 : ℝ) ^ d * ((2 * R + 1 : ℝ) ^ d) * α ^ 4 := by ring
      -- Step 3: combine with `α ≤ C_dbl * βR` and `α ≤ (16 C0 / β_c) * (2 R + 1)^2`!
      have hα_ir : α ≤ (16 * C0 / Ising.betaC d) * ((2 * R + 1 : ℝ) ^ 2) := by
        have h1 := hball (4 * R)
        push_cast at h1
        have h8R : (2 * (4 * (R : ℝ)) + 1 : ℝ) ^ 2 ≤ 16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2) := by
          have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          nlinarith
        calc α ≤ C0 / Ising.betaC d * ((2 * (4 * (R : ℝ)) + 1 : ℝ) ^ 2) := h1
          _ ≤ C0 / Ising.betaC d * (16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left h8R (by positivity)
          _ = (16 * C0 / Ising.betaC d) * ((2 * R + 1 : ℝ) ^ 2) := by ring
      have hα4_le : α ^ 4 ≤ (C_dbl ^ 2 * βR ^ 2) *
          ((16 * C0 / Ising.betaC d) ^ 2 * ((2 * R + 1 : ℝ) ^ 4)) := by
        have hsq1 : α ^ 2 ≤ C_dbl ^ 2 * βR ^ 2 := by
          calc α ^ 2 ≤ (C_dbl * βR) ^ 2 := pow_le_pow_left₀ hα_nn hR 2
            _ = C_dbl ^ 2 * βR ^ 2 := mul_pow _ _ _
        have hsq2 : α ^ 2 ≤ (16 * C0 / Ising.betaC d) ^ 2 * ((2 * R + 1 : ℝ) ^ 4) := by
          calc α ^ 2 ≤ ((16 * C0 / Ising.betaC d) * ((2 * R + 1 : ℝ) ^ 2)) ^ 2 :=
                pow_le_pow_left₀ hα_nn hα_ir 2
            _ = (16 * C0 / Ising.betaC d) ^ 2 * ((2 * R + 1 : ℝ) ^ 4) := by ring
        calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
          _ ≤ (C_dbl ^ 2 * βR ^ 2) *
                ((16 * C0 / Ising.betaC d) ^ 2 * ((2 * R + 1 : ℝ) ^ 4)) :=
              mul_le_mul hsq1 hsq2 (sq_nonneg α) (by positivity)
      have hlow_pos : 0 < ((2 * R + 1 : ℝ) ^ d) * βR := by positivity
      have hsq_ge : (((2 * R + 1 : ℝ) ^ d) * βR) ^ 2 ≤ m2 ^ 2 :=
        pow_le_pow_left₀ hlow_pos.le hm2_ge 2
      have hRne : (2 * R + 1 : ℝ) ≠ 0 := by positivity
      calc (3 * m2 ^ 2 - m4) / m2 ^ 2
          ≤ (2 * (2 : ℝ) ^ d * ((2 * R + 1 : ℝ) ^ d) * α ^ 4) /
              (((2 * R + 1 : ℝ) ^ d) * βR) ^ 2 :=
            div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hlow_pos) hsq_ge
        _ ≤ (2 * (2 : ℝ) ^ d * ((2 * R + 1 : ℝ) ^ d) *
              ((C_dbl ^ 2 * βR ^ 2) *
                ((16 * C0 / Ising.betaC d) ^ 2 * ((2 * R + 1 : ℝ) ^ 4)))) /
              (((2 * R + 1 : ℝ) ^ d) * βR) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left hα4_le (by positivity)
        _ = K / ((2 * R + 1 : ℝ) ^ (d - 4)) := by
            have hpow_d : (2 * R + 1 : ℝ) ^ d =
                (2 * R + 1 : ℝ) ^ 4 * (2 * R + 1 : ℝ) ^ (d - 4) := by
              rw [← pow_add]; congr 1; omega
            rw [mul_pow, sq ((2 * R + 1 : ℝ) ^ d), hpow_d]
            dsimp [K]
            field_simp [hβR_pos.ne', pow_ne_zero 4 hRne, pow_ne_zero (d - 4) hRne]
  refine ⟨hcum_zero, fun t => ?_⟩
  exact newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero
    (fun R => {v // v ∈ boxFinset d (2 * R)}) (fun R => graphS d (boxFinset d (2 * R)))
    (fun _ => Ising.betaC d) (fun _ => hβc_pos.le)
    (critical_ising_box_secondMoment_tendsto_atTop (by omega)) hcum_zero t

/-! ### Unconditional Mean-Field Susceptibility Exponent Bound `γ ≥ 1` (`d ≥ 2`) -/

private lemma sum_edgeFinset_sym_eq_sum_neighborFinset
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → V → ℝ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => h u v + h v u, fun u v => by ring⟩ e =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v := by
  classical
  let S_ord : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2
  have hord : ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v = ∑ p ∈ S_ord, h p.1 p.2 := by
    rw [Finset.sum_filter]
    calc ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v
        = ∑ u : V, ∑ v : V, if G.Adj u v then h u v else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ p : V × V, if G.Adj p.1 p.2 then h p.1 p.2 else 0 :=
            (Fintype.sum_prod_type (fun p : V × V => if G.Adj p.1 p.2 then h p.1 p.2 else 0)).symm
  have hswap : ∑ p ∈ S_ord, h p.2 p.1 = ∑ p ∈ S_ord, h p.1 p.2 :=
    Finset.sum_bij (fun p _ => p.swap)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
      (fun _ _ _ _ heq => Prod.swap_injective heq)
      (fun p hp => ⟨p.swap, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩, Prod.swap_swap p⟩)
      (fun _ _ => rfl)
  have hfib : ∑ e ∈ G.edgeFinset,
        ∑ p ∈ S_ord.filter (fun p => s(p.1, p.2) = e), (h p.1 p.2 + h p.2 p.1) =
      ∑ p ∈ S_ord, (h p.1 p.2 + h p.2 p.1) :=
    Finset.sum_fiberwise_of_maps_to (s := S_ord) (t := G.edgeFinset)
      (g := fun p : V × V => s(p.1, p.2))
      (fun p hp => G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2))
      (fun p : V × V => h p.1 p.2 + h p.2 p.1)
  have hfib2 : ∀ e ∈ G.edgeFinset,
      ∑ p ∈ S_ord.filter (fun p => s(p.1, p.2) = e), (h p.1 p.2 + h p.2 p.1) =
        2 * Sym2.lift ⟨fun u v => h u v + h v u, fun u v => by ring⟩ e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      have hset : S_ord.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a', b'⟩
        simp only [S_ord, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hpair⟩; exact hpair
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hpne : (u, v) ≠ (v, u) := fun heq => huv.ne (congrArg Prod.fst heq)
      rw [hset, Finset.sum_pair hpne, Sym2.lift_mk]
      ring
  have h2 : 2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => h u v + h v u, fun u v => by ring⟩ e =
      2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v := by
    rw [hord, Finset.mul_sum]
    calc ∑ e ∈ G.edgeFinset, 2 * Sym2.lift ⟨fun u v => h u v + h v u, fun u v => by ring⟩ e
        = ∑ e ∈ G.edgeFinset,
            ∑ p ∈ S_ord.filter (fun p => s(p.1, p.2) = e), (h p.1 p.2 + h p.2 p.1) :=
          Finset.sum_congr rfl fun e he => (hfib2 e he).symm
      _ = ∑ p ∈ S_ord, (h p.1 p.2 + h p.2 p.1) := hfib
      _ = ∑ p ∈ S_ord, h p.1 p.2 + ∑ p ∈ S_ord, h p.2 p.1 := Finset.sum_add_distrib
      _ = 2 * ∑ p ∈ S_ord, h p.1 p.2 := by rw [hswap]; ring
  linarith

/-- Exact Lebowitz differential inequality on any finite ferromagnetic graph `(V, G)`:
for every vertex `a` and `β ≥ 0`,
`d/dβ (∑ b, ⟨σ_a σ_b⟩) ≤ ∑_{u, v : G.Adj u v} ⟨σ_a σ_u⟩ (∑ b, ⟨σ_v σ_b⟩)`. -/
lemma hasDerivAt_vertexSusceptibility_le_lebowitz
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) (a : V) :
    ∃ D : ℝ,
      HasDerivAt (fun b => ∑ x : V, isingExpectation G b 0 (fun s => spin s a * spin s x)) D β ∧
      D ≤ ∑ u : V, ∑ v ∈ G.neighborFinset u,
        isingExpectation G β 0 (fun s => spin s a * spin s u) *
          (∑ x : V, isingExpectation G β 0 (fun s => spin s v * spin s x)) := by
  let f : V → ConfigSpace V → ℝ := fun x s => spin s a * spin s x
  let dterm : V → ℝ := fun x =>
    isingExpectation G β 0 (fun s => f x s * negHam G 0 s) -
      isingExpectation G β 0 (f x) * isingExpectation G β 0 (negHam G 0)
  have hderiv : HasDerivAt
      (fun b => ∑ x : V, isingExpectation G b 0 (f x)) (∑ x : V, dterm x) β := by
    have h1 := HasDerivAt.sum (u := (Finset.univ : Finset V))
      (fun x _ => hasDerivAt_expectation_beta G β 0 (f x))
    rw [Finset.sum_fn] at h1
    exact h1
  refine ⟨∑ x : V, dterm x, hderiv, ?_⟩
  have hneg : ∀ s : ConfigSpace V, negHam G 0 s = ∑ e ∈ G.edgeFinset, bond s e := by
    intro s; unfold negHam; ring
  have hdterm_eq : ∀ x : V, dterm x =
      ∑ e ∈ G.edgeFinset,
        (isingExpectation G β 0 (fun s => f x s * bond s e) -
          isingExpectation G β 0 (f x) * isingExpectation G β 0 (fun s => bond s e)) := by
    intro x
    have h1 : isingExpectation G β 0 (fun s => f x s * negHam G 0 s) =
        ∑ e ∈ G.edgeFinset, isingExpectation G β 0 (fun s => f x s * bond s e) := by
      unfold isingExpectation
      simp_rw [hneg, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : isingExpectation G β 0 (negHam G 0) =
        ∑ e ∈ G.edgeFinset, isingExpectation G β 0 (fun s => bond s e) := by
      unfold isingExpectation
      simp_rw [hneg, Finset.mul_sum]
      rw [Finset.sum_comm]
    dsimp [dterm]
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h2pt : ∀ p q : V, twoPt G β (unitEdgeCoupling G) p q =
      isingExpectation G β 0 (fun s => spin s p * spin s q) := by
    intro p q
    rw [isingExpectation_eq_expectationObsJ_unitEdge]
    unfold twoPt expectationJ expectationObsJ
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [spinProd_pairSrc]
  have hedge_le : ∀ (x : V) (e : Sym2 V), e ∈ G.edgeFinset →
      isingExpectation G β 0 (fun s => f x s * bond s e) -
        isingExpectation G β 0 (f x) * isingExpectation G β 0 (fun s => bond s e) ≤
      Sym2.lift ⟨fun u v =>
          isingExpectation G β 0 (fun s => spin s a * spin s u) *
            isingExpectation G β 0 (fun s => spin s x * spin s v) +
          isingExpectation G β 0 (fun s => spin s a * spin s v) *
            isingExpectation G β 0 (fun s => spin s x * spin s u),
        fun u v => by ring⟩ e := by
    intro x e _
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      have hU4 := lebowitz_ursell4_nonpos G hβ (fun e _ => unitEdgeCoupling_nonneg G e) a x u v
      have h4 : fourPt G β (unitEdgeCoupling G) a x u v =
          isingExpectation G β 0 (fun s => f x s * bond s s(u, v)) := by
        rw [isingExpectation_eq_expectationObsJ_unitEdge]
        unfold fourPt expectationJ expectationObsJ
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        have hmul : spinProd (quadSrc a x u v) s =
            spin s a * spin s x * (spin s u * spin s v) := by
          unfold quadSrc
          rw [spinProd_symmDiff, spinProd_pairSrc, spinProd_pairSrc]
        have hbond : bond s s(u, v) = spin s u * spin s v := by simp [bond]
        dsimp only [f]
        rw [hmul, hbond]
      have hbond_exp : isingExpectation G β 0 (fun s => bond s s(u, v)) =
          isingExpectation G β 0 (fun s => spin s u * spin s v) := by
        unfold isingExpectation
        refine Finset.sum_congr rfl fun s _ => by simp [bond]
      unfold ursell4 at hU4
      rw [h4, h2pt, h2pt, h2pt, h2pt, h2pt, h2pt] at hU4
      rw [hbond_exp]
      dsimp [f] at hU4 ⊢
      linarith
  let g : V → V → ℝ := fun u v =>
    isingExpectation G β 0 (fun s => spin s a * spin s u) *
      (∑ x : V, isingExpectation G β 0 (fun s => spin s v * spin s x))
  calc ∑ x : V, dterm x
      ≤ ∑ x : V, ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v =>
              isingExpectation G β 0 (fun s => spin s a * spin s u) *
                isingExpectation G β 0 (fun s => spin s x * spin s v) +
              isingExpectation G β 0 (fun s => spin s a * spin s v) *
                isingExpectation G β 0 (fun s => spin s x * spin s u),
            fun u v => by ring⟩ e :=
        Finset.sum_le_sum fun x _ => by
          rw [hdterm_eq x]
          exact Finset.sum_le_sum fun e he => hedge_le x e he
    _ = ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v => g u v + g v u, fun u v => by ring⟩ e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.lift_mk, g]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hcomm : ∀ w : V,
              (∑ x : V, isingExpectation G β 0 (fun s => spin s x * spin s w)) =
                ∑ x : V, isingExpectation G β 0 (fun s => spin s w * spin s x) := fun w =>
            Finset.sum_congr rfl fun x _ => by
              unfold isingExpectation
              refine Finset.sum_congr rfl fun s _ => by ring
          rw [hcomm v, hcomm u]
    _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, g u v :=
        sum_edgeFinset_sym_eq_sum_neighborFinset G g

/-- Exact degree bound on `isingTorusGraph d k`: every vertex has at most `2 * d` neighbours. -/
lemma isingTorusGraph_neighborFinset_card_le (d k : ℕ) (u : IsingDyadicTorus d k) :
    ((isingTorusGraph d k).neighborFinset u).card ≤ 2 * d := by
  let f : Fin d × Bool → IsingDyadicTorus d k :=
    fun p => if p.2 then u + isingTorusStep p.1 else u - isingTorusStep p.1
  have hsub : (isingTorusGraph d k).neighborFinset u ⊆
      (Finset.univ : Finset (Fin d × Bool)).image f := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset, isingTorusGraph_adj_iff] at hv
    rcases hv with ⟨i, h | h⟩
    · exact Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, by simp [f, h]⟩
    · refine Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, ?_⟩
      simp only [f, Bool.false_eq_true, ↓reduceIte]
      rw [h]; abel
  calc ((isingTorusGraph d k).neighborFinset u).card
      ≤ ((Finset.univ : Finset (Fin d × Bool)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_image_le
    _ = 2 * d := by simp [mul_comm]

/-- Identification of `isingTorusTwoPoint` with `isingExpectation (isingTorusGraph d k) β 0`. -/
lemma isingTorusTwoPoint_eq_isingExpectation_mul {d k : ℕ} (β : ℝ)
    (x y : IsingDyadicTorus d k) :
    isingTorusTwoPoint (d := d) (k := k) β x y =
      isingExpectation (isingTorusGraph d k) β 0 (fun s => spin s x * spin s y) := by
  rw [isingTorusTwoPoint_eq_twoPointJ_unitEdge, isingExpectation_eq_expectationObsJ_unitEdge]
  unfold twoPointJ expectationJ expectationObsJ
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsp : spinProd (sourcePair x y) s = spin s x * spin s y := by
    rw [← pairSrc_eq_sourcePair, spinProd_pairSrc]
  rw [hsp]

/-- **Unconditional divergence of the critical torus susceptibility (`d ≥ 2`):**
`χ_{T_k}(β_c(d)) → +∞` as `k → ∞`. -/
theorem isingTorus_susceptibility_betaC_tendsto_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto
      (fun k : ℕ => ∑ z : IsingDyadicTorus d k,
        isingTorusTwoPoint (d := d) (k := k) (Ising.betaC d) 0 z)
      atTop atTop := by
  have hβc_pos : 0 < Ising.betaC d := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd, isingFK_betaC_eq_tildeBetaCIsing hd]
    exact tildeBetaCIsing_pos hd
  have htanh_pos : 0 < Real.tanh (Ising.betaC d) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
  have hden_pos : 0 < (2 * d : ℝ) * Real.tanh (Ising.betaC d) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨R, hR⟩ := exists_nat_gt (M * ((2 * d : ℝ) * Real.tanh (Ising.betaC d)))
  have hside_atTop : Tendsto isingDyadicSide atTop atTop := by
    unfold isingDyadicSide
    rw [Filter.tendsto_add_atTop_iff_nat]
    exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hside_atTop) (2 * (R + 1) + 1)
  refine ⟨K, fun k hk => ?_⟩
  have hk_side : 2 * (R + 1) < isingDyadicSide k := by have := hK k hk; omega
  have hinj : Set.InjOn (isingSiteToDyadicTorus k) (↑(boxFinset d R) : Set (Site d)) := by
    refine (isingSiteToDyadicTorus_injectiveOn_box (by omega : 2 * R < isingDyadicSide k)).mono ?_
    intro x hx; exact mem_boxFinset.mp hx
  have hnonneg : ∀ z : IsingDyadicTorus d k,
      0 ≤ isingTorusTwoPoint (d := d) (k := k) (Ising.betaC d) 0 z := fun z => by
    rw [isingTorusTwoPoint_eq_twoPointJ_unitEdge]
    exact twoPointJ_nonneg (isingTorusGraph d k) (Ising.betaC d) _ hβc_pos.le
      (unitEdgeCoupling_nonneg (isingTorusGraph d k)) 0 z
  have hbox_le : ∑ z ∈ boxFinset d R, corrOriginInner d (Ising.betaC d) (boxFinset d R) z ≤
      ∑ z : IsingDyadicTorus d k,
        isingTorusTwoPoint (d := d) (k := k) (Ising.betaC d) 0 z := by
    calc ∑ z ∈ boxFinset d R, corrOriginInner d (Ising.betaC d) (boxFinset d R) z
        ≤ ∑ z ∈ boxFinset d R,
            isingTorusTwoPoint (d := d) (k := k) (Ising.betaC d) 0
              (isingSiteToDyadicTorus k z) := by
          refine Finset.sum_le_sum fun z hz => ?_
          unfold corrOriginInner
          rw [dite_eq_left (origin_mem_boxFinset d R), dite_eq_left hz]
          have hle := freeCorr_le_isingTorusTwoPoint (d := d) (k := k) (R := R) (boxFinset d R)
            (fun x hx => mem_boxFinset.mp hx) hk_side (Ising.betaC d) hβc_pos.le
            ⟨Percolation.origin d, origin_mem_boxFinset d R⟩ ⟨z, hz⟩
          simpa [isingSiteToDyadicTorus_origin] using hle
      _ = ∑ w ∈ isingTorusImageFinset k (boxFinset d R),
            isingTorusTwoPoint (d := d) (k := k) (Ising.betaC d) 0 w := by
          unfold isingTorusImageFinset
          rw [Finset.sum_image (f := fun w =>
              isingTorusTwoPoint (d := d) (k := k) (Ising.betaC d) 0 w)
            (fun x hx y hy hxy => hinj hx hy hxy)]
      _ ≤ ∑ w : IsingDyadicTorus d k,
            isingTorusTwoPoint (d := d) (k := k) (Ising.betaC d) 0 w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => hnonneg w
  have hMle : M ≤ ((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) := by
    rw [le_div_iff₀ hden_pos]; linarith
  exact hMle.trans ((critical_ising_ball_susceptibility_ge hd R).1.trans hbox_le)

/-- **Unconditional finite-torus integrated Lebowitz susceptibility inequality (`d ≥ 1`):**
for all `0 ≤ β₁ ≤ β₂` and every dyadic scale `k`,
`1 / χ_{T_k}(β₁) - 1 / χ_{T_k}(β₂) ≤ 2 d (β₂ - β₁)`. -/
theorem isingTorus_inv_susceptibility_sub_le (d k : ℕ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) :
    (∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β₁ 0 z)⁻¹ -
      (∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β₂ 0 z)⁻¹ ≤
      (2 * d : ℝ) * (β₂ - β₁) := by
  let χ : ℝ → ℝ := fun β =>
    ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z
  have hχ_ge_one : ∀ β, 0 ≤ β → 1 ≤ χ β := by
    intro β hβ
    have hnn : ∀ z : IsingDyadicTorus d k,
        0 ≤ isingTorusTwoPoint (d := d) (k := k) β 0 z := fun z => by
      rw [isingTorusTwoPoint_eq_twoPointJ_unitEdge]
      exact twoPointJ_nonneg (isingTorusGraph d k) β _ hβ
        (unitEdgeCoupling_nonneg (isingTorusGraph d k)) 0 z
    calc (1 : ℝ) = isingTorusTwoPoint (d := d) (k := k) β 0 0 :=
          (isingTorusTwoPoint_zero_zero β).symm
      _ ≤ χ β := Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ 0)
  have hχ_deriv : ∀ β ∈ Set.Icc β₁ β₂,
      HasDerivAt (fun b => -(χ b)⁻¹) (deriv χ β / (χ β) ^ 2) β ∧
      deriv χ β / (χ β) ^ 2 ≤ (2 * d : ℝ) := by
    intro β hβ
    have hβ0 : 0 ≤ β := hβ₁.trans hβ.1
    have hχpos : 0 < χ β := lt_of_lt_of_le zero_lt_one (hχ_ge_one β hβ0)
    have heq : χ = fun b => ∑ x : IsingDyadicTorus d k,
        isingExpectation (isingTorusGraph d k) b 0 (fun s => spin s 0 * spin s x) := by
      funext b
      exact Finset.sum_congr rfl fun x _ => isingTorusTwoPoint_eq_isingExpectation_mul b 0 x
    obtain ⟨D, hD, hDle⟩ := hasDerivAt_vertexSusceptibility_le_lebowitz
      (isingTorusGraph d k) hβ0 0
    rw [← heq] at hD
    have hderiv_eq : deriv χ β = D := hD.deriv
    have hinv : HasDerivAt (fun b => -(χ b)⁻¹) (D / (χ β) ^ 2) β := by
      have h := (hD.inv hχpos.ne').neg
      refine h.congr_deriv ?_; ring
    rw [← hderiv_eq] at hinv
    refine ⟨hinv, ?_⟩
    rw [hderiv_eq]
    have hDle' : D ≤ (2 * d : ℝ) * (χ β) ^ 2 := by
      have htr : ∀ u : IsingDyadicTorus d k,
          ∑ x : IsingDyadicTorus d k,
            isingExpectation (isingTorusGraph d k) β 0 (fun s => spin s u * spin s x) = χ β := by
        intro u
        simp_rw [← isingTorusTwoPoint_eq_isingExpectation_mul]
        exact isingTorusTwoPoint_sum_translate β u
      have hnn_u : ∀ u : IsingDyadicTorus d k,
          0 ≤ isingExpectation (isingTorusGraph d k) β 0 (fun s => spin s 0 * spin s u) := by
        intro u
        rw [← isingTorusTwoPoint_eq_isingExpectation_mul, isingTorusTwoPoint_eq_twoPointJ_unitEdge]
        exact twoPointJ_nonneg (isingTorusGraph d k) β _ hβ0
          (unitEdgeCoupling_nonneg (isingTorusGraph d k)) 0 u
      calc D ≤ ∑ u : IsingDyadicTorus d k,
              ∑ v ∈ (isingTorusGraph d k).neighborFinset u,
                isingExpectation (isingTorusGraph d k) β 0 (fun s => spin s 0 * spin s u) *
                  (∑ x : IsingDyadicTorus d k,
                    isingExpectation (isingTorusGraph d k) β 0 (fun s => spin s v * spin s x)) :=
            hDle
        _ = ∑ u : IsingDyadicTorus d k,
              (((isingTorusGraph d k).neighborFinset u).card : ℝ) *
                (isingExpectation (isingTorusGraph d k) β 0 (fun s => spin s 0 * spin s u) *
                  χ β) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp_rw [htr, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u : IsingDyadicTorus d k,
              (2 * d : ℝ) *
                (isingExpectation (isingTorusGraph d k) β 0 (fun s => spin s 0 * spin s u) *
                  χ β) := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (hnn_u u) hχpos.le)
            exact_mod_cast isingTorusGraph_neighborFinset_card_le d k u
        _ = (2 * d : ℝ) * (χ β) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            have hsum_u : ∑ u : IsingDyadicTorus d k,
                isingExpectation (isingTorusGraph d k) β 0 (fun s => spin s 0 * spin s u) =
                χ β := by
              simp_rw [← isingTorusTwoPoint_eq_isingExpectation_mul]
              rfl
            rw [hsum_u]; ring
    exact (div_le_iff₀ (sq_pos_of_pos hχpos)).mpr hDle'
  let g : ℝ → ℝ := fun β => -(χ β)⁻¹ - (2 * d : ℝ) * β
  have hg_cont : ContinuousOn g (Set.Icc β₁ β₂) := fun β hβ =>
    ((hχ_deriv β hβ).1.continuousAt.sub
      (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  have hg_deriv : ∀ β ∈ Set.Ioo β₁ β₂,
      HasDerivAt g (deriv χ β / (χ β) ^ 2 - (2 * d : ℝ)) β := fun β hβ => by
    have h1 := (hχ_deriv β (Set.Ioo_subset_Icc_self hβ)).1
    have h2 : HasDerivAt (fun b : ℝ => (2 * d : ℝ) * b) (2 * d : ℝ) β := by
      simpa using (hasDerivAt_id β).const_mul (2 * d : ℝ)
    exact h1.sub h2
  have hanti : g β₂ ≤ g β₁ := by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    obtain ⟨c, hc, hderiv_c⟩ := exists_hasDerivAt_eq_slope g
      (fun β => deriv χ β / (χ β) ^ 2 - (2 * d : ℝ)) hlt hg_cont hg_deriv
    have hle0 : deriv χ c / (χ c) ^ 2 - (2 * d : ℝ) ≤ 0 :=
      sub_nonpos.mpr (hχ_deriv c (Set.Ioo_subset_Icc_self hc)).2
    rw [hderiv_c, div_nonpos_iff] at hle0
    rcases hle0 with ⟨_, hbad⟩ | ⟨hsub, _⟩
    · linarith
    · linarith
  dsimp [g] at hanti
  linarith

/-- **100% Unconditional mean-field susceptibility exponent bound `γ ≥ 1` (`d ≥ 2`):**
for every dimension `d ≥ 2`, every subcritical `0 ≤ β < Ising.betaC d`, and every `ε > 0`,
eventually as `k → ∞`,
`1 / (2 d (β_c(d) - β) + ε) ≤ χ_{T_k}(β)`. -/
theorem isingTorus_susceptibility_meanfield_lower_bound {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      1 / ((2 * d : ℝ) * (Ising.betaC d - β) + ε) ≤
        ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z := by
  have hdiv := isingTorus_susceptibility_betaC_tendsto_atTop hd
  have hinv0 : Tendsto
      (fun k : ℕ =>
        (∑ z : IsingDyadicTorus d k,
          isingTorusTwoPoint (d := d) (k := k) (Ising.betaC d) 0 z)⁻¹)
      atTop (nhds 0) := tendsto_inv_atTop_zero.comp hdiv
  filter_upwards [(tendsto_order.mp hinv0).2 ε hε] with k hk
  have hsub := isingTorus_inv_susceptibility_sub_le d k hβ hlt.le
  set χ := ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) β 0 z
  have hχ_pos : 0 < χ := by
    have hnn : ∀ z : IsingDyadicTorus d k,
        0 ≤ isingTorusTwoPoint (d := d) (k := k) β 0 z := fun z => by
      rw [isingTorusTwoPoint_eq_twoPointJ_unitEdge]
      exact twoPointJ_nonneg (isingTorusGraph d k) β _ hβ
        (unitEdgeCoupling_nonneg (isingTorusGraph d k)) 0 z
    exact lt_of_lt_of_le zero_lt_one
      ((isingTorusTwoPoint_zero_zero β) ▸
        Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ 0))
  have hinv_le : χ⁻¹ ≤ (2 * d : ℝ) * (Ising.betaC d - β) + ε := by linarith
  have hden_pos : 0 < (2 * d : ℝ) * (Ising.betaC d - β) + ε := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have : 0 < Ising.betaC d - β := sub_pos.mpr hlt
    positivity
  calc 1 / ((2 * d : ℝ) * (Ising.betaC d - β) + ε)
      = ((2 * d : ℝ) * (Ising.betaC d - β) + ε)⁻¹ := one_div _
    _ ≤ (χ⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hχ_pos) hinv_le
    _ = χ := inv_inv χ

end CriticalTrivialityAndGamma

end Triviality
end Ising
end StatMech
