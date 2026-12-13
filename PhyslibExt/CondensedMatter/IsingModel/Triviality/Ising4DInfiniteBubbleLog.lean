/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DTorusBubbleLog
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DLogCorrections
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.CriticalBlockScaling

/-!
# The 4D Infinite-Volume Bubble Bound `B ≤ A + K log χ`

`Ising4DLogCorrections` takes the 4D infrared bubble bound
`Ising4DBubbleLogBound β₀ A K : ∀ β ∈ [β₀, β_c(4)), B(β) ≤ A + K log χ(β)` as a named hypothesis.
This file proves it for every `β₀ > 0`, with explicit `A` and `K`.

The finite-volume input is `isingTorus_bubble_cutoff_log_one_add_susc_dim_four`:
`B_T ≤ χ_T² / |T| + (27 / 8) β⁻² log(1 + 4β) + (27 / 8) β⁻² log(1 + χ_T)`.
Passing to `ℤ⁴` needs two things below `β_c(4)`.

* **The zero mode vanishes.** The torus susceptibility is bounded uniformly in the torus
  (`isingTorus_susceptibility_eventually_bounded_subcritical`), so `χ_T² / |T| → 0`.
* **`log χ_T` is controlled by `log χ`.** The uniform bound above is not comparable to `χ`, so it is
  not used for the logarithm. Instead, write `a_n = ∑_{x ∈ Λ_n} G(x)` for the infinite-volume
  two-point function `G`. Each inner endpoint of `∂Λ_{n+1}` lies in `Λ_{n+1} \ Λ_n`, so
  `φ_β(Λ_{n+1}) ≤ 2d (a_{n+1} - a_n)` (`φ` is the Duminil-Copin–Tassion quantity, using
  `tanh β ≤ 1` and `⟨σ_0σ_x⟩_{Λ} ≤ G(x)`). The increments sum to at most `χ`, so some
  `n ≤ ⌊4dχ⌋` has `φ_β(Λ_n) ≤ 1 / 2`. The Simon–Lieb inequality on the torus then gives
  `χ_T ≤ 2 |Λ_n| ≤ 2 (8dχ + 1)^d` for every large torus.

In `d = 4` this gives `log(1 + χ_T) ≤ log(3 · 33⁴) + 4 log χ`.

## Main results

* `isingSusc_summable_subcritical` (any `d ≥ 2`, `0 ≤ β < β_c(d)`): `x ↦ ⟨σ_0σ_x⟩_β` is summable
  and `1 ≤ χ(β)`.
* `isingBubble_le_log_susc_dim_four`: for `0 < β < β_c(4)`,
  `B(β) ≤ (27 / 8) β⁻² (log(1 + 4β) + log(3 · 33⁴)) + (27 / 2) β⁻² log χ(β)`.
* `ising4DBubbleLogBound_of_pos`: `Ising4DBubbleLogBound β₀ A K` for every `β₀ > 0`, with
  `A = (27 / 8) β₀⁻² (log(1 + 4β_c(4)) + log(3 · 33⁴))` and `K = (27 / 2) β₀⁻²`.
* `ising4dSusc_two_sided_log_of_aizenmanGraham` and
  `ising4dSusc_log_ratio_tendsto_one_of_aizenmanGraham`: the 4D log-corrected window and
  `log χ / log (1 / (β_c - β)) → 1`, with the bubble hypothesis removed. Regularity,
  Simon–Lebowitz, Aizenman–Graham and blow-up are still named hypotheses from
  `Ising4DLogCorrections`.
-/

@[expose] public section

open Filter Finset Topology

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness

section InfiniteBubbleLog

/-! ### Finite boxes against the torus -/

private def i4bBoxEquiv (d n : ℕ) : sctBox d n ≃ {x // x ∈ Ising.boxFinset d n} where
  toFun x := ⟨x.1, Ising.mem_boxFinset.mpr x.2⟩
  invFun x := ⟨x.1, Ising.mem_boxFinset.mp x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma i4b_freeBoxTwoPoint_eq_freeCorr {d : ℕ}
    (beta : ℝ) (n : ℕ) (x y : Site d)
    (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    freeBoxTwoPoint d n beta x y =
      freeCorr d beta (Ising.boxFinset d n)
        ⟨x, Ising.mem_boxFinset.mpr hx⟩
        ⟨y, Ising.mem_boxFinset.mpr hy⟩ := by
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
    (i4bBoxEquiv d n) (fun _ _ => Iff.rfl) beta 0 ({a, b} : Finset (sctBox d n))
  have hmap : ({a, b} : Finset (sctBox d n)).map (i4bBoxEquiv d n).toEmbedding =
      ({⟨x, Ising.mem_boxFinset.mpr hx⟩,
        ⟨y, Ising.mem_boxFinset.mpr hy⟩} : Finset {z // z ∈ Ising.boxFinset d n}) := by
    ext z
    simp [a, b, i4bBoxEquiv]
  rw [hsupp, hrel, hmap, freeCorr, ite_eq_right]
  intro h
  exact hxy (congrArg Subtype.val h)

/-- Free-boundary box correlations are nonnegative and dominated by the torus two-point
function once the torus is large enough to contain the box. -/
lemma i4b_freeBoxPhys_nonneg_and_le_torus {d n k : ℕ} {beta : ℝ}
    (hbeta : 0 ≤ beta) (hside : 2 * (n + 1) < isingDyadicSide k)
    {x : Site d} (hx : x ∈ box d n) :
    0 ≤ freeBoxPhysTwoPoint d n beta x ∧
    freeBoxPhysTwoPoint d n beta x ≤
      isingTorusTwoPoint (d := d) (k := k) beta 0 (isingSiteToDyadicTorus k x) := by
  by_cases hx0 : x = Percolation.origin d
  · subst hx0
    rw [freeBoxPhysTwoPoint, ite_eq_left rfl, isingSiteToDyadicTorus_origin,
      isingTorusTwoPoint_zero_zero]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [freeBoxPhysTwoPoint, ite_eq_right hx0]
    have hzero : Percolation.origin d ∈ box d n := origin_mem_box' n
    rw [i4b_freeBoxTwoPoint_eq_freeCorr beta n (Percolation.origin d) x hzero hx (Ne.symm hx0)]
    refine ⟨freeCorr_nonneg d hbeta (Ising.boxFinset d n) _ _, ?_⟩
    have htor := freeCorr_le_isingTorusTwoPoint
      (S := Ising.boxFinset d n) (R := n) (k := k)
      (fun _ hz => Ising.mem_boxFinset.mp hz) hside beta hbeta
      ⟨Percolation.origin d, Ising.mem_boxFinset.mpr hzero⟩
      ⟨x, Ising.mem_boxFinset.mpr hx⟩
    simpa [isingSiteToDyadicTorus_origin] using htor

/-- Box correlations converge to the infinite-volume ones. -/
lemma i4b_tendsto_freeBoxPhys {d : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) (x : Site d) :
    Tendsto (fun n => freeBoxPhysTwoPoint d n beta x) atTop (𝓝 (freePhysTwoPoint d beta x)) := by
  by_cases hx0 : x = Percolation.origin d
  · subst hx0
    simp only [freeBoxPhysTwoPoint, freePhysTwoPoint, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [freeBoxPhysTwoPoint, freePhysTwoPoint, ite_eq_right hx0]
    simpa [freeBoxTwoPoint, freeTwoPoint] using
      integral_freeMeasure_spinProd_tendsto_freeState d beta hbeta
        ({Percolation.origin d, x} : Finset (Site d))

/-- The infinite-volume two-point function is nonnegative. -/
lemma i4b_freePhys_nonneg {d : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) (x : Site d) :
    0 ≤ freePhysTwoPoint d beta x := by
  obtain ⟨R, hR⟩ := Lattice.finite_subset_box ({x} : Set (Site d)) (Set.finite_singleton x)
  have hxR : x ∈ box d R := hR (Set.mem_singleton x)
  have hsideNat : Tendsto isingDyadicSide atTop atTop := by
    unfold isingDyadicSide
    rw [Filter.tendsto_add_atTop_iff_nat]
    exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  refine ge_of_tendsto (i4b_tendsto_freeBoxPhys hbeta x) ?_
  filter_upwards [eventually_ge_atTop R] with n hn
  obtain ⟨k, hk⟩ := (hsideNat.eventually_gt_atTop (2 * (n + 1))).exists
  exact (i4b_freeBoxPhys_nonneg_and_le_torus (k := k) hbeta hk (box_mono d hn hxR)).1

/-- **Torus-to-`ℤ^d` transfer of `p`-th power sums:** if eventually
`∑_z G_T(0, z)^p ≤ C` on the dyadic tori, then `∑_{x ∈ B} G(x)^p ≤ C` for every finite `B`. -/
theorem i4b_freePhys_pow_sum_le {d : ℕ} {beta C : ℝ} (hbeta : 0 ≤ beta) (p : ℕ)
    (B : Finset (Site d))
    (hC : ∀ᶠ k : ℕ in atTop,
      ∑ z : IsingDyadicTorus d k, (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ p ≤ C) :
    ∑ x ∈ B, (freePhysTwoPoint d beta x) ^ p ≤ C := by
  classical
  obtain ⟨R, hBR⟩ := Lattice.finite_subset_box (↑B : Set (Site d)) B.finite_toSet
  have hsideNat : Tendsto isingDyadicSide atTop atTop := by
    unfold isingDyadicSide
    rw [Filter.tendsto_add_atTop_iff_nat]
    exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  have hbox_le : ∀ n ≥ R, ∑ x ∈ B, (freeBoxPhysTwoPoint d n beta x) ^ p ≤ C := by
    intro n hnR
    have hBn : (↑B : Set (Site d)) ⊆ box d n := hBR.trans (box_mono d hnR)
    obtain ⟨k, hkC, hkSide⟩ :=
      (hC.and (hsideNat.eventually_gt_atTop (2 * (n + 1)))).exists
    have hinj : Set.InjOn (isingSiteToDyadicTorus k) (↑B : Set (Site d)) :=
      isingSiteToDyadicTorus_injectiveOn_finset B hBn (by omega)
    calc ∑ x ∈ B, (freeBoxPhysTwoPoint d n beta x) ^ p
        ≤ ∑ x ∈ B, (isingTorusTwoPoint (d := d) (k := k) beta 0
            (isingSiteToDyadicTorus k x)) ^ p := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hpt := i4b_freeBoxPhys_nonneg_and_le_torus hbeta hkSide (hBn hx)
          exact pow_le_pow_left₀ hpt.1 hpt.2 p
      _ = ∑ z ∈ B.image (isingSiteToDyadicTorus k),
            (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ p :=
          (Finset.sum_image (f := fun z => (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ p)
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ z : IsingDyadicTorus d k, (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun z _ _ => pow_nonneg (isingTorusTwoPoint_nonneg hbeta 0 z) p)
      _ ≤ C := hkC
  have hlim : Tendsto (fun n => ∑ x ∈ B, (freeBoxPhysTwoPoint d n beta x) ^ p) atTop
      (𝓝 (∑ x ∈ B, (freePhysTwoPoint d beta x) ^ p)) :=
    tendsto_finsetSum B fun x _ => (i4b_tendsto_freeBoxPhys hbeta x).pow p
  exact le_of_tendsto hlim ((eventually_ge_atTop R).mono hbox_le)

/-! ### Subcritical susceptibility -/

/-- **Subcritical summability (`d ≥ 2`):** for `0 ≤ β < β_c(d)` the infinite-volume two-point
function is summable, `χ(β) ≥ 1`, and every finite partial sum is at most `χ(β)`. -/
theorem isingSusc_summable_subcritical {d : ℕ} (hd : 2 ≤ d) {beta : ℝ} (hbeta : 0 ≤ beta)
    (hlt : beta < Ising.betaC d) :
    Summable (freePhysTwoPoint d beta) ∧ 1 ≤ isingSusc d beta ∧
      ∀ B : Finset (Site d), ∑ x ∈ B, freePhysTwoPoint d beta x ≤ isingSusc d beta := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd] at hlt
  obtain ⟨C, _, hsusc⟩ :=
    isingTorus_susceptibility_eventually_bounded_subcritical (d := d) hd beta hbeta hlt
  have hG0 : 0 ≤ freePhysTwoPoint d beta := fun x => i4b_freePhys_nonneg hbeta x
  have hB : ∀ B : Finset (Site d), ∑ x ∈ B, freePhysTwoPoint d beta x ≤ C := by
    intro B
    have h := i4b_freePhys_pow_sum_le hbeta 1 B (C := C) (by simpa using hsusc)
    simpa using h
  have hsumm : Summable (freePhysTwoPoint d beta) := summable_of_sum_le hG0 hB
  have hpart : ∀ B : Finset (Site d), ∑ x ∈ B, freePhysTwoPoint d beta x ≤ isingSusc d beta :=
    fun B => hsumm.sum_le_tsum B (fun x _ => hG0 x)
  refine ⟨hsumm, ?_, hpart⟩
  have h := hpart {Percolation.origin d}
  simpa [freePhysTwoPoint] using h

/-! ### The Duminil-Copin–Tassion quantity on boxes -/

lemma i4b_corrOriginInner_le {d : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) (S : Finset (Site d))
    (x : Site d) : corrOriginInner d beta S x ≤ freePhysTwoPoint d beta x := by
  classical
  unfold corrOriginInner
  split_ifs with h0 hx
  · have h := freeCorr_le_freePhysTwoPoint_sub hbeta S ⟨Percolation.origin d, h0⟩ ⟨x, hx⟩
    have hsub : x - Percolation.origin d = x := by
      funext i
      simp [Percolation.origin]
    simpa [hsub] using h
  · exact i4b_freePhys_nonneg hbeta x
  · exact i4b_freePhys_nonneg hbeta x

/-- `φ_β(S) ≤ 2d ∑_{x ∈ U} G(x)` whenever every inner endpoint of `∂S` lies in `U`. -/
lemma i4b_phiIsing_le_of_inner {d : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) (S U : Finset (Site d))
    (hU : ∀ x ∈ S, ∀ i : Fin d, ∀ b : Bool, coordShift x i (stepSign b) ∉ S → x ∈ U) :
    phiIsing d beta S ≤ (2 * d : ℝ) * ∑ x ∈ U, freePhysTwoPoint d beta x := by
  classical
  have hc0 : ∀ x, 0 ≤ corrOriginInner d beta S x := corrOriginInner_nonneg d hbeta S
  have htanh : Real.tanh beta ≤ 1 := (Real.tanh_lt_one beta).le
  unfold phiIsing
  calc Real.tanh beta * ∑ e ∈ boundaryEdges d S, corrOriginInner d beta S e.1
      ≤ 1 * ∑ e ∈ boundaryEdges d S, corrOriginInner d beta S e.1 :=
        mul_le_mul_of_nonneg_right htanh (Finset.sum_nonneg fun e _ => hc0 _)
    _ ≤ ∑ t ∈ U ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool),
          corrOriginInner d beta S t.1 := by
        rw [one_mul]
        unfold boundaryEdges
        refine (Finset.sum_image_le_of_nonneg (fun _ _ => hc0 _)).trans ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hc0 _)
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ht ⊢
        exact hU t.1 ht.1 t.2.1 t.2.2 ht.2
    _ = (2 * d : ℝ) * ∑ x ∈ U, corrOriginInner d beta S x := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        change ∑ _y ∈ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool),
          corrOriginInner d beta S x = _
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2 * d : ℝ) * ∑ x ∈ U, freePhysTwoPoint d beta x :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => i4b_corrOriginInner_le hbeta S x) (by positivity)

lemma i4b_coordShift_mem_box {d n : ℕ} {x : Site d} (hx : x ∈ box d n) (i : Fin d) (b : Bool) :
    coordShift x i (stepSign b) ∈ box d (n + 1) := by
  intro j
  unfold coordShift
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self]
    have h := hx j
    change (x j).natAbs ≤ n at h
    change (x j + stepSign b).natAbs ≤ n + 1
    cases b <;> simp only [stepSign] <;> omega
  · rw [Function.update_of_ne hji]
    exact le_trans (hx j) (Nat.le_succ n)

lemma i4b_boxFinset_mono {d m n : ℕ} (h : m ≤ n) : Ising.boxFinset d m ⊆ Ising.boxFinset d n :=
  fun _ hx => Ising.mem_boxFinset.mpr (box_mono d h (Ising.mem_boxFinset.mp hx))

/-- `φ_β(Λ_0) ≤ 2d a_0`. -/
lemma i4b_phiIsing_box_zero_le {d : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) :
    phiIsing d beta (Ising.boxFinset d 0) ≤
      (2 * d : ℝ) * ∑ x ∈ Ising.boxFinset d 0, freePhysTwoPoint d beta x :=
  i4b_phiIsing_le_of_inner hbeta _ _ fun _ hx _ _ _ => hx

/-- `φ_β(Λ_{n+1}) ≤ 2d (a_{n+1} - a_n)`. -/
lemma i4b_phiIsing_box_succ_le {d : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) (n : ℕ) :
    phiIsing d beta (Ising.boxFinset d (n + 1)) ≤
      (2 * d : ℝ) * (∑ x ∈ Ising.boxFinset d (n + 1), freePhysTwoPoint d beta x -
        ∑ x ∈ Ising.boxFinset d n, freePhysTwoPoint d beta x) := by
  classical
  have h := i4b_phiIsing_le_of_inner hbeta (Ising.boxFinset d (n + 1))
    (Ising.boxFinset d (n + 1) \ Ising.boxFinset d n) ?_
  · have hsd := Finset.sum_sdiff (f := fun x => freePhysTwoPoint d beta x)
      (i4b_boxFinset_mono (d := d) (Nat.le_succ n))
    have : ∑ x ∈ Ising.boxFinset d (n + 1) \ Ising.boxFinset d n, freePhysTwoPoint d beta x =
        ∑ x ∈ Ising.boxFinset d (n + 1), freePhysTwoPoint d beta x -
          ∑ x ∈ Ising.boxFinset d n, freePhysTwoPoint d beta x := by linarith
    rwa [this] at h
  · intro x hx i b hout
    refine Finset.mem_sdiff.mpr ⟨hx, fun hxn => hout ?_⟩
    exact Ising.mem_boxFinset.mpr (i4b_coordShift_mem_box (Ising.mem_boxFinset.mp hxn) i b)

/-- **Pigeonhole box:** if `2d a_M < (M + 1) / 2`, some `n ≤ M` has `φ_β(Λ_n) ≤ 1 / 2`. -/
lemma i4b_exists_box_phi_le_half {d : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) (M : ℕ)
    (hM : (2 * d : ℝ) * ∑ x ∈ Ising.boxFinset d M, freePhysTwoPoint d beta x < (M + 1) / 2) :
    ∃ n ≤ M, phiIsing d beta (Ising.boxFinset d n) ≤ 1 / 2 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m ≤ M, ((m : ℝ) + 1) / 2 ≤
      (2 * d : ℝ) * ∑ x ∈ Ising.boxFinset d m, freePhysTwoPoint d beta x := by
    intro m
    induction m with
    | zero =>
        intro _
        have h1 := hcon 0 (Nat.zero_le _)
        have h2 := i4b_phiIsing_box_zero_le (d := d) hbeta
        push_cast
        linarith
    | succ m ih =>
        intro hm
        have h1 := hcon (m + 1) hm
        have h2 := i4b_phiIsing_box_succ_le (d := d) hbeta m
        have h3 := ih (by omega)
        push_cast
        nlinarith
  have := key M le_rfl
  linarith

/-- **Simon–Lieb on the torus:** if `φ_β(Λ_n) ≤ 1 / 2`, then `χ_T ≤ 2 (2n + 1)^d` on every
dyadic torus large enough to contain `Λ_n`. -/
lemma i4b_torusSusc_le_of_phi {d : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) (n : ℕ)
    (hphi : phiIsing d beta (Ising.boxFinset d n) ≤ 1 / 2) :
    ∀ᶠ k : ℕ in atTop,
      ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) beta 0 z ≤
        2 * (2 * n + 1 : ℝ) ^ d := by
  classical
  set S := Ising.boxFinset d n with hSdef
  have hzero : Percolation.origin d ∈ S := Ising.mem_boxFinset.mpr (origin_mem_box' n)
  have hS : (↑S : Set (Site d)) ⊆ box d n := fun x hx => Ising.mem_boxFinset.mp hx
  have hsideTendsto : Tendsto isingDyadicSide atTop atTop := by
    unfold isingDyadicSide
    rw [Filter.tendsto_add_atTop_iff_nat]
    exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  filter_upwards [hsideTendsto.eventually_gt_atTop (2 * (n + 1))] with k hk
  have hphiT := isingTorus_simonConst_image_eq_phiIsing S hzero hS hk beta
  have hbound := isingTorus_susceptibility_le_of_simon
    beta hbeta (isingTorusImageFinset k S)
    (zero_mem_isingTorusImageFinset hzero)
    (by rw [hphiT]; linarith)
  have hinj : Set.InjOn (isingSiteToDyadicTorus k) (↑S : Set (Site d)) :=
    isingSiteToDyadicTorus_injectiveOn_finset S hS (by omega)
  have hcard : (isingTorusImageFinset k S).card = S.card := by
    unfold isingTorusImageFinset
    rw [Finset.card_image_iff.mpr]
    intro x hx y hy hxy
    exact hinj hx hy hxy
  rw [hphiT, hcard] at hbound
  have hhalf : (1 : ℝ) / 2 ≤ 1 - phiIsing d beta S := by linarith
  have hdiv : (S.card : ℝ) / (1 - phiIsing d beta S) ≤ (S.card : ℝ) / (1 / 2) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hhalf
  have hSc : (S.card : ℝ) = (2 * n + 1 : ℝ) ^ d := by
    rw [hSdef, boxFinset_card]
    push_cast
    ring
  have h2 : (S.card : ℝ) / (1 / 2) = 2 * (2 * n + 1 : ℝ) ^ d := by
    rw [hSc]
    ring
  linarith

/-- **Torus susceptibility against `χ`:** for `0 ≤ β < β_c(d)`, `d ≥ 2`, there is `n ≤ 4dχ(β)`
with `χ_T ≤ 2 (2n + 1)^d` on every large dyadic torus. -/
theorem isingTorus_susc_eventually_le_of_susc {d : ℕ} (hd : 2 ≤ d) {beta : ℝ} (hbeta : 0 ≤ beta)
    (hlt : beta < Ising.betaC d) :
    ∃ n : ℕ, (n : ℝ) ≤ 4 * d * isingSusc d beta ∧
      ∀ᶠ k : ℕ in atTop,
        ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) beta 0 z ≤
          2 * (2 * n + 1 : ℝ) ^ d := by
  obtain ⟨_, hχ1, hpart⟩ := isingSusc_summable_subcritical hd hbeta hlt
  set χ := isingSusc d beta with hχdef
  set M : ℕ := ⌊4 * d * χ⌋₊ with hMdef
  have hχ0 : 0 ≤ 4 * d * χ := by positivity
  have hMlt : 4 * d * χ < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hMle : (M : ℝ) ≤ 4 * d * χ := Nat.floor_le hχ0
  have haM := hpart (Ising.boxFinset d M)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hM : (2 * d : ℝ) * ∑ x ∈ Ising.boxFinset d M, freePhysTwoPoint d beta x <
      (M + 1) / 2 := by
    have := mul_le_mul_of_nonneg_left haM (by positivity : (0 : ℝ) ≤ 2 * d)
    nlinarith
  obtain ⟨n, hnM, hphi⟩ := i4b_exists_box_phi_le_half hbeta M hM
  refine ⟨n, le_trans (by exact_mod_cast hnM) hMle, i4b_torusSusc_le_of_phi hbeta n hphi⟩

/-! ### The infinite-volume 4D bubble -/

lemma i4b_log_bound {χ n : ℝ} (hχ : 1 ≤ χ) (hn0 : 0 ≤ n) (hn : n ≤ 16 * χ) :
    Real.log (1 + 2 * (2 * n + 1) ^ 4) ≤ Real.log (3 * 33 ^ 4) + 4 * Real.log χ := by
  have hχ0 : 0 < χ := by linarith
  have h1 : 2 * n + 1 ≤ 33 * χ := by linarith
  have h2 : (2 * n + 1) ^ 4 ≤ (33 * χ) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
  have h3 : (1 : ℝ) ≤ (33 * χ) ^ 4 := one_le_pow₀ (by linarith)
  have h4 : 1 + 2 * (2 * n + 1) ^ 4 ≤ 3 * 33 ^ 4 * χ ^ 4 := by
    have : (33 * χ) ^ 4 = 33 ^ 4 * χ ^ 4 := mul_pow _ _ _
    nlinarith
  calc Real.log (1 + 2 * (2 * n + 1) ^ 4) ≤ Real.log (3 * 33 ^ 4 * χ ^ 4) :=
        Real.log_le_log (by positivity) h4
    _ = Real.log (3 * 33 ^ 4) + 4 * Real.log χ := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring

/-- **Unconditional 4D bubble bound in infinite volume:** for `0 < β < β_c(4)`,
`B(β) ≤ (27 / 8) β⁻² (log(1 + 4β) + log(3 · 33⁴)) + (27 / 2) β⁻² log χ(β)`. -/
theorem isingBubble_le_log_susc_dim_four {beta : ℝ} (hbeta : 0 < beta)
    (hlt : beta < Ising.betaC 4) :
    isingBubble 4 beta ≤
      (27 / 8) / beta ^ 2 * (Real.log (1 + 4 * beta) + Real.log (3 * 33 ^ 4)) +
        (27 / 2) / beta ^ 2 * Real.log (isingSusc 4 beta) := by
  obtain ⟨_, hχ1, _⟩ := isingSusc_summable_subcritical (by norm_num) hbeta.le hlt
  obtain ⟨n, hnχ, hT⟩ := isingTorus_susc_eventually_le_of_susc (by norm_num) hbeta.le hlt
  have hlt' := hlt
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by norm_num : 2 ≤ 4)] at hlt'
  obtain ⟨C, hC, hsusc⟩ :=
    isingTorus_susceptibility_eventually_bounded_subcritical (d := 4) (by norm_num) beta
      hbeta.le hlt'
  set K : ℝ := (27 / 8) / beta ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  set L : ℝ := K * Real.log (1 + 4 * beta) + K * Real.log (1 + 2 * (2 * n + 1 : ℝ) ^ 4)
    with hLdef
  have hsideNat : Tendsto isingDyadicSide atTop atTop := by
    unfold isingDyadicSide
    rw [Filter.tendsto_add_atTop_iff_nat]
    exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  have hcardTendsto : Tendsto (fun k => (Fintype.card (IsingDyadicTorus 4 k) : ℝ))
      atTop atTop := by
    have h1 : ∀ k, (isingDyadicSide k : ℝ) ≤ (Fintype.card (IsingDyadicTorus 4 k) : ℝ) := by
      intro k
      rw [isingDyadicTorus_card, Nat.cast_pow]
      have hge1 : (1 : ℝ) ≤ isingDyadicSide k := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (isingDyadicSide_pos k).ne')
      simpa only [pow_one] using pow_le_pow_right₀ hge1 (by norm_num : 1 ≤ 4)
    exact tendsto_atTop_mono h1 (tendsto_natCast_atTop_atTop.comp hsideNat)
  have hfin : ∀ B : Finset (Site 4), ∑ x ∈ B, (freePhysTwoPoint 4 beta x) ^ 2 ≤ L := by
    intro B
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine i4b_freePhys_pow_sum_le hbeta.le 2 B ?_
    have hzero : Tendsto (fun k => C ^ 2 / (Fintype.card (IsingDyadicTorus 4 k) : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hcardTendsto
    filter_upwards [hsusc, hT, hzero.eventually (gt_mem_nhds hε)] with k hkC hkT hkε
    have hmain := isingTorus_bubble_cutoff_log_one_add_susc_dim_four (k := k) hbeta
    set S := ∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z
    have hS1 : 1 ≤ S := isingTorus_susc_ge_one (d := 4) (k := k) hbeta.le
    have hsq : S ^ 2 / (Fintype.card (IsingDyadicTorus 4 k) : ℝ) ≤
        C ^ 2 / (Fintype.card (IsingDyadicTorus 4 k) : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hkC 2) (Nat.cast_nonneg _)
    have hlog : Real.log (1 + S) ≤ Real.log (1 + 2 * (2 * n + 1 : ℝ) ^ 4) :=
      Real.log_le_log (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hlog hK
    linarith
  have hB : isingBubble 4 beta ≤ L :=
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfin
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlogn := i4b_log_bound hχ1 hn0 (by norm_num at hnχ; linarith)
  have := mul_le_mul_of_nonneg_left hlogn hK
  have hKK : (27 / 2) / beta ^ 2 = 4 * K := by rw [hKdef]; ring
  rw [hKK]
  nlinarith

/-- **`Ising4DBubbleLogBound` holds for every `β₀ > 0`**, with
`A = (27 / 8) β₀⁻² (log(1 + 4 β_c(4)) + log(3 · 33⁴))` and `K = (27 / 2) β₀⁻²`. -/
theorem ising4DBubbleLogBound_of_pos {beta0 : ℝ} (hbeta0 : 0 < beta0) :
    Ising4DBubbleLogBound beta0
      ((27 / 8) / beta0 ^ 2 * (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)))
      ((27 / 2) / beta0 ^ 2) := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le hbeta0 ht.1
  have h := isingBubble_le_log_susc_dim_four htpos ht.2
  obtain ⟨_, hχ1, _⟩ := isingSusc_summable_subcritical (by norm_num) htpos.le ht.2
  have hlogχ : 0 ≤ Real.log (isingSusc 4 t) := Real.log_nonneg hχ1
  have hl1 : 0 ≤ Real.log (1 + 4 * t) := Real.log_nonneg (by linarith)
  have hl2 : Real.log (1 + 4 * t) ≤ Real.log (1 + 4 * Ising.betaC 4) :=
    Real.log_le_log (by linarith) (by linarith [ht.2])
  have hl3 : 0 ≤ Real.log (3 * 33 ^ 4 : ℝ) := Real.log_nonneg (by norm_num)
  have hinv : 1 / t ^ 2 ≤ 1 / beta0 ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hbeta0.le ht.1 2)
  have hA : (27 / 8) / t ^ 2 * (Real.log (1 + 4 * t) + Real.log (3 * 33 ^ 4)) ≤
      (27 / 8) / beta0 ^ 2 * (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) := by
    have e1 : (27 / 8) / t ^ 2 = (27 / 8) * (1 / t ^ 2) := by ring
    have e2 : (27 / 8) / beta0 ^ 2 = (27 / 8) * (1 / beta0 ^ 2) := by ring
    rw [e1, e2]
    have hp : 0 ≤ 1 / t ^ 2 := by positivity
    have hs : 0 ≤ Real.log (1 + 4 * t) + Real.log (3 * 33 ^ 4) := by linarith
    calc 27 / 8 * (1 / t ^ 2) * (Real.log (1 + 4 * t) + Real.log (3 * 33 ^ 4))
        ≤ 27 / 8 * (1 / beta0 ^ 2) * (Real.log (1 + 4 * t) + Real.log (3 * 33 ^ 4)) := by
          gcongr
      _ ≤ 27 / 8 * (1 / beta0 ^ 2) *
            (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) := by
          gcongr
  have hK : (27 / 2) / t ^ 2 * Real.log (isingSusc 4 t) ≤
      (27 / 2) / beta0 ^ 2 * Real.log (isingSusc 4 t) := by
    have e1 : (27 / 2) / t ^ 2 = (27 / 2) * (1 / t ^ 2) := by ring
    have e2 : (27 / 2) / beta0 ^ 2 = (27 / 2) * (1 / beta0 ^ 2) := by ring
    rw [e1, e2]
    gcongr
  linarith

/-! ### Corollaries: the 4D log window without the bubble hypothesis -/

/-- **4D two-sided log-corrected window, bubble hypothesis discharged.** With `δ = β_c(4) - β`,
`A₀ = (27 / 8) β₀⁻² (log(1 + 4β_c(4)) + log(3 · 33⁴))` and `K₀ = (27 / 2) β₀⁻²`,
`1 / (8 δ) ≤ χ(β) ≤ (2 / (c δ)) (1 + A₀ + K₀ log (2 K₀ / (c δ)))`. -/
theorem ising4dSusc_two_sided_log_of_aizenmanGraham {beta0 β c : ℝ}
    (hbeta0 : 0 < beta0) (hc : 0 < c)
    (hreg : IsingSuscRegular 4 beta0) (hSL : IsingSimonLebowitz 4 beta0)
    (hblow : IsingSuscBlowUp 4) (hAG : IsingAizenmanGraham 4 beta0 c)
    (hβ : β ∈ Set.Ico beta0 (Ising.betaC 4)) :
    1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
      isingSusc 4 β ≤ 2 / (c * (Ising.betaC 4 - β)) *
        (1 + (27 / 8) / beta0 ^ 2 *
            (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) +
          (27 / 2) / beta0 ^ 2 *
            Real.log (2 * ((27 / 2) / beta0 ^ 2) / (c * (Ising.betaC 4 - β)))) := by
  have hβc : 0 < Ising.betaC 4 := lt_of_lt_of_le hbeta0 (hβ.1.trans hβ.2.le)
  have hA : 0 ≤ (27 / 8) / beta0 ^ 2 *
      (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) := by
    have h1 : 0 ≤ Real.log (1 + 4 * Ising.betaC 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (3 * 33 ^ 4 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  exact ising4dSusc_two_sided_log hc hA (by positivity) hreg hSL hblow hAG
    (ising4DBubbleLogBound_of_pos hbeta0) hβ

/-- **4D susceptibility exponent `1` up to logarithms, bubble hypothesis discharged:**
`log χ(β) / log (1 / (β_c(4) - β)) → 1` as `β ↑ β_c(4)`. -/
theorem ising4dSusc_log_ratio_tendsto_one_of_aizenmanGraham {beta0 c : ℝ}
    (hbeta0 : 0 < beta0) (hlt : beta0 < Ising.betaC 4) (hc : 0 < c)
    (hreg : IsingSuscRegular 4 beta0) (hSL : IsingSimonLebowitz 4 beta0)
    (hblow : IsingSuscBlowUp 4) (hAG : IsingAizenmanGraham 4 beta0 c) :
    Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
      (𝓝[<] Ising.betaC 4) (𝓝 1) := by
  have hA : 0 ≤ (27 / 8) / beta0 ^ 2 *
      (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) := by
    have h1 : 0 ≤ Real.log (1 + 4 * Ising.betaC 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (3 * 33 ^ 4 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  exact ising4dSusc_log_ratio_tendsto_one hlt hc hA (by positivity) hreg hSL hblow hAG
    (ising4DBubbleLogBound_of_pos hbeta0)

end InfiniteBubbleLog

end Triviality
end Ising
end StatMech
