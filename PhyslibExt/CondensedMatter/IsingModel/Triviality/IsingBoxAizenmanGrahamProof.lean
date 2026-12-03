/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamCore
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.CriticalBlockScaling

/-!
# Box Aizenman–Graham with the Coincidence Term

`IsingAizenmanGrahamCore` reduces the 4D log window to the box hypothesis
`BoxAizenmanGraham d β₀ C`: `agcBoxGauss ≤ (1 + C B) χ_Λ'`. The random-current proof of the
Aizenman–Graham inequality at zero field (Aizenman–Fernández 1986, Theorem 5.6 and the remark
giving (5.31)) does not give that form on a box. Writing `χ_Λ'` through the switching lemma,
the first-order term is `∑_x ⟨σ_vσ_x⟩ (⟨σ_0σ_u⟩ - ⟨σ_0σ_x⟩⟨σ_xσ_u⟩)`, so the proof yields

`agcBoxGauss - T_Λ ≤ (1 + C B) χ_Λ'`, `T_Λ = ∑_x ⟨σ_0σ_x⟩ ∑_u ∑_{v ~ u} ⟨σ_xσ_u⟩⟨σ_vσ_x⟩`,

with `C = 2β |J| = 4dβ`. The coincidence term `T_Λ` is the part of the Gaussian term where the
target `x` lies in the cluster of `0`.

* **The coincidence term** (`bagBoxT`) and its bound `T_Λ ≤ 2d B χ_Λ` (`bag_boxT_le`), with `B`
  the infinite-volume bubble: AM–GM on `⟨σ_xσ_u⟩⟨σ_vσ_x⟩`, degree `≤ 2d`, and domination of box
  correlations by translated infinite-volume ones.
* **Weaker box hypothesis** (`BoxAizenmanGrahamT d β₀ C`): `agcBoxGauss ≤ (1 + C B) χ_Λ' + T_Λ`.
  It follows from `BoxAizenmanGraham` (`boxAizenmanGrahamT_of_box`).
* **Infinite volume with an error term** (`bag_integrated_of_boxT`): for `β₀ ≤ s ≤ t < β_c(d)`,
  `2d (t - s) χ(s)² ≤ (1 + C B(t)) (χ(t) - χ(s)) + 2d (t - s) B(t) χ(t)`.
* **Absorbing the error** (`isingAGIntegrated_of_boxT`): where `8 B ≤ χ` on `[β₁, β_c(d))`, the
  error is absorbed on every interval with `χ(t) ≤ 2 χ(s)`, and intervals are chained by
  doubling `χ` (intermediate value theorem), giving `IsingAGIntegrated d β₁ (d / max 1 C)`.
* **4D** (`ising4dSusc_log_ratio_tendsto_one_of_boxT`): in `d = 4` the bubble bound
  `B ≤ A₀ + K₀ log χ` and `χ ≥ 1 / (8 (β_c - β))` give such a `β₁`, so the 4D exponent `1` up to
  logarithms follows from `BoxAizenmanGrahamT 4 β₀ C` alone.

Not proved here: `BoxAizenmanGrahamT` itself, the random-current core (Aizenman–Fernández 1986,
Lemmas 3.2, 3.3, 5.5 and the proof of Theorem 5.6 at `h = 0`).

## References

- M. Aizenman and R. Fernández, *On the critical behavior of the magnetization in
  high-dimensional Ising models*, J. Stat. Phys. 44 (1986), 393–454, §5.2.
- M. Aizenman and R. Graham, *On the renormalized coupling constant and the susceptibility in
  φ⁴₄ field theory and the Ising model in four dimensions*, Nucl. Phys. B 225 (1983), 261–288.
-/

@[expose] public section

open Filter Topology Set

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness

section BoxAizenmanGrahamProof

/-! ### A. The coincidence term -/

/-- The coincidence term `∑_x ⟨σ_0σ_x⟩ ∑_u ∑_{v ~ u} ⟨σ_xσ_u⟩⟨σ_vσ_x⟩` on the free box `Λ_n`. -/
noncomputable def bagBoxT (d n : ℕ) (β : ℝ) : ℝ :=
  ∑ x : {v // v ∈ Ising.boxFinset d n},
    freeCorr d β (Ising.boxFinset d n) (isrOrigin d n) x *
      ∑ u : {v // v ∈ Ising.boxFinset d n},
        ∑ v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u,
          freeCorr d β (Ising.boxFinset d n) x u * freeCorr d β (Ising.boxFinset d n) v x

lemma bag_boxT_nonneg {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ bagBoxT d n β :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (freeCorr_nonneg d hβ _ _ _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (freeCorr_nonneg d hβ _ _ _) (freeCorr_nonneg d hβ _ _ _))

/-- Box vertices have at most `2d` neighbours inside the box. -/
lemma bag_card_neighborFinset_le {d n : ℕ} (u : {v // v ∈ Ising.boxFinset d n}) :
    ((graphS d (Ising.boxFinset d n)).neighborFinset u).card ≤ 2 * d := by
  classical
  have hinj : Set.InjOn (fun w : {v // v ∈ Ising.boxFinset d n} => w.1)
      ↑((graphS d (Ising.boxFinset d n)).neighborFinset u) := fun a _ b _ h => Subtype.ext h
  have hsub : Finset.image (fun w : {v // v ∈ Ising.boxFinset d n} => w.1)
      ((graphS d (Ising.boxFinset d n)).neighborFinset u) ⊆
      (hypercubicLattice d).neighborFinset u.1 := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    simpa [graphS] using hw
  have h1 := Finset.card_image_of_injOn hinj
  have h2 := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree (hypercubicLattice d), degree_eq d u.1] at h2
  omega

/-- Double sums over neighbours: `∑_u ∑_{v ~ u} f(v) ≤ 2d ∑_v f(v)` for `f ≥ 0`. -/
lemma bag_sum_neighbor_le {d n : ℕ} (f : {v // v ∈ Ising.boxFinset d n} → ℝ)
    (hf : ∀ v, 0 ≤ f v) :
    ∑ u : {v // v ∈ Ising.boxFinset d n},
        ∑ v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u, f v ≤
      (2 * d : ℝ) * ∑ v : {v // v ∈ Ising.boxFinset d n}, f v := by
  classical
  set G := graphS d (Ising.boxFinset d n)
  have hswap : ∑ u, ∑ v ∈ G.neighborFinset u, f v = ∑ v, ∑ u ∈ G.neighborFinset v, f v := by
    simp_rw [SimpleGraph.neighborFinset_eq_filter (G := G), Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [G.adj_comm]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h := bag_card_neighborFinset_le (d := d) (n := n) v
  have h' : (((G.neighborFinset v).card : ℕ) : ℝ) ≤ 2 * d := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right h' (hf v)

/-- **Row bubbles in the box are at most the infinite-volume bubble:**
`∑_u ⟨σ_aσ_u⟩_{Λ_n}² ≤ B` and `∑_v ⟨σ_vσ_a⟩_{Λ_n}² ≤ B`. -/
lemma bag_row_bubble_le {d n : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) (a : {v // v ∈ Ising.boxFinset d n}) :
    ∑ u : {v // v ∈ Ising.boxFinset d n}, freeCorr d β (Ising.boxFinset d n) a u ^ 2 ≤
        isingBubble d β ∧
      ∑ v : {v // v ∈ Ising.boxFinset d n}, freeCorr d β (Ising.boxFinset d n) v a ^ 2 ≤
        isingBubble d β := by
  classical
  have hsum := iag_bubble_summable hd hβ hlt
  have hf0 : ∀ y, 0 ≤ freePhysTwoPoint d β y ^ 2 := fun y => sq_nonneg _
  have key : ∀ (g : {v // v ∈ Ising.boxFinset d n} → Site d), Function.Injective g →
      ∑ u : {v // v ∈ Ising.boxFinset d n}, freePhysTwoPoint d β (g u) ^ 2 ≤ isingBubble d β := by
    intro g hg
    unfold isingBubble
    rw [← Finset.sum_image (f := fun y => freePhysTwoPoint d β y ^ 2)
      (fun x _ y _ h => hg h)]
    exact hsum.sum_le_tsum _ fun y _ => hf0 y
  refine ⟨le_trans (Finset.sum_le_sum fun u _ => ?_) (key (fun u => u.1 - a.1) ?_),
    le_trans (Finset.sum_le_sum fun v _ => ?_) (key (fun v => a.1 - v.1) ?_)⟩
  · exact pow_le_pow_left₀ (freeCorr_nonneg d hβ _ _ _)
      (freeCorr_le_freePhysTwoPoint_sub hβ (Ising.boxFinset d n) a u) 2
  · intro u w h
    exact Subtype.ext (sub_left_injective h)
  · exact pow_le_pow_left₀ (freeCorr_nonneg d hβ _ _ _)
      (freeCorr_le_freePhysTwoPoint_sub hβ (Ising.boxFinset d n) v a) 2
  · intro u w h
    exact Subtype.ext (sub_right_injective h)

/-- **The coincidence term is at most `2d B χ_Λ`.** -/
theorem bag_boxT_le {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d)
    (n : ℕ) : bagBoxT d n β ≤ (2 * d : ℝ) * isingBubble d β * isrBoxSusc d n β := by
  classical
  set S := Ising.boxFinset d n
  have hinner : ∀ x : {v // v ∈ S},
      ∑ u : {v // v ∈ S}, ∑ v ∈ (graphS d S).neighborFinset u,
          freeCorr d β S x u * freeCorr d β S v x ≤ (2 * d : ℝ) * isingBubble d β := by
    intro x
    have hamgm : ∀ u v : {v // v ∈ S}, freeCorr d β S x u * freeCorr d β S v x ≤
        (freeCorr d β S x u ^ 2 + freeCorr d β S v x ^ 2) / 2 := fun u v => by
      nlinarith [sq_nonneg (freeCorr d β S x u - freeCorr d β S v x)]
    obtain ⟨hB1, hB2⟩ := bag_row_bubble_le hd hβ hlt x
    have hdeg := bag_card_neighborFinset_le (d := d) (n := n)
    have h1 : ∑ u : {v // v ∈ S}, ∑ v ∈ (graphS d S).neighborFinset u,
        freeCorr d β S x u ^ 2 ≤ (2 * d : ℝ) * ∑ u : {v // v ∈ S}, freeCorr d β S x u ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h' : (((graphS d S).neighborFinset u).card : ℝ) ≤ 2 * d := by exact_mod_cast hdeg u
      exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
    have h2 := bag_sum_neighbor_le (d := d) (n := n) (fun v => freeCorr d β S v x ^ 2)
      (fun _ => sq_nonneg _)
    have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
    calc ∑ u : {v // v ∈ S}, ∑ v ∈ (graphS d S).neighborFinset u,
          freeCorr d β S x u * freeCorr d β S v x
        ≤ ∑ u : {v // v ∈ S}, ∑ v ∈ (graphS d S).neighborFinset u,
            (freeCorr d β S x u ^ 2 + freeCorr d β S v x ^ 2) / 2 :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hamgm u v
      _ = (∑ u : {v // v ∈ S}, ∑ v ∈ (graphS d S).neighborFinset u,
              freeCorr d β S x u ^ 2 +
            ∑ u : {v // v ∈ S}, ∑ v ∈ (graphS d S).neighborFinset u,
              freeCorr d β S v x ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ ((2 * d : ℝ) * isingBubble d β + (2 * d : ℝ) * isingBubble d β) / 2 := by
          have := mul_le_mul_of_nonneg_left hB1 hd0
          have := mul_le_mul_of_nonneg_left hB2 hd0
          linarith
      _ = (2 * d : ℝ) * isingBubble d β := by ring
  unfold bagBoxT isrBoxSusc
  simp_rw [isr_expect_eq_freeCorr]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hinner x) (freeCorr_nonneg d hβ _ _ _)

/-! ### B. The box hypothesis with the coincidence term -/

/-- **Box Aizenman–Graham with the coincidence term** (named hypothesis): on every box `Λ_n` and
for `β ∈ [β₀, β_c(d))`, `agcBoxGauss ≤ (1 + C B(β)) χ_{Λ_n}'(β) + T_{Λ_n}(β)`. -/
def BoxAizenmanGrahamT (d : ℕ) (β₀ C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ β ∈ Ico β₀ (Ising.betaC d),
    ∃ D, HasDerivAt (isrBoxSusc d n) D β ∧
      agcBoxGauss d n β ≤ (1 + C * isingBubble d β) * D + bagBoxT d n β

/-- The hypothesis of `IsingAizenmanGrahamCore` implies the weaker one (`T_Λ ≥ 0`). -/
theorem boxAizenmanGrahamT_of_box {d : ℕ} {β₀ C : ℝ} (hβ₀ : 0 ≤ β₀)
    (h : BoxAizenmanGraham d β₀ C) : BoxAizenmanGrahamT d β₀ C := by
  intro n β hβ
  obtain ⟨D, hD, hle⟩ := h n β hβ
  exact ⟨D, hD, hle.trans (le_add_of_nonneg_right (bag_boxT_nonneg (hβ₀.trans hβ.1) n))⟩

/-- The box susceptibility is nondecreasing in `β ≥ 0`. -/
lemma bag_boxSusc_mono {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    isrBoxSusc d n s ≤ isrBoxSusc d n t := by
  unfold isrBoxSusc
  simp_rw [isr_expect_eq_freeCorr]
  exact Finset.sum_le_sum fun x _ => freeCorr_mono_beta hs hst _ _ _

/-- **Integration on the box.** Under `BoxAizenmanGrahamT d β₀ C`, for `β₀ ≤ s ≤ t < β_c(d)`,
`(t - s) (agcBoxGauss(s) - 2d B(t) χ_{Λ_n}(t)) ≤ (1 + C B(t)) (χ_{Λ_n}(t) - χ_{Λ_n}(s))`. -/
theorem bag_box_integrated {d : ℕ} (hd : 2 ≤ d) {β₀ C : ℝ} (hβ₀ : 0 ≤ β₀) (hC : 0 ≤ C)
    (h : BoxAizenmanGrahamT d β₀ C) {s t : ℝ} (hs : β₀ ≤ s) (hst : s ≤ t)
    (ht : t < Ising.betaC d) (n : ℕ) :
    (t - s) * (agcBoxGauss d n s - (2 * d : ℝ) * isingBubble d t * isrBoxSusc d n t) ≤
      (1 + C * isingBubble d t) * (isrBoxSusc d n t - isrBoxSusc d n s) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hs0 : 0 ≤ s := hβ₀.trans hs
  have hderiv : ∀ ξ ∈ Icc s t,
      HasDerivAt (isrBoxSusc d n) (deriv (isrBoxSusc d n) ξ) ξ ∧
        agcBoxGauss d n s ≤ (1 + C * isingBubble d ξ) * deriv (isrBoxSusc d n) ξ +
          (2 * d : ℝ) * isingBubble d t * isrBoxSusc d n t := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hs0.trans hξ.1
    have hξlt : ξ < Ising.betaC d := hξ.2.trans_lt ht
    obtain ⟨D, hD, hle⟩ := h n ξ ⟨hs.trans hξ.1, hξlt⟩
    rw [hD.deriv]
    refine ⟨hD, ?_⟩
    have hG := agc_boxGauss_mono (d := d) hs0 hξ.1 n
    have hT := bag_boxT_le hd hξ0 hξlt n
    have hB := (iag_bubble_sub_le hd hξ0 hξ.2 ht).1
    have hχ := bag_boxSusc_mono (d := d) hξ0 hξ.2 n
    have hBξ := isingBubble_nonneg d ξ
    have hχ0 : 0 ≤ isrBoxSusc d n ξ := by
      unfold isrBoxSusc
      simp_rw [isr_expect_eq_freeCorr]
      exact Finset.sum_nonneg fun _ _ => freeCorr_nonneg d hξ0 _ _ _
    have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
    have h1 : (2 * d : ℝ) * isingBubble d ξ * isrBoxSusc d n ξ ≤
        (2 * d : ℝ) * isingBubble d t * isrBoxSusc d n t :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hd0) hχ hχ0
        (mul_nonneg hd0 (isingBubble_nonneg d t))
    linarith
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (isrBoxSusc d n)
    (deriv (isrBoxSusc d n)) hlt
    (fun ξ hξ => (hderiv ξ hξ).1.continuousAt.continuousWithinAt)
    (fun ξ hξ => (hderiv ξ (Set.Ioo_subset_Icc_self hξ)).1)
  have hb := (hderiv c (Set.Ioo_subset_Icc_self hc)).2
  have hts : 0 < t - s := sub_pos.mpr hlt
  have hslope : 0 ≤ deriv (isrBoxSusc d n) c := by
    rw [hceq]
    exact div_nonneg (by linarith [bag_boxSusc_mono (d := d) hs0 hst n]) hts.le
  have hBc := (iag_bubble_sub_le hd (hs0.trans hc.1.le) hc.2.le ht).1
  have hK : (1 + C * isingBubble d c) * deriv (isrBoxSusc d n) c ≤
      (1 + C * isingBubble d t) * deriv (isrBoxSusc d n) c :=
    mul_le_mul_of_nonneg_right (by nlinarith) hslope
  have hb' : agcBoxGauss d n s ≤ (1 + C * isingBubble d t) * deriv (isrBoxSusc d n) c +
      (2 * d : ℝ) * isingBubble d t * isrBoxSusc d n t := by linarith
  rw [hceq] at hb'
  have hdiv : (t - s) * ((1 + C * isingBubble d t) *
      ((isrBoxSusc d n t - isrBoxSusc d n s) / (t - s))) =
      (1 + C * isingBubble d t) * (isrBoxSusc d n t - isrBoxSusc d n s) := by
    field_simp
  have := mul_le_mul_of_nonneg_left hb' hts.le
  rw [mul_add, hdiv] at this
  linarith

/-! ### C. Passage to infinite volume, with the error term -/

/-- **Box to infinite volume, with the coincidence error.** Under `BoxAizenmanGrahamT d β₀ C`, for
`β₀ ≤ s ≤ t < β_c(d)`, `2d (t - s) χ(s)² ≤ (1 + C B(t)) (χ(t) - χ(s)) + 2d (t - s) B(t) χ(t)`. -/
theorem bag_integrated_of_boxT {d : ℕ} (hd : 2 ≤ d) {β₀ C : ℝ} (hβ₀ : 0 ≤ β₀) (hC : 0 ≤ C)
    (h : BoxAizenmanGrahamT d β₀ C) {s t : ℝ} (hs : β₀ ≤ s) (hst : s ≤ t)
    (ht : t < Ising.betaC d) :
    (2 * d : ℝ) * (t - s) * isingSusc d s ^ 2 ≤
      (1 + C * isingBubble d t) * (isingSusc d t - isingSusc d s) +
        (2 * d : ℝ) * (t - s) * isingBubble d t * isingSusc d t := by
  have hs0 : 0 ≤ s := hβ₀.trans hs
  have ht0 : 0 ≤ t := hs0.trans hst
  set K := 1 + C * isingBubble d t
  have hK : 0 ≤ K := by
    have := isingBubble_nonneg d t
    positivity
  set E := (2 * d : ℝ) * (t - s) * isingBubble d t * isingSusc d t
  set P : ℕ → ℝ := fun R => ∑ x ∈ Ising.boxFinset d R, freePhysTwoPoint d s x
  have hR : ∀ R : ℕ, (2 * d : ℝ) * (t - s) * P R ^ 2 + K * P R ≤ K * isingSusc d t + E := by
    intro R
    set A : ℕ → ℝ := fun n => ∑ x ∈ Ising.boxFinset d R, freeBoxPhysTwoPoint d n s x
    have hA : Tendsto A atTop (𝓝 (P R)) :=
      tendsto_finsetSum _ fun x _ => i4b_tendsto_freeBoxPhys hs0 x
    have hA' : Tendsto (fun n => A (n - (R + 1))) atTop (𝓝 (P R)) :=
      hA.comp (tendsto_sub_atTop_nat (R + 1))
    have hlim : Tendsto (fun n => (2 * d : ℝ) * (t - s) * (A (n - (R + 1)) * A n) + K * A n)
        atTop (𝓝 ((2 * d : ℝ) * (t - s) * (P R * P R) + K * P R)) :=
      ((hA'.mul hA).const_mul _).add (hA.const_mul K)
    rw [sq]
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (2 * (R + 1))] with n hn
    have hm : R ≤ n - (R + 1) := by omega
    have hAm : A (n - (R + 1)) ≤ isrBoxSusc d (n - (R + 1)) s :=
      isr_sum_freeBoxPhys_le hs0 _ fun x hx =>
        Ising.mem_boxFinset.mpr (box_mono d hm (Ising.mem_boxFinset.mp hx))
    have hAn : A n ≤ isrBoxSusc d n s :=
      isr_sum_freeBoxPhys_le hs0 _ fun x hx =>
        Ising.mem_boxFinset.mpr (box_mono d (by omega) (Ising.mem_boxFinset.mp hx))
    have hA0 : 0 ≤ A n := Finset.sum_nonneg fun x hx => by
      have hxn : x ∈ Ising.boxFinset d n :=
        Ising.mem_boxFinset.mpr (box_mono d (by omega) (Ising.mem_boxFinset.mp hx))
      rw [isr_freeBoxPhys_eq_freeCorr s hxn]
      exact freeCorr_nonneg d hs0 _ _ _
    have hG := agc_boxGauss_ge (d := d) (n := n) (m := n - (R + 1)) (R := R) hs0
      (by omega) (by omega)
    have hI := bag_box_integrated hd hβ₀ hC h hs hst ht n
    have hχt := isr_boxSusc_le_susc hd ht0 ht n
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have h1 : (2 * d : ℝ) * (t - s) * (A (n - (R + 1)) * A n) ≤ (t - s) * agcBoxGauss d n s := by
      have h2 : (2 * d : ℝ) * A (n - (R + 1)) * A n ≤
          (2 * d : ℝ) * isrBoxSusc d (n - (R + 1)) s * A n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAm (by positivity)) hA0
      have h3 := mul_le_mul_of_nonneg_left (h2.trans hG) hts
      linarith
    have h4 : K * (isrBoxSusc d n t - isrBoxSusc d n s) ≤ K * (isingSusc d t - A n) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    have h5 : (t - s) * ((2 * d : ℝ) * isingBubble d t * isrBoxSusc d n t) ≤ E := by
      have hB := isingBubble_nonneg d t
      have := mul_le_mul_of_nonneg_left hχt
        (mul_nonneg hts (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d) hB))
      simp only [E]
      nlinarith
    have hI' : (t - s) * agcBoxGauss d n s ≤
        K * (isrBoxSusc d n t - isrBoxSusc d n s) +
          (t - s) * ((2 * d : ℝ) * isingBubble d t * isrBoxSusc d n t) := by
      have := hI
      simp only [K]
      linarith
    linarith
  have hsum := (isingSusc_summable_subcritical hd hs0 (lt_of_le_of_lt hst ht)).1
  have hP : Tendsto P atTop (𝓝 (isingSusc d s)) := agc_tendsto_boxSum hsum
  have hlim : Tendsto (fun R => (2 * d : ℝ) * (t - s) * P R ^ 2 + K * P R) atTop
      (𝓝 ((2 * d : ℝ) * (t - s) * isingSusc d s ^ 2 + K * isingSusc d s)) :=
    ((hP.pow 2).const_mul _).add (hP.const_mul K)
  have := le_of_tendsto' hlim hR
  linarith

/-! ### D. Absorbing the error term by doubling -/

/-- **One step.** If `8 B ≤ χ` at `t` and `χ(t) ≤ 2 χ(s)`, the error term is absorbed:
`d (t - s) χ(s)² ≤ max 1 C (1 + B(t)) (χ(t) - χ(s))`. -/
lemma bag_step {d : ℕ} (hd : 2 ≤ d) {β₀ C : ℝ} (hβ₀ : 0 ≤ β₀) (hC : 0 ≤ C)
    (h : BoxAizenmanGrahamT d β₀ C) {s t : ℝ} (hs : β₀ ≤ s) (hst : s ≤ t)
    (ht : t < Ising.betaC d) (hBt : 8 * isingBubble d t ≤ isingSusc d t)
    (h2 : isingSusc d t ≤ 2 * isingSusc d s) :
    (d : ℝ) * (t - s) * isingSusc d s ^ 2 ≤
      max 1 C * (1 + isingBubble d t) * (isingSusc d t - isingSusc d s) := by
  have hs0 : 0 ≤ s := hβ₀.trans hs
  have hmain := bag_integrated_of_boxT hd hβ₀ hC h hs hst ht
  have hmono := isr_susc_mono hd hs0 hst ht
  have hB := isingBubble_nonneg d t
  have hχt0 : 0 ≤ isingSusc d t := by linarith
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hd0 : (0 : ℝ) ≤ d := by positivity
  -- `B(t) χ(t) ≤ χ(t)² / 8 ≤ χ(s)² / 2`
  have hBχ : isingBubble d t * isingSusc d t ≤ isingSusc d s ^ 2 / 2 := by
    have h1 : isingBubble d t * isingSusc d t ≤ isingSusc d t ^ 2 / 8 := by nlinarith
    have h3 : isingSusc d t ^ 2 ≤ (2 * isingSusc d s) ^ 2 := pow_le_pow_left₀ hχt0 h2 2
    nlinarith
  have hE : (2 * d : ℝ) * (t - s) * isingBubble d t * isingSusc d t ≤
      (d : ℝ) * (t - s) * isingSusc d s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hBχ (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d) hts)
    nlinarith
  have hK : 1 + C * isingBubble d t ≤ max 1 C * (1 + isingBubble d t) := by
    have h1 : (1 : ℝ) ≤ max 1 C := le_max_left 1 C
    have h2 : C ≤ max 1 C := le_max_right 1 C
    nlinarith
  have hK' : (1 + C * isingBubble d t) * (isingSusc d t - isingSusc d s) ≤
      max 1 C * (1 + isingBubble d t) * (isingSusc d t - isingSusc d s) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  nlinarith

/-- **Doubling.** If `8 B ≤ χ` on `[β₁, β_c(d))` (`β₁ ≥ β₀`), then for every `k`, the integrated
inequality with `c = d / max 1 C` holds on `β₁ ≤ s ≤ t < β_c(d)` whenever `χ(t) ≤ 2^k χ(s)`. -/
lemma bag_doubling {d : ℕ} (hd : 2 ≤ d) {β₀ β₁ C : ℝ} (hβ₀ : 0 ≤ β₀) (h01 : β₀ ≤ β₁)
    (hC : 0 ≤ C) (h : BoxAizenmanGrahamT d β₀ C)
    (hsmall : ∀ β ∈ Ico β₁ (Ising.betaC d), 8 * isingBubble d β ≤ isingSusc d β) (k : ℕ) :
    ∀ s t, β₁ ≤ s → s ≤ t → t < Ising.betaC d → isingSusc d t ≤ 2 ^ k * isingSusc d s →
      (d : ℝ) * (t - s) * isingSusc d s ^ 2 ≤
        max 1 C * (1 + isingBubble d t) * (isingSusc d t - isingSusc d s) := by
  induction k with
  | zero =>
    intro s t hs hst ht hk
    have hχs := isr_one_le_susc hd (hβ₀.trans (h01.trans hs)) (lt_of_le_of_lt hst ht)
    exact bag_step hd hβ₀ hC h (h01.trans hs) hst ht (hsmall t ⟨hs.trans hst, ht⟩)
      (by simp at hk; linarith)
  | succ k ih =>
    intro s t hs hst ht hk
    have hs0 : 0 ≤ s := hβ₀.trans (h01.trans hs)
    have hslt : s < Ising.betaC d := lt_of_le_of_lt hst ht
    have hχs := isr_one_le_susc hd hs0 hslt
    by_cases h2 : isingSusc d t ≤ 2 * isingSusc d s
    · exact bag_step hd hβ₀ hC h (h01.trans hs) hst ht (hsmall t ⟨hs.trans hst, ht⟩) h2
    push Not at h2
    -- an intermediate point with `χ(r) = 2 χ(s)`
    have hcont : ContinuousOn (isingSusc d) (Icc s t) :=
      (iag_susc_continuousOn hd hβ₀).mono fun x hx =>
        ⟨h01.trans (hs.trans hx.1), lt_of_le_of_lt hx.2 ht⟩
    obtain ⟨r, hr, hχr⟩ := intermediate_value_Icc hst hcont
      ⟨by linarith, h2.le⟩
    have hr0 : 0 ≤ r := hs0.trans hr.1
    have hrlt : r < Ising.betaC d := lt_of_le_of_lt hr.2 ht
    have h1 := bag_step hd hβ₀ hC h (h01.trans hs) hr.1 hrlt
      (hsmall r ⟨hs.trans hr.1, hrlt⟩) (by rw [hχr])
    have hrt := ih r t (hs.trans hr.1) hr.2 ht (by rw [hχr, pow_succ] at *; linarith)
    have hBr := (iag_bubble_sub_le hd hr0 hr.2 ht).1
    have hmono := isr_susc_mono hd hs0 hr.1 hrlt
    have hM : 1 ≤ max 1 C := le_max_left 1 C
    have hB0 := isingBubble_nonneg d r
    have hsq : isingSusc d s ^ 2 ≤ isingSusc d r ^ 2 := pow_le_pow_left₀ (by linarith) hmono 2
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have htr : 0 ≤ t - r := by linarith [hr.2]
    have h3 : (d : ℝ) * (t - r) * isingSusc d s ^ 2 ≤ (d : ℝ) * (t - r) * isingSusc d r ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hd0 htr)
    have h4 : max 1 C * (1 + isingBubble d r) * (isingSusc d r - isingSusc d s) ≤
        max 1 C * (1 + isingBubble d t) * (isingSusc d r - isingSusc d s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
    nlinarith

/-- **Error absorbed:** if `8 B ≤ χ` on `[β₁, β_c(d))` with `β₀ ≤ β₁`, then
`BoxAizenmanGrahamT d β₀ C → IsingAGIntegrated d β₁ (d / max 1 C)`. -/
theorem isingAGIntegrated_of_boxT {d : ℕ} (hd : 2 ≤ d) {β₀ β₁ C : ℝ} (hβ₀ : 0 ≤ β₀)
    (h01 : β₀ ≤ β₁) (hC : 0 ≤ C) (h : BoxAizenmanGrahamT d β₀ C)
    (hsmall : ∀ β ∈ Ico β₁ (Ising.betaC d), 8 * isingBubble d β ≤ isingSusc d β) :
    IsingAGIntegrated d β₁ ((d : ℝ) / max 1 C) := by
  intro s t hs hst ht
  have hs0 : 0 ≤ s := hβ₀.trans (h01.trans hs)
  have hχs := isr_one_le_susc hd hs0 (lt_of_le_of_lt hst ht)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (isingSusc d t) (by norm_num : (1 : ℝ) < 2)
  have hk' : isingSusc d t ≤ 2 ^ k * isingSusc d s := by
    have : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith
  have hmain := bag_doubling hd hβ₀ h01 hC h hsmall k s t hs hst ht hk'
  have hmax : 0 < max 1 C := lt_of_lt_of_le one_pos (le_max_left 1 C)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hmax]
  nlinarith

/-! ### E. The 4D log window from the weaker box hypothesis -/

/-- `8 (A + K log y) ≤ y` for all large `y`. -/
lemma bag_log_absorb {A K : ℝ} (hK : 0 ≤ K) :
    ∃ M, 1 ≤ M ∧ ∀ y, M ≤ y → 8 * (A + K * Real.log y) ≤ y := by
  refine ⟨max 1 (max (16 * A) ((32 * K) ^ 2)), le_max_left _ _, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hyA : 16 * A ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hyK : (32 * K) ^ 2 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have hy0 : 0 < y := by linarith
  have hsq0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hlog : Real.log y ≤ 2 * Real.sqrt y := by
    have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hsq0
    have h2 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy0.le
    linarith
  have hKs : 32 * K ≤ Real.sqrt y := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 32 * K)]
    exact Real.sqrt_le_sqrt hyK
  have hss : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
  have h3 : 16 * K * Real.sqrt y ≤ y / 2 := by nlinarith
  have h4 : K * Real.log y ≤ K * (2 * Real.sqrt y) := mul_le_mul_of_nonneg_left hlog hK
  nlinarith

/-- **A threshold where the error is absorbed in `d = 4`:** for `0 < β₀ < β_c(4)` there is
`β₁ ∈ [β₀, β_c(4))` with `8 B ≤ χ` on `[β₁, β_c(4))`. -/
theorem bag_exists_threshold {beta0 : ℝ} (hbeta0 : 0 < beta0) (hlt : beta0 < Ising.betaC 4) :
    ∃ β₁, beta0 ≤ β₁ ∧ β₁ < Ising.betaC 4 ∧
      ∀ β ∈ Ico β₁ (Ising.betaC 4), 8 * isingBubble 4 β ≤ isingSusc 4 β := by
  set A := (27 / 8) / beta0 ^ 2 * (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4))
  set K := (27 / 2) / beta0 ^ 2
  have hβc := isr_betaC_pos (d := 4) (by norm_num)
  have hK : 0 ≤ K := by positivity
  obtain ⟨M, hM1, hM⟩ := bag_log_absorb (A := A) hK
  have hbub := ising4DBubbleLogBound_of_pos hbeta0
  refine ⟨max beta0 (Ising.betaC 4 - 1 / (8 * M)), le_max_left _ _, ?_, fun β hβ => ?_⟩
  · refine max_lt hlt ?_
    have : 0 < 1 / (8 * M) := by positivity
    linarith
  have hβ0 : beta0 ≤ β := (le_max_left _ _).trans hβ.1
  have hδ : Ising.betaC 4 - β ≤ 1 / (8 * M) := by
    have := (le_max_right beta0 (Ising.betaC 4 - 1 / (8 * M))).trans hβ.1
    linarith
  have hδ0 : 0 < Ising.betaC 4 - β := sub_pos.mpr hβ.2
  have hmf := ising4dSusc_ge_meanfield (hbeta0.le.trans hβ0) hβ.2
  have hχM : M ≤ isingSusc 4 β := by
    refine le_trans ?_ hmf
    rw [le_div_iff₀ (by positivity)]
    have : 8 * (Ising.betaC 4 - β) ≤ 1 / M := by
      have := mul_le_mul_of_nonneg_left hδ (by norm_num : (0 : ℝ) ≤ 8)
      rwa [show (8 : ℝ) * (1 / (8 * M)) = 1 / M by field_simp] at this
    have hM0 : 0 < M := by linarith
    calc M * (8 * (Ising.betaC 4 - β)) ≤ M * (1 / M) :=
          mul_le_mul_of_nonneg_left this hM0.le
      _ = 1 := by field_simp
  have hB := hbub β ⟨hβ0, hβ.2⟩
  have := hM _ hχM
  simp only [A, K] at this
  linarith

/-- **4D integrated Aizenman–Graham from the weaker box hypothesis:** there is
`β₁ ∈ [β₀, β_c(4))` with `IsingAGIntegrated 4 β₁ (4 / max 1 C)`. -/
theorem isingAGIntegrated_four_of_boxT {beta0 C : ℝ} (hbeta0 : 0 < beta0)
    (hlt : beta0 < Ising.betaC 4) (hC : 0 ≤ C) (h : BoxAizenmanGrahamT 4 beta0 C) :
    ∃ β₁, beta0 ≤ β₁ ∧ β₁ < Ising.betaC 4 ∧ IsingAGIntegrated 4 β₁ (4 / max 1 C) := by
  obtain ⟨β₁, h01, h1lt, hsmall⟩ := bag_exists_threshold hbeta0 hlt
  refine ⟨β₁, h01, h1lt, ?_⟩
  have := isingAGIntegrated_of_boxT (d := 4) (by norm_num) hbeta0.le h01 hC h hsmall
  norm_num at this
  exact this

/-- **4D exponent `1` up to logarithms from `BoxAizenmanGrahamT 4 β₀ C` alone:**
`log χ(β) / log (1 / (β_c(4) - β)) → 1` as `β ↑ β_c(4)`. -/
theorem ising4dSusc_log_ratio_tendsto_one_of_boxT {beta0 C : ℝ} (hbeta0 : 0 < beta0)
    (hlt : beta0 < Ising.betaC 4) (hC : 0 ≤ C) (h : BoxAizenmanGrahamT 4 beta0 C) :
    Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
      (𝓝[<] Ising.betaC 4) (𝓝 1) := by
  obtain ⟨β₁, h01, h1lt, hint⟩ := isingAGIntegrated_four_of_boxT hbeta0 hlt hC h
  have hc : (0 : ℝ) < 4 / max 1 C :=
    div_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))
  exact ising4dSusc_log_ratio_tendsto_one_of_integrated (hbeta0.trans_le h01) h1lt hc hint

/-- **4D two-sided log window from `BoxAizenmanGrahamT 4 β₀ C`:** there is `β₁ ∈ [β₀, β_c(4))`
such that for `β ∈ [β₁, β_c(4))`, with `c = 4 / max 1 C` and `δ = β_c(4) - β`,
`1 / (8 δ) ≤ χ(β) ≤ (2 / (c δ)) (1 + A₁ + K₁ log (2 K₁ / (c δ)))`, `A₁, K₁` as in
`ising4dSusc_two_sided_log_of_integrated` at `β₁`. -/
theorem ising4dSusc_two_sided_log_of_boxT {beta0 C : ℝ} (hbeta0 : 0 < beta0)
    (hlt : beta0 < Ising.betaC 4) (hC : 0 ≤ C) (h : BoxAizenmanGrahamT 4 beta0 C) :
    ∃ β₁, beta0 ≤ β₁ ∧ β₁ < Ising.betaC 4 ∧ ∀ β ∈ Ico β₁ (Ising.betaC 4),
      1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
        isingSusc 4 β ≤ 2 / ((4 / max 1 C) * (Ising.betaC 4 - β)) *
          (1 + (27 / 8) / β₁ ^ 2 *
              (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) +
            (27 / 2) / β₁ ^ 2 *
              Real.log (2 * ((27 / 2) / β₁ ^ 2) / ((4 / max 1 C) * (Ising.betaC 4 - β)))) := by
  obtain ⟨β₁, h01, h1lt, hint⟩ := isingAGIntegrated_four_of_boxT hbeta0 hlt hC h
  have hc : (0 : ℝ) < 4 / max 1 C :=
    div_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))
  exact ⟨β₁, h01, h1lt, fun β hβ =>
    ising4dSusc_two_sided_log_of_integrated (hbeta0.trans_le h01) hc hint hβ⟩

end BoxAizenmanGrahamProof

end Triviality
end Ising
end StatMech
