/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCIntersectionClustering

/-!
# Dyadic-Annulus Bubbles and the Diagonal Obstruction to Uniform ADC Multiplicity

This module studies the multi-scale intersection-multiplicity hypothesis `hmult` of
`adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity` (`ADCIntersectionClustering`).

1. **Diagonal Ursell value and diagonal multiplicity bound (`Section A`, unconditional):**
   * `ursell4_diag`: `U_4(x, x, x, x) = -2` on every finite Ising graph.
   * `adc_multiscale_diag_le_quarticBubble`: if a pairwise-disjoint annulus family satisfies the
     scale-wise conditional intersection bounds of `adc_multiscale_ursell4_le` at the diagonal
     quadruple `(x, x, x, x)`, then `∑_j δ_j ≤ ∑_u ⟨σ_x σ_u⟩⁴` (the quartic bubble at `x`).
2. **Dyadic-annulus bubble bounds (`Section B`, unconditional finite sums):**
   for any nonnegative `g` with a pointwise inverse-square bound `g u ≤ C / ρ(u)²` and dyadic shell
   counts `#{2^j ≤ ρ < 2^(j+1)} ≤ K · 16^j` (the 4D volume growth):
   * `dyadicAnnulus_sq_sum_le`: each dyadic annulus carries bubble `∑ g² ≤ K C²`, uniformly in `j`
     (the 4D "one unit of bubble per scale" bound);
   * `quartic_sum_le_of_dyadic`: the quartic sum `∑ g⁴ ≤ #{ρ = 0} + (16 / 15) K C⁴` is bounded.
3. **Concrete `ℤ⁴` boxes (`Section C`):** the sup-distance `supDist`, the shell count
   `#{u ∈ B : supDist x u < 2^(j+1)} ≤ 625 · 16^j`, and the quartic-bubble bound on critical boxes
   under a pointwise infrared bound `⟨σ_x σ_u⟩ ≤ C / supDist(x, u)²`.
4. **Obstruction (`Section D`):** `adc_4d_hmult_not_of_pointwise_ir` shows that, under that
   pointwise infrared bound, the hypothesis `hmult` of
   `adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity` **cannot hold** for any
   `M → ∞`: the diagonal quadruple caps every admissible multiplicity sum by a constant.

## Scope note

The pointwise infrared bound `⟨σ_0 σ_x⟩_{β_c} ≤ C |x|^{-(d-2)}` on `ℤ^d`, `d ≥ 3`, is a classical
theorem (Fröhlich–Simon–Spencer 1976 with Messager–Miracle-Solé 1977), but it is **not** formalized
in this repository (only the integrated ball bound
`critical_ising_ball_susceptibility_le_dim_ge_three` is). It is therefore an explicit hypothesis of
every Section C/D theorem.

Section D means that the target "diverging annulus multiplicity `∑_j δ_{R,j} → ∞` for every
quadruple" is false as stated. In Aizenman–Duminil-Copin (2021) the multiplicity grows only for
quadruples at mutual distance `≥ L`, like `log L`; near-diagonal quadruples are handled by the plain
tree-graph bound. A usable interface must restrict `hmult` to well-separated quadruples and bound
the near-diagonal part of the 4th-cumulant sum separately.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
- J. Fröhlich, B. Simon, and T. Spencer, *Infrared bounds, phase transitions and continuous
  symmetry breaking*, Comm. Math. Phys. 50 (1976), 79–95.
- A. Messager and S. Miracle-Solé, *Correlation functions and boundary conditions in the Ising
  ferromagnet*, J. Stat. Phys. 17 (1977), 245–262.
-/

@[expose] public section

open Finset Filter

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Sharpness

/-! ## A. Diagonal Ursell Value and Diagonal Multiplicity Bound -/

section Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma expectationJ_empty (β : ℝ) (J : Sym2 V → ℝ) : expectationJ G β J ∅ = 1 := by
  unfold expectationJ
  simp only [spinProd_empty, one_mul]
  exact div_self (partitionJ_pos G β J).ne'

lemma twoPt_self (β : ℝ) (J : Sym2 V → ℝ) (x : V) : twoPt G β J x x = 1 := by
  unfold twoPt
  rw [pairSrc_self, expectationJ_empty]

/-- The diagonal 4-point Ursell function: `U_4(x, x, x, x) = 1 - 3 = -2`. -/
theorem ursell4_diag (β : ℝ) (J : Sym2 V → ℝ) (x : V) : ursell4 G β J x x x x = -2 := by
  have h4 : fourPt G β J x x x x = 1 := by
    unfold fourPt quadSrc
    rw [pairSrc_self, symmDiff_self, Finset.bot_eq_empty, expectationJ_empty]
  unfold ursell4
  rw [h4, twoPt_self]
  norm_num

/-- **Diagonal multiplicity bound (unconditional, every finite ferromagnetic graph):** at the
diagonal quadruple `(x, x, x, x)`, any pairwise-disjoint annulus family with scale-wise conditional
intersection bounds `δ_j` has total multiplicity at most the quartic bubble `∑_u ⟨σ_x σ_u⟩⁴`. -/
theorem adc_multiscale_diag_le_quarticBubble {ι : Type*}
    {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x : V) (I : Finset ι) (A : ι → Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint A) (δ : ι → ℝ)
    (hscale : ∀ j ∈ I,
      δ j * fourCurrentClusterIntersectSum G β J (pairSrc x x) ∅ (pairSrc x x) ∅ x x ≤
        fourCurrentAnnulusIntersectCardSum G β J (pairSrc x x) ∅ (pairSrc x x) ∅ (A j) x x) :
    ∑ j ∈ I, δ j ≤ ∑ u : V, twoPt G β J x u ^ 4 := by
  have hQ : 0 ≤ ∑ u : V, twoPt G β J x u ^ 4 :=
    Finset.sum_nonneg fun u _ => by positivity
  rcases le_or_gt (∑ j ∈ I, δ j) 0 with hle | hpos
  · exact hle.trans hQ
  have h := (adc_multiscale_ursell4_le G hβ hJ x x x x I A hdisj δ hpos hscale).2
  rw [ursell4_diag] at h
  have hQ' : ∑ u : V, twoPt G β J x u * twoPt G β J x u * twoPt G β J x u * twoPt G β J x u =
      ∑ u : V, twoPt G β J x u ^ 4 := Finset.sum_congr rfl fun u _ => by ring
  rw [hQ'] at h
  have h2 : (2 : ℝ) ≤ 2 * (∑ u : V, twoPt G β J x u ^ 4) / ∑ j ∈ I, δ j := by
    have := h; rw [neg_neg] at this
    calc (2 : ℝ) ≤ 2 / (∑ j ∈ I, δ j) * ∑ u : V, twoPt G β J x u ^ 4 := this
      _ = _ := by ring
  rw [le_div_iff₀ hpos] at h2
  linarith

end Diagonal

/-! ## B. Dyadic-Annulus Bubble Bounds (Finite Sums) -/

section Dyadic

variable {α : Type*}

/-- The dyadic annulus `{u ∈ S : 2^j ≤ ρ u < 2^(j+1)}`. -/
def dyadicAnnulus (S : Finset α) (ρ : α → ℕ) (j : ℕ) : Finset α :=
  S.filter fun u => 2 ^ j ≤ ρ u ∧ ρ u < 2 ^ (j + 1)

lemma mem_dyadicAnnulus {S : Finset α} {ρ : α → ℕ} {j : ℕ} {u : α} :
    u ∈ dyadicAnnulus S ρ j ↔ u ∈ S ∧ 2 ^ j ≤ ρ u ∧ ρ u < 2 ^ (j + 1) := by
  simp [dyadicAnnulus]

/-- Pointwise power bound on a dyadic annulus: `g u ^ (2k) ≤ C^(2k) / 16^(j k)`. -/
private lemma pow_le_on_annulus {g : α → ℝ} {ρ : α → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hg0 : ∀ u, 0 ≤ g u) (hgC : ∀ u, 1 ≤ ρ u → g u ≤ C / (ρ u : ℝ) ^ 2)
    {j : ℕ} {u : α} (hj : 2 ^ j ≤ ρ u) (k : ℕ) :
    g u ^ (2 * k) ≤ C ^ (2 * k) / (16 : ℝ) ^ (j * k) := by
  have h1 : 1 ≤ ρ u := le_trans (Nat.one_le_two_pow) hj
  have hρpos : (0 : ℝ) < (ρ u : ℝ) := by exact_mod_cast h1
  have hj' : (2 : ℝ) ^ j ≤ (ρ u : ℝ) := by exact_mod_cast hj
  have hgu : g u ≤ C / (2 : ℝ) ^ (2 * j) := by
    refine (hgC u h1).trans ?_
    rw [pow_mul']
    exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (by positivity) hj' 2)
  calc g u ^ (2 * k) ≤ (C / (2 : ℝ) ^ (2 * j)) ^ (2 * k) := pow_le_pow_left₀ (hg0 u) hgu _
    _ = C ^ (2 * k) / (16 : ℝ) ^ (j * k) := by
      rw [div_pow, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
      ring_nf

/-- **Dyadic-annulus bubble bound:** with `g ≤ C / ρ²` and dyadic shell counts `≤ K · 16^j`,
every dyadic annulus carries `∑ g² ≤ K C²`, uniformly in the scale `j`. -/
theorem dyadicAnnulus_sq_sum_le (S : Finset α) {g : α → ℝ} {ρ : α → ℕ} {C K : ℝ} (hC : 0 ≤ C)
    (hg0 : ∀ u, 0 ≤ g u) (hgC : ∀ u, 1 ≤ ρ u → g u ≤ C / (ρ u : ℝ) ^ 2)
    (hcount : ∀ j, ((dyadicAnnulus S ρ j).card : ℝ) ≤ K * 16 ^ j) (j : ℕ) :
    ∑ u ∈ dyadicAnnulus S ρ j, g u ^ 2 ≤ K * C ^ 2 := by
  have hpt : ∀ u ∈ dyadicAnnulus S ρ j, g u ^ 2 ≤ C ^ 2 / (16 : ℝ) ^ j := by
    intro u hu
    have := pow_le_on_annulus hC hg0 hgC (mem_dyadicAnnulus.mp hu).2.1 1
    simpa using this
  calc ∑ u ∈ dyadicAnnulus S ρ j, g u ^ 2
      ≤ ∑ _u ∈ dyadicAnnulus S ρ j, C ^ 2 / (16 : ℝ) ^ j := Finset.sum_le_sum hpt
    _ = ((dyadicAnnulus S ρ j).card : ℝ) * (C ^ 2 / (16 : ℝ) ^ j) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * 16 ^ j) * (C ^ 2 / (16 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_right (hcount j) (by positivity)
    _ = K * C ^ 2 := by field_simp

/-- Per-annulus quartic bound: `∑_{annulus j} g⁴ ≤ K C⁴ / 16^j`. -/
private lemma dyadicAnnulus_quartic_sum_le (S : Finset α) {g : α → ℝ} {ρ : α → ℕ} {C K : ℝ}
    (hC : 0 ≤ C) (hg0 : ∀ u, 0 ≤ g u) (hgC : ∀ u, 1 ≤ ρ u → g u ≤ C / (ρ u : ℝ) ^ 2)
    (hcount : ∀ j, ((dyadicAnnulus S ρ j).card : ℝ) ≤ K * 16 ^ j) (j : ℕ) :
    ∑ u ∈ dyadicAnnulus S ρ j, g u ^ 4 ≤ K * C ^ 4 * (1 / 16) ^ j := by
  have hpt : ∀ u ∈ dyadicAnnulus S ρ j, g u ^ 4 ≤ C ^ 4 / (16 : ℝ) ^ (j * 2) := by
    intro u hu
    exact pow_le_on_annulus hC hg0 hgC (mem_dyadicAnnulus.mp hu).2.1 2
  calc ∑ u ∈ dyadicAnnulus S ρ j, g u ^ 4
      ≤ ∑ _u ∈ dyadicAnnulus S ρ j, C ^ 4 / (16 : ℝ) ^ (j * 2) := Finset.sum_le_sum hpt
    _ = ((dyadicAnnulus S ρ j).card : ℝ) * (C ^ 4 / (16 : ℝ) ^ (j * 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * 16 ^ j) * (C ^ 4 / (16 : ℝ) ^ (j * 2)) :=
      mul_le_mul_of_nonneg_right (hcount j) (by positivity)
    _ = K * C ^ 4 * (1 / 16) ^ j := by
      have h16 : (16 : ℝ) ^ (j * 2) = 16 ^ j * 16 ^ j := by ring
      rw [h16, one_div_pow]
      field_simp

/-- **Quartic bubble from dyadic annuli:** the quartic sum `∑_{u ∈ S} g⁴` is at most
`#{u ∈ S : ρ u = 0} + (16 / 15) K C⁴`, whenever `0 ≤ g ≤ 1` on `S`. -/
theorem quartic_sum_le_of_dyadic (S : Finset α) {g : α → ℝ} {ρ : α → ℕ} {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hg0 : ∀ u, 0 ≤ g u) (hg1 : ∀ u ∈ S, ρ u = 0 → g u ≤ 1)
    (hgC : ∀ u, 1 ≤ ρ u → g u ≤ C / (ρ u : ℝ) ^ 2)
    (hcount : ∀ j, ((dyadicAnnulus S ρ j).card : ℝ) ≤ K * 16 ^ j) :
    ∑ u ∈ S, g u ^ 4 ≤ ((S.filter fun u => ρ u = 0).card : ℝ) + 16 / 15 * (K * C ^ 4) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S (fun u => ρ u = 0)]
  refine add_le_add ?_ ?_
  · calc ∑ u ∈ S.filter (fun u => ρ u = 0), g u ^ 4
        ≤ ∑ _u ∈ S.filter (fun u => ρ u = 0), (1 : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_filter] at hu
          exact pow_le_one₀ (hg0 u) (hg1 u hu.1 hu.2)
      _ = _ := by simp
  · set T := S.filter (fun u => ¬ ρ u = 0)
    -- fibre `T` by the dyadic scale `Nat.log 2 (ρ u)`
    set N := (T.image fun u => Nat.log 2 (ρ u)).sup id + 1
    have hfib : ∑ u ∈ T, g u ^ 4 =
        ∑ j ∈ Finset.range N, ∑ u ∈ T.filter (fun u => Nat.log 2 (ρ u) = j), g u ^ 4 := by
      refine (Finset.sum_fiberwise_of_maps_to (fun u hu => ?_) _).symm
      rw [Finset.mem_range]
      have : Nat.log 2 (ρ u) ≤ (T.image fun u => Nat.log 2 (ρ u)).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hu)
      omega
    have hsub : ∀ j, T.filter (fun u => Nat.log 2 (ρ u) = j) ⊆ dyadicAnnulus S ρ j := by
      intro j u hu
      simp only [T, Finset.mem_filter] at hu
      obtain ⟨⟨huS, hρ⟩, hj⟩ := hu
      rw [mem_dyadicAnnulus]
      refine ⟨huS, ?_, ?_⟩
      · rw [← hj]; exact Nat.pow_log_le_self 2 hρ
      · rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    rw [hfib]
    calc ∑ j ∈ Finset.range N, ∑ u ∈ T.filter (fun u => Nat.log 2 (ρ u) = j), g u ^ 4
        ≤ ∑ j ∈ Finset.range N, K * C ^ 4 * (1 / 16 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg (hsub j)
            (fun u _ _ => by have := hg0 u; positivity)).trans ?_
          exact dyadicAnnulus_quartic_sum_le S hC hg0 hgC hcount j
      _ = K * C ^ 4 * ∑ j ∈ Finset.range N, (1 / 16 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ K * C ^ 4 * (16 / 15) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ j ∈ Finset.range N, (1 / 16 : ℝ) ^ j ≤ ∑' j, (1 / 16 : ℝ) ^ j :=
                Summable.sum_le_tsum _ (fun j _ => by positivity)
                  (summable_geometric_of_lt_one (by norm_num) (by norm_num))
            _ = 16 / 15 := by
                rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                norm_num
      _ = 16 / 15 * (K * C ^ 4) := by ring

end Dyadic

/-! ## C. Concrete `ℤ⁴` Boxes -/

section Lattice

open StatMech.Lattice StatMech.Percolation StatMech.Ising.Infrared

/-- Sup-norm lattice distance `‖u - x‖_∞` on `ℤ^d`. -/
def supDist {d : ℕ} (x u : Site d) : ℕ :=
  Finset.univ.sup fun i => (u i - x i).natAbs

lemma supDist_eq_zero_iff {d : ℕ} {x u : Site d} : supDist x u = 0 ↔ u = x := by
  constructor
  · intro h
    funext i
    have hi : (u i - x i).natAbs ≤ supDist x u :=
      Finset.le_sup (f := fun i => (u i - x i).natAbs) (Finset.mem_univ i)
    rw [h] at hi
    have : u i - x i = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hi)
    omega
  · rintro rfl
    simp [supDist]

/-- Ball count: `#{u ∈ S : supDist x u ≤ n} ≤ (2 n + 1)^d`. -/
lemma card_filter_supDist_le_le {d : ℕ} (S : Finset (Site d)) (x : Site d) (n : ℕ) :
    (S.filter fun u => supDist x u ≤ n).card ≤ (2 * n + 1) ^ d := by
  classical
  rw [← boxFinset_card d n]
  refine Finset.card_le_card_of_injOn (fun u => u - x) (fun u hu => ?_) ?_
  · rw [Finset.mem_coe, Finset.mem_filter] at hu
    rw [Finset.mem_coe, mem_boxFinset, mem_box]
    intro i
    exact (Finset.le_sup (f := fun i => (u i - x i).natAbs) (Finset.mem_univ i)).trans hu.2
  · intro u _ v _ huv
    simpa using huv

/-- **4D dyadic shell count:** `#{u ∈ S : 2^j ≤ supDist x u < 2^(j+1)} ≤ 625 · 16^j`. -/
lemma card_dyadicAnnulus_supDist_le (S : Finset (Site 4)) (x : Site 4) (j : ℕ) :
    ((dyadicAnnulus S (supDist x) j).card : ℝ) ≤ 625 * 16 ^ j := by
  classical
  have hsub : dyadicAnnulus S (supDist x) j ⊆ S.filter fun u => supDist x u ≤ 2 ^ (j + 1) := by
    intro u hu
    rw [mem_dyadicAnnulus] at hu
    rw [Finset.mem_filter]
    exact ⟨hu.1, hu.2.2.le⟩
  have hc := (Finset.card_le_card hsub).trans (card_filter_supDist_le_le S x (2 ^ (j + 1)))
  have hc' : ((dyadicAnnulus S (supDist x) j).card : ℝ) ≤ ((2 * 2 ^ (j + 1) + 1) ^ 4 : ℕ) := by
    exact_mod_cast hc
  refine hc'.trans ?_
  push_cast
  have h2 : (2 : ℝ) * 2 ^ (j + 1) + 1 ≤ 5 * 2 ^ j := by
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  calc ((2 : ℝ) * 2 ^ (j + 1) + 1) ^ 4 ≤ (5 * 2 ^ j) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h2 4
    _ = 625 * 16 ^ j := by
        rw [mul_pow, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
        ring_nf

/-- **Quartic bubble on 4D boxes under a pointwise infrared bound:** if
`⟨σ_x σ_u⟩ ≤ C / supDist(x, u)²` for `u ≠ x`, then `∑_u ⟨σ_x σ_u⟩⁴ ≤ 1 + (16/15) · 625 · C⁴`,
uniformly in the box. -/
theorem box4_quarticBubble_le_of_pointwise_ir (S : Finset (Site 4)) {β : ℝ} (hβ : 0 ≤ β)
    {C : ℝ} (hC : 0 ≤ C) (x : {v // v ∈ S})
    (hIR : ∀ u : {v // v ∈ S}, u ≠ x →
      twoPt (graphS 4 S) β (unitEdgeCoupling (graphS 4 S)) x u ≤
        C / (supDist x.1 u.1 : ℝ) ^ 2) :
    ∑ u : {v // v ∈ S}, twoPt (graphS 4 S) β (unitEdgeCoupling (graphS 4 S)) x u ^ 4 ≤
      1 + 16 / 15 * (625 * C ^ 4) := by
  classical
  set G := graphS 4 S
  set g : {v // v ∈ S} → ℝ := fun u => twoPt G β (unitEdgeCoupling G) x u
  set ρ : {v // v ∈ S} → ℕ := fun u => supDist x.1 u.1
  have hg0 : ∀ u, 0 ≤ g u := fun u =>
    twoPt_nonneg_of_ferro G hβ (fun e _ => unitEdgeCoupling_nonneg G e) x u
  have hρ0 : ∀ u, ρ u = 0 ↔ u = x := fun u => by
    simp only [ρ, supDist_eq_zero_iff]
    exact Subtype.ext_iff.symm
  have hg1 : ∀ u ∈ (Finset.univ : Finset {v // v ∈ S}), ρ u = 0 → g u ≤ 1 := by
    intro u _ hu
    rw [(hρ0 u).mp hu]
    simp only [g]
    rw [twoPt_self]
  have hgC : ∀ u, 1 ≤ ρ u → g u ≤ C / (ρ u : ℝ) ^ 2 := by
    intro u hu
    refine hIR u fun h => ?_
    have := (hρ0 u).mpr h
    omega
  have hcount : ∀ j, ((dyadicAnnulus (Finset.univ : Finset {v // v ∈ S}) ρ j).card : ℝ) ≤
      625 * 16 ^ j := by
    intro j
    refine le_trans ?_ (card_dyadicAnnulus_supDist_le S x.1 j)
    have hmap : (dyadicAnnulus (Finset.univ : Finset {v // v ∈ S}) ρ j).map
        (Function.Embedding.subtype _) ⊆ dyadicAnnulus S (supDist x.1) j := by
      intro v hv
      rw [Finset.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rw [mem_dyadicAnnulus] at hu ⊢
      exact ⟨u.2, hu.2⟩
    have := Finset.card_le_card hmap
    rw [Finset.card_map] at this
    exact_mod_cast this
  have hzero : ((Finset.univ.filter fun u : {v // v ∈ S} => ρ u = 0).card : ℝ) ≤ 1 := by
    have : (Finset.univ.filter fun u : {v // v ∈ S} => ρ u = 0) ⊆ {x} := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_singleton]
      exact (hρ0 u).mp hu.2
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    exact_mod_cast this
  have h := quartic_sum_le_of_dyadic Finset.univ hC (by norm_num : (0 : ℝ) ≤ 625) hg0 hg1 hgC
    hcount
  linarith

end Lattice

/-! ## D. Obstruction: `hmult` Fails for Every `M → ∞` -/

section Obstruction

open StatMech.Lattice StatMech.Percolation StatMech.Ising.Infrared

/-- **The diagonal obstruction.** Under a pointwise critical infrared bound
`⟨σ_x σ_u⟩_{B_{2R}, β_c(4)} ≤ C / supDist(x, u)²` (uniform in `R`), the multi-scale multiplicity
hypothesis `hmult` of `adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity` fails for
every `M → ∞`: at the diagonal quadruple `(x, x, x, x)` every admissible family has
`∑_j δ_j ≤ 1 + (16/15) · 625 · C⁴`. -/
theorem adc_4d_hmult_not_of_pointwise_ir {C : ℝ} (hC : 0 ≤ C)
    (hIR : ∀ᶠ R : ℕ in atTop, ∀ x u : {v // v ∈ boxFinset 4 (2 * R)}, u ≠ x →
      twoPt (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 (2 * R)))) x u ≤
        C / (supDist x.1 u.1 : ℝ) ^ 2)
    (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop) :
    ¬ ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        ∃ (K : ℕ) (A : Fin K → Finset {v // v ∈ boxFinset 4 (2 * R)}) (δ : Fin K → ℝ),
          (Set.univ : Set (Fin K)).PairwiseDisjoint A ∧
          M R ≤ ∑ j : Fin K, δ j ∧
          ∀ j : Fin K,
            δ j * fourCurrentClusterIntersectSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
              fourCurrentAnnulusIntersectCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃ := by
  intro hmult
  have hβc_pos : 0 < Ising.betaC 4 := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ 4),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ 4)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ 4)
  have hbig := hM_atTop.eventually_gt_atTop (1 + 16 / 15 * (625 * C ^ 4))
  obtain ⟨R, hR⟩ := (hmult.and (hIR.and hbig)).exists
  obtain ⟨hmR, hIRR, hMR⟩ := hR
  set x : {v // v ∈ boxFinset 4 (2 * R)} :=
    ⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩
  obtain ⟨K, A, δ, hdisj, hMle, hscale⟩ := hmR x x x x
  set G := graphS 4 (boxFinset 4 (2 * R))
  have hdiag := adc_multiscale_diag_le_quarticBubble G hβc_pos.le
    (fun e _ => unitEdgeCoupling_nonneg G e) x Finset.univ A
    (by simpa using hdisj) δ (fun j _ => hscale j)
  have hquart := box4_quarticBubble_le_of_pointwise_ir (boxFinset 4 (2 * R)) hβc_pos.le hC x
    (fun u hu => hIRR x u hu)
  linarith

end Obstruction

end Triviality
end Ising
end StatMech
