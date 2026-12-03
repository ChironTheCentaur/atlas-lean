/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.FreeRowPlusAgreement

/-!
# The wired Edwards–Sokal two-point bound for the plus row correlation

This file proves `PlusRowWiredConnBound β` of `FreeRowPlusAgreement` for every `β > β_c` (packet
P42-C2d-3), and with it `FreeRowPlusAgreement β`, the McCoy–Wu Toeplitz identity and Yang's
formula from the Pfaffian-to-Toeplitz limit alone.

The argument:

* **Wired two-point Edwards–Sokal identity in a box.** With `+` boundary condition on `Λ_{n+1}`,
  `⟨σ_x σ_y⟩⁺_n = φ¹_{n+1}(x ~ y)`, where `x ~ y` means connected in the wired graph (open edges
  plus a clique on the boundary): summing `σ_x σ_y` over the colourings of the wired clusters with
  the boundary cluster pinned gives `2^{k-1}` when `x` and `y` share a cluster and `0` otherwise
  (a colour-flip involution).
* **Decreasing events.** `F_m = {x ~ y in Λ_m}` decreases in `m` (a path that leaves `Λ_m` meets
  `∂Λ_m` first), and is an increasing event of `Λ_m`, so
  `⟨σ_x σ_y⟩⁺ ≤ φ¹(F_m)` for every `m`, hence `⟨σ_x σ_y⟩⁺ ≤ φ¹(⋂ F_m)`.
* **Burton–Keane.** `⋂ F_m ⊆ {x ↔ y} ∪ {at least two infinite clusters}`, which is `φ¹`-null above
  `β_c` because `φ¹ = φ⁰` there (`frp_freeIV_eq_wiredIV`) and `φ⁰` has a unique infinite cluster
  (`freeIV_atLeastTwoInfinite_eq_zero`).

## Main results

- `StatMech.Onsager.prw_pottsWired_twoPoint` : the finite wired Edwards–Sokal two-point identity
- `StatMech.Onsager.prw_plusState_twoPoint_le` : `⟨σ_xσ_y⟩⁺ ≤ φ¹(x ↔ y) + φ¹(≥ 2 infinite clusters)`
  in every dimension
- `StatMech.Onsager.plusRowWiredConnBound_of_gt` : `PlusRowWiredConnBound β` for `β > β_c`
- `StatMech.Onsager.freeRowPlusAgreement_of_gt` : `FreeRowPlusAgreement β` for `β > β_c`
- `StatMech.Onsager.ising2D_magnetization_eq_yang_of_torusPfaffianToeplitzLimit` : Yang's formula
  from `TorusPfaffianToeplitzLimit β` alone

## References

- R. G. Edwards, A. D. Sokal, *Generalization of the Fortuin–Kasteleyn–Swendsen–Wang
  representation and Monte Carlo algorithm*, Phys. Rev. D 38 (1988).
- R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989).
- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Sections 1.4 and 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace StatMech.Onsager

open StatMech.Lattice StatMech.ConfigSpace StatMech.Percolation
open StatMech.FK StatMech.Potts StatMech.Ising StatMech.IsingFK
open StatMech.Ising.Criticality

/-! ## A. Two-point spin sums over pinned colourings -/

section ColourSums

lemma prw_isingSpin_flip (b : Fin 2) : isingSpin (1 - b) = -isingSpin b := by
  fin_cases b <;> norm_num [isingSpin]

lemma prw_isingSpin_mul_self (b : Fin 2) : isingSpin b * isingSpin b = 1 := by
  fin_cases b <;> norm_num [isingSpin]

/-- Flipping the colour of a cluster `cx ≠ c₀` shows that the two-point spin sum over colourings
pinned at `c₀` vanishes when `cx ≠ cy`. -/
lemma prw_colour_spin2_cancel {C : Type*} [Fintype C] [DecidableEq C]
    (c₀ cx cy : C) (hx : cx ≠ c₀) (hxy : cx ≠ cy) :
    (∑ τ ∈ Finset.univ.filter (fun τ : C → Fin 2 => τ c₀ = 0),
      isingSpin (τ cx) * isingSpin (τ cy)) = 0 := by
  let fl : (C → Fin 2) → (C → Fin 2) := fun τ => Function.update τ cx (1 - τ cx)
  have hfl : ∀ τ, fl (fl τ) = τ := by
    intro τ; funext c
    by_cases hc : c = cx
    · subst hc; simp only [fl, Function.update_self, sub_sub_cancel]
    · simp only [fl, Function.update_of_ne hc]
  have hmem : ∀ τ ∈ Finset.univ.filter (fun τ : C → Fin 2 => τ c₀ = 0),
      fl τ ∈ Finset.univ.filter (fun τ : C → Fin 2 => τ c₀ = 0) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    simp only [fl, Function.update_of_ne hx.symm, hτ]
  have h : (∑ τ ∈ Finset.univ.filter (fun τ : C → Fin 2 => τ c₀ = 0),
      isingSpin (τ cx) * isingSpin (τ cy)) =
      ∑ τ ∈ Finset.univ.filter (fun τ : C → Fin 2 => τ c₀ = 0),
        -(isingSpin (τ cx) * isingSpin (τ cy)) := by
    refine Finset.sum_nbij' fl fl hmem hmem (fun τ _ => hfl τ) (fun τ _ => hfl τ) ?_
    intro τ _
    simp only [fl, Function.update_self, Function.update_of_ne hxy.symm, prw_isingSpin_flip]
    ring
  rw [Finset.sum_neg_distrib] at h
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (bdry : V → Prop) [DecidablePred bdry]

-- The reindexing `rw` leaves a `Fintype` instance goal that the next step closes by unification.
set_option linter.style.multiGoal false in
/-- The two-point spin sum over colourings constant on wired clusters, with the boundary pinned to
colour `0`: `2^{k-1}` if `x` and `y` lie in one wired cluster, `0` otherwise. -/
lemma prw_colour_spin2_sum (ω : ConfigSpace (Sym2 V)) (v₀ : V) (hv₀ : bdry v₀) (x y : V) :
    (∑ σ ∈ Finset.univ.filter
        (fun σ : V → Fin 2 => ConstOnWired G bdry ω σ ∧ BoundaryFixed bdry 0 σ),
          isingSpin (σ x) * isingSpin (σ y))
      = if (wiredSub G bdry ω).Reachable x y then
          (2 : ℝ) ^ (Fintype.card (wiredSub G bdry ω).ConnectedComponent - 1)
        else 0 := by
  classical
  have hreindex :
      (∑ σ ∈ Finset.univ.filter
          (fun σ : V → Fin 2 => ConstOnWired G bdry ω σ ∧ BoundaryFixed bdry 0 σ),
            isingSpin (σ x) * isingSpin (σ y))
        = ∑ τ ∈ Finset.univ.filter
          (fun τ : (wiredSub G bdry ω).ConnectedComponent → Fin 2 =>
            τ ((wiredSub G bdry ω).connectedComponentMk v₀) = 0),
            isingSpin (τ ((wiredSub G bdry ω).connectedComponentMk x)) *
              isingSpin (τ ((wiredSub G bdry ω).connectedComponentMk y)) := by
    rw [Finset.sum_subtype (p := fun σ : V → Fin 2 =>
          ConstOnWired G bdry ω σ ∧ BoundaryFixed bdry 0 σ)
        (Finset.univ.filter
          (fun σ : V → Fin 2 => ConstOnWired G bdry ω σ ∧ BoundaryFixed bdry 0 σ))
        (fun σ => by simp) (fun σ => isingSpin (σ x) * isingSpin (σ y))]
    rw [Finset.sum_subtype (p := fun τ : (wiredSub G bdry ω).ConnectedComponent → Fin 2 =>
          τ ((wiredSub G bdry ω).connectedComponentMk v₀) = 0)
        (Finset.univ.filter
          (fun τ : (wiredSub G bdry ω).ConnectedComponent → Fin 2 =>
            τ ((wiredSub G bdry ω).connectedComponentMk v₀) = 0))
        (fun τ => by simp)
        (fun τ => isingSpin (τ ((wiredSub G bdry ω).connectedComponentMk x)) *
          isingSpin (τ ((wiredSub G bdry ω).connectedComponentMk y)))]
    rw [← (wiredColourEquiv G bdry (0 : Fin 2) ω v₀ hv₀).sum_comp
        (fun τ => isingSpin (τ.1 ((wiredSub G bdry ω).connectedComponentMk x)) *
          isingSpin (τ.1 ((wiredSub G bdry ω).connectedComponentMk y)))]
    apply Finset.sum_congr rfl
    intro σ _
    rw [wiredColourEquiv_apply_val, wiredColourEquiv_apply_val]
  rw [hreindex]
  by_cases hxy : (wiredSub G bdry ω).connectedComponentMk x =
      (wiredSub G bdry ω).connectedComponentMk y
  · rw [ite_eq_left (SimpleGraph.ConnectedComponent.exact hxy)]
    rw [← sum_pinned_eq_filter ((wiredSub G bdry ω).connectedComponentMk v₀)
      (fun τ => isingSpin (τ ((wiredSub G bdry ω).connectedComponentMk x)) *
        isingSpin (τ ((wiredSub G bdry ω).connectedComponentMk y)))]
    have hone : ∀ τ : {τ : (wiredSub G bdry ω).ConnectedComponent → Fin 2 //
        τ ((wiredSub G bdry ω).connectedComponentMk v₀) = 0},
        isingSpin (τ.1 ((wiredSub G bdry ω).connectedComponentMk x)) *
          isingSpin (τ.1 ((wiredSub G bdry ω).connectedComponentMk y)) = 1 := by
      intro τ; rw [hxy]; exact prw_isingSpin_mul_self _
    rw [Finset.sum_congr rfl (fun τ _ => hone τ), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, card_pinned _ (0 : Fin 2)]
    push_cast; ring
  · rw [ite_eq_right (fun h => hxy (SimpleGraph.ConnectedComponent.sound h))]
    by_cases hx0 : (wiredSub G bdry ω).connectedComponentMk x =
        (wiredSub G bdry ω).connectedComponentMk v₀
    · have hy0 : (wiredSub G bdry ω).connectedComponentMk y ≠
          (wiredSub G bdry ω).connectedComponentMk v₀ := fun h => hxy (hx0.trans h.symm)
      rw [Finset.sum_congr rfl (fun τ _ => mul_comm _ _)]
      exact prw_colour_spin2_cancel _ _ _ hy0 (Ne.symm hxy)
    · exact prw_colour_spin2_cancel _ _ _ hx0 hxy

lemma prw_esWeightWired_spin2_sum (p : ℝ) (ω : ConfigSpace (Sym2 V)) (v₀ : V) (hv₀ : bdry v₀)
    (x y : V) :
    (∑ σ : V → Fin 2,
        esWeightWired G bdry (0 : Fin 2) p σ ω * (isingSpin (σ x) * isingSpin (σ y)))
      = edgeProduct G p ω
        * (if (wiredSub G bdry ω).Reachable x y then
            (2 : ℝ) ^ (numClustersBC G (boundaryCliqueGraph bdry) ω - 1) else 0) := by
  classical
  have hpt : ∀ σ : V → Fin 2,
      esWeightWired G bdry (0 : Fin 2) p σ ω * (isingSpin (σ x) * isingSpin (σ y))
        = (if ConstOnOpen G ω σ ∧ BoundaryFixed bdry 0 σ then edgeProduct G p ω else 0)
            * (isingSpin (σ x) * isingSpin (σ y)) := by
    intro σ
    unfold esWeightWired
    rw [esWeight_eq_of_compatible]
    simp only [compatible_iff_constOnOpen]
    by_cases hb : BoundaryFixed bdry (0 : Fin 2) σ <;>
      by_cases hc : ConstOnOpen G ω σ <;> simp [hb, hc]
  rw [Finset.sum_congr rfl (fun σ _ => hpt σ)]
  rw [Finset.sum_congr rfl (fun σ _ => by rw [ite_mul, zero_mul])]
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr (Finset.filter_congr (fun σ _ =>
        by rw [constOnOpen_boundaryFixed_iff])) (fun σ _ => rfl)]
  rw [← Finset.mul_sum]
  rw [prw_colour_spin2_sum G bdry ω v₀ hv₀ x y]
  rw [numClustersBC_eq_card_wiredSub]

/-- **Wired Edwards–Sokal two-point identity** (`q = 2`, boundary colour `0`): the `+`-boundary
Ising two-point function is the wired random-cluster probability that `x` and `y` lie in one wired
cluster. -/
theorem prw_esWiredTwoPoint (p : ℝ) (x y : V) (v₀ : V) (hv₀ : bdry v₀) :
    (∑ ω : ConfigSpace (Sym2 V), ∑ σ : V → Fin 2,
        esWeightWired G bdry (0 : Fin 2) p σ ω * (isingSpin (σ x) * isingSpin (σ y))) /
        esZWired G bdry 2 (0 : Fin 2) p
      = ∑ ω ∈ Finset.univ.filter
          (fun ω : ConfigSpace (Sym2 V) => (wiredSub G bdry ω).Reachable x y),
          wiredFkProb G bdry p (2 : ℝ) ω := by
  classical
  have hnum : (2 : ℝ) * (∑ ω : ConfigSpace (Sym2 V), ∑ σ : V → Fin 2,
        esWeightWired G bdry (0 : Fin 2) p σ ω * (isingSpin (σ x) * isingSpin (σ y)))
      = ∑ ω ∈ Finset.univ.filter
          (fun ω : ConfigSpace (Sym2 V) => (wiredSub G bdry ω).Reachable x y),
          bcWeight G (boundaryCliqueGraph bdry) p (2 : ℝ) ω := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [prw_esWeightWired_spin2_sum G bdry p ω v₀ hv₀ x y]
    by_cases h : (wiredSub G bdry ω).Reachable x y
    · rw [ite_eq_left h, ite_eq_left h, edgeProduct_pow_eq_bcWeight_half G bdry p ω v₀]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  have hden : (2 : ℝ) * esZWired G bdry 2 (0 : Fin 2) p
      = bcZ G (boundaryCliqueGraph bdry) p (2 : ℝ) :=
    esZWired_eq_bcZ G bdry (0 : Fin 2) p v₀ hv₀ (fun ω => one_le_numClustersBC G bdry v₀ ω)
  have hrhs : (∑ ω ∈ Finset.univ.filter
        (fun ω : ConfigSpace (Sym2 V) => (wiredSub G bdry ω).Reachable x y),
        wiredFkProb G bdry p (2 : ℝ) ω)
      = (∑ ω ∈ Finset.univ.filter
          (fun ω : ConfigSpace (Sym2 V) => (wiredSub G bdry ω).Reachable x y),
          bcWeight G (boundaryCliqueGraph bdry) p (2 : ℝ) ω)
          / bcZ G (boundaryCliqueGraph bdry) p (2 : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [wiredFkProb_eq_bcProb]; rfl
  rw [hrhs, ← hnum, ← hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The wired two-point identity in Potts form, at `p = 1 - e^{-2β}`. -/
theorem prw_pottsWired_twoPoint (β : ℝ) (x y : V) (v₀ : V) (hv₀ : bdry v₀) :
    (∑ σ : V → Fin 2,
        pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ * (isingSpin (σ x) * isingSpin (σ y)))
      = ∑ ω ∈ Finset.univ.filter
          (fun ω : ConfigSpace (Sym2 V) => (wiredSub G bdry ω).Reachable x y),
          wiredFkProb G bdry (pOfBeta β) (2 : ℝ) ω := by
  classical
  have hp : pOfBeta β = 1 - Real.exp (-((2 * β) * 1)) := by unfold pOfBeta; ring_nf
  rw [← prw_esWiredTwoPoint G bdry (pOfBeta β) x y v₀ hv₀, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← esWiredFirstMarginal_eq_pottsProbWired G bdry (0 : Fin 2) (2 * β) 1 σ, ← hp,
    esWiredFirstMarginal, div_mul_eq_mul_div, Finset.sum_mul]

end ColourSums

/-! ## B. Wired connection in a finite graph and in a box -/

section WiredBox

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (bdry : V → Prop) [DecidablePred bdry]

-- `wiredSub` and `ConnToBdry` carry these instances as arguments, so they cannot be omitted.
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
omit [DecidableRel G.Adj] in
/-- Two vertices share a wired cluster iff they are joined by open edges or both reach the
boundary. -/
lemma prw_wiredSub_reachable_iff (ω : ConfigSpace (Sym2 V)) (x y : V) :
    (wiredSub G bdry ω).Reachable x y ↔
      FK.Connected G ω x y ∨ (ConnToBdry G bdry ω x ∧ ConnToBdry G bdry ω y) := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl (SimpleGraph.Reachable.refl x)
    | @tail b c _ hbc ih =>
      rw [wiredSub, SimpleGraph.sup_adj] at hbc
      rcases hbc with hopen | hclique
      · rcases ih with hxb | ⟨hx, hb⟩
        · exact Or.inl (SimpleGraph.Reachable.trans hxb hopen.reachable)
        · obtain ⟨z, hz, hbz⟩ := hb
          exact Or.inr ⟨hx, z, hz, SimpleGraph.Reachable.trans hopen.reachable.symm hbz⟩
      · rw [boundaryCliqueGraph_adj] at hclique
        have hc : ConnToBdry G bdry ω c := ⟨c, hclique.2.2, SimpleGraph.Reachable.refl c⟩
        rcases ih with hxb | ⟨hx, _⟩
        · exact Or.inr ⟨⟨b, hclique.2.1, hxb⟩, hc⟩
        · exact Or.inr ⟨hx, hc⟩
  · have hle : openSub G ω ≤ wiredSub G bdry ω := by rw [wiredSub]; exact le_sup_left
    rintro (h | ⟨⟨z, hz, hxz⟩, ⟨w, hw, hyw⟩⟩)
    · exact h.mono hle
    · have hzw : (wiredSub G bdry ω).Reachable z w := by
        by_cases hzw : z = w
        · rw [hzw]
        · have hadj : (wiredSub G bdry ω).Adj z w := by
            rw [wiredSub, SimpleGraph.sup_adj, boundaryCliqueGraph_adj]
            exact Or.inr ⟨hzw, hz, hw⟩
          exact hadj.reachable
      exact ((hxz.mono hle).trans hzw).trans (hyw.mono hle).symm

end WiredBox

section BoxEvents

variable {d : ℕ}

/-- The event that `x` and `y` lie in one wired cluster of the box `Λ_m` (open edges of `Λ_m`
plus a clique on `∂Λ_m`). -/
def prwWiredConnEvent (d m : ℕ) (x y : boxVerts d m) : Set (ConfigSpace (Sym2 (Site d))) :=
  boxRestrict d m ⁻¹' {ω' | (wiredSub (boxGraph d m) (boxBoundary d m) ω').Reachable x y}

lemma prw_wiredReach_isIncreasing (d m : ℕ) (x y : boxVerts d m) :
    IsIncreasing {ω' : ConfigSpace (Sym2 (boxVerts d m)) |
      (wiredSub (boxGraph d m) (boxBoundary d m) ω').Reachable x y} := by
  intro a b hab ha
  have hle : wiredSub (boxGraph d m) (boxBoundary d m) a ≤
      wiredSub (boxGraph d m) (boxBoundary d m) b := by
    unfold wiredSub
    refine sup_le_sup_right ?_ _
    intro u w huw
    exact ⟨huw.1, le_antisymm (by simp) (huw.2 ▸ hab s(u, w))⟩
  exact ha.mono hle

/-- **Finite-volume wired two-point identity on `ℤ^d`**: the plus-box correlation of `x ≠ y` in
`Λ_n` is the `φ¹_{n+1}` probability that they share a wired cluster of `Λ_{n+1}`. -/
theorem prw_plusMeasure_twoPoint_eq (hd : 1 ≤ d) (n : ℕ) {β : ℝ} (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) {x y : Site d} (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    ∫ s, spinProd ({x, y} : Finset (Site d)) s
        ∂(plusMeasure d n β 0 : Measure (ConfigSpace (Site d))) =
      (wiredFiniteMeasure d (n + 1) hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
        (prwWiredConnEvent d (n + 1) ⟨x, box_subset_succ d n hx⟩ ⟨y, box_subset_succ d n hy⟩) := by
  classical
  rw [← frp_pottsProbWired_isingBond_eq_plusMeasure d n β hx hy hxy]
  simp only [isingBond_mk]
  obtain ⟨v₀, hv₀⟩ := boxBoundary_nonempty d (n + 1) hd (by omega)
  rw [prw_pottsWired_twoPoint _ _ β _ _ v₀ hv₀, prwWiredConnEvent,
    fkgq_wiredFiniteMeasure_real_boxRestrictEvent (n + 1) hp hp1 (by norm_num : (0 : ℝ) < 2) _
      (measurableSet_boxRestrict_preimage _ _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp

/-- A site of `Λ_m` (`m ≥ 1`) with a lattice neighbour outside `Λ_m` lies on `∂Λ_m`. -/
lemma prw_adj_exit {m : ℕ} (hm : 1 ≤ m) {a v : Site d} (ha : a ∈ box d m) (hv : v ∉ box d m)
    (hadj : (hypercubicLattice d).Adj a v) : a ∈ vertexBoundary d m := by
  refine ⟨ha, fun ha' => hv fun i => ?_⟩
  have h1 : (a i - v i).natAbs ≤ 1 := by
    have hs := Finset.single_le_sum (f := fun j => (a j - v j).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hypercubicLattice_adj] at hadj
    omega
  have h2 : (a i).natAbs ≤ m - 1 := ha' i
  omega

/-- An open walk of `Λ_{m'}` starting in `Λ_m` either stays in `Λ_m` or reaches `∂Λ_m` inside
`Λ_m` (`1 ≤ m ≤ m'`). -/
lemma prw_walk_exit (ω : ConfigSpace (Sym2 (Site d))) {m m' : ℕ} (hm : 1 ≤ m)
    {a b : boxVerts d m'} (p : (openSub (boxGraph d m') (boxRestrict d m' ω)).Walk a b) :
    ∀ ha : a.1 ∈ box d m,
      (∃ hb : b.1 ∈ box d m,
        FK.Connected (boxGraph d m) (boxRestrict d m ω) ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
      ConnToBdry (boxGraph d m) (boxBoundary d m) (boxRestrict d m ω) ⟨a.1, ha⟩ := by
  induction p with
  | nil => intro ha; exact Or.inl ⟨ha, SimpleGraph.Reachable.refl _⟩
  | @cons u v w huv q ih =>
    intro hu
    by_cases hv : v.1 ∈ box d m
    · have hedge : (openSub (boxGraph d m) (boxRestrict d m ω)).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ :=
        ⟨huv.1, huv.2⟩
      rcases ih hv with ⟨hw, hvw⟩ | hvb
      · exact Or.inl ⟨hw, SimpleGraph.Reachable.trans hedge.reachable hvw⟩
      · obtain ⟨z, hz, hvz⟩ := hvb
        exact Or.inr ⟨z, hz, SimpleGraph.Reachable.trans hedge.reachable hvz⟩
    · exact Or.inr ⟨⟨u.1, hu⟩, prw_adj_exit hm hu hv huv.1, SimpleGraph.Reachable.refl _⟩

/-- The wired connection events decrease one step: `F_{m+1} ⊆ F_m` (`m ≥ 1`). -/
lemma prw_wiredConn_succ (ω : ConfigSpace (Sym2 (Site d))) {m : ℕ} (hm : 1 ≤ m) {x y : Site d}
    (hx : x ∈ box d m) (hy : y ∈ box d m)
    (h : ω ∈ prwWiredConnEvent d (m + 1) ⟨x, box_subset_succ d m hx⟩
      ⟨y, box_subset_succ d m hy⟩) :
    ω ∈ prwWiredConnEvent d m ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp only [prwWiredConnEvent, Set.mem_preimage, Set.mem_ofPred_eq] at h ⊢
  rw [prw_wiredSub_reachable_iff] at h ⊢
  have hbd : ∀ (z : Site d) (hz : z ∈ box d m),
      ConnToBdry (boxGraph d (m + 1)) (boxBoundary d (m + 1)) (boxRestrict d (m + 1) ω)
        ⟨z, box_subset_succ d m hz⟩ →
      ConnToBdry (boxGraph d m) (boxBoundary d m) (boxRestrict d m ω) ⟨z, hz⟩ := by
    rintro z hz ⟨w, hw, hzw⟩
    obtain ⟨p⟩ := hzw
    rcases prw_walk_exit ω hm p hz with ⟨hwm, _⟩ | hb
    · exact absurd hwm (by simpa using hw.2)
    · exact hb
  rcases h with hc | ⟨hxb, hyb⟩
  · obtain ⟨p⟩ := hc
    rcases prw_walk_exit ω hm p hx with ⟨_, hxy'⟩ | hxb
    · exact Or.inl hxy'
    · rcases prw_walk_exit ω hm p.reverse hy with ⟨_, hyx'⟩ | hyb
      · exact Or.inl hyx'.symm
      · exact Or.inr ⟨hxb, hyb⟩
  · exact Or.inr ⟨hbd x hx hxb, hbd y hy hyb⟩

/-- The wired connection events decrease: `F_{m+j} ⊆ F_m` (`m ≥ 1`). -/
lemma prw_wiredConn_anti (ω : ConfigSpace (Sym2 (Site d))) {m : ℕ} (hm : 1 ≤ m) {x y : Site d}
    (hx : x ∈ box d m) (hy : y ∈ box d m) (j : ℕ)
    (h : ω ∈ prwWiredConnEvent d (m + j) ⟨x, box_mono d (Nat.le_add_right m j) hx⟩
      ⟨y, box_mono d (Nat.le_add_right m j) hy⟩) :
    ω ∈ prwWiredConnEvent d m ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact ih (prw_wiredConn_succ ω (m := m + j) (by omega)
      (box_mono d (Nat.le_add_right m j) hx) (box_mono d (Nat.le_add_right m j) hy) h)

end BoxEvents

/-! ## C. The infinite-volume bound -/

section InfiniteVolume

variable {d : ℕ}

/-- If `ω` lies in every wired connection event `F_{M+1+k}` and `x ↮ y`, the cluster of `x` leaves
every box. -/
lemma prw_cluster_infinite_of_forall (ω : ConfigSpace (Sym2 (Site d))) {M : ℕ} {x y : Site d}
    (hx : ∀ k, x ∈ box d (M + 1 + k)) (hy : ∀ k, y ∈ box d (M + 1 + k))
    (hω : ∀ k, ω ∈ prwWiredConnEvent d (M + 1 + k) ⟨x, hx k⟩ ⟨y, hy k⟩)
    (hc : ¬ Lattice.Connected d ω x y) :
    (cluster d ω x).Infinite ∧ (cluster d ω y).Infinite := by
  have key : ∀ k, (∃ z, z ∉ box d (M + k) ∧ z ∈ cluster d ω x) ∧
      (∃ z, z ∉ box d (M + k) ∧ z ∈ cluster d ω y) := by
    intro k
    have h := hω k
    simp only [prwWiredConnEvent, Set.mem_preimage, Set.mem_ofPred_eq] at h
    rw [prw_wiredSub_reachable_iff] at h
    rcases h with h | ⟨⟨z, hz, hxz⟩, ⟨w, hw, hyw⟩⟩
    · exact absurd (boxConnEvent_subset_connected d (M + 1 + k) _ _ h) hc
    · refine ⟨⟨z.1, ?_, boxConnEvent_subset_connected d (M + 1 + k) _ _ hxz⟩,
        ⟨w.1, ?_, boxConnEvent_subset_connected d (M + 1 + k) _ _ hyw⟩⟩
      · have := hz.2; simpa using this
      · have := hw.2; simpa using this
  have hinf : ∀ (u : Site d) (hu : ∀ k, ∃ z, z ∉ box d (M + k) ∧ z ∈ cluster d ω u),
      (cluster d ω u).Infinite := by
    intro u hu hfin
    obtain ⟨R, hR⟩ := finite_subset_box _ hfin
    obtain ⟨z, hz, hzc⟩ := hu R
    exact hz (box_mono d (by omega) (hR hzc))
  exact ⟨hinf x fun k => (key k).1, hinf y fun k => (key k).2⟩

/-- **Wired Edwards–Sokal upper bound in infinite volume** (`d ≥ 1`, `β ≥ 0`, `x ≠ y`):
`⟨σ_x σ_y⟩⁺ ≤ φ¹(x ↔ y) + φ¹(at least two infinite clusters)`. -/
theorem prw_plusState_twoPoint_le (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) {x y : Site d} (hxy : x ≠ y) :
    ∫ s, spinProd ({x, y} : Finset (Site d)) s
        ∂(plusState d β 0 : Measure (ConfigSpace (Site d))) ≤
      infiniteTwoPointReal (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site d)))) x y +
        (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site d)))).real (atLeastTwoInfinite d) := by
  set μ := (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
    Measure (ConfigSpace (Sym2 (Site d)))) with hμ
  obtain ⟨M, hM⟩ := finite_subset_box (({x, y} : Finset (Site d)) : Set (Site d))
    ({x, y} : Finset (Site d)).finite_toSet
  have hx : ∀ k, x ∈ box d (M + 1 + k) := fun k => box_mono d (by omega) (hM (by simp))
  have hy : ∀ k, y ∈ box d (M + 1 + k) := fun k => box_mono d (by omega) (hM (by simp))
  let F : ℕ → Set (ConfigSpace (Sym2 (Site d))) := fun k =>
    prwWiredConnEvent d (M + 1 + k) ⟨x, hx k⟩ ⟨y, hy k⟩
  have hanti : Antitone F := antitone_nat_of_succ_le fun k ω h =>
    prw_wiredConn_succ ω (m := M + 1 + k) (by omega) (hx k) (hy k) h
  have hbound : ∀ k, ∫ s, spinProd ({x, y} : Finset (Site d)) s
      ∂(plusState d β 0 : Measure (ConfigSpace (Site d))) ≤ μ.real (F k) := by
    intro k
    have hlim := fk_wired_infinite_measure (d := d) (M + 1 + k) hp hp1
      (prw_wiredReach_isIncreasing d (M + 1 + k) ⟨x, hx k⟩ ⟨y, hy k⟩)
    refine le_of_tendsto_of_tendsto (plusMeasure_spinProd_tendsto hβ {x, y})
      (hlim.comp (tendsto_add_atTop_nat 1)) ?_
    filter_upwards [eventually_ge_atTop (M + 1 + k)] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hxn : x ∈ box d (M + 1 + k + j) := box_mono d (Nat.le_add_right _ j) (hx k)
    have hyn : y ∈ box d (M + 1 + k + j) := box_mono d (Nat.le_add_right _ j) (hy k)
    rw [prw_plusMeasure_twoPoint_eq hd (M + 1 + k + j) hp hp1 hxn hyn hxy]
    exact measureReal_mono (fun ω h => prw_wiredConn_anti ω (m := M + 1 + k) (by omega)
      (hx k) (hy k) (j + 1) h)
  have hmeas : ∀ k, MeasurableSet (F k) := fun k => measurableSet_boxRestrict_preimage _ _
  have htend : Tendsto (fun k => μ.real (F k)) atTop (𝓝 (μ.real (⋂ k, F k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun k => (hmeas k).nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ _⟩)
  have h1 := ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  have hsub : (⋂ k, F k) ⊆ {ω | Lattice.Connected d ω x y} ∪ atLeastTwoInfinite d := by
    intro ω hω
    rw [Set.mem_iInter] at hω
    by_cases hc : Lattice.Connected d ω x y
    · exact Or.inl hc
    · obtain ⟨hxi, hyi⟩ := prw_cluster_infinite_of_forall ω hx hy hω hc
      exact Or.inr ((two_infinite_clusters_of_not_connected x y ⟨hxi, hyi⟩).resolve_left hc)
  calc _ ≤ μ.real (⋂ k, F k) := h1
    _ ≤ μ.real ({ω | Lattice.Connected d ω x y} ∪ atLeastTwoInfinite d) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _

end InfiniteVolume

/-! ## D. The named `Prop` above `β_c` and the capstones -/

section Capstone

/-- **`PlusRowWiredConnBound β` holds above `β_c`.** The wired bound above plus Burton–Keane: `φ¹ =
φ⁰` there (`frp_freeIV_eq_wiredIV`) and `φ⁰` has at most one infinite cluster. -/
theorem plusRowWiredConnBound_of_gt {β : ℝ} (hβ : ons_betaC < β) : PlusRowWiredConnBound β := by
  intro hp hp1 N hN
  have hβ0 : 0 < β := ons_betaC_pos.trans hβ
  have h := prw_plusState_twoPoint_le (d := 2) (by norm_num) hβ0.le hp hp1
    (trl_origin_ne_rowSite hN)
  have h0 : (wiredInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
      Measure (ConfigSpace (Sym2 (Site 2)))).real (atLeastTwoInfinite 2) = 0 := by
    rw [← frp_freeIV_eq_wiredIV hβ hp hp1, measureReal_def,
      freeIV_atLeastTwoInfinite_eq_zero (by norm_num) hp hp1, ENNReal.toReal_zero]
  have hrow : plusRowTwoPoint β N = ∫ s, spinProd ({Percolation.origin 2, rowSite N} :
      Finset (Site 2)) s ∂(plusState 2 β 0 : Measure (ConfigSpace (Site 2))) := by
    unfold plusRowTwoPoint
    simp only [trl_spinProd_pair _ hN]
  rw [hrow]
  linarith

/-- **Free–plus row agreement above `β_c`**, with no hypothesis. -/
theorem freeRowPlusAgreement_of_gt {β : ℝ} (hβ : ons_betaC < β) : FreeRowPlusAgreement β :=
  freeRowPlusAgreement_of_plusRowWiredConnBound hβ (plusRowWiredConnBound_of_gt hβ)

/-- The McCoy–Wu Toeplitz identity above `β_c` from the Pfaffian-to-Toeplitz limit alone. -/
theorem mcCoyWuToeplitzIdentity_of_torusPfaffianToeplitzLimit {β : ℝ} (hβ : ons_betaC < β)
    (h : TorusPfaffianToeplitzLimit β) : McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_plusRowWiredConnBound hβ (plusRowWiredConnBound_of_gt hβ) h

/-- Above `β_c`, the lattice magnetization equals Yang's closed form, given only the
Pfaffian-to-Toeplitz limit `TorusPfaffianToeplitzLimit β`. -/
theorem ising2D_magnetization_eq_yang_of_torusPfaffianToeplitzLimit {β : ℝ}
    (hβ : ons_betaC < β) (h : TorusPfaffianToeplitzLimit β) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_plusRowWiredConnBound hβ (plusRowWiredConnBound_of_gt hβ) h

end Capstone

end StatMech.Onsager
