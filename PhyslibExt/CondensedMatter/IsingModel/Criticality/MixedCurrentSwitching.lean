/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.RandomCurrentTraceLaw
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.Switching
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.SwitchingCovariance
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.EdgeCopyEncoding
public import PhyslibExt.StatisticalMechanics.RandomCluster.TwoPointConnectivity

/-!
# Mixed-current switching, non-percolation, and critical nearest-neighbor equality

This module proves the core random-current switching identities of Aizenman–Duminil-Copin–
Sidoravicius (2015) for the independent superposition of a `+`-boundary random current and a
free-boundary random current on finite hypercubic boxes, and deduces both:
1. Vanishing percolation of the critical mixed random-current trace law in every dimension `d ≥ 3`:
   `θ_mix(β_c(d)) = 0`.
2. Equality of infinite-volume `+`-boundary and free-boundary nearest-neighbor spin-spin
   correlations at `β_c(d)` in every dimension `d ≥ 3`.

## i. Overview

On any finite graph `G` with edge couplings `J ≥ 0` and vertex field `H ≥ 0`, every current on
`withGhost G` splits canonically into its interior flux `mInt : ↥G.edgeFinset → ℕ` and its ghost
flux `g : V → ℕ`, factoring the weight as `w_G(mInt) * ghostWeight β H g` and the source set
condition `∂m₁ = A.map someEmb` as `Even #(oddGhost g) ∧ ∂mInt = A ∆ oddGhost g`.

Fixing `g` and applying the single-graph multigraph switching lemma (`RandomCurrent.switching_card`
and `RandomCurrent.switching_disconnect_card` via `FluxEdgeCopy`) on `G` immediately yields two
exact mixed-current identities:
1. **Connection identity:** `P^{+, free}_G(u ↔_G v) = ⟨σ_u σ_v⟩^+_G · ⟨σ_u σ_v⟩^{free}_G`.
   Passing `Λ_n ↑ ℤ^d` and `M ↑ ∞` gives `P^{+, free}_β(0 ↔ x) ≤ ⟨σ_0 σ_x⟩^{free}_β` for all
   `x ≠ 0`. Combining Burton–Keane uniqueness
   (`mixedCurrentTraceLaw_atLeastTwoInfinite_eq_zero_at_betaC`), strong mixing
   (`mixedCurrentTraceLaw_strongMixing_at_betaC`), and the infrared axis decay
   (`freeTwoPoint_axis_tendsto_zero_at_betaC`) along `x_r = -r e_0` gives `θ_mix(β_c(d))² ≤ 0`,
   hence `θ_mix(β_c(d)) = 0`.
2. **Disconnection gap identity:**
   `⟨σ_u σ_v⟩^+_G - ⟨σ_u σ_v⟩^{free}_G =`
   `(1 / (Z^+ Z^0)) ∑_{∂n₁={u,v}, ∂n₂=∅, u ↮_G v} w^+(n₁) w^0(n₂)`.
   For an adjacent edge `e = s(u, v) ∈ E(G)` with `J e = 1`, disconnection forces
   `n₁(e) = n₂(e) = 0` and, by the handshaking parity lemma on the cluster of `u`, connects `u`
   vertex `w` with `H w > 0`. Updating `n₁(e)` from `0` to `1` yields
   `0 ≤ ⟨σ_u σ_v⟩^+_G - ⟨σ_u σ_v⟩^{free}_G ≤ (1 / β) · P^{+, free}_G(∃ w, 0 < H w ∧ u ↔_G w)`.
   On `boxFinset d n` with `H = plusBoundaryField`, passing `n → ∞` then `R → ∞` and using
   `θ_mix(β_c(d)) = 0` proves `⟨σ_x σ_y⟩^+_{β_c(d)} = ⟨σ_x σ_y⟩^{free}_{β_c(d)}` for every
   nearest-neighbor pair `x ~ y`.

## ii. Key results

- `StatMech.Ising.Criticality.mixedCurrent_conn_prob_eq_prod_twoPoint`
- `StatMech.Ising.Criticality.mixedCurrent_twoPoint_sub_eq_disconn`
- `StatMech.Ising.Criticality.mixedCurrent_adj_twoPoint_sub_le`
- `StatMech.Ising.Criticality.mixedCurrentTraceLaw_twoPoint_le_freeTwoPoint`
- `StatMech.Ising.Criticality.mixedCurrentTraceLaw_percolation_eq_zero_at_betaC`
- `StatMech.Ising.Criticality.plusState_nn_twoPoint_eq_freeState_at_betaC`

## iii. References

- M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, *Random currents and continuity of Ising
  model's spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719–742.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset SimpleGraph
open scoped BigOperators ENNReal NNReal symmDiff

namespace StatMech
namespace Ising
namespace Criticality

open StatMech.Lattice StatMech.ConfigSpace StatMech.Percolation
open StatMech.FK StatMech.Ising StatMech.IsingFK StatMech.Ising.Infrared
open StatMech.Sharpness StatMech.Sharpness.FieldGhostDict
open StatMech.Sharpness.FluxEdgeCopy StatMech.Sharpness.RandomCurrent

/-! ## A. Ghost-splitting factorization on `withGhost G` -/

section GhostSplitting

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma even_sum_iff_even_card_odd {α : Type*} (s : Finset α) (f : α → ℕ) :
    Even (∑ a ∈ s, f a) ↔ Even (s.filter fun a => Odd (f a)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hodd : Odd (f a)
    · rw [ite_eq_left hodd, Finset.card_insert_of_notMem (by simp [ha]),
        Nat.even_add, Nat.even_add_one, ← Nat.not_odd_iff_even]
      simp [hodd, ih]
    · rw [ite_eq_right hodd, Nat.even_add, ← Nat.not_odd_iff_even]
      simp [hodd, ih]

omit [DecidableEq V] in
lemma mem_withGhost_edgeFinset_some_some {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    Sym2.map some e ∈ (withGhost G).edgeFinset := by
  classical
  rw [withGhost_edgeFinset_eq]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)

omit [DecidableEq V] in
lemma mem_withGhost_edgeFinset_some_none (v : V) :
    s(some v, none) ∈ (withGhost G).edgeFinset := by
  classical
  rw [withGhost_edgeFinset_eq]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

omit [Fintype V] [DecidableEq V] in
lemma map_some_injective : Function.Injective (Sym2.map (Option.some : V → Option V)) :=
  Sym2.map.injective (Option.some_injective V)

omit [Fintype V] [DecidableEq V] in
lemma ghostEdge_injective : Function.Injective (fun v : V => s(some v, (none : Option V))) := by
  intro a b h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Option.some_injective V h1
  · exact absurd h1 (by simp)

omit [DecidableEq V] in
/-- Canonical decomposition of edges of `withGhost G` into interior edges of `G` and ghost edges. -/
noncomputable def ghostEdgeEquiv : ↥(withGhost G).edgeFinset ≃ ↥G.edgeFinset ⊕ V :=
  (Equiv.ofBijective
    (Sum.elim
      (fun eb : ↥G.edgeFinset =>
        (⟨Sym2.map some eb.1, mem_withGhost_edgeFinset_some_some G eb.2⟩ :
          ↥(withGhost G).edgeFinset))
      (fun v : V =>
        (⟨s(some v, none), mem_withGhost_edgeFinset_some_none G v⟩ :
          ↥(withGhost G).edgeFinset)))
    (by
      classical
      refine ⟨?_, ?_⟩
      · intro s₁ s₂ h
        rcases s₁ with eb₁ | v₁ <;> rcases s₂ with eb₂ | v₂
        · simp only [Sum.elim_inl, Subtype.mk.injEq] at h
          exact congrArg Sum.inl (Subtype.ext (map_some_injective (V := V) h))
        · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
          exfalso
          have h1 : Sym2.map some eb₁.1 ∈ origEdges G := Finset.mem_image_of_mem _ eb₁.2
          have h2 : s(some v₂, none) ∈ ghostEdges V :=
            Finset.mem_image_of_mem _ (Finset.mem_univ v₂)
          exact Finset.disjoint_left.mp (disjoint_orig_ghost G) h1 (h ▸ h2)
        · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
          exfalso
          have h1 : Sym2.map some eb₂.1 ∈ origEdges G := Finset.mem_image_of_mem _ eb₂.2
          have h2 : s(some v₁, none) ∈ ghostEdges V :=
            Finset.mem_image_of_mem _ (Finset.mem_univ v₁)
          exact Finset.disjoint_left.mp (disjoint_orig_ghost G) h1 (h.symm ▸ h2)
        · simp only [Sum.elim_inr, Subtype.mk.injEq] at h
          exact congrArg Sum.inr (ghostEdge_injective (V := V) h)
      · intro e
        have he : e.1 ∈ origEdges G ∪ ghostEdges V := by
          rw [← withGhost_edgeFinset_eq G]; exact e.2
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨eb, heb, hEq⟩ := Finset.mem_image.mp h1
          exact ⟨Sum.inl ⟨eb, heb⟩, Subtype.ext hEq⟩
        · obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp h2
          exact ⟨Sum.inr v, Subtype.ext hEq⟩)).symm

@[simp] lemma ghostEdgeEquiv_symm_inl (eb : ↥G.edgeFinset) :
    (ghostEdgeEquiv G).symm (Sum.inl eb) =
      ⟨Sym2.map some eb.1, mem_withGhost_edgeFinset_some_some G eb.2⟩ := rfl

@[simp] lemma ghostEdgeEquiv_symm_inr (v : V) :
    (ghostEdgeEquiv G).symm (Sum.inr v) =
      ⟨s(some v, none), mem_withGhost_edgeFinset_some_none G v⟩ := rfl

omit [DecidableEq V] in
/-- Decomposition of a current on `withGhost G` into interior edge fluxes and ghost edge fluxes. -/
noncomputable def ghostCurrentEquiv :
    (↥(withGhost G).edgeFinset → ℕ) ≃ (↥G.edgeFinset → ℕ) × (V → ℕ) :=
  (Equiv.arrowCongr (ghostEdgeEquiv G) (Equiv.refl ℕ)).trans
    (Equiv.sumArrowEquivProdArrow ↥G.edgeFinset V ℕ)

lemma ghostCurrentEquiv_symm_some (mInt : ↥G.edgeFinset → ℕ) (g : V → ℕ) (eb : ↥G.edgeFinset) :
    (ghostCurrentEquiv G).symm (mInt, g)
      ⟨Sym2.map some eb.1, mem_withGhost_edgeFinset_some_some G eb.2⟩ = mInt eb := by
  change (Equiv.sumArrowEquivProdArrow ↥G.edgeFinset V ℕ).symm (mInt, g)
    ((ghostEdgeEquiv G) ((ghostEdgeEquiv G).symm (Sum.inl eb))) = mInt eb
  rw [Equiv.apply_symm_apply]
  rfl

lemma ghostCurrentEquiv_symm_ghost (mInt : ↥G.edgeFinset → ℕ) (g : V → ℕ) (v : V) :
    (ghostCurrentEquiv G).symm (mInt, g)
      ⟨s(some v, none), mem_withGhost_edgeFinset_some_none G v⟩ = g v := by
  change (Equiv.sumArrowEquivProdArrow ↥G.edgeFinset V ℕ).symm (mInt, g)
    ((ghostEdgeEquiv G) ((ghostEdgeEquiv G).symm (Sum.inr v))) = g v
  rw [Equiv.apply_symm_apply]
  rfl

/-- Weight of the ghost-edge multiplicities `g : V → ℕ` under site field `H`. -/
noncomputable def ghostWeight (β : ℝ) (H : V → ℝ) (g : V → ℕ) : ℝ :=
  ∏ v : V, (β * H v) ^ (g v) / ((g v).factorial : ℝ)

/-- Vertices carrying odd ghost-edge multiplicity in `g : V → ℕ`. -/
def oddGhost (g : V → ℕ) : Finset V :=
  Finset.univ.filter fun v => Odd (g v)

omit [DecidableEq V] in
@[simp] lemma mem_oddGhost (g : V → ℕ) (v : V) : v ∈ oddGhost g ↔ Odd (g v) := by
  simp [oddGhost]

omit [DecidableEq V] in
lemma ghostWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) (g : V → ℕ) :
    0 ≤ ghostWeight β H g :=
  Finset.prod_nonneg fun v _ =>
    div_nonneg (pow_nonneg (mul_nonneg hβ (hH v)) _) (Nat.cast_nonneg _)

omit [DecidableEq V] in
lemma ghostWeight_eq_zero_of_field_zero {β : ℝ} {H : V → ℝ} {g : V → ℕ} {v : V}
    (hHv : H v = 0) (hgv : 1 ≤ g v) :
    ghostWeight β H g = 0 := by
  unfold ghostWeight
  refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
  rw [hHv, mul_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hgv), zero_div]

omit [DecidableEq V] in
lemma summable_ghostWeight {β : ℝ} (hβ : 0 ≤ β) {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) :
    Summable (ghostWeight β H) := by
  classical
  have hg : ∀ v : V, Summable (fun k : ℕ => (β * H v) ^ k / (k.factorial : ℝ)) := fun v => by
    have h := NormedSpace.expSeries_summable' (𝕂 := ℝ) (β * H v)
    exact h.congr fun k => by rw [smul_eq_mul, div_eq_inv_mul]
  have hgnn : ∀ v k, 0 ≤ (β * H v) ^ k / (k.factorial : ℝ) := fun v k =>
    div_nonneg (pow_nonneg (mul_nonneg hβ (hH v)) _) (Nat.cast_nonneg _)
  have hfub := (prod_tsum_fubini (fun v k => (β * H v) ^ k / (k.factorial : ℝ))
    hg hgnn (Finset.univ : Finset V)).1
  let eU : ↥(Finset.univ : Finset V) ≃ V :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  let eV : (↥(Finset.univ : Finset V) → ℕ) ≃ (V → ℕ) :=
    Equiv.arrowCongr eU (Equiv.refl ℕ)
  rw [← eV.summable_iff]
  refine hfub.congr fun m => ?_
  change (∏ i : ↥(Finset.univ : Finset V), (β * H i.1) ^ m i / ((m i).factorial : ℝ)) =
    ∏ v : V, (β * H v) ^ (eV m v) / ((eV m v).factorial : ℝ)
  rw [← eU.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm : eV m (eU i) = m i := by
    change m (eU.symm (eU i)) = m i
    rw [eU.symm_apply_apply]
  rw [hm]
  rfl

lemma weight_ghostCurrentEquiv_symm (β : ℝ) (J : Sym2 V → ℝ) (H : V → ℝ)
    (mInt : ↥G.edgeFinset → ℕ) (g : V → ℕ) :
    weight (withGhost G) β (vertexGhostCoupling J H)
        (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g))) =
      weight G β J (ofEdgeFun G mInt) * ghostWeight β H g := by
  unfold weight ghostWeight
  rw [Finset.prod_congr (withGhost_edgeFinset_eq G) (fun _ _ => rfl),
    Finset.prod_union (disjoint_orig_ghost G)]
  congr 1
  · unfold origEdges
    rw [Finset.prod_image (fun a _ b _ h => map_some_injective h)]
    refine Finset.prod_congr rfl fun e he => ?_
    have hmem : Sym2.map some e ∈ (withGhost G).edgeFinset :=
      mem_withGhost_edgeFinset_some_some G he
    have hval : ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g)) (Sym2.map some e) =
        ofEdgeFun G mInt e := by
      unfold ofEdgeFun
      rw [dite_eq_left hmem, dite_eq_left he]
      exact ghostCurrentEquiv_symm_some G mInt g ⟨e, he⟩
    have hJ : vertexGhostCoupling J H (Sym2.map some e) = J e := by
      induction e using Sym2.inductionOn with
      | _ x y => rfl
    rw [hval, hJ]
  · unfold ghostEdges
    rw [Finset.prod_image (fun a _ b _ h => ghostEdge_injective h)]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hmem : s(some v, none) ∈ (withGhost G).edgeFinset :=
      mem_withGhost_edgeFinset_some_none G v
    have hval : ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g)) s(some v, none) =
        g v := by
      unfold ofEdgeFun
      rw [dite_eq_left hmem]
      exact ghostCurrentEquiv_symm_ghost G mInt g v
    rw [hval, vertexGhostCoupling_some_none]

lemma incidentFlux_ghostCurrentEquiv_symm_none (mInt : ↥G.edgeFinset → ℕ) (g : V → ℕ) :
    Sharpness.incidentFlux (withGhost G)
        (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g))) none =
      ∑ v : V, g v := by
  unfold Sharpness.incidentFlux
  have hfilt : (withGhost G).edgeFinset.filter (fun e => (none : Option V) ∈ e) = ghostEdges V := by
    ext e
    rw [Finset.mem_filter, withGhost_edgeFinset_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hnone⟩
      · exfalso
        obtain ⟨eb, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hnone
        exact Option.some_ne_none x hx
      · exact h2
    · intro h2
      refine ⟨Or.inr h2, ?_⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
      exact Sym2.mem_mk_right _ _
  rw [hfilt, ghostEdges, Finset.sum_image (fun a _ b _ h => ghostEdge_injective h)]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold ofEdgeFun
  rw [dite_eq_left (mem_withGhost_edgeFinset_some_none G v)]
  exact ghostCurrentEquiv_symm_ghost G mInt g v

lemma incidentFlux_ghostCurrentEquiv_symm_some (mInt : ↥G.edgeFinset → ℕ) (g : V → ℕ) (v : V) :
    Sharpness.incidentFlux (withGhost G)
        (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g))) (some v) =
      Sharpness.incidentFlux G (ofEdgeFun G mInt) v + g v := by
  unfold Sharpness.incidentFlux
  have hfilt_union :
      (withGhost G).edgeFinset.filter (fun e => (some v : Option V) ∈ e) =
        (origEdges G).filter (fun e => (some v : Option V) ∈ e) ∪
          (ghostEdges V).filter (fun e => (some v : Option V) ∈ e) := by
    rw [withGhost_edgeFinset_eq, Finset.filter_union]
  rw [Finset.sum_congr hfilt_union (fun _ _ => rfl),
    Finset.sum_union (Finset.disjoint_filter_filter (disjoint_orig_ghost G))]
  congr 1
  · have hfilt : (origEdges G).filter (fun e => (some v : Option V) ∈ e) =
        (G.edgeFinset.filter (fun e => v ∈ e)).image (Sym2.map some) := by
      ext e
      simp only [origEdges, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨eb, heb, rfl⟩, hv⟩
        obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.mp hv
        rw [Option.some_injective V hxv] at hx
        exact ⟨eb, ⟨heb, hx⟩, rfl⟩
      · rintro ⟨eb, ⟨heb, hv⟩, rfl⟩
        exact ⟨⟨eb, heb, rfl⟩, Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h => map_some_injective h)]
    refine Finset.sum_congr rfl fun e he => ?_
    have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
    unfold ofEdgeFun
    rw [dite_eq_left (mem_withGhost_edgeFinset_some_some G heG), dite_eq_left heG]
    exact ghostCurrentEquiv_symm_some G mInt g ⟨e, heG⟩
  · have hfilt : (ghostEdges V).filter (fun e => (some v : Option V) ∈ e) = {s(some v, none)} := by
      ext e
      simp only [ghostEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨w, rfl⟩, hv⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with h1 | h2
        · rw [Option.some_injective V h1]
        · exact absurd h2 (by simp)
      · rintro rfl
        exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left _ _⟩
    rw [hfilt, Finset.sum_singleton]
    unfold ofEdgeFun
    rw [dite_eq_left (mem_withGhost_edgeFinset_some_none G v)]
    exact ghostCurrentEquiv_symm_ghost G mInt g v

lemma sources_ghostCurrentEquiv_symm_iff (mInt : ↥G.edgeFinset → ℕ) (g : V → ℕ) (A : Finset V) :
    Sharpness.sources (withGhost G)
        (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g))) = A.map someEmb ↔
      Even (oddGhost g).card ∧ Sharpness.sources G (ofEdgeFun G mInt) = A ∆ oddGhost g := by
  constructor
  · intro h
    have hnone : (none : Option V) ∉
        Sharpness.sources (withGhost G)
          (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g))) := by
      rw [h]; simp [someEmb]
    rw [Sharpness.mem_sources, incidentFlux_ghostCurrentEquiv_symm_none,
      Nat.not_odd_iff_even, even_sum_iff_even_card_odd] at hnone
    refine ⟨hnone, ?_⟩
    ext v
    have hv := congrArg (fun S : Finset (Option V) => some v ∈ S) h
    simp only [Sharpness.mem_sources, incidentFlux_ghostCurrentEquiv_symm_some, Finset.mem_map,
      someEmb, Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right,
      Finset.mem_symmDiff, mem_oddGhost] at hv ⊢
    rw [Nat.odd_add, ← Nat.not_odd_iff_even] at hv
    tauto
  · rintro ⟨heven, hsrc⟩
    ext a
    rcases a with _ | v
    · simp only [Sharpness.mem_sources, incidentFlux_ghostCurrentEquiv_symm_none, Finset.mem_map,
        someEmb, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
        Nat.not_odd_iff_even]
      exact (even_sum_iff_even_card_odd Finset.univ g).mpr heven
    · have hv := congrArg (fun S : Finset V => v ∈ S) hsrc
      simp only [Sharpness.mem_sources, incidentFlux_ghostCurrentEquiv_symm_some, Finset.mem_map,
        someEmb, Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right,
        Finset.mem_symmDiff, mem_oddGhost] at hv ⊢
      rw [Nat.odd_add, ← Nat.not_odd_iff_even]
      tauto

lemma percolationField_ghostCurrentEquiv_symm_some (mInt : ↥G.edgeFinset → ℕ) (g : V → ℕ)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    percolationField (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g)))
        (Sym2.map some e) =
      percolationField (ofEdgeFun G mInt) e := by
  unfold percolationField ofEdgeFun
  rw [dite_eq_left (mem_withGhost_edgeFinset_some_some G he), dite_eq_left he,
    ghostCurrentEquiv_symm_some G mInt g ⟨e, he⟩]

lemma currentSum_withGhost_eq_tsum_ghostWeight {β : ℝ} (_hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (_hJ : ∀ e, 0 ≤ J e) {H : V → ℝ} (_hH : ∀ v, 0 ≤ H v) (A : Finset V) :
    currentSum (withGhost G) β (vertexGhostCoupling J H) (A.map someEmb) =
      ∑' g : V → ℕ, if Even (oddGhost g).card
        then ghostWeight β H g * currentSum G β J (A ∆ oddGhost g) else 0 := by
  have hsumm_orig : Summable (fun m : ↥(withGhost G).edgeFinset → ℕ =>
      if Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) m) = A.map someEmb
      then weight (withGhost G) β (vertexGhostCoupling J H) (ofEdgeFun (withGhost G) m)
      else 0) :=
    (summable_norm_currentSum_summand (withGhost G) β (vertexGhostCoupling J H)
      (A.map someEmb)).of_norm
  unfold currentSum
  rw [← (ghostCurrentEquiv G).symm.tsum_eq]
  have hrew : ∀ p : (↥G.edgeFinset → ℕ) × (V → ℕ),
      (if Sharpness.sources (withGhost G)
            (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm p)) = A.map someEmb
       then weight (withGhost G) β (vertexGhostCoupling J H)
            (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm p))
       else 0) =
      (if Even (oddGhost p.2).card then
        ghostWeight β H p.2 *
          (if Sharpness.sources G (ofEdgeFun G p.1) = A ∆ oddGhost p.2
           then weight G β J (ofEdgeFun G p.1) else 0)
       else 0) := by
    rintro ⟨mInt, g⟩
    by_cases hg : Even (oddGhost g).card
    · by_cases hm : Sharpness.sources G (ofEdgeFun G mInt) = A ∆ oddGhost g
      · have hsrc := (sources_ghostCurrentEquiv_symm_iff G mInt g A).mpr ⟨hg, hm⟩
        rw [ite_eq_left hsrc, ite_eq_left hg, ite_eq_left hm,
          weight_ghostCurrentEquiv_symm, mul_comm]
      · have hnsrc : Sharpness.sources (withGhost G)
            (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g))) ≠ A.map someEmb :=
          fun h => hm ((sources_ghostCurrentEquiv_symm_iff G mInt g A).mp h).2
        rw [ite_eq_right hnsrc, ite_eq_left hg, ite_eq_right hm, mul_zero]
    · have hnsrc : Sharpness.sources (withGhost G)
          (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g))) ≠ A.map someEmb :=
        fun h => hg ((sources_ghostCurrentEquiv_symm_iff G mInt g A).mp h).1
      rw [ite_eq_right hnsrc, ite_eq_right hg]
  have hsumm_prod : Summable (fun p : (↥G.edgeFinset → ℕ) × (V → ℕ) =>
      if Even (oddGhost p.2).card then
        ghostWeight β H p.2 *
          (if Sharpness.sources G (ofEdgeFun G p.1) = A ∆ oddGhost p.2
           then weight G β J (ofEdgeFun G p.1) else 0)
      else 0) := by
    have h1 := ((ghostCurrentEquiv G).symm.summable_iff).mpr hsumm_orig
    exact h1.congr fun p => hrew p
  simp_rw [hrew]
  have hsumm_swap : Summable (fun p : (V → ℕ) × (↥G.edgeFinset → ℕ) =>
      if Even (oddGhost p.1).card then
        ghostWeight β H p.1 *
          (if Sharpness.sources G (ofEdgeFun G p.2) = A ∆ oddGhost p.1
           then weight G β J (ofEdgeFun G p.2) else 0)
      else 0) :=
    ((Equiv.prodComm (V → ℕ) (↥G.edgeFinset → ℕ)).summable_iff).mpr hsumm_prod
  rw [← (Equiv.prodComm (V → ℕ) (↥G.edgeFinset → ℕ)).tsum_eq]
  change (∑' p : (V → ℕ) × (↥G.edgeFinset → ℕ),
      if Even (oddGhost p.1).card then
        ghostWeight β H p.1 *
          (if Sharpness.sources G (ofEdgeFun G p.2) = A ∆ oddGhost p.1
           then weight G β J (ofEdgeFun G p.2) else 0)
      else 0) = _
  rw [hsumm_swap.tsum_prod]
  refine tsum_congr fun g => ?_
  by_cases hg : Even (oddGhost g).card
  · simp only [hg, ↓reduceIte, tsum_mul_left]
  · simp only [hg, ↓reduceIte, tsum_zero]

end GhostSplitting

/-! ## B. Finite-graph mixed-current switching identities and adjacent-edge gap bound -/

section FiniteGraphMixedSwitching

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- The double-current connection sum `∑_{∂n₁ = A, ∂n₂ = B} w(n₁) w(n₂) 1_{u ↔ v in n₁ + n₂}`. -/
noncomputable def sourcePairConnSum (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (u v : V) : ℝ :=
  ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
    ((if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
              then weight G β J (ofEdgeFun G pq.2) else 0))
      * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v then 1 else 0)

open Classical in
lemma sourcePairConnSum_eq_edgecopy (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (u v : V) :
    sourcePairConnSum G β J A B u v =
      ∑' m : ↥G.edgeFinset → ℕ,
        (∑ S : Finset (Copy G m),
          (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
            * (if RandomCurrent.sources (endsM G m) (univ \ S) = B then 1 else 0)
            * (if RandomCurrent.connK (endsM G m) univ u v then 1 else 0))
        * weight G β J (ofEdgeFun G m) := by
  unfold sourcePairConnSum
  rw [sourcePairSum_conv_factor G β J A B
    (fun m => if CurrentConnected G (ofEdgeFun G m) u v then 1 else 0)
    (fun m => by by_cases h : CurrentConnected G (ofEdgeFun G m) u v <;> simp [h])]
  refine tsum_congr fun m => ?_
  rw [Finset.sum_mul]
  exact sourcePair_superposition_bridge_connK G β J A B m u v

private lemma copy_compl_sources (m : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m)) :
    RandomCurrent.sources (endsM G m) (univ \ S) =
      RandomCurrent.sources (endsM G m) univ ∆ RandomCurrent.sources (endsM G m) S := by
  have heq : (univ \ S : Finset (Copy G m)) = univ ∆ S := by
    ext x; simp [Finset.mem_symmDiff]
  rw [heq, RandomCurrent.sources_symmDiff]

/-- **Single-graph switching identity for connectivity:**
`∑_{∂n₁ = B, ∂n₂ = ∅} w(n₁) w(n₂) 1_{u ↔ v in n₁ + n₂} = Z(∂ = B ∆ {u, v}) · Z(∂ = {u, v})`. -/
lemma sourcePairConnSum_eq_mul_currentSum (β : ℝ) (J : Sym2 V → ℝ) (B : Finset V)
    {u v : V} (huv : u ≠ v) :
    sourcePairConnSum G β J B ∅ u v =
      currentSum G β J (B ∆ ({u, v} : Finset V)) * currentSum G β J ({u, v} : Finset V) := by
  classical
  rw [sourcePairConnSum_eq_edgecopy, ← sourcePairSum_eq_mul, sourcePairSum_eq_edgecopy]
  refine tsum_congr fun m => ?_
  congr 1
  by_cases hm : RandomCurrent.sources (endsM G m) univ = B
  · have hL : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)
          * (if RandomCurrent.connK (endsM G m) univ u v then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = B).card : ℝ) *
          (if RandomCurrent.connK (endsM G m) univ u v then 1 else 0) := by
      rw [← Finset.sum_mul, Finset.card_filter, Nat.cast_sum]
      congr 1
      have hpow : (Finset.univ : Finset (Copy G m)).powerset = Finset.univ := by
        ext S; simp
      rw [hpow]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [copy_compl_sources, hm]
      by_cases hS : RandomCurrent.sources (endsM G m) S = B
      · simp [hS]
      · simp [hS]
    have hR : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B ∆ ({u, v} : Finset V) then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ({u, v} : Finset V)
                then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = B ∆ ({u, v} : Finset V)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      have hpow : (Finset.univ : Finset (Copy G m)).powerset = Finset.univ := by
        ext S; simp
      rw [hpow]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [copy_compl_sources, hm]
      by_cases hS : RandomCurrent.sources (endsM G m) S = B ∆ ({u, v} : Finset V)
      · rw [hS, symmDiff_symmDiff_cancel_left]; simp
      · simp [hS]
    rw [hL, hR, RandomCurrent.switching_card (endsM G m) Finset.univ
      (fun i _ => endsM_not_isDiag G m i) B hm huv]
    by_cases hc : RandomCurrent.connK (endsM G m) univ u v <;> simp [hc]
  · have hL0 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)
          * (if RandomCurrent.connK (endsM G m) univ u v then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : RandomCurrent.sources (endsM G m) S = B
      · have hne : RandomCurrent.sources (endsM G m) (univ \ S) ≠ ∅ := by
          rw [copy_compl_sources, hS]
          intro h0; exact hm (symmDiff_eq_bot.mp h0)
        simp [hne]
      · simp [hS]
    have hR0 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B ∆ ({u, v} : Finset V) then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ({u, v} : Finset V)
                then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : RandomCurrent.sources (endsM G m) S = B ∆ ({u, v} : Finset V)
      · have hne : RandomCurrent.sources (endsM G m) (univ \ S) ≠ ({u, v} : Finset V) := by
          rw [copy_compl_sources, hS]
          intro hEq
          apply hm
          have h1 := congrArg (fun X : Finset V => X ∆ (B ∆ ({u, v} : Finset V))) hEq
          simp only [symmDiff_symmDiff_cancel_right] at h1
          rw [h1, symmDiff_comm ({u, v} : Finset V) _, symmDiff_symmDiff_cancel_right]
        simp [hne]
      · simp [hS]
    rw [hL0, hR0]

/-- **Single-graph switching identity for disconnection:**
`Z(∂ = B ∆ {u, v}) · Z(∂ = ∅) - Z(∂ = B) · Z(∂ = {u, v}) =`
`sourcePairDisconnSum G β J (B ∆ {u, v}) ∅ u v`. -/
lemma sourcePairDisconnSum_eq_sub_mul_currentSum (β : ℝ) (J : Sym2 V → ℝ) (B : Finset V)
    {u v : V} (huv : u ≠ v) :
    currentSum G β J (B ∆ ({u, v} : Finset V)) * currentSum G β J ∅ -
        currentSum G β J B * currentSum G β J ({u, v} : Finset V) =
      sourcePairDisconnSum G β J (B ∆ ({u, v} : Finset V)) ∅ u v := by
  classical
  set A := B ∆ ({u, v} : Finset V)
  have hAuv : A ∆ ({u, v} : Finset V) = B := symmDiff_symmDiff_cancel_right ({u, v} : Finset V) B
  rw [← sourcePairSum_eq_mul, ← sourcePairSum_eq_mul, sourcePairSum_eq_edgecopy,
    sourcePairSum_eq_edgecopy, sourcePairDisconnSum_eq_edgecopy]
  have hsumm : ∀ X Y : Finset V, Summable (fun m : ↥G.edgeFinset → ℕ =>
      (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = X then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = Y then 1 else 0))
        * weight G β J (ofEdgeFun G m)) := fun X Y => by
    have h1 : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        (if Sharpness.sources G (ofEdgeFun G pq.1) = X then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = Y
              then weight G β J (ofEdgeFun G pq.2) else 0)) :=
      summable_mul_of_summable_norm
        (summable_norm_currentSum_summand G β J X)
        (summable_norm_currentSum_summand G β J Y)
    have h2 : Summable (fun s : Σ m : (↥G.edgeFinset → ℕ), {p : ↥G.edgeFinset → ℕ // p ≤ m} =>
        (if Sharpness.sources G (ofEdgeFun G s.2.1) = X
            then weight G β J (ofEdgeFun G s.2.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) = Y
            then weight G β J (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) else 0)) := by
      rw [← (pairEquivSigma (E := ↥G.edgeFinset)).summable_iff]
      exact h1.congr fun ⟨p, q⟩ => by
        simp only [Function.comp_apply, pairEquivSigma, Equiv.coe_fn_mk]
        have : (fun e => p e + q e - p e) = q := by funext e; omega
        rw [this]
    refine (h2.sigma).congr fun m => ?_
    rw [tsum_fintype, sourcePair_superposition_bridge G β J X Y m]
  rw [← (hsumm A ∅).tsum_sub (hsumm B {u, v})]
  refine tsum_congr fun m => ?_
  rw [← sub_mul]
  congr 1
  by_cases hm : RandomCurrent.sources (endsM G m) univ = A
  · have h1 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = A).card : ℝ) := by
      rw [Finset.powerset_univ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [copy_compl_sources, hm]
      by_cases hS : RandomCurrent.sources (endsM G m) S = A
      · rw [ite_eq_left hS, hS, symmDiff_self, Finset.bot_eq_empty, ite_eq_left rfl, mul_one,
          ite_eq_left rfl, Nat.cast_one]
      · rw [ite_eq_right hS, zero_mul, ite_eq_right hS, Nat.cast_zero]
    have h2 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ({u, v} : Finset V)
                then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = A ∆ ({u, v} : Finset V)).card : ℝ) := by
      rw [hAuv, Finset.powerset_univ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [copy_compl_sources, hm]
      by_cases hS : RandomCurrent.sources (endsM G m) S = B
      · have hAB : A ∆ B = ({u, v} : Finset V) := by
          change (B ∆ ({u, v} : Finset V)) ∆ B = {u, v}
          rw [symmDiff_comm B ({u, v} : Finset V), symmDiff_symmDiff_cancel_right]
        rw [ite_eq_left hS, hS, hAB, ite_eq_left rfl, mul_one, ite_eq_left rfl, Nat.cast_one]
      · rw [ite_eq_right hS, zero_mul, ite_eq_right hS, Nat.cast_zero]
    have h3 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)
          * (if ¬ RandomCurrent.connK (endsM G m) univ u v then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = A).card : ℝ) *
          (if ¬ RandomCurrent.connK (endsM G m) univ u v then 1 else 0) := by
      rw [← Finset.sum_mul, ← h1]
    rw [h1, h2, h3, RandomCurrent.switching_card (endsM G m) Finset.univ
      (fun i _ => endsM_not_isDiag G m i) A hm huv]
    by_cases hc : RandomCurrent.connK (endsM G m) univ u v
    · rw [ite_eq_left hc, ite_eq_right (not_not.mpr hc), mul_zero, sub_self]
    · rw [ite_eq_right hc, ite_eq_left hc, Nat.cast_zero, sub_zero, mul_one]
  · have h1 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : RandomCurrent.sources (endsM G m) S = A
      · have hne : RandomCurrent.sources (endsM G m) (univ \ S) ≠ ∅ := by
          rw [copy_compl_sources, hS]; intro h0; exact hm (symmDiff_eq_bot.mp h0)
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hS, zero_mul]
    have h2 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ({u, v} : Finset V)
                then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : RandomCurrent.sources (endsM G m) S = B
      · have hne : RandomCurrent.sources (endsM G m) (univ \ S) ≠ ({u, v} : Finset V) := by
          rw [copy_compl_sources, hS]
          intro hEq
          apply hm
          have h1 := congrArg (fun X : Finset V => X ∆ B) hEq
          simp only [symmDiff_symmDiff_cancel_right] at h1
          rw [h1, symmDiff_comm]
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hS, zero_mul]
    have h3 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)
          * (if ¬ RandomCurrent.connK (endsM G m) univ u v then 1 else 0)) = 0 := by
      rw [← Finset.sum_mul, h1, zero_mul]
    rw [h1, h2, h3, sub_self]

omit [Fintype V] [DecidableEq V] in
lemma vertexGhostCoupling_nonneg {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) (e : Sym2 (Option V)) :
    0 ≤ vertexGhostCoupling J H e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases a with _ | x <;> rcases b with _ | y
    · exact le_rfl
    · rw [Sym2.eq_swap]; exact hH y
    · exact hH x
    · exact hJ s(x, y)

/-- Finite-graph mixed-current probability of a trace event `E` on `ConfigSpace (Sym2 V)`,
evaluating the pointwise OR of the interior trace of a sourceless current on `withGhost G` and a
sourceless current on `G`. -/
noncomputable def mixedGraphEventProb {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) (E : Set (ConfigSpace (Sym2 V))) : ℝ :=
  (((currentTracePMF (withGhost G) (J := vertexGhostCoupling J H) hβ
      (vertexGhostCoupling_nonneg hJ hH)).toMeasure.prod
    (currentTracePMF G (J := J) hβ hJ).toMeasure).map
      (fun p => fun e => p.1 (Sym2.map some e) || p.2 e)).real E

open Classical in
private lemma mixedGraphEventProb_tsum_split {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) (E : Set (ConfigSpace (Sym2 V))) :
    (∑' p : (↥(withGhost G).edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
      if Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) p.1) = ∅ ∧
          Sharpness.sources G (ofEdgeFun G p.2) = ∅ ∧
          (fun e => percolationField (ofEdgeFun (withGhost G) p.1) (Sym2.map some e) ||
            percolationField (ofEdgeFun G p.2) e) ∈ E
      then weight (withGhost G) β (vertexGhostCoupling J H) (ofEdgeFun (withGhost G) p.1) *
           weight G β J (ofEdgeFun G p.2)
      else 0) =
      ∑' g : V → ℕ, if Even (oddGhost g).card then
        ghostWeight β H g *
          ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
            ((if Sharpness.sources G (ofEdgeFun G pq.1) = oddGhost g
                then weight G β J (ofEdgeFun G pq.1) else 0)
              * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                  then weight G β J (ofEdgeFun G pq.2) else 0))
              * (if percolationField (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) ∈ E
                  then (1 : ℝ) else 0)
      else 0 := by
  set JG := vertexGhostCoupling J H
  have hJG : ∀ e, 0 ≤ JG e := vertexGhostCoupling_nonneg hJ hH
  have hWprod :=
    (summable_weight_ofEdgeFun (withGhost G) β JG hβ hJG).mul_of_nonneg
      (summable_weight_ofEdgeFun G β J hβ hJ)
      (fun _ => weight_nonneg _ β JG hβ hJG _) (fun _ => weight_nonneg G β J hβ hJ _)
  let eTriple :
      ((V → ℕ) × ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) ≃
      ((↥(withGhost G).edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :=
    { toFun := fun ⟨g, mInt, m₂⟩ => ((ghostCurrentEquiv G).symm (mInt, g), m₂)
      invFun := fun ⟨m₁, m₂⟩ =>
        (((ghostCurrentEquiv G) m₁).2, ((ghostCurrentEquiv G) m₁).1, m₂)
      left_inv := fun ⟨g, mInt, m₂⟩ => by simp
      right_inv := fun ⟨m₁, m₂⟩ => by simp }
  rw [← eTriple.tsum_eq]
  have htrace_or : ∀ (g : V → ℕ) (mInt m₂ : ↥G.edgeFinset → ℕ),
      (fun e => percolationField (ofEdgeFun (withGhost G) ((ghostCurrentEquiv G).symm (mInt, g)))
            (Sym2.map some e) || percolationField (ofEdgeFun G m₂) e) =
        percolationField (ofEdgeFun G (fun e => mInt e + m₂ e)) := by
    intro g mInt m₂
    funext e
    by_cases he : e ∈ G.edgeFinset
    · rw [percolationField_ghostCurrentEquiv_symm_some G mInt g he]
      simp only [percolationField, ofEdgeFun, dite_eq_left he]
      (cases hm1 : mInt ⟨e, he⟩ <;> cases hm2 : m₂ ⟨e, he⟩ <;> simp); omega
    · have hnot : Sym2.map some e ∉ (withGhost G).edgeFinset := by
        intro hmem
        rw [withGhost_edgeFinset_eq, Finset.mem_union] at hmem
        rcases hmem with h1 | h2
        · obtain ⟨eb, heb, hEq⟩ := Finset.mem_image.mp h1
          exact he (map_some_injective hEq ▸ heb)
        · obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp h2
          induction e using Sym2.inductionOn with
          | _ x y =>
            rw [Sym2.map_mk, Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, h0⟩ | ⟨_, h0⟩ <;> exact Option.some_ne_none _ h0.symm
      simp [percolationField, ofEdgeFun, he, hnot]
  have hrew3 : ∀ z : (V → ℕ) × ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
      (if Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) (eTriple z).1) = ∅ ∧
          Sharpness.sources G (ofEdgeFun G (eTriple z).2) = ∅ ∧
          (fun e => percolationField (ofEdgeFun (withGhost G) (eTriple z).1) (Sym2.map some e) ||
            percolationField (ofEdgeFun G (eTriple z).2) e) ∈ E
       then weight (withGhost G) β JG (ofEdgeFun (withGhost G) (eTriple z).1) *
            weight G β J (ofEdgeFun G (eTriple z).2)
       else 0) =
      if Even (oddGhost z.1).card then
        ghostWeight β H z.1 *
          (((if Sharpness.sources G (ofEdgeFun G z.2.1) = oddGhost z.1
                then weight G β J (ofEdgeFun G z.2.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G z.2.2) = ∅
                then weight G β J (ofEdgeFun G z.2.2) else 0))
            * (if percolationField (ofEdgeFun G (fun e => z.2.1 e + z.2.2 e)) ∈ E
                then (1 : ℝ) else 0))
      else 0 := by
    rintro ⟨g, mInt, m₂⟩
    dsimp only [eTriple, Equiv.coe_fn_mk]
    have hsrc := sources_ghostCurrentEquiv_symm_iff G mInt g ∅
    rw [Finset.map_empty] at hsrc
    rw [show (∅ : Finset V) ∆ oddGhost g = oddGhost g from bot_symmDiff _] at hsrc
    rw [weight_ghostCurrentEquiv_symm]
    (by_cases hg : Even (oddGhost g).card <;>
      by_cases h1 : Sharpness.sources G (ofEdgeFun G mInt) = oddGhost g <;>
      by_cases h2 : Sharpness.sources G (ofEdgeFun G m₂) = ∅ <;>
      by_cases hE : percolationField (ofEdgeFun G (fun e => mInt e + m₂ e)) ∈ E <;>
      simp [hsrc, htrace_or, hg, h1, h2, hE]); ring
  have hsumm3 : Summable (fun z : (V → ℕ) × ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
      if Even (oddGhost z.1).card then
        ghostWeight β H z.1 *
          (((if Sharpness.sources G (ofEdgeFun G z.2.1) = oddGhost z.1
                then weight G β J (ofEdgeFun G z.2.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G z.2.2) = ∅
                then weight G β J (ofEdgeFun G z.2.2) else 0))
            * (if percolationField (ofEdgeFun G (fun e => z.2.1 e + z.2.2 e)) ∈ E
                then (1 : ℝ) else 0))
      else 0) := by
    have hbase : Summable (fun p : (↥(withGhost G).edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        if Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) p.1) = ∅ ∧
            Sharpness.sources G (ofEdgeFun G p.2) = ∅ ∧
            (fun e => percolationField (ofEdgeFun (withGhost G) p.1) (Sym2.map some e) ||
              percolationField (ofEdgeFun G p.2) e) ∈ E
        then weight (withGhost G) β JG (ofEdgeFun (withGhost G) p.1) *
             weight G β J (ofEdgeFun G p.2)
        else 0) :=
      Summable.of_nonneg_of_le
        (fun p => by
          split
          · exact mul_nonneg (weight_nonneg _ β JG hβ hJG _) (weight_nonneg G β J hβ hJ _)
          · exact le_rfl)
        (fun p => by
          split
          · exact le_rfl
          · exact mul_nonneg (weight_nonneg _ β JG hβ hJG _) (weight_nonneg G β J hβ hJ _))
        hWprod
    exact ((eTriple.summable_iff).mpr hbase).congr fun z => hrew3 z
  simp_rw [hrew3]
  rw [hsumm3.tsum_prod]
  refine tsum_congr fun g => ?_
  by_cases hg : Even (oddGhost g).card
  · simp only [hg, ↓reduceIte, tsum_mul_left]
  · simp only [hg, ↓reduceIte, tsum_zero]

open Classical in
/-- Exact `tsum` expansion of `mixedGraphEventProb` over ghost-split current triples
`(g, m₁_int, m₂)`. -/
lemma mixedGraphEventProb_eq_tsum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) (E : Set (ConfigSpace (Sym2 V))) :
    mixedGraphEventProb G hβ hJ hH E =
      (∑' g : V → ℕ, if Even (oddGhost g).card then
          ghostWeight β H g *
            ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
              ((if Sharpness.sources G (ofEdgeFun G pq.1) = oddGhost g
                  then weight G β J (ofEdgeFun G pq.1) else 0)
                * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                    then weight G β J (ofEdgeFun G pq.2) else 0))
                * (if percolationField (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) ∈ E
                    then (1 : ℝ) else 0)
        else 0) /
        (currentSum (withGhost G) β (vertexGhostCoupling J H) ∅ * currentSum G β J ∅) := by
  set JG := vertexGhostCoupling J H
  have hJG : ∀ e, 0 ≤ JG e := vertexGhostCoupling_nonneg hJ hH
  let fMap : ConfigSpace (Sym2 (Option V)) × ConfigSpace (Sym2 V) → ConfigSpace (Sym2 V) :=
    fun p e => p.1 (Sym2.map some e) || p.2 e
  have hfmeas : Measurable fMap := Measurable.of_discrete
  have hEmeas : MeasurableSet E := MeasurableSet.of_discrete
  unfold mixedGraphEventProb
  rw [Measure.real, Measure.map_apply hfmeas hEmeas]
  -- Evaluate the finite product measure as a finite sum over `(τ₁, τ₂)`
  have hprod_sum :
      (((currentTracePMF (withGhost G) hβ hJG).toMeasure.prod
          (currentTracePMF G hβ hJ).toMeasure) (fMap ⁻¹' E)).toReal =
        ∑ τ₁ : ConfigSpace (Sym2 (Option V)), ∑ τ₂ : ConfigSpace (Sym2 V),
          if fMap (τ₁, τ₂) ∈ E then
            currentTraceProb (withGhost G) β JG τ₁ * currentTraceProb G β J τ₂
          else 0 := by
    let S : Finset (ConfigSpace (Sym2 (Option V)) × ConfigSpace (Sym2 V)) :=
      Finset.univ.filter fun p => fMap p ∈ E
    have hunion : fMap ⁻¹' E = ⋃ p ∈ S, ({p.1} ×ˢ {p.2}) := by
      ext ⟨τ₁, τ₂⟩; simp [S]
    change ((currentTracePMF (withGhost G) hβ hJG).toMeasure.prod
      (currentTracePMF G hβ hJ).toMeasure).real (fMap ⁻¹' E) = _
    rw [hunion, measureReal_biUnion_finset]
    · simp only [S, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
      by_cases hmem : fMap (τ₁, τ₂) ∈ E
      · rw [ite_eq_left hmem, ite_eq_left hmem, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
        have h1 : ((currentTracePMF (withGhost G) hβ hJG).toMeasure {τ₁}).toReal =
            currentTraceProb (withGhost G) β JG τ₁ := by
          rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
          simp [currentTracePMF, ENNReal.toReal_ofReal (currentTraceProb_nonneg _ hβ hJG τ₁)]
        have h2 : ((currentTracePMF G hβ hJ).toMeasure {τ₂}).toReal =
            currentTraceProb G β J τ₂ := by
          rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
          simp [currentTracePMF, ENNReal.toReal_ofReal (currentTraceProb_nonneg _ hβ hJ τ₂)]
        rw [h1, h2]
      · simp [hmem]
    · intro p _ q _ hpq
      change Disjoint _ _
      exact Set.disjoint_left.mpr fun z ⟨hp1, hp2⟩ ⟨hq1, hq2⟩ =>
        hpq (Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2))
    · intro p _; exact MeasurableSet.of_discrete
  rw [hprod_sum]
  -- Substitute `currentTraceProb` and bring the finite sum inside the double `tsum`
  have hterm : ∀ (τ₁ : ConfigSpace (Sym2 (Option V))) (τ₂ : ConfigSpace (Sym2 V)),
      (if fMap (τ₁, τ₂) ∈ E then
        currentTraceProb (withGhost G) β JG τ₁ * currentTraceProb G β J τ₂ else 0) =
      (∑' p : (↥(withGhost G).edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        if fMap (τ₁, τ₂) ∈ E ∧
            Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) p.1) = ∅ ∧
            percolationField (ofEdgeFun (withGhost G) p.1) = τ₁ ∧
            Sharpness.sources G (ofEdgeFun G p.2) = ∅ ∧
            percolationField (ofEdgeFun G p.2) = τ₂
        then weight (withGhost G) β JG (ofEdgeFun (withGhost G) p.1) *
             weight G β J (ofEdgeFun G p.2)
        else 0) /
        (currentSum (withGhost G) β JG ∅ * currentSum G β J ∅) := by
    intro τ₁ τ₂
    by_cases hmem : fMap (τ₁, τ₂) ∈ E
    · rw [ite_eq_left hmem]
      unfold currentTraceProb
      rw [div_mul_div_comm]
      congr 1
      have hs1 : Summable (fun m₁ : ↥(withGhost G).edgeFinset → ℕ =>
          if Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) m₁) = ∅ ∧
              percolationField (ofEdgeFun (withGhost G) m₁) = τ₁
          then weight (withGhost G) β JG (ofEdgeFun (withGhost G) m₁) else 0) :=
        Summable.of_nonneg_of_le
          (fun m => by split <;> [exact weight_nonneg _ β JG hβ hJG _; exact le_rfl])
          (fun m => by split <;> [exact le_rfl; exact weight_nonneg _ β JG hβ hJG _])
          (summable_weight_ofEdgeFun (withGhost G) β JG hβ hJG)
      have hs2 : Summable (fun m₂ : ↥G.edgeFinset → ℕ =>
          if Sharpness.sources G (ofEdgeFun G m₂) = ∅ ∧ percolationField (ofEdgeFun G m₂) = τ₂
          then weight G β J (ofEdgeFun G m₂) else 0) :=
        Summable.of_nonneg_of_le
          (fun m => by split <;> [exact weight_nonneg G β J hβ hJ _; exact le_rfl])
          (fun m => by split <;> [exact le_rfl; exact weight_nonneg G β J hβ hJ _])
          (summable_weight_ofEdgeFun G β J hβ hJ)
      have hprod :=
        hs1.mul_of_nonneg hs2
          (fun m => by dsimp only; split <;> [exact weight_nonneg _ β JG hβ hJG _; exact le_rfl])
          (fun m => by dsimp only; split <;> [exact weight_nonneg G β J hβ hJ _; exact le_rfl])
      rw [hs1.tsum_mul_tsum hs2 hprod]
      refine tsum_congr fun ⟨m₁, m₂⟩ => ?_
      by_cases h1 : Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) m₁) = ∅ ∧
          percolationField (ofEdgeFun (withGhost G) m₁) = τ₁ <;>
        by_cases h2 : Sharpness.sources G (ofEdgeFun G m₂) = ∅ ∧
          percolationField (ofEdgeFun G m₂) = τ₂ <;>
        simp [hmem, h1, h2]
    · simp [hmem]
  simp_rw [hterm]
  simp_rw [← Finset.sum_div]
  congr 1
  have hWprod :=
    (summable_weight_ofEdgeFun (withGhost G) β JG hβ hJG).mul_of_nonneg
      (summable_weight_ofEdgeFun G β J hβ hJ)
      (fun _ => weight_nonneg _ β JG hβ hJG _) (fun _ => weight_nonneg G β J hβ hJ _)
  have hsp : ∀ (τ₁ : ConfigSpace (Sym2 (Option V))) (τ₂ : ConfigSpace (Sym2 V)),
      Summable (fun p : (↥(withGhost G).edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        if fMap (τ₁, τ₂) ∈ E ∧
            Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) p.1) = ∅ ∧
            percolationField (ofEdgeFun (withGhost G) p.1) = τ₁ ∧
            Sharpness.sources G (ofEdgeFun G p.2) = ∅ ∧
            percolationField (ofEdgeFun G p.2) = τ₂
        then weight (withGhost G) β JG (ofEdgeFun (withGhost G) p.1) *
             weight G β J (ofEdgeFun G p.2)
        else 0) := fun τ₁ τ₂ =>
    Summable.of_nonneg_of_le
      (fun p => by
        split
        · exact mul_nonneg (weight_nonneg _ β JG hβ hJG _) (weight_nonneg G β J hβ hJ _)
        · exact le_rfl)
      (fun p => by
        split
        · exact le_rfl
        · exact mul_nonneg (weight_nonneg _ β JG hβ hJG _) (weight_nonneg G β J hβ hJ _))
      hWprod
  rw [← Fintype.sum_prod_type',
    ← Summable.tsum_finsetSum (s := Finset.univ) fun τ _ => hsp τ.1 τ.2]
  -- Collapse the finite sum over `(τ₁, τ₂)` into the indicator of `fMap (tr m₁, tr m₂) ∈ E`
  have hcollapse : ∀ p : (↥(withGhost G).edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
      (∑ τ : ConfigSpace (Sym2 (Option V)) × ConfigSpace (Sym2 V),
        if fMap (τ.1, τ.2) ∈ E ∧
            Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) p.1) = ∅ ∧
            percolationField (ofEdgeFun (withGhost G) p.1) = τ.1 ∧
            Sharpness.sources G (ofEdgeFun G p.2) = ∅ ∧
            percolationField (ofEdgeFun G p.2) = τ.2
        then weight (withGhost G) β JG (ofEdgeFun (withGhost G) p.1) *
             weight G β J (ofEdgeFun G p.2)
        else 0) =
      if Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) p.1) = ∅ ∧
          Sharpness.sources G (ofEdgeFun G p.2) = ∅ ∧
          fMap (percolationField (ofEdgeFun (withGhost G) p.1),
                percolationField (ofEdgeFun G p.2)) ∈ E
      then weight (withGhost G) β JG (ofEdgeFun (withGhost G) p.1) *
           weight G β J (ofEdgeFun G p.2)
      else 0 := by
    intro ⟨m₁, m₂⟩
    let τ0 : ConfigSpace (Sym2 (Option V)) × ConfigSpace (Sym2 V) :=
      (percolationField (ofEdgeFun (withGhost G) m₁), percolationField (ofEdgeFun G m₂))
    rw [Finset.sum_eq_single τ0]
    · by_cases h1 : Sharpness.sources (withGhost G) (ofEdgeFun (withGhost G) m₁) = ∅ <;>
        by_cases h2 : Sharpness.sources G (ofEdgeFun G m₂) = ∅ <;>
        by_cases h3 : fMap τ0 ∈ E <;>
        simp [τ0, h1, h2, h3]
    · intro τ _ hne
      rw [ite_eq_right]
      rintro ⟨_, _, hEq1, _, hEq2⟩
      exact hne (Prod.ext hEq1.symm hEq2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  exact mixedGraphEventProb_tsum_split G hβ hJ hH E

/-- **Mixed-Current Switching Identity 1 (finite graph):**
`P^{+, 0}_G(u ↔_G v in n₁_int + n₂) = ⟨σ_u σ_v⟩^+_G · ⟨σ_u σ_v⟩^0_G`. -/
theorem mixedCurrent_conn_prob_eq_prod_twoPoint {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) {u v : V} (huv : u ≠ v) :
    mixedGraphEventProb G hβ hJ hH (FK.connEvent G u v) =
      expectationJ (withGhost G) β (vertexGhostCoupling J H) (({u, v} : Finset V).map someEmb) *
        expectationJ G β J ({u, v} : Finset V) := by
  classical
  rw [mixedGraphEventProb_eq_tsum, current_representation, current_representation, div_mul_div_comm]
  congr 1
  have hconn_iff : ∀ m : ↥G.edgeFinset → ℕ,
      percolationField (ofEdgeFun G m) ∈ FK.connEvent G u v ↔
        CurrentConnected G (ofEdgeFun G m) u v := fun m => by
    simp only [FK.connEvent, currentConnected_iff_percolationField,
      FK.openSub_eq_inf_fromEdgeSet]
    rfl
  simp_rw [hconn_iff]
  change (∑' g : V → ℕ, if Even (oddGhost g).card then
      ghostWeight β H g * sourcePairConnSum G β J (oddGhost g) ∅ u v else 0) = _
  simp_rw [sourcePairConnSum_eq_mul_currentSum G β J _ huv]
  rw [currentSum_withGhost_eq_tsum_ghostWeight G hβ hJ hH {u, v}, ← tsum_mul_right]
  refine tsum_congr fun g => ?_
  by_cases hg : Even (oddGhost g).card
  · simp only [hg, ↓reduceIte, symmDiff_comm ({u, v} : Finset V) (oddGhost g)]; ring
  · simp [hg]

/-- **Mixed-Current Switching Identity 2 (finite graph):**
`⟨σ_u σ_v⟩^+_G - ⟨σ_u σ_v⟩^0_G =`
`(1 / (Z^+ Z^0)) ∑_{g, Even |∂g|} w_g(g) · DisconnSum_G(∂g ∆ {u, v}, ∅; u ↮ v)`. -/
theorem mixedCurrent_twoPoint_sub_eq_disconn {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) {u v : V} (huv : u ≠ v) :
    expectationJ (withGhost G) β (vertexGhostCoupling J H) (({u, v} : Finset V).map someEmb) -
        expectationJ G β J ({u, v} : Finset V) =
      (∑' g : V → ℕ, if Even (oddGhost g).card then
          ghostWeight β H g *
            sourcePairDisconnSum G β J (oddGhost g ∆ ({u, v} : Finset V)) ∅ u v
        else 0) /
        (currentSum (withGhost G) β (vertexGhostCoupling J H) ∅ * currentSum G β J ∅) := by
  classical
  set JG := vertexGhostCoupling J H
  have hJG : ∀ e, 0 ≤ JG e := vertexGhostCoupling_nonneg hJ hH
  have hZ1 : currentSum (withGhost G) β JG ∅ ≠ 0 := (currentSum_empty_pos (withGhost G) β JG).ne'
  have hZ2 : currentSum G β J ∅ ≠ 0 := (currentSum_empty_pos G β J).ne'
  rw [current_representation, current_representation, div_sub_div _ _ hZ1 hZ2]
  congr 1
  have hZ1_eq := currentSum_withGhost_eq_tsum_ghostWeight G hβ hJ hH ∅
  rw [Finset.map_empty] at hZ1_eq
  simp_rw [show ∀ S : Finset V, (∅ : Finset V) ∆ S = S from fun S => bot_symmDiff S] at hZ1_eq
  rw [currentSum_withGhost_eq_tsum_ghostWeight G hβ hJ hH {u, v}, hZ1_eq,
    ← tsum_mul_right, ← tsum_mul_right]
  have hsumm_A : ∀ A : Finset V, Summable (fun g : V → ℕ =>
      (if Even (oddGhost g).card then ghostWeight β H g * currentSum G β J (A ∆ oddGhost g)
       else 0)) := fun A => by
    have hbdd : ∀ g : V → ℕ, 0 ≤ currentSum G β J (A ∆ oddGhost g) ∧
        currentSum G β J (A ∆ oddGhost g) ≤ currentSum G β J ∅ := fun g => by
      have hrep := current_representation G β J (A ∆ oddGhost g)
      have hpos := currentSum_empty_pos G β J
      have hnn : 0 ≤ currentSum G β J (A ∆ oddGhost g) :=
        tsum_nonneg fun m => by split <;> [exact weight_nonneg G β J hβ hJ _; exact le_rfl]
      refine ⟨hnn, ?_⟩
      have hle1 : expectationJ G β J (A ∆ oddGhost g) ≤ 1 := by
        unfold expectationJ
        rw [div_le_one (partitionJ_pos G β J)]
        unfold partitionJ
        refine Finset.sum_le_sum fun s _ => ?_
        have hsp : spinProd (A ∆ oddGhost g) s ≤ 1 := by
          have habs : |spinProd (A ∆ oddGhost g) s| = 1 := by
            unfold spinProd
            rw [Finset.abs_prod]
            refine Finset.prod_eq_one fun x _ => ?_
            unfold spin; cases s x <;> norm_num
          exact (le_abs_self _).trans habs.le
        exact mul_le_of_le_one_left (boltzmannJ_pos G β J s).le hsp
      rw [hrep, div_le_one hpos] at hle1
      exact hle1
    refine Summable.of_nonneg_of_le
      (fun g => by
        split
        · exact mul_nonneg (ghostWeight_nonneg hβ hH g) (hbdd g).1
        · exact le_rfl)
      (fun g => by
        split
        · exact mul_le_mul_of_nonneg_left (hbdd g).2 (ghostWeight_nonneg hβ hH g)
        · exact mul_nonneg (ghostWeight_nonneg hβ hH g) (currentSum_empty_pos G β J).le)
      ((summable_ghostWeight hβ hH).mul_right (currentSum G β J ∅))
  have hs1 := (hsumm_A {u, v}).mul_right (currentSum G β J ∅)
  have hs2 := (hsumm_A ∅).mul_right (currentSum G β J {u, v})
  simp_rw [show ∀ S : Finset V, (∅ : Finset V) ∆ S = S from fun S => bot_symmDiff S] at hs2
  rw [← hs1.tsum_sub hs2]
  refine tsum_congr fun g => ?_
  by_cases hg : Even (oddGhost g).card
  · simp only [hg, ↓reduceIte, symmDiff_comm ({u, v} : Finset V) (oddGhost g)]
    rw [mul_assoc, mul_assoc, ← mul_sub,
      sourcePairDisconnSum_eq_sub_mul_currentSum G β J (oddGhost g) huv]
  · simp [hg]

/-- Finite-volume monotonicity `⟨σ_u σ_v⟩^0_G ≤ ⟨σ_u σ_v⟩^+_G` as a direct corollary of
Identity 2. -/
lemma mixedCurrent_twoPoint_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) {u v : V} (huv : u ≠ v) :
    expectationJ G β J ({u, v} : Finset V) ≤
      expectationJ (withGhost G) β (vertexGhostCoupling J H) (({u, v} : Finset V).map someEmb) := by
  have hsub := mixedCurrent_twoPoint_sub_eq_disconn G hβ hJ hH huv
  have hrhs : 0 ≤ (∑' g : V → ℕ, if Even (oddGhost g).card then
        ghostWeight β H g *
          sourcePairDisconnSum G β J (oddGhost g ∆ ({u, v} : Finset V)) ∅ u v
      else 0) /
      (currentSum (withGhost G) β (vertexGhostCoupling J H) ∅ * currentSum G β J ∅) := by
    refine div_nonneg (tsum_nonneg fun g => ?_)
      (mul_nonneg (currentSum_empty_pos _ _ _).le (currentSum_empty_pos _ _ _).le)
    split
    · refine mul_nonneg (ghostWeight_nonneg hβ hH g) ?_
      unfold sourcePairDisconnSum
      refine tsum_nonneg fun pq => ?_
      split_ifs <;>
        first
        | exact mul_nonneg (mul_nonneg (weight_nonneg G β J hβ hJ _)
            (weight_nonneg G β J hβ hJ _)) zero_le_one
        | simp
    · exact le_rfl
  linarith

/-- Parity-exit lemma: if `m = m₁ + m₂` has `∂m₁ = B ∆ {u, v}`, `∂m₂ = ∅`, and `u ↮ v` in `m`,
then `u` is connected in `m` to some vertex `w ∈ B`. -/
lemma exists_mem_B_connected_of_disconn (m₁ m₂ : ↥G.edgeFinset → ℕ) (B : Finset V)
    {u v : V} (hsrc1 : Sharpness.sources G (ofEdgeFun G m₁) = B ∆ ({u, v} : Finset V))
    (hsrc2 : Sharpness.sources G (ofEdgeFun G m₂) = ∅)
    (hdisconn : ¬ CurrentConnected G (ofEdgeFun G (fun e => m₁ e + m₂ e)) u v) :
    ∃ w ∈ B, CurrentConnected G (ofEdgeFun G (fun e => m₁ e + m₂ e)) u w := by
  classical
  by_cases huB : u ∈ B
  · exact ⟨u, huB, CurrentConnected.refl G _ u⟩
  · -- Consider the connected component `C` of `u` in `m := m₁ + m₂`
    let m : ↥G.edgeFinset → ℕ := fun e => m₁ e + m₂ e
    have hsrc_m : Sharpness.sources G (ofEdgeFun G m) = B ∆ ({u, v} : Finset V) := by
      have hadd : ofEdgeFun G m = fun e => ofEdgeFun G m₁ e + ofEdgeFun G m₂ e :=
        (ofEdgeFun_add G m₁ m₂).symm
      rw [hadd, Sharpness.sources_add, hsrc1, hsrc2, ← Finset.bot_eq_empty, symmDiff_bot]
    let C : Finset V := Finset.univ.filter fun x => CurrentConnected G (ofEdgeFun G m) u x
    -- Every edge of `G` with `m e ≥ 1` has 0 or 2 endpoints in `C`, so `∑_{x ∈ C} flux x` is even
    have hsum_even : Even (∑ x ∈ C, Sharpness.incidentFlux G (ofEdgeFun G m) x) := by
      unfold Sharpness.incidentFlux
      have hswap : (∑ x ∈ C, ∑ e ∈ G.edgeFinset.filter (fun e => x ∈ e), ofEdgeFun G m e) =
          ∑ e ∈ G.edgeFinset, (C.filter fun x => x ∈ e).card * ofEdgeFun G m e := by
        calc
          (∑ x ∈ C, ∑ e ∈ G.edgeFinset.filter (fun e => x ∈ e), ofEdgeFun G m e)
              = ∑ x ∈ C, ∑ e ∈ G.edgeFinset, if x ∈ e then ofEdgeFun G m e else 0 := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
          _ = ∑ e ∈ G.edgeFinset, ∑ x ∈ C, if x ∈ e then ofEdgeFun G m e else 0 :=
                Finset.sum_comm
          _ = ∑ e ∈ G.edgeFinset, (C.filter fun x => x ∈ e).card * ofEdgeFun G m e := by
                refine Finset.sum_congr rfl fun e _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [hswap]
      refine Finset.even_sum _ fun e he => ?_
      by_cases hm0 : ofEdgeFun G m e = 0
      · rw [hm0, mul_zero]; exact Even.zero
      · have hm1 : 1 ≤ ofEdgeFun G m e := Nat.one_le_iff_ne_zero.mpr hm0
        induction e using Sym2.inductionOn with
        | _ a b =>
          have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          have hab_ne : a ≠ b := hadj.ne
          have hreach_ab : CurrentConnected G (ofEdgeFun G m) a b :=
            SimpleGraph.Adj.reachable ⟨hadj, hm1⟩
          have hiff : a ∈ C ↔ b ∈ C := by
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ha => CurrentConnected.trans G ha hreach_ab,
              fun hb => CurrentConnected.trans G hb (CurrentConnected.symm G hreach_ab)⟩
          have hpair : C.filter (fun x => x ∈ (s(a, b) : Sym2 V)) =
              if a ∈ C then {a, b} else ∅ := by
            ext x
            simp only [Finset.mem_filter, Sym2.mem_iff]
            by_cases ha : a ∈ C
            · rw [ite_eq_left ha]
              have hb : b ∈ C := hiff.mp ha
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨by rcases hx with rfl | rfl <;> assumption, hx⟩⟩
            · rw [ite_eq_right ha]
              have hb : b ∉ C := fun h => ha (hiff.mpr h)
              simp only [Finset.notMem_empty, iff_false, not_and]
              intro hxC hxe; rcases hxe with rfl | rfl
              · exact ha hxC
              · exact hb hxC
          rw [hpair]
          by_cases ha : a ∈ C
          · rw [ite_eq_left ha, Finset.card_pair hab_ne]
            exact Even.mul_right ⟨1, rfl⟩ _
          · rw [ite_eq_right ha, Finset.card_empty, zero_mul]
            exact Even.zero
    have hcard_even :
        Even (C.filter fun x => Odd (Sharpness.incidentFlux G (ofEdgeFun G m) x)).card :=
      (even_sum_iff_even_card_odd _ _).mp hsum_even
    have huC : u ∈ C.filter fun x => Odd (Sharpness.incidentFlux G (ofEdgeFun G m) x) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        CurrentConnected.refl G _ u⟩, ?_⟩
      rw [← Sharpness.mem_sources, hsrc_m, Finset.mem_symmDiff]
      exact Or.inr ⟨by simp, huB⟩
    have hgt1 : 1 < (C.filter fun x => Odd (Sharpness.incidentFlux G (ofEdgeFun G m) x)).card := by
      have hpos : 0 < (C.filter fun x => Odd (Sharpness.incidentFlux G (ofEdgeFun G m) x)).card :=
        Finset.card_pos.mpr ⟨u, huC⟩
      obtain ⟨k, hk⟩ := hcard_even
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
    obtain ⟨w, hw, hwu⟩ :
        ∃ w ∈ C.filter fun x => Odd (Sharpness.incidentFlux G (ofEdgeFun G m) x), w ≠ u :=
      if h : a = u then ⟨b, hb, h ▸ hab.symm⟩ else ⟨a, ha, h⟩
    have hwC : CurrentConnected G (ofEdgeFun G m) u w :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    have hwv : w ≠ v := fun hEq => hdisconn (hEq ▸ hwC)
    have hwSrc : w ∈ B ∆ ({u, v} : Finset V) := by
      rw [← hsrc_m, Sharpness.mem_sources]
      exact (Finset.mem_filter.mp hw).2
    have hwB : w ∈ B := by
      rw [Finset.mem_symmDiff] at hwSrc
      rcases hwSrc with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl
        · exact absurd rfl hwu
        · exact absurd rfl hwv
    exact ⟨w, hwB, hwC⟩

private lemma ite_mul_ite_nonneg {p q r : Prop} {dp : Decidable p} {dq : Decidable q}
    {dr : Decidable r} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ((@ite _ p dp a 0) * (@ite _ q dq b 0)) * (@ite _ r dr (1 : ℝ) 0) := by
  split_ifs <;> positivity

private lemma ite_mul_ite_le {p q r : Prop} {dp : Decidable p} {dq : Decidable q}
    {dr : Decidable r} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((@ite _ p dp a 0) * (@ite _ q dq b 0)) * (@ite _ r dr (1 : ℝ) 0) ≤ a * b := by
  split_ifs <;> nlinarith

open Classical in
private lemma fixedGhost_disconn_le_exit {β : ℝ} (hβ : 0 < β) {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) {u v : V}
    (hadj : G.Adj u v) (hJuv : J s(u, v) = 1) (g : V → ℕ) (hgw : ghostWeight β H g ≠ 0)
    (E : Set (ConfigSpace (Sym2 V)))
    (hE : ∀ ω, (∃ w : V, 0 < H w ∧ (FK.openSub G ω).Reachable u w) → ω ∈ E) :
    β * sourcePairDisconnSum G β J (oddGhost g ∆ ({u, v} : Finset V)) ∅ u v ≤
      ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        ((if Sharpness.sources G (ofEdgeFun G pq.1) = oddGhost g
            then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
              then weight G β J (ofEdgeFun G pq.2) else 0))
          * (if percolationField (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) ∈ E
              then (1 : ℝ) else 0) := by
  have heG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  let e₀ : ↥G.edgeFinset := ⟨s(u, v), heG⟩
  have hWprod :=
    (summable_weight_ofEdgeFun G β J hβ.le hJ).mul_of_nonneg
      (summable_weight_ofEdgeFun G β J hβ.le hJ)
      (fun _ => weight_nonneg G β J hβ.le hJ _) (fun _ => weight_nonneg G β J hβ.le hJ _)
  let sw : (↥G.edgeFinset → ℕ) ≃ (↥G.edgeFinset → ℕ) :=
    { toFun := fun m =>
        if m e₀ = 0 then Function.update m e₀ 1
        else if m e₀ = 1 then Function.update m e₀ 0
        else m
      invFun := fun m =>
        if m e₀ = 0 then Function.update m e₀ 1
        else if m e₀ = 1 then Function.update m e₀ 0
        else m
      left_inv := fun m => by
        by_cases h0 : m e₀ = 0
        · simp only [h0, ↓reduceIte, Function.update_self, one_ne_zero]
          funext e; by_cases he : e = e₀ <;> simp [he, h0]
        · by_cases h1 : m e₀ = 1
          · simp only [h1, ↓reduceIte]
            funext e; by_cases he : e = e₀ <;> simp [he, h1]
          · simp [h0, h1]
      right_inv := fun m => by
        by_cases h0 : m e₀ = 0
        · simp only [h0, ↓reduceIte, Function.update_self, one_ne_zero]
          funext e; by_cases he : e = e₀ <;> simp [he, h0]
        · by_cases h1 : m e₀ = 1
          · simp only [h1, ↓reduceIte]
            funext e; by_cases he : e = e₀ <;> simp [he, h1]
          · simp [h0, h1] }
  let swP : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ≃
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :=
    sw.prodCongr (Equiv.refl _)
  unfold sourcePairDisconnSum
  rw [← tsum_mul_left]
  rw [← swP.tsum_eq (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ((if Sharpness.sources G (ofEdgeFun G pq.1) = oddGhost g
          then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
            then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if percolationField (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) ∈ E
            then (1 : ℝ) else 0))]
  have hsumm_L : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      β * (((if Sharpness.sources G (ofEdgeFun G pq.1) = oddGhost g ∆ ({u, v} : Finset V)
              then weight G β J (ofEdgeFun G pq.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                then weight G β J (ofEdgeFun G pq.2) else 0))
            * (if ¬ CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v
                then (1 : ℝ) else 0))) :=
    Summable.mul_left β <| Summable.of_nonneg_of_le
      (fun _ => ite_mul_ite_nonneg (weight_nonneg G β J hβ.le hJ _)
        (weight_nonneg G β J hβ.le hJ _))
      (fun _ => ite_mul_ite_le (weight_nonneg G β J hβ.le hJ _)
        (weight_nonneg G β J hβ.le hJ _))
      hWprod
  have hsumm_R : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ((if Sharpness.sources G (ofEdgeFun G (swP pq).1) = oddGhost g
          then weight G β J (ofEdgeFun G (swP pq).1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G (swP pq).2) = ∅
            then weight G β J (ofEdgeFun G (swP pq).2) else 0))
        * (if percolationField (ofEdgeFun G (fun e => (swP pq).1 e + (swP pq).2 e)) ∈ E
            then (1 : ℝ) else 0)) := by
    refine (swP.summable_iff (f := fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ((if Sharpness.sources G (ofEdgeFun G pq.1) = oddGhost g
          then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
            then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if percolationField (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) ∈ E
            then (1 : ℝ) else 0))).mpr ?_
    exact Summable.of_nonneg_of_le
      (fun _ => ite_mul_ite_nonneg (weight_nonneg G β J hβ.le hJ _)
        (weight_nonneg G β J hβ.le hJ _))
      (fun _ => ite_mul_ite_le (weight_nonneg G β J hβ.le hJ _)
        (weight_nonneg G β J hβ.le hJ _))
      hWprod
  refine hsumm_L.tsum_le_tsum (fun ⟨m₁, m₂⟩ => ?_) hsumm_R
  by_cases hcond : Sharpness.sources G (ofEdgeFun G m₁) = oddGhost g ∆ ({u, v} : Finset V) ∧
      Sharpness.sources G (ofEdgeFun G m₂) = ∅ ∧
      ¬ CurrentConnected G (ofEdgeFun G (fun e => m₁ e + m₂ e)) u v
  · obtain ⟨hsrc1, hsrc2, hdisconn⟩ := hcond
    have hm1_0 : m₁ e₀ = 0 := by
      by_contra hne
      apply hdisconn
      have hpos : 1 ≤ ofEdgeFun G (fun e => m₁ e + m₂ e) s(u, v) := by
        unfold ofEdgeFun
        rw [dite_eq_left heG]
        change 1 ≤ m₁ e₀ + m₂ e₀
        omega
      exact SimpleGraph.Adj.reachable ⟨hadj, hpos⟩
    have hsw_eq : sw m₁ = Function.update m₁ e₀ 1 := by simp [sw, hm1_0]
    have hsrc_sw : Sharpness.sources G (ofEdgeFun G (sw m₁)) = oddGhost g := by
      have hsymm : Sharpness.sources G (ofEdgeFun G (sw m₁)) =
          Sharpness.sources G (ofEdgeFun G m₁) ∆ ({u, v} : Finset V) := by
        ext x
        simp only [Sharpness.mem_sources, Finset.mem_symmDiff, Finset.mem_insert,
          Finset.mem_singleton]
        have hflux : Sharpness.incidentFlux G (ofEdgeFun G (sw m₁)) x =
            Sharpness.incidentFlux G (ofEdgeFun G m₁) x +
              if x ∈ (s(u, v) : Sym2 V) then 1 else 0 := by
          unfold Sharpness.incidentFlux
          by_cases hx : x ∈ (s(u, v) : Sym2 V)
          · rw [ite_eq_left hx]
            have hemem : s(u, v) ∈ G.edgeFinset.filter (fun e => x ∈ e) :=
              Finset.mem_filter.mpr ⟨heG, hx⟩
            rw [← Finset.add_sum_erase _ _ hemem, ← Finset.add_sum_erase _ _ hemem]
            have hsame : ∑ e ∈ (G.edgeFinset.filter fun e => x ∈ e).erase s(u, v),
                ofEdgeFun G (sw m₁) e =
              ∑ e ∈ (G.edgeFinset.filter fun e => x ∈ e).erase s(u, v), ofEdgeFun G m₁ e := by
              refine Finset.sum_congr rfl fun e he => ?_
              have hne : e ≠ s(u, v) := (Finset.mem_erase.mp he).1
              have he' : e ∈ G.edgeFinset :=
                (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1
              have hne' : (⟨e, he'⟩ : ↥G.edgeFinset) ≠ e₀ :=
                fun h => hne (congrArg Subtype.val h)
              simp [ofEdgeFun, he', hsw_eq, hne']
            rw [hsame]
            have hv1 : ofEdgeFun G (sw m₁) s(u, v) = 1 := by
              simp [ofEdgeFun, heG, hsw_eq, e₀]
            have hv0 : ofEdgeFun G m₁ s(u, v) = 0 := by
              simp [ofEdgeFun, heG, hm1_0, e₀]
            rw [hv1, hv0]; omega
          · rw [ite_eq_right hx, add_zero]
            refine Finset.sum_congr rfl fun e he => ?_
            have hne : e ≠ s(u, v) := fun h => hx (h ▸ (Finset.mem_filter.mp he).2)
            have he' : e ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
            have hne' : (⟨e, he'⟩ : ↥G.edgeFinset) ≠ e₀ :=
              fun h => hne (congrArg Subtype.val h)
            simp [ofEdgeFun, he', hsw_eq, hne']
        rw [hflux]
        by_cases hx : x ∈ (s(u, v) : Sym2 V)
        · rw [ite_eq_left hx, Nat.odd_add]
          have hxu : x = u ∨ x = v := Sym2.mem_iff.mp hx
          simp [hxu]
        · rw [ite_eq_right hx, add_zero]
          have hxu : ¬ (x = u ∨ x = v) := fun h => hx (Sym2.mem_iff.mpr h)
          simp [hxu]
      rw [hsymm, hsrc1, symmDiff_symmDiff_cancel_right]
    have hwt_sw : weight G β J (ofEdgeFun G (sw m₁)) =
        β * weight G β J (ofEdgeFun G m₁) := by
      rw [weight_ofEdgeFun, weight_ofEdgeFun,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀)]
      have hpeq : ∏ e ∈ Finset.univ.erase e₀,
          (β * J e.1) ^ (sw m₁ e) / ((sw m₁ e).factorial : ℝ) =
        ∏ e ∈ Finset.univ.erase e₀, (β * J e.1) ^ (m₁ e) / ((m₁ e).factorial : ℝ) := by
        refine Finset.prod_congr rfl fun e he => ?_
        have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
        simp [hsw_eq, hne]
      rw [hpeq, hsw_eq, Function.update_self, hm1_0]
      simp [e₀, hJuv]
    obtain ⟨w, hwB, hwConn⟩ :=
      exists_mem_B_connected_of_disconn G m₁ m₂ (oddGhost g) hsrc1 hsrc2 hdisconn
    have hHw_pos : 0 < H w := by
      have hodd : Odd (g w) := (mem_oddGhost g w).mp hwB
      have hge1 : 1 ≤ g w := hodd.pos
      have hne0 : H w ≠ 0 := fun h0 => hgw (ghostWeight_eq_zero_of_field_zero h0 hge1)
      exact lt_of_le_of_ne (hH w) (Ne.symm hne0)
    have hwConn_sw : (FK.openSub G (percolationField (ofEdgeFun G
        (fun e => sw m₁ e + m₂ e)))).Reachable u w := by
      have hle : currentSubgraph G (ofEdgeFun G (fun e => m₁ e + m₂ e)) ≤
          FK.openSub G (percolationField (ofEdgeFun G (fun e => sw m₁ e + m₂ e))) := by
        intro a b ⟨hab, hpos⟩
        refine ⟨hab, ?_⟩
        have he' : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
        simp only [percolationField_apply, ofEdgeFun, dite_eq_left he'] at hpos ⊢
        by_cases hEq : (⟨s(a, b), he'⟩ : ↥G.edgeFinset) = e₀
        · rw [hEq, hsw_eq, Function.update_self]; omega
        · rw [hsw_eq, Function.update_of_ne hEq]; exact hpos
      exact SimpleGraph.Reachable.mono hle hwConn
    have hmem_E :
        percolationField (ofEdgeFun G (fun e => sw m₁ e + m₂ e)) ∈ E :=
      hE _ ⟨w, hHw_pos, hwConn_sw⟩
    simp only [swP, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    rw [ite_eq_left hsrc1, ite_eq_left hsrc2, ite_eq_left hdisconn,
      ite_eq_left hsrc_sw, ite_eq_left hmem_E, hwt_sw]
    ring_nf; exact le_rfl
  · have hlhs0 :
        β * (((if Sharpness.sources G (ofEdgeFun G m₁) = oddGhost g ∆ ({u, v} : Finset V)
                then weight G β J (ofEdgeFun G m₁) else 0)
              * (if Sharpness.sources G (ofEdgeFun G m₂) = ∅
                  then weight G β J (ofEdgeFun G m₂) else 0))
              * (if ¬ CurrentConnected G (ofEdgeFun G (fun e => m₁ e + m₂ e)) u v
                  then (1 : ℝ) else 0)) = 0 := by
      by_cases h1 : Sharpness.sources G (ofEdgeFun G m₁) = oddGhost g ∆ ({u, v} : Finset V) <;>
        by_cases h2 : Sharpness.sources G (ofEdgeFun G m₂) = ∅ <;>
        by_cases h3 : ¬ CurrentConnected G (ofEdgeFun G (fun e => m₁ e + m₂ e)) u v
      · exact absurd ⟨h1, h2, h3⟩ hcond
      · simp [h3]
      · simp [h2]
      · simp [h2]
      · simp [h1]
      · simp [h1]
      · simp [h1]
      · simp [h1]
    rw [hlhs0]
    exact ite_mul_ite_nonneg (weight_nonneg G β J hβ.le hJ _) (weight_nonneg G β J hβ.le hJ _)

open Classical in
/-- **Adjacent-edge mixed-current gap bound (finite graph):**
if `u ~ v` in `G` with `J s(u, v) = 1` and `0 < β`, then
`⟨σ_u σ_v⟩^+_G - ⟨σ_u σ_v⟩^0_G ≤ (1 / β) · P^{+, 0}_G(∃ w, 0 < H w ∧ u ↔_G w)`. -/
theorem mixedCurrent_adj_twoPoint_sub_le {β : ℝ} (hβ : 0 < β) {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {H : V → ℝ} (hH : ∀ v, 0 ≤ H v) {u v : V}
    (hadj : G.Adj u v) (hJuv : J s(u, v) = 1) :
    expectationJ (withGhost G) β (vertexGhostCoupling J H) (({u, v} : Finset V).map someEmb) -
        expectationJ G β J ({u, v} : Finset V) ≤
      (1 / β) * mixedGraphEventProb G hβ.le hJ hH
        {ω | ∃ w : V, 0 < H w ∧ (FK.openSub G ω).Reachable u w} := by
  have huv : u ≠ v := hadj.ne
  set E : Set (ConfigSpace (Sym2 V)) :=
    {ω | ∃ w : V, 0 < H w ∧ (FK.openSub G ω).Reachable u w}
  rw [mixedCurrent_twoPoint_sub_eq_disconn G hβ.le hJ hH huv,
    mixedGraphEventProb_eq_tsum G hβ.le hJ hH E]
  set Zprod := currentSum (withGhost G) β (vertexGhostCoupling J H) ∅ * currentSum G β J ∅
  have hZpos : 0 < Zprod :=
    mul_pos (currentSum_empty_pos _ _ _) (currentSum_empty_pos _ _ _)
  rw [← mul_div_assoc, one_div_mul_eq_div, div_div, div_le_div_iff₀ hZpos (mul_pos hβ hZpos)]
  rw [show (∑' g : V → ℕ, if Even (oddGhost g).card then
          ghostWeight β H g *
            sourcePairDisconnSum G β J (oddGhost g ∆ ({u, v} : Finset V)) ∅ u v
        else 0) * (β * Zprod) =
      (β * ∑' g : V → ℕ, if Even (oddGhost g).card then
          ghostWeight β H g *
            sourcePairDisconnSum G β J (oddGhost g ∆ ({u, v} : Finset V)) ∅ u v
        else 0) * Zprod by ring]
  refine mul_le_mul_of_nonneg_right ?_ hZpos.le
  rw [← tsum_mul_left]
  have hWprod :=
    (summable_weight_ofEdgeFun G β J hβ.le hJ).mul_of_nonneg
      (summable_weight_ofEdgeFun G β J hβ.le hJ)
      (fun _ => weight_nonneg G β J hβ.le hJ _) (fun _ => weight_nonneg G β J hβ.le hJ _)
  let Wtot : ℝ := ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
      weight G β J (ofEdgeFun G pq.1) * weight G β J (ofEdgeFun G pq.2)
  have hWtot_nn : 0 ≤ Wtot :=
    tsum_nonneg fun pq => mul_nonneg (weight_nonneg G β J hβ.le hJ _)
      (weight_nonneg G β J hβ.le hJ _)
  have hsumm_lhs : Summable (fun g : V → ℕ =>
      β * if Even (oddGhost g).card then
          ghostWeight β H g *
            sourcePairDisconnSum G β J (oddGhost g ∆ ({u, v} : Finset V)) ∅ u v
        else 0) := by
    refine Summable.mul_left β ?_
    refine Summable.of_nonneg_of_le
      (fun g => by
        split
        · exact mul_nonneg (ghostWeight_nonneg hβ.le hH g)
            (tsum_nonneg fun _ => ite_mul_ite_nonneg (weight_nonneg G β J hβ.le hJ _)
              (weight_nonneg G β J hβ.le hJ _))
        · exact le_rfl)
      (fun g => by
        split
        · refine mul_le_mul_of_nonneg_left ?_ (ghostWeight_nonneg hβ.le hH g)
          refine Summable.tsum_le_tsum
            (fun _ => ite_mul_ite_le (weight_nonneg G β J hβ.le hJ _)
              (weight_nonneg G β J hβ.le hJ _))
            (Summable.of_nonneg_of_le
              (fun _ => ite_mul_ite_nonneg (weight_nonneg G β J hβ.le hJ _)
                (weight_nonneg G β J hβ.le hJ _))
              (fun _ => ite_mul_ite_le (weight_nonneg G β J hβ.le hJ _)
                (weight_nonneg G β J hβ.le hJ _))
              hWprod)
            hWprod
        · exact mul_nonneg (ghostWeight_nonneg hβ.le hH g) hWtot_nn)
      ((summable_ghostWeight hβ.le hH).mul_right Wtot)
  refine hsumm_lhs.tsum_le_tsum (fun g => ?_) (Summable.of_nonneg_of_le
      (fun g => by
        split
        · exact mul_nonneg (ghostWeight_nonneg hβ.le hH g)
            (tsum_nonneg fun _ => ite_mul_ite_nonneg (weight_nonneg G β J hβ.le hJ _)
              (weight_nonneg G β J hβ.le hJ _))
        · exact le_rfl)
      (fun g => by
        split
        · refine mul_le_mul_of_nonneg_left ?_ (ghostWeight_nonneg hβ.le hH g)
          refine Summable.tsum_le_tsum
            (fun _ => ite_mul_ite_le (weight_nonneg G β J hβ.le hJ _)
              (weight_nonneg G β J hβ.le hJ _))
            (Summable.of_nonneg_of_le
              (fun _ => ite_mul_ite_nonneg (weight_nonneg G β J hβ.le hJ _)
                (weight_nonneg G β J hβ.le hJ _))
              (fun _ => ite_mul_ite_le (weight_nonneg G β J hβ.le hJ _)
                (weight_nonneg G β J hβ.le hJ _))
              hWprod)
            hWprod
        · exact mul_nonneg (ghostWeight_nonneg hβ.le hH g) hWtot_nn)
      ((summable_ghostWeight hβ.le hH).mul_right Wtot))
  by_cases hg : Even (oddGhost g).card
  · simp only [hg, ↓reduceIte]
    by_cases hgw : ghostWeight β H g = 0
    · rw [hgw, zero_mul, mul_zero, zero_mul]
    · have hgw_pos : 0 < ghostWeight β H g :=
        lt_of_le_of_ne (ghostWeight_nonneg hβ.le hH g) (Ne.symm hgw)
      rw [← mul_assoc, mul_comm β (ghostWeight β H g), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (fixedGhost_disconn_le_exit G hβ hJ hH hadj hJuv g hgw E fun _ h => h) hgw_pos.le
  · simp [hg]

end FiniteGraphMixedSwitching

/-! ## C. Infinite-volume mixed-current non-percolation and critical NN correlation equality -/

section LatticeCriticalEquality

variable {d : ℕ}

lemma boxConnEvent_mem_measurableCylinders (d n : ℕ) (x y : boxVerts d n) :
    boxConnEvent d n x y ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool) := by
  classical
  rw [mem_measurableCylinders]
  let F : Finset (Sym2 (Site d)) :=
    (Finset.univ : Finset (Sym2 (boxVerts d n))).image (edgeIncl d n)
  let S : Set (↥F → Bool) :=
    {τ | (fun eb : Sym2 (boxVerts d n) =>
      τ ⟨edgeIncl d n eb, Finset.mem_image_of_mem _ (Finset.mem_univ eb)⟩) ∈
        FK.connEvent (boxGraph d n) x y}
  refine ⟨F, S, MeasurableSet.of_discrete, ?_⟩
  ext ω
  simp only [boxConnEvent, Set.mem_preimage, cylinder, S, Set.mem_ofPred_eq]
  rfl

lemma boxBdryConnEvent_mem_measurableCylinders (d n : ℕ) :
    boxBdryConnEvent d n ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool) := by
  classical
  rw [mem_measurableCylinders]
  let F : Finset (Sym2 (Site d)) :=
    (Finset.univ : Finset (Sym2 (boxVerts d n))).image (edgeIncl d n)
  let S : Set (↥F → Bool) :=
    {τ | ConnToBdry (boxGraph d n) (boxBoundary d n)
      (fun eb => τ ⟨edgeIncl d n eb, Finset.mem_image_of_mem _ (Finset.mem_univ eb)⟩)
      (IsingFK.boxOrigin d n)}
  refine ⟨F, S, MeasurableSet.of_discrete, ?_⟩
  ext ω
  simp only [boxBdryConnEvent, Set.mem_preimage, cylinder, S, Set.mem_ofPred_eq]
  rfl

lemma shift_preimage_measurableCylinders (g : Multiplicative (Site d))
    {C : Set (ConfigSpace (Sym2 (Site d)))}
    (hC : C ∈ measurableCylinders (fun _ : Sym2 (Site d) => Bool)) :
    (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' C ∈
      measurableCylinders (fun _ : Sym2 (Site d) => Bool) := by
  classical
  rw [mem_measurableCylinders] at hC ⊢
  obtain ⟨F, S, _, rfl⟩ := hC
  let F' := F.image (fun e => g⁻¹ • e)
  let S' : Set (↥F' → Bool) :=
    {τ | (fun e : ↥F => τ ⟨g⁻¹ • e.1, Finset.mem_image_of_mem _ e.2⟩) ∈ S}
  refine ⟨F', S', MeasurableSet.of_discrete, ?_⟩
  ext ω
  simp only [Set.mem_preimage, cylinder, S', Set.mem_ofPred_eq]
  rfl

private lemma weight_unitEdgeCoupling_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (m : Current V) :
    weight G β (unitEdgeCoupling G) m = weight G β (fun _ => 1) m := by
  unfold weight
  refine Finset.prod_congr rfl fun e he => ?_
  rw [unitEdgeCoupling_edgeFinset G he]

private lemma currentTracePMF_unitEdgeCoupling_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ} (hβ : 0 ≤ β) :
    currentTracePMF G hβ (unitEdgeCoupling_nonneg G) =
      currentTracePMF G hβ (fun _ => zero_le_one) := by
  ext τ
  unfold currentTracePMF
  rw [PMF.ofFintype_apply, PMF.ofFintype_apply]
  congr 1
  unfold currentTraceProb currentSum
  simp_rw [weight_unitEdgeCoupling_eq_one]

private lemma expectationJ_unitEdgeCoupling_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (A : Finset V) :
    expectationJ G β (unitEdgeCoupling G) A = expectationJ G β (fun _ => 1) A := by
  have hboltz : ∀ s : ConfigSpace V,
      boltzmannJ G β (unitEdgeCoupling G) s = boltzmannJ G β (fun _ => 1) s := fun s => by
    unfold boltzmannJ
    congr 1; congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [unitEdgeCoupling_edgeFinset G he]
  unfold expectationJ partitionJ
  simp_rw [hboltz]

/-- Transport a graph event from `graphS d (boxFinset d n)` to `mixedCurrentTraceMeasure d n hβ`. -/
lemma mixedCurrentTraceMeasure_real_eq_mixedGraphEventProb (d n : ℕ) {β : ℝ} (hβ : 0 < β)
    (E : Set (ConfigSpace (Sym2 (Site d)))) (hE : MeasurableSet E) :
    (mixedCurrentTraceMeasure d n hβ : Measure _).real E =
      mixedGraphEventProb (graphS d (boxFinset d n)) hβ.le
        (unitEdgeCoupling_nonneg (graphS d (boxFinset d n)))
        (plusBoundaryField_nonneg (boxFinset d n))
        (liftBoxFinsetTrace d n ⁻¹' E) := by
  classical
  set G := graphS d (boxFinset d n)
  let μ₁ := (currentTracePMF (withGhost G) hβ.le (plusGhostCoupling_nonneg d n)).toMeasure
  let μ₂ := (currentTracePMF G hβ.le (fun _ => zero_le_one)).toMeasure
  let fMix : ConfigSpace (Sym2 (Option {v : Site d // v ∈ boxFinset d n})) ×
      ConfigSpace (Sym2 {v : Site d // v ∈ boxFinset d n}) →
      ConfigSpace (Sym2 {v : Site d // v ∈ boxFinset d n}) :=
    fun p e => p.1 (Sym2.map some e) || p.2 e
  have hcomp : orConfig ∘ Prod.map (liftPlusTrace d n) (liftBoxFinsetTrace d n) =
      liftBoxFinsetTrace d n ∘ fMix := by
    funext ⟨τ₁, τ₂⟩ e
    simp only [Function.comp_apply, Prod.map_apply, orConfig, liftPlusTrace, fMix]
    unfold liftBoxFinsetTrace
    by_cases hex : ∃ eb : Sym2 {v : Site d // v ∈ boxFinset d n},
        eb ∈ (graphS d (boxFinset d n)).edgeFinset ∧ boxFinsetEdgeIncl d n eb = e
    · rw [dite_eq_left hex, dite_eq_left hex, dite_eq_left hex]
    · rw [dite_eq_right hex, dite_eq_right hex, dite_eq_right hex, Bool.or_false]
  have hpmf : currentTracePMF G hβ.le (unitEdgeCoupling_nonneg G) =
      currentTracePMF G hβ.le (fun _ => zero_le_one) :=
    currentTracePMF_unitEdgeCoupling_eq_one G hβ.le
  unfold mixedGraphEventProb
  rw [hpmf]
  change (((μ₁.map (liftPlusTrace d n)).prod
      (μ₂.map (liftBoxFinsetTrace d n))).map orConfig).real E =
    ((μ₁.prod μ₂).map fMix).real (liftBoxFinsetTrace d n ⁻¹' E)
  rw [Measure.real, Measure.real,
    Measure.map_prod_map _ _ (measurable_liftPlusTrace d n) (measurable_liftBoxFinsetTrace d n),
    Measure.map_map measurable_orConfig
      ((measurable_liftPlusTrace d n).prodMap (measurable_liftBoxFinsetTrace d n)),
    hcomp, ← Measure.map_map (measurable_liftBoxFinsetTrace d n) Measurable.of_discrete,
    Measure.map_apply (measurable_liftBoxFinsetTrace d n) hE]

/-- **Finite-volume mixed-current connectivity identity on `box d n`:**
`P^{+, free}_{Λ_n}(x ↔_{Λ_n} y) = ⟨σ_x σ_y⟩^+_{Λ_n} · ⟨σ_x σ_y⟩^{free}_{Λ_n}`. -/
theorem mixedCurrentTraceMeasure_boxConnEvent_eq_prod (d n : ℕ) {β : ℝ} (hβ : 0 < β)
    {x y : Site d} (hxy : x ≠ y) (hx : x ∈ box d n) (hy : y ∈ box d n) :
    (mixedCurrentTraceMeasure d n hβ : Measure _).real
        (boxConnEvent d n ⟨x, hx⟩ ⟨y, hy⟩) =
      (∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(plusMeasure d n β 0 : Measure _)) *
      (∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(freeMeasure d n β 0 : Measure _)) := by
  classical
  set G := graphS d (boxFinset d n)
  let u : {v : Site d // v ∈ boxFinset d n} := ⟨x, mem_boxFinset.mpr hx⟩
  let v : {v : Site d // v ∈ boxFinset d n} := ⟨y, mem_boxFinset.mpr hy⟩
  have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
  rw [mixedCurrentTraceMeasure_real_eq_mixedGraphEventProb d n hβ _
    (measurableSet_boxConnEvent d n ⟨x, hx⟩ ⟨y, hy⟩)]
  have hpre : liftBoxFinsetTrace d n ⁻¹' boxConnEvent d n ⟨x, hx⟩ ⟨y, hy⟩ =
      FK.connEvent G u v := by
    ext τ
    simp only [Set.mem_preimage, boxConnEvent, FK.connEvent, Set.mem_ofPred_eq]
    let eV := boxFinsetVertsEquiv d n
    have hiso : ∀ a b, (FK.openSub G τ).Adj a b ↔
        (FK.openSub (boxGraph d n) (boxRestrict d n (liftBoxFinsetTrace d n τ))).Adj
          (eV a) (eV b) := by
      intro a b
      simp only [FK.openSub_adj, boxRestrict, boxGraph, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨hadj, hopen⟩
        refine ⟨hadj, ?_⟩
        have heb : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        have hincl : edgeIncl d n s(eV a, eV b) = boxFinsetEdgeIncl d n s(a, b) := rfl
        rw [hincl, liftBoxFinsetTrace_of_mem d n τ heb]
        exact hopen
      · rintro ⟨hadj, hopen⟩
        refine ⟨hadj, ?_⟩
        have heb : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        have hincl : edgeIncl d n s(eV a, eV b) = boxFinsetEdgeIncl d n s(a, b) := rfl
        rw [hincl, liftBoxFinsetTrace_of_mem d n τ heb] at hopen
        exact hopen
    constructor
    · intro hreach
      let f : FK.openSub (boxGraph d n) (boxRestrict d n (liftBoxFinsetTrace d n τ)) →g
          FK.openSub G τ :=
        { toFun := eV.symm
          map_rel' := fun {a b} hab => by
            have h1 := hiso (eV.symm a) (eV.symm b)
            simp only [Equiv.apply_symm_apply] at h1
            exact h1.mpr hab }
      exact hreach.map f
    · intro hreach
      let f : FK.openSub G τ →g
          FK.openSub (boxGraph d n) (boxRestrict d n (liftBoxFinsetTrace d n τ)) :=
        { toFun := eV
          map_rel' := fun {a b} hab => (hiso a b).mp hab }
      exact hreach.map f
  rw [hpre, mixedCurrent_conn_prob_eq_prod_twoPoint G hβ.le (unitEdgeCoupling_nonneg G)
    (plusBoundaryField_nonneg (boxFinset d n)) huv]
  have hImg : (({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).image Subtype.val) = {x, y} := by
    ext z; simp [u, v]
  have hEven : Even ({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).card := by
    rw [Finset.card_pair huv]; exact ⟨1, rfl⟩
  have hplus := expectationJ_plusGhost_eq_integral_plusMeasure d n β {u, v} hEven
  have hfree := expectationJ_graphS_eq_integral_freeMeasure d n β {u, v}
  rw [hImg] at hplus hfree
  rw [expectationJ_unitEdgeCoupling_eq_one]
  change expectationJ (withGhost G) β (plusGhostCoupling d n) (({u, v} : Finset _).map someEmb) *
      expectationJ G β (fun _ => 1) {u, v} = _
  rw [hplus, hfree]

/-- **Infinite-volume mixed-current two-point domination:** for every `β > 0` and `x ≠ y`,
`P^{+, free}_β(x ↔ y) ≤ ⟨σ_x σ_y⟩^{free}_β`. -/
theorem mixedCurrentTraceLaw_twoPoint_le_freeTwoPoint (d : ℕ) {β : ℝ} (hβ : 0 < β)
    {x y : Site d} (hxy : x ≠ y) :
    infiniteTwoPointReal (mixedCurrentTraceLaw d hβ : Measure _) x y ≤
      freeTwoPoint d β x y := by
  classical
  obtain ⟨N₀, hN₀⟩ := finite_subset_box ({x, y} : Set (Site d)) (Set.toFinite _)
  have hxN : ∀ M ≥ N₀, x ∈ box d M := fun M hM => box_mono d hM (hN₀ (by simp))
  have hyN : ∀ M ≥ N₀, y ∈ box d M := fun M hM => box_mono d hM (hN₀ (by simp))
  -- Step 1: for every `M ≥ N₀`, `μ_mix(x ↔_{Λ_M} y) ≤ freeTwoPoint d β x y`
  have hbox_le : ∀ M (hM : N₀ ≤ M),
      (mixedCurrentTraceLaw d hβ : Measure _).real
        (boxConnEvent d M ⟨x, hxN M hM⟩ ⟨y, hyN M hM⟩) ≤ freeTwoPoint d β x y := by
    intro M hM
    have hlim_L := mixedCurrentTraceMeasure_tendsto_cylinder d hβ
      (boxConnEvent_mem_measurableCylinders d M ⟨x, hxN M hM⟩ ⟨y, hyN M hM⟩)
    have hlim_R : Tendsto (fun n =>
        ∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(freeMeasure d n β 0 : Measure _))
        atTop (𝓝 (freeTwoPoint d β x y)) :=
      freeMeasure_spinProd_tendsto hβ.le {x, y}
    refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    have hsub : boxConnEvent d M ⟨x, hxN M hM⟩ ⟨y, hyN M hM⟩ ⊆
        boxConnEvent d n ⟨x, hxN n (hM.trans hn)⟩ ⟨y, hyN n (hM.trans hn)⟩ := by
      intro ω hreach
      let f : FK.openSub (boxGraph d M) (boxRestrict d M ω) →g
          FK.openSub (boxGraph d n) (boxRestrict d n ω) :=
        { toFun := fun z => ⟨z.1, box_mono d hn z.2⟩
          map_rel' := fun {a b} ⟨hab, hopen⟩ => ⟨hab, hopen⟩ }
      exact hreach.map f
    have hle1 : (mixedCurrentTraceMeasure d n hβ : Measure _).real
        (boxConnEvent d M ⟨x, hxN M hM⟩ ⟨y, hyN M hM⟩) ≤
        (mixedCurrentTraceMeasure d n hβ : Measure _).real
          (boxConnEvent d n ⟨x, hxN n (hM.trans hn)⟩ ⟨y, hyN n (hM.trans hn)⟩) :=
      measureReal_mono hsub
    rw [mixedCurrentTraceMeasure_boxConnEvent_eq_prod d n hβ hxy] at hle1
    have hplus_le1 :
        (∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(plusMeasure d n β 0 : Measure _)) ≤ 1 := by
      have h1 : ∀ σ : ConfigSpace (Site d), spinProd ({x, y} : Finset (Site d)) σ ≤ 1 := fun σ => by
        have habs : |spinProd ({x, y} : Finset (Site d)) σ| = 1 := by
          unfold spinProd; rw [Finset.abs_prod]
          refine Finset.prod_eq_one fun z _ => by unfold spin; cases σ z <;> norm_num
        exact (le_abs_self _).trans habs.le
      have hint : Integrable (spinProd ({x, y} : Finset (Site d)))
          (plusMeasure d n β 0 : Measure _) :=
        (continuous_spinProd ({x, y} : Finset (Site d))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        ∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(plusMeasure d n β 0 : Measure _)
            ≤ ∫ _σ, (1 : ℝ) ∂(plusMeasure d n β 0 : Measure (ConfigSpace (Site d))) :=
              integral_mono hint (integrable_const _) h1
        _ = 1 := by
              rw [integral_const (μ := (plusMeasure d n β 0 : Measure (ConfigSpace (Site d)))),
                probReal_univ, smul_eq_mul, mul_one]
    have hfree_nn :
        0 ≤ ∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(freeMeasure d n β 0 : Measure _) := by
      let u : {v : Site d // v ∈ boxFinset d n} := ⟨x, mem_boxFinset.mpr (hxN n (hM.trans hn))⟩
      let v : {v : Site d // v ∈ boxFinset d n} := ⟨y, mem_boxFinset.mpr (hyN n (hM.trans hn))⟩
      have hImg :
          (({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).image Subtype.val) = {x, y} := by
        ext z; simp [u, v]
      rw [← hImg, ← expectationJ_graphS_eq_integral_freeMeasure, current_representation]
      refine div_nonneg (tsum_nonneg fun m => ?_) (currentSum_empty_pos _ _ _).le
      split
      · exact weight_nonneg _ β _ hβ.le (fun _ => zero_le_one) _
      · exact le_rfl
    exact hle1.trans (mul_le_of_le_one_left hfree_nn hplus_le1)
  -- Step 2: monotone convergence along `M = N₀ + k → ∞`
  let Aseq : ℕ → Set (ConfigSpace (Sym2 (Site d))) := fun k =>
    boxConnEvent d (N₀ + k) ⟨x, hxN (N₀ + k) (Nat.le_add_right N₀ k)⟩
      ⟨y, hyN (N₀ + k) (Nat.le_add_right N₀ k)⟩
  have hmono : Monotone Aseq := fun a b hab ω hreach => by
    let f : FK.openSub (boxGraph d (N₀ + a)) (boxRestrict d (N₀ + a) ω) →g
        FK.openSub (boxGraph d (N₀ + b)) (boxRestrict d (N₀ + b) ω) :=
      { toFun := fun z => ⟨z.1, box_mono d (Nat.add_le_add_left hab N₀) z.2⟩
        map_rel' := fun {p q} ⟨hpq, hopen⟩ => ⟨hpq, hopen⟩ }
    exact hreach.map f
  have hunion : (⋃ k : ℕ, Aseq k) = {ω | StatMech.Lattice.Connected d ω x y} := by
    ext ω
    simp only [Set.mem_iUnion, Aseq, boxConnEvent, FK.connEvent,
      Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hreach⟩
      let f : FK.openSub (boxGraph d (N₀ + k)) (boxRestrict d (N₀ + k) ω) →g openSubgraph d ω :=
        { toFun := Subtype.val
          map_rel' := fun {a b} ⟨hab, hopen⟩ => ⟨hab, hopen⟩ }
      exact hreach.map f
    · intro hreach
      obtain ⟨w⟩ := hreach
      obtain ⟨M, hM⟩ := finite_subset_box (w.support.toFinset : Set (Site d))
        w.support.toFinset.finite_toSet
      refine ⟨M, ?_⟩
      have hsupp_box : ∀ z ∈ w.support, z ∈ box d (N₀ + M) := fun z hz =>
        box_mono d (Nat.le_add_left M N₀) (hM (List.mem_toFinset.mpr hz))
      -- Lift walk `w` into `FK.openSub (boxGraph d (N₀ + M)) (boxRestrict d (N₀ + M) ω)`
      suffices ∀ {a b : Site d} (p : (openSubgraph d ω).Walk a b)
          (hp : ∀ z ∈ p.support, z ∈ box d (N₀ + M))
          (ha : a ∈ box d (N₀ + M)) (hb : b ∈ box d (N₀ + M)),
          (FK.openSub (boxGraph d (N₀ + M)) (boxRestrict d (N₀ + M) ω)).Reachable
            ⟨a, ha⟩ ⟨b, hb⟩ from
        this w hsupp_box (hxN (N₀ + M) (Nat.le_add_right N₀ M))
          (hyN (N₀ + M) (Nat.le_add_right N₀ M))
      intro a b p
      induction p with
      | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab p ih =>
        intro hp ha hc
        have hb : b ∈ box d (N₀ + M) := hp b (by simp [SimpleGraph.Walk.support_cons])
        have hstep : (FK.openSub (boxGraph d (N₀ + M)) (boxRestrict d (N₀ + M) ω)).Adj
            ⟨a, ha⟩ ⟨b, hb⟩ := ⟨hab.1, hab.2⟩
        exact hstep.reachable.trans
          (ih (fun z hz => hp z (by simp [SimpleGraph.Walk.support_cons, hz])) hb hc)
  have htend := tendsto_measure_iUnion_atTop (μ := (mixedCurrentTraceLaw d hβ : Measure _)) hmono
  rw [hunion] at htend
  have htend_r : Tendsto (fun k => (mixedCurrentTraceLaw d hβ : Measure _).real (Aseq k)) atTop
      (𝓝 (infiniteTwoPointReal (mixedCurrentTraceLaw d hβ : Measure _) x y)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
  exact le_of_tendsto htend_r
    (Eventually.of_forall fun k => hbox_le (N₀ + k) (Nat.le_add_right N₀ k))

/-- **No percolation of the critical mixed random-current trace law (`d ≥ 3`):**
`θ_mix(β_c(d)) = 0`. -/
theorem mixedCurrentTraceLaw_percolation_eq_zero_at_betaC (hd : 2 < d) :
    (mixedCurrentTraceLaw d (ising_betaC_pos_of_two_le (by omega : 2 ≤ d)) : Measure _).real
      (percolationEvent d) = 0 := by
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  set μ : Measure (ConfigSpace (Sym2 (Site d))) := (mixedCurrentTraceLaw d hβ).toMeasure
  let i0 : Fin d := ⟨0, by omega⟩
  let xSeq : ℕ → Site d := fun r => Pi.single i0 (-(r : ℤ))
  have hshift_cluster : ∀ r : ℕ,
      clusterInfiniteEvent d (xSeq r) =
        (shift (Multiplicative.ofAdd (-xSeq r)) :
          ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' percolationEvent d := by
    intro r
    ext ω
    simp only [clusterInfiniteEvent, Set.mem_preimage, percolationEvent, Set.mem_ofPred_eq]
    let g := Multiplicative.ofAdd (-xSeq r)
    have hcl : cluster d (shift g ω) (Percolation.origin d) =
        (fun z : Site d => g • z) '' cluster d ω (xSeq r) := by
      ext z
      simp only [Set.mem_image, mem_cluster]
      have hiso : ∀ a b : Site d,
          (openSubgraph d (shift g ω)).Adj a b ↔ (openSubgraph d ω).Adj (g⁻¹ • a) (g⁻¹ • b) := by
        intro a b
        simp only [openSubgraph]
        constructor
        · rintro ⟨hadj, hopen⟩
          exact ⟨(smul_mem_hypercubicLattice_edgeSet g⁻¹ s(a, b)).mpr hadj, hopen⟩
        · rintro ⟨hadj, hopen⟩
          exact ⟨(smul_mem_hypercubicLattice_edgeSet g⁻¹ s(a, b)).mp hadj, hopen⟩
      have h0 : g⁻¹ • Percolation.origin d = xSeq r := by
        funext i
        rw [StatMech.Percolation.smul_site_apply]
        change Multiplicative.toAdd (Multiplicative.ofAdd (-xSeq r))⁻¹ i + (0 : ℤ) = xSeq r i
        rw [← ofAdd_neg, toAdd_ofAdd]; simp
      constructor
      · intro hreach
        refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
        rw [← h0]
        let f : openSubgraph d (shift g ω) →g openSubgraph d ω :=
          { toFun := fun a => g⁻¹ • a
            map_rel' := fun {a b} hab => (hiso a b).mp hab }
        exact hreach.map f
      · rintro ⟨w, hw, rfl⟩
        have h0' : Percolation.origin d = g • xSeq r := by rw [← h0, smul_inv_smul]
        rw [h0']
        let f : openSubgraph d ω →g openSubgraph d (shift g ω) :=
          { toFun := fun a => g • a
            map_rel' := fun {a b} hab => (hiso (g • a) (g • b)).mpr (by simpa using hab) }
        exact hw.map f
    rw [hcl]
    exact ⟨fun h => h.image ((MulAction.injective g).injOn),
      fun h hfin => h (hfin.image _)⟩
  have hneg_inj : Function.Injective (fun r : ℕ => -xSeq r) := fun a b h => by
    have h0 := congrFun h i0
    simp only [Pi.neg_apply, xSeq, Pi.single_eq_same, neg_neg, Nat.cast_inj] at h0
    exact h0
  have hneg_cofin : Tendsto (fun r : ℕ => -xSeq r) atTop cofinite :=
    hneg_inj.tendsto_cofinite.comp Nat.cofinite_eq_atTop.symm.le
  have hmeas_perc : MeasurableSet (percolationEvent d) := by
    rw [← iInter_crossingEvent_eq_percolationEvent]
    exact MeasurableSet.iInter fun n => Percolation.measurableSet_crossingEvent n
  have hlim_L : Tendsto (fun r : ℕ =>
      μ.real (percolationEvent d ∩ (shift (Multiplicative.ofAdd (-xSeq r)) :
        ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹' percolationEvent d))
      atTop (𝓝 (μ.real (percolationEvent d) * μ.real (percolationEvent d))) :=
    (mixedCurrentTraceLaw_strongMixing_at_betaC hd hmeas_perc hmeas_perc).comp hneg_cofin
  have hlim_R : Tendsto (fun r : ℕ =>
      freeTwoPoint d (Ising.betaC d) (Percolation.origin d) (xSeq r)) atTop (𝓝 0) :=
    freeTwoPoint_axis_tendsto_zero_at_betaC hd i0
  have hsq_le : μ.real (percolationEvent d) * μ.real (percolationEvent d) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hne : Percolation.origin d ≠ xSeq r := fun h => by
      have h0 := congrFun h i0
      simp [xSeq, Percolation.origin] at h0
      omega
    have h1 := infinite_cluster_inter_le_twoPoint μ
      (mixedCurrentTraceLaw_atLeastTwoInfinite_eq_zero_at_betaC hd) (Percolation.origin d) (xSeq r)
    rw [hshift_cluster r] at h1
    exact h1.trans (mixedCurrentTraceLaw_twoPoint_le_freeTwoPoint d hβ hne)
  have hnn : 0 ≤ μ.real (percolationEvent d) := measureReal_nonneg
  nlinarith

/-- If `w ∈ boxFinset d n` has `0 < plusBoundaryField (boxFinset d n) w`, then some coordinate of
`w` has absolute value `n`. -/
lemma exists_coord_natAbs_eq_of_plusBoundaryField_pos {n : ℕ}
    {w : {v : Site d // v ∈ boxFinset d n}} (hw : 0 < plusBoundaryField (boxFinset d n) w) :
    ∃ i : Fin d, (w.1 i).natAbs = n := by
  classical
  unfold plusBoundaryField at hw
  have hne : ((plusBoundaryEdges (boxFinset d n)).filter fun e => w.1 ∈ e).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hw)
  obtain ⟨e, he⟩ := hne
  obtain ⟨heP, hwe⟩ := Finset.mem_filter.mp he
  obtain ⟨heT, heNotIn⟩ := Finset.mem_filter.mp heP
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp heT
  have hadj : (hypercubicLattice d).Adj a b := (Finset.mem_filter.mp hab).2.1
  have hw_eq : w.1 = a ∨ w.1 = b := Sym2.mem_iff.mp hwe
  -- Pick the endpoint `z ∉ boxFinset d n` adjacent to `w.1`
  have hex_out : ∃ z : Site d, (hypercubicLattice d).Adj w.1 z ∧ z ∉ box d n := by
    rcases hw_eq with hwa | hwb
    · have hb : b ∉ box d n := by
        intro hb
        apply heNotIn
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hwa ▸ w.2
        · exact mem_boxFinset.mpr hb
      exact ⟨b, hwa ▸ hadj, hb⟩
    · have ha : a ∉ box d n := by
        intro ha
        apply heNotIn
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact mem_boxFinset.mpr ha
        · exact hwb ▸ w.2
      exact ⟨a, hwb ▸ hadj.symm, ha⟩
  obtain ⟨z, hadj_wz, hz_out⟩ := hex_out
  have hz_gt : ∃ i : Fin d, n < (z i).natAbs := by
    by_contra h
    push Not at h
    exact hz_out h
  obtain ⟨i, hi⟩ := hz_gt
  have hwi_le : (w.1 i).natAbs ≤ n := (mem_boxFinset.mp w.2) i
  have hdiff_le1 : (w.1 i - z i).natAbs ≤ 1 := by
    rw [hypercubicLattice_adj] at hadj_wz
    calc
      (w.1 i - z i).natAbs ≤ ∑ j : Fin d, (w.1 j - z j).natAbs :=
        Finset.single_le_sum (f := fun j => (w.1 j - z j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = 1 := hadj_wz
  have htri : (z i).natAbs ≤ (w.1 i).natAbs + (w.1 i - z i).natAbs := by
    calc
      (z i).natAbs = (w.1 i - (w.1 i - z i)).natAbs := by congr 1; ring
      _ ≤ (w.1 i).natAbs + (w.1 i - z i).natAbs := Int.natAbs_sub_le _ _
  exact ⟨i, by omega⟩

/-- **Critical nearest-neighbor correlation equality (`d ≥ 3`):**
at `β_c(d)`, the infinite-volume `+`-boundary and free-boundary nearest-neighbor two-point
correlations coincide on every edge of `ℤ^d`. -/
theorem plusState_nn_twoPoint_eq_freeState_at_betaC (hd : 2 < d)
    {x y : Site d} (hxy : (hypercubicLattice d).Adj x y) :
    (∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(plusState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))) =
      ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) := by
  classical
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  have hne : x ≠ y := hxy.ne
  obtain ⟨M₀, hM₀⟩ := finite_subset_box ({x, y} : Set (Site d)) (Set.toFinite _)
  have hxM : ∀ n ≥ M₀, x ∈ box d n := fun n hn => box_mono d hn (hM₀ (by simp))
  have hyM : ∀ n ≥ M₀, y ∈ box d n := fun n hn => box_mono d hn (hM₀ (by simp))
  -- Lower bound: `freeState ≤ plusState`
  have hle :
      (∫ σ, spinProd ({x, y} : Finset (Site d)) σ
          ∂(freeState d (Ising.betaC d) 0 : Measure _)) ≤
      ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(plusState d (Ising.betaC d) 0 : Measure _) := by
    refine le_of_tendsto_of_tendsto
      (freeMeasure_spinProd_tendsto hβ.le {x, y})
      (plusMeasure_spinProd_tendsto hβ.le {x, y}) ?_
    filter_upwards [eventually_ge_atTop M₀] with n hn
    let u : {v : Site d // v ∈ boxFinset d n} := ⟨x, mem_boxFinset.mpr (hxM n hn)⟩
    let v : {v : Site d // v ∈ boxFinset d n} := ⟨y, mem_boxFinset.mpr (hyM n hn)⟩
    have huv : u ≠ v := fun h => hne (congrArg Subtype.val h)
    have hImg :
        (({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).image Subtype.val) = {x, y} := by
      ext z; simp [u, v]
    have hEven : Even ({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).card := by
      rw [Finset.card_pair huv]; exact ⟨1, rfl⟩
    have h1 := mixedCurrent_twoPoint_le (graphS d (boxFinset d n)) hβ.le
      (unitEdgeCoupling_nonneg (graphS d (boxFinset d n)))
      (plusBoundaryField_nonneg (boxFinset d n)) huv
    have hp := expectationJ_plusGhost_eq_integral_plusMeasure d n (Ising.betaC d) {u, v} hEven
    have hf := expectationJ_graphS_eq_integral_freeMeasure d n (Ising.betaC d) {u, v}
    rw [hImg] at hp hf
    rw [expectationJ_unitEdgeCoupling_eq_one] at h1
    change expectationJ (graphS d (boxFinset d n)) (Ising.betaC d) (fun _ => 1) {u, v} ≤
      expectationJ (withGhost (graphS d (boxFinset d n))) (Ising.betaC d) (plusGhostCoupling d n)
        (({u, v} : Finset _).map someEmb) at h1
    rwa [hp, hf] at h1
  -- Upper bound: for `R ≥ 1`, `plusState - freeState ≤ (1 / β_c) · μ_mix(boxBdryConnEvent d R)`
  have hgap_R : ∀ R : ℕ, 1 ≤ R →
      (∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(plusState d (Ising.betaC d) 0 : Measure _)) -
      (∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(freeState d (Ising.betaC d) 0 : Measure _)) ≤
      (1 / Ising.betaC d) *
        (mixedCurrentTraceLaw d hβ : Measure _).real (boxBdryConnEvent d R) := by
    intro R hR
    let gShift : Multiplicative (Site d) := Multiplicative.ofAdd (-x)
    have hTI := mixedCurrentTraceLaw_isTranslationInvariant_at_betaC hd
    have hshift_eq : (mixedCurrentTraceLaw d hβ : Measure _).real
        ((shift gShift : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹'
          boxBdryConnEvent d R) =
        (mixedCurrentTraceLaw d hβ : Measure _).real (boxBdryConnEvent d R) :=
      fmc_real_preimage_shift hTI gShift
        (MeasurableSet.of_mem_measurableCylinders (boxBdryConnEvent_mem_measurableCylinders d R))
    rw [← hshift_eq]
    have hlim_L := (plusMeasure_spinProd_tendsto (d := d) hβ.le {x, y}).sub
      (freeMeasure_spinProd_tendsto (d := d) hβ.le {x, y})
    have hlim_R := (mixedCurrentTraceMeasure_tendsto_cylinder d hβ
      (shift_preimage_measurableCylinders gShift
        (boxBdryConnEvent_mem_measurableCylinders d R))).const_mul (1 / Ising.betaC d)
    refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
    filter_upwards [eventually_ge_atTop (M₀ + R + 1)] with n hn
    have hx_n : x ∈ box d n := hxM n (by omega)
    have hy_n : y ∈ box d n := hyM n (by omega)
    let u : {v : Site d // v ∈ boxFinset d n} := ⟨x, mem_boxFinset.mpr hx_n⟩
    let v : {v : Site d // v ∈ boxFinset d n} := ⟨y, mem_boxFinset.mpr hy_n⟩
    have huv : u ≠ v := fun h => hne (congrArg Subtype.val h)
    have hadj_uv : (graphS d (boxFinset d n)).Adj u v := hxy
    have hImg :
        (({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).image Subtype.val) = {x, y} := by
      ext z; simp [u, v]
    have hEven : Even ({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).card := by
      rw [Finset.card_pair huv]; exact ⟨1, rfl⟩
    have hJuv : unitEdgeCoupling (graphS d (boxFinset d n)) s(u, v) = 1 :=
      unitEdgeCoupling_edgeFinset (graphS d (boxFinset d n))
        (SimpleGraph.mem_edgeFinset.mpr hadj_uv)
    have h1 := mixedCurrent_adj_twoPoint_sub_le (graphS d (boxFinset d n)) hβ
      (unitEdgeCoupling_nonneg (graphS d (boxFinset d n)))
      (plusBoundaryField_nonneg (boxFinset d n)) hadj_uv hJuv
    have hp := expectationJ_plusGhost_eq_integral_plusMeasure d n (Ising.betaC d) {u, v} hEven
    have hf := expectationJ_graphS_eq_integral_freeMeasure d n (Ising.betaC d) {u, v}
    rw [hImg] at hp hf
    rw [expectationJ_unitEdgeCoupling_eq_one] at h1
    change expectationJ (withGhost (graphS d (boxFinset d n))) (Ising.betaC d)
        (plusGhostCoupling d n) (({u, v} : Finset _).map someEmb) -
      expectationJ (graphS d (boxFinset d n)) (Ising.betaC d) (fun _ => 1) {u, v} ≤ _ at h1
    rw [hp, hf] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- Compare the graph boundary-exit event with `shift gShift ⁻¹' boxBdryConnEvent d R`
    rw [mixedCurrentTraceMeasure_real_eq_mixedGraphEventProb d n hβ _
      ((MeasurableSet.of_mem_measurableCylinders
        (boxBdryConnEvent_mem_measurableCylinders d R)).preimage (measurable_shift gShift))]
    refine measureReal_mono ?_
    intro τ ⟨w, hwpos, hwreach⟩
    simp only [Set.mem_preimage, boxBdryConnEvent, Set.mem_ofPred_eq]
    obtain ⟨i, hi⟩ := exists_coord_natAbs_eq_of_plusBoundaryField_pos hwpos
    -- In `shift gShift (liftBoxFinsetTrace d n τ)`, `origin d` reaches `gShift • w.1 = w.1 - x`
    have hshift_reach : (openSubgraph d (shift gShift (liftBoxFinsetTrace d n τ))).Reachable
        (Percolation.origin d) (gShift • w.1) := by
      have h0 : gShift • u.1 = Percolation.origin d := by
        funext j
        rw [StatMech.Percolation.smul_site_apply]
        change (-x) j + x j = 0
        simp
      rw [← h0]
      let f : FK.openSub (graphS d (boxFinset d n)) τ →g
          openSubgraph d (shift gShift (liftBoxFinsetTrace d n τ)) :=
        { toFun := fun z => gShift • z.1
          map_rel' := fun {a b} ⟨hab, hopen⟩ => by
            refine ⟨(smul_mem_hypercubicLattice_edgeSet gShift s(a.1, b.1)).mpr hab, ?_⟩
            rw [shift_apply, smul_sym2_mk, inv_smul_smul, inv_smul_smul]
            have heb : s(a, b) ∈ (graphS d (boxFinset d n)).edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr hab
            change liftBoxFinsetTrace d n τ (boxFinsetEdgeIncl d n s(a, b)) = true
            rwa [liftBoxFinsetTrace_of_mem d n τ heb] }
      exact hwreach.map f
    have hout : gShift • w.1 ∉ box d R := by
      intro hin
      have hleR : ((gShift • w.1) i).natAbs ≤ R := hin i
      have hxM0 : (x i).natAbs ≤ M₀ := (hM₀ (by simp)) i
      have hge : (gShift • w.1) i = w.1 i - x i := by
        rw [StatMech.Percolation.smul_site_apply]
        change (-x) i + w.1 i = w.1 i - x i
        simp [sub_eq_add_neg, add_comm]
      have htri : (w.1 i).natAbs ≤ ((gShift • w.1) i).natAbs + (x i).natAbs := by
        have h1 : w.1 i = (gShift • w.1) i + x i := by linarith
        rw [h1]; exact Int.natAbs_add_le _ _
      omega
    exact boxBdryConn_of_crossing R hR _ hout hshift_reach
  -- Send `R → ∞` using `mixedCurrentTraceLaw_percolation_eq_zero_at_betaC hd`
  have hlim_bdry : Tendsto (fun R : ℕ =>
      (1 / Ising.betaC d) *
        (mixedCurrentTraceLaw d hβ : Measure _).real (boxBdryConnEvent d R))
      atTop (𝓝 0) := by
    have h0 := (boxBdryConnEvent_real_tendsto_percolation (d := d)
      (mixedCurrentTraceLaw d hβ : Measure _)).const_mul (1 / Ising.betaC d)
    rwa [mixedCurrentTraceLaw_percolation_eq_zero_at_betaC hd, mul_zero] at h0
  have hgap_le0 :
      (∫ σ, spinProd ({x, y} : Finset (Site d)) σ ∂(plusState d (Ising.betaC d) 0 : Measure _)) -
      (∫ σ, spinProd ({x, y} : Finset (Site d)) σ
          ∂(freeState d (Ising.betaC d) 0 : Measure _)) ≤ 0 :=
    ge_of_tendsto hlim_bdry (by filter_upwards [eventually_ge_atTop 1] with R hR; exact hgap_R R hR)
  linarith

end LatticeCriticalEquality

end Criticality
end Ising
end StatMech
