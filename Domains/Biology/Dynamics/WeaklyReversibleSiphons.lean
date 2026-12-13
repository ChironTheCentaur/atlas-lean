/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SiphonPersistence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid

/-!
# Siphons of weakly reversible networks and boundary limit points

A **siphon** (a *semilocking set* in Anderson's terminology) is a nonempty set `Z` of species
that meets the reactant complex of every reaction whose product complex it meets. Say that a
complex `y` *meets* `Z` if some species of `Z` occurs in `y`.

For a weakly reversible network, meeting a siphon is constant along every reaction in both
directions, hence constant on each linkage class: a siphon of a weakly reversible network meets
either every complex of a linkage class or none of them. Conversely, any nonempty set of species
with this linkage-class property is a siphon (for any network). If the network has a single
linkage class, a siphon that meets one complex therefore meets all of them.

Dynamically: along a bounded nonnegative solution of `ẋ = Γ R(x)` the set of vanishing
coordinates of an `ω`-limit point is a siphon whenever it is nonempty, for rates that are
continuous on the nonnegative orthant, vanish when a reactant is absent and are positive when
all reactants are present. For a weakly reversible network with a single linkage class and a
positive initial state, that siphon meets every complex, so **every reaction rate vanishes at an
`ω`-limit point on the boundary**: such a point is a boundary equilibrium. This is the first step
of Anderson's proof of the global attractor conjecture in the single-linkage-class case. Mass
action with positive rate constants is an instance (`massActionRate`), and conservative networks
have bounded solutions.

## Main results

* `IsSiphon.meets_iff_of_reachable`: for a weakly reversible network, complexes in the same
  linkage class meet a siphon together;
* `IsSiphon.linkageClass_closed`: each linkage class meets a siphon in all or none of its
  complexes;
* `isSiphon_iff_linkageClass_closed`: for weakly reversible networks this characterizes siphons;
* `isSiphon_zeroSet_of_mapClusterPt`: the zero set of a boundary `ω`-limit point is a siphon;
* `rate_eq_zero_of_mapClusterPt`, `field_eq_zero_of_mapClusterPt`: single linkage class and
  weak reversibility force all rates, hence the field, to vanish at boundary `ω`-limit points;
* `massActionField_eq_zero_of_mapClusterPt`: the mass-action specialization.

## References

* David F. Anderson, *A proof of the global attractor conjecture in the single linkage class
  case*, SIAM J. Appl. Math. 71 (2011), 1487–1508 (semilocking sets; the boundary `ω`-limit
  points of a weakly reversible single-linkage-class system are equilibria at which every
  monomial vanishes).
* David Angeli, Patrick De Leenheer, and Eduardo D. Sontag,
  *A Petri net approach to the study of persistence in chemical reaction networks*, Mathematical
  Biosciences 210 (2007), 598–618 (siphons; zero sets of `ω`-limit points are siphons).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.WeaklyReversibleSiphons

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
open Filter Topology Set

variable {S ρ : Type*}

/-! ### Siphons and linkage classes -/

/-- The complex `y` meets the set `Z` of species: some species of `Z` occurs in `y`. -/
def MeetsComplex (Z : Finset S) (y : S → ℕ) : Prop :=
  ∃ i ∈ Z, 0 < y i

variable {N : ReactionNetwork S ρ} {Z : Finset S}

/-- **Siphon step.** A siphon that meets the product of a reaction meets its reactant. -/
theorem IsSiphon.meets_src_of_meets_prod (hZ : IsSiphon N Z) (r : ρ)
    (h : MeetsComplex Z (N.prod r)) : MeetsComplex Z (N.src r) :=
  (isSiphon_iff_reaction_closed.mp hZ).2 r h

/-- **Forward siphon step under weak reversibility.** A siphon of a weakly reversible network
that meets the reactant of a reaction meets its product: the product reaches the reactant along
a directed path, and meeting the siphon propagates backwards along every reaction. -/
theorem IsSiphon.meets_prod_of_meets_src (hZ : IsSiphon N Z) (hWR : N.IsWeaklyReversible)
    (r : ρ) (h : MeetsComplex Z (N.src r)) : MeetsComplex Z (N.prod r) :=
  N.prop_of_reaches (p := MeetsComplex Z) (hWR r) (fun q => IsSiphon.meets_src_of_meets_prod hZ q) h

/-- **Meeting a siphon is invariant along each edge of the linkage graph** of a weakly
reversible network. -/
theorem IsSiphon.meets_iff_of_adj (hZ : IsSiphon N Z) (hWR : N.IsWeaklyReversible)
    {c c' : N.complexes} (h : N.linkageGraph.Adj c c') :
    MeetsComplex Z (c : S → ℕ) ↔ MeetsComplex Z (c' : S → ℕ) := by
  simp only [ReactionNetwork.linkageGraph, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨-, ⟨r, hs, hp⟩ | ⟨r, hs, hp⟩⟩
  · rw [← hs, ← hp]
    exact ⟨IsSiphon.meets_prod_of_meets_src hZ hWR r, IsSiphon.meets_src_of_meets_prod hZ r⟩
  · rw [← hs, ← hp]
    exact ⟨IsSiphon.meets_src_of_meets_prod hZ r, IsSiphon.meets_prod_of_meets_src hZ hWR r⟩

/-- **Linkage classes meet a siphon together.** For a weakly reversible network, two complexes
joined in the linkage graph either both meet a siphon or both miss it. -/
theorem IsSiphon.meets_iff_of_reachable (hZ : IsSiphon N Z) (hWR : N.IsWeaklyReversible)
    {c c' : N.complexes} (h : N.linkageGraph.Reachable c c') :
    MeetsComplex Z (c : S → ℕ) ↔ MeetsComplex Z (c' : S → ℕ) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hadj ih => exact ih.trans (IsSiphon.meets_iff_of_adj hZ hWR hadj)

/-- **Linkage-class form.** For a weakly reversible network, complexes in the same linkage class
(connected component of the linkage graph) meet a siphon together. -/
theorem IsSiphon.meets_iff_of_connectedComponentMk_eq (hZ : IsSiphon N Z)
    (hWR : N.IsWeaklyReversible) {c c' : N.complexes}
    (h : N.linkageGraph.connectedComponentMk c = N.linkageGraph.connectedComponentMk c') :
    MeetsComplex Z (c : S → ℕ) ↔ MeetsComplex Z (c' : S → ℕ) :=
  IsSiphon.meets_iff_of_reachable hZ hWR (SimpleGraph.ConnectedComponent.exact h)

/-- **Siphons of weakly reversible networks are linkage-class closed.** Each linkage class `θ`
meets a siphon in all of its complexes or in none of them. -/
theorem IsSiphon.linkageClass_closed (hZ : IsSiphon N Z) (hWR : N.IsWeaklyReversible)
    (θ : N.linkageGraph.ConnectedComponent) :
    (∀ c ∈ θ.supp, MeetsComplex Z (c : S → ℕ)) ∨ ∀ c ∈ θ.supp, ¬ MeetsComplex Z (c : S → ℕ) := by
  by_cases hex : ∃ c ∈ θ.supp, MeetsComplex Z (c : S → ℕ)
  · obtain ⟨c, hc, hmeet⟩ := hex
    refine Or.inl fun c' hc' => (IsSiphon.meets_iff_of_connectedComponentMk_eq hZ hWR ?_).mp hmeet
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hc hc'
    exact hc.trans hc'.symm
  · push Not at hex
    exact Or.inr hex

/-- The reactant and product complexes of a reaction lie in the same linkage class. -/
theorem connectedComponentMk_src_eq_prod (N : ReactionNetwork S ρ) (r : ρ) :
    N.linkageGraph.connectedComponentMk ⟨N.src r, Or.inl ⟨r, rfl⟩⟩ =
      N.linkageGraph.connectedComponentMk ⟨N.prod r, Or.inr ⟨r, rfl⟩⟩ := by
  by_cases h : N.src r = N.prod r
  · have he : (⟨N.src r, Or.inl ⟨r, rfl⟩⟩ : N.complexes) = ⟨N.prod r, Or.inr ⟨r, rfl⟩⟩ :=
      Subtype.ext h
    rw [he]
  · apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    simp only [ReactionNetwork.linkageGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun he => h (congrArg Subtype.val he), Or.inl ⟨r, rfl, rfl⟩⟩

/-- **Linkage-class closed sets are siphons** (no weak reversibility needed). A nonempty set of
species that meets either all or none of the complexes of each linkage class is a siphon. -/
theorem isSiphon_of_linkageClass_closed (hne : Z.Nonempty)
    (h : ∀ c c' : N.complexes,
      N.linkageGraph.connectedComponentMk c = N.linkageGraph.connectedComponentMk c' →
        (MeetsComplex Z (c : S → ℕ) ↔ MeetsComplex Z (c' : S → ℕ))) :
    IsSiphon N Z :=
  isSiphon_iff_reaction_closed.mpr
    ⟨hne, fun r hr => (h _ _ (connectedComponentMk_src_eq_prod N r)).mpr hr⟩

/-- **Siphons of a weakly reversible network** are exactly the nonempty linkage-class closed
sets of species. -/
theorem isSiphon_iff_linkageClass_closed (hWR : N.IsWeaklyReversible) :
    IsSiphon N Z ↔ Z.Nonempty ∧ ∀ c c' : N.complexes,
      N.linkageGraph.connectedComponentMk c = N.linkageGraph.connectedComponentMk c' →
        (MeetsComplex Z (c : S → ℕ) ↔ MeetsComplex Z (c' : S → ℕ)) :=
  ⟨fun hZ => ⟨(isSiphon_iff_reaction_closed.mp hZ).1,
      fun _ _ h => IsSiphon.meets_iff_of_connectedComponentMk_eq hZ hWR h⟩,
    fun ⟨hne, h⟩ => isSiphon_of_linkageClass_closed hne h⟩

/-- **Single linkage class.** If the linkage graph of a weakly reversible network is
preconnected, a siphon that meets one complex meets every complex. -/
theorem IsSiphon.meets_of_preconnected (hZ : IsSiphon N Z) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) {c₀ : N.complexes} (h₀ : MeetsComplex Z (c₀ : S → ℕ))
    (c : N.complexes) : MeetsComplex Z (c : S → ℕ) :=
  (IsSiphon.meets_iff_of_reachable hZ hWR (hconn c₀ c)).mp h₀

/-- **Single linkage class, reactant form.** A siphon of a weakly reversible network with a
single linkage class that meets one complex meets the reactant of every reaction. -/
theorem IsSiphon.meets_src_of_preconnected (hZ : IsSiphon N Z) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) {c₀ : N.complexes} (h₀ : MeetsComplex Z (c₀ : S → ℕ))
    (r : ρ) : MeetsComplex Z (N.src r) :=
  IsSiphon.meets_of_preconnected hZ hWR hconn h₀ ⟨N.src r, Or.inl ⟨r, rfl⟩⟩

/-! ### Rates gated by reactants -/

variable (N)

/-- Reaction rates `R : ℝ^S → ℝ^ρ` gated by their reactants on the closed nonnegative orthant
`𝒪₊ = Set.Ici 0`: each `R_r` is continuous at every point of `𝒪₊`, vanishes on `𝒪₊` when a
reactant concentration is zero and is positive on `𝒪₊` when all reactant concentrations are
positive. Admissible rates (`IsAdmissibleRate`) and mass action with positive rate constants
(`massActionRate`) are examples. -/
structure IsGatedRate (R : (S → ℝ) → ρ → ℝ) : Prop where
  continuousAt : ∀ r, ∀ x ∈ Ici (0 : S → ℝ), ContinuousAt (fun z => R z r) x
  zero_of_reactant_zero : ∀ r, ∀ x ∈ Ici (0 : S → ℝ), (∃ j, 0 < N.src r j ∧ x j = 0) →
    R x r = 0
  pos_of_reactants_pos : ∀ r, ∀ x ∈ Ici (0 : S → ℝ), (∀ j, 0 < N.src r j → 0 < x j) →
    0 < R x r

variable {N}

/-- **Admissible rates are gated by their reactants.** -/
theorem _root_.WantedExt.Biology.Biophysics.SiphonPersistenceWanted.IsAdmissibleRate.isGatedRate
    [Fintype S] [DecidableEq S] {R : (S → ℝ) → ρ → ℝ} (hR : IsAdmissibleRate N R) :
    IsGatedRate N R := by
  obtain ⟨U, _, hU, hA⟩ := hR.analytic
  exact ⟨fun r x hx => (hA r x (hU hx)).continuousAt, hR.zero_of_reactant_zero,
    hR.pos_of_reactants_pos⟩

variable (N)

/-- Mass-action rates with rate constants `k`: `R_r(x) = k_r ∏_{s : S} x_s ^ (src r s)`. -/
noncomputable def massActionRate [Fintype S] (k : ρ → ℝ) (x : S → ℝ) (r : ρ) : ℝ :=
  k r * ∏ s, x s ^ N.src r s

/-- **Mass action is gated by reactants** for positive rate constants. -/
theorem massActionRate_isGatedRate [Fintype S] {k : ρ → ℝ} (hk : ∀ r, 0 < k r) :
    IsGatedRate N (massActionRate N k) where
  continuousAt r x _ := by
    exact continuousAt_const.mul
      (continuous_finsetProd _ fun s _ => (continuous_apply s).pow _).continuousAt
  zero_of_reactant_zero r x _ := by
    rintro ⟨j, hj, hx⟩
    rw [massActionRate, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hx]; exact zero_pow hj.ne'),
      mul_zero]
  pos_of_reactants_pos r x _ hpos := by
    refine mul_pos (hk r) (Finset.prod_pos fun j _ => ?_)
    by_cases hj : 0 < N.src r j
    · exact pow_pos (hpos j hj) _
    · rw [Nat.eq_zero_of_not_pos hj, pow_zero]
      exact one_pos

/-- **The mass-action field.** With mass-action rates, the reaction field `Γ R(x)` is the
mass-action vector field of the network. -/
theorem field_massActionRate [Fintype S] [Fintype ρ] (k : ρ → ℝ) :
    field N (massActionRate N k) = N.massActionField k := by
  funext x j
  rw [field_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [stoich, massActionRate]
  ring

/-! ### Boundary `ω`-limit points -/

private theorem wr_continuousAt_field [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsGatedRate N R) {x : S → ℝ} (hx : x ∈ Ici 0) :
    ContinuousAt (field N R) x := by
  have hr (r : ρ) : ContinuousAt (fun z => R z r) x := hR.continuousAt r x hx
  apply continuousAt_pi.2
  intro j
  simp only [field]
  fun_prop

private theorem wr_weighted_sum_eq [Fintype S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} {x₀ : S → ℝ} {φ : ℝ → S → ℝ} (hφ : IsSolution N R x₀ φ)
    {c : S → ℝ} (hc : ∀ r, ∑ j, c j * stoich N j r = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j, c j * φ t j = ∑ j, c j * x₀ j := by
  have hzero (x : S → ℝ) : ∑ j, c j * field N R x j = 0 := by
    calc
      ∑ j, c j * field N R x j = ∑ j, ∑ r, (c j * stoich N j r) * R x r := by
        simp only [field, Finset.mul_sum, mul_assoc]
      _ = ∑ r, ∑ j, (c j * stoich N j r) * R x r := Finset.sum_comm
      _ = 0 := by simp [← Finset.sum_mul, hc]
  have hder (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => ∑ j, c j * φ v j) 0 (Ici 0) u := by
    exact (HasDerivWithinAt.fun_sum fun j _ =>
      ((hasDerivWithinAt_pi.mp (hφ.2 u hu).2) j).const_mul (c j)).congr_deriv (hzero (φ u))
  have hcont : ContinuousOn (fun u => ∑ j, c j * φ u j) (Ici 0) :=
    fun u hu => (hder u hu).continuousWithinAt
  rw [← hφ.1]
  exact constant_of_has_deriv_right_zero (hcont.mono Icc_subset_Ici_self)
    (fun u hu => (hder u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩

private theorem wr_field_nonpos_of_cluster [Fintype S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} {x₀ y : S → ℝ} {φ : ℝ → S → ℝ} (hφ : IsSolution N R x₀ φ)
    (hy : MapClusterPt y atTop φ) {j : S} (hj : y j = 0)
    (hcont : ContinuousAt (field N R) y) {M : ℝ} (hM : 0 < M)
    (hspeed : ∀ t, 0 ≤ t → ‖field N R (φ t)‖ ≤ M) : field N R y j ≤ 0 := by
  by_contra! hp
  let a := field N R y j / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hlocal : {z | a < field N R z j} ∈ 𝓝 y :=
    continuousAt_const.eventually_lt ((continuous_apply j).continuousAt.comp hcont)
      (by dsimp [a]; linarith)
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhds_iff.mp hlocal
  let δ := (ε / 2) / M
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδM : M * δ = ε / 2 := by
    dsimp [δ]
    rw [mul_comm, div_mul_cancel₀ _ hM.ne']
  have hsmall : ∀ᶠ z in 𝓝 y, z j < a * δ :=
    (continuous_apply j).continuousAt.eventually_lt continuousAt_const
      (by rw [hj]; exact mul_pos ha hδ)
  have hclose : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball y (ε / 2) ∧ z j < a * δ :=
    Filter.Eventually.and (Metric.ball_mem_nhds y (half_pos hε)) hsmall
  obtain ⟨t, ⟨hty, htj⟩, ht⟩ :=
    ((hy.frequently hclose).and_eventually (eventually_ge_atTop δ)).exists
  have hbounded (s : ℝ) (hs : s ∈ Icc (t - δ) t) : dist (φ s) y < ε := by
    have hs₀ : 0 ≤ s := by linarith [hs.1]
    have ht₀ : 0 ≤ t := hδ.le.trans ht
    have hst : dist (φ s) (φ t) ≤ M * (t - s) := by
      rw [dist_comm, dist_eq_norm]
      have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hφ.2 u hu).2) hspeed hs₀ ht₀
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)] using h
    calc
      dist (φ s) y ≤ dist (φ s) (φ t) + dist (φ t) y := dist_triangle _ _ _
      _ < M * δ + ε / 2 := add_lt_add_of_le_of_lt
        (hst.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM.le)) hty
      _ = ε := by rw [hδM]; ring
  have hder (s : ℝ) (hs : 0 ≤ s) := (hasDerivWithinAt_pi.mp (hφ.2 s hs).2) j
  have hcontRay : ContinuousOn (fun u => φ u j) (Ici 0) :=
    fun u hu => (hder u hu).continuousWithinAt
  have hleft : 0 ≤ t - δ := sub_nonneg.mpr ht
  obtain ⟨s, hs, hSlope⟩ := exists_hasDerivAt_eq_slope (fun u => φ u j)
    (fun u => field N R (φ u) j) (a := t - δ) (b := t) (by linarith)
    (hcontRay.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hleft)))
    (fun u hu => (hder u (hleft.trans hu.1.le)).hasDerivAt (Ici_mem_nhds (hleft.trans_lt hu.1)))
  have hlarge : a < field N R (φ s) j := hnear (hbounded s ⟨hs.1.le, hs.2.le⟩)
  have hinc : a * δ < φ t j - φ (t - δ) j := by
    rw [hSlope, sub_sub_cancel] at hlarge
    exact (lt_div_iff₀ hδ).mp hlarge
  have hstart : 0 ≤ φ (t - δ) j := (hφ.2 (t - δ) (sub_nonneg.mpr ht)).1 j
  linarith

/-- **`ω`-limit points are nonnegative.** -/
theorem mem_Ici_of_mapClusterPt [Fintype ρ] {R : (S → ℝ) → ρ → ℝ} {x₀ y : S → ℝ}
    {φ : ℝ → S → ℝ} (hφ : IsSolution N R x₀ φ) (hy : MapClusterPt y atTop φ) :
    y ∈ Ici (0 : S → ℝ) :=
  isClosed_Ici.mem_of_mapClusterPt hy ((eventually_ge_atTop 0).mono fun t ht => (hφ.2 t ht).1)

/-- **Conservative networks have bounded solutions.** -/
theorem isBounded_image_of_isConservative [Fintype S] [Fintype ρ] {R : (S → ℝ) → ρ → ℝ}
    {x₀ : S → ℝ} {φ : ℝ → S → ℝ} (hcons : IsConservative N) (hφ : IsSolution N R x₀ φ) :
    Bornology.IsBounded (φ '' Ici 0) := by
  obtain ⟨w, hw, hwΓ⟩ := hcons
  let b (i : S) := (∑ k, w k * x₀ k) / w i
  refine (isCompact_Icc (a := (0 : S → ℝ)) (b := b)).isBounded.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(hφ.2 t ht).1, fun i => (le_div_iff₀ (hw i)).mpr ?_⟩
  rw [mul_comm, ← wr_weighted_sum_eq N hφ hwΓ ht]
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hw k).le ((hφ.2 t ht).1 k))
    (Finset.mem_univ i)

/-- **The zero set of a boundary `ω`-limit point is a siphon** (Angeli–De Leenheer–Sontag).
For rates gated by reactants, if `y` is an `ω`-limit point of a bounded nonnegative solution and
some coordinate of `y` vanishes, then the species vanishing at `y` form a siphon. -/
theorem isSiphon_zeroSet_of_mapClusterPt [Fintype S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsGatedRate N R) {x₀ y : S → ℝ} {φ : ℝ → S → ℝ}
    (hφ : IsSolution N R x₀ φ) (hbdd : Bornology.IsBounded (φ '' Ici 0))
    (hy : MapClusterPt y atTop φ) (hne : ∃ j, y j = 0) :
    IsSiphon N (Finset.univ.filter fun i => y i = 0) := by
  have hy₀ : y ∈ Ici (0 : S → ℝ) := mem_Ici_of_mapClusterPt N hφ hy
  have hK : IsCompact (closure (φ '' Ici 0)) := hbdd.isCompact_closure
  have hK₀ : closure (φ '' Ici 0) ⊆ Ici 0 :=
    closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact (hφ.2 t ht).1) isClosed_Ici
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn fun x hx =>
    (wr_continuousAt_field N hR (hK₀ hx)).continuousWithinAt
  have hfield (i : S) (hi : y i = 0) : field N R y i ≤ 0 :=
    wr_field_nonpos_of_cluster N hφ hy hi (wr_continuousAt_field N hR hy₀)
      (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
      (fun t ht => (hM (φ t) (subset_closure ⟨t, ht, rfl⟩)).trans (le_max_left M 1))
  let Z := Finset.univ.filter fun i => y i = 0
  have hmem (i : S) : i ∈ Z ↔ y i = 0 := by simp [Z]
  obtain ⟨j, hjzero⟩ := hne
  apply isSiphon_iff_reaction_closed.mpr
  refine ⟨⟨j, (hmem j).mpr hjzero⟩, ?_⟩
  rintro r ⟨i, hi, hr⟩
  by_contra! hnone
  have hrate : 0 < R y r := hR.pos_of_reactants_pos r y hy₀ fun k hk =>
    lt_of_le_of_ne (hy₀ k) fun h => (not_lt_of_ge (hnone k ((hmem k).mpr h.symm))) hk
  have hterm (q : ρ) : 0 ≤ stoich N i q * R y q := by
    by_cases hreact : 0 < N.src q i
    · rw [hR.zero_of_reactant_zero q y hy₀ ⟨i, hreact, (hmem i).mp hi⟩, mul_zero]
    · have hs : N.src q i = 0 := Nat.eq_zero_of_not_pos hreact
      have hnonneg : 0 ≤ R y q := by
        by_cases he : ∃ k, 0 < N.src q k ∧ y k = 0
        · exact (hR.zero_of_reactant_zero q y hy₀ he).ge
        · exact (hR.pos_of_reactants_pos q y hy₀ fun k hk =>
            lt_of_le_of_ne (hy₀ k) fun h => he ⟨k, hk, h.symm⟩).le
      simpa [stoich, hs] using mul_nonneg (Nat.cast_nonneg (N.prod q i)) hnonneg
  have hs : N.src r i = 0 := Nat.eq_zero_of_le_zero (hnone i hi)
  have hpos : 0 < stoich N i r * R y r := by
    simpa [stoich, hs] using mul_pos (Nat.cast_pos.mpr hr) hrate
  have hle := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => hterm q) (Finset.mem_univ r)
  exact (not_lt_of_ge (hfield i ((hmem i).mp hi))) (hpos.trans_le hle)

/-- **A species absent from every complex keeps its initial concentration**, so it cannot
vanish at an `ω`-limit point of a solution from a positive state. Hence every species vanishing
at such a limit point occurs in some complex. -/
theorem exists_complex_of_mapClusterPt [Finite S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} {x₀ y : S → ℝ} {φ : ℝ → S → ℝ} (hx₀ : ∀ j, 0 < x₀ j)
    (hφ : IsSolution N R x₀ φ) (hy : MapClusterPt y atTop φ) {j : S} (hj : y j = 0) :
    ∃ r, 0 < N.src r j ∨ 0 < N.prod r j := by
  classical
  have := Fintype.ofFinite S
  by_contra! hnone
  have hc (r : ρ) : ∑ i, (if i = j then (1 : ℝ) else 0) * stoich N i r = 0 := by
    simp [stoich, Nat.eq_zero_of_le_zero (hnone r).1, Nat.eq_zero_of_le_zero (hnone r).2]
  have hconst (t : ℝ) (ht : 0 ≤ t) : φ t j = x₀ j := by
    simpa using wr_weighted_sum_eq N hφ hc ht
  have hclosed : IsClosed {x : S → ℝ | x j = x₀ j} :=
    isClosed_eq (continuous_apply j) continuous_const
  have hlim : y j = x₀ j :=
    hclosed.mem_of_mapClusterPt hy ((eventually_ge_atTop 0).mono hconst)
  exact (hx₀ j).ne' (hlim.symm.trans hj)

/-- **Boundary `ω`-limit points of weakly reversible single-linkage-class networks have all
rates zero** (first step of Anderson's proof of the global attractor conjecture in the
single-linkage-class case). For rates gated by reactants, a weakly reversible network whose
linkage graph is preconnected, and a bounded nonnegative solution from a positive state, every
reaction rate vanishes at each `ω`-limit point that has a zero coordinate. -/
theorem rate_eq_zero_of_mapClusterPt [Finite S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsGatedRate N R) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) {x₀ y : S → ℝ} {φ : ℝ → S → ℝ}
    (hx₀ : ∀ j, 0 < x₀ j) (hφ : IsSolution N R x₀ φ) (hbdd : Bornology.IsBounded (φ '' Ici 0))
    (hy : MapClusterPt y atTop φ) (hne : ∃ j, y j = 0) (r : ρ) : R y r = 0 := by
  have := Fintype.ofFinite S
  have hy₀ : y ∈ Ici (0 : S → ℝ) := mem_Ici_of_mapClusterPt N hφ hy
  have hZ := isSiphon_zeroSet_of_mapClusterPt N hR hφ hbdd hy hne
  obtain ⟨j, hj⟩ := hne
  have hjZ : j ∈ Finset.univ.filter fun i => y i = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  obtain ⟨q, hq | hq⟩ := exists_complex_of_mapClusterPt N hx₀ hφ hy hj
  · obtain ⟨i, hi, hsrc⟩ := IsSiphon.meets_src_of_preconnected hZ hWR hconn
      (c₀ := ⟨N.src q, Or.inl ⟨q, rfl⟩⟩) ⟨j, hjZ, hq⟩ r
    exact hR.zero_of_reactant_zero r y hy₀ ⟨i, hsrc, (Finset.mem_filter.mp hi).2⟩
  · obtain ⟨i, hi, hsrc⟩ := IsSiphon.meets_src_of_preconnected hZ hWR hconn
      (c₀ := ⟨N.prod q, Or.inr ⟨q, rfl⟩⟩) ⟨j, hjZ, hq⟩ r
    exact hR.zero_of_reactant_zero r y hy₀ ⟨i, hsrc, (Finset.mem_filter.mp hi).2⟩

/-- **Boundary `ω`-limit points are equilibria.** Under the hypotheses of
`rate_eq_zero_of_mapClusterPt`, the reaction field vanishes at every `ω`-limit point with a
zero coordinate. -/
theorem field_eq_zero_of_mapClusterPt [Finite S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsGatedRate N R) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) {x₀ y : S → ℝ} {φ : ℝ → S → ℝ}
    (hx₀ : ∀ j, 0 < x₀ j) (hφ : IsSolution N R x₀ φ) (hbdd : Bornology.IsBounded (φ '' Ici 0))
    (hy : MapClusterPt y atTop φ) (hne : ∃ j, y j = 0) : field N R y = 0 := by
  funext j
  simp [field_apply, rate_eq_zero_of_mapClusterPt N hR hWR hconn hx₀ hφ hbdd hy hne]

/-- **Mass-action form.** For a weakly reversible mass-action system with a single linkage
class and positive rate constants, at every `ω`-limit point `y` with a zero coordinate of a
bounded nonnegative solution from a positive state, every reactant monomial `∏_s y_s ^ src r s`
vanishes and `y` is an equilibrium of the mass-action field. -/
theorem massActionField_eq_zero_of_mapClusterPt [Fintype S] [Fintype ρ]
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) {x₀ y : S → ℝ} {φ : ℝ → S → ℝ}
    (hx₀ : ∀ j, 0 < x₀ j) (hφ : IsSolution N (massActionRate N k) x₀ φ)
    (hbdd : Bornology.IsBounded (φ '' Ici 0)) (hy : MapClusterPt y atTop φ)
    (hne : ∃ j, y j = 0) :
    (∀ r, ∏ s, y s ^ N.src r s = 0) ∧ N.massActionField k y = 0 := by
  have hR := massActionRate_isGatedRate N hk
  refine ⟨fun r => ?_, ?_⟩
  · have h := rate_eq_zero_of_mapClusterPt N hR hWR hconn hx₀ hφ hbdd hy hne r
    rw [massActionRate] at h
    exact (mul_eq_zero.mp h).resolve_left (hk r).ne'
  · rw [← field_massActionRate]
    exact field_eq_zero_of_mapClusterPt N hR hWR hconn hx₀ hφ hbdd hy hne

end Domains.Biology.Dynamics.WeaklyReversibleSiphons
