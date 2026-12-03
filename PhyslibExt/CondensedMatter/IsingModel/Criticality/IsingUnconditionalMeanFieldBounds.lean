/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.CriticalExponentBounds
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.MixedCurrentSwitching
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.CriticalSimonMass
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR

/-!
# Mean-field bound `γ ≥ 1` for the lattice Ising susceptibility

For the nearest-neighbour Ising model on `ℤ^d`, `d ≥ 2`, the susceptibility
`χ(β) = ∑_x ⟨σ_0σ_x⟩_β` is finite below `β_c`, infinite at `β_c`, and obeys the mean-field
lower bound `χ(β) ≥ 1 / (2d (β_c - β))` once the Lebowitz differential inequality
`dχ/dβ ≤ 2d χ²` is available.

## i. Overview

Section A is real analysis: a positive function with `f' ≤ K f²` on `(a, b)` that is unbounded
to the right of every point satisfies `1 ≤ K (b - s) f(s)` (integrate `(1/f)' ≥ -K`).

Section B is unconditional lattice input for the free-boundary susceptibility
`isingFreeSusc d β = ∑_x ⟨σ_0σ_x⟩^0_β`:
* `imf_freePhysTwoPoint_le_plusCorr`: `⟨σ_0σ_x⟩^0_β ≤ ⟨σ_0σ_x⟩^+_β` (mixed random currents);
* `imf_freePhys_summable`: `χ(β) < ∞` for `0 ≤ β < β_c` (sharpness);
* `imf_freePhys_not_summable_at_betaC`: `χ(β_c) = ∞`, from `φ_{β_c}(S) ≥ 1` for every finite
  `S ∋ 0` (Duminil-Copin–Tassion), applied to a thickened finite set;
* `imf_freeSusc_unbounded`: `χ(β)` is unbounded on every `(s, β_c)`, by left-continuity of the
  free two-point function.

Section C assembles `γ ≥ 1`. The only input not proved here is the named Prop
`IsingFreeSuscLebowitzODE d`: `χ` is differentiable on `(0, β_c)` with `χ' ≤ 2d χ²`. This is the
Lebowitz inequality `⟨σ_0σ_x; σ_uσ_v⟩ ≤ ⟨σ_0σ_u⟩⟨σ_vσ_x⟩ + ⟨σ_0σ_v⟩⟨σ_uσ_x⟩` summed over `x`
and the edges `{u, v}`, together with differentiation under the infinite sum.

## ii. Key results

- `imf_one_le_of_deriv_le_sq` : `f' ≤ K f²` and unbounded near `b` give `1 ≤ K (b - s) f(s)`
- `imf_freePhys_not_summable_at_betaC` : `χ(β_c) = ∞`, unconditional, `d ≥ 2`
- `imf_freeSusc_unbounded` : `χ` blows up as `β ↑ β_c`, unconditional, `d ≥ 2`
- `ising_gamma_ge_one` : `1 / (2d (β_c - β)) ≤ χ(β)` given `IsingFreeSuscLebowitzODE d`
- `ising_gamma_ge_one_plus` : the same bound for the plus-state susceptibility

## iii. Table of contents

- A. Integration of `f' ≤ K f²`
- B. The free susceptibility
- C. The bound `γ ≥ 1`

## iv. References

- J. L. Lebowitz, "GHS and other inequalities", Comm. Math. Phys. 35 (1974) 87–92
- M. Aizenman, C. M. Newman, "Tree graph inequalities and critical behavior in percolation
  models", J. Stat. Phys. 36 (1984) 107–143
- H. Duminil-Copin, V. Tassion, "A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model", Comm. Math. Phys. 343 (2016) 725–745
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Criticality

open StatMech.Lattice StatMech.ConfigSpace StatMech.Percolation
open StatMech.Ising StatMech.Ising.Infrared StatMech.Sharpness StatMech.Ising.Triviality
open StatMech.Sharpness.FieldGhostDict

/-! ## A. Integration of `f' ≤ K f²` -/

/-- If `f > 0` on `(a, b)`, `f' ≤ K f²` there, and `f` is unbounded on `(s, b)` for every
`s ∈ (a, b)`, then `1 ≤ K (b - s) f(s)`, i.e. `f(s) ≥ 1 / (K (b - s))`. -/
theorem imf_one_le_of_deriv_le_sq {f : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hpos : ∀ t ∈ Ioo a b, 0 < f t)
    (hderiv : ∀ t ∈ Ioo a b, ∃ f' : ℝ, HasDerivAt f f' t ∧ f' ≤ K * f t ^ 2)
    (hblow : ∀ s ∈ Ioo a b, ∀ M : ℝ, ∃ t ∈ Ioo s b, M ≤ f t)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    1 ≤ K * (b - s) * f s := by
  set g : ℝ → ℝ := fun t ↦ (f t)⁻¹ + K * t with hg
  have hgd : ∀ t ∈ Ioo a b, ∃ g' : ℝ, HasDerivAt g g' t ∧ 0 ≤ g' := by
    intro t ht
    obtain ⟨f', hf', hle⟩ := hderiv t ht
    have hft := hpos t ht
    refine ⟨-f' / f t ^ 2 + K, (hf'.inv hft.ne').add ((hasDerivAt_id t).const_mul K |>.congr_deriv
      (by ring)), ?_⟩
    have hsq : 0 < f t ^ 2 := by positivity
    have : f' / f t ^ 2 ≤ K := (div_le_iff₀ hsq).mpr hle
    rw [neg_div]
    linarith
  have hmono : MonotoneOn g (Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b) ?_ ?_ ?_
    · intro t ht
      obtain ⟨g', hg', _⟩ := hgd t ht
      exact hg'.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      obtain ⟨g', hg', _⟩ := hgd t ht
      exact hg'.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      obtain ⟨g', hg', hnn⟩ := hgd t ht
      rw [hg'.deriv]
      exact hnn
  have hfs := hpos s hs
  have hbound : ∀ ε > 0, (f s)⁻¹ < K * (b - s) + ε := by
    intro ε hε
    obtain ⟨t, ht, hMt⟩ := hblow s hs (2 / ε)
    have htab : t ∈ Ioo a b := ⟨hs.1.trans ht.1, ht.2⟩
    have hgst := hmono hs htab ht.1.le
    simp only [hg] at hgst
    have hM : 0 < 2 / ε := by positivity
    have hinv : (f t)⁻¹ ≤ ε / 2 := by
      calc (f t)⁻¹ ≤ (2 / ε)⁻¹ := inv_anti₀ hM hMt
        _ = ε / 2 := by rw [inv_div]
    have hKb : K * t ≤ K * b := mul_le_mul_of_nonneg_left ht.2.le hK
    linarith
  have hle : (f s)⁻¹ ≤ K * (b - s) := le_of_forall_pos_lt_add hbound
  have h1 : (f s)⁻¹ * f s = 1 := inv_mul_cancel₀ hfs.ne'
  nlinarith

/-! ## B. The free susceptibility -/

variable {d : ℕ}

/-- The free-boundary susceptibility `χ(β) = ∑_x ⟨σ_0σ_x⟩^0_β` on `ℤ^d` (as a `tsum`; it equals
`0` where the series diverges, so it is only used below `β_c`, where it is summable). -/
noncomputable def isingFreeSusc (d : ℕ) (β : ℝ) : ℝ :=
  ∑' x : Site d, freePhysTwoPoint d β x

/-- The plus-state susceptibility `χ⁺(β) = ∑_x ⟨σ_0σ_x⟩^+_β` on `ℤ^d`. -/
noncomputable def isingPlusSusc (d : ℕ) (β : ℝ) : ℝ :=
  ∑' x : Site d, plusCorr d β (Percolation.origin d) x

private lemma imf_unitEdge_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (A : Finset V) :
    expectationJ G β (unitEdgeCoupling G) A = expectationJ G β (fun _ ↦ 1) A := by
  have hboltz : ∀ s : ConfigSpace V,
      boltzmannJ G β (unitEdgeCoupling G) s = boltzmannJ G β (fun _ ↦ 1) s := fun s ↦ by
    unfold boltzmannJ
    congr 1; congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [unitEdgeCoupling_edgeFinset G he]
  unfold expectationJ partitionJ
  simp_rw [hboltz]

/-- Infinite-volume free correlations are dominated by plus correlations for distinct sites. -/
theorem imf_freeState_pair_le_plusState {β : ℝ} (hβ : 0 ≤ β) {x y : Site d} (hne : x ≠ y) :
    (∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) ≤
      ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(plusState d β 0 : Measure (ConfigSpace (Site d))) := by
  classical
  obtain ⟨M₀, hM₀⟩ := finite_subset_box ({x, y} : Set (Site d)) (Set.toFinite _)
  have hxM : ∀ n ≥ M₀, x ∈ box d n := fun n hn ↦ box_mono d hn (hM₀ (by simp))
  have hyM : ∀ n ≥ M₀, y ∈ box d n := fun n hn ↦ box_mono d hn (hM₀ (by simp))
  refine le_of_tendsto_of_tendsto
    (freeMeasure_spinProd_tendsto hβ {x, y})
    (plusMeasure_spinProd_tendsto hβ {x, y}) ?_
  filter_upwards [eventually_ge_atTop M₀] with n hn
  let u : {v : Site d // v ∈ boxFinset d n} := ⟨x, mem_boxFinset.mpr (hxM n hn)⟩
  let v : {v : Site d // v ∈ boxFinset d n} := ⟨y, mem_boxFinset.mpr (hyM n hn)⟩
  have huv : u ≠ v := fun h ↦ hne (congrArg Subtype.val h)
  have hImg :
      (({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).image Subtype.val) = {x, y} := by
    ext z; simp [u, v]
  have hEven : Even ({u, v} : Finset {v : Site d // v ∈ boxFinset d n}).card := by
    rw [Finset.card_pair huv]; exact ⟨1, rfl⟩
  have h1 := mixedCurrent_twoPoint_le (graphS d (boxFinset d n)) hβ
    (unitEdgeCoupling_nonneg (graphS d (boxFinset d n)))
    (plusBoundaryField_nonneg (boxFinset d n)) huv
  have hp := expectationJ_plusGhost_eq_integral_plusMeasure d n β {u, v} hEven
  have hf := expectationJ_graphS_eq_integral_freeMeasure d n β {u, v}
  rw [hImg] at hp hf
  rw [imf_unitEdge_eq_one] at h1
  change expectationJ (graphS d (boxFinset d n)) β (fun _ ↦ 1) {u, v} ≤
    expectationJ (withGhost (graphS d (boxFinset d n))) β (plusGhostCoupling d n)
      (({u, v} : Finset _).map someEmb) at h1
  rwa [hp, hf] at h1

lemma imf_plusCorr_self {β : ℝ} :
    plusCorr d β (Percolation.origin d) (Percolation.origin d) = 1 := by
  have : IsProbabilityMeasure (plusState d β 0 : Measure (ConfigSpace (Site d))) :=
    (plusState d β 0).2
  unfold plusCorr
  simp_rw [spin_sq]
  simp

/-- `⟨σ_0σ_x⟩^0_β ≤ ⟨σ_0σ_x⟩^+_β` on `ℤ^d` for every `β ≥ 0`. -/
theorem imf_freePhysTwoPoint_le_plusCorr {β : ℝ} (hβ : 0 ≤ β) (x : Site d) :
    freePhysTwoPoint d β x ≤ plusCorr d β (Percolation.origin d) x := by
  classical
  by_cases hx : x = Percolation.origin d
  · subst hx
    rw [imf_plusCorr_self]
    simp [freePhysTwoPoint]
  · have hne : Percolation.origin d ≠ x := fun h ↦ hx h.symm
    have h := imf_freeState_pair_le_plusState (d := d) hβ hne
    have hpair : ∀ σ : ConfigSpace (Site d),
        spinProd ({Percolation.origin d, x} : Finset (Site d)) σ =
          spin σ (Percolation.origin d) * spin σ x := fun σ ↦ by
      simp [spinProd, Finset.prod_pair hne]
    simp_rw [hpair] at h
    simp only [freePhysTwoPoint, hx, ite_false, freeTwoPoint]
    simp_rw [hpair]
    exact h

/-- Below `β_c` the free susceptibility series converges (`d ≥ 2`). -/
theorem imf_freePhys_summable (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d) :
    Summable (freePhysTwoPoint d β) :=
  Summable.of_nonneg_of_le (fun x ↦ freePhysTwoPoint_nonneg hβ x)
    (fun x ↦ imf_freePhysTwoPoint_le_plusCorr hβ x)
    ((ising_sharp_phase_transition hd).2.1 β hβ hlt)

/-- The free susceptibility is at most the plus susceptibility below `β_c` (`d ≥ 2`). -/
theorem imf_freeSusc_le_plusSusc (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d) :
    isingFreeSusc d β ≤ isingPlusSusc d β :=
  Summable.tsum_le_tsum (fun x ↦ imf_freePhysTwoPoint_le_plusCorr hβ x)
    (imf_freePhys_summable hd hβ hlt) ((ising_sharp_phase_transition hd).2.1 β hβ hlt)

/-- `1 ≤ χ(β)` below `β_c` (`d ≥ 2`): the `x = 0` term is `1`. -/
theorem imf_one_le_freeSusc (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d) :
    1 ≤ isingFreeSusc d β := by
  have h := (imf_freePhys_summable hd hβ hlt).le_tsum (Percolation.origin d)
    (fun x _ ↦ freePhysTwoPoint_nonneg hβ x)
  simpa [isingFreeSusc, freePhysTwoPoint] using h

/-- Finite-box free correlations are dominated by the infinite-volume free two-point function, for
any finite `S` containing the origin. -/
theorem imf_corrOriginInner_le_freePhys {β : ℝ} (hβ : 0 ≤ β) (S : Finset (Site d))
    (x : Site d) : corrOriginInner d β S x ≤ freePhysTwoPoint d β x := by
  classical
  unfold corrOriginInner
  split
  · rename_i h0
    split
    · rename_i hx
      have hle := freeCorr_le_freePhysTwoPoint_sub hβ S ⟨Percolation.origin d, h0⟩ ⟨x, hx⟩
      have hsub : x - Percolation.origin d = x := by
        funext i; change x i - 0 = x i; ring
      simpa [hsub] using hle
    · exact freePhysTwoPoint_nonneg hβ x
  · exact freePhysTwoPoint_nonneg hβ x

/-- `φ_{β_c}(S) ≥ 1` for every finite `S ∋ 0` (`d ≥ 2`). -/
theorem imf_phiIsing_ge_one_at_betaC (hd : 2 ≤ d) (S : Finset (Site d))
    (hS : Percolation.origin d ∈ S) : 1 ≤ phiIsing d (Ising.betaC d) S := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd]
  exact phiIsing_ge_one_at_isingFK_betaC hd S hS

/-- The boundary sum of a set `S` that contains every lattice neighbour of `F` only sees sites
outside `F`: `∑_{(x,y) ∈ ∂S} f(x) ≤ 2d ∑_{x ∈ S \ F} f(x)` for `f ≥ 0`. -/
theorem imf_boundary_sum_le (f : Site d → ℝ) (hf : ∀ x, 0 ≤ f x) (F S : Finset (Site d))
    (hFS : ∀ x ∈ F, ∀ i : Fin d, ∀ b : Bool, coordShift x i (stepSign b) ∈ S) :
    ∑ e ∈ boundaryEdges d S, f e.1 ≤ (2 * d) * ∑ x ∈ S \ F, f x := by
  classical
  unfold boundaryEdges
  set T := (S ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool)).filter
      (fun t ↦ coordShift t.1 t.2.1 (stepSign t.2.2) ∉ S) with hT
  have himg : ∑ e ∈ T.image (fun t ↦ (t.1, coordShift t.1 t.2.1 (stepSign t.2.2))), f e.1 ≤
      ∑ t ∈ T, f t.1 :=
    Finset.sum_image_le_of_nonneg (fun u _ ↦ hf u.1)
  have hsub : T ⊆ (S \ F) ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool) := by
    intro t ht
    rw [hT, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨htS, _⟩, hout⟩ := ht
    refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨htS, fun hF ↦ hout (hFS _ hF _ _)⟩, ?_⟩
    simp
  have hmono : ∑ t ∈ T, f t.1 ≤
      ∑ t ∈ (S \ F) ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool), f t.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ ↦ hf t.1)
  have hprod : ∑ t ∈ (S \ F) ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool),
      f t.1 = (2 * d) * ∑ x ∈ S \ F, f x := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Finset.card_univ, Fintype.card_fin]
    ring_nf
    simp
  linarith

/-- **`χ(β_c) = ∞` (`d ≥ 2`, unconditional):** the critical free two-point function is not
summable. If it were, a finite set `F ∋ 0` would carry all but `1 / (2d + 1)` of the sum; the set
`S` of `F` and its neighbours then has `φ_{β_c}(S) ≤ 2d / (2d + 1) < 1`, contradicting
`φ_{β_c}(S) ≥ 1`. -/
theorem imf_freePhys_not_summable_at_betaC (hd : 2 ≤ d) :
    ¬ Summable (freePhysTwoPoint d (Ising.betaC d)) := by
  classical
  intro hs
  have hβc := ising_betaC_pos_of_two_le hd
  have hnn : ∀ x, 0 ≤ freePhysTwoPoint d (Ising.betaC d) x :=
    fun x ↦ freePhysTwoPoint_nonneg hβc.le x
  have hdpos : (0 : ℝ) < 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set δ : ℝ := 1 / (2 * d + 1) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp hs δ hδpos
  set F' := insert (Percolation.origin d) F with hF'
  set S := F' ∪ (F' ×ˢ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset Bool)).image
      (fun t ↦ coordShift t.1 t.2.1 (stepSign t.2.2)) with hS
  have h0S : Percolation.origin d ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hFS : ∀ x ∈ F', ∀ i : Fin d, ∀ b : Bool, coordShift x i (stepSign b) ∈ S := by
    intro x hx i b
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i, b), ?_, rfl⟩)
    simp [hx]
  have hdisj : Disjoint (S \ F') F :=
    Finset.disjoint_left.mpr fun x hx hxF ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem hxF)
  have htail : ∑ x ∈ S \ F', freePhysTwoPoint d (Ising.betaC d) x < δ := by
    have := hF (S \ F') hdisj
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ ↦ hnn x)] at this
  have hbd := imf_boundary_sum_le _ hnn F' S hFS
  have hphi : phiIsing d (Ising.betaC d) S < 1 := by
    unfold phiIsing
    have hcorr : ∑ e ∈ boundaryEdges d S, corrOriginInner d (Ising.betaC d) S e.1 ≤
        ∑ e ∈ boundaryEdges d S, freePhysTwoPoint d (Ising.betaC d) e.1 :=
      Finset.sum_le_sum fun e _ ↦ imf_corrOriginInner_le_freePhys hβc.le S e.1
    have hsum_nn : 0 ≤ ∑ e ∈ boundaryEdges d S, corrOriginInner d (Ising.betaC d) S e.1 :=
      Finset.sum_nonneg fun e _ ↦ corrOriginInner_nonneg d hβc.le S e.1
    have htanh : Real.tanh (Ising.betaC d) ≤ 1 := (Real.tanh_lt_one _).le
    have htanh0 : 0 ≤ Real.tanh (Ising.betaC d) := Sharpness.tanh_nonneg hβc.le
    have hlt : (2 * d) * δ < 1 := by
      rw [hδ, mul_one_div, div_lt_one (by positivity)]
      linarith
    calc Real.tanh (Ising.betaC d) *
          ∑ e ∈ boundaryEdges d S, corrOriginInner d (Ising.betaC d) S e.1
        ≤ 1 * ∑ e ∈ boundaryEdges d S, corrOriginInner d (Ising.betaC d) S e.1 :=
          mul_le_mul_of_nonneg_right htanh hsum_nn
      _ ≤ (2 * d) * ∑ x ∈ S \ F', freePhysTwoPoint d (Ising.betaC d) x := by linarith
      _ ≤ (2 * d) * δ := mul_le_mul_of_nonneg_left htail.le hdpos.le
      _ < 1 := hlt
  exact absurd (imf_phiIsing_ge_one_at_betaC hd S h0S) (not_le.mpr hphi)

/-- Left-continuity of `β ↦ ⟨σ_0σ_x⟩^0_β` at `β₀ > 0` along `β₀ - 1/(n+1)`. -/
theorem imf_freePhys_tendsto_fromBelow {β₀ : ℝ} (hβ₀ : 0 < β₀) (x : Site d) :
    Tendsto (fun n : ℕ ↦ freePhysTwoPoint d (β₀ - 1 / (n + 1 : ℝ)) x) atTop
      (𝓝 (freePhysTwoPoint d β₀ x)) := by
  by_cases hx : x = Percolation.origin d
  · simp [freePhysTwoPoint, hx]
  · simp only [freePhysTwoPoint, hx, ite_false]
    exact freeTwoPoint_tendsto_fromBelow β₀ hβ₀ _ x

/-- **Blow-up of `χ` at `β_c` (`d ≥ 2`, unconditional):** for every `s < β_c` and every `M`,
some `t ∈ (s, β_c)` has `χ(t) ≥ M`. -/
theorem imf_freeSusc_unbounded (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Ising.betaC d)
    (M : ℝ) : ∃ t ∈ Ioo s (Ising.betaC d), M ≤ isingFreeSusc d t := by
  classical
  have hβc := ising_betaC_pos_of_two_le hd
  obtain ⟨F, hF⟩ : ∃ F : Finset (Site d),
      M < ∑ x ∈ F, freePhysTwoPoint d (Ising.betaC d) x := by
    by_contra hcon
    push Not at hcon
    exact imf_freePhys_not_summable_at_betaC hd
      (summable_of_sum_le (fun x ↦ freePhysTwoPoint_nonneg hβc.le x) hcon)
  set b : ℕ → ℝ := fun n ↦ Ising.betaC d - 1 / (n + 1 : ℝ) with hb
  have hsum : Tendsto (fun n ↦ ∑ x ∈ F, freePhysTwoPoint d (b n) x) atTop
      (𝓝 (∑ x ∈ F, freePhysTwoPoint d (Ising.betaC d) x)) :=
    tendsto_finsetSum _ fun x _ ↦ imf_freePhys_tendsto_fromBelow hβc x
  have hbt : Tendsto b atTop (𝓝 (Ising.betaC d)) := by
    simpa [hb] using (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0)))
  have hev1 : ∀ᶠ n in atTop, M < ∑ x ∈ F, freePhysTwoPoint d (b n) x :=
    (tendsto_order.mp hsum).1 M hF
  have hev2 : ∀ᶠ n in atTop, s < b n := (tendsto_order.mp hbt).1 s hs
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have hblt : b n < Ising.betaC d := by
    simp only [hb]
    have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  have hb0 : 0 ≤ b n := hs0.trans hn2.le
  refine ⟨b n, ⟨hn2, hblt⟩, ?_⟩
  have hle := (imf_freePhys_summable hd hb0 hblt).sum_le_tsum F
    (fun x _ ↦ freePhysTwoPoint_nonneg hb0 x)
  exact hn1.le.trans hle

/-! ## C. The bound `γ ≥ 1` -/

/-- **Named Prop (Lebowitz differential inequality).** The free susceptibility is differentiable on
`(0, β_c)` with `dχ/dβ ≤ 2d χ²`. Literature: Lebowitz's inequality `⟨σ_0σ_x; σ_uσ_v⟩ ≤
⟨σ_0σ_u⟩⟨σ_vσ_x⟩ + ⟨σ_0σ_v⟩⟨σ_uσ_x⟩` (J. L. Lebowitz, Comm. Math. Phys. 35 (1974)), summed over
`x` and the `d |Λ|` edges, gives `χ' ≤ (∑_y J_{0y}) χ² = 2d χ²`; the interchange of `d/dβ` with the
infinite sum is the analytic part. Not proved here. -/
def IsingFreeSuscLebowitzODE (d : ℕ) : Prop :=
  ∀ β ∈ Ioo 0 (Ising.betaC d), ∃ χ' : ℝ,
    HasDerivAt (isingFreeSusc d) χ' β ∧ χ' ≤ (2 * d) * isingFreeSusc d β ^ 2

/-- **Mean-field bound `γ ≥ 1` (`d ≥ 2`)**, product form: `1 ≤ 2d (β_c - β) χ(β)` on `(0, β_c)`.
Uses only the Lebowitz Prop; finiteness, positivity and blow-up of `χ` are proved above. -/
theorem ising_gamma_ge_one_mul (hd : 2 ≤ d) (hL : IsingFreeSuscLebowitzODE d) {β : ℝ}
    (hβ0 : 0 < β) (hβ : β < Ising.betaC d) :
    1 ≤ (2 * d) * (Ising.betaC d - β) * isingFreeSusc d β := by
  refine imf_one_le_of_deriv_le_sq (a := 0) (by positivity) ?_ hL ?_ ⟨hβ0, hβ⟩
  · intro t ht
    exact lt_of_lt_of_le one_pos (imf_one_le_freeSusc hd ht.1.le ht.2)
  · intro s hs M
    exact imf_freeSusc_unbounded hd hs.1.le hs.2 M

/-- **Mean-field bound `γ ≥ 1` (`d ≥ 2`):** `χ(β) ≥ 1 / (2d (β_c - β))` for `0 < β < β_c`. -/
theorem ising_gamma_ge_one (hd : 2 ≤ d) (hL : IsingFreeSuscLebowitzODE d) {β : ℝ}
    (hβ0 : 0 < β) (hβ : β < Ising.betaC d) :
    1 / ((2 * d) * (Ising.betaC d - β)) ≤ isingFreeSusc d β := by
  have h := ising_gamma_ge_one_mul hd hL hβ0 hβ
  have hpos : 0 < (2 * d : ℝ) * (Ising.betaC d - β) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 < Ising.betaC d - β := sub_pos.mpr hβ
    positivity
  rw [div_le_iff₀ hpos]
  linarith

/-- **`γ ≥ 1` for the plus-state susceptibility (`d ≥ 2`):** `χ⁺(β) ≥ 1 / (2d (β_c - β))`. -/
theorem ising_gamma_ge_one_plus (hd : 2 ≤ d) (hL : IsingFreeSuscLebowitzODE d) {β : ℝ}
    (hβ0 : 0 < β) (hβ : β < Ising.betaC d) :
    1 / ((2 * d) * (Ising.betaC d - β)) ≤ isingPlusSusc d β :=
  (ising_gamma_ge_one hd hL hβ0 hβ).trans (imf_freeSusc_le_plusSusc hd hβ0.le hβ)

/-- **`d = 3`:** `χ(β) ≥ 1 / (6 (β_c(3) - β))` on `(0, β_c(3))`, given the Lebowitz Prop. -/
theorem ising_gamma_ge_one_three (hL : IsingFreeSuscLebowitzODE 3) {β : ℝ}
    (hβ0 : 0 < β) (hβ : β < Ising.betaC 3) :
    1 / (6 * (Ising.betaC 3 - β)) ≤ isingFreeSusc 3 β := by
  have h := ising_gamma_ge_one (d := 3) (by norm_num) hL hβ0 hβ
  norm_num at h ⊢
  exact h

end Criticality
end Ising
end StatMech
