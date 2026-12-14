/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.GrimmettMarstrandFaceGrowth
public import MathlibExt.Probability.Percolation.RSW.Defs
public import MathlibExt.Probability.Percolation.RSW.PlanarDualityRect
public import MathlibExt.Probability.Percolation.Universality.CrossingTranslationInvariance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Russo–Seymour–Welsh Bounds for Critical Bond Percolation on `ℤ²`

Proves the **Russo–Seymour–Welsh (RSW) theorem** for critical Bernoulli bond percolation
`ℙ_{1/2}` on `ℤ²`:

* `StatMech.RSW.CriticalBond.rsw_box_crossing_lower`: the box-crossing property `P5` for
  `ℙ_{1/2}`, i.e. for every aspect ratio `α > 0` there is `c > 0` such that
  `ℙ_{1/2}(open left–right crossing of [0, ⌊αn⌋] × [0, n]) ≥ c` for all `n : ℕ`.
* `StatMech.RSW.CriticalBond.rsw_box_crossing_two_sided`: the two-sided bound
  `c ≤ ℙ_{1/2}(boxCrossingEvent α n) ≤ 1 - c` whenever `α * n ≥ 1`.

## Proof method

Uses the Bollobás–Riordan / Russo–Seymour–Welsh dual-cluster reflection method directly on
finite-cylinder Harris–FKG (`ih_harris_of_finite_dependsOn`), the FKG square-root trick
(`fkg_sqrt_trick`), cylinder independence (`indep_cylinder_inf`), and the `ℤ/2ℤ` winding number
(`windWalk`):

1. Condition on the dual left-reach cluster `W₀` in `D_B = [-1, n] × [0, n - 1]`, which depends
   only on `Rev W₀`. When `V([0, n] × [0, n])` holds, `W₀` never hits `x = n`.
2. Extract a primal boundary walk `Γ₀` of `W₀` from bottom to top of `[0, n] × [0, n]` via
   `exists_dartPath_bottom_to_top_rect`, reflect it across `y = n` to `Γ₀'`, and close into a
   loop `C` around `[0, 2n] × [0, 2n]`.
3. `windWalk C` vanishes on `W₀ ∪ W₀'` and equals `1` on `{2n} × [0, 2n]`, forcing every
   horizontal crossing of `[0, 2n] × [0, 2n]` to end in an unrevealed open path
   (`∉ Rev W₀ ∪ Rev' W₀`) from `Γ₀` or `Γ₀'` to `{2n} × [0, 2n]`. By `fkg_sqrt_trick`, the `Γ₀`
   branch has probability `≥ 1/4`, and by `indep_cylinder_inf` summing over `W₀` gives
   `ℙ(F_R n) ≥ 1/8`.
4. Gluing `F_L n ∩ F_R n ∩ H([0, n]²)` via `jec_crossingArcSides` and
   `ih_harris_of_finite_dependsOn` yields `ℙ(H([0, 3n] × [0, 2n])) ≥ 1/128`, which boosts via two
   strip gluings to `ℙ(H([0, 2N] × [0, N])) ≥ 1/2^31` for all `N`, then by induction to
   `[0, kN] × [0, N]`.
5. Combining the lower bound with `not_dualVerticalCrossing_of_horizontalCrossing_rect` and
   `fci_faceDualConfig_measurePreserving` yields the two-sided bound.

## References

* L. Russo, *A note on percolation*, Z. Wahrsch. Verw. Gebiete 43 (1978), 39–48.
* P. D. Seymour, D. J. A. Welsh, *Percolation probabilities on the square lattice*, Ann. Discrete
  Math. 3 (1978), 227–245.
* B. Bollobás, O. Riordan, *Percolation*, Cambridge University Press (2006), Chapter 3.
* G. Grimmett, *Percolation*, 2nd ed., Springer (1999), §11.7.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Finset SimpleGraph
open scoped ENNReal NNReal BigOperators

namespace StatMech.RSW.CriticalBond

open StatMech StatMech.Lattice StatMech.Percolation StatMech.Universality
open StatMech.RSW.Box StatMech.RSW.Strip StatMech.TwoDim StatMech.RSW.PlanarDualityRect

/-! ## Section 1: Generic walk suffix extraction and face-edge injectivity -/

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma exists_last_visit {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (P : V → Prop) (h : ∃ x ∈ w.support, P x) :
    ∃ (z : V) (w₂ : G.Walk z v), P z ∧ (∀ x ∈ w₂.support.tail, ¬ P x) ∧
      (∀ e ∈ w₂.edges, e ∈ w.edges) ∧ (∀ x ∈ w₂.support, x ∈ w.support) := by
  classical
  induction w with
  | nil =>
    rcases h with ⟨x, hx, hPx⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨_, SimpleGraph.Walk.nil, hPx, by simp, fun _ he => he, fun _ hx => hx⟩
  | @cons a b c hab rest ih =>
    by_cases hr : ∃ x ∈ rest.support, P x
    · obtain ⟨z, w₂, hPz, htail, hedges, hsupp⟩ := ih hr
      exact ⟨z, w₂, hPz, htail,
        fun e he => by simp [hedges e he],
        fun x hx => by simp [hsupp x hx]⟩
    · have hPa : P a := by
        rcases h with ⟨x, hx, hPx⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact hPx
        · exact absurd ⟨x, hmem, hPx⟩ hr
      refine ⟨a, SimpleGraph.Walk.cons hab rest, hPa, ?_, fun _ he => he, fun _ hx => hx⟩
      intro x hx hPx
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
      exact hr ⟨x, hx, hPx⟩

private lemma sharedPrimalEdge_eq_iff_of_adj {f g f' g' : Site 2}
    (h : (hypercubicLattice 2).Adj f g) (h' : (hypercubicLattice 2).Adj f' g') :
    sharedPrimalEdge f g = sharedPrimalEdge f' g' ↔ s(f, g) = s(f', g') := by
  rw [← fci_faceEdgeEquiv_mk_of_adj h, ← fci_faceEdgeEquiv_mk_of_adj h',
    fci_faceEdgeEquiv.injective.eq_iff]

/-! ## Section 2: Lattice reflections and measure invariance -/

/-- Vertical reflection across `y = n`: `![x, y] ↦ ![x, 2n - y]`. -/
private def reflY (n : ℕ) : Site 2 ≃ Site 2 where
  toFun p := ![p 0, 2 * (n : ℤ) - p 1]
  invFun p := ![p 0, 2 * (n : ℤ) - p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

private lemma reflY_invol (n : ℕ) (p : Site 2) : reflY n (reflY n p) = p :=
  (reflY n).left_inv p

private lemma reflY_adj (n : ℕ) (p q : Site 2) :
    (hypercubicLattice 2).Adj (reflY n p) (reflY n q) ↔ (hypercubicLattice 2).Adj p q := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_two, reflY, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private def reflYHom (n : ℕ) : hypercubicLattice 2 →g hypercubicLattice 2 :=
  ⟨reflY n, fun h => (reflY_adj n _ _).mpr h⟩

private def reflYEdge (n : ℕ) : Sym2 (Site 2) ≃ Sym2 (Site 2) where
  toFun := Sym2.map (reflY n)
  invFun := Sym2.map (reflY n)
  left_inv e := by
    induction e using Sym2.inductionOn with
    | _ x y => simp [reflY_invol]
  right_inv e := by
    induction e using Sym2.inductionOn with
    | _ x y => simp [reflY_invol]

private lemma reflYEdge_invol (n : ℕ) (e : Sym2 (Site 2)) : reflYEdge n (reflYEdge n e) = e :=
  (reflYEdge n).left_inv e

private def reflYConfig (n : ℕ) (ω : ConfigSpace (Sym2 (Site 2))) :
    ConfigSpace (Sym2 (Site 2)) :=
  fun e => ω ((reflYEdge n).symm e)

private lemma reflYConfig_measurePreserving (n : ℕ) :
    MeasurePreserving (reflYConfig n) halfMeasure halfMeasure := by
  have heq : reflYConfig n = Equiv.piCongrLeft (fun _ => Bool) (reflYEdge n) := by
    funext ω e; simp [reflYConfig, Equiv.piCongrLeft_apply]
  rw [heq, halfMeasure_eq]
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Bool) (reflYEdge n)).measurable, ?_⟩
  unfold bernoulliProductMeasure
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : Sym2 (Site 2) => bernoulliMeasure (2⁻¹ : ℝ≥0) half_le_one) (reflYEdge n)

/-- Dual-face vertical reflection across `y = n - 1/2`: `![a, b] ↦ ![a, 2n - 1 - b]`. -/
private def reflYFace (n : ℕ) : Site 2 ≃ Site 2 where
  toFun f := ![f 0, 2 * (n : ℤ) - 1 - f 1]
  invFun f := ![f 0, 2 * (n : ℤ) - 1 - f 1]
  left_inv f := by ext i; fin_cases i <;> simp
  right_inv f := by ext i; fin_cases i <;> simp

private lemma reflYFace_adj (n : ℕ) (f g : Site 2) :
    (hypercubicLattice 2).Adj (reflYFace n f) (reflYFace n g) ↔ (hypercubicLattice 2).Adj f g := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_two, reflYFace, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private lemma sharedPrimalEdge_reflYFace (n : ℕ) {f g : Site 2}
    (h : (hypercubicLattice 2).Adj f g) :
    sharedPrimalEdge (reflYFace n f) (reflYFace n g) =
      reflYEdge n (sharedPrimalEdge f g) := by
  have hstep :
      (f 0 = g 0 ∧ (g 1 = f 1 + 1 ∨ f 1 = g 1 + 1)) ∨
      (f 1 = g 1 ∧ (g 0 = f 0 + 1 ∨ f 0 = g 0 + 1)) := by
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at h; omega
  unfold sharedPrimalEdge reflYEdge reflYFace reflY
  simp only [Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hstep with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · simp only [hx, ↓reduceIte, sym2_map_mk]
    have h1 : max (f 1) (g 1) = f 1 + 1 := by omega
    have h2 : max (2 * (n : ℤ) - 1 - f 1) (2 * (n : ℤ) - 1 - g 1) = 2 * (n : ℤ) - 1 - f 1 := by
      omega
    rw [h1, h2]
    congr 1 <;> (ext i; fin_cases i <;> simp; omega)
  · simp only [hx, ↓reduceIte, sym2_map_mk]
    have h1 : max (f 1) (g 1) = g 1 + 1 := by omega
    have h2 : max (2 * (n : ℤ) - 1 - f 1) (2 * (n : ℤ) - 1 - g 1) = 2 * (n : ℤ) - 1 - g 1 := by
      omega
    rw [h1, h2]
    congr 1 <;> (ext i; fin_cases i <;> simp; omega)
  · have hne : f 0 ≠ g 0 := by omega
    simp only [hne, ↓reduceIte, sym2_map_mk]
    rw [Sym2.eq_swap]
    congr 1 <;> (ext i; fin_cases i <;> simp; omega)
  · have hne : f 0 ≠ g 0 := by omega
    simp only [hne, ↓reduceIte, sym2_map_mk]
    rw [Sym2.eq_swap]
    congr 1 <;> (ext i; fin_cases i <;> simp; omega)

/-- Horizontal reflection across `x = n / 2`: `![x, y] ↦ ![n - x, y]`. -/
private def reflX (n : ℕ) : Site 2 ≃ Site 2 where
  toFun p := ![(n : ℤ) - p 0, p 1]
  invFun p := ![(n : ℤ) - p 0, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

private lemma reflX_invol (n : ℕ) (p : Site 2) : reflX n (reflX n p) = p :=
  (reflX n).left_inv p

private lemma reflX_adj (n : ℕ) (p q : Site 2) :
    (hypercubicLattice 2).Adj (reflX n p) (reflX n q) ↔ (hypercubicLattice 2).Adj p q := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_two, reflX, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private def reflXEdge (n : ℕ) : Sym2 (Site 2) ≃ Sym2 (Site 2) where
  toFun := Sym2.map (reflX n)
  invFun := Sym2.map (reflX n)
  left_inv e := by
    induction e using Sym2.inductionOn with
    | _ x y => simp [reflX_invol]
  right_inv e := by
    induction e using Sym2.inductionOn with
    | _ x y => simp [reflX_invol]

private def reflXConfig (n : ℕ) (ω : ConfigSpace (Sym2 (Site 2))) :
    ConfigSpace (Sym2 (Site 2)) :=
  fun e => ω ((reflXEdge n).symm e)

private lemma reflXConfig_measurePreserving (n : ℕ) :
    MeasurePreserving (reflXConfig n) halfMeasure halfMeasure := by
  have heq : reflXConfig n = Equiv.piCongrLeft (fun _ => Bool) (reflXEdge n) := by
    funext ω e; simp [reflXConfig, Equiv.piCongrLeft_apply]
  rw [heq, halfMeasure_eq]
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Bool) (reflXEdge n)).measurable, ?_⟩
  unfold bernoulliProductMeasure
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : Sym2 (Site 2) => bernoulliMeasure (2⁻¹ : ℝ≥0) half_le_one) (reflXEdge n)

private lemma sharedPrimalEdge_crfSwap {f g : Site 2} (h : (hypercubicLattice 2).Adj f g) :
    sharedPrimalEdge (crf_swap f) (crf_swap g) = Sym2.map crf_swap (sharedPrimalEdge f g) := by
  have hstep :
      (f 0 = g 0 ∧ (g 1 = f 1 + 1 ∨ f 1 = g 1 + 1)) ∨
      (f 1 = g 1 ∧ (g 0 = f 0 + 1 ∨ f 0 = g 0 + 1)) := by
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at h; omega
  unfold sharedPrimalEdge
  simp only [crf_swap_zero, crf_swap_one]
  rcases hstep with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · have hne : f 1 ≠ g 1 := by omega
    simp only [hx, hne, ↓reduceIte, sym2_map_mk]
    congr 1
  · have hne : f 1 ≠ g 1 := by omega
    simp only [hx, hne, ↓reduceIte, sym2_map_mk]
    congr 1
  · have hne : f 0 ≠ g 0 := by omega
    simp only [hy, hne, ↓reduceIte, sym2_map_mk]
    congr 1
  · have hne : f 0 ≠ g 0 := by omega
    simp only [hy, hne, ↓reduceIte, sym2_map_mk]
    congr 1

/-! ## Section 3: Dual left-reach cluster and reflected boundary loop -/

private def dualB (n : ℕ) : Set (Site 2) := rect (-1) (n : ℤ) 0 ((n : ℤ) - 1)

private def dualBFinset (n : ℕ) : Finset (Site 2) := rectFinset (-1) (n : ℤ) 0 ((n : ℤ) - 1)

private noncomputable def leftDualCluster (n : ℕ) (ω : ConfigSpace (Sym2 (Site 2))) :
    Finset (Site 2) := by
  classical
  exact (dualBFinset n).filter fun f =>
    ∃ (f₀ : Site 2) (hf₀ : f₀ ∈ dualB n) (_ : f₀ 0 = -1) (hf : f ∈ dualB n),
      ConnectedWithin 2 (fci_faceDualConfig ω) (dualB n) ⟨f₀, hf₀⟩ ⟨f, hf⟩

private lemma no_right_in_leftDualCluster_of_verticalCrossing {n : ℕ} (hn : 1 ≤ n)
    {ω : ConfigSpace (Sym2 (Site 2))} (hV : Box.VerticalCrossing ω 0 (n : ℤ) 0 (n : ℤ))
    {f : Site 2} (hf : f ∈ leftDualCluster n ω) : f 0 ≠ (n : ℤ) := by
  intro hfn
  classical
  simp only [leftDualCluster, Finset.mem_filter] at hf
  obtain ⟨_, f₀, hf₀, hf₀0, hfb, hconn⟩ := hf
  have hHswap : Box.HorizontalCrossing (crf_swapConfig ω) 0 (n : ℤ) 0 (n : ℤ) := by
    have hmem : ω ∈ Box.verticalCrossingEvent 0 (n : ℤ) 0 (n : ℤ) := hV
    rw [crf_verticalCrossingEvent_swap] at hmem
    exact hmem
  have hVswap : Box.VerticalCrossing (fci_faceDualConfig (crf_swapConfig ω))
      0 ((n - 1 : ℕ) : ℤ) (-1) (n : ℤ) := by
    have hmem : ∀ p : Site 2, p ∈ dualB n →
        crf_swap p ∈ rect 0 ((n - 1 : ℕ) : ℤ) (-1) (n : ℤ) := by
      intro p hp
      rw [dualB, mem_rect] at hp
      rw [mem_rect]
      simp only [crf_swap_zero, crf_swap_one]
      omega
    let hom : openSubgraphInduce 2 (fci_faceDualConfig ω) (dualB n) →g
        openSubgraphInduce 2 (fci_faceDualConfig (crf_swapConfig ω))
          (rect 0 ((n - 1 : ℕ) : ℤ) (-1) (n : ℤ)) :=
      ⟨fun x => ⟨crf_swap x.1, hmem x.1 x.2⟩, fun {a b} hab => by
        rw [openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph,
          fci_faceOpenDual_adj] at hab ⊢
        refine ⟨(crf_adj_swap a.1 b.1).mp hab.1, ?_⟩
        rw [sharedPrimalEdge_crfSwap hab.1, crf_swapConfig_apply, Sym2.map_map]
        have hcomp : (crf_swap : Site 2 → Site 2) ∘ crf_swap = id := by
          funext x; exact crf_swap_involutive x
        rw [hcomp, Sym2.map_id, id_eq, hab.2]⟩
    refine ⟨⟨crf_swap f₀, hmem f₀ hf₀, by simp [hf₀0]⟩,
      ⟨crf_swap f, hmem f hfb, by simp [hfn]⟩, hconn.map hom⟩
  have hH' : Box.HorizontalCrossing (crf_swapConfig ω) 0 (((n - 1 : ℕ) : ℤ) + 1) 0 (n : ℤ) := by
    have : (((n - 1 : ℕ) : ℤ) + 1) = (n : ℤ) := by omega
    rwa [this]
  exact not_dualVerticalCrossing_of_horizontalCrossing_rect (crf_swapConfig ω) (n - 1) n hH' hVswap

private noncomputable def validClusters (n : ℕ) : Finset (Finset (Site 2)) := by
  classical
  exact (dualBFinset n).powerset.filter fun W₀ =>
    (∀ y : ℤ, 0 ≤ y → y ≤ (n : ℤ) - 1 → ![-1, y] ∈ W₀) ∧
    (∀ f ∈ W₀, f 0 ≠ (n : ℤ)) ∧
    (∀ f ∈ W₀, ∃ y : ℤ, 0 ≤ y ∧ y ≤ (n : ℤ) - 1 ∧
      ∃ (h0 : ![-1, y] ∈ (W₀ : Set (Site 2))) (hf : f ∈ (W₀ : Set (Site 2))),
        ((hypercubicLattice 2).induce (W₀ : Set (Site 2))).Reachable ⟨![-1, y], h0⟩ ⟨f, hf⟩)

private def clusterEvent (n : ℕ) (W₀ : Finset (Site 2)) : Set (ConfigSpace (Sym2 (Site 2))) :=
  {ω | leftDualCluster n ω = W₀}

private noncomputable def revEdges (n : ℕ) (W₀ : Finset (Site 2)) : Finset (Sym2 (Site 2)) := by
  classical
  exact ((W₀ ×ˢ dualBFinset n).filter fun p => (hypercubicLattice 2).Adj p.1 p.2).image
    fun p => sharedPrimalEdge p.1 p.2

private lemma leftDualCluster_mem_validClusters {n : ℕ} (hn : 1 ≤ n)
    {ω : ConfigSpace (Sym2 (Site 2))} (hV : Box.VerticalCrossing ω 0 (n : ℤ) 0 (n : ℤ)) :
    leftDualCluster n ω ∈ validClusters n := by
  classical
  rw [validClusters, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro y hy0 hyn
    rw [leftDualCluster, Finset.mem_filter]
    have hmem : (![-1, y] : Site 2) ∈ dualB n := by rw [dualB, mem_rect]; simp; omega
    exact ⟨mem_rectFinset.mpr hmem, ![-1, y], hmem, rfl, hmem, SimpleGraph.Reachable.refl _⟩
  · intro f hf
    exact no_right_in_leftDualCluster_of_verticalCrossing hn hV hf
  · intro f hf
    have hf' := hf
    rw [leftDualCluster, Finset.mem_filter] at hf'
    obtain ⟨_, f₀, hf₀, hf₀0, hfb, ⟨w⟩⟩ := hf'
    have hf₀_rect := hf₀; rw [dualB, mem_rect] at hf₀_rect
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℤ, f₀ 1 = y₀ := ⟨f₀ 1, rfl⟩
    have hf₀_eta : f₀ = ![-1, y₀] := by rw [site2_eta f₀, hf₀0, hy₀]
    subst hf₀_eta
    have h0_mem : (![-1, y₀] : Site 2) ∈ (leftDualCluster n ω : Set (Site 2)) := by
      rw [Finset.mem_coe, leftDualCluster, Finset.mem_filter]
      exact ⟨mem_rectFinset.mpr hf₀, ![-1, y₀], hf₀, rfl, hf₀, SimpleGraph.Reachable.refl _⟩
    refine ⟨y₀, by simpa using hf₀_rect.2.2.1, by simpa using hf₀_rect.2.2.2, h0_mem, hf, ?_⟩
    have hlift : ∀ {u v : dualB n} (p : (openSubgraphInduce 2 (fci_faceDualConfig ω) (dualB n)).Walk
        u v), (u.1 ∈ leftDualCluster n ω) →
        ∀ (hu : u.1 ∈ (leftDualCluster n ω : Set (Site 2)))
          (hv : v.1 ∈ (leftDualCluster n ω : Set (Site 2))),
        ((hypercubicLattice 2).induce (leftDualCluster n ω : Set (Site 2))).Reachable
          ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      intro u v p
      induction p with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab rest ih =>
        intro ha hu hc
        have hb_mem : b.1 ∈ leftDualCluster n ω := by
          rw [leftDualCluster, Finset.mem_filter] at ha ⊢
          obtain ⟨_, g₀, hg₀, hg₀0, _, hga⟩ := ha
          exact ⟨mem_rectFinset.mpr b.2, g₀, hg₀, hg₀0, b.2, hga.trans hab.reachable⟩
        have hstep : ((hypercubicLattice 2).induce (leftDualCluster n ω : Set (Site 2))).Adj
            ⟨a.1, hu⟩ ⟨b.1, hb_mem⟩ := hab.1
        exact hstep.reachable.trans (ih hb_mem hb_mem hc)
    exact hlift w h0_mem h0_mem hf

private lemma clusterEvent_boundary_open {n : ℕ} {W₀ : Finset (Site 2)}
    {ω : ConfigSpace (Sym2 (Site 2))} (hω : ω ∈ clusterEvent n W₀)
    {f g : Site 2} (hf : f ∈ W₀) (hg : g ∈ dualBFinset n) (hgW : g ∉ W₀)
    (hadj : (hypercubicLattice 2).Adj f g) : ω (sharedPrimalEdge f g) = true := by
  classical
  have hW : leftDualCluster n ω = W₀ := hω
  rw [← hW] at hf hgW
  rw [leftDualCluster, Finset.mem_filter] at hf
  obtain ⟨_, f₀, hf₀, hf₀0, hfb, hconn⟩ := hf
  have hgb : g ∈ dualB n := mem_rectFinset.mp hg
  by_contra hopen
  have hclosed : ω (sharedPrimalEdge f g) = false := by
    cases h : ω (sharedPrimalEdge f g) <;> simp_all
  have hstep : (openSubgraphInduce 2 (fci_faceDualConfig ω) (dualB n)).Adj ⟨f, hfb⟩ ⟨g, hgb⟩ := by
    rw [openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph, fci_faceOpenDual_adj]
    exact ⟨hadj, hclosed⟩
  apply hgW
  rw [leftDualCluster, Finset.mem_filter]
  exact ⟨hg, f₀, hf₀, hf₀0, hgb, hconn.trans hstep.reachable⟩

private lemma dependsOn_clusterEvent (n : ℕ) (W₀ : Finset (Site 2)) :
    StatMech.DependsOn (clusterEvent n W₀) (revEdges n W₀ : Set _) := by
  classical
  have hdir : ∀ ω ω' : ConfigSpace (Sym2 (Site 2)),
      agreeOn (revEdges n W₀ : Set _) ω ω' →
      leftDualCluster n ω = W₀ → leftDualCluster n ω' = W₀ := by
    intro ω ω' hagree hW
    ext f
    constructor
    · intro hf'
      rw [leftDualCluster, Finset.mem_filter] at hf'
      obtain ⟨hfb_fin, f₀, hf₀, hf₀0, hfb, ⟨p⟩⟩ := hf'
      have h0_in : f₀ ∈ W₀ := by
        rw [← hW, leftDualCluster, Finset.mem_filter]
        exact ⟨mem_rectFinset.mpr hf₀, f₀, hf₀, hf₀0, hf₀, SimpleGraph.Reachable.refl _⟩
      have hstay : ∀ {u v : dualB n}
          (q : (openSubgraphInduce 2 (fci_faceDualConfig ω') (dualB n)).Walk u v),
          u.1 ∈ W₀ → v.1 ∈ W₀ := by
        intro u v q
        induction q with
        | nil => exact id
        | @cons a b c hab rest ih =>
          intro ha
          apply ih
          by_contra hb
          have hopen := clusterEvent_boundary_open hW ha (mem_rectFinset.mpr b.2) hb hab.1
          have hmem_rev : sharedPrimalEdge a.1 b.1 ∈ (revEdges n W₀ : Set _) := by
            rw [Finset.mem_coe, revEdges, Finset.mem_image]
            exact ⟨(a.1, b.1), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨ha, mem_rectFinset.mpr b.2⟩, hab.1⟩, rfl⟩
          rw [openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph,
            fci_faceOpenDual_adj] at hab
          have hEq := hagree (sharedPrimalEdge a.1 b.1) hmem_rev
          rw [hopen, hab.2] at hEq
          exact Bool.noConfusion hEq
      exact hstay p h0_in
    · intro hf
      have hf' := hf
      rw [← hW, leftDualCluster, Finset.mem_filter] at hf'
      obtain ⟨hfb_fin, f₀, hf₀, hf₀0, hfb, ⟨p⟩⟩ := hf'
      rw [leftDualCluster, Finset.mem_filter]
      refine ⟨hfb_fin, f₀, hf₀, hf₀0, hfb, ?_⟩
      have h0_in : f₀ ∈ leftDualCluster n ω := by
        rw [leftDualCluster, Finset.mem_filter]
        exact ⟨mem_rectFinset.mpr hf₀, f₀, hf₀, hf₀0, hf₀, SimpleGraph.Reachable.refl _⟩
      have htr : ∀ {u v : dualB n}
          (q : (openSubgraphInduce 2 (fci_faceDualConfig ω) (dualB n)).Walk u v),
          u.1 ∈ leftDualCluster n ω →
          ConnectedWithin 2 (fci_faceDualConfig ω') (dualB n) u v := by
        intro u v q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a b c hab rest ih =>
          intro ha
          have haW : a.1 ∈ W₀ := by rwa [← hW]
          have hb_in : b.1 ∈ leftDualCluster n ω := by
            rw [leftDualCluster, Finset.mem_filter] at ha ⊢
            obtain ⟨_, g₀, hg₀, hg₀0, _, hga⟩ := ha
            exact ⟨mem_rectFinset.mpr b.2, g₀, hg₀, hg₀0, b.2, hga.trans hab.reachable⟩
          have hmem_rev : sharedPrimalEdge a.1 b.1 ∈ (revEdges n W₀ : Set _) := by
            rw [Finset.mem_coe, revEdges, Finset.mem_image]
            exact ⟨(a.1, b.1), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨haW, mem_rectFinset.mpr b.2⟩, hab.1⟩, rfl⟩
          have hstep' : (openSubgraphInduce 2 (fci_faceDualConfig ω') (dualB n)).Adj a b := by
            rw [openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph,
              fci_faceOpenDual_adj] at hab ⊢
            have hEq := hagree (sharedPrimalEdge a.1 b.1) hmem_rev
            exact ⟨hab.1, by rw [hEq]; exact hab.2⟩
          exact hstep'.reachable.trans (ih hb_in)
      exact htr p h0_in
  intro ω ω' hagree
  exact ⟨hdir ω ω' hagree, hdir ω' ω (fun e he => (hagree e he).symm)⟩

/-- Extract a primal boundary walk `Γ₀` of `W₀ ∈ validClusters n` from bottom to top of
`[0, n] × [0, n]` whose edges all lie on the primal boundary between `W₀` and `D_B \ W₀`. -/
private lemma exists_boundaryWalk_of_validCluster {n : ℕ} (hn : 1 ≤ n)
    {W₀ : Finset (Site 2)} (hW : W₀ ∈ validClusters n) :
    ∃ (a₀ a₁ : ℤ) (_ : 0 ≤ a₀) (_ : a₀ ≤ n) (_ : 0 ≤ a₁) (_ : a₁ ≤ n)
      (Γ₀ : (hypercubicLattice 2).Walk ![a₀, 0] ![a₁, (n : ℤ)]),
      (∀ v ∈ Γ₀.support, v ∈ rect 0 (n : ℤ) 0 (n : ℤ)) ∧
      (∀ e ∈ Γ₀.edges, ∃ f ∈ W₀, ∃ g ∈ dualBFinset n, g ∉ W₀ ∧
        (hypercubicLattice 2).Adj f g ∧ e = sharedPrimalEdge f g) := by
  classical
  rw [validClusters, Finset.mem_filter, Finset.mem_powerset] at hW
  obtain ⟨hW_sub, hW_left, hW_noright, _⟩ := hW
  let c' : Site 2 → Bool := fun v => decide (![v 0 - 1, v 1] ∈ W₀)
  have hL : ∀ y : ℤ, 0 ≤ y → y ≤ ((n - 1 : ℕ) : ℤ) → c' ![0, y] = true := by
    intro y hy0 hyn
    simpa [c'] using hW_left y hy0 (by omega)
  have hR : ∀ y : ℤ, 0 ≤ y → y ≤ ((n - 1 : ℕ) : ℤ) → c' ![(n : ℤ) + 1, y] = false := by
    intro y hy0 hyn
    simp only [c', Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_right,
      decide_eq_false_iff_not]
    intro hmem
    exact hW_noright _ hmem (by simp)
  obtain ⟨a₀, a₁, ha0, ha0n, ha1, ha1n, hpath⟩ :=
    exists_dartPath_bottom_to_top_rect c' n (n - 1) hL hR
  let sh : Site 2 → Site 2 := fun v => ![v 0, v 1 + 1]
  have hstep : ∀ {f g : Site 2}, dartAdjRect c' n (n - 1) f g →
      (hypercubicLattice 2).Adj (sh f) (sh g) ∧
      sh f ∈ rect 0 (n : ℤ) 0 (n : ℤ) ∧ sh g ∈ rect 0 (n : ℤ) 0 (n : ℤ) ∧
      ∃ f' ∈ W₀, ∃ g' ∈ dualBFinset n, g' ∉ W₀ ∧
        (hypercubicLattice 2).Adj f' g' ∧ s(sh f, sh g) = sharedPrimalEdge f' g' := by
    intro f g hfg
    obtain ⟨hf, hg, hdir⟩ := hfg
    have hfm := mem_dualBoxFinsetRect.mp hf
    have hgm := mem_dualBoxFinsetRect.mp hg
    have hshf : sh f ∈ rect 0 (n : ℤ) 0 (n : ℤ) := by rw [mem_rect]; simp [sh]; omega
    have hshg : sh g ∈ rect 0 (n : ℤ) 0 (n : ℤ) := by rw [mem_rect]; simp [sh]; omega
    have hadj : (hypercubicLattice 2).Adj (sh f) (sh g) := by
      have hlat := dartAdjRect_latAdj ⟨hf, hg, hdir⟩
      rw [hypercubicLattice_adj, Fin.sum_univ_two] at hlat ⊢
      simp only [sh, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    refine ⟨hadj, hshf, hshg, ?_⟩
    set a : ℤ := f 0
    set b : ℤ := f 1
    rcases hdir with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hy0, hyn, h1, h2⟩ |
        ⟨rfl, hy0, hyn, h1, h2⟩
    · simp only [c', Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h1' : ![a - 1, b + 1] ∈ W₀ := by simpa [a, b] using of_decide_eq_true h1
      have h2' : ![a, b + 1] ∉ W₀ := by simpa [a, b] using of_decide_eq_false h2
      have hgm' : -1 ≤ b + 1 ∧ b + 1 ≤ ((n - 1 : ℕ) : ℤ) := by simpa [b] using hgm.2.2
      refine ⟨![a - 1, b + 1], h1', ![a, b + 1],
        mem_rectFinset.mpr (by rw [mem_rect]; simp; omega), h2',
        by rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp, ?_⟩
      have ha1' : (![a, b + 1] : Site 2) = ![(a - 1) + 1, b + 1] := by
        ext i; fin_cases i <;> simp
      rw [ha1', sharedPrimalEdge_right]
      simp [sh, faceCorner10, faceCorner11, a, b]
    · simp only [c', Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h1' : ![a, b] ∈ W₀ := by simpa [a, b] using of_decide_eq_true h1
      have h2' : ![a - 1, b] ∉ W₀ := by simpa [a, b] using of_decide_eq_false h2
      have hgm' : -1 ≤ b - 1 ∧ b - 1 ≤ ((n - 1 : ℕ) : ℤ) := by simpa [b] using hgm.2.2
      refine ⟨![a, b], h1', ![a - 1, b],
        mem_rectFinset.mpr (by rw [mem_rect]; simp; omega), h2',
        by rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp, ?_⟩
      rw [sharedPrimalEdge_left]
      simp only [sh, faceCorner00, faceCorner01, Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
      have hsub : b - 1 + 1 = b := by ring
      rw [hsub, Sym2.eq_swap]
    · simp only [c', Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h1' : ![a, b + 1] ∈ W₀ := by simpa [a, b] using of_decide_eq_true h1
      have h2' : ![a, b] ∉ W₀ := by simpa [a, b] using of_decide_eq_false h2
      have hgm' : 0 ≤ a + 1 ∧ a + 1 ≤ n := ⟨by simpa [a] using hgm.1, by simpa [a] using hgm.2.1⟩
      refine ⟨![a, b + 1], h1', ![a, b],
        mem_rectFinset.mpr (by rw [mem_rect]; simp; omega), h2',
        by rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp, ?_⟩
      have hb1' : (![a, b] : Site 2) = ![a, (b + 1) - 1] := by ext i; fin_cases i <;> simp
      rw [hb1', sharedPrimalEdge_bottom]
      simp [sh, faceCorner00, faceCorner10, a, b]
    · simp only [c', Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h1' : ![a - 1, b] ∈ W₀ := by simpa [a, b] using of_decide_eq_true h1
      have h2' : ![a - 1, b + 1] ∉ W₀ := by simpa [a, b] using of_decide_eq_false h2
      have hgm' : 0 ≤ a - 1 ∧ a - 1 ≤ n := ⟨by simpa [a] using hgm.1, by simpa [a] using hgm.2.1⟩
      refine ⟨![a - 1, b], h1', ![a - 1, b + 1],
        mem_rectFinset.mpr (by rw [mem_rect]; simp; omega), h2',
        by rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp, ?_⟩
      rw [sharedPrimalEdge_top]
      simp only [sh, faceCorner01, faceCorner11, Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
      have ha' : a - 1 + 1 = a := by ring
      rw [ha', Sym2.eq_swap]
  have hbuild : ∀ {u v : Site 2}, Relation.ReflTransGen (dartAdjRect c' n (n - 1)) u v →
      u ∈ dualBoxFinsetRect n (n - 1) →
      ∃ w : (hypercubicLattice 2).Walk (sh u) (sh v),
        (∀ x ∈ w.support, x ∈ rect 0 (n : ℤ) 0 (n : ℤ)) ∧
        (∀ e ∈ w.edges, ∃ f' ∈ W₀, ∃ g' ∈ dualBFinset n, g' ∉ W₀ ∧
          (hypercubicLattice 2).Adj f' g' ∧ e = sharedPrimalEdge f' g') := by
    intro u v hr
    induction hr with
    | refl =>
      intro hu
      have hum := mem_dualBoxFinsetRect.mp hu
      refine ⟨SimpleGraph.Walk.nil, ?_, fun _ he => by simp at he⟩
      intro x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx
      rw [mem_rect]; simp [sh]; omega
    | tail _ hlast ih =>
      intro hu
      obtain ⟨w, hwsupp, hwedge⟩ := ih hu
      obtain ⟨hadj, _, hshc, hbd⟩ := hstep hlast
      refine ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_, ?_⟩
      · intro x hx
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hwsupp x h1
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.tail_cons, List.mem_singleton] at h2
          subst h2; exact hshc
      · intro e he
        rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
        rcases he with h1 | h2
        · exact hwedge e h1
        · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_singleton] at h2
          subst h2; exact hbd
  have hu0 : (![a₀, -1] : Site 2) ∈ dualBoxFinsetRect n (n - 1) := by
    rw [mem_dualBoxFinsetRect]; simp; omega
  obtain ⟨w, hwsupp, hwedge⟩ := hbuild hpath hu0
  have heq0 : sh ![a₀, -1] = ![a₀, 0] := by ext i; fin_cases i <;> simp [sh]
  have heq1 : sh ![a₁, ((n - 1 : ℕ) : ℤ)] = ![a₁, (n : ℤ)] := by
    ext i; fin_cases i <;> simp [sh]; omega
  refine ⟨a₀, a₁, ha0, ha0n, ha1, ha1n, w.copy heq0 heq1, ?_, ?_⟩
  · intro v hv; rw [SimpleGraph.Walk.support_copy] at hv; exact hwsupp v hv
  · intro e he; rw [SimpleGraph.Walk.edges_copy] at he; exact hwedge e he

/-- Unrevealed symmetric edge set inside `[0, 2n] × [0, 2n]` for a valid dual cluster `W₀`. -/
private noncomputable def unrevEdges (n : ℕ) (W₀ : Finset (Site 2)) : Finset (Sym2 (Site 2)) := by
  classical
  exact rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) \
    (revEdges n W₀ ∪ (revEdges n W₀).image (reflYEdge n))

private lemma disjoint_revEdges_unrevEdges (n : ℕ) (W₀ : Finset (Site 2)) :
    Disjoint (revEdges n W₀) (unrevEdges n W₀) := by
  classical
  rw [Finset.disjoint_left]
  intro e he hun
  rw [unrevEdges, Finset.mem_sdiff, Finset.mem_union] at hun
  exact hun.2 (Or.inl he)

private lemma mem_unrevEdges_reflYEdge {n : ℕ} {W₀ : Finset (Site 2)} {e : Sym2 (Site 2)} :
    reflYEdge n e ∈ unrevEdges n W₀ ↔ e ∈ unrevEdges n W₀ := by
  classical
  have hrect : ∀ x : Sym2 (Site 2),
      reflYEdge n x ∈ rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) ↔
      x ∈ rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) := by
    have h1 : ∀ x : Sym2 (Site 2),
        x ∈ rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) →
        reflYEdge n x ∈ rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      dsimp only at hu hv
      rw [mem_rectFinset, mem_rect] at hu hv
      exact mem_rectEdgesFinset_of_mem
        (by rw [mem_rect]; simp [reflY]; omega)
        (by rw [mem_rect]; simp [reflY]; omega)
    intro x
    exact ⟨fun hx => by
      have := h1 (reflYEdge n x) hx
      rwa [reflYEdge_invol] at this, h1 x⟩
  have hunion : ∀ x : Sym2 (Site 2),
      reflYEdge n x ∈ revEdges n W₀ ∪ (revEdges n W₀).image (reflYEdge n) ↔
      x ∈ revEdges n W₀ ∪ (revEdges n W₀).image (reflYEdge n) := by
    intro x
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, hyx⟩)
      · exact Or.inr ⟨reflYEdge n x, h, reflYEdge_invol n x⟩
      · have : y = x := (reflYEdge n).injective hyx
        subst this; exact Or.inl hy
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨x, h, rfl⟩
      · exact Or.inl (by rwa [reflYEdge_invol])
  simp only [unrevEdges, Finset.mem_sdiff, hrect, hunion]

/-- Subgraph of open edges in `rect 0 (2n) 0 (2n)` using ONLY edges in `unrevEdges n W₀`. -/
private def unrevGraph (n : ℕ) (W₀ : Finset (Site 2)) (ω : ConfigSpace (Sym2 (Site 2))) :
    SimpleGraph (Site 2) where
  Adj u v :=
    u ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) ∧
    v ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) ∧
    (hypercubicLattice 2).Adj u v ∧
    s(u, v) ∈ unrevEdges n W₀ ∧
    ω s(u, v) = true
  symm := ⟨fun {u v} ⟨hu, hv, hadj, he, hopen⟩ =>
    ⟨hv, hu, hadj.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u ⟨_, _, hadj, _, _⟩ => (hypercubicLattice 2).loopless.irrefl u hadj⟩

/-- Event that some vertex in `A` connects inside `unrevGraph n W₀ ω` to the right side of
`[0, 2n] × [0, 2n]`. -/
private def unrevReachRight (n : ℕ) (W₀ : Finset (Site 2)) (A : Set (Site 2)) :
    Set (ConfigSpace (Sym2 (Site 2))) :=
  {ω | ∃ u ∈ A, ∃ v ∈ Box.rightSide 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)),
    (unrevGraph n W₀ ω).Reachable u v}

private lemma unrevReachRight_isIncreasing (n : ℕ) (W₀ : Finset (Site 2)) (A : Set (Site 2)) :
    IsIncreasing (unrevReachRight n W₀ A) := by
  intro ω₁ ω₂ hle ⟨u, hu, v, hv, hconn⟩
  refine ⟨u, hu, v, hv, hconn.map ⟨id, fun {a b} hab => ?_⟩⟩
  refine ⟨hab.1, hab.2.1, hab.2.2.1, hab.2.2.2.1, ?_⟩
  have h1 := hle s(a, b)
  rw [hab.2.2.2.2] at h1
  cases h2 : ω₂ s(a, b) with
  | true => exact h2
  | false => rw [h2] at h1; exact ((show ¬ (true ≤ false) by decide) h1).elim

private lemma dependsOn_unrevReachRight (n : ℕ) (W₀ : Finset (Site 2)) (A : Set (Site 2)) :
    StatMech.DependsOn (unrevReachRight n W₀ A) (unrevEdges n W₀ : Set _) := by
  intro ω ω' hagree
  have hgr : unrevGraph n W₀ ω = unrevGraph n W₀ ω' := by
    ext u v
    simp only [unrevGraph]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
      exact ⟨h1, h2, h3, h4, by rw [← hagree s(u, v) h4] at *; exact h5⟩
  simp only [unrevReachRight, Set.mem_ofPred_eq, hgr]

private lemma preimage_reflYConfig_unrevReachRight (n : ℕ) (W₀ : Finset (Site 2))
    (A : Set (Site 2)) :
    reflYConfig n ⁻¹' unrevReachRight n W₀ A = unrevReachRight n W₀ (reflY n '' A) := by
  ext ω
  simp only [Set.mem_preimage, unrevReachRight, Set.mem_ofPred_eq]
  let hiso : unrevGraph n W₀ ω ≃g unrevGraph n W₀ (reflYConfig n ω) :=
    { toEquiv := reflY n
      map_rel_iff' := by
        intro u v
        simp only [unrevGraph, reflYConfig, mem_rect]
        have hmem : ∀ x : Site 2,
            (0 ≤ (reflY n x) 0 ∧ (reflY n x) 0 ≤ 2 * (n : ℤ) ∧
             0 ≤ (reflY n x) 1 ∧ (reflY n x) 1 ≤ 2 * (n : ℤ)) ↔
            (0 ≤ x 0 ∧ x 0 ≤ 2 * (n : ℤ) ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 * (n : ℤ)) := by
          intro x; simp [reflY]; omega
        have hedge : s(reflY n u, reflY n v) = reflYEdge n s(u, v) := rfl
        have hopen : ω ((reflYEdge n).symm s(reflY n u, reflY n v)) = ω s(u, v) := by
          rw [hedge, Equiv.symm_apply_apply]
        rw [hmem u, hmem v, reflY_adj, hopen, hedge, mem_unrevEdges_reflYEdge] }
  have hright : ∀ v : Site 2, reflY n v ∈ Box.rightSide 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) ↔
      v ∈ Box.rightSide 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) := by
    intro v; simp [Box.rightSide, mem_rect, reflY]; omega
  constructor
  · rintro ⟨u, hu, v, hv, hconn⟩
    exact ⟨reflY n u, ⟨u, hu, rfl⟩, reflY n v, (hright v).mpr hv,
      hconn.map hiso.symm.toHom⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, hconn⟩
    refine ⟨u, hu, reflY n v, (hright v).mpr hv, ?_⟩
    have h' := hconn.map hiso.toHom
    change (unrevGraph n W₀ (reflYConfig n ω)).Reachable (reflY n (reflY n u)) (reflY n v) at h'
    rwa [reflY_invol] at h'

/-- **Key deterministic covering lemma (Step 3.3):** for every `W₀ ∈ validClusters n` and its
boundary walk `Γ₀`, every horizontal crossing of `[0, 2n] × [0, 2n]` witnesses either
`unrevReachRight n W₀ {x | x ∈ Γ₀.support}` or its vertical reflection. -/
private lemma horizontalCrossing_subset_unrevReach_union {n : ℕ} (hn : 1 ≤ n)
    {W₀ : Finset (Site 2)} (hW : W₀ ∈ validClusters n)
    {a₀ a₁ : ℤ} (ha0 : 0 ≤ a₀) (ha0n : a₀ ≤ n) (_ha1 : 0 ≤ a₁) (_ha1n : a₁ ≤ n)
    (Γ₀ : (hypercubicLattice 2).Walk ![a₀, 0] ![a₁, (n : ℤ)])
    (hΓ₀_rect : ∀ v ∈ Γ₀.support, v ∈ rect 0 (n : ℤ) 0 (n : ℤ))
    (hΓ₀_edge : ∀ e ∈ Γ₀.edges, ∃ f ∈ W₀, ∃ g ∈ dualBFinset n, g ∉ W₀ ∧
      (hypercubicLattice 2).Adj f g ∧ e = sharedPrimalEdge f g) :
    horizontalCrossingEvent 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) ⊆
      unrevReachRight n W₀ {x | x ∈ Γ₀.support} ∪
      unrevReachRight n W₀ (reflY n '' {x | x ∈ Γ₀.support}) := by
  classical
  have hW_mem := hW
  rw [validClusters, Finset.mem_filter, Finset.mem_powerset] at hW_mem
  obtain ⟨hW_sub, _, hW_noright, hW_conn⟩ := hW_mem
  -- Reflected walk `Γ₀'` from `![a₁, n]` to `![a₀, 2n]`.
  have hrefl_end1 : reflY n ![a₁, (n : ℤ)] = ![a₁, (n : ℤ)] := by
    ext i; fin_cases i <;> simp [reflY]; omega
  have hrefl_end0 : reflY n ![a₀, 0] = ![a₀, 2 * (n : ℤ)] := by
    ext i; fin_cases i <;> simp [reflY]
  let Γ₀' : (hypercubicLattice 2).Walk ![a₁, (n : ℤ)] ![a₀, 2 * (n : ℤ)] :=
    ((Γ₀.map (reflYHom n)).reverse).copy hrefl_end1 hrefl_end0
  -- Closing arc `Q` from `![a₀, 2n]` back to `![a₀, 0]`.
  let Q1 := vertWalk a₀ (2 * (n : ℤ)) (2 * (n : ℤ) + 1)
  let Q2 := horizWalk a₀ (2 * (n : ℤ) + 1) (2 * (n : ℤ) + 1)
  let Q3 := vertWalk (2 * (n : ℤ) + 1) (2 * (n : ℤ) + 1) (-1)
  let Q4 := horizWalk (2 * (n : ℤ) + 1) a₀ (-1)
  let Q5 := vertWalk a₀ (-1) 0
  let Q : (hypercubicLattice 2).Walk ![a₀, 2 * (n : ℤ)] ![a₀, 0] :=
    ((Q1.append Q2).append Q3).append (Q4.append Q5)
  let C : (hypercubicLattice 2).Walk ![a₀, 0] ![a₀, 0] := (Γ₀.append Γ₀').append Q
  -- Properties of `Γ₀'`.
  have hΓ₀'_supp : ∀ v, v ∈ Γ₀'.support ↔ reflY n v ∈ Γ₀.support := by
    intro v
    simp only [Γ₀', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
      List.mem_reverse, SimpleGraph.Walk.support_map, List.mem_map, reflYHom]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change reflY n (reflY n w) ∈ Γ₀.support
      rwa [reflY_invol]
    · intro hv; exact ⟨reflY n v, hv, reflY_invol n v⟩
  have hΓ₀'_edge : ∀ e ∈ Γ₀'.edges, reflYEdge n e ∈ Γ₀.edges := by
    intro e he
    simp only [Γ₀', SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse,
      List.mem_reverse, SimpleGraph.Walk.edges_map, List.mem_map, reflYHom] at he
    rcases he with ⟨e', he', rfl⟩
    change reflYEdge n (reflYEdge n e') ∈ Γ₀.edges
    rwa [reflYEdge_invol]
  -- Helper: any edge of `Γ₀` has a vertex with `y ≤ n - 1`, and any edge of `Γ₀'` has `y ≥ n + 1`.
  have hΓ₀_edge_y : ∀ e ∈ Γ₀.edges, ∃ w ∈ e, w 1 ≤ (n : ℤ) - 1 := by
    intro e he
    obtain ⟨f, hf, g, hg, _, hadj, rfl⟩ := hΓ₀_edge e he
    have hfb := mem_rectFinset.mp (hW_sub hf); rw [mem_rect] at hfb
    have hgb := mem_rectFinset.mp hg; rw [mem_rect] at hgb
    unfold sharedPrimalEdge
    split_ifs
    · have hstep : g 1 = f 1 + 1 ∨ f 1 = g 1 + 1 := by
        rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj; omega
      exact ⟨![f 0, max (f 1) (g 1)], Sym2.mem_mk_left _ _, by simp; omega⟩
    · exact ⟨![max (f 0) (g 0), f 1], Sym2.mem_mk_left _ _, by simp; omega⟩
  have hΓ₀'_edge_y : ∀ e ∈ Γ₀'.edges, ∃ w ∈ e, (n : ℤ) + 1 ≤ w 1 := by
    intro e he
    obtain ⟨w, hw, hwy⟩ := hΓ₀_edge_y _ (hΓ₀'_edge e he)
    refine ⟨reflY n w, ?_, by simp [reflY]; omega⟩
    have hmem : reflY n w ∈ reflYEdge n (reflYEdge n e) := Sym2.mem_map.mpr ⟨w, hw, rfl⟩
    rwa [reflYEdge_invol] at hmem
  -- Coordinate bounds for edges of `Q`.
  have hQ_edge_out : ∀ e ∈ Q.edges,
      ∃ w ∈ e, w 1 = -1 ∨ w 1 = 2 * (n : ℤ) + 1 ∨ w 0 = 2 * (n : ℤ) + 1 := by
    intro e he
    simp only [Q, SimpleGraph.Walk.edges_append, List.mem_append, Q1, Q2, Q3, Q4, Q5,
      mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at he
    rcases he with (((⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩) | ⟨t, ht1, ht2, rfl⟩) |
      (⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩))
    · exact ⟨![a₀, t + 1], Sym2.mem_mk_right _ _, Or.inr (Or.inl (by simp; omega))⟩
    · exact ⟨![t, 2 * (n : ℤ) + 1], Sym2.mem_mk_left _ _, Or.inr (Or.inl (by simp))⟩
    · exact ⟨![2 * (n : ℤ) + 1, t], Sym2.mem_mk_left _ _, Or.inr (Or.inr (by simp))⟩
    · exact ⟨![t, -1], Sym2.mem_mk_left _ _, Or.inl (by simp)⟩
    · exact ⟨![a₀, t], Sym2.mem_mk_left _ _, Or.inl (by simp; omega)⟩
  -- Every vertex of `C` satisfies `0 ≤ x ≤ 2n + 1`.
  have hC_x_bounds : ∀ e ∈ C.edges, ∀ w ∈ e, 0 ≤ w 0 ∧ w 0 ≤ 2 * (n : ℤ) + 1 := by
    intro e he w hw
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append,
      List.mem_append] at he
    rcases he with (h1 | h2) | h3
    · have := hΓ₀_rect w (Γ₀.mem_support_of_mem_edges h1 hw); rw [mem_rect] at this; omega
    · have := hΓ₀_rect (reflY n w) ((hΓ₀'_supp w).mp (Γ₀'.mem_support_of_mem_edges h2 hw))
      rw [mem_rect] at this; simp [reflY] at this; omega
    · simp only [Q, SimpleGraph.Walk.edges_append, List.mem_append, Q1, Q2, Q3, Q4, Q5,
        mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at h3
      rcases h3 with (((⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩) | ⟨t, ht1, ht2, rfl⟩) |
        (⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩)) <;>
        (rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp <;> omega)
  -- Fact 1: `windWalk C` is 0 on columns `-1` and `2n + 1`.
  have hwind_col_neg1 : ∀ y : ℤ, windWalk C ![-1, y] = 0 := by
    intro y
    unfold windWalk
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz; rcases hz with ⟨e, he, rfl⟩
    unfold windEdge
    split_ifs with h
    · exfalso
      rcases h with ⟨t, _, rfl⟩
      have := hC_x_bounds _ he ![-1, t] (Sym2.mem_mk_left _ _)
      simp at this
    · rfl
  have hwind_col_2n1 : ∀ y : ℤ, windWalk C ![2 * (n : ℤ) + 1, y] = 0 := by
    intro y
    unfold windWalk
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz; rcases hz with ⟨e, he, rfl⟩
    unfold windEdge
    split_ifs with h
    · exfalso
      rcases h with ⟨t, _, rfl⟩
      have := hC_x_bounds _ he ![2 * (n : ℤ) + 1 + 1, t] (Sym2.mem_mk_right _ _)
      simp at this
    · rfl
  -- Fact 2: `windWalk C f = 0` for all `f ∈ W₀` and all `f ∈ W₀.image (reflYFace n)`.
  have hwind_W0 : ∀ f ∈ W₀, windWalk C f = 0 := by
    intro f hf
    obtain ⟨y0, hy0, hy0n, h0W, hfW, ⟨D⟩⟩ := hW_conn f hf
    let DL : (hypercubicLattice 2).Walk ![-1, y0] f :=
      D.map ⟨Subtype.val, fun h => h⟩
    rw [← hwind_col_neg1 y0]
    symm
    refine windWalk_eq_of_avoiding_dualWalk C DL ?_
    intro g₁ g₂ hg hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hg
    rcases hg with ⟨e', he', heq⟩
    induction e' using Sym2.inductionOn with
    | _ a b =>
      have hadj_ab : (hypercubicLattice 2).Adj a.1 b.1 := D.adj_of_mem_edges he'
      change s(a.1, b.1) = s(g₁, g₂) at heq
      have hsh_eq : sharedPrimalEdge g₁ g₂ = sharedPrimalEdge a.1 b.1 := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (sharedPrimalEdge_comm_of_adj hadj_ab).symm
      rw [hsh_eq] at hmem
      have haW : a.1 ∈ W₀ := a.2
      have hbW : b.1 ∈ W₀ := b.2
      have haB := mem_rectFinset.mp (hW_sub haW); rw [mem_rect] at haB
      have hbB := mem_rectFinset.mp (hW_sub hbW); rw [mem_rect] at hbB
      have ha_lt : a.1 0 < (n : ℤ) := by have := hW_noright _ haW; omega
      have hb_lt : b.1 0 < (n : ℤ) := by have := hW_noright _ hbW; omega
      have hsh_bounds : ∀ w ∈ sharedPrimalEdge a.1 b.1,
          0 ≤ w 1 ∧ w 1 ≤ (n : ℤ) ∧ w 0 ≤ (n : ℤ) := by
        intro w hw
        unfold sharedPrimalEdge at hw
        split_ifs at hw <;> (rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp <;> omega)
      rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append,
        List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · obtain ⟨f', hf'W, g', _, hg'W, hadj', hEq⟩ := hΓ₀_edge _ h1
        have hs := (sharedPrimalEdge_eq_iff_of_adj hadj_ab hadj').mp hEq
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hg'W hbW
        · exact hg'W haW
      · obtain ⟨w, hw, hwy⟩ := hΓ₀'_edge_y _ h2
        have := hsh_bounds w hw; omega
      · obtain ⟨w, hw, hwo⟩ := hQ_edge_out _ h3
        have := hsh_bounds w hw; omega
  have hwind_W0' : ∀ f ∈ W₀, windWalk C (reflYFace n f) = 0 := by
    intro f hf
    obtain ⟨y0, hy0, hy0n, h0W, hfW, ⟨D⟩⟩ := hW_conn f hf
    let DL : (hypercubicLattice 2).Walk (reflYFace n ![-1, y0]) (reflYFace n f) :=
      D.map ⟨fun x => reflYFace n x.1, fun h => (reflYFace_adj n _ _).mpr h⟩
    have h0eq : reflYFace n ![-1, y0] = ![-1, 2 * (n : ℤ) - 1 - y0] := by
      ext i; fin_cases i <;> simp [reflYFace]
    rw [← hwind_col_neg1 (2 * (n : ℤ) - 1 - y0), ← h0eq]
    symm
    refine windWalk_eq_of_avoiding_dualWalk C DL ?_
    intro g₁ g₂ hg hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hg
    rcases hg with ⟨e', he', heq⟩
    induction e' using Sym2.inductionOn with
    | _ a b =>
      have hadj_ab : (hypercubicLattice 2).Adj a.1 b.1 := D.adj_of_mem_edges he'
      have hadj_r : (hypercubicLattice 2).Adj (reflYFace n a.1) (reflYFace n b.1) :=
        (reflYFace_adj n _ _).mpr hadj_ab
      change s(reflYFace n a.1, reflYFace n b.1) = s(g₁, g₂) at heq
      have hsh_eq :
          sharedPrimalEdge g₁ g₂ = sharedPrimalEdge (reflYFace n a.1) (reflYFace n b.1) := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (sharedPrimalEdge_comm_of_adj hadj_r).symm
      rw [hsh_eq] at hmem
      have haW : a.1 ∈ W₀ := a.2
      have hbW : b.1 ∈ W₀ := b.2
      have haB := mem_rectFinset.mp (hW_sub haW); rw [mem_rect] at haB
      have hbB := mem_rectFinset.mp (hW_sub hbW); rw [mem_rect] at hbB
      have ha_lt : a.1 0 < (n : ℤ) := by have := hW_noright _ haW; omega
      have hb_lt : b.1 0 < (n : ℤ) := by have := hW_noright _ hbW; omega
      have hsh_bounds : ∀ w ∈ sharedPrimalEdge (reflYFace n a.1) (reflYFace n b.1),
          (n : ℤ) ≤ w 1 ∧ w 1 ≤ 2 * (n : ℤ) ∧ w 0 ≤ (n : ℤ) := by
        intro w hw
        unfold sharedPrimalEdge at hw
        split_ifs at hw <;>
          (rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp [reflYFace] <;> omega)
      rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append,
        List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · obtain ⟨w, hw, hwy⟩ := hΓ₀_edge_y _ h1
        have := hsh_bounds w hw; omega
      · have h2' := hΓ₀'_edge _ h2
        rw [sharedPrimalEdge_reflYFace n hadj_ab] at h2'
        have h2'' : sharedPrimalEdge a.1 b.1 ∈ Γ₀.edges := by rwa [reflYEdge_invol] at h2'
        obtain ⟨f', hf'W, g', _, hg'W, hadj', hEq⟩ := hΓ₀_edge _ h2''
        have hs := (sharedPrimalEdge_eq_iff_of_adj hadj_ab hadj').mp hEq
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hg'W hbW
        · exact hg'W haW
      · obtain ⟨w, hw, hwo⟩ := hQ_edge_out _ h3
        have := hsh_bounds w hw; omega
  -- Fact 3: `windWalk C ![2n, y] = 1` for all `0 ≤ y ≤ 2n`.
  have hwind_right : ∀ y : ℤ, 0 ≤ y → y ≤ 2 * (n : ℤ) → windWalk C ![2 * (n : ℤ), y] = 1 := by
    intro y hy0 hy2n
    have hadj := windWalk_adj C (latAdj_stepRight (2 * (n : ℤ)) y)
    have hsh : sharedPrimalEdge ![2 * (n : ℤ), y] ![2 * (n : ℤ) + 1, y] =
        s(![2 * (n : ℤ) + 1, y], ![2 * (n : ℤ) + 1, y + 1]) := by
      rw [sharedPrimalEdge_right]; simp [faceCorner10, faceCorner11]
    set eR := s(![2 * (n : ℤ) + 1, y], ![2 * (n : ℤ) + 1, y + 1])
    have hnot_Γ₀ : eR ∉ Γ₀.edges := fun h => by
      have := hΓ₀_rect ![2 * (n : ℤ) + 1, y] (Γ₀.mem_support_of_mem_edges h (Sym2.mem_mk_left _ _))
      rw [mem_rect] at this; simp at this; omega
    have hnot_Γ₀' : eR ∉ Γ₀'.edges := fun h => by
      have := hΓ₀_rect (reflY n ![2 * (n : ℤ) + 1, y])
        ((hΓ₀'_supp _).mp (Γ₀'.mem_support_of_mem_edges h (Sym2.mem_mk_left _ _)))
      rw [mem_rect] at this; simp [reflY] at this; omega
    have hnot_1 : eR ∉ Q1.edges := by
      simp only [Q1, mem_vertWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at this; omega)
    have hnot_2 : eR ∉ Q2.edges := by
      simp only [Q2, mem_horizWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 1; have := congrFun h2 1; simp at *; omega)
    have hnot_4 : eR ∉ Q4.edges := by
      simp only [Q4, mem_horizWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 1; have := congrFun h2 1; simp at *; omega)
    have hnot_5 : eR ∉ Q5.edges := by
      simp only [Q5, mem_vertWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 0; simp at this; omega)
    have hmem_3 : eR ∈ Q3.edges := by
      simp only [Q3, mem_vertWalk_edges_iff]
      exact ⟨y, by rw [min_eq_right (by omega)]; omega, by rw [max_eq_left (by omega)]; omega, rfl⟩
    have hcnt : edgeCountZ2 C.edges eR = 1 := by
      have h3 : edgeCountZ2 Q3.edges eR = 1 :=
        edgeCountZ2_eq_one_of_nodup_mem (vertWalk_edges_nodup _ _ _) hmem_3
      simp only [C, Q, SimpleGraph.Walk.edges_append, edgeCountZ2_append,
        edgeCountZ2_eq_zero_of_notMem hnot_Γ₀, edgeCountZ2_eq_zero_of_notMem hnot_Γ₀',
        edgeCountZ2_eq_zero_of_notMem hnot_1, edgeCountZ2_eq_zero_of_notMem hnot_2,
        edgeCountZ2_eq_zero_of_notMem hnot_4, edgeCountZ2_eq_zero_of_notMem hnot_5,
        h3, zero_add, add_zero]
    rw [hsh, hcnt, hwind_col_2n1 y, add_zero] at hadj
    exact hadj
  -- Fact 4: Four-face constancy around any vertex `w ∉ C.support`.
  have hfour_faces : ∀ w : Site 2, w ∉ C.support →
      windWalk C ![w 0 - 1, w 1 - 1] = windWalk C ![w 0, w 1] ∧
      windWalk C ![w 0, w 1 - 1] = windWalk C ![w 0, w 1] ∧
      windWalk C ![w 0 - 1, w 1] = windWalk C ![w 0, w 1] := by
    intro w hw
    have hnot : ∀ e : Sym2 (Site 2), w ∈ e → edgeCountZ2 C.edges e = 0 := fun e hwe =>
      edgeCountZ2_eq_zero_of_notMem fun hmem => hw (C.mem_support_of_mem_edges hmem hwe)
    have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    have h1 := windWalk_adj C (latAdj_stepUp (w 0) (w 1 - 1))
    have h1' : windWalk C ![w 0, w 1 - 1] = windWalk C ![w 0, w 1] := by
      have hsh : sharedPrimalEdge ![w 0, w 1 - 1] ![w 0, w 1 - 1 + 1] =
          s(![w 0, w 1], ![w 0 + 1, w 1]) := by
        rw [sharedPrimalEdge_top]; simp [faceCorner01, faceCorner11]
      have hw_in : w ∈ s(![w 0, w 1], ![w 0 + 1, w 1]) := by
        rw [site2_eta w]; exact Sym2.mem_mk_left _ _
      rw [hsh, hnot _ hw_in] at h1
      have : w 1 - 1 + 1 = w 1 := by ring
      rw [this] at h1; exact hz _ _ h1
    have h2 := windWalk_adj C (latAdj_stepRight (w 0 - 1) (w 1))
    have h2' : windWalk C ![w 0 - 1, w 1] = windWalk C ![w 0, w 1] := by
      have hsh : sharedPrimalEdge ![w 0 - 1, w 1] ![w 0 - 1 + 1, w 1] =
          s(![w 0, w 1], ![w 0, w 1 + 1]) := by
        rw [sharedPrimalEdge_right]; simp [faceCorner10, faceCorner11]
      have hw_in : w ∈ s(![w 0, w 1], ![w 0, w 1 + 1]) := by
        rw [site2_eta w]; exact Sym2.mem_mk_left _ _
      rw [hsh, hnot _ hw_in] at h2
      have : w 0 - 1 + 1 = w 0 := by ring
      rw [this] at h2; exact hz _ _ h2
    have h3 := windWalk_adj C (latAdj_stepRight (w 0 - 1) (w 1 - 1))
    have h3' : windWalk C ![w 0 - 1, w 1 - 1] = windWalk C ![w 0, w 1 - 1] := by
      have hsh : sharedPrimalEdge ![w 0 - 1, w 1 - 1] ![w 0 - 1 + 1, w 1 - 1] =
          s(![w 0, w 1 - 1], ![w 0, w 1]) := by
        rw [sharedPrimalEdge_right]; simp [faceCorner10, faceCorner11]
      have hw_in : w ∈ s(![w 0, w 1 - 1], ![w 0, w 1]) := by
        rw [site2_eta w]; exact Sym2.mem_mk_right _ _
      rw [hsh, hnot _ hw_in] at h3
      have : w 0 - 1 + 1 = w 0 := by ring
      rw [this] at h3; exact hz _ _ h3
    exact ⟨h3'.trans h1', h1', h2'⟩
  -- Every flanking face of an edge incident to `w ∉ C.support` has the same `windWalk C` as
  -- `![w 0, w 1]`.
  have hflank_eq : ∀ {a b f g : Site 2}, (hypercubicLattice 2).Adj f g →
      sharedPrimalEdge f g = s(a, b) → b ∉ C.support →
      windWalk C f = windWalk C ![b 0, b 1] ∧ windWalk C g = windWalk C ![b 0, b 1] := by
    intro a b f g hadj hsh hb
    obtain ⟨hSW, hSE, hNW⟩ := hfour_faces b hb
    have hmem_b : b ∈ sharedPrimalEdge f g := by rw [hsh]; exact Sym2.mem_mk_right _ _
    have hstep :
        (f 0 = g 0 ∧ (g 1 = f 1 + 1 ∨ f 1 = g 1 + 1)) ∨
        (f 1 = g 1 ∧ (g 0 = f 0 + 1 ∨ f 0 = g 0 + 1)) := by
      rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj; omega
    have hcheck : ∀ p : Site 2, (p = ![b 0 - 1, b 1 - 1] ∨ p = ![b 0, b 1 - 1] ∨
        p = ![b 0 - 1, b 1] ∨ p = ![b 0, b 1]) → windWalk C p = windWalk C ![b 0, b 1] := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact hSW
      · exact hSE
      · exact hNW
      · rfl
    have hfg_inc : ∀ p : Site 2, (p 0 = b 0 ∨ p 0 = b 0 - 1) → (p 1 = b 1 ∨ p 1 = b 1 - 1) →
        windWalk C p = windWalk C ![b 0, b 1] := by
      intro p hp0 hp1
      apply hcheck
      rw [site2_eta p]
      rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1 <;> simp [h0, h1]
    unfold sharedPrimalEdge at hmem_b
    rcases hstep with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
    · simp only [hx, ↓reduceIte, Sym2.mem_iff] at hmem_b
      rcases hmem_b with h1 | h1 <;>
        (have hb0 := congrFun h1 0; have hb1 := congrFun h1 1;
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1;
         exact ⟨hfg_inc f (by omega) (by omega), hfg_inc g (by omega) (by omega)⟩)
    · simp only [hx, ↓reduceIte, Sym2.mem_iff] at hmem_b
      rcases hmem_b with h1 | h1 <;>
        (have hb0 := congrFun h1 0; have hb1 := congrFun h1 1;
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1;
         exact ⟨hfg_inc f (by omega) (by omega), hfg_inc g (by omega) (by omega)⟩)
    · have hne : f 0 ≠ g 0 := by omega
      simp only [hne, ↓reduceIte, Sym2.mem_iff] at hmem_b
      rcases hmem_b with h1 | h1 <;>
        (have hb0 := congrFun h1 0; have hb1 := congrFun h1 1;
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1;
         exact ⟨hfg_inc f (by omega) (by omega), hfg_inc g (by omega) (by omega)⟩)
    · have hne : f 0 ≠ g 0 := by omega
      simp only [hne, ↓reduceIte, Sym2.mem_iff] at hmem_b
      rcases hmem_b with h1 | h1 <;>
        (have hb0 := congrFun h1 0; have hb1 := congrFun h1 1;
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1;
         exact ⟨hfg_inc f (by omega) (by omega), hfg_inc g (by omega) (by omega)⟩)
  -- Adjacent vertices both outside `C.support` have equal `windWalk C`.
  have hadj_wind_eq : ∀ {a b : Site 2}, (hypercubicLattice 2).Adj a b →
      a ∉ C.support → b ∉ C.support → windWalk C ![a 0, a 1] = windWalk C ![b 0, b 1] := by
    intro a b hadj ha hb
    have hstep :
        (a 1 = b 1 ∧ (b 0 = a 0 + 1 ∨ a 0 = b 0 + 1)) ∨
        (a 0 = b 0 ∧ (b 1 = a 1 + 1 ∨ a 1 = b 1 + 1)) := by
      rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj; omega
    obtain ⟨_, hSEa, hNWa⟩ := hfour_faces a ha
    obtain ⟨_, hSEb, hNWb⟩ := hfour_faces b hb
    rcases hstep with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have : (![b 0 - 1, b 1] : Site 2) = ![a 0, a 1] := by
        ext i; fin_cases i <;> simp <;> omega
      rw [← this, hNWb]
    · have : (![a 0 - 1, a 1] : Site 2) = ![b 0, b 1] := by
        ext i; fin_cases i <;> simp <;> omega
      rw [← hNWa, this]
    · have : (![b 0, b 1 - 1] : Site 2) = ![a 0, a 1] := by
        ext i; fin_cases i <;> simp <;> omega
      rw [← this, hSEb]
    · have : (![a 0, a 1 - 1] : Site 2) = ![b 0, b 1] := by
        ext i; fin_cases i <;> simp <;> omega
      rw [← hSEa, this]
  -- `C.support ∩ S ⊆ Γ₀.support ∪ Γ₀'.support`.
  have hC_inter_S : ∀ w : Site 2, w ∈ C.support → w ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) →
      w ∈ Γ₀.support ∨ w ∈ Γ₀'.support := by
    intro w hw hrect
    rw [mem_rect] at hrect
    rw [SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.support_append,
      List.mem_append] at hw
    rcases hw with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
    · have hQ_supp : w ∈ Q.support := List.mem_of_mem_tail h3
      have hsupp_e : ∀ {u v : Site 2} (t : (hypercubicLattice 2).Walk u v) (x : Site 2),
          x ∈ t.support → x = v ∨ ∃ e ∈ t.edges, x ∈ e := by
        intro u v t
        induction t with
        | nil => intro x hx; exact Or.inl (by simpa using hx)
        | @cons p q r hpq rest ih =>
          intro x hx
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hr
          · exact Or.inr ⟨s(x, q), by simp, Sym2.mem_mk_left _ _⟩
          · rcases ih x hr with rfl | ⟨e, he, hxe⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨e, by simp [he], hxe⟩
      rcases hsupp_e Q w hQ_supp with rfl | ⟨e, he, hwe⟩
      · exact Or.inl (Γ₀.start_mem_support)
      · simp only [Q, SimpleGraph.Walk.edges_append, List.mem_append, Q1, Q2, Q3, Q4, Q5,
          mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at he
        rcases he with (((⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩) | ⟨t, ht1, ht2, rfl⟩) |
          (⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩))
        · rw [Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · have ht : t = 2 * (n : ℤ) := by simp at hrect; omega
            subst ht; exact Or.inr (Γ₀'.end_mem_support)
          · simp at hrect; omega
        · rw [Sym2.mem_iff] at hwe; rcases hwe with rfl | rfl <;> simp at hrect
        · rw [Sym2.mem_iff] at hwe; rcases hwe with rfl | rfl <;> simp at hrect
        · rw [Sym2.mem_iff] at hwe; rcases hwe with rfl | rfl <;> simp at hrect
        · rw [Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · simp at hrect; omega
          · have ht : t + 1 = 0 := by simp at hrect; omega
            rw [ht]; exact Or.inl (Γ₀.start_mem_support)
  -- Now take any horizontal crossing of `[0, 2n] × [0, 2n]`.
  intro ω ⟨u, v, ⟨p⟩⟩
  let pL : (hypercubicLattice 2).Walk u.1 v.1 :=
    p.map ⟨Subtype.val, fun {a b} h => by
      rw [openSubgraphInduce_adj, openSubgraph_adj] at h; exact h.1⟩
  have hpL_rect : ∀ w ∈ pL.support, w ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) := by
    intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩; exact x.2
  have hpL_open : ∀ e ∈ pL.edges, ω e = true := by
    intro e he
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.inductionOn with
    | _ x y =>
      have h := p.adj_of_mem_edges he'
      rw [openSubgraphInduce_adj, openSubgraph_adj] at h
      exact h.2
  -- `v ∉ C.support` because `v 0 = 2n > n`.
  have hv_notC : v.1 ∉ C.support := by
    intro hvC
    rcases hC_inter_S v.1 hvC v.2.1 with h1 | h2
    · have := hΓ₀_rect v.1 h1; rw [mem_rect] at this; have := v.2.2; omega
    · have := hΓ₀_rect (reflY n v.1) ((hΓ₀'_supp v.1).mp h2)
      rw [mem_rect] at this; simp [reflY] at this; have := v.2.2; omega
  have hwind_v : windWalk C ![v.1 0, v.1 1] = 1 := by
    have hv_rect := v.2.1; rw [mem_rect] at hv_rect
    rw [v.2.2]
    exact hwind_right (v.1 1) hv_rect.2.2.1 hv_rect.2.2.2
  -- `pL` must visit `C.support`.
  have hvis : ∃ x ∈ pL.support, x ∈ C.support := by
    by_contra hnone
    push Not at hnone
    have hwalk_eq : ∀ {a b : Site 2} (q : (hypercubicLattice 2).Walk a b),
        (∀ x ∈ q.support, x ∉ C.support) →
        windWalk C ![a 0, a 1] = windWalk C ![b 0, b 1] := by
      intro a b q
      induction q with
      | nil => intro _; rfl
      | @cons x y z hxy rest ih =>
        intro hq
        exact (hadj_wind_eq hxy (hq x (by simp)) (hq y (by simp))).trans
          (ih fun w hw => hq w (by simp [hw]))
    have huv := hwalk_eq pL hnone
    have hu_notC : u.1 ∉ C.support := hnone u.1 (pL.start_mem_support)
    have hNWu := (hfour_faces u.1 hu_notC).2.2
    have hu0 : u.1 0 = 0 := u.2.2
    have hwind_u : windWalk C ![u.1 0, u.1 1] = 0 := by
      rw [← hNWu, hu0]
      exact hwind_col_neg1 (u.1 1)
    rw [hwind_u, hwind_v] at huv
    exact absurd huv (by decide)
  -- Take the last visit `z ∈ C.support` along `pL`.
  obtain ⟨z, suf, hzC, htail_notC, hsuf_edges, hsuf_supp⟩ :=
    exists_last_visit pL (fun x => x ∈ C.support) hvis
  -- Every vertex in `suf.support.tail` has `windWalk C ![w 0, w 1] = 1`.
  have htail_wind : ∀ {a b : Site 2} (q : (hypercubicLattice 2).Walk a b),
      (∀ x ∈ q.support.tail, x ∉ C.support) → windWalk C ![b 0, b 1] = 1 →
      ∀ x ∈ q.support.tail, windWalk C ![x 0, x 1] = 1 := by
    intro a b q
    induction q with
    | nil => intro _ _ x hx; simp at hx
    | @cons x y r hxy rest ih =>
      intro hnt hrb w hw
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnt hw
      have hall : ∀ t ∈ rest.support, t ∉ C.support := hnt
      have hwalk_eq : ∀ {p₁ p₂ : Site 2} (t : (hypercubicLattice 2).Walk p₁ p₂),
          (∀ s ∈ t.support, s ∉ C.support) →
          windWalk C ![p₁ 0, p₁ 1] = windWalk C ![p₂ 0, p₂ 1] := by
        intro p₁ p₂ t
        induction t with
        | nil => intro _; rfl
        | @cons s₁ s₂ s₃ hs rest' ih' =>
          intro ht
          exact (hadj_wind_eq hs (ht s₁ (by simp)) (ht s₂ (by simp))).trans
            (ih' fun s hs' => ht s (by simp [hs']))
      cases rest with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        subst hw; exact hrb
      | @cons y' z' r' hyz rest' =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hrest
        · rw [hwalk_eq (SimpleGraph.Walk.cons hyz rest') hall, hrb]
        · exact ih (fun s hs => hall s (List.mem_of_mem_tail hs)) hrb w hrest
  -- Lift `suf` to `unrevGraph n W₀ ω`.
  have hsuf_unrev : ∀ {a b : Site 2} (q : (hypercubicLattice 2).Walk a b),
      (∀ x ∈ q.support, x ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ))) →
      (∀ e ∈ q.edges, ω e = true) →
      (∀ x ∈ q.support.tail, x ∉ C.support ∧ windWalk C ![x 0, x 1] = 1) →
      (unrevGraph n W₀ ω).Reachable a b := by
    intro a b q
    induction q with
    | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
    | @cons x y r hxy rest ih =>
      intro hrect hopen htail
      have hy_info : y ∉ C.support ∧ windWalk C ![y 0, y 1] = 1 :=
        htail y (by simp)
      have hedge_unrev : s(x, y) ∈ unrevEdges n W₀ := by
        rw [unrevEdges, Finset.mem_sdiff, Finset.mem_union]
        refine ⟨mem_rectEdgesFinset_of_mem (hrect x (by simp)) (hrect y (by simp)), ?_⟩
        rintro (hrev | hrev')
        · rw [revEdges, Finset.mem_image] at hrev
          rcases hrev with ⟨⟨f, g⟩, hfg, hEq⟩
          rw [Finset.mem_filter, Finset.mem_product] at hfg
          have hf1 := (hflank_eq hfg.2 hEq hy_info.1).1
          rw [hwind_W0 f hfg.1.1, hy_info.2] at hf1
          exact absurd hf1 (by decide)
        · rw [Finset.mem_image] at hrev'
          rcases hrev' with ⟨e0, he0, hEq⟩
          rw [revEdges, Finset.mem_image] at he0
          rcases he0 with ⟨⟨f, g⟩, hfg, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product] at hfg
          rw [← sharedPrimalEdge_reflYFace n hfg.2] at hEq
          have hf1 := (hflank_eq ((reflYFace_adj n _ _).mpr hfg.2) hEq hy_info.1).1
          rw [hwind_W0' f hfg.1.1, hy_info.2] at hf1
          exact absurd hf1 (by decide)
      have hstep : (unrevGraph n W₀ ω).Adj x y :=
        ⟨hrect x (by simp), hrect y (by simp), hxy, hedge_unrev, hopen s(x, y) (by simp)⟩
      exact hstep.reachable.trans (ih
        (fun w hw => hrect w (by simp [hw]))
        (fun e he => hopen e (by simp [he]))
        (fun w hw => htail w (by simp [List.mem_of_mem_tail hw])))
  have hreach : (unrevGraph n W₀ ω).Reachable z v.1 :=
    hsuf_unrev suf
      (fun w hw => hpL_rect w (hsuf_supp w hw))
      (fun e he => hpL_open e (hsuf_edges e he))
      (fun w hw => ⟨htail_notC w hw, htail_wind suf htail_notC hwind_v w hw⟩)
  rcases hC_inter_S z hzC (hpL_rect z (hsuf_supp z suf.start_mem_support)) with hz1 | hz2
  · exact Or.inl ⟨z, hz1, v.1, v.2, hreach⟩
  · exact Or.inr ⟨z, ⟨reflY n z, (hΓ₀'_supp z).mp hz2, reflY_invol n z⟩, v.1, v.2, hreach⟩

/-! ## Section 4: `F_R`, `F_L`, and the `3n × 2n` crossing lower bound `1 / 128` -/

/-- Event `F_R n`: `[0, n] × [0, n]` has an open vertical crossing connected in `[0, 2n] × [0, 2n]`
to the right side `{2n} × [0, 2n]`. -/
private def F_R (n : ℕ) : Set (ConfigSpace (Sym2 (Site 2))) :=
  {ω | ∃ (xB : bottomSide 0 (n : ℤ) 0 (n : ℤ)) (yT : topSide 0 (n : ℤ) 0 (n : ℤ))
         (z : Site 2) (hzB : z ∈ rect 0 (n : ℤ) 0 (n : ℤ))
         (hzS : z ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)))
         (wR : Box.rightSide 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ))),
       ConnectedWithin 2 ω (rect 0 (n : ℤ) 0 (n : ℤ))
         ⟨xB, Box.bottomSide_subset xB.2⟩ ⟨yT, Box.topSide_subset yT.2⟩ ∧
       ConnectedWithin 2 ω (rect 0 (n : ℤ) 0 (n : ℤ))
         ⟨xB, Box.bottomSide_subset xB.2⟩ ⟨z, hzB⟩ ∧
       ConnectedWithin 2 ω (rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)))
         ⟨z, hzS⟩ ⟨wR, Box.rightSide_subset wR.2⟩}

private lemma F_R_isIncreasing (n : ℕ) : IsIncreasing (F_R n) := by
  intro ω₁ ω₂ hle ⟨xB, yT, z, hzB, hzS, wR, h1, h2, h3⟩
  have hmono : ∀ (R : Set (Site 2)) {a b : R},
      ConnectedWithin 2 ω₁ R a b → ConnectedWithin 2 ω₂ R a b := fun R _ _ hc =>
    hc.map ⟨id, fun {p q} hpq => by
      rw [openSubgraphInduce_adj, openSubgraph_adj] at hpq ⊢
      refine ⟨hpq.1, ?_⟩
      have := hle s(p.1, q.1); rw [hpq.2] at this
      cases h : ω₂ s(p.1, q.1) with
      | true => exact h
      | false => rw [h] at this; exact ((show ¬ (true ≤ false) by decide) this).elim⟩
  exact ⟨xB, yT, z, hzB, hzS, wR, hmono _ h1, hmono _ h2, hmono _ h3⟩

private lemma dependsOn_F_R (n : ℕ) :
    StatMech.DependsOn (F_R n) (rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) : Set _) := by
  intro ω ω' hagree
  have hB : openSubgraphInduce 2 ω (rect 0 (n : ℤ) 0 (n : ℤ)) =
      openSubgraphInduce 2 ω' (rect 0 (n : ℤ) 0 (n : ℤ)) := by
    ext x y
    rw [openSubgraphInduce_adj, openSubgraphInduce_adj, openSubgraph_adj, openSubgraph_adj]
    have hx := x.2; have hy := y.2; rw [mem_rect] at hx hy
    have hmem : s(x.1, y.1) ∈ (rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) : Set _) :=
      mem_rectEdgesFinset_of_mem (by rw [mem_rect]; omega) (by rw [mem_rect]; omega)
    rw [hagree _ hmem]
  have hS : openSubgraphInduce 2 ω (rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ))) =
      openSubgraphInduce 2 ω' (rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ))) := by
    ext x y
    rw [openSubgraphInduce_adj, openSubgraphInduce_adj, openSubgraph_adj, openSubgraph_adj]
    have hmem : s(x.1, y.1) ∈ (rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) : Set _) :=
      mem_rectEdgesFinset_of_mem x.2 y.2
    rw [hagree _ hmem]
  simp only [F_R, Set.mem_ofPred_eq, ConnectedWithin, hB, hS]

private lemma halfMeasure_F_R_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 8 : ℝ) ≤ halfMeasure.real (F_R n) := by
  classical
  have hpart : ∀ W₀ ∈ validClusters n,
      ∃ E : Set (ConfigSpace (Sym2 (Site 2))),
        MeasurableSet E ∧
        (clusterEvent n W₀ ∩ E ⊆ F_R n) ∧
        halfMeasure.real (clusterEvent n W₀ ∩ E) =
          halfMeasure.real (clusterEvent n W₀) * halfMeasure.real E ∧
        (1 / 4 : ℝ) ≤ halfMeasure.real E := by
    intro W₀ hW
    obtain ⟨a₀, a₁, ha0, ha0n, ha1, ha1n, Γ₀, hΓ₀_rect, hΓ₀_edge⟩ :=
      exists_boundaryWalk_of_validCluster hn hW
    let A : Set (Site 2) := {x | x ∈ Γ₀.support}
    let E := unrevReachRight n W₀ A
    let E' := unrevReachRight n W₀ (reflY n '' A)
    have hE_dep := dependsOn_unrevReachRight n W₀ A
    have hE'_dep := dependsOn_unrevReachRight n W₀ (reflY n '' A)
    have hE_meas : MeasurableSet E := measurableSet_of_dependsOn_finset hE_dep
    have hsym : halfMeasure.real E' = halfMeasure.real E := by
      have hpre : E' = reflYConfig n ⁻¹' E := (preimage_reflYConfig_unrevReachRight n W₀ A).symm
      rw [hpre]
      exact (reflYConfig_measurePreserving n).measureReal_preimage hE_meas.nullMeasurableSet
    -- `fkg_sqrt_trick` on `E` and `E'`.
    let Ev : Fin 2 → Set (ConfigSpace (Sym2 (Site 2))) := ![E, E']
    have hcov : horizontalCrossingEvent 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) ⊆ ⋃ i : Fin 2, Ev i := by
      have hsub := horizontalCrossing_subset_unrevReach_union hn hW ha0 ha0n ha1 ha1n
        Γ₀ hΓ₀_rect hΓ₀_edge
      intro ω hω
      rcases hsub hω with h1 | h2
      · exact Set.mem_iUnion.mpr ⟨0, h1⟩
      · exact Set.mem_iUnion.mpr ⟨1, h2⟩
    have hfkg := fkg_sqrt_trick (E := Sym2 (Site 2)) (ι := Fin 2) half_le_one
      (unrevEdges n W₀) Ev (halfMeasure.real E)
      (fun i => by
        fin_cases i
        · exact hE_dep
        · exact hE'_dep)
      (fun i => by
        fin_cases i
        · exact unrevReachRight_isIncreasing n W₀ A
        · exact unrevReachRight_isIncreasing n W₀ _)
      (fun i => by
        fin_cases i
        · rfl
        · rw [← halfMeasure_eq]; exact hsym)
    rw [← halfMeasure_eq, Fintype.card_fin] at hfkg
    have hunion_ge : (1 / 2 : ℝ) ≤ halfMeasure.real (⋃ i : Fin 2, Ev i) :=
      (halfMeasure_horizontalCrossing_square_ge_half (2 * n)).trans
        (measureReal_mono hcov (measure_ne_top halfMeasure _))
    have hE_le1 : halfMeasure.real E ≤ 1 := by simp
    have hE_ge : (1 / 4 : ℝ) ≤ halfMeasure.real E := by nlinarith
    -- Independence of `clusterEvent n W₀` and `E`.
    have hind : halfMeasure.real (clusterEvent n W₀ ∩ E) =
        halfMeasure.real (clusterEvent n W₀) * halfMeasure.real E := by
      rw [halfMeasure_eq]
      exact indep_cylinder_inf (2⁻¹ : ℝ≥0) half_le_one _ _ (revEdges n W₀) (unrevEdges n W₀)
        (disjoint_revEdges_unrevEdges n W₀)
        (ih_indicator_dependsOn_of_event (dependsOn_clusterEvent n W₀))
        (ih_indicator_dependsOn_of_event hE_dep)
    -- Deterministic inclusion `clusterEvent n W₀ ∩ E ⊆ F_R n`.
    have hsubF : clusterEvent n W₀ ∩ E ⊆ F_R n := by
      intro ω ⟨hωC, z, hzΓ, wR, hwR, ⟨q⟩⟩
      have hΓ₀_open : ∀ e ∈ Γ₀.edges, ω e = true := by
        intro e he
        obtain ⟨f, hf, g, hg, hgW, hadj, rfl⟩ := hΓ₀_edge e he
        exact clusterEvent_boundary_open hωC hf hg hgW hadj
      have hliftB : ∀ {a b : Site 2} (t : (hypercubicLattice 2).Walk a b),
          (∀ x ∈ t.support, x ∈ rect 0 (n : ℤ) 0 (n : ℤ)) →
          (∀ e ∈ t.edges, ω e = true) →
          ∀ (ha : a ∈ rect 0 (n : ℤ) 0 (n : ℤ)) (hb : b ∈ rect 0 (n : ℤ) 0 (n : ℤ)),
          ConnectedWithin 2 ω (rect 0 (n : ℤ) 0 (n : ℤ)) ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b t
        induction t with
        | nil => intro _ _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons x y r hxy rest ih =>
          intro hrect hopen hx hr
          have hy : y ∈ rect 0 (n : ℤ) 0 (n : ℤ) := hrect y (by simp)
          have hstep : (openSubgraphInduce 2 ω (rect 0 (n : ℤ) 0 (n : ℤ))).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
            rw [openSubgraphInduce_adj, openSubgraph_adj]
            exact ⟨hxy, hopen s(x, y) (by simp)⟩
          exact hstep.reachable.trans (ih (fun w hw => hrect w (by simp [hw]))
            (fun e he => hopen e (by simp [he])) hy hr)
      have hxB : (![a₀, 0] : Site 2) ∈ bottomSide 0 (n : ℤ) 0 (n : ℤ) :=
        ⟨hΓ₀_rect _ Γ₀.start_mem_support, rfl⟩
      have hyT : (![a₁, (n : ℤ)] : Site 2) ∈ topSide 0 (n : ℤ) 0 (n : ℤ) :=
        ⟨hΓ₀_rect _ Γ₀.end_mem_support, rfl⟩
      have hzB : z ∈ rect 0 (n : ℤ) 0 (n : ℤ) := hΓ₀_rect z hzΓ
      have hzS : z ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) := by
        rw [mem_rect] at hzB ⊢; omega
      have hconn1 : ConnectedWithin 2 ω (rect 0 (n : ℤ) 0 (n : ℤ))
          ⟨![a₀, 0], hxB.1⟩ ⟨![a₁, (n : ℤ)], hyT.1⟩ :=
        hliftB Γ₀ hΓ₀_rect hΓ₀_open hxB.1 hyT.1
      have hconn2 : ConnectedWithin 2 ω (rect 0 (n : ℤ) 0 (n : ℤ))
          ⟨![a₀, 0], hxB.1⟩ ⟨z, hzB⟩ := by
        let pref := Γ₀.takeUntil z hzΓ
        exact hliftB pref
          (fun w hw => hΓ₀_rect w (Γ₀.support_takeUntil_subset_support hzΓ hw))
          (fun e he => hΓ₀_open e (Γ₀.edges_takeUntil_subset_edges hzΓ he))
          hxB.1 hzB
      have hconn3 : ConnectedWithin 2 ω (rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)))
          ⟨z, hzS⟩ ⟨wR, Box.rightSide_subset hwR⟩ := by
        have hliftS : ∀ {a b : Site 2} (t : (unrevGraph n W₀ ω).Walk a b)
            (ha : a ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)))
            (hb : b ∈ rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ))),
            ConnectedWithin 2 ω (rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ))) ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b t
          induction t with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons x y r hxy rest ih =>
            intro hx hr
            have hstep : (openSubgraphInduce 2 ω (rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)))).Adj
                ⟨x, hx⟩ ⟨y, hxy.2.1⟩ := by
              rw [openSubgraphInduce_adj, openSubgraph_adj]
              exact ⟨hxy.2.2.1, hxy.2.2.2.2⟩
            exact hstep.reachable.trans (ih hxy.2.1 hr)
        exact hliftS q hzS (Box.rightSide_subset hwR)
      exact ⟨⟨![a₀, 0], hxB⟩, ⟨![a₁, (n : ℤ)], hyT⟩, z, hzB, hzS, ⟨wR, hwR⟩,
        hconn1, hconn2, hconn3⟩
    exact ⟨E, hE_meas, hsubF, hind, hE_ge⟩
  choose E hE_meas hsubF hind hE_ge using hpart
  -- Pairwise disjointness and finite union sum.
  have hdisjC : PairwiseDisjoint (validClusters n : Set (Finset (Site 2)))
      (fun W₀ => clusterEvent n W₀) := by
    intro W₁ _ W₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hdisjCE : PairwiseDisjoint (validClusters n : Set (Finset (Site 2)))
      (fun W₀ => if h : W₀ ∈ validClusters n then clusterEvent n W₀ ∩ E W₀ h else ∅) := by
    intro W₁ h1 W₂ h2 hne
    have h1' : W₁ ∈ validClusters n := h1
    have h2' : W₂ ∈ validClusters n := h2
    simp only [Function.onFun, h1', h2', ↓reduceDIte]
    exact (hdisjC h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeasC : ∀ W₀ ∈ validClusters n, MeasurableSet (clusterEvent n W₀) := fun W₀ _ =>
    measurableSet_of_dependsOn_finset (dependsOn_clusterEvent n W₀)
  have hmeasCE : ∀ W₀ ∈ validClusters n,
      MeasurableSet (if h : W₀ ∈ validClusters n then clusterEvent n W₀ ∩ E W₀ h else ∅) := by
    intro W₀ hW
    simp only [hW, ↓reduceDIte]
    exact (hmeasC W₀ hW).inter (hE_meas W₀ hW)
  have hunion_sub : (⋃ W₀ ∈ validClusters n,
      if h : W₀ ∈ validClusters n then clusterEvent n W₀ ∩ E W₀ h else ∅) ⊆ F_R n := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    rcases hω with ⟨W₀, hW, hmem⟩
    simp only [hW, ↓reduceDIte] at hmem
    exact hsubF W₀ hW hmem
  have hV_sub : verticalCrossingEvent 0 (n : ℤ) 0 (n : ℤ) ⊆
      ⋃ W₀ ∈ validClusters n, clusterEvent n W₀ := by
    intro ω hV
    exact Set.mem_iUnion₂.mpr ⟨leftDualCluster n ω,
      leftDualCluster_mem_validClusters hn hV, rfl⟩
  have hsumCE : halfMeasure.real (⋃ W₀ ∈ validClusters n,
      if h : W₀ ∈ validClusters n then clusterEvent n W₀ ∩ E W₀ h else ∅) =
      ∑ W₀ ∈ validClusters n,
        halfMeasure.real (if h : W₀ ∈ validClusters n then clusterEvent n W₀ ∩ E W₀ h else ∅) :=
    measureReal_biUnion_finset hdisjCE (fun W₀ hW => hmeasCE W₀ hW)
  have hsumC : halfMeasure.real (⋃ W₀ ∈ validClusters n, clusterEvent n W₀) =
      ∑ W₀ ∈ validClusters n, halfMeasure.real (clusterEvent n W₀) :=
    measureReal_biUnion_finset hdisjC hmeasC
  have hstep_sum :
      (1 / 4 : ℝ) * ∑ W₀ ∈ validClusters n, halfMeasure.real (clusterEvent n W₀) ≤
      ∑ W₀ ∈ validClusters n,
        halfMeasure.real (if h : W₀ ∈ validClusters n then clusterEvent n W₀ ∩ E W₀ h else ∅) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun W₀ hW => ?_
    simp only [hW, ↓reduceDIte]
    rw [hind W₀ hW]
    have hnn : 0 ≤ halfMeasure.real (clusterEvent n W₀) := measureReal_nonneg
    nlinarith [hE_ge W₀ hW]
  have hV_ge : (1 / 2 : ℝ) ≤ halfMeasure.real (verticalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) :=
    halfMeasure_verticalCrossing_square_ge_half n
  have hV_le_U : halfMeasure.real (verticalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) ≤
      halfMeasure.real (⋃ W₀ ∈ validClusters n, clusterEvent n W₀) :=
    measureReal_mono hV_sub (measure_ne_top halfMeasure _)
  have hU_le_F : halfMeasure.real (⋃ W₀ ∈ validClusters n,
      if h : W₀ ∈ validClusters n then clusterEvent n W₀ ∩ E W₀ h else ∅) ≤
      halfMeasure.real (F_R n) :=
    measureReal_mono hunion_sub (measure_ne_top halfMeasure _)
  linarith

/-- **3 × 2 crossing bound (Step 4):** for every `n ≥ 1`,
`ℙ_{1/2}(HorizontalCrossing [0, 3n] × [0, 2n]) ≥ 1 / 128`. -/
theorem halfMeasure_horizontalCrossing_three_two_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 128 : ℝ) ≤ halfMeasure.real (horizontalCrossingEvent 0 (3 * (n : ℤ)) 0 (2 * (n : ℤ))) := by
  let FL := reflXConfig n ⁻¹' F_R n
  have hFL_inc : IsIncreasing FL := by
    intro ω₁ ω₂ hle hω₁
    exact F_R_isIncreasing n (fun e => hle _) hω₁
  have hFL_dep :
      StatMech.DependsOn FL (rectEdgesFinset (-(n : ℤ)) (n : ℤ) 0 (2 * (n : ℤ)) : Set _) := by
    intro ω ω' hagree
    have hagree' : agreeOn (rectEdgesFinset 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) : Set _)
        (reflXConfig n ω) (reflXConfig n ω') := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      dsimp only at hu hv
      rw [mem_rectFinset, mem_rect] at hu hv
      have he' : (reflXEdge n).symm s(u, v) ∈
          (rectEdgesFinset (-(n : ℤ)) (n : ℤ) 0 (2 * (n : ℤ)) : Set _) :=
        mem_rectEdgesFinset_of_mem
          (by rw [mem_rect]; simp [reflX]; omega)
          (by rw [mem_rect]; simp [reflX]; omega)
      exact hagree _ he'
    exact dependsOn_F_R n (reflXConfig n ω) (reflXConfig n ω') hagree'
  have hFR_meas : MeasurableSet (F_R n) := measurableSet_of_dependsOn_finset (dependsOn_F_R n)
  have hFL_ge : (1 / 8 : ℝ) ≤ halfMeasure.real FL := by
    have heq := (reflXConfig_measurePreserving n).measureReal_preimage hFR_meas.nullMeasurableSet
    rw [heq]; exact halfMeasure_F_R_ge hn
  have hFR_ge : (1 / 8 : ℝ) ≤ halfMeasure.real (F_R n) := halfMeasure_F_R_ge hn
  have hHB_ge : (1 / 2 : ℝ) ≤ halfMeasure.real (horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) :=
    halfMeasure_horizontalCrossing_square_ge_half n
  -- Deterministic gluing `FL ∩ F_R n ∩ H(B) ⊆ H([-n, 2n] × [0, 2n])`.
  have hglue : FL ∩ F_R n ∩ horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ) ⊆
      horizontalCrossingEvent (-(n : ℤ)) (2 * (n : ℤ)) 0 (2 * (n : ℤ)) := by
    intro ω ⟨⟨hL, hR⟩, hH⟩
    rcases hL with ⟨xB1', yT1', z1', hzB1', hzS1', wR1', hc1', hc2', hc3'⟩
    rcases hR with ⟨xB2, yT2, z2, hzB2, hzS2, wR2, hc1, hc2, hc3⟩
    rcases hH with ⟨uL, uR, hHconn⟩
    -- Pull back `reflXConfig n ω` witnesses along `reflX n` to `ω`.
    have hmap_refl : ∀ {a b c d : ℤ} {x y : rect a b c d},
        ConnectedWithin 2 (reflXConfig n ω) (rect a b c d) x y →
        ConnectedWithin 2 ω (rect ((n : ℤ) - b) ((n : ℤ) - a) c d)
          ⟨reflX n x.1, by have := x.2; rw [mem_rect] at this ⊢; simp [reflX]; omega⟩
          ⟨reflX n y.1, by have := y.2; rw [mem_rect] at this ⊢; simp [reflX]; omega⟩ := by
      intro a b c d x y hconn
      let hom : openSubgraphInduce 2 (reflXConfig n ω) (rect a b c d) →g
          openSubgraphInduce 2 ω (rect ((n : ℤ) - b) ((n : ℤ) - a) c d) :=
        ⟨fun p => ⟨reflX n p.1, by have := p.2; rw [mem_rect] at this ⊢; simp [reflX]; omega⟩,
         fun {p q} hpq => by
          rw [openSubgraphInduce_adj, openSubgraph_adj] at hpq ⊢
          exact ⟨(reflX_adj n _ _).mpr hpq.1, hpq.2⟩⟩
      exact hconn.map hom
    have hB_eq : rect ((n : ℤ) - (n : ℤ)) ((n : ℤ) - 0) 0 (n : ℤ) = rect 0 (n : ℤ) 0 (n : ℤ) := by
      simp
    have hSL_eq : rect ((n : ℤ) - 2 * (n : ℤ)) ((n : ℤ) - 0) 0 (2 * (n : ℤ)) =
        rect (-(n : ℤ)) (n : ℤ) 0 (2 * (n : ℤ)) := by
      have : (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) := by ring
      simp [this]
    have hxB1_mem : reflX n xB1'.1 ∈ bottomSide 0 (n : ℤ) 0 (n : ℤ) := by
      refine ⟨by have := xB1'.2.1; rw [mem_rect] at this ⊢; simp [reflX]; omega,
        by simp [reflX, xB1'.2.2]⟩
    have hyT1_mem : reflX n yT1'.1 ∈ topSide 0 (n : ℤ) 0 (n : ℤ) := by
      refine ⟨by have := yT1'.2.1; rw [mem_rect] at this ⊢; simp [reflX]; omega,
        by simp [reflX, yT1'.2.2]⟩
    have hz1B : reflX n z1' ∈ rect 0 (n : ℤ) 0 (n : ℤ) := by
      rw [mem_rect] at hzB1' ⊢; simp [reflX]; omega
    have hz1SL : reflX n z1' ∈ rect (-(n : ℤ)) (n : ℤ) 0 (2 * (n : ℤ)) := by
      rw [mem_rect] at hzS1' ⊢; simp [reflX]; omega
    have hwL_mem : reflX n wR1'.1 ∈ leftSide (-(n : ℤ)) (n : ℤ) 0 (2 * (n : ℤ)) := by
      refine ⟨by have := wR1'.2.1; rw [mem_rect] at this ⊢; simp [reflX]; omega,
        by simp [reflX, wR1'.2.2]; ring⟩
    have hc1_L : ConnectedWithin 2 ω (rect 0 (n : ℤ) 0 (n : ℤ))
        ⟨reflX n xB1'.1, hxB1_mem.1⟩ ⟨reflX n yT1'.1, hyT1_mem.1⟩ :=
      connectedWithin_mono_set ω hB_eq.subset (hmap_refl hc1')
    have hc2_L : ConnectedWithin 2 ω (rect 0 (n : ℤ) 0 (n : ℤ))
        ⟨reflX n xB1'.1, hxB1_mem.1⟩ ⟨reflX n z1', hz1B⟩ :=
      connectedWithin_mono_set ω hB_eq.subset (hmap_refl hc2')
    have hc3_L : ConnectedWithin 2 ω (rect (-(n : ℤ)) (n : ℤ) 0 (2 * (n : ℤ)))
        ⟨reflX n z1', hz1SL⟩ ⟨reflX n wR1'.1, hwL_mem.1⟩ :=
      connectedWithin_mono_set ω hSL_eq.subset (hmap_refl hc3')
    -- Intersect both vertical crossings with the horizontal crossing of `B`.
    have hmeet := hvMeet_of_crossingSeparatesH ω 0 (n : ℤ) 0 (n : ℤ) 0 (n : ℤ)
      (crossingSeparatesH_of_crossingArcSides ω 0 (n : ℤ) 0 (n : ℤ) 0 (n : ℤ)
        (jec_crossingArcSides ω (by omega : (0 : ℤ) < (n : ℤ)) (by omega)))
    obtain ⟨p1, hp1B, hp1B', hup1, hbp1⟩ := hmeet le_rfl (by omega) le_rfl
      uL uR hHconn ⟨reflX n xB1'.1, hxB1_mem⟩ ⟨reflX n yT1'.1, hyT1_mem⟩ hc1_L
    obtain ⟨p2, hp2B, hp2B', hup2, hbp2⟩ := hmeet le_rfl (by omega) le_rfl
      uL uR hHconn xB2 yT2 hc1
    -- Lift all paths into `R := rect (-n) (2n) 0 (2n)` and chain them.
    let R := rect (-(n : ℤ)) (2 * (n : ℤ)) 0 (2 * (n : ℤ))
    have hB_R : rect 0 (n : ℤ) 0 (n : ℤ) ⊆ R := fun x hx => by
      rw [mem_rect] at hx ⊢; omega
    have hSL_R : rect (-(n : ℤ)) (n : ℤ) 0 (2 * (n : ℤ)) ⊆ R := fun x hx => by
      rw [mem_rect] at hx ⊢; omega
    have hS_R : rect 0 (2 * (n : ℤ)) 0 (2 * (n : ℤ)) ⊆ R := fun x hx => by
      rw [mem_rect] at hx ⊢; omega
    have hwL_R : reflX n wR1'.1 ∈ leftSide (-(n : ℤ)) (2 * (n : ℤ)) 0 (2 * (n : ℤ)) :=
      ⟨hSL_R hwL_mem.1, hwL_mem.2⟩
    have hwR_R : wR2.1 ∈ Box.rightSide (-(n : ℤ)) (2 * (n : ℤ)) 0 (2 * (n : ℤ)) :=
      ⟨hS_R wR2.2.1, wR2.2.2⟩
    refine ⟨⟨reflX n wR1'.1, hwL_R⟩, ⟨wR2.1, hwR_R⟩, ?_⟩
    have s1 := connectedWithin_mono_set ω hSL_R hc3_L.symm
    have s2 := connectedWithin_mono_set ω hB_R hc2_L.symm
    have s3 := connectedWithin_mono_set ω hB_R hbp1
    have s4 := connectedWithin_mono_set ω hB_R hup1.symm
    have s5 := connectedWithin_mono_set ω hB_R hup2
    have s6 := connectedWithin_mono_set ω hB_R hbp2.symm
    have s7 := connectedWithin_mono_set ω hB_R hc2
    have s8 := connectedWithin_mono_set ω hS_R hc3
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
  -- Harris–FKG on `rectEdgesFinset (-n) (2n) 0 (2n)`.
  let F := rectEdgesFinset (-(n : ℤ)) (2 * (n : ℤ)) 0 (2 * (n : ℤ))
  have hFL_F : StatMech.DependsOn FL (F : Set _) :=
    hFL_dep.mono (Finset.coe_subset.mpr (rectEdgesFinset_mono le_rfl (by omega) le_rfl le_rfl))
  have hFR_F : StatMech.DependsOn (F_R n) (F : Set _) :=
    (dependsOn_F_R n).mono
      (Finset.coe_subset.mpr (rectEdgesFinset_mono (by omega) le_rfl le_rfl le_rfl))
  have hHB_F :
      StatMech.DependsOn (Box.horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) (F : Set _) :=
    (dependsOn_horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)).mono
      (Finset.coe_subset.mpr (rectEdgesFinset_mono (by omega) (by omega) le_rfl (by omega)))
  have h1 : halfMeasure.real FL * halfMeasure.real (F_R n) ≤ halfMeasure.real (FL ∩ F_R n) := by
    rw [halfMeasure_eq]
    exact ih_harris_of_finite_dependsOn half_le_one F hFL_F hFR_F hFL_inc (F_R_isIncreasing n)
  have h2 : halfMeasure.real (FL ∩ F_R n) *
      halfMeasure.real (horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) ≤
      halfMeasure.real (FL ∩ F_R n ∩ horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) := by
    rw [halfMeasure_eq]
    exact ih_harris_of_finite_dependsOn half_le_one F (ih_dependsOn_inter hFL_F hFR_F) hHB_F
      (IsIncreasing.inter hFL_inc (F_R_isIncreasing n))
      (horizontalCrossingEvent_isIncreasing 0 (n : ℤ) 0 (n : ℤ))
  have h3 := measureReal_mono hglue (measure_ne_top halfMeasure _)
  have htrans := cti_horizontalCrossing_translation_invariant
    (-(n : ℤ)) (2 * (n : ℤ)) 0 (2 * (n : ℤ)) ![(n : ℤ), 0]
    (measurableSet_horizontalCrossingEvent _ _ _ _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_add_cancel, add_zero] at htrans
  have h3n : 2 * (n : ℤ) + (n : ℤ) = 3 * (n : ℤ) := by ring
  rw [h3n] at htrans
  rw [htrans]
  have h1' : (1 / 64 : ℝ) ≤ halfMeasure.real (FL ∩ F_R n) := by nlinarith
  nlinarith [measureReal_nonneg (μ := halfMeasure)
    (s := horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ))]

/-! ## Section 5: Aspect-ratio induction and main RSW theorems -/

/-- Gluing `[0, 3m] × [0, 2m]` twice yields `ℙ_{1/2}(H([0, 6m] × [0, 2m])) ≥ 1 / 2^31`. -/
private lemma halfMeasure_horizontalCrossing_six_two_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 ^ 31 : ℝ) ≤
      halfMeasure.real (horizontalCrossingEvent 0 (6 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
  have h32 : (1 / 128 : ℝ) ≤
      halfMeasure.real (horizontalCrossingEvent 0 (3 * (m : ℤ)) 0 (2 * (m : ℤ))) :=
    halfMeasure_horizontalCrossing_three_two_ge hm
  have hsqV : (1 / 2 : ℝ) ≤
      halfMeasure.real (verticalCrossingEvent 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))) :=
    halfMeasure_verticalCrossing_square_ge_half (2 * m)
  -- Step 1: glue `[0, 3m]` and `[m, 4m]` across `[m, 3m]` → `[0, 4m] × [0, 2m] ≥ 1 / 2^15`.
  have hR1 : halfMeasure.real (horizontalCrossingEvent (m : ℤ) (4 * (m : ℤ)) 0 (2 * (m : ℤ))) =
      halfMeasure.real (horizontalCrossingEvent 0 (3 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
    have h := cti_horizontalCrossing_translation_invariant 0 (3 * (m : ℤ)) 0 (2 * (m : ℤ))
      ![(m : ℤ), 0] (measurableSet_horizontalCrossingEvent _ _ _ _)
    simpa [show (0 : ℤ) + (m : ℤ) = m by ring, show 3 * (m : ℤ) + (m : ℤ) = 4 * (m : ℤ) by ring]
      using h
  have hV1 : halfMeasure.real (verticalCrossingEvent (m : ℤ) (3 * (m : ℤ)) 0 (2 * (m : ℤ))) =
      halfMeasure.real (verticalCrossingEvent 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
    have h := cti_verticalCrossing_translation_invariant 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))
      ![(m : ℤ), 0] (measurableSet_verticalCrossingEvent _ _ _ _)
    simpa [show (0 : ℤ) + (m : ℤ) = m by ring, show 2 * (m : ℤ) + (m : ℤ) = 3 * (m : ℤ) by ring]
      using h
  have h42 : (1 / 2 ^ 15 : ℝ) ≤
      halfMeasure.real (horizontalCrossingEvent 0 (4 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
    have hg := halfMeasure_strip_glue (a := 0) (m := (m : ℤ)) (m' := 3 * (m : ℤ))
      (b := 4 * (m : ℤ)) (c := 0) (d := 2 * (m : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hR1, hV1] at hg
    have hm1 : (1 / 128 : ℝ) * (1 / 2) ≤
        halfMeasure.real (horizontalCrossingEvent 0 (3 * (m : ℤ)) 0 (2 * (m : ℤ))) *
        halfMeasure.real (verticalCrossingEvent 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))) :=
      mul_le_mul h32 hsqV (by norm_num) (by linarith)
    have hm2 : (1 / 128 : ℝ) * (1 / 2) * (1 / 128) ≤
        halfMeasure.real (horizontalCrossingEvent 0 (3 * (m : ℤ)) 0 (2 * (m : ℤ))) *
        halfMeasure.real (verticalCrossingEvent 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))) *
        halfMeasure.real (horizontalCrossingEvent 0 (3 * (m : ℤ)) 0 (2 * (m : ℤ))) :=
      mul_le_mul hm1 h32 (by norm_num) (by positivity)
    have : (1 / 128 : ℝ) * (1 / 2) * (1 / 128) = 1 / 2 ^ 15 := by norm_num
    linarith
  -- Step 2: glue `[0, 4m]` and `[2m, 6m]` across `[2m, 4m]` → `[0, 6m] × [0, 2m] ≥ 1 / 2^31`.
  have hR2 : halfMeasure.real
      (horizontalCrossingEvent (2 * (m : ℤ)) (6 * (m : ℤ)) 0 (2 * (m : ℤ))) =
      halfMeasure.real (horizontalCrossingEvent 0 (4 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
    have h := cti_horizontalCrossing_translation_invariant 0 (4 * (m : ℤ)) 0 (2 * (m : ℤ))
      ![2 * (m : ℤ), 0] (measurableSet_horizontalCrossingEvent _ _ _ _)
    simpa [show (0 : ℤ) + 2 * (m : ℤ) = 2 * (m : ℤ) by ring,
      show 4 * (m : ℤ) + 2 * (m : ℤ) = 6 * (m : ℤ) by ring] using h
  have hV2 : halfMeasure.real
      (verticalCrossingEvent (2 * (m : ℤ)) (4 * (m : ℤ)) 0 (2 * (m : ℤ))) =
      halfMeasure.real (verticalCrossingEvent 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))) := by
    have h := cti_verticalCrossing_translation_invariant 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))
      ![2 * (m : ℤ), 0] (measurableSet_verticalCrossingEvent _ _ _ _)
    simpa [show (0 : ℤ) + 2 * (m : ℤ) = 2 * (m : ℤ) by ring,
      show 2 * (m : ℤ) + 2 * (m : ℤ) = 4 * (m : ℤ) by ring] using h
  have hg2 := halfMeasure_strip_glue (a := 0) (m := 2 * (m : ℤ)) (m' := 4 * (m : ℤ))
    (b := 6 * (m : ℤ)) (c := 0) (d := 2 * (m : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hR2, hV2] at hg2
  have hm3 : (1 / 2 ^ 15 : ℝ) * (1 / 2) ≤
      halfMeasure.real (horizontalCrossingEvent 0 (4 * (m : ℤ)) 0 (2 * (m : ℤ))) *
      halfMeasure.real (verticalCrossingEvent 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))) :=
    mul_le_mul h42 hsqV (by norm_num) (by linarith)
  have hm4 : (1 / 2 ^ 15 : ℝ) * (1 / 2) * (1 / 2 ^ 15) ≤
      halfMeasure.real (horizontalCrossingEvent 0 (4 * (m : ℤ)) 0 (2 * (m : ℤ))) *
      halfMeasure.real (verticalCrossingEvent 0 (2 * (m : ℤ)) 0 (2 * (m : ℤ))) *
      halfMeasure.real (horizontalCrossingEvent 0 (4 * (m : ℤ)) 0 (2 * (m : ℤ))) :=
    mul_le_mul hm3 h42 (by norm_num) (by positivity)
  have : (1 / 2 ^ 15 : ℝ) * (1 / 2) * (1 / 2 ^ 15) = 1 / 2 ^ 31 := by norm_num
  linarith

/-- Uniform 2 × 1 crossing lower bound for every `N : ℕ`:
`ℙ_{1/2}(HorizontalCrossing [0, 2N] × [0, N]) ≥ 1 / 2^31`. -/
theorem halfMeasure_horizontalCrossing_two_one_ge (N : ℕ) :
    (1 / 2 ^ 31 : ℝ) ≤
      halfMeasure.real (horizontalCrossingEvent 0 (2 * (N : ℤ)) 0 (N : ℤ)) := by
  by_cases hN0 : N = 0
  · subst hN0
    have h0 : Box.horizontalCrossingEvent 0 0 0 0 = Set.univ := by
      simpa using horizontalCrossingEvent_zero_width 0
    simp only [Nat.cast_zero, mul_zero, h0, probReal_univ]
    norm_num
  · by_cases hN1 : N = 1
    · subst hN1
      have hseg := halfMeasure_horizontalCrossing_segment_ge 2
      have hsub : horizontalCrossingEvent 0 (2 : ℤ) 0 0 ⊆
          horizontalCrossingEvent 0 (2 * (1 : ℤ)) 0 (1 : ℤ) := by
        intro ω ⟨u, v, hconn⟩
        have hsubR : rect 0 (2 : ℤ) 0 0 ⊆ rect 0 (2 * (1 : ℤ)) 0 (1 : ℤ) := fun x hx => by
          rw [mem_rect] at hx ⊢; omega
        exact ⟨⟨u.1, hsubR u.2.1, u.2.2⟩, ⟨v.1, hsubR v.2.1, by simp [v.2.2]⟩,
          connectedWithin_mono_set ω hsubR hconn⟩
      have hmono := measureReal_mono hsub (measure_ne_top halfMeasure _)
      have h21 : (2 * (1 : ℤ)) = 2 := by ring
      rw [h21] at hmono
      norm_num at hseg ⊢
      linarith
    · let m : ℕ := N / 2
      have hm : 1 ≤ m := by omega
      have h6m := halfMeasure_horizontalCrossing_six_two_ge hm
      have hsubH : horizontalCrossingEvent 0 (6 * (m : ℤ)) 0 (2 * (m : ℤ)) ⊆
          horizontalCrossingEvent 0 (6 * (m : ℤ)) 0 (N : ℤ) := by
        intro ω ⟨u, v, hconn⟩
        have hsubR : rect 0 (6 * (m : ℤ)) 0 (2 * (m : ℤ)) ⊆ rect 0 (6 * (m : ℤ)) 0 (N : ℤ) :=
          fun x hx => by rw [mem_rect] at hx ⊢; omega
        exact ⟨⟨u.1, hsubR u.2.1, u.2.2⟩, ⟨v.1, hsubR v.2.1, v.2.2⟩,
          connectedWithin_mono_set ω hsubR hconn⟩
      have h1 := measureReal_mono hsubH (measure_ne_top halfMeasure _)
      have h2 := bxa_horizontalCrossing_real_mono_width
        (a := 2 * (N : ℤ)) (a' := 6 * (m : ℤ)) (b := (N : ℤ)) (by omega) (by omega)
      linarith

/-- Uniform `k × 1` crossing lower bound for every integer aspect ratio `k ≥ 1` and all `N : ℕ`. -/
theorem exists_horizontalCrossing_int_aspect_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
      c ≤ halfMeasure.real (horizontalCrossingEvent 0 ((k : ℤ) * (N : ℤ)) 0 (N : ℤ)) := by
  induction k with
  | zero =>
    refine ⟨1, by norm_num, fun N => ?_⟩
    simp [horizontalCrossingEvent_zero_width]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨1 / 2, by norm_num, fun N => ?_⟩
      simpa using halfMeasure_horizontalCrossing_square_ge_half N
    · obtain ⟨ck, hck_pos, hck⟩ := ih
      refine ⟨ck * (1 / 2) * (1 / 2 ^ 31), by positivity, fun N => ?_⟩
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have h0 : Box.horizontalCrossingEvent 0 0 0 0 = Set.univ := by
          simpa using horizontalCrossingEvent_zero_width 0
        simp only [Nat.cast_zero, mul_zero, h0, probReal_univ]
        have hck_le : ck ≤ 1 := by
          have := hck 0
          simp only [Nat.cast_zero, mul_zero, h0, probReal_univ] at this
          exact this
        nlinarith
      · have hL := hck N
        have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have hR : (1 / 2 ^ 31 : ℝ) ≤
            halfMeasure.real (horizontalCrossingEvent
              (((k - 1 : ℕ) : ℤ) * (N : ℤ)) (((k + 1 : ℕ) : ℤ) * (N : ℤ)) 0 (N : ℤ)) := by
          have h := cti_horizontalCrossing_translation_invariant
            0 (2 * (N : ℤ)) 0 (N : ℤ) ![((k - 1 : ℕ) : ℤ) * (N : ℤ), 0]
            (measurableSet_horizontalCrossingEvent _ _ _ _)
          have heq1 : (0 : ℤ) + ((k - 1 : ℕ) : ℤ) * (N : ℤ) = ((k - 1 : ℕ) : ℤ) * (N : ℤ) := by
            ring
          have heq2 : 2 * (N : ℤ) + ((k - 1 : ℕ) : ℤ) * (N : ℤ) =
              ((k + 1 : ℕ) : ℤ) * (N : ℤ) := by
            push_cast; rw [hk1]; ring
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, heq1, heq2] at h
          rw [h]
          exact halfMeasure_horizontalCrossing_two_one_ge N
        have hV : (1 / 2 : ℝ) ≤
            halfMeasure.real (verticalCrossingEvent
              (((k - 1 : ℕ) : ℤ) * (N : ℤ)) ((k : ℤ) * (N : ℤ)) 0 (N : ℤ)) := by
          have h := cti_verticalCrossing_translation_invariant
            0 (N : ℤ) 0 (N : ℤ) ![((k - 1 : ℕ) : ℤ) * (N : ℤ), 0]
            (measurableSet_verticalCrossingEvent _ _ _ _)
          have heq1 : (0 : ℤ) + ((k - 1 : ℕ) : ℤ) * (N : ℤ) = ((k - 1 : ℕ) : ℤ) * (N : ℤ) := by
            ring
          have heq2 : (N : ℤ) + ((k - 1 : ℕ) : ℤ) * (N : ℤ) = (k : ℤ) * (N : ℤ) := by
            rw [hk1]; ring
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, heq1, heq2] at h
          rw [h]
          exact halfMeasure_verticalCrossing_square_ge_half N
        have hglue := halfMeasure_strip_glue
          (a := 0) (m := ((k - 1 : ℕ) : ℤ) * (N : ℤ)) (m' := (k : ℤ) * (N : ℤ))
          (b := ((k + 1 : ℕ) : ℤ) * (N : ℤ)) (c := 0) (d := (N : ℤ))
          (by positivity)
          (by nlinarith [show ((k - 1 : ℕ) : ℤ) ≤ (k : ℤ) by omega])
          (by nlinarith [show (k : ℤ) ≤ ((k + 1 : ℕ) : ℤ) by omega])
          (by nlinarith [show (0 : ℤ) < (k : ℤ) by omega, show (0 : ℤ) < (N : ℤ) by omega])
          (by nlinarith [show ((k - 1 : ℕ) : ℤ) < ((k + 1 : ℕ) : ℤ) by omega,
            show (0 : ℤ) < (N : ℤ) by omega])
          (by omega)
        have hstep1 : ck * (1 / 2) ≤
            halfMeasure.real (horizontalCrossingEvent 0 ((k : ℤ) * (N : ℤ)) 0 (N : ℤ)) *
            halfMeasure.real (verticalCrossingEvent
              (((k - 1 : ℕ) : ℤ) * (N : ℤ)) ((k : ℤ) * (N : ℤ)) 0 (N : ℤ)) :=
          mul_le_mul hL hV (by norm_num) (by linarith)
        have hstep2 : ck * (1 / 2) * (1 / 2 ^ 31) ≤
            halfMeasure.real (horizontalCrossingEvent 0 ((k : ℤ) * (N : ℤ)) 0 (N : ℤ)) *
            halfMeasure.real (verticalCrossingEvent
              (((k - 1 : ℕ) : ℤ) * (N : ℤ)) ((k : ℤ) * (N : ℤ)) 0 (N : ℤ)) *
            halfMeasure.real (horizontalCrossingEvent
              (((k - 1 : ℕ) : ℤ) * (N : ℤ)) (((k + 1 : ℕ) : ℤ) * (N : ℤ)) 0 (N : ℤ)) :=
          mul_le_mul hstep1 hR (by norm_num) (by positivity)
        exact hstep2.trans hglue

/-- Exact equality between `bernoulliProductMeasure (1 / 2 : ℝ≥0) _` and `halfMeasure`. -/
lemma bernoulliProductMeasure_one_div_two_eq_halfMeasure :
    bernoulliProductMeasure (E := Sym2 (Site 2)) (1 / 2 : ℝ≥0) (by norm_num) = halfMeasure := by
  have hp : (1 / 2 : ℝ≥0) = (2⁻¹ : ℝ≥0) := by norm_num
  unfold halfMeasure
  congr 1

/-- **Russo–Seymour–Welsh theorem (lower bound / `P5`):** for every `α > 0`, there exists `c > 0`
such that `halfMeasure.real (boxCrossingEvent α n) ≥ c` for all `n : ℕ`. -/
theorem rsw_box_crossing_lower_halfMeasure : P5 (fun _ => halfMeasure.real) := by
  intro α hα
  let k : ℕ := ⌈α⌉₊ + 1
  obtain ⟨c, hc_pos, hc⟩ := exists_horizontalCrossing_int_aspect_lower k
  refine ⟨min c 1, lt_min hc_pos one_pos, fun n => ?_⟩
  unfold Box.boxCrossingEvent
  set M : ℕ := ⌊α * (n : ℝ)⌋.toNat
  by_cases hM0 : M = 0
  · dsimp only
    rw [hM0, Nat.cast_zero, horizontalCrossingEvent_zero_width, probReal_univ]
    exact min_le_right c 1
  · have hM_pos : (0 : ℤ) < (M : ℤ) := by omega
    have hM_le : (M : ℤ) ≤ (k : ℤ) * (n : ℤ) := by
      have hα_le : α ≤ (k : ℝ) := by
        have := Nat.le_ceil α
        simp only [k, Nat.cast_add, Nat.cast_one]
        linarith
      have hfloor : (⌊α * (n : ℝ)⌋ : ℝ) ≤ α * (n : ℝ) := Int.floor_le _
      have hnonneg : 0 ≤ ⌊α * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
      have hM_real : (M : ℝ) = (⌊α * (n : ℝ)⌋ : ℝ) := by
        have hto : (M : ℤ) = ⌊α * (n : ℝ)⌋ := Int.toNat_of_nonneg hnonneg
        exact_mod_cast hto
      have hle_real : (M : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
        rw [hM_real]
        exact hfloor.trans (mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg n))
      exact_mod_cast hle_real
    have hmono := bxa_horizontalCrossing_real_mono_width hM_pos hM_le (b := (n : ℤ))
    exact (min_le_left c 1).trans ((hc n).trans hmono)

/-- **Russo–Seymour–Welsh theorem (two-sided bound):** for every `α > 0`, there exists `c > 0`
such that `c ≤ halfMeasure.real (boxCrossingEvent α n) ≤ 1 - c` whenever `1 ≤ α * n`. -/
theorem rsw_box_crossing_two_sided_halfMeasure :
    ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ α * n →
      c ≤ halfMeasure.real (Box.boxCrossingEvent α n) ∧
        halfMeasure.real (Box.boxCrossingEvent α n) ≤ 1 - c := by
  intro α hα
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := rsw_box_crossing_lower_halfMeasure α hα
  let k' : ℕ := ⌈3 / α⌉₊ + 1
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_horizontalCrossing_int_aspect_lower k'
  let K : ℕ := ⌈2 / α⌉₊ + 1
  let c₃ : ℝ := (1 / 2 : ℝ) ^ K
  have hc₃_pos : 0 < c₃ := by positivity
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁_pos (lt_min hc₂_pos hc₃_pos), fun n hn => ?_⟩
  refine ⟨(min_le_left _ _).trans (hc₁ n), ?_⟩
  unfold Box.boxCrossingEvent
  set M : ℕ := ⌊α * (n : ℝ)⌋.toNat
  have hM_ge1 : 1 ≤ M := by
    have hfl : (1 : ℤ) ≤ ⌊α * (n : ℝ)⌋ := Int.le_floor.mpr (by exact_mod_cast hn)
    omega
  set m : ℕ := M - 1
  have hMm : (M : ℤ) = (m : ℤ) + 1 := by omega
  -- Disjointness with the face-dual vertical crossing of `[0, m] × [-1, n]`.
  have hdisj : Disjoint (horizontalCrossingEvent 0 (M : ℤ) 0 (n : ℤ))
      (fci_faceDualConfig ⁻¹' verticalCrossingEvent 0 (m : ℤ) (-1) (n : ℤ)) := by
    rw [Set.disjoint_left]
    intro ω hH hV
    rw [hMm] at hH
    exact not_dualVerticalCrossing_of_horizontalCrossing_rect ω m n hH hV
  have hdual_prob :
      halfMeasure.real (fci_faceDualConfig ⁻¹' verticalCrossingEvent 0 (m : ℤ) (-1) (n : ℤ)) =
      halfMeasure.real (horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (m : ℤ)) := by
    have h1 : halfMeasure.real
        (fci_faceDualConfig ⁻¹' verticalCrossingEvent 0 (m : ℤ) (-1) (n : ℤ)) =
        halfMeasure.real (verticalCrossingEvent 0 (m : ℤ) (-1) (n : ℤ)) :=
      fci_faceDualConfig_measurePreserving.measureReal_preimage
        (measurableSet_verticalCrossingEvent 0 (m : ℤ) (-1) (n : ℤ)).nullMeasurableSet
    have h2 := crf_verticalCrossing_eq_horizontal_swap 0 (m : ℤ) (-1) (n : ℤ)
      (measurableSet_horizontalCrossingEvent (-1) (n : ℤ) 0 (m : ℤ))
    have h3 := cti_horizontalCrossing_translation_invariant (-1) (n : ℤ) 0 (m : ℤ) ![(1 : ℤ), 0]
      (measurableSet_horizontalCrossingEvent (-1) (n : ℤ) 0 (m : ℤ))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_add_cancel, add_zero] at h3
    rw [h1, h2, ← h3]
  have hsum_le1 :
      halfMeasure.real (horizontalCrossingEvent 0 (M : ℤ) 0 (n : ℤ)) +
      halfMeasure.real (horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (m : ℤ)) ≤ 1 := by
    rw [← hdual_prob, ← measureReal_union hdisj
      ((measurableSet_verticalCrossingEvent 0 (m : ℤ) (-1) (n : ℤ)).preimage
        fci_faceDualConfig_measurePreserving.measurable)]
    simp
  -- Lower-bound `horizontalCrossingEvent 0 (n + 1) 0 m` by `min c₂ c₃`.
  have hdual_ge : min c₂ c₃ ≤
      halfMeasure.real (horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (m : ℤ)) := by
    have hM_gt : α * (n : ℝ) < (M : ℝ) + 1 := by
      have hnonneg : 0 ≤ ⌊α * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
      have hto : (M : ℤ) = ⌊α * (n : ℝ)⌋ := Int.toNat_of_nonneg hnonneg
      have hreal : (M : ℝ) = (⌊α * (n : ℝ)⌋ : ℝ) := by exact_mod_cast hto
      rw [hreal]
      exact Int.lt_floor_add_one _
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · -- `M = 1`, so `α * n < 2`, hence `n + 1 ≤ K`.
      have hM1 : M = 1 := by omega
      have hn_lt : (n : ℝ) < 2 / α := by
        rw [lt_div_iff₀ hα]
        have : (M : ℝ) = 1 := by exact_mod_cast hM1
        linarith
      have hn1_le : n + 1 ≤ K := by
        have hceil := Nat.le_ceil (2 / α)
        have : (n : ℝ) < (⌈2 / α⌉₊ : ℝ) := hn_lt.trans_le hceil
        have hn_lt_nat : n < ⌈2 / α⌉₊ := by exact_mod_cast this
        omega
      have hseg := halfMeasure_horizontalCrossing_segment_ge (n + 1)
      have hpow : c₃ ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1_le
      rw [hm0, Nat.cast_zero]
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [← hcast]
      exact (min_le_right _ _).trans (hpow.trans hseg)
    · -- `m ≥ 1`, so `α * n < m + 2 ≤ 3 * m`, hence `n + 1 ≤ k' * m`.
      have hn_lt : (n : ℝ) < (3 / α) * (m : ℝ) := by
        have h1 : α * (n : ℝ) < 3 * (m : ℝ) := by
          have hM_real : (M : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hMm
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          linarith
        have h2 : (n : ℝ) < (3 * (m : ℝ)) / α := (lt_div_iff₀ hα).mpr (by linarith)
        simpa [div_mul_eq_mul_div] using h2
      have hn1_le : (n : ℤ) + 1 ≤ (k' : ℤ) * (m : ℤ) := by
        have hceil := Nat.le_ceil (3 / α)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have hk'_real : (k' : ℝ) = (⌈3 / α⌉₊ : ℝ) + 1 := by simp [k']
        have hle_real : (n : ℝ) + 1 ≤ (k' : ℝ) * (m : ℝ) := by
          rw [hk'_real]
          nlinarith
        exact_mod_cast hle_real
      have hmono := bxa_horizontalCrossing_real_mono_width
        (a := (n : ℤ) + 1) (a' := (k' : ℤ) * (m : ℤ)) (b := (m : ℤ)) (by omega) hn1_le
      exact (min_le_left _ _).trans ((hc₂ m).trans hmono)
  have hc_le : min c₁ (min c₂ c₃) ≤ min c₂ c₃ := min_le_right _ _
  linarith

end StatMech.RSW.CriticalBond
