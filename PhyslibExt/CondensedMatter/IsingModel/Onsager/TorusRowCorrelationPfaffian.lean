/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempSimon
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusSpinSectors
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalMultiaffine
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeightedBounds
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.StrongSzegoFredholm
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PlusStateRowClustering

/-!

# The torus row correlation as a ratio of Pfaffians

`StrongSzegoFredholm` (PR #63) and `PlusStateRowClustering` (PR #50) leave one named `Prop` in the
lattice `β = 1/8` bridge: `McCoyWuToeplitzIdentity β`, `⟨σ_{0,0} σ_{N,0}⟩⁺_β = D_N(φ_β)`. This file
is the finite-volume half of it. On the `L × L` torus it writes the row two-point function exactly
as a ratio of signed sums of Kac–Ward Pfaffians, with the row path carried by defect bonds, and it
reduces the change of each determinant to a determinant indexed by the defect darts. The passage
`L → ∞` is left as two named `Prop`s.

## i. Overview

Let `x = tanh β` and `γ_N` the row path from `(0, 0)` to `(N, 0)`.

* **Defect bonds.** By the high-temperature expansion with sources, `⟨σ_{0,0} σ_{N,0}⟩_{T_L}` is
  `∑_{∂F = {(0,0),(N,0)}} x^{|F|} / ∑_{∂F = ∅} x^{|F|}`. The map `F ↦ F ∆ γ_N` matches the
  numerator's edge sets with the even ones, and `x^{|F ∆ γ|} = x^{|γ|} ∏_{e ∈ F} w_γ(e)` with
  `w_γ = x⁻¹` on `γ_N` and `x` elsewhere, so
  `⟨σ_{0,0} σ_{N,0}⟩_{T_L} = x^{|γ_N|} X_L(w_γ) / X_L(x)` (`torusRowTwoPoint_eq_defect_ratio`).
* **Spin sectors.** With the spin-structure characters `χ_{ab}` of the homology class,
  `2 X_L(w) = S₁₁(w) + S₁₀(w) + S₀₁(w) - S₀₀(w)`, `S_{ab}(w) = ∑_F χ_{ab}(hom F) ∏_{e ∈ F} w_e`
  (`two_mul_torusWeightedX`).
* **Pfaffians.** `S_{ab}(w)² = det (1 - Λ_{ab}(w))` for EVERY complex edge weight `w`, where
  `Λ_{ab}(w)` is the twisted edge-weighted Kac–Ward matrix (`weightedSpinCharacterSum_sq`). The
  library proves the root identity below Sherman's radius; both sides are polynomials along the
  ray `t ↦ t w`, so they agree for all `t`.
* **Defect determinant.** `Λ_{ab}(w_γ) - Λ_{ab}(x)` vanishes outside the `2 |γ_N|` columns of the
  defect darts, so `det (1 - Λ_{ab}(w_γ)) = det (1 - Λ_{ab}(x)) · det ((1 - R Δ)|_{defect})` with
  `R = (1 - Λ_{ab}(x))⁻¹` (`det_torusKW_defect`, from `det_sub_of_colSupported`).

Together: `⟨σ_{0,0} σ_{N,0}⟩_{T_L} = x^{|γ_N|} Σ(w_γ) / Σ(x)`, `Σ = S₁₁ + S₁₀ + S₀₁ - S₀₀`
(`torusRowTwoPoint_eq_pfaffian_ratio`), no hypothesis beyond `β ≠ 0`.

## ii. Deviation from the packet

The packet asks for `⟨σ_{0,0} σ_{N,0}⟩_{T_L}` as ONE `N × N` finite-torus Toeplitz determinant
`D_N^{(L)}(φ_β)`. On the torus the two-point function is a ratio of signed sums of four Pfaffians
(one per spin structure), not a single determinant, so an exact finite-`L` identity of that form is
not expected and is not claimed here. The Toeplitz form appears only after `L → ∞`. That limit is
stated as `TorusPfaffianToeplitzLimit β` (packet P42-C2), together with
`TorusRowThermodynamicLimit β` (torus state → plus state on even observables). From these two
`Prop`s, `McCoyWuToeplitzIdentity β` follows (`mcCoyWuToeplitzIdentity_of_torus`), and with PR #63
and PR #50 the lattice magnetization equals Yang's closed form above `β_c`
(`ising2D_magnetization_eq_yang_of_torus`).

## iii. Table of contents

- A. The row path
- B. Moving the sources onto the row path
- C. The four spin sectors with edge weights
- D. The weighted Kac–Ward identity for all edge weights
- E. The defect determinant
- F. The row correlation as a ratio of Pfaffians, and the McCoy–Wu reduction

## iv. References

- M. Kac and J. C. Ward, *A combinatorial solution of the two-dimensional Ising model*, Phys. Rev.
  88 (1952) 1332-1337
- E. W. Montroll, R. B. Potts and J. C. Ward, *Correlations and spontaneous magnetization of the
  two-dimensional Ising model*, J. Math. Phys. 4 (1963) 308-322
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard (1973), Ch. V, X-XI

-/

@[expose] public section

namespace StatMech.Onsager

open Finset StatMech.Ising StatMech.Sharpness Filter Topology
open scoped symmDiff

/-! ## A. The row path -/

section RowPath

variable (L : ℕ)

/-- The horizontal edge `{(k, 0), (k + 1, 0)}` of the torus. -/
def torusRowEdge (k : ℕ) : Sym2 (ZMod L × ZMod L) :=
  s((((k : ℕ) : ZMod L), (0 : ZMod L)), (((k + 1 : ℕ) : ZMod L), (0 : ZMod L)))

/-- The row path `γ_N` from `(0, 0)` to `(N, 0)`, as the symmetric difference of its edges (so
that its boundary is `{(0,0)} ∆ {(N,0)}` for every `N`; for `N < L` it is the set of the `N`
edges, see `card_torusRowPath`). -/
def torusRowPath : ℕ → Finset (Sym2 (ZMod L × ZMod L))
  | 0 => ∅
  | N + 1 => torusRowPath N ∆ {torusRowEdge L N}

/-- The site `(N, 0)` of the torus. -/
def torusRowSite (N : ℕ) : ZMod L × ZMod L := ((N : ZMod L), 0)

lemma torusRowPath_subset_image (N : ℕ) :
    torusRowPath L N ⊆ (range N).image (torusRowEdge L) := by
  induction N with
  | zero => simp [torusRowPath]
  | succ N ih =>
    intro e he
    simp only [torusRowPath, mem_symmDiff, mem_singleton] at he
    simp only [mem_image, mem_range]
    rcases he with ⟨he, -⟩ | ⟨rfl, -⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp (ih he)
      exact ⟨k, by simp at hk; omega, rfl⟩
    · exact ⟨N, by omega, rfl⟩

end RowPath

section Torus

variable (L : ℕ) [Fact (2 < L)]

lemma torusRowEdge_mem_edgeFinset (k : ℕ) :
    torusRowEdge L k ∈ (onsTorusGraph L).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, torusRowEdge, SimpleGraph.mem_edgeSet]
  change onsTorusAdj L _ _
  unfold onsTorusAdj
  right
  refine ⟨rfl, Or.inr ?_⟩
  push_cast
  ring

lemma torusRowPath_subset_edgeFinset (N : ℕ) :
    torusRowPath L N ⊆ (onsTorusGraph L).edgeFinset := by
  intro e he
  obtain ⟨k, -, rfl⟩ := mem_image.mp (torusRowPath_subset_image L N he)
  exact torusRowEdge_mem_edgeFinset L k

lemma torusRowSite_ne_succ (k : ℕ) : torusRowSite L k ≠ torusRowSite L (k + 1) := by
  intro h
  have h1 : ((k : ℕ) : ZMod L) = ((k + 1 : ℕ) : ZMod L) := congrArg Prod.fst h
  push_cast at h1
  have h0 : (1 : ZMod L) = 0 := by linear_combination -h1
  have hL : 1 < L := by have := (Fact.out : 2 < L); omega
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero h0

lemma hasOddBoundary_torusRowPath (N : ℕ) :
    HasOddBoundary (torusRowPath L N) (sourcePair (torusRowSite L 0) (torusRowSite L N)) := by
  induction N with
  | zero =>
    simp only [torusRowPath, sourcePair_self]
    rw [hasOddBoundary_empty]
    intro v
    simp [incCount]
  | succ N ih =>
    have h1 := hasOddBoundary_singleton_sourcePair (V := ZMod L × ZMod L)
      (torusRowSite_ne_succ L N)
    have h2 := hasOddBoundary_symmDiff ih h1
    have hchain : sourcePair (torusRowSite L 0) (torusRowSite L N) ∆
        sourcePair (torusRowSite L N) (torusRowSite L (N + 1)) =
        sourcePair (torusRowSite L 0) (torusRowSite L (N + 1)) := by
      ext v
      simp only [sourcePair, mem_symmDiff, mem_singleton]
      tauto
    rw [hchain] at h2
    simpa [torusRowPath, torusRowEdge, torusRowSite] using h2

end Torus

/-! ## B. Moving the sources onto the row path -/

section Defect

/-- `∏_{F ∆ γ} f = (∏_γ f) ∏_F f^{±1}`, with `f⁻¹` on `γ` and `f` off it. -/
lemma prod_symmDiff_eq_mul_prod_ite {α K : Type*} [DecidableEq α] [Field K]
    (F γ : Finset α) (f : α → K) (hf : ∀ e ∈ γ, f e ≠ 0) :
    ∏ e ∈ F ∆ γ, f e = (∏ e ∈ γ, f e) * ∏ e ∈ F, (if e ∈ γ then (f e)⁻¹ else f e) := by
  have hsd : F ∆ γ = (F \ γ) ∪ (γ \ F) := by
    ext e; simp only [mem_symmDiff, mem_union, Finset.mem_sdiff]
  rw [hsd, prod_union (disjoint_sdiff_sdiff), prod_ite]
  have hfilt1 : F.filter (· ∈ γ) = γ ∩ F := by
    ext e; simp only [mem_filter, mem_inter]; tauto
  have hfilt2 : F.filter (fun e => e ∉ γ) = F \ γ := by
    ext e; simp only [mem_filter, Finset.mem_sdiff]
  rw [hfilt1, hfilt2]
  have hsplit := prod_sdiff (f := f) (inter_subset_left : γ ∩ F ⊆ γ)
  rw [sdiff_inter_self_left] at hsplit
  rw [← hsplit]
  have hne : ∏ e ∈ γ ∩ F, f e ≠ 0 :=
    prod_ne_zero_iff.mpr (fun e he => hf e (mem_inter.mp he).1)
  rw [prod_inv_distrib]
  field_simp

/-- Moving the sources: if `γ ⊆ E` has boundary `A`, then `F ↦ F ∆ γ` matches the edge sets with
boundary `A` with the even ones. -/
lemma highTempSourceSum_eq_sum_even_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (E γ : Finset (Sym2 V)) (t : Sym2 V → ℝ) (A : Finset V)
    (hγE : γ ⊆ E) (hγ : HasOddBoundary γ A) :
    highTempSourceSum E t A =
      ∑ F ∈ highTempSourceSubgraphs E ∅, ∏ e ∈ F ∆ γ, t e := by
  unfold highTempSourceSum
  refine Finset.sum_nbij' (fun F => F ∆ γ) (fun F => F ∆ γ) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [highTempSourceSubgraphs, mem_filter, mem_powerset] at hF ⊢
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_symmDiff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hF.1 h, hγE h]
    · simpa using hasOddBoundary_symmDiff hF.2 hγ
  · intro F hF
    rw [highTempSourceSubgraphs, mem_filter, mem_powerset] at hF ⊢
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_symmDiff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hF.1 h, hγE h]
    · have h := hasOddBoundary_symmDiff hF.2 hγ
      rwa [show (∅ : Finset V) ∆ A = A from bot_symmDiff A] at h
  · intro F _; simp [symmDiff_symmDiff_cancel_right]
  · intro F _; simp [symmDiff_symmDiff_cancel_right]
  · intro F _; simp [symmDiff_symmDiff_cancel_right]

end Defect

section TorusDefect

variable (L : ℕ) [Fact (2 < L)]

/-- The finite-torus row two-point function `⟨σ_{0,0} σ_{N,0}⟩_{T_L, β}` of the zero-field
nearest-neighbour Ising model with unit couplings on the `L × L` torus. -/
noncomputable def torusRowTwoPoint (β : ℝ) (N : ℕ) : ℝ :=
  twoPointJ (onsTorusGraph L) β (fun _ => 1) (torusRowSite L 0) (torusRowSite L N)

/-- Defect-bond weights: `x⁻¹` on the row path `γ_N`, `x` on every other edge. -/
noncomputable def torusDefectWeight (x : ℝ) (N : ℕ) (e : Sym2 (ZMod L × ZMod L)) : ℝ :=
  if e ∈ torusRowPath L N then x⁻¹ else x

/-- The edge-weighted even-subgraph sum `X_L(w) = ∑_{F even} ∏_{e ∈ F} w_e` of the torus. -/
noncomputable def torusWeightedX (w : Sym2 (ZMod L × ZMod L) → ℝ) : ℝ :=
  ∑ F ∈ evenSubgraphs (onsTorusGraph L), ∏ e ∈ F, w e

lemma highTempSourceSubgraphs_empty_eq_evenSubgraphs :
    highTempSourceSubgraphs (onsTorusGraph L).edgeFinset ∅ = evenSubgraphs (onsTorusGraph L) := by
  unfold highTempSourceSubgraphs evenSubgraphs
  ext F
  simp only [mem_filter, mem_powerset, hasOddBoundary_empty]

/-- **The defect-bond identity.** For `β ≠ 0` and `x = tanh β`,
`⟨σ_{0,0} σ_{N,0}⟩_{T_L} = x^{|γ_N|} X_L(w_γ) / X_L(x)`, where `w_γ` is `x⁻¹` on the row path and
`x` elsewhere. -/
theorem torusRowTwoPoint_eq_defect_ratio (β : ℝ) (hβ : β ≠ 0) (N : ℕ) :
    torusRowTwoPoint L β N =
      Real.tanh β ^ (torusRowPath L N).card *
        torusWeightedX L (torusDefectWeight L (Real.tanh β) N) /
          torusWeightedX L (fun _ => Real.tanh β) := by
  have hx : Real.tanh β ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (fun h => hβ (Real.sinh_eq_zero.mp h)) (Real.cosh_pos β).ne'
  unfold torusRowTwoPoint
  rw [twoPointJ_high_temp_ratio]
  simp only [mul_one]
  rw [highTempSourceSum_eq_sum_even_symmDiff _ (torusRowPath L N) _ _
      (torusRowPath_subset_edgeFinset L N) (hasOddBoundary_torusRowPath L N)]
  unfold highTempSourceSum torusWeightedX
  rw [highTempSourceSubgraphs_empty_eq_evenSubgraphs]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl (fun F _ => ?_)
  rw [prod_symmDiff_eq_mul_prod_ite F _ _ (fun _ _ => hx), prod_const]
  rfl

end TorusDefect

/-! ## C. The four spin sectors with edge weights -/

section Sectors

variable (L : ℕ) [Fact (2 < L)]

/-- The four spin-structure characters combine to the constant `2`:
`χ₁₁ + χ₁₀ + χ₀₁ - χ₀₀ = 2` on every homology class. -/
lemma ons_spinCharacter_combo (h : Fin 2 × Fin 2) :
    ons_spinCharacter 1 1 h + ons_spinCharacter 1 0 h + ons_spinCharacter 0 1 h
      - ons_spinCharacter 0 0 h = 2 := by
  rcases h with ⟨h1, h2⟩
  fin_cases h1 <;> fin_cases h2 <;> norm_num [ons_spinCharacter]

/-- **Sector decomposition with edge weights.**
`2 X_L(w) = S₁₁(w) + S₁₀(w) + S₀₁(w) - S₀₀(w)`, `S_{ab}(w) = ∑_F χ_{ab}(hom F) ∏_{e ∈ F} w_e`. -/
theorem two_mul_torusWeightedX (w : Sym2 (ZMod L × ZMod L) → ℝ) :
    2 * (torusWeightedX L w : ℂ) =
      ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) 1 1
        + ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) 1 0
        + ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) 0 1
        - ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) 0 0 := by
  unfold torusWeightedX ons_weightedSpinCharacterSum
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl (fun F _ => ?_)
  have hc := ons_spinCharacter_combo (ons_evenHomology L F)
  have hc' : ((ons_spinCharacter 1 1 (ons_evenHomology L F) : ℝ) : ℂ)
      + (ons_spinCharacter 1 0 (ons_evenHomology L F) : ℂ)
      + (ons_spinCharacter 0 1 (ons_evenHomology L F) : ℂ)
      - (ons_spinCharacter 0 0 (ons_evenHomology L F) : ℂ) = 2 := by
    exact_mod_cast hc
  linear_combination (∏ e ∈ F, (w e : ℂ)) * hc'.symm

end Sectors

/-! ## D. The weighted Kac–Ward identity for all edge weights -/

section WeightedKacWard

variable (L : ℕ) [Fact (2 < L)]

/-- The edge-weighted root identity holds on every torus (the library's formal Kac–Ward identity,
`ons_decFormalRepeatedEdgeVanishes`). -/
lemma ons_weightedRootIdentity_holds : ons_weightedRootIdentity L :=
  ons_weightedRootIdentity_of_decoratedFormal L
    (ons_decoratedFormalKacWardIdentity_of_repeatedEdgeVanishes
      ons_decFormalRepeatedEdgeVanishes L Fact.out)

/-- The twisted edge-weighted Kac–Ward matrix `Λ_{ab}(w)`. -/
noncomputable abbrev torusKW (w : Sym2 (ZMod L × ZMod L) → ℂ) (a b : Fin 2) :
    Matrix (ons_Dart L) (ons_Dart L) ℂ :=
  ons_KWmatWeightedPhase L w ons_turnRoot (ons_spinPhase L a) (ons_spinPhase L b)

omit [Fact (2 < L)] in
lemma torusKW_smul (w : Sym2 (ZMod L × ZMod L) → ℂ) (a b : Fin 2) (t : ℂ) :
    torusKW L (fun e => t * w e) a b = t • torusKW L w a b := by
  ext d2 d1
  simp only [torusKW, ons_KWmatWeightedPhase, ons_KWmatWeighted, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Small weights: `S_{ab}(w)² = det (1 - Λ_{ab}(w))` below Sherman's radius. -/
lemma weightedSpinCharacterSum_sq_small (w : Sym2 (ZMod L × ZMod L) → ℂ) (a b : Fin 2)
    (q : ℝ) (hq : 0 ≤ q) (hw : ∀ e, ‖w e‖ ≤ q)
    (hsmall : q < (2 * (Fintype.card (ons_Dart L) : ℝ) ^ 2)⁻¹) :
    ons_weightedSpinCharacterSum L w a b ^ 2 = (1 - torusKW L w a b).det := by
  rw [← ons_weightedRootIdentity_holds L a b w q hq hw hsmall]
  exact ons_KWmatWeightedPhase_detWalkRoot_sq L w a b q hq hw hsmall

lemma eval_det_one_sub_X_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (t : ℂ) :
    Polynomial.eval t (Matrix.det (1 - (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)) =
      (1 - t • M).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.one_apply_eq]; ring
  · simp [Matrix.one_apply_ne hij]; ring

/-- The weighted character sum along the ray `t ↦ t w` is a polynomial in `t`. -/
noncomputable def weightedSpinPoly (w : Sym2 (ZMod L × ZMod L) → ℂ) (a b : Fin 2) :
    Polynomial ℂ :=
  ∑ F ∈ evenSubgraphs (onsTorusGraph L),
    Polynomial.C ((ons_spinCharacter a b (ons_evenHomology L F) : ℂ) * ∏ e ∈ F, w e) *
      Polynomial.X ^ F.card

lemma eval_weightedSpinPoly (w : Sym2 (ZMod L × ZMod L) → ℂ) (a b : Fin 2) (t : ℂ) :
    Polynomial.eval t (weightedSpinPoly L w a b) =
      ons_weightedSpinCharacterSum L (fun e => t * w e) a b := by
  unfold weightedSpinPoly ons_weightedSpinCharacterSum
  rw [Polynomial.eval_finsetSum]
  refine sum_congr rfl (fun F _ => ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    prod_mul_distrib, prod_const]
  ring

/-- **Weighted Kac–Ward identity, all weights.** For every complex edge weight `w` and every spin
structure `(a, b)`, `S_{ab}(w)² = det (1 - Λ_{ab}(w))`. (The library proves the root identity
below Sherman's radius; both sides are polynomial along the ray `t ↦ t w`.) -/
theorem weightedSpinCharacterSum_sq (w : Sym2 (ZMod L × ZMod L) → ℂ) (a b : Fin 2) :
    ons_weightedSpinCharacterSum L w a b ^ 2 = (1 - torusKW L w a b).det := by
  set P := weightedSpinPoly L w a b ^ 2
  set Q := Matrix.det (1 - (Polynomial.X : Polynomial ℂ) • (torusKW L w a b).map Polynomial.C)
  set M0 : ℝ := ∑ e : Sym2 (ZMod L × ZMod L), ‖w e‖ + 1
  have hM0 : 0 < M0 := by positivity
  set R : ℝ := (2 * (Fintype.card (ons_Dart L) : ℝ) ^ 2)⁻¹
  have hR : 0 < R := by positivity
  have hagree : ∀ t : ℝ, t ∈ Set.Ioo 0 (R / M0) →
      Polynomial.eval (t : ℂ) P = Polynomial.eval (t : ℂ) Q := by
    intro t ht
    rw [Polynomial.eval_pow, eval_weightedSpinPoly, eval_det_one_sub_X_smul, ← torusKW_smul]
    refine weightedSpinCharacterSum_sq_small L _ a b (t * M0) (mul_pos ht.1 hM0).le ?_ ?_
    · intro e
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      have : ‖w e‖ ≤ M0 := by
        have := single_le_sum (f := fun e => ‖w e‖) (fun e _ => norm_nonneg _) (mem_univ e)
        linarith
      exact mul_le_mul_of_nonneg_left this ht.1.le
    · have := ht.2
      rw [lt_div_iff₀ hM0] at this
      exact this
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := (fun t : ℝ => (t : ℂ)) '' Set.Ioo 0 (R / M0))
    · rintro z ⟨t, ht, rfl⟩
      exact hagree t ht
    · exact (Set.Ioo_infinite (div_pos hR hM0)).image Complex.ofReal_injective.injOn
  have h1 := congrArg (Polynomial.eval (1 : ℂ)) hPQ
  rw [Polynomial.eval_pow, eval_weightedSpinPoly, eval_det_one_sub_X_smul, one_smul] at h1
  simpa using h1

end WeightedKacWard

/-! ## E. The defect determinant -/

section DefectDeterminant

/-- **Determinant of a column-supported perturbation.** If `Δ` vanishes outside the columns in
`p`, then `det (A - Δ) = det A · det ((1 - A⁻¹ Δ)|_{p × p})`. -/
theorem det_sub_of_colSupported {n : Type*} [Fintype n] [DecidableEq n] (A Δ : Matrix n n ℂ)
    (p : n → Prop) [DecidablePred p] (hA : A.det ≠ 0) (hΔ : ∀ i j, ¬ p j → Δ i j = 0) :
    (A - Δ).det = A.det * (Matrix.toSquareBlockProp (1 - A⁻¹ * Δ) p).det := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hfac : A - Δ = A * (1 - A⁻¹ * Δ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hU]
  rw [hfac, Matrix.det_mul]
  congr 1
  have hcol : ∀ i j, ¬ p j → (1 - A⁻¹ * Δ) i j = (1 : Matrix n n ℂ) i j := by
    intro i j hj
    simp [Matrix.sub_apply, Matrix.mul_apply, hΔ _ j hj]
  rw [Matrix.twoBlockTriangular_det' _ p]
  · have hone : Matrix.toSquareBlockProp (1 - A⁻¹ * Δ) (fun i => ¬ p i) = 1 := by
      ext i j
      simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
      rw [hcol _ _ j.2]
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun h => hij (Subtype.ext h))]
    rw [hone, Matrix.det_one, mul_one]
  · intro i hi j hj
    rw [hcol i j hj, Matrix.one_apply_ne]
    rintro rfl
    exact hj hi

variable (L : ℕ) [Fact (2 < L)]

/-- The darts whose torus edge lies on the row path `γ_N` (two per edge of `γ_N`). -/
def torusDefectDart (N : ℕ) (d : ons_Dart L) : Prop := ons_portEdge L d ∈ torusRowPath L N

instance (N : ℕ) : DecidablePred (torusDefectDart L N) := fun d => by
  unfold torusDefectDart; infer_instance

/-- **The defect determinant.** Changing the weights on the row path changes the twisted
Kac–Ward determinant by the determinant of a block indexed by the `2 |γ_N|` defect darts:
`det (1 - Λ_{ab}(w_γ)) = det (1 - Λ_{ab}(x)) · det ((1 - R Δ)|_{defect darts})`,
`R = (1 - Λ_{ab}(x))⁻¹`, `Δ = Λ_{ab}(w_γ) - Λ_{ab}(x)`. -/
theorem det_torusKW_defect (x : ℝ) (N : ℕ) (a b : Fin 2)
    (hA : (1 - torusKW L (fun _ => (x : ℂ)) a b).det ≠ 0) :
    (1 - torusKW L (fun e => (torusDefectWeight L x N e : ℂ)) a b).det =
      (1 - torusKW L (fun _ => (x : ℂ)) a b).det *
        (Matrix.toSquareBlockProp
          (1 - (1 - torusKW L (fun _ => (x : ℂ)) a b)⁻¹ *
            (torusKW L (fun e => (torusDefectWeight L x N e : ℂ)) a b
              - torusKW L (fun _ => (x : ℂ)) a b))
          (torusDefectDart L N)).det := by
  have h : 1 - torusKW L (fun e => (torusDefectWeight L x N e : ℂ)) a b =
      (1 - torusKW L (fun _ => (x : ℂ)) a b) -
        (torusKW L (fun e => (torusDefectWeight L x N e : ℂ)) a b
          - torusKW L (fun _ => (x : ℂ)) a b) := by abel
  rw [h]
  apply det_sub_of_colSupported _ _ _ hA
  intro i j hj
  unfold torusDefectDart at hj
  simp [torusKW, ons_KWmatWeightedPhase, ons_KWmatWeighted, torusDefectWeight, hj]

end DefectDeterminant

/-! ## F. The row correlation as a ratio of Pfaffians, and the McCoy–Wu reduction -/

section Pfaffian

variable (L : ℕ) [Fact (2 < L)]

/-- The signed sector combination `S₁₁(w) + S₁₀(w) + S₀₁(w) - S₀₀(w) = 2 X_L(w)`. Each `S_{ab}(w)`
is a Pfaffian of the twisted Kac–Ward matrix: `S_{ab}(w)² = det (1 - Λ_{ab}(w))`
(`weightedSpinCharacterSum_sq`). -/
noncomputable def torusSectorCombo (w : Sym2 (ZMod L × ZMod L) → ℝ) : ℂ :=
  ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) 1 1
    + ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) 1 0
    + ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) 0 1
    - ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) 0 0

/-- **The torus row correlation as a ratio of Pfaffians.** For `β ≠ 0`, `x = tanh β`,

`⟨σ_{0,0} σ_{N,0}⟩_{T_L} = x^{|γ_N|} (S₁₁ + S₁₀ + S₀₁ - S₀₀)(w_γ) / (S₁₁ + S₁₀ + S₀₁ - S₀₀)(x)`,

with `w_γ` the defect-bond weights and `S_{ab}(w)² = det (1 - Λ_{ab}(w))`. -/
theorem torusRowTwoPoint_eq_pfaffian_ratio (β : ℝ) (hβ : β ≠ 0) (N : ℕ) :
    (torusRowTwoPoint L β N : ℂ) =
      (Real.tanh β : ℂ) ^ (torusRowPath L N).card *
        torusSectorCombo L (torusDefectWeight L (Real.tanh β) N) /
          torusSectorCombo L (fun _ => Real.tanh β) := by
  rw [torusRowTwoPoint_eq_defect_ratio L β hβ N, torusSectorCombo, torusSectorCombo,
    ← two_mul_torusWeightedX, ← two_mul_torusWeightedX]
  push_cast
  rw [mul_div_assoc, mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- The Pfaffians of the formula, squared, are the twisted Kac–Ward determinants. -/
theorem torusSector_sq_eq_det (w : Sym2 (ZMod L × ZMod L) → ℝ) (a b : Fin 2) :
    ons_weightedSpinCharacterSum L (fun e => (w e : ℂ)) a b ^ 2 =
      (1 - torusKW L (fun e => (w e : ℂ)) a b).det :=
  weightedSpinCharacterSum_sq L _ a b

end Pfaffian

section McCoyWu

/-- The torus row two-point function as a sequence in the side `L` (zero for `L ≤ 2`). -/
noncomputable def torusRowTwoPointSeq (β : ℝ) (N L : ℕ) : ℝ :=
  if h : 2 < L then
    haveI : Fact (2 < L) := ⟨h⟩
    torusRowTwoPoint L β N
  else 0

/-- The Pfaffian-ratio side of `torusRowTwoPoint_eq_pfaffian_ratio` as a sequence in `L`. -/
noncomputable def torusPfaffianRatioSeq (β : ℝ) (N L : ℕ) : ℂ :=
  if h : 2 < L then
    haveI : Fact (2 < L) := ⟨h⟩
    (Real.tanh β : ℂ) ^ (torusRowPath L N).card *
      torusSectorCombo L (torusDefectWeight L (Real.tanh β) N) /
        torusSectorCombo L (fun _ => Real.tanh β)
  else 0

/-- **Torus thermodynamic limit** (named `Prop`, not proved here): the torus row two-point function
converges to the plus-state one, `⟨σ_{0,0} σ_{N,0}⟩_{T_L} → ⟨σ_{0,0} σ_{N,0}⟩⁺_β` as `L → ∞`.
(The periodic state is the symmetric mixture of `μ⁺` and `μ⁻` in the limit, and the observable is
even.) -/
def TorusRowThermodynamicLimit (β : ℝ) : Prop :=
  ∀ N : ℕ, Tendsto (fun L => torusRowTwoPointSeq β N L) atTop (𝓝 (plusRowTwoPoint β N))

/-- **Pfaffian-to-Toeplitz limit** (named `Prop`, not proved here; packet P42-C2): the
finite-torus Pfaffian ratio converges, as `L → ∞`, to McCoy–Wu's Toeplitz determinant
`D_N(φ_β)` (Montroll–Potts–Ward 1963; McCoy–Wu 1973, Ch. X–XI). -/
def TorusPfaffianToeplitzLimit (β : ℝ) : Prop :=
  ∀ N : ℕ, Tendsto (fun L => torusPfaffianRatioSeq β N L) atTop
    (𝓝 (toeplitzDet (yangSymbol β) N))

/-- The two torus `Prop`s give the McCoy–Wu Toeplitz identity. -/
theorem mcCoyWuToeplitzIdentity_of_torus {β : ℝ} (hβ : β ≠ 0)
    (h1 : TorusRowThermodynamicLimit β) (h2 : TorusPfaffianToeplitzLimit β) :
    McCoyWuToeplitzIdentity β := by
  intro N
  have hseq : ∀ᶠ L in atTop,
      torusPfaffianRatioSeq β N L = ((torusRowTwoPointSeq β N L : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop 2] with L hL
    simp only [torusRowTwoPointSeq, torusPfaffianRatioSeq, hL, dite_true]
    have : Fact (2 < L) := ⟨hL⟩
    exact (torusRowTwoPoint_eq_pfaffian_ratio L β hβ N).symm
  have hA : Tendsto (fun L => ((torusRowTwoPointSeq β N L : ℝ) : ℂ)) atTop
      (𝓝 ((plusRowTwoPoint β N : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (h1 N)
  exact tendsto_nhds_unique hA ((h2 N).congr' hseq)

/-- **The lattice magnetization from the two torus `Prop`s.** Above `β_c`, with PR #63 (strong
Szegő, proved) and PR #50 (row clustering, proved), `Ising.magnetization 2 β = yangMagnetization β`
follows from `TorusRowThermodynamicLimit β` and `TorusPfaffianToeplitzLimit β`. -/
theorem ising2D_magnetization_eq_yang_of_torus {β : ℝ} (hβ : ons_betaC < β)
    (h1 : TorusRowThermodynamicLimit β) (h2 : TorusPfaffianToeplitzLimit β) :
    Ising.magnetization 2 β = yangMagnetization β :=
  Szego.ising2D_magnetization_eq_yang hβ
    (mcCoyWuToeplitzIdentity_of_torus (ons_betaC_pos.trans hβ).ne' h1 h2)
    (plusStateRowClustering (ons_betaC_pos.trans hβ).le)

end McCoyWu

end StatMech.Onsager
