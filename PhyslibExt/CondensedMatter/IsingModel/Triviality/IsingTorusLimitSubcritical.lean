/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingGradientRegularity4D

/-!
# The Subcritical Torus-to-`ℤ^d` Limit of the Ising Two-Point Function

## i. Overview

For `0 ≤ β < β_c(d)` and `d ≥ 2`, the dyadic-torus two-point function converges to the
infinite-volume free-boundary two-point function:
`isingTorusTwoPoint β 0 ι(x) → freePhysTwoPoint d β x` as the side `L = 2^(K+2) → ∞`.
This proves the named Prop `IsingTorusTwoPointLimitBelow d (Ising.betaC d)` of
`IsingGradientRegularity4D`, so the critical 4D gradient bound
`|G(r e + y) - G((r+1) e + y)| ≤ C / r³` holds with no hypothesis.

The lower half is the known box `≤` torus comparison. The upper half compares the torus with the
free box `B_r` embedded in it, one edge at a time, without derivatives in the couplings:

* adding an edge `{u, v}` to an edge set `E` raises `⟨σ_A⟩` by at most the truncated correlation
  `⟨σ_A σ_u σ_v⟩_E - ⟨σ_A⟩_E ⟨σ_u σ_v⟩_E` (exact one-edge formula, GKS II, `tanh ≤ 1`);
* for `A = {a, b}` Lebowitz's inequality bounds that by `⟨σ_a σ_u⟩⟨σ_b σ_v⟩ + ⟨σ_a σ_v⟩⟨σ_b σ_u⟩`;
* edges outside the image `T` of `B_r` are added first: while no edge crosses `T`, the spin flip
  outside `T` shows `⟨σ_a σ_u⟩ = 0` for `a ∈ T`, `u ∉ T`, so these steps cost nothing;
* each crossing edge then costs at most `G_T(0, u) + G_T(0, v)` (GKS II and `⟨σσ⟩ ≤ 1`).

The crossing edges of `B_r` have both endpoints in the annulus `ι(B_{r+1}) \ ι(B_{r-1})`,
each site has `2d` torus edges, and the annuli of consecutive `r` cover each site at most twice.
Averaging over `N` radii gives `G_T(0, ι x) - G(x) ≤ 4 d χ_T / N`, and `χ_T` is bounded
uniformly in `L` below `β_c` (`isingTorus_susceptibility_eventually_bounded_subcritical`).

## ii. Main results

* `expJ_insert_sub_le`: the one-edge increment bound by the truncated correlation.
* `edgeCorr_truncated_le`: Lebowitz's inequality for edge-set correlations.
* `edgeCorr_sourcePair_eq_zero_of_noCrossing`: decoupled correlations vanish (spin flip).
* `edgeCorr_full_sub_inside_le`: `⟨σ_aσ_b⟩_G - ⟨σ_aσ_b⟩_{G[T]} ≤ ∑_{∂T} (G(a,u) + G(a,v))`.
* `isingTorusTwoPoint_sub_freeTwoPoint_mul_le`: `N (G_T(0, ι x) - G(x)) ≤ 4 d χ_T`.
* `isingTorusTwoPoint_tendsto_freePhysTwoPoint`: the limit at every `0 ≤ β < β_c(d)`, `d ≥ 2`.
* `isingTorusTwoPointLimitBelow_betaC`: the named Prop of `IsingGradientRegularity4D`.
* `freePhysTwoPoint_critical_gradient_le`: `|G(r e + y) - G((r+1) e + y)| ≤ (2/r) G(⌊r/2⌋ e)` at
  `β_c(d)`, every `d ≥ 2`, with no hypothesis.
* `ising4d_critical_gradient_le_uncond`: `|∇G| ≤ C / r³` at `β_c(4)`, with no hypothesis.

## iii. References

- J. L. Lebowitz, *GHS and other inequalities*, Comm. Math. Phys. 35 (1974), 87–92.
- R. B. Griffiths, *Correlations in Ising ferromagnets. II. External magnetic fields*,
  J. Math. Phys. 8 (1967), 484–489.
- M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), 163–235, §5.5.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. One edge at a time on a finite graph -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The zero-field correlation `⟨σ_A⟩_{E, β}` of the Ising model with coupling `β` on the edges of
`E` and no other interaction. -/
noncomputable def edgeCorr (E : Finset (Sym2 V)) (β : ℝ) (A : Finset V) : ℝ :=
  expJ E (fun _ => β) (fun _ => 0) (spinProd A)

omit [Fintype V] [DecidableEq V] in
theorem spinProd_le_one_sub (A : Finset V) (s : ConfigSpace V) : spinProd A s ≤ 1 := by
  have habs : |spinProd A s| = 1 := by
    unfold spinProd
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro x _
    unfold spin
    cases s x <;> norm_num
  exact (le_abs_self _).trans habs.le

theorem edgeCorr_le_one (E : Finset (Sym2 V)) (β : ℝ) (A : Finset V) :
    edgeCorr E β A ≤ 1 := by
  unfold edgeCorr expJ
  rw [div_le_one (ZJ_pos E _ _)]
  unfold ZJ
  refine Finset.sum_le_sum fun s _ => ?_
  have hw := wJ_pos E (fun _ => β) (fun _ => (0 : ℝ)) s
  nlinarith [spinProd_le_one_sub A s]

/-- **One-edge increment.** Adding the edge `{x, y}` (coupling `J ≥ 0`) to `E` raises `⟨σ_A⟩` by at
most the truncated correlation `⟨σ_A σ_x σ_y⟩_E - ⟨σ_A⟩_E ⟨σ_x σ_y⟩_E` (zero field). -/
theorem expJ_insert_sub_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) {x y : V} (hxy : x ≠ y) (he : s(x, y) ∉ E)
    (hJe : 0 ≤ J s(x, y))
    (hZ₁ : 0 ≤ ∑ s, spinProd {x, y} s * wJ E J (fun _ => 0) s) (A : Finset V) :
    expJ (insert s(x, y) E) J (fun _ => 0) (spinProd A) - expJ E J (fun _ => 0) (spinProd A) ≤
      expJ E J (fun _ => 0) (spinProd (A ∆ {x, y})) -
        expJ E J (fun _ => 0) (spinProd A) * expJ E J (fun _ => 0) (spinProd {x, y}) := by
  set hf : V → ℝ := fun _ => 0 with hhf
  set c : ℝ := Real.cosh (J s(x, y)) with hc
  set sh : ℝ := Real.sinh (J s(x, y)) with hsh
  set Z₀ : ℝ := ∑ s, wJ E J hf s with hZ₀
  set Z₁ : ℝ := ∑ s, spinProd {x, y} s * wJ E J hf s with hZ₁def
  set N₀ : ℝ := ∑ s, spinProd A s * wJ E J hf s with hN₀
  set N₁ : ℝ := ∑ s, spinProd (A ∆ {x, y}) s * wJ E J hf s with hN₁
  have hZ₀pos : 0 < Z₀ := ZJ_pos E J hf
  have hZb : ZJ (insert s(x, y) E) J hf = c * Z₀ + sh * Z₁ := by
    rw [ZJ, hZ₀, hZ₁def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [wJ_insert s(x, y) E he J hf s]
    rw [exp_mul_pm (J s(x, y)) (bond s s(x, y)) (bond_eq_pm s s(x, y))]
    rw [bond_eq_spinProd_pair s hxy]
    ring
  have hNb : (∑ s, spinProd A s * wJ (insert s(x, y) E) J hf s) = c * N₀ + sh * N₁ := by
    rw [hN₀, hN₁, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [wJ_insert s(x, y) E he J hf s]
    rw [exp_mul_pm (J s(x, y)) (bond s s(x, y)) (bond_eq_pm s s(x, y))]
    rw [bond_eq_spinProd_pair s hxy]
    rw [← spinProd_mul_self A {x, y}]
    ring
  have hgks : N₀ * Z₁ ≤ N₁ * Z₀ := by
    have := unnorm_gks2_J E J hf hJ (fun _ => le_rfl) A {x, y}
    simpa [hN₀, hN₁, hZ₀, hZ₁def] using this
  have hcpos : 0 < c := Real.cosh_pos _
  have hshnn : 0 ≤ sh := Real.sinh_nonneg_iff.mpr hJe
  have hshc : sh ≤ c := (Real.sinh_lt_cosh _).le
  have hZ₁nn : 0 ≤ Z₁ := hZ₁
  set Z' : ℝ := c * Z₀ + sh * Z₁ with hZ'
  have hZ'pos : 0 < Z' := by positivity
  have hshZ : sh * Z₀ ≤ Z' := by nlinarith
  have hE0 : ∀ f : ConfigSpace V → ℝ,
      expJ E J hf f = (∑ s, f s * wJ E J hf s) / Z₀ := fun f => rfl
  have hE1 : expJ (insert s(x, y) E) J hf (spinProd A) = (c * N₀ + sh * N₁) / Z' := by
    rw [expJ, hNb, hZb]
  change expJ (insert s(x, y) E) J hf (spinProd A) - expJ E J hf (spinProd A) ≤
    expJ E J hf (spinProd (A ∆ {x, y})) - expJ E J hf (spinProd A) * expJ E J hf (spinProd {x, y})
  rw [hE1, hE0, hE0, hE0]
  set D : ℝ := N₁ * Z₀ - N₀ * Z₁ with hD
  have hDnn : 0 ≤ D := by linarith
  have hL : (c * N₀ + sh * N₁) / Z' - N₀ / Z₀ = sh * D / (Z₀ * Z') := by
    field_simp
    ring
  have hR : N₁ / Z₀ - N₀ / Z₀ * (Z₁ / Z₀) = D / (Z₀ * Z₀) := by
    field_simp
    ring
  rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hshZ (mul_nonneg hZ₀pos.le hDnn)
  nlinarith [this]

theorem expJ_congr_couplings (E : Finset (Sym2 V)) {J J' : Sym2 V → ℝ}
    (hJJ' : ∀ e ∈ E, J e = J' e) (hf : V → ℝ) (f : ConfigSpace V → ℝ) :
    expJ E J hf f = expJ E J' hf f := by
  have hw : ∀ s, wJ E J hf s = wJ E J' hf s := by
    intro s
    unfold wJ
    congr 2
    exact Finset.sum_congr rfl fun e he => by rw [hJJ' e he]
  unfold expJ ZJ
  simp_rw [hw]

/-- **Telescoping.** If adding any single edge `e ∈ D` to any intermediate edge set costs at most
`c e`, then adding all of `D` costs at most `∑_{e ∈ D} c e`. -/
theorem expJ_union_sub_le_sum (J : Sym2 V → ℝ) (A : Finset V) (E : Finset (Sym2 V))
    (c : Sym2 V → ℝ) :
    ∀ D : Finset (Sym2 V), Disjoint D E →
      (∀ E' : Finset (Sym2 V), E ⊆ E' → E' ⊆ D ∪ E → ∀ e ∈ D, e ∉ E' →
        expJ (insert e E') J (fun _ => 0) (spinProd A) -
          expJ E' J (fun _ => 0) (spinProd A) ≤ c e) →
      expJ (D ∪ E) J (fun _ => 0) (spinProd A) - expJ E J (fun _ => 0) (spinProd A) ≤
        ∑ e ∈ D, c e := by
  intro D
  induction D using Finset.induction with
  | empty =>
    intro _ _
    simp
  | @insert e₀ D he₀ IH =>
    intro hdisj hstep
    have hdisjD : Disjoint D E := hdisj.mono_left (Finset.subset_insert e₀ D)
    have hIH := IH hdisjD (fun E' h1 h2 e he hnot =>
      hstep E' h1 (h2.trans (Finset.union_subset_union (Finset.subset_insert e₀ D) le_rfl))
        e (Finset.mem_insert_of_mem he) hnot)
    have he₀DE : e₀ ∉ D ∪ E := by
      rw [Finset.mem_union, not_or]
      exact ⟨he₀, fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e₀ D) h⟩
    have hlast := hstep (D ∪ E) Finset.subset_union_right
      (Finset.union_subset_union (Finset.subset_insert e₀ D) le_rfl) e₀
      (Finset.mem_insert_self e₀ D) he₀DE
    rw [Finset.insert_union, Finset.sum_insert he₀]
    linarith

omit [Fintype V] in
theorem pairSrc_eq_sourcePair_sub (a b : V) : pairSrc a b = sourcePair a b := rfl

omit [Fintype V] in
theorem pair_eq_sourcePair {x y : V} (hxy : x ≠ y) : ({x, y} : Finset V) = sourcePair x y :=
  (sourcePair_eq_pair hxy).symm

/-- **Decoupled correlations vanish.** If every edge of `E` lies inside `T` or outside `T`, then
`⟨σ_p σ_q⟩_E = 0` for `p ∈ T`, `q ∉ T`: flipping every spin outside `T` preserves the weight and
reverses `σ_p σ_q`. -/
theorem expJ_sourcePair_eq_zero_of_noCrossing (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (T : Finset V) (hE : ∀ e ∈ E, ∀ w ∈ e, ∀ w' ∈ e, (w ∈ T ↔ w' ∈ T))
    {p q : V} (hp : p ∈ T) (hq : q ∉ T) :
    expJ E J (fun _ => 0) (spinProd (sourcePair p q)) = 0 := by
  classical
  let φ : ConfigSpace V → ConfigSpace V := fun s v => if v ∈ T then s v else !s v
  have hφ : Function.Involutive φ := by
    intro s
    funext v
    by_cases hv : v ∈ T <;> simp [φ, hv]
  have hspin : ∀ s v, spin (φ s) v = if v ∈ T then spin s v else -spin s v := by
    intro s v
    by_cases hv : v ∈ T
    · simp [φ, hv, spin]
    · simp only [φ, hv, ↓reduceIte, spin]
      cases s v <;> norm_num
  have hbond : ∀ s, ∀ e ∈ E, bond (φ s) e = bond s e := by
    intro s e he
    induction e using Sym2.ind with
    | h x y =>
      have hxy := hE _ he x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)
      rw [bond_mk, bond_mk, hspin, hspin]
      by_cases hx : x ∈ T
      · have hy : y ∈ T := hxy.mp hx
        simp [hx, hy]
      · have hy : y ∉ T := fun h => hx (hxy.mpr h)
        simp [hx, hy]
  have hw : ∀ s, wJ E J (fun _ => 0) (φ s) = wJ E J (fun _ => 0) s := by
    intro s
    unfold wJ
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun e he => by rw [hbond s e he]
  have hsp : ∀ s, spinProd (sourcePair p q) (φ s) = -spinProd (sourcePair p q) s := by
    intro s
    rw [spinProd_sourcePair, spinProd_sourcePair, hspin, hspin]
    simp [hp, hq]
  set N : ℝ := ∑ s, spinProd (sourcePair p q) s * wJ E J (fun _ => 0) s with hN
  have h1 : N = ∑ s, spinProd (sourcePair p q) (φ s) * wJ E J (fun _ => 0) (φ s) :=
    (Equiv.sum_comp (hφ.toPerm φ)
      (fun s => spinProd (sourcePair p q) s * wJ E J (fun _ => 0) s)).symm
  have h2 : ∑ s, spinProd (sourcePair p q) (φ s) * wJ E J (fun _ => 0) (φ s) = -N := by
    rw [hN, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsp, hw]
    ring
  have hNneg : N = -N := h1.trans h2
  have hN0 : N = 0 := by linarith
  unfold expJ
  rw [← hN, hN0, zero_div]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The coupling `1` on the edges of `E` and `0` elsewhere. -/
noncomputable def edgeIndicator (E : Finset (Sym2 V)) : Sym2 V → ℝ :=
  fun e => if e ∈ E then 1 else 0

omit [Fintype V] in
theorem edgeIndicator_nonneg (E : Finset (Sym2 V)) (e : Sym2 V) : 0 ≤ edgeIndicator E e := by
  unfold edgeIndicator
  split <;> norm_num

theorem expectationJ_edgeIndicator {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) (β : ℝ)
    (A : Finset V) : expectationJ G β (edgeIndicator E) A = edgeCorr E β A := by
  have hw : ∀ s : ConfigSpace V,
      boltzmannJ G β (edgeIndicator E) s = wJ E (fun _ => β) (fun _ => 0) s := by
    intro s
    unfold boltzmannJ wJ
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
    rw [← Finset.sum_subset hE (fun e _ he => by simp [edgeIndicator, he])]
    exact Finset.sum_congr rfl fun e he => by simp [edgeIndicator, he]
  unfold expectationJ edgeCorr expJ partitionJ ZJ
  simp_rw [hw]

theorem edgeCorr_sourcePair_nonneg {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) {β : ℝ}
    (hβ : 0 ≤ β) (a b : V) : 0 ≤ edgeCorr E β (sourcePair a b) := by
  rw [← expectationJ_edgeIndicator G hE]
  exact twoPt_nonneg_of_ferro G hβ (fun e _ => edgeIndicator_nonneg E e) a b

/-- **Lebowitz's inequality for edge-set correlations:**
`⟨σ_aσ_bσ_uσ_v⟩ - ⟨σ_aσ_b⟩⟨σ_uσ_v⟩ ≤ ⟨σ_aσ_u⟩⟨σ_bσ_v⟩ + ⟨σ_aσ_v⟩⟨σ_bσ_u⟩`. -/
theorem edgeCorr_truncated_le {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) {β : ℝ}
    (hβ : 0 ≤ β) (a b u v : V) :
    edgeCorr E β (sourcePair a b ∆ sourcePair u v) -
        edgeCorr E β (sourcePair a b) * edgeCorr E β (sourcePair u v) ≤
      edgeCorr E β (sourcePair a u) * edgeCorr E β (sourcePair b v) +
        edgeCorr E β (sourcePair a v) * edgeCorr E β (sourcePair b u) := by
  have h := lebowitz_ursell4_nonpos G hβ (J := edgeIndicator E)
    (fun e _ => edgeIndicator_nonneg E e) a b u v
  simp only [ursell4, fourPt, twoPt, quadSrc, pairSrc_eq_sourcePair_sub,
    expectationJ_edgeIndicator G hE] at h
  linarith

theorem edgeCorr_mono {E₁ E₂ : Finset (Sym2 V)} (h₁₂ : E₁ ⊆ E₂) (hE₂ : E₂ ⊆ G.edgeFinset)
    {β : ℝ} (hβ : 0 ≤ β) (A : Finset V) : edgeCorr E₁ β A ≤ edgeCorr E₂ β A :=
  griffiths_mono E₁ E₂ (fun _ => β) (fun _ => 0) h₁₂ (fun _ _ => hβ) (fun _ => le_rfl)
    (fun _ he _ => G.not_isDiag_of_mem_edgeFinset (hE₂ he)) A

/-- **One edge, two-point form.** Adding a graph edge `{x, y}` to `E ⊆ E(G)` raises `⟨σ_aσ_b⟩` by at
most `⟨σ_aσ_x⟩⟨σ_bσ_y⟩ + ⟨σ_aσ_y⟩⟨σ_bσ_x⟩`, all in the state on `E`. -/
theorem edgeCorr_insert_sub_le {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) {β : ℝ}
    (hβ : 0 ≤ β) {x y : V} (hxyG : s(x, y) ∈ G.edgeFinset) (he : s(x, y) ∉ E) (a b : V) :
    edgeCorr (insert s(x, y) E) β (sourcePair a b) - edgeCorr E β (sourcePair a b) ≤
      edgeCorr E β (sourcePair a x) * edgeCorr E β (sourcePair b y) +
        edgeCorr E β (sourcePair a y) * edgeCorr E β (sourcePair b x) := by
  have hxy : x ≠ y := by
    intro h
    subst h
    exact G.not_isDiag_of_mem_edgeFinset hxyG (Sym2.mk_isDiag_iff.mpr rfl)
  have hZ₁ : 0 ≤ ∑ s, spinProd {x, y} s * wJ E (fun _ => β) (fun _ => 0) s := by
    have hnn := edgeCorr_sourcePair_nonneg G hE hβ x y
    unfold edgeCorr expJ at hnn
    rw [pair_eq_sourcePair hxy]
    exact (div_nonneg_iff.mp hnn).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr (ZJ_pos E _ _)))
  have h1 := expJ_insert_sub_le E (fun _ => β) (fun _ _ => hβ) hxy he hβ hZ₁ (sourcePair a b)
  have h2 := edgeCorr_truncated_le G hE hβ a b x y
  rw [← pair_eq_sourcePair hxy] at h2
  unfold edgeCorr at h2 ⊢
  linarith

/-- The edges of `G` with both ends in `T` (`edgesIn`). -/
noncomputable def edgesInside (T : Finset V) : Finset (Sym2 V) := edgesIn G T

open Classical in
/-- The edges of `G` with both ends outside `T`. -/
noncomputable def edgesOutside (T : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ w ∈ e, w ∉ T

open Classical in
/-- The edges of `G` with exactly one end in `T`. -/
noncomputable def edgesCrossing (T : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ¬ (∀ w ∈ e, w ∈ T) ∧ ∃ w ∈ e, w ∈ T

theorem edgesInside_eq_edgesIn (T : Finset V) : edgesInside G T = edgesIn G T := rfl

/-- **Box-to-graph comparison.** For `a, b ∈ T`,
`⟨σ_aσ_b⟩_G - ⟨σ_aσ_b⟩_{G[T]} ≤ ∑_{e = {u,v} crossing T} (⟨σ_aσ_u⟩_G + ⟨σ_aσ_v⟩_G)`. -/
theorem edgeCorr_full_sub_inside_le {β : ℝ} (hβ : 0 ≤ β) (T : Finset V) {a b : V}
    (ha : a ∈ T) :
    edgeCorr G.edgeFinset β (sourcePair a b) - edgeCorr (edgesInside G T) β (sourcePair a b) ≤
      ∑ e ∈ edgesCrossing G T,
        Sym2.lift ⟨fun u v => edgeCorr G.edgeFinset β (sourcePair a u) +
          edgeCorr G.edgeFinset β (sourcePair a v), fun _ _ => add_comm _ _⟩ e := by
  classical
  set Ein := edgesInside G T
  set Eout := edgesOutside G T
  set D := edgesCrossing G T
  have hEin : Ein ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hEout : Eout ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hD : D ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hdisj1 : Disjoint Eout Ein := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    induction e using Sym2.ind with
    | h x y => exact h1' x (Sym2.mem_mk_left x y) (h2' x (Sym2.mem_mk_left x y))
  have hdisj2 : Disjoint D (Eout ∪ Ein) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, hnin, w, hw, hwT⟩ := Finset.mem_filter.mp h1
    rcases Finset.mem_union.mp h2 with h | h
    · exact (Finset.mem_filter.mp h).2 w hw hwT
    · exact hnin (Finset.mem_filter.mp h).2
  have hall : D ∪ (Eout ∪ Ein) = G.edgeFinset := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_union.mp he with h | h
      · exact hD h
      · rcases Finset.mem_union.mp h with h | h
        · exact hEout h
        · exact hEin h
    · intro he
      by_cases hin : ∀ w ∈ e, w ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hin⟩))
      · by_cases hout : ∀ w ∈ e, w ∉ T
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, hout⟩))
        · push Not at hout
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hin, hout⟩)
  have hEoutIn : Eout ∪ Ein ⊆ G.edgeFinset := Finset.union_subset hEout hEin
  -- phase 1: the edges outside `T` cost nothing
  have hphase1 : edgeCorr (Eout ∪ Ein) β (sourcePair a b) - edgeCorr Ein β (sourcePair a b) ≤
      ∑ e ∈ Eout, (0 : ℝ) := by
    refine expJ_union_sub_le_sum (fun _ => β) (sourcePair a b) Ein (fun _ => 0) Eout hdisj1 ?_
    intro E' _ hE' e he hnot
    have hE'G : E' ⊆ G.edgeFinset := hE'.trans hEoutIn
    have hnc : ∀ f ∈ E', ∀ w ∈ f, ∀ w' ∈ f, (w ∈ T ↔ w' ∈ T) := by
      intro f hf w hw w' hw'
      rcases Finset.mem_union.mp (hE' hf) with h | h
      · have := (Finset.mem_filter.mp h).2
        exact ⟨fun h1 => absurd h1 (this w hw), fun h1 => absurd h1 (this w' hw')⟩
      · have := (Finset.mem_filter.mp h).2
        exact ⟨fun _ => this w' hw', fun _ => this w hw⟩
    have heG := hEout he
    have heout := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | h x y =>
      have hx : x ∉ T := heout x (Sym2.mem_mk_left x y)
      have hy : y ∉ T := heout y (Sym2.mem_mk_right x y)
      have hstep := edgeCorr_insert_sub_le G hE'G hβ heG hnot a b
      have h0x : edgeCorr E' β (sourcePair a x) = 0 :=
        expJ_sourcePair_eq_zero_of_noCrossing E' _ T hnc ha hx
      have h0y : edgeCorr E' β (sourcePair a y) = 0 :=
        expJ_sourcePair_eq_zero_of_noCrossing E' _ T hnc ha hy
      rw [h0x, h0y] at hstep
      unfold edgeCorr at hstep
      linarith
  -- phase 2: each crossing edge costs at most `G(a, u) + G(a, v)`
  have hphase2 : edgeCorr (D ∪ (Eout ∪ Ein)) β (sourcePair a b) -
      edgeCorr (Eout ∪ Ein) β (sourcePair a b) ≤
      ∑ e ∈ D, Sym2.lift ⟨fun u v => edgeCorr G.edgeFinset β (sourcePair a u) +
          edgeCorr G.edgeFinset β (sourcePair a v), fun _ _ => add_comm _ _⟩ e := by
    refine expJ_union_sub_le_sum (fun _ => β) (sourcePair a b) (Eout ∪ Ein) _ D hdisj2 ?_
    intro E' _ hE' e he hnot
    have hE'G : E' ⊆ G.edgeFinset := hE'.trans hall.le
    have heG := hD he
    induction e using Sym2.ind with
    | h x y =>
      have hstep := edgeCorr_insert_sub_le G hE'G hβ heG hnot a b
      have hax' : edgeCorr E' β (sourcePair a x) ≤ edgeCorr G.edgeFinset β (sourcePair a x) :=
        edgeCorr_mono G hE'G le_rfl hβ _
      have hay' : edgeCorr E' β (sourcePair a y) ≤ edgeCorr G.edgeFinset β (sourcePair a y) :=
        edgeCorr_mono G hE'G le_rfl hβ _
      have hax0 := edgeCorr_sourcePair_nonneg G hE'G hβ a x
      have hay0 := edgeCorr_sourcePair_nonneg G hE'G hβ a y
      have hby1 := edgeCorr_le_one E' β (sourcePair b y)
      have hbx1 := edgeCorr_le_one E' β (sourcePair b x)
      have hby0 := edgeCorr_sourcePair_nonneg G hE'G hβ b y
      have hbx0 := edgeCorr_sourcePair_nonneg G hE'G hβ b x
      have hp1 : edgeCorr E' β (sourcePair a x) * edgeCorr E' β (sourcePair b y) ≤
          edgeCorr G.edgeFinset β (sourcePair a x) :=
        (mul_le_of_le_one_right hax0 hby1).trans hax'
      have hp2 : edgeCorr E' β (sourcePair a y) * edgeCorr E' β (sourcePair b x) ≤
          edgeCorr G.edgeFinset β (sourcePair a y) :=
        (mul_le_of_le_one_right hay0 hbx1).trans hay'
      change expJ (insert s(x, y) E') (fun _ => β) (fun _ => 0) (spinProd (sourcePair a b)) -
          expJ E' (fun _ => β) (fun _ => 0) (spinProd (sourcePair a b)) ≤
        edgeCorr G.edgeFinset β (sourcePair a x) + edgeCorr G.edgeFinset β (sourcePair a y)
      unfold edgeCorr at hstep hp1 hp2 ⊢
      linarith
  have hsum0 : ∑ e ∈ Eout, (0 : ℝ) = 0 := Finset.sum_const_zero
  rw [hall] at hphase2
  linarith

end FiniteGraph

/-! ## B. Torus correlations as edge-set correlations -/

section Torus

variable {d k : ℕ}

theorem isingTorusTwoPoint_eq_edgeCorr (β : ℝ) (a b : IsingDyadicTorus d k) :
    isingTorusTwoPoint β a b =
      edgeCorr (isingTorusGraph d k).edgeFinset β (sourcePair a b) := by
  rw [isingTorusTwoPoint_eq_twoPointJ_unitEdge, twoPointJ, expectationJ_eq_expJ, edgeCorr]
  exact expJ_congr_couplings _
    (fun e he => by rw [unitEdgeCoupling_edgeFinset _ he, mul_one]) _ _

theorem twoPointJ_couplingIn_eq_edgeCorr (β : ℝ) (T : Finset (IsingDyadicTorus d k))
    (a b : IsingDyadicTorus d k) :
    twoPointJ (isingTorusGraph d k) β
        (couplingIn (unitEdgeCoupling (isingTorusGraph d k)) T) a b =
      edgeCorr (edgesInside (isingTorusGraph d k) T) β (sourcePair a b) := by
  rw [twoPointJ, expectationJ_couplingIn_eq_expJ, edgeCorr, edgesInside_eq_edgesIn]
  exact expJ_congr_couplings _ (fun e he => by
    rw [unitEdgeCoupling_edgeFinset _ (Finset.mem_filter.mp he).1, mul_one]) _ _

/-! ## C. Crossing edges of an embedded box lie in an annulus -/

theorem isingTorusImageFinset_box_mono {m n : ℕ} (hmn : m ≤ n) :
    isingTorusImageFinset k (Ising.boxFinset d m) ⊆
      isingTorusImageFinset k (Ising.boxFinset d n) := by
  apply Finset.image_subset_image
  intro x hx
  exact Ising.mem_boxFinset.mpr (box_mono d hmn (Ising.mem_boxFinset.mp hx))

/-- A torus neighbour of `ι(z)`, `z ∈ B_n`, is the image of a point of `B_{n+1}`. -/
theorem isingTorus_adj_mem_image_succ {n : ℕ} {z : Site d} (hz : z ∈ box d n)
    {w' : IsingDyadicTorus d k}
    (hadj : (isingTorusGraph d k).Adj (isingSiteToDyadicTorus k z) w') :
    w' ∈ isingTorusImageFinset k (Ising.boxFinset d (n + 1)) := by
  rw [mem_isingTorusImageFinset]
  obtain ⟨i, h | h⟩ := hadj
  · refine ⟨coordShift z i (stepSign true),
      Ising.mem_boxFinset.mpr (coordShift_mem_box_succ hz i true), ?_⟩
    rw [isingSiteToDyadicTorus_coordShift, h]
    rfl
  · refine ⟨coordShift z i (stepSign false),
      Ising.mem_boxFinset.mpr (coordShift_mem_box_succ hz i false), ?_⟩
    rw [isingSiteToDyadicTorus_coordShift, h]
    simp

/-- Both ends of an edge crossing `ι(B_{m+1})` lie in the annulus `ι(B_{m+2}) \ ι(B_m)`. -/
theorem edgesCrossing_mem_annulus {m : ℕ} {e : Sym2 (IsingDyadicTorus d k)}
    (he : e ∈ edgesCrossing (isingTorusGraph d k)
      (isingTorusImageFinset k (Ising.boxFinset d (m + 1)))) :
    ∀ w ∈ e, w ∈ isingTorusImageFinset k (Ising.boxFinset d (m + 2)) \
      isingTorusImageFinset k (Ising.boxFinset d m) := by
  classical
  set T := isingTorusImageFinset k (Ising.boxFinset d (m + 1)) with hT
  obtain ⟨heG, hnin, w₀, hw₀e, hw₀T⟩ := Finset.mem_filter.mp he
  push Not at hnin
  obtain ⟨w₁, hw₁e, hw₁T⟩ := hnin
  have hne : w₀ ≠ w₁ := fun h => hw₁T (h ▸ hw₀T)
  have hes : e = s(w₀, w₁) := (Sym2.mem_and_mem_iff hne).mp ⟨hw₀e, hw₁e⟩
  subst hes
  have hadj : (isingTorusGraph d k).Adj w₀ w₁ := SimpleGraph.mem_edgeFinset.mp heG
  obtain ⟨z₀, hz₀, rfl⟩ := mem_isingTorusImageFinset.mp hw₀T
  have hw₁ : w₁ ∈ isingTorusImageFinset k (Ising.boxFinset d (m + 2)) :=
    isingTorus_adj_mem_image_succ (Ising.mem_boxFinset.mp hz₀) hadj
  have hsubT : isingTorusImageFinset k (Ising.boxFinset d m) ⊆ T :=
    isingTorusImageFinset_box_mono (Nat.le_succ m)
  intro w hw
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · refine Finset.mem_sdiff.mpr ⟨isingTorusImageFinset_box_mono (by omega) hw₀T, ?_⟩
    intro hm
    obtain ⟨z, hz, hzeq⟩ := mem_isingTorusImageFinset.mp hm
    rw [← hzeq] at hadj
    exact hw₁T (isingTorus_adj_mem_image_succ (Ising.mem_boxFinset.mp hz) hadj)
  · exact Finset.mem_sdiff.mpr ⟨hw₁, fun hm => hw₁T (hsubT hm)⟩

/-- Each torus site has `2d` edges: `∑_{e} (h(u) + h(v)) = 2 d ∑_w h(w)`. -/
theorem isingTorus_sum_edgeFinset_lift (h : IsingDyadicTorus d k → ℝ) :
    ∑ e ∈ (isingTorusGraph d k).edgeFinset,
        Sym2.lift ⟨fun u v => h u + h v, fun _ _ => add_comm _ _⟩ e =
      2 * d * ∑ w, h w := by
  rw [← Finset.sum_coe_sort, ← (isingTorusIndexedEdgeEquiv (d := d) (k := k)).sum_comp]
  simp only [isingTorusIndexedEdgeEquiv, Equiv.ofBijective_apply, isingTorusIndexedEdge,
    Sym2.lift_mk]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib]
  have htr : ∀ i : Fin d, ∑ x : IsingDyadicTorus d k, h (x + isingTorusStep i) = ∑ x, h x :=
    fun i => Fintype.sum_equiv (Equiv.addRight (isingTorusStep i)) _ _ (fun _ => rfl)
  rw [Finset.sum_comm (f := fun x (i : Fin d) => h (x + isingTorusStep i))]
  simp only [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-! ## D. The averaged box-to-torus comparison -/

theorem sum_range_sub_two_shift (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (g (n + 2) - g n) = g (N + 1) + g N - g 1 - g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The free box two-point function is the `freeCorr` of the box (relabelling `sctBox ≃ boxFinset`).
-/
theorem freeBoxTwoPoint_eq_freeCorr_sub
    (beta : ℝ) (n : ℕ) (x y : Site d)
    (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    freeBoxTwoPoint d n beta x y =
      freeCorr d beta (Ising.boxFinset d n)
        ⟨x, Ising.mem_boxFinset.mpr hx⟩
        ⟨y, Ising.mem_boxFinset.mpr hy⟩ := by
  let eqv : sctBox d n ≃ {x // x ∈ Ising.boxFinset d n} :=
    { toFun := fun x => ⟨x.1, Ising.mem_boxFinset.mpr x.2⟩
      invFun := fun x => ⟨x.1, Ising.mem_boxFinset.mp x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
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
    eqv (fun _ _ => Iff.rfl) beta 0 ({a, b} : Finset (sctBox d n))
  have hmap : ({a, b} : Finset (sctBox d n)).map eqv.toEmbedding =
      ({⟨x, Ising.mem_boxFinset.mpr hx⟩,
        ⟨y, Ising.mem_boxFinset.mpr hy⟩} : Finset {z // z ∈ Ising.boxFinset d n}) := by
    ext z
    simp [a, b, eqv]
  rw [hsupp, hrel, hmap, freeCorr, ite_eq_right]
  intro h
  exact hxy (congrArg Subtype.val h)

theorem origin_mem_boxFinset_sub (n : ℕ) : Percolation.origin d ∈ Ising.boxFinset d n :=
  Ising.mem_boxFinset.mpr (origin_mem_box' n)

/-- **One box.** For `x ∈ B_{r+1}`, `x ≠ 0`:
`G_T(0, ι x) - G(0, x) ≤ 2 d ∑_{w ∈ ι(B_{r+2}) \ ι(B_r)} G_T(0, w)`. -/
theorem isingTorusTwoPoint_sub_freeTwoPoint_le_annulus {β : ℝ} (hβ : 0 ≤ β) {x : Site d}
    (hx0 : x ≠ Percolation.origin d) {r : ℕ} (hxr : x ∈ box d (r + 1))
    (hside : 2 * (r + 2) < isingDyadicSide k) :
    isingTorusTwoPoint β 0 (isingSiteToDyadicTorus k x) -
        freeTwoPoint d β (Percolation.origin d) x ≤
      2 * d * ∑ w ∈ isingTorusImageFinset k (Ising.boxFinset d (r + 2)) \
          isingTorusImageFinset k (Ising.boxFinset d r), isingTorusTwoPoint β 0 w := by
  classical
  set S := Ising.boxFinset d (r + 1) with hS
  set T := isingTorusImageFinset k S with hT
  set Ann := isingTorusImageFinset k (Ising.boxFinset d (r + 2)) \
    isingTorusImageFinset k (Ising.boxFinset d r) with hAnn
  have h0S : Percolation.origin d ∈ S := origin_mem_boxFinset_sub (r + 1)
  have hxS : x ∈ S := Ising.mem_boxFinset.mpr hxr
  have h0T : (0 : IsingDyadicTorus d k) ∈ T := zero_mem_isingTorusImageFinset h0S
  have hmain := edgeCorr_full_sub_inside_le (isingTorusGraph d k) hβ T
    (b := isingSiteToDyadicTorus k x) h0T
  -- the torus term
  rw [← isingTorusTwoPoint_eq_edgeCorr] at hmain
  -- the box term
  have hloc := isingTorus_localizedTwoPoint_eq_freeCorr (k := k) S
    (fun _ hz => Ising.mem_boxFinset.mp hz) (by omega) β
    ⟨Percolation.origin d, h0S⟩ ⟨x, hxS⟩
  rw [isingSiteToDyadicTorus_origin, twoPointJ_couplingIn_eq_edgeCorr] at hloc
  rw [hloc] at hmain
  have hbox : freeCorr d β S ⟨Percolation.origin d, h0S⟩ ⟨x, hxS⟩ ≤
      freeTwoPoint d β (Percolation.origin d) x := by
    have h := freeBoxTwoPoint_eq_freeCorr_sub β (r + 1) (Percolation.origin d) x
      (origin_mem_box' (r + 1)) hxr (Ne.symm hx0)
    rw [← h]
    refine freeBoxTwoPoint_le_freeTwoPoint β hβ (r + 1) _ _ ?_
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h0S
    · rw [Finset.mem_singleton.mp hz]
      exact hxS
  -- the crossing sum
  set h : IsingDyadicTorus d k → ℝ := fun w => if w ∈ Ann then isingTorusTwoPoint β 0 w else 0
    with hh
  have hcross : ∑ e ∈ edgesCrossing (isingTorusGraph d k) T,
      Sym2.lift ⟨fun u v => edgeCorr (isingTorusGraph d k).edgeFinset β (sourcePair 0 u) +
        edgeCorr (isingTorusGraph d k).edgeFinset β (sourcePair 0 v),
        fun _ _ => add_comm _ _⟩ e ≤
      2 * d * ∑ w ∈ Ann, isingTorusTwoPoint β 0 w := by
    have hcongr : ∀ e ∈ edgesCrossing (isingTorusGraph d k) T,
        Sym2.lift ⟨fun u v => edgeCorr (isingTorusGraph d k).edgeFinset β (sourcePair 0 u) +
          edgeCorr (isingTorusGraph d k).edgeFinset β (sourcePair 0 v),
          fun _ _ => add_comm _ _⟩ e =
        Sym2.lift ⟨fun u v => h u + h v, fun _ _ => add_comm _ _⟩ e := by
      intro e he
      have hann : ∀ w ∈ e, w ∈ Ann := edgesCrossing_mem_annulus (m := r) he
      induction e using Sym2.ind with
      | h u v =>
        simp only [Sym2.lift_mk, hh, hann u (Sym2.mem_mk_left u v),
          hann v (Sym2.mem_mk_right u v), ↓reduceIte, isingTorusTwoPoint_eq_edgeCorr]
    have hhnn : ∀ w, 0 ≤ h w := by
      intro w
      simp only [hh]
      split
      · exact isingTorusTwoPoint_nonneg hβ _ _
      · exact le_rfl
    rw [Finset.sum_congr rfl hcongr]
    calc _ ≤ ∑ e ∈ (isingTorusGraph d k).edgeFinset,
          Sym2.lift ⟨fun u v => h u + h v, fun _ _ => add_comm _ _⟩ e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro e _ _
          induction e using Sym2.ind with
          | h u v => exact add_nonneg (hhnn u) (hhnn v)
      _ = 2 * d * ∑ w, h w := isingTorus_sum_edgeFinset_lift h
      _ = 2 * d * ∑ w ∈ Ann, isingTorusTwoPoint β 0 w := by
          congr 1
          rw [← Finset.sum_filter]
          congr 1
          ext w
          simp
  linarith

/-- **Averaging over `N` boxes.** For `x ∈ B_R`, `x ≠ 0` and `2 (R + N + 1) < L`:
`N (G_T(0, ι x) - G(0, x)) ≤ 4 d χ_T`. -/
theorem isingTorusTwoPoint_sub_freeTwoPoint_mul_le {β : ℝ} (hβ : 0 ≤ β) {x : Site d}
    (hx0 : x ≠ Percolation.origin d) {R : ℕ} (hxR : x ∈ box d R) (N : ℕ)
    (hside : 2 * (R + N + 1) < isingDyadicSide k) :
    (N : ℝ) * (isingTorusTwoPoint β 0 (isingSiteToDyadicTorus k x) -
        freeTwoPoint d β (Percolation.origin d) x) ≤
      4 * d * ∑ w : IsingDyadicTorus d k, isingTorusTwoPoint β 0 w := by
  set χ := ∑ w : IsingDyadicTorus d k, isingTorusTwoPoint β 0 w with hχ
  set g : ℕ → ℝ := fun m =>
    ∑ w ∈ isingTorusImageFinset k (Ising.boxFinset d (R + m)), isingTorusTwoPoint β 0 w with hg
  have hg0 : ∀ m, 0 ≤ g m := fun m =>
    Finset.sum_nonneg fun w _ => isingTorusTwoPoint_nonneg hβ _ _
  have hgχ : ∀ m, g m ≤ χ := fun m =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun w _ _ => isingTorusTwoPoint_nonneg hβ _ _)
  have hstep : ∀ n ∈ Finset.range N,
      isingTorusTwoPoint β 0 (isingSiteToDyadicTorus k x) -
          freeTwoPoint d β (Percolation.origin d) x ≤
        2 * d * (g (n + 2) - g n) := by
    intro n hn
    have hnN := Finset.mem_range.mp hn
    have h := isingTorusTwoPoint_sub_freeTwoPoint_le_annulus (k := k) hβ hx0 (r := R + n)
      (box_mono d (by omega) hxR) (by omega)
    have hsub : isingTorusImageFinset k (Ising.boxFinset d (R + n)) ⊆
        isingTorusImageFinset k (Ising.boxFinset d (R + n + 2)) :=
      isingTorusImageFinset_box_mono (by omega)
    rw [Finset.sum_sdiff_eq_sub hsub] at h
    have e2 : R + n + 2 = R + (n + 2) := by omega
    rw [e2] at h
    exact h
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    sum_range_sub_two_shift] at hsum
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  have hbound : g (N + 1) + g N - g 1 - g 0 ≤ 2 * χ := by
    linarith [hgχ (N + 1), hgχ N, hg0 1, hg0 0]
  calc _ ≤ 2 * d * (g (N + 1) + g N - g 1 - g 0) := hsum
    _ ≤ 2 * d * (2 * χ) := mul_le_mul_of_nonneg_left hbound hd
    _ = 4 * d * χ := by ring

/-! ## E. The subcritical limit -/

theorem tendsto_isingDyadicSide : Tendsto isingDyadicSide atTop atTop := by
  unfold isingDyadicSide
  rw [Filter.tendsto_add_atTop_iff_nat]
  exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two

/-- **The subcritical torus limit.** For `d ≥ 2` and `0 ≤ β < β_c`, the dyadic-torus two-point
function converges to the infinite-volume free-boundary two-point function. -/
theorem isingTorusTwoPoint_tendsto_freePhysTwoPoint (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < IsingFK.betaC (Ising.magnetization d)) : IsingTorusTwoPointLimit d β := by
  intro x
  by_cases hx0 : x = Percolation.origin d
  · subst hx0
    have h0 : ∀ K : ℕ, isingSiteToDyadicTorus K (Percolation.origin d) = 0 :=
      fun K => isingSiteToDyadicTorus_origin
    simp only [h0, isingTorusTwoPoint_zero_zero, freePhysTwoPoint]
    exact tendsto_const_nhds
  rw [freePhysTwoPoint, ite_eq_right_iff.mpr (fun h => absurd h hx0)]
  set F := freeTwoPoint d β (Percolation.origin d) x with hF
  obtain ⟨R, hxR⟩ : ∃ R, x ∈ box d R :=
    ⟨∑ i, (x i).natAbs, fun i => Finset.single_le_sum (f := fun j => (x j).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  rw [tendsto_order]
  constructor
  · -- lower half: box `≤` torus
    intro a ha
    have hlim : Tendsto (fun n => freeBoxTwoPoint d n β (Percolation.origin d) x) atTop
        (𝓝 F) := by
      simpa [freeBoxTwoPoint, freeTwoPoint, hF] using
        integral_freeMeasure_spinProd_tendsto_freeState d β hβ
          ({Percolation.origin d, x} : Finset (Site d))
    obtain ⟨n, hna, hnR⟩ :=
      ((hlim.eventually (lt_mem_nhds ha)).and (eventually_ge_atTop R)).exists
    filter_upwards [tendsto_isingDyadicSide.eventually_gt_atTop (2 * (n + 1))] with K hK
    have hxn : x ∈ box d n := box_mono d hnR hxR
    have h := freeBoxTwoPoint_eq_freeCorr_sub β n (Percolation.origin d) x
      (origin_mem_box' n) hxn (Ne.symm hx0)
    have htor := freeCorr_le_isingTorusTwoPoint (S := Ising.boxFinset d n) (R := n) (k := K)
      (fun _ hz => Ising.mem_boxFinset.mp hz) hK β hβ
      ⟨Percolation.origin d, origin_mem_boxFinset_sub n⟩ ⟨x, Ising.mem_boxFinset.mpr hxn⟩
    rw [isingSiteToDyadicTorus_origin] at htor
    rw [h] at hna
    exact hna.trans_le htor
  · -- upper half: shell averaging
    intro a ha
    obtain ⟨C, hC, hsusc⟩ := isingTorus_susceptibility_eventually_bounded_subcritical
      (d := d) hd β hβ hlt
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * d * C / (a - F))
    set N := N₀ + 1 with hN
    have hNpos : (0 : ℝ) < N := by positivity
    have haF : 0 < a - F := sub_pos.mpr ha
    have hNbig : 4 * d * C / N < a - F := by
      rw [div_lt_iff₀ hNpos]
      have := (div_lt_iff₀ haF).mp hN₀
      have hN1 : (N₀ : ℝ) < N := by rw [hN]; push_cast; linarith
      nlinarith
    filter_upwards [hsusc, tendsto_isingDyadicSide.eventually_gt_atTop (2 * (R + N + 1))]
      with K hK hside
    have hmul := isingTorusTwoPoint_sub_freeTwoPoint_mul_le (k := K) hβ hx0 hxR N hside
    have hd0 : (0 : ℝ) ≤ 4 * d := by positivity
    have hmul' : (N : ℝ) * (isingTorusTwoPoint β 0 (isingSiteToDyadicTorus K x) - F) ≤
        4 * d * C := hmul.trans (mul_le_mul_of_nonneg_left hK hd0)
    have hdiff : isingTorusTwoPoint β 0 (isingSiteToDyadicTorus K x) - F ≤ 4 * d * C / N := by
      rw [le_div_iff₀ hNpos]
      linarith
    linarith

/-- **The named Prop of `IsingGradientRegularity4D`, proved:** the torus limit holds on the whole
subcritical interval `[0, β_c(d))`, for every `d ≥ 2`. -/
theorem isingTorusTwoPointLimitBelow_betaC (hd : 2 ≤ d) :
    IsingTorusTwoPointLimitBelow d (Ising.betaC d) := by
  intro β hβ hlt
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd] at hlt
  exact isingTorusTwoPoint_tendsto_freePhysTwoPoint hd hβ hlt

theorem betaC_pos_of_two_le (hd : 2 ≤ d) : 0 < Ising.betaC d := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd, isingFK_betaC_eq_tildeBetaCIsing hd]
  exact tildeBetaCIsing_pos hd

/-- **Infinite-volume gradient bound below `β_c`, unconditional:** for `d ≥ 2`, `0 ≤ β < β_c(d)`,
`|G(r e + y) - G((r+1) e + y)| ≤ (2/r) G(⌊r/2⌋ e)` for `r ≥ 2`, `y_i = 0`. -/
theorem freePhysTwoPoint_gradient_le_subcritical (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) (i : Fin d) (y : Site d) (hy : y i = 0) {r : ℕ} (hr : 2 ≤ r) :
    |freePhysTwoPoint d β (axisPoint i r + y) - freePhysTwoPoint d β (axisPoint i (r + 1) + y)| ≤
      (2 / (r : ℝ)) * freePhysTwoPoint d β (axisPoint i (r / 2)) :=
  freePhysTwoPoint_gradient_le_of_torusLimit hβ (isingTorusTwoPointLimitBelow_betaC hd β hβ hlt)
    i y hy hr

/-- **The same bound at `β_c(d)`, unconditional, every `d ≥ 2`.** -/
theorem freePhysTwoPoint_critical_gradient_le (hd : 2 ≤ d) (i : Fin d) (y : Site d)
    (hy : y i = 0) {r : ℕ} (hr : 2 ≤ r) :
    |freePhysTwoPoint d (Ising.betaC d) (axisPoint i r + y) -
        freePhysTwoPoint d (Ising.betaC d) (axisPoint i (r + 1) + y)| ≤
      (2 / (r : ℝ)) * freePhysTwoPoint d (Ising.betaC d) (axisPoint i (r / 2)) :=
  freePhysTwoPoint_gradient_le_of_torusLimitBelow (betaC_pos_of_two_le hd)
    (isingTorusTwoPointLimitBelow_betaC hd) i y hy hr

/-- **ADC §5.5 gradient regularity at `β_c(4)`, with no hypothesis:**
`∃ C > 0, |G(r e_i + y) - G((r+1) e_i + y)| ≤ C / r³` for all `r ≥ 2` and `y_i = 0`. -/
theorem ising4d_critical_gradient_le_uncond :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 4) (y : Site 4), y i = 0 → ∀ r : ℕ, 2 ≤ r →
      |freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i r + y) -
          freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i (r + 1) + y)| ≤ C / (r : ℝ) ^ 3 :=
  ising4d_critical_gradient_le (isingTorusTwoPointLimitBelow_betaC (by norm_num))

end Torus

end Triviality
end Ising
end StatMech
