/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BondReflectionDefs
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.CriticalFreeAxisDecay

/-!
# Axial bond-plane reflection positivity of the critical free Ising state

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`transfer.tex`, Section `sec:raw`: for an axial unit direction `b` the transfer
`T[A] = [τ_b A]` is positive because `([A], T[A]) = 𝔼[(Θ_{h-1/2} Ā) A]` with `Θ_{h-1/2}` the
reflection in a *bond* plane.
Site-plane reflection positivity (`LatticeReflection.lean`) only gives `τ_{2b}`.

This file proves `CriticalBondRP d` for `d ≥ 3` (`criticalBondRP`): the critical free state is
reflection positive in every axial bond plane `x_i = a + 1/2`.

Route.
* **Finite graphs** (`sum_isingWeight_bondRefl_nonneg`). Let `θ` be a fixed-point-free involution
  of a finite graph swapping a set `A` with its complement, whose crossing edges are the pairs
  `{x, θx}`.
  Writing `e^{β σ_x σ_y} = cosh β + sinh β σ_x σ_y` (`isingWeight_factor`), the zero-field weight is
  `W(σ) W(σ∘θ) ∏_{x ∈ C} (cosh β + sinh β σ_x (σ∘θ)_x)`, `W` the product over edges inside `A`.
  Expanding the product over the crossing set `C`, every term is `c_S ψ_S(σ) ψ_S(σ∘θ)` with
  `c_S = sinh^{|S|} β cosh^{|C \ S|} β ≥ 0` (`β ≥ 0`), and the uniform measure is reflection
  positive without a plane (`sum_mul_comp_refl_nonneg`).
* **Bond-symmetric slabs** (`slabMeasure`): the free Ising measure on
  `[-n, n]^{d-1} × [-n+1, n]` (coordinate `i`), which `x_i ↦ 1 - x_i` maps to itself.
* **Sandwich**: by Griffiths II on induced subgraphs (`isingExpectation_spinProd_induce_le`),
  `⟨σ_A⟩_{Λ_n} ≤ ⟨σ_A⟩_{slab n+1} ≤ ⟨σ_A⟩_{Λ_{n+1}}`, so the slab spin products converge to those of
  the free state along the full sequence (`integral_freeMeasure_spinProd_tendsto_freeState`), and
  hence the slab measures converge weakly (spin products are uniformly dense, Stone-Weierstrass).
* **Shift**: the plane `x_i = a + 1/2` is the plane `x_i = 1/2` translated by `a e_i`, and the
  critical free state is translation invariant (`freeState_map_shift_at_betaC`, `d ≥ 3`).
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BoundedContinuousFunction

namespace StatMech

namespace Ising

namespace Scaling

namespace LatticeReflection

open StatMech.Lattice StatMech.Sharpness StatMech.ConfigSpace StatMech.Ising.Infrared

/-! ## A. Bond reflection positivity on a finite graph -/

section Abstract

variable {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]

omit [Fintype X] [DecidableEq X] in
lemma bond_comp (τ : ConfigSpace X) (θ : X → X) (e : Sym2 X) :
    bond (τ ∘ θ) e = bond τ (e.map θ) := by
  induction e with | h x y => rfl

/-- **Bond reflection positivity of the zero-field Ising weight on a finite graph.** Let `θ` be an
involution of the vertices that preserves adjacency and swaps `A` with its complement, and such that
every edge from `A` to its complement is of the form `{x, θ x}`. Then for `β ≥ 0` and `φ` depending
only on the spins in `A`, `0 ≤ ∑_σ w(σ) φ(σ∘θ) φ(σ)`. -/
theorem sum_isingWeight_bondRefl_nonneg (θ : X → X) (hθ : ∀ x, θ (θ x) = x)
    (A : X → Prop) (hA : ∀ x, A x ↔ ¬ A (θ x))
    (hadj : ∀ x y, G.Adj x y → G.Adj (θ x) (θ y))
    (hcross : ∀ x y, G.Adj x y → A x → ¬ A y → y = θ x)
    (β : ℝ) (hβ : 0 ≤ β)
    (φ : ConfigSpace X → ℝ) (hφ : ∀ τ τ' : ConfigSpace X, (∀ x, A x → τ x = τ' x) → φ τ = φ τ') :
    0 ≤ ∑ τ : ConfigSpace X, isingWeight G β 0 τ * (φ (τ ∘ θ) * φ τ) := by
  classical
  set c := Real.cosh β
  set s := Real.sinh β
  have hs : 0 ≤ s := Real.sinh_nonneg_iff.mpr hβ
  have hc : 0 ≤ c := (Real.cosh_pos β).le
  let g : ConfigSpace X → Sym2 X → ℝ := fun τ e => c + bond τ e * s
  let E := G.edgeFinset
  let pA : Sym2 X → Prop := fun e => ∀ x ∈ e, A x
  let pB : Sym2 X → Prop := fun e => ∀ x ∈ e, ¬ A x
  let EA := E.filter pA
  let EB := (E.filter (fun e => ¬ pA e)).filter pB
  let EX := (E.filter (fun e => ¬ pA e)).filter (fun e => ¬ pB e)
  let C : Finset X := univ.filter (fun x => A x ∧ G.Adj x (θ x))
  let W : ConfigSpace X → ℝ := fun τ => ∏ e ∈ EA, g τ e
  have hθA : ∀ x, ¬ A x → A (θ x) := fun x hx => by
    have := hA x; tauto
  have hθA' : ∀ x, A x → ¬ A (θ x) := fun x hx => (hA x).1 hx
  -- the weight
  have hw : ∀ τ, isingWeight G β 0 τ = ∏ e ∈ E, g τ e := by
    intro τ
    rw [isingWeight_factor]
    simp [g, E, c, s]
  have hmapE : ∀ e ∈ E, e.map θ ∈ E := by
    intro e he
    induction e with
    | h x y =>
      simp only [E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk] at he ⊢
      exact hadj x y he
  have hmapmap : ∀ e : Sym2 X, (e.map θ).map θ = e := by
    intro e; induction e with | h x y => simp [hθ]
  have hEB : ∀ τ, ∏ e ∈ EB, g τ e = W (τ ∘ θ) := by
    intro τ
    refine Finset.prod_nbij' (fun e => e.map θ) (fun e => e.map θ) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [EB, EA, mem_filter] at he ⊢
      refine ⟨hmapE e he.1.1, ?_⟩
      intro z hz
      rw [Sym2.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hθA w (he.2 w hw)
    · intro e he
      simp only [EB, EA, mem_filter] at he ⊢
      have hall : ∀ z ∈ e.map θ, ¬ A z := by
        intro z hz
        rw [Sym2.mem_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact hθA' w (he.2 w hw)
      refine ⟨⟨hmapE e he.1, ?_⟩, hall⟩
      intro hall'
      exact hall _ (Sym2.out_fst_mem _) (hall' _ (Sym2.out_fst_mem _))
    · intro e _; exact hmapmap e
    · intro e _; exact hmapmap e
    · intro e _
      simp only [g, bond_comp, hmapmap]
  have hEX : ∀ τ, ∏ e ∈ EX, g τ e =
      ∏ x ∈ C, (s * (spin τ x * spin (τ ∘ θ) x) + c) := by
    intro τ
    symm
    refine Finset.prod_bij (fun x _ => s(x, θ x)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [C, mem_filter, mem_univ, true_and] at hx
      simp only [EX, E, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pA, pB,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hx.2, fun h => hθA' x hx.1 h.2⟩, fun h => h.1 hx.1⟩
    · intro x hx y hy hxy
      simp only [C, mem_filter, mem_univ, true_and] at hx hy
      rcases Sym2.eq_iff.1 hxy with h | h
      · exact h.1
      · exfalso; exact hθA' y hy.1 (h.1 ▸ hx.1)
    · intro e he
      induction e with
      | h x y =>
        simp only [EX, E, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pA, pB,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
        obtain ⟨⟨hxy, hnA⟩, hnB⟩ := he
        by_cases hx : A x
        · have hy : ¬ A y := fun hy => hnA ⟨hx, hy⟩
          have := hcross x y hxy hx hy
          subst this
          exact ⟨x, by simp [C, hx, hxy], rfl⟩
        · have hy : A y := by by_contra hy; exact hnB ⟨hx, hy⟩
          have := hcross y x hxy.symm hy hx
          subst this
          exact ⟨y, by simp [C, hy, hxy.symm], Sym2.eq_swap⟩
    · intro x _
      simp only [g, bond_mk]
      change s * (spin τ x * spin τ (θ x)) + c = c + spin τ x * spin τ (θ x) * s
      ring
  have hw2 : ∀ τ, isingWeight G β 0 τ =
      W τ * W (τ ∘ θ) * ∏ x ∈ C, (s * (spin τ x * spin (τ ∘ θ) x) + c) := by
    intro τ
    rw [hw τ, ← Finset.prod_filter_mul_prod_filter_not E pA,
      ← Finset.prod_filter_mul_prod_filter_not (E.filter (fun e => ¬ pA e)) pB]
    change W τ * ((∏ e ∈ EB, g τ e) * ∏ e ∈ EX, g τ e) = _
    rw [hEB, hEX]; ring
  -- expand the crossing product
  let ψ : Finset X → ConfigSpace X → ℝ := fun S τ => W τ * (∏ x ∈ S, spin τ x) * φ τ
  have hterm : ∀ τ, isingWeight G β 0 τ * (φ (τ ∘ θ) * φ τ) =
      ∑ S ∈ C.powerset, (s ^ S.card * c ^ (C \ S).card) * (ψ S (τ ∘ θ) * ψ S τ) := by
    intro τ
    rw [hw2 τ, Finset.prod_add, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    simp only [ψ]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg (fun S hS => ?_)
  rw [← Finset.mul_sum]
  refine mul_nonneg (mul_nonneg (pow_nonneg hs _) (pow_nonneg hc _)) ?_
  have hψ : ∀ τ τ' : ConfigSpace X, (∀ x ∈ {x | A x}, τ x = τ' x) → ψ S τ = ψ S τ' := by
    intro τ τ' hττ
    have hSA : ∀ x ∈ S, A x := fun x hx => by
      have := (Finset.mem_powerset.1 hS) hx
      simp only [C, mem_filter, mem_univ, true_and] at this
      exact this.1
    have hW : W τ = W τ' := by
      refine Finset.prod_congr rfl (fun e he => ?_)
      simp only [EA, mem_filter] at he
      induction e with
      | h x y =>
        have hx := hττ x (he.2 x (Sym2.mem_mk_left x y))
        have hy := hττ y (he.2 y (Sym2.mem_mk_right x y))
        simp [g, spin, hx, hy]
    have hsp : ∏ x ∈ S, spin τ x = ∏ x ∈ S, spin τ' x :=
      Finset.prod_congr rfl (fun x hx => by simp [spin, hττ x (hSA x hx)])
    simp only [ψ, hW, hsp, hφ τ τ' hττ]
  have := sum_mul_comp_refl_nonneg θ hθ {x | A x} (fun x hx => hθA x hx)
    (fun x hx hθx => absurd hθx (hθA' x hx)) (ψ S) hψ
  simpa only [mul_comm] using this

end Abstract

/-! ## B. Axial bond reflections of `ℤ^d` -/

variable {d : ℕ}

@[simp] lemma bondθ_apply_self (i : Fin d) (a : ℤ) (x : Site d) :
    bondθ i a x i = 2 * a + 1 - x i := by
  simp [bondθ]

@[simp] lemma bondθ_apply_of_ne (i : Fin d) (a : ℤ) (x : Site d) {j : Fin d} (hj : j ≠ i) :
    bondθ i a x j = x j := by
  simp [bondθ, hj]

lemma bondθ_bondθ (i : Fin d) (a : ℤ) (x : Site d) : bondθ i a (bondθ i a x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma adj_bondθ (i : Fin d) (a : ℤ) {x y : Site d} (h : (hypercubicLattice d).Adj x y) :
    (hypercubicLattice d).Adj (bondθ i a x) (bondθ i a y) := by
  rw [hypercubicLattice_adj] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [bondθ_apply_self]
    rw [show 2 * a + 1 - x j - (2 * a + 1 - y j) = -(x j - y j) by ring, Int.natAbs_neg]
  · simp [hj]

/-- A bond from the open half `{x_i > a}` to its complement crosses the plane `x_i = a + 1/2`, so it
joins `x` to its mirror image. -/
lemma eq_bondθ_of_adj (i : Fin d) (a : ℤ) {x y : Site d} (h : (hypercubicLattice d).Adj x y)
    (hx : a < x i) (hy : ¬ a < y i) : y = bondθ i a x := by
  have h1 := abs_sub_le_one_of_adj h i
  rw [abs_le] at h1
  have hxi : x i = a + 1 := by omega
  have hyi : y i = a := by omega
  rw [hypercubicLattice_adj, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have hi : (x i - y i).natAbs = 1 := by
    rw [hxi, hyi, show a + 1 - a = 1 by ring]; rfl
  rw [hi] at h
  have h0 : ∑ j ∈ univ.erase i, (x j - y j).natAbs = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  funext j
  by_cases hj : j = i
  · subst hj; rw [bondθ_apply_self]; omega
  · have := Int.natAbs_eq_zero.1 (h0 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
    rw [bondθ_apply_of_ne i a x hj]
    omega

lemma natAbs_le_iff' {z : ℤ} {n : ℕ} : z.natAbs ≤ n ↔ -(n : ℤ) ≤ z ∧ z ≤ n := by
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]

/-! ## C. Bond-symmetric slabs -/

/-- The slab condition `x_i ≥ -n + 1` on `Λ_n`. -/
def InSlab (i : Fin d) (n : ℕ) (u : sctBox d n) : Prop := -(n : ℤ) + 1 ≤ u.1 i

instance (i : Fin d) (n : ℕ) : DecidablePred (InSlab i n) := fun u => by
  unfold InSlab; infer_instance

/-- The slab `[-n, n]^{d-1} × [-n+1, n]` (coordinate `i` in the second factor) as a type. -/
abbrev SlabSite (i : Fin d) (n : ℕ) := {u : sctBox d n // InSlab i n u}

/-- The nearest-neighbour graph induced on the slab. -/
abbrev slabGraph (i : Fin d) (n : ℕ) : SimpleGraph (SlabSite i n) :=
  (sctBoxGraph d n).comap Subtype.val

lemma slab_bondθ {n : ℕ} (i : Fin d) {x : Site d} (h : x ∈ box d n ∧ -(n : ℤ) + 1 ≤ x i) :
    bondθ i 0 x ∈ box d n ∧ -(n : ℤ) + 1 ≤ bondθ i 0 x i := by
  have hb := h.1
  rw [mem_box] at hb
  refine ⟨?_, ?_⟩
  · rw [mem_box]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [bondθ_apply_self, natAbs_le_iff']
      have := natAbs_le_iff'.1 (hb j)
      omega
    · rw [bondθ_apply_of_ne i 0 x hj]; exact hb j
  · rw [bondθ_apply_self]
    have := natAbs_le_iff'.1 (hb i)
    omega

lemma slab_bondθ_iff {n : ℕ} (i : Fin d) {x : Site d} :
    (bondθ i 0 x ∈ box d n ∧ -(n : ℤ) + 1 ≤ bondθ i 0 x i) ↔
      (x ∈ box d n ∧ -(n : ℤ) + 1 ≤ x i) :=
  ⟨fun h => by simpa only [bondθ_bondθ] using slab_bondθ i h, slab_bondθ i⟩

/-- The bond reflection `x_i ↦ 1 - x_i` of the slab. -/
def slabθ (i : Fin d) (n : ℕ) (u : SlabSite i n) : SlabSite i n :=
  ⟨⟨bondθ i 0 u.1.1, (slab_bondθ i ⟨u.1.2, u.2⟩).1⟩, (slab_bondθ i ⟨u.1.2, u.2⟩).2⟩

/-- A slab configuration extended by `-1` outside the slab. -/
noncomputable def slabGlue (i : Fin d) (n : ℕ) (τ : ConfigSpace (SlabSite i n)) :
    ConfigSpace (Site d) :=
  fun x => if h : x ∈ box d n ∧ -(n : ℤ) + 1 ≤ x i then τ ⟨⟨x, h.1⟩, h.2⟩ else false

/-- The free zero-field Ising measure of the slab, as a measure on configurations of `ℤ^d`. -/
noncomputable def slabMeasure (i : Fin d) (n : ℕ) (β : ℝ) : Measure (ConfigSpace (Site d)) :=
  ∑ τ : ConfigSpace (SlabSite i n),
    ENNReal.ofReal (isingProb (slabGraph i n) β 0 τ) • Measure.dirac (slabGlue i n τ)

lemma integral_slabMeasure (i : Fin d) (n : ℕ) (β : ℝ) (g : ConfigSpace (Site d) → ℝ) :
    ∫ ω, g ω ∂(slabMeasure i n β) =
      ∑ τ : ConfigSpace (SlabSite i n), isingProb (slabGraph i n) β 0 τ * g (slabGlue i n τ) := by
  unfold slabMeasure
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (isingProb_nonneg _ β 0 τ)]
  · intro τ _
    exact (integrable_dirac (by simp [eNorm_eq_nnNorm])).smul_measure (by simp)

instance (i : Fin d) (n : ℕ) (β : ℝ) : IsProbabilityMeasure (slabMeasure i n β) := by
  constructor
  unfold slabMeasure
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => isingProb_nonneg _ β 0 τ),
    isingProb_sum_eq_one, ENNReal.ofReal_one]

lemma bondActAt_slabGlue (i : Fin d) (n : ℕ) (τ : ConfigSpace (SlabSite i n)) :
    bondActAt i 0 (slabGlue i n τ) = slabGlue i n (τ ∘ slabθ i n) := by
  funext x
  change slabGlue i n τ (bondθ i 0 x) = slabGlue i n (τ ∘ slabθ i n) x
  unfold slabGlue
  by_cases hx : x ∈ box d n ∧ -(n : ℤ) + 1 ≤ x i
  · rw [dite_eq_left (slab_bondθ i hx), dite_eq_left hx]; rfl
  · rw [dite_eq_right (mt (slab_bondθ_iff i).1 hx), dite_eq_right hx]

/-- **Bond reflection positivity of the slab measure** in the plane `x_i = 1/2`, any `β ≥ 0`. -/
theorem slabMeasure_bondRefl_nonneg (i : Fin d) (n : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (F : ConfigSpace (Site d) → ℝ) (hF : DependsOn {x | (0 : ℤ) < x i} F) :
    0 ≤ ∫ ω, F (bondActAt i 0 ω) * F ω ∂(slabMeasure i n β) := by
  rw [integral_slabMeasure]
  simp_rw [bondActAt_slabGlue]
  unfold isingProb
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  refine div_nonneg ?_ (isingZ_pos _ β 0).le
  refine sum_isingWeight_bondRefl_nonneg (slabGraph i n) (slabθ i n) ?_
    (fun u => (0 : ℤ) < u.1.1 i) ?_ ?_ ?_ β hβ (fun τ => F (slabGlue i n τ)) ?_
  · intro u
    apply Subtype.ext; apply Subtype.ext
    exact bondθ_bondθ i 0 u.1.1
  · intro u
    change 0 < u.1.1 i ↔ ¬ 0 < bondθ i 0 u.1.1 i
    rw [bondθ_apply_self]; omega
  · intro u v h
    exact adj_bondθ i 0 h
  · intro u v h hu hv
    apply Subtype.ext; apply Subtype.ext
    exact eq_bondθ_of_adj i 0 h hu hv
  · intro τ τ' hττ
    apply hF
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    unfold slabGlue
    by_cases h : x ∈ box d n ∧ -(n : ℤ) + 1 ≤ x i
    · rw [dite_eq_left h, dite_eq_left h]; exact hττ _ hx
    · rw [dite_eq_right h, dite_eq_right h]

/-! ## D. Griffiths sandwich between boxes -/

/-- The slab sites of a finite site set. -/
noncomputable def slabSupport (i : Fin d) (n : ℕ) (A : Finset (Site d)) : Finset (SlabSite i n) :=
  univ.filter fun u => u.1.1 ∈ A

lemma integral_slabMeasure_spinProd (i : Fin d) (n : ℕ) (β : ℝ) (A : Finset (Site d))
    (hA : ∀ x ∈ A, x ∈ box d n ∧ -(n : ℤ) + 1 ≤ x i) :
    ∫ ω, spinProd A ω ∂(slabMeasure i n β) =
      isingExpectation (slabGraph i n) β 0 (spinProd (slabSupport i n A)) := by
  rw [integral_slabMeasure]
  unfold isingExpectation
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  congr 1
  unfold spinProd
  symm
  refine Finset.prod_bij (fun u _ => u.1.1) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [slabSupport, mem_filter, mem_univ, true_and] at hu
    exact hu
  · intro u _ v _ huv
    exact Subtype.ext (Subtype.ext huv)
  · intro x hx
    exact ⟨⟨⟨x, (hA x hx).1⟩, (hA x hx).2⟩, by simp [slabSupport, hx], rfl⟩
  · intro u _
    have h : u.1.1 ∈ box d n ∧ -(n : ℤ) + 1 ≤ u.1.1 i := ⟨u.1.2, u.2⟩
    simp only [spin, slabGlue, dite_eq_left h]

/-- Upper half of the sandwich: the slab inside `Λ_n` has smaller spin products. -/
lemma slab_le_box (i : Fin d) (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (A : Finset (Site d))
    (hA : ∀ x ∈ A, x ∈ box d n ∧ -(n : ℤ) + 1 ≤ x i) :
    ∫ ω, spinProd A ω ∂(slabMeasure i n β) ≤
      ∫ ω, spinProd A ω ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) := by
  rw [integral_slabMeasure_spinProd i n β A hA,
    integral_freeMeasure_spinProd d n β 0 A (fun x hx => (hA x hx).1)]
  have := isingExpectation_spinProd_induce_le (sctBoxGraph d n) (InSlab i n) β 0 hβ le_rfl
    (slabSupport i n A)
  have hmap : (slabSupport i n A).map (Function.Embedding.subtype (InSlab i n)) =
      boxSpinSupport d n A := by
    ext z
    simp only [Finset.mem_map, slabSupport, boxSpinSupport, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hz; exact ⟨⟨z, (hA z.1 hz).2⟩, hz, rfl⟩
  rw [hmap] at this
  exact this

/-- `Λ_n` inside the slab of size `n + 1`. -/
def boxToSlab (i : Fin d) (n : ℕ) :
    sctBox d n ≃ {v : SlabSite i (n + 1) // v.1.1 ∈ box d n} where
  toFun z := ⟨⟨⟨z.1, box_mono d (Nat.le_succ n) z.2⟩, by
    change -((n + 1 : ℕ) : ℤ) + 1 ≤ z.1 i
    have := natAbs_le_iff'.1 (z.2 i)
    omega⟩, z.2⟩
  invFun v := ⟨v.1.1.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lower half of the sandwich: `Λ_n` inside the slab of size `n + 1` has smaller spin products. -/
lemma box_le_slab (i : Fin d) (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (A : Finset (Site d))
    (hA : ↑A ⊆ box d n) :
    ∫ ω, spinProd A ω ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) ≤
      ∫ ω, spinProd A ω ∂(slabMeasure i (n + 1) β) := by
  have hA' : ∀ x ∈ A, x ∈ box d (n + 1) ∧ -((n + 1 : ℕ) : ℤ) + 1 ≤ x i := fun x hx =>
    ⟨box_mono d (Nat.le_succ n) (hA hx), by
      have := natAbs_le_iff'.1 (hA hx i)
      omega⟩
  rw [integral_freeMeasure_spinProd d n β 0 A hA, integral_slabMeasure_spinProd i (n + 1) β A hA']
  let e := boxToSlab i n
  rw [isingExpectation_spinProd_relabel (sctBoxGraph d n)
    ((slabGraph i (n + 1)).comap
      (Subtype.val : {v : SlabSite i (n + 1) // v.1.1 ∈ box d n} → SlabSite i (n + 1)))
    e (fun _ _ => Iff.rfl) β 0]
  have := isingExpectation_spinProd_induce_le (slabGraph i (n + 1))
    (fun v : SlabSite i (n + 1) => v.1.1 ∈ box d n) β 0 hβ le_rfl
    ((boxSpinSupport d n A).map e.toEmbedding)
  have hmap : ((boxSpinSupport d n A).map e.toEmbedding).map (Function.Embedding.subtype _) =
      slabSupport i (n + 1) A := by
    ext v
    simp only [Finset.mem_map, boxSpinSupport, slabSupport, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩; exact hz
    · intro hv
      exact ⟨e ⟨v.1.1, hA hv⟩, ⟨⟨v.1.1, hA hv⟩, hv, rfl⟩, rfl⟩
  rw [hmap] at this
  exact this

/-- The slab spin products converge to those of the free state, along the full sequence. -/
theorem tendsto_slabMeasure_spinProd (i : Fin d) (β : ℝ) (hβ : 0 ≤ β) (A : Finset (Site d)) :
    Tendsto (fun n => ∫ ω, spinProd A ω ∂(slabMeasure i n β)) atTop
      (𝓝 (∫ ω, spinProd A ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))))) := by
  have hb := Infrared.integral_freeMeasure_spinProd_tendsto_freeState d β hβ A
  obtain ⟨N, hN⟩ := finite_subset_box (↑A : Set (Site d)) A.finite_toSet
  have hlow : Tendsto (fun n => ∫ ω, spinProd A ω
      ∂(freeMeasure d (n - 1) β 0 : Measure (ConfigSpace (Site d)))) atTop
      (𝓝 (∫ ω, spinProd A ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))))) :=
    hb.comp (tendsto_sub_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hb ?_ ?_
  · filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact box_le_slab i k β hβ A (hN.trans (box_mono d (by omega)))
  · filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    refine slab_le_box i n β hβ A (fun x hx => ⟨box_mono d (by omega) (hN hx), ?_⟩)
    have := natAbs_le_iff'.1 (hN hx i)
    omega

/-! ## E. Spin-product convergence is weak convergence -/

/-- On the compact configuration space, convergence of all spin-product expectations of probability
measures implies convergence of the expectations of every continuous function (spin products span
a uniformly dense subalgebra). -/
theorem tendsto_integral_of_tendsto_spinProd (μ : ℕ → Measure (ConfigSpace (Site d)))
    [∀ n, IsProbabilityMeasure (μ n)] (ν : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure ν]
    (h : ∀ A : Finset (Site d),
      Tendsto (fun n => ∫ ω, spinProd A ω ∂(μ n)) atTop (𝓝 (∫ ω, spinProd A ω ∂ν)))
    (g : C(ConfigSpace (Site d), ℝ)) :
    Tendsto (fun n => ∫ ω, g ω ∂(μ n)) atTop (𝓝 (∫ ω, g ω ∂ν)) := by
  have hspan : ∀ f ∈ Submodule.span ℝ (Set.range (spinProdCM (d := d))),
      Tendsto (fun n => ∫ ω, f ω ∂(μ n)) atTop (𝓝 (∫ ω, f ω ∂ν)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ hx => obtain ⟨A, rfl⟩ := hx; exact h A
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply]
      have e1 : ∀ n, ∫ ω, (f ω + g ω) ∂(μ n) = ∫ ω, f ω ∂(μ n) + ∫ ω, g ω ∂(μ n) := fun n =>
        integral_add (integrable_continuousMap (μ n) f) (integrable_continuousMap (μ n) g)
      rw [integral_add (integrable_continuousMap ν f) (integrable_continuousMap ν g)]
      simp_rw [e1]
      exact hf.add hg
    | smul c f _ hf =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
      exact hf.const_mul c
  have hbound : ∀ (ρ : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure ρ]
      (f : C(ConfigSpace (Site d), ℝ)), |∫ ω, f ω ∂ρ| ≤ ‖f‖ := by
    intro ρ _ f
    have := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun ω => f ω) (C := ‖f‖)
      (ae_of_all _ (fun ω => ContinuousMap.norm_coe_le_norm f ω))
    simpa [probReal_univ] using this
  have hsplit : ∀ (ρ : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure ρ]
      (p : C(ConfigSpace (Site d), ℝ)), ∫ ω, g ω ∂ρ = ∫ ω, (g - p) ω ∂ρ + ∫ ω, p ω ∂ρ := by
    intro ρ _ p
    rw [← integral_add (integrable_continuousMap ρ _) (integrable_continuousMap ρ _)]
    congr 1; funext ω; simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (spinProdAlg d) (spinProdAlg_separatesPoints d) g (ε / 4) (by positivity)
  have hq : ‖g - (p : C(ConfigSpace (Site d), ℝ))‖ < ε / 4 := by rw [norm_sub_rev]; exact hp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hspan _ p.2) (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq] at h1 ⊢
  rw [hsplit (μ n) p, hsplit ν p]
  have h2 := abs_le.1 ((hbound (μ n) (g - p)).trans hq.le)
  have h3 := abs_le.1 ((hbound ν (g - p)).trans hq.le)
  have h1' := abs_lt.1 h1
  rw [abs_lt]
  constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2, h3.1, h3.2]

/-! ## F. The critical free state -/

/-- **Bond reflection positivity of the critical free state** in the plane `x_i = 1/2`. -/
theorem critFree_bondRefl_zero_nonneg (hd : 2 < d) (i : Fin d) (F : ConfigSpace (Site d) →ᵇ ℝ)
    (hF : DependsOn {x | (0 : ℤ) < x i} F) :
    0 ≤ ∫ ω, F (bondActAt i 0 ω) * F ω ∂(critFree d) := by
  have hβ : 0 ≤ Ising.betaC d := (Criticality.ising_betaC_pos_of_two_le hd.le).le
  have hcont : Continuous (bondActAt i 0 : ConfigSpace (Site d) → ConfigSpace (Site d)) :=
    continuous_pi fun _ => continuous_apply _
  let P : C(ConfigSpace (Site d), ℝ) :=
    ⟨fun ω => F (bondActAt i 0 ω) * F ω, (F.continuous.comp hcont).mul F.continuous⟩
  have hlim := tendsto_integral_of_tendsto_spinProd
    (fun n => slabMeasure i n (Ising.betaC d)) (critFree d)
    (fun A => tendsto_slabMeasure_spinProd i _ hβ A) P
  exact ge_of_tendsto' hlim (fun n => slabMeasure_bondRefl_nonneg i n _ hβ F hF)

lemma bondθ_sub (i : Fin d) (a : ℤ) (x : Site d) :
    bondθ i a x - Pi.single i a = bondθ i 0 (x - Pi.single i a) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Pi.sub_apply, bondθ_apply_self, Pi.single_eq_same]; ring
  · simp only [Pi.sub_apply, bondθ_apply_of_ne i _ _ hj, Pi.single_eq_of_ne hj]

/-- **Axial bond-plane reflection positivity of the critical free state**, `d ≥ 3`: for every
coordinate `i`, every height `a` and every bounded continuous `F` of the spins in `{x_i > a}`,
`0 ≤ 𝔼[F(Θω) F(ω)]` with `Θ` the reflection in the bond plane `x_i = a + 1/2`. -/
theorem criticalBondRP (hd : 2 < d) : CriticalBondRP d := by
  intro i a F hF
  set v : Site d := Pi.single i a
  set g := Multiplicative.ofAdd v
  have hm := measurable_shift (E := Site d) g
  have hcont : Continuous (fun ω => F (bondActAt i a ω) * F ω) :=
    (F.continuous.comp (continuous_pi fun _ => continuous_apply _)).mul F.continuous
  rw [← freeState_map_shift_at_betaC hd g,
    integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  let G : ConfigSpace (Site d) →ᵇ ℝ := F.compContinuous ⟨shift g, continuous_shift g⟩
  have hG : DependsOn {x | (0 : ℤ) < x i} G := by
    intro ω ω' hω
    change F (shift g ω) = F (shift g ω')
    refine hF _ _ (fun x hx => ?_)
    simp only [shift_apply, g, ofAdd_inv_smul]
    apply hω
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp only [v, Pi.sub_apply, Pi.single_eq_same]
    omega
  have hshift : ∀ ω, bondActAt i a (shift g ω) = shift g (bondActAt i 0 ω) := by
    intro ω; funext x
    simp only [bondActAt, Function.comp_apply, shift_apply, g, ofAdd_inv_smul]
    rw [bondθ_sub]
  simp only [hshift]
  exact critFree_bondRefl_zero_nonneg hd i G hG

end LatticeReflection

end Scaling

end Ising

end StatMech
