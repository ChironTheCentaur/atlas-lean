/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusRowCorrelationPfaffian
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.RandomCurrentTraceLaw
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.InterfaceFreeEnergyUpper
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempVertexField
public import PhyslibExt.CondensedMatter.IsingModel.PlusStateDLRConsistency

/-!

# The torus row correlation between the free and plus boxes

`TorusRowCorrelationPfaffian` (PR #68) leaves `TorusRowThermodynamicLimit β`, the passage
`⟨σ_{0,0} σ_{N,0}⟩_{T_L} → ⟨σ_{0,0} σ_{N,0}⟩⁺_β` from the `L × L` torus to the plus state, as a
named `Prop` (packet P42-C2d). This file proves it from one narrower `Prop`,
`FreeRowPlusAgreement β` (free and plus row correlations agree), by a GKS sandwich between the
free and plus boxes `Λ_n` placed inside the torus. Every finite-volume step is proved.

## i. Overview

Fix `1 ≤ N ≤ n` and `L ≥ 2n + 3`, so that `ℤ² → (ℤ/L)²` is injective on `Λ_{n+1}`.

* **Lower half.** Deleting every torus bond not inside `Λ_n` lowers the correlation (GKS II,
  `trl_expectationJ_mono`), and the torus with only those bonds is the free box
  (`trl_expectationJ_free_eq`): `⟨σ_0 σ_N⟩^{free}_{Λ_n} ≤ ⟨σ_0 σ_N⟩_{T_L}`.
* **Upper half.** A field `h ≥ 0` on the sites off `Λ_n` raises the (even) correlation (GKS II
  through the ghost vertex, `trl_vertexField_mono`). As `h → ∞` the field freezes those sites
  to `+` (`trl_tendsto_vertexField_frozen`), and the frozen torus is the plus box: the torus
  edges touching `Λ_n` are exactly the plus-boundary bonds, the rest only add a constant
  (`trl_plus_energy`, `trl_frozen_eq_plus`). So `⟨σ_0 σ_N⟩_{T_L} ≤ ⟨σ_0 σ_N⟩^{+}_{Λ_n}`
  (`torusRowTwoPointSeq_sandwich`).
* **Limit.** Plus and free box correlations converge to the plus and free states
  (`plusMeasure_spinProd_tendsto`, `freeMeasure_spinProd_tendsto`). If the two limits agree,
  the sandwich closes (`torusRowThermodynamicLimit_of_freeRowPlusAgreement`). Unconditionally it
  gives `⟨σ_0 σ_N⟩^{free}_β ≤ ⟨σ_0 σ_N⟩⁺_β` (`freeRowTwoPoint_le_plusRowTwoPoint`).

## ii. What is left

`FreeRowPlusAgreement β` (packet P42-C2d-2). Above `β_c` this is the planar fact that the free
state agrees with `μ⁺` on even observables. Routes: Lebowitz (1977) from differentiability of the
pressure, or the dual-cluster argument with planar FK duality. Nothing here uses it except the
final two corollaries and the main theorem, which take it as a hypothesis.

## iii. Table of contents

- A. Monotonicity on a finite graph
- B. Splitting a configuration sum along a set of sites
- C. Freezing the outside spins by an infinite field
- D. A box of `ℤ²` inside the torus
- E. The free and plus boxes as torus states
- F. The sandwich
- G. The thermodynamic limit

## iv. References

- R. B. Griffiths, *Correlations in Ising ferromagnets I, II*, J. Math. Phys. 8 (1967)
- J. L. Lebowitz, *Coexistence of phases in Ising ferromagnets*, J. Stat. Phys. 16 (1977) 463-476
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard (1973), Ch. X-XI

-/

@[expose] public section

namespace StatMech.Onsager

open Finset StatMech.Ising StatMech.Sharpness StatMech.Lattice Filter Topology MeasureTheory
open scoped symmDiff

/-! ## A. Monotonicity on a finite graph -/

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma trl_expectationJ_eq_expJ (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) :
    expectationJ G β J A = expJ G.edgeFinset (fun e => β * J e) (fun _ => 0) (spinProd A) := by
  unfold expectationJ partitionJ expJ ZJ wJ boltzmannJ
  simp [Finset.mul_sum, mul_assoc]

/-- GKS II: correlations increase with the couplings. -/
lemma trl_expectationJ_mono {β : ℝ} (hβ : 0 ≤ β) {J₁ J₂ : Sym2 V → ℝ}
    (h0 : ∀ e ∈ G.edgeFinset, 0 ≤ J₁ e) (hle : ∀ e ∈ G.edgeFinset, J₁ e ≤ J₂ e)
    (A : Finset V) : expectationJ G β J₁ A ≤ expectationJ G β J₂ A := by
  rw [trl_expectationJ_eq_expJ, trl_expectationJ_eq_expJ]
  exact InterfaceFreeEnergyUpper.expJ_mono_coupling _ _ _ _
    (fun e he => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    (fun e he => mul_nonneg hβ (h0 e he)) (fun e he => mul_le_mul_of_nonneg_left (hle e he) hβ)
    (fun _ => le_rfl) A

omit [Fintype V] [DecidableEq V] in
lemma trl_vertexGhostCoupling_le {J : Sym2 V → ℝ} {H₁ H₂ : V → ℝ} (hle : ∀ x, H₁ x ≤ H₂ x)
    (e : Sym2 (Option V)) : vertexGhostCoupling J H₁ e ≤ vertexGhostCoupling J H₂ e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases a with _ | x <;> rcases b with _ | y
    · exact le_rfl
    · rw [Sym2.eq_swap]; exact hle y
    · exact hle x
    · exact le_rfl

omit [Fintype V] [DecidableEq V] in
lemma trl_vertexGhostCoupling_nonneg {J : Sym2 V → ℝ} {H : V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (hH : ∀ x, 0 ≤ H x) (e : Sym2 (Option V)) : 0 ≤ vertexGhostCoupling J H e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases a with _ | x <;> rcases b with _ | y
    · exact le_rfl
    · rw [Sym2.eq_swap]; exact hH y
    · exact hH x
    · exact hJ _

/-- GKS II through the ghost vertex: even correlations increase with a nonnegative site field. -/
lemma trl_vertexField_mono {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {H₁ H₂ : V → ℝ} (h0 : ∀ x, 0 ≤ H₁ x) (hle : ∀ x, H₁ x ≤ H₂ x) (A : Finset V)
    (hA : Even A.card) :
    vertexFieldExpectation G β J H₁ (spinProd A) ≤
      vertexFieldExpectation G β J H₂ (spinProd A) := by
  rw [← vertexGhost_expectation_eq G β J H₁ A hA, ← vertexGhost_expectation_eq G β J H₂ A hA]
  exact trl_expectationJ_mono (withGhost G) hβ
    (fun e _ => trl_vertexGhostCoupling_nonneg hJ h0 e)
    (fun e _ => trl_vertexGhostCoupling_le hle e) _

lemma trl_vertexField_zero (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) :
    vertexFieldExpectation G β J (fun _ => 0) (spinProd A) = expectationJ G β J A := by
  unfold vertexFieldExpectation vertexFieldZ vertexFieldWeight expectationJ partitionJ
    boltzmannJ
  simp

end Generic

/-! ## B. Splitting a configuration sum along a set of sites -/

section Split

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The configuration equal to `t` (read through `ψ`) on `B` and to `u` off `B`. -/
def trlJoin (B : Finset V) (ψ : W ≃ {v // v ∈ B}) (t : W → Bool) (u : {v // v ∉ B} → Bool) :
    V → Bool :=
  fun v => if h : v ∈ B then t (ψ.symm ⟨v, h⟩) else u ⟨v, h⟩

omit [Fintype V] [Fintype W] [DecidableEq W] in
lemma trlJoin_apply_of_mem (B : Finset V) (ψ : W ≃ {v // v ∈ B}) (t : W → Bool)
    (u : {v // v ∉ B} → Bool) (w : W) : trlJoin B ψ t u (ψ w) = t w := by
  simp [trlJoin]

omit [Fintype V] [Fintype W] [DecidableEq W] in
lemma trlJoin_apply_of_not_mem (B : Finset V) (ψ : W ≃ {v // v ∈ B}) (t : W → Bool)
    (u : {v // v ∉ B} → Bool) {v : V} (hv : v ∉ B) : trlJoin B ψ t u v = u ⟨v, hv⟩ := by
  simp [trlJoin, hv]

/-- Configurations on `V` as pairs (inside through `ψ`, outside). -/
def trlSplitEquiv (B : Finset V) (ψ : W ≃ {v // v ∈ B}) :
    (V → Bool) ≃ (W → Bool) × ({v // v ∉ B} → Bool) where
  toFun s := (fun w => s (ψ w), fun u => s u)
  invFun p := trlJoin B ψ p.1 p.2
  left_inv s := by
    funext v
    by_cases h : v ∈ B <;> simp [trlJoin, h]
  right_inv p := by
    obtain ⟨t, u⟩ := p
    simp only [Prod.mk.injEq]
    exact ⟨funext fun w => trlJoin_apply_of_mem B ψ t u w,
      funext fun v => trlJoin_apply_of_not_mem B ψ t u v.2⟩

lemma trl_sum_split (B : Finset V) (ψ : W ≃ {v // v ∈ B}) (F : (V → Bool) → ℝ) :
    ∑ s, F s = ∑ t : W → Bool, ∑ u : {v // v ∉ B} → Bool, F (trlJoin B ψ t u) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (trlSplitEquiv B ψ) _ _
    (fun s => by rw [show trlJoin B ψ (trlSplitEquiv B ψ s).1 (trlSplitEquiv B ψ s).2 = s from
      (trlSplitEquiv B ψ).left_inv s])

/-- A sum over configurations frozen to `true` off `B`. -/
lemma trl_sum_frozen (B : Finset V) (ψ : W ≃ {v // v ∈ B}) (F : (V → Bool) → ℝ) :
    ∑ s, (if ∀ v, v ∉ B → s v = true then F s else 0) =
      ∑ t : W → Bool, F (trlJoin B ψ t fun _ => true) := by
  rw [trl_sum_split B ψ]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (fun _ => true)]
  · have hall : ∀ v, v ∉ B → trlJoin B ψ t (fun _ => true) v = true :=
      fun v hv => by rw [trlJoin_apply_of_not_mem B ψ t _ hv]
    exact ite_eq_left_iff.mpr fun h => absurd hall h
  · intro u _ hu
    split_ifs with hall
    · exact absurd (funext fun v => by
        rw [← trlJoin_apply_of_not_mem B ψ t u v.2, hall v v.2]) hu
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A sum of a function that only sees the sites of `B`. -/
lemma trl_sum_of_inside (B : Finset V) (ψ : W ≃ {v // v ∈ B}) (F : (V → Bool) → ℝ)
    (X : (W → Bool) → ℝ) (hF : ∀ t u, F (trlJoin B ψ t u) = X t) :
    ∑ s, F s = (Fintype.card ({v // v ∉ B} → Bool) : ℝ) * ∑ t : W → Bool, X t := by
  rw [trl_sum_split B ψ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [hF]

end Split

/-! ## C. Freezing the outside spins by an infinite field -/

section Freeze

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The site field equal to `h` off `B` and to `0` on `B`. -/
def trlField (B : Finset V) (h : ℝ) (v : V) : ℝ := if v ∈ B then 0 else h

/-- The deficit `∑_{v ∉ B} (σ_v - 1) ≤ 0`, zero exactly when every spin off `B` is `+`. -/
noncomputable def trlDeficit (B : Finset V) (s : ConfigSpace V) : ℝ :=
  ∑ x, if x ∈ B then 0 else (spin s x - 1)

lemma trlDeficit_eq_zero (B : Finset V) {s : ConfigSpace V} (hs : ∀ v, v ∉ B → s v = true) :
    trlDeficit B s = 0 := by
  unfold trlDeficit
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · rfl
  · simp [spin, hs x hx]

lemma trlDeficit_le (B : Finset V) {s : ConfigSpace V} (hs : ¬ ∀ v, v ∉ B → s v = true) :
    trlDeficit B s ≤ -2 := by
  push Not at hs
  obtain ⟨v, hvB, hv⟩ := hs
  have hterm : ∀ x, 0 ≤ -(if x ∈ B then (0 : ℝ) else (spin s x - 1)) := by
    intro x
    split_ifs
    · simp
    · unfold spin; split_ifs <;> norm_num
  have h1 := Finset.single_le_sum (f := fun x => -(if x ∈ B then (0 : ℝ) else (spin s x - 1)))
    (fun x _ => hterm x) (Finset.mem_univ v)
  have hv2 : (if v ∈ B then (0 : ℝ) else (spin s v - 1)) = -2 := by
    simp [hvB, spin, hv]; norm_num
  rw [Finset.sum_neg_distrib, hv2] at h1
  unfold trlDeficit
  linarith

/-- The normalising factor `exp (β h |V \ B|)`. -/
noncomputable def trlFieldScale (B : Finset V) (β h : ℝ) : ℝ :=
  Real.exp (β * h * ∑ x : V, (if x ∈ B then (0 : ℝ) else 1))

lemma trl_vertexFieldWeight_field (β : ℝ) (J : Sym2 V → ℝ) (B : Finset V) (h : ℝ)
    (s : ConfigSpace V) :
    vertexFieldWeight G β J (trlField B h) s =
      trlFieldScale B β h *
        (vertexFieldWeight G β J (fun _ => 0) s * Real.exp (β * h * trlDeficit B s)) := by
  unfold vertexFieldWeight trlFieldScale
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hsum : ∑ x : V, trlField B h x * spin s x =
      h * (trlDeficit B s + ∑ x : V, (if x ∈ B then (0 : ℝ) else 1)) := by
    rw [trlDeficit, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold trlField
    split_ifs <;> ring
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [hsum]
  ring

lemma trl_tendsto_exp_deficit {β : ℝ} (hβ : 0 < β) (B : Finset V) (s : ConfigSpace V) :
    Tendsto (fun h : ℝ => Real.exp (β * h * trlDeficit B s)) atTop
      (𝓝 (if ∀ v, v ∉ B → s v = true then 1 else 0)) := by
  split_ifs with hs
  · simp [trlDeficit_eq_zero B hs]
  · have hneg : β * trlDeficit B s < 0 :=
      mul_neg_of_pos_of_neg hβ (by linarith [trlDeficit_le B hs])
    have h1 : Tendsto (fun h : ℝ => β * trlDeficit B s * h) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg hneg).mpr tendsto_id
    refine (Real.tendsto_exp_atBot.comp h1).congr fun h => ?_
    simp only [Function.comp_apply]
    ring_nf

/-- **Infinite field.** As `h → ∞`, the field `h` off `B` freezes every spin off `B` to `+`. -/
lemma trl_tendsto_vertexField_frozen {β : ℝ} (hβ : 0 < β) (J : Sym2 V → ℝ) (B : Finset V)
    (f : ConfigSpace V → ℝ) :
    Tendsto (fun h : ℝ => vertexFieldExpectation G β J (trlField B h) f) atTop
      (𝓝 ((∑ s, if ∀ v, v ∉ B → s v = true then
              f s * vertexFieldWeight G β J (fun _ => 0) s else 0) /
          ∑ s, if ∀ v, v ∉ B → s v = true then
              vertexFieldWeight G β J (fun _ => 0) s else 0)) := by
  set w0 := vertexFieldWeight G β J (fun _ => 0)
  have heq : ∀ h : ℝ, vertexFieldExpectation G β J (trlField B h) f =
      (∑ s, f s * w0 s * Real.exp (β * h * trlDeficit B s)) /
        ∑ s, w0 s * Real.exp (β * h * trlDeficit B s) := by
    intro h
    unfold vertexFieldExpectation vertexFieldZ
    simp_rw [trl_vertexFieldWeight_field G β J B h]
    have hn : ∑ s, f s * (trlFieldScale B β h * (w0 s * Real.exp (β * h * trlDeficit B s))) =
        trlFieldScale B β h * ∑ s, f s * w0 s * Real.exp (β * h * trlDeficit B s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    have hd : ∑ s, trlFieldScale B β h * (w0 s * Real.exp (β * h * trlDeficit B s)) =
        trlFieldScale B β h * ∑ s, w0 s * Real.exp (β * h * trlDeficit B s) := by
      rw [Finset.mul_sum]
    rw [hn, hd]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  simp_rw [heq]
  have hnum : ∀ s : ConfigSpace V,
      (if ∀ v, v ∉ B → s v = true then f s * w0 s else 0) =
        f s * w0 s * (if ∀ v, v ∉ B → s v = true then 1 else 0) := by
    intro s; split_ifs <;> simp
  have hden : ∀ s : ConfigSpace V,
      (if ∀ v, v ∉ B → s v = true then w0 s else 0) =
        w0 s * (if ∀ v, v ∉ B → s v = true then 1 else 0) := by
    intro s; split_ifs <;> simp
  simp_rw [hnum, hden]
  have hpos : 0 < ∑ s, w0 s * (if ∀ v, v ∉ B → s v = true then (1 : ℝ) else 0) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun s =>
      w0 s * (if ∀ v, v ∉ B → s v = true then (1 : ℝ) else 0))
      (fun s _ => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num))
      (Finset.mem_univ (fun _ => true)))
    simp only [ite_true, implies_true, mul_one]
    exact Real.exp_pos _
  refine Tendsto.div (tendsto_finsetSum _ fun s _ => ?_) (tendsto_finsetSum _ fun s _ => ?_)
    hpos.ne'
  · exact (trl_tendsto_exp_deficit hβ B s).const_mul _
  · exact (trl_tendsto_exp_deficit hβ B s).const_mul _

end Freeze

/-! ## D. A box of `ℤ²` inside the torus -/

section Embed

variable (L : ℕ) [Fact (2 < L)]

/-- The reduction `ℤ² → (ℤ/L)²`. -/
def trlEmb (z : Site 2) : ZMod L × ZMod L := ((z 0 : ZMod L), (z 1 : ZMod L))

variable {L}

lemma trl_box_mono {n : ℕ} {y : Site 2} (hy : y ∈ box 2 n) : y ∈ box 2 (n + 1) :=
  fun i => (hy i).trans (Nat.le_succ n)

omit [Fact (2 < L)] in
/-- The reduction is injective on `Λ_{n+1}` once `2n + 3 ≤ L`. -/
lemma trlEmb_injOn {n : ℕ} (hL : 2 * n + 3 ≤ L) {y z : Site 2} (hy : y ∈ box 2 (n + 1))
    (hz : z ∈ box 2 (n + 1)) (h : trlEmb L y = trlEmb L z) : y = z := by
  have key : ∀ i, (y i : ZMod L) = (z i : ZMod L) → y i = z i := by
    intro i hi
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
    have hy' := hy i
    have hz' := hz i
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hi (by simp only [Int.natAbs_natCast]; omega)
    omega
  funext i
  fin_cases i
  · exact key 0 (congrArg Prod.fst h)
  · exact key 1 (congrArg Prod.snd h)

lemma trl_adj_of_adj {y z : Site 2} (h : (hypercubicLattice 2).Adj y z) :
    (onsTorusGraph L).Adj (trlEmb L y) (trlEmb L z) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at h
  change onsTorusAdj L _ _
  unfold onsTorusAdj trlEmb
  have : (y 0 = z 0 ∧ (y 1 = z 1 + 1 ∨ y 1 = z 1 - 1)) ∨
      (y 1 = z 1 ∧ (y 0 = z 0 + 1 ∨ y 0 = z 0 - 1)) := by omega
  rcases this with ⟨h0, h1 | h1⟩ | ⟨h1, h0 | h0⟩ <;> simp [h0, h1]

lemma trl_mem_box_succ_of_adj {n : ℕ} {b y : Site 2} (hb : b ∈ box 2 n)
    (h : (hypercubicLattice 2).Adj b y) : y ∈ box 2 (n + 1) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at h
  intro i
  have h0 := hb 0
  have h1 := hb 1
  fin_cases i <;> simp <;> omega

lemma trl_exists_of_adj {b : Site 2} {v : ZMod L × ZMod L}
    (h : (onsTorusGraph L).Adj (trlEmb L b) v) :
    ∃ y, (hypercubicLattice 2).Adj b y ∧ trlEmb L y = v := by
  change onsTorusAdj L _ _ at h
  obtain ⟨v1, v2⟩ := v
  unfold onsTorusAdj trlEmb at h
  simp only at h
  have hadj : ∀ a c : ℤ, (a - b 0).natAbs + (c - b 1).natAbs = 1 →
      (hypercubicLattice 2).Adj b ![a, c] := by
    intro a c hac
    rw [hypercubicLattice_adj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · refine ⟨![b 0, b 1 - 1], hadj _ _ (by omega), ?_⟩
    simp [trlEmb, h1, h2]
  · refine ⟨![b 0, b 1 + 1], hadj _ _ (by omega), ?_⟩
    simp [trlEmb, h1, h2]
  · refine ⟨![b 0 - 1, b 1], hadj _ _ (by omega), ?_⟩
    simp [trlEmb, h1, h2]
  · refine ⟨![b 0 + 1, b 1], hadj _ _ (by omega), ?_⟩
    simp [trlEmb, h1, h2]

end Embed

/-! ## E. The free and plus boxes as torus states -/

section Boxes

variable {L : ℕ} [Fact (2 < L)] {n : ℕ}

/-- The image of `Λ_n` in the torus. -/
noncomputable def trlBoxT (L n : ℕ) [Fact (2 < L)] : Finset (ZMod L × ZMod L) :=
  (boxFinset 2 n).image (trlEmb L)

lemma trlEmb_mem_boxT {y : Site 2} (hy : y ∈ box 2 n) : trlEmb L y ∈ trlBoxT L n :=
  Finset.mem_image_of_mem _ (mem_boxFinset.mpr hy)

/-- `Λ_n` and its image in the torus. -/
noncomputable def trlBoxEquiv (hL : 2 * n + 3 ≤ L) : {y // y ∈ box 2 n} ≃ {v // v ∈ trlBoxT L n} :=
  Equiv.ofBijective (fun y => ⟨trlEmb L y.1, trlEmb_mem_boxT y.2⟩)
    ⟨fun a b h => Subtype.ext (trlEmb_injOn hL (trl_box_mono a.2) (trl_box_mono b.2)
        (congrArg Subtype.val h)),
      fun v => by
        obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp v.2
        exact ⟨⟨y, mem_boxFinset.mp hy⟩, Subtype.ext hyv⟩⟩

lemma trlJoin_emb_of_mem (hL : 2 * n + 3 ≤ L) (τ : {y // y ∈ box 2 n} → Bool)
    (u : {v // v ∉ trlBoxT L n} → Bool) {y : Site 2} (hy : y ∈ box 2 n) :
    trlJoin (trlBoxT L n) (trlBoxEquiv hL) τ u (trlEmb L y) = τ ⟨y, hy⟩ :=
  trlJoin_apply_of_mem _ (trlBoxEquiv hL) τ u ⟨y, hy⟩

lemma trlEmb_not_mem_boxT (hL : 2 * n + 3 ≤ L) {y : Site 2} (hy : y ∈ box 2 (n + 1))
    (hy' : y ∉ box 2 n) : trlEmb L y ∉ trlBoxT L n := by
  intro hmem
  obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hmem
  have hb' := mem_boxFinset.mp hb
  exact hy' (trlEmb_injOn hL (trl_box_mono hb') hy hby ▸ hb')

/-- On `Λ_{n+1}`, the torus configuration frozen to `+` outside the image of `Λ_n` reads as the
plus boundary condition. -/
lemma trlJoin_emb_plus (hL : 2 * n + 3 ≤ L) (τ : {y // y ∈ box 2 n} → Bool) {y : Site 2}
    (hy : y ∈ box 2 (n + 1)) :
    trlJoin (trlBoxT L n) (trlBoxEquiv hL) τ (fun _ => true) (trlEmb L y) =
      glue (plusField 2) τ y := by
  by_cases hy' : y ∈ box 2 n
  · rw [trlJoin_emb_of_mem hL τ _ hy', glue_mem _ _ hy']
  · rw [trlJoin_apply_of_not_mem _ _ τ _ (trlEmb_not_mem_boxT hL hy hy'), glue_not_mem _ _ hy']
    rfl

/-- The bonds touching `Λ_n`, carried to the torus. -/
noncomputable def trlTouch (L n : ℕ) [Fact (2 < L)] : Finset (Sym2 (ZMod L × ZMod L)) :=
  (bondFinsetTouch 2 n).image (Sym2.map (trlEmb L))

/-- The bonds inside `Λ_n`, carried to the torus. -/
noncomputable def trlInternal (L n : ℕ) [Fact (2 < L)] : Finset (Sym2 (ZMod L × ZMod L)) :=
  (bondFinsetInternal 2 n).image (Sym2.map (trlEmb L))

lemma trl_mem_bondFinsetTouch {e : Sym2 (Site 2)} (he : e ∈ bondFinsetTouch 2 n) :
    ∃ a b, e = s(a, b) ∧ (hypercubicLattice 2).Adj a b ∧ a ∈ box 2 (n + 1) ∧
      b ∈ box 2 (n + 1) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  simp only [bondPairsTouch, Finset.mem_filter, Finset.mem_product, mem_boxFinset] at hp
  exact ⟨p.1, p.2, rfl, hp.2.1, hp.1.1, hp.1.2⟩

lemma trl_mem_bondFinsetInternal {e : Sym2 (Site 2)} (he : e ∈ bondFinsetInternal 2 n) :
    ∃ a b, e = s(a, b) ∧ (hypercubicLattice 2).Adj a b ∧ a ∈ box 2 n ∧ b ∈ box 2 n := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  simp only [bondPairsInternal, Finset.mem_filter, Finset.mem_product, mem_boxFinset] at hp
  exact ⟨p.1, p.2, rfl, hp.2, hp.1.1, hp.1.2⟩

omit [Fact (2 < L)] in
lemma trl_map_injOn (hL : 2 * n + 3 ≤ L) {e₁ e₂ : Sym2 (Site 2)}
    (h₁ : ∀ v ∈ e₁, v ∈ box 2 (n + 1)) (h₂ : ∀ v ∈ e₂, v ∈ box 2 (n + 1))
    (h : Sym2.map (trlEmb L) e₁ = Sym2.map (trlEmb L) e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.inductionOn with
  | _ a b =>
  induction e₂ using Sym2.inductionOn with
  | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  have ha := h₁ a (Sym2.mem_mk_left a b)
  have hb := h₁ b (Sym2.mem_mk_right a b)
  have hc := h₂ c (Sym2.mem_mk_left c d)
  have hd := h₂ d (Sym2.mem_mk_right c d)
  rw [Sym2.eq_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨trlEmb_injOn hL ha hc h1, trlEmb_injOn hL hb hd h2⟩
  · exact Or.inr ⟨trlEmb_injOn hL ha hd h1, trlEmb_injOn hL hb hc h2⟩

lemma trlTouch_subset : trlTouch L n ⊆ (onsTorusGraph L).edgeFinset := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a, b, rfl, hab, -, -⟩ := trl_mem_bondFinsetTouch he₀
  rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact trl_adj_of_adj hab

lemma trlInternal_subset : trlInternal L n ⊆ (onsTorusGraph L).edgeFinset := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a, b, rfl, hab, -, -⟩ := trl_mem_bondFinsetInternal he₀
  rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact trl_adj_of_adj hab

/-- A torus edge with an endpoint in the image of `Λ_n` is a carried bond touching `Λ_n`. -/
lemma trl_mem_trlTouch {e : Sym2 (ZMod L × ZMod L)} (he : e ∈ (onsTorusGraph L).edgeFinset)
    {v : ZMod L × ZMod L} (hv : v ∈ e) (hvB : v ∈ trlBoxT L n) : e ∈ trlTouch L n := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvB
  have hb' := mem_boxFinset.mp hb
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
  obtain ⟨y, hby, rfl⟩ := trl_exists_of_adj he
  refine Finset.mem_image.mpr ⟨s(b, y), Finset.mem_image.mpr ⟨(b, y), ?_, rfl⟩, rfl⟩
  simp only [bondPairsTouch, Finset.mem_filter, Finset.mem_product, mem_boxFinset]
  exact ⟨⟨trl_box_mono hb', trl_mem_box_succ_of_adj hb' hby⟩, hby, Or.inl hb'⟩

/-- **Plus energy.** The torus energy of the frozen configuration is the plus-boundary box
energy plus the number of torus edges far from the box. -/
lemma trl_plus_energy (hL : 2 * n + 3 ≤ L) (τ : {y // y ∈ box 2 n} → Bool) :
    ∑ e ∈ (onsTorusGraph L).edgeFinset,
        bond (trlJoin (trlBoxT L n) (trlBoxEquiv hL) τ fun _ => true) e =
      ∑ e ∈ bondFinsetTouch 2 n, bond (glue (plusField 2) τ) e +
        (((onsTorusGraph L).edgeFinset).filter (· ∉ trlTouch L n)).card := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ trlTouch L n)]
  congr 1
  · rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr trlTouch_subset, trlTouch,
      Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨a, b, rfl, -, ha, hb⟩ := trl_mem_bondFinsetTouch he
      simp only [Sym2.map_mk, bond_mk, spin, trlJoin_emb_plus hL τ ha, trlJoin_emb_plus hL τ hb]
    · intro e₁ he₁ e₂ he₂ h
      obtain ⟨a, b, rfl, -, ha, hb⟩ := trl_mem_bondFinsetTouch he₁
      obtain ⟨c, d, rfl, -, hc, hd⟩ := trl_mem_bondFinsetTouch he₂
      refine trl_map_injOn hL ?_ ?_ h
      · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨he, hnot⟩ := Finset.mem_filter.mp he
    have hout : ∀ v ∈ e, trlJoin (trlBoxT L n) (trlBoxEquiv hL) τ (fun _ => true) v = true := by
      intro v hv
      have hvB : v ∉ trlBoxT L n := fun hvB => hnot (trl_mem_trlTouch he hv hvB)
      exact trlJoin_apply_of_not_mem _ _ τ _ hvB
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp [bond_mk, spin, hout a (Sym2.mem_mk_left a b), hout b (Sym2.mem_mk_right a b)]

/-- The coupling `1` on the carried internal bonds of `Λ_n`, `0` elsewhere. -/
noncomputable def trlFreeCoupling (L n : ℕ) [Fact (2 < L)] (e : Sym2 (ZMod L × ZMod L)) : ℝ :=
  if e ∈ trlInternal L n then 1 else 0

/-- **Free energy.** With the coupling `trlFreeCoupling`, the torus energy only sees `Λ_n`. -/
lemma trl_free_energy (hL : 2 * n + 3 ≤ L) (τ : {y // y ∈ box 2 n} → Bool)
    (s : ConfigSpace (ZMod L × ZMod L)) (hs : ∀ y (hy : y ∈ box 2 n), s (trlEmb L y) = τ ⟨y, hy⟩) :
    ∑ e ∈ (onsTorusGraph L).edgeFinset, trlFreeCoupling L n e * bond s e =
      ∑ e ∈ bondFinsetInternal 2 n, bond (glue (minusField 2) τ) e := by
  simp_rw [trlFreeCoupling, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr trlInternal_subset, trlInternal, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨a, b, rfl, -, ha, hb⟩ := trl_mem_bondFinsetInternal he
    simp only [Sym2.map_mk, bond_mk, spin, hs a ha, hs b hb, glue_mem _ _ ha, glue_mem _ _ hb]
  · intro e₁ he₁ e₂ he₂ h
    obtain ⟨a, b, rfl, -, ha, hb⟩ := trl_mem_bondFinsetInternal he₁
    obtain ⟨c, d, rfl, -, hc, hd⟩ := trl_mem_bondFinsetInternal he₂
    refine trl_map_injOn hL ?_ ?_ h
    · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact trl_box_mono ‹_›
    · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact trl_box_mono ‹_›

omit [Fact (2 < L)] in
lemma trl_spinProd_image (hL : 2 * n + 3 ≤ L) {A : Finset (Site 2)} (hA : ∀ y ∈ A, y ∈ box 2 n)
    (η : ConfigSpace (Site 2)) (τ : {y // y ∈ box 2 n} → Bool)
    (s : ConfigSpace (ZMod L × ZMod L)) (hs : ∀ y (hy : y ∈ box 2 n), s (trlEmb L y) = τ ⟨y, hy⟩) :
    spinProd (A.image (trlEmb L)) s = spinProd A (glue η τ) := by
  unfold spinProd
  rw [Finset.prod_image fun a ha b hb h =>
    trlEmb_injOn hL (trl_box_mono (hA a ha)) (trl_box_mono (hA b hb)) h]
  refine Finset.prod_congr rfl fun y hy => ?_
  simp only [spin, hs y (hA y hy), glue_mem _ _ (hA y hy)]

lemma trl_fvWeight_eq (η : ConfigSpace (Site 2)) (B : Finset (Sym2 (Site 2))) (β : ℝ)
    (τ : {y // y ∈ box 2 n} → Bool) :
    fvWeight η n B β 0 τ = Real.exp (β * ∑ e ∈ B, bond (glue η τ) e) := by
  unfold fvWeight fvEnergy
  congr 1
  ring

lemma trl_integral_fvMeasure (η : ConfigSpace (Site 2)) (B : Finset (Sym2 (Site 2))) (β : ℝ)
    (A : Finset (Site 2)) :
    ∫ ω, spinProd A ω ∂(fvMeasure η n B β 0) =
      (∑ τ : {y // y ∈ box 2 n} → Bool,
          spinProd A (glue η τ) * Real.exp (β * ∑ e ∈ B, bond (glue η τ) e)) /
        ∑ τ : {y // y ∈ box 2 n} → Bool, Real.exp (β * ∑ e ∈ B, bond (glue η τ) e) := by
  rw [integral_fvMeasure_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [fvProb, fvZ, trl_fvWeight_eq]
  simp_rw [trl_fvWeight_eq]
  ring

/-- **The free box is a torus state.** -/
lemma trl_expectationJ_free_eq (hL : 2 * n + 3 ≤ L) (β : ℝ) {A : Finset (Site 2)}
    (hA : ∀ y ∈ A, y ∈ box 2 n) :
    expectationJ (onsTorusGraph L) β (trlFreeCoupling L n) (A.image (trlEmb L)) =
      ∫ ω, spinProd A ω ∂(freeMeasure 2 n β 0 : Measure (ConfigSpace (Site 2))) := by
  rw [show (freeMeasure 2 n β 0 : Measure (ConfigSpace (Site 2))) =
      fvMeasure (minusField 2) n (bondFinsetInternal 2 n) β 0 from rfl, trl_integral_fvMeasure]
  unfold expectationJ partitionJ boltzmannJ
  have hs : ∀ τ u y (hy : y ∈ box 2 n),
      trlJoin (trlBoxT L n) (trlBoxEquiv hL) τ u (trlEmb L y) = τ ⟨y, hy⟩ :=
    fun τ u y hy => trlJoin_emb_of_mem hL τ u hy
  rw [trl_sum_of_inside (trlBoxT L n) (trlBoxEquiv hL) _
      (fun τ => spinProd A (glue (minusField 2) τ) *
        Real.exp (β * ∑ e ∈ bondFinsetInternal 2 n, bond (glue (minusField 2) τ) e))
      (fun τ u => by
        rw [trl_spinProd_image hL hA (minusField 2) τ _ (hs τ u),
          trl_free_energy hL τ _ (hs τ u)]),
    trl_sum_of_inside (trlBoxT L n) (trlBoxEquiv hL) _
      (fun τ => Real.exp (β * ∑ e ∈ bondFinsetInternal 2 n, bond (glue (minusField 2) τ) e))
      (fun τ u => by rw [trl_free_energy hL τ _ (hs τ u)])]
  exact mul_div_mul_left _ _ (by positivity)

/-- **The plus box is the frozen torus state.** -/
lemma trl_frozen_eq_plus (hL : 2 * n + 3 ≤ L) (β : ℝ) {A : Finset (Site 2)}
    (hA : ∀ y ∈ A, y ∈ box 2 n) :
    (∑ s, if ∀ v, v ∉ trlBoxT L n → s v = true then
        spinProd (A.image (trlEmb L)) s *
          vertexFieldWeight (onsTorusGraph L) β (fun _ => 1) (fun _ => 0) s else 0) /
      (∑ s, if ∀ v, v ∉ trlBoxT L n → s v = true then
          vertexFieldWeight (onsTorusGraph L) β (fun _ => 1) (fun _ => 0) s else 0) =
      ∫ ω, spinProd A ω ∂(plusMeasure 2 n β 0 : Measure (ConfigSpace (Site 2))) := by
  rw [show (plusMeasure 2 n β 0 : Measure (ConfigSpace (Site 2))) =
      fvMeasure (plusField 2) n (bondFinsetTouch 2 n) β 0 from rfl, trl_integral_fvMeasure,
    trl_sum_frozen _ (trlBoxEquiv hL), trl_sum_frozen _ (trlBoxEquiv hL)]
  set R : ℝ := ((((onsTorusGraph L).edgeFinset).filter (· ∉ trlTouch L n)).card : ℝ)
  have hw : ∀ τ, vertexFieldWeight (onsTorusGraph L) β (fun _ => 1) (fun _ => 0)
      (trlJoin (trlBoxT L n) (trlBoxEquiv hL) τ fun _ => true) =
      Real.exp (β * R) *
        Real.exp (β * ∑ e ∈ bondFinsetTouch 2 n, bond (glue (plusField 2) τ) e) := by
    intro τ
    unfold vertexFieldWeight
    rw [← Real.exp_add]
    congr 1
    simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    rw [trl_plus_energy hL τ]
    ring
  simp_rw [hw, trl_spinProd_image hL hA (plusField 2) _ _
    (fun y hy => trlJoin_emb_of_mem hL _ _ hy)]
  have hn : ∀ g : ({y // y ∈ box 2 n} → Bool) → ℝ, ∑ τ, g τ * (Real.exp (β * R) *
      Real.exp (β * ∑ e ∈ bondFinsetTouch 2 n, bond (glue (plusField 2) τ) e)) =
      Real.exp (β * R) * ∑ τ, g τ *
        Real.exp (β * ∑ e ∈ bondFinsetTouch 2 n, bond (glue (plusField 2) τ) e) := by
    intro g; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
  rw [hn, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

end Boxes

/-! ## F. The sandwich -/

section Sandwich

variable {L : ℕ} [Fact (2 < L)] {n : ℕ}

/-- The free-box row two-point function `⟨σ_{0,0} σ_{N,0}⟩^{free}_{Λ_n}`. -/
noncomputable def trlFreeBoxRow (β : ℝ) (n N : ℕ) : ℝ :=
  ∫ ω, spinProd {Percolation.origin 2, rowSite N} ω
    ∂(freeMeasure 2 n β 0 : Measure (ConfigSpace (Site 2)))

/-- The plus-box row two-point function `⟨σ_{0,0} σ_{N,0}⟩^{+}_{Λ_n}`. -/
noncomputable def trlPlusBoxRow (β : ℝ) (n N : ℕ) : ℝ :=
  ∫ ω, spinProd {Percolation.origin 2, rowSite N} ω
    ∂(plusMeasure 2 n β 0 : Measure (ConfigSpace (Site 2)))

lemma trl_origin_mem_box : Percolation.origin 2 ∈ box 2 n := fun i => by
  simp [Percolation.origin]

lemma trl_rowSite_mem_box {N : ℕ} (hN : N ≤ n) : rowSite N ∈ box 2 n := fun i => by
  fin_cases i <;> simp [rowSite, hN]

lemma trl_origin_ne_rowSite {N : ℕ} (hN : 1 ≤ N) : Percolation.origin 2 ≠ rowSite N := by
  intro h
  have := congrFun h 0
  simp [Percolation.origin, rowSite] at this
  omega

lemma trl_row_mem_box {N : ℕ} (hNn : N ≤ n) :
    ∀ y ∈ ({Percolation.origin 2, rowSite N} : Finset (Site 2)), y ∈ box 2 n := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact trl_origin_mem_box
  · rw [Finset.mem_singleton.mp hy]; exact trl_rowSite_mem_box hNn

omit [Fact (2 < L)] in
lemma trl_sourcePair_eq (hL : 2 * n + 3 ≤ L) {N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) :
    sourcePair (torusRowSite L 0) (torusRowSite L N) =
      ({Percolation.origin 2, rowSite N} : Finset (Site 2)).image (trlEmb L) := by
  have h0 : torusRowSite L 0 = trlEmb L (Percolation.origin 2) := by
    simp [torusRowSite, trlEmb, Percolation.origin]
  have hN' : torusRowSite L N = trlEmb L (rowSite N) := by
    simp [torusRowSite, trlEmb, rowSite]
  have hne : trlEmb L (Percolation.origin 2) ≠ trlEmb L (rowSite N) := fun h =>
    trl_origin_ne_rowSite hN (trlEmb_injOn hL (trl_box_mono trl_origin_mem_box)
      (trl_box_mono (trl_rowSite_mem_box hNn)) h)
  rw [h0, hN', Finset.image_insert, Finset.image_singleton, sourcePair]
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> simp [h]
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, hne⟩
    · exact Or.inr ⟨rfl, fun h => hne h.symm⟩

/-- **Lower half of the sandwich (GKS II, deleting bonds).** -/
lemma trl_free_le_torus {β : ℝ} (hβ : 0 ≤ β) (hL : 2 * n + 3 ≤ L) {N : ℕ} (hN : 1 ≤ N)
    (hNn : N ≤ n) : trlFreeBoxRow β n N ≤ torusRowTwoPoint L β N := by
  rw [trlFreeBoxRow, ← trl_expectationJ_free_eq hL β (trl_row_mem_box hNn), torusRowTwoPoint,
    twoPointJ, trl_sourcePair_eq hL hN hNn]
  refine trl_expectationJ_mono _ hβ (fun e _ => ?_) (fun e _ => ?_) _
  · unfold trlFreeCoupling; split_ifs <;> norm_num
  · unfold trlFreeCoupling; split_ifs <;> norm_num

/-- **Upper half of the sandwich (GKS II, an infinite field off the box).** -/
lemma trl_torus_le_plus {β : ℝ} (hβ : 0 < β) (hL : 2 * n + 3 ≤ L) {N : ℕ} (hN : 1 ≤ N)
    (hNn : N ≤ n) : torusRowTwoPoint L β N ≤ trlPlusBoxRow β n N := by
  set S := ({Percolation.origin 2, rowSite N} : Finset (Site 2)).image (trlEmb L)
  have hS : Even S.card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => trlEmb_injOn hL
      (trl_box_mono (trl_row_mem_box hNn a ha)) (trl_box_mono (trl_row_mem_box hNn b hb)) h),
      Finset.card_pair (trl_origin_ne_rowSite hN)]
    exact even_two
  rw [trlPlusBoxRow, ← trl_frozen_eq_plus hL β (trl_row_mem_box hNn), torusRowTwoPoint,
    twoPointJ, trl_sourcePair_eq hL hN hNn, ← trl_vertexField_zero]
  refine ge_of_tendsto (trl_tendsto_vertexField_frozen _ hβ _ _ _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
  refine trl_vertexField_mono _ hβ.le (fun _ => zero_le_one) (fun _ => le_rfl) (fun x => ?_) S hS
  unfold trlField; split_ifs <;> linarith

end Sandwich

/-! ## G. The thermodynamic limit -/

section Limit

/-- The free-state row two-point function `⟨σ_{0,0} σ_{N,0}⟩^{free}_β` (zero field). -/
noncomputable def freeRowTwoPoint (β : ℝ) (N : ℕ) : ℝ :=
  ∫ ω, spin ω (Percolation.origin 2) * spin ω (rowSite N)
    ∂(freeState 2 β 0 : Measure (ConfigSpace (Site 2)))

/-- **Free–plus row agreement** (named `Prop`, packet P42-C2d-2): the free and plus states have the
same row two-point functions. Above `β_c` this is the planar statement that the free state is the
symmetric mixture of `μ⁺` and `μ⁻` on even observables (Lebowitz 1977; via planar FK duality). -/
def FreeRowPlusAgreement (β : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → freeRowTwoPoint β N = plusRowTwoPoint β N

lemma trl_spinProd_pair (ω : ConfigSpace (Site 2)) {N : ℕ} (hN : 1 ≤ N) :
    spinProd {Percolation.origin 2, rowSite N} ω =
      spin ω (Percolation.origin 2) * spin ω (rowSite N) := by
  rw [spinProd, Finset.prod_pair (trl_origin_ne_rowSite hN)]

lemma trl_tendsto_plusBoxRow {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun n => trlPlusBoxRow β n N) atTop (𝓝 (plusRowTwoPoint β N)) := by
  have h := Criticality.plusMeasure_spinProd_tendsto (d := 2) hβ
    {Percolation.origin 2, rowSite N}
  unfold trlPlusBoxRow plusRowTwoPoint
  simpa only [trl_spinProd_pair _ hN] using h

lemma trl_tendsto_freeBoxRow {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun n => trlFreeBoxRow β n N) atTop (𝓝 (freeRowTwoPoint β N)) := by
  have h := Criticality.freeMeasure_spinProd_tendsto (d := 2) hβ
    {Percolation.origin 2, rowSite N}
  unfold trlFreeBoxRow freeRowTwoPoint
  simpa only [trl_spinProd_pair _ hN] using h

lemma trl_torusRowTwoPointSeq_eq {β : ℝ} {N L : ℕ} (hL : 2 < L) :
    torusRowTwoPointSeq β N L = (haveI : Fact (2 < L) := ⟨hL⟩; torusRowTwoPoint L β N) := by
  simp [torusRowTwoPointSeq, hL]

/-- **The sandwich, unconditionally.** For `β > 0`, `1 ≤ N ≤ n` and `L ≥ 2n + 3`,
`⟨σ_{0,0} σ_{N,0}⟩^{free}_{Λ_n} ≤ ⟨σ_{0,0} σ_{N,0}⟩_{T_L} ≤ ⟨σ_{0,0} σ_{N,0}⟩^{+}_{Λ_n}`. -/
theorem torusRowTwoPointSeq_sandwich {β : ℝ} (hβ : 0 < β) {n N L : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n)
    (hL : 2 * n + 3 ≤ L) :
    trlFreeBoxRow β n N ≤ torusRowTwoPointSeq β N L ∧
      torusRowTwoPointSeq β N L ≤ trlPlusBoxRow β n N := by
  have hL2 : 2 < L := by omega
  have : Fact (2 < L) := ⟨hL2⟩
  rw [trl_torusRowTwoPointSeq_eq hL2]
  exact ⟨trl_free_le_torus hβ.le hL hN hNn, trl_torus_le_plus hβ hL hN hNn⟩

lemma trl_torusRowTwoPointSeq_zero {β : ℝ} {L : ℕ} (hL : 2 < L) :
    torusRowTwoPointSeq β 0 L = 1 := by
  simp only [torusRowTwoPointSeq, hL, dite_true]
  have : Fact (2 < L) := ⟨hL⟩
  exact twoPointJ_self (onsTorusGraph L) β (fun _ => 1) (torusRowSite L 0)

lemma trl_plusRowTwoPoint_zero (β : ℝ) : plusRowTwoPoint β 0 = 1 := by
  have h0 : rowSite 0 = Percolation.origin 2 := by
    funext i; simp [rowSite, Percolation.origin]
  have hsq : ∀ ω : ConfigSpace (Site 2),
      spin ω (Percolation.origin 2) * spin ω (Percolation.origin 2) = 1 := by
    intro ω; unfold spin; split_ifs <;> norm_num
  simp [plusRowTwoPoint, h0, hsq]

/-- **The torus row correlation converges to the plus-state one, given free–plus agreement.**
This discharges #68's `TorusRowThermodynamicLimit β` down to `FreeRowPlusAgreement β`. -/
theorem torusRowThermodynamicLimit_of_freeRowPlusAgreement {β : ℝ} (hβ : 0 < β)
    (hfp : FreeRowPlusAgreement β) : TorusRowThermodynamicLimit β := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [trl_plusRowTwoPoint_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 2] with L hL
    exact (trl_torusRowTwoPointSeq_zero hL).symm
  have hP := trl_tendsto_plusBoxRow hβ.le hN
  have hF := trl_tendsto_freeBoxRow hβ.le hN
  rw [hfp N hN] at hF
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := ((hP.eventually (gt_mem_nhds (lt_add_of_pos_right (plusRowTwoPoint β N) hε))).and
    (hF.eventually (lt_mem_nhds (sub_lt_self (plusRowTwoPoint β N) hε)))).and
    (eventually_ge_atTop N)
  obtain ⟨n, ⟨hPn, hFn⟩, hNn⟩ := hev.exists
  refine ⟨2 * n + 3, fun L hL => ?_⟩
  obtain ⟨h1, h2⟩ := torusRowTwoPointSeq_sandwich hβ hN hNn hL
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Unconditionally, the free-state row correlation is at most the plus-state one (`β > 0`). -/
theorem freeRowTwoPoint_le_plusRowTwoPoint {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    freeRowTwoPoint β N ≤ plusRowTwoPoint β N := by
  refine le_of_tendsto_of_tendsto (trl_tendsto_freeBoxRow hβ.le hN)
    (trl_tendsto_plusBoxRow hβ.le hN) ?_
  filter_upwards [eventually_ge_atTop N] with n hNn
  obtain ⟨h1, h2⟩ := torusRowTwoPointSeq_sandwich (L := 2 * n + 3) hβ hN hNn le_rfl
  exact h1.trans h2

/-- The McCoy–Wu Toeplitz identity from free–plus agreement and the Pfaffian limit. -/
theorem mcCoyWuToeplitzIdentity_of_freeRowPlusAgreement {β : ℝ} (hβ : 0 < β)
    (h1 : FreeRowPlusAgreement β) (h2 : TorusPfaffianToeplitzLimit β) :
    McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_torus hβ.ne'
    (torusRowThermodynamicLimit_of_freeRowPlusAgreement hβ h1) h2

/-- Above `β_c`, the lattice magnetization equals Yang's closed form, given free–plus row
agreement and the Pfaffian-to-Toeplitz limit. -/
theorem ising2D_magnetization_eq_yang_of_freeRowPlusAgreement {β : ℝ} (hβ : ons_betaC < β)
    (h1 : FreeRowPlusAgreement β) (h2 : TorusPfaffianToeplitzLimit β) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_torus hβ
    (torusRowThermodynamicLimit_of_freeRowPlusAgreement (ons_betaC_pos.trans hβ) h1) h2

end Limit

end StatMech.Onsager
