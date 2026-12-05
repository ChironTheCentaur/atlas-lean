/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterK3Hyp

/-!
# Tower-2 one-sided shell bound: switching inside a shared subgraph and the per-pair reduction

Toward a 0-Prop proof of #170's `InfVol4T2ShellOneSided5 θ` (P35-C24c), along the route of
the R-C3 review: Aizenman backbones of the two currents, and the rest of each current living
on the graph without its backbone. This file proves the finite-graph switching step and the
reduction to one source pair. The backbone part (Lemmas 1.1-1.3) is not in this file.

## i. Overview

* **Lemma 1.4 (two-coupling switching inside `H`).** Two currents with couplings `J₁, J₂` that
  agree on an edge set `H` (in the application `Jᵢ = J · 1[G \ E(tᵢ)]`, `H` = both rests).
  For any event of the two exteriors `nᵢ|Hᶜ` and of the summed interior `(n₁ + n₂)|H`, together
  with `u ↔ v` in `(n₁ + n₂)|H`, the sources can be switched:
  `Z^{A,B}_{J₁,J₂}[·] = Z^{A ∆ uv, B ∆ uv}_{J₁,J₂}[·]` (`t2os_twoCoup_switch`). In bound form,
  `Z^{∅,∅}_{J₁,J₂}[u ↔ v in H] ≤ Z^{uv}_{J₁} Z^{uv}_{J₂}` (`t2os_twoCoup_conn_le`). The
  restriction to `H` is needed: R-C3 §2 has a counterexample for connections outside `H`.
  The proof splits each current into its `H` and `Hᶜ` parts (`t2os_weight_split`), moves the
  exterior sums outside (`t2os_twoCoup_rep`) and switches the interior with the common coupling
  `J|H`. The general two-source switching it uses is kept private (`t2os_dce_switch`), so it
  cannot clash with P35-C24a's public version.
* **Per-pair reduction.** `InfVol4T2ShellOneSided5 (2 θ')` follows from the named per-pair Prop
  `InfVol4PairOneSidedOn` (R-C3 §1): under the pair weight `Z^{yu, xu}`, the event
  `OS_j ∧ x ↔ u` has weight `≤ θ' Z^{yu} Z^{xu}` for good-Harnack sources
  (`infVol4T2ShellOneSided5_of_pair`). This is the target of the backbone argument.
* **Finite-volume lower bound (R-C3 §6 input).** For each `R`, eventually in `n`,
  `G_n(x, u) ≥ ½ G(u - x)` on `x ∈ B_{2R}`, `u ∈ B_{R³}` (`t2os_box4G_ge_half`), from #138's
  `freeCorr_box_ge_of_mem`.

## ii. Not in this file

* Lemma 1.1 (greedy stopped trail), Lemma 1.2 (trail factorization), Lemma 1.3 (return bound)
  and the assembly (first-hit walk or `GoodBB`) with the 4D sums. So `InfVol4PairOneSidedOn` is
  still a named Prop, and `InfVol4T2ShellOneSided5` rests on it.

## iii. References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021) 163-235
* M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models. Parts I and II*, Comm. Math.
  Phys. 86 (1982) 1-48
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open Filter Topology
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-- The critical free-boundary two-point function in `d = 4`. -/
local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-! ## A. Lemma 1.4: switching inside a shared subgraph -/

section TwoCoupling

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]


open Classical in
/-- The coupling `J` restricted to the edges in `H` (zero elsewhere). -/
noncomputable def t2osCoupOn (H : Sym2 V → Prop) (J : Sym2 V → ℝ) : Sym2 V → ℝ :=
  fun e => if H e then J e else 0

open Classical in
/-- An edge function restricted to the edges in `H` (zero elsewhere). -/
noncomputable def t2osRes (H : Sym2 V → Prop) (m : ↥G.edgeFinset → ℕ) : ↥G.edgeFinset → ℕ :=
  fun e => if H e.1 then m e else 0

open Classical in
omit [DecidableEq V] in
lemma t2osRes_add_compl (H : Sym2 V → Prop) (m : ↥G.edgeFinset → ℕ) :
    (fun e => t2osRes G H m e + t2osRes G (fun e => ¬ H e) m e) = m := by
  funext e
  unfold t2osRes
  by_cases h : H e.1 <;> simp [h]

open Classical in
/-- **Weight split along `H`:** `w_J(m) = w_{J|H}(m|H) · w_{J|Hᶜ}(m|Hᶜ)`. -/
lemma t2os_weight_split (β : ℝ) (J : Sym2 V → ℝ) (H : Sym2 V → Prop)
    (m : ↥G.edgeFinset → ℕ) :
    weight G β J (ofEdgeFun G m) =
      weight G β (t2osCoupOn H J) (ofEdgeFun G (t2osRes G H m)) *
        weight G β (t2osCoupOn (fun e => ¬ H e) J)
          (ofEdgeFun G (t2osRes G (fun e => ¬ H e) m)) := by
  rw [weight_ofEdgeFun, weight_ofEdgeFun, weight_ofEdgeFun, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : H e.1 <;> simp [t2osCoupOn, t2osRes, h]

open Classical in
/-- A current with nonzero `J|H`-weight lives on `H`. -/
lemma t2osRes_eq_of_weight_ne_zero (β : ℝ) (J : Sym2 V → ℝ) (H : Sym2 V → Prop)
    {a : ↥G.edgeFinset → ℕ} (hw : weight G β (t2osCoupOn H J) (ofEdgeFun G a) ≠ 0) :
    t2osRes G H a = a := by
  funext e
  unfold t2osRes
  by_cases h : H e.1
  · simp [h]
  · simp only [h, ↓reduceIte]
    by_contra hne
    apply hw
    rw [weight_ofEdgeFun]
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    simp [t2osCoupOn, h, zero_pow (Ne.symm hne)]

omit [Fintype V] in
lemma t2os_symmDiff_eq_iff (X Y Z : Finset V) : X ∆ Y = Z ↔ X = Y ∆ Z := by
  constructor
  · intro h
    rw [← h, symmDiff_comm X Y, symmDiff_symmDiff_cancel_left]
  · intro h
    rw [h, symmDiff_comm, symmDiff_symmDiff_cancel_left]

/-! ### General two-source switching (local copy; kept private) -/

open Classical in
private lemma t2os_copy_compl (m : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m)) :
    RandomCurrent.sources (endsM G m) (univ \ S) =
      RandomCurrent.sources (endsM G m) univ ∆ RandomCurrent.sources (endsM G m) S := by
  have heq : (univ \ S : Finset (Copy G m)) = univ ∆ S := by
    ext x; simp [Finset.mem_symmDiff]
  rw [heq, RandomCurrent.sources_symmDiff]

open Classical in
private lemma t2os_exists_path (m : ↥G.edgeFinset → ℕ) {u v : V}
    (h : RandomCurrent.connK (endsM G m) univ u v) :
    ∃ P : Finset (Copy G m), RandomCurrent.sources (endsM G m) P = pairSrc u v := by
  by_cases huv : u = v
  · subst huv
    refine ⟨∅, ?_⟩
    rw [pairSrc_self]
    ext x
    simp [RandomCurrent.sources, RandomCurrent.degK]
  · obtain ⟨P, -, hP⟩ := RandomCurrent.exists_conn_set (endsM G m) univ h huv
    exact ⟨P, hP.trans (pairSrc_of_ne huv).symm⟩

open Classical in
private lemma t2os_copy_switch (m : ↥G.edgeFinset → ℕ) (A B : Finset V) {u v : V}
    (h : RandomCurrent.connK (endsM G m) univ u v) :
    (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0) *
          (if RandomCurrent.sources (endsM G m) (univ \ S) = B then 1 else 0)) =
      ∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = A ∆ pairSrc u v then (1 : ℝ) else 0) *
          (if RandomCurrent.sources (endsM G m) (univ \ S) = B ∆ pairSrc u v then 1 else 0) := by
  obtain ⟨P, hP⟩ := t2os_exists_path G m h
  have hinv : Function.Involutive fun S : Finset (Copy G m) => S ∆ P :=
    fun S => symmDiff_symmDiff_cancel_right P S
  refine Fintype.sum_equiv hinv.toPerm _ _ fun S => ?_
  simp only [Function.Involutive.coe_toPerm]
  have h1 : RandomCurrent.sources (endsM G m) (S ∆ P) =
      RandomCurrent.sources (endsM G m) S ∆ pairSrc u v := by
    rw [RandomCurrent.sources_symmDiff, hP]
  have h2 : RandomCurrent.sources (endsM G m) (univ \ (S ∆ P)) =
      RandomCurrent.sources (endsM G m) (univ \ S) ∆ pairSrc u v := by
    rw [t2os_copy_compl, t2os_copy_compl, h1, symmDiff_assoc]
  simp only [h1, h2, symmDiff_left_inj]

open Classical in
/-- General two-source switching for a double-current event containing `u ↔ v`. -/
private theorem t2os_dce_switch (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (u v : V)
    (P : Current V → Prop) :
    doubleCurrentEventSum G β J A B (fun m => P m ∧ CurrentConnected G m u v) =
      doubleCurrentEventSum G β J (A ∆ pairSrc u v) (B ∆ pairSrc u v)
        (fun m => P m ∧ CurrentConnected G m u v) := by
  rw [doubleCurrentEventSum_eq_edgecopy, doubleCurrentEventSum_eq_edgecopy]
  refine tsum_congr fun m => ?_
  by_cases hc : CurrentConnected G (ofEdgeFun G m) u v
  · rw [t2os_copy_switch G m A B ((connK_univ_iff G m u v).2 hc)]
  · simp [hc]

/-! ### Lemma 1.4: two-coupling switching inside `H` -/

open Classical in
/-- The two-coupling double-current event sum
`Σ_{n₁,n₂} w_{J₁}(n₁) 1[∂n₁ = A] w_{J₂}(n₂) 1[∂n₂ = B] 1[Q n₁ n₂]`. -/
noncomputable def t2osTwoCoupSum (β : ℝ) (J₁ J₂ : Sym2 V → ℝ) (A B : Finset V)
    (Q : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) : ℝ :=
  ∑' p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
    singleW G β J₁ A p.1 * singleW G β J₂ B p.2 * (if Q p.1 p.2 then 1 else 0)

open Classical in
/-- The current `a + b` of two edge functions. -/
noncomputable def t2osSum (a b : ↥G.edgeFinset → ℕ) : Current V :=
  fun e => ofEdgeFun G a e + ofEdgeFun G b e

open Classical in
/-- An event that sees only the exteriors `n₁|Hᶜ`, `n₂|Hᶜ` and the summed interior
`(n₁ + n₂)|H`, together with `u ↔ v` in `(n₁ + n₂)|H`. -/
def t2osHEvent (H : Sym2 V → Prop)
    (Φ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Current V → Prop) (u v : V)
    (n₁ n₂ : ↥G.edgeFinset → ℕ) : Prop :=
  Φ (t2osRes G (fun e => ¬ H e) n₁) (t2osRes G (fun e => ¬ H e) n₂)
      (t2osSum G (t2osRes G H n₁) (t2osRes G H n₂)) ∧
    CurrentConnected G (t2osSum G (t2osRes G H n₁) (t2osRes G H n₂)) u v

open Classical in
/-- The split summand on `((a₁, b₁), (a₂, b₂))` (interior, exterior of each current). -/
private noncomputable def t2osF (β : ℝ) (J₁ J₂ : Sym2 V → ℝ) (A B : Finset V)
    (H : Sym2 V → Prop)
    (Φ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Current V → Prop) (u v : V)
    (x : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) : ℝ :=
  (if Sharpness.sources G (ofEdgeFun G fun e => x.1.1 e + x.1.2 e) = A then
      weight G β (t2osCoupOn H J₁) (ofEdgeFun G x.1.1) *
        weight G β (t2osCoupOn (fun e => ¬ H e) J₁) (ofEdgeFun G x.1.2) else 0) *
    (if Sharpness.sources G (ofEdgeFun G fun e => x.2.1 e + x.2.2 e) = B then
      weight G β (t2osCoupOn H J₂) (ofEdgeFun G x.2.1) *
        weight G β (t2osCoupOn (fun e => ¬ H e) J₂) (ofEdgeFun G x.2.2) else 0) *
    (if Φ x.1.2 x.2.2 (t2osSum G x.1.1 x.2.1) ∧
        CurrentConnected G (t2osSum G x.1.1 x.2.1) u v then 1 else 0)

open Classical in
/-- The split map `n ↦ (n|H, n|Hᶜ)` on both currents. -/
private noncomputable def t2osG2 (H : Sym2 V → Prop)
    (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :
    ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :=
  ((t2osRes G H p.1, t2osRes G (fun e => ¬ H e) p.1),
    (t2osRes G H p.2, t2osRes G (fun e => ¬ H e) p.2))

open Classical in
omit [DecidableEq V] in
private lemma t2osG2_injective (H : Sym2 V → Prop) : Function.Injective (t2osG2 G H) := by
  intro p q h
  simp only [t2osG2, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e1 := t2osRes_add_compl G H p.1
  have e2 := t2osRes_add_compl G H p.2
  rw [h1, h2, t2osRes_add_compl] at e1
  rw [h3, h4, t2osRes_add_compl] at e2
  exact Prod.ext e1.symm e2.symm

open Classical in
private lemma t2os_summand_eq (β : ℝ) (J₁ J₂ : Sym2 V → ℝ) (A B : Finset V)
    (H : Sym2 V → Prop)
    (Φ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Current V → Prop) (u v : V)
    (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :
    singleW G β J₁ A p.1 * singleW G β J₂ B p.2 *
        (if t2osHEvent G H Φ u v p.1 p.2 then 1 else 0) =
      t2osF G β J₁ J₂ A B H Φ u v (t2osG2 G H p) := by
  unfold t2osF t2osG2 singleW t2osHEvent
  simp only
  rw [t2osRes_add_compl, t2osRes_add_compl, ← t2os_weight_split, ← t2os_weight_split]
  congr 1
  split_ifs <;> rfl

open Classical in
omit [DecidableEq V] in
private lemma t2os_res_eq_of_split {H : Sym2 V → Prop} {a b : ↥G.edgeFinset → ℕ}
    (ha : t2osRes G H a = a) (hb : t2osRes G (fun e => ¬ H e) b = b) :
    t2osRes G H (fun e => a e + b e) = a ∧
      t2osRes G (fun e => ¬ H e) (fun e => a e + b e) = b := by
  constructor
  · funext e
    have ha' := congrFun ha e
    have hb' := congrFun hb e
    unfold t2osRes at ha' hb' ⊢
    by_cases h : H e.1 <;> simp [h] at ha' hb' ⊢ <;> omega
  · funext e
    have ha' := congrFun ha e
    have hb' := congrFun hb e
    unfold t2osRes at ha' hb' ⊢
    by_cases h : H e.1 <;> simp [h] at ha' hb' ⊢ <;> omega

open Classical in
private lemma t2osF_support (β : ℝ) (J₁ J₂ : Sym2 V → ℝ) (A B : Finset V)
    (H : Sym2 V → Prop)
    (Φ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Current V → Prop) (u v : V) :
    Function.support (t2osF G β J₁ J₂ A B H Φ u v) ⊆ Set.range (t2osG2 G H) := by
  intro x hx
  rw [Function.mem_support] at hx
  unfold t2osF at hx
  have hx1 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hx2 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have w1 : weight G β (t2osCoupOn H J₁) (ofEdgeFun G x.1.1) *
      weight G β (t2osCoupOn (fun e => ¬ H e) J₁) (ofEdgeFun G x.1.2) ≠ 0 := by
    intro h0; apply hx1; split_ifs <;> simp [h0]
  have w2 : weight G β (t2osCoupOn H J₂) (ofEdgeFun G x.2.1) *
      weight G β (t2osCoupOn (fun e => ¬ H e) J₂) (ofEdgeFun G x.2.2) ≠ 0 := by
    intro h0; apply hx2; split_ifs <;> simp [h0]
  obtain ⟨r1, r2⟩ := t2os_res_eq_of_split G
    (t2osRes_eq_of_weight_ne_zero G β J₁ H (left_ne_zero_of_mul w1))
    (t2osRes_eq_of_weight_ne_zero G β J₁ (fun e => ¬ H e) (right_ne_zero_of_mul w1))
  obtain ⟨r3, r4⟩ := t2os_res_eq_of_split G
    (t2osRes_eq_of_weight_ne_zero G β J₂ H (left_ne_zero_of_mul w2))
    (t2osRes_eq_of_weight_ne_zero G β J₂ (fun e => ¬ H e) (right_ne_zero_of_mul w2))
  refine ⟨((fun e => x.1.1 e + x.1.2 e), (fun e => x.2.1 e + x.2.2 e)), ?_⟩
  simp only [t2osG2, r1, r2, r3, r4]

open Classical in
private lemma t2os_summable (β : ℝ) (J₁ J₂ : Sym2 V → ℝ) (A B : Finset V)
    (Q : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    Summable fun p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      singleW G β J₁ A p.1 * singleW G β J₂ B p.2 * (if Q p.1 p.2 then (1 : ℝ) else 0) := by
  have hb := Summable.mul_of_nonneg (summable_norm_currentSum_summand G β J₁ A)
    (summable_norm_currentSum_summand G β J₂ B) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine Summable.of_norm_bounded hb fun p => ?_
  rw [norm_mul, norm_mul]
  have hi : ‖(if Q p.1 p.2 then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  calc ‖singleW G β J₁ A p.1‖ * ‖singleW G β J₂ B p.2‖ * ‖(if Q p.1 p.2 then (1 : ℝ) else 0)‖
      ≤ ‖singleW G β J₁ A p.1‖ * ‖singleW G β J₂ B p.2‖ * 1 :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [mul_one]; rfl

open Classical in
/-- Reorder `((a₁, b₁), (a₂, b₂))` as `((b₁, b₂), (a₁, a₂))`. -/
private def t2osReorder (E : Type*) :
    ((E × E) × (E × E)) ≃ ((E × E) × (E × E)) where
  toFun x := ((x.1.2, x.2.2), (x.1.1, x.2.1))
  invFun y := ((y.2.1, y.1.1), (y.2.2, y.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- **Representation of the two-coupling sum (exterior outside, interior inside).** If `J₁`
and `J₂` agree on `H`, the sum of an `H`-event is the exterior sum of the interior
double-current sums with coupling `J|H` and the exterior sources moved inside. -/
theorem t2os_twoCoup_rep (β : ℝ) (J₁ J₂ : Sym2 V → ℝ) (H : Sym2 V → Prop)
    (hJ : ∀ e, H e → J₁ e = J₂ e) (A B : Finset V)
    (Φ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Current V → Prop) (u v : V) :
    t2osTwoCoupSum G β J₁ J₂ A B (t2osHEvent G H Φ u v) =
      ∑' b : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        weight G β (t2osCoupOn (fun e => ¬ H e) J₁) (ofEdgeFun G b.1) *
          weight G β (t2osCoupOn (fun e => ¬ H e) J₂) (ofEdgeFun G b.2) *
          doubleCurrentEventSum G β (t2osCoupOn H J₁)
            (Sharpness.sources G (ofEdgeFun G b.1) ∆ A)
            (Sharpness.sources G (ofEdgeFun G b.2) ∆ B)
            (fun m => Φ b.1 b.2 m ∧ CurrentConnected G m u v) := by
  have hJH : t2osCoupOn H J₂ = t2osCoupOn H J₁ := by
    funext e; unfold t2osCoupOn; split_ifs with h
    · exact (hJ e h).symm
    · rfl
  set F := t2osF G β J₁ J₂ A B H Φ u v
  have hcomp : (fun p => singleW G β J₁ A p.1 * singleW G β J₂ B p.2 *
      (if t2osHEvent G H Φ u v p.1 p.2 then (1 : ℝ) else 0)) = F ∘ t2osG2 G H :=
    funext fun p => t2os_summand_eq G β J₁ J₂ A B H Φ u v p
  have hzero : ∀ x ∉ Set.range (t2osG2 G H), F x = 0 := fun x hx => by
    by_contra h
    exact hx (t2osF_support G β J₁ J₂ A B H Φ u v h)
  have hF : Summable F := ((t2osG2_injective G H).summable_iff hzero).1
    (hcomp ▸ t2os_summable G β J₁ J₂ A B (t2osHEvent G H Φ u v))
  unfold t2osTwoCoupSum
  rw [hcomp]
  change ∑' c, F (t2osG2 G H c) = _
  rw [(t2osG2_injective G H).tsum_eq (t2osF_support G β J₁ J₂ A B H Φ u v)]
  set e := t2osReorder (↥G.edgeFinset → ℕ)
  rw [← e.symm.tsum_eq F]
  have hF' : Summable (F ∘ e.symm) := e.symm.summable_iff.2 hF
  change ∑' c, (F ∘ e.symm) c = _
  rw [hF'.tsum_prod' fun b => hF'.prod_factor b]
  refine tsum_congr fun b => ?_
  unfold doubleCurrentEventSum
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [Function.comp_apply, F, t2osF, e, t2osReorder, Equiv.coe_fn_symm_mk]
  simp only [sources_ofEdgeFun_add_symmDiff, t2os_symmDiff_eq_iff, hJH]
  unfold t2osSum
  split_ifs <;> ring

open Classical in
/-- **Lemma 1.4 (exact two-coupling switching inside `H`).** If `J₁ = J₂` on `H`, then for
any event of the exteriors and of the summed interior together with `u ↔ v` inside `H`,
`Z^{A,B}_{J₁,J₂}[·] = Z^{A ∆ uv, B ∆ uv}_{J₁,J₂}[·]`. -/
theorem t2os_twoCoup_switch (β : ℝ) (J₁ J₂ : Sym2 V → ℝ) (H : Sym2 V → Prop)
    (hJ : ∀ e, H e → J₁ e = J₂ e) (A B : Finset V)
    (Φ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Current V → Prop) (u v : V) :
    t2osTwoCoupSum G β J₁ J₂ A B (t2osHEvent G H Φ u v) =
      t2osTwoCoupSum G β J₁ J₂ (A ∆ pairSrc u v) (B ∆ pairSrc u v)
        (t2osHEvent G H Φ u v) := by
  rw [t2os_twoCoup_rep G β J₁ J₂ H hJ, t2os_twoCoup_rep G β J₁ J₂ H hJ]
  refine tsum_congr fun b => ?_
  rw [t2os_dce_switch, symmDiff_assoc, symmDiff_assoc]

open Classical in
lemma t2os_singleW_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (A : Finset V) (m : ↥G.edgeFinset → ℕ) : 0 ≤ singleW G β J A m := by
  unfold singleW
  split_ifs
  · exact weight_nonneg G β J hβ hJ _
  · exact le_rfl

open Classical in
/-- **Lemma 1.4, bound form.** With `J₁ = J₂` on `H` and nonnegative couplings, the sourceless
two-coupling weight of `u ↔ v` inside `H` is at most `Z^{uv}_{J₁} Z^{uv}_{J₂}`. -/
theorem t2os_twoCoup_conn_le {β : ℝ} (hβ : 0 ≤ β) {J₁ J₂ : Sym2 V → ℝ}
    (hJ₁ : ∀ e, 0 ≤ J₁ e) (hJ₂ : ∀ e, 0 ≤ J₂ e) (H : Sym2 V → Prop)
    (hJ : ∀ e, H e → J₁ e = J₂ e) (u v : V) :
    t2osTwoCoupSum G β J₁ J₂ ∅ ∅ (t2osHEvent G H (fun _ _ _ => True) u v) ≤
      (∑' n, singleW G β J₁ (pairSrc u v) n) * ∑' n, singleW G β J₂ (pairSrc u v) n := by
  rw [t2os_twoCoup_switch G β J₁ J₂ H hJ]
  have he : (∅ : Finset V) ∆ pairSrc u v = pairSrc u v := by simp
  rw [he]
  have h1 : Summable fun m => ‖singleW G β J₁ (pairSrc u v) m‖ :=
    summable_norm_currentSum_summand G β J₁ (pairSrc u v)
  have h2 : Summable fun m => ‖singleW G β J₂ (pairSrc u v) m‖ :=
    summable_norm_currentSum_summand G β J₂ (pairSrc u v)
  have hprod : Summable fun p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      singleW G β J₁ (pairSrc u v) p.1 * singleW G β J₂ (pairSrc u v) p.2 :=
    Summable.mul_of_nonneg h1.of_norm h2.of_norm (t2os_singleW_nonneg G hβ hJ₁ _)
      (t2os_singleW_nonneg G hβ hJ₂ _)
  rw [Summable.tsum_mul_tsum h1.of_norm h2.of_norm hprod]
  unfold t2osTwoCoupSum
  refine Summable.tsum_le_tsum (fun p => ?_) (t2os_summable G β J₁ J₂ _ _ _) hprod
  have h0 := mul_nonneg (t2os_singleW_nonneg G hβ hJ₁ (pairSrc u v) p.1)
    (t2os_singleW_nonneg G hβ hJ₂ (pairSrc u v) p.2)
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact h0

end TwoCoupling

/-! ## B. Reduction to one source pair -/

section PairReduction

open Classical in
/-- **Named Prop: the per-pair one-sided bound (R-C3 §1).** Eventually in `R`, for sources
`y, x ∈ B_{2R}`, eventually in `n`, for every `j ∈ T R` and every `u ∈ B_{R³}` with both
sources good-Harnack at scale `L(R)`: under the two-source pair weight `Z^{yu, xu}`, the event
`OS_j(n + n') ∧ x ↔ u` has weight `≤ θ' R · Z^{yu} Z^{xu}`. This is `P^{xu,uy}[OS_j] ≤ θ'`
with the denominators cleared. -/
def InfVol4PairOneSidedOn (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (rlo wlo whi rhi : ℕ → ℕ)
    (θ' : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ y x : {v // v ∈ boxFinset 4 (2 * R)},
    ∀ᶠ n : ℕ in atTop, ∀ (hy : y.1 ∈ boxFinset 4 n) (hx : x.1 ∈ boxFinset 4 n),
      ∀ j ∈ T R, ∀ u : {v // v ∈ boxFinset 4 n},
        GoodHarnackPt (L R) y.1 u.1 → GoodHarnackPt (L R) x.1 u.1 →
        u.1 ∈ boxFinset 4 (R ^ 3) →
        wInt (ivPairW2 n ⟨y.1, hy⟩ ⟨x.1, hx⟩ u) (fun p =>
            if ivOneSidedIn n u (ivWindowSet n u (wlo j) (whi j)) (rlo j) (rhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) p) ∧
              CurrentConnected (graphS 4 (boxFinset 4 n))
                (pairSum (graphS 4 (boxFinset 4 n)) p) ⟨x.1, hx⟩ u then 1 else 0) ≤
          θ' R * (wInt (ivSingleW n ⟨y.1, hy⟩ u) (fun _ => 1) *
            wInt (ivSingleW n ⟨x.1, hx⟩ u) (fun _ => 1))

open Classical in
/-- **The re-rooted one-sided event from the two pair events (0 Props, per `u`).** -/
theorem wInt_ivRW_oneSided_le_of_pair (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) {ε : ℝ}
    (h₁ : wInt (ivPairW2 n x₂ x₁ u) (fun p => if ivOneSidedIn n u W r₁ r₂
        (pairSum (graphS 4 (boxFinset 4 n)) p) ∧ CurrentConnected (graphS 4 (boxFinset 4 n))
          (pairSum (graphS 4 (boxFinset 4 n)) p) x₁ u then 1 else 0) ≤
      ε * (wInt (ivSingleW n x₂ u) (fun _ => 1) * wInt (ivSingleW n x₁ u) (fun _ => 1)))
    (h₂ : wInt (ivPairW2 n x₄ x₃ u) (fun p => if ivOneSidedIn n u W r₁ r₂
        (pairSum (graphS 4 (boxFinset 4 n)) p) ∧ CurrentConnected (graphS 4 (boxFinset 4 n))
          (pairSum (graphS 4 (boxFinset 4 n)) p) x₃ u then 1 else 0) ≤
      ε * (wInt (ivSingleW n x₄ u) (fun _ => 1) * wInt (ivSingleW n x₃ u) (fun _ => 1))) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q =>
        if ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
          ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) ≤
      2 * ε * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hwS := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hs : ∀ (Q : FourCurrentConfig G → Prop) [DecidablePred Q], Summable fun q =>
      ivRW n x₁ x₂ x₃ x₄ u q * (if Q q then (1 : ℝ) else 0) := fun Q _ =>
    summable_mul_of_abs_le hwS hw0 fun q => abs_ite_one_zero_le _
  have hpt : ∀ q, ivRW n x₁ x₂ x₃ x₄ u q ≠ 0 →
      (if ivOneSidedIn n u W r₁ r₂ (pairSum G q.1) ∨ ivOneSidedIn n u W r₁ r₂ (pairSum G q.2)
        then (1 : ℝ) else 0) ≤
      (if ivOneSidedIn n u W r₁ r₂ (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u
        then 1 else 0) +
      (if ivOneSidedIn n u W r₁ r₂ (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u
        then 1 else 0) := by
    intro q hq
    have hc : CurrentConnected G (pairSum G q.1) x₁ u ∧
        CurrentConnected G (pairSum G q.2) x₃ u := by
      by_contra hc
      apply hq
      exact mul_eq_zero_of_right _ (ite_eq_right hc)
    by_cases h1 : ivOneSidedIn n u W r₁ r₂ (pairSum G q.1) ∨
        ivOneSidedIn n u W r₁ r₂ (pairSum G q.2)
    · rw [ite_eq_left h1]
      rcases h1 with h | h
      · exact le_add_of_le_of_nonneg (ite_eq_left (⟨h, hc.1⟩ : ivOneSidedIn n u W r₁ r₂
          (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u)).ge
          (by split_ifs <;> norm_num)
      · exact le_add_of_nonneg_of_le (by split_ifs <;> norm_num)
          (ite_eq_left (⟨h, hc.2⟩ : ivOneSidedIn n u W r₁ r₂
          (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u)).ge
    · rw [ite_eq_right h1]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  refine (wInt_mono_of_ne_zero hw0 (hs _) (summable_mul_ind_add hwS hw0 _ _) hpt).trans ?_
  rw [wInt_add_eq (hs _) (hs _)]
  have hL := wInt_ivRW_left_le n x₁ x₂ x₃ x₄ u (ivOneSidedIn n u W r₁ r₂) h₁
  have hR := wInt_ivRW_right_le n x₁ x₂ x₃ x₄ u (ivOneSidedIn n u W r₁ r₂) h₂
  linarith

open Classical in
/-- **The summed one-sided Prop from the per-pair Prop (0 new Props).** On any radii, with the
good set `GoodHarnack4Box` (at scale `L = adL`), the per-pair bound `θ' ≥ 0` gives
`InfVol4ShellOneSidedOn` with `θ = 2 θ'`. -/
theorem shellOneSidedOn_of_pairOneSided {T : ℕ → Finset ℕ} {rlo wlo whi rhi : ℕ → ℕ}
    {θ' : ℕ → ℝ} (hθ' : ∀ R, 0 ≤ θ' R)
    (hP : InfVol4PairOneSidedOn adL T rlo wlo whi rhi θ') :
    InfVol4ShellOneSidedOn adL T rlo wlo whi rhi (fun R _ => GoodHarnack4Box R)
      (fun R => 2 * θ' R) := by
  filter_upwards [hP] with R hR
  intro x₁ x₂ x₃ x₄ _
  filter_upwards [hR x₂ x₁, hR x₄ x₃] with n h21 h43
  intro h₁ h₂ h₃ h₄ j hj
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  have hθ : 0 ≤ 2 * θ' R := mul_nonneg zero_le_two (hθ' R)
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm) (mul_le_mul_of_nonneg_left
      (sum_wInt_reRootedWeight_le G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃) hθ))
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃ u
  split_ifs with hG
  · obtain ⟨⟨g1, g2, g3, g4⟩, hbox⟩ := hG
    exact wInt_ivRW_oneSided_le_of_pair n X₁ X₂ X₃ X₄ u _ _ _
      (h21 h₂ h₁ j hj u g2 g1 hbox) (h43 h₄ h₃ j hj u g4 g3 hbox)
  · exact mul_nonneg hθ (wInt_nonneg hw0 fun _ => zero_le_one)

/-- **Tower 2:** `InfVol4T2ShellOneSided5 (2 θ')` from the per-pair Prop on tower 2. -/
theorem infVol4T2ShellOneSided5_of_pair {θ' : ℕ → ℝ} (hθ' : ∀ R, 0 ≤ θ' R)
    (hP : InfVol4PairOneSidedOn adL t2T t2Rlo (fun j => mwWlo (t2Win j))
      (fun j => mwWhi (t2Win j)) t2Rhi θ') :
    InfVol4T2ShellOneSided5 (fun R => 2 * θ' R) :=
  shellOneSidedOn_of_pairOneSided hθ' hP

end PairReduction

/-! ## C. The finite-volume lower bound -/

section FiniteVolume

/-- **Finite-volume lower bound on the finite source/root set (R-C3 §6).** For each `R`,
eventually in `n`, `G_n(x, u) ≥ ½ G(u - x)` for all `x ∈ B_{2R}` and `u ∈ B_{R³}`. -/
theorem t2os_box4G_ge_half (R : ℕ) :
    ∀ᶠ n in atTop, ∀ x u : {v // v ∈ boxFinset 4 n}, x.1 ∈ boxFinset 4 (2 * R) →
      u.1 ∈ boxFinset 4 (R ^ 3) → 1 / 2 * Gc (u.1 - x.1) ≤ box4G n x u := by
  set M := 2 * R + R ^ 3
  have hev : ∀ p ∈ boxFinset 4 (2 * R) ×ˢ boxFinset 4 (R ^ 3), ∀ᶠ n in atTop,
      ∀ (ha' : p.1 ∈ boxFinset 4 n) (hb' : p.2 ∈ boxFinset 4 n),
        1 / 2 * freePhysTwoPoint 4 (Ising.betaC 4) (p.2 - p.1) ≤
          freeCorr 4 (Ising.betaC 4) (boxFinset 4 n) ⟨p.1, ha'⟩ ⟨p.2, hb'⟩ := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact freeCorr_box_ge_of_mem betaC_four_pos.le (by norm_num) M
      (Ising.mem_boxFinset.mpr (box_mono 4 (show 2 * R ≤ M by omega)
        (Ising.mem_boxFinset.mp hp.1)))
      (Ising.mem_boxFinset.mpr (box_mono 4 (show R ^ 3 ≤ M by omega)
        (Ising.mem_boxFinset.mp hp.2)))
  filter_upwards [(Filter.eventually_all_finset _).2 hev] with n hn x u hx hu
  have h := hn (x.1, u.1) (Finset.mem_product.2 ⟨hx, hu⟩) x.2 u.2
  change _ ≤ twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x u
  rw [twoPt_graphS_unitEdge_eq_freeCorr]
  exact h

end FiniteVolume

end Triviality
end Ising
end StatMech
