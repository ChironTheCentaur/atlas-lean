/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Trace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace

/-!
# Determining an invertible endomorphism from finitely many power traces

Proves Deligne's Lemma 2.9: two invertible endomorphisms of finite-dimensional vector spaces of
dimensions at most `r` over a characteristic-zero field have the same characteristic polynomial
if their traces agree on any `2 * r` consecutive positive powers, and for semisimple
endomorphisms this characterizes linear conjugacy.

## Main results

* `charpoly_eq_of_trace_powers`: equality of characteristic polynomials from `2 * r` consecutive
  positive power traces via `CharpolyPowTrace` and Vandermonde nonsingularity.
* `trace_powers_iff_linear_conjugate`: linear conjugacy characterization for invertible
  semisimple endomorphisms via cyclic irreducible invariant-subspace decomposition.

Sources: P. Deligne, Moscow Math. J. 12 (2012), 497–514, Lemma 2.9; A. Rojas León,
arXiv:2207.07155, proof of Theorem 4.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted

open Polynomial

universe u v w

section EvalZero

variable {K : Type u} [Field K]
  {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma charpoly_eval_zero_ne_zero (A : Module.End K V) (hA : IsUnit A) :
    A.charpoly.eval 0 ≠ 0 := by
  obtain ⟨u, rfl⟩ := hA
  have hdet_ne : (u : Module.End K V).det ≠ 0 := by
    have h1 : (u : Module.End K V).det * ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V).det = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    exact left_ne_zero_of_mul_eq_one h1
  let b := Module.finBasis K V
  let M := LinearMap.toMatrix b b (u : Module.End K V)
  have hMdet : M.det = (u : Module.End K V).det := LinearMap.det_toMatrix b (u : Module.End K V)
  have hMcp : M.charpoly = (u : Module.End K V).charpoly :=
    LinearMap.charpoly_toMatrix (u : Module.End K V) b
  have hcoeff := Matrix.det_eq_sign_charpoly_coeff M
  rw [hMdet, hMcp] at hcoeff
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  intro h0
  rw [h0, mul_zero] at hcoeff
  exact hdet_ne hcoeff

end EvalZero

section MainCharpoly

variable {K : Type u} [Field K] [CharZero K]
  {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The characteristic polynomial of an invertible endomorphism on a space of
dimension at most `r` is determined by traces on `2 * r` consecutive positive
powers. The starting offset `start` is arbitrary, and the two dimensions need
not be supplied as equal. This is the power-sum determination underlying
Deligne's Lemma 2.9, as used in Rojas León's proof of Theorem 4. -/
public theorem charpoly_eq_of_trace_powers
    (A : Module.End K V) (B : Module.End K W) (r start : ℕ)
    (hV : Module.finrank K V ≤ r) (hW : Module.finrank K W ≤ r)
    (hA : IsUnit A) (hB : IsUnit B)
    (htrace : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * r →
      LinearMap.trace K V (A ^ (start + k)) =
        LinearMap.trace K W (B ^ (start + k))) :
    A.charpoly = B.charpoly := by
  classical
  let E := AlgebraicClosure K
  let pA : E[X] := A.charpoly.map (algebraMap K E)
  let pB : E[X] := B.charpoly.map (algebraMap K E)
  have hpA_monic : pA.Monic := A.charpoly_monic.map _
  have hpB_monic : pB.Monic := B.charpoly_monic.map _
  have h0A : (0 : E) ∉ pA.roots := by
    rw [Polynomial.mem_roots hpA_monic.ne_zero, Polynomial.IsRoot.def]
    have hmap : pA.eval 0 = algebraMap K E (A.charpoly.eval 0) := by
      dsimp only [pA]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [hmap]
    exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr
      (charpoly_eval_zero_ne_zero A hA)
  have h0B : (0 : E) ∉ pB.roots := by
    rw [Polynomial.mem_roots hpB_monic.ne_zero, Polynomial.IsRoot.def]
    have hmap : pB.eval 0 = algebraMap K E (B.charpoly.eval 0) := by
      dsimp only [pB]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [hmap]
    exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr
      (charpoly_eval_zero_ne_zero B hB)
  let U : Finset E := pA.roots.toFinset ∪ pB.roots.toFinset
  have hU_card : U.card ≤ 2 * r := by
    calc U.card
        ≤ pA.roots.toFinset.card + pB.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ pA.roots.card + pB.roots.card :=
          Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
      _ ≤ pA.natDegree + pB.natDegree :=
          Nat.add_le_add (Polynomial.card_roots' pA) (Polynomial.card_roots' pB)
      _ = A.charpoly.natDegree + B.charpoly.natDegree := by
          rw [A.charpoly_monic.natDegree_map, B.charpoly_monic.natDegree_map]
      _ = Module.finrank K V + Module.finrank K W := by
          rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]
      _ ≤ 2 * r := by omega
  let e : Fin U.card ≃ U := U.equivFin.symm
  let f : Fin U.card → E := fun j => (e j : E)
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let v : Fin U.card → E := fun j =>
    ((pA.roots.count (f j) : E) - (pB.roots.count (f j) : E)) * (f j) ^ (start + 1)
  have hvanish : ∀ i : Fin U.card, ∑ j : Fin U.card, v j * (f j) ^ (i : ℕ) = 0 := by
    intro i
    have hk1 : 1 ≤ (i : ℕ) + 1 := Nat.succ_pos _
    have hk2 : (i : ℕ) + 1 ≤ 2 * r := le_trans (Nat.succ_le_of_lt i.isLt) hU_card
    have htrE : (pA.roots.map (fun z => z ^ (start + ((i : ℕ) + 1)))).sum =
        (pB.roots.map (fun z => z ^ (start + ((i : ℕ) + 1)))).sum := by
      rw [LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow E A,
        LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow E B, htrace _ hk1 hk2]
    have hsumA : (pA.roots.map (fun z => z ^ (start + ((i : ℕ) + 1)))).sum =
        ∑ α ∈ U, (pA.roots.count α : E) * α ^ (start + ((i : ℕ) + 1)) := by
      rw [Finset.sum_multiset_map_count]
      refine (Finset.sum_subset Finset.subset_union_left fun α _ hα => ?_).trans
        (Finset.sum_congr rfl fun α _ => by rw [nsmul_eq_mul])
      have hcnt : pA.roots.count α = 0 := Multiset.count_eq_zero.mpr (by simpa using hα)
      simp [hcnt]
    have hsumB : (pB.roots.map (fun z => z ^ (start + ((i : ℕ) + 1)))).sum =
        ∑ α ∈ U, (pB.roots.count α : E) * α ^ (start + ((i : ℕ) + 1)) := by
      rw [Finset.sum_multiset_map_count]
      refine (Finset.sum_subset Finset.subset_union_right fun α _ hα => ?_).trans
        (Finset.sum_congr rfl fun α _ => by rw [nsmul_eq_mul])
      have hcnt : pB.roots.count α = 0 := Multiset.count_eq_zero.mpr (by simpa using hα)
      simp [hcnt]
    have hdiff : ∑ α ∈ U, ((pA.roots.count α : E) - (pB.roots.count α : E)) *
        α ^ (start + ((i : ℕ) + 1)) = 0 := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← hsumA, ← hsumB, htrE, sub_self]
    rw [← hdiff]
    refine Fintype.sum_equiv e _ (fun α : U =>
      ((pA.roots.count (α : E) : E) - (pB.roots.count (α : E) : E)) *
        (α : E) ^ (start + ((i : ℕ) + 1))) (fun j => ?_) |>.trans ?_
    · dsimp only [v, f]
      rw [mul_assoc, ← pow_add, show start + 1 + (i : ℕ) = start + ((i : ℕ) + 1) by omega]
    · exact Finset.sum_attach U (fun α =>
        ((pA.roots.count α : E) - (pB.roots.count α : E)) * α ^ (start + ((i : ℕ) + 1)))
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hvanish
  have hroots : pA.roots = pB.roots := by
    ext α
    by_cases hα : α ∈ U
    · let j : Fin U.card := e.symm ⟨α, hα⟩
      have hfj : f j = α := by simp [f, j]
      have hvj : v j = 0 := congr_fun hv0 j
      dsimp only [v] at hvj
      rw [hfj] at hvj
      have hα_ne : α ≠ 0 := by
        intro h0
        subst h0
        rcases Finset.mem_union.mp hα with h1 | h2
        · exact h0A (Multiset.mem_toFinset.mp h1)
        · exact h0B (Multiset.mem_toFinset.mp h2)
      have hsub : (pA.roots.count α : E) - (pB.roots.count α : E) = 0 :=
        (mul_eq_zero.mp hvj).resolve_right (pow_ne_zero _ hα_ne)
      have hcast : (pA.roots.count α : E) = (pB.roots.count α : E) := sub_eq_zero.mp hsub
      exact Nat.cast_injective hcast
    · have h1 : α ∉ pA.roots := fun h => hα (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
      have h2 : α ∉ pB.roots := fun h => hα (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
      rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  have hp_eq : pA = pB := by
    rw [(IsAlgClosed.splits pA).eq_prod_roots_of_monic hpA_monic,
      (IsAlgClosed.splits pB).eq_prod_roots_of_monic hpB_monic, hroots]
  exact Polynomial.map_injective (algebraMap K E) (algebraMap K E).injective hp_eq

end MainCharpoly

section Helpers

variable {K : Type u} [Field K]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma monic_eq_of_associated {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : Associated p q) : p = q := by
  obtain ⟨u, rfl⟩ := h
  have hu_lc : (u : K[X]).leadingCoeff = 1 := by
    have hlc := hq.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul] at hlc
    exact hlc
  have hu1 : (u : K[X]) = 1 := Polynomial.Monic.eq_one_of_isUnit hu_lc u.isUnit
  rw [hu1, mul_one]

private lemma isSemisimple_restrict_of_isSemisimple {V : Type*} [AddCommGroup V] [Module K V]
    {A : Module.End K V} (hA : A.IsSemisimple) {S : Submodule K V}
    (hS : S ∈ Module.End.invtSubmodule A) :
    Module.End.IsSemisimple (A.restrict hS) := by
  rw [Module.End.isSemisimple_restrict_iff]
  intro Q hQ hQS
  obtain ⟨R, hR, hcomp⟩ := Module.End.isSemisimple_iff.mp hA Q hQ
  refine ⟨R ⊓ S, inf_le_right, ?_, hcomp.disjoint.mono_right inf_le_left, ?_⟩
  · rw [Module.End.mem_invtSubmodule] at hR hS ⊢
    intro x hx
    exact ⟨hR hx.1, hS hx.2⟩
  · rw [← sup_inf_assoc_of_le R hQS, hcomp.sup_eq_top, top_inf_eq]

private lemma charpoly_eq_mul_of_isCompl {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Module.End K V) {S S' : Submodule K V}
    (hS : S ∈ Module.End.invtSubmodule A) (hS' : S' ∈ Module.End.invtSubmodule A)
    (hcomp : IsCompl S S') :
    A.charpoly = (A.restrict hS).charpoly * (A.restrict hS').charpoly := by
  let e : (S × S') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl S S' hcomp
  have hconj : e.symm.conj A = LinearMap.prodMap (A.restrict hS) (A.restrict hS') := by
    refine LinearMap.ext fun x => ?_
    apply e.injective
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply]
    change A (e x) = e (A.restrict hS x.1, A.restrict hS' x.2)
    simp [e, map_add]
    rfl
  rw [← e.symm.charpoly_conj A, hconj, LinearMap.charpoly_prodMap]

private def cyclicSubmodule {V : Type*} [AddCommGroup V] [Module K V]
    (A : Module.End K V) (v : V) : Submodule K V where
  carrier := {x | ∃ p : K[X], Polynomial.aeval A p v = x}
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by simp [map_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    exact ⟨C c * p, by simp⟩

private lemma cyclicSubmodule_invt {V : Type*} [AddCommGroup V] [Module K V]
    (A : Module.End K V) (v : V) :
    cyclicSubmodule A v ∈ Module.End.invtSubmodule A := by
  rw [Module.End.mem_invtSubmodule]
  rintro _ ⟨p, rfl⟩
  exact ⟨X * p, by simp [map_mul]⟩

private lemma cyclicSubmodule_le_of_mem {V : Type*} [AddCommGroup V] [Module K V]
    {A : Module.End K V} {S : Submodule K V} (hS : S ∈ Module.End.invtSubmodule A)
    {v : V} (hv : v ∈ S) : cyclicSubmodule A v ≤ S := by
  rintro _ ⟨p, rfl⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self]
    refine S.smul_mem c ?_
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hS ih

private lemma mem_cyclicSubmodule_self {V : Type*} [AddCommGroup V] [Module K V]
    (A : Module.End K V) (v : V) : v ∈ cyclicSubmodule A v :=
  ⟨1, by simp⟩

private def annihilatorIdeal {V : Type*} [AddCommGroup V] [Module K V]
    (A : Module.End K V) (v : V) : Ideal K[X] where
  carrier := {p | Polynomial.aeval A p v = 0}
  add_mem' := by
    intro p q hp hq
    change Polynomial.aeval A p v = 0 at hp
    change Polynomial.aeval A q v = 0 at hq
    change Polynomial.aeval A (p + q) v = 0
    rw [map_add, LinearMap.add_apply, hp, hq, add_zero]
  zero_mem' := by change Polynomial.aeval A 0 v = 0; simp
  smul_mem' := by
    intro r p hp
    change Polynomial.aeval A p v = 0 at hp
    change Polynomial.aeval A (r * p) v = 0
    rw [map_mul, mul_apply_eq_comp, hp, map_zero]

private lemma cyclic_basis_and_charpoly {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Module.End K V) {S : Submodule K V}
    (hS : S ∈ Module.End.invtSubmodule A) {v₀ : V} (hv₀ : v₀ ∈ S) (hv₀_ne : v₀ ≠ 0)
    (hcyc : cyclicSubmodule A v₀ = S) {q : K[X]} (hq_monic : q.Monic) (hq_irr : Irreducible q)
    (hann : ∀ p : K[X], Polynomial.aeval A p v₀ = 0 ↔ q ∣ p) :
    (A.restrict hS).charpoly = q ∧
      ∃ b : Module.Basis (Fin q.natDegree) K S,
        ∀ i : Fin q.natDegree, (b i : V) = (A ^ (i : ℕ)) v₀ := by
  have hpow_mem : ∀ k : ℕ, (A ^ k) v₀ ∈ S := fun k => by
    rw [← hcyc]
    exact ⟨X ^ k, by simp⟩
  let vec : Fin q.natDegree → S := fun i => ⟨(A ^ (i : ℕ)) v₀, hpow_mem i⟩
  have hli : LinearIndependent K vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let p : K[X] := ∑ i : Fin q.natDegree, C (c i) * X ^ (i : ℕ)
    have hp_eval : Polynomial.aeval A p v₀ = 0 := by
      have hval : (∑ i : Fin q.natDegree, c i • vec i : S).1 = 0 := by rw [hc]; rfl
      rw [Submodule.coe_sum] at hval
      simpa [p, vec, map_sum, map_mul, Algebra.algebraMap_eq_smul_one] using hval
    have hdvd : q ∣ p := (hann p).mp hp_eval
    have hp0 : p = 0 := by
      by_contra hpne
      have hdeg_lt : p.natDegree < q.natDegree := by
        by_contra hge
        push Not at hge
        have hc0 : p.coeff p.natDegree = 0 := by
          have hne_fn : ∀ j : Fin q.natDegree, p.natDegree ≠ (j : ℕ) := fun j => by omega
          change (∑ i : Fin q.natDegree, C (c i) * X ^ (i : ℕ)).coeff p.natDegree = 0
          rw [coeff_finset_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          simp [hne_fn j]
        exact Polynomial.leadingCoeff_ne_zero.mpr hpne hc0
      have hdeg_le : q.natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvd hpne
      omega
    intro i
    have hcoeff : p.coeff (i : ℕ) = c i := by
      dsimp only [p]
      rw [coeff_finset_sum]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← hcoeff, hp0, Polynomial.coeff_zero]
  have hspan : Submodule.span K (Set.range vec) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_cyc : (x : V) ∈ cyclicSubmodule A v₀ := hcyc.symm ▸ x.2
    obtain ⟨p, hp⟩ := hx_cyc
    let r : K[X] := p %ₘ q
    have hr_eval : Polynomial.aeval A r v₀ = x := by
      have hdiv := Polynomial.modByMonic_add_div p q
      have hq0 : Polynomial.aeval A q v₀ = 0 := (hann q).mpr dvd_rfl
      have hqm : Polynomial.aeval A (q * (p /ₘ q)) v₀ = 0 := by
        rw [mul_comm, map_mul, mul_apply_eq_comp, hq0, map_zero]
      have h1 : Polynomial.aeval A (r + q * (p /ₘ q)) v₀ = Polynomial.aeval A p v₀ := by
        rw [hdiv]
      rw [map_add, LinearMap.add_apply, hqm, add_zero] at h1
      exact h1.trans hp
    have hq_ne_one : q ≠ 1 := fun h1 => hq_irr.not_isUnit (h1 ▸ isUnit_one)
    have hr_deg : ∀ k, q.natDegree ≤ k → r.coeff k = 0 := fun k hk => by
      by_cases hr0 : r = 0
      · simp [hr0]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt p hq_monic hq_ne_one) hk)
    have hr_sum : r = ∑ i : Fin q.natDegree, C (r.coeff i) * X ^ (i : ℕ) := by
      ext k
      rw [coeff_finset_sum]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < q.natDegree
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hjk
          have hne : k ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · push Not at hk
        rw [hr_deg k hk, Finset.sum_eq_zero]
        intro j _
        have hne : k ≠ (j : ℕ) := by omega
        simp [hne]
    have hx_eq : x = ∑ i : Fin q.natDegree, r.coeff i • vec i := by
      apply Subtype.ext
      rw [← hr_eval, Submodule.coe_sum]
      nth_rw 1 [hr_sum]
      simp [vec, map_sum, map_mul, Algebra.algebraMap_eq_smul_one]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Module.Basis (Fin q.natDegree) K S := Module.Basis.mk hli hspan.ge
  have hb_apply : ∀ i : Fin q.natDegree, (b i : V) = (A ^ (i : ℕ)) v₀ := fun i => by
    simp [b, vec]
  have hS_dim : Module.finrank K S = q.natDegree := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have haeval_S : Polynomial.aeval (A.restrict hS) q = 0 := by
    ext ⟨x, hx⟩
    have hx_cyc : x ∈ cyclicSubmodule A v₀ := hcyc.symm ▸ hx
    obtain ⟨p, rfl⟩ := hx_cyc
    have hcomm : ∀ (f : K[X]) (y : S),
        (Polynomial.aeval (A.restrict hS) f y : V) = Polynomial.aeval A f y := by
      intro f y
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          mul_apply_eq_comp, mul_apply_eq_comp,
          LinearMap.smul_apply, LinearMap.smul_apply,
          one_apply_eq_self, one_apply_eq_self, Submodule.coe_smul]
        congr 1
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
          change A ((A.restrict hS ^ k) y : V) = A ((A ^ k) (y : V))
          rw [ih]
    change (Polynomial.aeval (A.restrict hS) q ⟨Polynomial.aeval A p v₀, hx⟩ : V) = 0
    rw [hcomm q ⟨Polynomial.aeval A p v₀, hx⟩]
    change Polynomial.aeval A q (Polynomial.aeval A p v₀) = 0
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
      (hann q).mpr dvd_rfl, map_zero]
  have hmin_dvd_q : minpoly K (A.restrict hS) ∣ q := minpoly.dvd K _ haeval_S
  have hmin_monic : (minpoly K (A.restrict hS)).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hmin_ne_one : minpoly K (A.restrict hS) ≠ 1 := by
    intro h1
    have h0 := minpoly.aeval K (A.restrict hS)
    rw [h1, map_one] at h0
    have h10 := LinearMap.congr_fun h0 ⟨v₀, hv₀⟩
    exact hv₀_ne (congrArg Subtype.val h10)
  have hmin_eq_q : minpoly K (A.restrict hS) = q := by
    rcases hq_irr.dvd_iff.mp hmin_dvd_q with hu | hassoc
    · exact absurd (hmin_monic.eq_one_of_isUnit hu) hmin_ne_one
    · exact monic_eq_of_associated hmin_monic hq_monic hassoc.symm
  have hq_dvd_cp : q ∣ (A.restrict hS).charpoly := hmin_eq_q ▸ LinearMap.minpoly_dvd_charpoly _
  have hcp_eq : (A.restrict hS).charpoly = q := by
    have hcp_monic : (A.restrict hS).charpoly.Monic := (A.restrict hS).charpoly_monic
    have hcp_deg : (A.restrict hS).charpoly.natDegree = q.natDegree := by
      rw [LinearMap.charpoly_natDegree, hS_dim]
    obtain ⟨u, hu⟩ := hq_dvd_cp
    have hu_ne : u ≠ 0 := fun h0 => hcp_monic.ne_zero (by rw [hu, h0, mul_zero])
    have hu_deg : u.natDegree = 0 := by
      have hdeg := Polynomial.natDegree_mul hq_monic.ne_zero hu_ne
      rw [hu, hdeg] at hcp_deg
      omega
    have hu_monic : u.Monic := by
      have hlc : (q * u).leadingCoeff = 1 := hu ▸ hcp_monic.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul] at hlc
      exact hlc
    have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_monic hu_deg
    rw [hu, hu1, mul_one]
  exact ⟨hcp_eq, b, hb_apply⟩

private lemma exists_minimal_cyclic {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Module.End K V) (hpos : 0 < Module.finrank K V) :
    ∃ (S : Submodule K V) (hS : S ∈ Module.End.invtSubmodule A) (v₀ : V) (q : K[X]),
      v₀ ∈ S ∧ v₀ ≠ 0 ∧ cyclicSubmodule A v₀ = S ∧ q.Monic ∧ Irreducible q ∧
      (∀ p : K[X], Polynomial.aeval A p v₀ = 0 ↔ q ∣ p) ∧ (A.restrict hS).charpoly = q := by
  classical
  let P : ℕ → Prop := fun d =>
    ∃ T : Submodule K V, T ∈ Module.End.invtSubmodule A ∧ T ≠ ⊥ ∧ Module.finrank K T = d
  have hP_ex : ∃ d, P d := ⟨Module.finrank K (⊤ : Submodule K V), ⊤,
    by rw [Module.End.mem_invtSubmodule]; intro _ _; trivial,
    fun hbot => by
      have h0 : Module.finrank K (⊤ : Submodule K V) = 0 := by rw [hbot]; exact finrank_bot K V
      rw [finrank_top] at h0
      omega,
    rfl⟩
  obtain ⟨S, hS, hS_ne, hS_dim⟩ := Nat.find_spec hP_ex
  have hmin : ∀ T ∈ Module.End.invtSubmodule A, T ≤ S → T ≠ ⊥ → T = S := by
    intro T hT hTS hTne
    have hle : Module.finrank K S ≤ Module.finrank K T := by
      rw [hS_dim]
      exact Nat.find_min' hP_ex ⟨T, hT, hTne, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hTS hle
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
  have hcyc : cyclicSubmodule A v₀ = S :=
    hmin _ (cyclicSubmodule_invt A v₀) (cyclicSubmodule_le_of_mem hS hv₀) fun hbot =>
      hv₀_ne ((Submodule.mem_bot K).mp (hbot ▸ mem_cyclicSubmodule_self A v₀))
  let I : Ideal K[X] := annihilatorIdeal A v₀
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have hcp_mem : A.charpoly ∈ I := by
      change Polynomial.aeval A A.charpoly v₀ = 0
      rw [LinearMap.aeval_self_charpoly A, LinearMap.zero_apply]
    rw [hbot, Ideal.mem_bot] at hcp_mem
    exact A.charpoly_monic.ne_zero hcp_mem
  let g : K[X] := Submodule.IsPrincipal.generator I
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hI_ne
    rw [← Submodule.IsPrincipal.span_singleton_generator I]
    change Ideal.span {g} = ⊥
    rw [h0, Ideal.span_singleton_zero]
  let q : K[X] := g * C g.leadingCoeff⁻¹
  have hq_monic : q.Monic := Polynomial.monic_mul_leadingCoeff_inv hg_ne
  have hann : ∀ p : K[X], Polynomial.aeval A p v₀ = 0 ↔ q ∣ p := by
    intro p
    change p ∈ I ↔ q ∣ p
    rw [← Submodule.IsPrincipal.span_singleton_generator I, Ideal.mem_span_singleton]
    change g ∣ p ↔ q ∣ p
    exact ⟨fun ⟨c, hc⟩ => ⟨c * C g.leadingCoeff, by
      dsimp only [q]
      calc p = g * c := hc
        _ = g * c * C (g.leadingCoeff⁻¹ * g.leadingCoeff) := by
          rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg_ne), C_1, mul_one]
        _ = g * C g.leadingCoeff⁻¹ * (c * C g.leadingCoeff) := by rw [C_mul]; ring⟩,
      fun ⟨c, hc⟩ => ⟨C g.leadingCoeff⁻¹ * c, by rw [hc]; dsimp only [q]; ring⟩⟩
  have hq_not_unit : ¬ IsUnit q := by
    intro hu
    have hq1 : q = 1 := hq_monic.eq_one_of_isUnit hu
    have hv0 : Polynomial.aeval A 1 v₀ = 0 := (hann 1).mpr (hq1 ▸ dvd_rfl)
    rw [map_one, one_apply_eq_self] at hv0
    exact hv₀_ne hv0
  have hq_irr : Irreducible q := by
    refine ⟨hq_not_unit, fun q₁ q₂ hqeq => ?_⟩
    by_contra hneither
    push Not at hneither
    obtain ⟨hq₁_nu, hq₂_nu⟩ := hneither
    have hq₁_ne : q₁ ≠ 0 := fun h0 => hq_monic.ne_zero (by rw [hqeq, h0, zero_mul])
    have hq₂_ne : q₂ ≠ 0 := fun h0 => hq_monic.ne_zero (by rw [hqeq, h0, mul_zero])
    have hq₁_deg : 0 < q₁.natDegree := Nat.pos_of_ne_zero fun hd =>
      hq₁_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hq₁_ne, hd]; rfl))
    have hq₂_lt : q₂.natDegree < q.natDegree := by
      rw [hqeq, Polynomial.natDegree_mul hq₁_ne hq₂_ne]
      omega
    have hw_ne : Polynomial.aeval A q₂ v₀ ≠ 0 := by
      intro hw0
      have hdvd : q ∣ q₂ := (hann q₂).mp hw0
      have hle := Polynomial.natDegree_le_of_dvd hdvd hq₂_ne
      omega
    have hw_mem : Polynomial.aeval A q₂ v₀ ∈ S := by
      rw [← hcyc]; exact ⟨q₂, rfl⟩
    have hTw : cyclicSubmodule A (Polynomial.aeval A q₂ v₀) = S :=
      hmin _ (cyclicSubmodule_invt A _) (cyclicSubmodule_le_of_mem hS hw_mem) fun hbot =>
        hw_ne ((Submodule.mem_bot K).mp (hbot ▸ mem_cyclicSubmodule_self A _))
    have hv₀_in : v₀ ∈ cyclicSubmodule A (Polynomial.aeval A q₂ v₀) := hTw.symm ▸ hv₀
    obtain ⟨r, hr⟩ := hv₀_in
    have h1_ann : Polynomial.aeval A (1 - r * q₂) v₀ = 0 := by
      rw [map_sub, map_one, map_mul, LinearMap.sub_apply, one_apply_eq_self,
        mul_apply_eq_comp, hr, sub_self]
    have hq_dvd : q ∣ 1 - r * q₂ := (hann _).mp h1_ann
    have hq₂_dvd : q₂ ∣ 1 - r * q₂ := dvd_trans ⟨q₁, by rw [hqeq, mul_comm]⟩ hq_dvd
    have hq₂_dvd_1 : q₂ ∣ 1 := by
      have h := dvd_add hq₂_dvd (dvd_mul_left q₂ r)
      simpa only [sub_add_cancel] using h
    exact hq₂_nu (isUnit_of_dvd_one hq₂_dvd_1)
  have hcp := (cyclic_basis_and_charpoly A hS hv₀ hv₀_ne hcyc hq_monic hq_irr hann).1
  exact ⟨S, hS, v₀, q, hv₀, hv₀_ne, hcyc, hq_monic, hq_irr, hann, hcp⟩

private lemma exists_cyclic_of_dvd_charpoly {q : K[X]} (hq_monic : q.Monic)
    (hq_irr : Irreducible q) :
    ∀ n : ℕ, ∀ {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (B : Module.End K W), B.IsSemisimple → Module.finrank K W = n → q ∣ B.charpoly →
      ∃ (T : Submodule K W) (hT : T ∈ Module.End.invtSubmodule B) (w₀ : W),
        w₀ ∈ T ∧ w₀ ≠ 0 ∧ cyclicSubmodule B w₀ = T ∧
        (∀ p : K[X], Polynomial.aeval B p w₀ = 0 ↔ q ∣ p) ∧ (B.restrict hT).charpoly = q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ _ B hB hn hdvd
    have hpos : 0 < Module.finrank K W := by
      have hq_deg : 0 < q.natDegree := Nat.pos_of_ne_zero fun hd =>
        hq_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hq_monic hd ▸ isUnit_one)
      have hle := Polynomial.natDegree_le_of_dvd hdvd B.charpoly_monic.ne_zero
      rw [LinearMap.charpoly_natDegree] at hle
      omega
    obtain ⟨T₁, hT₁, w₁, q₁, hw₁, hw₁_ne, hcyc₁, hq₁_monic, hq₁_irr, hann₁, hcp₁⟩ :=
      exists_minimal_cyclic B hpos
    obtain ⟨T₁', hT₁', hcomp⟩ := Module.End.isSemisimple_iff.mp hB T₁ hT₁
    have hsplit : B.charpoly = q₁ * (B.restrict hT₁').charpoly := by
      rw [charpoly_eq_mul_of_isCompl B hT₁ hT₁' hcomp, hcp₁]
    rw [hsplit] at hdvd
    rcases hq_irr.prime.dvd_or_dvd hdvd with hd1 | hd2
    · have hqq₁ : q = q₁ := by
        rcases hq₁_irr.dvd_iff.mp hd1 with hu | hassoc
        · exact absurd hu hq_irr.not_isUnit
        · exact monic_eq_of_associated hq_monic hq₁_monic hassoc.symm
      subst hqq₁
      exact ⟨T₁, hT₁, w₁, hw₁, hw₁_ne, hcyc₁, hann₁, hcp₁⟩
    · have hT₁_pos : 0 < Module.finrank K T₁ := by
        rw [← LinearMap.charpoly_natDegree (f := B.restrict hT₁), hcp₁]
        exact Nat.pos_of_ne_zero fun hd =>
          hq₁_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hq₁_monic hd ▸ isUnit_one)
      have hdim_sum : Module.finrank K T₁ + Module.finrank K T₁' = Module.finrank K W := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq T₁ T₁'
        rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
        exact h.symm
      have hlt : Module.finrank K T₁' < n := by omega
      have hB' : Module.End.IsSemisimple (B.restrict hT₁') :=
        isSemisimple_restrict_of_isSemisimple hB hT₁'
      obtain ⟨T₂, hT₂, ⟨w₀, hw₀_in⟩, hw₀_T₂, hw₀_ne', hcyc₂, hann₂, _⟩ :=
        ih (Module.finrank K T₁') hlt (B.restrict hT₁') hB' rfl hd2
      let T : Submodule K W := T₂.map T₁'.subtype
      have hT : T ∈ Module.End.invtSubmodule B := by
        rw [Module.End.mem_invtSubmodule]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨B.restrict hT₁' x, hT₂ hx, rfl⟩
      have hw₀_T : w₀ ∈ T := ⟨⟨w₀, hw₀_in⟩, hw₀_T₂, rfl⟩
      have hw₀_ne : w₀ ≠ 0 := fun h0 => hw₀_ne' (Subtype.ext h0)
      have haeval_sub : ∀ (p : K[X]) (y : T₁'),
          (Polynomial.aeval (B.restrict hT₁') p y : W) = Polynomial.aeval B p y := by
        intro p y
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | monomial k c =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
            Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            mul_apply_eq_comp, mul_apply_eq_comp,
            LinearMap.smul_apply, LinearMap.smul_apply,
            one_apply_eq_self, one_apply_eq_self, Submodule.coe_smul]
          congr 1
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change B ((B.restrict hT₁' ^ k) y : W) = B ((B ^ k) (y : W))
            rw [ihk]
      have hcyc_T : cyclicSubmodule B w₀ = T := by
        ext x
        constructor
        · rintro ⟨p, rfl⟩
          have hp_in : Polynomial.aeval (B.restrict hT₁') p ⟨w₀, hw₀_in⟩ ∈ T₂ := by
            rw [← hcyc₂]; exact ⟨p, rfl⟩
          exact ⟨Polynomial.aeval (B.restrict hT₁') p ⟨w₀, hw₀_in⟩, hp_in,
            haeval_sub p ⟨w₀, hw₀_in⟩⟩
        · rintro ⟨y, hy, rfl⟩
          have hy' : y ∈ cyclicSubmodule (B.restrict hT₁') ⟨w₀, hw₀_in⟩ := hcyc₂.symm ▸ hy
          obtain ⟨p, hp⟩ := hy'
          exact ⟨p, by rw [← haeval_sub p ⟨w₀, hw₀_in⟩, hp]; rfl⟩
      have hann_T : ∀ p : K[X], Polynomial.aeval B p w₀ = 0 ↔ q ∣ p := fun p => by
        rw [← hann₂ p]
        constructor
        · intro h0; exact Subtype.ext (by rw [haeval_sub p ⟨w₀, hw₀_in⟩]; exact h0)
        · intro h0; rw [← haeval_sub p ⟨w₀, hw₀_in⟩, h0]; rfl
      have hcp_T := (cyclic_basis_and_charpoly B hT hw₀_T hw₀_ne hcyc_T hq_monic hq_irr hann_T).1
      exact ⟨T, hT, w₀, hw₀_T, hw₀_ne, hcyc_T, hann_T, hcp_T⟩

private lemma exists_linearEquiv_of_semisimple_charpoly :
    ∀ n : ℕ, ∀ {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (A : Module.End K V) (B : Module.End K W),
      A.IsSemisimple → B.IsSemisimple → Module.finrank K V = n → A.charpoly = B.charpoly →
      ∃ e : V ≃ₗ[K] W, e.conj A = B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ W _ _ _ A B hA hB hn hcp
    have hW_dim : Module.finrank K W = n := by
      rw [← LinearMap.charpoly_natDegree (f := B), ← hcp,
        LinearMap.charpoly_natDegree (f := A), hn]
    cases n with
    | zero =>
      have : Subsingleton V := Module.finrank_zero_iff.mp hn
      have : Subsingleton W := Module.finrank_zero_iff.mp hW_dim
      let e0 : V ≃ₗ[K] W :=
        { toFun := fun _ => 0
          map_add' := fun _ _ => (add_zero 0).symm
          map_smul' := fun _ _ => (smul_zero _).symm
          invFun := fun _ => 0
          left_inv := fun x => Subsingleton.elim _ x
          right_inv := fun y => Subsingleton.elim _ y }
      exact ⟨e0, Subsingleton.elim _ _⟩
    | succ m =>
      have hpos : 0 < Module.finrank K V := by omega
      obtain ⟨S, hS, v₀, q, hv₀, hv₀_ne, hcycA, hq_monic, hq_irr, hannA, hcpA⟩ :=
        exists_minimal_cyclic A hpos
      obtain ⟨S', hS', hcompA⟩ := Module.End.isSemisimple_iff.mp hA S hS
      have hsplitA : A.charpoly = q * (A.restrict hS').charpoly := by
        rw [charpoly_eq_mul_of_isCompl A hS hS' hcompA, hcpA]
      have hq_dvd_B : q ∣ B.charpoly := ⟨(A.restrict hS').charpoly, hcp ▸ hsplitA⟩
      obtain ⟨T, hT, w₀, hw₀, hw₀_ne, hcycB, hannB, hcpB⟩ :=
        exists_cyclic_of_dvd_charpoly hq_monic hq_irr (m + 1) B hB hW_dim hq_dvd_B
      obtain ⟨T', hT', hcompB⟩ := Module.End.isSemisimple_iff.mp hB T hT
      have hsplitB : B.charpoly = q * (B.restrict hT').charpoly := by
        rw [charpoly_eq_mul_of_isCompl B hT hT' hcompB, hcpB]
      have hcp' : (A.restrict hS').charpoly = (B.restrict hT').charpoly :=
        mul_left_cancel₀ hq_monic.ne_zero (by rw [← hsplitA, ← hsplitB, hcp])
      have hS_pos : 0 < Module.finrank K S := by
        rw [← LinearMap.charpoly_natDegree (f := A.restrict hS), hcpA]
        exact Nat.pos_of_ne_zero fun hd =>
          hq_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hq_monic hd ▸ isUnit_one)
      have hdim_sum : Module.finrank K S + Module.finrank K S' = Module.finrank K V := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq S S'
        rw [hcompA.sup_eq_top, hcompA.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
        exact h.symm
      have hlt : Module.finrank K S' < m + 1 := by omega
      obtain ⟨e', he'⟩ := ih (Module.finrank K S') hlt (A.restrict hS') (B.restrict hT')
        (isSemisimple_restrict_of_isSemisimple hA hS')
        (isSemisimple_restrict_of_isSemisimple hB hT') rfl hcp'
      obtain ⟨_, bS, hbS⟩ :=
        cyclic_basis_and_charpoly A hS hv₀ hv₀_ne hcycA hq_monic hq_irr hannA
      obtain ⟨_, bT, hbT⟩ :=
        cyclic_basis_and_charpoly B hT hw₀ hw₀_ne hcycB hq_monic hq_irr hannB
      let eS : S ≃ₗ[K] T := bS.equiv bT (Equiv.refl (Fin q.natDegree))
      have heS_intertwine : ∀ x : S, eS (A.restrict hS x) = B.restrict hT (eS x) := by
        intro x
        have hmap : eS.toLinearMap ∘ₗ A.restrict hS = B.restrict hT ∘ₗ eS.toLinearMap := by
          apply bS.ext
          intro i
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          have hbe : eS (bS i) = bT i := by simp [eS]
          rw [hbe]
          by_cases hi : (i : ℕ) + 1 < q.natDegree
          · let j : Fin q.natDegree := ⟨(i : ℕ) + 1, hi⟩
            have hA_step : A.restrict hS (bS i) = bS j := by
              apply Subtype.ext
              change A (bS i : V) = (bS j : V)
              rw [hbS i, hbS j, pow_succ', mul_apply_eq_comp]
            have hB_step : B.restrict hT (bT i) = bT j := by
              apply Subtype.ext
              change B (bT i : W) = (bT j : W)
              rw [hbT i, hbT j, pow_succ', mul_apply_eq_comp]
            rw [hA_step, hB_step]
            simp [eS]
          · have hid : (i : ℕ) + 1 = q.natDegree := by omega
            have hq_exp : X ^ q.natDegree =
                q - ∑ j : Fin q.natDegree, C (q.coeff j) * X ^ (j : ℕ) := by
              have hsum := Polynomial.as_sum_range_C_mul_X_pow q
              rw [Finset.sum_range_succ, hq_monic.coeff_natDegree, C_1, one_mul,
                ← Fin.sum_univ_eq_sum_range] at hsum
              exact eq_sub_of_add_eq' hsum.symm
            have hA_top : A.restrict hS (bS i) = -∑ j : Fin q.natDegree, q.coeff j • bS j := by
              apply Subtype.ext
              change A (bS i : V) = (-∑ j : Fin q.natDegree, q.coeff j • bS j : S).1
              rw [hbS i, ← mul_apply_eq_comp, ← pow_succ', hid]
              have hq0 : Polynomial.aeval A q v₀ = 0 := (hannA q).mpr dvd_rfl
              have hpow : (A ^ q.natDegree) v₀ =
                  Polynomial.aeval A ((X : K[X]) ^ q.natDegree) v₀ := by simp
              rw [hpow, hq_exp, map_sub, LinearMap.sub_apply, hq0, zero_sub,
                Submodule.coe_neg, Submodule.coe_sum]
              congr 1
              simp [map_sum, map_mul, Algebra.algebraMap_eq_smul_one, hbS]
            have hB_top : B.restrict hT (bT i) = -∑ j : Fin q.natDegree, q.coeff j • bT j := by
              apply Subtype.ext
              change B (bT i : W) = (-∑ j : Fin q.natDegree, q.coeff j • bT j : T).1
              rw [hbT i, ← mul_apply_eq_comp, ← pow_succ', hid]
              have hq0 : Polynomial.aeval B q w₀ = 0 := (hannB q).mpr dvd_rfl
              have hpow : (B ^ q.natDegree) w₀ =
                  Polynomial.aeval B ((X : K[X]) ^ q.natDegree) w₀ := by simp
              rw [hpow, hq_exp, map_sub, LinearMap.sub_apply, hq0, zero_sub,
                Submodule.coe_neg, Submodule.coe_sum]
              congr 1
              simp [map_sum, map_mul, Algebra.algebraMap_eq_smul_one, hbT]
            rw [hA_top, hB_top, map_neg, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul]
            simp [eS]
        exact LinearMap.congr_fun hmap x
      let eV : (S × S') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl S S' hcompA
      let eW : (T × T') ≃ₗ[K] W := Submodule.prodEquivOfIsCompl T T' hcompB
      let e : V ≃ₗ[K] W := eV.symm.trans ((eS.prodCongr e').trans eW)
      refine ⟨e, ?_⟩
      ext y
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := eV.surjective (e.symm y)
      have hy : y = e (eV (x₁, x₂)) := by rw [hx, LinearEquiv.apply_symm_apply]
      rw [hy]
      have he'_inter : e' (A.restrict hS' x₂) = B.restrict hT' (e' x₂) := by
        have h := LinearMap.congr_fun he' (e' x₂)
        simpa [LinearEquiv.conj_apply] using h
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      have hA_eV : eV.symm (A (eV (x₁, x₂))) = (A.restrict hS x₁, A.restrict hS' x₂) := by
        apply eV.injective
        rw [LinearEquiv.apply_symm_apply]
        simp [eV, map_add]
        rfl
      dsimp only [e]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply]
      rw [hA_eV, heS_intertwine x₁, he'_inter]
      simp [eW, map_add]
      rfl

end Helpers

section MainConjugacy

variable {K : Type u} [Field K] [CharZero K]
  {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {W : Type w} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **Deligne, Lemma 2.9**, in terms of linear conjugacy: two invertible
semisimple endomorphisms on spaces of dimensions at most `r` are linearly
conjugate exactly when their traces agree on any `2 * r` consecutive positive
powers. Over a general characteristic-zero field, semisimplicity is understood
as semisimplicity of the induced `K[X]`-module, as in Mathlib. -/
public theorem trace_powers_iff_linear_conjugate
    (A : Module.End K V) (B : Module.End K W) (r start : ℕ)
    (hV : Module.finrank K V ≤ r) (hW : Module.finrank K W ≤ r)
    (hA : IsUnit A) (hB : IsUnit B)
    (hsemisimpleA : A.IsSemisimple) (hsemisimpleB : B.IsSemisimple) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 * r →
      LinearMap.trace K V (A ^ (start + k)) =
        LinearMap.trace K W (B ^ (start + k))) ↔
      ∃ e : V ≃ₗ[K] W, e.conj A = B := by
  constructor
  · intro htrace
    have hcp := charpoly_eq_of_trace_powers A B r start hV hW hA hB htrace
    exact exists_linearEquiv_of_semisimple_charpoly (Module.finrank K V) A B
      hsemisimpleA hsemisimpleB rfl hcp
  · rintro ⟨e, rfl⟩ k _ _
    have hpow : ∀ m : ℕ, e.conj (A ^ m) = (e.conj A) ^ m := by
      intro m
      induction m with
      | zero =>
        ext x
        simp [LinearEquiv.conj_apply]
      | succ m ih =>
        ext x
        rw [pow_succ', pow_succ', mul_apply_eq_comp, ← ih]
        simp [LinearEquiv.conj_apply]
    rw [← hpow (start + k), LinearMap.trace_conj']

end MainConjugacy

end MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted
