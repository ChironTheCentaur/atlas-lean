/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Myhill
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Myhill's isomorphism theorem: the back-and-forth direction

This file proves the hard direction of Myhill's isomorphism theorem (Soare, *Recursively
Enumerable Sets and Degrees*, Ch. I, Theorem 7.1; Rogers, *Theory of Recursive Functions and
Effective Computability*, §7.6): any two 1-equivalent predicates `P, Q : ℕ → Prop` are recursively
isomorphic.

Given computable injective reductions `f : P ≤₁ Q` and `g : Q ≤₁ P`, we build a computable
sequence of finite partial bijections `stage f g k : List (ℕ × ℕ)` extending by a bounded
chain-chasing step (`chase`) at each stage `k`, adding both `k` to the domain and `k` to the
codomain. Because the chain terminates within at most `L.length` steps, the construction uses only
bounded iteration (`Computable.nat_rec`) and requires no unbounded search.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability

namespace MyhillBackAndForth

/-- Look up the image of `a` in an association list of pairs. -/
def lookupFst (L : List (ℕ × ℕ)) (a : ℕ) : Option ℕ :=
  L.foldr (fun p acc ↦ cond (decide (p.1 = a)) (some p.2) acc) none

/-- Look up the preimage of `b` in an association list of pairs. -/
def lookupSnd (L : List (ℕ × ℕ)) (b : ℕ) : Option ℕ :=
  L.foldr (fun p acc ↦ cond (decide (p.2 = b)) (some p.1) acc) none

private lemma primrec_lookupFst : Primrec₂ lookupFst := by
  have hstep : Primrec₂ (fun (q : List (ℕ × ℕ) × ℕ) (r : (ℕ × ℕ) × Option ℕ) ↦
      cond (decide (r.1.1 = q.2)) (some r.1.2) r.2) :=
    (Primrec.cond
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.fst (Primrec.const (none : Option ℕ)) hstep

private lemma primrec_lookupSnd : Primrec₂ lookupSnd := by
  have hstep : Primrec₂ (fun (q : List (ℕ × ℕ) × ℕ) (r : (ℕ × ℕ) × Option ℕ) ↦
      cond (decide (r.1.2 = q.2)) (some r.1.1) r.2) :=
    (Primrec.cond
      (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.fst (Primrec.const (none : Option ℕ)) hstep

private lemma lookupFst_eq_some_mem {L : List (ℕ × ℕ)} {a b : ℕ}
    (h : lookupFst L a = some b) : (a, b) ∈ L := by
  induction L with
  | nil => simp [lookupFst] at h
  | cons p L ih =>
    simp only [lookupFst, List.foldr_cons] at h
    by_cases hp : p.1 = a
    · simp only [hp, decide_true, Bool.cond_true, Option.some.injEq] at h
      subst hp; subst h
      exact List.mem_cons_self
    · simp only [hp, decide_false, Bool.cond_false] at h
      exact List.mem_cons_of_mem p (ih h)

private lemma lookupFst_eq_none_iff {L : List (ℕ × ℕ)} {a : ℕ} :
    lookupFst L a = none ↔ a ∉ L.map Prod.fst := by
  induction L with
  | nil => simp [lookupFst]
  | cons p L ih =>
    simp only [lookupFst, List.foldr_cons, List.map_cons, List.mem_cons, not_or]
    by_cases hp : p.1 = a
    · simp [hp]
    · simp only [hp, decide_false, Bool.cond_false, Ne.symm hp, not_false_eq_true, true_and]
      exact ih

private lemma lookupSnd_eq_some_mem {L : List (ℕ × ℕ)} {a b : ℕ}
    (h : lookupSnd L b = some a) : (a, b) ∈ L := by
  induction L with
  | nil => simp [lookupSnd] at h
  | cons p L ih =>
    simp only [lookupSnd, List.foldr_cons] at h
    by_cases hp : p.2 = b
    · simp only [hp, decide_true, Bool.cond_true, Option.some.injEq] at h
      subst hp; subst h
      exact List.mem_cons_self
    · simp only [hp, decide_false, Bool.cond_false] at h
      exact List.mem_cons_of_mem p (ih h)

private lemma lookupSnd_eq_none_iff {L : List (ℕ × ℕ)} {b : ℕ} :
    lookupSnd L b = none ↔ b ∉ L.map Prod.snd := by
  induction L with
  | nil => simp [lookupSnd]
  | cons p L ih =>
    simp only [lookupSnd, List.foldr_cons, List.map_cons, List.mem_cons, not_or]
    by_cases hp : p.2 = b
    · simp [hp]
    · simp only [hp, decide_false, Bool.cond_false, Ne.symm hp, not_false_eq_true, true_and]
      exact ih

private structure Valid (P Q : ℕ → Prop) (L : List (ℕ × ℕ)) : Prop where
  nodup_fst : (L.map Prod.fst).Nodup
  nodup_snd : (L.map Prod.snd).Nodup
  iff_mem : ∀ p ∈ L, P p.1 ↔ Q p.2

private lemma Valid.eq_snd_of_mem {P Q : ℕ → Prop} {L : List (ℕ × ℕ)} (hV : Valid P Q L)
    {a b₁ b₂ : ℕ} (h1 : (a, b₁) ∈ L) (h2 : (a, b₂) ∈ L) : b₁ = b₂ := by
  induction L with
  | nil => cases h1
  | cons p L ih =>
    have hfst : p.1 ∉ L.map Prod.fst ∧ (L.map Prod.fst).Nodup := by
      have h := hV.nodup_fst
      rw [List.map_cons, List.nodup_cons] at h
      exact h
    have hsnd : p.2 ∉ L.map Prod.snd ∧ (L.map Prod.snd).Nodup := by
      have h := hV.nodup_snd
      rw [List.map_cons, List.nodup_cons] at h
      exact h
    have hV' : Valid P Q L :=
      ⟨hfst.2, hsnd.2, fun q hq ↦ hV.iff_mem q (List.mem_cons_of_mem p hq)⟩
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with heq | h2'
    · exact (Prod.mk.inj heq).2.symm
    · exfalso; exact hfst.1 (List.mem_map.mpr ⟨(a, b₂), h2', rfl⟩)
    · exfalso
      have ha : p.1 = a := congrArg Prod.fst heq.symm
      exact hfst.1 (ha ▸ List.mem_map.mpr ⟨(a, b₁), h1', rfl⟩)
    · exact ih hV' h1' h2'

private lemma Valid.eq_fst_of_mem {P Q : ℕ → Prop} {L : List (ℕ × ℕ)} (hV : Valid P Q L)
    {a₁ a₂ b : ℕ} (h1 : (a₁, b) ∈ L) (h2 : (a₂, b) ∈ L) : a₁ = a₂ := by
  induction L with
  | nil => cases h1
  | cons p L ih =>
    have hfst : p.1 ∉ L.map Prod.fst ∧ (L.map Prod.fst).Nodup := by
      have h := hV.nodup_fst
      rw [List.map_cons, List.nodup_cons] at h
      exact h
    have hsnd : p.2 ∉ L.map Prod.snd ∧ (L.map Prod.snd).Nodup := by
      have h := hV.nodup_snd
      rw [List.map_cons, List.nodup_cons] at h
      exact h
    have hV' : Valid P Q L :=
      ⟨hfst.2, hsnd.2, fun q hq ↦ hV.iff_mem q (List.mem_cons_of_mem p hq)⟩
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with heq | h2'
    · exact (Prod.mk.inj heq).1.symm
    · exfalso; exact hsnd.1 (List.mem_map.mpr ⟨(a₂, b), h2', rfl⟩)
    · exfalso
      have hb : p.2 = b := congrArg Prod.snd heq.symm
      exact hsnd.1 (hb ▸ List.mem_map.mpr ⟨(a₁, b), h1', rfl⟩)
    · exact ih hV' h1' h2'

private lemma Valid.swap {P Q : ℕ → Prop} {L : List (ℕ × ℕ)} (hV : Valid P Q L) :
    Valid Q P (L.map Prod.swap) where
  nodup_fst := by
    have h : (L.map Prod.swap).map Prod.fst = L.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [h]; exact hV.nodup_snd
  nodup_snd := by
    have h : (L.map Prod.swap).map Prod.snd = L.map Prod.fst := by
      rw [List.map_map]; rfl
    rw [h]; exact hV.nodup_fst
  iff_mem := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact (hV.iff_mem p hp).symm

private lemma Valid.cons {P Q : ℕ → Prop} {L : List (ℕ × ℕ)} (hV : Valid P Q L)
    {a b : ℕ} (ha : a ∉ L.map Prod.fst) (hb : b ∉ L.map Prod.snd) (hiff : P a ↔ Q b) :
    Valid P Q ((a, b) :: L) where
  nodup_fst := by rw [List.map_cons, List.nodup_cons]; exact ⟨ha, hV.nodup_fst⟩
  nodup_snd := by rw [List.map_cons, List.nodup_cons]; exact ⟨hb, hV.nodup_snd⟩
  iff_mem := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hiff
    · exact hV.iff_mem p hp'

/-- One step of the back-and-forth chain chase: if `f x` already occurs as a second coordinate in
`L`, follow its preimage back to the first coordinate; otherwise fix `x`. -/
def chaseStep (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  (lookupSnd L (f x)).getD x

/-- Bounded chain chase of length `L.length` producing a fresh image of `a` under `f`. -/
def chase (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  f ((chaseStep f L)^[L.length] a)

private lemma computable_chaseStep {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (chaseStep f) := by
  have h1 : Computable (fun q : List (ℕ × ℕ) × ℕ ↦ lookupSnd q.1 (f q.2)) :=
    Computable₂.comp primrec_lookupSnd.to_comp Computable.fst (hf.comp Computable.snd)
  exact Computable.option_getD h1 Computable.snd

private lemma computable_chase {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (chase f) := by
  have hstep : Computable₂ (fun (q : List (ℕ × ℕ) × ℕ) (r : ℕ × ℕ) ↦
      chaseStep f q.1 r.2) :=
    (Computable₂.comp (computable_chaseStep hf)
      (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂
  have hrec : Computable (fun q : List (ℕ × ℕ) × ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) q.2 (fun _ x ↦ chaseStep f q.1 x) q.1.length) :=
    Computable.nat_rec (Primrec.list_length.to_comp.comp Computable.fst) Computable.snd hstep
  have hiter : ∀ (L : List (ℕ × ℕ)) (a k : ℕ),
      Nat.rec (motive := fun _ ↦ ℕ) a (fun _ x ↦ chaseStep f L x) k = (chaseStep f L)^[k] a := by
    intro L a k
    induction k with
    | zero => rfl
    | succ k ih =>
      change chaseStep f L (Nat.rec (motive := fun _ ↦ ℕ) a (fun _ x ↦ chaseStep f L x) k) =
        (chaseStep f L)^[k + 1] a
      rw [ih, Function.iterate_succ_apply']
  exact (hf.comp hrec).of_eq fun q ↦ by simp [chase, hiter]

private lemma chase_iff {P Q : ℕ → Prop} {f : ℕ → ℕ} {L : List (ℕ × ℕ)}
    (hf : ∀ x, P x ↔ Q (f x)) (hL : ∀ p ∈ L, P p.1 ↔ Q p.2) (a : ℕ) :
    P a ↔ Q (chase f L a) := by
  have hstep : ∀ x, P x ↔ P (chaseStep f L x) := by
    intro x
    unfold chaseStep
    cases h : lookupSnd L (f x) with
    | none => rfl
    | some x' =>
      have hmem : (x', f x) ∈ L := lookupSnd_eq_some_mem h
      exact (hf x).trans (hL (x', f x) hmem).symm
  have hiter : ∀ k, P a ↔ P ((chaseStep f L)^[k] a) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _)
  exact (hiter L.length).trans (hf _)

private lemma chase_not_mem_snd {P Q : ℕ → Prop} {f : ℕ → ℕ} {L : List (ℕ × ℕ)}
    (hf_inj : Function.Injective f) (hV : Valid P Q L) {a : ℕ}
    (ha : a ∉ L.map Prod.fst) : chase f L a ∉ L.map Prod.snd := by
  intro hmem
  let seq : ℕ → ℕ := fun k ↦ (chaseStep f L)^[k] a
  have hseq_succ : ∀ k, seq (k + 1) = chaseStep f L (seq k) := fun k ↦
    Function.iterate_succ_apply' (chaseStep f L) k a
  have hfix : ∀ k, lookupSnd L (f (seq k)) = none → ∀ m, seq (k + m) = seq k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, hseq_succ, ih]
      simp [chaseStep, hk]
  have hsome : ∀ k ≤ L.length, (seq (k + 1), f (seq k)) ∈ L := by
    intro k hk
    cases h : lookupSnd L (f (seq k)) with
    | none =>
      exfalso
      have heq : seq L.length = seq k := by
        have := hfix k h (L.length - k)
        rwa [Nat.add_sub_of_le hk] at this
      have hnone : f (seq L.length) ∉ L.map Prod.snd :=
        lookupSnd_eq_none_iff.mp (heq ▸ h)
      exact hnone hmem
    | some x' =>
      have hx' : seq (k + 1) = x' := by
        rw [hseq_succ]; simp [chaseStep, h]
      rw [hx']
      exact lookupSnd_eq_some_mem h
  -- The `L.length + 1` elements `seq 1, ..., seq (L.length + 1)` all lie in `L.map Prod.fst`.
  let S : Finset ℕ := (L.map Prod.fst).toFinset
  have hcard : Fintype.card S < Fintype.card (Fin (L.length + 1)) := by
    rw [Fintype.card_coe]
    calc S.card ≤ (L.map Prod.fst).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
      _ < L.length + 1 := Nat.lt_succ_self _
      _ = Fintype.card (Fin (L.length + 1)) := (Fintype.card_fin _).symm
  let φ : Fin (L.length + 1) → S := fun i ↦
    ⟨seq (i.1 + 1), List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨(seq (i.1 + 1), f (seq i.1)), hsome i.1 (Nat.lt_succ_iff.mp i.2), rfl⟩)⟩
  obtain ⟨i, j, hij, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hseq_eq : seq (i.1 + 1) = seq (j.1 + 1) := congrArg Subtype.val hφ
  have hdesc : ∀ u v : ℕ, u < v → v ≤ L.length → seq (u + 1) = seq (v + 1) → False := by
    intro u
    induction u with
    | zero =>
      intro v hv hvle heq
      have h1 : (seq 1, f (seq 0)) ∈ L := hsome 0 (Nat.zero_le _)
      have h2 : (seq (v + 1), f (seq v)) ∈ L := hsome v hvle
      have hfeq : f (seq 0) = f (seq v) := hV.eq_snd_of_mem h1 (heq ▸ h2)
      have haeq : a = seq v := hf_inj hfeq
      have hvpos : v - 1 + 1 = v := by omega
      have hmemv : (seq v, f (seq (v - 1))) ∈ L := by
        simpa [hvpos] using hsome (v - 1) (by omega)
      exact ha (haeq ▸ List.mem_map.mpr ⟨_, hmemv, rfl⟩)
    | succ u ih =>
      intro v hv hvle heq
      have h1 : (seq (u + 2), f (seq (u + 1))) ∈ L := hsome (u + 1) (by omega)
      have h2 : (seq (v + 1), f (seq v)) ∈ L := hsome v hvle
      have hfeq : f (seq (u + 1)) = f (seq v) := hV.eq_snd_of_mem h1 (heq ▸ h2)
      have hseq' : seq (u + 1) = seq v := hf_inj hfeq
      have hvpos : v - 1 + 1 = v := by omega
      exact ih (v - 1) (by omega) (by omega) (by simpa [hvpos] using hseq')
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hdesc i.1 j.1 hlt (Nat.lt_succ_iff.mp j.2) hseq_eq
  · exact hdesc j.1 i.1 hgt (Nat.lt_succ_iff.mp i.2) hseq_eq.symm

/-- Forth extension step: ensure `a` lies in the domain of the partial bijection `L`. -/
def stepForth (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (a : ℕ) : List (ℕ × ℕ) :=
  match lookupFst L a with
  | some _ => L
  | none => (a, chase f L a) :: L

/-- Back extension step: ensure `b` lies in the codomain of the partial bijection `L`. -/
def stepBack (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (b : ℕ) : List (ℕ × ℕ) :=
  match lookupSnd L b with
  | some _ => L
  | none => (chase g (L.map Prod.swap) b, b) :: L

/-- Stage `k` of Myhill's back-and-forth construction: after stage `k`, all `m < k` appear in both
the domain and the codomain. -/
def stage (f g : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => stepBack g (stepForth f (stage f g k) k) k

private lemma computable_stepForth {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (stepForth f) := by
  refine (Computable.option_casesOn primrec_lookupFst.to_comp
    (Computable.list_cons.comp
      (Computable.pair Computable.snd (computable_chase hf))
      Computable.fst)
    (Computable.fst.comp Computable.fst).to₂).of_eq fun q ↦ ?_
  unfold stepForth
  cases lookupFst q.1 q.2 <;> rfl

private lemma primrec_list_map_swap : Primrec (fun L : List (ℕ × ℕ) ↦ L.map Prod.swap) := by
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ)) (r : (ℕ × ℕ) × List (ℕ × ℕ)) ↦
      (r.1.2, r.1.1) :: r.2) :=
    (Primrec.list_cons.comp
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  have hfold : Primrec (fun L : List (ℕ × ℕ) ↦
      L.foldr (fun (p : ℕ × ℕ) (acc : List (ℕ × ℕ)) ↦ (p.2, p.1) :: acc) []) :=
    Primrec.list_foldr Primrec.id (Primrec.const ([] : List (ℕ × ℕ))) hstep
  refine hfold.of_eq fun L ↦ ?_
  induction L with
  | nil => rfl
  | cons p L ih => simp [List.foldr_cons, ih, Prod.swap]

private lemma computable_stepBack {g : ℕ → ℕ} (hg : Computable g) :
    Computable₂ (stepBack g) := by
  have hchase : Computable (fun q : List (ℕ × ℕ) × ℕ ↦ chase g (q.1.map Prod.swap) q.2) :=
    Computable₂.comp (computable_chase hg)
      (primrec_list_map_swap.to_comp.comp Computable.fst) Computable.snd
  refine (Computable.option_casesOn primrec_lookupSnd.to_comp
    (Computable.list_cons.comp (Computable.pair hchase Computable.snd) Computable.fst)
    (Computable.fst.comp Computable.fst).to₂).of_eq fun q ↦ ?_
  unfold stepBack
  cases lookupSnd q.1 q.2 <;> rfl

private lemma computable_stage {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (stage f g) := by
  have hforth : Computable (fun q : ℕ × (ℕ × List (ℕ × ℕ)) ↦ stepForth f q.2.2 q.2.1) :=
    Computable₂.comp (computable_stepForth hf)
      (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)
  have hstep : Computable₂ (fun (_ : ℕ) (r : ℕ × List (ℕ × ℕ)) ↦
      stepBack g (stepForth f r.2 r.1) r.1) :=
    (Computable₂.comp (computable_stepBack hg)
      hforth (Computable.fst.comp Computable.snd)).to₂
  refine (Computable.nat_rec Computable.id (Computable.const ([] : List (ℕ × ℕ))) hstep).of_eq
    fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun L ↦ stepBack g (stepForth f L k) k) ih

private lemma stepForth_subset {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {a : ℕ} :
    L ⊆ stepForth f L a := by
  unfold stepForth
  cases lookupFst L a with
  | some _ => exact List.Subset.refl L
  | none => exact List.subset_cons_self _ _

private lemma stepBack_subset {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {b : ℕ} :
    L ⊆ stepBack g L b := by
  unfold stepBack
  cases lookupSnd L b with
  | some _ => exact List.Subset.refl L
  | none => exact List.subset_cons_self _ _

private lemma stage_mono {f g : ℕ → ℕ} {k m : ℕ} (hkm : k ≤ m) :
    stage f g k ⊆ stage f g m := by
  induction m, hkm using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ m _ ih =>
    exact List.Subset.trans ih (List.Subset.trans stepForth_subset stepBack_subset)

private lemma mem_fst_stepForth {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {a : ℕ} :
    a ∈ (stepForth f L a).map Prod.fst := by
  unfold stepForth
  cases h : lookupFst L a with
  | some b => exact List.mem_map.mpr ⟨(a, b), lookupFst_eq_some_mem h, rfl⟩
  | none => simp

private lemma mem_snd_stepBack {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {b : ℕ} :
    b ∈ (stepBack g L b).map Prod.snd := by
  unfold stepBack
  cases h : lookupSnd L b with
  | some a => exact List.mem_map.mpr ⟨(a, b), lookupSnd_eq_some_mem h, rfl⟩
  | none => simp

private lemma valid_stepForth {P Q : ℕ → Prop} {f : ℕ → ℕ} {L : List (ℕ × ℕ)}
    (hf_inj : Function.Injective f) (hf_iff : ∀ x, P x ↔ Q (f x)) (hV : Valid P Q L) (a : ℕ) :
    Valid P Q (stepForth f L a) := by
  unfold stepForth
  cases h : lookupFst L a with
  | some _ => exact hV
  | none =>
    have ha : a ∉ L.map Prod.fst := lookupFst_eq_none_iff.mp h
    exact hV.cons ha (chase_not_mem_snd hf_inj hV ha) (chase_iff hf_iff hV.iff_mem a)

private lemma valid_stepBack {P Q : ℕ → Prop} {g : ℕ → ℕ} {L : List (ℕ × ℕ)}
    (hg_inj : Function.Injective g) (hg_iff : ∀ y, Q y ↔ P (g y)) (hV : Valid P Q L) (b : ℕ) :
    Valid P Q (stepBack g L b) := by
  unfold stepBack
  cases h : lookupSnd L b with
  | some _ => exact hV
  | none =>
    have hb : b ∉ L.map Prod.snd := lookupSnd_eq_none_iff.mp h
    have hb' : b ∉ (L.map Prod.swap).map Prod.fst := by
      have : (L.map Prod.swap).map Prod.fst = L.map Prod.snd := by rw [List.map_map]; rfl
      rwa [this]
    have hVswap : Valid Q P (L.map Prod.swap) := hV.swap
    have hnot : chase g (L.map Prod.swap) b ∉ L.map Prod.fst := by
      have h1 := chase_not_mem_snd hg_inj hVswap hb'
      have : (L.map Prod.swap).map Prod.snd = L.map Prod.fst := by rw [List.map_map]; rfl
      rwa [this] at h1
    have hiff : P (chase g (L.map Prod.swap) b) ↔ Q b :=
      (chase_iff hg_iff hVswap.iff_mem b).symm
    exact hV.cons hnot hb hiff

private lemma valid_stage {P Q : ℕ → Prop} {f g : ℕ → ℕ}
    (hf_inj : Function.Injective f) (hf_iff : ∀ x, P x ↔ Q (f x))
    (hg_inj : Function.Injective g) (hg_iff : ∀ y, Q y ↔ P (g y)) :
    ∀ k, Valid P Q (stage f g k) := by
  intro k
  induction k with
  | zero => exact ⟨List.nodup_nil, List.nodup_nil, fun _ h ↦ nomatch h⟩
  | succ k ih =>
    exact valid_stepBack hg_inj hg_iff (valid_stepForth hf_inj hf_iff ih k) k

end MyhillBackAndForth

open MyhillBackAndForth in
/-- **Myhill's isomorphism theorem, hard direction**: any two 1-equivalent predicates on `ℕ`
are recursively isomorphic via an effective back-and-forth construction.

Source: Soare, *Recursively Enumerable Sets and Degrees*, Ch. I, Theorem 7.1; Rogers,
*Theory of Recursive Functions and Effective Computability*, §7.6. -/
theorem oneOneEquiv_to_recursiveIsomorphic {P Q : ℕ → Prop} (h : OneOneEquiv P Q) :
    RecursiveIsomorphic P Q := by
  obtain ⟨⟨f, hf_comp, hf_inj, hf_iff⟩, ⟨g, hg_comp, hg_inj, hg_iff⟩⟩ := h
  let hfun : ℕ → ℕ := fun a ↦ (lookupFst (stage f g (a + 1)) a).getD 0
  have hcomp : Computable hfun := by
    have hst : Computable (fun a ↦ stage f g (a + 1)) :=
      (computable_stage hf_comp hg_comp).comp (Primrec.succ.to_comp)
    have hlk : Computable (fun a ↦ lookupFst (stage f g (a + 1)) a) :=
      Computable₂.comp primrec_lookupFst.to_comp hst Computable.id
    exact Computable.option_getD hlk (Computable.const 0)
  have hvalid : ∀ k, Valid P Q (stage f g k) :=
    valid_stage hf_inj hf_iff hg_inj hg_iff
  have hmem_stage : ∀ a, (a, hfun a) ∈ stage f g (a + 1) := by
    intro a
    have ha_dom : a ∈ (stage f g (a + 1)).map Prod.fst :=
      List.map_subset Prod.fst stepBack_subset mem_fst_stepForth
    cases hlk : lookupFst (stage f g (a + 1)) a with
    | none => exact (lookupFst_eq_none_iff.mp hlk ha_dom).elim
    | some b =>
      have hb : hfun a = b := by simp [hfun, hlk]
      rw [hb]
      exact lookupFst_eq_some_mem hlk
  refine ⟨hfun, hcomp, ⟨?_, ?_⟩, ?_⟩
  · -- Injectivity
    intro a₁ a₂ heq
    let k := max (a₁ + 1) (a₂ + 1)
    have h1 : (a₁, hfun a₁) ∈ stage f g k :=
      stage_mono (le_max_left _ _) (hmem_stage a₁)
    have h2 : (a₂, hfun a₁) ∈ stage f g k :=
      heq ▸ stage_mono (le_max_right _ _) (hmem_stage a₂)
    exact (hvalid k).eq_fst_of_mem h1 h2
  · -- Surjectivity
    intro b
    have hb_cod : b ∈ (stage f g (b + 1)).map Prod.snd := mem_snd_stepBack
    rcases List.mem_map.mp hb_cod with ⟨⟨a, b'⟩, hab, rfl⟩
    refine ⟨a, ?_⟩
    let k := max (a + 1) (b' + 1)
    have h1 : (a, hfun a) ∈ stage f g k :=
      stage_mono (le_max_left _ _) (hmem_stage a)
    have h2 : (a, b') ∈ stage f g k :=
      stage_mono (le_max_right _ _) hab
    exact (hvalid k).eq_snd_of_mem h1 h2
  · -- Reduction property
    intro a
    exact (hvalid (a + 1)).iff_mem (a, hfun a) (hmem_stage a)

/-- **Myhill's isomorphism theorem**: two predicates on `ℕ` are recursively isomorphic if and only
if they are 1-equivalent. -/
theorem recursiveIsomorphic_iff_oneOneEquiv {P Q : ℕ → Prop} :
    RecursiveIsomorphic P Q ↔ OneOneEquiv P Q :=
  ⟨recursiveIsomorphic_to_oneOneEquiv, oneOneEquiv_to_recursiveIsomorphic⟩

end Cslib.Decidability
