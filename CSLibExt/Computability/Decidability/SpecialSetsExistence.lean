/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.SpecialSets
public import Mathlib.Computability.Reduce
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Existence of simple and immune sets, and completeness of creative sets

This file proves the three classical theorems of computability theory companion to
`CSLibExt.Computability.Decidability.SpecialSets`:

* `simple_exists` (Post's theorem; Soare Ch. III, Theorem 3.1; Rogers §8.5): there exists a
  simple set of natural numbers, constructed by enumerating for each index `e` the first witness
  `x > 2e` found in `W_e`.
* `immune_exists` (Soare Ch. I, §5; Rogers §8.5): there exists an immune set, namely the
  complement of Post's simple set.
* `creative_complete` (Myhill's theorem; Soare Ch. I, Theorem 5.8; Rogers §8.4): every creative
  set is many-one complete for the recursively enumerable sets, via a parameterized recursion
  theorem construction.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Ch. I (§5) and Ch. III
  (Theorem 3.1).
* H. Rogers Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  §§8.4–8.5.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability

open Encodable Denumerable
open Nat.Partrec (Code)

section PostSimple

/-- One dovetailing search step for Post's simple set: for index `e` and packed pair
`k = Nat.pair x s`, output `some x` if `2 * e < x` and program `e` halts on `x` within `s`
steps, and `none` otherwise. -/
private def postStep (e k : ℕ) : Option ℕ :=
  if 2 * e < k.unpair.1 ∧ ((ofNat Code e).evaln k.unpair.2 k.unpair.1).isSome then
    some k.unpair.1
  else none

private lemma primrec₂_postStep : Primrec₂ postStep := by
  have hlt : PrimrecPred fun p : ℕ × ℕ => 2 * p.1 < p.2.unpair.1 :=
    Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hevaln : Primrec fun p : ℕ × ℕ =>
      (ofNat Code p.1).evaln p.2.unpair.2 p.2.unpair.1 :=
    Code.primrec_evaln.comp
      (((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair
        ((Primrec.ofNat Code).comp Primrec.fst)).pair
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hsome : PrimrecPred fun p : ℕ × ℕ =>
      ((ofNat Code p.1).evaln p.2.unpair.2 p.2.unpair.1).isSome :=
    Primrec.eq.comp (Primrec.option_isSome.comp hevaln) (Primrec.const true)
  have hcond : PrimrecPred fun p : ℕ × ℕ =>
      2 * p.1 < p.2.unpair.1 ∧ ((ofNat Code p.1).evaln p.2.unpair.2 p.2.unpair.1).isSome :=
    hlt.and hsome
  exact Primrec.ite hcond
    (Primrec.option_some.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.const none)

/-- Post's partial witness function: for each index `e`, searches for the least `k = Nat.pair x s`
with `x > 2e` and `x ∈ W_{e, s}`, returning `x`. -/
private def postWitness (e : ℕ) : Part ℕ :=
  Nat.rfindOpt (postStep e)

private lemma partrec_postWitness : Partrec postWitness :=
  Partrec.rfindOpt primrec₂_postStep.to_comp

private lemma postWitness_gt {e y : ℕ} (hy : y ∈ postWitness e) : 2 * e < y := by
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hy
  unfold postStep at hk
  split_ifs at hk with h
  · simp only [Option.mem_def, Option.some.injEq] at hk
    exact hk ▸ h.1
  · simp at hk

private lemma postWitness_enumRE {e y : ℕ} (hy : y ∈ postWitness e) : enumRE e y := by
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hy
  unfold postStep at hk
  split_ifs at hk with h
  · simp only [Option.mem_def, Option.some.injEq] at hk
    rw [← hk]
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h.2
    exact Part.dom_iff_mem.mpr ⟨z, Code.evaln_sound (Option.mem_def.mpr hz)⟩
  · simp at hk

private lemma postWitness_dom_of_gt {e x : ℕ} (hgt : 2 * e < x) (hx : enumRE e x) :
    (postWitness e).Dom := by
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hx
  obtain ⟨s, hs⟩ := Code.evaln_complete.mp hz
  refine Nat.rfindOpt_dom.mpr ⟨Nat.pair x s, x, ?_⟩
  unfold postStep
  have hsome : ((ofNat Code e).evaln s x).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨z, Option.mem_def.mp hs⟩
  simp [Nat.unpair_pair, hgt, hsome]

/-- **Post's simple set**: the range of `postWitness`. -/
private def postSimple (y : ℕ) : Prop :=
  ∃ e : ℕ, y ∈ postWitness e

private lemma rePred_postSimple : REPred postSimple := by
  obtain ⟨cf, hcf⟩ := Code.exists_code.mp (Partrec.nat_iff.mp partrec_postWitness)
  let step : ℕ → ℕ → Option ℕ := fun y k =>
    if cf.evaln k.unpair.2 k.unpair.1 = some y then some 0 else none
  have hstep : Primrec₂ step := by
    have heval : Primrec fun p : ℕ × ℕ => cf.evaln p.2.unpair.2 p.2.unpair.1 :=
      Code.primrec_evaln.comp
        (((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const cf)).pair
          (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    have heq : PrimrecPred fun p : ℕ × ℕ =>
        cf.evaln p.2.unpair.2 p.2.unpair.1 = some p.1 :=
      Primrec.eq.comp heval (Primrec.option_some.comp Primrec.fst)
    exact Primrec.ite heq (Primrec.const (some 0)) (Primrec.const none)
  have hdom : REPred fun y => (Nat.rfindOpt (step y)).Dom :=
    (Partrec.rfindOpt hstep.to_comp).dom_re
  refine hdom.of_eq fun y => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨k, z, hz⟩
    dsimp only [step] at hz
    split_ifs at hz with h
    · exact ⟨k.unpair.1, hcf ▸ Code.evaln_sound (Option.mem_def.mpr h)⟩
    · simp at hz
  · rintro ⟨e, he⟩
    rw [← hcf] at he
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp he
    refine ⟨Nat.pair e s, 0, ?_⟩
    dsimp only [step]
    rw [Nat.unpair_pair]
    simp [Option.mem_def.mp hs]

private lemma infinite_not_postSimple : Set.Infinite {n : ℕ | ¬ postSimple n} := by
  classical
  intro hfin
  let M : ℕ := hfin.toFinset.sup id + 1
  have hmem : ∀ i ∈ Finset.range (M + 1), postSimple (M + i) := by
    intro i _
    by_contra hnot
    have hle : M + i ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hnot)
    omega
  choose idx hidx using fun i (hi : i ∈ Finset.range (M + 1)) => hmem i hi
  let g : ℕ → ℕ := fun i => if hi : i ∈ Finset.range (M + 1) then idx i hi else 0
  have hg : ∀ i (hi : i ∈ Finset.range (M + 1)), g i = idx i hi := fun i hi => by
    simp only [g, hi, ↓reduceDIte]
  have hmaps : Set.MapsTo g (Finset.range (M + 1) : Set ℕ) (Finset.range M : Set ℕ) := by
    intro i hi
    have hi' : i ∈ Finset.range (M + 1) := hi
    have hgt : 2 * idx i hi' < M + i := postWitness_gt (hidx i hi')
    have hlt : i < M + 1 := Finset.mem_range.mp hi'
    rw [Finset.mem_coe, Finset.mem_range, hg i hi']
    omega
  have hinj : Set.InjOn g (Finset.range (M + 1) : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' : i₁ ∈ Finset.range (M + 1) := hi₁
    have hi₂' : i₂ ∈ Finset.range (M + 1) := hi₂
    rw [hg i₁ hi₁', hg i₂ hi₂'] at heq
    have h1 := hidx i₁ hi₁'
    have h2 := hidx i₂ hi₂'
    rw [heq] at h1
    have hsum : M + i₁ = M + i₂ := Part.mem_unique h1 h2
    omega
  have hcard : (Finset.range (M + 1)).card ≤ (Finset.range M).card :=
    Finset.card_le_card_of_injOn g hmaps hinj
  simp only [Finset.card_range] at hcard
  omega

private lemma enumRE_of_rePred {A : ℕ → Prop} (hA : REPred A) :
    ∃ e : ℕ, ∀ n, enumRE e n ↔ A n := by
  have hf' : Partrec fun a : ℕ =>
      (Part.assert (A a) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    hA.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf')
  refine ⟨encode c, fun n => ?_⟩
  change (Code.eval (ofNat Code (encode c)) n).Dom ↔ A n
  rw [ofNat_encode, hc]
  change ((Part.assert (A n) fun _ => Part.some ()).map fun _ => (0 : ℕ)).Dom ↔ A n
  rw [Part.map_Dom]
  constructor
  · intro hDom
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hDom
    exact (Part.mem_assert_iff.mp hz).1
  · intro h
    exact Part.dom_iff_mem.mpr ⟨(), Part.mem_assert h (Part.mem_some_iff.mpr rfl)⟩

private lemma simple_postSimple : Simple postSimple := by
  refine ⟨rePred_postSimple, infinite_not_postSimple, fun A hA hsub => ?_⟩
  by_contra hinf
  obtain ⟨e, he⟩ := enumRE_of_rePred hA
  have hex : ∃ x, A x ∧ 2 * e < x := by
    by_contra hnone
    push Not at hnone
    apply hinf
    refine (Finset.finite_toSet (Finset.range (2 * e + 1))).subset fun x hx => ?_
    simp only [Finset.mem_coe, Finset.mem_range]
    have := hnone x hx
    omega
  obtain ⟨x, hxA, hxgt⟩ := hex
  have hdom : (postWitness e).Dom := postWitness_dom_of_gt hxgt ((he x).mpr hxA)
  let y : ℕ := (postWitness e).get hdom
  have hy_mem : y ∈ postWitness e := Part.get_mem hdom
  have hyA : A y := (he y).mp (postWitness_enumRE hy_mem)
  exact hsub y hyA ⟨e, hy_mem⟩

/-- **A simple set exists** (Post's theorem; Soare Ch. III, Theorem 3.1; Rogers §8.5):
there is a recursively enumerable set `P : ℕ → Prop` whose complement is immune. -/
theorem simple_exists : ∃ P : ℕ → Prop, Simple P :=
  ⟨postSimple, simple_postSimple⟩

/-- **An immune set exists** (Soare Ch. I, §5; Rogers §8.5):
there is an infinite set `P : ℕ → Prop` with no infinite recursively enumerable subset,
realized as the complement of Post's simple set. -/
theorem immune_exists : ∃ P : ℕ → Prop, Immune P :=
  ⟨fun n => ¬ postSimple n, simple_complement_immune simple_postSimple⟩

end PostSimple

section CreativeComplete

/-- **Parameterized recursion theorem**: for every computable `F : ℕ → Code → Code`, there is a
computable family of codes `e : ℕ → Code` such that `(e x).eval = (F x (e x)).eval` for all `x`. -/
private lemma fixed_point_param {F : ℕ → Code → Code} (hF : Computable₂ F) :
    ∃ e : ℕ → Code, Computable e ∧ ∀ x, (e x).eval = (F x (e x)).eval := by
  let g : ℕ → ℕ →. ℕ := fun a n =>
    (Code.eval (ofNat Code a.unpair.1) a).bind fun b => Code.eval (ofNat Code b) n
  have hg : Partrec₂ g :=
    (Code.eval_part.comp ((Computable.ofNat Code).comp
        (Computable.fst.comp (Computable.unpair.comp Computable.fst))) Computable.fst).bind
      (Code.eval_part.comp ((Computable.ofNat Code).comp Computable.snd)
        (Computable.snd.comp Computable.fst)).to₂
  obtain ⟨cg, hcg⟩ := Code.exists_code.mp hg
  have hcg' : ∀ a n, cg.eval (Nat.pair a n) = g a n := fun a n => by
    simp [hcg, Part.map_id']
  let H : ℕ → Code := fun p => F p.unpair.2 (Code.curry cg p)
  have hH : Computable H :=
    hF.comp (Computable.snd.comp Computable.unpair)
      (Code.primrec₂_curry.to_comp.comp (Computable.const cg) Computable.id)
  obtain ⟨cH, hcH⟩ := Code.exists_code.mp hH
  have hcH' : ∀ p, cH.eval p = Part.some (encode (H p)) := fun p => by
    simp [hcH]
  let e : ℕ → Code := fun x => Code.curry cg (Nat.pair (encode cH) x)
  have he : Computable e :=
    Code.primrec₂_curry.to_comp.comp (Computable.const cg)
      (Primrec₂.natPair.to_comp.comp (Computable.const (encode cH)) Computable.id)
  refine ⟨e, he, fun x => funext fun n => ?_⟩
  change (Code.curry cg (Nat.pair (encode cH) x)).eval n = (F x (e x)).eval n
  rw [Code.eval_curry, hcg']
  dsimp only [g]
  rw [Nat.unpair_pair, ofNat_encode, hcH', Part.bind_some, ofNat_encode]
  dsimp only [H, e]
  rw [Nat.unpair_pair]

/-- **Creative sets are many-one complete for the RE sets** (Myhill's theorem; Soare Ch. I,
Theorem 5.8; Rogers §8.4): every recursively enumerable predicate `Q` many-one reduces to any
creative predicate `P`. -/
theorem creative_complete :
    ∀ {P : ℕ → Prop}, Creative P →
      ∀ {Q : ℕ → Prop}, REPred Q → ManyOneReducible Q P := by
  intro P hP Q hQ
  obtain ⟨-, f, hf, hprod⟩ := hP
  -- Build `φ (x, c) n` halting iff `Q x` and `f (encode c)` halts with value `n`.
  let φ : ℕ × Code → ℕ →. ℕ := fun p n =>
    (Part.assert (Q p.1) fun _ => Part.some ()).bind fun _ =>
      (f (encode p.2)).bind fun y =>
        cond (decide (y = n)) (Part.some 0) Part.none
  have hφ_inner : Partrec₂ fun (q : (ℕ × Code) × ℕ) (y : ℕ) =>
      cond (decide (y = q.2)) (Part.some (0 : ℕ)) Part.none :=
    (Partrec.cond (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide.to_comp
      (Partrec.const' (Part.some 0)) Partrec.none).to₂
  have h1 : Partrec fun q : (ℕ × Code) × ℕ =>
      (f (encode q.1.2)).bind fun y => cond (decide (y = q.2)) (Part.some (0 : ℕ)) Part.none :=
    (hf.comp (Computable.encode.comp (Computable.snd.comp Computable.fst))).bind hφ_inner
  have hφ : Partrec₂ φ :=
    (hQ.comp (Computable.fst.comp Computable.fst)).bind (h1.comp Computable.fst)
  obtain ⟨cφ, hcφ⟩ := Code.exists_code.mp hφ
  let F : ℕ → Code → Code := fun x c => Code.curry cφ (encode (x, c))
  have hF : Computable₂ F :=
    Code.primrec₂_curry.to_comp.comp (Computable.const cφ)
      (Computable.encode.comp (Computable.fst.pair Computable.snd))
  obtain ⟨e, he_comp, he_eq⟩ := fixed_point_param hF
  have henum : ∀ x n, enumRE (encode (e x)) n ↔
      Q x ∧ ∃ h : (f (encode (e x))).Dom, (f (encode (e x))).get h = n := by
    intro x n
    change ((ofNat Code (encode (e x))).eval n).Dom ↔ _
    rw [ofNat_encode, he_eq x]
    change ((Code.curry cφ (encode (x, e x))).eval n).Dom ↔ _
    rw [Code.eval_curry]
    have hval : cφ.eval (Nat.pair (encode (x, e x)) n) = (φ (x, e x) n).map encode := by
      have hpair : Nat.pair (encode (x, e x)) n = encode ((x, e x), n) := rfl
      rw [hpair]
      simp [hcφ]
    rw [hval, Part.map_Dom]
    dsimp only [φ]
    rw [Part.bind_dom]
    constructor
    · rintro ⟨hQ_dom, hf_dom⟩
      have hQx : Q x := by
        obtain ⟨u, hu⟩ := Part.dom_iff_mem.mp hQ_dom
        exact (Part.mem_assert_iff.mp hu).1
      rw [Part.bind_dom] at hf_dom
      obtain ⟨hfx, hcond⟩ := hf_dom
      refine ⟨hQx, hfx, ?_⟩
      by_contra hne
      simp [hne] at hcond
    · rintro ⟨hQx, hfx, hget⟩
      have hQ_dom : (Part.assert (Q x) fun _ => Part.some ()).Dom :=
        Part.dom_iff_mem.mpr ⟨(), Part.mem_assert hQx (Part.mem_some_iff.mpr rfl)⟩
      refine ⟨hQ_dom, ?_⟩
      rw [Part.bind_dom]
      refine ⟨hfx, ?_⟩
      simp [hget]
  have hdom : ∀ x, (f (encode (e x))).Dom := by
    intro x
    by_contra hndom
    have hsub : ∀ n, enumRE (encode (e x)) n → ¬ P n := fun n hn =>
      False.elim (hndom ((henum x n).mp hn).2.1)
    exact hndom (hprod (encode (e x)) hsub).1
  let k : ℕ → ℕ := fun x => (f (encode (e x))).get (hdom x)
  have hk_comp : Computable k :=
    Partrec.of_eq_tot (hf.comp (Computable.encode.comp he_comp)) fun x => Part.get_mem (hdom x)
  refine ⟨k, hk_comp, fun x => ?_⟩
  constructor
  · intro hQx
    by_contra hnP
    have hsub : ∀ n, enumRE (encode (e x)) n → ¬ P n := by
      intro n hn
      obtain ⟨-, hfx, hget⟩ := (henum x n).mp hn
      have hky : k x = n := by
        simpa [k] using hget
      exact hky ▸ hnP
    obtain ⟨hfx, -, hnot⟩ := hprod (encode (e x)) hsub
    exact hnot ((henum x _).mpr ⟨hQx, hfx, rfl⟩)
  · intro hPk
    by_contra hnQ
    have hsub : ∀ n, enumRE (encode (e x)) n → ¬ P n := fun n hn =>
      False.elim (hnQ ((henum x n).mp hn).1)
    obtain ⟨hfx, hnotP, -⟩ := hprod (encode (e x)) hsub
    have hkeq : (f (encode (e x))).get hfx = k x := rfl
    exact hnotP (hkeq ▸ hPk)

end CreativeComplete

end Cslib.Decidability
