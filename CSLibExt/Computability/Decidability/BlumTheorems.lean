/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Blum
import Mathlib.Data.Finset.Card

/-!
# Blum's compression and gap theorems

This file proves two foundational theorems of abstract complexity theory for an arbitrary
`BlumMeasure` (Blum 1967):

* `blum_compression` (Theorem 4): for every computable bound `g : ℕ → ℕ`, there exists a total
  computable function `f` such that every program computing `f` has cost strictly exceeding `g n`
  for all sufficiently large `n`.
* `blum_gap` (Theorem 2, Borodin–Trakhtenbrot gap theorem): for every computable growth function
  `r : ℕ → ℕ` with `n ≤ r n`, there exists a computable bound `g` with
  `BlumClass Φ g = BlumClass Φ (r ∘ g)`.

## References

* M. Blum, *A machine-independent theory of the complexity of recursive functions*,
  Journal of the ACM 14 (1967), 322–336, Theorems 2 and 4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability

open Encodable Denumerable
open Nat.Partrec (Code)

private lemma natRec_or_eq_true (t : ℕ → Bool) (k : ℕ) :
    Nat.rec (motive := fun _ => Bool) false (fun m acc => acc || t m) k = true ↔
      ∃ m < k, t m = true := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨m, hm, ht⟩ | ht)
      · exact ⟨m, Nat.lt_succ_of_lt hm, ht⟩
      · exact ⟨k, Nat.lt_succ_self k, ht⟩
    · rintro ⟨m, hm, ht⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact Or.inl ⟨m, hlt, ht⟩
      · exact Or.inr ht

private lemma le_natRec_max (v : ℕ → ℕ) (k e : ℕ) (he : e < k) :
    v e ≤ Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (v i)) k := by
  induction k with
  | zero => exact absurd he (Nat.not_lt_zero e)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
    · exact le_trans (ih hlt) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

/-- **Blum's compression theorem** (Blum 1967, Theorem 4): for every Blum measure `Φ` and every
computable function `g : ℕ → ℕ`, there is a total computable function `f : ℕ →. ℕ` whose every
program has cost strictly exceeding `g n` for all sufficiently large `n`. -/
theorem blum_compression :
    ∀ (Φ : BlumMeasure) (g : ℕ → ℕ), Computable g →
      ∃ f : ℕ →. ℕ, Partrec f ∧ (∀ n, (f n).Dom) ∧
        ∀ c : Code, c.eval = f →
          ∃ N, ∀ n, N ≤ n → ∀ m, Φ.cost c n = Part.some m → g n < m := by
  intro Φ g hg
  obtain ⟨d, hd, hdeq⟩ := ComputablePred.computable_iff.mp Φ.graph_decidable
  have hd_iff : ∀ e n m : ℕ, d (Nat.pair e (Nat.pair n m)) = true ↔
      Φ.cost (ofNat Code e) n = Part.some m := by
    intro e n m
    have h := congrFun hdeq (Nat.pair e (Nat.pair n m))
    simp only [Nat.unpair_pair] at h
    exact (iff_of_eq h).symm
  let fast : ℕ × ℕ → Bool := fun p =>
    Nat.rec (motive := fun _ => Bool) false
      (fun m acc => acc || d (Nat.pair p.1 (Nat.pair p.2 m))) (g p.2 + 1)
  have hfast : Computable fast := by
    refine Computable.nat_rec
      (h := fun (p : ℕ × ℕ) (q : ℕ × Bool) => q.2 || d (Nat.pair p.1 (Nat.pair p.2 q.1)))
      (Computable.succ.comp (hg.comp Computable.snd))
      (Computable.const false) ?_
    exact Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hd.comp (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
        (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd))))
  have hfast_iff : ∀ e n : ℕ, fast (e, n) = true ↔
      ∃ m ≤ g n, Φ.cost (ofNat Code e) n = Part.some m := by
    intro e n
    refine (natRec_or_eq_true (fun m => d (Nat.pair e (Nat.pair n m))) (g n + 1)).trans ?_
    constructor
    · rintro ⟨m, hm, hdm⟩
      exact ⟨m, Nat.lt_succ_iff.mp hm, (hd_iff e n m).mp hdm⟩
    · rintro ⟨m, hm, hcost⟩
      exact ⟨m, Nat.lt_succ_of_le hm, (hd_iff e n m).mpr hcost⟩
  let valP : ℕ × ℕ →. ℕ := fun p =>
    cond (fast p) (((ofNat Code p.1).eval p.2).map Nat.succ) (Part.some 0)
  have hvalP : Partrec valP :=
    Partrec.cond hfast
      ((Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd).map
        (Computable.succ.comp Computable.snd).to₂)
      (Computable.const (0 : ℕ)).partrec
  have hvalP_dom : ∀ p : ℕ × ℕ, (valP p).Dom := by
    rintro ⟨e, n⟩
    dsimp only [valP]
    cases hf : fast (e, n)
    · exact Part.some_dom 0
    · rw [Bool.cond_true, Part.map_Dom]
      obtain ⟨m, -, hcost⟩ := (hfast_iff e n).mp hf
      exact (Φ.domain_axiom (ofNat Code e) n).mp
        (Part.dom_iff_mem.mpr ⟨m, Part.eq_some_iff.mp hcost⟩)
  let val : ℕ × ℕ → ℕ := fun p => (valP p).get (hvalP_dom p)
  have hval : Computable val := hvalP.of_eq_tot fun p => Part.get_mem (hvalP_dom p)
  let fTot : ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun e acc => max acc (val (e, n))) (n + 1)
  have hfTot : Computable fTot := by
    refine Computable.nat_rec (h := fun (n : ℕ) (q : ℕ × ℕ) => max q.2 (val (q.1, n)))
      Computable.succ (Computable.const (0 : ℕ)) ?_
    exact Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hval.comp (Computable.pair (Computable.fst.comp Computable.snd) Computable.fst))
  refine ⟨(fTot : ℕ →. ℕ), hfTot.partrec, fun _ => Part.some_dom _, ?_⟩
  intro c hceval
  refine ⟨encode c, fun n hn m hcost => ?_⟩
  by_contra hle
  have hm : m ≤ g n := Nat.le_of_not_lt hle
  have hft : fast (encode c, n) = true :=
    (hfast_iff (encode c) n).mpr ⟨m, hm, by rwa [ofNat_encode]⟩
  have hval_le : val (encode c, n) ≤ fTot n :=
    le_natRec_max (fun e => val (e, n)) (n + 1) (encode c) (Nat.lt_succ_of_le hn)
  have hval_mem : val (encode c, n) ∈ valP (encode c, n) := Part.get_mem (hvalP_dom (encode c, n))
  have hvalP_eq : valP (encode c, n) = Part.some (fTot n + 1) := by
    change cond (fast (encode c, n)) (((ofNat Code (encode c)).eval n).map Nat.succ)
      (Part.some 0) = Part.some (fTot n + 1)
    rw [hft, Bool.cond_true, ofNat_encode, hceval]
    exact Part.map_some Nat.succ (fTot n)
  rw [hvalP_eq, Part.mem_some_iff] at hval_mem
  omega

/-- **Blum's gap theorem** (Borodin–Trakhtenbrot; Blum 1967, Theorem 2): for every Blum measure
`Φ` and every computable growth function `r` with `n ≤ r n`, there is a computable bound `g`
whose Blum class coincides with the Blum class of `r ∘ g`. -/
theorem blum_gap :
    ∀ (Φ : BlumMeasure) (r : ℕ → ℕ), Computable r →
      (∀ n, n ≤ r n) →
      ∃ g : ℕ → ℕ, Computable g ∧
        BlumClass Φ g = BlumClass Φ (fun n ↦ r (g n)) := by
  intro Φ r hr hr_ge
  obtain ⟨d, hd, hdeq⟩ := ComputablePred.computable_iff.mp Φ.graph_decidable
  have hd_iff : ∀ e n m : ℕ, d (Nat.pair e (Nat.pair n m)) = true ↔
      Φ.cost (ofNat Code e) n = Part.some m := by
    intro e n m
    have h := congrFun hdeq (Nat.pair e (Nat.pair n m))
    simp only [Nat.unpair_pair] at h
    exact (iff_of_eq h).symm
  -- `hitIn (e, (n, k))` checks whether program `e` has cost in `(k, r k]` on input `n`.
  let hitIn : ℕ × (ℕ × ℕ) → Bool := fun p =>
    Nat.rec (motive := fun _ => Bool) false
      (fun j acc => acc || d (Nat.pair p.1 (Nat.pair p.2.1 (p.2.2 + 1 + j))))
      (r p.2.2 - p.2.2)
  have hhitIn : Computable hitIn := by
    refine Computable.nat_rec
      (h := fun (p : ℕ × (ℕ × ℕ)) (q : ℕ × Bool) =>
        q.2 || d (Nat.pair p.1 (Nat.pair p.2.1 (p.2.2 + 1 + q.1))))
      (Primrec.nat_sub.to_comp.comp
        (hr.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp Computable.snd))
      (Computable.const false) ?_
    have hk1j : Computable fun s : (ℕ × (ℕ × ℕ)) × (ℕ × Bool) => s.1.2.2 + 1 + s.2.1 :=
      Primrec.nat_add.to_comp.comp
        (Computable.succ.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
        (Computable.fst.comp Computable.snd)
    exact Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hd.comp (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
        (Primrec₂.natPair.to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst)) hk1j)))
  have hhitIn_iff : ∀ e n k : ℕ, hitIn (e, (n, k)) = true ↔
      ∃ m, k < m ∧ m ≤ r k ∧ Φ.cost (ofNat Code e) n = Part.some m := by
    intro e n k
    dsimp only [hitIn]
    rw [natRec_or_eq_true]
    constructor
    · rintro ⟨j, hj, hdj⟩
      exact ⟨k + 1 + j, by omega, by omega, (hd_iff e n (k + 1 + j)).mp hdj⟩
    · rintro ⟨m, hkm, hmr, hcost⟩
      refine ⟨m - (k + 1), by omega, ?_⟩
      have heq : k + 1 + (m - (k + 1)) = m := by omega
      rw [heq]
      exact (hd_iff e n m).mpr hcost
  -- `hasHit (n, k)` checks whether some program `e ≤ n` has cost in `(k, r k]` on input `n`.
  let hasHit : ℕ × ℕ → Bool := fun p =>
    Nat.rec (motive := fun _ => Bool) false
      (fun e acc => acc || hitIn (e, (p.1, p.2))) (p.1 + 1)
  have hhasHit : Computable hasHit := by
    refine Computable.nat_rec
      (h := fun (p : ℕ × ℕ) (q : ℕ × Bool) => q.2 || hitIn (q.1, (p.1, p.2)))
      (Computable.succ.comp Computable.fst) (Computable.const false) ?_
    exact Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hhitIn.comp (Computable.pair (Computable.fst.comp Computable.snd) Computable.fst))
  have hhasHit_iff : ∀ n k : ℕ, hasHit (n, k) = true ↔
      ∃ e ≤ n, ∃ m, k < m ∧ m ≤ r k ∧ Φ.cost (ofNat Code e) n = Part.some m := by
    intro n k
    refine (natRec_or_eq_true (fun e => hitIn (e, (n, k))) (n + 1)).trans ?_
    constructor
    · rintro ⟨e, he, hhit⟩
      exact ⟨e, Nat.lt_succ_iff.mp he, (hhitIn_iff e n k).mp hhit⟩
    · rintro ⟨e, he, m, hkm, hmr, hcost⟩
      exact ⟨e, Nat.lt_succ_of_le he, (hhitIn_iff e n k).mpr ⟨m, hkm, hmr, hcost⟩⟩
  -- Disjoint intervals `(gapSeq j, r (gapSeq j)]` for `j = 0, …, n + 1`.
  let gapSeq : ℕ → ℕ := fun j =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun _ acc => r acc + 1) j
  have hgapSeq : Computable gapSeq :=
    Computable.nat_rec (h := fun (_ : ℕ) (q : ℕ × ℕ) => r q.2 + 1)
      Computable.id (Computable.const (0 : ℕ))
      (Computable.succ.comp (hr.comp (Computable.snd.comp Computable.snd)))
  have hgap_step : ∀ j, r (gapSeq j) < gapSeq (j + 1) := fun j => Nat.lt_succ_self (r (gapSeq j))
  have hgap_mono : ∀ i j, i ≤ j → gapSeq i ≤ gapSeq j := by
    intro i j hij
    induction hij with
    | refl => exact le_refl _
    | @step m _ ih =>
      exact le_trans ih (le_trans (hr_ge (gapSeq m)) (Nat.le_succ _))
  have hgap_sep : ∀ i j, i < j → r (gapSeq i) < gapSeq j := fun i j hij =>
    lt_of_lt_of_le (hgap_step i) (hgap_mono (i + 1) j hij)
  -- Pick a `j ≤ n + 1` with `hasHit (n, gapSeq j) = false` via bounded `Nat.rec`.
  let g : ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ) (gapSeq (n + 1))
      (fun j acc => cond (hasHit (n, gapSeq j)) acc (gapSeq j)) (n + 1)
  have hg : Computable g := by
    refine Computable.nat_rec
      (h := fun (n : ℕ) (q : ℕ × ℕ) => cond (hasHit (n, gapSeq q.1)) q.2 (gapSeq q.1))
      Computable.succ (hgapSeq.comp Computable.succ) ?_
    exact Computable.cond
      (hhasHit.comp (Computable.pair Computable.fst
        (hgapSeq.comp (Computable.fst.comp Computable.snd))))
      (Computable.snd.comp Computable.snd)
      (hgapSeq.comp (Computable.fst.comp Computable.snd))
  have hg_miss : ∀ n, hasHit (n, g n) = false := by
    intro n
    have hrec : ∀ t : ℕ,
        let v := Nat.rec (motive := fun _ => ℕ) (gapSeq (n + 1))
          (fun j acc => cond (hasHit (n, gapSeq j)) acc (gapSeq j)) t
        hasHit (n, v) = false ∨ (v = gapSeq (n + 1) ∧ ∀ j < t, hasHit (n, gapSeq j) = true) := by
      intro t
      induction t with
      | zero => exact Or.inr ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | succ t ih =>
        dsimp only at ih ⊢
        cases hj : hasHit (n, gapSeq t)
        · left
          simp [hj]
        · simp only [Bool.cond_true]
          rcases ih with hmiss | ⟨heq, hall⟩
          · exact Or.inl hmiss
          · refine Or.inr ⟨heq, fun j hjt => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hjt with hlt | rfl
            · exact hall j hlt
            · exact hj
    rcases hrec (n + 1) with hmiss | ⟨heq, hall⟩
    · exact hmiss
    · cases hlast : hasHit (n, gapSeq (n + 1))
      · have hge : g n = gapSeq (n + 1) := heq
        rw [hge]
        exact hlast
      · -- Pigeonhole: `n + 2` disjoint intervals cannot all be hit by `n + 1` programs `e ≤ n`.
        exfalso
        have hall2 : ∀ j ∈ Finset.range (n + 2), hasHit (n, gapSeq j) = true := by
          intro j hj
          have hlt : j < n + 2 := Finset.mem_range.mp hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
          · exact hall j h1
          · exact hlast
        have hex : ∀ j ∈ Finset.range (n + 2),
            ∃ e ≤ n, ∃ m, gapSeq j < m ∧ m ≤ r (gapSeq j) ∧
              Φ.cost (ofNat Code e) n = Part.some m := fun j hj =>
          (hhasHit_iff n (gapSeq j)).mp (hall2 j hj)
        classical
        choose ev hev_le mv hmv_gt hmv_le hmv_cost using hex
        let fn : ℕ → ℕ := fun j => if hj : j ∈ Finset.range (n + 2) then ev j hj else 0
        have hfn : ∀ j (hj : j ∈ Finset.range (n + 2)), fn j = ev j hj := fun j hj => by
          simp only [fn, hj, ↓reduceDIte]
        have hmaps : Set.MapsTo fn (Finset.range (n + 2) : Set ℕ)
            (Finset.range (n + 1) : Set ℕ) := by
          intro j hj
          have hj' : j ∈ Finset.range (n + 2) := hj
          rw [Finset.mem_coe, Finset.mem_range, hfn j hj']
          exact Nat.lt_succ_of_le (hev_le j hj')
        have hinj : Set.InjOn fn (Finset.range (n + 2) : Set ℕ) := by
          intro i hi j hj hij
          have hi' : i ∈ Finset.range (n + 2) := hi
          have hj' : j ∈ Finset.range (n + 2) := hj
          rw [hfn i hi', hfn j hj'] at hij
          by_contra hne
          have hmeq : mv i hi' = mv j hj' := by
            have h1 := hmv_cost i hi'
            have h2 := hmv_cost j hj'
            rw [hij] at h1
            exact Part.some_inj.mp (h1.symm.trans h2)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hsep := hgap_sep i j hlt
            have := hmv_le i hi'
            have := hmv_gt j hj'
            omega
          · have hsep := hgap_sep j i hgt
            have := hmv_le j hj'
            have := hmv_gt i hi'
            omega
        have hcard := Finset.card_le_card_of_injOn fn hmaps hinj
        simp only [Finset.card_range] at hcard
        omega
  refine ⟨g, hg, funext fun f => propext ⟨?_, ?_⟩⟩
  · exact BlumClass.mono (Filter.Eventually.of_forall fun n => hr_ge (g n))
  · intro hf
    obtain ⟨c, hc, N, hN⟩ := (blumClass_iff Φ (fun n => r (g n)) f).mp hf
    refine (blumClass_iff Φ g f).mpr ⟨c, hc, max N (encode c), fun n hn => ?_⟩
    obtain ⟨m, hmr, hcost⟩ := hN n (le_trans (le_max_left _ _) hn)
    refine ⟨m, ?_, hcost⟩
    by_contra hgt
    have hkm : g n < m := Nat.lt_of_not_ge hgt
    have hhit : hasHit (n, g n) = true := (hhasHit_iff n (g n)).mpr
      ⟨encode c, le_trans (le_max_right _ _) hn, m, hkm, hmr, by rwa [ofNat_encode]⟩
    rw [hg_miss n] at hhit
    exact Bool.false_ne_true hhit

end Cslib.Decidability
