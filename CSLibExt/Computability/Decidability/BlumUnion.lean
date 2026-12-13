/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Blum

/-!
# Blum's union theorem

This file proves Blum's union theorem (Blum 1967, Theorem 3; McCreight–Meyer 1969) for an
arbitrary `BlumMeasure`: for every uniformly computable nondecreasing sequence `t : ℕ → ℕ → ℕ` of
total bounds, there exists a total computable bound `g : ℕ → ℕ` whose Blum complexity class equals
the union `⋃ i, BlumClass Φ (t i)`.

## Proof overview

Requirements are natural numbers `r : ℕ`, where `r.unpair.1` encodes a program `c` and `r` itself
indexes the bound `t r`. At stage `n`, we maintain a bitmask `mask n : ℕ` encoding the finite set
of already cancelled requirements and choose the least `r < n` such that bit `r` of `mask n` is
clear and program `r.unpair.1` does not halt within cost `t r n` on input `n`. If such an `r`
exists, we set `j n = r`, `g n = t r n`, and set bit `r` in `mask (n + 1)`; otherwise we set
`j n = n`, `g n = t n n`, and leave `mask (n + 1) = mask n`.

* Each `r` is cancelled at most once, so `j n → ∞` as `n → ∞`, which gives `t i n ≤ g n`
  eventually for every `i`.
* Conversely, if a program `c` has cost `≤ g n` for all `n ≥ N`, let `r = Nat.pair (encode c) N`.
  Since `N ≤ r`, requirement `r` can never be cancelled at any stage `n` (as picking `r` requires
  `r < n`, hence `N ≤ n`, where `g n = t r n` contradicts `r`'s eligibility). Once `n > r` is
  also large enough that `r ≤ j n`, `r` cannot be eligible at `n`, so `Φ.cost c n ≤ t r n`.

## References

* M. Blum, *A machine-independent theory of the complexity of recursive functions*,
  Journal of the ACM 14 (1967), 322–336, Theorem 3.
* E. M. McCreight and A. R. Meyer, *Classes of computable functions defined by bounds on
  computation*, STOC (1969), 79–88.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability

open Encodable Denumerable
open Nat.Partrec (Code)

private lemma natRec_or_eq_true (p : ℕ → Bool) (k : ℕ) :
    Nat.rec (motive := fun _ => Bool) false (fun m acc => acc || p m) k = true ↔
      ∃ m < k, p m = true := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨m, hm, hp⟩ | hp)
      · exact ⟨m, Nat.lt_succ_of_lt hm, hp⟩
      · exact ⟨k, Nat.lt_succ_self k, hp⟩
    · rintro ⟨m, hm, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact Or.inl ⟨m, hlt, hp⟩
      · exact Or.inr hp

private lemma t_mono {t : ℕ → ℕ → ℕ} (hmono : ∀ i n, t i n ≤ t (i + 1) n)
    {i j : ℕ} (hij : i ≤ j) (n : ℕ) : t i n ≤ t j n := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hmono _ n)

private lemma primrec_twoPow : Primrec (fun r : ℕ => 2 ^ r) := by
  refine (Primrec.nat_rec₁ 1 (Primrec.to₂ (Primrec.nat_add.comp Primrec.snd Primrec.snd))).of_eq ?_
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    change Nat.rec 1 (fun _ acc => acc + acc) r + Nat.rec 1 (fun _ acc => acc + acc) r =
      2 ^ (r + 1)
    rw [ih, pow_succ, Nat.mul_two]

private def ltB (a b : ℕ) : Bool :=
  if a < b then true else false

private lemma primrec_ltB : Primrec₂ ltB :=
  Primrec.ite Primrec.nat_lt (Primrec.const true) (Primrec.const false)

private def hasBitB (mask r : ℕ) : Bool :=
  if mask / 2 ^ r % 2 = 1 then true else false

private lemma primrec_hasBitB : Primrec₂ hasBitB :=
  Primrec.ite
    (Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst (primrec_twoPow.comp Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1))
    (Primrec.const true) (Primrec.const false)

private lemma bit_add_two_pow {mask r k : ℕ} (h0 : mask / 2 ^ r % 2 = 0) :
    (mask + 2 ^ r) / 2 ^ k % 2 = if k = r then 1 else mask / 2 ^ k % 2 := by
  split_ifs with hkr
  · subst hkr
    rw [Nat.add_div_right _ (Nat.two_pow_pos _)]
    omega
  · rcases lt_or_gt_of_ne hkr with hlt | hgt
    · have hpow : 2 ^ r = 2 ^ (r - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      have heven : 2 ∣ 2 ^ (r - k) := dvd_pow_self 2 (by omega)
      obtain ⟨q, hq⟩ := heven
      rw [hq]
      omega
    · have hpow1 : 2 ^ k = 2 ^ (r + 1) * 2 ^ (k - (r + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hgt]
      rw [hpow1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      suffices h : (mask + 2 ^ r) / 2 ^ (r + 1) = mask / 2 ^ (r + 1) by rw [h]
      have hdiv2 : mask / 2 ^ (r + 1) = (mask / 2 ^ r) / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have h2 : 2 * (mask / 2 ^ (r + 1)) = mask / 2 ^ r := by
        rw [hdiv2]
        have := Nat.div_add_mod (mask / 2 ^ r) 2
        omega
      have hdecomp : mask = 2 ^ (r + 1) * (mask / 2 ^ (r + 1)) + mask % 2 ^ r := by
        calc
          mask = 2 ^ r * (mask / 2 ^ r) + mask % 2 ^ r := (Nat.div_add_mod mask (2 ^ r)).symm
          _ = 2 ^ r * (2 * (mask / 2 ^ (r + 1))) + mask % 2 ^ r := by rw [h2]
          _ = 2 ^ (r + 1) * (mask / 2 ^ (r + 1)) + mask % 2 ^ r := by
            rw [← Nat.mul_assoc, pow_succ]
      have hrem_lt : mask % 2 ^ r + 2 ^ r < 2 ^ (r + 1) := by
        have hlt2 := Nat.mod_lt mask (Nat.two_pow_pos r)
        have h3 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
        omega
      have hadd : mask + 2 ^ r =
          (mask % 2 ^ r + 2 ^ r) + 2 ^ (r + 1) * (mask / 2 ^ (r + 1)) := by
        omega
      rw [hadd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (r + 1)),
        Nat.div_eq_of_lt hrem_lt, Nat.zero_add]

private lemma hasBitB_add_two_pow {mask r k : ℕ} (hfalse : hasBitB mask r = false) :
    hasBitB (mask + 2 ^ r) k = if k = r then true else hasBitB mask k := by
  have h0 : mask / 2 ^ r % 2 = 0 := by
    by_cases h : mask / 2 ^ r % 2 = 1
    · simp [hasBitB, h] at hfalse
    · omega
  simp only [hasBitB, bit_add_two_pow h0]
  split_ifs <;> simp_all

private def costLeP (d : ℕ → Bool) (p : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun m acc => acc || d (Nat.pair p.unpair.1.unpair.1 (Nat.pair p.unpair.1.unpair.2 m)))
    (p.unpair.2 + 1)

private lemma computable_costLeP {d : ℕ → Bool} (hd : Computable d) :
    Computable (costLeP d) := by
  refine Computable.nat_rec
    (h := fun (p : ℕ) (q : ℕ × Bool) =>
      q.2 || d (Nat.pair p.unpair.1.unpair.1 (Nat.pair p.unpair.1.unpair.2 q.1)))
    (Computable.succ.comp (Primrec.snd.comp Primrec.unpair).to_comp)
    (Computable.const false) ?_
  have he : Computable (fun x : ℕ × (ℕ × Bool) => x.1.unpair.1.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp.comp
      Computable.fst
  have hn : Computable (fun x : ℕ × (ℕ × Bool) => x.1.unpair.1.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp.comp
      Computable.fst
  have hpair1 : Computable (fun x : ℕ × (ℕ × Bool) => Nat.pair x.1.unpair.1.unpair.2 x.2.1) :=
    Primrec₂.natPair.to_comp.comp hn (Computable.fst.comp Computable.snd)
  have hpair2 : Computable (fun x : ℕ × (ℕ × Bool) =>
      Nat.pair x.1.unpair.1.unpair.1 (Nat.pair x.1.unpair.1.unpair.2 x.2.1)) :=
    Primrec₂.natPair.to_comp.comp he hpair1
  exact Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) (hd.comp hpair2)

private def eligP (d : ℕ → Bool) (t : ℕ → ℕ → ℕ) (p : ℕ) : Bool :=
  !(hasBitB p.unpair.1.unpair.2 p.unpair.2) &&
    !(costLeP d (Nat.pair (Nat.pair p.unpair.2.unpair.1 p.unpair.1.unpair.1)
      (t p.unpair.2 p.unpair.1.unpair.1)))

private lemma computable_eligP {d : ℕ → Bool} {t : ℕ → ℕ → ℕ}
    (hd : Computable d) (ht : Computable₂ t) :
    Computable (eligP d t) := by
  have hn : Computable (fun p : ℕ => p.unpair.1.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have hmask : Computable (fun p : ℕ => p.unpair.1.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have hr : Computable (fun p : ℕ => p.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp
  have he : Computable (fun p : ℕ => p.unpair.2.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp
  have hbit : Computable (fun p : ℕ => hasBitB p.unpair.1.unpair.2 p.unpair.2) :=
    primrec_hasBitB.to_comp.comp hmask hr
  have htr : Computable (fun p : ℕ => t p.unpair.2 p.unpair.1.unpair.1) :=
    ht.comp hr hn
  have hcl : Computable (fun p : ℕ =>
      costLeP d (Nat.pair (Nat.pair p.unpair.2.unpair.1 p.unpair.1.unpair.1)
        (t p.unpair.2 p.unpair.1.unpair.1))) :=
    (computable_costLeP hd).comp
      (Primrec₂.natPair.to_comp.comp (Primrec₂.natPair.to_comp.comp he hn) htr)
  exact Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp hbit)
    (Primrec.not.to_comp.comp hcl)

private def pickAux (elig : ℕ → ℕ → ℕ → Bool) (n mask k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) n
    (fun r acc => cond (ltB acc n) acc (cond (elig n mask r) r n)) k

private def pickP (d : ℕ → Bool) (t : ℕ → ℕ → ℕ) (p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) p.unpair.1
    (fun r acc => cond (ltB acc p.unpair.1) acc (cond (eligP d t (Nat.pair p r)) r p.unpair.1))
    p.unpair.1

private lemma computable_pickP {d : ℕ → Bool} {t : ℕ → ℕ → ℕ}
    (hd : Computable d) (ht : Computable₂ t) :
    Computable (pickP d t) := by
  have hn : Computable (fun p : ℕ => p.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).to_comp
  refine Computable.nat_rec
    (h := fun (p : ℕ) (q : ℕ × ℕ) =>
      cond (ltB q.2 p.unpair.1) q.2 (cond (eligP d t (Nat.pair p q.1)) q.1 p.unpair.1))
    hn hn ?_
  have hn' : Computable (fun x : ℕ × (ℕ × ℕ) => x.1.unpair.1) := hn.comp Computable.fst
  have hr : Computable (fun x : ℕ × (ℕ × ℕ) => x.2.1) := Computable.fst.comp Computable.snd
  have hacc : Computable (fun x : ℕ × (ℕ × ℕ) => x.2.2) := Computable.snd.comp Computable.snd
  have hlt : Computable (fun x : ℕ × (ℕ × ℕ) => ltB x.2.2 x.1.unpair.1) :=
    primrec_ltB.to_comp.comp hacc hn'
  have hel : Computable (fun x : ℕ × (ℕ × ℕ) => eligP d t (Nat.pair x.1 x.2.1)) :=
    (computable_eligP hd ht).comp (Primrec₂.natPair.to_comp.comp Computable.fst hr)
  exact Computable.cond hlt hacc (Computable.cond hel hr hn')

private def maskSeq (d : ℕ → Bool) (t : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun m acc =>
      cond (ltB (pickP d t (Nat.pair m acc)) m)
        (acc + 2 ^ pickP d t (Nat.pair m acc)) acc) n

private lemma computable_maskSeq {d : ℕ → Bool} {t : ℕ → ℕ → ℕ}
    (hd : Computable d) (ht : Computable₂ t) :
    Computable (maskSeq d t) := by
  refine Computable.nat_rec
    (h := fun (_ : ℕ) (q : ℕ × ℕ) =>
      cond (ltB (pickP d t (Nat.pair q.1 q.2)) q.1)
        (q.2 + 2 ^ pickP d t (Nat.pair q.1 q.2)) q.2)
    Computable.id (Computable.const 0) ?_
  have hm : Computable (fun x : ℕ × (ℕ × ℕ) => x.2.1) := Computable.fst.comp Computable.snd
  have hacc : Computable (fun x : ℕ × (ℕ × ℕ) => x.2.2) := Computable.snd.comp Computable.snd
  have hp : Computable (fun x : ℕ × (ℕ × ℕ) => pickP d t (Nat.pair x.2.1 x.2.2)) :=
    (computable_pickP hd ht).comp (Primrec₂.natPair.to_comp.comp hm hacc)
  have hlt : Computable (fun x : ℕ × (ℕ × ℕ) => ltB (pickP d t (Nat.pair x.2.1 x.2.2)) x.2.1) :=
    primrec_ltB.to_comp.comp hp hm
  have hadd : Computable (fun x : ℕ × (ℕ × ℕ) =>
      x.2.2 + 2 ^ pickP d t (Nat.pair x.2.1 x.2.2)) :=
    Primrec.nat_add.to_comp.comp hacc (primrec_twoPow.to_comp.comp hp)
  exact Computable.cond hlt hadd hacc

private def chosenIdx (d : ℕ → Bool) (t : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  pickP d t (Nat.pair n (maskSeq d t n))

private lemma computable_chosenIdx {d : ℕ → Bool} {t : ℕ → ℕ → ℕ}
    (hd : Computable d) (ht : Computable₂ t) :
    Computable (chosenIdx d t) :=
  (computable_pickP hd ht).comp
    (Primrec₂.natPair.to_comp.comp Computable.id (computable_maskSeq hd ht))

private lemma pickAux_spec {elig : ℕ → ℕ → ℕ → Bool} {n mask k : ℕ}
    (hk : k ≤ n) (hlt : pickAux elig n mask k < n) :
    pickAux elig n mask k < k ∧ elig n mask (pickAux elig n mask k) = true := by
  induction k with
  | zero => simp [pickAux] at hlt
  | succ k ih =>
    have hstep : pickAux elig n mask (k + 1) =
        cond (ltB (pickAux elig n mask k) n) (pickAux elig n mask k)
          (cond (elig n mask k) k n) := rfl
    rw [hstep] at hlt ⊢
    by_cases hprev : pickAux elig n mask k < n
    · simp only [ltB, hprev, ↓reduceIte, Bool.cond_true] at hlt ⊢
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk) hprev
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · simp only [ltB, hprev, ↓reduceIte, Bool.cond_false] at hlt ⊢
      cases he : elig n mask k with
      | false =>
        rw [he] at hlt
        simp at hlt
      | true =>
        simp only [Bool.cond_true]
        exact ⟨Nat.lt_succ_self k, he⟩

private lemma pickAux_le_of_elig {elig : ℕ → ℕ → ℕ → Bool} {n mask k r : ℕ}
    (hk : k ≤ n) (hrk : r < k) (hel : elig n mask r = true) :
    pickAux elig n mask k ≤ r := by
  induction k with
  | zero => exact absurd hrk (Nat.not_lt_zero r)
  | succ k ih =>
    change cond (ltB (pickAux elig n mask k) n) (pickAux elig n mask k)
      (cond (elig n mask k) k n) ≤ r
    by_cases hprev : pickAux elig n mask k < n
    · simp only [ltB, hprev, ↓reduceIte, Bool.cond_true]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hrk with hlt | rfl
      · exact ih (Nat.le_of_succ_le hk) hlt
      · exact (pickAux_spec (Nat.le_of_succ_le hk) hprev).1.le
    · simp only [ltB, hprev, ↓reduceIte, Bool.cond_false]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hrk with hlt | rfl
      · have hle := ih (Nat.le_of_succ_le hk) hlt
        omega
      · simp [hel]

private lemma pickP_eq_pickAux (d : ℕ → Bool) (t : ℕ → ℕ → ℕ) (n mask : ℕ) :
    pickP d t (Nat.pair n mask) =
      pickAux (fun n' m' r => eligP d t (Nat.pair (Nat.pair n' m') r)) n mask n := by
  simp only [pickP, pickAux, Nat.unpair_pair]

private lemma pickP_spec {d : ℕ → Bool} {t : ℕ → ℕ → ℕ} {n mask : ℕ}
    (hlt : pickP d t (Nat.pair n mask) < n) :
    eligP d t (Nat.pair (Nat.pair n mask) (pickP d t (Nat.pair n mask))) = true := by
  rw [pickP_eq_pickAux] at hlt ⊢
  exact (pickAux_spec le_rfl hlt).2

private lemma hasBitB_maskSeq_iff (d : ℕ → Bool) (t : ℕ → ℕ → ℕ) (n r : ℕ) :
    hasBitB (maskSeq d t n) r = true ↔
      ∃ m < n, chosenIdx d t m = r ∧ r < m := by
  induction n with
  | zero =>
    simp [maskSeq, hasBitB]
  | succ n ih =>
    have hstep : maskSeq d t (n + 1) =
        cond (ltB (chosenIdx d t n) n)
          (maskSeq d t n + 2 ^ chosenIdx d t n) (maskSeq d t n) := rfl
    rw [hstep]
    by_cases hlt : chosenIdx d t n < n
    · simp only [ltB, hlt, ↓reduceIte, Bool.cond_true]
      have hel : eligP d t (Nat.pair (Nat.pair n (maskSeq d t n)) (chosenIdx d t n)) = true :=
        pickP_spec hlt
      have hbit0 : hasBitB (maskSeq d t n) (chosenIdx d t n) = false := by
        simp only [eligP, Nat.unpair_pair, Bool.and_eq_true, Bool.not_eq_true'] at hel
        exact hel.1
      rw [hasBitB_add_two_pow hbit0]
      split_ifs with heq
      · subst heq
        simp only [true_iff]
        exact ⟨n, Nat.lt_succ_self n, rfl, hlt⟩
      · rw [ih]
        constructor
        · rintro ⟨m, hm, hcm, hrm⟩
          exact ⟨m, Nat.lt_succ_of_lt hm, hcm, hrm⟩
        · rintro ⟨m, hm, hcm, hrm⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmn | rfl
          · exact ⟨m, hmn, hcm, hrm⟩
          · exact absurd hcm.symm heq
    · simp only [ltB, hlt, ↓reduceIte, Bool.cond_false, ih]
      constructor
      · rintro ⟨m, hm, hcm, hrm⟩
        exact ⟨m, Nat.lt_succ_of_lt hm, hcm, hrm⟩
      · rintro ⟨m, hm, hcm, hrm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmn | rfl
        · exact ⟨m, hmn, hcm, hrm⟩
        · rw [hcm] at hlt
          exact absurd hrm hlt

/-- **Blum's union theorem** (Blum 1967, Theorem 3; McCreight–Meyer 1969): for every Blum measure
`Φ` and every uniformly computable nondecreasing sequence `t : ℕ → ℕ → ℕ` of total bounds, there
exists a computable function `g : ℕ → ℕ` such that the union `⋃ i, BlumClass Φ (t i)` coincides
with `BlumClass Φ g`. -/
theorem blum_union :
    ∀ (Φ : BlumMeasure) (t : ℕ → ℕ → ℕ),
      Computable₂ t → (∀ i n, t i n ≤ t (i + 1) n) →
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ f : ℕ →. ℕ,
        (∃ i, BlumClass Φ (t i) f) ↔ BlumClass Φ g f := by
  intro Φ t ht hmono
  obtain ⟨d, hd, hdeq⟩ := ComputablePred.computable_iff.mp Φ.graph_decidable
  have hd_iff : ∀ e n m : ℕ, d (Nat.pair e (Nat.pair n m)) = true ↔
      Φ.cost (ofNat Code e) n = Part.some m := by
    intro e n m
    have h := congrFun hdeq (Nat.pair e (Nat.pair n m))
    simp only [Nat.unpair_pair] at h
    exact (iff_of_eq h).symm
  have hcostLe_iff : ∀ e n b, costLeP d (Nat.pair (Nat.pair e n) b) = true ↔
      ∃ m ≤ b, Φ.cost (ofNat Code e) n = Part.some m := by
    intro e n b
    have hrec : costLeP d (Nat.pair (Nat.pair e n) b) =
        Nat.rec (motive := fun _ => Bool) false
          (fun m acc => acc || d (Nat.pair e (Nat.pair n m))) (b + 1) := by
      simp only [costLeP, Nat.unpair_pair]
    rw [hrec]
    refine (natRec_or_eq_true (fun m => d (Nat.pair e (Nat.pair n m))) (b + 1)).trans ?_
    constructor
    · rintro ⟨m, hm, hdm⟩
      exact ⟨m, Nat.lt_succ_iff.mp hm, (hd_iff e n m).mp hdm⟩
    · rintro ⟨m, hm, hcost⟩
      exact ⟨m, Nat.lt_succ_of_le hm, (hd_iff e n m).mpr hcost⟩
  let g : ℕ → ℕ := fun n => t (chosenIdx d t n) n
  have hg : Computable g := ht.comp (computable_chosenIdx hd ht) Computable.id
  have hpick_unique : ∀ {m n r : ℕ}, m < n →
      chosenIdx d t m = r → r < m → chosenIdx d t n = r → r < n → False := by
    intro m n r hmn hcm hrm hcn hrn
    have hbit : hasBitB (maskSeq d t n) r = true :=
      (hasBitB_maskSeq_iff d t n r).mpr ⟨m, hmn, hcm, hrm⟩
    have hlt : chosenIdx d t n < n := hcn.symm ▸ hrn
    have hel : eligP d t (Nat.pair (Nat.pair n (maskSeq d t n)) r) = true := by
      rw [← hcn]
      exact pickP_spec hlt
    simp [eligP, hbit] at hel
  have hj_tendsto : ∀ i : ℕ, ∃ N, ∀ n, N ≤ n → i ≤ chosenIdx d t n := by
    intro i
    induction i with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨N₀, hN₀⟩ := ih
      by_cases hex : ∃ n₁, max N₀ (i + 1) ≤ n₁ ∧ chosenIdx d t n₁ = i
      · obtain ⟨n₁, hn₁, hjn₁⟩ := hex
        refine ⟨max N₀ (max (n₁ + 1) (i + 1)), fun n hn => ?_⟩
        have hle : i ≤ chosenIdx d t n := hN₀ n (le_trans (le_max_left _ _) hn)
        have hgt_i : i < n := lt_of_lt_of_le (Nat.lt_succ_self i)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
        have hgt_n₁ : i < n₁ := lt_of_lt_of_le (Nat.lt_succ_self i)
          (le_trans (le_max_right _ _) hn₁)
        have hlt_n : n₁ < n := lt_of_lt_of_le (Nat.lt_succ_self n₁)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
        have hne : chosenIdx d t n ≠ i := fun hjn =>
          hpick_unique hlt_n hjn₁ hgt_n₁ hjn hgt_i
        omega
      · refine ⟨max N₀ (i + 1), fun n hn => ?_⟩
        have hle : i ≤ chosenIdx d t n := hN₀ n (le_trans (le_max_left _ _) hn)
        have hne : chosenIdx d t n ≠ i := fun hjn => hex ⟨n, hn, hjn⟩
        omega
  refine ⟨g, hg, fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hf⟩
    obtain ⟨N, hN⟩ := hj_tendsto i
    exact hf.mono (Filter.eventually_atTop.mpr ⟨N, fun n hn => t_mono hmono (hN n hn) n⟩)
  · intro hf
    rw [blumClass_iff] at hf
    obtain ⟨c, hcf, N, hN⟩ := hf
    let r : ℕ := Nat.pair (encode c) N
    have hNr : N ≤ r := Nat.right_le_pair (encode c) N
    have hrunp : r.unpair.1 = encode c := by simp [r]
    have hnever : ∀ n, r < n → chosenIdx d t n ≠ r := by
      intro n hrn hcn
      have hlt : chosenIdx d t n < n := hcn.symm ▸ hrn
      have hel : eligP d t (Nat.pair (Nat.pair n (maskSeq d t n)) r) = true := by
        rw [← hcn]
        exact pickP_spec hlt
      have hNn : N ≤ n := le_trans hNr hrn.le
      obtain ⟨m, hmg, hcost⟩ := hN n hNn
      have hgn : g n = t r n := by simp [g, hcn]
      rw [hgn] at hmg
      have hcl_true : costLeP d (Nat.pair (Nat.pair r.unpair.1 n) (t r n)) = true := by
        rw [hcostLe_iff, hrunp, ofNat_encode]
        exact ⟨m, hmg, hcost⟩
      simp [eligP, hcl_true] at hel
    obtain ⟨M, hM⟩ := hj_tendsto r
    refine ⟨r, (blumClass_iff Φ (t r) f).mpr ⟨c, hcf, max M (r + 1), fun n hn => ?_⟩⟩
    have hrn : r < n := lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans (le_max_right _ _) hn)
    have hrj : r ≤ chosenIdx d t n := hM n (le_trans (le_max_left _ _) hn)
    have hbit0 : hasBitB (maskSeq d t n) r = false := by
      cases hb : hasBitB (maskSeq d t n) r with
      | false => rfl
      | true =>
        obtain ⟨m, _, hcm, hrm⟩ := (hasBitB_maskSeq_iff d t n r).mp hb
        exact absurd hcm (hnever m hrm)
    have hel_false : eligP d t (Nat.pair (Nat.pair n (maskSeq d t n)) r) = false := by
      cases he : eligP d t (Nat.pair (Nat.pair n (maskSeq d t n)) r) with
      | false => rfl
      | true =>
        have hle : chosenIdx d t n ≤ r := by
          change pickP d t (Nat.pair n (maskSeq d t n)) ≤ r
          rw [pickP_eq_pickAux]
          exact pickAux_le_of_elig le_rfl hrn he
        have heq : chosenIdx d t n = r := le_antisymm hle hrj
        exact absurd heq (hnever n hrn)
    have hcl_true : costLeP d (Nat.pair (Nat.pair r.unpair.1 n) (t r n)) = true := by
      simp only [eligP, Nat.unpair_pair, hbit0, Bool.not_false, Bool.true_and,
        Bool.not_eq_false'] at hel_false
      exact hel_false
    rw [hcostLe_iff, hrunp, ofNat_encode] at hcl_true
    exact hcl_true

end Cslib.Decidability
