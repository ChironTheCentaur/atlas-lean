/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitS0

@[expose] public section

/-!
# The sparse terms of the captureB orbit certificate as orbit sums

The terms of the certificate other than the dense sum of squares (Gram terms, weights, products,
multipliers, the constant and the remainder) are products of two short polynomials in the
padded coordinates `ŷ`. A monomial is a *slot code*: `k` base-`128` digits, each an index `≤ 96`
(`96` is the constant `1`). A product of a `k`-slot and an `l`-slot code is the `(k + l)`-slot
code `p + 128ᵏ q`.

Each raw term of degree `≤ 4` carries a *route* (an orbit index `o`, a stored element `w` and a
sign): its monomial, sorted, is the image of the orbit representative `rep o` under `w`. The
kernel accumulates the signed coefficients per orbit in a depth-13 tree, so the Reynolds sum of
all terms is `Σ_o acc_o · orbE (rep o)` (`fsum_accT`).
-/

open Finset

namespace D4Packing.Capture.Files

open OrbitSum

/-! ### Slot codes -/

/-- The first `k` base-`128` digits of `p`. -/
def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, p => p % 128 :: digs k (p / 128)

lemma digs_add (k l p q : ℕ) (hp : p < 128 ^ k) :
    digs (k + l) (p + 128 ^ k * q) = digs k p ++ digs l q := by
  induction k generalizing p with
  | zero =>
    have : p = 0 := by simpa using hp
    subst this; simp [digs]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by omega, digs, digs, List.cons_append]
    have h1 : (p + 128 ^ (k + 1) * q) % 128 = p % 128 := by
      rw [pow_succ, mul_comm (128 ^ k) 128, mul_assoc]; omega
    have h2 : (p + 128 ^ (k + 1) * q) / 128 = p / 128 + 128 ^ k * q := by
      rw [pow_succ, mul_comm (128 ^ k) 128, mul_assoc]; omega
    rw [h1, h2, ih _ (by rw [pow_succ] at hp; omega)]

lemma dec_eq_digs (e : ℕ) : dec e = digs 4 e := by
  simp only [dec, digs, Nat.div_div_eq_div_mul]

/-- The monomial of a `k`-slot code. -/
def evK (k p : ℕ) (z : Fin 96 → ℝ) : ℝ := evL (digs k p) z

/-- A signed coefficient `(neg, mag)`. -/
def sv (neg : Bool) (mag : ℕ) : ℤ := cond neg (-(mag : ℤ)) mag

/-- A polynomial in `k`-slot codes: terms `(code, neg, mag)`. -/
abbrev TPoly := List (ℕ × Bool × ℕ)

/-- Its value. -/
noncomputable def evPK (k : ℕ) (P : TPoly) (z : Fin 96 → ℝ) : ℝ :=
  (P.map fun t => (sv t.2.1 t.2.2 : ℝ) * evK k t.1 z).sum

/-- The raw terms of the product of a `k`-slot and another polynomial. -/
def rawG (k : ℕ) (P Q : TPoly) : TPoly :=
  P.flatMap fun t => Q.map fun s => (t.1 + 128 ^ k * s.1, xor t.2.1 s.2.1, t.2.2 * s.2.2)

lemma sv_xor (a b : Bool) (m n : ℕ) : sv (xor a b) (m * n) = sv a m * sv b n := by
  cases a <;> cases b <;> simp [sv]

theorem evPK_rawG (k l : ℕ) (P Q : TPoly) (hP : ∀ t ∈ P, t.1 < 128 ^ k) (z : Fin 96 → ℝ) :
    evPK (k + l) (rawG k P Q) z = evPK k P z * evPK l Q z := by
  induction P with
  | nil => simp [evPK, rawG]
  | cons t P ih =>
    have ih' := ih fun t' ht' => hP t' (List.mem_cons_of_mem _ ht')
    simp only [evPK, rawG, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih' ⊢
    rw [ih', add_mul]
    congr 1
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, evK, digs_add _ _ _ _ (hP t (List.mem_cons_self ..)), evL,
      List.map_append, List.prod_append, sv_xor]
    push_cast; ring

/-! ### The orbit accumulator -/

/-- A binary tree of `(pos, neg)` accumulators. -/
inductive AT where
  /-- A leaf. -/
  | lf (p n : ℕ)
  /-- A node. -/
  | nd (l r : AT)

/-- The zero tree of depth `d`. -/
def AT.zero : ℕ → AT
  | 0 => .lf 0 0
  | d + 1 => .nd (AT.zero d) (AT.zero d)

/-- The leaf at index `i` (low bits of `i` choose the branch first). -/
def AT.get : ℕ → AT → ℕ → ℕ × ℕ :=
  fun d => Nat.rec (motive := fun _ => AT → ℕ → ℕ × ℕ)
    (fun t _ => AT.casesOn (motive := fun _ => ℕ × ℕ) t (fun a b => (a, b)) (fun _ _ => (0, 0)))
    (fun _ ih t i => AT.casesOn (motive := fun _ => ℕ × ℕ) t (fun _ _ => (0, 0))
      (fun l r => cond (Nat.beq (Nat.land i 1) 0) (ih l (Nat.shiftRight i 1))
        (ih r (Nat.shiftRight i 1)))) d

/-- Add `±m` at index `i`. -/
def AT.upd : ℕ → AT → ℕ → Bool → ℕ → AT :=
  fun d => Nat.rec (motive := fun _ => AT → ℕ → Bool → ℕ → AT)
    (fun t _ s m => AT.casesOn (motive := fun _ => AT) t
      (fun a b => cond s (.lf a (Nat.add b m)) (.lf (Nat.add a m) b)) (fun l r => .nd l r))
    (fun _ ih t i s m => AT.casesOn (motive := fun _ => AT) t (fun a b => .lf a b)
      (fun l r => cond (Nat.beq (Nat.land i 1) 0) (.nd (ih l (Nat.shiftRight i 1) s m) r)
        (.nd l (ih r (Nat.shiftRight i 1) s m)))) d

/-- A tree has depth `d` everywhere. -/
def AT.Full : ℕ → AT → Prop
  | 0, .lf _ _ => True
  | d + 1, .nd l r => AT.Full d l ∧ AT.Full d r
  | _, _ => False

lemma AT.zero_full (d : ℕ) : (AT.zero d).Full d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

lemma AT.zero_get (d i : ℕ) : (AT.zero d).get d i = (0, 0) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    show cond _ ((AT.zero d).get d _) ((AT.zero d).get d _) = _
    simp only [ih]; cases Nat.beq _ _ <;> rfl

lemma land_one (i : ℕ) : Nat.land i 1 = i % 2 := by
  have := Nat.and_two_pow_sub_one_eq_mod i 1; simpa using this

lemma AT.upd_full (d : ℕ) (t : AT) (ht : t.Full d) (i : ℕ) (s : Bool) (m : ℕ) :
    (t.upd d i s m).Full d := by
  induction d generalizing t i with
  | zero =>
    cases t with
    | lf a b => cases s <;> trivial
    | nd l r => exact ht.elim
  | succ d ih =>
    cases t with
    | lf a b => exact ht.elim
    | nd l r =>
      show (cond _ (AT.nd _ r) (AT.nd l _)).Full (d + 1)
      cases Nat.beq _ _
      · exact ⟨ht.1, ih r ht.2 _⟩
      · exact ⟨ih l ht.1 _, ht.2⟩

/-- `dZ` of an accumulator leaf. -/
lemma AT.get_upd (d : ℕ) (t : AT) (ht : t.Full d) (i j : ℕ) (hi : i < 2 ^ d) (hj : j < 2 ^ d)
    (s : Bool) (m : ℕ) :
    dZ ((t.upd d i s m).get d j) = dZ (t.get d j) + if i = j then sv s m else 0 := by
  induction d generalizing t i j with
  | zero =>
    have hi0 : i = 0 := by simpa using hi
    have hj0 : j = 0 := by simpa using hj
    subst hi0; subst hj0
    cases t with
    | lf a b => cases s <;> simp [AT.upd, AT.get, dZ, sv] <;> ring
    | nd l r => exact ht.elim
  | succ d ih =>
    cases t with
    | lf a b => exact ht.elim
    | nd l r =>
      have hi2 : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
      have hj2 : j / 2 < 2 ^ d := by rw [pow_succ] at hj; omega
      have hge : ∀ t' : AT, t'.get (d + 1) j = (match t' with
          | .lf _ _ => (0, 0)
          | .nd l' r' => cond (Nat.beq (j % 2) 0) (l'.get d (j / 2)) (r'.get d (j / 2))) := by
        intro t'; cases t' <;> simp only [AT.get, land_one, Nat.shiftRight_eq_div_pow, pow_one] <;> rfl
      have hue : (AT.nd l r).upd (d + 1) i s m = cond (Nat.beq (i % 2) 0)
          (.nd (l.upd d (i / 2) s m) r) (.nd l (r.upd d (i / 2) s m)) := by
        simp only [AT.upd, land_one, Nat.shiftRight_eq_div_pow, pow_one]; rfl
      rw [hue, hge, hge]
      have key : (i = j) ↔ (i % 2 = j % 2 ∧ i / 2 = j / 2) := by omega
      rcases Nat.mod_two_eq_zero_or_one i with hi' | hi' <;>
        rcases Nat.mod_two_eq_zero_or_one j with hj' | hj' <;>
        simp only [hi', hj', Nat.beq_refl, cond_true, cond_false,
          show Nat.beq 1 0 = false from rfl]
      · rw [ih l ht.1 _ _ hi2 hj2]; congr 1; simp only [key, hi', hj', true_and]
      · have : i ≠ j := by omega
        simp [this]
      · have : i ≠ j := by omega
        simp [this]
      · rw [ih r ht.2 _ _ hi2 hj2]; congr 1; simp only [key, hi', hj', true_and]

/-! ### Routed terms -/

/-- The entry `sorted code + 2²⁸ s + 2²⁹ w` of a `4`-slot monomial `m` with route word
`rw = o + 2¹³ (s + 2 w)`. -/
def entOf (m rw : ℕ) : ℕ :=
  Nat.add (encL (net (dg0 m) (dg1 m) (dg2 m) (dg3 m))) (Nat.mul 268435456 (Nat.shiftRight rw 13))

/-- The orbit index of a route word. -/
def oOf (rw : ℕ) : ℕ := Nat.land rw 8191

/-- The rep code at orbit index `o` of a rep tree. -/
def repAt (RT : NT) (o : ℕ) : ℕ := (NT.get 13 RT o).1

/-- The route check of a monomial: `o < NO`, the rep is sorted, and `m` sorted is its image. -/
def routeOK (RT : NT) (NO m rw : ℕ) : Bool :=
  Nat.blt (oOf rw) NO && repOK (repAt RT (oOf rw)) && entOK (repAt RT (oOf rw)) (entOf m rw)

lemma oOf_eq (rw : ℕ) : oOf rw = rw % 8192 := by
  have := Nat.and_two_pow_sub_one_eq_mod rw 13; simpa [oOf] using this

lemma encL_net_lt (m : ℕ) : encL (net (dg0 m) (dg1 m) (dg2 m) (dg3 m)) < 2 ^ 28 := by
  obtain ⟨h0, h1, h2, h3⟩ := dg_lt m
  rw [net_eq]; simp only [encL, Nat.add_eq, Nat.mul_eq]; omega

lemma codeK_entOf (m rw : ℕ) : codeK (entOf m rw) = encL (net (dg0 m) (dg1 m) (dg2 m) (dg3 m)) := by
  have h := encL_net_lt m
  simp only [codeK, entOf, Nat.add_eq, Nat.mul_eq]
  show (_ + 268435456 * _) % 268435456 = _
  omega

lemma orbE_perm {l l' : List ℕ} (h : l.Perm l') (z : Fin 96 → ℝ) : orbE l z = orbE l' z := by
  unfold orbE; exact Finset.sum_congr rfl fun k _ => evL_perm h _

/-- **A routed term** has the orbit sum of its rep, times its sign. -/
theorem orbE_route {RT : NT} {NO m rw : ℕ} (h : routeOK RT NO m rw = true) (z : Fin 96 → ℝ) :
    orbE (digs 4 m) z = sgnR (sbK (entOf m rw)) * orbE (dec (repAt RT (oOf rw))) z := by
  simp only [routeOK, Bool.and_eq_true] at h
  obtain ⟨w, hp, hs⟩ := entOK_spec h.1.2 h.2
  rw [← hs, ← reyn_route w _ _ hp]
  apply orbE_perm
  rw [codeK_entOf]
  obtain ⟨h0, h1, h2, h3⟩ := dg_lt m
  rw [net_eq, dec_encL (by omega) (by omega) (by omega) (by omega), ← net_eq, ← dec_eq_digs,
    dec_dg]
  exact (net_perm _ _ _ _).symm

/-- Accumulate the terms of a `4`-slot polynomial, scaled by `±N`, along their route words. -/
def accT (RT : NT) (NO : ℕ) (negw : Bool) (N : ℕ) : TPoly → List ℕ → AT → Bool × AT :=
  fun P => List.rec (motive := fun _ => List ℕ → AT → Bool × AT) (fun _ acc => (true, acc))
    (fun t _ ih rs acc => List.casesOn (motive := fun _ => Bool × AT) rs (false, acc)
      (fun rw rs' =>
        let acc' := acc.upd 13 (oOf rw) (xor (xor t.2.1 negw) (sbK (entOf t.1 rw))) (Nat.mul N t.2.2)
        let res := ih rs' acc'
        (routeOK RT NO t.1 rw && res.1, res.2))) P

/-- The orbit form of an accumulator: `Σ_{o < NO} acc_o · orbE (rep o)`. -/
noncomputable def fsum (RT : NT) (NO : ℕ) (acc : AT) (z : Fin 96 → ℝ) : ℝ :=
  ∑ o ∈ range NO, (dZ (acc.get 13 o) : ℝ) * orbE (dec (repAt RT o)) z

lemma fsum_upd (RT : NT) {NO : ℕ} (hNO : NO ≤ 8192) (acc : AT) (hacc : acc.Full 13) {o : ℕ}
    (ho : o < NO) (s : Bool) (m : ℕ) (z : Fin 96 → ℝ) :
    fsum RT NO (acc.upd 13 o s m) z = fsum RT NO acc z + (sv s m : ℝ) * orbE (dec (repAt RT o)) z := by
  unfold fsum
  rw [Finset.sum_congr rfl fun j hj => by
    rw [AT.get_upd 13 acc hacc o j (by norm_num; omega) (by simp at hj; norm_num; omega)]]
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single o]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_range.2 ho) h

lemma sgnR_xor (a b : Bool) : sgnR (xor a b) = sgnR a * sgnR b := by
  cases a <;> cases b <;> norm_num [sgnR]

lemma sv_eq (s : Bool) (m : ℕ) : (sv s m : ℝ) = sgnR s * m := by
  cases s <;> simp [sv, sgnR]

theorem fsum_accT (RT : NT) {NO : ℕ} (hNO : NO ≤ 8192) (negw : Bool) (N : ℕ) (P : TPoly)
    (rs : List ℕ) (acc : AT) (hacc : acc.Full 13) (h : (accT RT NO negw N P rs acc).1 = true)
    (z : Fin 96 → ℝ) :
    fsum RT NO (accT RT NO negw N P rs acc).2 z = fsum RT NO acc z +
      (sv negw N : ℝ) * (P.map fun t => (sv t.2.1 t.2.2 : ℝ) * orbE (digs 4 t.1) z).sum := by
  induction P generalizing rs acc with
  | nil => simp [accT]
  | cons t P ih =>
    cases rs with
    | nil => exact absurd h (by simp [accT])
    | cons rw rs =>
      have hdef : accT RT NO negw N (t :: P) (rw :: rs) acc =
          (routeOK RT NO t.1 rw && (accT RT NO negw N P rs (acc.upd 13 (oOf rw)
            (xor (xor t.2.1 negw) (sbK (entOf t.1 rw))) (Nat.mul N t.2.2))).1,
           (accT RT NO negw N P rs (acc.upd 13 (oOf rw)
            (xor (xor t.2.1 negw) (sbK (entOf t.1 rw))) (Nat.mul N t.2.2))).2) := rfl
      rw [hdef] at h ⊢
      simp only [Bool.and_eq_true] at h
      have hr := h.1
      have ho : oOf rw < NO := by
        simp only [routeOK, Bool.and_eq_true, bltK, decide_eq_true_iff] at hr; exact hr.1.1
      rw [ih _ _ (AT.upd_full 13 acc hacc _ _ _) h.2, fsum_upd RT hNO acc hacc ho, List.map_cons,
        List.sum_cons, orbE_route hr]
      simp only [sv_eq, sgnR_xor, Nat.mul_eq]
      push_cast
      ring

/-- The orbit sum of a `4`-slot polynomial, termwise. -/
lemma sum_evPK_famW (P : TPoly) (z : Fin 96 → ℝ) :
    ∑ k : Fin 1152, evPK 4 P (famW k z) =
      (P.map fun t => (sv t.2.1 t.2.2 : ℝ) * orbE (digs 4 t.1) z).sum := by
  unfold evPK orbE evK
  induction P with
  | nil => simp
  | cons t P ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]

/-! ### Dead orbits and the final per-orbit check -/

lemma lt_of_repOK {r : ℕ} (h : repOK r = true) : r < 2 ^ 28 := by
  simp only [repOK, Bool.and_eq_true, beqK, decide_eq_true_iff] at h
  rw [← h.1]; exact encL_net_lt r

/-- **A dead orbit**: if `r` is its own image under a stored element with sign `−1`, its orbit
sum vanishes. -/
theorem orbE_dead {r w : ℕ} (hr : repOK r = true)
    (h : entOK r (Nat.add r (Nat.add 268435456 (Nat.mul 536870912 w))) = true) (z : Fin 96 → ℝ) :
    orbE (dec r) z = 0 := by
  obtain ⟨v, hp, hs⟩ := entOK_spec hr h
  have hlt := lt_of_repOK hr
  have hc : codeK (Nat.add r (Nat.add 268435456 (Nat.mul 536870912 w))) = r := by
    simp only [codeK, Nat.add_eq, Nat.mul_eq]; show (_ : ℕ) % 268435456 = r; omega
  have hb : sbK (Nat.add r (Nat.add 268435456 (Nat.mul 536870912 w))) = true := by
    simp only [sbK, testBitK, Nat.add_eq, Nat.mul_eq]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_iff]; omega
  rw [hc] at hp; rw [hb] at hs
  have := reyn_route v _ _ hp z
  rw [hs] at this; norm_num [sgnR] at this; linarith

/-- The final walk over the orbits `o = 0, 1, …`: the rep tree agrees with the S0 groups, and each
orbit is live with `±N · value + acc_o = 0`, or dead with a witness. -/
def finW (RT : NT) (acc : AT) (negS : Bool) (NS : ℕ) :
    List (((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ) → ℕ → Bool :=
  fun L => List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun x _ ih o =>
      let r := repAt RT o; let a := acc.get 13 o; let v := x.1.2
      Nat.beq r x.1.1.1 &&
        cond (Nat.beq x.2 0)
          (Nat.beq (Nat.add (cond negS (Nat.mul NS v.2) (Nat.mul NS v.1)) a.1)
            (Nat.add (cond negS (Nat.mul NS v.1) (Nat.mul NS v.2)) a.2))
          (repOK r && entOK r (Nat.add r (Nat.add 268435456 (Nat.mul 536870912 (Nat.sub x.2 1))))) &&
        ih (Nat.succ o)) L

theorem finW_spec (RT : NT) (acc : AT) (negS : Bool) (NS : ℕ)
    (L : List (((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ)) (o : ℕ) (h : finW RT acc negS NS L o = true)
    (z : Fin 96 → ℝ) :
    (sv negS NS : ℝ) * (L.map fun x => ((x.1.2.1 : ℝ) - x.1.2.2) * orbE (dec x.1.1.1) z).sum +
      ∑ j ∈ Ico o (o + L.length), (dZ (acc.get 13 j) : ℝ) * orbE (dec (repAt RT j)) z = 0 := by
  induction L generalizing o with
  | nil => simp
  | cons x L ih =>
    have hdef : finW RT acc negS NS (x :: L) o = (Nat.beq (repAt RT o) x.1.1.1 &&
        cond (Nat.beq x.2 0)
          (Nat.beq (Nat.add (cond negS (Nat.mul NS x.1.2.2) (Nat.mul NS x.1.2.1)) (acc.get 13 o).1)
            (Nat.add (cond negS (Nat.mul NS x.1.2.1) (Nat.mul NS x.1.2.2)) (acc.get 13 o).2))
          (repOK (repAt RT o) && entOK (repAt RT o) (Nat.add (repAt RT o)
            (Nat.add 268435456 (Nat.mul 536870912 (Nat.sub x.2 1))))) &&
        finW RT acc negS NS L (Nat.succ o)) := rfl
    rw [hdef, Bool.and_eq_true, Bool.and_eq_true, beqK, decide_eq_true_iff] at h
    obtain ⟨⟨hr, hc⟩, hL⟩ := h
    have ih' := ih _ hL
    rw [List.length_cons, Finset.sum_eq_sum_Ico_succ_bot (by omega), List.map_cons, List.sum_cons]
    rw [show o + (L.length + 1) = Nat.succ o + L.length by omega]
    have key : ((sv negS NS : ℝ) * (((x.1.2.1 : ℝ) - x.1.2.2)) + dZ (acc.get 13 o)) *
        orbE (dec x.1.1.1) z = 0 := by
      by_cases hd : x.2 = 0
      · rw [show Nat.beq x.2 0 = true by rw [beqK]; simp [hd], Bool.cond_true, beqK, decide_eq_true_iff] at hc
        have : (sv negS NS : ℝ) * (((x.1.2.1 : ℝ) - x.1.2.2)) + dZ (acc.get 13 o) = 0 := by
          cases negS <;> simp only [sv, dZ, Bool.cond_true, Bool.cond_false, Nat.add_eq, Nat.mul_eq] at hc ⊢ <;>
            have hc' := congrArg (fun n : ℕ => (n : ℝ)) hc <;> push_cast at hc' ⊢ <;> linarith
        rw [this, zero_mul]
      · rw [show Nat.beq x.2 0 = false by rw [beqK]; simp [hd], Bool.cond_false, Bool.and_eq_true] at hc
        rw [← hr, orbE_dead hc.1 hc.2, mul_zero]
    rw [hr]
    linear_combination key + ih'

/-- **The final check.** If the walk passes over all `NO` orbits, the S0 orbit form and the
accumulator cancel. -/
theorem final_cancel (RT : NT) (acc : AT) (negS : Bool) (NS NO : ℕ)
    (L : List (((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ)) (hL : L.length = NO) (h : finW RT acc negS NS L 0 = true)
    (z : Fin 96 → ℝ) :
    (sv negS NS : ℝ) * (L.map fun x => ((x.1.2.1 : ℝ) - x.1.2.2) * orbE (dec x.1.1.1) z).sum +
      fsum RT NO acc z = 0 := by
  have := finW_spec RT acc negS NS L 0 h z
  rwa [zero_add, hL, ← Finset.range_eq_Ico] at this

end D4Packing.Capture.Files
