/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitS0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitPoly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitCheckY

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

/-! ### Bridges: the forms of the certificate as slot polynomials in `Yq` -/

/-- A signed coefficient from an integer. -/
def iv (g : ℤ) : Bool × ℕ := (decide (g < 0), g.natAbs)

lemma sv_iv (g : ℤ) : sv (iv g).1 (iv g).2 = g := by
  unfold sv iv
  by_cases h : g < 0
  · simp only [h, decide_true, cond_true]; omega
  · simp only [h, decide_false, cond_false]; omega

/-- `g · P`. -/
def smulP (g : ℤ) (P : TPoly) : TPoly := P.map fun t => (t.1, xor (iv g).1 t.2.1, (iv g).2 * t.2.2)

lemma evPK_cons (k : ℕ) (t : ℕ × Bool × ℕ) (P : TPoly) (z : Fin 96 → ℝ) :
    evPK k (t :: P) z = (sv t.2.1 t.2.2 : ℝ) * evK k t.1 z + evPK k P z := by
  simp [evPK]

lemma evPK_nil (k : ℕ) (z : Fin 96 → ℝ) : evPK k [] z = 0 := by simp [evPK]

lemma evPK_append (k : ℕ) (P Q : TPoly) (z : Fin 96 → ℝ) :
    evPK k (P ++ Q) z = evPK k P z + evPK k Q z := by
  simp [evPK]

lemma evPK_flatMap {α : Type*} (k : ℕ) (L : List α) (F : α → TPoly) (z : Fin 96 → ℝ) :
    evPK k (L.flatMap F) z = (L.map fun a => evPK k (F a) z).sum := by
  induction L with
  | nil => simp [evPK]
  | cons a L ih => rw [List.flatMap_cons, evPK_append, ih, List.map_cons, List.sum_cons]

lemma evPK_map {α : Type*} (k : ℕ) (L : List α) (F : α → ℕ × Bool × ℕ) (z : Fin 96 → ℝ) :
    evPK k (L.map F) z = (L.map fun a => (sv (F a).2.1 (F a).2.2 : ℝ) * evK k (F a).1 z).sum := by
  simp [evPK, List.map_map]; rfl

lemma evPK_smul (k : ℕ) (g : ℤ) (P : TPoly) (z : Fin 96 → ℝ) :
    evPK k (smulP g P) z = g * evPK k P z := by
  induction P with
  | nil => simp [smulP, evPK]
  | cons t P ih =>
    simp only [smulP, List.map_cons] at ih ⊢
    rw [evPK_cons, evPK_cons, ih, sv_xor, sv_iv]; push_cast; ring

lemma evK_one {p : ℕ} (hp : p < 128) (z : Fin 96 → ℝ) : evK 1 p z = yh z p := by
  simp [evK, digs, evL, Nat.mod_eq_of_lt hp]

lemma yh_val (z : Fin 96 → ℝ) (c : Fin 96) : yh z c.val = z c := by simp [yh]

lemma yh_96 (z : Fin 96 → ℝ) : yh z 96 = 1 := by simp [yh]

/-- `ŷ_c + [d]`. -/
def linD (c : ℕ) (d : Bool) : TPoly := (c, false, 1) :: cond d [(96, false, 1)] []

lemma evPK_linD {c : ℕ} (hc : c < 128) (d : Bool) (z : Fin 96 → ℝ) :
    evPK 1 (linD c d) z = yh z c + if d then 1 else 0 := by
  cases d <;> simp [linD, evPK, sv, evK_one hc, evK_one (show 96 < 128 by norm_num), yh_96]

/-- `q (t − p/q)` for the form `a`: `−2q Σ_i ŷ_{4i} − p`. -/
def aP (p q : ℕ) : TPoly := (List.finRange 24).map (fun i => (4 * i.val, true, 2 * q)) ++ [(96, true, p)]

/-- `q (p/q − t)` for the form `b`: `p + 2q Σ_i ŷ_{4i}`. -/
def bP (p q : ℕ) : TPoly := (List.finRange 24).map (fun i => (4 * i.val, false, 2 * q)) ++ [(96, false, p)]

lemma sum_n_Yq (x : XB) : ((List.finRange 24).map fun i : Fin 24 => yh (Yq x) (4 * i.val)).sum =
    -(tB x) / 2 := by
  rw [tB_eq_Yq, ← Fin.sum_univ_def]
  have : ∀ i : Fin 24, yh (Yq x) (4 * i.val) = Yq x (cN i) := fun i => by
    rw [show 4 * i.val = (cN i).val from rfl, yh_val]
  simp only [this]; ring

theorem evPK_aP (p q : ℕ) (x : XB) : evPK 1 (aP p q) (Yq x) = q * tB x - p := by
  rw [aP, evPK_append, evPK_map]
  have h : ∀ i : Fin 24, (sv true (2 * q) : ℝ) * evK 1 (4 * i.val) (Yq x) =
      -(2 * q) * yh (Yq x) (4 * i.val) := fun i => by
    rw [evK_one (by omega)]; simp [sv]
  simp only [h]
  rw [List.sum_map_mul_left, sum_n_Yq]
  simp [evPK, sv, evK_one (show 96 < 128 by norm_num), yh_96]; ring

theorem evPK_bP (p q : ℕ) (x : XB) : evPK 1 (bP p q) (Yq x) = p - q * tB x := by
  rw [bP, evPK_append, evPK_map]
  have h : ∀ i : Fin 24, (sv false (2 * q) : ℝ) * evK 1 (4 * i.val) (Yq x) =
      (2 * q) * yh (Yq x) (4 * i.val) := fun i => by
    rw [evK_one (by omega)]; simp [sv]
  simp only [h]
  rw [List.sum_map_mul_left, sum_n_Yq]
  simp [evPK, sv, evK_one (show 96 < 128 by norm_num), yh_96]; ring

/-- `⟪w_{i,a}, w_{j,b}⟫` times `4`. -/
def gW (i : Fin 24) (a : Fin 4) (j : Fin 24) (b : Fin 4) : ℤ := ∑ k, wI i a k * wI j b k

/-- `a = 0` for an index of `Fin 4`, as a bit. -/
def isZ (a : Fin 4) : Bool := Nat.beq a.val 0

lemma isZ_iff (a : Fin 4) : isZ a = true ↔ a = 0 := by
  rw [isZ, beqK, decide_eq_true_iff, Fin.ext_iff]; rfl

/-- `2500 c_ij = 1272 − 625 Σ_{a,b} gW (ŷ_{4i+a} + δ_{a0}) (ŷ_{4j+b} + δ_{b0})`. -/
def capP (i j : Fin 24) : TPoly :=
  (96 + 128 * 96, false, 1272) :: (List.finRange 4).flatMap fun a => (List.finRange 4).flatMap fun b =>
    rawG 1 (smulP (-625 * gW i a j b) (linD (4 * i.val + a.val) (isZ a)))
      (linD (4 * j.val + b.val) (isZ b))

lemma linD_lt {c : ℕ} (hc : c < 128) (d : Bool) : ∀ t ∈ linD c d, t.1 < 128 ^ 1 := by
  intro t ht
  cases d <;> simp only [linD, cond_true, cond_false, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    rcases ht with rfl | rfl <;> simp_all

lemma smulP_fst (g : ℤ) (P : TPoly) : ∀ t ∈ smulP g P, ∃ u ∈ P, t.1 = u.1 := by
  intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact ⟨u, hu, rfl⟩

lemma ite_isZ (a : Fin 4) : (if isZ a = true then (1 : ℝ) else 0) = if a = 0 then 1 else 0 := by
  simp only [isZ_iff]

theorem evPK_capP (i j : Fin 24) (x : XB) : evPK 2 (capP i j) (Yq x) = 2500 * capB x i j := by
  have hk : ∀ a b : Fin 4, evPK 2 (rawG 1 (smulP (-625 * gW i a j b) (linD (4 * i.val + a.val) (isZ a)))
      (linD (4 * j.val + b.val) (isZ b))) (Yq x) =
      (-625 * gW i a j b : ℤ) * ((Yq x (cI i a) + if a = 0 then 1 else 0) *
        (Yq x (cI j b) + if b = 0 then 1 else 0)) := by
    intro a b
    have ha : 4 * i.val + a.val < 128 := by omega
    have hb : 4 * j.val + b.val < 128 := by omega
    rw [show (2 : ℕ) = 1 + 1 from rfl, evPK_rawG 1 1 _ _ (fun t ht => by
      obtain ⟨u, hu, he⟩ := smulP_fst _ _ t ht; rw [he]; exact linD_lt ha _ u hu), evPK_smul,
      evPK_linD ha, evPK_linD hb, ite_isZ, ite_isZ]
    rw [show 4 * i.val + a.val = (cI i a).val from rfl, show 4 * j.val + b.val = (cI j b).val from rfl,
      yh_val, yh_val]
    push_cast; ring
  have hA : ∀ a : Fin 4, evPK 2 ((List.finRange 4).flatMap fun b =>
      rawG 1 (smulP (-625 * gW i a j b) (linD (4 * i.val + a.val) (isZ a)))
        (linD (4 * j.val + b.val) (isZ b))) (Yq x) =
      ∑ b, (-625 * gW i a j b : ℤ) * ((Yq x (cI i a) + if a = 0 then 1 else 0) *
        (Yq x (cI j b) + if b = 0 then 1 else 0)) := by
    intro a; rw [evPK_flatMap, Fin.sum_univ_def]; exact congrArg _ (List.map_congr_left fun b _ => hk a b)
  rw [capP, evPK_cons, evPK_flatMap, List.map_congr_left fun a _ => hA a, ← Fin.sum_univ_def,
    capB_eq_Yq]
  have h0 : (sv false 1272 : ℝ) * evK 2 (96 + 128 * 96) (Yq x) = 1272 := by
    simp [sv, evK, digs, evL, yh_96]
  simp only at h0 ⊢
  rw [h0, CAP, mul_sub, Finset.mul_sum]
  simp only [Finset.mul_sum, gW]
  push_cast
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  norm_num
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]; ring

/-! ### The multiplier forms -/

/-- `v_i = ŷ_{4i}² + 2 ŷ_{4i} + Σ_a ŷ_{4i+a+1}²`, the equation of `V`. -/
def vP (i : Fin 24) : TPoly :=
  rawG 1 (linD (4 * i.val) false) (linD (4 * i.val) false) ++ [(4 * i.val + 128 * 96, false, 2)] ++
    (List.finRange 3).flatMap fun a =>
      rawG 1 (linD (4 * i.val + a.val + 1) false) (linD (4 * i.val + a.val + 1) false)

theorem evPK_vP (i : Fin 24) (x : XB) : evPK 2 (vP i) (Yq x) =
    Yq x (cN i) ^ 2 + 2 * Yq x (cN i) + ∑ a, Yq x (cT i a) ^ 2 := by
  have h1 : 4 * i.val < 128 := by omega
  have hsq : ∀ c, c < 128 → evPK 2 (rawG 1 (linD c false) (linD c false)) (Yq x) = yh (Yq x) c ^ 2 := by
    intro c hc
    rw [show (2 : ℕ) = 1 + 1 from rfl, evPK_rawG 1 1 _ _ (linD_lt hc _), evPK_linD hc]
    simp; ring
  rw [vP, evPK_append, evPK_append, hsq _ h1, evPK_flatMap, ← Fin.sum_univ_def]
  simp only [fun a : Fin 3 => hsq (4 * i.val + a.val + 1) (by omega)]
  have h2 : evPK 2 [(4 * i.val + 128 * 96, false, 2)] (Yq x) = 2 * yh (Yq x) (4 * i.val) := by
    simp only [evPK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sv, evK, digs, evL]
    rw [show (4 * i.val + 128 * 96) % 128 = 4 * i.val by omega,
      show (4 * i.val + 128 * 96) / 128 % 128 = 96 by omega]
    simp [yh_96]
  rw [h2, show 4 * i.val = (cN i).val from rfl, yh_val]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (cN i).val + a.val + 1 = (cT i a).val from rfl, yh_val]

lemma vP_zero {x : XB} (h : OnV x) (i : Fin 24) : evPK 2 (vP i) (Yq x) = 0 := by
  rw [evPK_vP]; exact (onV_iff_Yq x).1 h i

/-- The coefficient of `ŷ_{4i+a}` in `4 ×` the stationarity form `(k, l)`. -/
def sC (k l : Fin 4) (i : Fin 24) (a : Fin 4) : ℤ := wI i a k * ckI i l - wI i a l * ckI i k

/-- `4 ×` the stationarity form `(k, l)`. -/
def sP (k l : Fin 4) : TPoly :=
  (List.finRange 24).flatMap fun i => (List.finRange 4).map fun a =>
    (4 * i.val + a.val, (iv (sC k l i a)).1, (iv (sC k l i a)).2)

theorem evPK_sP (k l : Fin 4) (x : XB) :
    evPK 1 (sP k l) (Yq x) = 4 * ∑ i, ∑ a, ((sC k l i a : ℤ) : ℝ) / 4 * Yq x (cI i a) := by
  rw [sP, evPK_flatMap, ← Fin.sum_univ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evPK_map, ← Fin.sum_univ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sv_iv, evK_one (by omega), show 4 * i.val + a.val = (cI i a).val from rfl, yh_val]
  ring

lemma sP_zero {x : XB} (h : StatB x) {k l : Fin 4} (hkl : k < l) : evPK 1 (sP k l) (Yq x) = 0 := by
  rw [evPK_sP]; simp only [sC]; rw [(statB_iff_Yq x).1 h k l hkl, mul_zero]

/-! ### Normal forms of quadratic slot polynomials (for the Gram terms) -/

/-- The sorted `2`-slot code of the first two digits. -/
def key2 (p : ℕ) : ℕ :=
  let a := Nat.land p 127; let b := Nat.land (Nat.shiftRight p 7) 127
  cond (Nat.ble a b) (Nat.add a (Nat.mul 128 b)) (Nat.add b (Nat.mul 128 a))

lemma land127 (p : ℕ) : Nat.land p 127 = p % 128 := by
  have := Nat.and_two_pow_sub_one_eq_mod p 7; simpa using this

lemma key2_lt (p : ℕ) : key2 p < 2 ^ 14 := by
  simp only [key2, land127, shrK, bleK, Nat.add_eq, Nat.mul_eq, Bool.cond_decide]
  split_ifs <;> omega

lemma digs2_pair {x y : ℕ} (hx : x < 128) (hy : y < 128) : digs 2 (x + 128 * y) = [x, y] := by
  simp only [digs, List.cons.injEq, and_true]; omega

lemma evK_key2 (p : ℕ) (z : Fin 96 → ℝ) : evK 2 (key2 p) z = evK 2 p z := by
  simp only [key2, land127, shrK, bleK, Nat.add_eq, Nat.mul_eq, Bool.cond_decide,
    show p / 2 ^ 7 = p / 128 by norm_num]
  have hx : p % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hy : p / 128 % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hp : digs 2 p = [p % 128, p / 128 % 128] := rfl
  split_ifs
  · rw [evK, evK, digs2_pair hx hy, hp]
  · rw [evK, evK, digs2_pair hy hx, hp]
    simp only [evL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring

/-- Accumulate a `2`-slot polynomial by sorted code. -/
def acc2 : TPoly → AT → AT :=
  fun P => List.rec (motive := fun _ => AT → AT) (fun acc => acc)
    (fun t _ ih acc => ih (acc.upd 14 (key2 t.1) t.2.1 t.2.2)) P

/-- The value of a depth-14 accumulator as a quadratic polynomial. -/
noncomputable def g2 (acc : AT) (z : Fin 96 → ℝ) : ℝ :=
  ∑ u ∈ range (2 ^ 14), (dZ (acc.get 14 u) : ℝ) * evK 2 u z

lemma acc2_full (P : TPoly) (acc : AT) (h : acc.Full 14) : (acc2 P acc).Full 14 := by
  induction P generalizing acc with
  | nil => exact h
  | cons t P ih => exact ih _ (AT.upd_full 14 acc h _ _ _)

theorem g2_acc2 (P : TPoly) (acc : AT) (h : acc.Full 14) (z : Fin 96 → ℝ) :
    g2 (acc2 P acc) z = g2 acc z + evPK 2 P z := by
  induction P generalizing acc with
  | nil => simp [acc2, evPK]
  | cons t P ih =>
    show g2 (acc2 P (acc.upd 14 (key2 t.1) t.2.1 t.2.2)) z = _
    rw [ih _ (AT.upd_full 14 acc h _ _ _), evPK_cons]
    have hk := key2_lt t.1
    have : g2 (acc.upd 14 (key2 t.1) t.2.1 t.2.2) z = g2 acc z + sv t.2.1 t.2.2 * evK 2 t.1 z := by
      unfold g2
      rw [Finset.sum_congr rfl fun j hj => by
        rw [AT.get_upd 14 acc h _ j hk (Finset.mem_range.1 hj)]]
      simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
      refine congrArg (_ + ·) ?_
      have hi : ∀ j, ((if key2 t.1 = j then sv t.2.1 t.2.2 else 0 : ℤ) : ℝ) * evK 2 j z =
          if key2 t.1 = j then (sv t.2.1 t.2.2 : ℝ) * evK 2 j z else 0 := by
        intro j; split_ifs <;> simp
      simp only [hi, Finset.sum_ite_eq, Finset.mem_range, hk, if_true, evK_key2]
    rw [this]; ring

/-- Leafwise equality of the signed values of two trees. -/
def eqDZ : AT → AT → Bool
  | .lf a b, .lf c d => Nat.beq (a + d) (c + b)
  | .nd l r, .nd l' r' => eqDZ l l' && eqDZ r r'
  | _, _ => false

lemma eqDZ_get (d : ℕ) (t t' : AT) (h : eqDZ t t' = true) (i : ℕ) :
    dZ (t.get d i) = dZ (t'.get d i) := by
  induction d generalizing t t' i with
  | zero =>
    cases t <;> cases t' <;> simp only [eqDZ, Bool.false_eq_true] at h
    · simp only [beqK, decide_eq_true_iff] at h
      show dZ (_, _) = dZ (_, _)
      simp only [dZ]; omega
    · rfl
  | succ d ih =>
    cases t <;> cases t' <;> simp only [eqDZ, Bool.false_eq_true, Bool.and_eq_true] at h
    · simp only [beqK, decide_eq_true_iff] at h
      show dZ (0, 0) = dZ (0, 0); rfl
    · show dZ (cond _ _ _) = dZ (cond _ _ _)
      cases Nat.beq _ _
      · exact ih _ _ h.2 _
      · exact ih _ _ h.1 _

/-- `Σ_ℓ (ℓ(ŷ))²` for a list of linear forms. -/
noncomputable def gsq (L : List TPoly) (z : Fin 96 → ℝ) : ℝ := (L.map fun l => evPK 1 l z ^ 2).sum

/-- The `1`-slot codes of a polynomial are indices `< 128`. -/
def lin1 (l : TPoly) : Bool := l.all fun t => Nat.blt t.1 128

/-- **Gram normal form.** If the squares of the linear forms and `GP` have the same normal form,
`Σ_ℓ ℓ² = GP` as functions. -/
theorem gsq_eq (L : List TPoly) (hL : L.all lin1 = true) (GP : TPoly)
    (h : eqDZ (acc2 (L.flatMap fun l => rawG 1 l l) (AT.zero 14)) (acc2 GP (AT.zero 14)) = true)
    (z : Fin 96 → ℝ) : gsq L z = evPK 2 GP z := by
  have e1 := g2_acc2 (L.flatMap fun l => rawG 1 l l) _ (AT.zero_full 14) z
  have e2 := g2_acc2 GP _ (AT.zero_full 14) z
  have e0 : g2 (AT.zero 14) z = 0 := by
    unfold g2; exact Finset.sum_eq_zero fun u _ => by rw [AT.zero_get]; simp [dZ]
  have e3 : g2 (acc2 (L.flatMap fun l => rawG 1 l l) (AT.zero 14)) z = g2 (acc2 GP (AT.zero 14)) z := by
    unfold g2; exact Finset.sum_congr rfl fun u _ => by rw [eqDZ_get 14 _ _ h u]
  rw [e0, zero_add] at e1 e2
  rw [← e2, ← e3, e1, evPK_flatMap, gsq]
  refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
  have hl' : lin1 l = true := List.all_eq_true.1 hL l hl
  rw [show (2 : ℕ) = 1 + 1 from rfl, evPK_rawG 1 1 _ _ (fun t ht => by
    have := List.all_eq_true.1 hl' t ht; rw [bltK, decide_eq_true_iff] at this; simpa using this)]
  ring

/-! ### The remainder identity from a polynomial identity in `y` -/

/-- The Reynolds weights over the 1152 stored symmetries. -/
noncomputable def orbW : List (XBSym × ℝ) := reynolds (List.ofFn symW)

lemma orbW_nn : ∀ p ∈ orbW, 0 ≤ p.2 := reynolds_nn _

lemma phiOrb_orbW (T0 T1 : ℝ) (OD : OrbitBData) (hOD : OD.orb = orbW) (x : XB) :
    PhiOrb T0 T1 OD x = (1 / 1152) * ∑ k : Fin 1152, PhiB T0 T1 OD.gen ((symW k).act x) := by
  rw [PhiOrb, hOD, orbW, reynolds, List.map_map, List.length_ofFn, List.map_ofFn,
    List.sum_ofFn, Finset.mul_sum]
  rfl

/-- **The remainder field from a polynomial identity.** If `PhiB` of the generator data is
`Φ ∘ Yq`, the multiplier part `Mu` vanishes at `Yq x` on `V ∩ Stat`, and the Reynolds sum of
`Φ + Mu + ρ − ν` vanishes identically, then `ν − 𝓠 = (1/1152) Σ_k ρ(famW k (Yq x))` on `V ∩ Stat`. -/
theorem rem_of_identity (T0 T1 : ℝ) (OD : OrbitBData) (hOD : OD.orb = orbW)
    (rho : List (List (Fin 96) × ℚ)) (Φ Mu : (Fin 96 → ℝ) → ℝ)
    (hΦ : ∀ x, PhiB T0 T1 OD.gen x = Φ (Yq x))
    (hMu : ∀ x, OnV x → StatB x → Mu (Yq x) = 0)
    (hid : ∀ z, ∑ k : Fin 1152, (Φ (famW k z) + Mu (famW k z) + evalRho rho (famW k z) - OD.nu) = 0)
    (x : XB) (hV : OnV x) (hS : StatB x) :
    OD.nu - PhiOrb T0 T1 OD x = (1 / 1152) * ∑ k : Fin 1152, evalRho rho (famW k (Yq x)) := by
  rw [phiOrb_orbW T0 T1 OD hOD]
  have h1 : ∀ k : Fin 1152, PhiB T0 T1 OD.gen ((symW k).act x) = Φ (famW k (Yq x)) := fun k => by
    rw [hΦ, Yq_symW]
  have h2 : ∀ k : Fin 1152, Mu (famW k (Yq x)) = 0 := fun k => by
    rw [← Yq_symW]; exact hMu _ ((symW k).onV_act hV) ((symW k).statB_act hS)
  have h := hid (Yq x)
  simp only [h2, add_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [h1]
  push_cast at h
  linarith

/-! ### Groups of terms -/

/-- A group of `4`-slot terms with a weight `±N` and its route words. -/
abbrev Grp := TPoly × Bool × ℕ × List ℕ

/-- Accumulate a list of groups. -/
def accG (RT : NT) (NO : ℕ) : List Grp → AT → Bool × AT :=
  fun L => List.rec (motive := fun _ => AT → Bool × AT) (fun acc => (true, acc))
    (fun g _ ih acc =>
      let r := accT RT NO g.2.1 g.2.2.1 g.1 g.2.2.2 acc
      let r' := ih r.2
      (r.1 && r'.1, r'.2)) L

lemma accT_full (RT : NT) (NO : ℕ) (negw : Bool) (N : ℕ) (P : TPoly) (rs : List ℕ) (acc : AT)
    (h : acc.Full 13) : (accT RT NO negw N P rs acc).2.Full 13 := by
  induction P generalizing rs acc with
  | nil => exact h
  | cons t P ih =>
    cases rs with
    | nil => exact h
    | cons rw rs => exact ih rs _ (AT.upd_full 13 acc h _ _ _)

lemma accG_full (RT : NT) (NO : ℕ) (L : List Grp) (acc : AT) (h : acc.Full 13) :
    (accG RT NO L acc).2.Full 13 := by
  induction L generalizing acc with
  | nil => exact h
  | cons g L ih => exact ih _ (accT_full RT NO _ _ _ _ _ h)

/-- The value of a group: `±N · P`. -/
noncomputable def grpV (g : Grp) (z : Fin 96 → ℝ) : ℝ := (sv g.2.1 g.2.2.1 : ℝ) * evPK 4 g.1 z

theorem fsum_accG (RT : NT) {NO : ℕ} (hNO : NO ≤ 8192) (L : List Grp) (acc : AT) (hacc : acc.Full 13)
    (h : (accG RT NO L acc).1 = true) (z : Fin 96 → ℝ) :
    fsum RT NO (accG RT NO L acc).2 z =
      fsum RT NO acc z + ∑ k : Fin 1152, (L.map fun g => grpV g (famW k z)).sum := by
  induction L generalizing acc with
  | nil => simp [accG]
  | cons g L ih =>
    have hdef : accG RT NO (g :: L) acc = ((accT RT NO g.2.1 g.2.2.1 g.1 g.2.2.2 acc).1 &&
        (accG RT NO L (accT RT NO g.2.1 g.2.2.1 g.1 g.2.2.2 acc).2).1,
        (accG RT NO L (accT RT NO g.2.1 g.2.2.1 g.1 g.2.2.2 acc).2).2) := rfl
    rw [hdef] at h ⊢
    simp only [Bool.and_eq_true] at h
    rw [ih _ (accT_full RT NO _ _ _ _ _ hacc) h.2, fsum_accT RT hNO _ _ _ _ _ hacc h.1,
      ← sum_evPK_famW]
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, grpV, Finset.mul_sum]
    ring

/-! ### The remainder `ρ` on monomial codes -/

/-- The coordinates of a list of padded indices (the padding `96` dropped). -/
def toF : List ℕ → List (Fin 96) := List.filterMap fun c => if h : c < 96 then some ⟨c, h⟩ else none

lemma evL_toF (l : List ℕ) (z : Fin 96 → ℝ) : evL l z = evalM (toF l) z := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases h : c < 96
    · simp only [toF, List.filterMap_cons, h, dite_true] at ih ⊢
      rw [evalM_cons, ← ih]; simp [evL, yh, h]
    · simp only [toF, List.filterMap_cons, h, dite_false] at ih ⊢
      rw [← ih]; simp [evL, yh, h]

lemma length_toF (l : List ℕ) : (toF l).length ≤ l.length := List.length_filterMap_le _ _

/-- `ρ` from rep codes with weights `±N / D`. -/
noncomputable def rhoOf (D : ℕ) (R : TPoly) : List (List (Fin 96) × ℚ) :=
  R.map fun t => (toF (dec t.1), (sv t.2.1 t.2.2 : ℚ) / D)

lemma evalRho_rhoOf (D : ℕ) (R : TPoly) (z : Fin 96 → ℝ) :
    evalRho (rhoOf D R) z = (1 / (D : ℝ)) * evPK 4 R z := by
  rw [evPK, ← List.sum_map_mul_left]
  simp only [evalRho, rhoOf, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, evK, ← dec_eq_digs, evL_toF]
  push_cast; ring

lemma rhoOf_deg (D : ℕ) (R : TPoly) : ∀ p ∈ rhoOf D R, p.1.length ≤ 4 := by
  intro p hp
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact (length_toF _).trans (by simp [dec])

lemma rhoOf_l1 (D : ℕ) (R : TPoly) :
    ((rhoOf D R).map fun p => |p.2|).sum = ((R.map fun t => t.2.2).sum : ℚ) / D := by
  simp only [rhoOf, List.map_map]
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, div_eq_mul_inv]
  cases t.2.1 <;> simp [sv]

/-! ### Multipliers -/

/-- A multiplier term: a monomial code `r` times `v_i` (kind `false`, `r` with `2` slots) or times the
stationarity form `(k, l)` (kind `true`, `r` with `3` slots), weight `±N`. -/
abbrev MulT := Bool × ℕ × ℕ × Bool × ℕ

/-- The `4`-slot polynomial of a multiplier term (`j` codes `i` or `4k + l`). -/
def mulP (m : MulT) : TPoly :=
  cond m.1 (rawG 3 [(m.2.1, false, 1)] (sP ⟨m.2.2.1 / 4 % 4, by omega⟩ ⟨m.2.2.1 % 4, by omega⟩))
    (rawG 2 [(m.2.1, false, 1)] (vP ⟨m.2.2.1 % 24, by omega⟩))

/-- The multiplier terms are well formed: codes in range, `k < l`. -/
def mulOK (m : MulT) : Bool :=
  cond m.1 (Nat.blt m.2.1 2097152 && Nat.blt (m.2.2.1 / 4 % 4) (m.2.2.1 % 4)) (Nat.blt m.2.1 16384)

lemma mulP_zero {x : XB} (hV : OnV x) (hS : StatB x) (m : MulT) (hm : mulOK m = true) :
    evPK 4 (mulP m) (Yq x) = 0 := by
  rcases m with ⟨b, r, j, s, N⟩
  cases b
  · simp only [mulOK, cond_false, bltK, decide_eq_true_iff] at hm
    simp only [mulP, cond_false]
    refine (evPK_rawG 2 2 _ _ (by simpa using hm) (Yq x)).trans ?_
    rw [vP_zero hV, mul_zero]
  · simp only [mulOK, cond_true, Bool.and_eq_true, bltK, decide_eq_true_iff] at hm
    simp only [mulP, cond_true]
    refine (evPK_rawG 3 1 _ _ (by simpa using hm.1) (Yq x)).trans ?_
    rw [sP_zero hS (Fin.mk_lt_mk.2 hm.2), mul_zero]

/-- The group of a multiplier term (its route words `rs`). -/
def mulG (m : MulT) (rs : List ℕ) : Grp := (mulP m, m.2.2.2.1, m.2.2.2.2, rs)

/-! ### `c̄` as a polynomial -/

/-- The edges `i < j`, `Adj i j`. -/
def edgeL : List (Fin 24 × Fin 24) :=
  (List.finRange 24).flatMap fun i =>
    ((List.finRange 24).filter fun j => decide (i < j ∧ Adj i j)).map fun j => (i, j)

lemma sum_ite_filter (l : List (Fin 24)) (p : Fin 24 → Prop) [DecidablePred p] (f : Fin 24 → ℝ) :
    (l.map fun j => if p j then f j else 0).sum = ((l.filter fun j => decide (p j)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

lemma sum_flatMapR {α : Type*} (L : List α) (F : α → List ℝ) :
    (L.flatMap F).sum = (L.map fun a => (F a).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, ih]

lemma sum_edgeL (f : Fin 24 → Fin 24 → ℝ) :
    ∑ i, ∑ j, (if i < j ∧ Adj i j then f i j else 0) = (edgeL.map fun e => f e.1 e.2).sum := by
  simp only [Fin.sum_univ_def, sum_ite_filter, edgeL, List.map_flatMap, sum_flatMapR,
    List.map_map]
  rfl

/-- `c̄ · 2500 · 96` as a `2`-slot polynomial. -/
def cbP : TPoly := edgeL.flatMap fun e => capP e.1 e.2

theorem evPK_cbP (T0 T1 : ℝ) (x : XB) : evPK 2 cbP (Yq x) = 240000 * bval T0 T1 x .cbar := by
  rw [cbP, evPK_flatMap, bval, sum_edgeL]
  simp only [evPK_capP, List.sum_map_mul_left]
  ring

/-! ### The kernel identity and the remainder field -/

lemma fsum_zero (RT : NT) (NO : ℕ) (z : Fin 96 → ℝ) : fsum RT NO (AT.zero 13) z = 0 := by
  simp [fsum, AT.zero_get, dZ]

/-- **The identity from kernel data.** The S0 Reynolds sum, the groups accumulated from the empty
tree, and the final walk give `±N · Σ_k sqS + Σ_k Σ_g g = 0` for every `z`. -/
theorem identity_of_kernel (T : NT) (G : List (ℕ × List ℕ)) (V : List (ℕ × ℕ))
    (hS0 : ∀ z, ∑ k : Fin 1152, sqS (qv T) (famW k z) =
      ((G.zip V).map fun gv => ((gv.2.1 : ℝ) - gv.2.2) * orbE (dec gv.1.1) z).sum)
    (RT : NT) {NO : ℕ} (hNO : NO ≤ 8192) (Lg : List Grp)
    (hacc : (accG RT NO Lg (AT.zero 13)).1 = true) (negS : Bool) (NS : ℕ)
    (L : List (((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ)) (hLf : L.map Prod.fst = G.zip V) (hL : L.length = NO)
    (hfin : finW RT (accG RT NO Lg (AT.zero 13)).2 negS NS L 0 = true) (z : Fin 96 → ℝ) :
    (sv negS NS : ℝ) * ∑ k : Fin 1152, sqS (qv T) (famW k z) +
      ∑ k : Fin 1152, (Lg.map fun g => grpV g (famW k z)).sum = 0 := by
  have h := final_cancel RT _ negS NS NO L hL hfin z
  rw [fsum_accG RT hNO Lg _ (AT.zero_full 13) hacc, fsum_zero, zero_add] at h
  rw [hS0, ← hLf, List.map_map]
  exact h

lemma grpV_mulG_zero {x : XB} (hV : OnV x) (hS : StatB x) (m : MulT) (rs : List ℕ)
    (hm : mulOK m = true) : grpV (mulG m rs) (Yq x) = 0 := by
  simp only [grpV, mulG, mulP_zero hV hS m hm, mul_zero]

/-- **The remainder field from kernel data.** `PhiB` of the generator is `(1/D)(±N sqS + Σ_{LΦ})` at
`Yq x`, the multipliers are well formed, `ρ = rhoOf D R`, and the `ν` group is the constant
`−D ν`: then the `rem` field of `CheckBOrbitY` holds. -/
theorem rem_of_kernel (T0 T1 : ℝ) (OD : OrbitBData) (hOD : OD.orb = orbW) (D : ℕ) (hD : D ≠ 0)
    (T : NT) (negS : Bool) (NS : ℕ) (LΦ : List Grp) (MS : List (MulT × List ℕ))
    (hMS : ∀ m ∈ MS, mulOK m.1 = true) (R : TPoly) (rsR : List ℕ) (nuG : Grp)
    (hnu : ∀ z, grpV nuG z = -((D : ℝ) * OD.nu))
    (hΦ : ∀ x, PhiB T0 T1 OD.gen x = (1 / (D : ℝ)) * ((sv negS NS : ℝ) * sqS (qv T) (Yq x) +
      (LΦ.map fun g => grpV g (Yq x)).sum))
    (hid : ∀ z, (sv negS NS : ℝ) * ∑ k : Fin 1152, sqS (qv T) (famW k z) +
      ∑ k : Fin 1152, ((LΦ ++ MS.map (fun m => mulG m.1 m.2) ++ [(R, false, 1, rsR), nuG]).map
        fun g => grpV g (famW k z)).sum = 0)
    (x : XB) (hV : OnV x) (hS : StatB x) :
    OD.nu - PhiOrb T0 T1 OD x = (1 / 1152) * ∑ k : Fin 1152, evalRho (rhoOf D R) (famW k (Yq x)) := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  refine rem_of_identity T0 T1 OD hOD (rhoOf D R)
    (fun z => (1 / (D : ℝ)) * ((sv negS NS : ℝ) * sqS (qv T) z + (LΦ.map fun g => grpV g z).sum))
    (fun z => (1 / (D : ℝ)) * ((MS.map fun m => grpV (mulG m.1 m.2) z).sum)) hΦ ?_ ?_ x hV hS
  · intro y hy hs
    rw [List.sum_eq_zero (fun a ha => ?_), mul_zero]
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
    exact grpV_mulG_zero hy hs m.1 m.2 (hMS m hm)
  · intro z
    have h := hid z
    have hR : ∀ w, grpV (R, false, 1, rsR) w = evPK 4 R w := fun w => by simp [grpV, sv]
    calc _ = ∑ k : Fin 1152, (1 / (D : ℝ)) * ((sv negS NS : ℝ) * sqS (qv T) (famW k z) +
          ((LΦ ++ MS.map (fun m => mulG m.1 m.2) ++ [(R, false, 1, rsR), nuG]).map
            fun g => grpV g (famW k z)).sum) := Finset.sum_congr rfl fun k _ => by
            simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
              List.sum_nil, List.map_map, Function.comp_def, hnu, hR, evalRho_rhoOf]
            field_simp
            ring
      _ = (1 / (D : ℝ)) * ((sv negS NS : ℝ) * ∑ k : Fin 1152, sqS (qv T) (famW k z) +
          ∑ k : Fin 1152, ((LΦ ++ MS.map (fun m => mulG m.1 m.2) ++ [(R, false, 1, rsR), nuG]).map
            fun g => grpV g (famW k z)).sum) := by
            rw [← Finset.mul_sum, Finset.mul_sum (s := Finset.univ) (a := (sv negS NS : ℝ)),
              ← Finset.sum_add_distrib]
      _ = 0 := by rw [h, mul_zero]

/-! ### Pieces: the accumulation in checkpointed segments over one flat stream -/

/-- Equality of trees, as a Boolean. -/
def AT.eqb : AT → AT → Bool
  | .lf p n, .lf p' n' => Nat.beq p p' && Nat.beq n n'
  | .nd l r, .nd l' r' => AT.eqb l l' && AT.eqb r r'
  | _, _ => false

lemma AT.eqb_eq : ∀ a b : AT, AT.eqb a b = true → a = b
  | .lf p n, .lf p' n', h => by
    simp only [AT.eqb, Bool.and_eq_true, beqK, decide_eq_true_iff] at h; rw [h.1, h.2]
  | .nd l r, .nd l' r', h => by
    simp only [AT.eqb, Bool.and_eq_true] at h; rw [AT.eqb_eq l l' h.1, AT.eqb_eq r r' h.2]
  | .lf _ _, .nd _ _, h => by simp [AT.eqb] at h
  | .nd _ _, .lf _ _, h => by simp [AT.eqb] at h

/-- The flat stream of a list of groups: each member with its group's sign and weight folded in. -/
def flatG (Lg : List Grp) : TPoly :=
  Lg.flatMap fun g => g.1.map fun t => (t.1, xor t.2.1 g.2.1, g.2.2.1 * t.2.2)

lemma flatG_append (A B : List Grp) : flatG (A ++ B) = flatG A ++ flatG B := List.flatMap_append

/-- One checkpointed segment: the groups `gi, …, gi + gn − 1` of `Lg` with route words `rs`, from the
tree `A0` to the tree `A1`. Only the group list is walked to reach them, never the members before. -/
def segOK (RT : NT) (NO : ℕ) (Lg : List Grp) (gi gn : ℕ) (rs : List ℕ) (A0 A1 : AT) : Bool :=
  let P := flatG ((Lg.drop gi).take gn)
  let r := accT RT NO false 1 P rs A0
  r.1 && AT.eqb r.2 A1 && Nat.beq rs.length P.length

lemma accT_append (RT : NT) (NO : ℕ) (negw : Bool) (N : ℕ) (P1 P2 : TPoly) (rs1 rs2 : List ℕ)
    (hl : rs1.length = P1.length) (A0 : AT) :
    accT RT NO negw N (P1 ++ P2) (rs1 ++ rs2) A0 =
      ((accT RT NO negw N P1 rs1 A0).1 && (accT RT NO negw N P2 rs2 (accT RT NO negw N P1 rs1 A0).2).1,
        (accT RT NO negw N P2 rs2 (accT RT NO negw N P1 rs1 A0).2).2) := by
  induction P1 generalizing rs1 A0 with
  | nil =>
    rw [List.length_eq_zero_iff.1 hl]; simp [accT]
  | cons t P1 ih =>
    cases rs1 with
    | nil => simp at hl
    | cons rw rs1 =>
      simp only [List.length_cons, add_left_inj] at hl
      simp only [List.cons_append]
      have e : ∀ (Q : TPoly) (rs : List ℕ) (A : AT), accT RT NO negw N (t :: Q) (rw :: rs) A =
          (routeOK RT NO t.1 rw && (accT RT NO negw N Q rs (A.upd 13 (oOf rw)
            (xor (xor t.2.1 negw) (sbK (entOf t.1 rw))) (Nat.mul N t.2.2))).1,
           (accT RT NO negw N Q rs (A.upd 13 (oOf rw)
            (xor (xor t.2.1 negw) (sbK (entOf t.1 rw))) (Nat.mul N t.2.2))).2) := fun _ _ _ => rfl
      rw [e, e, ih rs1 hl, Bool.and_assoc]

/-- The segments chain from `A0` at group `gi` to `Af`, covering `Lg` to its end. -/
def SegsOK (RT : NT) (NO : ℕ) (Lg : List Grp) : List (ℕ × List ℕ × AT) → ℕ → AT → AT → Prop
  | [], gi, A0, Af => Lg.length ≤ gi ∧ A0 = Af
  | (gn, rs, A1) :: segs, gi, A0, Af =>
    segOK RT NO Lg gi gn rs A0 A1 = true ∧ SegsOK RT NO Lg segs (gi + gn) A1 Af

theorem accT_segs (RT : NT) (NO : ℕ) (Lg : List Grp) :
    ∀ (segs : List (ℕ × List ℕ × AT)) (gi : ℕ) (A0 Af : AT), SegsOK RT NO Lg segs gi A0 Af →
      accT RT NO false 1 (flatG (Lg.drop gi)) (segs.flatMap fun s => s.2.1) A0 = (true, Af)
  | [], gi, A0, Af, h => by
    rw [List.drop_eq_nil_of_le h.1, h.2]; rfl
  | (gn, rs, A1) :: segs, gi, A0, Af, h => by
    obtain ⟨h1, h2⟩ := h
    simp only [segOK, Bool.and_eq_true, beqK, decide_eq_true_iff] at h1
    obtain ⟨⟨hr, he⟩, hl⟩ := h1
    have hr' : accT RT NO false 1 (flatG ((Lg.drop gi).take gn)) rs A0 = (true, A1) :=
      Prod.ext hr (AT.eqb_eq _ _ he)
    have hP : Lg.drop gi = (Lg.drop gi).take gn ++ Lg.drop (gi + gn) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [hP, flatG_append, List.flatMap_cons, accT_append RT NO false 1 _ _ _ _ hl, hr',
      accT_segs RT NO Lg segs (gi + gn) A1 Af h2]
    rfl

lemma evPK_flatG (Lg : List Grp) (z : Fin 96 → ℝ) :
    evPK 4 (flatG Lg) z = (Lg.map fun g => grpV g z).sum := by
  rw [flatG, evPK_flatMap]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  rw [evPK_map, grpV, evPK, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rcases g with ⟨P, s, N, rs⟩
  rcases t with ⟨c, u, m⟩
  cases s <;> cases u <;> simp [sv] <;> ring

/-- **The identity from checkpointed kernel data**: as `identity_of_kernel`, with the accumulation of
the flat stream of the groups given by chained segments ending at the literal tree `Af`. -/
theorem identity_of_segs (T : NT) (G : List (ℕ × List ℕ)) (V : List (ℕ × ℕ))
    (hS0 : ∀ z, ∑ k : Fin 1152, sqS (qv T) (famW k z) =
      ((G.zip V).map fun gv => ((gv.2.1 : ℝ) - gv.2.2) * orbE (dec gv.1.1) z).sum)
    (RT : NT) {NO : ℕ} (hNO : NO ≤ 8192) (Lg : List Grp) (segs : List (ℕ × List ℕ × AT)) (Af : AT)
    (hseg : SegsOK RT NO Lg segs 0 (AT.zero 13) Af) (negS : Bool) (NS : ℕ)
    (L : List (((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ)) (hLf : L.map Prod.fst = G.zip V) (hL : L.length = NO)
    (hfin : finW RT Af negS NS L 0 = true) (z : Fin 96 → ℝ) :
    (sv negS NS : ℝ) * ∑ k : Fin 1152, sqS (qv T) (famW k z) +
      ∑ k : Fin 1152, (Lg.map fun g => grpV g (famW k z)).sum = 0 := by
  have hA := accT_segs RT NO Lg segs 0 (AT.zero 13) Af hseg
  rw [List.drop_zero] at hA
  have h := final_cancel RT Af negS NS NO L hL hfin z
  have hf := fsum_accT RT hNO false 1 (flatG Lg) _ (AT.zero 13) (AT.zero_full 13)
    (by rw [hA]) z
  rw [hA, fsum_zero, zero_add, ← sum_evPK_famW] at hf
  simp only [evPK_flatG] at hf
  rw [hf] at h
  rw [hS0, ← hLf, List.map_map]
  simp only [sv, Function.comp_def, one_mul] at h ⊢
  convert h using 2
  simp

/-! ### The Gram normal form in checkpointed chunks of linear forms -/

lemma acc2_append (P Q : TPoly) (A : AT) : acc2 (P ++ Q) A = acc2 Q (acc2 P A) := by
  induction P generalizing A with
  | nil => rfl
  | cons t P ih => exact ih _

/-- One chunk: the squares of the forms `i, …, i + n − 1` of `L` take the tree `B0` to `B1`. -/
def g2seg (L : List TPoly) (i n : ℕ) (B0 B1 : AT) : Bool :=
  AT.eqb (acc2 (((L.drop i).take n).flatMap fun l => rawG 1 l l) B0) B1

/-- The chunks chain from `B0` at form `i` to `Bf`, covering `L` to its end. -/
def G2OK (L : List TPoly) : List (ℕ × AT) → ℕ → AT → AT → Prop
  | [], i, B0, Bf => L.length ≤ i ∧ B0 = Bf
  | (n, B1) :: s, i, B0, Bf => g2seg L i n B0 B1 = true ∧ G2OK L s (i + n) B1 Bf

theorem acc2_G2OK (L : List TPoly) :
    ∀ (s : List (ℕ × AT)) (i : ℕ) (B0 Bf : AT), G2OK L s i B0 Bf →
      acc2 ((L.drop i).flatMap fun l => rawG 1 l l) B0 = Bf
  | [], i, B0, Bf, h => by rw [List.drop_eq_nil_of_le h.1, h.2]; rfl
  | (n, B1) :: s, i, B0, Bf, h => by
    obtain ⟨h1, h2⟩ := h
    have e1 := AT.eqb_eq _ _ h1
    have hP : L.drop i = (L.drop i).take n ++ L.drop (i + n) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [hP, List.flatMap_append, acc2_append, e1]
    exact acc2_G2OK L s (i + n) B1 Bf h2

/-! ### The orbit data of a row from integer data -/

/-- The code of `n` constant slots. -/
def c96 : ℕ → ℕ
  | 0 => 0
  | n + 1 => 96 + 128 * c96 n

lemma evK_c96 (n : ℕ) (z : Fin 96 → ℝ) : evK n (c96 n) z = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (96 + 128 * c96 n) % 128 = 96 := by omega
    have h' : (96 + 128 * c96 n) / 128 = c96 n := by omega
    simp only [evK, c96, digs, h, h', evL] at ih ⊢
    simp [ih, yh_96]

lemma rawG_lt {k l : ℕ} (P Q : TPoly) (hP : ∀ t ∈ P, t.1 < 128 ^ k) (hQ : ∀ t ∈ Q, t.1 < 128 ^ l) :
    ∀ u ∈ rawG k P Q, u.1 < 128 ^ (k + l) := by
  intro u hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
  have h1 := hP t ht; have h2 := hQ s hs
  have : t.1 + 128 ^ k * s.1 < 128 ^ k + 128 ^ k * s.1 := by omega
  calc t.1 + 128 ^ k * s.1 < 128 ^ k * (s.1 + 1) := by nlinarith
    _ ≤ 128 ^ k * 128 ^ l := Nat.mul_le_mul_left _ h2
    _ = 128 ^ (k + l) := (pow_add _ _ _).symm

/-- A `k`-slot polynomial padded to `4` slots with constants. -/
def padP (k : ℕ) (P : TPoly) : TPoly := rawG k P [(c96 (4 - k), false, 1)]

lemma evPK_padP {k : ℕ} (hk : k ≤ 4) (P : TPoly) (hP : ∀ t ∈ P, t.1 < 128 ^ k) (z : Fin 96 → ℝ) :
    evPK 4 (padP k P) z = evPK k P z := by
  have h := evPK_rawG k (4 - k) P [(c96 (4 - k), false, 1)] hP z
  rw [Nat.add_sub_cancel' hk] at h
  rw [padP, h]
  simp [evPK, sv, evK_c96]

lemma padP_rawG_split (m k : ℕ) (P Q : TPoly) :
    padP m (rawG k P Q) = P.flatMap fun t => padP m (rawG k [t] Q) := by
  simp only [padP, rawG, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]

lemma sum_grpV_split (m k : ℕ) (P Q : TPoly) (s : Bool) (N : ℕ) (rs : List ℕ) (z : Fin 96 → ℝ) :
    ((P.map fun t => ((padP m (rawG k [t] Q), s, N, rs) : Grp)).map fun g => grpV g z).sum =
      grpV (padP m (rawG k P Q), s, N, rs) z := by
  rw [padP_rawG_split, grpV, evPK_flatMap, ← List.sum_map_mul_left, List.map_map]
  rfl

/-- The integer data of a row: `T₀ = ap/aq`, `T₁ = bp/bq`, the common denominator `D`, the S0 weight
`NS` and tree `QT`, Gram terms `(f, c, L, GP, rs)`, weight terms `(i, j, k, l, w, rs)` and products
`(f, g, z, rs)`. -/
structure RowD where
  ap : ℕ
  aq : ℕ
  bp : ℕ
  bq : ℕ
  D : ℕ
  NS : ℕ
  QT : NT
  grams : List (BForm × ℕ × List TPoly × TPoly × List ℕ)
  wts : List ((Fin 24 × Fin 24 × Fin 24 × Fin 24) × ℕ × List ℕ)
  prods : List (BForm × BForm × ℕ × List ℕ)
  nuNeg : Bool
  nuN : ℕ

namespace RowD

variable (R : RowD)

/-- The polynomial of a form, with its slot count and scale. -/
def fPol : BForm → TPoly
  | .a => aP R.ap R.aq
  | .b => bP R.bp R.bq
  | .cbar => cbP
  | .cap i j => capP i j

/-- The slots of a form. -/
def fSl : BForm → ℕ
  | .a => 1
  | .b => 1
  | .cbar => 2
  | .cap _ _ => 2

/-- The scale of a form. -/
def fSc : BForm → ℕ
  | .a => R.aq
  | .b => R.bq
  | .cbar => 240000
  | .cap _ _ => 2500

lemma fSl_le (f : BForm) : fSl f ≤ 2 := by cases f <;> simp [fSl]

lemma capP_lt (i j : Fin 24) : ∀ t ∈ capP i j, t.1 < 128 ^ 2 := by
  intro t ht
  simp only [capP, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at ht
  rcases ht with rfl | ⟨a, b, hu⟩
  · norm_num
  · refine rawG_lt (k := 1) (l := 1) _ _ (fun u hu => ?_) (linD_lt (by omega) _) t hu
    obtain ⟨v, hv, e⟩ := smulP_fst _ _ u hu
    rw [e]; exact linD_lt (by omega) _ v hv

lemma cbP_lt : ∀ t ∈ cbP, t.1 < 128 ^ 2 := by
  intro t ht
  obtain ⟨e, -, h⟩ := List.mem_flatMap.1 ht
  exact capP_lt _ _ t h

lemma fPol_lt (f : BForm) : ∀ t ∈ R.fPol f, t.1 < 128 ^ fSl f := by
  cases f with
  | a => intro t ht; simp only [fPol, aP, List.mem_append, List.mem_map, List.mem_singleton] at ht
         rcases ht with ⟨i, -, rfl⟩ | rfl <;> simp [fSl] <;> omega
  | b => intro t ht; simp only [fPol, bP, List.mem_append, List.mem_map, List.mem_singleton] at ht
         rcases ht with ⟨i, -, rfl⟩ | rfl <;> simp [fSl] <;> omega
  | cbar => exact cbP_lt
  | cap i j => exact capP_lt i j

lemma evPK_fPol {T0 T1 : ℝ} (h0 : (R.aq : ℝ) * T0 = R.ap) (h1 : (R.bq : ℝ) * T1 = R.bp)
    (f : BForm) (x : XB) : evPK (fSl f) (R.fPol f) (Yq x) = R.fSc f * bval T0 T1 x f := by
  cases f with
  | a => simp only [fSl, fPol, fSc, evPK_aP, bval]; rw [← h0]; ring
  | b => simp only [fSl, fPol, fSc, evPK_bP, bval]; rw [← h1]; ring
  | cbar => simp only [fSl, fPol, fSc, evPK_cbP T0 T1]; push_cast; ring
  | cap i j => simp only [fSl, fPol, fSc, evPK_capP, bval]; push_cast; ring

/-- The Gram check: linear forms, normal form, and codes of `GP` in two slots. -/
def gramOK (g : BForm × ℕ × List TPoly × TPoly × List ℕ) : Bool :=
  g.2.2.1.all lin1 && g.2.2.2.1.all (fun t => Nat.blt t.1 16384) &&
    eqDZ (acc2 (g.2.2.1.flatMap fun l => rawG 1 l l) (AT.zero 14)) (acc2 g.2.2.2.1 (AT.zero 14))

/-- The groups of the generator terms. -/
def gG (g : BForm × ℕ × List TPoly × TPoly × List ℕ) : Grp :=
  (padP (fSl g.1 + 2) (rawG (fSl g.1) (R.fPol g.1) g.2.2.2.1), false, g.2.1, g.2.2.2.2)

def wG (w : (Fin 24 × Fin 24 × Fin 24 × Fin 24) × ℕ × List ℕ) : Grp :=
  (rawG 2 (capP w.1.1 w.1.2.1) (capP w.1.2.2.1 w.1.2.2.2), false, w.2.1, w.2.2)

def zG (p : BForm × BForm × ℕ × List ℕ) : Grp :=
  (padP (fSl p.1 + fSl p.2.1) (rawG (fSl p.1) (R.fPol p.1) (R.fPol p.2.1)), false, p.2.2.1, p.2.2.2)

/-- A Gram group split by the outer terms of its form (each piece has at most `|GP|` members). -/
def gGs (g : BForm × ℕ × List TPoly × TPoly × List ℕ) : List Grp :=
  (R.fPol g.1).map fun t => (padP (fSl g.1 + 2) (rawG (fSl g.1) [t] g.2.2.2.1), false, g.2.1, g.2.2.2.2)

/-- A product group split by the outer terms of its first form. -/
def zGs (p : BForm × BForm × ℕ × List ℕ) : List Grp :=
  (R.fPol p.1).map fun t =>
    (padP (fSl p.1 + fSl p.2.1) (rawG (fSl p.1) [t] (R.fPol p.2.1)), false, p.2.2.1, p.2.2.2)

/-- The generator groups. -/
def LΦ : List Grp := R.grams.flatMap R.gGs ++ R.wts.map wG ++ R.prods.flatMap R.zGs

/-- The orbit data of the row. -/
noncomputable def OD : OrbitBData where
  orb := orbW
  S := fun x => ((R.NS : ℝ) / R.D) * sqS (qv R.QT) (Yq x)
  grams := R.grams.map fun g => (g.1, fun x => ((g.2.1 * R.fSc g.1 : ℕ) : ℝ) / R.D * gsq g.2.2.1 (Yq x))
  wts := R.wts.map fun w => (w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2, (w.2.1 : ℝ) * 2500 ^ 2 / R.D)
  prods := R.prods.map fun p => (p.1, p.2.1, (p.2.2.1 : ℝ) * R.fSc p.1 * R.fSc p.2.1 / R.D)
  nu := (sv R.nuNeg R.nuN : ℝ) / R.D
  R := fun _ _ => 0
  dhat := fun _ => 0
  β0 := 0
  β1 := 0
  β2 := 0

lemma OD_orb : R.OD.orb = orbW := by unfold OD; dsimp only

/-- The `ν` group. -/
def nuG (rs : List ℕ) : Grp := ([(c96 4, false, 1)], !R.nuNeg, R.nuN, rs)

lemma grpV_nuG (hD : R.D ≠ 0) (rs : List ℕ) (z : Fin 96 → ℝ) :
    grpV (R.nuG rs) z = -((R.D : ℝ) * R.OD.nu) := by
  have hDr : (R.D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  simp only [grpV, nuG, OD, evPK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evK_c96]
  field_simp
  cases R.nuNeg <;> simp [sv]

theorem PhiB_OD {T0 T1 : ℝ} (h0 : (R.aq : ℝ) * T0 = R.ap) (h1 : (R.bq : ℝ) * T1 = R.bp)
    (hD : R.D ≠ 0) (hsc : ∀ f, R.fSc f ≠ 0) (hg : ∀ g ∈ R.grams, gramOK g = true) (x : XB) :
    PhiB T0 T1 R.OD.gen x = (1 / (R.D : ℝ)) * ((sv false R.NS : ℝ) * sqS (qv R.QT) (Yq x) +
      (R.LΦ.map fun g => grpV g (Yq x)).sum) := by
  have hDr : (R.D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  have hscr : ∀ f, (R.fSc f : ℝ) ≠ 0 := fun f => Nat.cast_ne_zero.2 (hsc f)
  have eG : ∀ g ∈ R.grams, grpV (R.gG g) (Yq x) =
      (g.2.1 * R.fSc g.1 : ℕ) * (bval T0 T1 x g.1 * gsq g.2.2.1 (Yq x)) := fun g hgm => by
    have hok := hg g hgm
    simp only [gramOK, Bool.and_eq_true, List.all_eq_true] at hok
    have hGP : ∀ t ∈ g.2.2.2.1, t.1 < 128 ^ 2 := fun t ht => by
      have := hok.1.2 t ht; simp only [bltK, decide_eq_true_iff] at this; simpa using this
    simp only [grpV, gG, sv, cond_false]
    rw [evPK_padP (by have := fSl_le g.1; omega) _ (rawG_lt _ _ (R.fPol_lt g.1) hGP),
      evPK_rawG _ _ _ _ (R.fPol_lt g.1), R.evPK_fPol h0 h1,
      ← gsq_eq g.2.2.1 (List.all_eq_true.2 hok.1.1) g.2.2.2.1 hok.2]
    push_cast; ring
  have eW : ∀ w ∈ R.wts, grpV (wG w) (Yq x) =
      (w.2.1 : ℝ) * 2500 ^ 2 * (capB x w.1.1 w.1.2.1 * capB x w.1.2.2.1 w.1.2.2.2) := fun w _ => by
    simp only [grpV, wG, sv, cond_false]
    have e := evPK_rawG 2 2 (capP w.1.1 w.1.2.1) (capP w.1.2.2.1 w.1.2.2.2) (capP_lt _ _) (Yq x)
    rw [show (2 + 2 : ℕ) = 4 from rfl] at e
    rw [e, evPK_capP, evPK_capP]
    push_cast; ring
  have eZ : ∀ p ∈ R.prods, grpV (R.zG p) (Yq x) = (p.2.2.1 : ℝ) * R.fSc p.1 * R.fSc p.2.1 *
      (bval T0 T1 x p.1 * bval T0 T1 x p.2.1) := fun p _ => by
    simp only [grpV, zG, sv, cond_false]
    rw [evPK_padP (by have := fSl_le p.1; have := fSl_le p.2.1; omega) _
        (rawG_lt _ _ (R.fPol_lt p.1) (R.fPol_lt p.2.1)),
      evPK_rawG _ _ _ _ (R.fPol_lt p.1), R.evPK_fPol h0 h1, R.evPK_fPol h0 h1]
    push_cast; ring
  have hGs : (R.grams.map fun g => bval T0 T1 x g.1 *
      (((g.2.1 * R.fSc g.1 : ℕ) : ℝ) / R.D * gsq g.2.2.1 (Yq x))).sum =
      (1 / (R.D : ℝ)) * (R.grams.map fun g => grpV (R.gG g) (Yq x)).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun g hgm => ?_)
    rw [eG g hgm]; field_simp
  have hWs : (R.wts.map fun w => (w.2.1 : ℝ) * 2500 ^ 2 / R.D *
      (capB x w.1.1 w.1.2.1 * capB x w.1.2.2.1 w.1.2.2.2)).sum =
      (1 / (R.D : ℝ)) * (R.wts.map fun w => grpV (wG w) (Yq x)).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    rw [eW w hw]; field_simp
  have hZs : (R.prods.map fun p => (p.2.2.1 : ℝ) * R.fSc p.1 * R.fSc p.2.1 / R.D *
      (bval T0 T1 x p.1 * bval T0 T1 x p.2.1)).sum =
      (1 / (R.D : ℝ)) * (R.prods.map fun p => grpV (R.zG p) (Yq x)).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [eZ p hp]; have := hscr p.1; have := hscr p.2.1; field_simp
  have hgs : ∀ g, ((R.gGs g).map fun h => grpV h (Yq x)).sum = grpV (R.gG g) (Yq x) := fun g =>
    sum_grpV_split _ _ _ _ _ _ _ _
  have hzs : ∀ p, ((R.zGs p).map fun h => grpV h (Yq x)).sum = grpV (R.zG p) (Yq x) := fun p =>
    sum_grpV_split _ _ _ _ _ _ _ _
  simp only [PhiB, OrbitBData.gen, OD, LΦ, List.map_append, List.sum_append, List.map_flatMap,
    sum_flatMapR, hgs, hzs, List.map_map, Function.comp_def]
  rw [hGs, hWs, hZs]
  simp only [sv, cond_false, Int.cast_natCast]
  field_simp
  ring

/-- The side condition of a form, as a Boolean. -/
def fOK : BForm → Bool
  | .cap i j => decide (Adj i j)
  | _ => true

lemma BOK_of_fOK {f : BForm} (h : fOK f = true) : BOK f := by
  cases f <;> simp_all [fOK, BOK]

lemma sqS_nn (q : ℕ → ℕ → ℤ) (z : Fin 96 → ℝ) : 0 ≤ sqS q z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gsq_nn (L : List TPoly) (z : Fin 96 → ℝ) : 0 ≤ gsq L z :=
  List.sum_nonneg fun t ht => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht; exact sq_nonneg _

/-- **A class B row from kernel checks.** The S0 Reynolds sum of the tree `QT`, the groups of the
generator terms, the multipliers, `ρ` and `ν` accumulated from the empty tree, and the final walk, with
the Boolean side checks, give the orbit certificate of the row, `ρ = rhoOf D Rp`, `L = Σ|ρ|`. The identity
`hid` comes from `identity_of_kernel` or `identity_of_segs`. -/
theorem checkB_row {T0 T1 : ℝ} (h0 : (R.aq : ℝ) * T0 = R.ap) (h1 : (R.bq : ℝ) * T1 = R.bp)
    (hD : R.D ≠ 0) (hsc : ∀ f, R.fSc f ≠ 0)
    (hg : ∀ g ∈ R.grams, (gramOK g && fOK g.1) = true)
    (hw : ∀ w ∈ R.wts, (fOK (.cap w.1.1 w.1.2.1) && fOK (.cap w.1.2.2.1 w.1.2.2.2)) = true)
    (hz : ∀ p ∈ R.prods, (fOK p.1 && fOK p.2.1) = true)
    (MS : List (MulT × List ℕ)) (hMS : ∀ m ∈ MS, mulOK m.1 = true) (Rp : TPoly) (rsR rsN : List ℕ)
    (hid : ∀ z, (sv false R.NS : ℝ) * ∑ k : Fin 1152, sqS (qv R.QT) (famW k z) +
      ∑ k : Fin 1152, ((R.LΦ ++ MS.map (fun m => mulG m.1 m.2) ++ [(Rp, false, 1, rsR), R.nuG rsN]).map
        fun g => grpV g (famW k z)).sum = 0)
    (hemp : R.OD.nu + (((Rp.map fun t => t.2.2).sum : ℚ) / R.D : ℚ) * (1 + T1 + T1 ^ 2) < 0) :
    CheckBOrbitY T0 T1 R.OD (rhoOf R.D Rp) (((Rp.map fun t => t.2.2).sum : ℚ) / R.D) := by
  refine { orb_nn := ?_, S_nn := ?_, grams_nn := ?_, grams_ok := ?_, wts_nn := ?_, wts_ok := ?_, prods_nn := ?_, prods_ok := ?_, rem := ?_, deg := ?_, l1 := ?_, empty := ?_ }
  · rw [R.OD_orb]; exact orbW_nn
  · exact fun x => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sqS_nn _ _)
  · intro g hgm x
    obtain ⟨g0, -, rfl⟩ := List.mem_map.1 hgm
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (gsq_nn _ _)
  · intro g hgm
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hgm
    exact BOK_of_fOK (Bool.and_eq_true _ _ ▸ hg g0 hg0).2
  · intro w hwm
    obtain ⟨w0, -, rfl⟩ := List.mem_map.1 hwm
    exact div_nonneg (by positivity) (Nat.cast_nonneg _)
  · intro w hwm
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hwm
    have h := hw w0 hw0
    simp only [Bool.and_eq_true] at h
    exact ⟨BOK_of_fOK h.1, BOK_of_fOK h.2⟩
  · intro p hpm
    obtain ⟨p0, -, rfl⟩ := List.mem_map.1 hpm
    exact div_nonneg (by positivity) (Nat.cast_nonneg _)
  · intro p hpm
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hpm
    have h := hz p0 hp0
    simp only [Bool.and_eq_true] at h
    exact ⟨BOK_of_fOK h.1, BOK_of_fOK h.2⟩
  · exact rem_of_kernel T0 T1 R.OD R.OD_orb R.D hD R.QT false R.NS R.LΦ MS hMS Rp rsR (R.nuG rsN)
      (R.grpV_nuG hD rsN)
      (R.PhiB_OD h0 h1 hD hsc (fun g hgm => (Bool.and_eq_true _ _ ▸ hg g hgm).1))
      hid
  · exact rhoOf_deg R.D Rp
  · exact (rhoOf_l1 R.D Rp).le
  · exact_mod_cast hemp

end RowD

end D4Packing.Capture.Files
