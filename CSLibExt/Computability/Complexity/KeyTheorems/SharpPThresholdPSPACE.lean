/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PPSubsetPSPACE
import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Cleanup
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Data.List.OfFn

/-!
# Threshold languages of #P functions are in PSPACE

For every `#P` function `f` witnessed by polynomial `p` and verifier `R`, the threshold language
`thresholdLang f` actually lies in `PP` (hence in `PSPACE` via `PPSubsetPSPACE.pp_subset_pspace`):
given `y` decoding to `(x, k)` and `p(|y|) + 1` random bits `b :: u₁ ++ u₂` (`|u₁| = p(|x|)`),
if `k = 0` we accept unconditionally; otherwise on `b = true` we run `R(x, u₁)` and on `b = false`
we accept iff `k ≤ bitsVal u₁ + 1`. The total accepting count is `2^d · (f(x) + 2^m + 1 - k)` when
`1 ≤ k ≤ 2^m` (and `2^d · f(x) ≤ 2^{m+d}` when `k > 2^m`), which strictly exceeds half of
`2^{m+d+1}` iff `k ≤ f(x)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Threshold language of a counting function.** For a function $f$ from bitstrings to
natural numbers, the threshold language of $f$ is the decision problem that accepts a bitstring
$y$ exactly when decoding $y$ with the canonical bitstring encoding of pairs of a bitstring and
a natural number succeeds and gives a pair $(x, k)$ with $k \le f(x)$; bitstrings that do not
decode are rejected. -/
noncomputable def thresholdLang (f : List Bool → ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun y =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List Bool × ℕ) y with
  | some (x, k) => decide (k ≤ f x)
  | none => false

end MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE

end

namespace MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Impl

open Turing Function Polynomial
open Cslib.Complexity.Classes Cslib.Complexity.FramedCNF
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Recursive

/-! ### Part 1: Pure PP counting proof for `thresholdLang f` -/

private theorem bitsVal_nil : bitsVal [] = 0 := rfl

private theorem bitsVal_cons (b : Bool) (t : List Bool) :
    bitsVal (b :: t) = 2 * bitsVal t + if b then 1 else 0 := by
  cases b <;> rfl

def incBits : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incBits t

theorem bitsVal_incBits (bs : List Bool) : bitsVal (incBits bs) = bitsVal bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
      cases b with
      | false => simp [incBits, bitsVal_cons]
      | true =>
          simp only [incBits, bitsVal_cons, ih, Bool.false_eq_true, ↓reduceIte]
          omega

theorem bitsVal_lt_two_pow (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal_nil]
  | cons b t ih =>
      cases b <;> simp [bitsVal_cons, pow_succ] <;> omega

def toBits (m : ℕ) (v : ℕ) : Fin m → Bool :=
  fun i => (v / 2 ^ i.val) % 2 == 1

theorem bitsVal_ofFn_toBits (m : ℕ) (v : ℕ) (hv : v < 2 ^ m) :
    bitsVal (List.ofFn (toBits m v)) = v := by
  induction m generalizing v with
  | zero =>
      simp only [pow_zero] at hv
      have hv0 : v = 0 := by omega
      subst hv0; rfl
  | succ m ih =>
      rw [List.ofFn_succ]
      have htail : (fun i : Fin m => toBits (m + 1) v i.succ) = toBits m (v / 2) := by
        funext i
        simp only [toBits, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      rw [htail]
      have hv2 : v / 2 < 2 ^ m := by
        rw [pow_succ'] at hv; omega
      have hih := ih (v / 2) hv2
      have h0 : toBits (m + 1) v 0 = decide (v % 2 = 1) := by
        simp only [toBits, Fin.val_zero, pow_zero, Nat.div_one]
        exact Bool.eq_iff_iff.mpr (by simp)
      rw [h0]
      by_cases hp : v % 2 = 1
      · simp [hp, bitsVal_cons, hih]; omega
      · simp [hp, bitsVal_cons, hih]; omega

theorem toBits_bitsVal (m : ℕ) (u : Fin m → Bool) :
    toBits m (bitsVal (List.ofFn u)) = u := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
      funext i
      rw [List.ofFn_succ]
      have htail := ih (fun j : Fin m => u j.succ)
      refine Fin.cases ?_ ?_ i
      · cases hu0 : u 0 <;> simp [toBits, bitsVal_cons]
      · intro j
        have hj := congrFun htail j
        cases hu0 : u 0
        · simp only [toBits, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at hj ⊢
          rw [bitsVal_cons]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hdiv : (2 * bitsVal (List.ofFn fun k : Fin m => u k.succ)) / 2 =
              bitsVal (List.ofFn fun k : Fin m => u k.succ) := by omega
          rw [hdiv]; exact hj
        · simp only [toBits, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at hj ⊢
          rw [bitsVal_cons]
          simp only [↓reduceIte]
          have hdiv : (2 * bitsVal (List.ofFn fun k : Fin m => u k.succ) + 1) / 2 =
              bitsVal (List.ofFn fun k : Fin m => u k.succ) := by omega
          rw [hdiv]; exact hj

def bitsEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun u := ⟨bitsVal (List.ofFn u), by simpa using bitsVal_lt_two_pow (List.ofFn u)⟩
  invFun v := toBits m v.val
  left_inv u := toBits_bitsVal m u
  right_inv v := Fin.ext (bitsVal_ofFn_toBits m v.val v.isLt)

theorem card_bitsVal_ge (m k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {u : Fin m → Bool | k ≤ bitsVal (List.ofFn u) + 1} =
      if k ≤ 2 ^ m then 2 ^ m + 1 - k else 0 := by
  classical
  have h1 : Set.ncard {u : Fin m → Bool | k ≤ bitsVal (List.ofFn u) + 1} =
      (Finset.univ.filter fun u : Fin m → Bool => k ≤ bitsVal (List.ofFn u) + 1).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext u; simp
  rw [h1]
  have h2 : (Finset.univ.filter fun u : Fin m → Bool => k ≤ bitsVal (List.ofFn u) + 1).card =
      (Finset.univ.filter fun v : Fin (2 ^ m) => k ≤ v.val + 1).card := by
    refine Finset.card_bij (fun u _ => bitsEquiv m u) (fun u hu => ?_) (fun u₁ _ u₂ _ h => ?_)
      (fun v hv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitsEquiv] at hu ⊢
      exact hu
    · exact (bitsEquiv m).injective h
    · refine ⟨(bitsEquiv m).symm v, ?_, (bitsEquiv m).apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hv' : bitsVal (List.ofFn ((bitsEquiv m).symm v)) = v.val :=
        bitsVal_ofFn_toBits m v.val v.isLt
      omega
  rw [h2]
  have h3 : (Finset.univ.filter fun v : Fin (2 ^ m) => k ≤ v.val + 1).card =
      ((Finset.range (2 ^ m)).filter fun v => k - 1 ≤ v).card := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_) (fun v₁ _ v₂ _ h => Fin.ext h)
      (fun n hn => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hv ⊢
      exact ⟨v.isLt, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨⟨n, hn.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [h3]
  have hfilt : (Finset.range (2 ^ m)).filter (fun v => k - 1 ≤ v) = Finset.Ico (k - 1) (2 ^ m) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, Nat.card_Ico]
  split_ifs <;> omega

def threshVerif (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) :
    List Bool × List Bool → Bool := fun (y, r) =>
  match bitDecode (α := List Bool × ℕ) y with
  | none => false
  | some (x, k) =>
      if k = 0 then true
      else
        match r with
        | [] => false
        | b :: u =>
            let u₁ := u.take (p.eval x.length)
            if b then R (x, u₁)
            else decide (¬ (bitsVal (incBits u₁) < k))

theorem length_bitEncode_listBool (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
      change (delimit [b] ++ bitEncode t).length = _
      simp [delimit, ih]; omega

private theorem eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem bitEncode_eq_of_bitDecode_listBool :
    ∀ (p x : List Bool), bitDecode (α := List Bool) p = some x → bitEncode x = p := by
  intro p
  induction hp : p.length using Nat.strong_induction_on generalizing p with
  | ind len ih =>
      intro x hd
      cases p with
      | nil =>
          have hx : x = [] := by
            change (some [] : Option (List Bool)) = some x at hd
            exact (Option.some.inj hd).symm
          subst hx; rfl
      | cons b t =>
          cases hu : undelimit (b :: t) with
          | none =>
              have hnone := Cslib.Complexity.PolynomialEncoding.decode_list_none_of_undelimit_none
                (α := Bool) (by simp) hu
              rw [hnone] at hd; cases hd
          | some v =>
              obtain ⟨blk, rest⟩ := v
              have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
              have hlen := congrArg List.length he
              simp only [List.length_append, length_delimit] at hlen
              rw [he, Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at hd
              cases hblk : bitDecode (α := Bool) blk with
              | none => simp [hblk] at hd
              | some bit =>
                  cases hrest : bitDecode (α := List Bool) rest with
                  | none => simp [hblk, hrest] at hd
                  | some xs =>
                      simp only [hblk, hrest, Option.bind_some, Option.map_some,
                        Option.some.injEq] at hd
                      subst hd
                      have hbe_blk : bitEncode bit = blk := by
                        cases blk with
                        | nil => cases hblk
                        | cons b0 t0 =>
                            cases t0 with
                            | nil =>
                                change some b0 = some bit at hblk
                                rw [Option.some.inj hblk]; rfl
                            | cons _ _ => cases hblk
                      have hbe_rest : bitEncode xs = rest :=
                        ih rest.length (by omega) rest rfl xs hrest
                      change delimit (bitEncode bit) ++ bitEncode xs = _
                      rw [hbe_blk, hbe_rest, ← he]

private theorem bitDecode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (y : List Bool) :
    bitDecode (α := α × β) y =
      match undelimit y with
      | none => none
      | some (p, r) =>
          match bitDecode (α := α) p, bitDecode (α := β) r with
          | some a, some b => some (a, b)
          | _, _ => none := by
  unfold bitDecode BitstringEncoding.instProd
  rfl

theorem length_le_of_bitDecode_pair {y x : List Bool} {k : ℕ}
    (h : bitDecode (α := List Bool × ℕ) y = some (x, k)) :
    x.length ≤ y.length := by
  have he : ∃ p r, y = delimit p ++ r ∧ bitDecode (α := List Bool) p = some x := by
    rw [bitDecode_prod_eq] at h
    cases hu : undelimit y with
    | none => simp [hu] at h
    | some v =>
        obtain ⟨p, r⟩ := v
        simp only [hu] at h
        cases hp : bitDecode (α := List Bool) p with
        | none => simp [hp] at h
        | some a =>
            cases hr : bitDecode (α := ℕ) r with
            | none => simp [hp, hr] at h
            | some b =>
                simp only [hp, hr, Option.some.injEq, Prod.mk.injEq] at h
                exact ⟨p, r, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu, h.1 ▸ hp⟩
  obtain ⟨p, r, rfl, hp⟩ := he
  have hinv : bitEncode x = p := bitEncode_eq_of_bitDecode_listBool p x hp
  have hpx : x.length ≤ p.length := by rw [← hinv, length_bitEncode_listBool]; omega
  simp only [List.length_append, length_delimit]
  omega

theorem thresholdLang_mem_PP_of_isPolyTime {f : List Bool → ℕ} {p : Polynomial ℕ}
    {R : List Bool × List Bool → Bool}
    (hf : ∀ x, f x = Set.ncard {w : Fin (p.eval x.length) → Bool | R (x, List.ofFn w) = true})
    (hV : IsPolyTime (threshVerif p R)) :
    MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.thresholdLang f ∈ PP := by
  classical
  refine ⟨p + Polynomial.C 1, threshVerif p R, hV, fun y => ?_⟩
  let q := (p + Polynomial.C 1).eval y.length
  have hq : q = p.eval y.length + 1 := by simp [q]
  cases hd : bitDecode (α := List Bool × ℕ) y with
  | none =>
      have hL : MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.thresholdLang f y =
          false := by
        simp [MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.thresholdLang, hd]
      have h0 : Set.ncard {r : Fin q → Bool | threshVerif p R (y, List.ofFn r) = true} = 0 := by
        have hempty : {r : Fin q → Bool | threshVerif p R (y, List.ofFn r) = true} = ∅ := by
          ext r; simp [threshVerif, hd]
        rw [hempty, Set.ncard_empty]
      rw [hL]
      change (false = true → _) ∧ (false = false →
        2 * Set.ncard {r : Fin q → Bool | threshVerif p R (y, List.ofFn r) = true} ≤ 2 ^ q)
      rw [h0]
      simp
  | some xk =>
      obtain ⟨x, k⟩ := xk
      have hL : MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.thresholdLang f y =
          decide (k ≤ f x) := by
        simp [MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.thresholdLang, hd]
      by_cases hk0 : k = 0
      · subst hk0
        have hall : {r : Fin q → Bool | threshVerif p R (y, List.ofFn r) = true} = Set.univ := by
          ext r; simp [threshVerif, hd]
        have hcard : Set.ncard {r : Fin q → Bool | threshVerif p R (y, List.ofFn r) = true} =
            2 ^ q := by
          rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
        have hpos : 0 < 2 ^ q := pow_pos (by omega) q
        rw [hL]
        change (decide (0 ≤ f x) = true →
          2 * Set.ncard {r : Fin q → Bool | threshVerif p R (y, List.ofFn r) = true} > 2 ^ q) ∧
          (decide (0 ≤ f x) = false → _)
        rw [hcard]
        simp only [Nat.zero_le, decide_true, Bool.true_eq_false, false_implies, and_true,
          true_implies]
        omega
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hxle : x.length ≤ y.length := length_le_of_bitDecode_pair hd
        have hmle : p.eval x.length ≤ p.eval y.length := eval_mono_nat p hxle
        set m := p.eval x.length
        set d := p.eval y.length - m
        have hqeq : q = 1 + (m + d) := by omega
        -- Split Fin q → Bool ≃ Bool × (Fin m → Bool) × (Fin d → Bool)
        let eSplit : (Fin q → Bool) ≃ Bool × (Fin m → Bool) × (Fin d → Bool) :=
          { toFun := fun r =>
              (r ⟨0, by omega⟩,
               fun i => r ⟨i.val + 1, by omega⟩,
               fun j => r ⟨m + 1 + j.val, by omega⟩)
            invFun := fun ⟨b, u₁, u₂⟩ i =>
              if h0 : i.val = 0 then b
              else if h1 : i.val ≤ m then u₁ ⟨i.val - 1, by omega⟩
              else u₂ ⟨i.val - m - 1, by omega⟩
            left_inv := fun r => by
              funext i
              by_cases h0 : i.val = 0
              · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
              · by_cases h1 : i.val ≤ m
                · simp only [h0, h1, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
                · simp only [h0, h1, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
            right_inv := fun ⟨b, u₁, u₂⟩ => by
              refine Prod.ext (by simp) (Prod.ext ?_ ?_)
              · funext i
                simp only [show i.val + 1 ≠ 0 by omega, ↓reduceDIte, show i.val + 1 ≤ m by omega]
                rfl
              · funext j
                simp only [show m + 1 + j.val ≠ 0 by omega, ↓reduceDIte,
                  show ¬ (m + 1 + j.val ≤ m) by omega]
                congr 1; exact Fin.ext (by dsimp; omega) }
        have hofFn_split : ∀ r : Fin q → Bool,
            List.ofFn r =
              (eSplit r).1 :: (List.ofFn (eSplit r).2.1 ++ List.ofFn (eSplit r).2.2) := by
          intro r
          apply List.ext_getElem
          · simp [hqeq]; omega
          · intro i hi1 hi2
            simp only [List.getElem_ofFn]
            cases i with
            | zero => rfl
            | succ j =>
                simp only [List.getElem_cons_succ]
                by_cases hj : j < m
                · rw [List.getElem_append_left (by simp [hj]), List.getElem_ofFn]
                  rfl
                · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
                  simp only [eSplit, List.length_ofFn]
                  congr 1; exact Fin.ext (by dsimp; omega)
        have htake : ∀ r : Fin q → Bool,
            ((List.ofFn (eSplit r).2.1 ++ List.ofFn (eSplit r).2.2).take m) =
              List.ofFn (eSplit r).2.1 := by
          intro r
          rw [List.take_left' (by simp)]
        have hverif : ∀ r : Fin q → Bool,
            threshVerif p R (y, List.ofFn r) =
              if (eSplit r).1 then R (x, List.ofFn (eSplit r).2.1)
              else decide (k ≤ bitsVal (List.ofFn (eSplit r).2.1) + 1) := by
          intro r
          rw [hofFn_split r]
          simp only [threshVerif, hd, hk0, ↓reduceIte, bitsVal_incBits, not_lt]
          rw [show p.eval x.length = m from rfl, htake r]
        have hcard_eq :
            Set.ncard {r : Fin q → Bool | threshVerif p R (y, List.ofFn r) = true} =
              (f x + Set.ncard {u : Fin m → Bool | k ≤ bitsVal (List.ofFn u) + 1}) * 2 ^ d := by
          have hS : Set.ncard {r : Fin q → Bool | threshVerif p R (y, List.ofFn r) = true} =
              (Finset.univ.filter fun p : Bool × (Fin m → Bool) × (Fin d → Bool) =>
                (if p.1 then R (x, List.ofFn p.2.1)
                 else decide (k ≤ bitsVal (List.ofFn p.2.1) + 1)) = true).card := by
            rw [Set.ncard_eq_toFinset_card']
            refine Finset.card_bij (fun r _ => eSplit r) (fun r hr => ?_)
              (fun r₁ _ r₂ _ h => eSplit.injective h) (fun z hz => ?_)
            · simp only [Set.mem_toFinset, Set.mem_ofPred_eq, hverif] at hr
              simpa using hr
            · refine ⟨eSplit.symm z, ?_, eSplit.apply_symm_apply z⟩
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq, hverif, eSplit.apply_symm_apply]
              simpa using hz
          rw [hS]
          have hprod :
              (Finset.univ.filter fun z : Bool × (Fin m → Bool) × (Fin d → Bool) =>
                (if z.1 then R (x, List.ofFn z.2.1)
                 else decide (k ≤ bitsVal (List.ofFn z.2.1) + 1)) = true).card =
              ((Finset.univ.filter fun u : Fin m → Bool => R (x, List.ofFn u) = true).card +
               (Finset.univ.filter fun u : Fin m → Bool => k ≤ bitsVal (List.ofFn u) + 1).card) *
                (Finset.univ : Finset (Fin d → Bool)).card := by
            rw [Nat.add_mul, ← Finset.card_product, ← Finset.card_product]
            -- Disjoint union of true branch and false branch
            let A := (Finset.univ.filter fun u : Fin m → Bool => R (x, List.ofFn u) = true) ×ˢ
              (Finset.univ : Finset (Fin d → Bool))
            let B := (Finset.univ.filter fun u : Fin m → Bool => k ≤ bitsVal (List.ofFn u) + 1) ×ˢ
              (Finset.univ : Finset (Fin d → Bool))
            have hbi : (Finset.univ.filter fun z : Bool × (Fin m → Bool) × (Fin d → Bool) =>
                (if z.1 then R (x, List.ofFn z.2.1)
                 else decide (k ≤ bitsVal (List.ofFn z.2.1) + 1)) = true) =
              A.image (fun p => (true, p)) ∪ B.image (fun p => (false, p)) := by
              ext ⟨b, u₁, u₂⟩
              cases b <;> simp [A, B]
            rw [hbi, Finset.card_union_of_disjoint]
            · rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
                Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
            · rw [Finset.disjoint_left]
              intro z hzA hzB
              simp only [Finset.mem_image] at hzA hzB
              rcases hzA with ⟨_, _, rfl⟩
              rcases hzB with ⟨_, _, h⟩
              cases h
          rw [hprod, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          have hf' : (Finset.univ.filter fun u : Fin m → Bool => R (x, List.ofFn u) = true).card =
              f x := by
            rw [hf x, Set.ncard_eq_toFinset_card']; congr 1; ext u; simp
          have hg' : (Finset.univ.filter fun u : Fin m → Bool =>
              k ≤ bitsVal (List.ofFn u) + 1).card =
              Set.ncard {u : Fin m → Bool | k ≤ bitsVal (List.ofFn u) + 1} := by
            rw [Set.ncard_eq_toFinset_card']; congr 1; ext u; simp
          rw [hf', hg']
        rw [hcard_eq, card_bitsVal_ge m k hk1]
        have hf_le : f x ≤ 2 ^ m := by
          rw [hf x, Set.ncard_eq_toFinset_card']
          calc (Set.toFinset _).card ≤ (Finset.univ : Finset (Fin m → Bool)).card :=
                Finset.card_le_univ _
            _ = 2 ^ m := by simp
        have h2q : 2 ^ q = 2 * (2 ^ m * 2 ^ d) := by
          rw [hqeq, pow_add, pow_add, pow_one]
        rw [h2q, hL]
        have hdpos : 0 < 2 ^ d := pow_pos (by omega) d
        by_cases hkm : k ≤ 2 ^ m
        · simp only [hkm, ↓reduceIte]
          constructor
          · intro hle
            have hkf : k ≤ f x := of_decide_eq_true hle
            have h1 : 2 ^ m < f x + (2 ^ m + 1 - k) := by omega
            have h2 := Nat.mul_lt_mul_of_pos_right h1 hdpos
            omega
          · intro hgt
            have hkf : ¬ k ≤ f x := of_decide_eq_false hgt
            have h1 : f x + (2 ^ m + 1 - k) ≤ 2 ^ m := by omega
            have h2 := Nat.mul_le_mul_right (2 ^ d) h1
            omega
        · simp only [hkm, ↓reduceIte, add_zero]
          have hkf : ¬ k ≤ f x := by omega
          simp only [decide_eq_false hkf, Bool.false_eq_true, false_implies, true_and]
          intro _
          have h2 := Nat.mul_le_mul_right (2 ^ d) hf_le
          omega

/-! ### Part 2: Polynomial-time `FinTM2` verifier for `threshVerif` -/

section ThreshTM

open MetaMathlibExt.TM2Program Cslib.Complexity.DenseSAT

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private theorem delimit_encSnd (a : List Bool) :
    delimit (Converter.encSnd a) = Converter.encFst a ++ [false] := by
  induction a with
  | nil => rfl
  | cons b t ih =>
      simp only [Converter.encSnd, Converter.encFst, List.flatMap_cons, List.cons_append,
        List.nil_append, delimit] at ih ⊢
      rw [ih]

private theorem bitEncode_pair_list (a b : List Bool) :
    bitEncode (a, b) = Converter.encFst a ++ false :: Converter.encSnd b := by
  change delimit (bitEncode a) ++ bitEncode b = _
  rw [Converter.bitEncode_list, Converter.bitEncode_list, delimit_encSnd]
  simp [List.append_assoc]

private theorem length_encFst (a : List Bool) : (Converter.encFst a).length = 6 * a.length := by
  simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

private theorem length_encSnd (a : List Bool) : (Converter.encSnd a).length = 3 * a.length := by
  simp only [Converter.encSnd, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

private theorem undelimit_length_eq :
    ∀ l a t, undelimit l = some (a, t) → 2 * a.length + 1 + t.length = l.length
  | [], _, _, h => by simp [undelimit] at h
  | false :: rest, a, t, h => by
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [Nat.add_comm]
  | [true], _, _, h => by simp [undelimit] at h
  | true :: b :: rest, a, t, h => by
      simp only [undelimit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨a', t'⟩, hrec, hpair⟩
      injection hpair with ha ht; subst ha; subst ht
      have := undelimit_length_eq rest a' t' hrec
      simp only [List.length_cons] at this ⊢
      omega

private def normNatBits : List Bool → List Bool
  | [] => []
  | [true] => [true]
  | [false] => [false, true]
  | b :: a :: t => b :: normNatBits (a :: t)

private theorem length_normNatBits_le (l : List Bool) :
    (normNatBits l).length ≤ l.length + 1 := by
  match l with
  | [] => simp [normNatBits]
  | [true] => simp [normNatBits]
  | [false] => simp [normNatBits]
  | b :: a :: t =>
      simp only [normNatBits, List.length_cons]
      have := length_normNatBits_le (a :: t)
      simp only [List.length_cons] at this
      omega

private theorem bitsVal_normNatBits_pos (b : Bool) (t : List Bool) :
    bitsVal (normNatBits (b :: t)) = (Computability.decodePosNum (b :: t) : ℕ) := by
  induction t generalizing b with
  | nil => cases b <;> rfl
  | cons a t ih =>
      cases b with
      | false =>
          simp only [normNatBits, bitsVal_cons, Computability.decodePosNum,
            PosNum.cast_bit0, ih a, Bool.false_eq_true, ↓reduceIte]
          omega
      | true =>
          simp only [normNatBits, bitsVal_cons, Computability.decodePosNum,
            List.cons_ne_nil, ↓reduceIte, PosNum.cast_bit1, ih a]
          omega

private theorem decodeNat_eq_bitsVal_normNatBits (l : List Bool) :
    Computability.decodeNat l = bitsVal (normNatBits l) := by
  cases l with
  | nil => rfl
  | cons b t =>
      rw [show Computability.decodeNat (b :: t) = (Computability.decodePosNum (b :: t) : ℕ) by
        simp [Computability.decodeNat, Computability.decodeNum]]
      exact (bitsVal_normNatBits_pos b t).symm

private theorem decodeNat_pos_of_cons (b : Bool) (t : List Bool) :
    1 ≤ Computability.decodeNat (b :: t) := by
  rw [show Computability.decodeNat (b :: t) = (Computability.decodePosNum (b :: t) : ℕ) by
    simp [Computability.decodeNat, Computability.decodeNum]]
  have hpos : ∀ q : PosNum, 1 ≤ (q : ℕ) := by
    intro q
    induction q with
    | one => decide
    | bit1 q ih => simp only [PosNum.cast_bit1]; omega
    | bit0 q ih => simp only [PosNum.cast_bit0]; omega
  exact hpos _

private def scanKSpec : List Bool → List Bool → Bool → List Bool
  | [], acc, last => if last then acc else true :: acc
  | b :: t, acc, _ => scanKSpec t (b :: acc) b

private theorem scanKSpec_cons (t : List Bool) (b : Bool) (acc : List Bool) :
    scanKSpec t (b :: acc) b = (normNatBits (b :: t)).reverse ++ acc := by
  induction t generalizing b acc with
  | nil => cases b <;> simp [scanKSpec, normNatBits]
  | cons a t ih =>
      simp only [scanKSpec, normNatBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih a (b :: acc)

private def cmpBitsAux : List Bool → List Bool → Bool → Bool
  | [], [], acc => acc
  | [], b :: bt, acc => cmpBitsAux [] bt (if b then true else acc)
  | a :: at', [], acc => cmpBitsAux at' [] (if a then false else acc)
  | a :: at', b :: bt, acc => cmpBitsAux at' bt (if a == b then acc else b)

private theorem cmpBitsAux_eq (a b : List Bool) (acc : Bool) :
    cmpBitsAux a b acc = decide (bitsVal a < bitsVal b ∨ (bitsVal a = bitsVal b ∧ acc = true)) := by
  induction a generalizing b acc with
  | nil =>
      induction b generalizing acc with
      | nil => cases acc <;> simp [cmpBitsAux, bitsVal_nil]
      | cons b bt ihb =>
          simp only [cmpBitsAux, ihb]
          cases b <;> cases acc <;>
            apply Bool.eq_iff_iff.mpr <;>
            simp only [bitsVal_nil, bitsVal_cons, decide_eq_true_eq, Bool.false_eq_true,
              ↓reduceIte, and_true, and_false, or_false] <;>
            omega
  | cons a at' iha =>
      cases b with
      | nil =>
          simp only [cmpBitsAux, iha]
          cases a <;> cases acc <;>
            apply Bool.eq_iff_iff.mpr <;>
            simp only [bitsVal_nil, bitsVal_cons, decide_eq_true_eq, Bool.false_eq_true,
              ↓reduceIte, and_true, and_false, or_false] <;>
            omega
      | cons b bt =>
          simp only [cmpBitsAux, iha]
          cases a <;> cases b <;> cases acc <;>
            (apply Bool.eq_iff_iff.mpr
             simp only [bitsVal_cons, decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true,
               Bool.true_eq_false, ↓reduceIte, and_true, and_false, or_false]
             omega)

private def hornerLoop (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | rem + 1, acc => hornerLoop p n rem (acc * n + p.coeff rem)

private theorem hornerLoop_eq (p : Polynomial ℕ) (n : ℕ) :
    ∀ (m acc : ℕ), hornerLoop p n m acc =
      acc * n ^ m + ∑ j ∈ Finset.range m, p.coeff j * n ^ j
  | 0, acc => by simp [hornerLoop]
  | m + 1, acc => by
      simp only [hornerLoop, hornerLoop_eq p n m, Finset.sum_range_succ]
      ring

private theorem hornerLoop_eval (p : Polynomial ℕ) (n : ℕ) :
    hornerLoop p n (p.natDegree + 1) 0 = p.eval n := by
  rw [hornerLoop_eq, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

private theorem horner_acc_le (p : Polynomial ℕ) (n : ℕ) :
    ∀ (m acc : ℕ), m ≤ p.natDegree + 1 →
      acc * (n + 1) ^ m + ∑ j ∈ Finset.range m, p.coeff j * (n + 1) ^ j ≤ p.eval (n + 1) →
      acc ≤ p.eval (n + 1) := by
  intro m acc _ h
  have h1 : 1 ≤ (n + 1) ^ m := Nat.one_le_pow m (n + 1) (by omega)
  have h2 : acc ≤ acc * (n + 1) ^ m := Nat.le_mul_of_pos_right acc h1
  omega

private def pushN {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (a : Γ k) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | c + 1, q => .push k (fun _ => a) (pushN k a c q)

private theorem stepAux_pushN {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (a : Γ k) (c : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushN k a c q) v S =
      TM2.stepAux q v (Function.update S k (List.replicate c a ++ S k)) := by
  induction c generalizing S with
  | zero =>
      simp only [pushN, List.replicate_zero, List.nil_append, Function.update_eq_self]
  | succ c ih =>
      simp only [pushN, TM2.stepAux, ih, Function.update_idem, Function.update_self,
        List.replicate_succ']
      simp [List.append_assoc]

private inductive TStk
  | inp | out | yBuf | yStk | rBuf | rStk | xEnc | xStk | xLen | kStk | acc | accBuf | u1Stk
  deriving DecidableEq

private instance : Fintype TStk where
  elems := {.inp, .out, .yBuf, .yStk, .rBuf, .rStk, .xEnc, .xStk, .xLen, .kStk, .acc, .accBuf,
    .u1Stk}
  complete x := by cases x <;> simp

private inductive TLab (d : ℕ)
  | readY | revY | readR | revR
  | undelX | undelXBit | revXEnc | parseX
  | checkK | scanK | revK | popB
  | hMulOuter (i : Fin (d + 1)) | hMulInner (i : Fin (d + 1))
  | hRestXLen (i : Fin (d + 1)) | hMovAcc (i : Fin (d + 1))
  | takeU | emitU1 | emitXInit | emitX | readOut
  | revU1 | incLoop | incCopy | revInc | cmpLt
  | clean (res : Bool) | done (res : Bool)
  deriving DecidableEq

private def tLabList (d : ℕ) : List (TLab d) :=
  [.readY, .revY, .readR, .revR, .undelX, .undelXBit, .revXEnc, .parseX,
   .checkK, .scanK, .revK, .popB, .takeU, .emitU1, .emitXInit, .emitX, .readOut,
   .revU1, .incLoop, .incCopy, .revInc, .cmpLt,
   .clean false, .clean true, .done false, .done true] ++
  (List.finRange (d + 1)).map TLab.hMulOuter ++
  (List.finRange (d + 1)).map TLab.hMulInner ++
  (List.finRange (d + 1)).map TLab.hRestXLen ++
  (List.finRange (d + 1)).map TLab.hMovAcc

private instance (d : ℕ) : Fintype (TLab d) :=
  Fintype.ofList (tLabList d) fun l => by
    cases l with
    | clean r | done r => cases r <;> simp [tLabList]
    | hMulOuter i | hMulInner i | hRestXLen i | hMovAcc i => simp [tLabList]
    | _ => simp [tLabList]

private abbrev TK (M : FinTM2) := M.K ⊕ TStk
private abbrev TΛ (d : ℕ) (M : FinTM2) := M.Λ ⊕ TLab d
private abbrev Tσ (M : FinTM2) := M.σ × Option Bool × Bool × Bool
private abbrev TΓ (M : FinTM2) : TK M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool

private local instance (M : FinTM2) : Flag (Tσ M) where
  tag b := (M.initialState, if b then some true else none, false, false)
  untag s := s.2.1.isSome
  untag_tag b := by cases b <;> rfl

private structure THost where
  inp : List Bool := []
  out : List Bool := []
  yBuf : List Bool := []
  yStk : List Bool := []
  rBuf : List Bool := []
  rStk : List Bool := []
  xEnc : List Bool := []
  xStk : List Bool := []
  xLen : List Bool := []
  kStk : List Bool := []
  acc : List Bool := []
  accBuf : List Bool := []
  u1Stk : List Bool := []

private def THost.get (h : THost) : TStk → List Bool
  | .inp => h.inp
  | .out => h.out
  | .yBuf => h.yBuf
  | .yStk => h.yStk
  | .rBuf => h.rBuf
  | .rStk => h.rStk
  | .xEnc => h.xEnc
  | .xStk => h.xStk
  | .xLen => h.xLen
  | .kStk => h.kStk
  | .acc => h.acc
  | .accBuf => h.accBuf
  | .u1Stk => h.u1Stk

private def THost.set (h : THost) : TStk → List Bool → THost
  | .inp, l => { h with inp := l }
  | .out, l => { h with out := l }
  | .yBuf, l => { h with yBuf := l }
  | .yStk, l => { h with yStk := l }
  | .rBuf, l => { h with rBuf := l }
  | .rStk, l => { h with rStk := l }
  | .xEnc, l => { h with xEnc := l }
  | .xStk, l => { h with xStk := l }
  | .xLen, l => { h with xLen := l }
  | .kStk, l => { h with kStk := l }
  | .acc, l => { h with acc := l }
  | .accBuf, l => { h with accBuf := l }
  | .u1Stk, l => { h with u1Stk := l }

private def THost.maxWork (h : THost) : ℕ :=
  max h.inp.length <| max h.yBuf.length <| max h.yStk.length <| max h.rBuf.length <|
    max h.rStk.length <| max h.xEnc.length <| max h.xStk.length <| max h.xLen.length <|
    max h.kStk.length <| max h.acc.length <| max h.accBuf.length h.u1Stk.length

private theorem THost.get_le_maxWork (h : THost) {j : TStk} (hj : j ≠ .out) :
    (h.get j).length ≤ h.maxWork := by
  cases j with
  | out => exact absurd rfl hj
  | _ => simp only [THost.get, THost.maxWork, le_max_iff, le_refl, true_or, or_true]

private def tStk (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : THost) : ∀ k : TK M, List (TΓ M k)
  | .inl k => S k
  | .inr k => h.get k

private theorem update_tStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : THost) (k : M.K)
    (l : List (M.Γ k)) :
    Function.update (tStk M S h) (.inl k) l = tStk M (Function.update S k l) h := by
  funext j; cases j with
  | inl j =>
      by_cases hjk : j = k
      · subst hjk; simp [tStk]
      · simp [tStk, hjk]
  | inr j => simp [tStk]

private theorem update_tStk_inr (M : FinTM2) (S : ∀ k, List (M.Γ k)) (h : THost) (k : TStk)
    (l : List Bool) :
    Function.update (tStk M S h) (.inr k) l = tStk M S (h.set k l) := by
  funext j; cases j with
  | inl j => simp [tStk]
  | inr j => cases k <;> cases j <;> simp [tStk, THost.get, THost.set]

private noncomputable def tWorkStks (M : FinTM2) : List (TK M) :=
  (Finset.univ : Finset M.K).toList.map Sum.inl ++
    [.inr .inp, .inr .yBuf, .inr .yStk, .inr .rBuf, .inr .rStk, .inr .xEnc,
     .inr .xStk, .inr .xLen, .inr .kStk, .inr .acc, .inr .accBuf, .inr .u1Stk]

private theorem tWorkStks_nodup (M : FinTM2) : (tWorkStks M).Nodup := by
  unfold tWorkStks
  rw [List.nodup_append]
  refine ⟨(Finset.nodup_toList _).map Sum.inl_injective, by simp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_map] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hxy

private theorem mem_tWorkStks_iff (M : FinTM2) (k : TK M) :
    k ∈ tWorkStks M ↔ k ≠ .inr .out := by
  cases k with
  | inl j => simp [tWorkStks]
  | inr j => cases j <;> simp [tWorkStks]

private def liftT (d : ℕ) (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (TΓ M) (TΛ d M) (Tσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftT d M q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftT d M q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftT d M q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftT d M q₁) (liftT d M q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .load f q => .load (fun s => (f s.1, s.2)) (liftT d M q)
  | .halt => .goto (fun _ => .inr .readOut)

private noncomputable def threshProg (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) :
    TΛ p.natDegree M → TM2.Stmt (TΓ M) (TΛ p.natDegree M) (Tσ M)
  | .inl l => liftT p.natDegree M (M.m l)
  | .inr .readY =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1 == some true)
        (.pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .yBuf) (fun s => s.2.1.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readY)
        (.goto fun _ => .inr .revY)
  | .inr .revY =>
      .pop (.inr .yBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .yStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .revY))
        (.goto fun _ => .inr .readR)
  | .inr .readR =>
      .pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.pop (.inr .inp) (fun s o => (s.1, o, s.2.2)) <|
          .push (.inr .rBuf) (fun s => s.2.1.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readR)
        (.goto fun _ => .inr .revR)
  | .inr .revR =>
      .pop (.inr .rBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .rStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .revR))
        (.goto fun _ => .inr .undelX)
  | .inr .undelX =>
      .pop (.inr .yStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.branch (fun s => s.2.1 == some true)
          (.goto fun _ => .inr .undelXBit)
          (.goto fun _ => .inr .revXEnc))
        (.goto fun _ => .inr (.clean false))
  | .inr .undelXBit =>
      .pop (.inr .yStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .yBuf) (fun s => s.2.1.getD false) (.goto fun _ => .inr .undelX))
        (.goto fun _ => .inr (.clean false))
  | .inr .revXEnc =>
      .pop (.inr .yBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xEnc) (fun s => s.2.1.getD false) (.goto fun _ => .inr .revXEnc))
        (.goto fun _ => .inr .parseX)
  | .inr .parseX =>
      .pop (.inr .xEnc) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.branch (fun s => s.2.1 == some true)
          (.pop (.inr .xEnc) (fun s o => (s.1, o, o.getD false, s.2.2.2)) <|
            .branch (fun s => s.2.1.isSome)
              (.pop (.inr .xEnc) (fun s o => (s.1, o, s.2.2)) <|
                .branch (fun s => s.2.1 == some false)
                  (.push (.inr .xStk) (fun s => s.2.2.1) <|
                    .push (.inr .xLen) (fun _ => true) (.goto fun _ => .inr .parseX))
                  (.goto fun _ => .inr (.clean false)))
              (.goto fun _ => .inr (.clean false)))
          (.goto fun _ => .inr (.clean false)))
        (.goto fun _ => .inr .checkK)
  | .inr .checkK =>
      .pop (.inr .yStk) (fun s o => (s.1, o, o.getD false, s.2.2.2)) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inr .yBuf) (fun s => s.2.2.1) (.goto fun _ => .inr .scanK))
          (.goto fun _ => .inr (.clean true))
  | .inr .scanK =>
      .pop (.inr .yStk)
        (fun s o => (s.1, o, if o.isSome then o.getD false else s.2.2.1, s.2.2.2)) <|
        .branch (fun s => s.2.1.isSome)
          (.push (.inr .yBuf) (fun s => s.2.2.1) (.goto fun _ => .inr .scanK))
          (.branch (fun s => s.2.2.1)
            (.goto fun _ => .inr .revK)
            (.push (.inr .yBuf) (fun _ => true) (.goto fun _ => .inr .revK)))
  | .inr .revK =>
      .pop (.inr .yBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .kStk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .revK))
        (.goto fun _ => .inr .popB)
  | .inr .popB =>
      .pop (.inr .rStk) (fun s o => (s.1, o, o.getD false, s.2.2.2)) <|
        .branch (fun s => s.2.1.isSome)
          (.goto fun _ => .inr (.hMulOuter ⟨p.natDegree, by omega⟩))
          (.goto fun _ => .inr (.clean false))
  | .inr (.hMulOuter i) =>
      .pop (.inr .acc) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.goto fun _ => .inr (.hMulInner i))
        (.goto fun _ => .inr (.hMovAcc i))
  | .inr (.hMulInner i) =>
      .pop (.inr .xLen) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .yBuf) (fun _ => true) <|
          .push (.inr .accBuf) (fun _ => true) (.goto fun _ => .inr (.hMulInner i)))
        (.goto fun _ => .inr (.hRestXLen i))
  | .inr (.hRestXLen i) =>
      .pop (.inr .yBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .xLen) (fun _ => true) (.goto fun _ => .inr (.hRestXLen i)))
        (.goto fun _ => .inr (.hMulOuter i))
  | .inr (.hMovAcc i) =>
      .pop (.inr .accBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .acc) (fun _ => true) (.goto fun _ => .inr (.hMovAcc i)))
        (pushN (.inr .acc) true (p.coeff i.val)
          (if h : 0 < i.val then .goto fun _ => .inr (.hMulOuter ⟨i.val - 1, by omega⟩)
           else .goto fun _ => .inr .takeU))
  | .inr .takeU =>
      .pop (.inr .acc) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.pop (.inr .rStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
          (.push (.inr .accBuf) (fun s => s.2.1.getD false) (.goto fun _ => .inr .takeU))
          (.branch (fun s => s.2.2.1)
            (.goto fun _ => .inr .emitU1)
            (.goto fun _ => .inr .revU1)))
        (.branch (fun s => s.2.2.1)
          (.goto fun _ => .inr .emitU1)
          (.goto fun _ => .inr .revU1))
  | .inr .emitU1 =>
      .pop (.inr .accBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitU1))
        (.goto fun _ => .inr .emitXInit)
  | .inr .emitXInit =>
      .push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitX)
  | .inr .emitX =>
      .pop (.inr .xStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.1.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) (.goto fun _ => .inr .emitX))
        (.load (fun s => (s.1, none, false, false)) (.goto fun _ => .inl M.main))
  | .inr .readOut =>
      .pop (.inl M.k₁) (fun s o => (s.1, o.map eOut, s.2.2)) <|
        .branch (fun s => s.2.1.getD false)
          (.goto fun _ => .inr (.clean true))
          (.goto fun _ => .inr (.clean false))
  | .inr .revU1 =>
      .pop (.inr .accBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .u1Stk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .revU1))
        (.goto fun _ => .inr .incLoop)
  | .inr .incLoop =>
      .pop (.inr .u1Stk) (fun s o => (s.1, o, s.2.2)) <|
        .branch (fun s => s.2.1 == some true)
          (.push (.inr .accBuf) (fun _ => false) (.goto fun _ => .inr .incLoop))
          (.push (.inr .accBuf) (fun _ => true) (.goto fun _ => .inr .incCopy))
  | .inr .incCopy =>
      .pop (.inr .u1Stk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .accBuf) (fun s => s.2.1.getD false) (.goto fun _ => .inr .incCopy))
        (.goto fun _ => .inr .revInc)
  | .inr .revInc =>
      .pop (.inr .accBuf) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
        (.push (.inr .u1Stk) (fun s => s.2.1.getD false) (.goto fun _ => .inr .revInc))
        (.load (fun s => (s.1, none, false, false)) (.goto fun _ => .inr .cmpLt))
  | .inr .cmpLt =>
      .pop (.inr .u1Stk) (fun s o => (s.1, o, o.getD false, s.2.2.2)) <|
        .branch (fun s => s.2.1.isSome)
          (.pop (.inr .kStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
            (.load (fun s =>
              (s.1, s.2.1, s.2.2.1,
                if s.2.2.1 == s.2.1.getD false then s.2.2.2 else s.2.1.getD false))
              (.goto fun _ => .inr .cmpLt))
            (.load (fun s =>
              (s.1, none, s.2.2.1, if s.2.2.1 then false else s.2.2.2))
              (.goto fun _ => .inr .cmpLt)))
          (.pop (.inr .kStk) (fun s o => (s.1, o, s.2.2)) <| .branch (fun s => s.2.1.isSome)
            (.load (fun s =>
              (s.1, s.2.1, s.2.2.1, if s.2.1.getD false then true else s.2.2.2))
              (.goto fun _ => .inr .cmpLt))
            (.branch (fun s => s.2.2.2)
              (.goto fun _ => .inr (.clean false))
              (.goto fun _ => .inr (.clean true))))
  | .inr (.clean res) =>
      cleanS (tWorkStks M) (.inr (.clean res)) (.inr (.done res))
  | .inr (.done res) =>
      .push (.inr .out) (fun _ => res) (.load (fun s => (s.1, none, false, false)) .halt)

private noncomputable def threshTM (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) : FinTM2 where
  K := TK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := TΓ M
  Λ := TΛ p.natDegree M
  main := .inr .readY
  σ := Tσ M
  initialState := (M.initialState, none, false, false)
  m := threshProg p M eIn eOut

private abbrev TRun (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) :=
  Run (threshProg p M eIn eOut)

private abbrev TRunLe (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) :=
  RunLe (threshProg p M eIn eOut)

private theorem tClean_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (res : Bool) (m : ℕ) (v : Tσ M) (S : ∀ k, List (M.Γ k))
    (h : THost) (hout : h.out = []) (hS : ∀ k, (S k).length ≤ m) (hh : h.maxWork ≤ m) :
    TRunLe p M eIn eOut (m + 2)
      ⟨some (.inr (.clean res)), v, tStk M S h⟩
      ⟨none, (M.initialState, none, false, false), tStk M (fun _ => []) { out := [res] }⟩ := by
  have hcl := clean_run (M := threshProg p M eIn eOut) (ks := tWorkStks M)
    (self := .inr (.clean res)) (next := .inr (.done res)) rfl (tWorkStks_nodup M) m v
    (tStk M S h) (by
      intro k hk
      cases k with
      | inl j => exact hS j
      | inr j =>
          rw [mem_tWorkStks_iff] at hk
          have hj : j ≠ .out := fun he => hk (by rw [he])
          exact (h.get_le_maxWork hj).trans hh)
  have hcl' : TRunLe p M eIn eOut (m + 1)
      ⟨some (.inr (.clean res)), v, tStk M S h⟩
      ⟨some (.inr (.done res)), (M.initialState, none, false, false),
        tStk M (fun _ => []) {}⟩ := by
    convert hcl using 2
    · rfl
    · funext k
      split_ifs with hk
      · cases k with
        | inl j => simp [tStk]
        | inr j =>
            rw [mem_tWorkStks_iff] at hk
            cases j <;> simp_all [tStk, THost.get]
      · rw [mem_tWorkStks_iff, not_not] at hk
        subst hk
        simp [tStk, THost.get, hout]
  have hdone : TRun p M eIn eOut 1
      ⟨some (.inr (.done res)), (M.initialState, none, false, false), tStk M (fun _ => []) {}⟩
      ⟨none, (M.initialState, none, false, false), tStk M (fun _ => []) { out := [res] }⟩ := by
    refine Run.single ?_
    simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  exact hcl'.trans (hdone.le le_rfl)

private theorem tReadY_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (y rest : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (y.length + 1)
      ⟨some (.inr .readY), (v, o),
        tStk M (fun _ => []) { h with inp := Converter.encFst y ++ false :: rest }⟩
      ⟨some (.inr .revY), (v, some false, o.2),
        tStk M (fun _ => []) { h with inp := rest, yBuf := y.reverse ++ h.yBuf }⟩ := by
  induction y generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, Converter.encFst, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .readY), (v, o),
            tStk M (fun _ => []) { h with inp := Converter.encFst (b :: t) ++ false :: rest }⟩ =
          some ⟨some (.inr .readY), (v, some b, o.2),
            tStk M (fun _ => [])
              { h with inp := Converter.encFst t ++ false :: rest, yBuf := b :: h.yBuf }⟩ := by
        simp [TM2.step, threshProg, Converter.encFst, TM2.stepAux, tStk, update_tStk_inr,
          THost.get, THost.set]
      have hih := ih { h with yBuf := b :: h.yBuf } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tRevY_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (l : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (l.length + 1)
      ⟨some (.inr .revY), (v, o), tStk M (fun _ => []) { h with yBuf := l }⟩
      ⟨some (.inr .readR), (v, none, o.2),
        tStk M (fun _ => []) { h with yBuf := [], yStk := l.reverse ++ h.yStk }⟩ := by
  induction l generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .revY), (v, o), tStk M (fun _ => []) { h with yBuf := b :: t }⟩ =
          some ⟨some (.inr .revY), (v, some b, o.2),
            tStk M (fun _ => []) { h with yBuf := t, yStk := b :: h.yStk }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have hih := ih { h with yStk := b :: h.yStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tReadR_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (r : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (r.length + 1)
      ⟨some (.inr .readR), (v, o), tStk M (fun _ => []) { h with inp := Converter.encSnd r }⟩
      ⟨some (.inr .revR), (v, none, o.2),
        tStk M (fun _ => []) { h with inp := [], rBuf := r.reverse ++ h.rBuf }⟩ := by
  induction r generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, Converter.encSnd, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .readR), (v, o),
            tStk M (fun _ => []) { h with inp := Converter.encSnd (b :: t) }⟩ =
          some ⟨some (.inr .readR), (v, some b, o.2),
            tStk M (fun _ => []) { h with inp := Converter.encSnd t, rBuf := b :: h.rBuf }⟩ := by
        simp [TM2.step, threshProg, Converter.encSnd, TM2.stepAux, tStk, update_tStk_inr,
          THost.get, THost.set]
      have hih := ih { h with rBuf := b :: h.rBuf } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tRevR_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (l : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (l.length + 1)
      ⟨some (.inr .revR), (v, o), tStk M (fun _ => []) { h with rBuf := l }⟩
      ⟨some (.inr .undelX), (v, none, o.2),
        tStk M (fun _ => []) { h with rBuf := [], rStk := l.reverse ++ h.rStk }⟩ := by
  induction l generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .revR), (v, o), tStk M (fun _ => []) { h with rBuf := b :: t }⟩ =
          some ⟨some (.inr .revR), (v, some b, o.2),
            tStk M (fun _ => []) { h with rBuf := t, rStk := b :: h.rStk }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have hih := ih { h with rStk := b :: h.rStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tUndelX_some (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (a rest : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (2 * a.length + 1)
      ⟨some (.inr .undelX), (v, o), tStk M (fun _ => []) { h with yStk := delimit a ++ rest }⟩
      ⟨some (.inr .revXEnc), (v, some false, o.2),
        tStk M (fun _ => []) { h with yStk := rest, yBuf := a.reverse ++ h.yBuf }⟩ := by
  induction a generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, delimit, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .undelX), (v, o),
            tStk M (fun _ => []) { h with yStk := true :: b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .undelXBit), (v, some true, o.2),
            tStk M (fun _ => []) { h with yStk := b :: (delimit t ++ rest) }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have h2 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .undelXBit), (v, some true, o.2),
            tStk M (fun _ => []) { h with yStk := b :: (delimit t ++ rest) }⟩ =
          some ⟨some (.inr .undelX), (v, some b, o.2),
            tStk M (fun _ => []) { h with yStk := delimit t ++ rest, yBuf := b :: h.yBuf }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have hih := ih { h with yBuf := b :: h.yBuf } (some b, o.2)
      simpa [delimit, List.length_cons, List.reverse_cons, List.append_assoc, Nat.mul_succ,
        Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hih)

private theorem tUndelX_none (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) :
    ∀ (l : List Bool), undelimit l = none → ∀ (h : THost) (v : M.σ)
      (o : Option Bool × Bool × Bool),
      ∃ s ≤ l.length + 1, ∃ (o' : Option Bool × Bool × Bool) (b' : List Bool),
        b'.length ≤ h.yBuf.length + l.length ∧
        TRun p M eIn eOut s
          ⟨some (.inr .undelX), (v, o), tStk M (fun _ => []) { h with yStk := l }⟩
          ⟨some (.inr (.clean false)), (v, o'),
            tStk M (fun _ => []) { h with yStk := [], yBuf := b' }⟩
  | [], _, h, v, o => by
      refine ⟨1, by simp, (none, o.2), h.yBuf, by simp, Run.single ?_⟩
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | false :: _, hl, _, _, _ => by simp [undelimit] at hl
  | [true], _, h, v, o => by
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .undelX), (v, o), tStk M (fun _ => []) { h with yStk := [true] }⟩ =
          some ⟨some (.inr .undelXBit), (v, some true, o.2),
            tStk M (fun _ => []) { h with yStk := [] }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have h2 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .undelXBit), (v, some true, o.2),
            tStk M (fun _ => []) { h with yStk := [] }⟩ =
          some ⟨some (.inr (.clean false)), (v, none, o.2),
            tStk M (fun _ => []) { h with yStk := [] }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      exact ⟨2, by simp, (none, o.2), h.yBuf, by simp, Run.head h1 (Run.head h2 (Run.zero _))⟩
  | true :: b :: rest, hl, h, v, o => by
      simp only [undelimit, Option.map_eq_none_iff] at hl
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .undelX), (v, o), tStk M (fun _ => []) { h with yStk := true :: b :: rest }⟩ =
          some ⟨some (.inr .undelXBit), (v, some true, o.2),
            tStk M (fun _ => []) { h with yStk := b :: rest }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have h2 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .undelXBit), (v, some true, o.2),
            tStk M (fun _ => []) { h with yStk := b :: rest }⟩ =
          some ⟨some (.inr .undelX), (v, some b, o.2),
            tStk M (fun _ => []) { h with yStk := rest, yBuf := b :: h.yBuf }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      obtain ⟨s, hs, o', b', hb', hrec⟩ := tUndelX_none p M eIn eOut rest hl
        { h with yBuf := b :: h.yBuf } v (some b, o.2)
      refine ⟨s + 2, by simp only [List.length_cons]; omega, o', b',
        by simp only [List.length_cons] at hb' ⊢; omega, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 (Run.head h2 hrec)

private theorem tRevXEnc_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (l : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (l.length + 1)
      ⟨some (.inr .revXEnc), (v, o), tStk M (fun _ => []) { h with yBuf := l }⟩
      ⟨some (.inr .parseX), (v, none, o.2),
        tStk M (fun _ => []) { h with yBuf := [], xEnc := l.reverse ++ h.xEnc }⟩ := by
  induction l generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .revXEnc), (v, o), tStk M (fun _ => []) { h with yBuf := b :: t }⟩ =
          some ⟨some (.inr .revXEnc), (v, some b, o.2),
            tStk M (fun _ => []) { h with yBuf := t, xEnc := b :: h.xEnc }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have hih := ih { h with xEnc := b :: h.xEnc } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tParseX_some (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (x : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    ∃ o' : Option Bool × Bool × Bool,
    TRun p M eIn eOut (x.length + 1)
      ⟨some (.inr .parseX), (v, o), tStk M (fun _ => []) { h with xEnc := Converter.encSnd x }⟩
      ⟨some (.inr .checkK), (v, o'),
        tStk M (fun _ => [])
          { h with
            xEnc := []
            xStk := x.reverse ++ h.xStk
            xLen := List.replicate x.length true ++ h.xLen }⟩ := by
  induction x generalizing h o with
  | nil =>
      refine ⟨(none, o.2), Run.single ?_⟩
      simp [threshProg, Converter.encSnd, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .parseX), (v, o),
            tStk M (fun _ => []) { h with xEnc := Converter.encSnd (b :: t) }⟩ =
          some ⟨some (.inr .parseX), (v, some false, b, o.2.2),
            tStk M (fun _ => [])
              { h with
                xEnc := Converter.encSnd t
                xStk := b :: h.xStk
                xLen := true :: h.xLen }⟩ := by
        simp [TM2.step, threshProg, Converter.encSnd, TM2.stepAux, tStk, update_tStk_inr,
          THost.get, THost.set]
      obtain ⟨o', hih⟩ := ih { h with xStk := b :: h.xStk, xLen := true :: h.xLen }
        (some false, b, o.2.2)
      refine ⟨o', ?_⟩
      simpa [List.length_cons, List.reverse_cons, List.replicate_succ', List.append_assoc,
        Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem tParseX_none (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) :
    ∀ (l : List Bool), bitDecode (α := List Bool) l = none →
      ∀ (h : THost) (v : M.σ) (o : Option Bool × Bool × Bool),
      ∃ s ≤ l.length + 1, ∃ (o' : Option Bool × Bool × Bool) (xe xs xl : List Bool),
        xe.length ≤ l.length ∧ xs.length ≤ h.xStk.length + l.length ∧
        xl.length ≤ h.xLen.length + l.length ∧
        TRun p M eIn eOut s
          ⟨some (.inr .parseX), (v, o), tStk M (fun _ => []) { h with xEnc := l }⟩
          ⟨some (.inr (.clean false)), (v, o'),
            tStk M (fun _ => []) { h with xEnc := xe, xStk := xs, xLen := xl }⟩ := by
  intro l
  induction hl : l.length using Nat.strong_induction_on generalizing l with
  | ind len ih =>
      intro hnone h v o
      match l with
      | [] =>
          exfalso
          change (some [] : Option (List Bool)) = none at hnone
          cases hnone
      | false :: t =>
          refine ⟨1, by simp only [List.length_cons] at hl; omega, (some false, o.2), t,
            h.xStk, h.xLen, by simp only [List.length_cons] at hl; omega,
            by omega, by omega, Run.single ?_⟩
          simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      | [true] =>
          refine ⟨1, by simp only [List.length_cons, List.length_nil] at hl; omega,
            (none, false, o.2.2), [], h.xStk, h.xLen,
            by simp, by omega, by omega, Run.single ?_⟩
          simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      | [true, b] =>
          refine ⟨1, by simp only [List.length_cons, List.length_nil] at hl; omega,
            (none, b, o.2.2), [], h.xStk, h.xLen,
            by simp, by omega, by omega, Run.single ?_⟩
          simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      | true :: b :: true :: t =>
          refine ⟨1, by simp only [List.length_cons] at hl; omega, (some true, b, o.2.2), t,
            h.xStk, h.xLen, by simp only [List.length_cons] at hl; omega,
            by omega, by omega, Run.single ?_⟩
          simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      | true :: b :: false :: t =>
          have hdec_eq : true :: b :: false :: t = delimit [b] ++ t := rfl
          rw [hdec_eq, Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at hnone
          have hbit : bitDecode (α := Bool) [b] = some b := rfl
          simp only [hbit, Option.bind_some, Option.map_eq_none_iff] at hnone
          have h1 : TM2.step (threshProg p M eIn eOut)
              ⟨some (.inr .parseX), (v, o),
                tStk M (fun _ => []) { h with xEnc := true :: b :: false :: t }⟩ =
              some ⟨some (.inr .parseX), (v, some false, b, o.2.2),
                tStk M (fun _ => [])
                  { h with xEnc := t, xStk := b :: h.xStk, xLen := true :: h.xLen }⟩ := by
            simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
          obtain ⟨s, hs, o', xe, xs, xl, hxe, hxs, hxl, hrec⟩ :=
            ih t.length (by simp only [List.length_cons] at hl; omega) t rfl hnone
              { h with xStk := b :: h.xStk, xLen := true :: h.xLen } v (some false, b, o.2.2)
          refine ⟨s + 1, by simp only [List.length_cons] at hl; omega, o', xe, xs, xl,
            by simp only [List.length_cons] at hl; omega,
            by dsimp only at hxs; simp only [List.length_cons] at hl hxs; omega,
            by dsimp only at hxl; simp only [List.length_cons] at hl hxl; omega, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hrec

private theorem tScanK_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (t : List Bool) (h : THost) (v : M.σ)
    (ob : Option Bool) (last f : Bool) :
    ∃ last' : Bool,
    TRun p M eIn eOut (t.length + 1)
      ⟨some (.inr .scanK), (v, ob, last, f), tStk M (fun _ => []) { h with yStk := t }⟩
      ⟨some (.inr .revK), (v, none, last', f),
        tStk M (fun _ => []) { h with yStk := [], yBuf := scanKSpec t h.yBuf last }⟩ := by
  induction t generalizing h ob last with
  | nil =>
      refine ⟨last, Run.single ?_⟩
      cases last <;> simp [threshProg, scanKSpec, TM2.stepAux, tStk, update_tStk_inr,
        THost.get, THost.set]
  | cons b rest ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .scanK), (v, ob, last, f),
            tStk M (fun _ => []) { h with yStk := b :: rest }⟩ =
          some ⟨some (.inr .scanK), (v, some b, b, f),
            tStk M (fun _ => []) { h with yStk := rest, yBuf := b :: h.yBuf }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      obtain ⟨last', hih⟩ := ih { h with yBuf := b :: h.yBuf } (some b) b
      refine ⟨last', ?_⟩
      simpa [scanKSpec, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem tRevK_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (l : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (l.length + 1)
      ⟨some (.inr .revK), (v, o), tStk M (fun _ => []) { h with yBuf := l }⟩
      ⟨some (.inr .popB), (v, none, o.2),
        tStk M (fun _ => []) { h with yBuf := [], kStk := l.reverse ++ h.kStk }⟩ := by
  induction l generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .revK), (v, o), tStk M (fun _ => []) { h with yBuf := b :: t }⟩ =
          some ⟨some (.inr .revK), (v, some b, o.2),
            tStk M (fun _ => []) { h with yBuf := t, kStk := b :: h.kStk }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have hih := ih { h with kStk := b :: h.kStk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tMulInner_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (i : Fin (p.natDegree + 1)) (n a b : ℕ) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (n + 1)
      ⟨some (.inr (.hMulInner i)), (v, o),
        tStk M (fun _ => [])
          { h with
            xLen := List.replicate n true
            yBuf := List.replicate a true
            accBuf := List.replicate b true }⟩
      ⟨some (.inr (.hRestXLen i)), (v, none, o.2),
        tStk M (fun _ => [])
          { h with
            xLen := []
            yBuf := List.replicate (n + a) true
            accBuf := List.replicate (n + b) true }⟩ := by
  induction n generalizing a b o with
  | zero =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | succ n ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr (.hMulInner i)), (v, o),
            tStk M (fun _ => [])
              { h with
                xLen := List.replicate (n + 1) true
                yBuf := List.replicate a true
                accBuf := List.replicate b true }⟩ =
          some ⟨some (.inr (.hMulInner i)), (v, some true, o.2),
            tStk M (fun _ => [])
              { h with
                xLen := List.replicate n true
                yBuf := List.replicate (a + 1) true
                accBuf := List.replicate (b + 1) true }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set,
          List.replicate_succ]
      have hih := ih (a + 1) (b + 1) (some true, o.2)
      have hna : n + (a + 1) = n + 1 + a := by omega
      have hnb : n + (b + 1) = n + 1 + b := by omega
      rw [hna, hnb] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem tRestXLen_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (i : Fin (p.natDegree + 1)) (n a : ℕ) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (n + 1)
      ⟨some (.inr (.hRestXLen i)), (v, o),
        tStk M (fun _ => [])
          { h with yBuf := List.replicate n true, xLen := List.replicate a true }⟩
      ⟨some (.inr (.hMulOuter i)), (v, none, o.2),
        tStk M (fun _ => [])
          { h with yBuf := [], xLen := List.replicate (n + a) true }⟩ := by
  induction n generalizing a o with
  | zero =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | succ n ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr (.hRestXLen i)), (v, o),
            tStk M (fun _ => [])
              { h with yBuf := List.replicate (n + 1) true, xLen := List.replicate a true }⟩ =
          some ⟨some (.inr (.hRestXLen i)), (v, some true, o.2),
            tStk M (fun _ => [])
              { h with yBuf := List.replicate n true, xLen := List.replicate (a + 1) true }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set,
          List.replicate_succ]
      have hih := ih (a + 1) (some true, o.2)
      have hna : n + (a + 1) = n + 1 + a := by omega
      rw [hna] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem tMulOuter_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (i : Fin (p.natDegree + 1)) (a b n : ℕ) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (a * (2 * n + 3) + 1)
      ⟨some (.inr (.hMulOuter i)), (v, o),
        tStk M (fun _ => [])
          { h with
            yBuf := []
            xLen := List.replicate n true
            acc := List.replicate a true
            accBuf := List.replicate b true }⟩
      ⟨some (.inr (.hMovAcc i)), (v, none, o.2),
        tStk M (fun _ => [])
          { h with
            yBuf := []
            xLen := List.replicate n true
            acc := []
            accBuf := List.replicate (a * n + b) true }⟩ := by
  induction a generalizing b o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero]
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | succ a ih =>
      have h1 : TRun p M eIn eOut 1
          ⟨some (.inr (.hMulOuter i)), (v, o),
            tStk M (fun _ => [])
              { h with
                yBuf := []
                xLen := List.replicate n true
                acc := List.replicate (a + 1) true
                accBuf := List.replicate b true }⟩
          ⟨some (.inr (.hMulInner i)), (v, some true, o.2),
            tStk M (fun _ => [])
              { h with
                yBuf := []
                xLen := List.replicate n true
                acc := List.replicate a true
                accBuf := List.replicate b true }⟩ := by
        refine Run.single ?_
        simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set,
          List.replicate_succ]
      have h2 := tMulInner_run p M eIn eOut i n 0 b { h with acc := List.replicate a true } v
        (some true, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h2
      have h3 := tRestXLen_run p M eIn eOut i n 0
        { h with acc := List.replicate a true, accBuf := List.replicate (n + b) true } v
        (none, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h3
      have hih := ih (n + b) (none, o.2)
      have hab : a * n + (n + b) = (a + 1) * n + b := by rw [Nat.succ_mul]; omega
      rw [hab] at hih
      have htot := ((h1.trans h2).trans h3).trans hih
      have hsteps : 1 + (n + 1) + (n + 1) + (a * (2 * n + 3) + 1) =
          (a + 1) * (2 * n + 3) + 1 := by ring
      rwa [hsteps] at htot

private theorem tMovAcc_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (i : Fin (p.natDegree + 1)) (b a : ℕ) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (b + 1)
      ⟨some (.inr (.hMovAcc i)), (v, o),
        tStk M (fun _ => [])
          { h with accBuf := List.replicate b true, acc := List.replicate a true }⟩
      ⟨some (.inr (if hi : 0 < i.val then .hMulOuter ⟨i.val - 1, by omega⟩ else .takeU)),
        (v, none, o.2),
        tStk M (fun _ => [])
          { h with accBuf := [], acc := List.replicate (p.coeff i.val + (b + a)) true }⟩ := by
  induction b generalizing a o with
  | zero =>
      refine Run.single ?_
      split_ifs with hi
      · simp only [threshProg, TM2.stepAux, tStk, THost.get, List.replicate_zero,
          List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, hi, ↓reduceDIte]
        rw [stepAux_pushN]
        simp only [TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set, Nat.zero_add]
        rw [← List.replicate_add]
      · simp only [threshProg, TM2.stepAux, tStk, THost.get, List.replicate_zero,
          List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, hi, ↓reduceDIte]
        rw [stepAux_pushN]
        simp only [TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set, Nat.zero_add]
        rw [← List.replicate_add]
  | succ b ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr (.hMovAcc i)), (v, o),
            tStk M (fun _ => [])
              { h with accBuf := List.replicate (b + 1) true, acc := List.replicate a true }⟩ =
          some ⟨some (.inr (.hMovAcc i)), (v, some true, o.2),
            tStk M (fun _ => [])
              { h with accBuf := List.replicate b true, acc := List.replicate (a + 1) true }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set,
          List.replicate_succ]
      have hih := ih (a + 1) (some true, o.2)
      have hab : p.coeff i.val + (b + (a + 1)) = p.coeff i.val + (b + 1 + a) := by omega
      rw [hab] at hih
      simpa [Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem tHorner_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (n : ℕ) (h : THost) (v : M.σ) :
    ∀ (rem : ℕ) (hrem : rem ≤ p.natDegree + 1) (hrpos : 0 < rem) (a : ℕ)
      (_ : a * (n + 1) ^ rem + ∑ j ∈ Finset.range rem, p.coeff j * (n + 1) ^ j ≤ p.eval (n + 1))
      (o : Option Bool × Bool × Bool),
      TRunLe p M eIn eOut (rem * (p.eval (n + 1) * (3 * n + 3) + 2))
        ⟨some (.inr (.hMulOuter ⟨rem - 1, by omega⟩)), (v, o),
          tStk M (fun _ => [])
            { h with
              yBuf := []
              xLen := List.replicate n true
              acc := List.replicate a true
              accBuf := [] }⟩
        ⟨some (.inr .takeU), (v, none, o.2),
          tStk M (fun _ => [])
            { h with
              yBuf := []
              xLen := List.replicate n true
              acc := List.replicate (hornerLoop p n rem a) true
              accBuf := [] }⟩ := by
  intro rem
  induction rem with
  | zero => intro _ hrpos; omega
  | succ rem ih =>
      intro hrem _ a ha o
      have ha_le : a ≤ p.eval (n + 1) := horner_acc_le p n (rem + 1) a hrem ha
      let idx : Fin (p.natDegree + 1) := ⟨rem, by omega⟩
      have h1 := tMulOuter_run p M eIn eOut idx a 0 n h v o
      simp only [List.replicate_zero, Nat.add_zero] at h1
      have h2 := tMovAcc_run p M eIn eOut idx (a * n) 0
        { h with yBuf := [], xLen := List.replicate n true } v (none, o.2)
      simp only [List.replicate_zero, Nat.add_zero] at h2
      have haddc : p.coeff idx.val + a * n = a * n + p.coeff rem := by
        dsimp only [idx]; omega
      rw [haddc] at h2
      cases rem with
      | zero =>
          simp only [idx, Nat.lt_irrefl, ↓reduceDIte] at h2
          have hstep := h1.trans h2
          have hbound : a * (2 * n + 3) + 1 + (a * n + 1) ≤
              1 * (p.eval (n + 1) * (3 * n + 3) + 2) := by
            have hmul : a * (3 * n + 3) ≤ p.eval (n + 1) * (3 * n + 3) :=
              Nat.mul_le_mul_right _ ha_le
            have hexp : a * (2 * n + 3) + a * n = a * (3 * n + 3) := by ring
            omega
          simpa [hornerLoop, idx] using hstep.le hbound
      | succ rem' =>
          have hpos : 0 < idx.val := by dsimp only [idx]; omega
          simp only [hpos, ↓reduceDIte] at h2
          have ha' : (a * n + p.coeff (rem' + 1)) * (n + 1) ^ (rem' + 1) +
              ∑ j ∈ Finset.range (rem' + 1), p.coeff j * (n + 1) ^ j ≤ p.eval (n + 1) := by
            have hmul : a * n ≤ a * (n + 1) := Nat.mul_le_mul_left a (by omega)
            have h1' : (a * n + p.coeff (rem' + 1)) * (n + 1) ^ (rem' + 1) ≤
                (a * (n + 1) + p.coeff (rem' + 1)) * (n + 1) ^ (rem' + 1) :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_right hmul _)
            have h2' : (a * (n + 1) + p.coeff (rem' + 1)) * (n + 1) ^ (rem' + 1) +
                ∑ j ∈ Finset.range (rem' + 1), p.coeff j * (n + 1) ^ j =
                a * (n + 1) ^ (rem' + 1 + 1) +
                ∑ j ∈ Finset.range (rem' + 1 + 1), p.coeff j * (n + 1) ^ j := by
              conv_rhs => rw [Finset.sum_range_succ]
              ring
            omega
          have hrec := ih (by omega) (by omega) (a * n + p.coeff (rem' + 1)) ha' (none, o.2)
          have htot := ((h1.trans h2).le le_rfl).trans hrec
          refine htot.mono ?_
          have hmul : a * (3 * n + 3) ≤ p.eval (n + 1) * (3 * n + 3) :=
            Nat.mul_le_mul_right _ ha_le
          have hexp : a * (2 * n + 3) + a * n = a * (3 * n + 3) := by ring
          have hsm : (rem' + 1 + 1) * (p.eval (n + 1) * (3 * n + 3) + 2) =
              (rem' + 1) * (p.eval (n + 1) * (3 * n + 3) + 2) +
              (p.eval (n + 1) * (3 * n + 3) + 2) := Nat.succ_mul _ _
          omega

private theorem tTakeU_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (m : ℕ) (u : List Bool) (h : THost) (v : M.σ)
    (ob : Option Bool) (b f : Bool) :
    ∃ (ob' : Option Bool) (a' r' : List Bool),
      a'.length ≤ m ∧ r'.length ≤ u.length ∧
      TRunLe p M eIn eOut (u.length + 1)
        ⟨some (.inr .takeU), (v, ob, b, f),
          tStk M (fun _ => [])
            { h with acc := List.replicate m true, rStk := u }⟩
        ⟨some (.inr (if b then .emitU1 else .revU1)), (v, ob', b, f),
          tStk M (fun _ => [])
            { h with
              acc := a'
              rStk := r'
              accBuf := (u.take m).reverse ++ h.accBuf }⟩ := by
  induction m generalizing u h ob with
  | zero =>
      refine ⟨none, [], u, by simp, by simp, Run.le (Run.single ?_) (by omega)⟩
      cases b <;> simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | succ m ih =>
      cases u with
      | nil =>
          refine ⟨none, List.replicate m true, [], by simp, by simp,
            Run.le (Run.single ?_) (by omega)⟩
          cases b <;> simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set,
            List.replicate_succ]
      | cons c ut =>
          have h1 : TM2.step (threshProg p M eIn eOut)
              ⟨some (.inr .takeU), (v, ob, b, f),
                tStk M (fun _ => [])
                  { h with acc := List.replicate (m + 1) true, rStk := c :: ut }⟩ =
              some ⟨some (.inr .takeU), (v, some c, b, f),
                tStk M (fun _ => [])
                  { h with
                    acc := List.replicate m true
                    rStk := ut
                    accBuf := c :: h.accBuf }⟩ := by
            simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set,
              List.replicate_succ]
          obtain ⟨ob', a', r', ha', hr', hrec⟩ := ih ut { h with accBuf := c :: h.accBuf } (some c)
          obtain ⟨s, hs, hrun⟩ := hrec
          refine ⟨ob', a', r', by omega, by simp only [List.length_cons]; omega,
            ⟨s + 1, by simp only [List.length_cons]; omega, ?_⟩⟩
          simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
            Nat.add_comm 1] using Run.head h1 hrun

private theorem tEmitU1_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (us : List Bool) (acc : List (M.Γ M.k₀)) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (us.length + 1)
      ⟨some (.inr .emitU1), (v, o),
        tStk M (Function.update (fun _ => []) M.k₀ acc) { h with accBuf := us }⟩
      ⟨some (.inr .emitXInit), (v, none, o.2),
        tStk M (Function.update (fun _ => []) M.k₀ ((Converter.encSnd us.reverse).map eIn ++ acc))
          { h with accBuf := [] }⟩ := by
  induction us generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, Converter.encSnd, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .emitU1), (v, o),
            tStk M (Function.update (fun _ => []) M.k₀ acc) { h with accBuf := b :: t }⟩ =
          some ⟨some (.inr .emitU1), (v, some b, o.2),
            tStk M (Function.update (fun _ => []) M.k₀ (eIn true :: eIn b :: eIn false :: acc))
              { h with accBuf := t }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inl, update_tStk_inr,
          THost.get, THost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn b :: eIn false :: acc) (some b, o.2)
      have henc : (Converter.encSnd t.reverse).map eIn ++ (eIn true :: eIn b :: eIn false :: acc) =
          (Converter.encSnd (b :: t).reverse).map eIn ++ acc := by
        simp [Converter.encSnd, List.reverse_cons, List.flatMap_append, List.map_append,
          List.append_assoc]
      rw [henc] at hih
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private theorem tEmitX_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (xs : List Bool) (acc : List (M.Γ M.k₀)) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (xs.length + 1)
      ⟨some (.inr .emitX), (v, o),
        tStk M (Function.update (fun _ => []) M.k₀ acc) { h with xStk := xs }⟩
      ⟨some (.inl M.main), (v, none, false, false),
        tStk M (Function.update (fun _ => []) M.k₀ ((Converter.encFst xs.reverse).map eIn ++ acc))
          { h with xStk := [] }⟩ := by
  induction xs generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, Converter.encFst, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .emitX), (v, o),
            tStk M (Function.update (fun _ => []) M.k₀ acc) { h with xStk := b :: t }⟩ =
          some ⟨some (.inr .emitX), (v, some b, o.2),
            tStk M (Function.update (fun _ => []) M.k₀
              (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc))
              { h with xStk := t }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inl, update_tStk_inr,
          THost.get, THost.set, Function.update_idem]
      have hih := ih (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc)
        (some b, o.2)
      have henc : (Converter.encFst t.reverse).map eIn ++
          (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc) =
          (Converter.encFst (b :: t).reverse).map eIn ++ acc := by
        simp [Converter.encFst, List.reverse_cons, List.flatMap_append, List.map_append,
          List.append_assoc]
      rw [henc] at hih
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hih

private def labT (d : ℕ) (M : FinTM2) : Option M.Λ → Option (TΛ d M)
  | some l => some (.inl l)
  | none => some (.inr .readOut)

private def embT (d : ℕ) (M : FinTM2) (h : THost) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (TΓ M) (TΛ d M) (Tσ M) :=
  ⟨labT d M c.l, (c.var, none, false, false), tStk M c.stk h⟩

private theorem stepAux_liftT (d : ℕ) (M : FinTM2) (h : THost) :
    ∀ (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)),
      TM2.stepAux (liftT d M q) (v, none, false, false) (tStk M S h) =
        embT d M h (TM2.stepAux q v S)
  | .push k f q, v, S => by
      simp only [liftT, TM2.stepAux, tStk, update_tStk_inl]; exact stepAux_liftT d M h q v _
  | .peek k f q, v, S => by
      simp only [liftT, TM2.stepAux, tStk]; exact stepAux_liftT d M h q _ S
  | .pop k f q, v, S => by
      simp only [liftT, TM2.stepAux, tStk, update_tStk_inl]; exact stepAux_liftT d M h q _ _
  | .branch p q₁ q₂, v, S => by
      simp only [liftT, TM2.stepAux]
      cases p v
      · exact stepAux_liftT d M h q₂ v S
      · exact stepAux_liftT d M h q₁ v S
  | .goto f, v, S => by simp [liftT, TM2.stepAux, embT, labT]
  | .load f q, v, S => by
      simp only [liftT, TM2.stepAux]; exact stepAux_liftT d M h q _ S
  | .halt, v, S => by simp [liftT, TM2.stepAux, embT, labT]

private theorem run_embT (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (h : THost) {n : ℕ} {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (hrun : (flip bind (TM2.step M.m))^[n] (some c) = some c') :
    TRun p M eIn eOut n (embT p.natDegree M h c) (embT p.natDegree M h c') := by
  refine TM2Composition.iter_sim (embT p.natDegree M h) (fun a b hab => ?_) n c c' hrun
  rcases a with ⟨_ | l, v, S⟩
  · simp [TM2.step] at hab
  · simp only [TM2.step] at hab
    rw [← Option.some.inj hab]
    simp [TM2.step, embT, labT, threshProg, stepAux_liftT]

private theorem tRevU1_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (l : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (l.length + 1)
      ⟨some (.inr .revU1), (v, o), tStk M (fun _ => []) { h with accBuf := l }⟩
      ⟨some (.inr .incLoop), (v, none, o.2),
        tStk M (fun _ => []) { h with accBuf := [], u1Stk := l.reverse ++ h.u1Stk }⟩ := by
  induction l generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .revU1), (v, o), tStk M (fun _ => []) { h with accBuf := b :: t }⟩ =
          some ⟨some (.inr .revU1), (v, some b, o.2),
            tStk M (fun _ => []) { h with accBuf := t, u1Stk := b :: h.u1Stk }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have hih := ih { h with u1Stk := b :: h.u1Stk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tIncCopy_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (l : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (l.length + 1)
      ⟨some (.inr .incCopy), (v, o), tStk M (fun _ => []) { h with u1Stk := l }⟩
      ⟨some (.inr .revInc), (v, none, o.2),
        tStk M (fun _ => []) { h with u1Stk := [], accBuf := l.reverse ++ h.accBuf }⟩ := by
  induction l generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .incCopy), (v, o), tStk M (fun _ => []) { h with u1Stk := b :: t }⟩ =
          some ⟨some (.inr .incCopy), (v, some b, o.2),
            tStk M (fun _ => []) { h with u1Stk := t, accBuf := b :: h.accBuf }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have hih := ih { h with accBuf := b :: h.accBuf } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tIncLoop_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (u : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRunLe p M eIn eOut (u.length + 2)
      ⟨some (.inr .incLoop), (v, o), tStk M (fun _ => []) { h with u1Stk := u }⟩
      ⟨some (.inr .revInc), (v, none, o.2),
        tStk M (fun _ => [])
          { h with u1Stk := [], accBuf := (incBits u).reverse ++ h.accBuf }⟩ := by
  induction u generalizing h o with
  | nil =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .incLoop), (v, o), tStk M (fun _ => []) { h with u1Stk := [] }⟩ =
          some ⟨some (.inr .incCopy), (v, none, o.2),
            tStk M (fun _ => []) { h with u1Stk := [], accBuf := true :: h.accBuf }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have h2 := tIncCopy_run p M eIn eOut [] { h with accBuf := true :: h.accBuf } v (none, o.2)
      exact (by simpa [incBits] using Run.head h1 h2 : TRun _ _ _ _ 2 _ _).le le_rfl
  | cons b t ih =>
      cases b with
      | false =>
          have h1 : TM2.step (threshProg p M eIn eOut)
              ⟨some (.inr .incLoop), (v, o),
                tStk M (fun _ => []) { h with u1Stk := false :: t }⟩ =
              some ⟨some (.inr .incCopy), (v, some false, o.2),
                tStk M (fun _ => []) { h with u1Stk := t, accBuf := true :: h.accBuf }⟩ := by
            simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
          have h2 := tIncCopy_run p M eIn eOut t { h with accBuf := true :: h.accBuf } v
            (some false, o.2)
          have hr : TRun p M eIn eOut (t.length + 2)
              ⟨some (.inr .incLoop), (v, o),
                tStk M (fun _ => []) { h with u1Stk := false :: t }⟩
              ⟨some (.inr .revInc), (v, none, o.2),
                tStk M (fun _ => [])
                  { h with
                    u1Stk := [], accBuf := (incBits (false :: t)).reverse ++ h.accBuf }⟩ := by
            simpa [incBits, List.reverse_cons, List.append_assoc, Nat.add_assoc,
              Nat.add_comm 1] using Run.head h1 h2
          exact hr.le (by simp)
      | true =>
          have h1 : TM2.step (threshProg p M eIn eOut)
              ⟨some (.inr .incLoop), (v, o),
                tStk M (fun _ => []) { h with u1Stk := true :: t }⟩ =
              some ⟨some (.inr .incLoop), (v, some true, o.2),
                tStk M (fun _ => []) { h with u1Stk := t, accBuf := false :: h.accBuf }⟩ := by
            simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
          have hih := ih { h with accBuf := false :: h.accBuf } (some true, o.2)
          have hstep : TRunLe p M eIn eOut 1
              ⟨some (.inr .incLoop), (v, o),
                tStk M (fun _ => []) { h with u1Stk := true :: t }⟩
              ⟨some (.inr .incLoop), (v, some true, o.2),
                tStk M (fun _ => []) { h with u1Stk := t, accBuf := false :: h.accBuf }⟩ :=
            (Run.head h1 (Run.zero _)).le le_rfl
          simpa [incBits, List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
            Nat.add_comm 1] using (hstep.trans hih).mono (by omega)

private theorem tRevInc_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (l : List Bool) (h : THost) (v : M.σ)
    (o : Option Bool × Bool × Bool) :
    TRun p M eIn eOut (l.length + 1)
      ⟨some (.inr .revInc), (v, o), tStk M (fun _ => []) { h with accBuf := l }⟩
      ⟨some (.inr .cmpLt), (v, none, false, false),
        tStk M (fun _ => []) { h with accBuf := [], u1Stk := l.reverse ++ h.u1Stk }⟩ := by
  induction l generalizing h o with
  | nil =>
      refine Run.single ?_
      simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
  | cons b t ih =>
      have h1 : TM2.step (threshProg p M eIn eOut)
          ⟨some (.inr .revInc), (v, o), tStk M (fun _ => []) { h with accBuf := b :: t }⟩ =
          some ⟨some (.inr .revInc), (v, some b, o.2),
            tStk M (fun _ => []) { h with accBuf := t, u1Stk := b :: h.u1Stk }⟩ := by
        simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
      have hih := ih { h with u1Stk := b :: h.u1Stk } (some b, o.2)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1] using Run.head h1 hih

private theorem tCmpLt_run (p : Polynomial ℕ) (M : FinTM2) (eIn : Bool → M.Γ M.k₀)
    (eOut : M.Γ M.k₁ → Bool) (a b : List Bool) (h : THost) (v : M.σ)
    (ob : Option Bool) (c f : Bool) :
    ∃ (o' : Option Bool × Bool × Bool),
    TRunLe p M eIn eOut (a.length + b.length + 1)
      ⟨some (.inr .cmpLt), (v, ob, c, f), tStk M (fun _ => []) { h with u1Stk := a, kStk := b }⟩
      ⟨some (.inr (.clean (!cmpBitsAux a b f))), (v, o'),
        tStk M (fun _ => []) { h with u1Stk := [], kStk := [] }⟩ := by
  induction a generalizing b ob c f with
  | nil =>
      induction b generalizing ob c f with
      | nil =>
          refine ⟨(none, false, f), Run.le (Run.single ?_) le_rfl⟩
          cases f <;> simp [threshProg, cmpBitsAux, TM2.stepAux, tStk, update_tStk_inr,
            THost.get, THost.set]
      | cons kb kt ihb =>
          have h1 : TM2.step (threshProg p M eIn eOut)
              ⟨some (.inr .cmpLt), (v, ob, c, f),
                tStk M (fun _ => []) { h with u1Stk := [], kStk := kb :: kt }⟩ =
              some ⟨some (.inr .cmpLt), (v, some kb, false, if kb then true else f),
                tStk M (fun _ => []) { h with u1Stk := [], kStk := kt }⟩ := by
            cases kb <;> simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr,
              THost.get, THost.set]
          obtain ⟨o', hih⟩ := ihb (some kb) false (if kb then true else f)
          obtain ⟨s, hs, hrun⟩ := hih
          refine ⟨o', ⟨s + 1, by simp only [List.length_cons, List.length_nil] at hs ⊢; omega, ?_⟩⟩
          simpa [cmpBitsAux, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hrun
  | cons ab at' iha =>
      cases b with
      | nil =>
          have h1 : TM2.step (threshProg p M eIn eOut)
              ⟨some (.inr .cmpLt), (v, ob, c, f),
                tStk M (fun _ => []) { h with u1Stk := ab :: at', kStk := [] }⟩ =
              some ⟨some (.inr .cmpLt), (v, none, ab, if ab then false else f),
                tStk M (fun _ => []) { h with u1Stk := at', kStk := [] }⟩ := by
            cases ab <;> simp [TM2.step, threshProg, TM2.stepAux, tStk, update_tStk_inr,
              THost.get, THost.set]
          obtain ⟨o', hih⟩ := iha [] none ab (if ab then false else f)
          obtain ⟨s, hs, hrun⟩ := hih
          refine ⟨o', ⟨s + 1, by simp only [List.length_cons, List.length_nil] at hs ⊢; omega, ?_⟩⟩
          simpa [cmpBitsAux, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hrun
      | cons kb kt =>
          have h1 : TM2.step (threshProg p M eIn eOut)
              ⟨some (.inr .cmpLt), (v, ob, c, f),
                tStk M (fun _ => []) { h with u1Stk := ab :: at', kStk := kb :: kt }⟩ =
              some ⟨some (.inr .cmpLt), (v, some kb, ab, if ab == kb then f else kb),
                tStk M (fun _ => []) { h with u1Stk := at', kStk := kt }⟩ := by
            cases ab <;> cases kb <;> simp [TM2.step, threshProg, TM2.stepAux, tStk,
              update_tStk_inr, THost.get, THost.set]
          obtain ⟨o', hih⟩ := iha kt (some kb) ab (if ab == kb then f else kb)
          obtain ⟨s, hs, hrun⟩ := hih
          refine ⟨o', ⟨s + 1, by simp only [List.length_cons] at hs ⊢; omega, ?_⟩⟩
          simpa [cmpBitsAux, Nat.add_assoc, Nat.add_comm 1] using Run.head h1 hrun

theorem isPolyTime_threshVerif (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) : IsPolyTime (threshVerif p R) := by
  obtain ⟨hRc⟩ := hR
  let M := hRc.tm
  let eIn := hRc.inputAlphabet.symm
  let eOut := hRc.outputAlphabet
  let d := p.natDegree
  let pPlus : Polynomial ℕ := p.comp (Polynomial.X + Polynomial.C 1)
  let hPoly : Polynomial ℕ :=
    Polynomial.C (d + 1) * (pPlus * (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) +
      Polynomial.C 2)
  let tRPoly : Polynomial ℕ := hRc.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 1)
  let timeP : Polynomial ℕ :=
    hPoly + tRPoly + pPlus + Polynomial.C 20 * Polynomial.X + Polynomial.C 30
  refine ⟨{
    tm := threshTM p M eIn eOut
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timeP
    outputsFun := fun ⟨y, r⟩ => by
      let N := ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (y, r)).length
      have hN : N = 6 * y.length + 1 + 3 * r.length := by
        change (bitEncode (y, r)).length = _
        rw [bitEncode_pair_list, List.length_append, List.length_cons, length_encFst, length_encSnd]
        omega
      have hinit : initList (threshTM p M eIn eOut)
          ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (y, r)) =
          ⟨some (.inr .readY), (M.initialState, none, false, false),
            tStk M (fun _ => [])
              { inp := Converter.encFst y ++ false :: Converter.encSnd r }⟩ := by
        unfold initList threshTM
        congr 1; funext j; cases j with
        | inl k => simp [tStk]
        | inr k =>
            cases k with
            | inp => exact bitEncode_pair_list y r
            | _ => simp [tStk, THost.get]
      have hhalt : ∀ res : Bool, haltList (threshTM p M eIn eOut) [res] =
          ⟨none, (M.initialState, none, false, false), tStk M (fun _ => []) { out := [res] }⟩ := by
        intro res; unfold haltList threshTM
        congr 1; funext j; cases j with
        | inl k => simp [tStk]
        | inr k => cases k <;> simp [tStk, THost.get]
      suffices hmain : TRunLe p M eIn eOut (timeP.eval N)
          (initList (threshTM p M eIn eOut)
            ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (y, r)))
          (haltList (threshTM p M eIn eOut) [threshVerif p R (y, r)]) by
        exact {
          steps := Classical.choose hmain
          evals_in_steps := by
            have hrun := (Classical.choose_spec hmain).2
            change (flip bind (TM2.step (threshProg p M eIn eOut)))^[Classical.choose hmain]
              (some (initList (threshTM p M eIn eOut) _)) =
              Option.map (haltList (threshTM p M eIn eOut)) _
            erw [List.map_id, List.map_id, Option.map_some]
            exact hrun
          steps_le_m := (Classical.choose_spec hmain).1
        }
      rw [hinit, hhalt]
      have h1 := tReadY_run p M eIn eOut y (Converter.encSnd r) {} M.initialState
        (none, false, false)
      have h2 := tRevY_run p M eIn eOut y.reverse { inp := Converter.encSnd r } M.initialState
        (some false, false, false)
      have h3 := tReadR_run p M eIn eOut r { yStk := y } M.initialState (none, false, false)
      have h4 := tRevR_run p M eIn eOut r.reverse { yStk := y } M.initialState (none, false, false)
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3 h4
      have hpre := (((h1.trans h2).trans h3).trans h4).le
        (by omega : _ ≤ 2 * y.length + 2 * r.length + 4)
      have hbase_bd : ∀ a : ℕ, a ≤ 20 * N + 30 → a ≤ timeP.eval N := by
        intro a ha
        simp only [timeP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
      cases hUY : undelimit y with
      | none =>
          have hdec_y : bitDecode (α := List Bool × ℕ) y = none := by
            rw [bitDecode_prod_eq, hUY]
          simp only [threshVerif, hdec_y]
          obtain ⟨s, hs, o', b', hb', hrun⟩ := tUndelX_none p M eIn eOut y hUY { rStk := r }
            M.initialState (none, false, false)
          have hcl := tClean_run p M eIn eOut false N (M.initialState, o') (fun _ => [])
            { yBuf := b', rStk := r } rfl (fun _ => by simp)
            (by simp only [THost.maxWork, List.length_nil] at hb' ⊢; omega)
          exact ((hpre.trans (hrun.le hs)).trans hcl).mono (hbase_bd _ (by omega))
      | some p1 =>
          rcases p1 with ⟨xEnc, kEnc⟩
          have hy_eq := (Cslib.CookLevin.undelimit_eq_some_iff y xEnc kEnc).mp hUY
          have hy_len := undelimit_length_eq y xEnc kEnc hUY
          have hUrun := tUndelX_some p M eIn eOut xEnc kEnc { rStk := r } M.initialState
            (none, false, false)
          rw [← hy_eq] at hUrun
          simp only [List.append_nil] at hUrun
          have hRX := tRevXEnc_run p M eIn eOut xEnc.reverse { yStk := kEnc, rStk := r }
            M.initialState (some false, false, false)
          simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hRX
          have hpre1 := (hpre.trans (hUrun.le le_rfl)).trans (hRX.le le_rfl)
          cases hDX : bitDecode (α := List Bool) xEnc with
          | none =>
              have hdec_y : bitDecode (α := List Bool × ℕ) y = none := by
                rw [bitDecode_prod_eq, hUY]
                dsimp only
                rw [hDX]
              simp only [threshVerif, hdec_y]
              obtain ⟨s, hs, o', xe, xs, xl, hxe, hxs, hxl, hPX⟩ := tParseX_none p M eIn eOut xEnc
                hDX { yStk := kEnc, rStk := r } M.initialState (none, false, false)
              have hcl := tClean_run p M eIn eOut false N (M.initialState, o') (fun _ => [])
                { yStk := kEnc, rStk := r, xEnc := xe, xStk := xs, xLen := xl } rfl
                (fun _ => by simp)
                (by simp only [THost.maxWork, List.length_nil] at hxe hxs hxl ⊢; omega)
              exact ((hpre1.trans (hPX.le hs)).trans hcl).mono (hbase_bd _ (by omega))
          | some x =>
              have hxEnc_eq : xEnc = Converter.encSnd x := by
                rw [← Converter.bitEncode_list]
                exact (bitEncode_eq_of_bitDecode_listBool xEnc x hDX).symm
              have hx_len : 3 * x.length = xEnc.length := by
                rw [hxEnc_eq, length_encSnd]
              have hdec_y : bitDecode (α := List Bool × ℕ) y =
                  some (x, Computability.decodeNat kEnc) := by
                rw [bitDecode_prod_eq, hUY]
                dsimp only
                rw [hDX]
                have hkdec : bitDecode (α := ℕ) kEnc = some (Computability.decodeNat kEnc) := rfl
                simp [hkdec]
              simp only [threshVerif, hdec_y]
              obtain ⟨oP, hPX⟩ := tParseX_some p M eIn eOut x { yStk := kEnc, rStk := r }
                M.initialState (none, false, false)
              rw [← hxEnc_eq] at hPX
              simp only [List.append_nil] at hPX
              have hpre2 := hpre1.trans (hPX.le le_rfl)
              cases kEnc with
              | nil =>
                  have hk0 : Computability.decodeNat [] = 0 := rfl
                  simp only [hk0, ↓reduceIte]
                  have hCK : TRun p M eIn eOut 1
                      ⟨some (.inr .checkK), (M.initialState, oP),
                        tStk M (fun _ => [])
                          { yStk := [], rStk := r, xStk := x.reverse,
                            xLen := List.replicate x.length true }⟩
                      ⟨some (.inr (.clean true)), (M.initialState, none, false, oP.2.2),
                        tStk M (fun _ => [])
                          { yStk := [], rStk := r, xStk := x.reverse,
                            xLen := List.replicate x.length true }⟩ := by
                    refine Run.single ?_
                    simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
                  have hcl := tClean_run p M eIn eOut true N (M.initialState, none, false, oP.2.2)
                    (fun _ => [])
                    { rStk := r, xStk := x.reverse, xLen := List.replicate x.length true } rfl
                    (fun _ => by simp)
                    (by simp only [THost.maxWork, List.length_nil, List.length_reverse,
                      List.length_replicate]; omega)
                  exact ((hpre2.trans (hCK.le le_rfl)).trans hcl).mono (hbase_bd _ (by omega))
              | cons k0 kt =>
                  have hkpos : Computability.decodeNat (k0 :: kt) ≠ 0 := by
                    have := decodeNat_pos_of_cons k0 kt; omega
                  simp only [hkpos, ↓reduceIte]
                  have hCK : TRun p M eIn eOut 1
                      ⟨some (.inr .checkK), (M.initialState, oP),
                        tStk M (fun _ => [])
                          { yStk := k0 :: kt, rStk := r, xStk := x.reverse,
                            xLen := List.replicate x.length true }⟩
                      ⟨some (.inr .scanK), (M.initialState, some k0, k0, oP.2.2),
                        tStk M (fun _ => [])
                          { yBuf := [k0], yStk := kt, rStk := r, xStk := x.reverse,
                            xLen := List.replicate x.length true }⟩ := by
                    refine Run.single ?_
                    simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
                  obtain ⟨last', hSK⟩ := tScanK_run p M eIn eOut kt
                    { yBuf := [k0], rStk := r, xStk := x.reverse,
                      xLen := List.replicate x.length true }
                    M.initialState (some k0) k0 oP.2.2
                  have hscan : scanKSpec kt [k0] k0 = (normNatBits (k0 :: kt)).reverse := by
                    simpa using scanKSpec_cons kt k0 []
                  rw [hscan] at hSK
                  have hRK := tRevK_run p M eIn eOut (normNatBits (k0 :: kt)).reverse
                    { rStk := r, xStk := x.reverse, xLen := List.replicate x.length true }
                    M.initialState (none, last', oP.2.2)
                  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hRK
                  have hnorm_len : (normNatBits (k0 :: kt)).length ≤ (k0 :: kt).length + 1 :=
                    length_normNatBits_le (k0 :: kt)
                  have hpre3 := ((hpre2.trans (hCK.le le_rfl)).trans (hSK.le le_rfl)).trans
                    (hRK.le le_rfl)
                  cases r with
                  | nil =>
                      have hPB : TRun p M eIn eOut 1
                          ⟨some (.inr .popB), (M.initialState, none, last', oP.2.2),
                            tStk M (fun _ => [])
                              { xStk := x.reverse, xLen := List.replicate x.length true,
                                kStk := normNatBits (k0 :: kt) }⟩
                          ⟨some (.inr (.clean false)), (M.initialState, none, false, oP.2.2),
                            tStk M (fun _ => [])
                              { xStk := x.reverse, xLen := List.replicate x.length true,
                                kStk := normNatBits (k0 :: kt) }⟩ := by
                        refine Run.single ?_
                        simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
                      have hcl := tClean_run p M eIn eOut false (N + 1)
                        (M.initialState, none, false, oP.2.2) (fun _ => [])
                        { xStk := x.reverse, xLen := List.replicate x.length true,
                          kStk := normNatBits (k0 :: kt) } rfl (fun _ => by simp)
                        (by simp only [THost.maxWork, List.length_nil, List.length_reverse,
                          List.length_replicate, List.length_cons] at hN hy_len hnorm_len ⊢; omega)
                      exact ((hpre3.trans (hPB.le le_rfl)).trans hcl).mono
                        (hbase_bd _ (by simp only [List.length_cons] at hy_len hnorm_len ⊢; omega))
                  | cons b u =>
                      have hPB : TRun p M eIn eOut 1
                          ⟨some (.inr .popB), (M.initialState, none, last', oP.2.2),
                            tStk M (fun _ => [])
                              { rStk := b :: u, xStk := x.reverse,
                                xLen := List.replicate x.length true,
                                kStk := normNatBits (k0 :: kt) }⟩
                          ⟨some (.inr (.hMulOuter ⟨p.natDegree, by omega⟩)),
                            (M.initialState, some b, b, oP.2.2),
                            tStk M (fun _ => [])
                              { rStk := u, xStk := x.reverse,
                                xLen := List.replicate x.length true,
                                kStk := normNatBits (k0 :: kt) }⟩ := by
                        refine Run.single ?_
                        simp [threshProg, TM2.stepAux, tStk, update_tStk_inr, THost.get, THost.set]
                      have hH0 : 0 * (x.length + 1) ^ (p.natDegree + 1) +
                          ∑ j ∈ Finset.range (p.natDegree + 1),
                            p.coeff j * (x.length + 1) ^ j ≤ p.eval (x.length + 1) := by
                        rw [zero_mul, zero_add, Polynomial.eval_eq_sum_range]
                      have hH := tHorner_run p M eIn eOut x.length
                        { rStk := u, xStk := x.reverse, kStk := normNatBits (k0 :: kt) }
                        M.initialState (p.natDegree + 1) le_rfl (by omega) 0 hH0
                        (some b, b, oP.2.2)
                      simp only [Nat.add_sub_cancel, List.replicate_zero, hornerLoop_eval] at hH
                      obtain ⟨obT, a', r', ha', hr', hTU⟩ := tTakeU_run p M eIn eOut
                        (p.eval x.length) u
                        { xStk := x.reverse, xLen := List.replicate x.length true,
                          kStk := normNatBits (k0 :: kt) }
                        M.initialState none b oP.2.2
                      simp only [List.append_nil] at hTU
                      have hpre4 := ((hpre3.trans (hPB.le le_rfl)).trans hH).trans hTU
                      have hp_mono : p.eval x.length ≤ p.eval (x.length + 1) :=
                        eval_mono_nat p (by omega)
                      have hp_N : p.eval (x.length + 1) ≤ pPlus.eval N := by
                        dsimp only [pPlus]
                        rw [Polynomial.eval_comp]
                        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
                        exact eval_mono_nat p (by omega)
                      have hH_le : (p.natDegree + 1) *
                          (p.eval (x.length + 1) * (3 * x.length + 3) + 2) ≤ hPoly.eval N := by
                        dsimp only [hPoly, d]
                        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                          Polynomial.eval_X]
                        have hmul1 : p.eval (x.length + 1) * (3 * x.length + 3) ≤
                            pPlus.eval N * (3 * N + 3) :=
                          Nat.mul_le_mul hp_N (by omega)
                        exact Nat.mul_le_mul_left _ (by omega)
                      set u₁ := u.take (p.eval x.length)
                      have hu1_le : u₁.length ≤ u.length := by simp [u₁]
                      cases b with
                      | true =>
                          simp only [↓reduceIte] at hpre4 ⊢
                          have hEU := tEmitU1_run p M eIn eOut u₁.reverse []
                            { rStk := r', xStk := x.reverse, xLen := List.replicate x.length true,
                              kStk := normNatBits (k0 :: kt), acc := a' }
                            M.initialState (obT, true, oP.2.2)
                          have hupd0 : Function.update
                              (fun j : M.K => ([] : List (M.Γ j))) M.k₀ [] =
                              fun _ => [] := by
                            funext j; by_cases hj : j = M.k₀ <;> simp [hj]
                          rw [hupd0] at hEU
                          simp only [List.append_nil, List.reverse_reverse, List.length_reverse]
                            at hEU
                          have hEXI : TRun p M eIn eOut 1
                              ⟨some (.inr .emitXInit), (M.initialState, none, true, oP.2.2),
                                tStk M (Function.update (fun _ => []) M.k₀
                                  ((Converter.encSnd u₁).map eIn))
                                  { rStk := r', xStk := x.reverse,
                                    xLen := List.replicate x.length true,
                                    kStk := normNatBits (k0 :: kt), acc := a' }⟩
                              ⟨some (.inr .emitX), (M.initialState, none, true, oP.2.2),
                                tStk M (Function.update (fun _ => []) M.k₀
                                  (eIn false :: (Converter.encSnd u₁).map eIn))
                                  { rStk := r', xStk := x.reverse,
                                    xLen := List.replicate x.length true,
                                    kStk := normNatBits (k0 :: kt), acc := a' }⟩ := by
                            refine Run.single ?_
                            simp [threshProg, TM2.stepAux, tStk, update_tStk_inl,
                              Function.update_idem]
                          have hEX := tEmitX_run p M eIn eOut x.reverse
                            (eIn false :: (Converter.encSnd u₁).map eIn)
                            { rStk := r', xLen := List.replicate x.length true,
                              kStk := normNatBits (k0 :: kt), acc := a' }
                            M.initialState (none, true, oP.2.2)
                          simp only [List.reverse_reverse, List.length_reverse] at hEX
                          have harg_eq : (Converter.encFst x).map eIn ++
                              (eIn false :: (Converter.encSnd u₁).map eIn) =
                              (bitEncode (x, u₁)).map eIn := by
                            rw [bitEncode_pair_list]; simp [List.map_append]
                          rw [harg_eq] at hEX
                          let hCur : THost :=
                            { rStk := r', xLen := List.replicate x.length true,
                              kStk := normNatBits (k0 :: kt), acc := a' }
                          obtain ⟨⟨sSub, hsSub⟩, hsSub_le⟩ := hRc.outputsFun (x, u₁)
                          have hSubEmb := run_embT p M eIn eOut hCur hsSub
                          have hsub_init : embT p.natDegree M hCur
                              (initList M ((bitEncode (x, u₁)).map eIn)) =
                              ⟨some (.inl M.main), (M.initialState, none, false, false),
                                tStk M (Function.update (fun _ => []) M.k₀
                                  ((bitEncode (x, u₁)).map eIn)) hCur⟩ := by
                            unfold embT initList
                            congr 1; funext j; cases j with
                            | inl k =>
                                by_cases hk : k = M.k₀
                                · subst hk; simp [tStk]
                                · simp [tStk, hk]
                            | inr k => rfl
                          have hsub_halt : embT p.natDegree M hCur
                              (haltList M ([R (x, u₁)].map eOut.symm)) =
                              ⟨some (.inr .readOut), (M.initialState, none, false, false),
                                tStk M (Function.update (fun _ => []) M.k₁
                                  [eOut.symm (R (x, u₁))]) hCur⟩ := by
                            unfold embT haltList
                            congr 1; funext j; cases j with
                            | inl k =>
                                by_cases hk : k = M.k₁
                                · subst hk; simp [tStk]
                                · simp [tStk, hk]
                            | inr k => rfl
                          have hSubRun : TRun p M eIn eOut sSub
                              ⟨some (.inl M.main), (M.initialState, none, false, false),
                                tStk M (Function.update (fun _ => []) M.k₀
                                  ((bitEncode (x, u₁)).map eIn)) hCur⟩
                              ⟨some (.inr .readOut), (M.initialState, none, false, false),
                                tStk M (Function.update (fun _ => []) M.k₁
                                  [eOut.symm (R (x, u₁))]) hCur⟩ := by
                            rw [← hsub_init, ← hsub_halt]
                            exact hSubEmb
                          have hRO : TRun p M eIn eOut 1
                              ⟨some (.inr .readOut), (M.initialState, none, false, false),
                                tStk M (Function.update (fun _ => []) M.k₁
                                  [eOut.symm (R (x, u₁))]) hCur⟩
                              ⟨some (.inr (.clean (R (x, u₁)))),
                                (M.initialState, some (R (x, u₁)), false, false),
                                tStk M (fun _ => []) hCur⟩ := by
                            refine Run.single ?_
                            cases R (x, u₁) <;>
                              simp [threshProg, TM2.stepAux, tStk, update_tStk_inl]
                          have harg_len : (bitEncode (x, u₁)).length ≤ 6 * N + 1 := by
                            rw [bitEncode_pair_list, List.length_append, List.length_cons,
                              length_encFst, length_encSnd]
                            simp only [List.length_cons] at hN; omega
                          have hsSub_N : sSub ≤ tRPoly.eval N := by
                            dsimp only [tRPoly]
                            rw [Polynomial.eval_comp]
                            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                              Polynomial.eval_X]
                            exact hsSub_le.trans (TM2Composition.eval_mono hRc.time harg_len)
                          have hcl := tClean_run p M eIn eOut (R (x, u₁)) (N + pPlus.eval N + 1)
                            (M.initialState, some (R (x, u₁)), false, false) (fun _ => []) hCur rfl
                            (fun _ => by simp)
                            (by simp only [hCur, THost.maxWork, List.length_nil,
                              List.length_replicate, List.length_cons] at hN hy_len hnorm_len ⊢
                                omega)
                          have htot1 := ((hpre4.trans (hEU.le le_rfl)).trans
                            (hEXI.le le_rfl)).trans (hEX.le le_rfl)
                          have htot := ((htot1.trans (hSubRun.le hsSub_N)).trans
                            (hRO.le le_rfl)).trans hcl
                          refine htot.mono ?_
                          simp only [timeP, Polynomial.eval_add, Polynomial.eval_mul,
                            Polynomial.eval_C, Polynomial.eval_X]
                          simp only [List.length_cons] at hN hy_len hnorm_len ⊢
                          omega
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hpre4 ⊢
                          have hRU := tRevU1_run p M eIn eOut u₁.reverse
                            { rStk := r', xStk := x.reverse, xLen := List.replicate x.length true,
                              kStk := normNatBits (k0 :: kt), acc := a' }
                            M.initialState (obT, false, oP.2.2)
                          simp only [List.append_nil, List.reverse_reverse, List.length_reverse]
                            at hRU
                          have hIL := tIncLoop_run p M eIn eOut u₁
                            { rStk := r', xStk := x.reverse, xLen := List.replicate x.length true,
                              kStk := normNatBits (k0 :: kt), acc := a' }
                            M.initialState (none, false, oP.2.2)
                          simp only [List.append_nil] at hIL
                          have hRI := tRevInc_run p M eIn eOut (incBits u₁).reverse
                            { rStk := r', xStk := x.reverse, xLen := List.replicate x.length true,
                              kStk := normNatBits (k0 :: kt), acc := a' }
                            M.initialState (none, false, oP.2.2)
                          simp only [List.append_nil, List.reverse_reverse, List.length_reverse]
                            at hRI
                          have hinc_len : (incBits u₁).length ≤ u₁.length + 1 := by
                            clear hRI hIL hRU hpre4
                            induction u₁ with
                            | nil => simp [incBits]
                            | cons bit t ih =>
                                cases bit with
                                | false => simp [incBits]
                                | true => simp only [incBits, List.length_cons]; omega
                          obtain ⟨oC, hCL⟩ := tCmpLt_run p M eIn eOut (incBits u₁)
                            (normNatBits (k0 :: kt))
                            { rStk := r', xStk := x.reverse, xLen := List.replicate x.length true,
                              acc := a' }
                            M.initialState none false false
                          have hres_eq : (!cmpBitsAux (incBits u₁) (normNatBits (k0 :: kt)) false) =
                              decide (¬ bitsVal (incBits u₁) <
                                Computability.decodeNat (k0 :: kt)) := by
                            rw [cmpBitsAux_eq, decodeNat_eq_bitsVal_normNatBits]
                            apply Bool.eq_iff_iff.mpr
                            simp only [Bool.not_eq_true', decide_eq_true_eq,
                              decide_eq_false_iff_not, Bool.false_eq_true, and_false, or_false]
                          rw [hres_eq] at hCL
                          have hcl := tClean_run p M eIn eOut
                            (decide (¬ bitsVal (incBits u₁) < Computability.decodeNat (k0 :: kt)))
                            (N + pPlus.eval N + 1) (M.initialState, oC) (fun _ => [])
                            { rStk := r', xStk := x.reverse, xLen := List.replicate x.length true,
                              acc := a' } rfl (fun _ => by simp)
                            (by simp only [THost.maxWork, List.length_nil, List.length_reverse,
                              List.length_replicate, List.length_cons] at hN ⊢; omega)
                          have htot := ((((hpre4.trans (hRU.le le_rfl)).trans hIL).trans
                            (hRI.le le_rfl)).trans hCL).trans hcl
                          refine htot.mono ?_
                          simp only [timeP, Polynomial.eval_add, Polynomial.eval_mul,
                            Polynomial.eval_C, Polynomial.eval_X]
                          simp only [List.length_cons] at hN hy_len hnorm_len ⊢
                          omega
  }⟩

end ThreshTM

end MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Impl

namespace MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Threshold languages of #P functions are in PSPACE.** For every function $f$ in $\#P$,
the threshold language of $f$, which accepts a bitstring exactly when it decodes, under the
canonical bitstring encoding of pairs, to a pair $(x, k)$ of a bitstring $x$ and a natural
number $k$ with $k \le f(x)$, is in PSPACE.

Source: L. G. Valiant, "The
complexity of enumeration and reliability problems" (1979); S. Arora and B. Barak,
Computational Complexity: A Modern Approach, 2009, Theorem 9.3 (#P ⊆ PSPACE in the
threshold-language form). -/
public theorem sharpP_threshold_pspace :
    ∀ f ∈ SharpP, thresholdLang f ∈ PSPACE := by
  intro f ⟨p, R, hR, hf⟩
  exact PPSubsetPSPACE.pp_subset_pspace
    (Impl.thresholdLang_mem_PP_of_isPolyTime hf (Impl.isPolyTime_threshVerif p hR))

end MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE
