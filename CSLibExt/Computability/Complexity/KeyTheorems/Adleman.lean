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
import CSLibExt.Computability.Complexity.EncodingConverters
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.OfFn

/-!
# Adleman's theorem: BPP is contained in P/poly

Every bounded-error probabilistic polynomial-time language is in `P/poly`: for each input
length `n`, taking `k = 12 * n + 1` independent random strings from `{0, 1}^{p(n)}` drives
the error probability of the majority vote below `2^{-n}` by a multiplicative weight
argument (`2 * 8^6 < 9^6`). By the union bound over all `2^n` inputs of length `n`, some
single tuple of `k` random strings works for every input of length `n`.

Packing the `k` random strings as concatenated self-delimiting blocks yields a polynomial-length
advice string `advice n`. A deterministic polynomial-time `FinTM2` machine runs the BPP verifier
as a subroutine on each parsed block and takes the majority vote using unary cancellation stacks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Adleman

open Turing Function Polynomial
open Cslib.Complexity.Classes Cslib.Complexity.DenseSAT
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program

/-! ### Self-delimiting block parsing and majority vote -/

private def parseOneBlock : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: rest => ([], rest)
  | true :: [] => ([], [])
  | true :: b :: rest =>
      let p := parseOneBlock rest
      (b :: p.1, p.2)

private theorem parseOneBlock_snd_length_lt (b : Bool) (s : List Bool) :
    (parseOneBlock (b :: s)).2.length < (b :: s).length := by
  match b, s with
  | false, _ => simp [parseOneBlock]
  | true, [] => simp [parseOneBlock]
  | true, _ :: [] => simp [parseOneBlock]
  | true, _ :: d :: s' =>
      have h := parseOneBlock_snd_length_lt d s'
      simp only [parseOneBlock, List.length_cons] at h ⊢
      omega

private theorem parseOneBlock_fst_length_le (s : List Bool) :
    (parseOneBlock s).1.length ≤ s.length := by
  match s with
  | [] => simp [parseOneBlock]
  | false :: _ => simp [parseOneBlock]
  | true :: [] => simp [parseOneBlock]
  | true :: b :: rest =>
      have h := parseOneBlock_fst_length_le rest
      simp only [parseOneBlock, List.length_cons]
      omega

private theorem parseOneBlock_delimit (r rest : List Bool) :
    parseOneBlock (delimit r ++ rest) = (r, rest) := by
  induction r with
  | nil => rfl
  | cons b r ih =>
      simp only [delimit, List.cons_append, parseOneBlock, ih]

private def parseBlocks : List Bool → List (List Bool)
  | [] => []
  | b :: s =>
      let p := parseOneBlock (b :: s)
      p.1 :: parseBlocks p.2
termination_by s => s.length
decreasing_by
  exact parseOneBlock_snd_length_lt b s

private theorem parseBlocks_flatten_delimit (rs : List (List Bool)) :
    parseBlocks ((rs.map delimit).flatten) = rs := by
  induction rs with
  | nil => simp [parseBlocks]
  | cons r rs ih =>
      simp only [List.map_cons, List.flatten_cons]
      cases h : delimit r ++ (rs.map delimit).flatten with
      | nil =>
          cases r <;> simp [delimit] at h
      | cons b s =>
          rw [parseBlocks, ← h, parseOneBlock_delimit, ih]

private theorem length_flatten_delimit (rs : List (List Bool)) (m : ℕ)
    (hm : ∀ r ∈ rs, r.length = m) :
    ((rs.map delimit).flatten).length = rs.length * (2 * m + 1) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
      have hr : r.length = m := hm r (by simp)
      have hrs : ∀ r' ∈ rs, r'.length = m := fun r' hr' => hm r' (by simp [hr'])
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        length_delimit, hr, ih hrs]
      ring

private def yesCount (R : List Bool × List Bool → Bool) (x : List Bool)
    (rs : List (List Bool)) : ℕ :=
  (rs.filter (fun r => R (x, r))).length

private def noCount (R : List Bool × List Bool → Bool) (x : List Bool)
    (rs : List (List Bool)) : ℕ :=
  (rs.filter (fun r => !R (x, r))).length

private def majorityList (R : List Bool × List Bool → Bool) (x : List Bool)
    (rs : List (List Bool)) : Bool :=
  decide (noCount R x rs < yesCount R x rs)

private def majorityVerifier (R : List Bool × List Bool → Bool)
    (q : List Bool × List Bool) : Bool :=
  majorityList R q.1 (parseBlocks q.2)

/-! ### Probabilistic method: existence of a universal advice tuple -/

private theorem card_filter_eq_ncard {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Set.ncard {a : α | P a} := by
  rw [Set.ncard_eq_toFinset_card' {a : α | P a}]
  congr 1
  ext a
  simp

private theorem wrong_count_le_third {L : DecisionProblem} {p : Polynomial ℕ}
    {R : List Bool × List Bool → Bool}
    (hBPP : ∀ x,
      (L x = true →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≥
          2 * 2 ^ (p.eval x.length)) ∧
      (L x = false →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≤
          2 ^ (p.eval x.length)))
    (x : List Bool) :
    3 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
      R (x, List.ofFn r) ≠ L x).card ≤ 2 ^ (p.eval x.length) := by
  set m := p.eval x.length
  have htot : (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true).card +
      (Finset.univ.filter fun r : Fin m → Bool => ¬ (R (x, List.ofFn r) = true)).card =
      2 ^ m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hncard := card_filter_eq_ncard (fun r : Fin m → Bool => R (x, List.ofFn r) = true)
  cases hLx : L x with
  | false =>
      have h2 : 3 * Set.ncard {r : Fin m → Bool | R (x, List.ofFn r) = true} ≤ 2 ^ m :=
        (hBPP x).2 hLx
      rw [← hncard] at h2
      have heq : (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) ≠ false) =
          Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true := by
        ext r; simp
      rw [heq]
      exact h2
  | true =>
      have h1 : 3 * Set.ncard {r : Fin m → Bool | R (x, List.ofFn r) = true} ≥ 2 * 2 ^ m :=
        (hBPP x).1 hLx
      rw [← hncard] at h1
      have heq : (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) ≠ true) =
          Finset.univ.filter fun r : Fin m → Bool => ¬ (R (x, List.ofFn r) = true) := by
        ext r; simp
      rw [heq]
      omega

private theorem exists_good_coins {L : DecisionProblem} {p : Polynomial ℕ}
    {R : List Bool × List Bool → Bool}
    (hBPP : ∀ x,
      (L x = true →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≥
          2 * 2 ^ (p.eval x.length)) ∧
      (L x = false →
        3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≤
          2 ^ (p.eval x.length)))
    (n : ℕ) :
    ∃ v : Fin (12 * n + 1) → Fin (p.eval n) → Bool,
      ∀ x : List Bool, x.length = n →
        majorityList R x ((List.ofFn v).map List.ofFn) = L x := by
  let m := p.eval n
  let t := 6 * n
  let k := 12 * n + 1
  have hk_eq : k = 2 * t + 1 := by omega
  let Ω := Fin m → Bool
  let bad (x : Fin n → Bool) (r : Ω) : Bool :=
    decide (R (List.ofFn x, List.ofFn r) ≠ L (List.ofFn x))
  let BadSet (x : Fin n → Bool) : Finset (Fin k → Ω) :=
    Finset.univ.filter fun v =>
      t + 1 ≤ (Finset.univ.filter fun i : Fin k => bad x (v i) = true).card
  have hbound_x : ∀ x : Fin n → Bool,
      3 * 9 ^ t * (BadSet x).card ≤ 2 * 8 ^ t * (2 ^ m) ^ k := by
    intro x
    let xl := List.ofFn x
    have hxl_len : xl.length = n := List.length_ofFn
    let a := (Finset.univ.filter fun r : Ω => bad x r = true).card
    have ha : 3 * a ≤ 2 ^ m := by
      have h := wrong_count_le_third hBPP xl
      rw [hxl_len] at h
      simpa [a, bad, xl] using h
    let w : (Fin k → Ω) → ℕ := fun v => ∏ i : Fin k, if bad x (v i) = true then 2 else 1
    have hw_eq : ∀ v : Fin k → Ω,
        w v = 2 ^ (Finset.univ.filter fun i : Fin k => bad x (v i) = true).card := by
      intro v
      simp only [w, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    have hlow : 2 ^ (t + 1) * (BadSet x).card ≤ ∑ v : Fin k → Ω, w v := by
      calc 2 ^ (t + 1) * (BadSet x).card
          = ∑ _v ∈ BadSet x, 2 ^ (t + 1) := by simp [mul_comm]
        _ ≤ ∑ v ∈ BadSet x, w v := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [hw_eq v]
            exact Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin k → Ω, w v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hsum_one : (∑ r : Ω, if bad x r = true then (2 : ℕ) else 1) = 2 ^ m + a := by
      have htot : a + (Finset.univ.filter fun r : Ω => ¬ bad x r = true).card = 2 ^ m := by
        dsimp only [a]
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
      dsimp only [a] at htot ⊢
      omega
    have hsum_w : (∑ v : Fin k → Ω, w v) = (2 ^ m + a) ^ k := by
      have hps := Fintype.prod_sum (fun (_ : Fin k) (r : Ω) =>
        if bad x r = true then (2 : ℕ) else 1)
      rw [← hps]
      simp only [hsum_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmul : 3 ^ k * (2 ^ (t + 1) * (BadSet x).card) ≤ 4 ^ k * (2 ^ m) ^ k := by
      calc 3 ^ k * (2 ^ (t + 1) * (BadSet x).card)
          ≤ 3 ^ k * (2 ^ m + a) ^ k := Nat.mul_le_mul_left _ (hlow.trans_eq hsum_w)
        _ = (3 * (2 ^ m + a)) ^ k := (Nat.mul_pow _ _ _).symm
        _ ≤ (4 * 2 ^ m) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 4 ^ k * (2 ^ m) ^ k := Nat.mul_pow _ _ _
    have h3k : 3 ^ k = 3 * 9 ^ t := by
      rw [hk_eq, pow_succ, pow_mul]
      norm_num
      ring
    have h4k : 4 ^ k = 2 ^ (t + 1) * (2 * 8 ^ t) := by
      rw [hk_eq]
      have h1 : (4 : ℕ) ^ (2 * t + 1) = 2 ^ (4 * t + 2) := by
        calc (4 : ℕ) ^ (2 * t + 1) = (2 ^ 2) ^ (2 * t + 1) := by norm_num
          _ = 2 ^ (2 * (2 * t + 1)) := (pow_mul 2 2 _).symm
          _ = 2 ^ (4 * t + 2) := by congr 1; ring
      have h2 : 2 ^ (t + 1) * (2 * 8 ^ t) = 2 ^ (4 * t + 2) := by
        calc 2 ^ (t + 1) * (2 * 8 ^ t)
            = 2 ^ (t + 1) * (2 * (2 ^ 3) ^ t) := by norm_num
          _ = 2 ^ (t + 1) * (2 ^ (3 * t + 1)) := by
              rw [← pow_mul, ← pow_succ']
          _ = 2 ^ (t + 1 + (3 * t + 1)) := (pow_add 2 _ _).symm
          _ = 2 ^ (4 * t + 2) := by congr 1; ring
      omega
    rw [h3k, h4k] at hmul
    have h2pos : 0 < 2 ^ (t + 1) := by positivity
    exact Nat.le_of_mul_le_mul_left (by
      calc 2 ^ (t + 1) * (3 * 9 ^ t * (BadSet x).card)
          = 3 * 9 ^ t * (2 ^ (t + 1) * (BadSet x).card) := by ring
        _ ≤ 2 ^ (t + 1) * (2 * 8 ^ t) * (2 ^ m) ^ k := hmul
        _ = 2 ^ (t + 1) * (2 * 8 ^ t * (2 ^ m) ^ k) := by ring) h2pos
  let U : Finset (Fin k → Ω) := Finset.univ.biUnion BadSet
  have hU_card : 3 * 9 ^ t * U.card ≤ 2 ^ n * (2 * 8 ^ t * (2 ^ m) ^ k) := by
    calc 3 * 9 ^ t * U.card
        ≤ 3 * 9 ^ t * ∑ x : Fin n → Bool, (BadSet x).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ x : Fin n → Bool, 3 * 9 ^ t * (BadSet x).card := Finset.mul_sum ..
      _ ≤ ∑ _x : Fin n → Bool, 2 * 8 ^ t * (2 ^ m) ^ k :=
            Finset.sum_le_sum fun x _ => hbound_x x
      _ = 2 ^ n * (2 * 8 ^ t * (2 ^ m) ^ k) := by simp
  have hstrict : 2 ^ n * (2 * 8 ^ t) < 3 * 9 ^ t := by
    change 2 ^ n * (2 * 8 ^ (6 * n)) < 3 * 9 ^ (6 * n)
    have h8 : 2 ^ n * 8 ^ (6 * n) = (2 * 8 ^ 6) ^ n := by
      rw [mul_pow, ← pow_mul]
    have h9 : 9 ^ (6 * n) = (9 ^ 6) ^ n := by rw [pow_mul]
    have hle : (2 * 8 ^ 6) ^ n ≤ (9 ^ 6) ^ n := Nat.pow_le_pow_left (by norm_num) n
    have hpos : 0 < (9 ^ 6) ^ n := by positivity
    calc 2 ^ n * (2 * 8 ^ (6 * n))
        = 2 * (2 ^ n * 8 ^ (6 * n)) := by ring
      _ = 2 * (2 * 8 ^ 6) ^ n := by rw [h8]
      _ ≤ 2 * (9 ^ 6) ^ n := Nat.mul_le_mul_left 2 hle
      _ < 3 * (9 ^ 6) ^ n := by omega
      _ = 3 * 9 ^ (6 * n) := by rw [h9]
  have hU_lt : U.card < (Finset.univ : Finset (Fin k → Ω)).card := by
    have hcard : (Finset.univ : Finset (Fin k → Ω)).card = (2 ^ m) ^ k := by
      simp [Ω]
    rw [hcard]
    have hpow_pos : 0 < (2 ^ m) ^ k := by positivity
    have hlt : 3 * 9 ^ t * U.card < 3 * 9 ^ t * (2 ^ m) ^ k :=
      lt_of_le_of_lt hU_card (by
        calc 2 ^ n * (2 * 8 ^ t * (2 ^ m) ^ k)
            = (2 ^ n * (2 * 8 ^ t)) * (2 ^ m) ^ k := by ring
          _ < (3 * 9 ^ t) * (2 ^ m) ^ k := Nat.mul_lt_mul_of_pos_right hstrict hpow_pos)
    exact Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨v, _, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
  refine ⟨v, fun x hx => ?_⟩
  let xf : Fin n → Bool := fun i => x[i.1]'(hx.symm ▸ i.2)
  have hxf : List.ofFn xf = x := by
    apply List.ext_getElem (by simp [hx])
    intro i hi _
    simp [xf]
  have hv_not_bad : v ∉ BadSet xf := fun hvx =>
    hvU (Finset.mem_biUnion.mpr ⟨xf, Finset.mem_univ _, hvx⟩)
  have hwrong_le : (Finset.univ.filter fun i : Fin k => bad xf (v i) = true).card ≤ t := by
    have := (Finset.mem_filter.not.mp hv_not_bad)
    simp only [Finset.mem_univ, true_and, not_le] at this
    omega
  have hcard_filter (P : Bool → Bool) :
      (((List.ofFn v).map List.ofFn).filter (fun r => P (R (x, r)))).length =
        (Finset.univ.filter fun i : Fin k => P (R (x, List.ofFn (v i))) = true).card := by
    rw [← List.ofFn_comp']
    have hlen : ((List.ofFn (fun i : Fin k => List.ofFn (v i))).filter
        (fun r => P (R (x, r)))).length =
        (List.finRange k).countP (fun i => P (R (x, List.ofFn (v i)))) := by
      rw [List.ofFn_eq_map, List.filter_map, List.length_map, List.countP_eq_length_filter]
      rfl
    rw [hlen, List.countP_eq_length_filter]
    have hnd : (List.finRange k).Nodup := List.nodup_finRange k
    have htoFinset : ((List.finRange k).filter (fun i => P (R (x, List.ofFn (v i))))).toFinset =
        Finset.univ.filter fun i : Fin k => P (R (x, List.ofFn (v i))) = true := by
      ext i
      simp
    rw [← htoFinset, List.toFinset_card_of_nodup (hnd.filter _)]
  have hsum_yn : yesCount R x ((List.ofFn v).map List.ofFn) +
      noCount R x ((List.ofFn v).map List.ofFn) = k := by
    dsimp only [yesCount, noCount]
    rw [hcard_filter (fun b => b), hcard_filter (!·)]
    have heq : (Finset.univ.filter fun i : Fin k => (!R (x, List.ofFn (v i))) = true) =
        Finset.univ.filter fun i : Fin k => ¬ (R (x, List.ofFn (v i)) = true) := by
      ext i; simp
    rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  dsimp only [majorityList]
  cases hLx : L x with
  | true =>
      have hno : noCount R x ((List.ofFn v).map List.ofFn) =
          (Finset.univ.filter fun i : Fin k => bad xf (v i) = true).card := by
        dsimp only [noCount]
        rw [hcard_filter (!·)]
        congr 1
        ext i
        simp [bad, hxf, hLx]
      have hlt : noCount R x ((List.ofFn v).map List.ofFn) <
          yesCount R x ((List.ofFn v).map List.ofFn) := by
        omega
      exact decide_eq_true hlt
  | false =>
      have hyes : yesCount R x ((List.ofFn v).map List.ofFn) =
          (Finset.univ.filter fun i : Fin k => bad xf (v i) = true).card := by
        dsimp only [yesCount]
        rw [hcard_filter (fun b => b)]
        congr 1
        ext i
        simp [bad, hxf, hLx]
      have hnotlt : ¬ noCount R x ((List.ofFn v).map List.ofFn) <
          yesCount R x ((List.ofFn v).map List.ofFn) := by
        omega
      exact decide_eq_false hnotlt

/-! ### Polynomial-time majority-vote TM2 machine -/

section MajorityTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive HStk
  | inp | out | xCopy | xBuf | adv | rBuf | yes | no
  deriving DecidableEq

private instance : Fintype HStk where
  elems := ⟨↑[HStk.inp, .out, .xCopy, .xBuf, .adv, .rBuf, .yes, .no], by decide⟩
  complete k := by cases k <;> decide

private inductive HLab
  | readX | readAdv | revAdv
  | loop | readBit | readBlock
  | emitR | emitX | restoreX
  | readVerdict
  | cleanX | tallyYes | tallyNo | cleanYes | cleanNo
  deriving DecidableEq

private instance : Fintype HLab where
  elems := ⟨↑[HLab.readX, .readAdv, .revAdv, .loop, .readBit, .readBlock, .emitR, .emitX,
    .restoreX, .readVerdict, .cleanX, .tallyYes, .tallyNo, .cleanYes, .cleanNo], by decide⟩
  complete l := by cases l <;> decide

private abbrev MajK (M : FinTM2) := M.K ⊕ HStk

@[reducible] private def MajΓ (M : FinTM2) : MajK M → Type
  | .inl k => M.Γ k
  | .inr .inp => Verifier.G
  | .inr _ => Bool

private abbrev MajΛ (M : FinTM2) := M.Λ ⊕ HLab

private abbrev Majσ (M : FinTM2) := M.σ × Option Verifier.G

private def liftM (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (MajΓ M) (MajΛ M) (Majσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftM M q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftM M q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftM M q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftM M q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftM M q₁) (liftM M q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .readVerdict)

private def isFst (o : Option Verifier.G) : Bool :=
  match o with | some (.inl _) => true | _ => false

private def isSnd (o : Option Verifier.G) : Bool :=
  match o with | some (.inr (some _)) => true | _ => false

private def gBit (o : Option Verifier.G) : Bool :=
  match o with
  | some (.inl b) => b
  | some (.inr (some b)) => b
  | _ => false

private def majProg (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :
    MajΛ M → TM2.Stmt (MajΓ M) (MajΛ M) (Majσ M)
  | .inl l => liftM M (M.m l)
  | .inr .readX =>
      .pop (.inr .inp) (fun s o => (s.1, o)) <|
        .branch (fun s => isFst s.2)
          (.push (.inr .xCopy) (fun s => gBit s.2) (.goto fun _ => .inr .readX))
          (.goto fun _ => .inr .readAdv)
  | .inr .readAdv =>
      .pop (.inr .inp) (fun s o => (s.1, o)) <|
        .branch (fun s => isSnd s.2)
          (.push (.inr .rBuf) (fun s => gBit s.2) (.goto fun _ => .inr .readAdv))
          (.goto fun _ => .inr .revAdv)
  | .inr .revAdv =>
      .pop (.inr .rBuf) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.push (.inr .adv) (fun s => gBit s.2) (.goto fun _ => .inr .revAdv))
          (.goto fun _ => .inr .loop)
  | .inr .loop =>
      .pop (.inr .adv) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.branch (fun s => gBit s.2)
            (.goto fun _ => .inr .readBit)
            (.goto fun _ => .inr .emitR))
          (.goto fun _ => .inr .cleanX)
  | .inr .readBit =>
      .pop (.inr .adv) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.push (.inr .rBuf) (fun s => gBit s.2) (.goto fun _ => .inr .readBlock))
          (.goto fun _ => .inr .emitR)
  | .inr .readBlock =>
      .pop (.inr .adv) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2 && gBit s.2)
          (.goto fun _ => .inr .readBit)
          (.goto fun _ => .inr .emitR)
  | .inr .emitR =>
      .pop (.inr .rBuf) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.push (.inl M.k₀) (fun _ => eIn false) <|
            .push (.inl M.k₀) (fun s => eIn (gBit s.2)) <|
            .push (.inl M.k₀) (fun _ => eIn true) <|
            .goto fun _ => .inr .emitR)
          (.push (.inl M.k₀) (fun _ => eIn false) <|
            .goto fun _ => .inr .emitX)
  | .inr .emitX =>
      .pop (.inr .xCopy) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.push (.inr .xBuf) (fun s => gBit s.2) <|
            .push (.inl M.k₀) (fun _ => eIn false) <|
            .push (.inl M.k₀) (fun _ => eIn true) <|
            .push (.inl M.k₀) (fun s => eIn (gBit s.2)) <|
            .push (.inl M.k₀) (fun _ => eIn true) <|
            .push (.inl M.k₀) (fun _ => eIn true) <|
            .push (.inl M.k₀) (fun _ => eIn true) <|
            .goto fun _ => .inr .emitX)
          (.goto fun _ => .inr .restoreX)
  | .inr .restoreX =>
      .pop (.inr .xBuf) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.push (.inr .xCopy) (fun s => gBit s.2) (.goto fun _ => .inr .restoreX))
          (.load (fun s => (s.1, none)) (.goto fun _ => .inl M.main))
  | .inr .readVerdict =>
      .pop (.inl M.k₁) (fun s o => (s.1, o.map fun sym => Sum.inl (eOut sym))) <|
        .branch (fun s => isFst s.2 && gBit s.2)
          (.push (.inr .yes) (fun _ => true) (.goto fun _ => .inr .loop))
          (.push (.inr .no) (fun _ => true) (.goto fun _ => .inr .loop))
  | .inr .cleanX =>
      .pop (.inr .xCopy) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.goto fun _ => .inr .cleanX)
          (.goto fun _ => .inr .tallyYes)
  | .inr .tallyYes =>
      .pop (.inr .yes) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.goto fun _ => .inr .tallyNo)
          (.goto fun _ => .inr .cleanNo)
  | .inr .tallyNo =>
      .pop (.inr .no) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.goto fun _ => .inr .tallyYes)
          (.goto fun _ => .inr .cleanYes)
  | .inr .cleanYes =>
      .pop (.inr .yes) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.goto fun _ => .inr .cleanYes)
          (.push (.inr .out) (fun _ => true) (.load (fun s => (s.1, none)) .halt))
  | .inr .cleanNo =>
      .pop (.inr .no) (fun s o => (s.1, o.map Sum.inl)) <|
        .branch (fun s => isFst s.2)
          (.goto fun _ => .inr .cleanNo)
          (.push (.inr .out) (fun _ => false) (.load (fun s => (s.1, none)) .halt))

private noncomputable def majTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool) :
    FinTM2 where
  K := MajK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := MajΓ M
  Λ := MajΛ M
  main := .inr .readX
  σ := Majσ M
  initialState := (M.initialState, none)
  Γk₀Fin := (inferInstance : Fintype Verifier.G)
  m := majProg M eIn eOut

private def mkStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no : List Bool) :
    ∀ k : MajK M, List (MajΓ M k)
  | .inl k => S k
  | .inr .inp => inp
  | .inr .out => out
  | .inr .xCopy => xCopy
  | .inr .xBuf => xBuf
  | .inr .adv => adv
  | .inr .rBuf => rBuf
  | .inr .yes => yes
  | .inr .no => no

private theorem update_mkStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no : List Bool)
    (k : M.K) (l : List (M.Γ k)) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inl k) l =
      mkStk M (update S k l) inp out xCopy xBuf adv rBuf yes no := by
  funext k'
  rcases k' with k' | h
  · by_cases hk : k' = k
    · subst hk; simp [mkStk]
    · rw [update_of_ne (by simpa using hk)]; exact (update_of_ne hk _ _).symm
  · rw [update_of_ne (by simp)]; cases h <;> rfl

private theorem update_mkStk_inp (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no : List Bool)
    (l : List Verifier.G) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inr .inp) l =
      mkStk M S l out xCopy xBuf adv rBuf yes no := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_mkStk_out (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no l : List Bool) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inr .out) l =
      mkStk M S inp l xCopy xBuf adv rBuf yes no := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_mkStk_xCopy (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no l : List Bool) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inr .xCopy) l =
      mkStk M S inp out l xBuf adv rBuf yes no := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_mkStk_xBuf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no l : List Bool) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inr .xBuf) l =
      mkStk M S inp out xCopy l adv rBuf yes no := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_mkStk_adv (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no l : List Bool) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inr .adv) l =
      mkStk M S inp out xCopy xBuf l rBuf yes no := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_mkStk_rBuf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no l : List Bool) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inr .rBuf) l =
      mkStk M S inp out xCopy xBuf adv l yes no := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_mkStk_yes (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no l : List Bool) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inr .yes) l =
      mkStk M S inp out xCopy xBuf adv rBuf l no := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_mkStk_no (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no l : List Bool) :
    update (mkStk M S inp out xCopy xBuf adv rBuf yes no) (.inr .no) l =
      mkStk M S inp out xCopy xBuf adv rBuf yes l := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

/-! #### Subroutine simulation lemma -/

private def labM (M : FinTM2) : Option M.Λ → MajΛ M
  | some l => .inl l
  | none => .inr .readVerdict

private theorem stepAux_liftM (M : FinTM2) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) (o : Option Verifier.G)
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no : List Bool) :
    TM2.stepAux (liftM M q) (v, o) (mkStk M S inp out xCopy xBuf adv rBuf yes no) =
      ⟨some (labM M (TM2.stepAux q v S).l), ((TM2.stepAux q v S).var, o),
        mkStk M (TM2.stepAux q v S).stk inp out xCopy xBuf adv rBuf yes no⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [liftM, TM2.stepAux]
      rw [show mkStk M S inp out xCopy xBuf adv rBuf yes no (.inl k) = S k from rfl,
        update_mkStk_inl, ih]
  | peek k f q ih =>
      simp only [liftM, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [liftM, TM2.stepAux]
      rw [show mkStk M S inp out xCopy xBuf adv rBuf yes no (.inl k) = S k from rfl,
        update_mkStk_inl, ih]
  | load a q ih =>
      simp only [liftM, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [liftM, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [liftM, TM2.stepAux, labM]
  | halt => simp [liftM, TM2.stepAux, labM]

private def embM (M : FinTM2) (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no : List Bool)
    (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (MajΓ M) (MajΛ M) (Majσ M) :=
  ⟨some (labM M c.l), (c.var, none), mkStk M c.stk inp out xCopy xBuf adv rBuf yes no⟩

private theorem step_embM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no : List Bool)
    {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : TM2.step M.m c = some c') :
    TM2.step (majProg M eIn eOut) (embM M inp out xCopy xBuf adv rBuf yes no c) =
      some (embM M inp out xCopy xBuf adv rBuf yes no c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [embM, labM, TM2.step, majProg]
    rw [stepAux_liftM]
    rfl

private theorem run_embM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (inp : List Verifier.G) (out xCopy xBuf adv rBuf yes no : List Bool)
    {s : ℕ} {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : Run M.m s c c') :
    Run (majProg M eIn eOut) s (embM M inp out xCopy xBuf adv rBuf yes no c)
      (embM M inp out xCopy xBuf adv rBuf yes no c') :=
  TM2Composition.iter_sim (embM M inp out xCopy xBuf adv rBuf yes no)
    (fun _ _ hstep => step_embM M eIn eOut inp out xCopy xBuf adv rBuf yes no hstep) s c c' h

/-! #### Exact run lemmas for each host phase -/

section Runs

variable (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)

private abbrev MRun := Run (majProg M eIn eOut)

private theorem readX_run (x : List Bool) (rest : List Verifier.G)
    (S : ∀ k, List (M.Γ k)) (out xCopy xBuf adv rBuf yes no : List Bool)
    (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (x.length + 1)
      ⟨some (.inr .readX), (v, o),
        mkStk M S (x.map Sum.inl ++ .inr none :: rest) out xCopy xBuf adv rBuf yes no⟩
      ⟨some (.inr .readAdv), (v, some (.inr none)),
        mkStk M S rest out (x.reverse ++ xCopy) xBuf adv rBuf yes no⟩ := by
  induction x generalizing xCopy o with
  | nil =>
      exact Run.single (by
        simp [majProg, TM2.stepAux, mkStk, update_mkStk_inp, isFst])
  | cons c x ih =>
      have h := ih (c :: xCopy) (some (.inl c))
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_inp, update_mkStk_xCopy,
        isFst, gBit]

private theorem readAdv_run (w : List Bool) (S : ∀ k, List (M.Γ k))
    (out xCopy xBuf adv rBuf yes no : List Bool) (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (w.length + 1)
      ⟨some (.inr .readAdv), (v, o),
        mkStk M S (w.map fun b => .inr (some b)) out xCopy xBuf adv rBuf yes no⟩
      ⟨some (.inr .revAdv), (v, none),
        mkStk M S [] out xCopy xBuf adv (w.reverse ++ rBuf) yes no⟩ := by
  induction w generalizing rBuf o with
  | nil =>
      exact Run.single (by
        simp [majProg, TM2.stepAux, mkStk, update_mkStk_inp, isSnd])
  | cons c w ih =>
      have h := ih (c :: rBuf) (some (.inr (some c)))
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_inp, update_mkStk_rBuf,
        isSnd, gBit]

private theorem revAdv_run (rBuf : List Bool) (S : ∀ k, List (M.Γ k))
    (out xCopy xBuf adv yes no : List Bool) (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (rBuf.length + 1)
      ⟨some (.inr .revAdv), (v, o),
        mkStk M S [] out xCopy xBuf adv rBuf yes no⟩
      ⟨some (.inr .loop), (v, none),
        mkStk M S [] out xCopy xBuf (rBuf.reverse ++ adv) [] yes no⟩ := by
  induction rBuf generalizing adv o with
  | nil =>
      exact Run.single (by
        simp [majProg, TM2.stepAux, mkStk, update_mkStk_rBuf, isFst])
  | cons c rBuf ih =>
      have h := ih (c :: adv) (some (.inl c))
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_rBuf, update_mkStk_adv,
        isFst, gBit]

private theorem parseBlock_tail_run (adv : List Bool) (S : ∀ k, List (M.Γ k))
    (out xCopy xBuf rBuf yes no : List Bool) (v : M.σ) (o : Option Verifier.G) :
    ∃ s, s ≤ adv.length + 1 ∧ ∃ o',
      MRun M eIn eOut s
        ⟨some (.inr .readBlock), (v, o),
          mkStk M S [] out xCopy xBuf adv rBuf yes no⟩
        ⟨some (.inr .emitR), (v, o'),
          mkStk M S [] out xCopy xBuf (parseOneBlock adv).2 ((parseOneBlock adv).1.reverse ++ rBuf)
            yes no⟩ := by
  match adv with
  | [] =>
      refine ⟨1, by omega, none, Run.single ?_⟩
      simp [majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, parseOneBlock]
  | false :: rest =>
      refine ⟨1, by omega, some (.inl false), Run.single ?_⟩
      simp [majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, gBit, parseOneBlock]
  | true :: [] =>
      refine ⟨2, by simp, none, ?_⟩
      refine Run.head (d := ⟨some (.inr .readBit), (v, some (.inl true)),
        mkStk M S [] out xCopy xBuf [] rBuf yes no⟩) ?_ ?_
      · simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, gBit]
      · exact Run.single (by
          simp [majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, parseOneBlock])
  | true :: b :: rest =>
      obtain ⟨s, hs, o', hrun⟩ := parseBlock_tail_run rest S out xCopy xBuf (b :: rBuf) yes no
        v (some (.inl b))
      refine ⟨s + 2, by simp; omega, o', ?_⟩
      have h1 : TM2.step (majProg M eIn eOut)
          ⟨some (.inr .readBlock), (v, o),
            mkStk M S [] out xCopy xBuf (true :: b :: rest) rBuf yes no⟩ =
          some ⟨some (.inr .readBit), (v, some (.inl true)),
            mkStk M S [] out xCopy xBuf (b :: rest) rBuf yes no⟩ := by
        simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, gBit]
      have h2 : TM2.step (majProg M eIn eOut)
          ⟨some (.inr .readBit), (v, some (.inl true)),
            mkStk M S [] out xCopy xBuf (b :: rest) rBuf yes no⟩ =
          some ⟨some (.inr .readBlock), (v, some (.inl b)),
            mkStk M S [] out xCopy xBuf rest (b :: rBuf) yes no⟩ := by
        simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_adv, update_mkStk_rBuf,
          isFst, gBit]
      have hcomb := Run.head h1 (Run.head h2 hrun)
      simpa [parseOneBlock, List.reverse_cons, List.append_assoc] using hcomb

private theorem loop_parse_run (b : Bool) (rest : List Bool) (S : ∀ k, List (M.Γ k))
    (out xCopy xBuf yes no : List Bool) (v : M.σ) (o : Option Verifier.G) :
    ∃ s, s ≤ (b :: rest).length + 1 ∧ ∃ o',
      MRun M eIn eOut s
        ⟨some (.inr .loop), (v, o),
          mkStk M S [] out xCopy xBuf (b :: rest) [] yes no⟩
        ⟨some (.inr .emitR), (v, o'),
          mkStk M S [] out xCopy xBuf (parseOneBlock (b :: rest)).2
            (parseOneBlock (b :: rest)).1.reverse yes no⟩ := by
  cases b with
  | false =>
      refine ⟨1, by simp, some (.inl false), Run.single ?_⟩
      simp [majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, gBit, parseOneBlock]
  | true =>
      cases rest with
      | nil =>
          refine ⟨2, by simp, none, ?_⟩
          refine Run.head (d := ⟨some (.inr .readBit), (v, some (.inl true)),
            mkStk M S [] out xCopy xBuf [] [] yes no⟩) ?_ ?_
          · simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, gBit]
          · exact Run.single (by
              simp [majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, parseOneBlock])
      | cons c rest' =>
          obtain ⟨s, hs, o', hrun⟩ := parseBlock_tail_run M eIn eOut rest' S out xCopy xBuf [c]
            yes no v (some (.inl c))
          refine ⟨s + 2, by simp; omega, o', ?_⟩
          have h1 : TM2.step (majProg M eIn eOut)
              ⟨some (.inr .loop), (v, o),
                mkStk M S [] out xCopy xBuf (true :: c :: rest') [] yes no⟩ =
              some ⟨some (.inr .readBit), (v, some (.inl true)),
                mkStk M S [] out xCopy xBuf (c :: rest') [] yes no⟩ := by
            simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst, gBit]
          have h2 : TM2.step (majProg M eIn eOut)
              ⟨some (.inr .readBit), (v, some (.inl true)),
                mkStk M S [] out xCopy xBuf (c :: rest') [] yes no⟩ =
              some ⟨some (.inr .readBlock), (v, some (.inl c)),
                mkStk M S [] out xCopy xBuf rest' [c] yes no⟩ := by
            simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_adv, update_mkStk_rBuf,
              isFst, gBit]
          have hcomb := Run.head h1 (Run.head h2 hrun)
          simpa [parseOneBlock, List.reverse_cons, List.append_assoc] using hcomb

private theorem emitR_run (rBuf : List Bool) (acc : List (M.Γ M.k₀))
    (out xCopy xBuf adv yes no : List Bool) (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (rBuf.length + 1)
      ⟨some (.inr .emitR), (v, o),
        mkStk M (update (fun _ => []) M.k₀ acc) [] out xCopy xBuf adv rBuf yes no⟩
      ⟨some (.inr .emitX), (v, none),
        mkStk M (update (fun _ => []) M.k₀
            (eIn false :: (Converter.encSnd rBuf.reverse).map eIn ++ acc))
          [] out xCopy xBuf adv [] yes no⟩ := by
  induction rBuf generalizing acc o with
  | nil =>
      refine Run.single ?_
      simp [majProg, TM2.stepAux, mkStk, update_mkStk_rBuf, update_mkStk_inl, isFst,
        Converter.encSnd]
  | cons b rBuf ih =>
      have h := ih (eIn true :: eIn b :: eIn false :: acc) (some (.inl b))
      simp only [List.reverse_cons, Converter.encSnd, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_rBuf, update_mkStk_inl,
        isFst, gBit]

private theorem emitX_run (xCopy : List Bool) (acc : List (M.Γ M.k₀))
    (out xBuf adv yes no : List Bool) (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (xCopy.length + 1)
      ⟨some (.inr .emitX), (v, o),
        mkStk M (update (fun _ => []) M.k₀ acc) [] out xCopy xBuf adv [] yes no⟩
      ⟨some (.inr .restoreX), (v, none),
        mkStk M (update (fun _ => []) M.k₀ ((Converter.encFst xCopy.reverse).map eIn ++ acc))
          [] out [] (xCopy.reverse ++ xBuf) adv [] yes no⟩ := by
  induction xCopy generalizing acc xBuf o with
  | nil =>
      refine Run.single ?_
      simp [majProg, TM2.stepAux, mkStk, update_mkStk_xCopy, isFst, Converter.encFst]
  | cons b xCopy ih =>
      have h := ih
        (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc)
        (b :: xBuf) (some (.inl b))
      simp only [List.reverse_cons, Converter.encFst, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_xCopy, update_mkStk_xBuf,
        update_mkStk_inl, isFst, gBit]

private theorem restoreX_run (xBuf : List Bool) (S : ∀ k, List (M.Γ k))
    (out xCopy adv yes no : List Bool) (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (xBuf.length + 1)
      ⟨some (.inr .restoreX), (v, o),
        mkStk M S [] out xCopy xBuf adv [] yes no⟩
      ⟨some (.inl M.main), (v, none),
        mkStk M S [] out (xBuf.reverse ++ xCopy) [] adv [] yes no⟩ := by
  induction xBuf generalizing xCopy o with
  | nil =>
      refine Run.single ?_
      simp [majProg, TM2.stepAux, mkStk, update_mkStk_xBuf, isFst]
  | cons b xBuf ih =>
      have h := ih (b :: xCopy) (some (.inl b))
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_xBuf, update_mkStk_xCopy,
        isFst, gBit]

private theorem cleanX_run (xCopy : List Bool) (S : ∀ k, List (M.Γ k))
    (out yes no : List Bool) (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (xCopy.length + 1)
      ⟨some (.inr .cleanX), (v, o),
        mkStk M S [] out xCopy [] [] [] yes no⟩
      ⟨some (.inr .tallyYes), (v, none),
        mkStk M S [] out [] [] [] [] yes no⟩ := by
  induction xCopy generalizing o with
  | nil =>
      exact Run.single (by simp [majProg, TM2.stepAux, mkStk, update_mkStk_xCopy, isFst])
  | cons b xCopy ih =>
      refine Run.head ?_ (ih (some (.inl b)))
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_xCopy, isFst]

private theorem cleanYes_run (yes : List Bool) (S : ∀ k, List (M.Γ k))
    (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (yes.length + 1)
      ⟨some (.inr .cleanYes), (v, o),
        mkStk M S [] [] [] [] [] [] yes []⟩
      ⟨none, (v, none),
        mkStk M S [] [true] [] [] [] [] [] []⟩ := by
  induction yes generalizing o with
  | nil =>
      exact Run.single (by
        simp [majProg, TM2.stepAux, mkStk, update_mkStk_yes, update_mkStk_out, isFst])
  | cons b yes ih =>
      refine Run.head ?_ (ih (some (.inl b)))
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_yes, isFst]

private theorem cleanNo_run (no : List Bool) (S : ∀ k, List (M.Γ k))
    (v : M.σ) (o : Option Verifier.G) :
    MRun M eIn eOut (no.length + 1)
      ⟨some (.inr .cleanNo), (v, o),
        mkStk M S [] [] [] [] [] [] [] no⟩
      ⟨none, (v, none),
        mkStk M S [] [false] [] [] [] [] [] []⟩ := by
  induction no generalizing o with
  | nil =>
      exact Run.single (by
        simp [majProg, TM2.stepAux, mkStk, update_mkStk_no, update_mkStk_out, isFst])
  | cons b no ih =>
      refine Run.head ?_ (ih (some (.inl b)))
      simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_no, isFst]

private theorem tally_run (yes no : List Bool) (S : ∀ k, List (M.Γ k))
    (v : M.σ) (o : Option Verifier.G) :
    ∃ s, s ≤ yes.length + no.length + 2 ∧
      MRun M eIn eOut s
        ⟨some (.inr .tallyYes), (v, o),
          mkStk M S [] [] [] [] [] [] yes no⟩
        ⟨none, (v, none),
          mkStk M S [] [decide (no.length < yes.length)] [] [] [] [] [] []⟩ := by
  induction yes generalizing no o with
  | nil =>
      refine ⟨no.length + 2, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .cleanNo), (v, none),
        mkStk M S [] [] [] [] [] [] [] no⟩) ?_ ?_
      · simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_yes, isFst]
      · simpa using cleanNo_run M eIn eOut no S v none
  | cons y yes ih =>
      cases no with
      | nil =>
          refine ⟨yes.length + 3, by simp, ?_⟩
          refine Run.head (d := ⟨some (.inr .tallyNo), (v, some (.inl y)),
            mkStk M S [] [] [] [] [] [] yes []⟩) ?_ ?_
          · simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_yes, isFst]
          · refine Run.head (d := ⟨some (.inr .cleanYes), (v, none),
              mkStk M S [] [] [] [] [] [] yes []⟩) ?_ ?_
            · simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_no, isFst]
            · simpa using cleanYes_run M eIn eOut yes S v none
      | cons b no =>
          obtain ⟨s, hs, hrun⟩ := ih no (some (.inl b))
          refine ⟨s + 2, by simp; omega, ?_⟩
          refine Run.head (d := ⟨some (.inr .tallyNo), (v, some (.inl y)),
            mkStk M S [] [] [] [] [] [] yes (b :: no)⟩) ?_ ?_
          · simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_yes, isFst]
          · refine Run.head (d := ⟨some (.inr .tallyYes), (v, some (.inl b)),
              mkStk M S [] [] [] [] [] [] yes no⟩) ?_ ?_
            · simp [TM2.step, majProg, TM2.stepAux, mkStk, update_mkStk_no, isFst]
            · simpa using hrun

end Runs

/-! #### Loop induction and polynomial-time witness -/

private theorem loop_run {R : List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (x : List Bool) :
    ∀ (adv yes no : List Bool) (o : Option Verifier.G),
      ∃ s, s ≤ adv.length * (2 * adv.length + 2 * x.length + 6 +
            hR.time.eval (6 * x.length + 3 * adv.length + 1)) + 1 ∧
        ∃ yes' no' o',
          yes'.length = yes.length + yesCount R x (parseBlocks adv) ∧
          no'.length = no.length + noCount R x (parseBlocks adv) ∧
          MRun hR.tm hR.inputAlphabet.symm hR.outputAlphabet s
            ⟨some (.inr .loop), (hR.tm.initialState, o),
              mkStk hR.tm (fun _ => []) [] [] x.reverse [] adv [] yes no⟩
            ⟨some (.inr .cleanX), (hR.tm.initialState, o'),
              mkStk hR.tm (fun _ => []) [] [] x.reverse [] [] [] yes' no'⟩ := by
  intro adv
  induction hlen : adv.length using Nat.strong_induction_on generalizing adv with
  | ind k ih =>
      intro yes no o
      cases adv with
      | nil =>
          refine ⟨1, by simp, yes, no, none, by simp [parseBlocks, yesCount],
            by simp [parseBlocks, noCount], Run.single ?_⟩
          simp [majProg, TM2.stepAux, mkStk, update_mkStk_adv, isFst]
      | cons b rest =>
          set p := parseOneBlock (b :: rest)
          have hlt : p.2.length < k := hlen ▸ parseOneBlock_snd_length_lt b rest
          have hr_le : p.1.length ≤ (b :: rest).length := parseOneBlock_fst_length_le (b :: rest)
          -- Step 1: parse one block `p.1`
          obtain ⟨s₁, hs₁, o₁, hrun₁⟩ := loop_parse_run hR.tm hR.inputAlphabet.symm
            hR.outputAlphabet b rest (fun _ => []) [] x.reverse [] yes no hR.tm.initialState o
          -- Step 2: emit `encSnd p.1` and separator `false`
          have hrun₂ := emitR_run hR.tm hR.inputAlphabet.symm hR.outputAlphabet
            p.1.reverse [] [] x.reverse [] p.2 yes no hR.tm.initialState o₁
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrun₂
          have hupd_nil : (update (fun k : hR.tm.K => ([] : List (hR.tm.Γ k))) hR.tm.k₀ []) =
              fun _ => [] := by
            funext k; by_cases hk : k = hR.tm.k₀ <;> simp [hk]
          rw [hupd_nil] at hrun₂
          -- Step 3: emit `encFst x` onto `M.k₀`
          have hrun₃ := emitX_run hR.tm hR.inputAlphabet.symm hR.outputAlphabet
            x.reverse (hR.inputAlphabet.symm false ::
              (Converter.encSnd p.1).map hR.inputAlphabet.symm)
            [] [] p.2 yes no hR.tm.initialState none
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrun₃
          -- Step 4: restore `xCopy`
          have hrun₄ := restoreX_run hR.tm hR.inputAlphabet.symm hR.outputAlphabet
            x (update (fun _ => []) hR.tm.k₀
              ((Converter.encFst x).map hR.inputAlphabet.symm ++
                hR.inputAlphabet.symm false :: (Converter.encSnd p.1).map hR.inputAlphabet.symm))
            [] [] p.2 yes no hR.tm.initialState none
          simp only [List.append_nil] at hrun₄
          -- Step 5: run subroutine `hR.tm` on `(x, p.1)`
          obtain ⟨⟨sM, hMeval⟩, hsM⟩ := hR.outputsFun (x, p.1)
          have hpair_enc : (Converter.encFst x).map hR.inputAlphabet.symm ++
              hR.inputAlphabet.symm false :: (Converter.encSnd p.1).map hR.inputAlphabet.symm =
              ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, p.1)).map
                hR.inputAlphabet.symm := by
            rw [Converter.bitEncode_pair_eq, List.map_append, List.map_cons]
          have hMrun : Run hR.tm.m sM
              (initList hR.tm
                (((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, p.1)).map
                  hR.inputAlphabet.symm))
              (haltList hR.tm [hR.outputAlphabet.symm (R (x, p.1))]) := by
            exact hMeval
          have hstk_init :
              update (fun k : hR.tm.K => ([] : List (hR.tm.Γ k))) hR.tm.k₀
                (((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, p.1)).map
                  hR.inputAlphabet.symm) =
              (initList hR.tm
                (((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, p.1)).map
                  hR.inputAlphabet.symm)).stk :=
            TM2Composition.update_nil_eq_initList hR.tm _
          have hrun₅ := run_embM hR.tm hR.inputAlphabet.symm hR.outputAlphabet
            [] [] x.reverse [] p.2 [] yes no hMrun
          rw [hpair_enc, hstk_init] at hrun₃ hrun₄
          -- Step 6: read verdict and push onto `yes` or `no`
          let yes₁ := if R (x, p.1) then true :: yes else yes
          let no₁ := if R (x, p.1) then no else true :: no
          have hhalt_upd : update (haltList hR.tm [hR.outputAlphabet.symm (R (x, p.1))]).stk
              hR.tm.k₁ [] = fun _ => [] :=
            TM2Composition.update_haltList_stk hR.tm _
          have hrun₆ : MRun hR.tm hR.inputAlphabet.symm hR.outputAlphabet 1
              (embM hR.tm [] [] x.reverse [] p.2 [] yes no
                (haltList hR.tm [hR.outputAlphabet.symm (R (x, p.1))]))
              ⟨some (.inr .loop), (hR.tm.initialState, some (.inl (R (x, p.1)))),
                mkStk hR.tm (fun _ => []) [] [] x.reverse [] p.2 [] yes₁ no₁⟩ := by
            have hstk_k1 :
                (haltList hR.tm [hR.outputAlphabet.symm (R (x, p.1))]).stk hR.tm.k₁ =
                  [hR.outputAlphabet.symm (R (x, p.1))] :=
              TM2Composition.haltList_stk_self hR.tm _
            change MRun hR.tm hR.inputAlphabet.symm hR.outputAlphabet 1
              ⟨some (.inr .readVerdict), (hR.tm.initialState, none),
                mkStk hR.tm (haltList hR.tm [hR.outputAlphabet.symm (R (x, p.1))]).stk
                  [] [] x.reverse [] p.2 [] yes no⟩ _
            refine Run.single ?_
            cases hval : R (x, p.1) <;>
              simp only [hval] at hstk_k1 hhalt_upd <;>
              simp [majProg, TM2.stepAux, mkStk, hstk_k1, hval,
                update_mkStk_inl, update_mkStk_yes, update_mkStk_no, hhalt_upd,
                isFst, gBit, yes₁, no₁]
          -- Step 7: recursive call on `p.2`
          obtain ⟨s₂, hs₂, yes', no', o', hyes', hno', hrun₇⟩ :=
            ih p.2.length hlt p.2 rfl yes₁ no₁ (some (.inl (R (x, p.1))))
          have hround := ((((hrun₁.trans hrun₂).trans hrun₃).trans hrun₄).trans
            hrun₅).trans (hrun₆.trans hrun₇)
          have hlen_enc :
              ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, p.1)).length =
                6 * x.length + 3 * p.1.length + 1 := by
            rw [Converter.bitEncode_pair_eq]
            simp only [Converter.encFst, Converter.encSnd, List.length_append, List.length_cons,
              List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
              List.length_nil]
            omega
          have hsM_bd : sM ≤ hR.time.eval (6 * x.length + 3 * (b :: rest).length + 1) := by
            change sM ≤ hR.time.eval _ at hsM
            rw [hlen_enc] at hsM
            exact hsM.trans (TM2Composition.eval_mono hR.time (by omega))
          have hs₂_mono :
              hR.time.eval (6 * x.length + 3 * p.2.length + 1) ≤
                hR.time.eval (6 * x.length + 3 * (b :: rest).length + 1) :=
            TM2Composition.eval_mono hR.time (by omega)
          have hrest_le : p.2.length + 1 ≤ (b :: rest).length := by omega
          refine ⟨_, ?_, yes', no', o', ?_, ?_, hround⟩
          · rw [← hlen]
            set T := 2 * (b :: rest).length + 2 * x.length + 6 +
                hR.time.eval (6 * x.length + 3 * (b :: rest).length + 1)
            have hT₂ : 2 * p.2.length + 2 * x.length + 6 +
                hR.time.eval (6 * x.length + 3 * p.2.length + 1) ≤ T := by omega
            have hs₂' : s₂ ≤ p.2.length * T + 1 :=
              hs₂.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT₂) 1)
            have hmul_le : (p.2.length + 1) * T ≤ (b :: rest).length * T :=
              Nat.mul_le_mul_right T hrest_le
            have hstep_le :
                s₁ + (p.1.length + 1) + (x.length + 1) + (x.length + 1) + sM + 1 ≤ T := by
              omega
            calc s₁ + (p.1.length + 1) + (x.length + 1) + (x.length + 1) + sM + (1 + s₂)
                = (s₁ + (p.1.length + 1) + (x.length + 1) + (x.length + 1) + sM + 1) + s₂ := by
                    omega
              _ ≤ T + (p.2.length * T + 1) := Nat.add_le_add hstep_le hs₂'
              _ = (p.2.length + 1) * T + 1 := by ring
              _ ≤ (b :: rest).length * T + 1 := Nat.add_le_add_right hmul_le 1
          · rw [hyes', parseBlocks]
            cases hval : R (x, p.1) <;> simp [yes₁, yesCount, hval, p]
            omega
          · rw [hno', parseBlocks]
            cases hval : R (x, p.1) <;> simp [no₁, noCount, hval, p]
            omega

private theorem majTM_full_run {R : List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (x adv : List Bool) :
    ∃ s, s ≤ (Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 6 +
        hR.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 1)) +
        Polynomial.C 6 * Polynomial.X + Polynomial.C 8).eval (Verifier.pairEncode (x, adv)).length ∧
      MRun hR.tm hR.inputAlphabet.symm hR.outputAlphabet s
        (initList (majTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet)
          (Verifier.pairEncode (x, adv)))
        (haltList (majTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet)
          [majorityVerifier R (x, adv)]) := by
  set M := hR.tm
  set eIn := hR.inputAlphabet.symm
  set eOut := hR.outputAlphabet
  have h₁ := readX_run M eIn eOut x (adv.map fun b => .inr (some b)) (fun _ => [])
    [] [] [] [] [] [] [] M.initialState none
  simp only [List.append_nil] at h₁
  have h₂ := readAdv_run M eIn eOut adv (fun _ => [])
    [] x.reverse [] [] [] [] [] M.initialState (some (.inr none))
  simp only [List.append_nil] at h₂
  have h₃ := revAdv_run M eIn eOut adv.reverse (fun _ => [])
    [] x.reverse [] [] [] [] M.initialState none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₃
  obtain ⟨sLoop, hsLoop, yes', no', o', hyes', hno', h₄⟩ := loop_run hR x adv [] [] none
  simp only [List.length_nil, Nat.zero_add] at hyes' hno'
  have h₅ := cleanX_run M eIn eOut x.reverse (fun _ => []) [] yes' no' M.initialState o'
  simp only [List.length_reverse] at h₅
  obtain ⟨sTally, hsTally, h₆⟩ := tally_run M eIn eOut yes' no' (fun _ => []) M.initialState none
  have hfull := ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆
  have hinit : initList (majTM M eIn eOut) (Verifier.pairEncode (x, adv)) =
      ⟨some (.inr .readX), (M.initialState, none),
        mkStk M (fun _ => []) (x.map Sum.inl ++ .inr none :: adv.map fun b => .inr (some b))
          [] [] [] [] [] [] []⟩ := by
    unfold initList
    congr 1
    funext k
    rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  have hhalt : haltList (majTM M eIn eOut) [majorityVerifier R (x, adv)] =
      ⟨none, (M.initialState, none),
        mkStk M (fun _ => []) [] [decide (no'.length < yes'.length)] [] [] [] [] [] []⟩ := by
    have hmv : majorityVerifier R (x, adv) = decide (no'.length < yes'.length) := by
      simp [majorityVerifier, majorityList, hyes', hno']
    rw [hmv]
    unfold haltList
    congr 1
    funext k
    rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  have hyn_le : yes'.length + no'.length ≤ adv.length := by
    rw [hyes', hno']
    have hlen_pb : ∀ s : List Bool, (parseBlocks s).length ≤ s.length := by
      intro s
      induction hs : s.length using Nat.strong_induction_on generalizing s with
      | ind k ih =>
          cases s with
          | nil => simp [parseBlocks]
          | cons b rest =>
              have hlt := parseOneBlock_snd_length_lt b rest
              have hrec := ih (parseOneBlock (b :: rest)).2.length (hs ▸ hlt) _ rfl
              rw [parseBlocks]
              simp only [List.length_cons]
              omega
    have hsum_pb : ∀ rs : List (List Bool), yesCount R x rs + noCount R x rs = rs.length := by
      intro rs
      dsimp only [yesCount, noCount]
      induction rs with
      | nil => simp
      | cons r rs ih =>
          cases h : R (x, r) <;> simp [h] <;> omega
    have h1 := hlen_pb adv
    have h2 := hsum_pb (parseBlocks adv)
    omega
  refine ⟨x.length + 1 + (adv.length + 1) + (adv.length + 1) + sLoop + (x.length + 1) + sTally,
    ?_, ?_⟩
  · set N := (Verifier.pairEncode (x, adv)).length
    have hN : N = x.length + adv.length + 1 := by
      simp [N, Verifier.pairEncode]
      omega
    have hmono : hR.time.eval (6 * x.length + 3 * adv.length + 1) ≤
        hR.time.eval (6 * N + 1) :=
      TM2Composition.eval_mono hR.time (by omega)
    have hbody : 2 * adv.length + 2 * x.length + 6 +
          hR.time.eval (6 * x.length + 3 * adv.length + 1) ≤
        4 * N + 6 + hR.time.eval (6 * N + 1) := by omega
    have hmul : adv.length * (2 * adv.length + 2 * x.length + 6 +
          hR.time.eval (6 * x.length + 3 * adv.length + 1)) ≤
        N * (4 * N + 6 + hR.time.eval (6 * N + 1)) :=
      Nat.mul_le_mul (by omega) hbody
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
    omega
  · rw [hinit, hhalt]
    exact hfull

private noncomputable def majorityPairComputable {R : List Bool × List Bool → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R) :
    TM2ComputableInPolyTime Verifier.pairEncode
      (BitstringEncoding.toEncoding (α := Bool)).encode (majorityVerifier R) where
  tm := majTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet
  inputAlphabet := Equiv.refl Verifier.G
  outputAlphabet := Equiv.refl Bool
  time :=
    Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 6 +
      hR.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 1)) +
    Polynomial.C 6 * Polynomial.X + Polynomial.C 8
  outputsFun q := by
    have hex := majTM_full_run hR q.1 q.2
    refine ⟨⟨hex.choose, ?_⟩, hex.choose_spec.1⟩
    change Run (majProg hR.tm hR.inputAlphabet.symm hR.outputAlphabet) hex.choose
      (initList (majTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet)
        ((Verifier.pairEncode q).map id))
      (haltList (majTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet)
        ([majorityVerifier R q].map id))
    erw [List.map_id, List.map_id]
    exact hex.choose_spec.2

private theorem isPolyTime_majorityVerifier {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) : IsPolyTime (majorityVerifier R) := by
  obtain ⟨hRc⟩ := hR
  exact tm2ComputableInPolyTime_comp Converter.computable (majorityPairComputable hRc)

end MajorityTM

/-! ### Adleman's theorem -/

/-- **Adleman's theorem: BPP is contained in P/poly.** Every decision problem in BPP lies in
P/poly.

Source: L. Adleman, "Two theorems on
random polynomial time", Proceedings of the Nineteenth Annual Symposium on Foundations of
Computer Science (FOCS 1978), 75-83. -/
public theorem adleman :
    BPP ⊆ PPoly := by
  intro L hL
  obtain ⟨p, R, hR, hBPP⟩ := hL
  have hex : ∀ n : ℕ, ∃ v : Fin (12 * n + 1) → Fin (p.eval n) → Bool,
      ∀ x : List Bool, x.length = n →
        majorityList R x ((List.ofFn v).map List.ofFn) = L x :=
    exists_good_coins hBPP
  choose v hv using hex
  let advPoly : Polynomial ℕ :=
    (Polynomial.C 12 * Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 2 * p + Polynomial.C 1)
  let advice : ℕ → List Bool := fun n =>
    ((((List.ofFn (v n)).map List.ofFn).map delimit).flatten)
  refine ⟨advPoly, advice, ?_, majorityVerifier R, isPolyTime_majorityVerifier hR, ?_⟩
  · intro n
    have hlen := length_flatten_delimit ((List.ofFn (v n)).map List.ofFn) (p.eval n) (by
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨f, _, rfl⟩ := hr
      exact List.length_ofFn)
    simp only [advice, hlen, List.length_map, List.length_ofFn, advPoly,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact le_rfl
  · intro x
    have hparse : parseBlocks (advice x.length) = (List.ofFn (v x.length)).map List.ofFn :=
      parseBlocks_flatten_delimit _
    simp only [majorityVerifier, hparse, hv x.length x rfl]

end MetaMathlibExt.Complexity.KeyTheorems.Adleman
