/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestColumn
public import MathlibExt.Data.Nat.LaneStrided
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum

/-!
# Checking a packed root tensor against the terms

The root tensor of the BB3 design is the lower bound, rounded at scale `2⁻⁹²`, of the normalized
Bernstein coefficients of `E(r, ξ, B) = Σ_{(m,x,p)} S_m(r) ξˣ p(B)` (`S_m(r) = 1 + r + ⋯ + rᵐ`) in
degrees `(42, 44, 86)`, biased by `2⁵⁰`, in lanes of 66 bits: slice `ξ = x'` holds the
`43 × 87` lanes `i + 43 b`. This file states what those lanes must be and gives a check that the
kernel can run on one slice:

* `bernE ts x' i b` is the unnormalized Bernstein coefficient of index `(i, x', b)`:
  `Σ_{l ≤ i} Σ_{l' ≤ b} C(42−l, i−l) C(86−l', b−l') Σ_{(m,x,p)}
  [x ≤ x'] [l ≤ m] C(44−x, x'−x) p_{l'}`.
* `sliceCheck ts S x'` computes, in lanes of 340 bits, the two signed parts of `bernE ts x'` by
  packed Horner steps (`Nat.hornerP`), unnormalizes the lanes of `S` by packed multiplications
  (`Nat.unAxP`), and compares every lane at once (`Nat.le_of_lanes_check`).
* **`sliceCheck_sound`**: if `termsOK ts` and `sliceCheck ts S x'` hold, then every lane of `S` is
  `⌊bernE ts x' i b / (C(42,i) C(44,x') C(86,b) 2⁹²)⌋ + 2⁵⁰`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Scalar.Dep.Root

open Nat Finset

/-! ## The specification -/

/-- The monomial coefficient of `r^k B^{b₀}` in the terms with `x ≤ x'`, weighted by
`C(44−x, x'−x)` (the change to the Bernstein basis along `ξ`). -/
def monoE (ts : List Term) (x' k b₀ : ℕ) : ℤ :=
  (ts.map fun t => if t.2.1 ≤ x' ∧ k ≤ t.1 then
    ((44 - t.2.1).choose (x' - t.2.1) : ℤ) * coef t.2.2 b₀ else 0).sum

/-- The unnormalized Bernstein coefficient of index `(i, x', b)` in degrees `(42, 44, 86)`. -/
def bernE (ts : List Term) (x' i b : ℕ) : ℤ :=
  ∑ l ∈ range (i + 1), ∑ l' ∈ range (b + 1),
    ((42 - l).choose (i - l) : ℤ) * ((86 - l').choose (b - l') : ℤ) * monoE ts x' l l'

/-! ## The check of one slice -/

/-- Lane width of the exact computation. -/
def W : ℕ := 340

/-- Lanes in a slice: `43 × 87`. -/
def SL : ℕ := 3741

/-- The mask of index `0` along `r` (lanes `ℓ ≡ 0 mod 43`). -/
def mR : ℕ := Nat.rep (2 ^ W - 1) (W * 43) 87

/-- The mask of index `0` along `B` (the first `43` lanes). -/
def mB : ℕ := Nat.rep (2 ^ W - 1) W 43

/-- `1` in every lane. -/
def ones : ℕ := Nat.rep 1 W SL

/-- `2^(W−1)` in every lane. -/
def Hm : ℕ := Nat.rep (2 ^ (W - 1)) W SL

/-- The entries of `l`, each multiplied by `rr`, in lanes of `43 W` bits. -/
def packL (rr : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a * rr + 2 ^ (W * 43) * packL rr l

/-- One term in slice `x'`: `C(44−x, x'−x) S_m(r) p(B)` in its monomial lanes `k + 43 b₀`, one
signed part (`sg = Int.toNat` or `sg c = (-c).toNat`). -/
def termP (x' : ℕ) (sg : ℤ → ℕ) (t : Term) : ℕ :=
  if t.2.1 ≤ x' then
    bin (44 - t.2.1) (x' - t.2.1) * packL (Nat.rep 1 W (t.1 + 1)) (t.2.2.map sg)
  else 0

/-- One signed part of slice `x'` of the monomial tensor, after the change along `ξ`. -/
def sliceMs (x' : ℕ) (sg : ℤ → ℕ) : List Term → ℕ
  | [] => 0
  | t :: ts => termP x' sg t + sliceMs x' sg ts

/-- The change to Bernstein coefficients along `r` (degree 42), then along `B` (degree 86). -/
def convS (T : ℕ) : ℕ := Nat.hornerP W 43 mB (Nat.hornerP W 1 mR T 42) 86

/-- Every lane `i + 43 b` multiplied by `C(42, i) C(86, b)`. -/
def unS (T : ℕ) : ℕ :=
  Nat.unAxP W 43 mB ((List.range 87).map (bin 86))
    (Nat.unAxP W 1 mR ((List.range 43).map (bin 42)) T 43) 87

/-- The terms fit: at most 256 terms, `m ≤ 42`, `x ≤ 44`, at most 87 coefficients, each of
absolute value below `2^150`. -/
def termsOK (ts : List Term) : Bool :=
  decide (ts.length ≤ 256) && ts.all fun t => decide (t.1 ≤ 42) && decide (t.2.1 ≤ 44) &&
    decide (t.2.2.length ≤ 87) && t.2.2.all fun c => decide (c.natAbs < 2 ^ 150)

/-- **The check of slice `x'`.** `S` holds its 3741 lanes of 66 bits. With
`D = C(44,x') C(42,i) C(86,b)` and `A± = ` the two signed parts of `bernE`, every lane must satisfy
`A⁻ + D·S·2⁹² ≤ A⁺ + D·2⁵⁰·2⁹² < A⁻ + D·(S+1)·2⁹²`. -/
def sliceCheck (ts : List Term) (S x' : ℕ) : Bool :=
  let Den := bin 44 x' * unS ones
  let RW := Nat.spread 66 W 20 SL S
  let Y1 := convS (sliceMs x' Int.toNat ts) + ((2 ^ 50 * Den) <<< 92)
  let Y2 := convS (sliceMs x' (fun c => (-c).toNat) ts) + ((bin 44 x' * unS RW) <<< 92)
  let Y3 := Y2 + (Den <<< 92)
  decide (S < 2 ^ (66 * SL)) && (Y1 + Hm - Y2) &&& Hm == Hm && (Y3 + Hm - Y1 - ones) &&& Hm == Hm

/-! ## Masks -/

theorem W_pos : 0 < W := by decide

theorem mR_eq : mR = lanePack W (1 * (42 + 1) * 87)
    (fun ℓ => if axIdx 1 42 ℓ = 0 then 2 ^ W - 1 else 0) := by
  have h1 : 2 ^ W - 1 = lanePack W 43 (fun r => if r = 0 then 2 ^ W - 1 else 0) := by
    rw [lanePack_of_zero (L := 1) (by norm_num) (fun i h _ => by simp [show i ≠ 0 by omega])]
    simp [lanePack]
  rw [mR, rep_eq _ (by unfold W; norm_num)]
  rw [show (fun _ : ℕ => 2 ^ W - 1) =
      fun _ => lanePack W 43 (fun r => if r = 0 then 2 ^ W - 1 else 0) from funext fun _ => h1,
    lanePack_regroup W 43 (by norm_num)]
  exact lanePack_congr fun ℓ _ => by simp [axIdx]

theorem mB_eq : mB = lanePack W (43 * (86 + 1) * 1)
    (fun ℓ => if axIdx 43 86 ℓ = 0 then 2 ^ W - 1 else 0) := by
  rw [mB, rep_eq _ W_pos, lanePack_of_zero (L := 43) (M := 43 * (86 + 1) * 1) (by norm_num)]
  · refine lanePack_congr fun ℓ hℓ => ?_
    simp [axIdx, Nat.div_eq_of_lt hℓ]
  · intro ℓ h1 h2
    have : ¬ ℓ / 43 % 87 = 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [axIdx, this]

/-! ## Lanes of the monomial slice -/

theorem SL_val : SL = 3741 := rfl

/-- One signed part of lane `(k, b₀)` of the monomial slice. -/
def monoP (ts : List Term) (x' : ℕ) (sg : ℤ → ℕ) (k b₀ : ℕ) : ℕ :=
  (ts.map fun t => if t.2.1 ≤ x' ∧ k ≤ t.1 then
    (44 - t.2.1).choose (x' - t.2.1) * sg (coef t.2.2 b₀) else 0).sum

theorem termsOK_spec {ts : List Term} (h : termsOK ts = true) :
    ts.length ≤ 256 ∧ ∀ t ∈ ts, t.1 ≤ 42 ∧ t.2.1 ≤ 44 ∧ t.2.2.length ≤ 87 ∧
      ∀ c ∈ t.2.2, c.natAbs < 2 ^ 150 := by
  unfold termsOK at h
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at h
  refine ⟨h.1, fun t ht => ?_⟩
  have := h.2 t ht
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem packL_eq (rr : ℕ) :
    ∀ l : List ℕ, packL rr l = lanePack (W * 43) l.length (fun b => l.getD b 0 * rr)
  | [] => by simp [packL, lanePack]
  | a :: l => by
    rw [packL, packL_eq rr l, List.length_cons,
      show l.length + 1 = 1 + l.length from Nat.add_comm _ _,
      lanePack_add_len, Nat.mul_one]
    congr 1
    · simp [lanePack]
    · congr 1
      exact lanePack_congr fun i _ => by simp [Nat.add_comm 1 i]

theorem rep_one_eq {m : ℕ} (hm : m ≤ 42) :
    Nat.rep 1 W (m + 1) = lanePack W 43 (fun k => if k ≤ m then 1 else 0) := by
  rw [rep_eq _ W_pos, lanePack_of_zero (f := fun k => if k ≤ m then 1 else 0) (L := m + 1)
    (by omega) (fun k h _ => by simp; omega)]
  exact lanePack_congr fun k hk => by simp; omega

theorem getD_map_sg (sg : ℤ → ℕ) (h0 : sg 0 = 0) (l : List ℤ) (b : ℕ) :
    (l.map sg).getD b 0 = sg (coef l b) := by
  unfold coef
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[b]? <;> simp [h0]

theorem termP_eq (x' : ℕ) (sg : ℤ → ℕ) (h0 : sg 0 = 0) (t : Term) (hm : t.1 ≤ 42)
    (hl : t.2.2.length ≤ 87) :
    termP x' sg t = lanePack W SL (fun ℓ => if t.2.1 ≤ x' ∧ ℓ % 43 ≤ t.1 then
      (44 - t.2.1).choose (x' - t.2.1) * sg (coef t.2.2 (ℓ / 43)) else 0) := by
  unfold termP
  split_ifs with hx
  · rw [packL_eq, rep_one_eq hm, bin_choose]
    simp only [lanePack_mul]
    rw [lanePack_regroup W 43 (by norm_num), SL_val]
    symm
    rw [lanePack_of_zero (L := 43 * (t.2.2.map sg).length) (M := 3741) (by simp; omega)]
    · refine lanePack_congr fun ℓ _ => ?_
      simp only [getD_map_sg sg h0, hx, true_and]
      split_ifs <;> simp
    · intro ℓ h1 _
      have : coef t.2.2 (ℓ / 43) = 0 := by
        unfold coef
        rw [List.getD_eq_default]
        simp only [List.length_map] at h1
        omega
      simp [this, h0]
  · simp [hx, lanePack]

theorem sliceMs_eq (x' : ℕ) (sg : ℤ → ℕ) (h0 : sg 0 = 0) :
    ∀ ts : List Term, (∀ t ∈ ts, t.1 ≤ 42 ∧ t.2.2.length ≤ 87) →
      sliceMs x' sg ts = lanePack W SL (fun ℓ => monoP ts x' sg (ℓ % 43) (ℓ / 43))
  | [], _ => by simp [sliceMs, monoP, lanePack]
  | t :: ts, h => by
    rw [sliceMs, termP_eq x' sg h0 t (h t (by simp)).1 (h t (by simp)).2,
      sliceMs_eq x' sg h0 ts (fun u hu => h u (by simp [hu])), lanePack_add]
    exact lanePack_congr fun ℓ _ => by simp [monoP]

theorem natAbs_coef_lt {l : List ℤ} (hl : ∀ c ∈ l, c.natAbs < 2 ^ 150) (b : ℕ) :
    (coef l b).natAbs < 2 ^ 150 := by
  unfold coef
  rw [List.getD_eq_getElem?_getD]
  cases h : l[b]? with
  | none => simp
  | some c => simpa using hl c (List.mem_of_getElem? h)

theorem monoP_lt {ts : List Term} (hts : termsOK ts = true) (x' : ℕ) {sg : ℤ → ℕ}
    (hsg : ∀ c, sg c ≤ c.natAbs) (k b₀ : ℕ) : monoP ts x' sg k b₀ < 2 ^ 202 := by
  obtain ⟨hlen, hall⟩ := termsOK_spec hts
  have hX : ∀ y ∈ ts.map (fun t => if t.2.1 ≤ x' ∧ k ≤ t.1 then
      (44 - t.2.1).choose (x' - t.2.1) * sg (coef t.2.2 b₀) else 0),
      y ≤ 2 ^ 44 * (2 ^ 150 - 1) := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    split_ifs
    · have h1 : (44 - t.2.1).choose (x' - t.2.1) ≤ 2 ^ 44 :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : sg (coef t.2.2 b₀) ≤ 2 ^ 150 - 1 := by
        have := natAbs_coef_lt (hall t ht).2.2.2 b₀
        have := hsg (coef t.2.2 b₀)
        omega
      exact Nat.mul_le_mul h1 h2
    · exact Nat.zero_le _
  have := List.sum_le_length_nsmul _ _ hX
  rw [List.length_map, smul_eq_mul] at this
  unfold monoP
  calc _ ≤ ts.length * (2 ^ 44 * (2 ^ 150 - 1)) := this
    _ ≤ 256 * (2 ^ 44 * (2 ^ 150 - 1)) := Nat.mul_le_mul_right _ hlen
    _ < 2 ^ 202 := by norm_num

theorem monoP_sub (x' k b₀ : ℕ) : ∀ ts : List Term,
    (monoP ts x' Int.toNat k b₀ : ℤ) - monoP ts x' (fun c => (-c).toNat) k b₀ = monoE ts x' k b₀
  | [] => by simp [monoP, monoE]
  | t :: ts => by
    have ih := monoP_sub x' k b₀ ts
    simp only [monoP, monoE, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs
    · have := Int.toNat_sub_toNat_neg (coef t.2.2 b₀)
      simp only [Nat.cast_add, Nat.cast_mul]
      linear_combination ih + (((44 - t.2.1).choose (x' - t.2.1) : ℕ) : ℤ) * this
    · simp only [Nat.cast_add, Nat.cast_zero]
      linear_combination ih

/-! ## The packed steps -/

theorem convS_eq {T : ℕ → ℕ} (hT : LanesLt 202 3741 T) :
    convS (lanePack W 3741 T) = lanePack W 3741 (HF 43 86 86 (HF 1 42 42 T)) ∧
      ∀ ℓ < 3741, HF 43 86 86 (HF 1 42 42 T) ℓ < 2 ^ 332 := by
  have h1 : hornerP W 1 mR (lanePack W 3741 T) 42 = lanePack W 3741 (HF 1 42 42 T) ∧
      ∀ ℓ < 3741, HF 1 42 42 T ℓ ≤ (2 ^ (42 + 1) - 1) * (2 ^ 202 - 1) :=
    hornerP_lanePack (s := 1) (n := 42) (Q := 87) W_pos one_pos (by norm_num) mR_eq hT
      (by unfold W; norm_num) 42 le_rfl
  have hT2 : LanesLt 245 3741 (HF 1 42 42 T) := fun ℓ hℓ =>
    lt_of_le_of_lt (h1.2 ℓ hℓ) (by norm_num)
  have h2 : hornerP W 43 mB (lanePack W 3741 (HF 1 42 42 T)) 86 =
      lanePack W 3741 (HF 43 86 86 (HF 1 42 42 T)) ∧
      ∀ ℓ < 3741, HF 43 86 86 (HF 1 42 42 T) ℓ ≤ (2 ^ (86 + 1) - 1) * (2 ^ 245 - 1) :=
    hornerP_lanePack (s := 43) (n := 86) (Q := 1) W_pos (by norm_num) one_pos mB_eq hT2
      (by unfold W; norm_num) 86 le_rfl
  refine ⟨by rw [convS, h1.1, h2.1], fun ℓ hℓ => lt_of_le_of_lt (h2.2 ℓ hℓ) (by decide +kernel)⟩

theorem HF_HF_eq (T : ℕ → ℕ) {i b : ℕ} (hi : i ≤ 42) (hb : b ≤ 86) :
    HF 43 86 86 (HF 1 42 42 T) (i + 43 * b) =
      ∑ l' ∈ range (b + 1), (86 - l').choose (b - l') *
        ∑ l ∈ range (i + 1), (42 - l).choose (i - l) * T (l + 43 * l') := by
  have hb' : axIdx 43 86 (i + 43 * b) = b := by unfold axIdx; omega
  rw [HF, hb']
  simp only [hb, ↓reduceIte]
  refine sum_congr rfl fun l' hl' => ?_
  have hl' := mem_range.mp hl'
  have hi' : axIdx 1 42 (i + 43 * b - 43 * b + 43 * l') = i := by unfold axIdx; omega
  rw [HF, hi']
  simp only [hi, ↓reduceIte]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.mp hl
  congr 2
  omega

theorem bin_le (n k : ℕ) : bin n k ≤ 2 ^ n := by
  rw [bin_choose]; exact Nat.choose_le_two_pow n k

theorem unS_eq {T : ℕ → ℕ} (hT : LanesLt 66 3741 T) :
    unS (lanePack W 3741 T) =
      lanePack W 3741 (fun ℓ => bin 86 (ℓ / 43) * (bin 42 (ℓ % 43) * T ℓ)) := by
  have hTW : LanesLt W 3741 T := fun ℓ hℓ =>
    lt_of_lt_of_le (hT ℓ hℓ) (Nat.pow_le_pow_right (by norm_num) (by unfold W; norm_num))
  have h1 : unAxP W 1 mR ((List.range 43).map (bin 42)) (lanePack W 3741 T) 43 =
      lanePack W 3741 (fun ℓ => if axIdx 1 42 ℓ < 43 then
        ((List.range 43).map (bin 42)).getD (axIdx 1 42 ℓ) 0 * T ℓ else 0) :=
    unAxP_lanePack (s := 1) (n := 42) (Q := 87) W_pos one_pos mR_eq _ hTW 43 le_rfl
  have h1' : unAxP W 1 mR ((List.range 43).map (bin 42)) (lanePack W 3741 T) 43 =
      lanePack W 3741 (fun ℓ => bin 42 (ℓ % 43) * T ℓ) := by
    rw [h1]
    refine lanePack_congr fun ℓ _ => ?_
    have h43 : axIdx 1 42 ℓ = ℓ % 43 := by unfold axIdx; simp
    have hlt : ℓ % 43 < 43 := Nat.mod_lt _ (by norm_num)
    simp [h43, hlt, List.getD_eq_getElem?_getD]
  have hT2 : LanesLt W 3741 (fun ℓ => bin 42 (ℓ % 43) * T ℓ) := fun ℓ hℓ => by
    have := Nat.mul_le_mul (bin_le 42 (ℓ % 43)) (Nat.le_of_lt_succ (hT ℓ hℓ))
    exact lt_of_le_of_lt this (by unfold W; decide +kernel)
  have h2 : unAxP W 43 mB ((List.range 87).map (bin 86))
      (lanePack W 3741 (fun ℓ => bin 42 (ℓ % 43) * T ℓ)) 87 =
      lanePack W 3741 (fun ℓ => if axIdx 43 86 ℓ < 87 then
        ((List.range 87).map (bin 86)).getD (axIdx 43 86 ℓ) 0 * (bin 42 (ℓ % 43) * T ℓ)
        else 0) :=
    unAxP_lanePack (s := 43) (n := 86) (Q := 1) W_pos (by norm_num) mB_eq _ hT2 87 le_rfl
  rw [unS, h1', h2]
  refine lanePack_congr fun ℓ hℓ => ?_
  have h43 : axIdx 43 86 ℓ = ℓ / 43 := by unfold axIdx; omega
  have hlt : ℓ / 43 < 87 := by omega
  simp [h43, hlt, List.getD_eq_getElem?_getD]

/-- The two signed parts, after both packed changes, differ by `bernE`. -/
theorem bernE_eq (ts : List Term) (x' : ℕ) {i b : ℕ} (hi : i ≤ 42) (hb : b ≤ 86) :
    (HF 43 86 86 (HF 1 42 42 (fun ℓ => monoP ts x' Int.toNat (ℓ % 43) (ℓ / 43))) (i + 43 * b) : ℤ)
      - HF 43 86 86 (HF 1 42 42 (fun ℓ => monoP ts x' (fun c => (-c).toNat) (ℓ % 43) (ℓ / 43)))
        (i + 43 * b) = bernE ts x' i b := by
  rw [HF_HF_eq _ hi hb, HF_HF_eq _ hi hb, bernE, Finset.sum_comm]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l' hl' => ?_
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.mp hl
  have e1 : (l + 43 * l') % 43 = l := by omega
  have e2 : (l + 43 * l') / 43 = l' := by omega
  rw [e1, e2, ← mul_sub, monoP_sub]
  ring

theorem lanePack_shl (w L q : ℕ) (f : ℕ → ℕ) :
    lanePack w L f <<< q = lanePack w L (fun i => f i * 2 ^ q) := by
  rw [shiftLeft_eq, mul_comm, lanePack_mul]
  exact lanePack_congr fun i _ => mul_comm _ _

/-- **Soundness of the slice check.** If the terms fit and `sliceCheck ts S x'` holds, then lane
`i + 43 b` of `S` (66 bits) is `⌊bernE ts x' i b / (C(44,x') C(42,i) C(86,b) 2⁹²)⌋ + 2⁵⁰`. -/
theorem sliceCheck_sound {ts : List Term} {S x' : ℕ} (hts : termsOK ts = true) (hx : x' ≤ 44)
    (h : sliceCheck ts S x' = true) {i b : ℕ} (hi : i ≤ 42) (hb : b ≤ 86) :
    (lane 66 S (i + 43 * b) : ℤ) = bernE ts x' i b /
      (((44 : ℕ).choose x' * (42 : ℕ).choose i * (86 : ℕ).choose b : ℕ) * 2 ^ 92 : ℤ) + 2 ^ 50 := by
  obtain ⟨-, hall⟩ := termsOK_spec hts
  have hall' : ∀ t ∈ ts, t.1 ≤ 42 ∧ t.2.2.length ≤ 87 := fun t ht =>
    ⟨(hall t ht).1, (hall t ht).2.2.1⟩
  set Tp : ℕ → ℕ := fun ℓ => monoP ts x' Int.toNat (ℓ % 43) (ℓ / 43) with hTp_def
  set Tm : ℕ → ℕ := fun ℓ => monoP ts x' (fun c => (-c).toNat) (ℓ % 43) (ℓ / 43) with hTm_def
  have hTp : LanesLt 202 3741 Tp := fun ℓ _ =>
    monoP_lt hts x' (fun c => by omega) _ _
  have hTm : LanesLt 202 3741 Tm := fun ℓ _ =>
    monoP_lt hts x' (fun c => by omega) _ _
  obtain ⟨hcp, hbp⟩ := convS_eq hTp
  obtain ⟨hcm, hbm⟩ := convS_eq hTm
  have hMp : sliceMs x' Int.toNat ts = lanePack W 3741 Tp :=
    sliceMs_eq x' Int.toNat rfl ts hall'
  have hMm : sliceMs x' (fun c => (-c).toNat) ts = lanePack W 3741 Tm :=
    sliceMs_eq x' _ rfl ts hall'
  have hones : ones = lanePack W 3741 (fun _ => 1) := rep_eq _ W_pos _
  have hHm : Hm = lanePack W 3741 (fun _ => 2 ^ (W - 1)) := rep_eq _ W_pos _
  have hRW : spread 66 W 20 3741 S = lanePack W 3741 (fun ℓ => lane 66 S ℓ) := spread_eq _ _ _ _ _
  have hUo := unS_eq (T := fun _ => 1) (fun _ _ => by norm_num)
  have hUr := unS_eq (T := fun ℓ => lane 66 S ℓ) (fun ℓ _ => Nat.mod_lt _ (by positivity))
  unfold sliceCheck at h
  simp only [SL_val, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  rw [hMp, hMm, hcp, hcm, hRW, hUr] at h1 h2
  rw [hones, hUo] at h1
  rw [hones, hUo] at h2
  simp only [lanePack_mul, lanePack_shl, lanePack_add] at h1 h2
  rw [Nat.sub_sub, lanePack_add, hHm] at h2
  rw [hHm] at h1
  have hW : W - 1 = 339 := rfl
  have hb44 : bin 44 x' ≤ 2 ^ 44 := bin_le _ _
  have hD : ∀ ℓ, bin 44 x' * (bin 86 (ℓ / 43) * (bin 42 (ℓ % 43) * 1)) ≤ 2 ^ 172 := fun ℓ =>
    calc _ ≤ 2 ^ 44 * (2 ^ 86 * (2 ^ 42 * 1)) :=
          Nat.mul_le_mul hb44 (Nat.mul_le_mul (bin_le _ _) (Nat.mul_le_mul_right _ (bin_le _ _)))
      _ = 2 ^ 172 := by norm_num
  have hDS : ∀ ℓ, bin 44 x' * (bin 86 (ℓ / 43) * (bin 42 (ℓ % 43) * lane 66 S ℓ)) ≤ 2 ^ 238 :=
    fun ℓ =>
    calc _ ≤ 2 ^ 44 * (2 ^ 86 * (2 ^ 42 * 2 ^ 66)) :=
          Nat.mul_le_mul hb44 (Nat.mul_le_mul (bin_le _ _) (Nat.mul_le_mul (bin_le _ _)
            (show lane 66 S ℓ < 2 ^ 66 from Nat.mod_lt _ (by positivity)).le))
      _ = 2 ^ 238 := by norm_num
  have hℓ : i + 43 * b < 3741 := by omega
  have g1 := le_of_lanes_check W_pos (by
    intro ℓ hℓ; beta_reduce; rw [hW]; have := hbp ℓ hℓ; have := hD ℓ; omega) (by
    intro ℓ hℓ; rw [hW]; have := hbm ℓ hℓ; have := hDS ℓ; omega) h1 _ hℓ
  have g2 := le_of_lanes_check W_pos (by
    intro ℓ hℓ; beta_reduce; rw [hW]; have := hbm ℓ hℓ; have := hDS ℓ; have := hD ℓ; omega) (by
    intro ℓ hℓ; rw [hW]; have := hbp ℓ hℓ; have := hD ℓ; omega) h2 _ hℓ
  have e1 : (i + 43 * b) % 43 = i := by omega
  have e2 : (i + 43 * b) / 43 = b := by omega
  simp only [e1, e2, Nat.mul_one, bin_choose] at g1 g2
  have hA := bernE_eq ts x' hi hb
  have hpos' : 0 < (44 : ℕ).choose x' * (42 : ℕ).choose i * (86 : ℕ).choose b :=
    Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hx) (Nat.choose_pos hi)) (Nat.choose_pos hb)
  have hpos : (0 : ℤ) < ((44 : ℕ).choose x' * (42 : ℕ).choose i * (86 : ℕ).choose b : ℕ) * 2 ^ 92 :=
    mul_pos (by exact_mod_cast hpos') (by positivity)
  rw [← hA, ← Int.add_mul_ediv_right _ _ hpos.ne']
  symm
  rw [Int.ediv_eq_iff_of_pos hpos]
  zify at g1 g2
  constructor
  · push_cast; linarith
  · push_cast; linarith

/-- A slice that passes has `3741` lanes of `66` bits. -/
theorem sliceCheck_lt {ts : List Term} {S x' : ℕ} (h : sliceCheck ts S x' = true) :
    S < 2 ^ (66 * SL) := by
  unfold sliceCheck at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1

end D4Packing.Scalar.Dep.Root
