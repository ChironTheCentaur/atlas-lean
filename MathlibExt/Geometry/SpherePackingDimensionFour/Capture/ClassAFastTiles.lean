/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSound

/-!
# Soundness of the fast class A engine: from the column tiles to the full matrix

`NH lo hi Z C E i b` is the integer matrix the engine computes with the `Z̃` terms restricted to the
target rows `lo ≤ p < hi` (`rowsOfH_pv`: row `i` of `rowsOfH` packs row `i` of `NH`). Every entry
of every such matrix is bounded by `engBnd C Z E`, a number computed from the encoding alone
(`NH_abs`). When `engBnd < 2^(S-1)`, a passing tile reads the entries of `NH lo hi` off the digits
of the stored matrix on the columns of the tile (`tile_digits`); on those columns `NH lo hi` agrees
with the full matrix `NH 0 24` (`NH_restrict`); and the six tiles cover all `367` columns. So the
signed digits of the stored rows are the entries of the full engine matrix (`engine_digits`).
-/

@[expose] public section

open Finset

namespace SpherePackingDimensionFour.Capture

namespace FastEng

open KPack FastTab

/-! ### Table facts -/

/-- The entries of `b2S` are sorted by `(row, column)`. -/
def keyLt (x y : ℕ × ℕ × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1)

instance : DecidableRel keyLt := fun x y => by unfold keyLt; infer_instance

lemma b2S_chain : b2S.IsChain keyLt := by decide +kernel

lemma b2S_codes : ∀ x ∈ b2S, x.2.2 / 2 ≤ 2 := by decide +kernel

instance : IsTrans (ℕ × ℕ × ℕ) keyLt := ⟨fun x y z h1 h2 => by unfold keyLt at *; omega⟩

lemma b2S_pairwise : b2S.Pairwise fun x y => (x.1, x.2.1) ≠ (y.1, y.2.1) := by
  refine (List.isChain_iff_pairwise.1 b2S_chain).imp fun {x y} h => ?_
  unfold keyLt at h
  intro he
  simp only [Prod.mk.injEq] at he
  omega

lemma ptT_lt : ∀ x ∈ ptT, x < 24 := by decide +kernel

lemma ptn_lt (i : ℕ) : ptn i < 24 := by
  unfold ptn
  rw [List.getD_eq_getElem?_getD]
  cases h : ptT[i]? with
  | none => simp
  | some v => exact ptT_lt v (List.mem_of_getElem? h)

lemma xPosN_lt' : ∀ i < 24, ∀ j < 24, xPosN i j < 367 := by decide +kernel

lemma xPosN_lt {i j : ℕ} (hi : i < 24) (hj : j < 24) : xPosN i j < 367 := xPosN_lt' i hi j hj

lemma rowBase_mono' : ∀ a ≤ 24, ∀ c ≤ 24, a ≤ c → rowBase a ≤ rowBase c := by decide +kernel

lemma rowBase_ge : ∀ a ≤ 24, 91 ≤ rowBase a := by decide +kernel

/-- `RowsIn`, as a Boolean. -/
def rowsInB : List (List ℕ) → List ℕ → Bool
  | s :: ss, p :: ps => (decide (p < 24) && s.all fun x =>
      !decide (2 ≤ x) || decide (rowBase p + (x - 2) < rowBase (p + 1))) && rowsInB ss ps
  | _, _ => true

lemma rowsIn_of_B : ∀ (ss : List (List ℕ)) (ps : List ℕ), rowsInB ss ps = true → RowsIn ss ps
  | s :: ss, p :: ps, h => by
    simp only [rowsInB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    refine ⟨⟨h.1.1, fun x hx h2 => ?_⟩, rowsIn_of_B ss ps h.2⟩
    rcases h.1.2 x hx with h' | h'
    · exact absurd h2 h'
    · exact h'
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

lemma rowsInB_tab : (List.range g0Tab.length).all
    (fun k => rowsInB (slotL.getD k []) (g0Tab.getD k [])) = true := by decide +kernel

lemma rowsIn_all (k : ℕ) : RowsIn (slotL.getD k []) (g0Tab.getD k []) := by
  by_cases hk : k < g0Tab.length
  · have := rowsInB_tab
    simp only [List.all_eq_true, List.mem_range] at this
    exact rowsIn_of_B _ _ (this k hk)
  · rw [List.getD_eq_getElem?_getD (l := g0Tab), List.getElem?_eq_none (by omega)]
    cases slotL.getD k [] <;> trivial

/-! ### Keys -/

lemma utauSV_keys (c : ℤ) (k j : ℕ) (hj : j < 24) : ∀ x ∈ utauSV c k j, x.1 < 439 := by
  intro x hx; simp only [utauSV, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp only <;> omega

lemma tgSV_keys (c : ℤ) : ∀ x ∈ tgSV c, x.1 < 367 := by
  intro x hx; simp only [tgSV, List.mem_map, List.mem_range] at hx
  obtain ⟨r, hr, rfl⟩ := hx; simp only; omega

lemma pair2SV_keys (c : ℤ) : ∀ x ∈ pair2SV c, x.1 < 367 := by
  intro x hx; simp only [pair2SV, List.mem_flatMap, List.mem_range] at hx
  obtain ⟨i, hi, hx⟩ := hx
  split_ifs at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have := ptn_lt i
    rcases hx with rfl | rfl | rfl <;> simp only <;> [omega; omega; exact xPosN_lt hi this]
  · simp at hx

lemma fsp_keys (Z : PZ) (n : ℕ) : ∀ x ∈ fsp Z n, x.1 < 439 := by
  have hi : n / 24 % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have hj : n % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have hp := ptn_lt (n % 24)
  have hx1 := xPosN_lt hi hj
  have hx2 := xPosN_lt hj hp
  intro x hx
  unfold fsp at hx
  simp only at hx
  split at hx <;>
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx <;>
    first
    | (rcases hx with ((hx | hx) | hx) | hx | hx | hx <;>
        first | (subst hx; simp only; omega) | exact utauSV_keys _ _ _ hj x hx |
          exact utauSV_keys _ _ _ hi x hx)
    | (rcases hx with hx | hx | hx | hx <;> (subst hx; simp only; omega))
    | (rcases hx with hx | hx | hx <;> (subst hx; simp only; omega))
    | (rcases hx with hx | hx <;> (subst hx; simp only; omega))
    | (subst hx; simp only; omega)
    | (rcases hx with hx | hx <;> first | (subst hx; simp only; omega) |
        (have := tgSV_keys _ x hx; omega) | (have := pair2SV_keys _ x hx; omega))

/-- Both sides of every other group have keys `< 439`. -/
def KeysOK (g : SV × SV) : Prop := (∀ x ∈ g.1, x.1 < 439) ∧ ∀ x ∈ g.2, x.1 < 439

lemma otherGrps_keys (C : SC) (E : RowEnc) : ∀ g ∈ otherGrps C E, KeysOK g := by
  have hX : ∀ i j : ℕ, xPosN (i % 24) (j % 24) < 367 := fun i j =>
    xPosN_lt (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have hm : ∀ i : ℕ, i % 24 < 24 := fun i => Nat.mod_lt _ (by norm_num)
  have hu : ∀ c k j, ∀ x ∈ utauSV c k (j % 24), x.1 < 439 := fun c k j =>
    utauSV_keys c k _ (hm j)
  have ht := tgSV_keys 1
  simp only [otherGrps, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_range, KeysOK]
  repeat' apply And.intro
  all_goals (try intro w hw)
  all_goals (try split_ifs)
  all_goals try simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  all_goals repeat' (first | apply And.intro | intro x hx)
  all_goals first
    | omega
    | exact hu _ _ _ x hx
    | exact absurd hw List.not_mem_nil
    | (have := ht w hw; omega)
    | exact lt_of_lt_of_le (hX _ _) (by norm_num : (367 : ℕ) ≤ 439)

/-! ### The bound -/

/-- The bound on the columns of a key: `1` for a coordinate, `2` for a row of `2·Bst`. -/
def kw (k : ℕ) : ℕ := if k < 367 then 1 else 2

/-- A bound on the columns of a sparse vector. -/
def nrm (u : SV) : ℕ := (u.map fun x => x.2.natAbs * kw x.1).sum

/-- A bound on the columns of the rows of a `Z̃` term. -/
def zN (rs : List (List ℕ)) : ℕ := (rs.map fun r => (r.map fun z => 3 * (z / 2)).sum).sum

/-- **The bound** on every entry of the engine matrix, from the encoding. -/
def engBnd (Z : PZ) (C : SC) (E : RowEnc) : ℕ :=
  ((otherGrps C E).map fun g => nrm g.1 * nrm g.2).sum +
  (E.pg.map fun g => nrm (fsp Z g.1) *
    (g.2.map fun x => x.2 / 2 * C.qP * nrm (fsp Z x.1)).sum).sum +
  (E.zs.map fun z => nrm (fsp Z z.1) * (C.qZ * zN (E.zt.getD z.2.2 []))).sum

lemma abs_zzI (n : ℕ) : |zzI n| = ((n / 2 : ℕ) : ℤ) := by
  unfold zzI
  split_ifs
  · exact abs_of_nonneg (Int.natCast_nonneg _)
  · rw [abs_neg]; exact abs_of_nonneg (Int.natCast_nonneg _)

lemma abs_list {α : Type*} (l : List α) (f : α → ℤ) (g : α → ℕ) (h : ∀ a ∈ l, |f a| ≤ g a) :
    |(l.map f).sum| ≤ ((l.map g).sum : ℕ) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]; rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb])))

lemma sum_key_abs (l : List (ℕ × ℕ × ℕ)) (hl : l.Pairwise fun x y => (x.1, x.2.1) ≠ (y.1, y.2.1))
    (hc : ∀ x ∈ l, x.2.2 / 2 ≤ 2) (t : ℕ × ℕ) :
    |(l.map fun x => if (x.1, x.2.1) = t then zzI x.2.2 else 0).sum| ≤ 2 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hy : (y.1, y.2.1) = t
    · have h0 : (ys.map fun x => if (x.1, x.2.1) = t then zzI x.2.2 else 0).sum = 0 := by
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        rw [ite_eq_right]; rw [← hy]; exact fun h => hl.1 x hx h.symm
      rw [ite_eq_left hy, h0, add_zero, abs_zzI]
      exact_mod_cast hc y (by simp)
    · rw [ite_eq_right hy, zero_add]
      exact ih hl.2 fun x hx => hc x (by simp [hx])

lemma keyV_abs (k b : ℕ) (hk : k < 439) (hb : b < 367) : |keyV k b| ≤ kw k := by
  unfold keyV kw
  rw [Nat.mod_eq_of_lt (by omega : k < 512)]
  by_cases h : k < 367
  · have : (b2S.map fun x => if 1 + x.2.1 = b ∧ 367 + x.1 = k then zzI x.2.2 else 0) =
        b2S.map fun _ => 0 := List.map_congr_left fun x _ => by rw [ite_eq_right (by omega)]
    rw [this, ite_eq_left h]; split_ifs <;> simp
  · rw [ite_eq_right (by omega : ¬ b = k), zero_add, ite_eq_right h]
    by_cases hb0 : b = 0
    · have : (b2S.map fun x => if 1 + x.2.1 = b ∧ 367 + x.1 = k then zzI x.2.2 else 0) =
          b2S.map fun _ => 0 := List.map_congr_left fun x _ => by rw [ite_eq_right (by omega)]
      rw [this]; simp
    · have : (b2S.map fun x => if 1 + x.2.1 = b ∧ 367 + x.1 = k then zzI x.2.2 else 0) =
          b2S.map fun x => if (x.1, x.2.1) = (k - 367, b - 1) then zzI x.2.2 else 0 :=
        List.map_congr_left fun x _ => if_congr (by simp only [Prod.mk.injEq]; omega) rfl rfl
      rw [this]; exact_mod_cast sum_key_abs b2S b2S_pairwise b2S_codes _

lemma svV_abs (u : SV) (hu : ∀ x ∈ u, x.1 < 439) (b : ℕ) (hb : b < 367) : |svV u b| ≤ nrm u := by
  unfold svV nrm
  refine abs_list _ _ _ fun x hx => ?_
  rw [abs_mul]; push_cast
  exact mul_le_mul (by simp) (keyV_abs _ _ (hu x hx) hb) (abs_nonneg _) (by positivity)

lemma segF_abs (zs ss : List ℕ) (base b : ℕ) :
    |segF zs ss base b| ≤ ((zs.map fun z => 2 * (z / 2)).sum : ℕ) := by
  induction zs generalizing ss with
  | nil => cases ss <;> simp [segF]
  | cons z zs ih =>
    cases ss with
    | nil => simp only [segF, abs_zero]; positivity
    | cons s ss =>
      simp only [segF, List.map_cons, List.sum_cons]; rw [Nat.cast_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih ss))
      split_ifs
      · rw [abs_mul, abs_zzI]; push_cast; simp
      · rw [abs_zero]; exact Int.natCast_nonneg _

lemma diagOf_le (zs ss : List ℕ) (d : ℕ) :
    diagOf zs ss d / 2 ≤ d / 2 + (zs.map fun z => z / 2).sum := by
  induction zs generalizing ss d with
  | nil => cases ss <;> simp [diagOf]
  | cons z zs ih =>
    cases ss with
    | nil => simp [diagOf]
    | cons s ss =>
      simp only [diagOf, List.map_cons, List.sum_cons]
      split_ifs
      · have := ih ss z; omega
      · have := ih ss d; omega

lemma zF_abs (lo hi : ℕ) (rs ss : List (List ℕ)) (ps : List ℕ) (b : ℕ) :
    |zF lo hi rs ss ps b| ≤ zN rs := by
  induction rs generalizing ss ps with
  | nil => simp [zF, zN]
  | cons r rs ih =>
    have hr : ((r.map fun z => 3 * (z / 2)).sum : ℕ) =
        (r.map fun z => 2 * (z / 2)).sum + (r.map fun z => z / 2).sum := by
      rw [← List.sum_map_add]; congr 1; exact List.map_congr_left fun z _ => by ring
    have hn : zN (r :: rs) = (r.map fun z => 3 * (z / 2)).sum + zN rs := by
      simp [zN]
    cases ss with
    | nil => simp only [zF, abs_zero]; positivity
    | cons s ss =>
      cases ps with
      | nil => simp only [zF, abs_zero]; positivity
      | cons p ps =>
        simp only [zF]
        rw [hn, Nat.cast_add]
        refine (abs_add_le _ _).trans (add_le_add ?_ (ih ss ps))
        split_ifs
        · refine (abs_add_le _ _).trans ?_
          rw [hr, Nat.cast_add]
          refine add_le_add (segF_abs r s _ b) ?_
          rw [abs_zzI]; have := diagOf_le r s 0
          simp only [Nat.zero_div, zero_add] at this; exact_mod_cast this
        · rw [add_zero, hr, Nat.cast_add]
          exact (segF_abs r s _ b).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
        · rw [abs_zero]; exact Int.natCast_nonneg _

/-! ### The matrix of the engine -/

/-- The `Z̃` columns of a term, restricted to the target rows `[lo, hi)`. -/
def zFull (E : RowEnc) (lo hi : ℕ) (z : ℕ × ℕ × ℕ) (b : ℕ) : ℤ :=
  zF lo hi (E.zt.getD z.2.2 []) (slotL.getD z.2.1 []) (g0Tab.getD z.2.1 []) b

/-- The matrix the engine computes, with the `Z̃` terms restricted to target rows `[lo, hi)`. -/
def NH (lo hi : ℕ) (Z : PZ) (C : SC) (E : RowEnc) (i b : ℕ) : ℤ :=
  ((otherGrps C E).map fun g => svV g.1 i * svV g.2 b).sum +
  (E.pg.map fun g => svV (fsp Z g.1) i *
    (g.2.map fun x => -(zzI x.2 * C.qP) * svV (fsp Z x.1) b).sum).sum +
  (E.zs.map fun z => svV (fsp Z z.1) i * (-(C.qZ : ℤ) * zFull E lo hi z b)).sum

/-- **Every entry of the engine matrix is bounded by `engBnd`.** -/
theorem NH_abs (lo hi : ℕ) (Z : PZ) (C : SC) (E : RowEnc) (i b : ℕ) (hi3 : i < 367)
    (hb : b < 367) : |NH lo hi Z C E i b| ≤ engBnd Z C E := by
  unfold NH engBnd
  rw [Nat.cast_add, Nat.cast_add]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine abs_list _ _ _ fun g hg => ?_
    have hk := otherGrps_keys C E g hg
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (svV_abs _ hk.1 i hi3) (svV_abs _ hk.2 b hb) (abs_nonneg _) (by positivity)
  · refine abs_list _ _ _ fun g _ => ?_
    rw [abs_mul, Nat.cast_mul]
    refine mul_le_mul (svV_abs _ (fsp_keys Z _) i hi3) ?_ (abs_nonneg _) (by positivity)
    refine abs_list _ _ _ fun x _ => ?_
    rw [abs_mul, abs_neg, abs_mul, abs_zzI, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (by simp) (svV_abs _ (fsp_keys Z _) b hb) (abs_nonneg _) (by positivity)
  · refine abs_list _ _ _ fun z _ => ?_
    rw [abs_mul, Nat.cast_mul]
    refine mul_le_mul (svV_abs _ (fsp_keys Z _) i hi3) ?_ (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_neg, Nat.cast_mul]
    exact mul_le_mul (by simp) (zF_abs _ _ _ _ _ _) (abs_nonneg _) (by positivity)

/-- **The rows of the engine pack the rows of `NH`.** -/
theorem rowsOfH_pv (S lo hi : ℕ) (cv : List NP) (hcv : cv = cvTab S) (Z : PZ) (C : SC)
    (E : RowEnc) (i : ℕ) (hi3 : i < 367) :
    ((rowsOfH S lo hi cv Z C E).getD i (0, 0)).val = pv S (NH lo hi Z C E i) := by
  rw [(rowsOfH_row S lo hi cv Z C E).2 i hi3]
  unfold NH
  rw [pv_add, pv_add, pv_listSum, pv_listSum, pv_listSum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    rw [pv_smul, svPk_val S cv hcv _ fun x hx => by
      have := (otherGrps_keys C E g hg).2 x hx; omega]
  · refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
    rw [pv_smul, prodW_val, pv_listSum]
    rw [show NP.val ((0, 0) : NP) = 0 from rfl, zero_add]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [pv_smul, svPk_val S cv hcv _ fun y hy => by have := fsp_keys Z _ y hy; omega]
  · refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
    rw [pv_smul, zWH_val S C.qZ lo hi E z (rowsIn_all _)]
    rfl

/-! ### Reading the tiles -/

lemma rowsAgree_spec (S off : ℕ) (cs : List (ℕ × ℕ)) :
    ∀ (xs : List NP) (ms : List ℕ), rowsAgree S off cs xs ms = true →
      xs.length = ms.length ∧ ∀ i < xs.length, ∀ c ∈ cs,
        segEq S ((xs.getD i (0, 0)).1 + off - (xs.getD i (0, 0)).2) (ms.getD i 0) c = true
  | [], [], _ => ⟨rfl, fun i hi => by simp at hi⟩
  | x :: xs, m :: ms, h => by
    simp only [rowsAgree, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := rowsAgree_spec S off cs xs ms h.2
    refine ⟨by simp [h1], fun i hi c hc => ?_⟩
    cases i with
    | zero => exact h.1 c hc
    | succ i => simpa using h2 i (by simpa using hi) c hc
  | [], _ :: _, h => by simp [rowsAgree] at h
  | _ :: _, [], h => by simp [rowsAgree] at h

lemma mod_div_mod (A N m S : ℕ) (h : m + S ≤ N) :
    A % 2 ^ N / 2 ^ m % 2 ^ S = A / 2 ^ m % 2 ^ S := by
  have e : 2 ^ N = 2 ^ m * 2 ^ (N - m) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

lemma segEq_dig (S a b : ℕ) (c : ℕ × ℕ) (h : segEq S a b c = true) (j : ℕ) (h1 : c.1 ≤ j)
    (h2 : j < c.2) : digN S j a = digN S j b := by
  simp only [segEq, Nat.shiftRight_eq_div_pow] at h
  have h := Nat.eq_of_beq_eq_true h
  have key : ∀ x : ℕ, digN S j x =
      x / 2 ^ (S * c.1) % 2 ^ (S * (c.2 - c.1)) / 2 ^ (S * (j - c.1)) % 2 ^ S := by
    intro x
    rw [mod_div_mod _ _ _ _ (by rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)),
      Nat.div_div_eq_div_mul, ← pow_add, digN]
    congr 3; rw [← Nat.mul_add]; congr 1; omega
  rw [key a, key b, h]

/-- A row whose value packs a vector with entries in `[-2^(S-1), 2^(S-1))`, plus the offset, has
the vector as its signed digits. -/
lemma row_digit (S : ℕ) (hS : 0 < S) (x : NP) (v : ℕ → ℤ)
    (hv : ∀ b < 367, |v b| < 2 ^ (S - 1)) (hx : x.val = pv S v) (b : ℕ) (hb : b < 367) :
    digZ S b (x.1 + offs S 367 - x.2) = v b := by
  have hv' : ∀ k < 367, -2 ^ (S - 1) ≤ v k ∧ v k < 2 ^ (S - 1) := fun k hk => by
    have := hv k hk
    exact ⟨by linarith [neg_abs_le (v k)], by linarith [le_abs_self (v k)]⟩
  have hnn : 0 ≤ ∑ k ∈ range 367, v k * 2 ^ (S * k) + (offs S 367 : ℤ) := by
    rw [offs_eq]; push_cast; rw [← sum_add_distrib]
    refine sum_nonneg fun k hk => ?_
    have := (hv' k (mem_range.1 hk)).1
    have : (0 : ℤ) ≤ (v k + 2 ^ (S - 1)) * 2 ^ (S * k) := mul_nonneg (by linarith) (by positivity)
    linarith
  refine digZ_pack S 367 hS v hv' b hb _ ?_
  have hx' : (x.1 : ℤ) - x.2 = ∑ k ∈ range 367, v k * 2 ^ (S * k) := hx
  rw [← hx'] at hnn ⊢
  omega

/-- **A passing tile.** With the bound, the signed digits of the stored rows on the columns of a
passing tile are the entries of `NH lo hi`. -/
theorem tile_digits (S off lo hi : ℕ) (cv : List NP) (Z : PZ) (C : SC) (E : RowEnc)
    (Ml : List ℕ) (hS : 0 < S) (hcv : cv = cvTab S) (hoff : off = offs S 367)
    (hB : engBnd Z C E < 2 ^ (S - 1)) (ht : tileOK S off lo hi cv Z C E Ml = true) :
    Ml.length = 367 ∧ ∀ i < 367, ∀ c ∈ tileCols lo hi, ∀ b, c.1 ≤ b → b < c.2 → b < 367 →
      digZ S b (Ml.getD i 0) = NH lo hi Z C E i b := by
  obtain ⟨hlen, hseg⟩ := rowsAgree_spec S off _ _ _ ht
  have hL := (rowsOfH_row S lo hi cv Z C E).1
  refine ⟨hL ▸ hlen.symm, fun i hi3 c hc b h1 h2 hb => ?_⟩
  have hs := segEq_dig S _ _ c (hseg i (hL ▸ hi3) c hc) b h1 h2
  rw [digZ, ← hs, ← digZ, hoff]
  refine row_digit S hS _ _ (fun b' hb' => ?_) (rowsOfH_pv S lo hi cv hcv Z C E i hi3) b hb
  have := NH_abs lo hi Z C E i b' hi3 hb'
  have h' : ((engBnd Z C E : ℕ) : ℤ) < 2 ^ (S - 1) := by exact_mod_cast hB
  linarith

/-! ### From the tiles to the full matrix -/

lemma segF_zero (zs ss : List ℕ) (base b : ℕ) (h : ∀ s ∈ ss, 2 ≤ s → base + (s - 2) ≠ b) :
    segF zs ss base b = 0 := by
  induction zs generalizing ss with
  | nil => cases ss <;> rfl
  | cons z zs ih =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      simp only [segF]
      rw [ih ss fun s' hs' => h s' (by simp [hs']), add_zero]
      rw [ite_eq_right]
      rintro ⟨h2, rfl⟩
      exact h s (by simp) h2 rfl

/-- The columns of a tile. -/
def InTile (lo hi b : ℕ) : Prop :=
  b < 67 ∨ (67 + lo ≤ b ∧ b < 67 + hi) ∨ (rowBase lo ≤ b ∧ b < rowBase hi)

lemma zF_restrict (lo hi : ℕ) (hlh : lo ≤ hi) (hh : hi ≤ 24) (b : ℕ) (hb : InTile lo hi b) :
    ∀ (rs ss : List (List ℕ)) (ps : List ℕ), RowsIn ss ps →
      zF lo hi rs ss ps b = zF 0 24 rs ss ps b
  | r :: rs, s :: ss, p :: ps, hin => by
    obtain ⟨⟨hp, hs⟩, hrest⟩ := hin
    simp only [zF]
    rw [zF_restrict lo hi hlh hh b hb rs ss ps hrest]
    congr 1
    by_cases hq : lo ≤ p ∧ p < hi
    · rw [ite_eq_left hq, ite_eq_left (show 0 ≤ p ∧ p < 24 from ⟨Nat.zero_le _, hp⟩)]
    · rw [ite_eq_right hq, ite_eq_left (show 0 ≤ p ∧ p < 24 from ⟨Nat.zero_le _, hp⟩)]
      have g91 := rowBase_ge p (by omega)
      have hd : ¬ b = 67 + p := by
        intro hbp; unfold InTile at hb
        have := rowBase_ge lo (by omega)
        omega
      rw [ite_eq_right hd, add_zero, segF_zero]
      intro x hx h2 hbx
      have hx' := hs x hx h2
      unfold InTile at hb
      rcases hb with hb | hb | hb
      · omega
      · omega
      · by_cases hpl : p < lo
        · have := rowBase_mono' (p + 1) (by omega) lo (by omega) (by omega)
          omega
        · have := rowBase_mono' hi hh p (by omega) (by omega)
          omega
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl

lemma NH_restrict (lo hi : ℕ) (hlh : lo ≤ hi) (hh : hi ≤ 24) (Z : PZ) (C : SC) (E : RowEnc)
    (i b : ℕ) (hb : InTile lo hi b) : NH lo hi Z C E i b = NH 0 24 Z C E i b := by
  unfold NH zFull
  congr 1
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  rw [zF_restrict lo hi hlh hh b hb _ _ _ (rowsIn_all _)]

lemma inTile_of_cols (lo hi b : ℕ) (c : ℕ × ℕ) (hc : c ∈ tileCols lo hi) (h1 : c.1 ≤ b)
    (h2 : b < c.2) : InTile lo hi b := by
  unfold tileCols at hc
  unfold InTile
  cases h : Nat.beq lo 0 <;> simp only [h, Bool.cond_true, Bool.cond_false, List.nil_append,
    List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl <;> simp only at h1 h2 <;> omega

/-- The six column tiles. -/
def tiles6 : List (ℕ × ℕ) := [(0, 3), (3, 6), (6, 9), (9, 12), (12, 16), (16, 24)]

lemma tiles6_le : ∀ t ∈ tiles6, t.1 ≤ t.2 ∧ t.2 ≤ 24 := by decide

lemma tiles6_coverB : ∀ b < 367, (tiles6.any fun t => (tileCols t.1 t.2).any fun c =>
    decide (c.1 ≤ b) && decide (b < c.2)) = true := by decide +kernel

lemma tiles6_cover (b : ℕ) (hb : b < 367) :
    ∃ t ∈ tiles6, ∃ c ∈ tileCols t.1 t.2, c.1 ≤ b ∧ b < c.2 := by
  have := tiles6_coverB b hb
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- **Tiles ⇒ full engine.** If the six tiles pass and the bound holds, the signed digits of the
stored rows are the entries of the full engine matrix `NH 0 24`. -/
theorem engine_digits (S off : ℕ) (cv : List NP) (Z : PZ) (C : SC) (E : RowEnc) (Ml : List ℕ)
    (hS : 0 < S) (hcv : cv = cvTab S) (hoff : off = offs S 367)
    (hB : engBnd Z C E < 2 ^ (S - 1))
    (ht : ∀ t ∈ tiles6, tileOK S off t.1 t.2 cv Z C E Ml = true) :
    Ml.length = 367 ∧ ∀ i < 367, ∀ b < 367, digZ S b (Ml.getD i 0) = NH 0 24 Z C E i b := by
  refine ⟨(tile_digits S off 0 3 cv Z C E Ml hS hcv hoff hB (ht (0, 3) (by simp [tiles6]))).1,
    fun i hi3 b hb => ?_⟩
  obtain ⟨t, htm, c, hc, h1, h2⟩ := tiles6_cover b hb
  obtain ⟨hlh, hh⟩ := tiles6_le t htm
  rw [(tile_digits S off t.1 t.2 cv Z C E Ml hS hcv hoff hB (ht t htm)).2 i hi3 c hc b h1 h2 hb,
    NH_restrict t.1 t.2 hlh hh Z C E i b (inTile_of_cols t.1 t.2 b c hc h1 h2)]

end FastEng

end SpherePackingDimensionFour.Capture
