/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAPack

/-!
# Kronecker packs of the class A matrices: soundness

`pk S u = ∑ₐ uₐ 2^(S·a)`, `mPk S M = ∑ₐ ∑_b M a b 2^(S·(367a + b))`. For a list of groups whose
coefficients are integers after scaling by `K` and whose digits fit (`grpOK`), the pair `grpsPk`
computes `mPk` of `K` times the matrix of the groups (`grpsPk_val`). If the entries of that matrix
are bounded by `grpsBnd < 2^(S-1)`, its entries are the signed digits of the pack (`entry_digit`).
-/

@[expose] public section

open Finset Matrix

namespace SpherePackingDimensionFour.Capture

/-! ### Packs -/

/-- The Kronecker pack of a vector. -/
noncomputable def pk (S : ℕ) (u : Ix → ℚ) : ℚ := ∑ a, u a * 2 ^ (S * ixToNat a)

/-- The Kronecker pack of a matrix: entry `(a, b)` is digit `367a + b`. -/
noncomputable def mPk (S : ℕ) (M : Matrix Ix Ix ℚ) : ℚ :=
  ∑ a, ∑ b, M a b * 2 ^ (S * (367 * ixToNat a + ixToNat b))

lemma pk_add (S : ℕ) (u v : Ix → ℚ) : pk S (u + v) = pk S u + pk S v := by
  simp only [pk, Pi.add_apply, add_mul, sum_add_distrib]

lemma pk_smul (S : ℕ) (c : ℚ) (u : Ix → ℚ) : pk S (c • u) = c * pk S u := by
  simp only [pk, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma pk_single (S : ℕ) (a : Ix) : pk S (Pi.single a 1) = 2 ^ (S * ixToNat a) := by
  simp [pk, Pi.single_apply]

lemma pk_zero (S : ℕ) : pk S 0 = 0 := by simp [pk]

lemma mPk_add (S : ℕ) (M N : Matrix Ix Ix ℚ) : mPk S (M + N) = mPk S M + mPk S N := by
  simp only [mPk, Matrix.add_apply, add_mul, sum_add_distrib]

lemma mPk_smul (S : ℕ) (c : ℚ) (M : Matrix Ix Ix ℚ) : mPk S (c • M) = c * mPk S M := by
  simp only [mPk, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma mPk_zero (S : ℕ) : mPk S 0 = 0 := by simp [mPk]

lemma mPk_list_sum {α : Type*} (S : ℕ) (l : List α) (f : α → Matrix Ix Ix ℚ) :
    mPk S (l.map f).sum = (l.map fun x => mPk S (f x)).sum := by
  induction l with
  | nil => simp [mPk_zero]
  | cons x xs ih => simp [mPk_add, ih]

lemma mPk_vecMulVec (S : ℕ) (u v : Ix → ℚ) :
    mPk S (vecMulVec u v) = pk (367 * S) u * pk S v := by
  rw [mPk, pk, pk, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [vecMulVec_apply, show S * (367 * ixToNat a + ixToNat b) = 367 * S * ixToNat a + S * ixToNat b
    by ring, pow_add]; ring

/-- Sums over the coordinates as sums over their numbers. -/
lemma sum_ix (f : ℕ → ℚ) : ∑ a : Ix, f (ixToNat a) = ∑ k ∈ range 367, f k := by
  rw [← Fin.sum_univ_eq_sum_range, ← ixEquiv.sum_comp]; rfl

/-! ### Pairs -/

namespace NP

@[simp] lemma val_add (x y : NP) : (x.add y).val = x.val + y.val := by
  simp only [val, add]; push_cast; ring

@[simp] lemma val_mul (x y : NP) : (x.mul y).val = x.val * y.val := by
  simp only [val, mul]; push_cast; ring

@[simp] lemma val_smul (c : ℤ) (x : NP) : (NP.smul c x).val = c * x.val := by
  unfold NP.smul val
  split_ifs with h
  · push_cast; rw [Int.toNat_of_nonneg h]; ring
  · push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring

@[simp] lemma val_shl (x : NP) (k : ℕ) : (x.shl k).val = x.val * 2 ^ k := by
  simp only [val, shl, Nat.shiftLeft_eq]; push_cast; ring

@[simp] lemma val_zero : NP.val (0, 0) = 0 := by simp [val]

end NP

/-! ### The combinations -/

/-- `2·Bst` is an integer matrix with entries of absolute value at most `2`. -/
lemma two_BtabS : ∀ j a f, (2 * BtabS j a f).den = 1 ∧ |2 * BtabS j a f| ≤ 2 := by
  decide +kernel

lemma bz_eq (j : Fin 24) (a : Fin 3) (f : Fin 66) : (bz j a f : ℚ) = 2 * BtabS j a f := by
  simp only [bz, f.2, dite_true]
  exact Rat.intCast_num_of_den_eq_one (two_BtabS j a f).1

lemma cvAux_val (S : ℕ) (j : Fin 24) (a : Fin 3) (m : ℕ) :
    (cvAux S j a m).val = ∑ f ∈ range m, bz j a f * 2 ^ (S * (1 + f)) := by
  induction m with
  | zero => simp [cvAux]
  | succ m ih =>
    rw [sum_range_succ, ← ih, cvAux]
    split_ifs with h
    · rw [h]; ring
    · rw [NP.val_add, NP.val_smul]; simp [NP.val]

lemma cvP_eq (S : ℕ) (j : Fin 24) (a : Fin 3) : cvP S j a = cvAux S j a 66 := by
  have hk : 3 * (j : ℕ) + a < 72 := by omega
  simp only [cvP, cvTab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  congr 1 <;> apply Fin.ext <;> simp only [] <;> omega

/-- The vector of a combination (the rows of `2·Bst` for `cv`). -/
noncomputable def VE.ev : VE → Ix → ℚ
  | .e0 => SpherePackingDimensionFour.Capture.e0
  | .al r => alV r
  | .xv i j => XvG (yL Bst) i j
  | .cv j a => (2 : ℚ) • cV Bst j a
  | .add u v => VE.ev u + VE.ev v
  | .smul c u => (c : ℚ) • VE.ev u

lemma pk_e0 (S : ℕ) : pk S e0 = 1 := by rw [e0, pk_single]; simp [ixToNat]

lemma pk_alV (S : ℕ) (r : Fin 24) : pk S (alV r) = 2 ^ (S * (67 + r)) := by
  rw [alV, pk_single]; rfl

lemma pk_XvG (S : ℕ) (i j : Fin 24) : pk S (XvG (yL Bst) i j) = 2 ^ (S * xPos i j) := by
  unfold XvG xPos
  by_cases h : i = j
  · simp only [h, ite_true]; exact pk_alV S j
  · simp only [h, ite_false]
    by_cases h2 : i < j
    · simp only [h2, ite_true, yL, xV, dite_true]; rw [pk_single]; rfl
    · have h3 : j < i := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h)
      simp only [h2, ite_false, yL, xV, h3, dite_true]; rw [pk_single]; rfl

lemma pk_cv (S : ℕ) (j : Fin 24) (a : Fin 3) :
    pk S ((2 : ℚ) • cV Bst j a) = ((cvP S j a).val : ℚ) := by
  rw [cvP_eq, cvAux_val, pk_smul]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun f => (bz j a f : ℚ) * 2 ^ (S * (1 + f))) 66, pk, mul_sum]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, cV, zero_mul, mul_zero, add_zero,
    zero_add, sum_const_zero, bz_eq, Bst]
  refine sum_congr rfl fun f _ => ?_
  simp only [ixToNat]; ring

lemma VE.pkP_val (S : ℕ) (u : VE) : ((u.pkP S).val : ℚ) = pk S u.ev := by
  induction u with
  | e0 => simp [VE.pkP, VE.ev, pk_e0, NP.val]
  | al r => simp [VE.pkP, VE.ev, pk_alV, NP.val]
  | xv i j => simp [VE.pkP, VE.ev, pk_XvG, NP.val]
  | cv j a => simp [VE.pkP, VE.ev, pk_cv]
  | add u v hu hv => simp [VE.pkP, VE.ev, pk_add, hu, hv]
  | smul c u hu => simp [VE.pkP, VE.ev, pk_smul, hu]

lemma VE.mulT_val (S : ℕ) (X : NP) (u : VE) :
    ((u.mulT S X).val : ℚ) = pk (367 * S) u.ev * X.val := by
  induction u with
  | e0 => simp [VE.mulT, VE.ev, pk_e0]
  | al r => simp [VE.mulT, VE.ev, pk_alV]; ring
  | xv i j => simp [VE.mulT, VE.ev, pk_XvG]; ring
  | cv j a => simp [VE.mulT, VE.ev, pk_cv]
  | add u v hu hv => simp [VE.mulT, VE.ev, pk_add, hu, hv]; ring
  | smul c u hu => simp [VE.mulT, VE.ev, pk_smul, hu]; ring

/-- An integer of absolute value at most `β`. -/
def IntLe (x : ℚ) (β : ℕ) : Prop := ∃ z : ℤ, x = z ∧ |z| ≤ β

lemma IntLe.add {x y : ℚ} {b c : ℕ} (hx : IntLe x b) (hy : IntLe y c) : IntLe (x + y) (b + c) := by
  obtain ⟨z, rfl, hz⟩ := hx; obtain ⟨w, rfl, hw⟩ := hy
  exact ⟨z + w, by push_cast; ring, by push_cast; exact (abs_add_le _ _).trans (by linarith)⟩

lemma IntLe.mul {x y : ℚ} {b c : ℕ} (hx : IntLe x b) (hy : IntLe y c) : IntLe (x * y) (b * c) := by
  obtain ⟨z, rfl, hz⟩ := hx; obtain ⟨w, rfl, hw⟩ := hy
  refine ⟨z * w, by push_cast; ring, ?_⟩
  rw [abs_mul]; push_cast
  exact mul_le_mul hz hw (abs_nonneg _) (by positivity)

lemma IntLe.zmul {x : ℚ} {b : ℕ} (c : ℤ) (hx : IntLe x b) : IntLe (c * x) (c.natAbs * b) := by
  have : IntLe (c : ℚ) c.natAbs := ⟨c, rfl, by simp⟩
  exact this.mul hx

lemma IntLe.mono {x : ℚ} {b c : ℕ} (hx : IntLe x b) (h : b ≤ c) : IntLe x c := by
  obtain ⟨z, rfl, hz⟩ := hx; exact ⟨z, rfl, hz.trans (by exact_mod_cast h)⟩

lemma intLe_single {α : Type*} [DecidableEq α] (a b : α) :
    IntLe ((Pi.single a (1 : ℚ) : α → ℚ) b) 1 := by
  by_cases h : b = a
  · subst h; exact ⟨1, by simp, by simp⟩
  · exact ⟨0, by simp [h], by simp⟩

lemma xvG_single (i j : Fin 24) : ∃ x : Ix, XvG (yL Bst) i j = Pi.single x 1 := by
  unfold XvG
  by_cases h : i = j
  · exact ⟨_, by simp only [h, ite_true]; rfl⟩
  · by_cases h2 : i < j
    · exact ⟨_, by simp only [h, h2, ite_true, ite_false, yL, xV, dite_true]; rfl⟩
    · have h3 : j < i := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h)
      exact ⟨_, by simp only [h, h2, ite_false, yL, xV, h3, dite_true]; rfl⟩

lemma VE.ev_intLe (u : VE) (a : Ix) : IntLe (u.ev a) u.bnd := by
  induction u with
  | e0 => exact intLe_single _ _
  | al r => exact intLe_single _ _
  | xv i j =>
    obtain ⟨x, hx⟩ := xvG_single i j
    simp only [VE.ev, VE.bnd, hx]
    exact intLe_single _ _
  | cv j b =>
    simp only [VE.ev, VE.bnd, Pi.smul_apply, smul_eq_mul]
    rcases a with _ | (f | r | p)
    · exact ⟨0, by simp [cV], by simp⟩
    · refine ⟨bz j b f, ?_, ?_⟩
      · rw [bz_eq]; rfl
      · have h := (two_BtabS j b f).2
        rw [← bz_eq] at h; exact_mod_cast h
    · exact ⟨0, by simp [cV], by simp⟩
    · exact ⟨0, by simp [cV], by simp⟩
  | add u v hu hv => exact hu.add hv
  | smul c u hu => exact hu.zmul c

/-! ### Groups -/

/-- The matrix `∑ cᵢ (u vᵢᵗ + vᵢ uᵗ)` of a group, scaled by `K`. -/
noncomputable def grpM (K : ℕ) (g : Grp) : Matrix Ix Ix ℚ :=
  (g.2.map fun x => ((K : ℚ) * x.1) • (vecMulVec g.1.ev x.2.ev + vecMulVec x.2.ev g.1.ev)).sum

/-- The vector `∑ K cᵢ vᵢ`. -/
noncomputable def grpWv (K : ℕ) (l : List (ℚ × VE)) : Ix → ℚ :=
  (l.map fun x => ((K : ℚ) * x.1) • x.2.ev).sum

lemma zc_eq (K : ℕ) (c : ℚ) (h : ((K : ℚ) * c).den = 1) : (zc K c : ℚ) = K * c :=
  Rat.intCast_num_of_den_eq_one h

lemma grpW_val (S K : ℕ) (l : List (ℚ × VE)) (hl : ∀ x ∈ l, ((K : ℚ) * x.1).den = 1) :
    ((grpW S K l).val : ℚ) = pk S (grpWv K l) := by
  induction l with
  | nil => simp [grpW, grpWv, pk_zero]
  | cons x xs ih =>
    simp only [grpW, NP.val_add, NP.val_smul, grpWv, List.map_cons, List.sum_cons, pk_add,
      pk_smul] at ih ⊢
    push_cast
    rw [VE.pkP_val, zc_eq K x.1 (hl x (by simp)), ih fun y hy => hl y (by simp [hy])]

lemma grpWv_intLe (K : ℕ) (l : List (ℚ × VE)) (hl : ∀ x ∈ l, ((K : ℚ) * x.1).den = 1)
    (a : Ix) : IntLe (grpWv K l a) ((l.map fun x => (zc K x.1).natAbs * x.2.bnd).sum) := by
  induction l with
  | nil => exact ⟨0, by simp [grpWv], by simp⟩
  | cons x xs ih =>
    simp only [grpWv, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at ih ⊢
    rw [← zc_eq K x.1 (hl x (by simp))]
    exact ((x.2.ev_intLe a).zmul _).add (ih fun y hy => hl y (by simp [hy]))

/-- A vector with bounded integer entries: its pack plus the offset has its entries as digits. -/
lemma digZ_of_pk (S : ℕ) (hS : 0 < S) (w : Ix → ℚ) (β : ℕ) (hw : ∀ a, IntLe (w a) β)
    (hβ : β < 2 ^ (S - 1)) (W : NP) (hW : (W.val : ℚ) = pk S w) (a : Ix) :
    ((KPack.digZ S (ixToNat a) (W.1 + KPack.offs S 367 - W.2) : ℤ) : ℚ) = w a := by
  choose z hz hzb using hw
  let v : ℕ → ℤ := fun k => z (ixOfNat k)
  have hv : ∀ k < 367, -2 ^ (S - 1) ≤ v k ∧ v k < 2 ^ (S - 1) := fun k _ => by
    have := hzb (ixOfNat k)
    have h2 : ((β : ℕ) : ℤ) < 2 ^ (S - 1) := by exact_mod_cast hβ
    constructor <;> [linarith [neg_abs_le (z (ixOfNat k))]; linarith [le_abs_self (z (ixOfNat k))]]
  have hix : ∀ x : Ix, ixOfNat (ixToNat x) = x := ixOfFin_ixToFin
  have hsum : (W.val : ℤ) = ∑ k ∈ range 367, v k * 2 ^ (S * k) := by
    have h1 : (W.val : ℚ) = ∑ k ∈ range 367, (v k : ℚ) * 2 ^ (S * k) := by
      rw [hW, pk, ← sum_ix (fun k => (v k : ℚ) * 2 ^ (S * k))]
      refine sum_congr rfl fun x _ => ?_
      simp only [v, hix, hz]
    exact_mod_cast h1
  have hnn : 0 ≤ ∑ k ∈ range 367, v k * 2 ^ (S * k) + (KPack.offs S 367 : ℤ) := by
    rw [KPack.offs_eq]; push_cast; rw [← sum_add_distrib]
    refine sum_nonneg fun k hk => ?_
    have := (hv k (mem_range.1 hk)).1
    have : (0 : ℤ) ≤ (v k + 2 ^ (S - 1)) * 2 ^ (S * k) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hM : ((W.1 + KPack.offs S 367 - W.2 : ℕ) : ℤ) =
      ∑ k ∈ range 367, v k * 2 ^ (S * k) + (KPack.offs S 367 : ℤ) := by
    rw [← hsum] at hnn ⊢
    simp only [NP.val] at hnn ⊢
    omega
  have := KPack.digZ_pack S 367 hS v hv (ixToNat a) (ixToNat_lt a) _ hM
  rw [this]; simp only [v, hix, hz]

lemma pk_eq_sum_digits (S : ℕ) (w : Ix → ℚ) (d : ℕ → ℚ) (hd : ∀ a, d (ixToNat a) = w a) :
    pk (367 * S) w = ∑ k ∈ range 367, d k * 2 ^ (367 * S * k) := by
  rw [pk, ← sum_ix (fun k => d k * 2 ^ (367 * S * k))]
  simp only [hd]

lemma spread_val (S W : ℕ) (X : NP) (m : ℕ) :
    ((spread S W X m).val : ℚ) =
      ∑ k ∈ range m, (KPack.digZ S k W : ℚ) * 2 ^ (367 * S * k) * X.val := by
  induction m with
  | zero => simp [spread]
  | succ m ih =>
    rw [sum_range_succ, ← ih, spread]
    split_ifs with h
    · rw [h]; simp
    · simp; ring

lemma mPk_grpM (S K : ℕ) (u : VE) (l : List (ℚ × VE)) :
    mPk S (grpM K (u, l)) =
      pk (367 * S) u.ev * pk S (grpWv K l) + pk (367 * S) (grpWv K l) * pk S u.ev := by
  induction l with
  | nil => simp [grpM, grpWv, mPk_zero, pk_zero]
  | cons x xs ih =>
    simp only [grpM, grpWv, List.map_cons, List.sum_cons, mPk_add, mPk_smul, mPk_vecMulVec,
      pk_add, pk_smul] at ih ⊢
    rw [ih]; ring

lemma grpPk_val (S K : ℕ) (hS : 0 < S) (g : Grp) (hg : grpOK S K g = true) :
    ((grpPk S K g).val : ℚ) = mPk S (grpM K g) := by
  simp only [grpOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨hden, hbnd⟩ := hg
  have hW := grpW_val S K g.2 hden
  have hwi := grpWv_intLe K g.2 hden
  obtain ⟨u, l⟩ := g
  rw [mPk_grpM, grpPk]
  simp only [NP.val_add]
  push_cast
  rw [VE.mulT_val, hW, spread_val,
    pk_eq_sum_digits S (grpWv K l) (fun k => (KPack.digZ S k _ : ℚ))
      (fun a => digZ_of_pk S hS _ _ hwi hbnd _ hW a), VE.pkP_val, sum_mul]

/-- The matrix of a list of groups. -/
noncomputable def grpsM (K : ℕ) (gs : List Grp) : Matrix Ix Ix ℚ := (gs.map (grpM K)).sum

lemma grpsPk_val (S K : ℕ) (hS : 0 < S) (gs : List Grp) (hg : gs.all (grpOK S K) = true) :
    ((grpsPk S K gs).val : ℚ) = mPk S (grpsM K gs) := by
  induction gs with
  | nil => simp [grpsPk, grpsM, mPk_zero]
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hg
    simp only [grpsPk, NP.val_add, grpsM, List.map_cons, List.sum_cons, mPk_add] at ih ⊢
    push_cast
    rw [grpPk_val S K hS g hg.1, ih hg.2]

lemma grpM_intLe (K : ℕ) (u : VE) (l : List (ℚ × VE))
    (hd : ∀ x ∈ l, ((K : ℚ) * x.1).den = 1) (a b : Ix) :
    IntLe (grpM K (u, l) a b) ((l.map fun x => (zc K x.1).natAbs * (2 * u.bnd * x.2.bnd)).sum) := by
  induction l with
  | nil => exact ⟨0, by simp [grpM], by simp⟩
  | cons x xs ih =>
    simp only [grpM, List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul] at ih ⊢
    refine IntLe.add ?_ (ih fun y hy => hd y (by simp [hy]))
    rw [← zc_eq K x.1 (hd x (by simp))]
    have h1 := (u.ev_intLe a).mul (x.2.ev_intLe b)
    have h2 := (x.2.ev_intLe a).mul (u.ev_intLe b)
    refine ((h1.add h2).zmul _).mono (le_of_eq ?_)
    ring

lemma grpsM_intLe (K : ℕ) (gs : List Grp)
    (hg : ∀ g ∈ gs, ∀ x ∈ g.2, ((K : ℚ) * x.1).den = 1) (a b : Ix) :
    IntLe (grpsM K gs a b) (grpsBnd K gs) := by
  induction gs with
  | nil => exact ⟨0, by simp [grpsM], by simp⟩
  | cons g gs ih =>
    simp only [grpsM, List.map_cons, List.sum_cons, Matrix.add_apply, grpsBnd] at ih ⊢
    obtain ⟨u, l⟩ := g
    exact (grpM_intLe K u l (hg (u, l) (by simp)) a b).add
      (ih fun g' hg' => hg g' (by simp [hg']))

/-! ### Reading the entries off the pack -/

lemma sum_ix2 (f : ℕ → ℚ) :
    ∑ a : Ix, ∑ b : Ix, f (367 * ixToNat a + ixToNat b) = ∑ k ∈ range (367 * 367), f k := by
  rw [← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← ixEquiv.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [← ixEquiv.sum_comp]
  refine sum_congr rfl fun b _ => ?_
  simp only [finProdFinEquiv_apply_val]
  congr 1
  simp only [ixEquiv, Equiv.coe_fn_mk, ixToFin]
  ring

/-- **Entries from the pack.** A matrix with integer entries of absolute value at most
`β < 2^(S-1)` has its entries as the signed digits of its pack plus the offset. -/
lemma entry_digit (S : ℕ) (hS : 0 < S) (M : Matrix Ix Ix ℚ) (β : ℕ)
    (hM : ∀ a b, IntLe (M a b) β) (hβ : β < 2 ^ (S - 1)) (N : NP)
    (hN : (N.val : ℚ) = mPk S M) (a b : Ix) :
    M a b = KPack.digZ S (367 * ixToNat a + ixToNat b)
      (N.1 + KPack.offs S (367 * 367) - N.2) := by
  choose z hz hzb using hM
  have hix : ∀ x : Ix, ixOfNat (ixToNat x) = x := ixOfFin_ixToFin
  let v : ℕ → ℤ := fun k => z (ixOfNat (k / 367)) (ixOfNat (k % 367))
  have hvk : ∀ x y : Ix, v (367 * ixToNat x + ixToNat y) = z x y := fun x y => by
    have hy := ixToNat_lt y
    simp only [v]
    rw [show (367 * ixToNat x + ixToNat y) / 367 = ixToNat x by omega,
      show (367 * ixToNat x + ixToNat y) % 367 = ixToNat y by omega, hix, hix]
  have hv : ∀ k < 367 * 367, -2 ^ (S - 1) ≤ v k ∧ v k < 2 ^ (S - 1) := fun k _ => by
    have := hzb (ixOfNat (k / 367)) (ixOfNat (k % 367))
    have h2 : ((β : ℕ) : ℤ) < 2 ^ (S - 1) := by exact_mod_cast hβ
    constructor
    · linarith [neg_abs_le (v k)]
    · linarith [le_abs_self (v k)]
  have hsum : (N.val : ℤ) = ∑ k ∈ range (367 * 367), v k * 2 ^ (S * k) := by
    have h1 : (N.val : ℚ) = ∑ k ∈ range (367 * 367), (v k : ℚ) * 2 ^ (S * k) := by
      rw [hN, mPk, ← sum_ix2 (fun k => (v k : ℚ) * 2 ^ (S * k))]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [hvk, hz]
    exact_mod_cast h1
  have hnn : 0 ≤ ∑ k ∈ range (367 * 367), v k * 2 ^ (S * k) +
      (KPack.offs S (367 * 367) : ℤ) := by
    rw [KPack.offs_eq]; push_cast; rw [← sum_add_distrib]
    refine sum_nonneg fun k hk => ?_
    have := (hv k (mem_range.1 hk)).1
    have : (0 : ℤ) ≤ (v k + 2 ^ (S - 1)) * 2 ^ (S * k) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hMv : ((N.1 + KPack.offs S (367 * 367) - N.2 : ℕ) : ℤ) =
      ∑ k ∈ range (367 * 367), v k * 2 ^ (S * k) + (KPack.offs S (367 * 367) : ℤ) := by
    rw [← hsum] at hnn ⊢
    simp only [NP.val] at hnn ⊢
    omega
  have hk : 367 * ixToNat a + ixToNat b < 367 * 367 := by
    have := ixToNat_lt a; have := ixToNat_lt b; omega
  rw [KPack.digZ_pack S (367 * 367) hS v hv _ hk _ hMv, hvk, hz]

end SpherePackingDimensionFour.Capture
