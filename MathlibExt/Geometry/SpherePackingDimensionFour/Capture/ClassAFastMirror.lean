/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastTiles
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAPackSound

/-!
# Soundness of the fast class A engine: the engine matrix is `K · RM`

The full engine matrix `NH 0 24 Z C E` (`ClassAFastTiles`) is, entry by entry, `K` times the matrix
`RM Bst P D` of `γ − t + ŝG − Q` for the decoded row data `D = E.dec.toD`, as soon as the scaled
constants fit the row (`PZ.fits`, the scale factors of `SC`) and every `Z̃` is a symmetric
`24 × 24` table (`engine_eq_RM`).

The proof reads the columns of the sparse vectors as vectors over `Ix` (`vQ`): a key `< 367` is
a coordinate vector, a key `367 + 3j + a` is the row `(j, a)` of `2·Bst`; the forms `fsp Z n` are
`k_F` times the forms `fV Bst P (nameOf n)`; and each kind of group is matched with its term of
`RM`.
-/

@[expose] public section

open Finset Matrix

namespace SpherePackingDimensionFour.Capture

namespace FastEng

open KPack FastTab

/-! ### Keys as vectors -/

/-- The column vector of a key. -/
def kQ (k : ℕ) : Ix → ℚ := fun a => (keyV k (ixToNat a) : ℚ)

/-- The column vector of a sparse vector. -/
def vQ (u : SV) : Ix → ℚ := fun a => (svV u (ixToNat a) : ℚ)

lemma vQ_nil : vQ [] = 0 := by funext a; simp [vQ, svV]

lemma vQ_cons (x : ℕ × ℤ) (u : SV) : vQ (x :: u) = (x.2 : ℚ) • kQ x.1 + vQ u := by
  funext a; simp [vQ, svV, kQ]

lemma vQ_append (u v : SV) : vQ (u ++ v) = vQ u + vQ v := by
  funext a; simp [vQ, svV, List.map_append, List.sum_append]

lemma ixToNat_ixOfNat (k : ℕ) (hk : k < 367) : ixToNat (ixOfNat k) = k :=
  congrArg Fin.val (ixToFin_ixOfFin ⟨k, hk⟩)

lemma ixOfNat_ixToNat (x : Ix) : ixOfNat (ixToNat x) = x := ixOfFin_ixToFin x

lemma kQ_coord (k : ℕ) (hk : k < 367) : kQ k = Pi.single (ixOfNat k) 1 := by
  funext a
  unfold kQ keyV
  rw [Nat.mod_eq_of_lt (by omega : k < 512)]
  have h0 : (b2S.map fun x => if 1 + x.2.1 = ixToNat a ∧ 367 + x.1 = k then zzI x.2.2 else 0) =
      b2S.map fun _ => 0 := List.map_congr_left fun x _ => by rw [ite_eq_right (by omega)]
  rw [h0]
  simp only [List.map_const', List.sum_replicate, smul_zero, add_zero]
  by_cases h : a = ixOfNat k
  · subst h; simp [ixToNat_ixOfNat k hk]
  · rw [Pi.single_eq_of_ne h, ite_eq_right]
    · simp
    · intro he; exact h (by rw [← he, ixOfNat_ixToNat])

lemma b2D_eq (k f : ℕ) :
    b2D k f = (b2S.map fun x => if x.1 = k ∧ x.2.1 = f then zzI x.2.2 else 0).sum := by
  unfold b2D
  suffices h : ∀ (l : List (ℕ × ℕ × ℕ)) (s : ℤ), l.foldl (fun s x =>
      bif x.1.beq k && x.2.1.beq f then s + zzI x.2.2 else s) s =
        s + (l.map fun x => if x.1 = k ∧ x.2.1 = f then zzI x.2.2 else 0).sum by
    rw [h]; simp
  intro l
  induction l with
  | nil => intro s; simp
  | cons x xs ih =>
    intro s
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    by_cases hx : x.1 = k ∧ x.2.1 = f
    · have : (x.1.beq k && x.2.1.beq f) = true := by
        simp [hx.1, hx.2]
      rw [this, Bool.cond_true, ite_eq_left hx]; ring
    · have : (x.1.beq k && x.2.1.beq f) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h1 : x.1 = k
        · exact Or.inr (nbeq_false fun h2 => hx ⟨h1, h2⟩)
        · exact Or.inl (nbeq_false h1)
      rw [this, Bool.cond_false, ite_eq_right hx]; ring

lemma b2D_spec (j : Fin 24) (a : Fin 3) (f : Fin 66) :
    ((b2D (3 * (j : ℕ) + (a : ℕ)) f : ℤ) : ℚ) = 2 * Bst (j, a) f := by
  match j with
  | ⟨0, _⟩ => exact b2D_spec_0 a f
  | ⟨1, _⟩ => exact b2D_spec_1 a f
  | ⟨2, _⟩ => exact b2D_spec_2 a f
  | ⟨3, _⟩ => exact b2D_spec_3 a f
  | ⟨4, _⟩ => exact b2D_spec_4 a f
  | ⟨5, _⟩ => exact b2D_spec_5 a f
  | ⟨6, _⟩ => exact b2D_spec_6 a f
  | ⟨7, _⟩ => exact b2D_spec_7 a f
  | ⟨8, _⟩ => exact b2D_spec_8 a f
  | ⟨9, _⟩ => exact b2D_spec_9 a f
  | ⟨10, _⟩ => exact b2D_spec_10 a f
  | ⟨11, _⟩ => exact b2D_spec_11 a f
  | ⟨12, _⟩ => exact b2D_spec_12 a f
  | ⟨13, _⟩ => exact b2D_spec_13 a f
  | ⟨14, _⟩ => exact b2D_spec_14 a f
  | ⟨15, _⟩ => exact b2D_spec_15 a f
  | ⟨16, _⟩ => exact b2D_spec_16 a f
  | ⟨17, _⟩ => exact b2D_spec_17 a f
  | ⟨18, _⟩ => exact b2D_spec_18 a f
  | ⟨19, _⟩ => exact b2D_spec_19 a f
  | ⟨20, _⟩ => exact b2D_spec_20 a f
  | ⟨21, _⟩ => exact b2D_spec_21 a f
  | ⟨22, _⟩ => exact b2D_spec_22 a f
  | ⟨23, _⟩ => exact b2D_spec_23 a f
  | ⟨n + 24, h⟩ => omega

lemma kQ_cv (j : Fin 24) (a : Fin 3) : kQ (367 + 3 * (j : ℕ) + (a : ℕ)) = (2 : ℚ) • cV Bst j a := by
  funext x
  have hk : (367 + 3 * (j : ℕ) + (a : ℕ)) % 512 = 367 + 3 * (j : ℕ) + (a : ℕ) :=
    Nat.mod_eq_of_lt (by omega)
  unfold kQ keyV
  rw [hk, ite_eq_right (by have := ixToNat_lt x; omega), zero_add]
  rcases x with _ | (f | (r | p))
  · have : (b2S.map fun y => if 1 + y.2.1 = ixToNat none ∧ 367 + y.1 = 367 + 3 * (j : ℕ) + a
        then zzI y.2.2 else 0) = b2S.map fun _ => 0 :=
      List.map_congr_left fun y _ => by rw [ite_eq_right (by simp only [ixToNat]; omega)]
    rw [this]; simp [cV]
  · have : (b2S.map fun y => if 1 + y.2.1 = ixToNat (some (.inl f)) ∧
        367 + y.1 = 367 + 3 * (j : ℕ) + a then zzI y.2.2 else 0) =
        b2S.map fun y => if y.1 = 3 * (j : ℕ) + a ∧ y.2.1 = (f : ℕ) then zzI y.2.2 else 0 :=
      List.map_congr_left fun y _ => if_congr (by simp only [ixToNat]; omega) rfl rfl
    rw [this, ← b2D_eq, b2D_spec]
    simp [cV, Bst]
  · have : (b2S.map fun y => if 1 + y.2.1 = ixToNat (some (.inr (.inl r))) ∧
        367 + y.1 = 367 + 3 * (j : ℕ) + a then zzI y.2.2 else 0) = b2S.map fun _ => 0 :=
      List.map_congr_left fun y hy => by
        have := (b2S_range y hy).2
        rw [ite_eq_right (by simp only [ixToNat]; omega)]
    rw [this]; simp [cV]
  · have : (b2S.map fun y => if 1 + y.2.1 = ixToNat (some (.inr (.inr p))) ∧
        367 + y.1 = 367 + 3 * (j : ℕ) + a then zzI y.2.2 else 0) = b2S.map fun _ => 0 :=
      List.map_congr_left fun y hy => by
        have := (b2S_range y hy).2
        rw [ite_eq_right (by simp only [ixToNat]; omega)]
    rw [this]; simp [cV]

lemma kQ_ix (x : Ix) : kQ (ixToNat x) = Pi.single x 1 := by
  rw [kQ_coord _ (ixToNat_lt x), ixOfNat_ixToNat]

lemma kQ_e0 : kQ 0 = e0 := kQ_ix none

lemma kQ_al (r : Fin 24) : kQ (67 + (r : ℕ)) = alV r := kQ_ix (some (.inr (.inl r)))

lemma kQ_xPos (i j : Fin 24) : kQ (xPosN i j) = XvG (yL Bst) i j := by
  unfold xPosN XvG
  by_cases h : i = j
  · subst h; simp only [ite_true]; exact kQ_al i
  · have h' : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    rw [ite_eq_right h', ite_eq_right h]
    by_cases h2 : i < j
    · have h2' : (i : ℕ) < j := h2
      rw [ite_eq_left h2', ite_eq_left h2]
      simp only [yL, xV, h2, dite_true]
      exact kQ_ix (some (.inr (.inr ⟨(i, j), h2⟩)))
    · have h3 : j < i := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h)
      have h2' : ¬ (i : ℕ) < j := h2
      rw [ite_eq_right h2', ite_eq_right h2]
      simp only [yL, xV, h3, dite_true]
      exact kQ_ix (some (.inr (.inr ⟨(j, i), h3⟩)))

lemma listRange_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma listRange_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [listRange_sum, Fin.sum_univ_eq_sum_range]

lemma vQ_map {α : Type*} (l : List α) (g : α → ℕ × ℤ) :
    vQ (l.map g) = (l.map fun a => ((g a).2 : ℚ) • kQ (g a).1).sum := by
  induction l with
  | nil => simp [vQ_nil]
  | cons a as ih => simp [vQ_cons, ih]

lemma vQ_flatMap {α : Type*} (l : List α) (g : α → SV) :
    vQ (l.flatMap g) = (l.map fun a => vQ (g a)).sum := by
  induction l with
  | nil => simp [vQ_nil]
  | cons a as ih => simp [List.flatMap_cons, vQ_append, ih]

lemma fu4_eq (j : Fin 24) (a : Fin 3) (k : Fin 24) : (fu4 j a k : ℚ) = 4 * fuQ j a k := by
  simp only [fu4, fuQ, Fin.sum_univ_four]; push_cast; ring

lemma fu4N_eq (j : Fin 24) (a : Fin 3) (k : Fin 24) : fu4N j a k = fu4 j a k := fuN_spec j a k

lemma vQ_utau (c : ℤ) (k j : Fin 24) :
    vQ (utauSV c k j) = (8 * c : ℚ) • utauG (yL Bst) k j := by
  have h3 : ∀ a : Fin 3, kQ (367 + 3 * (j : ℕ) + (a : ℕ)) = (2 : ℚ) • cV Bst j a := kQ_cv j
  have h0 := h3 0; have h1 := h3 1; have h2 := h3 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at h0 h1 h2
  simp only [utauSV, vQ_cons, vQ_nil, add_zero, h0, h1, h2, utauG, Fin.sum_univ_three]
  have e : ∀ a : Fin 3, (fu4N j a k : ℚ) = 4 * fuQ j a k := fun a => by
    rw [fu4N_eq, fu4_eq]
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yL, Pi.mul_apply, Algebra.algebraMap_eq_smul_one,
    Pi.smul_apply, Pi.one_apply, mul_one]
  push_cast
  rw [e0, e1, e2]; ring

lemma vQ_tg (c : ℤ) : vQ (tgSV c) = (c : ℚ) • TG (yL Bst) := by
  rw [tgSV, vQ_map, listRange_sum_fin]
  simp only [TG, yL, smul_sum]
  exact sum_congr rfl fun r _ => by rw [kQ_al r]

lemma ptn_eq (i : Fin 24) : ptn i = (partnerT i : ℕ) := ptN_spec i

lemma vQ_pair2 (c : ℤ) : vQ (pair2SV c) = (2 * c : ℚ) • pairSumG (yL Bst) := by
  rw [pair2SV, vQ_flatMap, listRange_sum_fin]
  simp only [pairSumG, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ptn_eq]
  by_cases h : i < partnerT i
  · have h' : (i : ℕ) < partnerT i := h
    rw [ite_eq_left h', ite_eq_left h]
    simp only [vQ_cons, vQ_nil, add_zero, kQ_al, kQ_xPos]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, yL,
      Algebra.algebraMap_eq_smul_one, Pi.one_apply, mul_one]
    push_cast; ring
  · have h' : ¬ (i : ℕ) < partnerT i := h
    rw [ite_eq_right h', ite_eq_right h, vQ_nil, smul_zero]

/-- **The forms.** `fsp Z n` is `k_F` times the form `F_{nameOf n}`, when `Z` fits `P`. -/
theorem vQ_fsp (Z : PZ) (P : RowPQ) (hZ : Z.fits P) (n : ℕ) :
    vQ (fsp Z n) = ((8 * Z.k8 : ℕ) : ℚ) • fV Bst P (nameOf n) := by
  obtain ⟨hc, hd, hah, hal, htl, hr2, hsm⟩ := hZ
  have ai : kQ (67 + n / 24 % 24) = alV (fin24 (n / 24)) := kQ_al (fin24 (n / 24))
  have aj : kQ (67 + n % 24) = alV (fin24 n) := kQ_al (fin24 n)
  have ap : kQ (67 + ptn (n % 24)) = alV (partnerT (fin24 n)) := by
    rw [show ptn (n % 24) = (partnerT (fin24 n) : ℕ) from ptn_eq (fin24 n)]
    exact kQ_al (partnerT (fin24 n))
  have a0 : kQ 67 = alV 0 := kQ_al 0
  have xij : kQ (xPosN (n / 24 % 24) (n % 24)) = XvG (yL Bst) (fin24 (n / 24)) (fin24 n) :=
    kQ_xPos (fin24 (n / 24)) (fin24 n)
  have xjp : kQ (xPosN (n % 24) (ptn (n % 24))) =
      XvG (yL Bst) (fin24 n) (partnerT (fin24 n)) := by
    rw [show ptn (n % 24) = (partnerT (fin24 n) : ℕ) from ptn_eq (fin24 n)]
    exact kQ_xPos (fin24 n) (partnerT (fin24 n))
  have uij : ∀ c, vQ (utauSV c (n / 24 % 24) (n % 24)) =
      (8 * c : ℚ) • utauG (yL Bst) (fin24 (n / 24)) (fin24 n) := fun c =>
    vQ_utau c (fin24 (n / 24)) (fin24 n)
  have uji : ∀ c, vQ (utauSV c (n % 24) (n / 24 % 24)) =
      (8 * c : ℚ) • utauG (yL Bst) (fin24 n) (fin24 (n / 24)) := fun c =>
    vQ_utau c (fin24 n) (fin24 (n / 24))
  unfold fsp nameOf
  simp only
  generalize n / 576 = m
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [vQ_cons, vQ_append, vQ_nil, add_zero, kQ_e0, ai, aj, ap, a0, xij, xjp, uij, uji,
      vQ_tg, vQ_pair2, fV] <;>
    funext x <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    push_cast <;>
    first
    | (rw [← hc]; push_cast; ring)
    | (rw [← hd]; push_cast; ring)
    | (rw [← hah]; push_cast; ring)
    | (rw [← hal]; push_cast; ring)
    | (rw [← htl]; push_cast; ring)
    | (rw [← hr2]; push_cast; ring)
    | (rw [← hsm]; push_cast; ring)
    | ring

end FastEng

end SpherePackingDimensionFour.Capture
