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
`24 × 24` table (`NM_eq`).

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
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yL, Pi.mul_apply,
      Algebra.algebraMap_eq_smul_one,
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

/-! ### The `Z̃` vectors -/

lemma getD_cons_succ' {α : Type*} (x : α) (xs : List α) (i : ℕ) (d : α) :
    (x :: xs).getD (i + 1) d = xs.getD i d := by simp

lemma getD_cons_zero' {α : Type*} (x : α) (xs : List α) (d : α) : (x :: xs).getD 0 d = x := by
  simp

lemma zF_sum (lo hi b : ℕ) : ∀ (n : ℕ) (rs ss : List (List ℕ)) (ps : List ℕ),
    rs.length = n → ss.length = n → ps.length = n →
    zF lo hi rs ss ps b = ∑ i ∈ range n, (if lo ≤ ps.getD i 0 ∧ ps.getD i 0 < hi then
      segF (rs.getD i []) (ss.getD i []) (rowBase (ps.getD i 0)) b +
        (if b = 67 + ps.getD i 0 then zzI (diagOf (rs.getD i []) (ss.getD i []) 0) else 0)
      else 0)
  | 0, [], [], [], _, _, _ => rfl
  | n + 1, r :: rs, s :: ss, p :: ps, h1, h2, h3 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
    rw [sum_range_succ', zF, zF_sum lo hi b n rs ss ps h1 h2 h3]
    simp only [getD_cons_succ', getD_cons_zero']
    ring

lemma segF_sum (base b : ℕ) : ∀ (n : ℕ) (zs ss : List ℕ), zs.length = n → ss.length = n →
    segF zs ss base b = ∑ j ∈ range n, (if 2 ≤ ss.getD j 0 ∧ b = base + (ss.getD j 0 - 2) then
      2 * zzI (zs.getD j 0) else 0)
  | 0, [], [], _, _ => rfl
  | n + 1, z :: zs, s :: ss, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    rw [sum_range_succ', segF, segF_sum base b n zs ss h1 h2]
    simp only [getD_cons_succ', getD_cons_zero']
    ring

lemma diagOf_none : ∀ (zs ss : List ℕ) (d : ℕ), (∀ s ∈ ss, s ≠ 1) → diagOf zs ss d = d
  | [], _, _, _ => by cases ‹List ℕ› <;> rfl
  | _ :: _, [], _, _ => rfl
  | z :: zs, s :: ss, d, h => by
    rw [diagOf, ite_eq_right (h s (by simp))]
    exact diagOf_none zs ss d fun s' hs' => h s' (by simp [hs'])

lemma diagOf_unique : ∀ (n : ℕ) (zs ss : List ℕ) (d i : ℕ), zs.length = n → ss.length = n →
    i < n → (∀ j < n, ss.getD j 0 = 1 ↔ j = i) → diagOf zs ss d = zs.getD i 0
  | 0, _, _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, z :: zs, s :: ss, d, i, h1, h2, hi, hu => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    rcases i with _ | i
    · have hs : s = 1 := by simpa using (hu 0 (by omega)).2 rfl
      rw [diagOf, ite_eq_left hs, getD_cons_zero']
      refine diagOf_none zs ss z fun s' hs' he => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
      have := (hu (j + 1) (by omega)).1 (by simpa [List.getD_eq_getElem?_getD, hj] using he)
      omega
    · have hs : s ≠ 1 := fun he => by
        have := (hu 0 (by omega)).1 (by simpa using he); omega
      rw [diagOf, ite_eq_right hs, getD_cons_succ']
      exact diagOf_unique n zs ss d i h1 h2 (by omega) fun j hj => by
        have := hu (j + 1) (by omega); simp only [getD_cons_succ'] at this; omega
  | n + 1, [], _, _, _, h1, _, _, _ => by simp at h1
  | n + 1, _ :: _, [], _, _, _, h2, _, _ => by simp at h2

/-- The permutations: `24` labels `< 24`, without repetition. -/
lemma g0Tab_ok : ∀ k < g0Tab.length, (g0Tab.getD k []).length = 24 ∧
    (∀ i < 24, (g0Tab.getD k []).getD i 0 < 24) ∧
    ∀ i < 24, ∀ j < 24, (g0Tab.getD k []).getD i 0 = (g0Tab.getD k []).getD j 0 → i = j := by
  decide +kernel

lemma xPos_slot : ∀ a < 24, ∀ c < 24, a < c → rowBase a + (c - a + 1 - 2) = xPosN a c := by
  decide +kernel

lemma xPosN_symm (a c : ℕ) : xPosN a c = xPosN c a := by
  unfold xPosN; split_ifs <;> omega

lemma xPosN_diag (a : ℕ) : xPosN a a = 67 + a := by simp [xPosN]

lemma slotOf_len (pl : List ℕ) : (slotOf pl).length = 24 := by simp [slotOf]

lemma slotOf_row (pl : List ℕ) (i : ℕ) (hi : i < 24) : ((slotOf pl).getD i []).length = 24 ∧
    ∀ j < 24, ((slotOf pl).getD i []).getD j 0 = if j = i then 1 else
      if pl.getD i 0 < pl.getD j 0 then pl.getD j 0 - pl.getD i 0 + 1 else 0 := by
  simp only [slotOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, List.length_map, List.length_range, true_and]
  intro j hj
  simp only [List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- **The `Z̃` columns.** For a permutation of the table and a symmetric `24 × 24` table of codes,
the engine's `Z̃` columns are `∑ᵢⱼ Z̃ᵢⱼ [b = X_{pᵢ pⱼ}]`. -/
theorem zF_full (pl : List ℕ) (hl : pl.length = 24) (hp : ∀ i < 24, pl.getD i 0 < 24)
    (hinj : ∀ i < 24, ∀ j < 24, pl.getD i 0 = pl.getD j 0 → i = j)
    (rs : List (List ℕ)) (hr : rs.length = 24) (hr2 : ∀ i < 24, (rs.getD i []).length = 24)
    (hsym : ∀ i < 24, ∀ j < 24, (rs.getD i []).getD j 0 = (rs.getD j []).getD i 0) (b : ℕ) :
    zF 0 24 rs (slotOf pl) pl b = ∑ i ∈ range 24, ∑ j ∈ range 24,
      zzI ((rs.getD i []).getD j 0) * (if b = xPosN (pl.getD i 0) (pl.getD j 0) then 1 else 0) := by
  set R : ℕ → ℕ → ℤ := fun i j => zzI ((rs.getD i []).getD j 0) with hR
  set X : ℕ → ℕ → ℤ := fun i j => if b = xPosN (pl.getD i 0) (pl.getD j 0) then 1 else 0 with hX
  have hRs : ∀ i < 24, ∀ j < 24, R j i = R i j := fun i hi j hj => by simp only [hR, hsym j hj i hi]
  have hXs : ∀ i j, X j i = X i j := fun i j => by simp only [hX, xPosN_symm]
  rw [zF_sum 0 24 b 24 rs (slotOf pl) pl hr (slotOf_len pl) hl]
  have hrow : ∀ i ∈ range 24, (if 0 ≤ pl.getD i 0 ∧ pl.getD i 0 < 24 then
      segF (rs.getD i []) ((slotOf pl).getD i []) (rowBase (pl.getD i 0)) b +
        (if b = 67 + pl.getD i 0 then zzI (diagOf (rs.getD i []) ((slotOf pl).getD i []) 0)
          else 0) else 0) =
      R i i * X i i + ∑ j ∈ range 24, (if pl.getD i 0 < pl.getD j 0 then 2 * (R i j * X i j)
        else 0) := by
    intro i hi
    have hi' := mem_range.1 hi
    obtain ⟨hsl, hsv⟩ := slotOf_row pl i hi'
    rw [ite_eq_left ⟨Nat.zero_le _, hp i hi'⟩, segF_sum _ b 24 _ _ (hr2 i hi') hsl,
      diagOf_unique 24 _ _ 0 i (hr2 i hi') hsl hi' fun j hj => by
        rw [hsv j hj]
        by_cases hji : j = i
        · simp [hji]
        · rw [ite_eq_right hji]
          refine ⟨fun h => ?_, fun h => absurd h hji⟩
          split_ifs at h
          omega]
    rw [add_comm]
    congr 1
    · simp only [hR, hX, xPosN_diag]; split_ifs <;> ring
    · refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [hsv j hj']
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right hji]
        by_cases hlt : pl.getD i 0 < pl.getD j 0
        · rw [ite_eq_left hlt, ite_eq_left hlt,
            xPos_slot _ (hp i hi') _ (hp j hj') hlt]
          simp only [hR, hX]
          split_ifs <;> omega
        · rw [ite_eq_right hlt, ite_eq_right hlt]; simp
  rw [sum_congr rfl hrow, sum_add_distrib]
  -- split the full double sum into the diagonal and the two triangles
  have hsplit : ∀ i ∈ range 24, ∑ j ∈ range 24, R i j * X i j = R i i * X i i +
      ∑ j ∈ range 24, (if pl.getD i 0 < pl.getD j 0 then R i j * X i j else 0) +
      ∑ j ∈ range 24, (if pl.getD j 0 < pl.getD i 0 then R i j * X i j else 0) := by
    intro i hi
    have hi' := mem_range.1 hi
    have : ∀ j ∈ range 24, R i j * X i j = (if j = i then R i j * X i j else 0) +
        ((if pl.getD i 0 < pl.getD j 0 then R i j * X i j else 0) +
          (if pl.getD j 0 < pl.getD i 0 then R i j * X i j else 0)) := by
      intro j hj
      have hj' := mem_range.1 hj
      by_cases hji : j = i
      · subst hji; simp
      · have hne : pl.getD i 0 ≠ pl.getD j 0 := fun h => hji (hinj i hi' j hj' h).symm
        rcases lt_or_gt_of_ne hne with h | h
        · rw [ite_eq_right hji, ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring
        · rw [ite_eq_right hji, ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_ite_eq' (range 24) i,
      ite_eq_left hi, add_assoc]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
  have hswap : ∑ i ∈ range 24, ∑ j ∈ range 24,
      (if pl.getD j 0 < pl.getD i 0 then R i j * X i j else 0) =
      ∑ i ∈ range 24, ∑ j ∈ range 24,
        (if pl.getD i 0 < pl.getD j 0 then R i j * X i j else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [hRs i (mem_range.1 hi) j (mem_range.1 hj), hXs]
  rw [hswap, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-! ### Matching the groups with the terms of `RM` -/

/-- The scaled data fit the row: the constants of `PZ`, the scale `K` and the factors of `SC`,
and every `Z̃` term reads a symmetric `24 × 24` table through a permutation of the table. -/
structure RowFits (P : RowPQ) (Z : PZ) (C : SC) (E : RowEnc) : Prop where
  pz : Z.fits P
  K_pos : 0 < C.K
  zG : (C.zG : ℚ) = C.K * P.gamma
  zS : (C.zS : ℚ) = C.K * P.s
  zS4 : 4 * (C.zS4 : ℚ) = C.K * P.s
  qP : C.qP * E.dP * (8 * Z.k8) ^ 2 = C.K
  qZ : C.qZ * E.dZ * (8 * Z.k8) = C.K
  qC : C.qC * E.dC = C.K
  qL : 16 * C.qL * E.dL = C.K
  perm : ∀ z ∈ E.zs, z.2.1 < g0Tab.length
  zlen : ∀ z ∈ E.zs, (E.zt.getD z.2.2 []).length = 24 ∧
    ∀ i < 24, ((E.zt.getD z.2.2 []).getD i []).length = 24
  zsym : ∀ z ∈ E.zs, ∀ i < 24, ∀ j < 24,
    ((E.zt.getD z.2.2 []).getD i []).getD j 0 = ((E.zt.getD z.2.2 []).getD j []).getD i 0

lemma lsum_apply {α : Type*} (l : List α) (f : α → Matrix Ix Ix ℚ) (a b : Ix) :
    (l.map f).sum a b = (l.map fun x => f x a b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma vsum_apply {α : Type*} (l : List α) (f : α → Ix → ℚ) (a : Ix) :
    (l.map f).sum a = (l.map fun x => f x a).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma lsum_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

lemma lsum_smul {α : Type*} (c : ℚ) (l : List α) (f : α → Matrix Ix Ix ℚ) :
    c • (l.map f).sum = (l.map fun x => c • f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [smul_add, ih]

/-- The matrix of the engine's groups, over `Ix`. -/
noncomputable def NM (Z : PZ) (C : SC) (E : RowEnc) : Matrix Ix Ix ℚ :=
  ((otherGrps C E).map fun g => vecMulVec (vQ g.1) (vQ g.2)).sum +
  (E.pg.map fun g => vecMulVec (vQ (fsp Z g.1))
    ((g.2.map fun x => ((-(zzI x.2 * C.qP) : ℤ) : ℚ) • vQ (fsp Z x.1)).sum)).sum +
  (E.zs.map fun z => vecMulVec (vQ (fsp Z z.1))
    (fun b => -(C.qZ : ℚ) * (zFull E 0 24 z (ixToNat b) : ℚ))).sum

lemma NH_NM (Z : PZ) (C : SC) (E : RowEnc) (a b : Ix) :
    (NH 0 24 Z C E (ixToNat a) (ixToNat b) : ℚ) = NM Z C E a b := by
  unfold NH NM
  simp only [Matrix.add_apply, lsum_apply, vecMulVec_apply, vsum_apply, Pi.smul_apply,
    smul_eq_mul, vQ, Int.cast_add, Int.cast_list_sum, List.map_map, Function.comp_def,
    Int.cast_mul, Int.cast_neg, Int.cast_natCast]

lemma prods_part (P : RowPQ) (Z : PZ) (C : SC) (E : RowEnc) (hf : RowFits P Z C E) :
    (E.pg.map fun g => vecMulVec (vQ (fsp Z g.1))
      ((g.2.map fun x => ((-(zzI x.2 * C.qP) : ℤ) : ℚ) • vQ (fsp Z x.1)).sum)).sum =
    -(C.K : ℚ) • (E.dec.toD.prods.map fun x =>
      x.2.2 • vecMulVec (fV Bst P x.1) (fV Bst P x.2.1)).sum := by
  have hK : (C.K : ℚ) = C.qP * E.dP * (8 * Z.k8) ^ 2 := by exact_mod_cast hf.qP.symm
  have hdP : (E.dP : ℚ) ≠ 0 := by
    intro h
    have : (0 : ℚ) < C.K := by exact_mod_cast hf.K_pos
    rw [hK, h] at this; simp at this
  simp only [RowEnc.dec, RowDataG.toD, lsum_flatMap, List.map_map, Function.comp_def,
    lsum_smul]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  ext a b
  simp only [vecMulVec_apply, vsum_apply, lsum_apply, Pi.smul_apply, smul_eq_mul,
    vQ_fsp Z P hf.pz]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  simp only [mkQ, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  push_cast
  rw [hK]
  field_simp

lemma keyV_coord (k B : ℕ) (hk : k < 367) : keyV k B = if B = k then 1 else 0 := by
  unfold keyV
  rw [Nat.mod_eq_of_lt (by omega : k < 512)]
  have h0 : (b2S.map fun x => if 1 + x.2.1 = B ∧ 367 + x.1 = k then zzI x.2.2 else 0) =
      b2S.map fun _ => 0 := List.map_congr_left fun x _ => by rw [ite_eq_right (by omega)]
  rw [h0]; simp

lemma slotL_getD (k : ℕ) (hk : k < g0Tab.length) : slotL.getD k [] = slotOf (g0Tab.getD k []) := by
  rw [slotL_eq, slotTab]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some]

/-- **The `Z̃` vector** of a term is `d_Z` times its `zval` vector. -/
theorem zvec_eq (E : RowEnc) (z : ℕ × ℕ × ℕ) (hk : z.2.1 < g0Tab.length)
    (hlen : (E.zt.getD z.2.2 []).length = 24 ∧
      ∀ i < 24, ((E.zt.getD z.2.2 []).getD i []).length = 24)
    (hsym : ∀ i < 24, ∀ j < 24,
      ((E.zt.getD z.2.2 []).getD i []).getD j 0 = ((E.zt.getD z.2.2 []).getD j []).getD i 0)
    (hdZ : (E.dZ : ℚ) ≠ 0) :
    (fun b => (zFull E 0 24 z (ixToNat b) : ℚ)) =
      (E.dZ : ℚ) • zvalG (yL Bst) (g0P z.2.1) (E.zf z.2.2) := by
  obtain ⟨hl, hp, hinj⟩ := g0Tab_ok z.2.1 hk
  funext b
  unfold zFull
  rw [slotL_getD z.2.1 hk, zF_full _ hl hp hinj _ hlen.1 hlen.2 hsym]
  simp only [zvalG, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply,
    Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, mul_one]
  rw [mul_sum]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range 24, (zzI (((E.zt.getD z.2.2 []).getD i
    []).getD j 0) : ℚ) * (if ixToNat b = xPosN ((g0Tab.getD z.2.1 []).getD i 0)
      ((g0Tab.getD z.2.1 []).getD j 0) then 1 else 0))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => (zzI (((E.zt.getD z.2.2 []).getD i
    []).getD j 0) : ℚ) * (if ixToNat b = xPosN ((g0Tab.getD z.2.1 []).getD i 0)
      ((g0Tab.getD z.2.1 []).getD j 0) then 1 else 0)), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : ∀ m : Fin 24, ((g0P z.2.1 m : Fin 24) : ℕ) = (g0Tab.getD z.2.1 []).getD m 0 :=
    fun m => Nat.mod_eq_of_lt (hp m m.2)
  rw [← kQ_xPos, kQ, keyV_coord _ _ (xPosN_lt (g0P z.2.1 i).2 (g0P z.2.1 j).2), e, e]
  simp only [RowEnc.zf, mkQ]
  field_simp
  push_cast
  ring

lemma zs_part (P : RowPQ) (Z : PZ) (C : SC) (E : RowEnc) (hf : RowFits P Z C E) :
    (E.zs.map fun z => vecMulVec (vQ (fsp Z z.1))
      (fun b => -(C.qZ : ℚ) * (zFull E 0 24 z (ixToNat b) : ℚ))).sum =
    -(C.K : ℚ) • (E.dec.toD.zs.map fun z =>
      vecMulVec (fV Bst P z.1) (zvalG (yL Bst) z.2.1 z.2.2)).sum := by
  have hK : (C.K : ℚ) = C.qZ * E.dZ * (8 * Z.k8) := by exact_mod_cast hf.qZ.symm
  have hdZ : (E.dZ : ℚ) ≠ 0 := by
    intro h
    have : (0 : ℚ) < C.K := by exact_mod_cast hf.K_pos
    rw [hK, h] at this; simp at this
  simp only [RowEnc.dec, RowDataG.toD, List.map_map, Function.comp_def, lsum_smul]
  refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
  have hv : (fun b => -(C.qZ : ℚ) * (zFull E 0 24 z (ixToNat b) : ℚ)) =
      (-(C.qZ : ℚ)) • fun b => (zFull E 0 24 z (ixToNat b) : ℚ) := by
    funext b; simp
  rw [hv, zvec_eq E z (hf.perm z hz) (hf.zlen z hz) (hf.zsym z hz) hdZ, vQ_fsp Z P hf.pz,
    smul_vecMulVec, vecMulVec_smul, vecMulVec_smul, smul_smul, smul_smul, hK]
  congr 1
  push_cast
  ring

/-! #### The metric and the constant terms -/

lemma o_const (c : ℤ) : vecMulVec (vQ [(0, 1)]) (vQ [(0, c)]) = (c : ℚ) • vecMulVec e0 e0 := by
  simp only [vQ_cons, vQ_nil, add_zero, kQ_e0, Int.cast_one, one_smul, vecMulVec_smul]

lemma o_tg (K : ℕ) : vecMulVec (vQ (tgSV 1)) (vQ [(0, -(K : ℤ))]) =
    -(K : ℚ) • vecMulVec (TG (yL Bst)) e0 := by
  simp only [vQ_tg, vQ_cons, vQ_nil, add_zero, kQ_e0, Int.cast_one, one_smul, vecMulVec_smul]
  push_cast; rfl

lemma o_al (c : ℤ) : ((List.range 24).map fun r => vecMulVec (vQ [(67 + r, 1)])
    (vQ [(67 + r, c)])).sum = (c : ℚ) • ∑ r, vecMulVec (alV r) (alV r) := by
  rw [listRange_sum_fin, smul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [vQ_cons, vQ_nil, add_zero, kQ_al, Int.cast_one, one_smul, vecMulVec_smul]

lemma sum_range_three_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (3 * n), f k = ∑ j ∈ range n, (f (3 * j) + f (3 * j + 1) + f (3 * j + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    simp only [add_assoc]

lemma o_cv (c : ℤ) : ((List.range 72).map fun k => vecMulVec (vQ [(367 + k, 1)])
    (vQ [(367 + k, c)])).sum = (4 * c : ℚ) • ∑ r, ∑ a, vecMulVec (cV Bst r a) (cV Bst r a) := by
  rw [listRange_sum, show 72 = 3 * 24 by rfl, sum_range_three_mul, ← Fin.sum_univ_eq_sum_range,
    smul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_three]
  have h := kQ_cv r
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at h0 h1 h2
  simp only [vQ_cons, vQ_nil, add_zero, Int.cast_one, ← add_assoc, h0, h1, h2,
    smul_add, vecMulVec_smul, smul_vecMulVec, smul_smul]
  rw [show (c : ℚ) * 2 * (1 * 2) = 4 * c by ring]

lemma kQ_apply (k : ℕ) (hk : k < 367) (a : Ix) : kQ k a = if ixToNat a = k then 1 else 0 := by
  simp only [kQ, keyV_coord k _ hk]; split_ifs <;> simp

lemma ixToNat_inj {a b : Ix} (h : ixToNat a = ixToNat b) : a = b := by
  rw [← ixOfNat_ixToNat a, h, ixOfNat_ixToNat]

lemma o_pairs (c : ℤ) : ((List.range 276).map fun p => vecMulVec (vQ [(91 + p, 1)])
    (vQ [(91 + p, c)])).sum =
    (c : ℚ) • ∑ i, ∑ j, if i < j then vecMulVec (xV i j) (xV i j) else 0 := by
  ext a b
  rw [listRange_sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hL : ∀ p ∈ range 276, vecMulVec (vQ [(91 + p, 1)]) (vQ [(91 + p, c)]) a b =
      (c : ℚ) * ((if ixToNat a = 91 + p then 1 else 0) * (if ixToNat b = 91 + p then 1 else 0)) :=
    fun p hp => by
      have hp' : 91 + p < 367 := by have := mem_range.1 hp; omega
      simp only [vQ_cons, vQ_nil, add_zero, vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, kQ_apply _ hp', Int.cast_one, one_mul]
      ring
  rw [sum_congr rfl hL, ← mul_sum]
  congr 1
  simp only [Matrix.sum_apply]
  have nonpair : ∀ a : Ix, ixToNat a < 91 → (∀ i j : Fin 24, ∀ h : i < j,
      a ≠ some (.inr (.inr ⟨(i, j), h⟩))) →
      ∑ p ∈ range 276, (if ixToNat a = 91 + p then (1 : ℚ) else 0) *
        (if ixToNat b = 91 + p then 1 else 0) =
      ∑ i, ∑ j, if i < j then vecMulVec (xV i j) (xV i j) a b else 0 := by
    intro a ha hne
    rw [sum_eq_zero fun p _ => by rw [ite_eq_right (by omega), zero_mul]]
    refine (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_).symm
    split_ifs with h
    · simp only [vecMulVec_apply, xV, h, dite_true]
      rw [Pi.single_eq_of_ne (hne i j h), zero_mul]
    · rfl
  rcases a with _ | (f | (r | ⟨⟨i0, j0⟩, h0⟩))
  · exact nonpair _ (by simp [ixToNat]) fun i j h => by simp
  · exact nonpair _ (by simp only [ixToNat]; omega) fun i j h => by simp
  · exact nonpair _ (by simp only [ixToNat]; omega) fun i j h => by simp
  · set A : Ix := some (Sum.inr (Sum.inr ⟨(i0, j0), h0⟩)) with hA
    have hAn : ixToNat A = 91 + pairIdx i0 j0 := rfl
    have hlt : pairIdx i0 j0 < 276 := by have := ixToNat_lt A; omega
    rw [sum_eq_single (pairIdx i0 j0)
      (fun p _ hp => by rw [hAn, ite_eq_right (by omega), zero_mul])
      (fun h => absurd (mem_range.2 hlt) h), hAn, ite_eq_left rfl, one_mul]
    rw [sum_eq_single i0 (fun i _ hi => sum_eq_zero fun j _ => ?_) (by simp),
      sum_eq_single j0 (fun j _ hj => ?_) (by simp), ite_eq_left h0]
    · simp only [vecMulVec_apply, xV, h0, dite_true, Pi.single_apply, hA, ite_true, one_mul]
      by_cases hb : b = A
      · rw [ite_eq_left hb, ite_eq_left (by rw [hb, hAn])]
      · rw [ite_eq_right hb, ite_eq_right (fun h' => hb (ixToNat_inj (h'.trans hAn.symm)))]
    · split_ifs with h
      · simp only [vecMulVec_apply, xV, h, dite_true, Pi.single_apply, hA]
        rw [ite_eq_right (by simp; omega), zero_mul]
      · rfl
    · split_ifs with h
      · simp only [vecMulVec_apply, xV, h, dite_true, Pi.single_apply, hA]
        rw [ite_eq_right (by simp; omega), zero_mul]
      · rfl

/-! #### The Cauchy–Schwarz terms and the relations -/

lemma o_cs (C : SC) (E : RowEnc) (hK : (C.K : ℚ) = C.qC * E.dC) (hdC : (E.dC : ℚ) ≠ 0) :
    ((E.cs.flatMap fun w => let i := w.1 % 24; let j := w.2.1 % 24; let c := zzI w.2.2 * C.qC
      [([(67 + i, 1)], [(67 + j, -c)]), ([(xPosN i j, 1)], [(xPosN i j, c)])]).map
        fun g => vecMulVec (vQ g.1) (vQ g.2)).sum =
    -(C.K : ℚ) • (E.dec.toD.cs.map fun w => w.2.2 • (vecMulVec (alV w.1) (alV w.2.1) -
      vecMulVec (XvG (yL Bst) w.1 w.2.1) (XvG (yL Bst) w.1 w.2.1))).sum := by
  simp only [RowEnc.dec, RowDataG.toD, lsum_flatMap, List.map_map, Function.comp_def, lsum_smul]
  refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
  have ai : kQ (67 + w.1 % 24) = alV (fin24 w.1) := kQ_al (fin24 w.1)
  have aj : kQ (67 + w.2.1 % 24) = alV (fin24 w.2.1) := kQ_al (fin24 w.2.1)
  have xx : kQ (xPosN (w.1 % 24) (w.2.1 % 24)) = XvG (yL Bst) (fin24 w.1) (fin24 w.2.1) :=
    kQ_xPos (fin24 w.1) (fin24 w.2.1)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, vQ_cons, vQ_nil,
    ai, aj, xx, Int.cast_one, one_smul, vecMulVec_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
    mkQ, hK]
  push_cast
  field_simp
  ring

lemma ff4_eq (i : Fin 24) (a : Fin 3) (j : Fin 24) (b : Fin 3) :
    (ff4N i a j b : ℚ) = 4 * ffQ i a j b := by
  rw [show ff4N i a j b = ff4 i a j b from ffN_spec i a j b]
  simp only [ff4, ffQ, Fin.sum_univ_four]; push_cast; ring

lemma uu4_eq (i j : Fin 24) : (uu4N i j : ℚ) = 4 * uuQ i j := by
  rw [show uu4N i j = uu4 i j from uuN_spec i j]
  simp only [uu4, uuQ, Fin.sum_univ_four]; push_cast; ring

lemma o_lk (C : SC) (E : RowEnc) (hK : (C.K : ℚ) = 16 * C.qL * E.dL) (hdL : (E.dL : ℚ) ≠ 0) :
    ((E.lk.flatMap fun l => let i := l.1 % 24; let j := l.2.1 % 24; let z := zzI l.2.2 * C.qL
      if i = j then
        ([(67 + i, 1)], [(0, -(16 * z)), (67 + i, 4 * z)]) ::
          (List.range 3).map fun a => ([(367 + 3 * i + a, 1)], [(367 + 3 * i + a, 4 * z)])
      else
        [([(xPosN i j, 1)], [(0, -(16 * z))]), ([(67 + j, 1)], utauSV (-z) j i),
          ([(67 + i, 1)], utauSV (-z) i j ++ [(67 + j, z * uu4N i j)])] ++
        (List.range 3).map fun a => ([(367 + 3 * i + a, 1)],
          (List.range 3).map fun b => (367 + 3 * j + b, z * ff4N i a j b))).map
        fun g => vecMulVec (vQ g.1) (vQ g.2)).sum =
    -(C.K : ℚ) • (E.dec.toD.links.map fun l => l.2.2 • linkM Bst l.1 l.2.1).sum := by
  simp only [RowEnc.dec, RowDataG.toD, lsum_flatMap, List.map_map, Function.comp_def, lsum_smul]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  have hz : (C.K : ℚ) * mkQ l.2.2 E.dL = 16 * ((zzI l.2.2 * C.qL : ℤ) : ℚ) := by
    simp only [mkQ, hK]; push_cast; field_simp
  rw [smul_smul, neg_mul, hz]
  have ai : kQ (67 + l.1 % 24) = alV (fin24 l.1) := kQ_al (fin24 l.1)
  have aj : kQ (67 + l.2.1 % 24) = alV (fin24 l.2.1) := kQ_al (fin24 l.2.1)
  have ci : ∀ a : Fin 3, kQ (367 + 3 * (l.1 % 24) + (a : ℕ)) = (2 : ℚ) • cV Bst (fin24 l.1) a :=
    kQ_cv (fin24 l.1)
  have cj : ∀ a : Fin 3, kQ (367 + 3 * (l.2.1 % 24) + (a : ℕ)) =
      (2 : ℚ) • cV Bst (fin24 l.2.1) a := kQ_cv (fin24 l.2.1)
  set z : ℤ := zzI l.2.2 * C.qL with hzd
  by_cases h : l.1 % 24 = l.2.1 % 24
  · have hF : fin24 l.1 = fin24 l.2.1 := Fin.ext h
    simp only [h, ↓reduceIte, linkM, hF, List.map_cons, List.sum_cons, listRange_sum_fin,
      List.map_map, Function.comp_def,
      Fin.sum_univ_three, vQ_cons, vQ_nil, add_zero, aj, cj, kQ_e0, Int.cast_one, one_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
      smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    push_cast
    ring
  · have hF : fin24 l.1 ≠ fin24 l.2.1 := fun e => h (congrArg Fin.val e)
    have u1 : vQ (utauSV (-z) (l.2.1 % 24) (l.1 % 24)) =
        (8 * (-z : ℤ) : ℚ) • utauG (yL Bst) (fin24 l.2.1) (fin24 l.1) :=
      vQ_utau (-z) (fin24 l.2.1) (fin24 l.1)
    have u2 : vQ (utauSV (-z) (l.1 % 24) (l.2.1 % 24)) =
        (8 * (-z : ℤ) : ℚ) • utauG (yL Bst) (fin24 l.1) (fin24 l.2.1) :=
      vQ_utau (-z) (fin24 l.1) (fin24 l.2.1)
    have xx : kQ (xPosN (l.1 % 24) (l.2.1 % 24)) = XvG (yL Bst) (fin24 l.1) (fin24 l.2.1) :=
      kQ_xPos (fin24 l.1) (fin24 l.2.1)
    have uu : (uu4N (l.1 % 24) (l.2.1 % 24) : ℚ) = 4 * uuQ (fin24 l.1) (fin24 l.2.1) :=
      uu4_eq (fin24 l.1) (fin24 l.2.1)
    have ff : ∀ a b : Fin 3, (ff4N (l.1 % 24) a (l.2.1 % 24) b : ℚ) =
        4 * ffQ (fin24 l.1) a (fin24 l.2.1) b := fun a b => ff4_eq (fin24 l.1) a (fin24 l.2.1) b
    simp only [h, ↓reduceIte, linkM, hF, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_append, List.sum_append, listRange_sum_fin, vQ_map, vQ_append,
      List.map_map, Function.comp_def,
      Fin.sum_univ_three, vQ_cons, vQ_nil, add_zero, ai, aj, ci, cj, kQ_e0, xx, u1, u2,
      Int.cast_one, one_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
      smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    push_cast
    simp only [uu, ff, Fin.isValue]
    ring

/-! #### The engine matrix is `K · RM` -/

/-- **Mirror**: the matrix of the engine's groups is `K` times the matrix of `γ − t + ŝG − Q`. -/
theorem NM_eq (P : RowPQ) (Z : PZ) (C : SC) (E : RowEnc) (hf : RowFits P Z C E) :
    NM Z C E = (C.K : ℚ) • RM Bst P E.dec.toD := by
  have hK0 : (0 : ℚ) < C.K := by exact_mod_cast hf.K_pos
  have hdC : (E.dC : ℚ) ≠ 0 := by
    intro h
    have e : (C.qC : ℚ) * E.dC = C.K := by exact_mod_cast hf.qC
    rw [h, mul_zero] at e; linarith
  have hdL : (E.dL : ℚ) ≠ 0 := by
    intro h
    have e : 16 * (C.qL : ℚ) * E.dL = C.K := by exact_mod_cast hf.qL
    rw [h, mul_zero] at e; linarith
  have hqC : (C.K : ℚ) = C.qC * E.dC := by exact_mod_cast hf.qC.symm
  have hqL : (C.K : ℚ) = 16 * C.qL * E.dL := by exact_mod_cast hf.qL.symm
  unfold NM
  rw [prods_part P Z C E hf, zs_part P Z C E hf]
  simp only [otherGrps, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  rw [o_cs C E hqC hdC, o_lk C E hqL hdL]
  simp only [List.map_map, Function.comp_def]
  rw [o_const, o_tg, o_cv, o_al, o_pairs]
  unfold RM GM QdM
  have zG := hf.zG; have zS := hf.zS; have zS4 := hf.zS4
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [zG, zS, zS4]
  ring

end FastEng

end SpherePackingDimensionFour.Capture
