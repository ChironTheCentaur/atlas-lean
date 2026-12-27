/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCount

import Mathlib.Tactic.Linarith

/-!
# A checked level step of the rounding search of Lemma D.6

`CoverCheck Ls E0` (in `RoundingSearch.Defs`) asks for level lists `R 1, …, R 12` and, for every
matrix `P` of level `k` and every row `r` that may be added (`RowOK k r`), either an eigenvalue
discard of a prefix of `r` or a signed permutation carrying the extension into level `k + 1` or to
a Lagrangian discard. This file gives a computable test of one level, `levelOK`, in the form of
the deposit's checker `c26_levels.py`, and proves it sound:

* `levelOK_sound`: `levelOK E0 k hk Ps L = true` gives the step condition of `StepOK` at level `k`
  for every matrix of `Ps`, with level `k + 1` the alive matrices `aliveU L.U` of the certificate.
* `coverCheck_of_levelOK`: the levels `2, …, 12`, the matrix `[2]` of level `1` and a final test
  `finalOK` of the level-12 matrices give `CoverCheck Ls E0`.

The rows of a parent are generated as the program generates them (`extendRows`, one index at a
time, a `-1` only after a nonzero entry, one bit per candidate prefix: kept or discarded), so the
test never lists the rows: `runStages_sound` shows that every row with `RowOK` either has a
discarded prefix or survives to a complete row, which then has a child certificate.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

/-! ### Data from lists -/

/-- The row with entries `ρ` (and `0` after them). -/
def vecOfList (ρ : List ℤ) : Fin 12 → ℤ := fun i => ρ.getD i.val 0

/-- The `12 × 12` matrix with rows `rows` (and `0` outside them). -/
def matOfLists (rows : List (List ℤ)) : M12 :=
  Matrix.of fun i j => (rows.getD i.val []).getD j.val 0

/-- The `n × n` matrix with rows `rows` (and `0` outside them). -/
def sqOfLists (n : ℕ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (rows.getD i.val []).getD j.val 0

/-- The vector of dyadic numbers `(a, e)` (`a / 2^e`) with entries `l` (and `(0, 0)` after
them). -/
def dvec {n : ℕ} (l : List (ℤ × ℕ)) : Fin n → ℤ × ℕ := fun i => l.getD i.val (0, 0)

/-- An enclosure certificate: dyadic lower and upper ends. -/
abbrev Encl := List (ℤ × ℕ) × List (ℤ × ℕ)

/-! ### Generating the rows -/

/-- One step of the program's row loop: the prefixes extended by `-1` (only those with a nonzero
entry), then by `0`, then by `1`. -/
def extendRows (rows : List (List ℤ)) : List (List ℤ) :=
  (rows.filter fun ρ => ρ.any (· != 0)).map (· ++ [-1]) ++ rows.map (· ++ [0])
    ++ rows.map (· ++ [1])

/-- One bit per candidate: `true` keeps it, `false` discards it, with the next certificate,
which `ok` must accept. Returns the kept candidates and what is left of bits and certificates. -/
def processCands (ok : List ℤ → Encl → Bool) :
    List (List ℤ) → List Bool → List Encl → Option (List (List ℤ) × List Bool × List Encl)
  | [], bs, cs => some ([], bs, cs)
  | ρ :: ρs, true :: bs, cs => (processCands ok ρs bs cs).map fun x => (ρ :: x.1, x.2)
  | ρ :: ρs, false :: bs, c :: cs => if ok ρ c then processCands ok ρs bs cs else none
  | _ :: _, _, _ => none

/-- `f` steps of the row loop, from index `m`. -/
def runStages (ok : ℕ → List ℤ → Encl → Bool) :
    ℕ → ℕ → List (List ℤ) → List Bool → List Encl →
      Option (List (List ℤ) × List Bool × List Encl)
  | 0, _, rows, bs, cs => some (rows, bs, cs)
  | f + 1, m, rows, bs, cs =>
    (processCands (ok m) (extendRows rows) bs cs).bind fun x =>
      runStages ok f (m + 1) x.1 x.2.1 x.2.2

theorem processCands_sound (ok : List ℤ → Encl → Bool) (cands : List (List ℤ)) :
    ∀ (bs : List Bool) (cs : List Encl) out, processCands ok cands bs cs = some out →
      ∀ ρ ∈ cands, ρ ∈ out.1 ∨ ∃ c, ok ρ c = true := by
  induction cands with
  | nil => intro _ _ _ _ ρ hρ; simp at hρ
  | cons ρ0 ρs ih =>
    intro bs cs out h ρ hρ
    match bs, cs with
    | [], _ => simp [processCands] at h
    | true :: bs, cs =>
      simp only [processCands, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inl List.mem_cons_self
      · rcases ih bs cs x hx ρ hρ with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    | false :: bs, [] => simp [processCands] at h
    | false :: bs, c :: cs =>
      simp only [processCands] at h
      split_ifs at h with hc
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inr ⟨c, hc⟩
      · exact ih bs cs out h ρ hρ

/-! ### Prefixes of a row -/

/-- The entry `i` of a row (`0` from `12` on). -/
def entry (r : Fin 12 → ℤ) (i : ℕ) : ℤ := if h : i < 12 then r ⟨i, h⟩ else 0

/-- The first `m` entries of a row. -/
def pref (r : Fin 12 → ℤ) (m : ℕ) : List ℤ := (List.range m).map (entry r)

theorem pref_succ (r : Fin 12 → ℤ) (m : ℕ) : pref r (m + 1) = pref r m ++ [entry r m] := by
  simp [pref, List.range_succ]

theorem getD_pref (r : Fin 12 → ℤ) {m i : ℕ} (h : i < m) : (pref r m).getD i 0 = entry r i := by
  simp [pref, List.getD_eq_getElem?_getD, h]

theorem vecOfList_pref_apply (r : Fin 12 → ℤ) {m : ℕ} (i : Fin 12) (h : i.val < m) :
    vecOfList (pref r m) i = r i := by
  change (pref r m).getD i.val 0 = r i
  rw [getD_pref r h]
  simp [entry, i.isLt]

theorem vecOfList_pref_of_rowOK {k : ℕ} {r : Fin 12 → ℤ} (hr : RowOK k r) :
    vecOfList (pref r k) = r := by
  funext i
  by_cases h : i.val < k
  · exact vecOfList_pref_apply r i h
  · rw [hr.2.1 i (not_lt.mp h)]
    simp [vecOfList, pref, List.getD_eq_getElem?_getD, not_lt.mp h]

theorem pref_succ_mem_extendRows {k : ℕ} {r : Fin 12 → ℤ} (hr : RowOK k r) {m : ℕ}
    (hm : m < 12) {rows : List (List ℤ)} (h : pref r m ∈ rows) :
    pref r (m + 1) ∈ extendRows rows := by
  rw [pref_succ]
  obtain ⟨hv, -, hneg⟩ := hr
  have he : entry r m = r ⟨m, hm⟩ := by simp [entry, hm]
  simp only [extendRows, List.mem_append, List.mem_map, List.mem_filter]
  rcases hv ⟨m, hm⟩ with h1 | h1 | h1
  · obtain ⟨j, hj, hjne⟩ := hneg _ h1
    have hany : (pref r m).any (· != 0) = true := by
      rw [List.any_eq_true]
      refine ⟨r j, ?_, by simpa using hjne⟩
      simp only [pref, List.mem_map, List.mem_range]
      exact ⟨j.val, hj, by simp [entry, j.isLt]⟩
    exact Or.inl (Or.inl ⟨pref r m, ⟨h, hany⟩, by rw [he, h1]⟩)
  · exact Or.inl (Or.inr ⟨pref r m, h, by rw [he, h1]⟩)
  · exact Or.inr ⟨pref r m, h, by rw [he, h1]⟩

/-- Every row with `RowOK k` either survives the `f` steps from index `m` (its prefix of length
`m + f` is returned) or has a prefix accepted as discarded at one of the steps. -/
theorem runStages_sound (ok : ℕ → List ℤ → Encl → Bool) {k : ℕ} {r : Fin 12 → ℤ}
    (hr : RowOK k r) (hk : k ≤ 12) :
    ∀ f m rows bs cs out, runStages ok f m rows bs cs = some out → m + f ≤ k →
      pref r m ∈ rows →
      pref r (m + f) ∈ out.1 ∨ ∃ m', m ≤ m' ∧ m' < m + f ∧ ∃ c, ok m' (pref r (m' + 1)) c = true
  | 0, m, rows, bs, cs, out, h, _, hm => by
    simp only [runStages, Option.some.injEq] at h
    subst h
    exact Or.inl hm
  | f + 1, m, rows, bs, cs, out, h, hmf, hm => by
    simp only [runStages, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    have hmem := pref_succ_mem_extendRows hr (by omega) hm
    rcases processCands_sound _ _ _ _ _ hx _ hmem with hk' | ⟨c, hc⟩
    · rcases runStages_sound ok hr hk f (m + 1) x.1 x.2.1 x.2.2 out h (by omega) hk' with
        h1 | ⟨m', h1, h2, h3⟩
      · left; rwa [show m + (f + 1) = m + 1 + f by omega]
      · right; exact ⟨m', by omega, by omega, h3⟩
    · right; exact ⟨m, le_refl _, by omega, c, hc⟩

/-! ### Discards, children and Lagrangian discards -/

theorem extZ_congr (P : M12) (kk : Fin 12) (m : ℕ) {v w : Fin 12 → ℤ}
    (h : ∀ i : Fin 12, i.val ≤ m → v i = w i) {i j : Fin 12}
    (hi : i.val < kk.val → i.val ≤ m) (hj : j.val < kk.val → j.val ≤ m) :
    extZ P kk v i j = extZ P kk w i j := by
  simp only [extZ, Matrix.of_apply]
  by_cases h1 : i.val < kk.val ∧ j.val < kk.val
  · rw [ite_eq_left h1, ite_eq_left h1]
  by_cases h2 : i.val < kk.val ∧ j = kk
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, h i (hi h2.1)]
  by_cases h3 : i = kk ∧ j.val < kk.val
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1, ite_eq_right h2,
      ite_eq_left h3, h j (hj h3.2)]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2,
    ite_eq_right h3]

theorem pre_val_le (m : ℕ) (kk : Fin 12) (hm : m < kk.val) (a : Fin (m + 2)) :
    (pre m kk a).val < kk.val → (pre m kk a).val ≤ m := by
  intro h
  unfold pre at h ⊢
  split_ifs with ha
  · simp only; omega
  · simp [ha] at h

theorem blockZ_extZ_pre_congr (P : M12) (kk : Fin 12) (m : ℕ) (hm : m < kk.val)
    {v w : Fin 12 → ℤ} (h : ∀ i : Fin 12, i.val ≤ m → v i = w i) :
    blockZ (extZ P kk v) (pre m kk) = blockZ (extZ P kk w) (pre m kk) := by
  ext a b
  exact extZ_congr P kk m h (pre_val_le m kk hm a) (pre_val_le m kk hm b)

/-- The discard test of a prefix `ρ` (indices `0, …, m`) of a row added to `P` at index `kk`. -/
def discOK (E0 : ℚ) (P : M12) (kk : Fin 12) (m : ℕ) (ρ : List ℤ) (c : Encl) : Bool :=
  rawPhiCheckZ (blockZ (extZ P kk (vecOfList ρ)) (pre m kk)) (8 * beta E0 (kk.val + 1))
    (dvec c.1) (dvec c.2)

/-- The permutation of a child certificate: `pl` on the indices `< n`, the identity after. -/
def permOf (n : ℕ) (pl : List ℕ) : Fin 12 → Fin 12 := fun i =>
  if i.val < n then ⟨pl.getD i.val 0 % 12, Nat.mod_lt _ (by norm_num)⟩ else i

/-- The signs of a child certificate (`1` after the list). -/
def signOf (sl : List ℤ) : Fin 12 → ℤ := fun i => sl.getD i.val 1

/-- A matrix as a function (decidability of statements quantified over two indices is found for
functions, not for `Matrix`). -/
def toFun (U : M12) : Fin 12 → Fin 12 → ℤ := U

/-- The test of a signed permutation `U_ij = d_i d_j C_{p(i) p(j)}` on the indices `< n`. -/
def signedPermB (n : ℕ) (C U : M12) (pl : List ℕ) (sl : List ℤ) : Bool :=
  decide (∀ i j : Fin 12, permOf n pl i = permOf n pl j → i = j)
    && decide (∀ i : Fin 12, signOf sl i = 1 ∨ signOf sl i = -1)
    && decide (∀ i j : Fin 12, i.val < n → j.val < n →
        toFun U i j = signOf sl i * signOf sl j * toFun C (permOf n pl i) (permOf n pl j))

theorem signedPerm_of_signedPermB {n : ℕ} {C U : M12} {pl : List ℕ} {sl : List ℤ}
    (h : signedPermB n C U pl sl = true) : SignedPerm n C U := by
  unfold signedPermB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hinj, hs⟩, he⟩ := h
  have hinj := of_decide_eq_true hinj
  have hs := of_decide_eq_true hs
  have he := of_decide_eq_true he
  have hbij : Function.Bijective (permOf n pl) :=
    Finite.injective_iff_bijective.mp fun i j => hinj i j
  refine ⟨Equiv.ofBijective _ hbij, signOf sl, fun i hi => ?_, hs, fun i j hi hj => he i j hi hj⟩
  simp [Equiv.ofBijective_apply, permOf, not_lt.mpr hi]

/-- The test `Valid k P` (the letters of the program's `valid_letters`). -/
def validB (k : ℕ) (P : M12) : Bool :=
  decide ((∀ i j : Fin 12, i.val < k → j.val < k → toFun P i j = toFun P j i)
    ∧ (∀ i : Fin 12, i.val < k → toFun P i i = 2)
    ∧ ∀ i j : Fin 12, i.val < k → j.val < k → i ≠ j →
      toFun P i j = -1 ∨ toFun P i j = 0 ∨ toFun P i j = 1)

theorem valid_of_validB {k : ℕ} {P : M12} (h : validB k P = true) : Valid k P := by
  unfold validB at h
  have h' := of_decide_eq_true h
  exact h'

/-- A child certificate: the index of the child in the next level, a permutation and signs. -/
abbrev ChildCert := ℕ × List ℕ × List ℤ

/-- The test of a complete row `ρ` of `P` (level `k`, index `kk`): the child `cidx` of the next
level is the extension, up to the certificate's signed permutation. -/
def childOK (k : ℕ) (U : List (M12 × Bool)) (P : M12) (kk : Fin 12) (ρ : List ℤ)
    (c : ChildCert) : Bool :=
  decide (c.1 < U.length) && signedPermB (k + 1) (extZ P kk (vecOfList ρ)) (U.getD c.1 (0, false)).1
    c.2.1 c.2.2

/-- `f a b` for the pairs of two lists of the same length. -/
def allPairs {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allPairs f as bs
  | _, _ => false

theorem allPairs_sound {α β : Type} (f : α → β → Bool) :
    ∀ (as : List α) (bs : List β), allPairs f as bs = true → ∀ a ∈ as, ∃ b, f a b = true
  | [], _, _, a, ha => by simp at ha
  | a0 :: as, [], h, _, _ => by simp [allPairs] at h
  | a0 :: as, b :: bs, h, a, ha => by
    simp only [allPairs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, h.1⟩
    · exact allPairs_sound f as bs h.2 a ha

/-- A Lagrangian certificate: `y` (with `Y = y / 2^q`) and an enclosure of `2^q U - y`. -/
structure LagCert where
  /-- The rows of `y`. -/
  y : List (List ℤ)
  /-- The lower ends (dyadic). -/
  lo : List (ℤ × ℕ)
  /-- The upper ends (dyadic). -/
  hi : List (ℤ × ℕ)

/-- The test of `LagGt (blockZ U (lev n)) b` with the certificate `c` at the exponent `q`, as
the deposit's `check_lagr` computes it. -/
def lagOK (n q : ℕ) (b : ℚ) (U : M12) (c : LagCert) : Bool :=
  decide ((sqOfLists n c.y)ᵀ = sqOfLists n c.y)
    && enclCheckZ (Matrix.of fun i j => 2 ^ q * blockZ U (lev n) i j - sqOfLists n c.y i j)
        (dvec c.lo) (dvec c.hi)
    && decide (b < rawLow (fun l => dy (dvec (n := n) c.lo l)) (fun l => dy (dvec c.hi l))
          / (2 * 4 ^ (q + 1))
        + (∑ i, ∑ j, if i = j ∨ sqOfLists n c.y i j = 0 then 0
            else (sqOfLists n c.y i j : ℚ) * ((blockZ U (lev n) i j : ℚ) / 2
              - endB (blockZ U (lev n) i j) (sqOfLists n c.y i j))) / (2 * 2 ^ q)
        - (∑ i, ∑ j, (sqOfLists n c.y i j : ℚ) ^ 2) / (8 * 4 ^ q))

theorem lagGt_of_lagOK {n q : ℕ} {b : ℚ} {U : M12} {c : LagCert} (h : lagOK n q b U c = true) :
    LagGt (blockZ U (lev n)) b := by
  simp only [lagOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hy, he⟩, hb⟩ := h
  refine ⟨q, sqOfLists n c.y, fun l => dy (dvec c.lo l), fun l => dy (dvec c.hi l),
    fun i j => ?_, eigEncl_of_enclCheck (enclCheck_of_enclCheckZ he), hb⟩
  exact (congrFun (congrFun hy i) j).symm

/-! ### A level -/

/-- The certificate of a parent: one bit per candidate prefix, one enclosure per discarded prefix,
one child certificate per complete row, in the order of the program's loop. -/
structure ParentCert where
  /-- The bits. -/
  bits : List Bool
  /-- The enclosures of the discarded prefixes. -/
  disc : List Encl
  /-- The child certificates of the complete rows. -/
  child : List ChildCert

/-- The test of one parent `P` of level `k`, with the matrices `U` of the next level. -/
def parentOK (E0 : ℚ) (k : ℕ) (hk : k < 12) (U : List (M12 × Bool)) (P : M12)
    (pc : ParentCert) : Bool :=
  match runStages (discOK E0 P ⟨k, hk⟩) k 0 [[]] pc.bits pc.disc with
  | some x => x.2.1.isEmpty && x.2.2.isEmpty && allPairs (childOK k U P ⟨k, hk⟩) x.1 pc.child
  | none => false

/-- The certificate of a level `k + 1`: its matrices with a flag (`true` for alive, `false` for a
Lagrangian discard), the parent certificates, the exponent `q` and the Lagrangian certificates
of the discarded matrices, in order. -/
structure LevelCert where
  /-- The matrices of the level, with their flags. -/
  U : List (M12 × Bool)
  /-- The certificates of the parents. -/
  parents : List ParentCert
  /-- The exponent of the Lagrangian certificates. -/
  q : ℕ
  /-- The Lagrangian certificates. -/
  lag : List LagCert

/-- The alive matrices of a level. -/
def aliveU (U : List (M12 × Bool)) : List M12 := (U.filter fun x => x.2).map Prod.fst

/-- The discarded matrices of a level. -/
def deadU (U : List (M12 × Bool)) : List M12 := (U.filter fun x => !x.2).map Prod.fst

/-- The test of the step from level `k` (matrices `Ps`) to level `k + 1` (certificate `L`). -/
def levelOK (E0 : ℚ) (k : ℕ) (hk : k < 12) (Ps : List M12) (L : LevelCert) : Bool :=
  allPairs (parentOK E0 k hk L.U) Ps L.parents
    && L.U.all (fun x => validB (k + 1) x.1)
    && allPairs (lagOK (k + 1) L.q (beta E0 (k + 1))) (deadU L.U) L.lag

theorem mem_aliveU_or_deadU {U : List (M12 × Bool)} {x : M12 × Bool} (hx : x ∈ U) :
    x.1 ∈ aliveU U ∨ x.1 ∈ deadU U := by
  cases hb : x.2
  · right; exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hb]⟩, rfl⟩
  · left; exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, hb⟩, rfl⟩

theorem parentOK_sound {E0 : ℚ} {k : ℕ} {hk : k < 12} {U : List (M12 × Bool)} {P : M12}
    {pc : ParentCert} (h : parentOK E0 k hk U P pc = true) (r : Fin 12 → ℤ) (hr : RowOK k r) :
    (∃ m, m < k ∧ RawPhiGt (blockZ (extZ P ⟨k, hk⟩ r) (pre m ⟨k, hk⟩)) (8 * beta E0 (k + 1)))
      ∨ ∃ c, childOK k U P ⟨k, hk⟩ (pref r k) c = true := by
  unfold parentOK at h
  cases hx : runStages (discOK E0 P ⟨k, hk⟩) k 0 [[]] pc.bits pc.disc with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some x =>
    rw [hx] at h
    simp only [Bool.and_eq_true] at h
    rcases runStages_sound _ hr (by omega) k 0 [[]] _ _ x hx (by omega) (by simp [pref]) with
      h1 | ⟨m, -, hm, c, hc⟩
    · right
      rw [Nat.zero_add] at h1
      exact allPairs_sound _ _ _ h.2 _ h1
    · left
      refine ⟨m, by omega, ?_⟩
      have h2 := rawPhiGt_of_rawPhiCheckZ hc
      rwa [blockZ_extZ_pre_congr P ⟨k, hk⟩ m (by simp only; omega) (w := r)
        (fun i hi => vecOfList_pref_apply r i (by omega))] at h2

/-- A sound level test gives the step condition of `StepOK` at level `k`, with level `k + 1` the
alive matrices of the certificate. -/
theorem levelOK_sound {E0 : ℚ} {k : ℕ} {hk : k < 12} {Ps : List M12} {L : LevelCert}
    (h : levelOK E0 k hk Ps L = true) : ∀ P ∈ Ps, ∀ r : Fin 12 → ℤ, RowOK k r →
      (∃ m, m < k ∧ RawPhiGt (blockZ (extZ P ⟨k, hk⟩ r) (pre m ⟨k, hk⟩)) (8 * beta E0 (k + 1)))
      ∨ ∃ U : M12, SignedPerm (k + 1) (extZ P ⟨k, hk⟩ r) U ∧ Valid (k + 1) U
          ∧ (U ∈ aliveU L.U ∨ LagGt (blockZ U (lev (k + 1))) (beta E0 (k + 1))) := by
  intro P hP r hr
  simp only [levelOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hpar, hval⟩, hlag⟩ := h
  obtain ⟨pc, hpc⟩ := allPairs_sound _ _ _ hpar P hP
  rcases parentOK_sound hpc r hr with hd | ⟨c, hc⟩
  · exact Or.inl hd
  right
  simp only [childOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlt, hsp⟩ := hc
  rw [vecOfList_pref_of_rowOK hr] at hsp
  have hx : L.U.getD c.1 (0, false) ∈ L.U := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  refine ⟨_, signedPerm_of_signedPermB hsp, valid_of_validB (hval _ hx), ?_⟩
  rcases mem_aliveU_or_deadU hx with ha | hd
  · exact Or.inl ha
  · obtain ⟨lc, hlc⟩ := allPairs_sound _ _ _ hlag _ hd
    exact Or.inr (lagGt_of_lagOK hlc)

/-! ### The level-12 test and the assembly -/

/-- A final certificate: the index of a pattern, a permutation and signs. -/
abbrev FinalCert := ℕ × List ℕ × List ℤ

/-- The test that the level-12 matrix `P` is the pattern `Ls c` up to a signed permutation,
`Ls_c[i][j] d_i d_j = P[p_i][p_j]`, as the program's final test. -/
def finalOK {N : ℕ} (Ls : Fin N → Fin 12 → Fin 12 → ℤ) (P : M12) (c : FinalCert) : Bool :=
  if h : c.1 < N then
    decide (∀ i j : Fin 12, permOf 12 c.2.1 i = permOf 12 c.2.1 j → i = j)
      && decide (∀ i : Fin 12, signOf c.2.2 i = 1 ∨ signOf c.2.2 i = -1)
      && decide (∀ i j : Fin 12, Ls ⟨c.1, h⟩ i j * signOf c.2.2 i * signOf c.2.2 j
          = toFun P (permOf 12 c.2.1 i) (permOf 12 c.2.1 j))
  else false

theorem finalOK_sound {N : ℕ} {Ls : Fin N → Fin 12 → Fin 12 → ℤ} {P : M12} {c : FinalCert}
    (h : finalOK Ls P c = true) : ∃ (c : Fin N) (p : Equiv.Perm (Fin 12)) (d : Fin 12 → ℤ),
      (∀ i, d i = 1 ∨ d i = -1) ∧ ∀ i j, Ls c i j * d i * d j = P (p i) (p j) := by
  unfold finalOK at h
  split_ifs at h with hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hinj, hs⟩, he⟩ := h
  have hinj := of_decide_eq_true hinj
  have hs := of_decide_eq_true hs
  have he := of_decide_eq_true he
  have hbij : Function.Bijective (permOf 12 c.2.1) :=
    Finite.injective_iff_bijective.mp fun i j => hinj i j
  exact ⟨⟨c.1, hc⟩, Equiv.ofBijective _ hbij, signOf c.2.2, hs, he⟩

/-- `CoverCheck` from checked levels: the matrix `[2]` in level `1`, levels `2, …, 12` given by
certificates whose tests pass, and a passing final test for each level-12 matrix. -/
theorem coverCheck_of_levelOK {N : ℕ} (Ls : Fin N → Fin 12 → Fin 12 → ℤ) (E0 : ℚ)
    (R : ℕ → List M12) (cert : ℕ → LevelCert) (h1 : ∃ P, P ∈ R 1 ∧ Valid 1 P)
    (hR : ∀ k, 1 ≤ k → k < 12 → R (k + 1) = aliveU (cert (k + 1)).U)
    (hlev : ∀ k, 1 ≤ k → ∀ hk : k < 12, levelOK E0 k hk (R k) (cert (k + 1)) = true)
    (hfin : ∀ P ∈ R 12, ∃ c, finalOK Ls P c = true) : CoverCheck Ls E0 := by
  refine ⟨R, h1, fun k hk1 hk P hP r hr => ?_, fun P hP => ?_⟩
  · rw [hR k hk1 hk]
    exact levelOK_sound (hlev k hk1 hk) P hP r hr
  · obtain ⟨c, hc⟩ := hfin P hP
    exact finalOK_sound hc

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
