/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastCount

/-!
# A chunked level test of the rounding search of Lemma D.6, with the fast counts

`LevelCheck` tests a level of the search with enclosures checked by elimination over `ℚ`. This
file tests the same step with the integer chains of `FastCount`, one parent at a time, so that a
level can be split into chunks of parents, each checked by its own theorem.

* `ParentGood E0 k hk UB P`: the step condition of `StepOK` for the parent `P` of level `k`, with
  the matrices of level `k + 1` given in blocks `UB` (each with its flag: alive or discarded).
* `parentGood_of_parentFast`: the test `parentFast` of one parent is sound. The certificate lists
  the grid of thresholds of the parent, one bit per candidate prefix, the ends of the discarded
  prefixes and the child references (block, position, permutation, signs).
* `LagGood`, `lagGood_of_lagFast`: every discarded matrix of a level has a Lagrangian discard.
* `coverCheck_of_good`: `CoverCheck` from the conditions of the levels.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

/-! ### Generating the rows, with any discard certificate -/

/-- One bit per candidate: `true` keeps it, `false` discards it with the next certificate,
which `ok` must accept. -/
def processCandsG {α : Type} (ok : List ℤ → α → Bool) :
    List (List ℤ) → List Bool → List α → Option (List (List ℤ) × List Bool × List α)
  | [], bs, cs => some ([], bs, cs)
  | ρ :: ρs, true :: bs, cs => (processCandsG ok ρs bs cs).map fun x => (ρ :: x.1, x.2)
  | ρ :: ρs, false :: bs, c :: cs => if ok ρ c then processCandsG ok ρs bs cs else none
  | _ :: _, _, _ => none

/-- `f` steps of the row loop, from index `m`. -/
def runStagesG {α : Type} (ok : ℕ → List ℤ → α → Bool) :
    ℕ → ℕ → List (List ℤ) → List Bool → List α → Option (List (List ℤ) × List Bool × List α)
  | 0, _, rows, bs, cs => some (rows, bs, cs)
  | f + 1, m, rows, bs, cs =>
    (processCandsG (ok m) (extendRows rows) bs cs).bind fun x =>
      runStagesG ok f (m + 1) x.1 x.2.1 x.2.2

theorem processCandsG_sound {α : Type} (ok : List ℤ → α → Bool) (cands : List (List ℤ)) :
    ∀ (bs : List Bool) (cs : List α) out, processCandsG ok cands bs cs = some out →
      ∀ ρ ∈ cands, ρ ∈ out.1 ∨ ∃ c, ok ρ c = true := by
  induction cands with
  | nil => intro _ _ _ _ ρ hρ; simp at hρ
  | cons ρ0 ρs ih =>
    intro bs cs out h ρ hρ
    match bs, cs with
    | [], _ => simp [processCandsG] at h
    | true :: bs, cs =>
      simp only [processCandsG, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inl List.mem_cons_self
      · rcases ih bs cs x hx ρ hρ with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    | false :: bs, [] => simp [processCandsG] at h
    | false :: bs, c :: cs =>
      simp only [processCandsG] at h
      split_ifs at h with hc
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inr ⟨c, hc⟩
      · exact ih bs cs out h ρ hρ

theorem runStagesG_sound {α : Type} (ok : ℕ → List ℤ → α → Bool) {k : ℕ} {r : Fin 12 → ℤ}
    (hr : RowOK k r) (hk : k ≤ 12) :
    ∀ f m rows bs cs out, runStagesG ok f m rows bs cs = some out → m + f ≤ k →
      pref r m ∈ rows →
      pref r (m + f) ∈ out.1 ∨ ∃ m', m ≤ m' ∧ m' < m + f ∧ ∃ c, ok m' (pref r (m' + 1)) c = true
  | 0, m, rows, bs, cs, out, h, _, hm => by
    simp only [runStagesG, Option.some.injEq] at h
    subst h
    exact Or.inl hm
  | f + 1, m, rows, bs, cs, out, h, hmf, hm => by
    simp only [runStagesG, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    have hmem := pref_succ_mem_extendRows hr (by omega) hm
    rcases processCandsG_sound _ _ _ _ _ hx _ hmem with hk' | ⟨c, hc⟩
    · rcases runStagesG_sound ok hr hk f (m + 1) x.1 x.2.1 x.2.2 out h (by omega) hk' with
        h1 | ⟨m', h1, h2, h3⟩
      · left; rwa [show m + (f + 1) = m + 1 + f by omega]
      · right; exact ⟨m', by omega, by omega, h3⟩
    · right; exact ⟨m, le_refl _, by omega, c, hc⟩

/-! ### One parent -/

/-- The step condition of `StepOK` for the parent `P` of level `k`, with the matrices of level
`k + 1` in blocks: every row has a discarded prefix or a signed permutation into the blocks. -/
def ParentGood (E0 : ℚ) (k : ℕ) (hk : k < 12) (UB : List (List (M12 × Bool))) (P : M12) : Prop :=
  ∀ r : Fin 12 → ℤ, RowOK k r →
    (∃ m, m < k ∧ RawPhiGt (blockZ (extZ P ⟨k, hk⟩ r) (pre m ⟨k, hk⟩)) (8 * beta E0 (k + 1)))
      ∨ ∃ x ∈ UB.flatten, SignedPerm (k + 1) (extZ P ⟨k, hk⟩ r) x.1

/-- A child reference: block, position in the block, permutation and signs. -/
abbrev ChildRef := ℕ × ℕ × List ℕ × List ℤ

/-- The matrix of level `k + 1` at a reference. -/
def lookupU (UB : List (List (M12 × Bool))) (c : ChildRef) : Option (M12 × Bool) :=
  (UB[c.1]?).bind fun B => B[c.2.1]?

/-- The test of a complete row `ρ` of `P` against its child reference. -/
def childFast (k : ℕ) (UB : List (List (M12 × Bool))) (P : M12) (kk : Fin 12) (ρ : List ℤ)
    (c : ChildRef) : Bool :=
  match lookupU UB c with
  | some x => signedPermB (k + 1) (extZ P kk (vecOfList ρ)) x.1 c.2.2.1 c.2.2.2
  | none => false

/-- The certificate of a parent. -/
structure ParentFast where
  /-- The thresholds `(a, e)` of the grid, for `a / 2^e`. -/
  grid : List (ℤ × ℕ)
  /-- One bit per candidate prefix. -/
  bits : List Bool
  /-- The ends of the discarded prefixes. -/
  disc : List (List CEnd)
  /-- The child references of the complete rows. -/
  child : List ChildRef

/-- **The test of one parent** `P` of level `k`. -/
def parentFast (E0 : ℚ) (k : ℕ) (hk : k < 12) (UB : List (List (M12 × Bool))) (P : M12)
    (pc : ParentFast) : Bool :=
  validB k P &&
  match runStagesG (fun m ρ ends => discFast (gridChains P k pc.grid) m ρ ends
      (8 * beta E0 (k + 1))) k 0 [[]] pc.bits pc.disc with
  | some x => x.2.1.isEmpty && x.2.2.isEmpty && allPairs (childFast k UB P ⟨k, hk⟩) x.1 pc.child
  | none => false

theorem lookupU_mem {UB : List (List (M12 × Bool))} {c : ChildRef} {x : M12 × Bool}
    (h : lookupU UB c = some x) : x ∈ UB.flatten := by
  unfold lookupU at h
  obtain ⟨B, hB, hx⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_flatten.mpr ⟨B, List.mem_of_getElem? hB, List.mem_of_getElem? hx⟩

/-- **Soundness of the test of one parent.** -/
theorem parentGood_of_parentFast {E0 : ℚ} {k : ℕ} {hk : k < 12} {UB : List (List (M12 × Bool))}
    {P : M12} {pc : ParentFast} (h : parentFast E0 k hk UB P pc = true) :
    ParentGood E0 k hk UB P := by
  intro r hr
  unfold parentFast at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hv, h⟩ := h
  have hP : ∀ i j : Fin 12, i.val < k → j.val < k → P i j = P j i :=
    (valid_of_validB hv).1
  cases hx : runStagesG (fun m ρ ends => discFast (gridChains P k pc.grid) m ρ ends
      (8 * beta E0 (k + 1))) k 0 [[]] pc.bits pc.disc with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some x =>
    rw [hx] at h
    simp only [Bool.and_eq_true] at h
    rcases runStagesG_sound _ hr (by omega) k 0 [[]] _ _ x hx (by omega) (by simp [pref]) with
      h1 | ⟨m, -, hm, c, hc⟩
    · right
      rw [Nat.zero_add] at h1
      obtain ⟨cr, hcr⟩ := allPairs_sound _ _ _ h.2 _ h1
      unfold childFast at hcr
      rcases hl : lookupU UB cr with _ | y
      · rw [hl] at hcr; cases hcr
      rw [hl] at hcr
      simp only at hcr
      rw [vecOfList_pref_of_rowOK hr] at hcr
      exact ⟨y, lookupU_mem hl, signedPerm_of_signedPermB hcr⟩
    · left
      refine ⟨m, by omega, ?_⟩
      have hlen : (pref r (m + 1)).length = m + 1 := by simp [pref]
      have h2 := rawPhiGt_of_discFast P ⟨k, hk⟩ (by simp only; omega) (pref r (m + 1)) hlen hP
        pc.grid c _ hc
      rwa [blockZ_extZ_pre_congr P ⟨k, hk⟩ m (by simp only; omega) (w := r)
        (fun i hi => vecOfList_pref_apply r i (by omega))] at h2

/-- Every parent of a list passes, with its certificate. -/
theorem parentGood_of_allPairs {E0 : ℚ} {k : ℕ} {hk : k < 12} {UB : List (List (M12 × Bool))}
    {Ps : List M12} {pcs : List ParentFast} (h : allPairs (parentFast E0 k hk UB) Ps pcs = true) :
    ∀ P ∈ Ps, ParentGood E0 k hk UB P := fun P hP => by
  obtain ⟨pc, hpc⟩ := allPairs_sound _ _ _ h P hP
  exact parentGood_of_parentFast hpc

/-! ### One parent in pieces -/

/-- The discard test of the rows of a parent, with the chains of a grid. -/
def discT (E0 : ℚ) (k : ℕ) (P : M12) (grid : List (ℤ × ℕ)) (m : ℕ) (ρ : List ℤ)
    (ends : List CEnd) : Bool :=
  discFast (gridChains P k grid) m ρ ends (8 * beta E0 (k + 1))

/-- The rows of a parent kept by the bits of `pc` over the first `m0` stages (no test made). -/
def headRows (m0 : ℕ) (pc : ParentFast) : List (List ℤ) :=
  match runStagesG (fun _ _ (_ : List CEnd) => true) m0 0 [[]] pc.bits pc.disc with
  | some x => x.1
  | none => []

/-- The test of the first `m0` stages of a parent: the kept rows are the pieces `Rs`. -/
def headFast (E0 : ℚ) (k : ℕ) (P : M12) (m0 : ℕ) (pc : ParentFast)
    (Rs : List (List (List ℤ))) : Bool :=
  validB k P && decide (m0 ≤ k) &&
  match runStagesG (discT E0 k P pc.grid) m0 0 [[]] pc.bits pc.disc with
  | some x => x.2.1.isEmpty && x.2.2.isEmpty && x.1 == Rs.flatten
  | none => false

/-- The rows of a parent whose prefix of length `m0` is in `R` have a discarded prefix or a
signed permutation into the blocks. -/
def PieceGood (E0 : ℚ) (k : ℕ) (hk : k < 12) (UB : List (List (M12 × Bool))) (P : M12)
    (m0 : ℕ) (R : List (List ℤ)) : Prop :=
  ∀ r : Fin 12 → ℤ, RowOK k r → pref r m0 ∈ R →
    (∃ m, m < k ∧ RawPhiGt (blockZ (extZ P ⟨k, hk⟩ r) (pre m ⟨k, hk⟩)) (8 * beta E0 (k + 1)))
      ∨ ∃ x ∈ UB.flatten, SignedPerm (k + 1) (extZ P ⟨k, hk⟩ r) x.1

/-- The test of the stages `m0, …, k − 1` of a parent from the rows `R`, then of the children. -/
def pieceFast (E0 : ℚ) (k : ℕ) (hk : k < 12) (UB : List (List (M12 × Bool))) (P : M12)
    (m0 : ℕ) (R : List (List ℤ)) (pc : ParentFast) : Bool :=
  validB k P && decide (m0 ≤ k) &&
  match runStagesG (discT E0 k P pc.grid) (k - m0) m0 R pc.bits pc.disc with
  | some x => x.2.1.isEmpty && x.2.2.isEmpty && allPairs (childFast k UB P ⟨k, hk⟩) x.1 pc.child
  | none => false

/-- A discarded prefix of a row, from the discard test. -/
theorem rawPhiGt_of_discOK {E0 : ℚ} {k : ℕ} {hk : k < 12} {P : M12} (hv : validB k P = true)
    {grid : List (ℤ × ℕ)} {m : ℕ} (hm : m < k) {r : Fin 12 → ℤ} {c : List CEnd}
    (hc : discT E0 k P grid m (pref r (m + 1)) c = true) :
    RawPhiGt (blockZ (extZ P ⟨k, hk⟩ r) (pre m ⟨k, hk⟩)) (8 * beta E0 (k + 1)) := by
  have hP : ∀ i j : Fin 12, i.val < k → j.val < k → P i j = P j i := (valid_of_validB hv).1
  have hlen : (pref r (m + 1)).length = m + 1 := by simp [pref]
  have h2 := rawPhiGt_of_discFast P ⟨k, hk⟩ (by simp only; omega) (pref r (m + 1)) hlen hP
    grid c _ hc
  rwa [blockZ_extZ_pre_congr P ⟨k, hk⟩ m (by simp only; omega) (w := r)
    (fun i hi => vecOfList_pref_apply r i (by omega))] at h2

/-- **Soundness of the test of a piece.** -/
theorem pieceGood_of_pieceFast {E0 : ℚ} {k : ℕ} {hk : k < 12} {UB : List (List (M12 × Bool))}
    {P : M12} {m0 : ℕ} {R : List (List ℤ)} {pc : ParentFast}
    (h : pieceFast E0 k hk UB P m0 R pc = true) : PieceGood E0 k hk UB P m0 R := by
  intro r hr hR
  unfold pieceFast at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨hv, hm0⟩, h⟩ := h
  cases hx : runStagesG (discT E0 k P pc.grid) (k - m0) m0 R pc.bits pc.disc with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some x =>
    rw [hx] at h
    simp only [Bool.and_eq_true] at h
    rcases runStagesG_sound _ hr (by omega) (k - m0) m0 R _ _ x hx (by omega) hR with
      h1 | ⟨m, -, hm, c, hc⟩
    · right
      rw [Nat.add_sub_cancel' hm0] at h1
      obtain ⟨cr, hcr⟩ := allPairs_sound _ _ _ h.2 _ h1
      unfold childFast at hcr
      rcases hl : lookupU UB cr with _ | y
      · rw [hl] at hcr; cases hcr
      rw [hl] at hcr
      simp only at hcr
      rw [vecOfList_pref_of_rowOK hr] at hcr
      exact ⟨y, lookupU_mem hl, signedPerm_of_signedPermB hcr⟩
    · exact Or.inl ⟨m, by omega, rawPhiGt_of_discOK hv (by omega) hc⟩

/-- **A parent from its head and its pieces.** -/
theorem parentGood_of_split {E0 : ℚ} {k : ℕ} {hk : k < 12} {UB : List (List (M12 × Bool))}
    {P : M12} {m0 : ℕ} {pc : ParentFast} {Rs : List (List (List ℤ))}
    (h : headFast E0 k P m0 pc Rs = true) (hp : ∀ R ∈ Rs, PieceGood E0 k hk UB P m0 R) :
    ParentGood E0 k hk UB P := by
  intro r hr
  unfold headFast at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨hv, hm0⟩, h⟩ := h
  cases hx : runStagesG (discT E0 k P pc.grid) m0 0 [[]] pc.bits pc.disc with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some x =>
    rw [hx] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases runStagesG_sound _ hr (by omega) m0 0 [[]] _ _ x hx (by omega) (by simp [pref]) with
      h1 | ⟨m, -, hm, c, hc⟩
    · rw [Nat.zero_add, h.2] at h1
      obtain ⟨R, hR, h1⟩ := List.mem_flatten.mp h1
      exact hp R hR r hr h1
    · exact Or.inl ⟨m, by omega, rawPhiGt_of_discOK hv (by omega) hc⟩

/-- A slice of length `1` holds its first element. -/
theorem forall_take_one {α : Type} {p : α → Prop} (l : List α) (s : ℕ) (d : α)
    (h : p ((l.drop s).headD d)) : ∀ x ∈ (l.drop s).take 1, p x := by
  intro x hx
  cases hl : l.drop s with
  | nil => rw [hl] at hx; cases hx
  | cons a t =>
    rw [hl] at hx h
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hx
    rw [hx]
    exact h

/-! ### The matrices of a level -/

/-- Every matrix of the blocks is valid at size `n`, and every discarded one has a Lagrangian
discard. -/
def LagGood (E0 : ℚ) (n : ℕ) (UB : List (List (M12 × Bool))) : Prop :=
  ∀ x ∈ UB.flatten, Valid n x.1 ∧ (x.2 = false → LagGt (blockZ x.1 (lev n)) (beta E0 n))

/-- The test of one matrix of level `m + 1`, with a Lagrangian certificate if it is discarded. -/
def matFast (E0 : ℚ) (m q : ℕ) (x : M12 × Bool) (c : Option LagFast) : Bool :=
  validB (m + 1) x.1 && (x.2 || match c with
    | some c => lagFast m q (beta E0 (m + 1)) x.1 c
    | none => false)

theorem lagGood_of_matFast {E0 : ℚ} {m q : ℕ} (hm : m < 12) {B : List (M12 × Bool)}
    {cs : List (Option LagFast)} (h : allPairs (matFast E0 m q) B cs = true) :
    LagGood E0 (m + 1) [B] := by
  intro x hx
  rw [List.flatten_singleton] at hx
  obtain ⟨c, hc⟩ := allPairs_sound _ _ _ h x hx
  simp only [matFast, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hv, hc⟩ := hc
  refine ⟨valid_of_validB hv, fun hf => ?_⟩
  rcases hc with h2 | h2
  · rw [hf] at h2; cases h2
  rcases c with _ | c
  · cases h2
  exact lagGt_of_lagFast hm (fun i j hi hj => (valid_of_validB hv).1 i j (by omega) (by omega)) h2

theorem lagGood_nil (E0 : ℚ) (n : ℕ) : LagGood E0 n [] := by
  intro x hx; simp at hx

theorem lagGood_append {E0 : ℚ} {n : ℕ} {A B : List (List (M12 × Bool))}
    (hA : LagGood E0 n A) (hB : LagGood E0 n B) : LagGood E0 n (A ++ B) := by
  intro x hx
  rw [List.flatten_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hA x hx
  · exact hB x hx

theorem lagGood_cons {E0 : ℚ} {n : ℕ} {B : List (M12 × Bool)} {A : List (List (M12 × Bool))}
    (hB : LagGood E0 n [B]) (hA : LagGood E0 n A) : LagGood E0 n (B :: A) :=
  lagGood_append (A := [B]) hB hA

theorem lagGood_flatten {E0 : ℚ} {n : ℕ} {Cs : List (List (List (M12 × Bool)))}
    (h : ∀ C ∈ Cs, LagGood E0 n C) : LagGood E0 n Cs.flatten := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := List.mem_flatten.mp hx
  obtain ⟨C, hC, hBC⟩ := List.mem_flatten.mp hB
  exact h C hC x (List.mem_flatten.mpr ⟨B, hBC, hxB⟩)

/-- A block from a piece `B.drop o |>.take c` and the rest `B.drop (o + c)`. -/
theorem lagGood_piece {E0 : ℚ} {n : ℕ} {B : List (M12 × Bool)} (o c : ℕ)
    (h1 : LagGood E0 n [(B.drop o).take c]) (h2 : LagGood E0 n [B.drop (o + c)]) :
    LagGood E0 n [B.drop o] := by
  intro x hx
  rw [List.flatten_singleton, ← List.take_append_drop c (B.drop o), List.drop_drop,
    List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x (by rw [List.flatten_singleton]; exact hx)
  · exact h2 x (by rw [List.flatten_singleton]; exact hx)

/-- The empty end of a block. -/
theorem lagGood_drop_length {E0 : ℚ} {n : ℕ} {B : List (M12 × Bool)} (o : ℕ)
    (h : B.length ≤ o) : LagGood E0 n [B.drop o] := by
  rw [List.drop_eq_nil_of_le h]
  intro x hx; simp at hx

theorem lagGood_of_drop_zero {E0 : ℚ} {n : ℕ} {B : List (M12 × Bool)}
    (h : LagGood E0 n [B.drop 0]) : LagGood E0 n [B] := by
  rwa [List.drop_zero] at h

/-- The alive matrices of blocks. -/
def aliveB (UB : List (List (M12 × Bool))) : List M12 := aliveU UB.flatten

theorem forall_aliveB_append {p : M12 → Prop} {A B : List (List (M12 × Bool))}
    (hA : ∀ P ∈ aliveB A, p P) (hB : ∀ P ∈ aliveB B, p P) : ∀ P ∈ aliveB (A ++ B), p P := by
  intro P hP
  simp only [aliveB, aliveU, List.flatten_append, List.filter_append, List.map_append,
    List.mem_append] at hP
  rcases hP with h | h
  · exact hA P h
  · exact hB P h

/-- Two consecutive slices of a list cover the slice they make up. -/
theorem forall_slice_split {α : Type} {p : α → Prop} (l : List α) (s n m : ℕ) (hm : m ≤ n)
    (h1 : ∀ x ∈ (l.drop s).take m, p x) (h2 : ∀ x ∈ (l.drop (s + m)).take (n - m), p x) :
    ∀ x ∈ (l.drop s).take n, p x := by
  intro x hx
  have he : (l.drop s).take n = (l.drop s).take m ++ (l.drop (s + m)).take (n - m) := by
    rw [← List.drop_drop, ← List.take_add, Nat.add_sub_cancel' hm]
  rw [he, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

/-- A slice from `0` of length at least the length of the list is the list. -/
theorem forall_of_slice {α : Type} {p : α → Prop} (l : List α) (n : ℕ) (hn : l.length ≤ n)
    (h : ∀ x ∈ (l.drop 0).take n, p x) : ∀ x ∈ l, p x := by
  rw [List.drop_zero, List.take_of_length_le hn] at h
  exact h

/-! ### The assembly -/

/-- **`CoverCheck` from the conditions of the levels**: the matrix `[2]` in level `1`, the levels
`k + 1 = 2, …, 12` given in blocks `UB (k + 1)` whose alive matrices are the parents of the next
step, every parent of level `k` good, every matrix of level `k + 1` valid with its Lagrangian
discard if discarded, and every matrix of level `12` a signed permutation of a pattern. -/
theorem coverCheck_of_good {N : ℕ} (Ls : Fin N → Fin 12 → Fin 12 → ℤ) (E0 : ℚ)
    (R : ℕ → List M12) (UB : ℕ → List (List (M12 × Bool))) (h1 : ∃ P, P ∈ R 1 ∧ Valid 1 P)
    (hR : ∀ k, 1 ≤ k → k < 12 → R (k + 1) = aliveB (UB (k + 1)))
    (hpar : ∀ k, 1 ≤ k → ∀ hk : k < 12, ∀ P ∈ R k, ParentGood E0 k hk (UB (k + 1)) P)
    (hlag : ∀ k, 1 ≤ k → k < 12 → LagGood E0 (k + 1) (UB (k + 1)))
    (hfin : ∀ P ∈ R 12, ∃ (c : Fin N) (p : Equiv.Perm (Fin 12)) (d : Fin 12 → ℤ),
      (∀ i, d i = 1 ∨ d i = -1) ∧ ∀ i j, Ls c i j * d i * d j = P (p i) (p j)) :
    CoverCheck Ls E0 := by
  refine ⟨R, h1, fun k hk1 hk P hP r hr => ?_, hfin⟩
  rcases hpar k hk1 hk P hP r hr with hd | ⟨x, hx, hsp⟩
  · exact Or.inl hd
  right
  obtain ⟨hv, hl⟩ := hlag k hk1 hk x hx
  refine ⟨x.1, hsp, hv, ?_⟩
  rw [hR k hk1 hk]
  cases hb : x.2
  · exact Or.inr (hl hb)
  · left
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, hb⟩, rfl⟩

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
