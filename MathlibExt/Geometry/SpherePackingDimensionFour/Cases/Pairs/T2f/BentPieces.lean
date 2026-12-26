/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Bridge for the slices of the pair (26,24), targeting M. Jaswal, "The sphere packing problem in
dimension 4" (2026), certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Pair2624Explicit

/-!
# BB7-T2f G3a: the rows of a (26,24) slice bounded piece by piece

The system of a slice of Table 4 (`bentSys`) has the bent caps (E.2),
`β_rs(u, u') = b_rs + t − γ_rs (t − t_rs)₊` with `t = w_rs u + w_sr u'`, and the mark set with the
floors `𝒰_{ℓ₀,ℓ}`. Its sets `𝒟_τ` are cut by the floors (`pairFloor`, `tripleFloor` of
`Pair2624Explicit.lean`). This file covers each `𝒟_τ` by pieces on which every cap is affine and the
marks satisfy finitely many linear inequalities, exactly as the deposit's checker does
(`checker/marked/two_class/products_signs.py`, `mark_domains` and `cap_parts`):

* `markBranches`: one list of mark rows per branch of the floors (the box `0 ≤ u ≤ ū`, raised to
  `ℓ₀` on the outer marks, and the branch's conditions with `ℓ` and the mark sum);
* `capParts`: for each side, the part `t ≤ t_rs` with the cap `b + t`, and the part `t ≥ t_rs` with
  the cap `b + γ t_rs + (1 − γ) t` (one part `b + t` when `γ = 0`).

The results:

* `bentPairBound_of_pieces`, `bentTripleBound_of_pieces`: a row is at most `L` on its set as soon
  as it is at most `L` on every piece (`PairPiece`, `TriplePiece`);
* `bentPairD`, `bentTripleD`: the sets of the rows; `domainsContain_bentD`: rows with these sets
  meet `DomainsContain` for `bentSys`; `rowsBounded_bent`: `RowsBounded` from the piece bounds.

The piece bounds are what a chart generator discharges, piece by piece.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f

open Finset D4Packing.Cases D4Packing.CasePairs D4Packing.CasePairsData

/-! ### Linear rows on the marks -/

/-- A row `Σ_a c_a u_a ≤ k` on `m` marks, as `(c, k)`. -/
abbrev Row (m : ℕ) := (Fin m → ℝ) × ℝ

/-- The row `ρ` holds at the marks `u`. -/
def Row.ok {m : ℕ} (ρ : Row m) (u : Fin m → ℝ) : Prop := ∑ a, ρ.1 a * u a ≤ ρ.2

/-- An affine cap `c₀ + Σ_a σ_a u_a` on `m` marks, as `(c₀, σ)`. -/
abbrev Cap (m : ℕ) := ℝ × (Fin m → ℝ)

/-- The value of an affine cap. -/
def Cap.val {m : ℕ} (c : Cap m) (u : Fin m → ℝ) : ℝ := c.1 + ∑ a, c.2 a * u a

/-- The vector `c e_a`. -/
def eV {m : ℕ} (a : Fin m) (c : ℝ) : Fin m → ℝ := fun b => if b = a then c else 0

/-- The vector of ones. -/
def ones (m : ℕ) : Fin m → ℝ := fun _ => 1

theorem sum_eV {m : ℕ} (a : Fin m) (c : ℝ) (u : Fin m → ℝ) : ∑ b, eV a c b * u b = c * u a := by
  simp [eV]

theorem sum_ones {m : ℕ} (u : Fin m → ℝ) : ∑ b, ones m b * u b = ∑ b, u b := by
  simp [ones]

/-! ### The floors' branches (`mark_domains`) -/

/-- The box rows: `−u_a ≤ −ℓ₀` for an outer mark, `−u_a ≤ 0` for an inner one, and
`u_a ≤ ū_{r_a}`. -/
def boxRows {m : ℕ} (cls : Fin m → Fin 2) (h : Fin 2 → ℝ) (ℓ0 : ℝ) : List (Row m) :=
  (List.finRange m).flatMap fun a =>
    [(eV a (-1), -(if cls a = 1 then ℓ0 else 0)), (eV a 1, h (cls a))]

/-- The branches of the floors for a tuple with classes `cls` (two outer points in all): no outer
mark, sum at most `1 − ℓ₀ − ℓ`; one outer mark `a`, either `u_a ≥ ℓ` and sum at most `1 − ℓ₀`, or
sum at most `1 − ℓ`; two or more, one branch `u_a ≥ ℓ` for each outer `a`, with sum at most `1`. -/
def markBranches {m : ℕ} (cls : Fin m → Fin 2) (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : List (List (Row m)) :=
  match (List.finRange m).filter (fun a => cls a = 1) with
  | [] => [boxRows cls h ℓ0 ++ [(ones m, 1 - ℓ0 - ℓ)]]
  | [a] => [boxRows cls h ℓ0 ++ [(eV a (-1), -ℓ), (ones m, 1 - ℓ0)],
      boxRows cls h ℓ0 ++ [(ones m, 1 - ℓ)]]
  | o => o.map fun a => boxRows cls h ℓ0 ++ [(eV a (-1), -ℓ), (ones m, 1)]

/-- The floors on the marks of a tuple, in the form of `markBranches`. -/
def FloorOK {m : ℕ} (cls : Fin m → Fin 2) (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (u : Fin m → ℝ) : Prop :=
  (∀ a, 0 ≤ u a ∧ u a ≤ h (cls a)) ∧ (∀ a, cls a = 1 → ℓ0 ≤ u a) ∧ ∑ a, u a ≤ 1 ∧
  match (List.finRange m).filter (fun a => cls a = 1) with
  | [] => ∑ a, u a ≤ 1 - ℓ0 - ℓ
  | [a] => (ℓ ≤ u a ∧ ∑ b, u b ≤ 1 - ℓ0) ∨ ∑ b, u b ≤ 1 - ℓ
  | o => ∃ a ∈ o, ℓ ≤ u a

theorem boxRows_ok {m : ℕ} {cls : Fin m → Fin 2} {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {u : Fin m → ℝ}
    (hu : FloorOK cls h ℓ0 ℓ u) : ∀ ρ ∈ boxRows cls h ℓ0, ρ.ok u := by
  intro ρ hρ
  simp only [boxRows, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hρ
  obtain ⟨a, rfl | rfl⟩ := hρ
  · simp only [Row.ok, sum_eV]
    split_ifs with h1
    · linarith [hu.2.1 a h1]
    · linarith [(hu.1 a).1]
  · simp only [Row.ok, sum_eV, one_mul]
    exact (hu.1 a).2

/-- **The floors' branches cover the marks**: marks meeting the floors meet every row of some
branch. -/
theorem exists_branch {m : ℕ} {cls : Fin m → Fin 2} {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {u : Fin m → ℝ}
    (hu : FloorOK cls h ℓ0 ℓ u) : ∃ dom ∈ markBranches cls h ℓ0 ℓ, ∀ ρ ∈ dom, ρ.ok u := by
  have hb := boxRows_ok hu
  obtain ⟨-, -, hs, hf⟩ := hu
  unfold markBranches
  revert hf
  generalize (List.finRange m).filter (fun a => cls a = 1) = o
  intro hf
  match o, hf with
  | [], hf =>
    refine ⟨_, List.mem_singleton_self _, fun ρ hρ => ?_⟩
    rcases List.mem_append.1 hρ with hρ | hρ
    · exact hb ρ hρ
    · simp only [List.mem_singleton] at hρ; subst hρ
      simpa [Row.ok, sum_ones] using hf
  | [a], hf =>
    rcases hf with ⟨hl, hs'⟩ | hs'
    · refine ⟨_, List.mem_cons_self .., fun ρ hρ => ?_⟩
      rcases List.mem_append.1 hρ with hρ | hρ
      · exact hb ρ hρ
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with rfl | rfl
        · simp only [Row.ok, sum_eV]; linarith
        · simpa [Row.ok, sum_ones] using hs'
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun ρ hρ => ?_⟩
      rcases List.mem_append.1 hρ with hρ | hρ
      · exact hb ρ hρ
      · simp only [List.mem_singleton] at hρ; subst hρ
        simpa [Row.ok, sum_ones] using hs'
  | a :: b :: o, hf =>
    obtain ⟨c, hc, hl⟩ := hf
    refine ⟨_, List.mem_map_of_mem hc, fun ρ hρ => ?_⟩
    rcases List.mem_append.1 hρ with hρ | hρ
    · exact hb ρ hρ
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · simp only [Row.ok, sum_eV]; linarith
      · simpa [Row.ok, sum_ones] using hs

/-! ### The bent caps' parts (`cap_parts`) -/

/-- The parts of the bent cap of the side `(i, j)` (positions of the tuple) of classes `(r, s)`:
`t ≤ t_rs` with the cap `b + t`, and `t ≥ t_rs` with `b + γ t_rs + (1 − γ) t`, `t` the slopes
`w_rs` at `i` and `w_sr` at `j`; one part `b + t` when `γ = 0`. -/
noncomputable def capParts {m : ℕ} (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2)
    (i j : Fin m) : List (List (Row m) × Cap m) :=
  let sl : Fin m → ℝ := fun a => eV i (w r s) a + eV j (w s r) a
  if γ r s = 0 then [([], (b r s, sl))] else
    [([(sl, tb h w r s)], (b r s, sl)),
     ([(fun a => -sl a, -tb h w r s)], (b r s + γ r s * tb h w r s, fun a => (1 - γ r s) * sl a))]

/-- **The parts cover the bent cap**: a cosine below the bent cap lies below the cap of a part
whose rows hold. -/
theorem exists_capPart {m : ℕ} {h : Fin 2 → ℝ} {b w γ : Fin 2 → Fin 2 → ℝ} {r s : Fin 2}
    {i j : Fin m} (u : Fin m → ℝ) (y : ℝ)
    (hy : y ≤ bentCap h b w γ r s (u i) (u j)) :
    ∃ p ∈ capParts h b w γ r s i j, (∀ ρ ∈ p.1, ρ.ok u) ∧ y ≤ p.2.val u := by
  have ht : ∑ a, (eV i (w r s) a + eV j (w s r) a) * u a = w r s * u i + w s r * u j := by
    simp only [add_mul, sum_add_distrib, sum_eV]
  have ht' : ∑ a, (-(eV i (w r s) a + eV j (w s r) a)) * u a =
      -(w r s * u i + w s r * u j) := by
    rw [← ht, ← sum_neg_distrib]; exact sum_congr rfl fun a _ => by ring
  have ht'' : ∑ a, (1 - γ r s) * (eV i (w r s) a + eV j (w s r) a) * u a =
      (1 - γ r s) * (w r s * u i + w s r * u j) := by
    rw [← ht, mul_sum]; exact sum_congr rfl fun a _ => by ring
  unfold bentCap bentRHS at hy
  unfold capParts
  split_ifs with hg
  · refine ⟨_, List.mem_singleton_self _, by simp, ?_⟩
    simp only [Cap.val, ht]
    rw [hg] at hy; linarith
  · by_cases hle : w r s * u i + w s r * u j ≤ tb h w r s
    · refine ⟨_, List.mem_cons_self .., ?_, ?_⟩
      · intro ρ hρ; simp only [List.mem_singleton] at hρ; subst hρ
        simpa [Row.ok, ht] using hle
      · simp only [Cap.val, ht]
        have : max (w r s * u i + w s r * u j - tb h w r s) 0 = 0 := max_eq_right (by linarith)
        rw [this] at hy; linarith
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_, ?_⟩
      · intro ρ hρ; simp only [List.mem_singleton] at hρ; subst hρ
        simp only [Row.ok, ht']; linarith
      · simp only [Cap.val]
        rw [ht'']
        have : max (w r s * u i + w s r * u j - tb h w r s) 0 =
            w r s * u i + w s r * u j - tb h w r s := max_eq_left (by linarith)
        rw [this] at hy; linarith

/-! ### Pieces and the row bounds -/

/-- A pair row `R y a b` is at most `L` on a piece: the marks `(a, b)` meeting the rows, the
cosine in `[−1, cap]`. -/
def PairPiece (rows : List (Row 2)) (cap : Cap 2) (L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ y (u : Fin 2 → ℝ), (∀ ρ ∈ rows, ρ.ok u) → -1 ≤ y → y ≤ cap.val u → R y (u 0) (u 1) ≤ L

/-- A triple row is at most `L` on a piece: the marks meeting the rows, each cosine in `[−1, cap]`
(sides `01`, `02`, `12`) and the Gram determinant nonnegative. -/
def TriplePiece (rows : List (Row 3)) (c01 c02 c12 : Cap 3) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ X Y Z (u : Fin 3 → ℝ), (∀ ρ ∈ rows, ρ.ok u) → -1 ≤ X → X ≤ c01.val u → -1 ≤ Y →
    Y ≤ c02.val u → -1 ≤ Z → Z ≤ c12.val u → 0 ≤ 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2 →
    R X Y Z (u 0) (u 1) (u 2) ≤ L

/-- The set of the pair rows of type `(r, s)` of a slice: `𝒟_rs` of `bentSys` cut by the floors. -/
def bentPairD (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2) :
    Set (ℝ × ℝ × ℝ) :=
  {d | d ∈ (bentSys h ℓ0 ℓ b w γ).pairDomain r s ∧ pairFloor ℓ0 ℓ r s d.2.1 d.2.2}

/-- The set of the triple rows of type `(r, s, t)` of a slice. -/
def bentTripleD (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s t : Fin 2) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {d | d ∈ (bentSys h ℓ0 ℓ b w γ).tripleDomain r s t ∧
    tripleFloor ℓ0 ℓ r s t d.2.1 d.2.2.1 d.2.2.2}

-- Each class case closes after one `simp`.
set_option linter.flexible false in
theorem floorOK_pair {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {r s : Fin 2} {a b : ℝ}
    (ha : 0 ≤ a ∧ a ≤ h r) (hb : 0 ≤ b ∧ b ≤ h s) (hs : a + b ≤ 1)
    (hf : pairFloor ℓ0 ℓ r s a b) : FloorOK ![r, s] h ℓ0 ℓ ![a, b] := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hf
  refine ⟨fun i => by fin_cases i <;> simpa using ‹_›, fun i hi => ?_, by simpa using hs, ?_⟩
  · fin_cases i
    · exact f1 (by simpa using hi)
    · exact f2 (by simpa using hi)
  · generalize hF : (List.finRange 2).filter (fun a => (![r, s] : Fin 2 → Fin 2) a = 1) = o
    fin_cases r <;> fin_cases s <;> simp [List.finRange_succ] at hF <;>
      subst hF <;> simp [Fin.sum_univ_two] at f1 f2 f3 f4 f5 f6 ⊢ <;> assumption

-- Each class case closes after one `simp`.
set_option linter.flexible false in
theorem floorOK_triple {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {r s t : Fin 2} {a b c : ℝ}
    (ha : 0 ≤ a ∧ a ≤ h r) (hb : 0 ≤ b ∧ b ≤ h s) (hc : 0 ≤ c ∧ c ≤ h t) (hs : a + b + c ≤ 1)
    (hf : tripleFloor ℓ0 ℓ r s t a b c) : FloorOK ![r, s, t] h ℓ0 ℓ ![a, b, c] := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hf
  have hs' : ∑ i, (![a, b, c] : Fin 3 → ℝ) i = a + b + c := by simp [Fin.sum_univ_three]
  refine ⟨fun i => by fin_cases i <;> simpa using ‹_›, fun i hi => ?_, by rw [hs']; exact hs, ?_⟩
  · fin_cases i
    · exact f1 (by simpa using hi)
    · exact f2 (by simpa using hi)
    · exact f3 (by simpa using hi)
  · generalize hF :
      (List.finRange 3).filter (fun a => (![r, s, t] : Fin 3 → Fin 2) a = 1) = o
    fin_cases r <;> fin_cases s <;> fin_cases t <;>
      simp [List.finRange_succ] at hF <;>
      subst hF <;> simp [Fin.sum_univ_three] at f4 f5 f6 f7 f8 f9 f10 ⊢ <;>
      first
        | assumption
        | (rcases f4 with h | h
           · exact Or.inl h
           · exact Or.inr (Or.inl h))

private theorem ok_append {m : ℕ} {u : Fin m → ℝ} {A B : List (Row m)} (hA : ∀ ρ ∈ A, ρ.ok u)
    (hB : ∀ ρ ∈ B, ρ.ok u) : ∀ ρ ∈ A ++ B, ρ.ok u :=
  fun ρ hρ => (List.mem_append.1 hρ).elim (hA ρ) (hB ρ)

/-- **A pair row bounded piece by piece**: at most `L` on its set `bentPairD` once at most `L` on
every piece (floors' branch × part of the cap). -/
theorem bentPairBound_of_pieces {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ}
    {r s : Fin 2} {L : ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    (hP : ∀ dom ∈ markBranches ![r, s] h ℓ0 ℓ, ∀ p ∈ capParts h b w γ r s (0 : Fin 2) 1,
      PairPiece (dom ++ p.1) p.2 L R) :
    ∀ d ∈ bentPairD h ℓ0 ℓ b w γ r s, R d.1 d.2.1 d.2.2 ≤ L := by
  rintro ⟨y, a, b'⟩ ⟨⟨ha, hb, hs, hy0, hy1⟩, hf⟩
  change y ≤ bentCap h b w γ r s a b' at hy1
  obtain ⟨dom, hdom, hdok⟩ := exists_branch (floorOK_pair ha hb hs hf)
  obtain ⟨p, hp, hpok, hy⟩ := exists_capPart (m := 2) (i := 0) (j := 1) ![a, b'] y
    (by simpa using hy1)
  simpa using hP dom hdom p hp y ![a, b'] (ok_append hdok hpok) hy0 hy

/-- **A triple row bounded piece by piece**: at most `L` on its set `bentTripleD` once at most `L`
on every piece (floors' branch × a part of the cap of each side `01`, `02`, `12`). -/
theorem bentTripleBound_of_pieces {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ}
    {r s t : Fin 2} {L : ℝ} {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hT : ∀ dom ∈ markBranches ![r, s, t] h ℓ0 ℓ,
      ∀ p01 ∈ capParts h b w γ r s (0 : Fin 3) 1, ∀ p02 ∈ capParts h b w γ r t (0 : Fin 3) 2,
      ∀ p12 ∈ capParts h b w γ s t (1 : Fin 3) 2,
        TriplePiece (dom ++ p01.1 ++ p02.1 ++ p12.1) p01.2 p02.2 p12.2 L R) :
    ∀ d ∈ bentTripleD h ℓ0 ℓ b w γ r s t, R d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ L := by
  rintro ⟨⟨X, Y, Z⟩, a, b', c⟩ ⟨⟨ha, hb, hc, hs, ⟨hX0, hX1⟩, ⟨hY0, hY1⟩, ⟨hZ0, hZ1⟩, hg⟩, hf⟩
  change X ≤ bentCap h b w γ r s a b' at hX1
  change Y ≤ bentCap h b w γ r t a c at hY1
  change Z ≤ bentCap h b w γ s t b' c at hZ1
  obtain ⟨dom, hdom, hdok⟩ := exists_branch (floorOK_triple ha hb hc hs hf)
  obtain ⟨p01, hp01, ok01, hX⟩ := exists_capPart (m := 3) (i := 0) (j := 1)
    ![a, b', c] X (by simpa using hX1)
  obtain ⟨p02, hp02, ok02, hY⟩ := exists_capPart (m := 3) (i := 0) (j := 2)
    ![a, b', c] Y (by simpa using hY1)
  obtain ⟨p12, hp12, ok12, hZ⟩ := exists_capPart (m := 3) (i := 1) (j := 2)
    ![a, b', c] Z (by simpa using hZ1)
  simpa using hT dom hdom p01 hp01 p02 hp02 p12 hp12 X Y Z ![a, b', c]
    (ok_append (ok_append (ok_append hdok ok01) ok02) ok12) hX0 hX hY0 hY hZ0 hZ hg

/-! ### The conditions `DomainsContain` and `RowsBounded` for a slice -/

/-- Rows whose sets are `bentPairD`, `bentTripleD` meet `DomainsContain` for `bentSys`. -/
theorem domainsContain_bentD (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ)
    (P : List (D4Packing.Marked.PairRow (Fin 2))) (T : List (D4Packing.Marked.TripleRow (Fin 2)))
    (hPD : ∀ ρ ∈ P, ρ.D = bentPairD h ℓ0 ℓ b w γ ρ.r ρ.s)
    (hTD : ∀ ρ ∈ T, ρ.D = bentTripleD h ℓ0 ℓ b w γ ρ.r ρ.s ρ.t) :
    D4Packing.MarkedExplicit.DomainsContain (bentSys h ℓ0 ℓ b w γ) P T :=
  domainsContain_floor h ℓ0 ℓ b w γ P T (fun ρ hρ => (hPD ρ hρ).symm ▸ le_rfl)
    (fun ρ hρ => (hTD ρ hρ).symm ▸ le_rfl)

/-- **`RowsBounded` for a slice from its pieces.** -/
theorem rowsBounded_bent (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ)
    (P : List (D4Packing.Marked.PairRow (Fin 2))) (T : List (D4Packing.Marked.TripleRow (Fin 2)))
    (hPD : ∀ ρ ∈ P, ρ.D = bentPairD h ℓ0 ℓ b w γ ρ.r ρ.s)
    (hTD : ∀ ρ ∈ T, ρ.D = bentTripleD h ℓ0 ℓ b w γ ρ.r ρ.s ρ.t)
    (hP : ∀ ρ ∈ P, ∀ dom ∈ markBranches ![ρ.r, ρ.s] h ℓ0 ℓ,
      ∀ p ∈ capParts h b w γ ρ.r ρ.s (0 : Fin 2) 1, PairPiece (dom ++ p.1) p.2 ρ.L ρ.R)
    (hT : ∀ ρ ∈ T, ∀ dom ∈ markBranches ![ρ.r, ρ.s, ρ.t] h ℓ0 ℓ,
      ∀ p01 ∈ capParts h b w γ ρ.r ρ.s (0 : Fin 3) 1,
      ∀ p02 ∈ capParts h b w γ ρ.r ρ.t (0 : Fin 3) 2,
      ∀ p12 ∈ capParts h b w γ ρ.s ρ.t (1 : Fin 3) 2,
        TriplePiece (dom ++ p01.1 ++ p02.1 ++ p12.1) p01.2 p02.2 p12.2 ρ.L ρ.R) :
    D4Packing.Marked.RowsBounded P T := by
  refine ⟨fun ρ hρ d hd => ?_, fun ρ hρ d hd => ?_⟩
  · rw [hPD ρ hρ] at hd
    exact bentPairBound_of_pieces (hP ρ hρ) d hd
  · rw [hTD ρ hρ] at hd
    exact bentTripleBound_of_pieces (hT ρ hρ) d hd

end D4Packing.CasePairs.T2f
