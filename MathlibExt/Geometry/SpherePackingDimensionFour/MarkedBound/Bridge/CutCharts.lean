/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Charts

@[expose] public section

set_option autoImplicit false

/-!
# The marked-certificate bridge: pair charts on the cut box

The marks of two distinct points satisfy `a + b ≤ 1` (they are marks of some `u` with `Σ u = 1`),
and `pairD` keeps that condition. When `ū_r + ū_s > 1` the corner `(ū_r, ū_s)` of the box is not
in the domain, and a row may exceed its bound there (it does in the Jaswal slice
`pole_2.379-2.385`). Here the chart reduction of `pair_le` is redone on the cut box
`{0 ≤ a ≤ h₁, 0 ≤ b ≤ h₂, a + b ≤ 1}`: `le_of_charts` with a second, fixed "cosine" `x₁ = 1` whose
cap is `2 − a − b`.

* `PairChartsCut`, `pair_le_cut`: the chart conditions (vertices of the cut box with every cosine
  up to the cap, its boundary with the cosine at the cap) and the bound they give.
* `pairChartsCut_of_pieces`: for `h₁, h₂ ≤ 1 < h₁ + h₂`, the conditions from five vertex charts
  and five edge charts; `pairChartsCut_flat` for `h₂ = 0`.
* `PairBound`, `TripleBound`: the bounds of a row on its domain (`pairD`, `tripleD`), the form in
  which `rowsBounded_bound` takes them, with `pairBound_of_charts`, `pairBound_of_cut`,
  `tripleBound_of_charts` and `mono`.
-/

namespace D4Packing.MarkedBridge.Charts

open Finset

/-- The chart conditions of a pair row on the cut box: at the vertices of
`{0 ≤ a ≤ h₁, 0 ≤ b ≤ h₂, a + b ≤ 1}` for every cosine up to the cap, and on its boundary with the
cosine at the cap. -/
def PairChartsCut (h1 h2 c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b, ((a = 0 ∨ a = h1) ∧ (b = 0 ∨ b = h2 ∨ a + b = 1) ∨ (b = 0 ∨ b = h2) ∧ a + b = 1) →
      0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → a + b ≤ 1 →
      ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b → R y a b ≤ L) ∧
    ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → a + b ≤ 1 →
      (a = 0 ∨ a = h1 ∨ b = 0 ∨ b = h2 ∨ a + b = 1) → -1 ≤ c0 + w1 * a + w2 * b →
      R (c0 + w1 * a + w2 * b) a b ≤ L

/-- **The pair charts on the cut box.** A pair row affine in its marks is at most `L` on
`{0 ≤ a ≤ h₁, 0 ≤ b ≤ h₂, a + b ≤ 1, −1 ≤ y ≤ c₀ + w₁ a + w₂ b}` once `PairChartsCut` holds. -/
theorem pair_le_cut (h1 h2 c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (A B1 B2 : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    (hC : PairChartsCut h1 h2 c0 w1 w2 L R)
    (y a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ h1) (hb0 : 0 ≤ b) (hb1 : b ≤ h2) (hab : a + b ≤ 1)
    (hy0 : -1 ≤ y) (hy1 : y ≤ c0 + w1 * a + w2 * b) : R y a b ≤ L := by
  obtain ⟨hV, hE⟩ := hC
  have hcap0 : ∀ u : Fin 2 → ℝ, cap ![c0, 2] ![![w1, w2], ![-1, -1]] u 0 =
      c0 + w1 * u 0 + w2 * u 1 := fun u => by
    simp [cap, Fin.sum_univ_two, add_assoc]
  have hcap1 : ∀ u : Fin 2 → ℝ, cap ![c0, 2] ![![w1, w2], ![-1, -1]] u 1 = 2 - u 0 - u 1 :=
    fun u => by simp [cap, Fin.sum_univ_two]; ring
  have key := le_of_charts (σ := Fin 2) ![h1, h2] ![c0, 2] ![![w1, w2], ![-1, -1]]
    (fun x u => R (x 0) (u 0) (u 1)) (fun x => A (x 0)) (fun x => ![B1 (x 0), B2 (x 0)])
    (fun x u => by simp [hR, Fin.sum_univ_two, add_assoc]) L (fun x => x 1 = 1) ?_ ![y, 1]
    (by simp) ![a, b]
    ⟨fun i => by fin_cases i <;> simp [*],
      fun e => by
        fin_cases e
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          rw [hcap0]; simpa using ⟨hy0, hy1⟩
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [hcap1]; simp; linarith⟩
  · simpa using key
  intro F J hJ p hp hG
  obtain ⟨⟨hbox, hcp⟩, hF0, hF1, hJt⟩ := hp
  have b0 := hbox 0
  have b1 := hbox 1
  have c := hcp 0
  have c1 := hcp 1
  rw [hcap0] at c
  rw [hcap1, hG] at c1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at b0 b1
  have hs : p.2 0 + p.2 1 ≤ 1 := by linarith [c1.2]
  have fix0 : F 0 ≠ none → p.2 0 = 0 ∨ p.2 0 = h1 := fun hn => by
    rcases ho : F 0 with _ | (_ | _)
    · exact absurd ho hn
    · exact Or.inl (hF0 0 ho)
    · exact Or.inr (by simpa using hF1 0 ho)
  have fix1 : F 1 ≠ none → p.2 1 = 0 ∨ p.2 1 = h2 := fun hn => by
    rcases ho : F 1 with _ | (_ | _)
    · exact absurd ho hn
    · exact Or.inl (hF0 1 ho)
    · exact Or.inr (by simpa using hF1 1 ho)
  have hnf : nfree F = (if F 0 = none then 1 else 0) + (if F 1 = none then 1 else 0) := by
    unfold nfree
    rw [Finset.card_filter, Fin.sum_univ_two]
  have tight0 : (0 : Fin 2) ∈ J → p.1 0 = c0 + w1 * p.2 0 + w2 * p.2 1 := fun h0 => by
    have := hJt 0 h0; rwa [hcap0] at this
  have tight1 : (1 : Fin 2) ∈ J → p.2 0 + p.2 1 = 1 := fun h1' => by
    have := hJt 1 h1'; rw [hcap1, hG] at this; linarith
  have edge : (0 : Fin 2) ∈ J → (p.2 0 = 0 ∨ p.2 0 = h1 ∨ p.2 1 = 0 ∨ p.2 1 = h2 ∨
      p.2 0 + p.2 1 = 1) → R (p.1 0) (p.2 0) (p.2 1) ≤ L := fun h0 hon => by
    rw [tight0 h0]
    exact hE _ _ b0.1 b0.2 b1.1 b1.2 hs hon (tight0 h0 ▸ c.1)
  have one_mem : J.card = 1 → (0 : Fin 2) ∈ J ∨ (1 : Fin 2) ∈ J := fun h => by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    fin_cases e
    · exact Or.inl he
    · exact Or.inr he
  by_cases n0 : F 0 = none <;> by_cases n1 : F 1 = none
  · simp only [n0, n1, ↓reduceIte] at hnf
    have hJu : J = univ := Finset.eq_univ_of_card J (by simpa using hJ.trans hnf)
    exact edge (by simp [hJu]) (Or.inr (Or.inr (Or.inr (Or.inr (tight1 (by simp [hJu]))))))
  · simp only [n0, n1, ↓reduceIte] at hnf
    rcases one_mem (by omega) with h0 | h1'
    · rcases fix1 n1 with e | e
      · exact edge h0 (Or.inr (Or.inr (Or.inl e)))
      · exact edge h0 (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact hV _ _ (Or.inr ⟨fix1 n1, tight1 h1'⟩) b0.1 b0.2 b1.1 b1.2 hs _ c.1 c.2
  · simp only [n0, n1, ↓reduceIte] at hnf
    rcases one_mem (by omega) with h0 | h1'
    · rcases fix0 n0 with e | e
      · exact edge h0 (Or.inl e)
      · exact edge h0 (Or.inr (Or.inl e))
    · exact hV _ _ (Or.inl ⟨fix0 n0, Or.inr (Or.inr (tight1 h1'))⟩) b0.1 b0.2 b1.1 b1.2 hs _ c.1
        c.2
  · simp only [n0, n1, ↓reduceIte] at hnf
    have h0' := fix0 n0
    have h1' := fix1 n1
    exact hV _ _ (Or.inl ⟨h0', by rcases h1' with e | e <;> simp [e]⟩) b0.1 b0.2 b1.1 b1.2 hs _
      c.1 c.2

/-- The bound of a pair row on its domain: marks in `[0, h₁] × [0, h₂]` with `a + b ≤ 1`, the
cosine between `−1` and the cap `c₀ + w₁ a + w₂ b`. -/
def PairBound (h1 h2 c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ y a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → a + b ≤ 1 → -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
    R y a b ≤ L

theorem pairBound_of_charts {h1 h2 c0 w1 w2 L : ℝ} {R : ℝ → ℝ → ℝ → ℝ} (A B1 B2 : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b) (hC : PairCharts h1 h2 c0 w1 w2 L R) :
    PairBound h1 h2 c0 w1 w2 L R := fun y a b ha0 ha1 hb0 hb1 _ hy0 hy1 =>
  pair_le h1 h2 c0 w1 w2 L R A B1 B2 hR hC.1 hC.2.1 hC.2.2 y a b ha0 ha1 hb0 hb1 hy0 hy1

theorem pairBound_of_cut {h1 h2 c0 w1 w2 L : ℝ} {R : ℝ → ℝ → ℝ → ℝ} (A B1 B2 : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b) (hC : PairChartsCut h1 h2 c0 w1 w2 L R) :
    PairBound h1 h2 c0 w1 w2 L R := fun y a b ha0 ha1 hb0 hb1 hab hy0 hy1 =>
  pair_le_cut h1 h2 c0 w1 w2 L R A B1 B2 hR hC y a b ha0 ha1 hb0 hb1 hab hy0 hy1

/-- A smaller box: the bound on `[0, h₁'] × [0, h₂']` gives it on `[0, h₁] × [0, h₂]`. -/
theorem PairBound.mono {h1 h2 h1' h2' c0 w1 w2 L : ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    (hB : PairBound h1' h2' c0 w1 w2 L R) (e1 : h1 ≤ h1') (e2 : h2 ≤ h2') :
    PairBound h1 h2 c0 w1 w2 L R := fun y a b ha0 ha1 hb0 hb1 hab hy0 hy1 =>
  hB y a b ha0 (ha1.trans e1) hb0 (hb1.trans e2) hab hy0 hy1

/-- An edge of the cut box with the cosine at the cap: `a = p_a + s d_a`, `b = p_b + s d_b`. -/
def EdgeOK (c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (pa pb da db : ℝ) : Prop :=
  ∀ s, 0 ≤ s → s ≤ 1 →
    R (c0 + w1 * (pa + s * da) + w2 * (pb + s * db)) (pa + s * da) (pb + s * db) ≤ L

/-- A vertex of the cut box with every cosine up to the cap. -/
def VertexOK (c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b → R y a b ≤ L

theorem EdgeOK.at {c0 w1 w2 L : ℝ} {R : ℝ → ℝ → ℝ → ℝ} {pa pb da db : ℝ}
    (h : EdgeOK c0 w1 w2 L R pa pb da db) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (a b : ℝ)
    (ha : a = pa + s * da) (hb : b = pb + s * db) : R (c0 + w1 * a + w2 * b) a b ≤ L := by
  subst ha hb; exact h s hs0 hs1

/-- **The cut box, `h₁, h₂ ≤ 1 < h₁ + h₂`**: five vertices `(0,0), (h₁,0), (0,h₂), (h₁,1−h₁),
(1−h₂,h₂)` and five edges. -/
theorem pairChartsCut_of_pieces {h1 h2 c0 w1 w2 L : ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    (p1 : 0 < h1) (p2 : 0 < h2) (q1 : h1 ≤ 1) (q2 : h2 ≤ 1) (q : 1 < h1 + h2)
    (v00 : VertexOK c0 w1 w2 L R 0 0) (v10 : VertexOK c0 w1 w2 L R h1 0)
    (v01 : VertexOK c0 w1 w2 L R 0 h2) (vA : VertexOK c0 w1 w2 L R h1 (1 - h1))
    (vB : VertexOK c0 w1 w2 L R (1 - h2) h2)
    (e1 : EdgeOK c0 w1 w2 L R 0 0 h1 0) (e2 : EdgeOK c0 w1 w2 L R 0 0 0 h2)
    (e3 : EdgeOK c0 w1 w2 L R h1 0 0 (1 - h1)) (e4 : EdgeOK c0 w1 w2 L R 0 h2 (1 - h2) 0)
    (e5 : EdgeOK c0 w1 w2 L R (1 - h2) h2 (h1 + h2 - 1) (-(h1 + h2 - 1))) :
    PairChartsCut h1 h2 c0 w1 w2 L R := by
  refine ⟨fun a b hv ha0 ha1 hb0 hb1 hab y hy0 hy1 => ?_, fun a b ha0 ha1 hb0 hb1 hab hon _ => ?_⟩
  · rcases hv with ⟨ha | ha, hb | hb | hb⟩ | ⟨hb | hb, hab1⟩ <;> subst_vars
    · exact v00 y hy0 hy1
    · exact v01 y hy0 hy1
    · have : b = 1 := by linarith
      subst this
      have : h2 = 1 := by linarith
      subst this; exact v01 y hy0 hy1
    · exact v10 y hy0 hy1
    · exfalso; linarith
    · have : b = 1 - a := by linarith
      subst this; exact vA y hy0 hy1
    · have : a = 1 := by linarith
      subst this
      have : h1 = 1 := by linarith
      subst this; exact v10 y hy0 hy1
    · have : a = 1 - b := by linarith
      subst this; exact vB y hy0 hy1
  · rcases hon with h | h | h | h | h
    · exact e2.at (b / h2) (by positivity) ((div_le_one p2).2 hb1) a b (by simp [h])
        (by field_simp; ring)
    · by_cases hz : 1 - h1 = 0
      · exact e3.at 0 le_rfl zero_le_one a b (by simp [h]) (by simp; linarith)
      · have hpos : 0 < 1 - h1 := lt_of_le_of_ne (by linarith) (Ne.symm hz)
        exact e3.at (b / (1 - h1)) (by positivity) ((div_le_one hpos).2 (by linarith)) a b
          (by simp [h]) (by field_simp; ring)
    · exact e1.at (a / h1) (by positivity) ((div_le_one p1).2 ha1) a b (by field_simp; ring)
        (by simp [h])
    · by_cases hz : 1 - h2 = 0
      · exact e4.at 0 le_rfl zero_le_one a b (by simp; linarith) (by simp [h])
      · have hpos : 0 < 1 - h2 := lt_of_le_of_ne (by linarith) (Ne.symm hz)
        exact e4.at (a / (1 - h2)) (by positivity) ((div_le_one hpos).2 (by linarith)) a b
          (by field_simp; ring) (by simp [h])
    · have hpos : 0 < h1 + h2 - 1 := by linarith
      exact e5.at ((a - (1 - h2)) / (h1 + h2 - 1)) (div_nonneg (by linarith) hpos.le)
        ((div_le_one hpos).2 (by linarith)) a b (by field_simp; ring) (by field_simp; linarith)

/-- **The flat box, `h₂ = 0`, `h₁ ≤ 1`** (a pair with the pole): two vertices and one edge. -/
theorem pairChartsCut_flat {h1 c0 w1 w2 L : ℝ} {R : ℝ → ℝ → ℝ → ℝ} (p1 : 0 < h1) (q1 : h1 ≤ 1)
    (v00 : VertexOK c0 w1 w2 L R 0 0) (v10 : VertexOK c0 w1 w2 L R h1 0)
    (e1 : EdgeOK c0 w1 w2 L R 0 0 h1 0) : PairChartsCut h1 0 c0 w1 w2 L R := by
  refine ⟨fun a b _ ha0 ha1 hb0 hb1 _ y hy0 hy1 => ?_, fun a b ha0 ha1 hb0 hb1 _ _ _ => ?_⟩
  · have hb : b = 0 := le_antisymm hb1 hb0
    subst hb
    rcases eq_or_lt_of_le ha0 with h | h
    · subst h; exact v00 y hy0 hy1
    · rcases eq_or_lt_of_le ha1 with h' | h'
      · subst h'; exact v10 y hy0 hy1
      · exfalso
        rename_i hv _
        rcases hv with ⟨ha | ha, -⟩ | ⟨-, hab1⟩
        · linarith
        · linarith
        · simp at hab1; linarith
  · have hb : b = 0 := le_antisymm hb1 hb0
    exact e1.at (a / h1) (by positivity) ((div_le_one p1).2 ha1) a b (by field_simp; ring)
      (by simp [hb])

/-- The bound of a triple row on its domain: marks in the box with `a + b + d ≤ 1`, cosines between
`−1` and their caps, Gram determinant `≥ 0`. -/
def TripleBound (h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ X Y Z a b d, 0 ≤ a → a ≤ h0 → 0 ≤ b → b ≤ h1 → 0 ≤ d → d ≤ h2 → a + b + d ≤ 1 →
    -1 ≤ X → X ≤ b01 + w01 * a + w10 * b → -1 ≤ Y → Y ≤ b02 + w02 * a + w20 * d →
    -1 ≤ Z → Z ≤ b12 + w12 * b + w21 * d → 0 ≤ 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2 →
    R X Y Z a b d ≤ L

theorem tripleBound_of_charts {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (A B0 B1 B2 : ℝ → ℝ → ℝ → ℝ)
    (hR : ∀ X Y Z a b d, R X Y Z a b d = A X Y Z + B0 X Y Z * a + B1 X Y Z * b + B2 X Y Z * d)
    (hC : TripleCharts h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R) :
    TripleBound h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R :=
  fun X Y Z a b d ha0 ha1 hb0 hb1 hd0 hd1 _ hX0 hX1 hY0 hY1 hZ0 hZ1 hg =>
    triple_le _ _ _ _ _ _ _ _ _ _ _ _ _ R A B0 B1 B2 hR hC X Y Z a b d ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
      ⟨hd0, hd1⟩ ⟨hX0, hX1⟩ ⟨hY0, hY1⟩ ⟨hZ0, hZ1⟩ hg

/-- A smaller box for a triple row. -/
theorem TripleBound.mono {h0 h1 h2 h0' h1' h2' b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hB : TripleBound h0' h1' h2' b01 b02 b12 w01 w10 w02 w20 w12 w21 L R) (e0 : h0 ≤ h0')
    (e1 : h1 ≤ h1') (e2 : h2 ≤ h2') :
    TripleBound h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R :=
  fun X Y Z a b d ha0 ha1 hb0 hb1 hd0 hd1 =>
    hB X Y Z a b d ha0 (ha1.trans e0) hb0 (hb1.trans e1) hd0 (hd1.trans e2)

end D4Packing.MarkedBridge.Charts
