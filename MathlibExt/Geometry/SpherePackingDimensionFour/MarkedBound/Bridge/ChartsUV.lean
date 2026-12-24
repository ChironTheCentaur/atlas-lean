/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Bounds
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.MeanData

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

/-!
# The marked-certificate bridge: pair charts for rows with a `u v` term

In the mean mode and with mark moments the pair rows are not affine in the marks but bilinear:
`R y a b = A y + B₁ y a + B₂ y b + W y a b` (`BilP`). For a fixed cosine `y` such a row is affine
along every line parallel to an axis of the mark box, so on the set of marks of the box whose cap
is at least `y` its largest value is at a corner of the box or where the cap equals `y`. Hence
(`pair_le_uv`) the row is at most `L` on its domain once

* at the four corners of the mark box it is at most `L` for every cosine in `[−1, cap]`, and
* on the **cap face** it is at most `L`: `R (c₀ + w₁ a + w₂ b) a b ≤ L` for every `(a, b)` in the
  box with cap at least `−1` (a polynomial in two variables).

These are `PairChartsUV`; no sign of `w₁`, `w₂` is needed. `rowsBoundedM_of` gives `RowsBounded`
for the rows of a `FormDataM` certificate (pair rows `G2M`, triple rows `FormData.G3`) from
`PairChartsUV` of every pair row and `TripleCharts` of every triple row.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit Charts
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- A pair row bilinear in its marks. -/
def BilP (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B1 B2 W : ℝ → ℝ, ∀ y a b, f y a b = A y + B1 y * a + B2 y * b + W y * a * b

namespace BilP

theorem of_affP {f : ℝ → ℝ → ℝ → ℝ} (hf : AffP f) : BilP f := by
  obtain ⟨A, B, D, h⟩ := hf
  exact ⟨A, B, D, fun _ => 0, fun y a b => by rw [h]; ring⟩

/-- A term `W y a b`. -/
theorem uv (W : ℝ → ℝ) : BilP (fun y a b => W y * a * b) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, W, fun y a b => by ring⟩

theorem add {f g : ℝ → ℝ → ℝ → ℝ} (hf : BilP f) (hg : BilP g) :
    BilP (fun y a b => f y a b + g y a b) := by
  obtain ⟨A, B, D, W, h⟩ := hf
  obtain ⟨A', B', D', W', h'⟩ := hg
  exact ⟨fun y => A y + A' y, fun y => B y + B' y, fun y => D y + D' y, fun y => W y + W' y,
    fun y a b => by dsimp only; rw [h, h']; ring⟩

theorem const_mul (c : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : BilP f) :
    BilP (fun y a b => c * f y a b) := by
  obtain ⟨A, B, D, W, h⟩ := hf
  exact ⟨fun y => c * A y, fun y => c * B y, fun y => c * D y, fun y => c * W y,
    fun y a b => by dsimp only; rw [h]; ring⟩

theorem swap {f : ℝ → ℝ → ℝ → ℝ} (hf : BilP f) : BilP (fun y a b => f y b a) := by
  obtain ⟨A, B, D, W, h⟩ := hf
  exact ⟨A, D, B, W, fun y a b => by dsimp only; rw [h]; ring⟩

end BilP

namespace Charts

/-- **An affine function on an interval cut by a cap.** If `g` is affine on `[0, h]`, `t` is in
`[0, h]` with `y ≤ k + w t`, and `g ≤ L` at every such point that is `0`, `h` or on the cap
(`k + w t' = y`), then `g t ≤ L`. -/
theorem affine_cut_le (h k w y L p q : ℝ) (g : ℝ → ℝ) (hg : ∀ t, g t = p + q * t)
    (hE : ∀ t', 0 ≤ t' → t' ≤ h → y ≤ k + w * t' → (t' = 0 ∨ t' = h ∨ k + w * t' = y) →
      g t' ≤ L)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ h) (hty : y ≤ k + w * t) : g t ≤ L := by
  -- the endpoints `lo ≤ t ≤ hi` of the interval of admissible points
  obtain ⟨lo, hi, hlo0, hlo1, hloy, hloE, hhi0, hhi1, hhiy, hhiE, hlt, hth⟩ :
      ∃ lo hi : ℝ, 0 ≤ lo ∧ lo ≤ h ∧ y ≤ k + w * lo ∧ (lo = 0 ∨ lo = h ∨ k + w * lo = y) ∧
        0 ≤ hi ∧ hi ≤ h ∧ y ≤ k + w * hi ∧ (hi = 0 ∨ hi = h ∨ k + w * hi = y) ∧
        lo ≤ t ∧ t ≤ hi := by
    rcases lt_trichotomy w 0 with hw | hw | hw
    · -- the admissible points are `[0, min h ((y - k)/w)]`
      by_cases hc : y ≤ k + w * h
      · exact ⟨0, h, le_rfl, ht0.trans ht1, by nlinarith, Or.inl rfl, ht0.trans ht1, le_rfl, hc,
          Or.inr (Or.inl rfl), ht0, ht1⟩
      · push Not at hc
        refine ⟨0, (y - k) / w, le_rfl, ht0.trans ht1, by nlinarith, Or.inl rfl, ?_, ?_, ?_,
          Or.inr (Or.inr ?_), ht0, ?_⟩
        · rw [div_nonneg_iff]; right; constructor <;> nlinarith
        · rw [div_le_iff_of_neg hw]; nlinarith
        · rw [mul_div_cancel₀ _ hw.ne]; linarith
        · rw [mul_div_cancel₀ _ hw.ne]; ring
        · rw [le_div_iff_of_neg hw]; linarith
    · subst hw
      exact ⟨0, h, le_rfl, ht0.trans ht1, by simpa using hty, Or.inl rfl, ht0.trans ht1, le_rfl,
        by simpa using hty, Or.inr (Or.inl rfl), ht0, ht1⟩
    · by_cases hc : y ≤ k
      · exact ⟨0, h, le_rfl, ht0.trans ht1, by simpa using hc, Or.inl rfl, ht0.trans ht1, le_rfl,
          by nlinarith, Or.inr (Or.inl rfl), ht0, ht1⟩
      · push Not at hc
        refine ⟨(y - k) / w, h, ?_, ?_, ?_, Or.inr (Or.inr ?_), ht0.trans ht1, le_rfl, by nlinarith,
          Or.inr (Or.inl rfl), ?_, ht1⟩
        · exact div_nonneg (by linarith) hw.le
        · rw [div_le_iff₀ hw]; nlinarith
        · rw [mul_div_cancel₀ _ hw.ne']; linarith
        · rw [mul_div_cancel₀ _ hw.ne']; ring
        · rw [div_le_iff₀ hw]; linarith
  have h1 := hE lo hlo0 hlo1 hloy hloE
  have h2 := hE hi hhi0 hhi1 hhiy hhiE
  rw [hg] at h1 h2 ⊢
  rcases le_total 0 q with hq | hq
  · nlinarith
  · nlinarith

/-- The chart conditions of `pair_le_uv`: the four corners of the mark box with every cosine up
to the cap, and the cap face (the cosine at its cap, the marks anywhere in the box). -/
def PairChartsUV (h1 h2 c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b, (a = 0 ∨ a = h1) → (b = 0 ∨ b = h2) → ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
      R y a b ≤ L) ∧
    ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → -1 ≤ c0 + w1 * a + w2 * b →
      R (c0 + w1 * a + w2 * b) a b ≤ L

/-- **The pair charts for a row bilinear in its marks.** -/
theorem pair_le_uv (h1 h2 c0 w1 w2 L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (A B1 B2 W : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b + W y * a * b)
    (hC : PairChartsUV h1 h2 c0 w1 w2 L R)
    (y a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ h1) (hb0 : 0 ≤ b) (hb1 : b ≤ h2) (hy0 : -1 ≤ y)
    (hy1 : y ≤ c0 + w1 * a + w2 * b) : R y a b ≤ L := by
  obtain ⟨hV, hF⟩ := hC
  -- a point on the cap is on the cap face
  have face : ∀ a' b', 0 ≤ a' → a' ≤ h1 → 0 ≤ b' → b' ≤ h2 → c0 + w1 * a' + w2 * b' = y →
      R y a' b' ≤ L := fun a' b' h0 h1' h2' h3 he => by
    have := hF a' b' h0 h1' h2' h3 (he ▸ hy0)
    rwa [he] at this
  -- move along the first mark (the second fixed at `b`)
  refine affine_cut_le h1 (c0 + w2 * b) w1 y L (A y + B2 y * b) (B1 y + W y * b)
    (fun a' => R y a' b) (fun t => by rw [hR]; ring) ?_ a ha0 ha1 (by linarith)
  intro a' h0 h1' hy' hE
  rcases hE with he | he | he
  · -- `a' = 0` or `h1`: move along the second mark
    refine affine_cut_le h2 (c0 + w1 * a') w2 y L (A y + B1 y * a') (B2 y + W y * a')
      (fun b' => R y a' b') (fun t => by rw [hR]; ring) ?_ b hb0 hb1 (by linarith)
    intro b' k0 k1 ky kE
    rcases kE with ke | ke | ke
    · exact hV a' b' (Or.inl he) (Or.inl ke) y hy0 (by linarith)
    · exact hV a' b' (Or.inl he) (Or.inr ke) y hy0 (by linarith)
    · exact face a' b' h0 h1' k0 k1 (by linarith)
  · refine affine_cut_le h2 (c0 + w1 * a') w2 y L (A y + B1 y * a') (B2 y + W y * a')
      (fun b' => R y a' b') (fun t => by rw [hR]; ring) ?_ b hb0 hb1 (by linarith)
    intro b' k0 k1 ky kE
    rcases kE with ke | ke | ke
    · exact hV a' b' (Or.inr he) (Or.inl ke) y hy0 (by linarith)
    · exact hV a' b' (Or.inr he) (Or.inr ke) y hy0 (by linarith)
    · exact face a' b' h0 h1' k0 k1 (by linarith)
  · exact face a' b h0 h1' hb0 hb1 (by linarith)

/-- The chart conditions of `pair_le_uvK`: `PairChartsUV` with a ceiling `κ` on the cosine: the
corners for every cosine up to `min (cap, κ)`, the cap face where the cap is at most `κ`. -/
def PairChartsUVK (h1 h2 c0 w1 w2 κ L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b, (a = 0 ∨ a = h1) → (b = 0 ∨ b = h2) → ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
      y ≤ κ → R y a b ≤ L) ∧
    ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → -1 ≤ c0 + w1 * a + w2 * b →
      c0 + w1 * a + w2 * b ≤ κ → R (c0 + w1 * a + w2 * b) a b ≤ L

/-- **The pair charts for a row bilinear in its marks, with a ceiling on the cosine.** -/
theorem pair_le_uvK (h1 h2 c0 w1 w2 κ L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (A B1 B2 W : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b + W y * a * b)
    (hC : PairChartsUVK h1 h2 c0 w1 w2 κ L R)
    (y a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ h1) (hb0 : 0 ≤ b) (hb1 : b ≤ h2) (hy0 : -1 ≤ y)
    (hy1 : y ≤ c0 + w1 * a + w2 * b) (hyk : y ≤ κ) : R y a b ≤ L := by
  obtain ⟨hV, hF⟩ := hC
  have face : ∀ a' b', 0 ≤ a' → a' ≤ h1 → 0 ≤ b' → b' ≤ h2 → c0 + w1 * a' + w2 * b' = y →
      R y a' b' ≤ L := fun a' b' h0 h1' h2' h3 he => by
    have := hF a' b' h0 h1' h2' h3 (he ▸ hy0) (he ▸ hyk)
    rwa [he] at this
  refine affine_cut_le h1 (c0 + w2 * b) w1 y L (A y + B2 y * b) (B1 y + W y * b)
    (fun a' => R y a' b) (fun t => by rw [hR]; ring) ?_ a ha0 ha1 (by linarith)
  intro a' h0 h1' hy' hE
  have side : (a' = 0 ∨ a' = h1) → R y a' b ≤ L := fun he => by
    refine affine_cut_le h2 (c0 + w1 * a') w2 y L (A y + B1 y * a') (B2 y + W y * a')
      (fun b' => R y a' b') (fun t => by rw [hR]; ring) ?_ b hb0 hb1 (by linarith)
    intro b' k0 k1 ky kE
    rcases kE with ke | ke | ke
    · exact hV a' b' he (Or.inl ke) y hy0 (by linarith) hyk
    · exact hV a' b' he (Or.inr ke) y hy0 (by linarith) hyk
    · exact face a' b' h0 h1' k0 k1 (by linarith)
  rcases hE with he | he | he
  · exact side (Or.inl he)
  · exact side (Or.inr he)
  · exact face a' b h0 h1' hb0 hb1 (by linarith)

end Charts

/-! ## The rows of a `FormDataM` certificate -/

namespace FormDataM

variable (D : FormDataM C) (S : System C ι)

theorem g2c_eq (k : ℕ) (r s : C) (y a b : ℝ) : D.g2c k r s y a b = D.g2c k r s y 1 1 * a * b := by
  unfold g2c; split <;> ring

/-- **`G2M` is bilinear in the marks.** -/
theorem G2M_bilP (r s : C) : BilP (D.G2M S r s) := by
  obtain ⟨A, B, E, h⟩ := D.fd.G2_affP S r s
  refine ⟨A, B, E, fun y => ∑ k ∈ range D.fd.K, D.g2c (k + 1) r s y 1 1
    + (D.moms.map fun m => ((m.A r s : ℝ) - m.d r)).sum, fun y a b => ?_⟩
  unfold G2M
  rw [h, sum_congr rfl fun k _ => D.g2c_eq (k + 1) r s y a b]
  simp only [List.sum_map_mul_right, ← sum_mul]
  ring

end FormDataM

omit [Fintype C] in
theorem mainP_bilP (S : System C ι) (G2 : C → C → ℝ → ℝ → ℝ → ℝ) (hG : ∀ r s, BilP (G2 r s))
    (r s : C) : BilP (mainP S G2 r s) :=
  BilP.const_mul _ (BilP.add (hG r s) (BilP.swap (hG s r)))

/-- The pair row of type `p` of a `FormDataM` certificate. -/
noncomputable def rowPM (S : System C ι) (D : FormDataM C) (M : MoveData C) (p : C × C) :
    ℝ → ℝ → ℝ → ℝ := fun y a b => mainP S (D.G2M S) p.1 p.2 y a b + M.movP p y a b

/-- **The row bounds of a `FormDataM` certificate from the charts**: `PairChartsUV` of every pair
row (bilinear in the marks) and `TripleCharts` of every triple row. -/
theorem rowsBoundedM_of (S : System C ι) (D : FormDataM C) (M : MoveData C) (b w : C → C → ℝ)
    (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (hfl : ∀ t p, AffP (M.flow t p))
    (hP : ∀ p ∈ M.ps, PairChartsUV (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2) (w p.2 p.1)
      (Lp p) (rowPM S D M p))
    (hT : ∀ t ∈ M.ts, TripleCharts (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1) (b t.1 t.2.2)
      (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1) (w t.2.1 t.2.2)
      (w t.2.2 t.2.1) (Lt t) (rowT S D.fd M t)) :
    RowsBounded (pairRowsG S (D.G2M S) M (pairD S.h (capA b w)) Lp)
      (tripleRowsG S (D.fd.G3 S) M (tripleD S.h (capA b w)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B1, B2, W, hR⟩ := BilP.add (mainP_bilP S (D.G2M S) (D.G2M_bilP S) p.1 p.2)
      (BilP.of_affP (movP_affP M hfl p))
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -, hy0, hy1⟩ := hd
    exact pair_le_uv _ _ _ _ _ _ (rowPM S D M p) A B1 B2 W hR (hP p hp) _ _ _ ha0 ha1 hb0 hb1
      hy0 hy1
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B0, B1, B2, hR⟩ := AffT.add (mainT_affT S (D.fd.G3 S) (D.fd.G3_aff S) t.1 t.2.1
      t.2.2) (movT_affT M S hfl t)
    obtain ⟨ha, hb, hd', -, hX, hY, hZ, hg⟩ := hd
    exact triple_le _ _ _ _ _ _ _ _ _ _ _ _ _ (rowT S D.fd M t) A B0 B1 B2 hR (hT t ht) _ _ _ _
      _ _ ha hb hd' hX hY hZ hg


end D4Packing.MarkedBridge
