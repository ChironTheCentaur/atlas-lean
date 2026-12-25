/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUV

@[expose] public section

set_option autoImplicit false

/-!
# The pair charts with a `u v` term under two caps

`ChartsUV.lean` bounds a pair row `R y a b = A y + B₁ y a + B₂ y b + W y a b` on the marks of a box
whose cosine is below one affine cap. The bent caps of the c2624 slices (Jaswal (E.2)) are the
smaller of two affine caps, `cap₁ = c₀ + w₁ a + w₂ b` and `cap₂ = c₀' + w₁' a + w₂' b`; this file
bounds the row on
`{(y, a, b) : (a, b) ∈ [0, h₁] × [0, h₂], −1 ≤ y ≤ min (cap₁, cap₂), y ≤ κ}`.

For a fixed cosine `y` the row is affine along every axis line of the box, and on such a line the
admissible marks form an interval whose ends are box faces or points where one of the caps equals
`y` (`interval_of_cap`, used twice). So (`pair_le_uv2K`) the row is at most `L` there once
(`PairChartsUV2K`)

* at the four corners of the box it is at most `L` for every cosine up to `min (cap₁, cap₂, κ)`,
* on the **first cap face**, the marks of the box where `cap₁ ≤ cap₂` and `cap₁ ≤ κ`, it is at most
  `L` with the cosine at `cap₁`, and
* on the **second cap face**, where `cap₂ ≤ cap₁` and `cap₂ ≤ κ`, with the cosine at `cap₂`.

No sign of a slope is needed. The kernel test of these conditions is
`ChartsUV2CapKernel.lean`.
-/

namespace D4Packing.MarkedBridge.Charts

/-- **The admissible interval around a point.** On `[p, q]` the points with `y ≤ k + w t` form an
interval; around an admissible `t` it is `[lo, hi]`, each end a face (`p`, `q`) or a point where the
cap equals `y`. -/
theorem interval_of_cap (p q k w y t : ℝ) (ht0 : p ≤ t) (ht1 : t ≤ q) (hty : y ≤ k + w * t) :
    ∃ lo hi : ℝ, p ≤ lo ∧ lo ≤ t ∧ t ≤ hi ∧ hi ≤ q ∧ y ≤ k + w * lo ∧ y ≤ k + w * hi ∧
      (lo = p ∨ lo = q ∨ k + w * lo = y) ∧ (hi = p ∨ hi = q ∨ k + w * hi = y) := by
  rcases lt_trichotomy w 0 with hw | hw | hw
  · -- admissible points: `[p, min q ((y - k)/w)]`
    by_cases hc : y ≤ k + w * q
    · exact ⟨p, q, le_rfl, ht0, ht1, le_rfl, by nlinarith, hc, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · push Not at hc
      refine ⟨p, (y - k) / w, le_rfl, ht0, ?_, ?_, by nlinarith, ?_, Or.inl rfl,
        Or.inr (Or.inr ?_)⟩
      · rw [le_div_iff_of_neg hw]; linarith
      · rw [div_le_iff_of_neg hw]; linarith
      · rw [mul_div_cancel₀ _ hw.ne]; linarith
      · rw [mul_div_cancel₀ _ hw.ne]; ring
  · subst hw
    exact ⟨p, q, le_rfl, ht0, ht1, le_rfl, by simpa using hty, by simpa using hty, Or.inl rfl,
      Or.inr (Or.inl rfl)⟩
  · by_cases hc : y ≤ k + w * p
    · exact ⟨p, q, le_rfl, ht0, ht1, le_rfl, hc, by nlinarith, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · push Not at hc
      refine ⟨(y - k) / w, q, ?_, ?_, ht1, le_rfl, ?_, by nlinarith, Or.inr (Or.inr ?_),
        Or.inr (Or.inl rfl)⟩
      · rw [le_div_iff₀ hw]; linarith
      · rw [div_le_iff₀ hw]; linarith
      · rw [mul_div_cancel₀ _ hw.ne']; linarith
      · rw [mul_div_cancel₀ _ hw.ne']; ring

/-- An affine function at least `y` at both ends of an interval is at least `y` on it. -/
theorem affine_ge_between (k w y lo hi x : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) (hl : y ≤ k + w * lo)
    (hh : y ≤ k + w * hi) : y ≤ k + w * x := by
  rcases le_total 0 w with hw | hw
  · nlinarith
  · nlinarith

/-- **An affine function on an interval cut by two caps.** If `g` is affine on `[0, h]`, `t` is in
`[0, h]` below both caps, and `g ≤ L` at every such point that is `0`, `h` or on one of the caps,
then `g t ≤ L`. -/
theorem affine_cut2_le (h k w k' w' y L p0 p1 : ℝ) (g : ℝ → ℝ) (hg : ∀ t, g t = p0 + p1 * t)
    (hE : ∀ t', 0 ≤ t' → t' ≤ h → y ≤ k + w * t' → y ≤ k' + w' * t' →
      (t' = 0 ∨ t' = h ∨ k + w * t' = y ∨ k' + w' * t' = y) → g t' ≤ L)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ h) (hty : y ≤ k + w * t) (hty' : y ≤ k' + w' * t) :
    g t ≤ L := by
  -- the interval of the second cap, then inside it that of the first
  obtain ⟨p, q, hp0, hpt, htq, hq1, hpy, hqy, hpE, hqE⟩ :=
    interval_of_cap 0 h k' w' y t ht0 ht1 hty'
  obtain ⟨lo, hi, hl0, hlt, hth, hh1, hly, hhy, hlE, hhE⟩ := interval_of_cap p q k w y t hpt htq hty
  have end_ok : ∀ x, p ≤ x → x ≤ q → y ≤ k + w * x → (x = p ∨ x = q ∨ k + w * x = y) →
      g x ≤ L := by
    intro x hx0 hx1 hxy hxE
    refine hE x (by linarith) (by linarith) hxy (affine_ge_between k' w' y p q x hx0 hx1 hpy hqy) ?_
    rcases hxE with rfl | rfl | he
    · rcases hpE with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr h'))
    · rcases hqE with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inr (Or.inr (Or.inl he))
  have h1 := end_ok lo hl0 (by linarith) hly hlE
  have h2 := end_ok hi (by linarith) hh1 hhy hhE
  rw [hg] at h1 h2 ⊢
  rcases le_total 0 p1 with hq | hq
  · nlinarith
  · nlinarith

/-- The chart conditions of `pair_le_uv2K`: the four corners of the mark box with every cosine up
to `min (cap₁, cap₂, κ)`, and the two cap faces, each where its cap is the smaller one and at most
`κ`. -/
def PairChartsUV2K (h1 h2 c0 w1 w2 c0' w1' w2' κ L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b, (a = 0 ∨ a = h1) → (b = 0 ∨ b = h2) → ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
      y ≤ c0' + w1' * a + w2' * b → y ≤ κ → R y a b ≤ L) ∧
    (∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → -1 ≤ c0 + w1 * a + w2 * b →
      c0 + w1 * a + w2 * b ≤ c0' + w1' * a + w2' * b → c0 + w1 * a + w2 * b ≤ κ →
      R (c0 + w1 * a + w2 * b) a b ≤ L) ∧
    ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → -1 ≤ c0' + w1' * a + w2' * b →
      c0' + w1' * a + w2' * b ≤ c0 + w1 * a + w2 * b → c0' + w1' * a + w2' * b ≤ κ →
      R (c0' + w1' * a + w2' * b) a b ≤ L

/-- **The pair charts for a row bilinear in its marks, under two caps and a ceiling.** -/
theorem pair_le_uv2K (h1 h2 c0 w1 w2 c0' w1' w2' κ L : ℝ) (R : ℝ → ℝ → ℝ → ℝ)
    (A B1 B2 W : ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b + W y * a * b)
    (hC : PairChartsUV2K h1 h2 c0 w1 w2 c0' w1' w2' κ L R)
    (y a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ h1) (hb0 : 0 ≤ b) (hb1 : b ≤ h2) (hy0 : -1 ≤ y)
    (hy1 : y ≤ c0 + w1 * a + w2 * b) (hy2 : y ≤ c0' + w1' * a + w2' * b) (hyk : y ≤ κ) :
    R y a b ≤ L := by
  obtain ⟨hV, hF1, hF2⟩ := hC
  -- a point where one cap equals `y` (the other at least `y`) is on that cap's face
  have face : ∀ a' b', 0 ≤ a' → a' ≤ h1 → 0 ≤ b' → b' ≤ h2 →
      y ≤ c0 + w1 * a' + w2 * b' → y ≤ c0' + w1' * a' + w2' * b' →
      (c0 + w1 * a' + w2 * b' = y ∨ c0' + w1' * a' + w2' * b' = y) → R y a' b' ≤ L := by
    intro a' b' h0 h1' h2' h3 k1 k2 he
    rcases he with he | he
    · have := hF1 a' b' h0 h1' h2' h3 (he ▸ hy0) (he ▸ k2) (he ▸ hyk)
      rwa [he] at this
    · have := hF2 a' b' h0 h1' h2' h3 (he ▸ hy0) (he ▸ k1) (he ▸ hyk)
      rwa [he] at this
  -- move along the first mark (the second fixed at `b`)
  refine affine_cut2_le h1 (c0 + w2 * b) w1 (c0' + w2' * b) w1' y L (A y + B2 y * b)
    (B1 y + W y * b) (fun a' => R y a' b) (fun t => by rw [hR]; ring) ?_ a ha0 ha1
    (by linarith) (by linarith)
  intro a' h0 h1' hy' hy'' hE
  have side : (a' = 0 ∨ a' = h1) → R y a' b ≤ L := fun he => by
    -- move along the second mark
    refine affine_cut2_le h2 (c0 + w1 * a') w2 (c0' + w1' * a') w2' y L (A y + B1 y * a')
      (B2 y + W y * a') (fun b' => R y a' b') (fun t => by rw [hR]; ring) ?_ b hb0 hb1
      (by linarith) (by linarith)
    intro b' k0 k1 ky ky' kE
    rcases kE with ke | ke | ke | ke
    · exact hV a' b' he (Or.inl ke) y hy0 (by linarith) (by linarith) hyk
    · exact hV a' b' he (Or.inr ke) y hy0 (by linarith) (by linarith) hyk
    · exact face a' b' h0 h1' k0 k1 (by linarith) (by linarith) (Or.inl (by linarith))
    · exact face a' b' h0 h1' k0 k1 (by linarith) (by linarith) (Or.inr (by linarith))
  rcases hE with he | he | he | he
  · exact side (Or.inl he)
  · exact side (Or.inr he)
  · exact face a' b h0 h1' hb0 hb1 (by linarith) (by linarith) (Or.inl (by linarith))
  · exact face a' b h0 h1' hb0 hb1 (by linarith) (by linarith) (Or.inr (by linarith))

/-! ## The bound, and coarser caps

The charts are checked on parameters with a small common denominator (the kernel's cost grows with
it): a box and caps at least the true ones. `BoundUV2` is what the charts give, and it passes to
a smaller box, smaller caps and a lower ceiling (`BoundUV2.mono`); an affine cap is below another on
a box once it is below at the four corners (`cap_le_of_corners`). -/

/-- The row is at most `L` on the marks of the box, the cosine in `[−1, min (cap₁, cap₂, κ)]`. -/
def BoundUV2 (h1 h2 c0 w1 w2 c0' w1' w2' κ L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ y a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
    y ≤ c0' + w1' * a + w2' * b → y ≤ κ → R y a b ≤ L

theorem boundUV2_of_charts (h1 h2 c0 w1 w2 c0' w1' w2' κ L : ℝ) (R : ℝ → ℝ → ℝ → ℝ)
    (hR : BilP R) (hC : PairChartsUV2K h1 h2 c0 w1 w2 c0' w1' w2' κ L R) :
    BoundUV2 h1 h2 c0 w1 w2 c0' w1' w2' κ L R := by
  obtain ⟨A, B1, B2, W, h⟩ := hR
  exact fun y a b ha0 ha1 hb0 hb1 hy0 hy1 hy2 hyk =>
    pair_le_uv2K h1 h2 c0 w1 w2 c0' w1' w2' κ L R A B1 B2 W h hC y a b ha0 ha1 hb0 hb1 hy0 hy1
      hy2 hyk

/-- An affine function nonnegative at the four corners of a box is nonnegative on it. -/
theorem affine_nonneg_of_corners (h1 h2 c w1 w2 : ℝ) (h00 : 0 ≤ c) (h10 : 0 ≤ c + w1 * h1)
    (h01 : 0 ≤ c + w2 * h2) (h11 : 0 ≤ c + w1 * h1 + w2 * h2) (a b : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ h1) (hb0 : 0 ≤ b) (hb1 : b ≤ h2) : 0 ≤ c + w1 * a + w2 * b := by
  -- along `b` at `a = 0` and `a = h1`, then along `a`
  have e0 : 0 ≤ c + w2 * b := affine_ge_between c w2 0 0 h2 b hb0 hb1 (by linarith) h01
  have e1 : 0 ≤ (c + w1 * h1) + w2 * b :=
    affine_ge_between (c + w1 * h1) w2 0 0 h2 b hb0 hb1 (by linarith) (by linarith)
  have := affine_ge_between (c + w2 * b) w1 0 0 h1 a ha0 ha1 (by linarith) (by linarith)
  linarith

/-- An affine cap is below another on a box once it is below at the four corners. -/
theorem cap_le_of_corners (h1 h2 c w1 w2 d v1 v2 : ℝ) (h00 : c ≤ d)
    (h10 : c + w1 * h1 ≤ d + v1 * h1)
    (h01 : c + w2 * h2 ≤ d + v2 * h2) (h11 : c + w1 * h1 + w2 * h2 ≤ d + v1 * h1 + v2 * h2)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ h1) (hb0 : 0 ≤ b) (hb1 : b ≤ h2) :
    c + w1 * a + w2 * b ≤ d + v1 * a + v2 * b := by
  have := affine_nonneg_of_corners h1 h2 (d - c) (v1 - w1) (v2 - w2) (by linarith) (by linarith)
    (by linarith) (by linarith) a b ha0 ha1 hb0 hb1
  linarith

/-- **The bound on a smaller box, under smaller caps and a lower ceiling.** -/
theorem BoundUV2.mono {H1 H2 d0 v1 v2 d0' v1' v2' κ' L : ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    (hB : BoundUV2 H1 H2 d0 v1 v2 d0' v1' v2' κ' L R) (h1 h2 c0 w1 w2 c0' w1' w2' κ : ℝ)
    (hh1 : h1 ≤ H1) (hh2 : h2 ≤ H2) (hk : κ ≤ κ')
    (hc1 : ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → c0 + w1 * a + w2 * b ≤ d0 + v1 * a + v2 * b)
    (hc2 : ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 →
      c0' + w1' * a + w2' * b ≤ d0' + v1' * a + v2' * b) :
    BoundUV2 h1 h2 c0 w1 w2 c0' w1' w2' κ L R :=
  fun y a b ha0 ha1 hb0 hb1 hy0 hy1 hy2 hyk =>
    hB y a b ha0 (ha1.trans hh1) hb0 (hb1.trans hh2) hy0
      (hy1.trans (hc1 a b ha0 ha1 hb0 hb1)) (hy2.trans (hc2 a b ha0 ha1 hb0 hb1)) (hyk.trans hk)

end D4Packing.MarkedBridge.Charts
