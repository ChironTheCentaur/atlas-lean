/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel

@[expose] public section

set_option autoImplicit false

/-!
# Pair charts with a `u v` term on the marks with `a + b ≤ 1`

The marks of two points of a system satisfy `a + b ≤ 1` (`pairD`). When `h₁ + h₂ > 1` a pair row can exceed
its bound at the corner `(h₁, h₂)` of the mark box, which is outside that set (files `N23/m3`).
`PairBoundS` is the bound on the marks with `a + b ≤ 1`, and `pair_le_uvS` proves it for a row bilinear
in the marks when `1 ≤ h₁ + h₂` from

* the three corners `(0, 0)`, `(h₁, 0)`, `(0, h₂)` with every cosine up to `min (cap, κ)`,
* the **edge** `a + b = 1` of the mark set with every cosine up to `min (cap, κ)`, and
* the cap face over the marks with `a + b ≤ 1`.

`UVRow.pairBoundS_of` decides these by the Bernstein tests of `ChartsUVKernel.lean`: the edge is one chart
in `(cosine, mark)` cut into cosine pieces (`edgePoly`), and a cap-face strip may also end at the line
`b = 1 − a` (`kind = 3`, `strip3Poly`).
-/

namespace D4Packing.MarkedBridge

namespace Charts

/-- The row is at most `L` for all marks of the box with `a + b ≤ 1` and all cosines up to the cap
and the ceiling `κ`. -/
def PairBoundS (h1 h2 c0 w1 w2 κ L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ y a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → a + b ≤ 1 → -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
    y ≤ κ → R y a b ≤ L

/-- The box charts `PairChartsUVK` give the bound on the marks with `a + b ≤ 1`. -/
theorem PairBoundS.of_chartsUVK {h1 h2 c0 w1 w2 κ L : ℝ} {R : ℝ → ℝ → ℝ → ℝ} (A B1 B2 W : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b + W y * a * b)
    (hC : PairChartsUVK h1 h2 c0 w1 w2 κ L R) : PairBoundS h1 h2 c0 w1 w2 κ L R :=
  fun y a b ha0 ha1 hb0 hb1 _ hy0 hy1 hyk =>
    pair_le_uvK h1 h2 c0 w1 w2 κ L R A B1 B2 W hR hC y a b ha0 ha1 hb0 hb1 hy0 hy1 hyk

/-- **The pair charts on the marks with `a + b ≤ 1`**, for `h₁ + h₂ ≥ 1`. -/
theorem pair_le_uvS (h1 h2 c0 w1 w2 κ L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (A B1 B2 W : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b + W y * a * b) (hh : 1 ≤ h1 + h2)
    (hV : ∀ a b, (a = 0 ∧ b = 0) ∨ (a = h1 ∧ b = 0) ∨ (a = 0 ∧ b = h2) →
      ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b → y ≤ κ → R y a b ≤ L)
    (hEd : ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → a + b = 1 →
      ∀ y, -1 ≤ y → y ≤ c0 + w1 * a + w2 * b → y ≤ κ → R y a b ≤ L)
    (hF : ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → a + b ≤ 1 →
      c0 + w1 * a + w2 * b ≤ κ → R (c0 + w1 * a + w2 * b) a b ≤ L) :
    PairBoundS h1 h2 c0 w1 w2 κ L R := by
  intro y a b ha0 ha1 hb0 hb1 hab hy0 hy1 hyk
  have face : ∀ a' b', 0 ≤ a' → a' ≤ h1 → 0 ≤ b' → b' ≤ h2 → a' + b' ≤ 1 →
      c0 + w1 * a' + w2 * b' = y → R y a' b' ≤ L := fun a' b' h0 h1' h2' h3 hs he => by
    have := hF a' b' h0 h1' h2' h3 hs (he ▸ hyk)
    rwa [he] at this
  -- the sides `a' = 0` and `a' = h₁`: move along the second mark
  have side : ∀ a', 0 ≤ a' → a' ≤ h1 → a' + b ≤ 1 → y ≤ c0 + w1 * a' + w2 * b →
      (a' = 0 ∨ a' = h1) → R y a' b ≤ L := fun a' h0 h1' hs hy' he => by
    refine affine_cut_le (min h2 (1 - a')) (c0 + w1 * a') w2 y L (A y + B1 y * a')
      (B2 y + W y * a') (fun b' => R y a' b') (fun t => by rw [hR]; ring) ?_ b hb0
      (le_min hb1 (by linarith)) (by linarith)
    intro b' k0 k1 ky kE
    have k2 := k1.trans (min_le_left _ _)
    have k3 := k1.trans (min_le_right _ _)
    rcases kE with ke | ke | ke
    · rcases he with he | he
      · exact hV a' b' (Or.inl ⟨he, ke⟩) y hy0 (by linarith) hyk
      · exact hV a' b' (Or.inr (Or.inl ⟨he, ke⟩)) y hy0 (by linarith) hyk
    · rcases min_choice h2 (1 - a') with hm | hm
      · rcases he with he | he
        · exact hV a' b' (Or.inr (Or.inr ⟨he, ke.trans hm⟩)) y hy0 (by linarith) hyk
        · have hb2 : b' = h2 := ke.trans hm
          exact hEd a' b' h0 h1' k0 k2 (by linarith) y hy0 (by linarith) hyk
      · exact hEd a' b' h0 h1' k0 k2 (by rw [ke, hm]; ring) y hy0 (by linarith) hyk
    · exact face a' b' h0 h1' k0 k2 (by linarith) (by linarith)
  refine affine_cut_le (min h1 (1 - b)) (c0 + w2 * b) w1 y L (A y + B2 y * b) (B1 y + W y * b)
    (fun a' => R y a' b) (fun t => by rw [hR]; ring) ?_ a ha0 (le_min ha1 (by linarith))
    (by linarith)
  intro a' h0 h1' hy' hE
  have k2 := h1'.trans (min_le_left _ _)
  have k3 := h1'.trans (min_le_right _ _)
  rcases hE with he | he | he
  · exact side a' h0 k2 (by linarith) (by linarith) (Or.inl he)
  · rcases min_choice h1 (1 - b) with hm | hm
    · exact side a' h0 k2 (by linarith) (by linarith) (Or.inr (he.trans hm))
    · exact hEd a' b h0 k2 hb0 hb1 (by rw [he, hm]; ring) y hy0 (by linarith) hyk
  · exact face a' b h0 k2 hb0 hb1 (by linarith) (by linarith)

end Charts

namespace UVK

open D4Packing.Scalar

namespace UVRow

variable (r : UVRow)

/-- A strip whose second mark runs up to the line `a + b = 1`. -/
def strip3Poly (st : Strip) : List (List ℤ) :=
  r.chartPoly [[st.α0], [st.α1]] r.E [[0, r.E - st.α0], [0, -st.α1]] r.E
    [[r.C * r.E + r.W1 * st.α0, r.W2 * (r.E - st.α0)], [r.W1 * st.α1, -(r.W2 * st.α1)]] (r.E ^ 2)

/-- The test of a strip of the cap face over the marks with `a + b ≤ 1`: `stripOK`, or `kind = 3`. -/
def stripOKS (st : Strip) : Bool :=
  if st.kind = 3 then decide (0 ≤ st.α1) && chk2 st.f true (r.strip3Poly st) else r.stripOK st

/-- The top of the cosine range on the edge `a + b = 1`: the larger cap of its two ends, cut at `K`. -/
def edgeY : ℤ :=
  max (min (max (r.C * r.E + r.W1 * (r.E - r.H2) + r.W2 * r.H2)
    (r.C * r.E + r.W1 * r.H1 + r.W2 * (r.E - r.H1))) r.K) (1 - r.E ^ 2)

/-- The edge chart: the cosine over the piece `p` of `[−E², edgeY]`, the first mark from `1 − h₂` to
`h₁`, the second `1` minus it. -/
def edgePoly (p : Strip) : List (List ℤ) :=
  r.chartPoly [[r.E - r.H2, r.H1 + r.H2 - r.E]] r.E [[r.H2, r.E - r.H1 - r.H2]] r.E
    [[p.α0], [p.α1]] (r.E ^ 2)

theorem strip3_le (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E)
    (st : Strip) (h0 : 0 ≤ st.α1) (hc : chk2 st.f true (r.strip3Poly st) = true) (a b : ℝ)
    (ha0 : (st.α0 : ℝ) ≤ a * r.E) (ha1 : a * r.E ≤ st.α0 + st.α1) (hb0 : 0 ≤ b)
    (hab : a + b ≤ 1) : r.R (r.cap a b) a b ≤ r.Lz / r.q := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  obtain ⟨hs0, hs1, hs⟩ := sOf_spec st h0 (a * r.E) ha0 ha1
  set s := sOf st (a * r.E)
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * (1 - a) = b := by
    rcases eq_or_lt_of_le (show 0 ≤ 1 - a by linarith) with hz | hp
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨b / (1 - a), div_nonneg hb0 hp.le, (div_le_one hp).mpr (by linarith),
        by field_simp⟩
  have := r.chart_le hq hl _ r.E _ r.E _ (r.E ^ 2) hE hE (by positivity) st.f true hc s t
    hs0 hs1 ht0 ht1
  have hc2 := r.cap_mul hE a b
  have e1 : ev2 [[r.C * r.E + r.W1 * st.α0, r.W2 * (r.E - st.α0)],
      [r.W1 * st.α1, -(r.W2 * st.α1)]] s t / ((r.E ^ 2 : ℤ) : ℝ) = r.cap a b := by
    simp only [ev2, ev1, pv]; push_cast
    rw [eq_comm, eq_div_iff (by positivity)]
    linear_combination hc2 - r.W1 * hs + r.W2 * t * hs - r.W2 * r.E * ht
  have e2 : ev2 [[st.α0], [st.α1]] s t / (r.E : ℝ) = a := by
    simp only [ev2, ev1, pv]; field_simp; linear_combination hs
  have e3 : ev2 [[0, r.E - st.α0], [0, -st.α1]] s t / (r.E : ℝ) = b := by
    simp only [ev2, ev1, pv]; push_cast
    rw [div_eq_iff hE'.ne']; linear_combination r.E * ht - t * hs
  rwa [e1, e2, e3] at this

theorem stripOK_le (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E) (hH2 : 0 ≤ r.H2)
    (st : Strip) (hso : r.stripOK st = true) (a b : ℝ)
    (hv0 : (st.α0 : ℝ) ≤ a * r.E) (hv1 : a * r.E ≤ st.α0 + st.α1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ r.H2 / r.E) (hk : r.cap a b ≤ r.K / (r.E : ℝ) ^ 2) :
    r.R (r.cap a b) a b ≤ r.Lz / r.q := by
  unfold stripOK at hso
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hso
  obtain ⟨h0, hk2⟩ := hso
  rcases hst : st.kind with _ | _ | k
  · simp only [hst] at hk2
    exact r.strip0_le hq hl hE hH2 st h0 hk2 a b hv0 hv1 hb0 hb1
  · simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hk2
    exact r.strip1_le hq hl hE hk2.1 st h0 hk2.2 a b hv0 hv1 hb0 hk
  · simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hk2
    exact (r.strip2_false hE hk2.1.1 st hk2.1.2 hk2.2 a b hv0 hv1 hb0 hk).elim

theorem edge_le (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E) (hh : r.E ≤ r.H1 + r.H2)
    (ps : List Strip) (ht : tilesNE (-r.E ^ 2) ps r.edgeY = true)
    (hs : ∀ p ∈ ps, chk2 p.f true (r.edgePoly p) = true) (a b : ℝ)
    (ha1 : a ≤ r.H1 / r.E) (hb1 : b ≤ r.H2 / r.E) (hab : a + b = 1) (y : ℝ) (hy0 : -1 ≤ y)
    (hy1 : y ≤ r.cap a b) (hyk : y ≤ r.K / (r.E : ℝ) ^ 2) : r.R y a b ≤ r.Lz / r.q := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hE2 : (0 : ℝ) < (r.E : ℝ) ^ 2 := by positivity
  have ha1' : a * r.E ≤ r.H1 := by rwa [le_div_iff₀ hE'] at ha1
  have hb1' : b * r.E ≤ r.H2 := by rwa [le_div_iff₀ hE'] at hb1
  have hbE : b * r.E = r.E - a * r.E := by rw [← eq_sub_iff_add_eq'] at hab; rw [hab]; ring
  have h2 : y * (r.E : ℝ) ^ 2 ≤ r.K := by rwa [le_div_iff₀ hE2] at hyk
  have h1 : y * (r.E : ℝ) ^ 2 ≤ max ((r.C : ℝ) * r.E + r.W1 * (r.E - r.H2) + r.W2 * r.H2)
      (r.C * r.E + r.W1 * r.H1 + r.W2 * (r.E - r.H1)) := by
    have h3 := mul_le_mul_of_nonneg_right hy1 hE2.le
    rw [r.cap_mul hE a b, hbE] at h3
    rcases le_total (r.W1 : ℝ) r.W2 with hw | hw
    · refine h3.trans (le_max_of_le_left ?_); nlinarith
    · refine h3.trans (le_max_of_le_right ?_); nlinarith
  have hY1 : y * (r.E : ℝ) ^ 2 ≤ ((r.edgeY : ℤ) : ℝ) := by
    rw [edgeY]; push_cast; exact le_max_of_le_left (le_min h1 h2)
  obtain ⟨p0, l, rfl⟩ : ∃ p0 l, ps = p0 :: l := by
    cases ps with
    | nil => simp [tilesNE] at ht
    | cons p0 l => exact ⟨p0, l, rfl⟩
  have ht' : tiles (-r.E ^ 2) (p0 :: l) r.edgeY = true := ht
  obtain ⟨p, hm, hv0, hv1⟩ := tiles_cover l p0 _ _ ht' (y * (r.E : ℝ) ^ 2)
    (by push_cast; nlinarith) hY1
  have h0 : 0 ≤ p.α1 := tiles_nonneg l p0 _ _ ht' p hm
  obtain ⟨hs0, hs1, hsp⟩ := sOf_spec p h0 _ hv0 hv1
  have hhR : (r.E : ℝ) ≤ r.H1 + r.H2 := by exact_mod_cast hh
  obtain ⟨t, ht0, ht1, htt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * ((r.H1 : ℝ) + r.H2 - r.E) = a * r.E - (r.E - r.H2) := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (r.H1 : ℝ) + r.H2 - r.E by linarith) with hz | hp
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨(a * r.E - (r.E - r.H2)) / ((r.H1 : ℝ) + r.H2 - r.E),
        div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith), by field_simp⟩
  have := r.chart_le hq hl _ r.E _ r.E [[p.α0], [p.α1]] (r.E ^ 2)
    hE hE (by positivity) p.f true (hs p hm) (sOf p (y * (r.E : ℝ) ^ 2)) t hs0 hs1 ht0 ht1
  have e1 : ev2 [[p.α0], [p.α1]] (sOf p (y * (r.E : ℝ) ^ 2)) t / ((r.E ^ 2 : ℤ) : ℝ) = y := by
    simp only [ev2, ev1, pv]; push_cast; rw [div_eq_iff hE2.ne']; linear_combination hsp
  have e2 : ev2 [[r.E - r.H2, r.H1 + r.H2 - r.E]] (sOf p (y * (r.E : ℝ) ^ 2)) t / (r.E : ℝ) = a := by
    simp only [ev2, ev1, pv]; push_cast; rw [div_eq_iff hE'.ne']; linear_combination htt
  have e3 : ev2 [[r.H2, r.E - r.H1 - r.H2]] (sOf p (y * (r.E : ℝ) ^ 2)) t / (r.E : ℝ) = b := by
    simp only [ev2, ev1, pv]; push_cast; rw [div_eq_iff hE'.ne']; linear_combination -htt - hbE
  rwa [e1, e2, e3] at this

/-- The cheap part of the test: denominators, degrees, `h₁ + h₂ ≥ 1` and the tilings. -/
def okBaseS (k00 k02 k10 edge strips : List Strip) : Bool :=
  decide (0 < r.q) && decide (0 < r.E) && r.lenOK && decide (0 ≤ r.H1) && decide (0 ≤ r.H2) &&
    decide (r.E ≤ r.H1 + r.H2) &&
    tilesNE (-r.E ^ 2) k00 (r.cornerY 0 0) && tilesNE (-r.E ^ 2) k02 (r.cornerY 0 r.H2) &&
    tilesNE (-r.E ^ 2) k10 (r.cornerY r.H1 0) && tilesNE (-r.E ^ 2) edge r.edgeY &&
    tilesNE 0 strips r.H1

/-- **The pair bound on the marks with `a + b ≤ 1`, from decidable tests.** -/
theorem pairBoundS_of (k00 k02 k10 edge strips : List Strip)
    (hb : r.okBaseS k00 k02 k10 edge strips = true)
    (h00 : ∀ p ∈ k00, chk2 p.f true (r.cornerPoly 0 0 p) = true)
    (h02 : ∀ p ∈ k02, chk2 p.f true (r.cornerPoly 0 r.H2 p) = true)
    (h10 : ∀ p ∈ k10, chk2 p.f true (r.cornerPoly r.H1 0 p) = true)
    (he : ∀ p ∈ edge, chk2 p.f true (r.edgePoly p) = true)
    (hs : ∀ st ∈ strips, r.stripOKS st = true) :
    Charts.PairBoundS ((r.H1 : ℝ) / r.E) ((r.H2 : ℝ) / r.E) ((r.C : ℝ) / r.E)
      ((r.W1 : ℝ) / r.E) ((r.W2 : ℝ) / r.E) ((r.K : ℝ) / (r.E : ℝ) ^ 2) ((r.Lz : ℝ) / r.q)
      r.R := by
  simp only [okBaseS, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, hh⟩, t00⟩, t02⟩, t10⟩, te⟩, ts⟩ := hb
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  have corner : ∀ α β ps, tilesNE (-r.E ^ 2) ps (r.cornerY α β) = true →
      (∀ p ∈ ps, chk2 p.f true (r.cornerPoly α β p) = true) → r.cornerOK α β ps = true := by
    intro α β ps h1 h2
    simp only [cornerOK, Bool.and_eq_true, List.all_eq_true]; exact ⟨h1, h2⟩
  refine Charts.pair_le_uvS _ _ _ _ _ _ _ r.R (fun y => ev1 r.A y / r.q) (fun y => ev1 r.B1 y / r.q)
    (fun y => ev1 r.B2 y / r.q) (fun y => ev1 r.W y / r.q) (fun y a b => by simp only [R]; ring)
    ?_ ?_ ?_ ?_
  · rw [← add_div, le_div_iff₀ hE']; rw [one_mul]; exact_mod_cast hh
  · intro a b hab y hy0 hy1 hyk
    have z : (0 : ℝ) = ((0 : ℤ) : ℝ) / r.E := by simp
    have hy1' : y ≤ r.cap a b := hy1
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r.corner_le hq hl hE 0 0 k00 (corner _ _ _ t00 h00) _ _ z z y hy0 hy1' hyk
    · exact r.corner_le hq hl hE r.H1 0 k10 (corner _ _ _ t10 h10) _ _ rfl z y hy0 hy1' hyk
    · exact r.corner_le hq hl hE 0 r.H2 k02 (corner _ _ _ t02 h02) _ _ z rfl y hy0 hy1' hyk
  · intro a b _ ha1 _ hb1 hab y hy0 hy1 hyk
    exact r.edge_le hq hl hE hh edge te he a b ha1 hb1 hab y hy0 hy1 hyk
  · intro a b ha0 ha1 hb0 hb1 hab hk
    change r.R (r.cap a b) a b ≤ _
    obtain ⟨st0, l, rfl⟩ : ∃ st0 l, strips = st0 :: l := by
      cases strips with
      | nil => simp [tilesNE] at ts
      | cons st0 l => exact ⟨st0, l, rfl⟩
    obtain ⟨st, hm, hv0, hv1⟩ := tiles_cover l st0 0 r.H1 ts (a * r.E)
      (by push_cast; positivity) (by rwa [le_div_iff₀ hE'] at ha1)
    have hso := hs st hm
    unfold stripOKS at hso
    split_ifs at hso with h3
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hso
      exact r.strip3_le hq hl hE st hso.1 hso.2 a b hv0 hv1 hb0 hab
    · exact r.stripOK_le hq hl hE hH2 st hso a b hv0 hv1 hb0 hb1 hk

/-- **The bound through a rounded row.** -/
theorem pairBoundS_of_round (r r' : UVRow) (c : ℤ) (h : roundOK r r' c = true)
    (h' : Charts.PairBoundS ((r'.H1 : ℝ) / r'.E) ((r'.H2 : ℝ) / r'.E) ((r'.C : ℝ) / r'.E)
      ((r'.W1 : ℝ) / r'.E) ((r'.W2 : ℝ) / r'.E) ((r'.K : ℝ) / (r'.E : ℝ) ^ 2)
      ((r'.Lz : ℝ) / r'.q) r'.R) :
    Charts.PairBoundS ((r.H1 : ℝ) / r.E) ((r.H2 : ℝ) / r.E) ((r.C : ℝ) / r.E)
      ((r.W1 : ℝ) / r.E) ((r.W2 : ℝ) / r.E) ((r.K : ℝ) / (r.E : ℝ) ^ 2) ((r.Lz : ℝ) / r.q)
      r.R := by
  have h0 := h
  simp only [roundOK, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eE, eH1⟩, eH2⟩, eC⟩, eW1⟩, eW2⟩, eK⟩, -⟩, -⟩, -⟩, hE⟩, -⟩, -⟩, hK⟩, -⟩ := h0
  rw [← eE, ← eH1, ← eH2, ← eC, ← eW1, ← eW2, ← eK] at h'
  have hER : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hk1 : (r.K : ℝ) / (r.E : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hK
  intro y a b ha0 ha1 hb0 hb1 hab hy0 hy1 hyk
  exact R_le_of_round r r' c h y a b (abs_le.mpr ⟨hy0, hyk.trans hk1⟩) ha0 ha1 hb0 hb1
    (h' y a b ha0 ha1 hb0 hb1 hab hy0 hy1 hyk)

end UVRow

end UVK

end D4Packing.MarkedBridge
