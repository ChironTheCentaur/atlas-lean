/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.PairCover

/-!
# Pair charts of a marked certificate by one-variable kernel tests

A pair row affine in the marks, `R(y, a, b) = A(y) + B₁(y) a + B₂(y) b`, with `A`, `B₁`, `B₂`
integer polynomials over one denominator `q` and the bound `L = L_z / q`, is tested on a chart
where the cosine `y` and the marks `a`, `b` are affine in one variable `s ∈ [0, 1]`:
`y = u(s)/d`, `a = u_a(s)/E`, `b = u_b(s)/E` (`u`, `u_a`, `u_b` integer polynomials of degree
`≤ 1`). The integer polynomial `chartQ` is `E dᴺ q (L − R)` at the chart's point (`ev_chartQ`),
so `coverOK` on it gives `R ≤ L` on the whole chart (`chart_le`).

The four vertex charts of `MarkedBridge.Charts.pair_le` have `u_a`, `u_b` constant and
`y = −1 + s(c + 1)` (`ev_vtxAxis`, `vtx_le`); its edge charts have one mark `h s` (`ev_markAxis`)
and `y` the cap `c₀ + w₁ a + w₂ b` (`edgeA_le`, `edgeB_le`). `pair_hV`, `pair_hA` and `pair_hB`
give the three conjuncts of `MarkedBridge.Charts.PairCharts` (draft PR #868) in the same words,
so this file does not import the bridge.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary

open PackedBernstein

/-- A pair row in integers: `A`, `B₁`, `B₂` over the denominator `q`, and the bound `L_z / q`. -/
structure PairRowZ where
  /-- Numerator of `A`. -/
  A : List ℤ
  /-- Numerator of `B₁`. -/
  B1 : List ℤ
  /-- Numerator of `B₂`. -/
  B2 : List ℤ
  /-- The common denominator. -/
  q : ℤ
  /-- Numerator of the bound. -/
  Lz : ℤ
deriving DecidableEq

/-- `E dᴺ q (L − R)` on a chart `y = u/d`, `a = u_a/E`, `b = u_b/E`, as an integer polynomial. -/
def chartQ (P : PairRowZ) (u : List ℤ) (d : ℤ) (N : ℕ) (E : ℤ) (ua ub : List ℤ) : List ℤ :=
  IPoly.add [P.Lz * E * d ^ N]
    (IPoly.smul (-1) (IPoly.add (IPoly.smul E (IPoly.hom u d (IPoly.pad N P.A)))
      (IPoly.add (IPoly.mul ua (IPoly.hom u d (IPoly.pad N P.B1)))
        (IPoly.mul ub (IPoly.hom u d (IPoly.pad N P.B2))))))

theorem ev_chartQ (P : PairRowZ) {u : List ℤ} {d : ℤ} (hd : (d : ℝ) ≠ 0) {N : ℕ} (E : ℤ)
    (ua ub : List ℤ) (hA : P.A.length ≤ N + 1) (hB1 : P.B1.length ≤ N + 1)
    (hB2 : P.B2.length ≤ N + 1) (s : ℝ) :
    IPoly.ev (chartQ P u d N E ua ub) s = (d : ℝ) ^ N * (P.Lz * E -
      (E * IPoly.ev P.A (IPoly.ev u s / d) + IPoly.ev ua s * IPoly.ev P.B1 (IPoly.ev u s / d) +
        IPoly.ev ub s * IPoly.ev P.B2 (IPoly.ev u s / d))) := by
  simp only [chartQ, IPoly.ev_add, IPoly.ev_smul, IPoly.ev_mul, IPoly.ev_cons, IPoly.ev_nil,
    IPoly.ev_hom_pad u hd hA, IPoly.ev_hom_pad u hd hB1, IPoly.ev_hom_pad u hd hB2]
  push_cast
  ring

/-- **A pair chart from its kernel test.** If `A`, `B₁`, `B₂` are the row's coefficient functions
over `q > 0`, `L = L_z/q`, `d, E > 0`, and `coverOK` accepts `chartQ`, then at every `s ∈ [0, 1]`,
`A(y) + B₁(y) a + B₂(y) b ≤ L` for `y = u(s)/d`, `a = u_a(s)/E`, `b = u_b(s)/E`. -/
theorem chart_le (P : PairRowZ) (A B1 B2 : ℝ → ℝ) (L : ℝ) (hq : 0 < P.q)
    (hAe : ∀ y, A y = IPoly.ev P.A y / P.q) (hB1e : ∀ y, B1 y = IPoly.ev P.B1 y / P.q)
    (hB2e : ∀ y, B2 y = IPoly.ev P.B2 y / P.q) (hL : L = P.Lz / P.q)
    {u : List ℤ} {d : ℤ} (hd : 0 < d) {N : ℕ} {E : ℤ} (hE : 0 < E) {ua ub : List ℤ}
    (hA : P.A.length ≤ N + 1) (hB1 : P.B1.length ≤ N + 1) (hB2 : P.B2.length ≤ N + 1)
    {D : ℤ} (hD : 0 < D) {M : ℕ} {ws : List ℤ} (hsum : ws.sum = D)
    (hc : coverOK (chartQ P u d N E ua ub) D M 0 ws = true) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    A (IPoly.ev u s / d) + B1 (IPoly.ev u s / d) * (IPoly.ev ua s / E) +
      B2 (IPoly.ev u s / d) * (IPoly.ev ub s / E) ≤ L := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hqR : (0 : ℝ) < P.q := by exact_mod_cast hq
  have key := nonneg01_of_cover hD hsum hc hs
  rw [ev_chartQ P hdR.ne' E ua ub hA hB1 hB2 s] at key
  have hdN : (0 : ℝ) < (d : ℝ) ^ N := pow_pos hdR N
  have key' := nonneg_of_mul_nonneg_right key hdN
  rw [hAe, hB1e, hB2e, hL]
  set y := IPoly.ev u s / d
  have h1 : IPoly.ev P.A y / P.q + IPoly.ev P.B1 y / P.q * (IPoly.ev ua s / E) +
      IPoly.ev P.B2 y / P.q * (IPoly.ev ub s / E) = (E * IPoly.ev P.A y +
        IPoly.ev ua s * IPoly.ev P.B1 y + IPoly.ev ub s * IPoly.ev P.B2 y) / (P.q * E) := by
    field_simp
  rw [h1, div_le_div_iff₀ (mul_pos hqR hER) hqR]
  nlinarith [mul_le_mul_of_nonneg_right (sub_nonneg.mp key') hqR.le]

/-- The real row a `PairRowZ` encodes, with its coefficient lists of length `≤ N + 1`. -/
structure RowEnc (P : PairRowZ) (N : ℕ) (A B1 B2 : ℝ → ℝ) (L : ℝ) : Prop where
  hq : 0 < P.q
  hA : ∀ y, A y = IPoly.ev P.A y / P.q
  hB1 : ∀ y, B1 y = IPoly.ev P.B1 y / P.q
  hB2 : ∀ y, B2 y = IPoly.ev P.B2 y / P.q
  hL : L = P.Lz / P.q
  lA : P.A.length ≤ N + 1
  lB1 : P.B1.length ≤ N + 1
  lB2 : P.B2.length ≤ N + 1

theorem ev_vtxAxis {d : ℤ} (hd : (d : ℝ) ≠ 0) (Cn : ℤ) (s : ℝ) :
    IPoly.ev [-d, Cn + d] s / d = -1 + s * ((Cn : ℝ) / d + 1) := by
  simp only [IPoly.ev_cons, IPoly.ev_nil]
  push_cast
  field_simp
  ring

theorem ev_markAxis (E H : ℤ) (s : ℝ) :
    IPoly.ev [0, H] s / E = (H : ℝ) / E * s := by
  simp only [IPoly.ev_cons, IPoly.ev_nil]
  push_cast
  ring

/-- **Vertex chart.** The marks fixed at `U_a/E`, `U_b/E`, the cosine runs over `[−1, C/d]`
(`u = [−d, C + d]`). -/
theorem vtx_le {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    {d Cn E Ua Ub : ℤ} (hd : 0 < d) (hc : 0 < Cn + d) (hE : 0 < E) {D : ℤ} (hD : 0 < D) {M : ℕ}
    {ws : List ℤ} (hsum : ws.sum = D)
    (hk : coverOK (chartQ P [-d, Cn + d] d N E [Ua] [Ub]) D M 0 ws = true)
    (y : ℝ) (hy0 : -1 ≤ y) (hy1 : y ≤ (Cn : ℝ) / d) :
    A y + B1 y * ((Ua : ℝ) / E) + B2 y * ((Ub : ℝ) / E) ≤ L := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc1 : (0 : ℝ) < (Cn : ℝ) / d + 1 := by
    rw [div_add_one hdR.ne']
    exact div_pos (by exact_mod_cast hc) hdR
  set s := (y + 1) / ((Cn : ℝ) / d + 1)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hc1.le, (div_le_one hc1).2 (by linarith)⟩
  have key := chart_le P A B1 B2 L h.hq h.hA h.hB1 h.hB2 h.hL hd hE h.lA h.lB1 h.lB2 hD hsum hk s hs
  have hy : IPoly.ev [-d, Cn + d] s / d = y := by
    rw [ev_vtxAxis hdR.ne', div_mul_cancel₀ _ hc1.ne']
    ring
  rw [hy] at key
  simpa only [IPoly.ev_cons, IPoly.ev_nil, mul_zero, add_zero] using key

/-- **Edge chart, first mark free.** `a ∈ [0, H/E]` (`u_a = [0, H]`), the second mark fixed at
`U_b/E`, the cosine `(U₀ + U₁ s)/d` at `s = E a/H`. -/
theorem edgeA_le {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    {d U0 U1 E H Ub : ℤ} (hd : 0 < d) (hE : 0 < E) (hH : 0 < H) {D : ℤ} (hD : 0 < D) {M : ℕ}
    {ws : List ℤ} (hsum : ws.sum = D)
    (hk : coverOK (chartQ P [U0, U1] d N E [0, H] [Ub]) D M 0 ws = true)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ (H : ℝ) / E) :
    A ((U0 + U1 * (E * a / H)) / d) + B1 ((U0 + U1 * (E * a / H)) / d) * a +
      B2 ((U0 + U1 * (E * a / H)) / d) * ((Ub : ℝ) / E) ≤ L := by
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hs : E * a / H ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hHR).2 (by rwa [le_div_iff₀ hER, mul_comm] at ha1)⟩
  have key := chart_le P A B1 B2 L h.hq h.hA h.hB1 h.hB2 h.hL hd hE h.lA h.lB1 h.lB2 hD hsum hk
    _ hs
  have ha : IPoly.ev [0, H] (E * a / H) / E = a := by
    rw [ev_markAxis]
    field_simp
  have hu : IPoly.ev [U0, U1] (E * a / H) = U0 + U1 * (E * a / H) := by
    simp only [IPoly.ev_cons, IPoly.ev_nil]
    ring
  rw [ha, hu] at key
  simpa only [IPoly.ev_cons, IPoly.ev_nil, mul_zero, add_zero] using key

/-- **Edge chart, second mark free.** The mirror of `edgeA_le`. -/
theorem edgeB_le {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    {d U0 U1 E H Ua : ℤ} (hd : 0 < d) (hE : 0 < E) (hH : 0 < H) {D : ℤ} (hD : 0 < D) {M : ℕ}
    {ws : List ℤ} (hsum : ws.sum = D)
    (hk : coverOK (chartQ P [U0, U1] d N E [Ua] [0, H]) D M 0 ws = true)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ (H : ℝ) / E) :
    A ((U0 + U1 * (E * b / H)) / d) + B1 ((U0 + U1 * (E * b / H)) / d) * ((Ua : ℝ) / E) +
      B2 ((U0 + U1 * (E * b / H)) / d) * b ≤ L := by
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hs : E * b / H ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hHR).2 (by rwa [le_div_iff₀ hER, mul_comm] at hb1)⟩
  have key := chart_le P A B1 B2 L h.hq h.hA h.hB1 h.hB2 h.hL hd hE h.lA h.lB1 h.lB2 hD hsum hk
    _ hs
  have hb : IPoly.ev [0, H] (E * b / H) / E = b := by
    rw [ev_markAxis]
    field_simp
  have hu : IPoly.ev [U0, U1] (E * b / H) = U0 + U1 * (E * b / H) := by
    simp only [IPoly.ev_cons, IPoly.ev_nil]
    ring
  rw [hb, hu] at key
  simpa only [IPoly.ev_cons, IPoly.ev_nil, mul_zero, add_zero] using key

/-- The mark value at a vertex: `0` or `H/E`. -/
def vtxZ (H : ℤ) (i : Bool) : ℤ := if i then H else 0

/-- **The vertex conjunct of `MarkedBridge.Charts.PairCharts`** from four vertex charts. At the
vertex `(i, j)` the cosine runs to `C i j / d`, which must be at least the cap there. -/
theorem pair_hV {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {E H1 H2 d : ℤ} (hE : 0 < E) (hd : 0 < d) (c0 w1 w2 : ℝ) (C : Bool → Bool → ℤ)
    (hC : ∀ i j, 0 < C i j + d)
    (hcap : ∀ i j, c0 + w1 * ((vtxZ H1 i : ℝ) / E) + w2 * ((vtxZ H2 j : ℝ) / E) ≤ (C i j : ℝ) / d)
    (D : Bool → Bool → ℤ) (hD : ∀ i j, 0 < D i j) (M : Bool → Bool → ℕ)
    (ws : Bool → Bool → List ℤ) (hsum : ∀ i j, (ws i j).sum = D i j)
    (hk : ∀ i j, coverOK (chartQ P [-d, C i j + d] d N E [vtxZ H1 i] [vtxZ H2 j]) (D i j)
      (M i j) 0 (ws i j) = true) :
    ∀ a b, (a = 0 ∨ a = (H1 : ℝ) / E) → (b = 0 ∨ b = (H2 : ℝ) / E) → ∀ y, -1 ≤ y →
      y ≤ c0 + w1 * a + w2 * b → R y a b ≤ L := by
  have key : ∀ i j y, -1 ≤ y → y ≤ c0 + w1 * ((vtxZ H1 i : ℝ) / E) + w2 * ((vtxZ H2 j : ℝ) / E) →
      R y ((vtxZ H1 i : ℝ) / E) ((vtxZ H2 j : ℝ) / E) ≤ L := fun i j y h0 h1 => by
    rw [hR]
    exact vtx_le h hd (hC i j) hE (hD i j) (hsum i j) (hk i j) y h0 (h1.trans (hcap i j))
  intro a b ha hb y h0 h1
  have e0 : ((vtxZ H1 false : ℤ) : ℝ) / E = 0 := by simp [vtxZ]
  have e1 : ((vtxZ H1 true : ℤ) : ℝ) / E = (H1 : ℝ) / E := by simp [vtxZ]
  have f0 : ((vtxZ H2 false : ℤ) : ℝ) / E = 0 := by simp [vtxZ]
  have f1 : ((vtxZ H2 true : ℤ) : ℝ) / E = (H2 : ℝ) / E := by simp [vtxZ]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simpa [e0, f0] using key false false y h0 (by simpa [e0, f0] using h1)
  · simpa [e0, f1] using key false true y h0 (by simpa [e0, f1] using h1)
  · simpa [e1, f0] using key true false y h0 (by simpa [e1, f0] using h1)
  · simpa [e1, f1] using key true true y h0 (by simpa [e1, f1] using h1)

/-- **The first edge conjunct of `MarkedBridge.Charts.PairCharts`** from two edge charts: the
second mark at `vtxZ H2 j / E`, the cosine `(U₀ j + U₁ j s)/d` equal to the cap. -/
theorem pair_hA {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {E H1 H2 d : ℤ} (hE : 0 < E) (hH : 0 < H1) (hd : 0 < d) (c0 w1 w2 : ℝ) (U0 U1 : Bool → ℤ)
    (hcap : ∀ j a, c0 + w1 * a + w2 * ((vtxZ H2 j : ℝ) / E) = (U0 j + U1 j * (E * a / H1)) / d)
    (D : Bool → ℤ) (hD : ∀ j, 0 < D j) (M : Bool → ℕ) (ws : Bool → List ℤ)
    (hsum : ∀ j, (ws j).sum = D j)
    (hk : ∀ j, coverOK (chartQ P [U0 j, U1 j] d N E [0, H1] [vtxZ H2 j]) (D j) (M j) 0 (ws j) =
      true) :
    ∀ a b, 0 ≤ a → a ≤ (H1 : ℝ) / E → (b = 0 ∨ b = (H2 : ℝ) / E) → -1 ≤ c0 + w1 * a + w2 * b →
      R (c0 + w1 * a + w2 * b) a b ≤ L := by
  have key : ∀ j a, 0 ≤ a → a ≤ (H1 : ℝ) / E →
      R (c0 + w1 * a + w2 * ((vtxZ H2 j : ℝ) / E)) a ((vtxZ H2 j : ℝ) / E) ≤ L :=
    fun j a h0 h1 => by
      rw [hR, hcap]
      exact edgeA_le h hd hE hH (hD j) (hsum j) (hk j) a h0 h1
  intro a b h0 h1 hb _
  rcases hb with rfl | rfl
  · simpa [vtxZ] using key false a h0 h1
  · simpa [vtxZ] using key true a h0 h1

/-- **The second edge conjunct of `MarkedBridge.Charts.PairCharts`**, the mirror of `pair_hA`. -/
theorem pair_hB {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {E H1 H2 d : ℤ} (hE : 0 < E) (hH : 0 < H2) (hd : 0 < d) (c0 w1 w2 : ℝ) (U0 U1 : Bool → ℤ)
    (hcap : ∀ i b, c0 + w1 * ((vtxZ H1 i : ℝ) / E) + w2 * b = (U0 i + U1 i * (E * b / H2)) / d)
    (D : Bool → ℤ) (hD : ∀ i, 0 < D i) (M : Bool → ℕ) (ws : Bool → List ℤ)
    (hsum : ∀ i, (ws i).sum = D i)
    (hk : ∀ i, coverOK (chartQ P [U0 i, U1 i] d N E [vtxZ H1 i] [0, H2]) (D i) (M i) 0 (ws i) =
      true) :
    ∀ a b, (a = 0 ∨ a = (H1 : ℝ) / E) → 0 ≤ b → b ≤ (H2 : ℝ) / E → -1 ≤ c0 + w1 * a + w2 * b →
      R (c0 + w1 * a + w2 * b) a b ≤ L := by
  have key : ∀ i b, 0 ≤ b → b ≤ (H2 : ℝ) / E →
      R (c0 + w1 * ((vtxZ H1 i : ℝ) / E) + w2 * b) ((vtxZ H1 i : ℝ) / E) b ≤ L :=
    fun i b h0 h1 => by
      rw [hR, hcap]
      exact edgeB_le h hd hE hH (hD i) (hsum i) (hk i) b h0 h1
  intro a b ha h0 h1 _
  rcases ha with rfl | rfl
  · simpa [vtxZ] using key false b h0 h1
  · simpa [vtxZ] using key true b h0 h1

end D4Packing.CasePairs.Ordinary
