/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUV
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Bern2

@[expose] public section

set_option autoImplicit false

/-!
# Kernel checks for the pair charts with a `u v` term

`PairChartsUVK` (`ChartsUV.lean`) asks for a pair row `R y a b = A y + B₁ y a + B₂ y b + W y a b`
to be at most `L` at the four corners of the mark box (every cosine up to `min (cap, κ)`) and on
the cap face (the cosine at its cap, where the cap is at most `κ`). This file decides both by the
two-variable Bernstein test `D4Packing.Scalar.chk2` of the deposit (`WeightedFlags/Bern2.lean`).

A row is given in integers (`UVRow`): `A`, `B₁`, `B₂`, `W` as integer coefficient lists over a
denominator `q`, the bound `L = L_z / q`, and the box, cap and ceiling over one denominator `E`
(`h_i = H_i / E`, `c₀ = C / E`, `w_i = W_i / E`, `κ = K / E²`). A chart is a map of `[0, 1]²` with
the marks `a = Aa(s, t) / Ea`, `b = Bb(s, t) / Eb` and the cosine `y = U(s, t) / E²`, integer
polynomials; `uvPoly` is `E^{2N} Ea Eb (L_z − q R)` there as an integer polynomial in `(s, t)`
(`ev2_uvPoly`), so `chk2` on it gives `R ≤ L` on the chart.

* The corner charts fix the marks at a corner and run the cosine over `[−1, Y / E²]` with
  `Y ≥ min (E² cap, K)` (`cornerOK`).
* The cap face is cut into strips `a ∈ [α₀/E, (α₀ + α₁)/E]` (`α₁ > 0`) that follow each other from
  `0` to `h₁`. Over a strip the second mark runs from `0` to `h₂` (`top = false`) or to the line
  where the cap meets the ceiling, `b = (K − C E − W₁ E a) / (E W₂)` (`top = true`, `W₂ > 0`); the
  cosine is at its cap (`stripOK`).

`pairChartsUVK_of` gives `PairChartsUVK` from `UVRow.ok`, one decidable test.
-/

namespace D4Packing.MarkedBridge.UVK

open D4Packing.Scalar

/-! ## Polynomials in two variables -/

/-- The product of two polynomials in one variable. -/
def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, q => radd (rsmul a q) (0 :: mul1 l q)

theorem ev1_cons (a : ℤ) (l : List ℤ) (y : ℝ) : ev1 (a :: l) y = a + y * ev1 l y := rfl

theorem ev1_mul1 (y : ℝ) : ∀ p q : List ℤ, ev1 (mul1 p q) y = ev1 p y * ev1 q y
  | [], q => by simp [mul1, ev1, pv]
  | a :: l, q => by
    rw [mul1, ev1_addL, ev1_smul, ev1_cons, ev1_mul1 y l q, ev1_cons]; push_cast; ring

/-- The sum of two polynomials in two variables. -/
abbrev add2 : List (List ℤ) → List (List ℤ) → List (List ℤ) := addL radd

/-- A polynomial in two variables times an integer. -/
def smul2 (k : ℤ) (P : List (List ℤ)) : List (List ℤ) := P.map (rsmul k)

/-- The product of two polynomials in two variables. -/
def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | p :: P, Q => add2 (Q.map (mul1 p)) ([] :: mul2 P Q)

theorem ev2_cons (r : List ℤ) (P : List (List ℤ)) (x y : ℝ) :
    ev2 (r :: P) x y = ev1 r y + x * ev2 P x y := rfl

theorem ev2_nil (x y : ℝ) : ev2 [] x y = 0 := rfl

theorem ev2_add2 (x y : ℝ) (P Q : List (List ℤ)) : ev2 (add2 P Q) x y = ev2 P x y + ev2 Q x y :=
  pv_addL (ev := fun r => ev1 r y) (add := radd) (fun a b => ev1_addL y a b) x P Q

theorem ev2_smul2 (x y : ℝ) (k : ℤ) : ∀ P : List (List ℤ), ev2 (smul2 k P) x y = k * ev2 P x y
  | [] => by simp [smul2, ev2_nil]
  | r :: P => by
    have := ev2_smul2 x y k P
    simp only [smul2, List.map_cons] at this ⊢
    rw [ev2_cons, ev2_cons, ev1_smul, this]; ring

theorem ev2_map_mul1 (x y : ℝ) (p : List ℤ) :
    ∀ Q : List (List ℤ), ev2 (Q.map (mul1 p)) x y = ev1 p y * ev2 Q x y
  | [] => by simp [ev2_nil]
  | r :: Q => by
    rw [List.map_cons, ev2_cons, ev2_cons, ev1_mul1, ev2_map_mul1 x y p Q]; ring

theorem ev2_mul2 (x y : ℝ) : ∀ P Q : List (List ℤ), ev2 (mul2 P Q) x y = ev2 P x y * ev2 Q x y
  | [], Q => by simp [mul2, ev2_nil]
  | p :: P, Q => by
    rw [mul2, ev2_add2, ev2_map_mul1, ev2_cons, ev2_cons, ev2_mul2 x y P Q, ev1_nil]; ring

theorem ev2_const (c : ℤ) (x y : ℝ) : ev2 [[c]] x y = c := by
  simp [ev2, ev1, pv]

/-- `Σᵢ Xᵢ Uⁱ Dᵏ⁻ⁱ` for `X = X₀ :: …` (homogenisation of `X` at `U / D` with degree `k`). -/
def homU (U : List (List ℤ)) (D : ℤ) : List ℤ → ℕ → List (List ℤ)
  | [], _ => []
  | c :: l, k => add2 [[c * D ^ k]] (mul2 U (homU U D l (k - 1)))

theorem ev2_homU (U : List (List ℤ)) (D : ℤ) (hD : (D : ℝ) ≠ 0) (x y : ℝ) :
    ∀ (X : List ℤ) (k : ℕ), X.length ≤ k + 1 →
      ev2 (homU U D X k) x y = (D : ℝ) ^ k * ev1 X (ev2 U x y / D)
  | [], k, _ => by simp [homU, ev2_nil, ev1, pv]
  | c :: l, k, h => by
    rw [homU, ev2_add2, ev2_const, ev2_mul2, ev1_cons]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp at h
      simp [homU, ev2_nil, ev1, pv]
    · rw [ev2_homU U D hD x y l (k - 1) (by simp at h; omega)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp

/-! ## A pair row in integers, and its chart polynomial -/

/-- A pair row with a `u v` term in integers: `R y a b = (A y + B₁ y a + B₂ y b + W y a b) / q`, the
bound `L = L_z / q`, the box `h_i = H_i / E`, the cap `c₀ + w₁ a + w₂ b` with `c₀ = C / E`,
`w_i = W_i / E`, and the ceiling `κ = K / E²`. -/
structure UVRow where
  q : ℤ
  Lz : ℤ
  A : List ℤ
  B1 : List ℤ
  B2 : List ℤ
  W : List ℤ
  N : ℕ
  E : ℤ
  H1 : ℤ
  H2 : ℤ
  C : ℤ
  W1 : ℤ
  W2 : ℤ
  K : ℤ

namespace UVRow

variable (r : UVRow)

/-- The row as a real function of the cosine and the two marks. -/
noncomputable def R (y a b : ℝ) : ℝ :=
  (ev1 r.A y + ev1 r.B1 y * a + ev1 r.B2 y * b + ev1 r.W y * a * b) / r.q

/-- `E^{2N} Ea Eb (L_z − q R)` on the chart `a = Aa / Ea`, `b = Bb / Eb`, `y = U / Ey`. -/
def chartPoly (Aa : List (List ℤ)) (Ea : ℤ) (Bb : List (List ℤ)) (Eb : ℤ) (U : List (List ℤ))
    (Ey : ℤ) : List (List ℤ) :=
  add2 (smul2 (r.Lz * Ea * Eb) [[Ey ^ r.N]])
    (smul2 (-1) (add2 (add2 (smul2 (Ea * Eb) (homU U Ey r.A r.N))
        (smul2 Eb (mul2 Aa (homU U Ey r.B1 r.N))))
      (add2 (smul2 Ea (mul2 Bb (homU U Ey r.B2 r.N))) (mul2 (mul2 Aa Bb) (homU U Ey r.W r.N)))))

/-- The degree bound the chart polynomial needs. -/
def lenOK : Bool :=
  decide (r.A.length ≤ r.N + 1) && decide (r.B1.length ≤ r.N + 1) &&
    decide (r.B2.length ≤ r.N + 1) && decide (r.W.length ≤ r.N + 1)

theorem chart_le (hq : 0 < r.q) (hl : r.lenOK = true) (Aa : List (List ℤ)) (Ea : ℤ)
    (Bb : List (List ℤ)) (Eb : ℤ) (U : List (List ℤ)) (Ey : ℤ) (hEa : 0 < Ea) (hEb : 0 < Eb)
    (hEy : 0 < Ey) (f : ℕ) (d : Bool) (hc : chk2 f d (r.chartPoly Aa Ea Bb Eb U Ey) = true)
    (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    r.R (ev2 U s t / Ey) (ev2 Aa s t / Ea) (ev2 Bb s t / Eb) ≤ r.Lz / r.q := by
  simp only [lenOK, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨hA, hB1⟩, hB2⟩, hW⟩ := hl
  have h0 := chk2_sound f d _ hc s t hs0 hs1 ht0 ht1
  have hEy' : ((Ey : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hEy.ne'
  simp only [chartPoly, ev2_add2, ev2_smul2, ev2_mul2, ev2_const,
    ev2_homU U Ey hEy' s t _ _ hA, ev2_homU U Ey hEy' s t _ _ hB1,
    ev2_homU U Ey hEy' s t _ _ hB2, ev2_homU U Ey hEy' s t _ _ hW] at h0
  have hq' : (0 : ℝ) < r.q := by exact_mod_cast hq
  have hEa' : (0 : ℝ) < Ea := by exact_mod_cast hEa
  have hEb' : (0 : ℝ) < Eb := by exact_mod_cast hEb
  have hEy'' : (0 : ℝ) < Ey := by exact_mod_cast hEy
  have hP : (0 : ℝ) < (Ey : ℝ) ^ r.N * Ea * Eb := by positivity
  have key : (Ey : ℝ) ^ r.N * Ea * Eb *
      (r.Lz - r.q * r.R (ev2 U s t / Ey) (ev2 Aa s t / Ea) (ev2 Bb s t / Eb)) =
      ((r.Lz * Ea * Eb : ℤ) : ℝ) * ((Ey : ℤ) : ℝ) ^ r.N +
        ((-1 : ℤ) : ℝ) * (((Ea * Eb : ℤ) : ℝ) * ((Ey : ℝ) ^ r.N * ev1 r.A (ev2 U s t / Ey)) +
          (Eb : ℝ) * (ev2 Aa s t * ((Ey : ℝ) ^ r.N * ev1 r.B1 (ev2 U s t / Ey))) +
          ((Ea : ℝ) * (ev2 Bb s t * ((Ey : ℝ) ^ r.N * ev1 r.B2 (ev2 U s t / Ey))) +
            ev2 Aa s t * ev2 Bb s t * ((Ey : ℝ) ^ r.N * ev1 r.W (ev2 U s t / Ey)))) := by
    simp only [R]; push_cast; field_simp; ring
  have h2 : 0 ≤ (Ey : ℝ) ^ r.N * Ea * Eb *
      (r.Lz - r.q * r.R (ev2 U s t / Ey) (ev2 Aa s t / Ea) (ev2 Bb s t / Eb)) := by
    rw [key]; push_cast at h0 ⊢; linarith
  have h1 := (mul_nonneg_iff_of_pos_left hP).mp h2
  rw [le_div_iff₀ hq']; linarith

/-! ## Corner charts -/

/-- The top of a corner's cosine range, `max (min (E² cap) K) (1 − E²)` (the second term keeps the
range from being empty). -/
def cornerY (α β : ℤ) : ℤ := max (min (r.C * r.E + r.W1 * α + r.W2 * β) r.K) (1 - r.E ^ 2)

/-- The corner chart: the marks at `(α / E, β / E)`, the cosine `y = −1 + s (Y + E²) / E²`. -/
def cornerPoly (α β : ℤ) : List (List ℤ) :=
  r.chartPoly [[α]] r.E [[β]] r.E [[-r.E ^ 2], [r.cornerY α β + r.E ^ 2]] (r.E ^ 2)

/-- The cap at the marks `(a, b)`. -/
noncomputable def cap (a b : ℝ) : ℝ := r.C / r.E + r.W1 / r.E * a + r.W2 / r.E * b

theorem cap_mul (hE : 0 < r.E) (a b : ℝ) :
    r.cap a b * (r.E : ℝ) ^ 2 = r.C * r.E + r.W1 * (a * r.E) + r.W2 * (b * r.E) := by
  have : (r.E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  simp only [cap]; field_simp

theorem corner_le (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E) (f : ℕ) (α β : ℤ)
    (hc : chk2 f true (r.cornerPoly α β) = true) (a b : ℝ) (ha : a = α / r.E) (hb : b = β / r.E)
    (y : ℝ) (hy0 : -1 ≤ y) (hy1 : y ≤ r.cap a b) (hyk : y ≤ r.K / (r.E : ℝ) ^ 2) :
    r.R y a b ≤ r.Lz / r.q := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hE2 : (0 : ℝ) < (r.E : ℝ) ^ 2 := by positivity
  have h1 : y * (r.E : ℝ) ^ 2 ≤ r.C * r.E + r.W1 * α + r.W2 * β := by
    have := r.cap_mul hE a b
    have h3 := mul_le_mul_of_nonneg_right hy1 hE2.le
    rw [ha, hb, div_mul_cancel₀ _ hE'.ne', div_mul_cancel₀ _ hE'.ne'] at this
    rw [ha, hb] at h3
    linarith
  have h2 : y * (r.E : ℝ) ^ 2 ≤ r.K := by rwa [le_div_iff₀ hE2] at hyk
  have hYdef : ((r.cornerY α β : ℤ) : ℝ) =
      max (min ((r.C : ℝ) * r.E + r.W1 * α + r.W2 * β) r.K) (1 - (r.E : ℝ) ^ 2) := by
    simp [cornerY]
  set Y : ℝ := ((r.cornerY α β : ℤ) : ℝ) with hY
  have hY1 : y * (r.E : ℝ) ^ 2 ≤ Y := by rw [hYdef]; exact le_max_of_le_left (le_min h1 h2)
  have hY2 : 1 ≤ Y + (r.E : ℝ) ^ 2 := by
    have := le_max_right (min ((r.C : ℝ) * r.E + r.W1 * α + r.W2 * β) (r.K : ℝ))
      (1 - (r.E : ℝ) ^ 2)
    rw [hYdef]; linarith
  set s : ℝ := (y + 1) * (r.E : ℝ) ^ 2 / (Y + (r.E : ℝ) ^ 2) with hs
  have hD : (0 : ℝ) < Y + (r.E : ℝ) ^ 2 := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by nlinarith) hD.le
  have hs1 : s ≤ 1 := by rw [div_le_one hD]; nlinarith
  have := r.chart_le hq hl [[α]] r.E [[β]] r.E [[-r.E ^ 2], [r.cornerY α β + r.E ^ 2]] (r.E ^ 2)
    hE hE (by positivity) f true hc s 0 hs0 hs1 le_rfl zero_le_one
  have e1 : ev2 [[-r.E ^ 2], [r.cornerY α β + r.E ^ 2]] s 0 / ((r.E ^ 2 : ℤ) : ℝ) = y := by
    simp only [ev2, ev1, pv]; push_cast; rw [← hY, hs]; field_simp; ring
  have e2 : ev2 [[α]] s 0 / (r.E : ℝ) = a := by simp [ev2, ev1, pv, ha]
  have e3 : ev2 [[β]] s 0 / (r.E : ℝ) = b := by simp [ev2, ev1, pv, hb]
  rwa [e1, e2, e3] at this

/-! ## Cap-face strips -/

/-- A strip of the cap face: the first mark over `[α₀ / E, (α₀ + α₁) / E]`; the second mark up to
`h₂` (`kind = 0`), up to the line where the cap meets the ceiling (`kind = 1`), or no point of the
strip under the ceiling (`kind ≥ 2`). `f` is the depth of its Bernstein test. -/
structure Strip where
  α0 : ℤ
  α1 : ℤ
  kind : ℕ
  f : ℕ

/-- `E² (κ − cap)` at the strip's left edge and `b = 0`. -/
def phi0 (st : Strip) : ℤ := r.K - r.C * r.E - r.W1 * st.α0

def strip0Poly (st : Strip) : List (List ℤ) :=
  r.chartPoly [[st.α0], [st.α1]] r.E [[0, r.H2]] r.E
    [[r.C * r.E + r.W1 * st.α0, r.W2 * r.H2], [r.W1 * st.α1]] (r.E ^ 2)

def strip1Poly (st : Strip) : List (List ℤ) :=
  r.chartPoly [[st.α0], [st.α1]] r.E [[0, r.phi0 st], [0, -(r.W1 * st.α1)]] (r.E * r.W2)
    [[r.C * r.E + r.W1 * st.α0, r.phi0 st], [r.W1 * st.α1, -(r.W1 * st.α1)]] (r.E ^ 2)

/-- The test of one strip. -/
def stripOK (st : Strip) : Bool :=
  decide (0 ≤ st.α1) &&
    match st.kind with
    | 0 => chk2 st.f true (r.strip0Poly st)
    | 1 => decide (0 < r.W2) && chk2 st.f true (r.strip1Poly st)
    | _ => decide (0 < r.W2) && decide (r.phi0 st < 0) && decide (r.phi0 st - r.W1 * st.α1 < 0)

/-- The parameter of a point of a strip. -/
noncomputable def sOf (st : Strip) (v : ℝ) : ℝ := if st.α1 = 0 then 0 else (v - st.α0) / st.α1

theorem sOf_spec (st : Strip) (h0 : 0 ≤ st.α1) (v : ℝ) (hv0 : (st.α0 : ℝ) ≤ v)
    (hv1 : v ≤ st.α0 + st.α1) :
    0 ≤ sOf st v ∧ sOf st v ≤ 1 ∧ (st.α0 : ℝ) + sOf st v * st.α1 = v := by
  unfold sOf
  split_ifs with h
  · have : (st.α1 : ℝ) = 0 := by exact_mod_cast h
    refine ⟨le_rfl, zero_le_one, ?_⟩; rw [this] at hv1; linarith
  · have hp : (0 : ℝ) < st.α1 := by exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h)
    refine ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith), ?_⟩
    field_simp; ring

theorem strip0_le (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E) (hH2 : 0 ≤ r.H2)
    (st : Strip) (h0 : 0 ≤ st.α1) (hc : chk2 st.f true (r.strip0Poly st) = true) (a b : ℝ)
    (ha0 : (st.α0 : ℝ) ≤ a * r.E) (ha1 : a * r.E ≤ st.α0 + st.α1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ r.H2 / r.E) : r.R (r.cap a b) a b ≤ r.Lz / r.q := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  obtain ⟨hs0, hs1, hs⟩ := sOf_spec st h0 (a * r.E) ha0 ha1
  set s := sOf st (a * r.E)
  have hbE : b * r.E ≤ r.H2 := by rwa [le_div_iff₀ hE'] at hb1
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * r.H2 = b * r.E := by
    by_cases hz : r.H2 = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have : (r.H2 : ℝ) = 0 := by exact_mod_cast hz
      rw [this] at hbE; nlinarith
    · have hp : (0 : ℝ) < r.H2 := by exact_mod_cast lt_of_le_of_ne hH2 (Ne.symm hz)
      exact ⟨b * r.E / r.H2, div_nonneg (by positivity) hp.le, (div_le_one hp).mpr hbE,
        by field_simp⟩
  have := r.chart_le hq hl _ r.E _ r.E _ (r.E ^ 2) hE hE (by positivity) st.f true hc s t
    hs0 hs1 ht0 ht1
  have hc2 := r.cap_mul hE a b
  have e1 : ev2 [[r.C * r.E + r.W1 * st.α0, r.W2 * r.H2], [r.W1 * st.α1]] s t /
      ((r.E ^ 2 : ℤ) : ℝ) = r.cap a b := by
    simp only [ev2, ev1, pv]; push_cast
    rw [eq_comm, eq_div_iff (by positivity)]; linear_combination hc2 - r.W1 * hs - r.W2 * ht
  have e2 : ev2 [[st.α0], [st.α1]] s t / (r.E : ℝ) = a := by
    simp only [ev2, ev1, pv]; field_simp; linear_combination hs
  have e3 : ev2 [[0, r.H2]] s t / (r.E : ℝ) = b := by
    simp only [ev2, ev1, pv]; push_cast; field_simp; linear_combination ht
  rwa [e1, e2, e3] at this

theorem strip1_le (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E) (hW2 : 0 < r.W2)
    (st : Strip) (h0 : 0 ≤ st.α1) (hc : chk2 st.f true (r.strip1Poly st) = true) (a b : ℝ)
    (ha0 : (st.α0 : ℝ) ≤ a * r.E) (ha1 : a * r.E ≤ st.α0 + st.α1) (hb0 : 0 ≤ b)
    (hk : r.cap a b ≤ r.K / (r.E : ℝ) ^ 2) : r.R (r.cap a b) a b ≤ r.Lz / r.q := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hW2' : (0 : ℝ) < r.W2 := by exact_mod_cast hW2
  obtain ⟨hs0, hs1, hs⟩ := sOf_spec st h0 (a * r.E) ha0 ha1
  set s := sOf st (a * r.E)
  have hc2 := r.cap_mul hE a b
  have hk' : r.cap a b * (r.E : ℝ) ^ 2 ≤ r.K := by rwa [le_div_iff₀ (by positivity)] at hk
  set φ : ℝ := (r.phi0 st : ℝ) - r.W1 * st.α1 * s with hφ
  have hφ' : φ = r.K - r.C * r.E - r.W1 * (a * r.E) := by
    rw [hφ, phi0]; push_cast; linear_combination (-(r.W1 : ℝ)) * hs
  have hbφ : r.W2 * (b * r.E) ≤ φ := by rw [hφ']; linarith
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * φ = r.W2 * (b * r.E) := by
    by_cases hz : φ = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have : r.W2 * (b * r.E) ≤ 0 := hz ▸ hbφ
      have : 0 ≤ r.W2 * (b * r.E) := by positivity
      rw [hz]; linarith
    · have hp : 0 < φ := lt_of_le_of_ne (le_trans (by positivity) hbφ) (Ne.symm hz)
      exact ⟨r.W2 * (b * r.E) / φ, div_nonneg (by positivity) hp.le, (div_le_one hp).mpr hbφ,
        by field_simp⟩
  have := r.chart_le hq hl _ r.E _ (r.E * r.W2) _ (r.E ^ 2) hE (by positivity) (by positivity)
    st.f true hc s t hs0 hs1 ht0 ht1
  have e1 : ev2 [[r.C * r.E + r.W1 * st.α0, r.phi0 st], [r.W1 * st.α1, -(r.W1 * st.α1)]] s t /
      ((r.E ^ 2 : ℤ) : ℝ) = r.cap a b := by
    simp only [ev2, ev1, pv]; push_cast
    rw [eq_comm, eq_div_iff (by positivity)]
    linear_combination hc2 - r.W1 * hs - ht + t * hφ
  have e2 : ev2 [[st.α0], [st.α1]] s t / (r.E : ℝ) = a := by
    simp only [ev2, ev1, pv]; field_simp; linear_combination hs
  have e3 : ev2 [[0, r.phi0 st], [0, -(r.W1 * st.α1)]] s t / ((r.E * r.W2 : ℤ) : ℝ) = b := by
    simp only [ev2, ev1, pv]; push_cast; field_simp; linear_combination ht - t * hφ
  rwa [e1, e2, e3] at this

theorem strip2_false (hE : 0 < r.E) (hW2 : 0 < r.W2) (st : Strip) (h0 : 0 ≤ st.α1)
    (hp0 : r.phi0 st < 0) (hp1 : r.phi0 st - r.W1 * st.α1 < 0) (a b : ℝ)
    (ha0 : (st.α0 : ℝ) ≤ a * r.E) (ha1 : a * r.E ≤ st.α0 + st.α1) (hb0 : 0 ≤ b)
    (hk : r.cap a b ≤ r.K / (r.E : ℝ) ^ 2) : False := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hW2' : (0 : ℝ) < r.W2 := by exact_mod_cast hW2
  have hc2 := r.cap_mul hE a b
  have hk' : r.cap a b * (r.E : ℝ) ^ 2 ≤ r.K := by rwa [le_div_iff₀ (by positivity)] at hk
  have hp0' : (r.K : ℝ) - r.C * r.E - r.W1 * st.α0 < 0 := by
    have := hp0; unfold phi0 at this; exact_mod_cast this
  have hp1' : (r.K : ℝ) - r.C * r.E - r.W1 * st.α0 - r.W1 * st.α1 < 0 := by
    have := hp1; unfold phi0 at this; exact_mod_cast this
  have hbE : 0 ≤ (r.W2 : ℝ) * (b * r.E) := by positivity
  rcases le_or_gt 0 (r.W1 : ℝ) with hw | hw
  · nlinarith
  · nlinarith

/-- The strips follow each other from `x` to `H`. -/
def tiles : ℤ → List Strip → ℤ → Bool
  | x, [], H => x == H
  | x, st :: l, H => (st.α0 == x) && decide (0 ≤ st.α1) && tiles (x + st.α1) l H

theorem tiles_cover : ∀ (l : List Strip) (st0 : Strip) (x H : ℤ), tiles x (st0 :: l) H = true →
    ∀ v : ℝ, (x : ℝ) ≤ v → v ≤ H → ∃ st ∈ st0 :: l, (st.α0 : ℝ) ≤ v ∧ v ≤ st.α0 + st.α1
  | l, st0, x, H, h, v, hv0, hv1 => by
    simp only [tiles, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hx, -⟩, hl⟩ := h
    by_cases hv : v ≤ st0.α0 + st0.α1
    · exact ⟨st0, List.mem_cons_self .., by rw [hx]; exact hv0, hv⟩
    · cases l with
      | nil =>
        simp only [tiles, beq_iff_eq] at hl
        have : ((x + st0.α1 : ℤ) : ℝ) = H := by exact_mod_cast hl
        push_cast at this; rw [hx] at hv; exact absurd hv1 (by rw [← this]; push Not; linarith)
      | cons st1 l' =>
        obtain ⟨st, hm, h⟩ := tiles_cover l' st1 (x + st0.α1) H hl v
          (by push_cast; rw [hx] at hv; linarith) hv1
        exact ⟨st, List.mem_cons_of_mem _ hm, h⟩

/-! ## The whole test -/

/-- The test of a row: its denominators and degrees, the four corners at depth `fc`, and strips
that tile `[0, H₁]` and pass. -/
def ok (strips : List Strip) (fc : ℕ) : Bool :=
  decide (0 < r.q) && decide (0 < r.E) && r.lenOK && decide (0 ≤ r.H1) && decide (0 ≤ r.H2) &&
    chk2 fc true (r.cornerPoly 0 0) && chk2 fc true (r.cornerPoly 0 r.H2) &&
    chk2 fc true (r.cornerPoly r.H1 0) && chk2 fc true (r.cornerPoly r.H1 r.H2) &&
    (match strips with
      | [] => false
      | st0 :: l => tiles 0 (st0 :: l) r.H1) &&
    strips.all r.stripOK

/-- **The pair charts with a `u v` term, from one decidable test.** -/
theorem pairChartsUVK_of (strips : List Strip) (fc : ℕ) (h : r.ok strips fc = true) :
    Charts.PairChartsUVK ((r.H1 : ℝ) / r.E) ((r.H2 : ℝ) / r.E) ((r.C : ℝ) / r.E)
      ((r.W1 : ℝ) / r.E) ((r.W2 : ℝ) / r.E) ((r.K : ℝ) / (r.E : ℝ) ^ 2) ((r.Lz : ℝ) / r.q)
      r.R := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, c00⟩, c02⟩, c10⟩, c12⟩, ht⟩, hs⟩ := h
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  refine ⟨fun a b ha hb y hy0 hy1 hyk => ?_, fun a b ha0 ha1 hb0 hb1 _ hk => ?_⟩
  · have z : (0 : ℝ) = ((0 : ℤ) : ℝ) / r.E := by simp
    have hy1' : y ≤ r.cap a b := hy1
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact r.corner_le hq hl hE fc 0 0 c00 _ _ z z y hy0 hy1' hyk
    · exact r.corner_le hq hl hE fc 0 r.H2 c02 _ _ z rfl y hy0 hy1' hyk
    · exact r.corner_le hq hl hE fc r.H1 0 c10 _ _ rfl z y hy0 hy1' hyk
    · exact r.corner_le hq hl hE fc r.H1 r.H2 c12 _ _ rfl rfl y hy0 hy1' hyk
  · change r.R (r.cap a b) a b ≤ _
    have hk' : r.cap a b ≤ r.K / (r.E : ℝ) ^ 2 := hk
    obtain ⟨st0, l, rfl⟩ : ∃ st0 l, strips = st0 :: l := by
      cases strips with
      | nil => simp at ht
      | cons st0 l => exact ⟨st0, l, rfl⟩
    have ht' : tiles 0 (st0 :: l) r.H1 = true := ht
    have hv1 : a * r.E ≤ r.H1 := by rwa [le_div_iff₀ hE'] at ha1
    obtain ⟨st, hm, hv0, hv1⟩ := tiles_cover l st0 0 r.H1 ht' (a * r.E)
      (by push_cast; positivity) hv1
    have hso := hs st hm
    unfold stripOK at hso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hso
    obtain ⟨h0, hk2⟩ := hso
    match hst : st.kind with
    | 0 =>
      simp only [hst] at hk2
      exact r.strip0_le hq hl hE hH2 st h0 hk2 a b hv0 hv1 hb0 hb1
    | 1 =>
      simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hk2
      exact r.strip1_le hq hl hE hk2.1 st h0 hk2.2 a b hv0 hv1 hb0 hk'
    | k + 2 =>
      simp only [hst, Bool.and_eq_true, decide_eq_true_eq] at hk2
      exact (r.strip2_false hE hk2.1.1 st h0 hk2.1.2 hk2.2 a b hv0 hv1 hb0 hk').elim

end UVRow

end D4Packing.MarkedBridge.UVK
