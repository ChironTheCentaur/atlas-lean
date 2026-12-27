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
(`chart_le`), so `chk2` on it gives `R ≤ L` on the chart.

* A corner fixes the marks and cuts the cosine range `[−1, Y / E²]`, `Y ≥ min (E² cap, K)`, into
  pieces that follow each other (`cornerOK`).
* The cap face is cut into strips `a ∈ [α₀/E, (α₀ + α₁)/E]` (`α₁ ≥ 0`) that follow each other from
  `0` to `h₁`. Over a strip the second mark runs from `0` to `h₂` (`kind = 0`) or to the line where
  the cap meets the ceiling, `b = (K − C E − W₁ E a) / (E W₂)` (`kind = 1`, `W₂ > 0`), or the strip
  has no point under the ceiling (`kind ≥ 2`); the cosine is at its cap (`stripOK`).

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

/-! ## One Horner pass with 2D coefficients

The chart polynomial is `Σᵢ Cᵢ Uⁱ D^{N-i}` with small 2D coefficients `Cᵢ`, computed in one Horner pass
(`homC`): four separate passes (one per row polynomial) cost the kernel about ten times as much. -/

/-- The value `Σᵢ ev2 Cᵢ x y · zⁱ` of a list of 2D coefficients. -/
noncomputable def evC (x y : ℝ) : List (List (List ℤ)) → ℝ → ℝ
  | [], _ => 0
  | C :: l, z => ev2 C x y + z * evC x y l z

/-- `Σᵢ Cᵢ Uⁱ Dᵏ⁻ⁱ`. -/
def homC (U : List (List ℤ)) (D : ℤ) : List (List (List ℤ)) → ℕ → List (List ℤ)
  | [], _ => []
  | C :: l, k => add2 (smul2 (D ^ k) C) (mul2 U (homC U D l (k - 1)))

theorem ev2_homC (U : List (List ℤ)) (D : ℤ) (hD : (D : ℝ) ≠ 0) (x y : ℝ) :
    ∀ (Cs : List (List (List ℤ))) (k : ℕ), Cs.length ≤ k + 1 →
      ev2 (homC U D Cs k) x y = (D : ℝ) ^ k * evC x y Cs (ev2 U x y / D)
  | [], k, _ => by simp [homC, ev2_nil, evC]
  | C :: l, k, h => by
    rw [homC, ev2_add2, ev2_smul2, ev2_mul2, evC]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp at h
      simp [homC, ev2_nil, evC]
    · rw [ev2_homC U D hD x y l (k - 1) (by simp at h; omega)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp

/-- The scalar list `X` times the 2D polynomial `M`, as a list of 2D coefficients. -/
def liftC (M : List (List ℤ)) (X : List ℤ) : List (List (List ℤ)) := X.map (fun c => smul2 c M)

/-- Coefficientwise sum of two lists of 2D coefficients. -/
def addC (P Q : List (List (List ℤ))) : List (List (List ℤ)) := addL add2 P Q

theorem evC_liftC (x y z : ℝ) (M : List (List ℤ)) :
    ∀ X : List ℤ, evC x y (liftC M X) z = ev2 M x y * ev1 X z
  | [] => by simp [liftC, evC, ev1, pv]
  | c :: X => by
    rw [show liftC M (c :: X) = smul2 c M :: liftC M X from rfl, evC, ev2_smul2, evC_liftC x y z M X,
      ev1_cons]; ring

theorem evC_addC (x y z : ℝ) : ∀ P Q : List (List (List ℤ)),
    evC x y (addC P Q) z = evC x y P z + evC x y Q z
  | [], Q => by simp [addC, addL, evC]
  | C :: P, [] => by simp [addC, addL, evC]
  | C :: P, D :: Q => by
    rw [show addC (C :: P) (D :: Q) = add2 C D :: addC P Q from rfl, evC, evC, evC, ev2_add2,
      evC_addC x y z P Q]; ring

theorem length_liftC (M : List (List ℤ)) (X : List ℤ) : (liftC M X).length = X.length := by
  simp [liftC]

theorem length_addC : ∀ P Q : List (List (List ℤ)), (addC P Q).length = max P.length Q.length
  | [], Q => by simp [addC, addL]
  | C :: P, [] => by simp [addC, addL]
  | C :: P, D :: Q => by
    rw [show addC (C :: P) (D :: Q) = add2 C D :: addC P Q from rfl, List.length_cons,
      List.length_cons, List.length_cons, length_addC P Q]; omega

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

/-- The 2D coefficients `Ea Eb Aᵢ + Eb Aa B₁ᵢ + Ea Bb B₂ᵢ + Aa Bb Wᵢ` of the chart. -/
def chartCoefs (Aa : List (List ℤ)) (Ea : ℤ) (Bb : List (List ℤ)) (Eb : ℤ) : List (List (List ℤ)) :=
  addC (addC (liftC [[Ea * Eb]] r.A) (liftC (smul2 Eb Aa) r.B1))
    (addC (liftC (smul2 Ea Bb) r.B2) (liftC (mul2 Aa Bb) r.W))

/-- `E^{2N} Ea Eb (L_z − q R)` on the chart `a = Aa / Ea`, `b = Bb / Eb`, `y = U / Ey`. -/
def chartPoly (Aa : List (List ℤ)) (Ea : ℤ) (Bb : List (List ℤ)) (Eb : ℤ) (U : List (List ℤ))
    (Ey : ℤ) : List (List ℤ) :=
  add2 (smul2 (r.Lz * Ea * Eb) [[Ey ^ r.N]]) (smul2 (-1) (homC U Ey (r.chartCoefs Aa Ea Bb Eb) r.N))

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
  have hlen : (r.chartCoefs Aa Ea Bb Eb).length ≤ r.N + 1 := by
    simp only [chartCoefs, length_addC, length_liftC]; omega
  rw [chartPoly, ev2_add2, ev2_smul2, ev2_smul2, ev2_const, ev2_homC U Ey hEy' s t _ _ hlen] at h0
  simp only [chartCoefs, evC_addC, evC_liftC, ev2_mul2, ev2_smul2, ev2_const] at h0
  have hq' : (0 : ℝ) < r.q := by exact_mod_cast hq
  have hEa' : (0 : ℝ) < Ea := by exact_mod_cast hEa
  have hEb' : (0 : ℝ) < Eb := by exact_mod_cast hEb
  have hEy'' : (0 : ℝ) < Ey := by exact_mod_cast hEy
  have hP : (0 : ℝ) < (Ey : ℝ) ^ r.N * Ea * Eb := by positivity
  have h2 : 0 ≤ (Ey : ℝ) ^ r.N * Ea * Eb *
      (r.Lz - r.q * r.R (ev2 U s t / Ey) (ev2 Aa s t / Ea) (ev2 Bb s t / Eb)) := by
    convert h0 using 1
    simp only [R]; push_cast; field_simp; ring
  have h1 := (mul_nonneg_iff_of_pos_left hP).mp h2
  rw [le_div_iff₀ hq']; linarith

/-! ## The cap -/

/-- The cap at the marks `(a, b)`. -/
noncomputable def cap (a b : ℝ) : ℝ := r.C / r.E + r.W1 / r.E * a + r.W2 / r.E * b

theorem cap_mul (hE : 0 < r.E) (a b : ℝ) :
    r.cap a b * (r.E : ℝ) ^ 2 = r.C * r.E + r.W1 * (a * r.E) + r.W2 * (b * r.E) := by
  have : (r.E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  simp only [cap]; field_simp

/-! ## Strips and tilings -/

/-- A strip of the cap face: the first mark over `[α₀ / E, (α₀ + α₁) / E]`; the second mark up to
`h₂` (`kind = 0`), up to the line where the cap meets the ceiling (`kind = 1`), or no point of the
strip under the ceiling (`kind ≥ 2`). `f` is the depth of its Bernstein test. -/
structure Strip where
  α0 : ℤ
  α1 : ℤ
  kind : ℕ
  f : ℕ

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

theorem tiles_nonneg : ∀ (l : List Strip) (st0 : Strip) (x H : ℤ), tiles x (st0 :: l) H = true →
    ∀ st ∈ st0 :: l, 0 ≤ st.α1
  | l, st0, x, H, h, st, hm => by
    simp only [tiles, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨-, h0⟩, hl⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h0
    · cases l with
      | nil => simp at hm
      | cons st1 l' => exact tiles_nonneg l' st1 _ H hl st hm

/-! ## Corner charts -/

/-- The top of a corner's cosine range, `max (min (E² cap) K) (1 − E²)` (the second term keeps the
range from being empty). -/
def cornerY (α β : ℤ) : ℤ := max (min (r.C * r.E + r.W1 * α + r.W2 * β) r.K) (1 - r.E ^ 2)

/-- A corner chart: the marks at `(α / E, β / E)`, the cosine `y = (p₀ + s p₁) / E²` over the piece
`p` of `[−E², Y]` (its fields `α0`, `α1`; `kind` unused). -/
def cornerPoly (α β : ℤ) (p : Strip) : List (List ℤ) :=
  r.chartPoly [[α]] r.E [[β]] r.E [[p.α0], [p.α1]] (r.E ^ 2)

/-- The test of a corner: pieces that tile `[−E², Y]`, each passing at its depth. -/
def cornerOK (α β : ℤ) (ps : List Strip) : Bool :=
  (match ps with
    | [] => false
    | p0 :: l => tiles (-r.E ^ 2) (p0 :: l) (r.cornerY α β)) &&
    ps.all (fun p => chk2 p.f true (r.cornerPoly α β p))

theorem corner_le (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E) (α β : ℤ) (ps : List Strip)
    (hc : r.cornerOK α β ps = true) (a b : ℝ) (ha : a = α / r.E) (hb : b = β / r.E)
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
  have hY1 : y * (r.E : ℝ) ^ 2 ≤ ((r.cornerY α β : ℤ) : ℝ) := by
    rw [hYdef]; exact le_max_of_le_left (le_min h1 h2)
  simp only [cornerOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨ht, hs⟩ := hc
  obtain ⟨p0, l, rfl⟩ : ∃ p0 l, ps = p0 :: l := by
    cases ps with
    | nil => simp at ht
    | cons p0 l => exact ⟨p0, l, rfl⟩
  have ht' : tiles (-r.E ^ 2) (p0 :: l) (r.cornerY α β) = true := ht
  obtain ⟨p, hm, hv0, hv1⟩ := tiles_cover l p0 _ _ ht' (y * (r.E : ℝ) ^ 2)
    (by push_cast; nlinarith) hY1
  have h0 : 0 ≤ p.α1 := by
    have := tiles_nonneg l p0 _ _ ht' p hm; exact this
  obtain ⟨hs0, hs1, hsp⟩ := sOf_spec p h0 _ hv0 hv1
  have := r.chart_le hq hl [[α]] r.E [[β]] r.E [[p.α0], [p.α1]] (r.E ^ 2)
    hE hE (by positivity) p.f true (hs p hm) (sOf p (y * (r.E : ℝ) ^ 2)) 0 hs0 hs1 le_rfl
    zero_le_one
  have e1 : ev2 [[p.α0], [p.α1]] (sOf p (y * (r.E : ℝ) ^ 2)) 0 / ((r.E ^ 2 : ℤ) : ℝ) = y := by
    simp only [ev2, ev1, pv]; push_cast; field_simp; linear_combination hsp
  have e2 : ev2 [[α]] (sOf p (y * (r.E : ℝ) ^ 2)) 0 / (r.E : ℝ) = a := by simp [ev2, ev1, pv, ha]
  have e3 : ev2 [[β]] (sOf p (y * (r.E : ℝ) ^ 2)) 0 / (r.E : ℝ) = b := by simp [ev2, ev1, pv, hb]
  rwa [e1, e2, e3] at this

/-! ## Cap-face strips -/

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

theorem strip2_false (hE : 0 < r.E) (hW2 : 0 < r.W2) (st : Strip)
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

/-! ## The whole test -/

/-- The test of a row: its denominators and degrees, the four corners (cut into cosine pieces
`k00`, `k02`, `k10`, `k12`), and cap-face strips that tile `[0, H₁]` and pass. -/
def ok (k00 k02 k10 k12 strips : List Strip) : Bool :=
  decide (0 < r.q) && decide (0 < r.E) && r.lenOK && decide (0 ≤ r.H1) && decide (0 ≤ r.H2) &&
    r.cornerOK 0 0 k00 && r.cornerOK 0 r.H2 k02 && r.cornerOK r.H1 0 k10 &&
    r.cornerOK r.H1 r.H2 k12 &&
    (match strips with
      | [] => false
      | st0 :: l => tiles 0 (st0 :: l) r.H1) &&
    strips.all r.stripOK

/-- **The pair charts with a `u v` term, from one decidable test.** -/
theorem pairChartsUVK_of (k00 k02 k10 k12 strips : List Strip)
    (h : r.ok k00 k02 k10 k12 strips = true) :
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
    · exact r.corner_le hq hl hE 0 0 k00 c00 _ _ z z y hy0 hy1' hyk
    · exact r.corner_le hq hl hE 0 r.H2 k02 c02 _ _ z rfl y hy0 hy1' hyk
    · exact r.corner_le hq hl hE r.H1 0 k10 c10 _ _ rfl z y hy0 hy1' hyk
    · exact r.corner_le hq hl hE r.H1 r.H2 k12 c12 _ _ rfl rfl y hy0 hy1' hyk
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
      exact (r.strip2_false hE hk2.1.1 st hk2.1.2 hk2.2 a b hv0 hv1 hb0 hk').elim


/-! ## The test in pieces

`ok` split into a cheap part (`okBase`: denominators, degrees and the tilings) and one sign test per
corner piece and per strip, so that each can be its own declaration. -/

/-- The tiling of a piece list, as in `cornerOK`. -/
def tilesNE (x : ℤ) (ps : List Strip) (H : ℤ) : Bool :=
  match ps with
  | [] => false
  | p0 :: l => tiles x (p0 :: l) H

def okBase (k00 k02 k10 k12 strips : List Strip) : Bool :=
  decide (0 < r.q) && decide (0 < r.E) && r.lenOK && decide (0 ≤ r.H1) && decide (0 ≤ r.H2) &&
    tilesNE (-r.E ^ 2) k00 (r.cornerY 0 0) && tilesNE (-r.E ^ 2) k02 (r.cornerY 0 r.H2) &&
    tilesNE (-r.E ^ 2) k10 (r.cornerY r.H1 0) && tilesNE (-r.E ^ 2) k12 (r.cornerY r.H1 r.H2) &&
    tilesNE 0 strips r.H1

theorem ok_of_pieces (k00 k02 k10 k12 strips : List Strip)
    (hb : r.okBase k00 k02 k10 k12 strips = true)
    (h00 : ∀ p ∈ k00, chk2 p.f true (r.cornerPoly 0 0 p) = true)
    (h02 : ∀ p ∈ k02, chk2 p.f true (r.cornerPoly 0 r.H2 p) = true)
    (h10 : ∀ p ∈ k10, chk2 p.f true (r.cornerPoly r.H1 0 p) = true)
    (h12 : ∀ p ∈ k12, chk2 p.f true (r.cornerPoly r.H1 r.H2 p) = true)
    (hs : ∀ st ∈ strips, r.stripOK st = true) : r.ok k00 k02 k10 k12 strips = true := by
  simp only [okBase, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, t00⟩, t02⟩, t10⟩, t12⟩, ts⟩ := hb
  simp only [ok, cornerOK, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, ⟨t00, h00⟩⟩, ⟨t02, h02⟩⟩, ⟨t10, h10⟩⟩, ⟨t12, h12⟩⟩,
    ts⟩, hs⟩

/-! ## Rounding the row

A row with large coefficients is checked through a rounded row `r'` on the same box and a scale
`c > 0`: `roundOK r r' c` bounds `R − c R'` by `L − c L'` on `[−1, 1] × [0, h₁] × [0, h₂]` (the coefficient differences in
absolute value, `|y| ≤ 1` since `κ ≤ 1`), so the charts of `r'` give those of `r`. -/

/-- `Σ |cᵢ|`. -/
def absSum : List ℤ → ℤ
  | [] => 0
  | c :: l => |c| + absSum l

theorem abs_ev1_le (y : ℝ) (hy : |y| ≤ 1) : ∀ p : List ℤ, |ev1 p y| ≤ absSum p
  | [] => by simp [ev1, pv, absSum]
  | c :: l => by
    rw [ev1_cons, absSum]; push_cast
    have := abs_ev1_le y hy l
    calc |(c : ℝ) + y * ev1 l y| ≤ |(c : ℝ)| + |y| * |ev1 l y| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(c : ℝ)| + 1 * absSum l := by
          gcongr
      _ = _ := by rw [one_mul]

/-- `q' X − q X'` as a coefficient list. -/
def diffL (q' : ℤ) (X : List ℤ) (q : ℤ) (X' : List ℤ) : List ℤ := radd (rsmul q' X) (rsmul (-q) X')

theorem ev1_diffL (q' q : ℤ) (X X' : List ℤ) (y : ℝ) :
    ev1 (diffL q' X q X') y = q' * ev1 X y - q * ev1 X' y := by
  rw [diffL, ev1_addL, ev1_smul, ev1_smul]; push_cast; ring

/-- The rounding test: same box, cap and ceiling, `κ ≤ 1`, and the coefficient differences within
`L − L'`. -/
def roundOK (r r' : UVRow) (c : ℤ) : Bool :=
  decide (r.E = r'.E) && decide (r.H1 = r'.H1) && decide (r.H2 = r'.H2) && decide (r.C = r'.C) &&
    decide (r.W1 = r'.W1) && decide (r.W2 = r'.W2) && decide (r.K = r'.K) &&
    decide (0 < r.q) && decide (0 < r'.q) && decide (0 < c) && decide (0 < r.E) && decide (0 ≤ r.H1) &&
    decide (0 ≤ r.H2) && decide (r.K ≤ r.E ^ 2) &&
    decide (r.E ^ 2 * absSum (diffL r'.q r.A (c * r.q) r'.A) +
        r.H1 * r.E * absSum (diffL r'.q r.B1 (c * r.q) r'.B1) +
        r.H2 * r.E * absSum (diffL r'.q r.B2 (c * r.q) r'.B2) +
        r.H1 * r.H2 * absSum (diffL r'.q r.W (c * r.q) r'.W) ≤ (r'.q * r.Lz - c * r.q * r'.Lz) * r.E ^ 2)

theorem R_le_of_round (r r' : UVRow) (c : ℤ) (h : roundOK r r' c = true) (y a b : ℝ) (hy : |y| ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ (r.H1 : ℝ) / r.E) (hb0 : 0 ≤ b) (hb1 : b ≤ (r.H2 : ℝ) / r.E)
    (h' : r'.R y a b ≤ (r'.Lz : ℝ) / r'.q) : r.R y a b ≤ (r.Lz : ℝ) / r.q := by
  simp only [roundOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hq⟩, hq'⟩, hc⟩, hE⟩, hH1⟩, hH2⟩, -⟩, hS⟩ := h
  have hqR : (0 : ℝ) < r.q := by exact_mod_cast hq
  have hqR' : (0 : ℝ) < r'.q := by exact_mod_cast hq'
  have hER : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hS' := (Int.cast_le (R := ℝ)).mpr hS
  push_cast at hS'
  set SA := ((absSum (diffL r'.q r.A (c * r.q) r'.A) : ℤ) : ℝ)
  set SB1 := ((absSum (diffL r'.q r.B1 (c * r.q) r'.B1) : ℤ) : ℝ)
  set SB2 := ((absSum (diffL r'.q r.B2 (c * r.q) r'.B2) : ℤ) : ℝ)
  set SW := ((absSum (diffL r'.q r.W (c * r.q) r'.W) : ℤ) : ℝ)
  have eA := abs_ev1_le y hy (diffL r'.q r.A (c * r.q) r'.A)
  have eB1 := abs_ev1_le y hy (diffL r'.q r.B1 (c * r.q) r'.B1)
  have eB2 := abs_ev1_le y hy (diffL r'.q r.B2 (c * r.q) r'.B2)
  have eW := abs_ev1_le y hy (diffL r'.q r.W (c * r.q) r'.W)
  rw [ev1_diffL] at eA eB1 eB2 eW
  have ha1' : a * r.E ≤ r.H1 := by rwa [le_div_iff₀ hER] at ha1
  have hb1' : b * r.E ≤ r.H2 := by rwa [le_div_iff₀ hER] at hb1
  -- the difference `q q' (R − R')`, bounded term by term
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have key : (r'.q : ℝ) * (r.q * r.R y a b) - c * r.q * (r'.q * r'.R y a b) ≤
      SA + SB1 * a + SB2 * b + SW * (a * b) := by
    have e1 : (r.q : ℝ) * r.R y a b =
        ev1 r.A y + ev1 r.B1 y * a + ev1 r.B2 y * b + ev1 r.W y * a * b := by
      simp only [R]; field_simp
    have e2 : (r'.q : ℝ) * r'.R y a b =
        ev1 r'.A y + ev1 r'.B1 y * a + ev1 r'.B2 y * b + ev1 r'.W y * a * b := by
      simp only [R]; field_simp
    rw [e1, e2]; push_cast at eA eB1 eB2 eW
    have t1 := (abs_le.mp eA).2
    have t2 := mul_le_mul_of_nonneg_right (abs_le.mp eB1).2 ha0
    have t3 := mul_le_mul_of_nonneg_right (abs_le.mp eB2).2 hb0
    have t4 := mul_le_mul_of_nonneg_right (abs_le.mp eW).2 (mul_nonneg ha0 hb0)
    linarith
  have hSB1 : 0 ≤ SB1 := le_trans (abs_nonneg _) eB1
  have hSB2 : 0 ≤ SB2 := le_trans (abs_nonneg _) eB2
  have hSW : 0 ≤ SW := le_trans (abs_nonneg _) eW
  have u1 : SB1 * a * (r.E : ℝ) ^ 2 ≤ r.H1 * r.E * SB1 := by
    calc SB1 * a * (r.E : ℝ) ^ 2 = (SB1 * r.E) * (a * r.E) := by ring
      _ ≤ (SB1 * r.E) * r.H1 := mul_le_mul_of_nonneg_left ha1' (by positivity)
      _ = _ := by ring
  have u2 : SB2 * b * (r.E : ℝ) ^ 2 ≤ r.H2 * r.E * SB2 := by
    calc SB2 * b * (r.E : ℝ) ^ 2 = (SB2 * r.E) * (b * r.E) := by ring
      _ ≤ (SB2 * r.E) * r.H2 := mul_le_mul_of_nonneg_left hb1' (by positivity)
      _ = _ := by ring
  have u3 : SW * (a * b) * (r.E : ℝ) ^ 2 ≤ r.H1 * r.H2 * SW := by
    have hab := mul_le_mul ha1' hb1' (by positivity) (by exact_mod_cast hH1)
    calc SW * (a * b) * (r.E : ℝ) ^ 2 = SW * ((a * r.E) * (b * r.E)) := by ring
      _ ≤ SW * (r.H1 * r.H2) := mul_le_mul_of_nonneg_left hab hSW
      _ = _ := by ring
  have bnd : (SA + SB1 * a + SB2 * b + SW * (a * b)) * (r.E : ℝ) ^ 2 ≤
      (r'.q * r.Lz - c * r.q * r'.Lz) * (r.E : ℝ) ^ 2 := by
    have : (SA + SB1 * a + SB2 * b + SW * (a * b)) * (r.E : ℝ) ^ 2 =
        (r.E : ℝ) ^ 2 * SA + SB1 * a * (r.E : ℝ) ^ 2 + SB2 * b * (r.E : ℝ) ^ 2 +
          SW * (a * b) * (r.E : ℝ) ^ 2 := by ring
    rw [this]; linarith
  have bnd' := le_of_mul_le_mul_right bnd (by positivity)
  have hR' : r'.q * r'.R y a b ≤ r'.Lz := by rwa [le_div_iff₀ hqR', mul_comm] at h'
  have hR'' := mul_le_mul_of_nonneg_left hR' (mul_pos hcR hqR).le
  have h3 : (r'.q : ℝ) * (r.q * r.R y a b) ≤ r'.q * r.Lz := by linarith
  rw [le_div_iff₀ hqR, mul_comm]
  exact le_of_mul_le_mul_left h3 hqR'

/-- **Charts through a rounded row.** -/
theorem pairChartsUVK_of_round (r r' : UVRow) (c : ℤ) (h : roundOK r r' c = true)
    (h' : Charts.PairChartsUVK ((r'.H1 : ℝ) / r'.E) ((r'.H2 : ℝ) / r'.E) ((r'.C : ℝ) / r'.E)
      ((r'.W1 : ℝ) / r'.E) ((r'.W2 : ℝ) / r'.E) ((r'.K : ℝ) / (r'.E : ℝ) ^ 2)
      ((r'.Lz : ℝ) / r'.q) r'.R) :
    Charts.PairChartsUVK ((r.H1 : ℝ) / r.E) ((r.H2 : ℝ) / r.E) ((r.C : ℝ) / r.E)
      ((r.W1 : ℝ) / r.E) ((r.W2 : ℝ) / r.E) ((r.K : ℝ) / (r.E : ℝ) ^ 2) ((r.Lz : ℝ) / r.q)
      r.R := by
  have h0 := h
  simp only [roundOK, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eE, eH1⟩, eH2⟩, eC⟩, eW1⟩, eW2⟩, eK⟩, -⟩, -⟩, -⟩, hE⟩, hH1⟩, hH2⟩, hK⟩, -⟩ := h0
  rw [← eE, ← eH1, ← eH2, ← eC, ← eW1, ← eW2, ← eK] at h'
  have hER : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hk1 : (r.K : ℝ) / (r.E : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hK
  have hh1 : (0 : ℝ) ≤ (r.H1 : ℝ) / r.E := div_nonneg (by exact_mod_cast hH1) hER.le
  have hh2 : (0 : ℝ) ≤ (r.H2 : ℝ) / r.E := div_nonneg (by exact_mod_cast hH2) hER.le
  obtain ⟨hV, hF⟩ := h'
  refine ⟨fun a b ha hb y hy0 hy1 hyk => ?_, fun a b ha0 ha1 hb0 hb1 hc0 hk => ?_⟩
  · have hab : (0 ≤ a ∧ a ≤ (r.H1 : ℝ) / r.E) ∧ (0 ≤ b ∧ b ≤ (r.H2 : ℝ) / r.E) := by
      constructor
      · rcases ha with rfl | rfl <;> constructor <;> linarith
      · rcases hb with rfl | rfl <;> constructor <;> linarith
    exact R_le_of_round r r' c h y a b (abs_le.mpr ⟨hy0, by linarith⟩) hab.1.1 hab.1.2 hab.2.1
      hab.2.2 (hV a b ha hb y hy0 hy1 hyk)
  · exact R_le_of_round r r' c h _ a b (abs_le.mpr ⟨hc0, by linarith⟩) ha0 ha1 hb0 hb1
      (hF a b ha0 ha1 hb0 hb1 hc0 hk)

end UVRow

end D4Packing.MarkedBridge.UVK
