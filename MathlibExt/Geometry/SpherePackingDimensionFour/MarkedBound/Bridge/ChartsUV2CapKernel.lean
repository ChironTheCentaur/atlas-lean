/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUV2Cap
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel

@[expose] public section

set_option autoImplicit false

/-!
# Kernel checks for the pair charts under two caps

`PairChartsUV2K` (`ChartsUV2Cap.lean`) asks for a pair row to be at most `L` at the four corners of
the mark box (every cosine up to `min (cap₁, cap₂, κ)`) and on two cap faces: the marks where
`cap₁ ≤ cap₂` and `cap₁ ≤ κ` with the cosine at `cap₁`, and the same with the caps exchanged. This
file decides them by the Bernstein test `chk2`, with the row in integers as in
`ChartsUVKernel.lean` (`UVK.UVRow`, whose cap `C, W₁, W₂` is the first cap and `K` the ceiling)
and the second cap `C', W₁', W₂'` over the same denominator `E`.

A cap face (`Face`) is a cap `Cc / E + V₁ / E · a + V₂ / E · b` (`V₁ ≥ 0`, `V₂ > 0`) on the marks
of the box that meet some linear rows `P (a E) + Q (b E) ≤ Rr`. It is cut along the cosine into
strips `Y = E² cap ∈ [α₀, α₀ + α₁]` that follow each other from `Cc E` to `max (Cc E) Y₁`, `Y₁` kept
by a row of the face along the cap (`cap ≤ κ`, or `cap₁ ≤ cap₂` when the two caps are parallel). On
the face `b` is fixed by `a` and `Y`, and over a strip the first mark runs from a lower to an upper
end (`Strip2`): `0` or `h₁`, or the line of a row of the face or of the box in
`b`. Any choice is sound (the face's marks lie between any lower and any upper end); a strip with
`empty` set has its lower end above its upper end over the whole strip, so it holds no mark of the
face. With the cosine affine in one chart variable, the chart has degree `≤ 2` in the other, which
keeps the kernel's work near that of a corner.

`pairChartsUV2K_of` gives `PairChartsUV2K` from `UV2Row.ok`, one decidable test, which
`ok_of_pieces` splits into one declaration per sign test; `pairChartsUV2K_of_round` passes the
charts of a rounded row (`UVRow.roundOK`) to the row as given.
-/

namespace D4Packing.MarkedBridge.UV2K

open D4Packing.Scalar D4Packing.MarkedBridge.UVK D4Packing.MarkedBridge.UVK.UVRow

/-- An integer row is bilinear in its marks. -/
theorem R_bilP (r : UVRow) : BilP r.R :=
  ⟨fun y => ev1 r.A y / r.q, fun y => ev1 r.B1 y / r.q, fun y => ev1 r.B2 y / r.q,
    fun y => ev1 r.W y / r.q, fun y a b => by simp only [UVRow.R]; ring⟩

/-! ## Cap faces -/

/-- A cap face: the cap `Cc / E + V₁ / E · a + V₂ / E · b` on the marks meeting the rows
`P (a E) + Q (b E) ≤ Rr` (a row is `(P, Q, Rr)`). -/
structure Face where
  Cc : ℤ
  V1 : ℤ
  V2 : ℤ
  rows : List (ℤ × ℤ × ℤ)

/-- A strip of a face: the cosine `Y = E² cap ∈ [α₀, α₀ + α₁]`; the first mark from `lo` (`none`:
`0`) to `hi` (`none`: `h₁`), each `some` a row of the face or of the box in `b`; `empty`: no mark
of the face is in the strip. The strip's chart is cut into `n` equal pieces along the first mark,
each tested at depth `f` (a corner piece uses `α₀`, `α₁` and `f` only). -/
structure Strip2 where
  α0 : ℤ
  α1 : ℤ
  lo : Option (ℤ × ℤ × ℤ)
  hi : Option (ℤ × ℤ × ℤ)
  empty : Bool
  f : ℕ
  n : ℕ

variable (r : UVRow) (F : Face)

/-- The value of the face's cap. -/
noncomputable def capF (a b : ℝ) : ℝ := F.Cc / r.E + F.V1 / r.E * a + F.V2 / r.E * b

theorem capF_mul (hE : 0 < r.E) (a b : ℝ) :
    capF r F a b * (r.E : ℝ) ^ 2 = F.Cc * r.E + F.V1 * (a * r.E) + F.V2 * (b * r.E) := by
  have : (r.E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  simp only [capF]; field_simp

/-- A row `(P, Q, Rr)` holds at the marks `(a, b)`. -/
def RowOK (ρ : ℤ × ℤ × ℤ) (a b : ℝ) : Prop :=
  (ρ.1 : ℝ) * (a * r.E) + ρ.2.1 * (b * r.E) ≤ ρ.2.2

/-- The rows of the face and the two rows `−(b E) ≤ 0`, `b E ≤ H₂` of the box. -/
def rowsB : List (ℤ × ℤ × ℤ) := (0, -1, 0) :: (0, 1, r.H2) :: F.rows

namespace Strip2

variable (st : Strip2)

/-- The strip's interval as a strip of `ChartsUVKernel.lean` (for `tiles`, `sOf`). -/
def toStrip : Strip := ⟨st.α0, st.α1, 0, st.f⟩

/-- The slopes in `s` of `ql (a E)` at the lower end and of `qu (a E)` at the upper end. -/
def nl1 : ℤ := match st.lo with | none => 0 | some ρ => ρ.2.1 * st.α1
def nu1 : ℤ := match st.hi with | none => 0 | some ρ => -(ρ.2.1 * st.α1)

end Strip2

/-! On the face `V₂ (b E) = Y − Cc E − V₁ (a E)`, so a row `(P, Q, Rr)` reads
`(P V₂ − Q V₁) (a E) ≤ Rr V₂ − Q (Y − Cc E)`: a lower end of `a E` where `P V₂ − Q V₁ < 0`, an
upper end where it is `> 0`. -/

namespace Face

variable (st : Strip2)

/-- The denominators of the lower and upper ends. -/
def ql : ℤ := match st.lo with | none => 1 | some ρ => -(ρ.1 * F.V2 - ρ.2.1 * F.V1)
def qu : ℤ := match st.hi with | none => 1 | some ρ => ρ.1 * F.V2 - ρ.2.1 * F.V1

/-- `ql · (a E)` at the lower end is `nl₀ + nl₁ s`, `qu · (a E)` at the upper end `nu₀ + nu₁ s`
(`Y = α₀ + s α₁`). -/
def nl0 (E : ℤ) : ℤ := match st.lo with
  | none => 0 | some ρ => ρ.2.1 * (st.α0 - F.Cc * E) - ρ.2.2 * F.V2
def nu0 (E H1 : ℤ) : ℤ := match st.hi with
  | none => H1 | some ρ => ρ.2.2 * F.V2 - ρ.2.1 * (st.α0 - F.Cc * E)

/-- `ql qu (a E)` at the two ends: `Lc₀ + Lc₁ s` and `Uc₀ + Uc₁ s`. -/
def Lc0 (E : ℤ) : ℤ := F.nl0 st E * F.qu st
def Lc1 : ℤ := st.nl1 * F.qu st
def Uc0 (E H1 : ℤ) : ℤ := F.nu0 st E H1 * F.ql st
def Uc1 : ℤ := st.nu1 * F.ql st

end Face

/-- An end of a strip is `none` or a row of the face or of the box in `b`. -/
def memOK : Option (ℤ × ℤ × ℤ) → Bool
  | none => true
  | some ρ => decide (ρ ∈ rowsB r F)

/-- The chart of piece `k` of `n` of a strip: `Y = E² y = α₀ + s α₁`, `ql qu (a E)` from the lower
to the upper end along `(k + t) / n`, and `b` from the cap. The cosine is affine in `s` alone, so
the chart has degree `≤ 2` in `t`. -/
def facePoly (st : Strip2) (n k : ℤ) : List (List ℤ) :=
  r.chartPoly
    [[n * F.Lc0 st r.E + k * (F.Uc0 st r.E r.H1 - F.Lc0 st r.E), F.Uc0 st r.E r.H1 - F.Lc0 st r.E],
      [n * F.Lc1 st + k * (F.Uc1 st - F.Lc1 st), F.Uc1 st - F.Lc1 st]]
    (n * (r.E * F.ql st * F.qu st))
    [[n * ((st.α0 - F.Cc * r.E) * F.ql st * F.qu st - F.V1 * F.Lc0 st r.E) +
          k * -(F.V1 * (F.Uc0 st r.E r.H1 - F.Lc0 st r.E)),
        -(F.V1 * (F.Uc0 st r.E r.H1 - F.Lc0 st r.E))],
      [n * (st.α1 * F.ql st * F.qu st - F.V1 * F.Lc1 st) + k * -(F.V1 * (F.Uc1 st - F.Lc1 st)),
        -(F.V1 * (F.Uc1 st - F.Lc1 st))]]
    (n * (r.E * F.V2 * F.ql st * F.qu st)) [[st.α0], [st.α1]] (r.E ^ 2)

/-- The sign tests of a strip's `n` pieces. -/
def stripChk (st : Strip2) : Bool :=
  decide (0 < st.n) && (List.range st.n).all (fun k => chk2 st.f true (facePoly r F st st.n k))

/-- The test of one strip. -/
def stripOK (st : Strip2) : Bool :=
  decide (0 ≤ st.α1) && decide (0 < F.ql st) && decide (0 < F.qu st) && memOK r F st.lo &&
    memOK r F st.hi &&
    (if st.empty then decide (F.Uc0 st r.E r.H1 < F.Lc0 st r.E) &&
        decide (F.Uc0 st r.E r.H1 + F.Uc1 st < F.Lc0 st r.E + F.Lc1 st)
      else stripChk r F st)

/-- **The marks of the face in a strip lie between its ends.** -/
theorem strip_ends (hE : 0 < r.E) (hV2 : 0 < F.V2) (st : Strip2) (hql : 0 < F.ql st)
    (hqu : 0 < F.qu st) (hlo : memOK r F st.lo = true) (hhi : memOK r F st.hi = true)
    (a b s : ℝ) (hs : (st.α0 : ℝ) + s * st.α1 = F.Cc * r.E + F.V1 * (a * r.E) + F.V2 * (b * r.E))
    (ha0 : 0 ≤ a) (ha1 : a * r.E ≤ r.H1) (hrows : ∀ ρ ∈ rowsB r F, RowOK r ρ a b) :
    (F.Lc0 st r.E : ℝ) + F.Lc1 st * s ≤ a * r.E * F.ql st * F.qu st ∧
      a * r.E * F.ql st * F.qu st ≤ (F.Uc0 st r.E r.H1 : ℝ) + F.Uc1 st * s := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hV2' : (0 : ℝ) < F.V2 := by exact_mod_cast hV2
  have hql' : (0 : ℝ) < F.ql st := by exact_mod_cast hql
  have hqu' : (0 : ℝ) < F.qu st := by exact_mod_cast hqu
  constructor
  · have hl : (F.nl0 st r.E : ℝ) + st.nl1 * s ≤ a * r.E * F.ql st := by
      unfold Face.nl0 Strip2.nl1 Face.ql
      cases hlo' : st.lo with
      | none =>
        simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, mul_one]
        exact mul_nonneg ha0 hE'.le
      | some ρ =>
        rw [hlo'] at hlo
        have hρ := hrows ρ (by simpa [memOK] using hlo)
        unfold RowOK at hρ
        push_cast
        have key : a * r.E * -((ρ.1 : ℝ) * F.V2 - ρ.2.1 * F.V1) -
            ((ρ.2.1 : ℝ) * (st.α0 - F.Cc * r.E) - ρ.2.2 * F.V2 + ρ.2.1 * st.α1 * s) =
            F.V2 * (ρ.2.2 - (ρ.1 * (a * r.E) + ρ.2.1 * (b * r.E))) := by
          linear_combination (-(ρ.2.1 : ℝ)) * hs
        nlinarith [mul_nonneg hV2'.le (sub_nonneg.2 hρ)]
    unfold Face.Lc0 Face.Lc1; push_cast
    nlinarith
  · have hu : a * r.E * F.qu st ≤ (F.nu0 st r.E r.H1 : ℝ) + st.nu1 * s := by
      unfold Face.nu0 Strip2.nu1 Face.qu
      cases hhi' : st.hi with
      | none => simp only [Int.cast_one, mul_one, Int.cast_zero, zero_mul, add_zero]; exact ha1
      | some ρ =>
        rw [hhi'] at hhi
        have hρ := hrows ρ (by simpa [memOK] using hhi)
        unfold RowOK at hρ
        push_cast
        have key : ((ρ.2.2 : ℝ) * F.V2 - ρ.2.1 * (st.α0 - F.Cc * r.E) + -(ρ.2.1 * st.α1) * s) -
            a * r.E * ((ρ.1 : ℝ) * F.V2 - ρ.2.1 * F.V1) =
            F.V2 * (ρ.2.2 - (ρ.1 * (a * r.E) + ρ.2.1 * (b * r.E))) := by
          linear_combination (-(ρ.2.1 : ℝ)) * hs
        nlinarith [mul_nonneg hV2'.le (sub_nonneg.2 hρ)]
    unfold Face.Uc0 Face.Uc1; push_cast
    nlinarith

theorem face_strip_le (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E) (hV2 : 0 < F.V2)
    (st : Strip2) (h0 : 0 ≤ st.α1) (hql : 0 < F.ql st) (hqu : 0 < F.qu st)
    (hlo : memOK r F st.lo = true) (hhi : memOK r F st.hi = true)
    (hc : stripChk r F st = true) (a b : ℝ)
    (hv0 : (st.α0 : ℝ) ≤ capF r F a b * (r.E : ℝ) ^ 2)
    (hv1 : capF r F a b * (r.E : ℝ) ^ 2 ≤ st.α0 + st.α1) (ha0 : 0 ≤ a) (ha1 : a * r.E ≤ r.H1)
    (hrows : ∀ ρ ∈ rowsB r F, RowOK r ρ a b) :
    r.R (capF r F a b) a b ≤ r.Lz / r.q := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hV2' : (0 : ℝ) < F.V2 := by exact_mod_cast hV2
  have hql' : (0 : ℝ) < F.ql st := by exact_mod_cast hql
  have hqu' : (0 : ℝ) < F.qu st := by exact_mod_cast hqu
  simp only [stripChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hc
  obtain ⟨hn, hc⟩ := hc
  obtain ⟨hs0, hs1, hs⟩ := sOf_spec st.toStrip h0 (capF r F a b * (r.E : ℝ) ^ 2) hv0 hv1
  set s := sOf st.toStrip (capF r F a b * (r.E : ℝ) ^ 2)
  change (st.α0 : ℝ) + s * st.α1 = capF r F a b * (r.E : ℝ) ^ 2 at hs
  have hY := hs.trans (capF_mul r F hE a b)
  obtain ⟨hL, hU⟩ := strip_ends r F hE hV2 st hql hqu hlo hhi a b s hY ha0 ha1 hrows
  set X : ℝ := a * r.E * F.ql st * F.qu st with hX
  set Lv : ℝ := (F.Lc0 st r.E : ℝ) + F.Lc1 st * s with hLv
  set Δ : ℝ := ((F.Uc0 st r.E r.H1 : ℝ) + F.Uc1 st * s) - Lv with hΔ
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Lv + t * Δ = X := by
    by_cases hz : Δ = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩; linarith
    · have hp : 0 < Δ := lt_of_le_of_ne (by linarith) (Ne.symm hz)
      refine ⟨(X - Lv) / Δ, div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith), ?_⟩
      field_simp; ring
  -- the piece `k` of `t` and the variable `t'` in it
  have hn' : (0 : ℝ) < st.n := by exact_mod_cast hn
  set k : ℕ := min ⌊t * st.n⌋₊ (st.n - 1) with hk
  have hkn : k < st.n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn one_pos)
  have hk0 : (k : ℝ) ≤ t * st.n :=
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by positivity))
  have hk1 : t * st.n ≤ k + 1 := by
    rcases le_total ⌊t * st.n⌋₊ (st.n - 1) with h | h
    · rw [hk, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [hk, min_eq_right h]
      have : ((st.n - 1 : ℕ) : ℝ) + 1 = st.n := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; nlinarith
  set t' : ℝ := t * st.n - k with ht'
  have htt : (k : ℝ) + t' = st.n * t := by rw [ht']; ring
  have := r.chart_le hq hl _ (st.n * (r.E * F.ql st * F.qu st)) _
    (st.n * (r.E * F.V2 * F.ql st * F.qu st)) _ (r.E ^ 2) (by positivity) (by positivity)
    (by positivity) st.f true (hc k hkn) s t' hs0 hs1 (by rw [ht']; linarith)
    (by rw [ht']; linarith)
  have e1 : ev2 [[st.α0], [st.α1]] s t' / ((r.E ^ 2 : ℤ) : ℝ) = capF r F a b := by
    simp only [ev2, ev1, pv]; push_cast; field_simp; linear_combination hs
  rw [hΔ, hLv, hX] at ht
  have e2 : ev2 [[(st.n : ℤ) * F.Lc0 st r.E + (k : ℤ) * (F.Uc0 st r.E r.H1 - F.Lc0 st r.E),
        F.Uc0 st r.E r.H1 - F.Lc0 st r.E],
      [(st.n : ℤ) * F.Lc1 st + (k : ℤ) * (F.Uc1 st - F.Lc1 st), F.Uc1 st - F.Lc1 st]] s t' /
      ((((st.n : ℕ) : ℤ) * (r.E * F.ql st * F.qu st) : ℤ) : ℝ) = a := by
    simp only [ev2, ev1, pv]; push_cast
    rw [div_eq_iff (by positivity)]
    linear_combination (st.n : ℝ) * ht +
      (((F.Uc0 st r.E r.H1 : ℝ) + F.Uc1 st * s) - ((F.Lc0 st r.E : ℝ) + F.Lc1 st * s)) * htt
  have e3 : ev2 [[(st.n : ℤ) * ((st.α0 - F.Cc * r.E) * F.ql st * F.qu st - F.V1 * F.Lc0 st r.E) +
          (k : ℤ) * -(F.V1 * (F.Uc0 st r.E r.H1 - F.Lc0 st r.E)),
        -(F.V1 * (F.Uc0 st r.E r.H1 - F.Lc0 st r.E))],
      [(st.n : ℤ) * (st.α1 * F.ql st * F.qu st - F.V1 * F.Lc1 st) +
          (k : ℤ) * -(F.V1 * (F.Uc1 st - F.Lc1 st)),
        -(F.V1 * (F.Uc1 st - F.Lc1 st))]] s t' /
      ((((st.n : ℕ) : ℤ) * (r.E * F.V2 * F.ql st * F.qu st) : ℤ) : ℝ) = b := by
    simp only [ev2, ev1, pv]; push_cast
    rw [div_eq_iff (by positivity)]
    linear_combination (st.n : ℝ) * ((F.ql st : ℝ) * F.qu st * hY - (F.V1 : ℝ) * ht) +
      (-((F.V1 : ℝ) * ((F.Uc0 st r.E r.H1 : ℝ) - F.Lc0 st r.E)) +
        s * -((F.V1 : ℝ) * ((F.Uc1 st : ℝ) - F.Lc1 st))) * htt
  rwa [e1, e2, e3] at this

theorem face_strip_empty (hE : 0 < r.E) (hV2 : 0 < F.V2) (st : Strip2) (h0 : 0 ≤ st.α1)
    (hql : 0 < F.ql st) (hqu : 0 < F.qu st) (hlo : memOK r F st.lo = true)
    (hhi : memOK r F st.hi = true) (he0 : F.Uc0 st r.E r.H1 < F.Lc0 st r.E)
    (he1 : F.Uc0 st r.E r.H1 + F.Uc1 st < F.Lc0 st r.E + F.Lc1 st) (a b : ℝ)
    (hv0 : (st.α0 : ℝ) ≤ capF r F a b * (r.E : ℝ) ^ 2)
    (hv1 : capF r F a b * (r.E : ℝ) ^ 2 ≤ st.α0 + st.α1) (ha0 : 0 ≤ a) (ha1 : a * r.E ≤ r.H1)
    (hrows : ∀ ρ ∈ rowsB r F, RowOK r ρ a b) : False := by
  obtain ⟨hs0, hs1, hs⟩ := sOf_spec st.toStrip h0 (capF r F a b * (r.E : ℝ) ^ 2) hv0 hv1
  set s := sOf st.toStrip (capF r F a b * (r.E : ℝ) ^ 2)
  change (st.α0 : ℝ) + s * st.α1 = capF r F a b * (r.E : ℝ) ^ 2 at hs
  have hY := hs.trans (capF_mul r F hE a b)
  obtain ⟨hL, hU⟩ := strip_ends r F hE hV2 st hql hqu hlo hhi a b s hY ha0 ha1 hrows
  have he0' : (F.Uc0 st r.E r.H1 : ℝ) < F.Lc0 st r.E := by exact_mod_cast he0
  have he1' : (F.Uc0 st r.E r.H1 : ℝ) + F.Uc1 st < F.Lc0 st r.E + F.Lc1 st := by
    exact_mod_cast he1
  have d0 := sub_pos.2 he0'
  have d1 := sub_pos.2 he1'
  rcases le_total s (1 / 2) with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - s) d0.le, mul_nonneg hs0 d1.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1 / 2) d1.le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) d0.le]

/-- The range of the cosine on a face: an optional bottom and a top, each a row `(P, Q, Rr)` of the
face along the cap (`P V₂ = Q V₁`, so it reads `Q (Y − Cc E) ≤ Rr V₂`) and the bound it keeps. -/
abbrev YRange := Option ((ℤ × ℤ × ℤ) × ℤ) × ((ℤ × ℤ × ℤ) × ℤ)

/-- The bottom of the range: `Cc E`, or the bound a row with `Q < 0` keeps. -/
def ylo (rg : YRange) : ℤ := match rg.1 with | none => F.Cc * r.E | some bt => bt.2

/-- The bottom's row keeps `Y ≥ Y₀`. -/
def botOK (rg : YRange) : Bool := match rg.1 with
  | none => true
  | some bt => decide (bt.1 ∈ F.rows) && decide (bt.1.2.1 < 0) &&
      decide (bt.1.1 * F.V2 = bt.1.2.1 * F.V1) &&
      decide (bt.1.2.2 * F.V2 ≤ bt.1.2.1 * (bt.2 - F.Cc * r.E))

/-- The cheap part of a face's test: the signs of the cap, the range of the cosine (the top's row
has `Q > 0` and keeps `Y ≤ Y₁`), and strips that tile `Y ∈ [Y₀, Y₁]`, or none if `Y₁ < Y₀`. -/
def faceBase (rg : YRange) (strips : List Strip2) : Bool :=
  decide (0 ≤ F.V1) && decide (0 < F.V2) && botOK r F rg && decide (rg.2.1 ∈ F.rows) &&
    decide (0 < rg.2.1.2.1) && decide (rg.2.1.1 * F.V2 = rg.2.1.2.1 * F.V1) &&
    decide (rg.2.1.2.2 * F.V2 ≤ rg.2.1.2.1 * (rg.2.2 - F.Cc * r.E)) &&
    (decide (rg.2.2 < ylo r F rg) || tilesNE (ylo r F rg) (strips.map Strip2.toStrip) rg.2.2)

/-- The test of a face. -/
def faceOK (rg : YRange) (strips : List Strip2) : Bool :=
  faceBase r F rg strips && strips.all (stripOK r F)

/-- **A cap face from one decidable test.** -/
theorem face_of (hq : 0 < r.q) (hl : r.lenOK = true) (hE : 0 < r.E) (rg : YRange)
    (strips : List Strip2) (h : faceOK r F rg strips = true) (a b : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ r.H1 / r.E) (hb0 : 0 ≤ b) (hb1 : b ≤ r.H2 / r.E)
    (hrows : ∀ ρ ∈ F.rows, RowOK r ρ a b) :
    r.R (capF r F a b) a b ≤ r.Lz / r.q := by
  have hE' : (0 : ℝ) < r.E := by exact_mod_cast hE
  simp only [faceOK, faceBase, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hV1, hV2⟩, hbot⟩, hT⟩, hQ⟩, hPQ⟩, hR⟩, ht⟩, hs⟩ := h
  have hv1 : a * r.E ≤ r.H1 := by rwa [le_div_iff₀ hE'] at ha1
  have hb1' : b * r.E ≤ r.H2 := by rwa [le_div_iff₀ hE'] at hb1
  have hV1' : (0 : ℝ) ≤ F.V1 := by exact_mod_cast hV1
  have hV2' : (0 : ℝ) < F.V2 := by exact_mod_cast hV2
  have hY := capF_mul r F hE a b
  -- a row along the cap reads `Q (Y − Cc E) = V₂ (P (a E) + Q (b E))`
  have along : ∀ ρ : ℤ × ℤ × ℤ, ρ.1 * F.V2 = ρ.2.1 * F.V1 →
      (ρ.2.1 : ℝ) * (capF r F a b * (r.E : ℝ) ^ 2 - F.Cc * r.E) =
        F.V2 * (ρ.1 * (a * r.E) + ρ.2.1 * (b * r.E)) := by
    intro ρ hρ
    have hρ' : (ρ.1 : ℝ) * F.V2 = ρ.2.1 * F.V1 := by exact_mod_cast hρ
    rw [hY]; linear_combination (-(a * (r.E : ℝ))) * hρ'
  have hup : capF r F a b * (r.E : ℝ) ^ 2 ≤ rg.2.2 := by
    have hQ' : (0 : ℝ) < rg.2.1.2.1 := by exact_mod_cast hQ
    have hR' : (rg.2.1.2.2 : ℝ) * F.V2 ≤ rg.2.1.2.1 * (rg.2.2 - F.Cc * r.E) := by
      exact_mod_cast hR
    have hKr := hrows _ hT
    unfold RowOK at hKr
    have key := along rg.2.1 hPQ
    by_contra hc
    replace hc := not_le.mp hc
    nlinarith [mul_pos hQ' (sub_pos.2 hc), mul_le_mul_of_nonneg_left hKr hV2'.le]
  have hdown : ((ylo r F rg : ℤ) : ℝ) ≤ capF r F a b * (r.E : ℝ) ^ 2 := by
    unfold ylo
    unfold botOK at hbot
    cases hb : rg.1 with
    | none =>
      push_cast; rw [hY]; nlinarith [mul_nonneg hV1' (mul_nonneg ha0 hE'.le),
        mul_nonneg hV2'.le (mul_nonneg hb0 hE'.le)]
    | some bt =>
      rw [hb] at hbot
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbot
      obtain ⟨⟨⟨hB, hQ⟩, hPQ⟩, hR⟩ := hbot
      have hQ' : (bt.1.2.1 : ℝ) < 0 := by exact_mod_cast hQ
      have hR' : (bt.1.2.2 : ℝ) * F.V2 ≤ bt.1.2.1 * (bt.2 - F.Cc * r.E) := by exact_mod_cast hR
      have hKr := hrows _ hB
      unfold RowOK at hKr
      have key := along bt.1 hPQ
      by_contra hc
      replace hc := not_le.mp hc
      nlinarith [mul_pos (neg_pos.2 hQ') (sub_pos.2 hc), mul_le_mul_of_nonneg_left hKr hV2'.le]
  rcases ht with hemp | ht
  · have : ((rg.2.2 : ℤ) : ℝ) < ylo r F rg := by exact_mod_cast hemp
    exact absurd (hdown.trans hup) (not_le.mpr this)
  obtain ⟨st0, l, rfl⟩ : ∃ st0 l, strips = st0 :: l := by
    cases strips with
    | nil => simp [tilesNE] at ht
    | cons st0 l => exact ⟨st0, l, rfl⟩
  have ht' : tiles (ylo r F rg) (st0.toStrip :: l.map Strip2.toStrip) rg.2.2 = true := ht
  obtain ⟨st', hm, hw0, hw1⟩ := tiles_cover _ st0.toStrip _ _ ht' (capF r F a b * (r.E : ℝ) ^ 2)
    hdown hup
  obtain ⟨st, hst, rfl⟩ : ∃ st ∈ st0 :: l, st.toStrip = st' := by
    rcases List.mem_cons.1 hm with h | h
    · exact ⟨st0, List.mem_cons_self .., h.symm⟩
    · obtain ⟨st, hst, e⟩ := List.mem_map.1 h
      exact ⟨st, List.mem_cons_of_mem _ hst, e⟩
  have hrB : ∀ ρ ∈ rowsB r F, RowOK r ρ a b := by
    intro ρ hρ
    simp only [rowsB, List.mem_cons] at hρ
    rcases hρ with rfl | rfl | hρ
    · simp only [RowOK]; push_cast; nlinarith [mul_nonneg hb0 hE'.le]
    · simp only [RowOK]; push_cast; linarith
    · exact hrows ρ hρ
  have hso := hs st hst
  unfold stripOK at hso
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hso
  obtain ⟨⟨⟨⟨⟨h0, hql⟩, hqu⟩, hlo⟩, hhi⟩, hk⟩ := hso
  split_ifs at hk with hemp
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact (face_strip_empty r F hE hV2 st h0 hql hqu hlo hhi hk.1 hk.2 a b hw0 hw1 ha0 hv1
      hrB).elim
  · exact face_strip_le r F hq hl hE hV2 st h0 hql hqu hlo hhi hk a b hw0 hw1 ha0 hv1 hrB

/-! ## A row under two caps -/

/-- A pair row in integers (`UVK.UVRow`, its cap the first cap and `K` the ceiling) with a second
cap `C₂ / E + W₁₂ / E · a + W₂₂ / E · b`. -/
structure UV2Row where
  r : UVRow
  C2 : ℤ
  W12 : ℤ
  W22 : ℤ

namespace UV2Row

variable (u : UV2Row)

/-- The first cap face: `cap₁ ≤ cap₂` and `cap₁ ≤ κ`. -/
def face1 : Face :=
  ⟨u.r.C, u.r.W1, u.r.W2, [(u.r.W1 - u.W12, u.r.W2 - u.W22, (u.C2 - u.r.C) * u.r.E),
    (u.r.W1, u.r.W2, u.r.K - u.r.C * u.r.E)]⟩

/-- The second cap face: `cap₂ ≤ cap₁` and `cap₂ ≤ κ`. -/
def face2 : Face :=
  ⟨u.C2, u.W12, u.W22, [(u.W12 - u.r.W1, u.W22 - u.r.W2, (u.r.C - u.C2) * u.r.E),
    (u.W12, u.W22, u.r.K - u.C2 * u.r.E)]⟩

/-- The top of a corner's cosine range, `max (min (E² cap₁, E² cap₂, K)) (1 − E²)`. -/
def cornerY (α β : ℤ) : ℤ :=
  max (min (min (u.r.C * u.r.E + u.r.W1 * α + u.r.W2 * β) (u.C2 * u.r.E + u.W12 * α + u.W22 * β))
    u.r.K) (1 - u.r.E ^ 2)

/-- The test of a corner: pieces that tile `[−E², Y]`, each passing at its depth (the charts are
`UVRow.cornerPoly` of the row, which do not depend on the caps). -/
def cornerOK (α β : ℤ) (ps : List Strip) : Bool :=
  tilesNE (-u.r.E ^ 2) ps (u.cornerY α β) && ps.all (fun p => chk2 p.f true (u.r.cornerPoly α β p))

theorem corner_le (hq : 0 < u.r.q) (hl : u.r.lenOK = true) (hE : 0 < u.r.E) (α β : ℤ)
    (ps : List Strip) (hc : u.cornerOK α β ps = true) (a b : ℝ) (ha : a = α / u.r.E)
    (hb : b = β / u.r.E) (y : ℝ) (hy0 : -1 ≤ y) (hy1 : y ≤ capF u.r u.face1 a b)
    (hy2 : y ≤ capF u.r u.face2 a b) (hyk : y ≤ u.r.K / (u.r.E : ℝ) ^ 2) :
    u.r.R y a b ≤ u.r.Lz / u.r.q := by
  have hE' : (0 : ℝ) < u.r.E := by exact_mod_cast hE
  have hE2 : (0 : ℝ) < (u.r.E : ℝ) ^ 2 := by positivity
  have hαE : a * u.r.E = α := by rw [ha, div_mul_cancel₀ _ hE'.ne']
  have hβE : b * u.r.E = β := by rw [hb, div_mul_cancel₀ _ hE'.ne']
  have h1 : y * (u.r.E : ℝ) ^ 2 ≤ u.r.C * u.r.E + u.r.W1 * α + u.r.W2 * β := by
    have := capF_mul u.r u.face1 hE a b
    have h3 := mul_le_mul_of_nonneg_right hy1 hE2.le
    simp only [face1] at this h3
    rw [hαE, hβE] at this
    linarith
  have h1' : y * (u.r.E : ℝ) ^ 2 ≤ u.C2 * u.r.E + u.W12 * α + u.W22 * β := by
    have := capF_mul u.r u.face2 hE a b
    have h3 := mul_le_mul_of_nonneg_right hy2 hE2.le
    simp only [face2] at this h3
    rw [hαE, hβE] at this
    linarith
  have h2 : y * (u.r.E : ℝ) ^ 2 ≤ u.r.K := by rwa [le_div_iff₀ hE2] at hyk
  have hYdef : ((u.cornerY α β : ℤ) : ℝ) =
      max (min (min ((u.r.C : ℝ) * u.r.E + u.r.W1 * α + u.r.W2 * β)
        ((u.C2 : ℝ) * u.r.E + u.W12 * α + u.W22 * β)) u.r.K) (1 - (u.r.E : ℝ) ^ 2) := by
    unfold cornerY; push_cast; rfl
  have hY1 : y * (u.r.E : ℝ) ^ 2 ≤ ((u.cornerY α β : ℤ) : ℝ) := by
    rw [hYdef]; exact le_max_of_le_left (le_min (le_min h1 h1') h2)
  simp only [cornerOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨ht, hs⟩ := hc
  obtain ⟨p0, l, rfl⟩ : ∃ p0 l, ps = p0 :: l := by
    cases ps with
    | nil => simp [tilesNE] at ht
    | cons p0 l => exact ⟨p0, l, rfl⟩
  have ht' : tiles (-u.r.E ^ 2) (p0 :: l) (u.cornerY α β) = true := ht
  obtain ⟨p, hm, hv0, hv1⟩ := tiles_cover l p0 _ _ ht' (y * (u.r.E : ℝ) ^ 2)
    (by push_cast; nlinarith) hY1
  have h0 : 0 ≤ p.α1 := tiles_nonneg l p0 _ _ ht' p hm
  obtain ⟨hs0, hs1, hsp⟩ := sOf_spec p h0 _ hv0 hv1
  have := u.r.chart_le hq hl [[α]] u.r.E [[β]] u.r.E [[p.α0], [p.α1]] (u.r.E ^ 2)
    hE hE (by positivity) p.f true (hs p hm) (sOf p (y * (u.r.E : ℝ) ^ 2)) 0 hs0 hs1 le_rfl
    zero_le_one
  have e1 : ev2 [[p.α0], [p.α1]] (sOf p (y * (u.r.E : ℝ) ^ 2)) 0 / ((u.r.E ^ 2 : ℤ) : ℝ) = y := by
    simp only [ev2, ev1, pv]; push_cast; field_simp; linear_combination hsp
  have e2 : ev2 [[α]] (sOf p (y * (u.r.E : ℝ) ^ 2)) 0 / (u.r.E : ℝ) = a := by
    simp [ev2, ev1, pv, ha]
  have e3 : ev2 [[β]] (sOf p (y * (u.r.E : ℝ) ^ 2)) 0 / (u.r.E : ℝ) = b := by
    simp [ev2, ev1, pv, hb]
  rwa [e1, e2, e3] at this

/-- The test of a row under two caps: its denominators and degrees, the four corners (cut into
cosine pieces `k00`, `k02`, `k10`, `k12`), and the strips of the two faces. -/
def ok (t1 t2 : YRange) (k00 k02 k10 k12 strips1 strips2 : List Strip2) : Bool :=
  decide (0 < u.r.q) && decide (0 < u.r.E) && u.r.lenOK && decide (0 ≤ u.r.H1) &&
    decide (0 ≤ u.r.H2) &&
    u.cornerOK 0 0 (k00.map Strip2.toStrip) && u.cornerOK 0 u.r.H2 (k02.map Strip2.toStrip) &&
    u.cornerOK u.r.H1 0 (k10.map Strip2.toStrip) &&
    u.cornerOK u.r.H1 u.r.H2 (k12.map Strip2.toStrip) &&
    faceOK u.r u.face1 t1 strips1 && faceOK u.r u.face2 t2 strips2

/-- **The pair charts under two caps, from one decidable test.** -/
theorem pairChartsUV2K_of (t1 t2 : YRange) (k00 k02 k10 k12 strips1 strips2 : List Strip2)
    (h : u.ok t1 t2 k00 k02 k10 k12 strips1 strips2 = true) :
    Charts.PairChartsUV2K ((u.r.H1 : ℝ) / u.r.E) ((u.r.H2 : ℝ) / u.r.E) ((u.r.C : ℝ) / u.r.E)
      ((u.r.W1 : ℝ) / u.r.E) ((u.r.W2 : ℝ) / u.r.E) ((u.C2 : ℝ) / u.r.E)
      ((u.W12 : ℝ) / u.r.E) ((u.W22 : ℝ) / u.r.E) ((u.r.K : ℝ) / (u.r.E : ℝ) ^ 2)
      ((u.r.Lz : ℝ) / u.r.q) u.r.R := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, c00⟩, c02⟩, c10⟩, c12⟩, hf1⟩, hf2⟩ := h
  have hE' : (0 : ℝ) < u.r.E := by exact_mod_cast hE
  have hE2 : (0 : ℝ) < (u.r.E : ℝ) ^ 2 := by positivity
  refine ⟨fun a b ha hb y hy0 hy1 hy2 hyk => ?_, fun a b ha0 ha1 hb0 hb1 _ h12 hk => ?_,
    fun a b ha0 ha1 hb0 hb1 _ h21 hk => ?_⟩
  · have z : (0 : ℝ) = ((0 : ℤ) : ℝ) / u.r.E := by simp
    have hy1' : y ≤ capF u.r u.face1 a b := hy1
    have hy2' : y ≤ capF u.r u.face2 a b := hy2
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact u.corner_le hq hl hE 0 0 _ c00 _ _ z z y hy0 hy1' hy2' hyk
    · exact u.corner_le hq hl hE 0 u.r.H2 _ c02 _ _ z rfl y hy0 hy1' hy2' hyk
    · exact u.corner_le hq hl hE u.r.H1 0 _ c10 _ _ rfl z y hy0 hy1' hy2' hyk
    · exact u.corner_le hq hl hE u.r.H1 u.r.H2 _ c12 _ _ rfl rfl y hy0 hy1' hy2' hyk
  · change u.r.R (capF u.r u.face1 a b) a b ≤ _
    refine face_of u.r u.face1 hq hl hE t1 strips1 hf1 a b ha0 ha1 hb0 hb1 fun ρ hρ => ?_
    have h12' : capF u.r u.face1 a b ≤ capF u.r u.face2 a b := h12
    have hk' : capF u.r u.face1 a b ≤ u.r.K / (u.r.E : ℝ) ^ 2 := hk
    have e1 := mul_le_mul_of_nonneg_right h12' hE2.le
    have e2 := mul_le_mul_of_nonneg_right hk' hE2.le
    rw [div_mul_cancel₀ _ hE2.ne'] at e2
    rw [capF_mul u.r u.face1 hE, capF_mul u.r u.face2 hE] at e1
    rw [capF_mul u.r u.face1 hE] at e2
    simp only [face1, face2] at e1 e2
    simp only [face1, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> simp only [RowOK] <;> push_cast <;> linarith
  · change u.r.R (capF u.r u.face2 a b) a b ≤ _
    refine face_of u.r u.face2 hq hl hE t2 strips2 hf2 a b ha0 ha1 hb0 hb1 fun ρ hρ => ?_
    have h21' : capF u.r u.face2 a b ≤ capF u.r u.face1 a b := h21
    have hk' : capF u.r u.face2 a b ≤ u.r.K / (u.r.E : ℝ) ^ 2 := hk
    have e1 := mul_le_mul_of_nonneg_right h21' hE2.le
    have e2 := mul_le_mul_of_nonneg_right hk' hE2.le
    rw [div_mul_cancel₀ _ hE2.ne'] at e2
    rw [capF_mul u.r u.face1 hE, capF_mul u.r u.face2 hE] at e1
    rw [capF_mul u.r u.face2 hE] at e2
    simp only [face1, face2] at e1 e2
    simp only [face2, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> simp only [RowOK] <;> push_cast <;> linarith

/-! ### The test in pieces

`ok` split into a cheap part (`okBase`: denominators, degrees, tilings and the strips' cheap
fields) and one sign test per corner piece and per strip, each its own declaration. -/

/-- The cheap fields of a strip (everything in `stripOK` but its Bernstein test). -/
def stripBase (F : Face) (st : Strip2) : Bool :=
  decide (0 ≤ st.α1) && decide (0 < F.ql st) && decide (0 < F.qu st) && memOK u.r F st.lo &&
    memOK u.r F st.hi &&
    (if st.empty then decide (F.Uc0 st u.r.E u.r.H1 < F.Lc0 st u.r.E) &&
        decide (F.Uc0 st u.r.E u.r.H1 + F.Uc1 st < F.Lc0 st u.r.E + F.Lc1 st)
      else true)

def okBase (t1 t2 : YRange) (k00 k02 k10 k12 strips1 strips2 : List Strip2) : Bool :=
  decide (0 < u.r.q) && decide (0 < u.r.E) && u.r.lenOK && decide (0 ≤ u.r.H1) &&
    decide (0 ≤ u.r.H2) &&
    tilesNE (-u.r.E ^ 2) (k00.map Strip2.toStrip) (u.cornerY 0 0) &&
    tilesNE (-u.r.E ^ 2) (k02.map Strip2.toStrip) (u.cornerY 0 u.r.H2) &&
    tilesNE (-u.r.E ^ 2) (k10.map Strip2.toStrip) (u.cornerY u.r.H1 0) &&
    tilesNE (-u.r.E ^ 2) (k12.map Strip2.toStrip) (u.cornerY u.r.H1 u.r.H2) &&
    faceBase u.r u.face1 t1 strips1 && faceBase u.r u.face2 t2 strips2 &&
    strips1.all (u.stripBase u.face1) && strips2.all (u.stripBase u.face2)

theorem stripOK_of (F : Face) (st : Strip2) (hb : u.stripBase F st = true)
    (hc : st.empty = false → stripChk u.r F st = true) :
    stripOK u.r F st = true := by
  unfold stripBase at hb
  unfold stripOK
  cases he : st.empty
  · simp only [he, Bool.false_eq_true, ite_false, Bool.and_true] at hb ⊢
    rw [hb, hc he]; rfl
  · simp only [he, ite_true] at hb ⊢
    exact hb

theorem ok_of_pieces (t1 t2 : YRange) (k00 k02 k10 k12 strips1 strips2 : List Strip2)
    (hb : u.okBase t1 t2 k00 k02 k10 k12 strips1 strips2 = true)
    (h00 : ∀ p ∈ k00, chk2 p.f true (u.r.cornerPoly 0 0 p.toStrip) = true)
    (h02 : ∀ p ∈ k02, chk2 p.f true (u.r.cornerPoly 0 u.r.H2 p.toStrip) = true)
    (h10 : ∀ p ∈ k10, chk2 p.f true (u.r.cornerPoly u.r.H1 0 p.toStrip) = true)
    (h12 : ∀ p ∈ k12, chk2 p.f true (u.r.cornerPoly u.r.H1 u.r.H2 p.toStrip) = true)
    (hs1 : ∀ st ∈ strips1, st.empty = false → stripChk u.r u.face1 st = true)
    (hs2 : ∀ st ∈ strips2, st.empty = false → stripChk u.r u.face2 st = true) :
    u.ok t1 t2 k00 k02 k10 k12 strips1 strips2 = true := by
  simp only [okBase, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, t00⟩, t02⟩, t10⟩, t12⟩, ts1⟩, ts2⟩, b1⟩, b2⟩ := hb
  have cor : ∀ (α β : ℤ) (k : List Strip2), tilesNE (-u.r.E ^ 2) (k.map Strip2.toStrip)
      (u.cornerY α β) = true → (∀ p ∈ k, chk2 p.f true (u.r.cornerPoly α β p.toStrip) = true) →
      u.cornerOK α β (k.map Strip2.toStrip) = true := by
    intro α β k ht hk
    simp only [cornerOK, Bool.and_eq_true, List.all_eq_true]
    refine ⟨ht, fun p hp => ?_⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact hk p' hp'
  have fac : ∀ (F : Face) (t : YRange) (l : List Strip2), faceBase u.r F t l = true →
      (∀ st ∈ l, u.stripBase F st = true) →
      (∀ st ∈ l, st.empty = false → stripChk u.r F st = true) →
      faceOK u.r F t l = true := by
    intro F t l ht hb' hc
    simp only [faceOK, Bool.and_eq_true, List.all_eq_true]
    exact ⟨ht, fun st hst => u.stripOK_of F st (hb' st hst) (hc st hst)⟩
  simp only [ok, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, cor _ _ _ t00 h00⟩, cor _ _ _ t02 h02⟩,
    cor _ _ _ t10 h10⟩, cor _ _ _ t12 h12⟩, fac _ _ _ ts1 b1 hs1⟩, fac _ _ _ ts2 b2 hs2⟩

end UV2Row

/-! ## Rounding the row

As in `ChartsUVKernel.lean`: a rounded row `r'` (same box, caps and ceiling, `κ ≤ 1`) with
`roundOK r r' c` bounds `R − c R'` by `L − c L'` on `[−1, 1] × [0, h₁] × [0, h₂]`, so the two-cap
charts of `r'` give those of `r`. -/

/-- **Two-cap charts through a rounded row.** -/
theorem pairChartsUV2K_of_round (r r' : UVRow) (C2 W12 W22 : ℤ) (c : ℤ)
    (h : UVRow.roundOK r r' c = true)
    (h' : Charts.PairChartsUV2K ((r'.H1 : ℝ) / r'.E) ((r'.H2 : ℝ) / r'.E) ((r'.C : ℝ) / r'.E)
      ((r'.W1 : ℝ) / r'.E) ((r'.W2 : ℝ) / r'.E) ((C2 : ℝ) / r'.E) ((W12 : ℝ) / r'.E)
      ((W22 : ℝ) / r'.E) ((r'.K : ℝ) / (r'.E : ℝ) ^ 2) ((r'.Lz : ℝ) / r'.q) r'.R) :
    Charts.PairChartsUV2K ((r.H1 : ℝ) / r.E) ((r.H2 : ℝ) / r.E) ((r.C : ℝ) / r.E)
      ((r.W1 : ℝ) / r.E) ((r.W2 : ℝ) / r.E) ((C2 : ℝ) / r.E) ((W12 : ℝ) / r.E)
      ((W22 : ℝ) / r.E) ((r.K : ℝ) / (r.E : ℝ) ^ 2) ((r.Lz : ℝ) / r.q) r.R := by
  have h0 := h
  simp only [UVRow.roundOK, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eE, eH1⟩, eH2⟩, eC⟩, eW1⟩, eW2⟩, eK⟩, -⟩, -⟩, -⟩, hE⟩, hH1⟩, hH2⟩, hK⟩,
    -⟩ := h0
  rw [← eE, ← eH1, ← eH2, ← eC, ← eW1, ← eW2, ← eK] at h'
  have hER : (0 : ℝ) < r.E := by exact_mod_cast hE
  have hk1 : (r.K : ℝ) / (r.E : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hK
  have hh1 : (0 : ℝ) ≤ (r.H1 : ℝ) / r.E := div_nonneg (by exact_mod_cast hH1) hER.le
  have hh2 : (0 : ℝ) ≤ (r.H2 : ℝ) / r.E := div_nonneg (by exact_mod_cast hH2) hER.le
  obtain ⟨hV, hF1, hF2⟩ := h'
  refine ⟨fun a b ha hb y hy0 hy1 hy2 hyk => ?_, fun a b ha0 ha1 hb0 hb1 hc0 h12 hk => ?_,
    fun a b ha0 ha1 hb0 hb1 hc0 h21 hk => ?_⟩
  · have hab : (0 ≤ a ∧ a ≤ (r.H1 : ℝ) / r.E) ∧ (0 ≤ b ∧ b ≤ (r.H2 : ℝ) / r.E) := by
      constructor
      · rcases ha with rfl | rfl <;> constructor <;> linarith
      · rcases hb with rfl | rfl <;> constructor <;> linarith
    exact UVRow.R_le_of_round r r' c h y a b (abs_le.mpr ⟨hy0, by linarith⟩) hab.1.1 hab.1.2
      hab.2.1 hab.2.2 (hV a b ha hb y hy0 hy1 hy2 hyk)
  · exact UVRow.R_le_of_round r r' c h _ a b (abs_le.mpr ⟨hc0, by linarith⟩) ha0 ha1 hb0 hb1
      (hF1 a b ha0 ha1 hb0 hb1 hc0 h12 hk)
  · exact UVRow.R_le_of_round r r' c h _ a b (abs_le.mpr ⟨hc0, by linarith⟩) ha0 ha1 hb0 hb1
      (hF2 a b ha0 ha1 hb0 hb1 hc0 h21 hk)


end D4Packing.MarkedBridge.UV2K
