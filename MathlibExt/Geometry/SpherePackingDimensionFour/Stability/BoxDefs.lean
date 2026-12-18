/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.GridTri

/-!
# Item (c) of Section D.5: the boxes (definitions)

The definitions of the grid test of the boxes of item (c): the order multipliers, the multipliers
of a box and its residual polynomials, the narrowing of the ranges of the defects, the finite test
`BoxGridCheck` on the grid of width `1/16000`, and the stored form `BoxRaw` of a box.

Ported from M. Jaswal's Lean package (doi:10.5281/zenodo.25255650, Apache-2.0),
`D4Packing/Bridge/BoxDefs.lean` (sha256 `881a88edae5bcfdf`): the definitions only, unchanged
except for the module system and `open Classical` dropped (every `if` here has a decidable
instance); the theorems about them are not needed here and are left out.
-/

@[expose] public section

namespace D4Packing.Bridge
open Polynomial Finset
noncomputable section

/-- `o_i = μ_i − μ_{i−1}`, with `μ_{−1} = μ_{11} = 0`, for the multipliers `μ_0, …, μ_10` on
`ε_{l+1} − ε_l ≥ 0`. -/
def ordO {R : Type*} [Ring R] (u : Fin 11 → R) (i : Fin 12) : R :=
  Fin.snoc (α := fun _ => R) u 0 i - Fin.cons (α := fun _ => R) 0 u i

/-- The multipliers of a box: `z_k` (`1 ≤ k ≤ K`) on `Σ_{i<j} Z_k ≥ −12`, `w_E` on `E − e > 0`,
`w_lo` on `Σ − Σ₀ ≥ 0`, `w_hi` on `Σ₁ − Σ ≥ 0`, and `μ_0, …, μ_10` on `ε_{l+1} − ε_l ≥ 0`. -/
structure BoxMult where
  K : ℕ
  z : ℕ → ℚ
  wE : ℚ
  wlo : ℚ
  whi : ℚ
  ord : Fin 11 → ℚ

/-- `Σ_k z_k Z_k` as a rational polynomial. -/
def zonP (K : ℕ) (z : ℕ → ℚ) : ℚ[X] :=
    ∑ k ∈ Finset.Icc 1 K, C (z k / ((k : ℚ) + 1)) * Chebyshev.U ℚ (k : ℤ)

/-- `r_𝖠(p) = 𝓗(p) − Σ_k z_k Z_k(p) + (w_hi − w_lo)(1 + p)` as a polynomial with rational
coefficients. -/
def polyA (m : BoxMult) : ℚ[X] := hP - zonP m.K m.z + C (m.whi - m.wlo) * (1 + X)

/-- `𝓗(x) − Σ_k z_k Z_k(x) − (w_E/4)(x − r)²` as a polynomial with rational coefficients; for
`r ∈ {−½, 0, ½}` it is at most `r_𝖡`. -/
def polyB (m : BoxMult) (r : ℚ) : ℚ[X] := hP - zonP m.K m.z - C (m.wE / 4) * (X - C r) ^ 2

/-- The lower value of `r_𝖡` on the cell `X`: the cells below `−1/4` use `r = −½`, those of
`[−1/4, 1/4)` use `r = 0`, the others `r = ½`. -/
def btLow (m : BoxMult) (M1 M2 M3 : ℚ) (X : ℤ) : ℤ :=
  if X < -4000 then cellLow (polyB m (-1 / 2)) M1 16000 X
  else if X < 4000 then cellLow (polyB m 0) M2 16000 X
  else cellLow (polyB m (1 / 2)) M3 16000 X

/-- A lower value of `o ε` on the cell `j` of `ε`: `⌊o (j + [o < 0])/16000 · 10⁹⌋`. -/
def ordFloor (o : ℚ) (j : ℤ) : ℤ :=
    ⌊o * (((j + (if o < 0 then 1 else 0) : ℤ) : ℚ) / 16000) * 10 ^ 9⌋

/-- The ranges `[lo_i, hi_i]` of the defects in a box (`Σ ∈ [Σ₀, Σ₁]`, `ε_10 ∈ [l, u]`) obtained by
the narrowing of item (c): start from `[0, 13/100]` (and `[l, u] ∩ [0, 13/100]` for `i = 10`);
`lo_i` may be replaced by `max{lo_i, lo_j}` for `j ≤ i` and by
`max{lo_i, (Σ₀ − Σ_{j>i} hi_j)/(i + 1)}`, and `hi_i` by `min{hi_i, hi_j}` for `j ≥ i` and by
`min{hi_i, (Σ₁ − Σ_{j<i} lo_j)/(12 − i)}`. -/
inductive Narrow (s0 s1 l u : ℚ) : (Fin 12 → ℚ) → (Fin 12 → ℚ) → Prop
  | base : Narrow s0 s1 l u (fun i => if i = 10 then max l 0 else 0)
      (fun i => if i = 10 then min u (13 / 100) else 13 / 100)
  | ordLo {lo hi : Fin 12 → ℚ} (i j : Fin 12) (hji : j ≤ i) (h : Narrow s0 s1 l u lo hi) :
      Narrow s0 s1 l u (Function.update lo i (max (lo i) (lo j))) hi
  | ordHi {lo hi : Fin 12 → ℚ} (i j : Fin 12) (hij : i ≤ j) (h : Narrow s0 s1 l u lo hi) :
      Narrow s0 s1 l u lo (Function.update hi i (min (hi i) (hi j)))
  | sumLo {lo hi : Fin 12 → ℚ} (i : Fin 12) (h : Narrow s0 s1 l u lo hi) :
      Narrow s0 s1 l u
        (Function.update lo i
            (max (lo i) ((s0 - ∑ j, if i < j then hi j else 0) / ((i : ℚ) + 1)))) hi
  | sumHi {lo hi : Fin 12 → ℚ} (i : Fin 12) (h : Narrow s0 s1 l u lo hi) :
      Narrow s0 s1 l u lo
        (Function.update hi i (min (hi i) ((s1 - ∑ j, if j < i then lo j else 0) / (12 - (i : ℚ)))))

/-- The grid test of a box (item (c) and Section D.6), with multipliers `m`, `Σ ∈ [s0, s1]`,
`ε_10 ∈ [l, u]`, gap `e`, cap `κ̄` for the cross inner products and bound `T`, on the grid of width
`1/16000`, where `ε` has the cells `0 ≤ j < 2080` (`ε ∈ [j/16000, (j + 1)/16000]`, so `p = ε − 1`
is in the cell `j − 16000`) grouped in bins `⌊j/8⌋` of width `1/2000`, and the cross inner products
have the cells `−⌈16000 κ̄⌉ ≤ X < 8141`: there are Chebyshev bounds for the second derivatives of
`r_𝖠` and of the three pieces of `r_𝖡`, and ranges `[lo_i, hi_i]` given by the narrowing with
`κ_a(hi_10) ≤ κ̄` (or `κ̄ ≥ c_*`), such that for all cells `j_0, …, j_11` in their ranges with
nondecreasing bins whose sum lies between `⌊2000 s0⌋ − 12` and `⌊2000 s1⌋`, and all cells `X_i, Y_i`
with `Y_i` compatible with `(j_i − 16000, X_i)`,
`T ≤ C₀ + Σ_i [lowA(j_i − 16000) + 2(11 − i)(lowB(X_i) + lowB(Y_i)) +`
`⌊o_i (j_i + [o_i < 0])/16000 · 10⁹⌋]/10⁹`, where `C₀ = −12 Σ_k z_k + w_E e + w_lo s0 − w_hi s1`. -/
def BoxGridCheck (m : BoxMult) (s0 s1 l u e cap T : ℚ) : Prop :=
  ∃ MA M1 M2 M3 : ℚ, ChebBound (polyA m) MA ∧ ChebBound (polyB m (-1 / 2)) M1 ∧
    ChebBound (polyB m 0) M2 ∧
    ChebBound (polyB m (1 / 2)) M3 ∧
  ∃ lo hi : Fin 12 → ℚ, Narrow s0 s1 l u lo hi ∧
    (87 / 100 ≤ cap ∨ (0 ≤ cap - 318 / 625 * (1 - hi 10) ∧
        (1 - (318 / 625) ^ 2) * hi 10 * (2 - hi 10) ≤ (cap - 318 / 625 * (1 - hi 10)) ^ 2)) ∧
    ∀ j X Y : Fin 12 → ℤ,
      (∀ i, 0 ≤ j i ∧ j i < 2080 ∧ ⌊lo i * 16000⌋ ≤ j i ∧ j i ≤ ⌊hi i * 16000⌋) →
      (∀ i i', i ≤ i' → j i / 8 ≤ j i' / 8) →
      ⌊s0 * 2000⌋ - 12 ≤ ∑ i, j i / 8 → ∑ i, j i / 8 ≤ ⌊s1 * 2000⌋ →
      (∀ i, -⌈cap * 16000⌉ ≤ X i ∧ X i < 8141 ∧ -⌈cap * 16000⌉ ≤ Y i ∧ Y i < 8141
        ∧ Compat 16000 (j i - 16000) (X i) (Y i)) →
      T ≤ -12 * ∑ k ∈ Finset.Icc 1 m.K, m.z k + m.wE * e + m.wlo * s0 - m.whi * s1
        + (∑ i : Fin 12, ((cellLow (polyA m) MA 16000 (j i - 16000) : ℚ)
            + 2 * (11 - ((i : ℕ) : ℚ)) *
                ((btLow m M1 M2 M3 (X i) : ℚ) + (btLow m M1 M2 M3 (Y i) : ℚ))
            + (ordFloor (ordO m.ord i) (j i) : ℚ))) / 10 ^ 9

/-- The data of a box as stored: the multipliers `z_k` (`1 ≤ k ≤ K`), `w_E`, `w_lo`, `w_hi`,
`μ_0, …, μ_10` as integer multiples of `10⁻⁹`, the gap `e = en/100` and the cap `κ̄ = capn/capd`. -/
structure BoxRaw where
  K : ℕ
  zn : ℕ → ℕ
  wEn : ℕ
  wlon : ℕ
  whin : ℕ
  ordn : Fin 11 → ℕ
  en : ℕ
  capn : ℕ
  capd : ℕ

/-- The multipliers of a stored box. -/
def BoxRaw.mult (r : BoxRaw) : BoxMult :=
  ⟨r.K, fun k => (r.zn k : ℚ) / 10 ^ 9, (r.wEn : ℚ) / 10 ^ 9, (r.wlon : ℚ) / 10 ^ 9,
      (r.whin : ℚ) / 10 ^ 9, fun l => (r.ordn l : ℚ) / 10 ^ 9⟩

/-- The gap of a stored box. -/
def BoxRaw.e (r : BoxRaw) : ℚ := (r.en : ℚ) / 100

/-- The cap of a stored box. -/
def BoxRaw.cap (r : BoxRaw) : ℚ := (r.capn : ℚ) / (r.capd : ℚ)

end

end D4Packing.Bridge
