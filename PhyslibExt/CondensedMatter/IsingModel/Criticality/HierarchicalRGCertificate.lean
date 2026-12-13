/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Exact 3D Renormalization-Group Exponent Certificates and Banach–Krawczyk Uniqueness

This module develops rigorous, self-contained, zero-axiom formal proofs and certified rational
exponent enclosures for exact 3D renormalization-group (RG) recursion models of the 3D Ising model
and 3D bond percolation, alongside a general 1D/2D Banach–Krawczyk fixed-point uniqueness framework:

1. **Certified elementary rational logarithm bounds (`Section A`):** proves
   `2 * (u + u^3/3 + u^5/5 + u^7/7) ≤ log((1 + u)/(1 - u))` and the matching upper remainder
   `+ 2 u^9 / (9 (1 - u^2))` for `u ∈ [0, 1)`, yielding
   `693147/1000000 ≤ log 2 ≤ 693148/1000000` via `2 = (4/3)^2 (9/8)`.
2. **General 1D and 2D Banach–Krawczyk contraction uniqueness (`Section B`):** proves that if a
   Krawczyk operator `K(p) = p - A (F(p) - p)` with invertible `2 × 2` preconditioner `A` is an
   `ℓ∞`-contraction on a closed box `B` with Lipschitz factor `q < 1`, then `F` has at most one
   fixed point in `B`.
3. **Exact 3D Diamond Hierarchical Lattice `D(2, 4)` (`d_H = 1 + log 4 / log 2 = 3`) and 3D
   Migdal–Kadanoff Ising RG (`Section C`):**
   * Exact recursion `rgDHL_Ising x = (2x / (1 + x^2))^4` (on `x = exp(-2β)`) and
     `rgMK_Ising y = 2 y^4 / (1 + y^8)`.
   * **Exact RG universality conjugacy:** `rgDHL_Ising (y^4) = (rgMK_Ising y)^4`, proving identical
     thermal eigenvalue `λ_t` and identical correlation-length exponent `ν = log 2 / log λ_t`,
     together with `β_c(DHL) = 4 β_c(MK)`.
   * Global uniqueness of `x* ∈ (0, 1)` and certified rational enclosures:
     `x* ∈ (593255/1000000, 593256/1000000)`, `β_c(DHL) ∈ [261064/1000000, 261066/1000000]`,
     `λ_t ∈ [191736/100000, 191738/100000]`, `ν_Ising ∈ [106480/100000, 106484/100000]`.
4. **Exact 3D Diamond Hierarchical Lattice `D(2, 4)` Bond Percolation RG (`Section D`):**
   * Exact crossing recursion `rgDHL_Perc p = 1 - (1 - p^2)^4`.
   * Global uniqueness of `p* ∈ (0, 1)` and certified rational enclosures:
     `p* ∈ (281837/1000000, 281838/1000000)`, `λ_p ∈ [175895/100000, 175897/100000]`,
     `ν_perc ∈ [122739/100000, 122743/100000]`.
5. **2-Coupling 3D Wilson–Fisher (`n = 1, d = 3`) RG, 2D Krawczyk Local Uniqueness, and 2-Loop
   `ε`-Expansion (`Section E`):**
   * Discrete `b = 2` rational 3D Wilson–Fisher RG map at exact non-Gaussian fixed point
     `(-1/10, 27/100)`: certified 2D Krawczyk contraction proving local uniqueness on
     `[-1/10 ± 1/200] × [27/100 ± 1/200]`, exact rational Jacobian `[[11/3, 10/9], [3/10, 1/2]]`,
     exact eigenvalues `λ_1 = (25 + √409)/12`, `λ_2 = (25 - √409)/12`, and certified
     `ν_WF_disc ∈ [52245/100000, 52246/100000]`.
   * Continuous 1-loop 3D Wilson–Fisher flow at exact equilibrium `(-1/7, 12/49)` with
     `y_t = (1 + √22)/3`, `y_ir = (1 - √22)/3`, and
     `ν_WF_cont ∈ [52720/100000, 52721/100000]`.
   * Exact 2-loop 3D Ising `ε`-expansion (`ε = 1`: `ν = 162/251`, `η = 217/5832`) and exact 3D
     hyperscaling identities (Rushbrooke, Widom, Josephson, Fisher).

## Scope note

All theorems in Sections C–D are exact unconditional theorems for the 3D diamond hierarchical
lattice `D(2, 4)` (`d_H = 3`) and 3D Migdal–Kadanoff RG recursions, and Section E gives exact
theorems for the 2-coupling Wilson–Fisher RG maps and 2-loop `ε`-expansion; they do not claim to
identify the critical exponents of the Euclidean cubic lattice `ℤ³`.
-/

@[expose] public section

open Set Filter Topology

namespace StatMech
namespace Ising
namespace Criticality
namespace RG

/-! ## A. Certified elementary rational logarithm bounds -/

section CertifiedLogBounds

private noncomputable def logPoly4 (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)

private lemma hasDerivAt_log_ratio {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < 1 - u := by linarith
  have hd1 : HasDerivAt (fun t => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have hd2 : HasDerivAt (fun t => 1 - t) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have hdiv : HasDerivAt (fun t => (1 + t) / (1 - t))
      ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
    hd1.div hd2 h2.ne'
  have hlog := hdiv.log (div_pos h1 h2).ne'
  have heq : ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) / ((1 + u) / (1 - u)) =
      2 / (1 - u ^ 2) := by
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [h1.ne', h2.ne', hsq]
    ring
  rwa [heq] at hlog

private lemma hasDerivAt_logPoly4 (u : ℝ) :
    HasDerivAt logPoly4 (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u := by
  unfold logPoly4
  have h1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (u ^ 2) u := by
    simpa [mul_div_assoc] using ((hasDerivAt_pow 3 u).div_const (3 : ℝ))
  have h5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (u ^ 4) u := by
    simpa [mul_div_assoc] using ((hasDerivAt_pow 5 u).div_const (5 : ℝ))
  have h7 : HasDerivAt (fun t : ℝ => t ^ 7 / 7) (u ^ 6) u := by
    simpa [mul_div_assoc] using ((hasDerivAt_pow 7 u).div_const (7 : ℝ))
  have hsum := ((h1.fun_add h3).fun_add h5).fun_add h7
  have hmul := hsum.const_mul (2 : ℝ)
  convert hmul using 1

/-- Lower rational Taylor bound on `log ((1 + u) / (1 - u))` for `u ∈ [0, 1)`. -/
theorem log_ratio_lower {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - logPoly4 t
  have hdiff : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt g (2 * t ^ 8 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : -1 < t := by linarith [ht.1]
    have h2 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hsub := (hasDerivAt_log_ratio h1 h2).fun_sub (hasDerivAt_logPoly4 t)
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, h2]
    have heq : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) = 2 * t ^ 8 / (1 - t ^ 2) := by
      field_simp [hsq]; ring
    rwa [heq] at hsub
  have hmono : MonotoneOn g (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hdiff t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hdiff t (Ioo_subset_Icc_self ht)).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu1]
      positivity
  have h0 : g 0 = 0 := by simp [g, logPoly4]
  have hge := hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  rw [h0] at hge
  dsimp only [g, logPoly4] at hge
  linarith

/-- Upper rational Taylor bound on `log ((1 + u) / (1 - u))` for `u ∈ [0, 1)`. -/
theorem log_ratio_upper {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) + 2 * u ^ 9 / (9 * (1 - u ^ 2)) := by
  have hdenu : 0 < 1 - u ^ 2 := by nlinarith
  let h : ℝ → ℝ := fun t =>
    logPoly4 t + 2 * t ^ 9 / (9 * (1 - u ^ 2)) - Real.log ((1 + t) / (1 - t))
  have hdiff : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt h (2 * t ^ 8 / (1 - u ^ 2) - 2 * t ^ 8 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : -1 < t := by linarith [ht.1]
    have h2 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hrem : HasDerivAt (fun s : ℝ => 2 * s ^ 9 / (9 * (1 - u ^ 2)))
        (2 * t ^ 8 / (1 - u ^ 2)) t := by
      have hp := ((hasDerivAt_pow 9 t).const_mul (2 : ℝ)).div_const (9 * (1 - u ^ 2))
      convert hp using 1
      field_simp [hdenu.ne']; ring
    have htot := ((hasDerivAt_logPoly4 t).fun_add hrem).fun_sub (hasDerivAt_log_ratio h1 h2)
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, h2]
    have heq : 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) + 2 * t ^ 8 / (1 - u ^ 2) - 2 / (1 - t ^ 2) =
        2 * t ^ 8 / (1 - u ^ 2) - 2 * t ^ 8 / (1 - t ^ 2) := by
      field_simp [hdenu.ne', hsq]; ring
    rwa [heq] at htot
  have hmono : MonotoneOn h (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hdiff t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hdiff t (Ioo_subset_Icc_self ht)).deriv]
      have hdent : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu1]
      have hle_den : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hdiv_le : 2 * t ^ 8 / (1 - t ^ 2) ≤ 2 * t ^ 8 / (1 - u ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hdenu hle_den
      linarith
  have h0 : h 0 = 0 := by simp [h, logPoly4]
  have hge := hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  rw [h0] at hge
  dsimp only [h, logPoly4] at hge
  linarith

/-- Certified rational two-sided bound on `Real.log y` for any `y ≥ 1` via
`u = (y - 1) / (y + 1) ∈ [0, 1)`. -/
theorem log_bounds_of_ge_one {y : ℝ} (hy : 1 ≤ y) :
    let u := (y - 1) / (y + 1)
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) ≤ Real.log y ∧
      Real.log y ≤
        2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) + 2 * u ^ 9 / (9 * (1 - u ^ 2)) := by
  intro u
  have hy1 : 0 < y + 1 := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hy1.le
  have hu1 : u < 1 := by
    rw [div_lt_one hy1]; linarith
  have hratio : (1 + u) / (1 - u) = y := by
    dsimp only [u]
    have hne : 1 - (y - 1) / (y + 1) ≠ 0 := by
      have : 1 - (y - 1) / (y + 1) = 2 / (y + 1) := by field_simp [hy1.ne']; ring
      rw [this]; positivity
    field_simp [hy1.ne', hne]; ring
  rw [← hratio]
  exact ⟨log_ratio_lower hu0 hu1, log_ratio_upper hu0 hu1⟩

/-- Certified 6-digit rational enclosure for `log 2`:
`693147 / 1000000 ≤ Real.log 2 ≤ 693148 / 1000000`. -/
theorem log_two_certified_bracket :
    (693147 : ℝ) / 1000000 ≤ Real.log 2 ∧ Real.log 2 ≤ (693148 : ℝ) / 1000000 := by
  have h43 := log_bounds_of_ge_one (y := (4 : ℝ) / 3) (by norm_num)
  have h98 := log_bounds_of_ge_one (y := (9 : ℝ) / 8) (by norm_num)
  have hlog2 : Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    have h2 : (2 : ℝ) = ((4 : ℝ) / 3) ^ 2 * (9 / 8) := by norm_num
    conv_lhs => rw [h2]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hlog2]
  norm_num at h43 h98
  constructor <;> linarith

end CertifiedLogBounds

/-! ## B. General 1D and 2D Banach–Krawczyk contraction uniqueness theorems -/

section BanachKrawczyk

/-- **1D Contraction Uniqueness:** a `q`-contraction (`q < 1`) on `S ⊆ ℝ` has at most one fixed
point in `S`. -/
theorem unique_fixedPoint_of_contraction_1d {S : Set ℝ} {K : ℝ → ℝ} {q : ℝ} (hq : q < 1)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |K x - K y| ≤ q * |x - y|)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hKx : K x = x) (hKy : K y = y) :
    x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hle := hlip x hx y hy
  rw [hKx, hKy] at hle
  nlinarith

/-- The `ℓ∞` norm on `ℝ × ℝ`. -/
def normInf2 (p : ℝ × ℝ) : ℝ := max |p.1| |p.2|

lemma normInf2_nonneg (p : ℝ × ℝ) : 0 ≤ normInf2 p :=
  le_trans (abs_nonneg _) (le_max_left _ _)

lemma normInf2_eq_zero_iff (p : ℝ × ℝ) : normInf2 p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    have h1 : |p.1| ≤ 0 := (le_max_left _ _).trans h.le
    have h2 : |p.2| ≤ 0 := (le_max_right _ _).trans h.le
    have hp1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have hp2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
    exact Prod.ext hp1 hp2
  · rintro rfl; simp [normInf2]

/-- **2D Krawczyk operator** `K(p) = p - A (F(p) - p)` associated to a map `F : ℝ × ℝ → ℝ × ℝ` and
an invertible `2 × 2` preconditioner `A = ((a₁₁, a₁₂), (a₂₁, a₂₂))`. -/
def krawczykOp2 (F : ℝ × ℝ → ℝ × ℝ) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - (a₁₁ * ((F p).1 - p.1) + a₁₂ * ((F p).2 - p.2)),
   p.2 - (a₂₁ * ((F p).1 - p.1) + a₂₂ * ((F p).2 - p.2)))

/-- Invertibility of the `2 × 2` preconditioner `A` makes fixed points of `K` coincide exactly with
fixed points of `F`. -/
theorem krawczykOp2_fixed_iff {F : ℝ × ℝ → ℝ × ℝ} {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) (p : ℝ × ℝ) :
    krawczykOp2 F a₁₁ a₁₂ a₂₁ a₂₂ p = p ↔ F p = p := by
  constructor
  · intro hK
    have h1 : a₁₁ * ((F p).1 - p.1) + a₁₂ * ((F p).2 - p.2) = 0 := by
      have := congrArg Prod.fst hK; dsimp [krawczykOp2] at this; linarith
    have h2 : a₂₁ * ((F p).1 - p.1) + a₂₂ * ((F p).2 - p.2) = 0 := by
      have := congrArg Prod.snd hK; dsimp [krawczykOp2] at this; linarith
    have hr : (a₁₁ * a₂₂ - a₁₂ * a₂₁) * ((F p).1 - p.1) = 0 := by
      calc (a₁₁ * a₂₂ - a₁₂ * a₂₁) * ((F p).1 - p.1)
          = a₂₂ * (a₁₁ * ((F p).1 - p.1) + a₁₂ * ((F p).2 - p.2)) -
            a₁₂ * (a₂₁ * ((F p).1 - p.1) + a₂₂ * ((F p).2 - p.2)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hg : (a₁₁ * a₂₂ - a₁₂ * a₂₁) * ((F p).2 - p.2) = 0 := by
      calc (a₁₁ * a₂₂ - a₁₂ * a₂₁) * ((F p).2 - p.2)
          = a₁₁ * (a₂₁ * ((F p).1 - p.1) + a₂₂ * ((F p).2 - p.2)) -
            a₂₁ * (a₁₁ * ((F p).1 - p.1) + a₁₂ * ((F p).2 - p.2)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hr0 : (F p).1 - p.1 = 0 := (mul_eq_zero.mp hr).resolve_left hdet
    have hg0 : (F p).2 - p.2 = 0 := (mul_eq_zero.mp hg).resolve_left hdet
    exact Prod.ext (sub_eq_zero.mp hr0) (sub_eq_zero.mp hg0)
  · intro hF
    rw [krawczykOp2, hF]
    ext <;> simp

/-- **2D Banach–Krawczyk Uniqueness Theorem:** if `K = krawczykOp2 F A` (with `det A ≠ 0`) is a
`q`-contraction in `ℓ∞` norm on a set `B ⊆ ℝ × ℝ` (`q < 1`), then `F` has at most one fixed point
in `B`. -/
theorem krawczyk_unique_fixedPoint_2d {B : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {a₁₁ a₁₂ a₂₁ a₂₂ q : ℝ} (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) (hq : q < 1)
    (hlip : ∀ x ∈ B, ∀ y ∈ B,
      normInf2 ((krawczykOp2 F a₁₁ a₁₂ a₂₁ a₂₂ x).1 - (krawczykOp2 F a₁₁ a₁₂ a₂₁ a₂₂ y).1,
                (krawczykOp2 F a₁₁ a₁₂ a₂₁ a₂₂ x).2 - (krawczykOp2 F a₁₁ a₁₂ a₂₁ a₂₂ y).2) ≤
        q * normInf2 (x.1 - y.1, x.2 - y.2))
    {x y : ℝ × ℝ} (hx : x ∈ B) (hy : y ∈ B) (hFx : F x = x) (hFy : F y = y) :
    x = y := by
  have hKx := (krawczykOp2_fixed_iff hdet x).mpr hFx
  have hKy := (krawczykOp2_fixed_iff hdet y).mpr hFy
  by_contra hne
  have hsub_ne : (x.1 - y.1, x.2 - y.2) ≠ (0, 0) := by
    intro h0
    apply hne
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    dsimp at h1 h2
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  have hpos : 0 < normInf2 (x.1 - y.1, x.2 - y.2) :=
    lt_of_le_of_ne (normInf2_nonneg _)
      (Ne.symm (mt (normInf2_eq_zero_iff _).mp hsub_ne))
  have hle := hlip x hx y hy
  rw [hKx, hKy] at hle
  nlinarith

/-- Segment Mean-Value Theorem criterion for a 2D `ℓ∞` contraction on a rectangular box `B`:
if along every straight segment in `B`, each component of `K` has directional derivative bounded in
absolute value by `q * normInf2 (x - y)`, then `K` is a `q`-contraction in `ℓ∞` norm on `B`. -/
theorem normInf2_contraction_of_segment_deriv {B : Set (ℝ × ℝ)} {K : ℝ × ℝ → ℝ × ℝ} {q : ℝ}
    (hseg1 : ∀ x ∈ B, ∀ y ∈ B,
      ∃ f' : ℝ → ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s => (K (y.1 + s * (x.1 - y.1), y.2 + s * (x.2 - y.2))).1) (f' t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ q * normInf2 (x.1 - y.1, x.2 - y.2)))
    (hseg2 : ∀ x ∈ B, ∀ y ∈ B,
      ∃ g' : ℝ → ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s => (K (y.1 + s * (x.1 - y.1), y.2 + s * (x.2 - y.2))).2) (g' t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, |g' t| ≤ q * normInf2 (x.1 - y.1, x.2 - y.2))) :
    ∀ x ∈ B, ∀ y ∈ B,
      normInf2 ((K x).1 - (K y).1, (K x).2 - (K y).2) ≤ q * normInf2 (x.1 - y.1, x.2 - y.2) := by
  have mvt_unit : ∀ (φ φ' : ℝ → ℝ) (C : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, |φ' t| ≤ C) →
      |φ 1 - φ 0| ≤ C := by
    intro φ φ' C hhd hbd
    have hcont : ContinuousOn φ (Icc 0 1) := fun t ht => (hhd t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Ioo 0 1) := fun t ht =>
      (hhd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope φ (by norm_num : (0 : ℝ) < 1) hcont hdiff
    have hcd : deriv φ c = φ' c := (hhd c (Ioo_subset_Icc_self hc)).deriv
    rw [hcd, sub_zero, div_one] at hderiv
    rw [← hderiv]
    exact hbd c (Ioo_subset_Icc_self hc)
  intro x hx y hy
  obtain ⟨f', hf'd, hf'b⟩ := hseg1 x hx y hy
  obtain ⟨g', hg'd, hg'b⟩ := hseg2 x hx y hy
  have h1 := mvt_unit _ f' (q * normInf2 (x.1 - y.1, x.2 - y.2)) hf'd hf'b
  have h2 := mvt_unit _ g' (q * normInf2 (x.1 - y.1, x.2 - y.2)) hg'd hg'b
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at h1 h2
  exact max_le h1 h2

end BanachKrawczyk

/-! ## C. Exact 3D Diamond Hierarchical Lattice `D(2, 4)` & 3D Migdal–Kadanoff Ising RG -/

section HierarchicalIsingRG

/-- Exact bond-decimation RG map for the ferromagnetic Ising model on the 3D diamond hierarchical
lattice `D(b = 2, s = 4)` (`d_H = 1 + log 4 / log 2 = 3`) in the low-temperature variable
`x = exp(-2β) ∈ [0, 1]`: `R_DHL(x) = (2x / (1 + x²))⁴`. -/
noncomputable def rgDHL_Ising (x : ℝ) : ℝ := (2 * x / (1 + x ^ 2)) ^ 4

/-- Exact 3D Migdal–Kadanoff (`b = 2, d = 3`) bond-moving + decimation RG map in `y = exp(-2β)`:
`R_MK(y) = 2 y⁴ / (1 + y⁸)`. -/
noncomputable def rgMK_Ising (y : ℝ) : ℝ := 2 * y ^ 4 / (1 + y ^ 8)

/-- **Exact RG universality conjugacy** between the 3D diamond hierarchical lattice `D(2, 4)` and
3D Migdal–Kadanoff (`b = 2, d = 3`) Ising RG maps under `h(y) = y⁴`:
`R_DHL(y⁴) = (R_MK(y))⁴` for every `y : ℝ`. -/
theorem rgDHL_MK_conjugacy (y : ℝ) :
    rgDHL_Ising (y ^ 4) = (rgMK_Ising y) ^ 4 := by
  unfold rgDHL_Ising rgMK_Ising
  ring

/-- Derivative of `rgDHL_Ising` at any `x : ℝ`. -/
theorem hasDerivAt_rgDHL_Ising (x : ℝ) :
    HasDerivAt rgDHL_Ising
      (4 * (2 * x / (1 + x ^ 2)) ^ 3 * (2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2)) x := by
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have hu : HasDerivAt (fun t : ℝ => 2 * t / (1 + t ^ 2))
      (2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
    have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hdenom : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    have hq := hnum.div hdenom hden
    convert hq using 1
    field_simp [hden]; ring
  exact hu.fun_pow 4

/-- Exact algebraic simplification of the thermal eigenvalue at any positive fixed point `x*`:
`R'_DHL(x*) = 4 (1 - (x*)²) / (1 + (x*)²)`. -/
theorem deriv_rgDHL_Ising_at_fixedPoint {x : ℝ} (hx : 0 < x) (hfix : rgDHL_Ising x = x) :
    deriv rgDHL_Ising x = 4 * (1 - x ^ 2) / (1 + x ^ 2) := by
  rw [(hasDerivAt_rgDHL_Ising x).deriv]
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have h4 : (2 * x / (1 + x ^ 2)) ^ 4 = x := hfix
  have h3 : (2 * x / (1 + x ^ 2)) ^ 3 * (2 * x / (1 + x ^ 2)) = x := by
    simpa [pow_succ] using h4
  calc
    4 * (2 * x / (1 + x ^ 2)) ^ 3 * (2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2)
        = 4 * ((2 * x / (1 + x ^ 2)) ^ 3 * (2 * x / (1 + x ^ 2))) *
            ((1 - x ^ 2) / (x * (1 + x ^ 2))) := by
          field_simp [hx.ne', hden]
    _ = 4 * x * ((1 - x ^ 2) / (x * (1 + x ^ 2))) := by rw [h3]
    _ = 4 * (1 - x ^ 2) / (1 + x ^ 2) := by field_simp [hx.ne', hden]

/-- **Global uniqueness and existence of the nontrivial 3D DHL Ising RG fixed point:**
there is a unique `x* ∈ (0, 1)` satisfying `rgDHL_Ising x* = x*`, and it lies in the tight
rational interval `(593255/1000000, 593256/1000000)`. -/
theorem rgDHL_Ising_existsUnique_fixedPoint :
    ∃! x : ℝ, x ∈ Ioo (0 : ℝ) 1 ∧ rgDHL_Ising x = x := by
  -- Use the ratio `q(x) = rgDHL_Ising x / x = 16 x^3 / (1 + x^2)^4`, which is strictly increasing
  -- on `(0, √(3/5)]` and strictly decreasing on `[√(3/5), 1]` down to `q(1) = 1`.
  let q : ℝ → ℝ := fun x => 16 * x ^ 3 / (1 + x ^ 2) ^ 4
  have hq_eq : ∀ {x : ℝ}, 0 < x → (rgDHL_Ising x = x ↔ q x = 1) := by
    intro x hx
    unfold rgDHL_Ising q
    have hden : 1 + x ^ 2 ≠ 0 := by positivity
    constructor
    · intro h
      have h1 : (2 * x / (1 + x ^ 2)) ^ 4 = 16 * x ^ 4 / (1 + x ^ 2) ^ 4 := by
        field_simp [hden]; ring
      rw [h1] at h
      have h2 : 16 * x ^ 4 = x * (1 + x ^ 2) ^ 4 := (div_eq_iff (pow_ne_zero 4 hden)).mp h
      rw [div_eq_one_iff_eq (pow_ne_zero 4 hden)]
      nlinarith
    · intro h
      have h2 : 16 * x ^ 3 = (1 + x ^ 2) ^ 4 := (div_eq_one_iff_eq (pow_ne_zero 4 hden)).mp h
      have h1 : (2 * x / (1 + x ^ 2)) ^ 4 = 16 * x ^ 4 / (1 + x ^ 2) ^ 4 := by
        field_simp [hden]; ring
      rw [h1, div_eq_iff (pow_ne_zero 4 hden)]
      nlinarith
  have hq_deriv : ∀ x : ℝ, HasDerivAt q (16 * x ^ 2 * (3 - 5 * x ^ 2) / (1 + x ^ 2) ^ 5) x := by
    intro x
    have hden : 1 + x ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun t : ℝ => 16 * t ^ 3) (48 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (16 : ℝ) using 1; ring
    have hdenom : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 4) (8 * x * (1 + x ^ 2) ^ 3) x := by
      have hi : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
      convert hi.pow 4 using 1; ring
    have hd := hnum.div hdenom (pow_ne_zero 4 hden)
    convert hd using 1
    field_simp [hden]; ring
  let x₀ : ℝ := Real.sqrt (3 / 5)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (by norm_num)
  have hx₀_sq : x₀ ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hx₀_lt1 : x₀ < 1 := by
    have : x₀ ^ 2 < 1 ^ 2 := by rw [hx₀_sq]; norm_num
    nlinarith [hx₀_pos]
  have hq_inc : StrictMonoOn q (Icc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) ?_ ?_
    · exact fun t _ => (hq_deriv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hq_deriv t).deriv]
      have h35 : 0 < 3 - 5 * t ^ 2 := by
        have : t ^ 2 < x₀ ^ 2 := sq_lt_sq' (by linarith [ht.1, hx₀_pos]) ht.2
        rw [hx₀_sq] at this; linarith
      have hden : 0 < (1 + t ^ 2) ^ 5 := by positivity
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht.1
      positivity
  have hq_dec : StrictAntiOn q (Icc x₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₀ 1) ?_ ?_
    · exact fun t _ => (hq_deriv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hq_deriv t).deriv]
      have h35 : 3 - 5 * t ^ 2 < 0 := by
        have : x₀ ^ 2 < t ^ 2 := sq_lt_sq' (by linarith [ht.1, hx₀_pos]) ht.1
        rw [hx₀_sq] at this; linarith
      have hden : 0 < (1 + t ^ 2) ^ 5 := by positivity
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos (lt_trans hx₀_pos ht.1)
      have hnum : 16 * t ^ 2 * (3 - 5 * t ^ 2) < 0 := by nlinarith
      exact div_neg_of_neg_of_pos hnum hden
  -- Existence in `(593255/1000000, 593256/1000000) ⊂ (0, x₀)` by IVT.
  have hlo_lt_x₀ : (593255 : ℝ) / 1000000 < x₀ := by
    have : ((593255 : ℝ) / 1000000) ^ 2 < x₀ ^ 2 := by rw [hx₀_sq]; norm_num
    nlinarith [hx₀_pos]
  have hhi_lt_x₀ : (593256 : ℝ) / 1000000 < x₀ := by
    have : ((593256 : ℝ) / 1000000) ^ 2 < x₀ ^ 2 := by rw [hx₀_sq]; norm_num
    nlinarith [hx₀_pos]
  have hq_lo : q ((593255 : ℝ) / 1000000) < 1 := by norm_num [q]
  have hq_hi : 1 < q ((593256 : ℝ) / 1000000) := by norm_num [q]
  have hcont : ContinuousOn q (Icc ((593255 : ℝ) / 1000000) ((593256 : ℝ) / 1000000)) :=
    fun t _ => (hq_deriv t).continuousAt.continuousWithinAt
  have hmem1 : (1 : ℝ) ∈ Icc (q ((593255 : ℝ) / 1000000)) (q ((593256 : ℝ) / 1000000)) :=
    ⟨hq_lo.le, hq_hi.le⟩
  obtain ⟨x, hxIcc, hqx⟩ := intermediate_value_Icc (by norm_num) hcont hmem1
  have hx_pos : 0 < x := by linarith [hxIcc.1]
  have hx_lt1 : x < 1 := by linarith [hxIcc.2]
  have hx_le_x₀ : x ≤ x₀ := le_trans hxIcc.2 hhi_lt_x₀.le
  refine ⟨x, ⟨⟨hx_pos, hx_lt1⟩, (hq_eq hx_pos).mpr hqx⟩, ?_⟩
  intro y ⟨⟨hy0, hy1⟩, hfixy⟩
  have hqy : q y = 1 := (hq_eq hy0).mp hfixy
  by_cases hyx₀ : y ≤ x₀
  · exact hq_inc.injOn ⟨hy0.le, hyx₀⟩ ⟨hx_pos.le, hx_le_x₀⟩ (hqy.trans hqx.symm)
  · push Not at hyx₀
    have hq1 : q 1 = 1 := by norm_num [q]
    have hgt : q 1 < q y := hq_dec ⟨hyx₀.le, hy1.le⟩ ⟨hx₀_lt1.le, le_rfl⟩ hy1
    linarith

/-- Certified rational enclosure of the unique nontrivial fixed point `x* ∈ (0, 1)` of the 3D
diamond hierarchical lattice `D(2, 4)` Ising RG map. -/
theorem rgDHL_Ising_fixedPoint_bracket {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hfix : rgDHL_Ising x = x) :
    (593255 : ℝ) / 1000000 < x ∧ x < (593256 : ℝ) / 1000000 := by
  obtain ⟨xstar, ⟨⟨_, _⟩, _⟩, huniq⟩ := rgDHL_Ising_existsUnique_fixedPoint
  have heq : x = xstar := huniq x ⟨⟨hx0, hx1⟩, hfix⟩
  subst heq
  -- Repeat IVT on `(593255/1000000, 593256/1000000)` to locate `x*` directly.
  let φ : ℝ → ℝ := fun t => rgDHL_Ising t - t
  have hφ_cont : ContinuousOn φ (Icc ((593255 : ℝ) / 1000000) ((593256 : ℝ) / 1000000)) :=
    fun t _ => ((hasDerivAt_rgDHL_Ising t).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt
  have hφ_lo : φ ((593255 : ℝ) / 1000000) < 0 := by norm_num [φ, rgDHL_Ising]
  have hφ_hi : 0 < φ ((593256 : ℝ) / 1000000) := by norm_num [φ, rgDHL_Ising]
  obtain ⟨z, hzIcc, hφz⟩ :=
    intermediate_value_Icc (by norm_num) hφ_cont ⟨hφ_lo.le, hφ_hi.le⟩
  have hfixz : rgDHL_Ising z = z := sub_eq_zero.mp hφz
  have hzx : z = x := huniq z ⟨⟨by linarith [hzIcc.1], by linarith [hzIcc.2]⟩, hfixz⟩
  subst hzx
  constructor
  · refine lt_of_le_of_ne hzIcc.1 ?_
    rintro rfl; linarith
  · refine lt_of_le_of_ne hzIcc.2 ?_
    rintro rfl; linarith

/-- **Certified 3D Diamond Hierarchical Lattice `D(2, 4)` Ising RG Exponent Certificate:**
at the unique nontrivial fixed point `x* ∈ (0, 1)`, the critical coupling `β_c = -(1/2) log x*`,
thermal eigenvalue `λ_t = R'_DHL(x*)`, and correlation-length exponent `ν = log 2 / log λ_t`
satisfy the certified rational brackets:
* `261064 / 1000000 ≤ β_c ≤ 261066 / 1000000`,
* `191736 / 100000 ≤ λ_t ≤ 191738 / 100000`,
* `106480 / 100000 ≤ ν ≤ 106484 / 100000`. -/
theorem rgDHL_Ising_exponent_certificate {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hfix : rgDHL_Ising x = x) :
    ((261064 : ℝ) / 1000000 ≤ -(1 / 2) * Real.log x ∧
      -(1 / 2) * Real.log x ≤ (261066 : ℝ) / 1000000) ∧
    ((191736 : ℝ) / 100000 ≤ deriv rgDHL_Ising x ∧
      deriv rgDHL_Ising x ≤ (191738 : ℝ) / 100000) ∧
    ((106480 : ℝ) / 100000 ≤ Real.log 2 / Real.log (deriv rgDHL_Ising x) ∧
      Real.log 2 / Real.log (deriv rgDHL_Ising x) ≤ (106484 : ℝ) / 100000) := by
  obtain ⟨hxlo, hxhi⟩ := rgDHL_Ising_fixedPoint_bracket hx0 hx1 hfix
  have hlog2 := log_two_certified_bracket
  -- (1) Critical coupling `β_c = (1/2) log (1/x)`
  have hbc : (261064 : ℝ) / 1000000 ≤ -(1 / 2) * Real.log x ∧
      -(1 / 2) * Real.log x ≤ (261066 : ℝ) / 1000000 := by
    have hinv_lo : (1000000 : ℝ) / 593256 ≤ 1 / x := by
      rw [div_le_div_iff₀ (by norm_num) hx0]; linarith
    have hinv_hi : 1 / x ≤ (1000000 : ℝ) / 593255 := by
      rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
    have hlog_inv : -(1 / 2) * Real.log x = (1 / 2) * Real.log (1 / x) := by
      rw [Real.log_div one_ne_zero hx0.ne', Real.log_one]; ring
    rw [hlog_inv]
    have hL := (log_bounds_of_ge_one (y := (1000000 : ℝ) / 593256) (by norm_num)).1
    have hU := (log_bounds_of_ge_one (y := (1000000 : ℝ) / 593255) (by norm_num)).2
    have hmlo : Real.log ((1000000 : ℝ) / 593256) ≤ Real.log (1 / x) :=
      Real.log_le_log (by norm_num) hinv_lo
    have hmhi : Real.log (1 / x) ≤ Real.log ((1000000 : ℝ) / 593255) :=
      Real.log_le_log (by positivity) hinv_hi
    norm_num at hL hU
    constructor <;> linarith
  -- (2) Thermal eigenvalue `λ_t = 4 (1 - x^2) / (1 + x^2)`
  have hlam : (191736 : ℝ) / 100000 ≤ deriv rgDHL_Ising x ∧
      deriv rgDHL_Ising x ≤ (191738 : ℝ) / 100000 := by
    rw [deriv_rgDHL_Ising_at_fixedPoint hx0 hfix]
    have hden : 0 < 1 + x ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ hden]; nlinarith
    · rw [div_le_iff₀ hden]; nlinarith
  -- (3) Correlation-length exponent `ν = log 2 / log λ_t`
  have hnu : (106480 : ℝ) / 100000 ≤ Real.log 2 / Real.log (deriv rgDHL_Ising x) ∧
      Real.log 2 / Real.log (deriv rgDHL_Ising x) ≤ (106484 : ℝ) / 100000 := by
    have hL := (log_bounds_of_ge_one (y := (191736 : ℝ) / 100000) (by norm_num)).1
    have hU := (log_bounds_of_ge_one (y := (191738 : ℝ) / 100000) (by norm_num)).2
    have hmlo : Real.log ((191736 : ℝ) / 100000) ≤ Real.log (deriv rgDHL_Ising x) :=
      Real.log_le_log (by norm_num) hlam.1
    have hmhi : Real.log (deriv rgDHL_Ising x) ≤ Real.log ((191738 : ℝ) / 100000) :=
      Real.log_le_log (by linarith [hlam.1]) hlam.2
    norm_num at hL hU
    have hll_pos : 0 < Real.log (deriv rgDHL_Ising x) := by linarith
    constructor
    · rw [le_div_iff₀ hll_pos]; nlinarith [hlog2.1]
    · rw [div_le_iff₀ hll_pos]; nlinarith [hlog2.2]
  exact ⟨hbc, hlam, hnu⟩

/-- **Exact 3D RG Universality Theorem (Migdal–Kadanoff vs. Diamond Hierarchical Lattice):**
the 3D Migdal–Kadanoff (`b = 2, d = 3`) Ising RG map `rgMK_Ising` has a unique fixed point
`y* ∈ (0, 1)`, given explicitly by `(y*)⁴ = x*`, and shares the **exact same** thermal eigenvalue
`λ_t` and critical exponent `ν = log 2 / log λ_t` as the 3D diamond hierarchical lattice `D(2, 4)`,
while `β_c(DHL) = 4 β_c(MK)`. -/
theorem rgMK_Ising_universality {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hfix : rgDHL_Ising x = x) :
    ∃! y : ℝ, y ∈ Ioo (0 : ℝ) 1 ∧ rgMK_Ising y = y ∧
      y ^ 4 = x ∧
      deriv rgMK_Ising y = deriv rgDHL_Ising x ∧
      Real.log 2 / Real.log (deriv rgMK_Ising y) =
        Real.log 2 / Real.log (deriv rgDHL_Ising x) ∧
      -(1 / 2) * Real.log x = 4 * (-(1 / 2) * Real.log y) := by
  let y : ℝ := x ^ ((1 : ℝ) / 4)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hy4 : y ^ 4 = x := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hy1 : y < 1 := by
    by_contra hge; push Not at hge
    have : 1 ≤ y ^ 4 := one_le_pow₀ hge
    linarith
  have hMK_fix : rgMK_Ising y = y := by
    have h4 : (rgMK_Ising y) ^ 4 = y ^ 4 := by
      rw [← rgDHL_MK_conjugacy y, hy4, hfix]
    have hpos_mk : 0 < rgMK_Ising y := by
      unfold rgMK_Ising; positivity
    have hdiff : ((rgMK_Ising y) ^ 2 + y ^ 2) * (rgMK_Ising y + y) * (rgMK_Ising y - y) = 0 := by
      nlinarith
    have hfac1 : 0 < (rgMK_Ising y) ^ 2 + y ^ 2 := by positivity
    have hfac2 : 0 < rgMK_Ising y + y := by positivity
    have hfac : 0 < ((rgMK_Ising y) ^ 2 + y ^ 2) * (rgMK_Ising y + y) := mul_pos hfac1 hfac2
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · linarith
  have hMK_deriv : deriv rgMK_Ising y = deriv rgDHL_Ising x := by
    have hden : 1 + y ^ 8 ≠ 0 := by positivity
    have hd_mk : HasDerivAt rgMK_Ising
        (8 * y ^ 3 * (1 - y ^ 8) / (1 + y ^ 8) ^ 2) y := by
      unfold rgMK_Ising
      have hnum : HasDerivAt (fun t : ℝ => 2 * t ^ 4) (8 * y ^ 3) y := by
        convert (hasDerivAt_pow 4 y).const_mul (2 : ℝ) using 1; ring
      have hdenom : HasDerivAt (fun t : ℝ => 1 + t ^ 8) (8 * y ^ 7) y := by
        convert (hasDerivAt_pow 8 y).const_add (1 : ℝ) using 1
      have hq := hnum.div hdenom hden
      convert hq using 1
      field_simp [hden]; ring
    rw [hd_mk.deriv, deriv_rgDHL_Ising_at_fixedPoint hx0 hfix, ← hy4]
    have h2y : 2 * y ^ 4 = y * (1 + y ^ 8) := (div_eq_iff hden).mp hMK_fix
    have hden' : 1 + (y ^ 4) ^ 2 ≠ 0 := by positivity
    calc
      8 * y ^ 3 * (1 - y ^ 8) / (1 + y ^ 8) ^ 2
          = 4 * (2 * y ^ 4) * (1 - y ^ 8) / (y * (1 + y ^ 8) ^ 2) := by
            field_simp [hy0.ne', hden]; ring
      _ = 4 * (y * (1 + y ^ 8)) * (1 - y ^ 8) / (y * (1 + y ^ 8) ^ 2) := by rw [h2y]
      _ = 4 * (1 - (y ^ 4) ^ 2) / (1 + (y ^ 4) ^ 2) := by
            field_simp [hy0.ne', hden, hden']
  have hbc_rel : -(1 / 2) * Real.log x = 4 * (-(1 / 2) * Real.log y) := by
    rw [← hy4, Real.log_pow]; ring
  refine ⟨y, ⟨⟨hy0, hy1⟩, hMK_fix, hy4, hMK_deriv, by rw [hMK_deriv], hbc_rel⟩, ?_⟩
  rintro z ⟨⟨hz0, hz1⟩, _, hz4, _⟩
  have hdiff : (z ^ 2 + y ^ 2) * (z + y) * (z - y) = 0 := by nlinarith [hz4, hy4]
  have hfac1 : 0 < z ^ 2 + y ^ 2 := by positivity
  have hfac2 : 0 < z + y := by positivity
  have hfac : 0 < (z ^ 2 + y ^ 2) * (z + y) := mul_pos hfac1 hfac2
  rcases mul_eq_zero.mp hdiff with h | h
  · linarith
  · linarith

end HierarchicalIsingRG

/-! ## D. Exact 3D Diamond Hierarchical Lattice `D(2, 4)` Bond Percolation RG -/

section HierarchicalPercolationRG

/-- Exact crossing-probability RG recursion for Bernoulli bond percolation on the 3D diamond
hierarchical lattice `D(b = 2, s = 4)` (`d_H = 3`, four parallel branches of two bonds in series):
`R_perc(p) = 1 - (1 - p²)⁴`. -/
def rgDHL_Perc (p : ℝ) : ℝ := 1 - (1 - p ^ 2) ^ 4

/-- Exact derivative `R'_perc(p) = 8 p (1 - p²)³`. -/
theorem hasDerivAt_rgDHL_Perc (p : ℝ) :
    HasDerivAt rgDHL_Perc (8 * p * (1 - p ^ 2) ^ 3) p := by
  unfold rgDHL_Perc
  have hi : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * p) p := by
    have := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_pow 2 p)
    convert this using 1; ring
  have hp4 := hi.pow 4
  have hsub := (hasDerivAt_const p (1 : ℝ)).sub hp4
  convert hsub using 1; ring

/-- **Global uniqueness and existence of the nontrivial 3D DHL bond-percolation fixed point:**
there is a unique `p* ∈ (0, 1)` with `rgDHL_Perc p* = p*`. -/
theorem rgDHL_Perc_existsUnique_fixedPoint :
    ∃! p : ℝ, p ∈ Ioo (0 : ℝ) 1 ∧ rgDHL_Perc p = p := by
  let φ : ℝ → ℝ := fun p => rgDHL_Perc p - p
  have hφ1 : ∀ p : ℝ, HasDerivAt φ (8 * p * (1 - p ^ 2) ^ 3 - 1) p :=
    fun p => (hasDerivAt_rgDHL_Perc p).sub (hasDerivAt_id p)
  have hφ2 : ∀ p : ℝ,
      HasDerivAt (fun t => 8 * t * (1 - t ^ 2) ^ 3 - 1)
        (8 * (1 - p ^ 2) ^ 2 * (1 - 7 * p ^ 2)) p := by
    intro p
    have ha : HasDerivAt (fun t : ℝ => 8 * t) 8 p := by
      simpa using (hasDerivAt_id p).const_mul (8 : ℝ)
    have hb : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 3)
        (-6 * p * (1 - p ^ 2) ^ 2) p := by
      have hi : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * p) p := by
        convert (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_pow 2 p) using 1; ring
      convert hi.pow 3 using 1; ring
    have hprod := (ha.mul hb).sub (hasDerivAt_const p (1 : ℝ))
    convert hprod using 1; ring
  let p₀ : ℝ := Real.sqrt (1 / 7)
  have hp₀_pos : 0 < p₀ := Real.sqrt_pos.mpr (by norm_num)
  have hp₀_sq : p₀ ^ 2 = 1 / 7 := Real.sq_sqrt (by norm_num)
  have hp₀_lt1 : p₀ < 1 := by
    have : p₀ ^ 2 < 1 ^ 2 := by rw [hp₀_sq]; norm_num
    nlinarith [hp₀_pos]
  -- `φ` is strictly convex on `[0, p₀]` and strictly concave on `[p₀, 1]`.
  have hconv : StrictConvexOn ℝ (Icc 0 p₀) φ := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 p₀)
      (fun t _ => (hφ1 t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd1 : deriv φ = fun s => 8 * s * (1 - s ^ 2) ^ 3 - 1 := funext fun s => (hφ1 s).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd1,
      (hφ2 t).deriv]
    have h7 : 0 < 1 - 7 * t ^ 2 := by
      have : t ^ 2 < p₀ ^ 2 := sq_lt_sq' (by linarith [ht.1, hp₀_pos]) ht.2
      rw [hp₀_sq] at this; linarith
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hp₀_lt1]
    positivity
  have hconc : StrictConcaveOn ℝ (Icc p₀ 1) φ := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc p₀ 1)
      (fun t _ => (hφ1 t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd1 : deriv φ = fun s => 8 * s * (1 - s ^ 2) ^ 3 - 1 := funext fun s => (hφ1 s).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd1,
      (hφ2 t).deriv]
    have h7 : 1 - 7 * t ^ 2 < 0 := by
      have : p₀ ^ 2 < t ^ 2 := sq_lt_sq' (by linarith [ht.1, hp₀_pos]) ht.1
      rw [hp₀_sq] at this; linarith
    have h1t : 0 < (1 - t ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [ht.1, ht.2, hp₀_pos])
    nlinarith
  have hφ0 : φ 0 = 0 := by norm_num [φ, rgDHL_Perc]
  have hφ1_val : φ 1 = 0 := by norm_num [φ, rgDHL_Perc]
  have hφp₀_pos : 0 < φ p₀ := by
    have hpow : (1 - p₀ ^ 2) ^ 4 = (6 / 7 : ℝ) ^ 4 := by rw [hp₀_sq]; norm_num
    have hp₀_le : p₀ < 38 / 100 := by
      have : p₀ ^ 2 < ((38 : ℝ) / 100) ^ 2 := by rw [hp₀_sq]; norm_num
      nlinarith [hp₀_pos]
    dsimp only [φ, rgDHL_Perc]
    rw [hpow]; linarith
  -- Existence in `(281837/1000000, 281838/1000000)` by IVT.
  have hφ_lo : φ ((281837 : ℝ) / 1000000) < 0 := by norm_num [φ, rgDHL_Perc]
  have hφ_hi : 0 < φ ((281838 : ℝ) / 1000000) := by norm_num [φ, rgDHL_Perc]
  have hhi_lt_p₀ : (281838 : ℝ) / 1000000 < p₀ := by
    have : ((281838 : ℝ) / 1000000) ^ 2 < p₀ ^ 2 := by rw [hp₀_sq]; norm_num
    nlinarith [hp₀_pos]
  obtain ⟨p, hpIcc, hφp⟩ := intermediate_value_Icc (by norm_num)
    (fun t _ => (hφ1 t).continuousAt.continuousWithinAt) ⟨hφ_lo.le, hφ_hi.le⟩
  have hp_pos : 0 < p := by linarith [hpIcc.1]
  have hp_lt_p₀ : p < p₀ := lt_of_le_of_lt hpIcc.2 hhi_lt_p₀
  refine ⟨p, ⟨⟨hp_pos, lt_trans hp_lt_p₀ hp₀_lt1⟩, sub_eq_zero.mp hφp⟩, ?_⟩
  intro q ⟨⟨hq0, hq1⟩, hfixq⟩
  have hφq : φ q = 0 := sub_eq_zero.mpr hfixq
  by_cases hqp₀ : q ≤ p₀
  · -- On `(0, p₀]`, strict convexity with `φ(0) = 0` forbids two distinct positive zeros.
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `0 < q < p ≤ p₀` with `φ(0) = φ(p) = 0` implies `φ(q) < 0` by strict convexity!
      have ha : 0 < 1 - q / p := by rw [sub_pos, div_lt_one hp_pos]; exact hlt
      have hb : 0 < q / p := div_pos hq0 hp_pos
      have hsum : (1 - q / p) + q / p = 1 := by ring
      have hcomb : (1 - q / p) * 0 + (q / p) * p = q := by field_simp [hp_pos.ne']; ring
      have hstrict := hconv.2 (left_mem_Icc.mpr hp₀_pos.le) ⟨hp_pos.le, hp_lt_p₀.le⟩
        (Ne.symm hp_pos.ne') ha hb hsum
      simp only [smul_eq_mul] at hstrict
      rw [hcomb, hφ0, hφp] at hstrict
      linarith
    · -- `0 < p < q ≤ p₀` with `φ(0) = φ(q) = 0` implies `φ(p) < 0`!
      have ha : 0 < 1 - p / q := by rw [sub_pos, div_lt_one hq0]; exact hgt
      have hb : 0 < p / q := div_pos hp_pos hq0
      have hsum : (1 - p / q) + p / q = 1 := by ring
      have hcomb : (1 - p / q) * 0 + (p / q) * q = p := by field_simp [hq0.ne']; ring
      have hstrict := hconv.2 (left_mem_Icc.mpr hp₀_pos.le) ⟨hq0.le, hqp₀⟩
        (Ne.symm hq0.ne') ha hb hsum
      simp only [smul_eq_mul] at hstrict
      rw [hcomb, hφ0, hφq] at hstrict
      linarith
  · -- On `(p₀, 1)`, strict concavity with `φ(p₀) > 0` and `φ(1) = 0` forces `φ(q) > 0`!
    push Not at hqp₀
    have hd : 0 < 1 - p₀ := by linarith
    have ha : 0 < (1 - q) / (1 - p₀) := div_pos (by linarith) hd
    have hb : 0 < (q - p₀) / (1 - p₀) := div_pos (by linarith) hd
    have hsum : (1 - q) / (1 - p₀) + (q - p₀) / (1 - p₀) = 1 := by field_simp [hd.ne']; ring
    have hcomb : ((1 - q) / (1 - p₀)) * p₀ + ((q - p₀) / (1 - p₀)) * 1 = q := by
      field_simp [hd.ne']; ring
    have hstrict := hconc.2 (left_mem_Icc.mpr hp₀_lt1.le) (right_mem_Icc.mpr hp₀_lt1.le)
      hp₀_lt1.ne ha hb hsum
    simp only [smul_eq_mul] at hstrict
    rw [hcomb, hφ1_val, mul_zero, add_zero, hφq] at hstrict
    have hpos_lhs : 0 < (1 - q) / (1 - p₀) * φ p₀ := mul_pos ha hφp₀_pos
    linarith

/-- **Certified 3D Diamond Hierarchical Lattice `D(2, 4)` Bond Percolation RG Exponent
Certificate:** at the unique nontrivial fixed point `p* ∈ (0, 1)`,
* `281837 / 1000000 < p* < 281838 / 1000000`,
* `175895 / 100000 ≤ λ_p = R'_perc(p*) ≤ 175897 / 100000`,
* `122739 / 100000 ≤ ν_perc = log 2 / log λ_p ≤ 122743 / 100000`. -/
theorem rgDHL_Perc_exponent_certificate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hfix : rgDHL_Perc p = p) :
    ((281837 : ℝ) / 1000000 < p ∧ p < (281838 : ℝ) / 1000000) ∧
    ((175895 : ℝ) / 100000 ≤ deriv rgDHL_Perc p ∧
      deriv rgDHL_Perc p ≤ (175897 : ℝ) / 100000) ∧
    ((122739 : ℝ) / 100000 ≤ Real.log 2 / Real.log (deriv rgDHL_Perc p) ∧
      Real.log 2 / Real.log (deriv rgDHL_Perc p) ≤ (122743 : ℝ) / 100000) := by
  obtain ⟨pstar, _, huniq⟩ := rgDHL_Perc_existsUnique_fixedPoint
  have hp_eq : p = pstar := huniq p ⟨⟨hp0, hp1⟩, hfix⟩
  let φ : ℝ → ℝ := fun t => rgDHL_Perc t - t
  have hφ_lo : φ ((281837 : ℝ) / 1000000) < 0 := by norm_num [φ, rgDHL_Perc]
  have hφ_hi : 0 < φ ((281838 : ℝ) / 1000000) := by norm_num [φ, rgDHL_Perc]
  obtain ⟨z, hzIcc, hφz⟩ := intermediate_value_Icc (by norm_num)
    (fun t _ => ((hasDerivAt_rgDHL_Perc t).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt)
    ⟨hφ_lo.le, hφ_hi.le⟩
  have hzp : z = p :=
    (huniq z ⟨⟨by linarith [hzIcc.1], by linarith [hzIcc.2]⟩, sub_eq_zero.mp hφz⟩).trans hp_eq.symm
  rw [hzp] at hzIcc hφz
  have hp_lo : (281837 : ℝ) / 1000000 < p := lt_of_le_of_ne hzIcc.1 (by
    rintro rfl; dsimp only [φ] at hφ_lo; linarith)
  have hp_hi : p < (281838 : ℝ) / 1000000 := lt_of_le_of_ne hzIcc.2 (by
    rintro rfl; dsimp only [φ] at hφ_hi; linarith)
  have hlam : (175895 : ℝ) / 100000 ≤ deriv rgDHL_Perc p ∧
      deriv rgDHL_Perc p ≤ (175897 : ℝ) / 100000 := by
    rw [(hasDerivAt_rgDHL_Perc p).deriv]
    have h1_lo : 1 - ((281838 : ℝ) / 1000000) ^ 2 ≤ 1 - p ^ 2 := by nlinarith
    have h1_hi : 1 - p ^ 2 ≤ 1 - ((281837 : ℝ) / 1000000) ^ 2 := by nlinarith
    have hcub_lo : (1 - ((281838 : ℝ) / 1000000) ^ 2) ^ 3 ≤ (1 - p ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h1_lo 3
    have hcub_hi : (1 - p ^ 2) ^ 3 ≤ (1 - ((281837 : ℝ) / 1000000) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by nlinarith) h1_hi 3
    constructor
    · have : 8 * ((281837 : ℝ) / 1000000) * (1 - ((281838 : ℝ) / 1000000) ^ 2) ^ 3 ≤
          8 * p * (1 - p ^ 2) ^ 3 := by nlinarith
      linarith [show (175895 : ℝ) / 100000 ≤
        8 * ((281837 : ℝ) / 1000000) * (1 - ((281838 : ℝ) / 1000000) ^ 2) ^ 3 by norm_num]
    · have : 8 * p * (1 - p ^ 2) ^ 3 ≤
          8 * ((281838 : ℝ) / 1000000) * (1 - ((281837 : ℝ) / 1000000) ^ 2) ^ 3 := by nlinarith
      linarith [show 8 * ((281838 : ℝ) / 1000000) * (1 - ((281837 : ℝ) / 1000000) ^ 2) ^ 3 ≤
        (175897 : ℝ) / 100000 by norm_num]
  have hlog2 := log_two_certified_bracket
  have hnu : (122739 : ℝ) / 100000 ≤ Real.log 2 / Real.log (deriv rgDHL_Perc p) ∧
      Real.log 2 / Real.log (deriv rgDHL_Perc p) ≤ (122743 : ℝ) / 100000 := by
    have hL := (log_bounds_of_ge_one (y := (175895 : ℝ) / 100000) (by norm_num)).1
    have hU := (log_bounds_of_ge_one (y := (175897 : ℝ) / 100000) (by norm_num)).2
    have hmlo : Real.log ((175895 : ℝ) / 100000) ≤ Real.log (deriv rgDHL_Perc p) :=
      Real.log_le_log (by norm_num) hlam.1
    have hmhi : Real.log (deriv rgDHL_Perc p) ≤ Real.log ((175897 : ℝ) / 100000) :=
      Real.log_le_log (by linarith [hlam.1]) hlam.2
    norm_num at hL hU
    have hll_pos : 0 < Real.log (deriv rgDHL_Perc p) := by linarith
    constructor
    · rw [le_div_iff₀ hll_pos]; nlinarith [hlog2.1]
    · rw [div_le_iff₀ hll_pos]; nlinarith [hlog2.2]
  exact ⟨⟨hp_lo, hp_hi⟩, hlam, hnu⟩

end HierarchicalPercolationRG

/-! ## E. 2-Coupling 3D Wilson–Fisher RG, 2D Krawczyk Uniqueness, and 2-Loop `ε`-Expansion -/

section WilsonFisherRG

/-- Discrete `b = 2` two-coupling 3D Wilson–Fisher (`n = 1, d = 3`) rational RG recursion in
mass coupling `r` and quartic coupling `g`:
`R_WF(r, g) = (4 r + g / (1 + r), 2 g (1 + r)² / ((1 + r)² + 3 g))`. -/
noncomputable def rgWF_disc (p : ℝ × ℝ) : ℝ × ℝ :=
  (4 * p.1 + p.2 / (1 + p.1), 2 * p.2 * (1 + p.1) ^ 2 / ((1 + p.1) ^ 2 + 3 * p.2))

/-- Exact non-Gaussian 3D Wilson–Fisher fixed point `(r*, g*) = (-1/10, 27/100)`. -/
noncomputable def wfDiscFixed : ℝ × ℝ := (-1 / 10, 27 / 100)

theorem rgWF_disc_fixedPoint : rgWF_disc wfDiscFixed = wfDiscFixed := by
  unfold rgWF_disc wfDiscFixed
  ext <;> norm_num

private lemma wfDisc_box_err {r g : ℝ}
    (hr : |r - (-1 / 10 : ℝ)| ≤ 1 / 200) (hg : |g - (27 / 100 : ℝ)| ≤ 1 / 200) :
    0 < 1 + r ∧ 0 < (1 + r) ^ 2 + 3 * g ∧
    |(3 - g / (1 + r) ^ 2) - 8 / 3| + |1 / (1 + r) - 10 / 9| ≤ 1 / 10 ∧
    |12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2 - 3 / 10| +
      |(2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) - (-1 / 2)| ≤ 1 / 10 := by
  rw [abs_le] at hr hg
  have hr_lo : (895 : ℝ) / 1000 ≤ 1 + r := by linarith
  have hr_hi : 1 + r ≤ (905 : ℝ) / 1000 := by linarith
  have hg_lo : (265 : ℝ) / 1000 ≤ g := by linarith
  have hg_hi : g ≤ (275 : ℝ) / 1000 := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have h1r2_lo : (801 : ℝ) / 1000 ≤ (1 + r) ^ 2 := by nlinarith
  have h1r2_hi : (1 + r) ^ 2 ≤ (820 : ℝ) / 1000 := by nlinarith
  have hd_lo : (1596 : ℝ) / 1000 ≤ (1 + r) ^ 2 + 3 * g := by linarith
  have hd_hi : (1 + r) ^ 2 + 3 * g ≤ (1645 : ℝ) / 1000 := by linarith
  have hd_pos : 0 < (1 + r) ^ 2 + 3 * g := by linarith
  refine ⟨h1r_pos, hd_pos, ?_, ?_⟩
  · have hsq_pos : 0 < (1 + r) ^ 2 := sq_pos_of_pos h1r_pos
    have he1 : |(3 - g / (1 + r) ^ 2) - 8 / 3| ≤ 1 / 40 := by
      rw [abs_le]
      constructor
      · have : g / (1 + r) ^ 2 ≤ 1 / 3 + 1 / 40 := by rw [div_le_iff₀ hsq_pos]; linarith
        linarith
      · have : 1 / 3 - 1 / 40 ≤ g / (1 + r) ^ 2 := by rw [le_div_iff₀ hsq_pos]; linarith
        linarith
    have he2 : |1 / (1 + r) - 10 / 9| ≤ 1 / 40 := by
      rw [abs_le]
      constructor
      · have : 10 / 9 - 1 / 40 ≤ 1 / (1 + r) := by rw [le_div_iff₀ h1r_pos]; linarith
        linarith
      · have : 1 / (1 + r) ≤ 10 / 9 + 1 / 40 := by rw [div_le_iff₀ h1r_pos]; linarith
        linarith
    linarith
  · have hd2_pos : 0 < ((1 + r) ^ 2 + 3 * g) ^ 2 := sq_pos_of_pos hd_pos
    have hd2_lo : (2547 : ℝ) / 1000 ≤ ((1 + r) ^ 2 + 3 * g) ^ 2 := by nlinarith
    have hd2_hi : ((1 + r) ^ 2 + 3 * g) ^ 2 ≤ (2707 : ℝ) / 1000 := by nlinarith
    have hg2_lo : (70225 : ℝ) / 1000000 ≤ g ^ 2 := by nlinarith
    have hg2_hi : g ^ 2 ≤ (75625 : ℝ) / 1000000 := by nlinarith
    have hnum1_lo : (754 : ℝ) / 1000 ≤ 12 * g ^ 2 * (1 + r) := by nlinarith
    have hnum1_hi : 12 * g ^ 2 * (1 + r) ≤ (822 : ℝ) / 1000 := by nlinarith
    have he3 : |12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2 - 3 / 10| ≤ 1 / 25 := by
      rw [abs_le]
      constructor
      · have : (3 / 10 - 1 / 25 : ℝ) ≤
            12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2 := by
          rw [le_div_iff₀ hd2_pos]; linarith
        linarith
      · have : 12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2 ≤
            (3 / 10 + 1 / 25 : ℝ) := by
          rw [div_le_iff₀ hd2_pos]; linarith
        linarith
    have hnum2_lo : (1283 : ℝ) / 1000 ≤ 2 * (1 + r) ^ 4 := by
      have : (1 + r) ^ 4 = ((1 + r) ^ 2) ^ 2 := by ring
      rw [this]; nlinarith
    have hnum2_hi : 2 * (1 + r) ^ 4 ≤ (1345 : ℝ) / 1000 := by
      have : (1 + r) ^ 4 = ((1 + r) ^ 2) ^ 2 := by ring
      rw [this]; nlinarith
    have he4 : |(2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) - (-1 / 2)| ≤ 1 / 20 := by
      rw [abs_le]
      constructor
      · have : (1 / 2 - 1 / 20 : ℝ) ≤
            2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 := by
          rw [le_div_iff₀ hd2_pos]; linarith
        linarith
      · have : 2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 ≤ (1 / 2 + 1 / 20 : ℝ) := by
          rw [div_le_iff₀ hd2_pos]; linarith
        linarith
    linarith

private lemma wfDisc_segment_hasDerivAt (y1 y2 dx dy t : ℝ)
    (h1r : 0 < 1 + (y1 + t * dx))
    (hden : 0 < (1 + (y1 + t * dx)) ^ 2 + 3 * (y2 + t * dy)) :
    let r := y1 + t * dx
    let g := y2 + t * dy
    HasDerivAt (fun s => (rgWF_disc (y1 + s * dx, y2 + s * dy)).1 - (y1 + s * dx))
      ((3 - g / (1 + r) ^ 2) * dx + (1 / (1 + r)) * dy) t ∧
    HasDerivAt (fun s => (rgWF_disc (y1 + s * dx, y2 + s * dy)).2 - (y2 + s * dy))
      ((12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2) * dx +
        (2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) * dy) t := by
  intro r g
  have hdr : HasDerivAt (fun s => y1 + s * dx) dx t := by
    simpa using ((hasDerivAt_id t).mul_const dx).const_add y1
  have hdg : HasDerivAt (fun s => y2 + s * dy) dy t := by
    simpa using ((hasDerivAt_id t).mul_const dy).const_add y2
  have hd1r : HasDerivAt (fun s => 1 + (y1 + s * dx)) dx t := by
    simpa using hdr.const_add (1 : ℝ)
  constructor
  · have hq := hdg.fun_div hd1r h1r.ne'
    have htot := ((hdr.const_mul (4 : ℝ)).fun_add hq).fun_sub hdr
    dsimp only [rgWF_disc]
    convert htot using 1
    dsimp only [r, g]; field_simp [h1r.ne']; ring
  · have hnum : HasDerivAt (fun s => 2 * (y2 + s * dy) * (1 + (y1 + s * dx)) ^ 2)
        (2 * dy * (1 + r) ^ 2 + 4 * g * (1 + r) * dx) t := by
      have h1 := (hdg.const_mul (2 : ℝ)).fun_mul (hd1r.fun_pow 2)
      convert h1 using 1; ring
    have hdenom : HasDerivAt (fun s => (1 + (y1 + s * dx)) ^ 2 + 3 * (y2 + s * dy))
        (2 * (1 + r) * dx + 3 * dy) t := by
      have h1 := (hd1r.fun_pow 2).fun_add (hdg.const_mul (3 : ℝ))
      convert h1 using 1; ring
    have hq := (hnum.fun_div hdenom hden.ne').fun_sub hdg
    dsimp only [rgWF_disc]
    convert hq using 1
    dsimp only [r, g]; field_simp [hden.ne']; ring

private lemma wfDisc_lin_row_bound (c1 c2 e11 e12 e21 e22 dx dy : ℝ)
    (hrow1 : |e11| + |e12| ≤ 1 / 10) (hrow2 : |e21| + |e22| ≤ 1 / 10)
    (hc : (|c1| + |c2|) * (1 / 10) ≤ 1 / 4) :
    |-(c1 * (e11 * dx + e12 * dy) + c2 * (e21 * dx + e22 * dy))| ≤
      (1 / 4 : ℝ) * normInf2 (dx, dy) := by
  rw [abs_neg]
  have hdx : |dx| ≤ normInf2 (dx, dy) := le_max_left _ _
  have hdy : |dy| ≤ normInf2 (dx, dy) := le_max_right _ _
  have h1 : |e11 * dx + e12 * dy| ≤ (|e11| + |e12|) * normInf2 (dx, dy) := by
    calc |e11 * dx + e12 * dy| ≤ |e11 * dx| + |e12 * dy| := abs_add_le _ _
      _ = |e11| * |dx| + |e12| * |dy| := by rw [abs_mul, abs_mul]
      _ ≤ |e11| * normInf2 (dx, dy) + |e12| * normInf2 (dx, dy) := by gcongr
      _ = (|e11| + |e12|) * normInf2 (dx, dy) := by ring
  have h2 : |e21 * dx + e22 * dy| ≤ (|e21| + |e22|) * normInf2 (dx, dy) := by
    calc |e21 * dx + e22 * dy| ≤ |e21 * dx| + |e22 * dy| := abs_add_le _ _
      _ = |e21| * |dx| + |e22| * |dy| := by rw [abs_mul, abs_mul]
      _ ≤ |e21| * normInf2 (dx, dy) + |e22| * normInf2 (dx, dy) := by gcongr
      _ = (|e21| + |e22|) * normInf2 (dx, dy) := by ring
  have hnn := normInf2_nonneg (dx, dy)
  have h1' : |e11 * dx + e12 * dy| ≤ (1 / 10) * normInf2 (dx, dy) :=
    h1.trans (mul_le_mul_of_nonneg_right hrow1 hnn)
  have h2' : |e21 * dx + e22 * dy| ≤ (1 / 10) * normInf2 (dx, dy) :=
    h2.trans (mul_le_mul_of_nonneg_right hrow2 hnn)
  calc |c1 * (e11 * dx + e12 * dy) + c2 * (e21 * dx + e22 * dy)|
      ≤ |c1 * (e11 * dx + e12 * dy)| + |c2 * (e21 * dx + e22 * dy)| := abs_add_le _ _
    _ = |c1| * |e11 * dx + e12 * dy| + |c2| * |e21 * dx + e22 * dy| := by rw [abs_mul, abs_mul]
    _ ≤ |c1| * ((1 / 10) * normInf2 (dx, dy)) + |c2| * ((1 / 10) * normInf2 (dx, dy)) := by gcongr
    _ = ((|c1| + |c2|) * (1 / 10)) * normInf2 (dx, dy) := by ring
    _ ≤ (1 / 4 : ℝ) * normInf2 (dx, dy) := mul_le_mul_of_nonneg_right hc hnn

/-- **Certified 2D Banach–Krawczyk local uniqueness theorem** for the discrete 3D Wilson–Fisher RG
fixed point `(-1/10, 27/100)` inside the closed box
`B = [-1/10 - 1/200, -1/10 + 1/200] × [27/100 - 1/200, 27/100 + 1/200]`, certified with the exact
inverse Jacobian preconditioner `A = ((3/10, 2/3), (9/50, -8/5))` and contraction factor
`q = 1 / 4 < 1`. -/
theorem rgWF_disc_unique_in_box :
    let B : Set (ℝ × ℝ) :=
      {p | |p.1 - (-1 / 10 : ℝ)| ≤ 1 / 200 ∧ |p.2 - (27 / 100 : ℝ)| ≤ 1 / 200}
    ∀ p ∈ B, rgWF_disc p = p → p = wfDiscFixed := by
  intro B p hp hfix
  have hdet : (3 / 10 : ℝ) * (-8 / 5) - (2 / 3) * (9 / 50) ≠ 0 := by norm_num
  have hwf_mem : wfDiscFixed ∈ B := by simp [B, wfDiscFixed]
  refine krawczyk_unique_fixedPoint_2d (B := B) (F := rgWF_disc)
    (a₁₁ := 3 / 10) (a₁₂ := 2 / 3) (a₂₁ := 9 / 50) (a₂₂ := -8 / 5) (q := 1 / 4)
    hdet (by norm_num) ?_ hp hwf_mem hfix rgWF_disc_fixedPoint
  have hseg_box : ∀ x ∈ B, ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1,
      |(y.1 + t * (x.1 - y.1)) - (-1 / 10 : ℝ)| ≤ 1 / 200 ∧
      |(y.2 + t * (x.2 - y.2)) - (27 / 100 : ℝ)| ≤ 1 / 200 := by
    intro x hx y hy t ht
    have h1 := hx.1; have h2 := hy.1; have h3 := hx.2; have h4 := hy.2
    rw [abs_le] at h1 h2 h3 h4
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith [ht.1, ht.2]
  refine normInf2_contraction_of_segment_deriv ?_ ?_
  · intro x hx y hy
    let dx := x.1 - y.1; let dy := x.2 - y.2
    refine ⟨fun t =>
      let r := y.1 + t * dx; let g := y.2 + t * dy
      dx - ((3 / 10 : ℝ) * ((3 - g / (1 + r) ^ 2) * dx + (1 / (1 + r)) * dy) +
        (2 / 3 : ℝ) * ((12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2) * dx +
          (2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) * dy)), ?_, ?_⟩
    · intro t ht
      obtain ⟨hrB, hgB⟩ := hseg_box x hx y hy t ht
      obtain ⟨h1r, hden, _, _⟩ := wfDisc_box_err hrB hgB
      obtain ⟨hd1, hd2⟩ := wfDisc_segment_hasDerivAt y.1 y.2 dx dy t h1r hden
      have hdr : HasDerivAt (fun s => y.1 + s * dx) dx t := by
        simpa using ((hasDerivAt_id t).mul_const dx).const_add y.1
      simpa only [krawczykOp2] using
        hdr.fun_sub ((hd1.const_mul (3 / 10 : ℝ)).fun_add (hd2.const_mul (2 / 3 : ℝ)))
    · intro t ht
      obtain ⟨hrB, hgB⟩ := hseg_box x hx y hy t ht
      obtain ⟨_, _, hrow1, hrow2⟩ := wfDisc_box_err hrB hgB
      dsimp only
      set r := y.1 + t * dx; set g := y.2 + t * dy
      set e11 := (3 - g / (1 + r) ^ 2) - 8 / 3
      set e12 := 1 / (1 + r) - 10 / 9
      set e21 := 12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2 - 3 / 10
      set e22 := (2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) - (-1 / 2)
      have hrew : dx - ((3 / 10 : ℝ) * ((3 - g / (1 + r) ^ 2) * dx + (1 / (1 + r)) * dy) +
          (2 / 3 : ℝ) * ((12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2) * dx +
            (2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) * dy)) =
          -((3 / 10 : ℝ) * (e11 * dx + e12 * dy) + (2 / 3 : ℝ) * (e21 * dx + e22 * dy)) := by
        simp only [e11, e12, e21, e22]; ring
      rw [hrew]
      exact wfDisc_lin_row_bound (3 / 10) (2 / 3) e11 e12 e21 e22 dx dy hrow1 hrow2 (by norm_num)
  · intro x hx y hy
    let dx := x.1 - y.1; let dy := x.2 - y.2
    refine ⟨fun t =>
      let r := y.1 + t * dx; let g := y.2 + t * dy
      dy - ((9 / 50 : ℝ) * ((3 - g / (1 + r) ^ 2) * dx + (1 / (1 + r)) * dy) +
        (-8 / 5 : ℝ) * ((12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2) * dx +
          (2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) * dy)), ?_, ?_⟩
    · intro t ht
      obtain ⟨hrB, hgB⟩ := hseg_box x hx y hy t ht
      obtain ⟨h1r, hden, _, _⟩ := wfDisc_box_err hrB hgB
      obtain ⟨hd1, hd2⟩ := wfDisc_segment_hasDerivAt y.1 y.2 dx dy t h1r hden
      have hdg : HasDerivAt (fun s => y.2 + s * dy) dy t := by
        simpa using ((hasDerivAt_id t).mul_const dy).const_add y.2
      simpa only [krawczykOp2] using
        hdg.fun_sub ((hd1.const_mul (9 / 50 : ℝ)).fun_add (hd2.const_mul (-8 / 5 : ℝ)))
    · intro t ht
      obtain ⟨hrB, hgB⟩ := hseg_box x hx y hy t ht
      obtain ⟨_, _, hrow1, hrow2⟩ := wfDisc_box_err hrB hgB
      dsimp only
      set r := y.1 + t * dx; set g := y.2 + t * dy
      set e11 := (3 - g / (1 + r) ^ 2) - 8 / 3
      set e12 := 1 / (1 + r) - 10 / 9
      set e21 := 12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2 - 3 / 10
      set e22 := (2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) - (-1 / 2)
      have hrew : dy - ((9 / 50 : ℝ) * ((3 - g / (1 + r) ^ 2) * dx + (1 / (1 + r)) * dy) +
          (-8 / 5 : ℝ) * ((12 * g ^ 2 * (1 + r) / ((1 + r) ^ 2 + 3 * g) ^ 2) * dx +
            (2 * (1 + r) ^ 4 / ((1 + r) ^ 2 + 3 * g) ^ 2 - 1) * dy)) =
          -((9 / 50 : ℝ) * (e11 * dx + e12 * dy) + (-8 / 5 : ℝ) * (e21 * dx + e22 * dy)) := by
        simp only [e11, e12, e21, e22]; ring
      rw [hrew]
      exact wfDisc_lin_row_bound (9 / 50) (-8 / 5) e11 e12 e21 e22 dx dy hrow1 hrow2 (by norm_num)

/-- Leading relevant eigenvalue `λ_1 = (25 + √409) / 12` of the discrete 2-coupling 3D
Wilson–Fisher RG Jacobian `[[11/3, 10/9], [3/10, 1/2]]`. -/
noncomputable def wfDiscLam1 : ℝ := (25 + Real.sqrt 409) / 12

/-- Subleading irrelevant eigenvalue `λ_2 = (25 - √409) / 12` of the discrete 2-coupling 3D
Wilson–Fisher RG Jacobian. -/
noncomputable def wfDiscLam2 : ℝ := (25 - Real.sqrt 409) / 12

/-- Exact characteristic polynomial verification and certified rational brackets for the discrete
2-coupling 3D Wilson–Fisher RG eigenvalues `λ_1, λ_2` and correlation-length exponent
`ν_WF = log 2 / log λ_1`. -/
theorem rgWF_disc_exponent_certificate :
    (wfDiscLam1 + wfDiscLam2 = 25 / 6 ∧ wfDiscLam1 * wfDiscLam2 = 3 / 2) ∧
    ((376864 : ℝ) / 100000 ≤ wfDiscLam1 ∧ wfDiscLam1 ≤ (376865 : ℝ) / 100000) ∧
    ((39802 : ℝ) / 100000 ≤ wfDiscLam2 ∧ wfDiscLam2 ≤ (39803 : ℝ) / 100000) ∧
    ((52245 : ℝ) / 100000 ≤ Real.log 2 / Real.log wfDiscLam1 ∧
      Real.log 2 / Real.log wfDiscLam1 ≤ (52246 : ℝ) / 100000) := by
  have hs_sq : Real.sqrt 409 ^ 2 = 409 := Real.sq_sqrt (by norm_num)
  have hs_nn : 0 ≤ Real.sqrt 409 := Real.sqrt_nonneg _
  have hs_lo : (2022374 : ℝ) / 100000 ≤ Real.sqrt 409 := by
    have : ((2022374 : ℝ) / 100000) ^ 2 ≤ Real.sqrt 409 ^ 2 := by rw [hs_sq]; norm_num
    nlinarith
  have hs_hi : Real.sqrt 409 ≤ (2022375 : ℝ) / 100000 := by
    have : Real.sqrt 409 ^ 2 ≤ ((2022375 : ℝ) / 100000) ^ 2 := by rw [hs_sq]; norm_num
    nlinarith
  have hchar : wfDiscLam1 + wfDiscLam2 = 25 / 6 ∧ wfDiscLam1 * wfDiscLam2 = 3 / 2 := by
    unfold wfDiscLam1 wfDiscLam2
    constructor
    · ring
    · nlinarith [hs_sq]
  have hl1 : (376864 : ℝ) / 100000 ≤ wfDiscLam1 ∧ wfDiscLam1 ≤ (376865 : ℝ) / 100000 := by
    unfold wfDiscLam1; constructor <;> linarith
  have hl2 : (39802 : ℝ) / 100000 ≤ wfDiscLam2 ∧ wfDiscLam2 ≤ (39803 : ℝ) / 100000 := by
    unfold wfDiscLam2; constructor <;> linarith
  have hlog2 := log_two_certified_bracket
  have hnu : (52245 : ℝ) / 100000 ≤ Real.log 2 / Real.log wfDiscLam1 ∧
      Real.log 2 / Real.log wfDiscLam1 ≤ (52246 : ℝ) / 100000 := by
    have hsplit : Real.log wfDiscLam1 = Real.log 2 + Real.log (wfDiscLam1 / 2) := by
      rw [← Real.log_mul (by norm_num) (by linarith [hl1.1])]
      congr 1; ring
    have hL := (log_bounds_of_ge_one (y := (188432 : ℝ) / 100000) (by norm_num)).1
    have hU := (log_bounds_of_ge_one (y := (188433 : ℝ) / 100000) (by norm_num)).2
    have hmlo : Real.log ((188432 : ℝ) / 100000) ≤ Real.log (wfDiscLam1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith [hl1.1])
    have hmhi : Real.log (wfDiscLam1 / 2) ≤ Real.log ((188433 : ℝ) / 100000) :=
      Real.log_le_log (by linarith [hl1.1]) (by linarith [hl1.2])
    norm_num at hL hU
    rw [hsplit]
    have hden_pos : 0 < Real.log 2 + Real.log (wfDiscLam1 / 2) := by linarith [hlog2.1]
    constructor
    · rw [le_div_iff₀ hden_pos]; nlinarith [hlog2.1, hlog2.2]
    · rw [div_le_iff₀ hden_pos]; nlinarith [hlog2.1, hlog2.2]
  exact ⟨hchar, hl1, hl2, hnu⟩

/-- Continuous 1-loop 3D Wilson–Fisher (`n = 1, d = 3`) RG beta-function vector field:
`β_r(r, g) = 2 r + g / (1 + r)`, `β_g(r, g) = g - 3 g² / (1 + r)²`. -/
noncomputable def wfContBeta (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 + p.2 / (1 + p.1), p.2 - 3 * p.2 ^ 2 / (1 + p.1) ^ 2)

/-- Relevant and irrelevant continuous 1-loop 3D Wilson–Fisher RG eigenvalues at `(-1/7, 12/49)`. -/
noncomputable def wfContYt : ℝ := (1 + Real.sqrt 22) / 3
noncomputable def wfContYir : ℝ := (1 - Real.sqrt 22) / 3

/-- Exact equilibrium, characteristic polynomial, and certified rational exponent brackets for the
continuous 1-loop 3D Wilson–Fisher RG flow at `(-1/7, 12/49)`. -/
theorem rgWF_cont_exponent_certificate :
    wfContBeta (-1 / 7, 12 / 49) = (0, 0) ∧
    (wfContYt + wfContYir = 2 / 3 ∧ wfContYt * wfContYir = -7 / 3) ∧
    ((189680 : ℝ) / 100000 ≤ wfContYt ∧ wfContYt ≤ (189681 : ℝ) / 100000) ∧
    ((52720 : ℝ) / 100000 ≤ 1 / wfContYt ∧ 1 / wfContYt ≤ (52721 : ℝ) / 100000) := by
  have heq : wfContBeta (-1 / 7, 12 / 49) = (0, 0) := by
    unfold wfContBeta; ext <;> norm_num
  have hs_sq : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  have hs_nn : 0 ≤ Real.sqrt 22 := Real.sqrt_nonneg _
  have hs_lo : (4690415 : ℝ) / 1000000 ≤ Real.sqrt 22 := by
    have : ((4690415 : ℝ) / 1000000) ^ 2 ≤ Real.sqrt 22 ^ 2 := by rw [hs_sq]; norm_num
    nlinarith
  have hs_hi : Real.sqrt 22 ≤ (4690416 : ℝ) / 1000000 := by
    have : Real.sqrt 22 ^ 2 ≤ ((4690416 : ℝ) / 1000000) ^ 2 := by rw [hs_sq]; norm_num
    nlinarith
  have hchar : wfContYt + wfContYir = 2 / 3 ∧ wfContYt * wfContYir = -7 / 3 := by
    unfold wfContYt wfContYir
    constructor
    · ring
    · nlinarith [hs_sq]
  have hyt : (189680 : ℝ) / 100000 ≤ wfContYt ∧ wfContYt ≤ (189681 : ℝ) / 100000 := by
    unfold wfContYt; constructor <;> linarith
  have hnu : (52720 : ℝ) / 100000 ≤ 1 / wfContYt ∧ 1 / wfContYt ≤ (52721 : ℝ) / 100000 := by
    have hpos : 0 < wfContYt := by linarith [hyt.1]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hyt.2]
    · rw [div_le_iff₀ hpos]; linarith [hyt.1]
  exact ⟨heq, hchar, hyt, hnu⟩

/-- Exact 3D (`d = 3`) hyperscaling identities from `(ν, η)`:
Rushbrooke (`α + 2β + γ = 2`), Widom (`γ = β(δ - 1)`), Josephson (`2 - α = 3ν`), and
Fisher (`γ = (2 - η)ν`), evaluated in particular at the exact 2-loop `ε = 1` Wilson–Fisher
exponents (`ν = 162/251`, `η = 217/5832`). -/
theorem hyperscaling_3d_exact (ν η : ℝ) (hη : 1 + η ≠ 0) :
    let α := 2 - 3 * ν
    let β := (1 + η) * ν / 2
    let γ := (2 - η) * ν
    let δ := (5 - η) / (1 + η)
    α + 2 * β + γ = 2 ∧ γ = β * (δ - 1) ∧ 2 - α = 3 * ν ∧ γ = (2 - η) * ν := by
  intro α β γ δ
  refine ⟨by ring, ?_, by ring, rfl⟩
  dsimp only [β, γ, δ]
  field_simp [hη]; ring

/-- Exact 2-loop 3D Ising (`n = 1, ε = 1`) rational Wilson–Fisher exponent evaluation:
`1/ν = 2 - 1/3 - 19/162 = 251/162`, `ν = 162/251`, `η = 1/54 + 109/5832 = 217/5832`. -/
theorem twoLoop_epsilon_3d_ising_exact :
    (2 - 1 / 3 - 19 / 162 : ℚ) = 251 / 162 ∧
    (1 / (251 / 162 : ℚ)) = 162 / 251 ∧
    (1 / 54 + 109 / 5832 : ℚ) = 217 / 5832 ∧
    (6454 : ℚ) / 10000 < 162 / 251 ∧ (162 : ℚ) / 251 < 6455 / 10000 ∧
    (372 : ℚ) / 10000 < 217 / 5832 ∧ (217 : ℚ) / 5832 < 373 / 10000 := by
  norm_num

end WilsonFisherRG

end RG
end Criticality
end Ising
end StatMech
