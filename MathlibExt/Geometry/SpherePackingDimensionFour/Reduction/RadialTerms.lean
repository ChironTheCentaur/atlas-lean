/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.CheckDefs
public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinRoot
import Mathlib.Tactic.FieldSimp

/-!
# Radial certificates from integer data, and their kernel as a sum of products

The reduction certificates of Jaswal's deposit (`certificates/near/*.json`,
`certificates/n33/row_R1.300.json`) are lists of integer matrices `[M₀, A₁, …, A_p]` over a common
scale `q`, with `M₀ = [[c, bᵗ], [b, A₀]]`. `radialOfInt q mats` is the `RadialData` they stand for.

The kernel `𝒦` of such data, times `h⁴ k⁴` at `a = h² - 1`, `d = k² - 1`, is a polynomial in
`(h, k, t)`, and before expansion it is a sum of products of one-variable integer polynomials:
`-27720 q · 𝒦 · h⁴ k⁴ = Σₙ Σᵢ Σⱼ (-A_n[i][j] · 27720/(n+1)) · hⁿ(h²-1)ⁱ · kⁿ(k²-1)ʲ · Uₙ(t)`
(`ev_kTerms`; `27720 = lcm(1, …, 11)`, so this needs `p ≤ 10`). That is the input shape of
`PackedBernstein.Terms.sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction

open Real Finset PackedBernstein

/-- The integer entry `(i, j)` of `A_n`: for `n = 0` the block `A₀` of `M₀`. -/
def ent (mats : List (List (List ℤ))) (n i j : ℕ) : ℤ :=
  if n = 0 then ((mats.getD 0 []).getD (i + 1) []).getD (j + 1) 0
  else ((mats.getD n []).getD i []).getD j 0

/-- The radial data of the integer matrices `[M₀, A₁, …, A_p]` over the scale `q`. -/
noncomputable def radialOfInt (q : ℕ) (mats : List (List (List ℤ))) : RadialData where
  ℓ := (mats.getD 0 []).length - 1
  p := mats.length - 1
  c := (((mats.getD 0 []).getD 0 []).getD 0 0 : ℝ) / q
  b := fun i => (((mats.getD 0 []).getD 0 []).getD (i + 1) 0 : ℝ) / q
  A := fun n => Matrix.of fun i j => (ent mats n i j : ℝ) / q

/-- The Chebyshev polynomial `U_n` as an integer coefficient list. -/
def Ulist : ℕ → List ℤ
  | 0 => [1]
  | 1 => [0, 2]
  | n + 2 => IPoly.add (IPoly.mul [0, 2] (Ulist (n + 1))) (IPoly.smul (-1) (Ulist n))

theorem ev_Ulist (t : ℝ) : ∀ n, IPoly.ev (Ulist n) t = Uk n t
  | 0 => by simp [Ulist, Uk]
  | 1 => by simp [Ulist, Uk]; ring
  | n + 2 => by
    rw [Ulist, Uk, IPoly.ev_add, IPoly.ev_mul, IPoly.ev_smul, ev_Ulist t (n + 1), ev_Ulist t n]
    simp; ring

/-- `hⁿ (h² - 1)ⁱ` as an integer coefficient list. -/
def hList (n i : ℕ) : List ℤ := IPoly.mul (IPoly.pow [0, 1] n) (IPoly.pow [-1, 0, 1] i)

theorem ev_hList (n i : ℕ) (h : ℝ) : IPoly.ev (hList n i) h = h ^ n * (h ^ 2 - 1) ^ i := by
  simp only [hList, IPoly.ev_mul, IPoly.ev_pow, IPoly.ev_cons, IPoly.ev_nil]
  push_cast; ring

/-- The terms of `-27720 q · 𝒦(h² - 1, k² - 1, t) · h⁴ k⁴`. -/
def kTerms (mats : List (List (List ℤ))) : List Term :=
  (List.range mats.length).flatMap fun n =>
    (List.range ((mats.getD 0 []).length - 1)).flatMap fun i =>
      (List.range ((mats.getD 0 []).length - 1)).map fun j =>
        (-(ent mats n i j) * ((27720 / (n + 1) : ℕ) : ℤ), hList n i, hList n j, Ulist n)

theorem Terms.ev_flatMap {α : Type*} (L : List α) (f : α → List Term) (z : Fin 3 → ℝ) :
    Terms.ev (L.flatMap f) z = (L.map fun a => Terms.ev (f a) z).sum := by
  induction L with
  | nil => simp [Terms.ev]
  | cons a L ih =>
    simp only [Terms.ev, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

theorem cast_lcm_div {n : ℕ} (hn : n ≤ 10) :
    (((27720 / (n + 1) : ℕ) : ℤ) : ℝ) = 27720 / (n + 1) := by
  have hd : (n + 1) ∣ 27720 := by interval_cases n <;> norm_num
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Int.cast_natCast, Nat.cast_div hd hne]
  push_cast; ring

/-- The sum-of-products form of the kernel. -/
theorem ev_kTerms {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (t : ℝ) :
    Terms.ev (kTerms mats) ![h, k, t] =
      -(27720 * q) * ((radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t * (h ^ 4 * k ^ 4)) := by
  set X := radialOfInt q mats
  have hp1 : X.p + 1 = mats.length := by
    simp only [X, radialOfInt]
    rcases mats with _ | ⟨m, mats⟩
    · simp at hl
    · simp
  have hsq : √((1 + (h ^ 2 - 1)) * (1 + (k ^ 2 - 1))) = h * k := by
    rw [show (1 + (h ^ 2 - 1)) * (1 + (k ^ 2 - 1)) = (h * k) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : 1 + (h ^ 2 - 1) = h ^ 2 := by ring
  have h2 : 1 + (k ^ 2 - 1) = k ^ 2 := by ring
  have hK : X.K (h ^ 2 - 1) (k ^ 2 - 1) t = Kker (ℓ := (mats.getD 0 []).length - 1)
      (mats.length - 1) (fun n => Matrix.of fun i j => (ent mats n i j : ℝ) / q)
      (h ^ 2 - 1) (k ^ 2 - 1) t := rfl
  rw [hK]
  simp only [Kker, bil, vvec, Matrix.of_apply]
  simp only [hsq]
  simp only [h1, h2]
  rw [kTerms, Terms.ev_flatMap, IPoly.sum_map_range, show mats.length = mats.length - 1 + 1 by
    rcases mats with _ | ⟨m, mats⟩
    · simp at hl
    · simp, sum_mul, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn10 : n ≤ 10 := by have := mem_range.1 hn; omega
  rw [Terms.ev_flatMap, IPoly.sum_map_range, ← Fin.sum_univ_eq_sum_range]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Terms.ev, List.map_map, IPoly.sum_map_range, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp, Term.ev, Term.fac, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ev_hList,
    ev_Ulist, Zk]
  rw [Int.cast_mul, Int.cast_neg, cast_lcm_div hn10]
  field_simp
  ring

end D4Packing.Reduction
