/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Bridge for the slices of the pair (26,24), targeting M. Jaswal, "The sphere packing problem in
dimension 4" (2026), certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Moments
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Pair2624Explicit

/-!
# BB7-T2f G3d: the outer-mark moments of the (26,24) slices on `𝒰_{ℓ₀,ℓ}`

The slice certificates (`checker/marked/two_class/products.py`, `price_terms`, `step_a_moments`)
carry, besides the moments of `Moments.lean`, two kinds of moment in the marks of the two outer
points (class `1`, indices `i24`, `i25`) that are nonnegative only on the mark set with floors
`𝒰_{ℓ₀,ℓ}` (`Ufl`). Write `U = u₂₄ + u₂₅` and `uv = u₂₄ u₂₅`.

* **Prices** (lem:outermoments (a)): `c (H U − uv − H ℓ)` (`price1`), `c (U − ℓ)(2H − U)`
  (`price2`); the deposit's other seven prices are `clip 1 c H` and `classSq 1 c a` of
  `Moments.lean`. Each is nonnegative on `𝒰_{ℓ₀,ℓ}` for `c ≥ 0` and `ū₁ ≤ H`
  (`price1_nonneg`, `price2_nonneg`): `H U − uv − H ℓ = H (u − ℓ) + u′ (H − u)` with `u ≥ ℓ` the
  larger outer mark.
* **Combined** (lem:outermoments (b)): `E₀ + E₁ U + E₂ U (1 − U) + E₃ Θ₀ + E₄ Θ₁` with
  `Θ_r = Σ_{r_i = r} u_i (ū_r − u_i)` (`combined`). For `E₃, E₄ ≥ 0` and `E₂ + E₃ + E₄ ≥ 0` it is
  at least each of the concave quadratics `Comb.G k σ U` of `U` (`le_combined`): `Θ₀` is at least
  `(t − k ū₀)((k + 1) ū₀ − t)`, `t = 1 − U`, for every integer `k` (`vert_le_sum`, the deposit's
  `ρ`), and `Θ₁ = ū₁ U − y² − (U − y)² + 2 (u − y)(u′ − y)` is at least its value at
  `y = ℓ₀` (`σ = false`) and at `y = U − ū₁` (`σ = true`) (the deposit's `φ`). A concave quadratic
  is nonnegative between two points where it is (`G_nonneg_between`), so the deposit's test of `g`
  at the breakpoints becomes a finite chain of rational inequalities (`Chain`), and
  `combined_nonneg` concludes on all of `𝒰_{ℓ₀,ℓ}` (where `ℓ₀ + ℓ ≤ U ≤ 2 ū₁`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.Prices

open Finset D4Packing.MarkedBridge D4Packing.CasePairs D4Packing.CasePairsData

/-! ### Class sums on `Fin 26` -/

theorem filter_one : (univ.filter fun i : Fin 26 => cls26 i = 1) = {i24, i25} := by decide

theorem i24_ne_i25 : i24 ≠ i25 := by decide

theorem ucl_one (f : Fin 26 → ℝ) : ucl cls26 f 1 = f i24 + f i25 := by
  have e := Finset.sum_filter (s := (univ : Finset (Fin 26))) (fun i => cls26 i = 1) f
  rw [filter_one, sum_pair i24_ne_i25] at e
  unfold ucl
  convert e.symm using 2
  split_ifs <;> rfl

theorem ucl_zero_add_one (f : Fin 26 → ℝ) : ucl cls26 f 0 + ucl cls26 f 1 = ∑ i, f i := by
  unfold ucl
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Fin.exists_fin_two.mp ⟨cls26 i, rfl⟩ with h | h <;> simp [h]

theorem ucl_zero_filter (f : Fin 26 → ℝ) :
    ucl cls26 f 0 = ∑ i ∈ univ.filter (fun i : Fin 26 => cls26 i = 0), f i := by
  unfold ucl
  convert (Finset.sum_filter (s := (univ : Finset (Fin 26))) (fun i => cls26 i = 0) f).symm
    using 2
  split_ifs <;> rfl

section marks

variable {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {u : Fin 26 → ℝ}

theorem ufl_U_le (hu : u ∈ Ufl h ℓ0 ℓ) : u i24 + u i25 ≤ 2 * h 1 := by
  have h1 := (hu.1.1 i24).2
  have h2 := (hu.1.1 i25).2
  rw [cls26_24] at h1; rw [cls26_25] at h2
  linarith

theorem ufl_U_ge (hu : u ∈ Ufl h ℓ0 ℓ) : ℓ0 + ℓ ≤ u i24 + u i25 := by
  have hm := hu.2.1
  have hM := hu.2.2
  rcases le_total (u i24) (u i25) with h | h
  · rw [min_eq_left h] at hm; rw [max_eq_right h] at hM; linarith
  · rw [min_eq_right h] at hm; rw [max_eq_left h] at hM; linarith

theorem ufl_U0 (hu : u ∈ Ufl h ℓ0 ℓ) : ucl cls26 u 0 = 1 - (u i24 + u i25) := by
  have := ucl_zero_add_one u
  rw [ucl_one, hu.1.2] at this
  linarith

/-- `Θ₀ ≥ (t − k ū₀)((k + 1) ū₀ − t)` with `t = 1 − U`, for every integer `k`. -/
theorem theta0_ge (hu : u ∈ Ufl h ℓ0 ℓ) (k : ℤ) :
    ((1 - (u i24 + u i25)) - k * h 0) * ((k + 1) * h 0 - (1 - (u i24 + u i25))) ≤
      h 0 * ucl cls26 u 0 - ucl cls26 (fun i => u i ^ 2) 0 := by
  have hv := ClassPoly2.vert_le_sum (h 0) u (univ.filter fun i : Fin 26 => cls26 i = 0) (fun i hi => by
    have := (hu.1.1 i)
    rw [(mem_filter.mp hi).2] at this
    exact this) k
  rw [← ucl_zero_filter, ufl_U0 hu] at hv
  have e : ∑ i ∈ univ.filter (fun i : Fin 26 => cls26 i = 0), u i * (h 0 - u i) =
      h 0 * ucl cls26 u 0 - ucl cls26 (fun i => u i ^ 2) 0 := by
    rw [ucl_zero_filter, ucl_zero_filter, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [← e]; exact hv

end marks

/-! ### The prices (lem:outermoments (a)) -/

/-- `c (H U − uv − H ℓ)`. -/
def price1 (c H l : ℚ) : ClassPoly2 (Fin 2) :=
  ClassPoly2.classForm (-(c * H * l)) (fun q => if q = 1 then c * H else 0)
    (fun q q' => if q = 1 ∧ q' = 1 then -c / 2 else 0) (fun q => if q = 1 then c / 2 else 0)

/-- `c (U − ℓ)(2H − U)`. -/
def price2 (c H l : ℚ) : ClassPoly2 (Fin 2) :=
  ClassPoly2.classForm (-(2 * c * H * l)) (fun q => if q = 1 then c * (2 * H + l) else 0)
    (fun q q' => if q = 1 ∧ q' = 1 then -c else 0) (fun _ => 0)

section prices

variable (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ)

theorem eval_price1 (c H l : ℚ) (u : Fin 26 → ℝ) :
    (price1 c H l).eval (bentSys h ℓ0 ℓ b w γ) u =
      (c : ℝ) * (H * (u i24 + u i25) - u i24 * u i25 - H * l) := by
  unfold price1
  rw [ClassPoly2.eval_classForm]
  simp only [Fin.sum_univ_two, Fin.isValue]
  change _ + (_ * ucl cls26 u 0 + _ * ucl cls26 u 1)
    + ((_ * ucl cls26 u 0 * ucl cls26 u 0 + _ * ucl cls26 u 0 * ucl cls26 u 1)
      + (_ * ucl cls26 u 1 * ucl cls26 u 0 + _ * ucl cls26 u 1 * ucl cls26 u 1))
    + (_ * ucl cls26 (fun i => u i ^ 2) 0 + _ * ucl cls26 (fun i => u i ^ 2) 1) = _
  rw [ucl_one, ucl_one]
  simp
  ring

theorem eval_price2 (c H l : ℚ) (u : Fin 26 → ℝ) :
    (price2 c H l).eval (bentSys h ℓ0 ℓ b w γ) u =
      (c : ℝ) * ((u i24 + u i25 - l) * (2 * H - (u i24 + u i25))) := by
  unfold price2
  rw [ClassPoly2.eval_classForm]
  simp only [Fin.sum_univ_two, Fin.isValue]
  change _ + (_ * ucl cls26 u 0 + _ * ucl cls26 u 1)
    + ((_ * ucl cls26 u 0 * ucl cls26 u 0 + _ * ucl cls26 u 0 * ucl cls26 u 1)
      + (_ * ucl cls26 u 1 * ucl cls26 u 0 + _ * ucl cls26 u 1 * ucl cls26 u 1))
    + (_ * ucl cls26 (fun i => u i ^ 2) 0 + _ * ucl cls26 (fun i => u i ^ 2) 1) = _
  rw [ucl_one]
  simp
  ring

/-- **The first price is nonnegative on `𝒰_{ℓ₀,ℓ}`.** -/
theorem price1_nonneg {c H l : ℚ} (hc : 0 ≤ c) (hH : h 1 ≤ H) (hl : (l : ℝ) = ℓ) :
    ∀ u ∈ (bentSys h ℓ0 ℓ b w γ).U, 0 ≤ (price1 c H l).eval (bentSys h ℓ0 ℓ b w γ) u := by
  intro u hu
  change u ∈ Ufl h ℓ0 ℓ at hu
  rw [eval_price1]
  refine mul_nonneg (by exact_mod_cast hc) ?_
  have a1 := hu.1.1 i24
  have a2 := hu.1.1 i25
  rw [cls26_24] at a1; rw [cls26_25] at a2
  have hM := hu.2.2
  rw [hl]
  rcases le_total (u i24) (u i25) with h' | h'
  · rw [max_eq_right h'] at hM
    nlinarith [mul_nonneg a1.1 (sub_nonneg.mpr (a2.2.trans hH))]
  · rw [max_eq_left h'] at hM
    nlinarith [mul_nonneg a2.1 (sub_nonneg.mpr (a1.2.trans hH))]

/-- **The second price is nonnegative on `𝒰_{ℓ₀,ℓ}`.** -/
theorem price2_nonneg {c H l : ℚ} (hc : 0 ≤ c) (hH : h 1 ≤ H) (hl : (l : ℝ) = ℓ) :
    ∀ u ∈ (bentSys h ℓ0 ℓ b w γ).U, 0 ≤ (price2 c H l).eval (bentSys h ℓ0 ℓ b w γ) u := by
  intro u hu
  change u ∈ Ufl h ℓ0 ℓ at hu
  rw [eval_price2]
  refine mul_nonneg (by exact_mod_cast hc) (mul_nonneg ?_ ?_)
  · have a1 := (hu.1.1 i24).1
    have a2 := (hu.1.1 i25).1
    have hM := hu.2.2
    rw [hl]
    rcases le_total (u i24) (u i25) with h' | h'
    · rw [max_eq_right h'] at hM; linarith
    · rw [max_eq_left h'] at hM; linarith
  · have := ufl_U_le hu; linarith

end prices

/-! ### The combined moment (lem:outermoments (b)) -/

/-- The data of the combined moment: `E₀, …, E₄`, the mark bounds `ū₀`, `ū₁` and the floor `ℓ₀`. -/
structure Comb where
  E0 : ℚ
  E1 : ℚ
  E2 : ℚ
  E3 : ℚ
  E4 : ℚ
  h0 : ℚ
  h1 : ℚ
  l0 : ℚ

namespace Comb

variable (c : Comb)

/-- `E₀ + E₁ U + E₂ U (1 − U) + E₃ Θ₀ + E₄ Θ₁`, `Θ_r = ū_r U_r − S_r`. -/
def mom : ClassPoly2 (Fin 2) :=
  ClassPoly2.classForm c.E0 (fun q => if q = 0 then c.E3 * c.h0 else c.E1 + c.E2 + c.E4 * c.h1)
    (fun q q' => if q = 1 ∧ q' = 1 then -c.E2 else 0) (fun q => if q = 0 then -c.E3 else -c.E4)

/-- The lower bound for `Θ₁` at `y = ℓ₀` (`σ = false`) or `y = U − ū₁` (`σ = true`). -/
def psi (σ : Bool) (U : ℚ) : ℚ :=
  if σ then c.h1 * U - (U - c.h1) ^ 2 - c.h1 ^ 2 else c.h1 * U - c.l0 ^ 2 - (U - c.l0) ^ 2

/-- The concave quadratic `E₀ + E₁ U + E₂ U (1 − U) + E₃ ρ_k(1 − U) + E₄ ψ_σ(U)`. -/
def G (k : ℤ) (σ : Bool) (U : ℚ) : ℚ :=
  c.E0 + c.E1 * U + c.E2 * U * (1 - U)
    + c.E3 * (((1 - U) - k * c.h0) * ((k + 1) * c.h0 - (1 - U))) + c.E4 * c.psi σ U

/-- `ψ_σ` over the reals. -/
noncomputable def psiR (σ : Bool) (U : ℝ) : ℝ :=
  if σ then c.h1 * U - (U - c.h1) ^ 2 - c.h1 ^ 2 else c.h1 * U - c.l0 ^ 2 - (U - c.l0) ^ 2

/-- `G` over the reals. -/
noncomputable def GR (k : ℤ) (σ : Bool) (U : ℝ) : ℝ :=
  c.E0 + c.E1 * U + c.E2 * U * (1 - U)
    + c.E3 * (((1 - U) - k * c.h0) * ((k + 1) * c.h0 - (1 - U))) + c.E4 * c.psiR σ U

theorem GR_cast (k : ℤ) (σ : Bool) (U : ℚ) : c.GR k σ U = (c.G k σ U : ℝ) := by
  unfold GR G psiR psi
  cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring

/-- **A concave quadratic is nonnegative between two points where it is.** -/
theorem G_nonneg_between (hE : 0 ≤ c.E2 + c.E3 + c.E4) (k : ℤ) (σ : Bool) {lo hi U : ℝ}
    (h1 : lo ≤ U) (h2 : U ≤ hi) (hlo : 0 ≤ c.GR k σ lo) (hhi : 0 ≤ c.GR k σ hi) :
    0 ≤ c.GR k σ U := by
  have hE' : (0 : ℝ) ≤ c.E2 + c.E3 + c.E4 := by exact_mod_cast hE
  have key : (hi - lo) * c.GR k σ U = (hi - U) * c.GR k σ lo + (U - lo) * c.GR k σ hi
      + (c.E2 + c.E3 + c.E4) * ((U - lo) * (hi - U) * (hi - lo)) := by
    unfold GR psiR
    cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have : U = lo := le_antisymm (he ▸ h2) h1
    rw [this]; exact hlo
  · have hpos : 0 < hi - lo := sub_pos.mpr hlt
    have : 0 ≤ (hi - lo) * c.GR k σ U := by
      rw [key]
      have := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) hpos.le
      positivity
    by_contra hn
    have hn := lt_of_not_ge hn
    nlinarith [mul_neg_of_pos_of_neg hpos hn]

/-- A chain of breakpoints `a = b₀ ≤ b₁ ≤ … ≤ b_n`, with a piece `(k, σ)` on each step at whose
ends `G k σ` is nonnegative. -/
def Chain : ℚ → List (ℤ × Bool × ℚ) → Prop
  | _, [] => True
  | a, (k, σ, b) :: L => a ≤ b ∧ 0 ≤ c.G k σ a ∧ 0 ≤ c.G k σ b ∧ Chain b L

/-- The last breakpoint of a chain. -/
def last : ℚ → List (ℤ × Bool × ℚ) → ℚ
  | a, [] => a
  | _, (_, _, b) :: L => last b L

theorem chain_cover (hE : 0 ≤ c.E2 + c.E3 + c.E4) :
    ∀ (L : List (ℤ × Bool × ℚ)) (a : ℚ), L ≠ [] → c.Chain a L → ∀ U : ℝ, (a : ℝ) ≤ U →
      U ≤ (last a L : ℝ) → ∃ k σ, 0 ≤ c.GR k σ U
  | [], _, hL, _, _, _, _ => absurd rfl hL
  | (k, σ, b) :: L, a, _, hch, U, ha, hU => by
    obtain ⟨-, h1, h2, h3⟩ := hch
    rcases le_or_gt U b with hb | hb
    · refine ⟨k, σ, c.G_nonneg_between hE k σ ha hb ?_ ?_⟩
      · rw [GR_cast]; exact_mod_cast h1
      · rw [GR_cast]; exact_mod_cast h2
    · rcases L with _ | ⟨p, L⟩
      · exact absurd hU (by simp only [last]; exact not_le.mpr hb)
      · exact chain_cover hE (p :: L) b (List.cons_ne_nil _ _) h3 U hb.le hU

end Comb

section combined

variable (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ)

theorem eval_combined (c : Comb) (u : Fin 26 → ℝ) :
    c.mom.eval (bentSys h ℓ0 ℓ b w γ) u = c.E0 + c.E1 * ucl cls26 u 1
      + c.E2 * ucl cls26 u 1 * (1 - ucl cls26 u 1)
      + c.E3 * (c.h0 * ucl cls26 u 0 - ucl cls26 (fun i => u i ^ 2) 0)
      + c.E4 * (c.h1 * ucl cls26 u 1 - ucl cls26 (fun i => u i ^ 2) 1) := by
  unfold Comb.mom
  rw [ClassPoly2.eval_classForm]
  simp only [Fin.sum_univ_two, Fin.isValue]
  change _ + (_ * ucl cls26 u 0 + _ * ucl cls26 u 1)
    + ((_ * ucl cls26 u 0 * ucl cls26 u 0 + _ * ucl cls26 u 0 * ucl cls26 u 1)
      + (_ * ucl cls26 u 1 * ucl cls26 u 0 + _ * ucl cls26 u 1 * ucl cls26 u 1))
    + (_ * ucl cls26 (fun i => u i ^ 2) 0 + _ * ucl cls26 (fun i => u i ^ 2) 1) = _
  simp
  ring

/-- `Θ₁` is at least `ψ_σ(U)` on `𝒰_{ℓ₀,ℓ}`. -/
theorem psi_le (c : Comb) (hh1 : h 1 = c.h1) (hl0 : ℓ0 = c.l0) (σ : Bool) {u : Fin 26 → ℝ}
    (hu : u ∈ Ufl h ℓ0 ℓ) :
    c.psiR σ (u i24 + u i25) ≤ c.h1 * ucl cls26 u 1 - ucl cls26 (fun i => u i ^ 2) 1 := by
  rw [ucl_one, ucl_one]
  have a1 := hu.1.1 i24
  have a2 := hu.1.1 i25
  rw [cls26_24, hh1] at a1; rw [cls26_25, hh1] at a2
  have m1 := ufl_floor hu cls26_24
  have m2 := ufl_floor hu cls26_25
  rw [hl0] at m1 m2
  unfold Comb.psiR
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    nlinarith [mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr m2)]
  · simp only [↓reduceIte]
    nlinarith [mul_nonneg (sub_nonneg.mpr a1.2) (sub_nonneg.mpr a2.2)]

/-- **The combined moment is at least each `G k σ`** on `𝒰_{ℓ₀,ℓ}`. -/
theorem le_combined (c : Comb) (hE3 : 0 ≤ c.E3) (hE4 : 0 ≤ c.E4) (hh0 : h 0 = c.h0)
    (hh1 : h 1 = c.h1) (hl0 : ℓ0 = c.l0) (k : ℤ) (σ : Bool) {u : Fin 26 → ℝ}
    (hu : u ∈ Ufl h ℓ0 ℓ) :
    c.GR k σ (u i24 + u i25) ≤ c.mom.eval (bentSys h ℓ0 ℓ b w γ) u := by
  rw [eval_combined]
  have t0 := theta0_ge hu k
  rw [hh0] at t0
  have t1 := psi_le h ℓ0 ℓ c hh1 hl0 σ hu
  have e1 := ucl_one u
  have e0 := ufl_U0 hu
  rw [e0] at t0 ⊢
  rw [e1] at t1 ⊢
  unfold Comb.GR
  have hE3' : (0 : ℝ) ≤ c.E3 := by exact_mod_cast hE3
  have hE4' : (0 : ℝ) ≤ c.E4 := by exact_mod_cast hE4
  nlinarith [mul_le_mul_of_nonneg_left t0 hE3', mul_le_mul_of_nonneg_left t1 hE4']

/-- **The combined moment is nonnegative on `𝒰_{ℓ₀,ℓ}`** (lem:outermoments (b)), from
`E₃, E₄ ≥ 0`, `E₂ + E₃ + E₄ ≥ 0` and a chain of breakpoints from at most `ℓ₀ + ℓ` to at least
`2 ū₁`. -/
theorem combined_nonneg (c : Comb) (hE3 : 0 ≤ c.E3) (hE4 : 0 ≤ c.E4)
    (hE : 0 ≤ c.E2 + c.E3 + c.E4) (hh0 : h 0 = c.h0) (hh1 : h 1 = c.h1) (hl0 : ℓ0 = c.l0)
    (a : ℚ) (L : List (ℤ × Bool × ℚ)) (hL : L ≠ []) (hch : c.Chain a L)
    (ha : (a : ℝ) ≤ ℓ0 + ℓ) (hlast : 2 * h 1 ≤ Comb.last a L) :
    ∀ u ∈ (bentSys h ℓ0 ℓ b w γ).U, 0 ≤ c.mom.eval (bentSys h ℓ0 ℓ b w γ) u := by
  intro u hu
  change u ∈ Ufl h ℓ0 ℓ at hu
  obtain ⟨k, σ, hk⟩ := c.chain_cover hE L a hL hch (u i24 + u i25)
    (ha.trans (ufl_U_ge hu)) ((ufl_U_le hu).trans hlast)
  exact hk.trans (le_combined h ℓ0 ℓ b w γ c hE3 hE4 hh0 hh1 hl0 k σ hu)

end combined

end D4Packing.CasePairs.T2f.Prices
