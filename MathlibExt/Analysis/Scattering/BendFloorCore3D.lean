/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# The bend floor along a frame geodesic: chart-free core (5d step 6, hbend′)

Row `0` of the frame geodesic equation `vel′ = −Γp(vel, vel)` on a polar cap chart is
`vel₀′ = accel x ρ C B vel` (`BendFloorChart3D.accel_eq`), where

`accel x ρ C B v = 2 B − (2x − x²/ρ + (x²/ρ) C₀₀) v₀² − x (C₀₁ + C₁₀) v₀ v₁ − x (C₀₂ + C₂₀) v₀ v₂`,

`C = chr⁰` is the normal row of the Christoffel symbols of the pulled-back metric, and
`B = bendForm(a1C, a2C, bC)(v₁, v₂)` is the centre bend form of #1783.

* `accel_ge`: with `|C i j| ≤ X0`, `0 ≤ x ≤ ρ` and a bend floor `B ≥ k (v₁² + v₂²)`,
  `accel ≥ 2k |μ|² − x (2 + 3 X0) ‖v‖²` (`μ = (v₁, v₂)`): the normal and cross terms are `O(x)`.
* `accel_floor`: if moreover `v₀² ≤ Λ²`, `|μ|² ≥ m` and the height is small,
  `x (2 + 3 X0) (m + Λ²) ≤ k m`, then `accel ≥ k m`.
* `approach_lower` (barrier): if `u` is continuous and `u′ ≥ κ > 0` wherever `L ≤ u ≤ 0`, and
  `L ≤ u 0`, `L ≤ 0`, then `u ≥ L` on `[0, T]`. The derivative is asked only at those times, so a
  chart where the geodesic equation holds only on the region can use it.
* `approach_floor`: the combination in the `hbend′` form of REVIEW_1791_WITNESS_SECOND F1:
  `∀ t ∈ [0, T], u t ≤ 0 → κ ≤ u′ t`, with `L = min (u 0) 0 ≥ −Λ`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology

noncomputable section

namespace MathlibExt.Analysis.Scattering.BendFloorCore3D

/-- Row `0` of `−Γp(v, v)` in the scattering frame of a polar cap chart, written with the height
`x`, the polar radius `ρ`, the normal Christoffel row `C = chr⁰` and the bend value `B`. -/
def accel (x ρ : ℝ) (C : Fin 3 → Fin 3 → ℝ) (B : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  2 * B - (2 * x - x ^ 2 / ρ + x ^ 2 / ρ * C 0 0) * v 0 ^ 2
    - x * (C 0 1 + C 1 0) * v 0 * v 1 - x * (C 0 2 + C 2 0) * v 0 * v 2

/-- The error constant `2 + 3 X0` of the normal and cross terms. -/
def errC (X0 : ℝ) : ℝ := 2 + 3 * X0

lemma errC_pos {X0 : ℝ} (hX0 : 0 ≤ X0) : 0 < errC X0 := by unfold errC; linarith

/-- `0 ≤ x²/ρ ≤ x` for `0 ≤ x ≤ ρ`. -/
lemma sq_div_le {x ρ : ℝ} (hx : 0 ≤ x) (hxρ : x ≤ ρ) : 0 ≤ x ^ 2 / ρ ∧ x ^ 2 / ρ ≤ x := by
  rcases eq_or_lt_of_le (hx.trans hxρ) with hρ | hρ
  · rw [← hρ]; simp [hx]
  · refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hρ]; nlinarith

/-- **The normal and cross terms are `O(x)`**:
`accel ≥ 2k (v₁² + v₂²) − x (2 + 3 X0)(v₀² + v₁² + v₂²)`. -/
theorem accel_ge {x ρ X0 k B : ℝ} {C : Fin 3 → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (hx : 0 ≤ x) (hxρ : x ≤ ρ) (hC : ∀ i j, |C i j| ≤ X0)
    (hB : k * (v 1 ^ 2 + v 2 ^ 2) ≤ B) :
    2 * k * (v 1 ^ 2 + v 2 ^ 2) - x * errC X0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤
      accel x ρ C B v := by
  obtain ⟨hq0, hqx⟩ := sq_div_le hx hxρ
  set q := x ^ 2 / ρ
  have hX0 : 0 ≤ X0 := (abs_nonneg _).trans (hC 0 0)
  -- the `v₀²` term
  have h00 : q * C 0 0 * v 0 ^ 2 ≤ x * X0 * v 0 ^ 2 := by
    have h1 : C 0 0 ≤ X0 := (le_abs_self _).trans (hC 0 0)
    have h2 : q * C 0 0 ≤ q * X0 := mul_le_mul_of_nonneg_left h1 hq0
    have h3 : q * X0 ≤ x * X0 := mul_le_mul_of_nonneg_right hqx hX0
    nlinarith [sq_nonneg (v 0)]
  -- a cross term: `|c v₀ vⱼ| ≤ X0 (v₀² + vⱼ²)` for `|c| ≤ 2 X0`
  have hcross : ∀ j : Fin 3, x * (C 0 j + C j 0) * v 0 * v j ≤
      x * X0 * (v 0 ^ 2 + v j ^ 2) := by
    intro j
    have hs : |C 0 j + C j 0| ≤ 2 * X0 := by
      have := abs_add_le (C 0 j) (C j 0); linarith [hC 0 j, hC j 0]
    have hab : |v 0 * v j| * 2 ≤ v 0 ^ 2 + v j ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|v 0| - |v j|), sq_abs (v 0), sq_abs (v j)]
    have e1 : (C 0 j + C j 0) * (v 0 * v j) ≤ |C 0 j + C j 0| * |v 0 * v j| := by
      rw [← abs_mul]; exact le_abs_self _
    have e2 : |C 0 j + C j 0| * |v 0 * v j| ≤ 2 * X0 * |v 0 * v j| :=
      mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    have e3 : (C 0 j + C j 0) * (v 0 * v j) ≤ X0 * (v 0 ^ 2 + v j ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hab hX0]
    have := mul_le_mul_of_nonneg_left e3 hx
    linarith [show x * (C 0 j + C j 0) * v 0 * v j = x * ((C 0 j + C j 0) * (v 0 * v j)) by ring]
  have h1 := hcross 1
  have h2 := hcross 2
  have hd : (2 * x - q) * v 0 ^ 2 ≤ 2 * x * v 0 ^ 2 := by nlinarith [sq_nonneg (v 0)]
  have hμ : 0 ≤ v 1 ^ 2 + v 2 ^ 2 := by positivity
  unfold accel errC
  nlinarith [mul_nonneg hx hX0, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
    mul_nonneg (mul_nonneg hx hX0) (sq_nonneg (v 0))]

/-- **The bend floor at a point**: for `v₀² ≤ Λ²`, `v₁² + v₂² ≥ m` and the smallness
`x (2 + 3 X0)(m + Λ²) ≤ k m`, the normal acceleration is at least `k m`. -/
theorem accel_floor {x ρ X0 k B m Λ : ℝ} {C : Fin 3 → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (hx : 0 ≤ x) (hxρ : x ≤ ρ) (hC : ∀ i j, |C i j| ≤ X0)
    (hB : k * (v 1 ^ 2 + v 2 ^ 2) ≤ B) (hm : 0 < m) (hμ : m ≤ v 1 ^ 2 + v 2 ^ 2)
    (hv0 : v 0 ^ 2 ≤ Λ ^ 2) (hsmall : x * errC X0 * (m + Λ ^ 2) ≤ k * m) :
    k * m ≤ accel x ρ C B v := by
  have hX0 : 0 ≤ X0 := (abs_nonneg _).trans (hC 0 0)
  have hE := errC_pos hX0
  have hge := accel_ge hx hxρ hC hB
  set e := x * errC X0
  have he0 : 0 ≤ e := mul_nonneg hx hE.le
  -- `e ≤ k`, from the smallness
  have hek : e ≤ k := by
    have : e * m ≤ k * m := by nlinarith [sq_nonneg Λ]
    exact le_of_mul_le_mul_right this hm
  have h1 : (2 * k - e) * m ≤ (2 * k - e) * (v 1 ^ 2 + v 2 ^ 2) :=
    mul_le_mul_of_nonneg_left hμ (by linarith)
  have h2 : e * v 0 ^ 2 ≤ e * Λ ^ 2 := mul_le_mul_of_nonneg_left hv0 he0
  nlinarith

/-- **The barrier.** If `u` is continuous, `L ≤ u 0`, `L ≤ 0`, and `u` has a derivative `≥ κ > 0`
at every time of `[0, T)` where `L ≤ u ≤ 0`, then `u ≥ L` on `[0, T]`. -/
theorem approach_lower {u a : ℝ → ℝ} {T κ L : ℝ} (hκ : 0 < κ) (hu : Continuous u)
    (hder : ∀ t ∈ Ico 0 T, L ≤ u t → u t ≤ 0 → HasDerivAt u (a t) t)
    (hfl : ∀ t ∈ Ico 0 T, L ≤ u t → u t ≤ 0 → κ ≤ a t) (h0 : L ≤ u 0) (hL : L ≤ 0) :
    ∀ t ∈ Icc 0 T, L ≤ u t := by
  set s : Set ℝ := {t | L ≤ u t}
  have hs : IsClosed (s ∩ Icc 0 T) :=
    (isClosed_le continuous_const hu).inter isClosed_Icc
  have hsub := IsClosed.Icc_subset_of_forall_mem_nhdsWithin hs h0 ?_
  · exact fun t ht => hsub ht
  rintro t ⟨hts, htI⟩
  change L ≤ u t at hts
  rcases eq_or_lt_of_le hts with heq | hlt
  · -- touching point: `u t = L ≤ 0`, so `u′ t ≥ κ > 0` and `u > L` just after `t`
    have hd := hder t htI hts (heq ▸ hL)
    have hk := hfl t htI hts (heq ▸ hL)
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono t fun z (hz : z ∈ Ioi t) =>
        show z ∈ ({t}ᶜ : Set ℝ) from ne_of_gt hz)
    have hev : ∀ᶠ z in 𝓝[>] t, 0 < slope u t z :=
      hslope.eventually (lt_mem_nhds (hκ.trans_le hk))
    filter_upwards [hev, self_mem_nhdsWithin] with z hz (hzt : t < z)
    change L ≤ u z
    rw [slope_def_field] at hz
    have hpos : 0 < u z - u t := by
      have := (div_pos_iff.1 hz)
      rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact absurd h2 (not_lt.2 (sub_nonneg.2 hzt.le))
    linarith
  · -- interior point: continuity
    have hev : ∀ᶠ z in 𝓝 t, L < u z := hu.continuousAt.eventually (lt_mem_nhds hlt)
    filter_upwards [nhdsWithin_le_nhds hev] with z hz
    exact hz.le

/-- **`hbend′` from a floor on the approach phase.** If `u` is continuous, `|u 0| ≤ Λ`, and at
every time of `[0, T]` with `−Λ ≤ u ≤ 0` the derivative exists and is `≥ κ > 0`, then
`u` never goes below `min (u 0) 0`, and `∀ t ∈ [0, T], u t ≤ 0 → κ ≤ u′ t` and `u t ² ≤ Λ²`. -/
theorem approach_floor {u a : ℝ → ℝ} {T κ Λ : ℝ} (hκ : 0 < κ) (hu : Continuous u)
    (hder : ∀ t ∈ Icc 0 T, -Λ ≤ u t → u t ≤ 0 → HasDerivAt u (a t) t)
    (hfl : ∀ t ∈ Icc 0 T, -Λ ≤ u t → u t ≤ 0 → κ ≤ a t) (h0 : |u 0| ≤ Λ) :
    ∀ t ∈ Icc 0 T, u t ≤ 0 → -Λ ≤ u t ∧ κ ≤ a t := by
  have hL : min (u 0) 0 ≤ 0 := min_le_right _ _
  have hLΛ : -Λ ≤ min (u 0) 0 := le_min (neg_le_of_abs_le h0) (by linarith [abs_nonneg (u 0)])
  have hlow := approach_lower (L := min (u 0) 0) hκ hu
    (fun t ht h1 h2 => hder t (Ico_subset_Icc_self ht) (hLΛ.trans h1) h2)
    (fun t ht h1 h2 => hfl t (Ico_subset_Icc_self ht) (hLΛ.trans h1) h2) (min_le_left _ _) hL
  intro t ht ht0
  have h1 : -Λ ≤ u t := hLΛ.trans (hlow t ht)
  exact ⟨h1, hfl t ht h1 ht0⟩

end MathlibExt.Analysis.Scattering.BendFloorCore3D
