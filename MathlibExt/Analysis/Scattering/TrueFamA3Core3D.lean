/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# A3 from a bend floor: the face `x = 0` is not reached (5d step 6, W2)

The ODE comparison behind the miss condition A3 (REVIEW_1791_WITNESS W2), chart-free. On a polar
cap chart the normal frame vector is `V₀ = (x²/ρ) e₀` and `x = s₀ (e^{w₀} - 1)`, so along any curve
with frame velocity `(λ, ·, ·)` the height obeys `x' = x² λ` (`TrueFamA3Chart3D`). If the normal
frame velocity has a bend floor `λ' ≥ κ > 0` on the approach phase `λ < 0`, then `(1/x)' = -λ` gives
`1/x + min(λ, 0)²/(2κ)` is nonincreasing, so `1/x(t) ≤ 1/x(0) + Λ²/(2κ)` for `|λ(0)| ≤ Λ`, and

`x(t) ≥ (1/x(0) + Λ²/(2κ))⁻¹ > 0`

on the whole time interval (`xfloor_of_bend`, `xfloor_of_bend_neg`). Plain positivity on a finite
interval is automatic from `x' = x² λ` (`1/x = 1/x(0) - ∫ λ` stays finite); the content of the floor
is that the bound does not depend on `T`: a kept launch stays at height `≥ (1/x(0) + Λ²/(2κ))⁻¹`
for as long as the chart is used. No smallness of `η` enters here; it enters only in proving the
floor `λ' ≥ κ` from the class's bend bound (the `O(‖Γ‖ x ρ)` deviation against the bend).

Route: `HANDOFF_FAMILY.md` (herglotz-d1/t3-scat-4f/5d/step6). No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace MathlibExt.Analysis.Scattering.TrueFamA3Core3D

variable {x lam lam' : ℝ → ℝ} {T κ Λ : ℝ}

/-- The floor constant `(1/x₀ + Λ²/(2κ))⁻¹`. -/
def floorC (x₀ κ Λ : ℝ) : ℝ := (x₀⁻¹ + Λ ^ 2 / (2 * κ))⁻¹

lemma floorC_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (hκ : 0 < κ) (Λ : ℝ) : 0 < floorC x₀ κ Λ :=
  inv_pos.2 (by positivity)

/-- `s ↦ min s 0 ^ 2` is `C¹` with derivative `2 min s 0`. -/
lemma hasDerivAt_minSq (s : ℝ) : HasDerivAt (fun u : ℝ => min u 0 ^ 2) (2 * min s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have he : (fun u : ℝ => min u 0 ^ 2) =ᶠ[𝓝 s] fun u => u ^ 2 := by
      filter_upwards [Iio_mem_nhds h] with u hu
      rw [min_eq_left (le_of_lt hu)]
    rw [min_eq_left h.le]
    exact ((hasDerivAt_pow 2 s).congr_deriv (by ring)).congr_of_eventuallyEq he
  · subst h
    rw [min_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [min_self, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun u : ℝ => u ^ 2) ?_
      (Asymptotics.isLittleO_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    rcases le_total u 0 with hu | hu
    · rw [min_eq_left hu]
    · rw [min_eq_right hu, sq, zero_mul]; positivity
  · have he : (fun u : ℝ => min u 0 ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      rw [min_eq_right (le_of_lt hu)]
      norm_num
    rw [min_eq_right h.le, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he

lemma minSq_le {l Λ : ℝ} (hΛ : |l| ≤ Λ) : min l 0 ^ 2 ≤ Λ ^ 2 := by
  have ha := abs_le.1 hΛ
  rcases le_total l 0 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith [abs_nonneg l]

section Forward

/- The floor is asked only on the approach phase `λ < 0`: along a geodesic `λ' ≈ II(μ, μ)` with
`|μ|² ≈ E - λ²`, so `λ' → 0` as `λ → √E` and a floor on all of `[0, T]` fails for long ranges
(REVIEW_1791_WITNESS_SECOND F1). After the approach phase `(1/x)' = -λ ≤ 0`. -/
variable (hκ : 0 < κ)
  (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (x t ^ 2 * lam t) t)
  (hl : ∀ t ∈ Icc 0 T, HasDerivAt lam (lam' t) t)
  (hbend : ∀ t ∈ Icc 0 T, lam t < 0 → κ ≤ lam' t)
  (hx0 : 0 < x 0) (hΛ : |lam 0| ≤ Λ)

include hκ hx hl hbend hΛ in
/-- While `x > 0` on `[0, s]`: `1/x(s) ≤ 1/x(0) + Λ²/(2κ)`. The Lyapunov function is
`1/x + min(λ, 0)²/(2κ)`: its derivative is `λ(λ'/κ - 1) ≤ 0` where `λ < 0`, and `-λ ≤ 0`
elsewhere. -/
lemma inv_le_of_pos {s : ℝ} (hs : s ∈ Icc 0 T) (hpos : ∀ u ∈ Icc 0 s, 0 < x u) :
    (x s)⁻¹ ≤ (x 0)⁻¹ + Λ ^ 2 / (2 * κ) := by
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have hd : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => (x u)⁻¹ + min (lam u) 0 ^ 2 / (2 * κ))
      (-lam u + min (lam u) 0 * lam' u / κ) u := by
    intro u hu
    have h1 := (hx u (hsub hu)).inv (hpos u hu).ne'
    have h2 := ((hasDerivAt_minSq (lam u)).comp u (hl u (hsub hu))).div_const (2 * κ)
    have hx0' : x u ≠ 0 := (hpos u hu).ne'
    refine (h1.add h2).congr_deriv ?_
    field_simp
  have hanti : AntitoneOn (fun u => (x u)⁻¹ + min (lam u) 0 ^ 2 / (2 * κ)) (Icc 0 s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u => -lam u + min (lam u) 0 * lam' u / κ) (convex_Icc 0 s) ?_ ?_ ?_
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hd u (Ioo_subset_Icc_self hu)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := Ioo_subset_Icc_self hu
      by_cases hneg : lam u < 0
      · rw [min_eq_left hneg.le]
        have hb := hbend u (hsub hu') hneg
        have h1 : lam u * lam' u / κ ≤ lam u := by
          rw [div_le_iff₀ hκ]; nlinarith
        linarith
      · rw [min_eq_right (not_lt.1 hneg), zero_mul, zero_div]
        linarith [not_lt.1 hneg]
  have h := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  have hm : min (lam 0) 0 ^ 2 / (2 * κ) ≤ Λ ^ 2 / (2 * κ) := by
    exact div_le_div_of_nonneg_right (minSq_le hΛ) (by positivity)
  have hm0 : 0 ≤ min (lam s) 0 ^ 2 / (2 * κ) := by positivity
  simp only at h
  linarith

include hκ hx hl hbend hx0 hΛ in
/-- **A3 from a bend floor, forward time.** With `x' = x² λ`, the floor `λ' ≥ κ > 0` at the times
of `[0, T]` where `λ < 0`, `x(0) > 0` and `|λ(0)| ≤ Λ`: `x(t) ≥ (1/x(0) + Λ²/(2κ))⁻¹ > 0` on
`[0, T]`. -/
theorem xfloor_of_bend : ∀ t ∈ Icc 0 T, floorC (x 0) κ Λ ≤ x t := by
  -- first: `x > 0` on `[0, T]`
  have hcont : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hC := floorC_pos hx0 hκ Λ
  have hlow : ∀ s ∈ Icc 0 T, (∀ u ∈ Icc 0 s, 0 < x u) → floorC (x 0) κ Λ ≤ x s := by
    intro s hs hpos
    have h := inv_le_of_pos hκ hx hl hbend hΛ hs hpos
    have hxs := hpos s ⟨hs.1, le_rfl⟩
    calc floorC (x 0) κ Λ ≤ ((x s)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hxs) h
      _ = x s := inv_inv _
  have hpos : ∀ t ∈ Icc 0 T, 0 < x t := by
    by_contra hne
    simp only [not_forall, not_lt] at hne
    set Z := Icc 0 T ∩ x ⁻¹' Iic 0 with hZ
    have hZne : Z.Nonempty := by
      obtain ⟨t, ht, hxt⟩ := hne; exact ⟨t, ht, hxt⟩
    have hZc : IsClosed Z := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZb : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
    set t₁ := sInf Z
    have ht₁ : t₁ ∈ Z := hZc.csInf_mem hZne hZb
    have ht₁0 : 0 < t₁ := by
      rcases ht₁.1.1.eq_or_lt with h | h
      · exfalso
        have := ht₁.2
        rw [← h] at this
        exact absurd (show x 0 ≤ 0 from this) (not_le.2 hx0)
      · exact h
    have hbefore : ∀ s ∈ Ioo 0 t₁, floorC (x 0) κ Λ ≤ x s := by
      intro s hs
      refine hlow s ⟨hs.1.le, hs.2.le.trans ht₁.1.2⟩ fun u hu => ?_
      by_contra hu0
      have huZ : u ∈ Z := ⟨⟨hu.1, hu.2.trans (hs.2.le.trans ht₁.1.2)⟩, not_lt.1 hu0⟩
      have := csInf_le hZb huZ
      linarith [hu.2, hs.2]
    have hlim : Tendsto x (𝓝[<] t₁) (𝓝 (x t₁)) :=
      (hx t₁ ht₁.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hge : floorC (x 0) κ Λ ≤ x t₁ :=
      ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁0) fun s hs => hbefore s hs)
    have := ht₁.2
    change x t₁ ≤ 0 at this
    linarith
  intro t ht
  exact hlow t ht fun u hu => hpos u ⟨hu.1, hu.2.trans ht.2⟩

end Forward

/-- **A3 from a bend floor, backward time** (reflect `t ↦ -t`, `λ ↦ -λ(-t)`): the approach phase
is now `λ > 0`, so the floor is asked only there. -/
theorem xfloor_of_bend_neg (hκ : 0 < κ)
    (hx : ∀ t ∈ Icc (-T) 0, HasDerivAt x (x t ^ 2 * lam t) t)
    (hl : ∀ t ∈ Icc (-T) 0, HasDerivAt lam (lam' t) t)
    (hbend : ∀ t ∈ Icc (-T) 0, 0 < lam t → κ ≤ lam' t)
    (hx0 : 0 < x 0) (hΛ : |lam 0| ≤ Λ) :
    ∀ t ∈ Icc (-T) 0, floorC (x 0) κ Λ ≤ x t := by
  have hmem : ∀ t ∈ Icc 0 T, -t ∈ Icc (-T) 0 := fun t ht => ⟨neg_le_neg ht.2, neg_nonpos.2 ht.1⟩
  have h := xfloor_of_bend (x := fun t => x (-t)) (lam := fun t => -lam (-t))
    (lam' := fun t => lam' (-t)) (T := T) hκ
    (fun t ht => by
      have := (hx (-t) (hmem t ht)).scomp t (hasDerivAt_neg t)
      refine this.congr_deriv ?_
      simp only [smul_eq_mul]
      ring)
    (fun t ht => by
      have := ((hl (-t) (hmem t ht)).scomp t (hasDerivAt_neg t)).neg
      refine this.congr_deriv ?_
      simp only [smul_eq_mul]
      ring)
    (fun t ht hneg => hbend (-t) (hmem t ht) (by linarith [show -lam (-t) < 0 from hneg]))
    (by simpa using hx0) (by simpa using hΛ)
  intro t ht
  have := h (-t) ⟨neg_nonneg.2 ht.2, by linarith [ht.1]⟩
  simpa using this

end MathlibExt.Analysis.Scattering.TrueFamA3Core3D
