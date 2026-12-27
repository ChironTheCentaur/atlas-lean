/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSeparationStatement3D
public import MathlibExt.Analysis.Scattering.PhaselessLineContinuation3D
public import MathlibExt.Analysis.Scattering.PhaselessWeakForm3D

/-!
# The separation lemma (3D)

`phaselessSeparation : PhaselessSeparation`: two sources in disjoint closed balls whose summed far
field vanishes on the unit sphere each radiate nothing.

Route.
1. `potential_eq_zero_off_balls` (line continuation + Rellich): `v₁ + v₂ = 0` off both balls,
   `v_j = G_k * s_j`.
2. Cut-off: `χ` a bump equal to `1` near `closedBall c₁ r₁` and `0` near `closedBall c₂ r₂`,
   `φ = χ e_ω` with `e_ω = e^{-ik⟨·,ω⟩}`. `(Δ + k²) φ` vanishes except on the shell where
   `∇χ ≠ 0`, which lies off both balls, so `v₁ (Δ + k²) φ = -v₂ (Δ + k²) φ` pointwise.
3. Weak form (`potential_distributional`): `∫ v_j (Δ + k²) φ = -∫ s_j φ`. Since `s₂ φ = 0` and
   `s₁ φ = s₁ e_ω`, the far field of `s₁` at `ω` is `0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSeparation3D

open MeasureTheory Filter Topology Metric Set
open scoped Laplacian RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3 helmholtzGreen3D
  norm_helmholtzGreen3D measurable_helmholtzGreen3D)
open MathlibExt.Analysis.Scattering.PhaselessLineContinuation3D (potential_eq_zero_off_balls)
open MathlibExt.Analysis.Scattering.PhaselessWeakForm3D (potential_distributional)

/-- The potential of a source is integrable against `G_k(x - ·)` at a point `x` off its ball. -/
theorem integrable_green_mul (k : ℝ) {s : R3 → ℂ} (hs : Integrable s) {c x : R3} {r : ℝ}
    (hsupp : ∀ y : R3, s y ≠ 0 → ‖y - c‖ ≤ r) (hx : r < ‖x - c‖) :
    Integrable (fun y => helmholtzGreen3D k (x - y) * s y) := by
  have hd : 0 < ‖x - c‖ - r := by linarith
  refine (hs.norm.const_mul (4 * Real.pi * (‖x - c‖ - r))⁻¹).mono'
    (((measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hs.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  by_cases hy : s y = 0
  · simp [hy]
  · rw [norm_mul, norm_helmholtzGreen3D]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := hsupp y hy
    have h2 : ‖x - c‖ - r ≤ ‖x - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub x y c
      have h3 : ‖x - y‖ + ‖y - c‖ ≥ ‖x - c‖ := by
        have := norm_sub_le (x - y) (c - y)
        rw [show x - y - (c - y) = x - c by abel, norm_sub_rev c y] at this
        linarith
      linarith
    exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])

/-- The plane wave `e_ω`. -/
def pw (k : ℝ) (ω : R3) : R3 → ℂ := fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))

theorem phaselessSeparation : PhaselessSeparation := by
  intro k s₁ s₂ c₁ c₂ r₁ r₂ hk hi₁ hi₂ hl₁ hl₂ hs₁ hs₂ hdisj hff ω hω
  -- degenerate radii
  by_cases hr₁ : r₁ < 0
  · have h0 : s₁ = 0 := funext fun y => hs₁ y (lt_of_lt_of_le hr₁ (norm_nonneg _))
    simp [farFieldInt, h0]
  by_cases hr₂ : r₂ < 0
  · have h0 : s₂ = 0 := funext fun y => hs₂ y (lt_of_lt_of_le hr₂ (norm_nonneg _))
    simpa [h0] using hff ω hω
  push Not at hr₁ hr₂
  set d : ℝ := ‖c₁ - c₂‖
  set δ : ℝ := (d - r₁ - r₂) / 3
  have hδ : 0 < δ := by simp only [δ]; linarith
  -- the cut-off
  let f : ContDiffBump c₁ := ⟨r₁ + δ, r₁ + 2 * δ, by linarith, by linarith⟩
  set χ : R3 → ℂ := bumpC f
  set φ : R3 → ℂ := fun x => χ x * pw k ω x
  have hpwC : ContDiff ℝ (⊤ : ℕ∞) (pw k ω) := contDiff_planeWave k ω
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := (contDiff_bumpC f).mul hpwC
  have hφc : HasCompactSupport φ := (hasCompactSupport_bumpC f).mul_right
  set Φ : 𝓢(R3, ℂ) := hφc.toSchwartzMap hφ
  have hΦ : ∀ x, Φ x = φ x := fun x => rfl
  have hΔΦ : ∀ x, Δ Φ x = Δ φ x := fun x => by
    rw [SchwartzMap.laplacian_apply]; rfl
  -- support facts for the sources
  have hsupp₁ : ∀ y, s₁ y ≠ 0 → ‖y - c₁‖ ≤ r₁ := fun y hy => by
    by_contra h; exact hy (hs₁ y (not_le.1 h))
  have hsupp₂ : ∀ y, s₂ y ≠ 0 → ‖y - c₂‖ ≤ r₂ := fun y hy => by
    by_contra h; exact hy (hs₂ y (not_le.1 h))
  have htri : ∀ y : R3, d ≤ ‖y - c₁‖ + ‖y - c₂‖ := fun y => by
    have := norm_sub_le (y - c₂) (y - c₁)
    rw [show y - c₂ - (y - c₁) = c₁ - c₂ by abel] at this
    linarith
  -- (1) v₁ + v₂ = 0 off the balls
  have hoff : ∀ x : R3, r₁ < ‖x - c₁‖ → r₂ < ‖x - c₂‖ →
      (∫ y, helmholtzGreen3D k (x - y) * s₁ y) + ∫ y, helmholtzGreen3D k (x - y) * s₂ y = 0 :=
    fun x hx₁ hx₂ => by
      rw [← integral_add (integrable_green_mul k hi₁ hsupp₁ hx₁)
        (integrable_green_mul k hi₂ hsupp₂ hx₂)]
      have h := potential_eq_zero_off_balls hk (hi₁.add hi₂) (hl₁.add hl₂)
        (s := s₁ + s₂) (c₁ := c₁) (c₂ := c₂) (r₁ := r₁) (r₂ := r₂)
        (fun y hy => by
          by_cases h1 : s₁ y = 0
          · right; exact hsupp₂ y (by intro h2; exact hy (by simp [h1, h2]))
          · left; exact hsupp₁ y h1)
        (fun ω' hω' => hff ω' hω') hx₁ hx₂
      simpa only [Pi.add_apply, mul_add] using h
  -- (2) the pointwise identity
  set L : R3 → ℂ := fun x => Δ φ x + (k : ℂ) ^ 2 * φ x
  have hL : ∀ x, L x = 0 ∨ r₁ < ‖x - c₁‖ ∧ r₂ < ‖x - c₂‖ := fun x => by
    by_cases hin : ‖x - c₁‖ < r₁ + δ
    · left
      have hev : φ =ᶠ[𝓝 x] pw k ω := by
        have h1 : x ∈ ball c₁ f.rIn := by rw [mem_ball, dist_eq_norm]; exact hin
        filter_upwards [f.eventuallyEq_one_of_mem_ball h1] with w hw
        simp only [φ, χ, bumpC, hw, Pi.one_apply, Complex.ofReal_one, one_mul]
      have h2 := (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
      simp only [L]
      rw [h2, hev.eq_of_nhds]
      exact helmholtz_planeWave k hω x
    by_cases hout : r₁ + 2 * δ < ‖x - c₁‖
    · left
      have hx : x ∉ tsupport φ := by
        intro hx
        have := (tsupport_mul_subset_left (f := χ) (g := pw k ω)) hx
        rw [tsupport_bumpC, mem_closedBall, dist_eq_norm] at this
        exact absurd this (not_le.2 hout)
      simp only [L]
      rw [laplacian_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]
      ring
    · right
      push Not at hin hout
      refine ⟨by linarith, ?_⟩
      have := htri x
      simp only [δ] at hin hout
      linarith
  have hpt : (fun x => (∫ y, helmholtzGreen3D k (x - y) * s₁ y) * L x) =
      fun x => -((∫ y, helmholtzGreen3D k (x - y) * s₂ y) * L x) := funext fun x => by
    rcases hL x with h | ⟨h1, h2⟩
    · rw [h]; ring
    · have := hoff x h1 h2
      rw [eq_neg_of_add_eq_zero_left this]; ring
  -- (3) weak forms
  have hw₁ := potential_distributional k hi₁ Φ
  have hw₂ := potential_distributional k hi₂ Φ
  simp only [hΔΦ, hΦ] at hw₁ hw₂
  have hLdef : ∀ x, Δ φ x + (k : ℂ) ^ 2 * φ x = L x := fun x => rfl
  simp only [hLdef] at hw₁ hw₂
  rw [hpt, integral_neg, hw₂] at hw₁
  have hz₂ : (fun y => s₂ y * φ y) = 0 := funext fun y => by
    by_cases hy : s₂ y = 0
    · simp [hy]
    · have h1 := hsupp₂ y hy
      have h2 := htri y
      have h3 : f.rOut ≤ dist y c₁ := by
        rw [dist_eq_norm]; show r₁ + 2 * δ ≤ ‖y - c₁‖; simp only [δ]; linarith
      simp [φ, χ, bumpC, f.zero_of_le_dist h3]
  have hz₁ : (fun y => s₁ y * φ y) = fun y => pw k ω y * s₁ y := funext fun y => by
    by_cases hy : s₁ y = 0
    · simp [hy]
    · have h1 : y ∈ closedBall c₁ f.rIn := by
        rw [mem_closedBall, dist_eq_norm]; show ‖y - c₁‖ ≤ r₁ + δ; linarith [hsupp₁ y hy]
      simp [φ, χ, bumpC, f.one_of_mem_closedBall h1, mul_comm]
  rw [hz₂, hz₁] at hw₁
  have h0 : integral (volume : Measure R3) (0 : R3 → ℂ) = 0 := integral_zero _ _
  rw [h0, neg_neg] at hw₁
  exact (neg_eq_zero.1 hw₁.symm)

end MathlibExt.Analysis.Scattering.PhaselessSeparation3D
