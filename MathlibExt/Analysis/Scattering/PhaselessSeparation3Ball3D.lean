/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSphereStatement3D
public import MathlibExt.Analysis.Scattering.PhaselessSeparation3D

/-!
# The three-ball separation lemma (3D)

`phaselessSeparation3 : PhaselessSeparation3`. Same route as `phaselessSeparation`; the one
new point is the line in step 1. With the three centres on one line, every point `z` has a unit
`e` normal to all three of `z - c_j` (it is normal to `z - c₁` and to `c₂ - c₁`), so the line
`z + ℝ e` misses every ball that `z` is outside of.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set
open scoped Laplacian RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3 helmholtzGreen3D)
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND (rellich_volumePotential3D)
open MathlibExt.Analysis.Scattering.PhaselessLineContinuation3D
open MathlibExt.Analysis.Scattering.PhaselessWeakForm3D (potential_distributional)
open MathlibExt.Analysis.Scattering.PhaselessSeparation3D

/-- **Line continuation, general form.** If every point of the support of `s` lies in the ball
`closedBall 0 R` and at distance at least `d > 0` from the line `z + ℝ e`, and the far field of
`s` vanishes, then the potential of `s` vanishes at `z`. -/
theorem potential_eq_zero_of_line {k : ℝ} (hk : 0 < k) {s : R3 → ℂ} (hs : Integrable s)
    (hs2 : MemLp s 2) {z e : R3} (he : ‖e‖ = 1) {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hsupp : ∀ y : R3, s y ≠ 0 → ‖y‖ ≤ R ∧ d ^ 2 ≤ lb z e y)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → ∫ y, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * s y = 0) :
    ∫ y, helmholtzGreen3D k (z - y) * s y = 0 := by
  have hsupp0 : ∀ y : R3, R < ‖y‖ → s y = 0 := fun y hy => by
    by_contra h; exact absurd (hsupp y h).1 (not_le.2 hy)
  set η : ℝ := d / 2
  have hη : 0 < η := by positivity
  have hηm : η ^ 2 < d ^ 2 := by simp only [η]; nlinarith
  have hdiff := differentiableOn_lineF k hs hηm hsupp
  have h0 := lineF_zero_eq_zero hη hdiff (T := R + ‖z‖ + 1) fun t ht => by
    rw [lineF_ofReal k s he z t]
    have hx : R < ‖z + t • e‖ := by
      have h1 : ‖t • e‖ = t := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [norm_nonneg z])]
      have h2 := norm_sub_norm_le (t • e) (-z)
      rw [sub_neg_eq_add, norm_neg, add_comm] at h2
      linarith
    have h := rellich_volumePotential3D hk hs hs2 hR hsupp0 hff hx
    simpa only [add_sub_right_comm] using h
  have h00 := lineF_ofReal k s he z 0
  rw [Complex.ofReal_zero] at h00
  rw [h00] at h0
  simpa using h0

/-- **Line continuation, three balls with centres on a line.** -/
theorem potential_eq_zero_off_three_balls {k : ℝ} (hk : 0 < k) {s : R3 → ℂ} (hs : Integrable s)
    (hs2 : MemLp s 2) {c₁ c₂ c₃ : R3} {r₁ r₂ r₃ t : ℝ} (hcol : c₃ - c₁ = t • (c₂ - c₁))
    (hsupp : ∀ y : R3, s y ≠ 0 → ‖y - c₁‖ ≤ r₁ ∨ ‖y - c₂‖ ≤ r₂ ∨ ‖y - c₃‖ ≤ r₃)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → ∫ y, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * s y = 0)
    {z : R3} (hz₁ : r₁ < ‖z - c₁‖) (hz₂ : r₂ < ‖z - c₂‖) (hz₃ : r₃ < ‖z - c₃‖) :
    ∫ y, helmholtzGreen3D k (z - y) * s y = 0 := by
  obtain ⟨e, he, he₁, he₀⟩ := exists_unit_perp (z - c₁) (c₂ - c₁)
  have he₂ : ⟪z - c₂, e⟫ = 0 := by
    rw [show z - c₂ = (z - c₁) - (c₂ - c₁) by abel, inner_sub_left, he₁, he₀, sub_zero]
  have he₃ : ⟪z - c₃, e⟫ = 0 := by
    rw [show z - c₃ = (z - c₁) - (c₃ - c₁) by abel, hcol, inner_sub_left, real_inner_smul_left,
      he₁, he₀, mul_zero, sub_zero]
  set R : ℝ := max (max (‖c₁‖ + r₁) (‖c₂‖ + r₂)) (max (‖c₃‖ + r₃) 0)
  have hR : 0 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  set d : ℝ := min (‖z - c₁‖ - r₁) (min (‖z - c₂‖ - r₂) (‖z - c₃‖ - r₃))
  have hd : 0 < d := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  refine potential_eq_zero_of_line hk hs hs2 he hR hd (fun y hy => ?_) hff
  have hnorm : ∀ {c : R3} {r : ℝ}, ‖y - c‖ ≤ r → ‖y‖ ≤ ‖c‖ + r := fun {c r} h => by
    have := norm_sub_norm_le y c; linarith
  have hlb : ∀ {c : R3} {r : ℝ}, ⟪z - c, e⟫ = 0 → ‖y - c‖ ≤ r → r < ‖z - c‖ →
      d ≤ ‖z - c‖ - r → d ^ 2 ≤ lb z e y := fun {c r} hzc h hz hdc => by
    have h1 := sq_le_lb he hzc h hz.le
    have h3 : d ^ 2 ≤ (‖z - c‖ - r) ^ 2 := pow_le_pow_left₀ hd.le hdc 2
    linarith
  rcases hsupp y hy with h | h | h
  · exact ⟨(hnorm h).trans ((le_max_left _ _).trans (le_max_left _ _)),
      hlb he₁ h hz₁ (min_le_left _ _)⟩
  · exact ⟨(hnorm h).trans ((le_max_right _ _).trans (le_max_left _ _)),
      hlb he₂ h hz₂ ((min_le_right _ _).trans (min_le_left _ _))⟩
  · exact ⟨(hnorm h).trans ((le_max_left _ _).trans (le_max_right _ _)),
      hlb he₃ h hz₃ ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem phaselessSeparation3 : PhaselessSeparation3 := by
  intro k s₁ s₂ s₃ c₁ c₂ c₃ r₁ r₂ r₃ t hk hi₁ hi₂ hi₃ hl₁ hl₂ hl₃ hs₁ hs₂ hs₃ hd₂ hd₃ hcol hff
    ω hω
  by_cases hr₁ : r₁ < 0
  · have h0 : s₁ = 0 := funext fun y => hs₁ y (lt_of_lt_of_le hr₁ (norm_nonneg _))
    simp [farFieldInt, h0]
  push Not at hr₁
  set S : R3 → ℂ := s₂ + s₃
  set δ : ℝ := min (‖c₁ - c₂‖ - r₁ - r₂) (‖c₁ - c₃‖ - r₁ - r₃) / 3
  have hδ : 0 < δ := by
    simp only [δ]; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ₂ : r₁ + r₂ + 3 * δ ≤ ‖c₁ - c₂‖ := by
    have := min_le_left (‖c₁ - c₂‖ - r₁ - r₂) (‖c₁ - c₃‖ - r₁ - r₃)
    simp only [δ]; linarith
  have hδ₃ : r₁ + r₃ + 3 * δ ≤ ‖c₁ - c₃‖ := by
    have := min_le_right (‖c₁ - c₂‖ - r₁ - r₂) (‖c₁ - c₃‖ - r₁ - r₃)
    simp only [δ]; linarith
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
  have hsupp₁ : ∀ y, s₁ y ≠ 0 → ‖y - c₁‖ ≤ r₁ := fun y hy => by
    by_contra h; exact hy (hs₁ y (not_le.1 h))
  have hsupp₂ : ∀ y, s₂ y ≠ 0 → ‖y - c₂‖ ≤ r₂ := fun y hy => by
    by_contra h; exact hy (hs₂ y (not_le.1 h))
  have hsupp₃ : ∀ y, s₃ y ≠ 0 → ‖y - c₃‖ ≤ r₃ := fun y hy => by
    by_contra h; exact hy (hs₃ y (not_le.1 h))
  have htri : ∀ (c : R3) (y : R3), ‖c₁ - c‖ ≤ ‖y - c₁‖ + ‖y - c‖ := fun c y => by
    have := norm_sub_le (y - c) (y - c₁)
    rw [show y - c - (y - c₁) = c₁ - c by abel] at this
    linarith
  have hiS : Integrable S := hi₂.add hi₃
  -- (1) v₁ + v_S = 0 off the three balls
  have hoff : ∀ x : R3, r₁ < ‖x - c₁‖ → r₂ < ‖x - c₂‖ → r₃ < ‖x - c₃‖ →
      (∫ y, helmholtzGreen3D k (x - y) * s₁ y) + ∫ y, helmholtzGreen3D k (x - y) * S y = 0 :=
    fun x hx₁ hx₂ hx₃ => by
      have hgS : Integrable fun y => helmholtzGreen3D k (x - y) * S y := by
        have := (integrable_green_mul k hi₂ hsupp₂ hx₂).add (integrable_green_mul k hi₃ hsupp₃ hx₃)
        refine this.congr (Eventually.of_forall fun y => ?_)
        simp only [S, Pi.add_apply, mul_add]
      rw [← integral_add (integrable_green_mul k hi₁ hsupp₁ hx₁) hgS]
      have h := potential_eq_zero_off_three_balls hk (hi₁.add hiS) (hl₁.add (hl₂.add hl₃))
        (s := s₁ + S) hcol
        (fun y hy => by
          by_cases h1 : s₁ y = 0
          · right
            by_cases h2 : s₂ y = 0
            · right; exact hsupp₃ y (by intro h3; exact hy (by simp [S, h1, h2, h3]))
            · left; exact hsupp₂ y h2
          · left; exact hsupp₁ y h1)
        (fun ω' hω' => by have h := hff ω' hω'; rw [farFieldInt, add_assoc] at h; exact h) hx₁ hx₂ hx₃
      simpa only [Pi.add_apply, mul_add] using h
  -- (2) the pointwise identity
  set L : R3 → ℂ := fun x => Δ φ x + (k : ℂ) ^ 2 * φ x
  have hL : ∀ x, L x = 0 ∨ r₁ < ‖x - c₁‖ ∧ r₂ < ‖x - c₂‖ ∧ r₃ < ‖x - c₃‖ := fun x => by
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
      have h2 := htri c₂ x
      have h3 := htri c₃ x
      exact ⟨by linarith, by linarith, by linarith⟩
  have hpt : (fun x => (∫ y, helmholtzGreen3D k (x - y) * s₁ y) * L x) =
      fun x => -((∫ y, helmholtzGreen3D k (x - y) * S y) * L x) := funext fun x => by
    rcases hL x with h | ⟨h1, h2, h3⟩
    · rw [h]; ring
    · have := hoff x h1 h2 h3
      rw [eq_neg_of_add_eq_zero_left this]; ring
  -- (3) weak forms
  have hw₁ := potential_distributional k hi₁ Φ
  have hw₂ := potential_distributional k hiS Φ
  simp only [hΔΦ, hΦ] at hw₁ hw₂
  have hLdef : ∀ x, Δ φ x + (k : ℂ) ^ 2 * φ x = L x := fun x => rfl
  simp only [hLdef] at hw₁ hw₂
  rw [hpt, integral_neg, hw₂] at hw₁
  have hfar : ∀ (c : R3) (r : ℝ) (y : R3), ‖y - c‖ ≤ r → r₁ + r + 3 * δ ≤ ‖c₁ - c‖ →
      φ y = 0 := fun c r y h hc => by
    have h2 := htri c y
    have h3 : f.rOut ≤ dist y c₁ := by
      rw [dist_eq_norm]; show r₁ + 2 * δ ≤ ‖y - c₁‖; linarith
    simp [φ, χ, bumpC, f.zero_of_le_dist h3]
  have hz₂ : (fun y => S y * φ y) = 0 := funext fun y => by
    by_cases hy₂ : s₂ y = 0
    · by_cases hy₃ : s₃ y = 0
      · simp [S, hy₂, hy₃]
      · simp [hfar c₃ r₃ y (hsupp₃ y hy₃) hδ₃]
    · simp [hfar c₂ r₂ y (hsupp₂ y hy₂) hδ₂]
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

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
