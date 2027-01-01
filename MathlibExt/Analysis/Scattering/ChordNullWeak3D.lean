/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordFTCWeak3D
public import MathlibExt.Analysis.Scattering.WeakMollifier3D

/-!
# The chord clause for weak potentials (C1 of `nullSub`, mathlib-level statement)

`ae_chord_weak`: let `u = (u₁, u₂)` be a weak field on `ℝ³` with `u₂` the weak gradient of `u₁`
on the ball `‖z‖ < R`, `u = 0` a.e. off the closed ball `‖z‖ ≤ R₀` (`R₀ < R`) and `u₁, u₂`
integrable on that closed ball. Then for every s-finite launch family of bounded launch-time
density, almost every launch has, on EVERY `Γ`-geodesic segment `[a, b]` of its curve with both ends
outside the ball `‖z‖ < R`, an integrable chord integrand of `d^s u` with integral `0`.

Proof: `WeakMollifier3D.exists_smooth_approx` gives `C¹` fields `φₖ` with
`∫ ‖(φₖ, Dφₖ) − u‖ ≤ 2⁻ᵏ`; `ChordFTCWeak3D.integral_pair_smooth_eq_zero` kills their chord
integrals; `ChordFTCWeak3D.ae_integral_pair_eq_zero_of_approx` passes to the limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordNullWeak3D

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.ChordFTCWeak3D

/-- Instance search on the iterated operator space times out; this names the instance. -/
instance instNormedAddCommGroupCLM2 : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem enorm_prod_le (y : EField) : ‖y‖ₑ ≤ ‖y.1‖ₑ + ‖y.2‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- **The chord clause for a weak potential.** -/
theorem ae_chord_weak {Λ : Type*} [MeasurableSpace Λ] (ν : Measure Λ) [SFinite ν]
    (γ v : Λ → ℝ → E3) (hγ : Measurable fun p : Λ × ℝ => γ p.1 p.2)
    (hv : Measurable fun p : Λ × ℝ => v p.1 p.2)
    (hdens : ∀ T : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t, |t| ≤ T → ν.map (fun m => γ m t) ≤ C • volume)
    {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : Continuous Γ) {R₀ R : ℝ} (hR : R₀ < R)
    {u : E3 → EField}
    (h0 : ∀ᵐ z ∂volume, z ∉ closedBall (0 : E3) R₀ → u z = 0)
    (hi1 : IntegrableOn (fun z => (u z).1) (closedBall 0 R₀))
    (hi2 : IntegrableOn (fun z => (u z).2) (closedBall 0 R₀))
    (hweak : WeakMollifier3D.WeakGradOn (fun z => (u z).1) (fun z => (u z).2) (ball 0 R)) :
    ∀ᵐ m ∂ν, ∀ a b, a ≤ b → IsGeodOn Γ (γ m) (v m) a b → γ m a ∉ ball 0 R →
      γ m b ∉ ball 0 R → IntegrableOn (chordFn R Γ u (γ m) (v m)) (Icc a b) ∧
        ∫ t in Icc a b, chordFn R Γ u (γ m) (v m) t = 0 := by
  -- the smooth approximants
  have hε : ∀ k : ℕ, ((1 / 2 : ℝ≥0∞) ^ k) ≠ 0 := fun k => by simp
  have h0' : ∀ᵐ z ∂volume, z ∉ closedBall (0 : E3) R₀ → (u z).1 = 0 ∧ (u z).2 = 0 := by
    filter_upwards [h0] with z hz hzB
    simp [hz hzB]
  choose φ hφc hφs hφe using fun k : ℕ =>
    WeakMollifier3D.exists_smooth_approx hR h0' hi1 hi2 hweak (hε k)
  set g : ℕ → E3 → EField := fun k z => (φ k z, fderiv ℝ (φ k) z)
  have hgc : ∀ k, Continuous (g k) := fun k =>
    (hφc k).continuous.prodMk ((hφc k).continuous_fderiv one_ne_zero)
  -- measurability of the components
  have hae : ∀ᵐ z ∂volume, (closedBall (0 : E3) R₀).indicator u z = u z := by
    filter_upwards [h0] with z hz
    by_cases hzB : z ∈ closedBall (0 : E3) R₀
    · simp [indicator_of_mem hzB]
    · simp [indicator_of_notMem hzB, hz hzB]
  have hu1 : AEStronglyMeasurable (fun z => (u z).1) volume := by
    refine ((integrable_indicator_iff measurableSet_closedBall).2 hi1).aestronglyMeasurable.congr
      ?_
    filter_upwards [hae] with z hz
    rw [← hz]; by_cases hzB : z ∈ closedBall (0 : E3) R₀ <;> simp [hzB]
  have hu2 : AEStronglyMeasurable (fun z => (u z).2) volume := by
    refine ((integrable_indicator_iff measurableSet_closedBall).2 hi2).aestronglyMeasurable.congr
      ?_
    filter_upwards [hae] with z hz
    rw [← hz]; by_cases hzB : z ∈ closedBall (0 : E3) R₀ <;> simp [hzB]
  have hu : AEStronglyMeasurable u volume := hu1.prodMk hu2
  have hgk : ∀ k, ∫⁻ z, ‖g k z - u z‖ₑ ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    refine le_trans ?_ (hφe k)
    have hm : AEMeasurable (fun z => ‖φ k z - (u z).1‖ₑ) volume :=
      ((hφc k).continuous.aestronglyMeasurable.sub hu1).eNorm
    refine (lintegral_mono fun z => enorm_prod_le _).trans_eq ?_
    exact lintegral_add_left' hm _
  have hsum : ∑' k, ∫⁻ z, ‖g k z - u z‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (CompleteLattice.summable.tsum_le_tsum hgk
      CompleteLattice.summable)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (by norm_num)
  -- the smooth chord integrals vanish, and the limit
  have h := ae_integral_pair_eq_zero_of_approx ν γ v hγ hv hdens (R := R) hΓ hu hgc hsum
    (fun m a b => a ≤ b ∧ IsGeodOn Γ (γ m) (v m) a b ∧ γ m a ∉ ball 0 R ∧ γ m b ∉ ball 0 R)
    (fun m a b hP => ⟨fun t ht => ((hP.2.1 t ht).1).continuousWithinAt,
      fun t ht => ((hP.2.1 t ht).2).continuousWithinAt⟩)
    (fun k m a b hP => integral_pair_smooth_eq_zero hΓ (hφc k) (hφs k) hP.1 hP.2.1 hP.2.2.1
      hP.2.2.2)
  filter_upwards [h] with m hm a b hab hg ha hb
  exact hm a b ⟨hab, hg, ha, hb⟩

end MathlibExt.Analysis.Scattering.ChordNullWeak3D
