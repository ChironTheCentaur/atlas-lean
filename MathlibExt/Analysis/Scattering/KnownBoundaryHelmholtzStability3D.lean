/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzLogStability3D

/-!
# Known-boundary / surface-prior interior stability for 3D Helmholtz recovery

Priority #1 from the applied inverse-PDE scoping (`wifi-mesh-tomography` hybrid surface-prior
rig): given a true support `Ω₁` and a measured surface-prior support `Ω₂` embedded in an ambient
air box `Q_L(cgoFrame ξ)` (`Ω₁, Ω₂ ⊆ closedBall 0 R`, `2 R < L`), how does the boundary mismatch
shell `S = symmDiff Ω₁ Ω₂` propagate across a sharp air–tissue jump into interior `L²(Ω₁ ∩ Ω₂)`
Helmholtz contrast recovery?

## Method (ambient-box shell–interior split)

1. Split `contrastExt (Ω₁ ∪ Ω₂) f` a.e. into the interior piece `contrastExt (Ω₁ ∩ Ω₂) f_I` and
   the boundary mismatch shell `(symmDiff Ω₁ Ω₂).indicator (contrastExt (Ω₁ ∪ Ω₂) f)`.
2. For `‖contrastExt (Ω₁ ∪ Ω₂) f‖ ≤ J` a.e. on `S`, bound the shell Fourier transform uniformly
   in frequency: `‖𝓕 (1_S · contrastExt (Ω₁ ∪ Ω₂) f) ζ‖ ≤ J · volume(S)`. No Sobolev smoothness
   is required on the sharp jump across `S`.
3. Combine with `HelmholtzLogStability3D.norm_fourier_le_of_dataDist_band` and apply
   `norm_contrastL2_le_of_fourier_ball'` to the interior contrast `f_I` on `Ω₁ ∩ Ω₂`.

## Main results

* `contrastExt_union_eq_inter_add_symmDiff`: exact a.e. shell–interior split.
* `norm_fourier_shell_le`: uniform Fourier bound `J * (volume (symmDiff Ω₁ Ω₂)).toReal`.
* `norm_fourier_interior_le_of_dataDist_band`: band Fourier bound with shell error term.
* `knownBoundary_helmholtz_L2_stability_free`: free-`T` interior `L²(Ω₁ ∩ Ω₂)` stability.
* `knownBoundary_helmholtz_log_stability`: joint `(δ, |Ω₁ △ Ω₂|)` log stability (`T = log(1/δ)`).
* `knownBoundary_helmholtz_increasing_stability_KU`: joint KU `k`-increasing stability
  (`T = log(1/δ) + 8 L |k|`), with zero `exp(4 L |k|)` blowup on the surface-error term.
* `knownBoundary_pure_surface_holder_stability`: pure surface-error Hölder stability when `δ = 0`.
* `knownBoundary_hyps_consistent`: non-vacuity witness with distinct subsets `Ω₁ ≠ Ω₂`.

## Scope

Same ambient-box scope as `HelmholtzLogStability3D`: weak Cauchy data on every rotated cube
`Q_L(cgoFrame ξ)`, potentials `k² 1_{Ω₁ ∪ Ω₂} η_j`, and an a priori `Ḣ^α` bound on the interior
contrast `f_I` on `Ω₁ ∩ Ω₂` only (not on the jump shell `Ω₁ △ Ω₂`).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D

open MeasureTheory FourierTransform Metric Set
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
open MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D
open MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D
open MathlibExt.Analysis.Scattering.HelmholtzLogStability3D

/-! ### Section 1: interior restriction and shell–interior split -/

/-- Restrict a bounded measurable function on `Ω₁ ∪ Ω₂` to the common interior `Ω₁ ∩ Ω₂`. -/
def interiorRestrict {Ω₁ Ω₂ : Set R3} (f : LInfR3 (Ω₁ ∪ Ω₂)) : LInfR3 (Ω₁ ∩ Ω₂) :=
  ((Lp.memLp f).mono_measure
    (Measure.restrict_mono (Set.inter_subset_left.trans Set.subset_union_left) le_rfl)).toLp
      (f : R3 → ℂ)

/-- Exact a.e. shell–interior split of `contrastExt (Ω₁ ∪ Ω₂) f` into the common interior
`Ω₁ ∩ Ω₂` and the boundary mismatch shell `symmDiff Ω₁ Ω₂`. -/
theorem contrastExt_union_eq_inter_add_symmDiff {Ω₁ Ω₂ : Set R3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (f : LInfR3 (Ω₁ ∪ Ω₂)) :
    contrastExt (Ω₁ ∪ Ω₂) f =ᵐ[volume] fun x =>
      contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict f) x +
        (symmDiff Ω₁ Ω₂).indicator (contrastExt (Ω₁ ∪ Ω₂) f) x := by
  have hcoe : (interiorRestrict f : R3 → ℂ) =ᵐ[volume.restrict (Ω₁ ∩ Ω₂)] (f : R3 → ℂ) :=
    MemLp.coeFn_toLp _
  have hcoe' : ∀ᵐ x ∂volume, x ∈ Ω₁ ∩ Ω₂ → (interiorRestrict f : R3 → ℂ) x = (f : R3 → ℂ) x :=
    (ae_restrict_iff' (hΩ₁.inter hΩ₂)).mp hcoe
  filter_upwards [hcoe'] with x hx
  unfold contrastExt
  by_cases h1 : x ∈ Ω₁ <;> by_cases h2 : x ∈ Ω₂
  · have hI : x ∈ Ω₁ ∩ Ω₂ := ⟨h1, h2⟩
    have hU : x ∈ Ω₁ ∪ Ω₂ := Or.inl h1
    have hS : x ∉ symmDiff Ω₁ Ω₂ := by
      simp [Set.mem_symmDiff, h1, h2]
    rw [indicator_of_mem hU, indicator_of_mem hI, indicator_of_notMem hS, hx hI, add_zero]
  · have hI : x ∉ Ω₁ ∩ Ω₂ := fun h => h2 h.2
    have hU : x ∈ Ω₁ ∪ Ω₂ := Or.inl h1
    have hS : x ∈ symmDiff Ω₁ Ω₂ := Or.inl ⟨h1, h2⟩
    rw [indicator_of_mem hU, indicator_of_notMem hI, indicator_of_mem hS, indicator_of_mem hU,
      zero_add]
  · have hI : x ∉ Ω₁ ∩ Ω₂ := fun h => h1 h.1
    have hU : x ∈ Ω₁ ∪ Ω₂ := Or.inr h2
    have hS : x ∈ symmDiff Ω₁ Ω₂ := Or.inr ⟨h2, h1⟩
    rw [indicator_of_mem hU, indicator_of_notMem hI, indicator_of_mem hS, indicator_of_mem hU,
      zero_add]
  · have hI : x ∉ Ω₁ ∩ Ω₂ := fun h => h1 h.1
    have hU : x ∉ Ω₁ ∪ Ω₂ := by rintro (h | h) <;> contradiction
    have hS : x ∉ symmDiff Ω₁ Ω₂ := by
      simp [Set.mem_symmDiff, h1, h2]
    rw [indicator_of_notMem hU, indicator_of_notMem hI, indicator_of_notMem hS, add_zero]

/-! ### Section 2: uniform Fourier bound on the mismatch shell -/

/-- **Uniform-in-frequency Fourier bound on the boundary mismatch shell `S = Ω₁ △ Ω₂`.**
No smoothness is required across the air–tissue jump: only `‖contrastExt (Ω₁ ∪ Ω₂) f x‖ ≤ J`
a.e. on `S`. -/
theorem norm_fourier_shell_le {Ω₁ Ω₂ : Set R3} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    {R : ℝ} (hR : 0 < R) (hΩ₁sub : Ω₁ ⊆ closedBall (0 : R3) R)
    (hΩ₂sub : Ω₂ ⊆ closedBall (0 : R3) R) (f : LInfR3 (Ω₁ ∪ Ω₂)) {J : ℝ} (_hJ : 0 ≤ J)
    (hfJ : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ Ω₂), ‖contrastExt (Ω₁ ∪ Ω₂) f x‖ ≤ J)
    (ζ : R3) :
    ‖𝓕 ((symmDiff Ω₁ Ω₂).indicator (contrastExt (Ω₁ ∪ Ω₂) f)) ζ‖ ≤
      J * (volume (symmDiff Ω₁ Ω₂)).toReal := by
  have hS : MeasurableSet (symmDiff Ω₁ Ω₂) := (hΩ₁.diff hΩ₂).union (hΩ₂.diff hΩ₁)
  have hUsub : Ω₁ ∪ Ω₂ ⊆ closedBall (0 : R3) R := Set.union_subset hΩ₁sub hΩ₂sub
  have hSsub : symmDiff Ω₁ Ω₂ ⊆ closedBall (0 : R3) R :=
    fun x hx => hx.elim (fun h => hΩ₁sub h.1) (fun h => hΩ₂sub h.1)
  have hSfin : volume (symmDiff Ω₁ Ω₂) ≠ ∞ :=
    ((measure_mono hSsub).trans_lt measure_closedBall_lt_top).ne
  have hIint : Integrable (contrastExt (Ω₁ ∪ Ω₂) f) volume :=
    integrable_contrastExt (hΩ₁.union hΩ₂) hR hUsub f
  have hSint : Integrable (fun x => ‖contrastExt (Ω₁ ∪ Ω₂) f x‖)
      (volume.restrict (symmDiff Ω₁ Ω₂)) :=
    hIint.norm.restrict
  have hCint : Integrable (fun _ : R3 => J) (volume.restrict (symmDiff Ω₁ Ω₂)) :=
    integrableOn_const (hs := hSfin)
  rw [Real.fourier_eq]
  calc ‖∫ x, Real.fourierChar (-(inner ℝ x ζ)) •
          (symmDiff Ω₁ Ω₂).indicator (contrastExt (Ω₁ ∪ Ω₂) f) x‖
      ≤ ∫ x, ‖Real.fourierChar (-(inner ℝ x ζ)) •
          (symmDiff Ω₁ Ω₂).indicator (contrastExt (Ω₁ ∪ Ω₂) f) x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x, ‖(symmDiff Ω₁ Ω₂).indicator (contrastExt (Ω₁ ∪ Ω₂) f) x‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change ‖(Real.fourierChar (-(inner ℝ x ζ)) : ℂ) * _‖ = _
        rw [norm_mul, Circle.norm_coe, one_mul]
    _ = ∫ x, (symmDiff Ω₁ Ω₂).indicator (fun y => ‖contrastExt (Ω₁ ∪ Ω₂) f y‖) x := by
        congr 1; ext x
        by_cases hx : x ∈ symmDiff Ω₁ Ω₂
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx]
    _ = ∫ x in symmDiff Ω₁ Ω₂, ‖contrastExt (Ω₁ ∪ Ω₂) f x‖ := integral_indicator hS
    _ ≤ ∫ _ in symmDiff Ω₁ Ω₂, J := integral_mono_ae hSint hCint hfJ
    _ = (volume (symmDiff Ω₁ Ω₂)).toReal * J := by
        rw [setIntegral_const, smul_eq_mul]; simp [Measure.real]
    _ = J * (volume (symmDiff Ω₁ Ω₂)).toReal := mul_comm _ _

/-! ### Section 3: interior Fourier & `L²` stability under boundary mismatch -/

/-- **Band Fourier bound for the interior contrast under boundary mismatch.**
For `‖ζ‖ ≤ ρ`, combines `HelmholtzLogStability3D.norm_fourier_le_of_dataDist_band` on `Ω₁ ∪ Ω₂`
with `norm_fourier_shell_le` on `symmDiff Ω₁ Ω₂`. -/
theorem norm_fourier_interior_le_of_dataDist_band {Ω₁ Ω₂ : Set R3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) {R : ℝ} (hR : 0 < R)
    (hΩ₁sub : Ω₁ ⊆ closedBall (0 : R3) R) (hΩ₂sub : Ω₂ ⊆ closedBall (0 : R3) R)
    (k : ℝ) (η₁ η₂ : LInfR3 (Ω₁ ∪ Ω₂)) {L M δ T ρ J : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ : 0 ≤ δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k
        (cgoPotential k (Ω₁ ∪ Ω₂) η₁) (cgoPotential k (Ω₁ ∪ Ω₂) η₂) δ)
    (hT1 : 8 * L ≤ T) (hT2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ T)
    (hT3 : 8 * Real.pi * L * ρ ≤ T) (hJ : 0 ≤ J)
    (hfJ : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ Ω₂),
      ‖contrastExt (Ω₁ ∪ Ω₂) (((k : ℂ) ^ 2) • (η₁ - η₂)) x‖ ≤ J)
    (ζ : R3) (hζ : ‖ζ‖ ≤ ρ) :
    ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ≤
      δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2 +
        helmCE L k M / T + J * (volume (symmDiff Ω₁ Ω₂)).toReal := by
  set f : LInfR3 (Ω₁ ∪ Ω₂) := ((k : ℂ) ^ 2) • (η₁ - η₂)
  set S := symmDiff Ω₁ Ω₂
  have hS : MeasurableSet S := (hΩ₁.diff hΩ₂).union (hΩ₂.diff hΩ₁)
  have hUsub : Ω₁ ∪ Ω₂ ⊆ closedBall (0 : R3) R := Set.union_subset hΩ₁sub hΩ₂sub
  have hband := norm_fourier_le_of_dataDist_band (hΩ₁.union hΩ₂) hR hUsub k η₁ η₂ hRL hM₁ hM₂
    hδ hdata hT1 hT2 hT3 ζ hζ
  have hshell := norm_fourier_shell_le hΩ₁ hΩ₂ hR hΩ₁sub hΩ₂sub f hJ hfJ ζ
  have hsplit := contrastExt_union_eq_inter_add_symmDiff hΩ₁ hΩ₂ f
  have hchar : Continuous fun x : R3 => (Real.fourierChar (-(inner ℝ x ζ)) : ℂ) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  have hint_full : Integrable (fun x => Real.fourierChar (-(inner ℝ x ζ)) •
      contrastExt (Ω₁ ∪ Ω₂) f x) volume := by
    have hfi := integrable_contrastExt (hΩ₁.union hΩ₂) hR hUsub f
    refine hfi.norm.mono' (hchar.aestronglyMeasurable.mul hfi.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      change ‖(Real.fourierChar (-(inner ℝ x ζ)) : ℂ) * _‖ ≤ _
      rw [norm_mul, Circle.norm_coe, one_mul]
  have hint_shell : Integrable (fun x => Real.fourierChar (-(inner ℝ x ζ)) •
      S.indicator (contrastExt (Ω₁ ∪ Ω₂) f) x) volume := by
    have hsi : Integrable (S.indicator (contrastExt (Ω₁ ∪ Ω₂) f)) volume :=
      (integrable_contrastExt (hΩ₁.union hΩ₂) hR hUsub f).indicator hS
    refine hsi.norm.mono' (hchar.aestronglyMeasurable.mul hsi.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      change ‖(Real.fourierChar (-(inner ℝ x ζ)) : ℂ) * _‖ ≤ _
      rw [norm_mul, Circle.norm_coe, one_mul]
  have hFeq : 𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict f)) ζ =
      𝓕 (contrastExt (Ω₁ ∪ Ω₂) f) ζ - 𝓕 (S.indicator (contrastExt (Ω₁ ∪ Ω₂) f)) ζ := by
    simp only [Real.fourier_eq]
    rw [← integral_sub hint_full hint_shell]
    refine integral_congr_ae ?_
    filter_upwards [hsplit] with x hx
    rw [← smul_sub, hx, add_sub_cancel_right]
  rw [hFeq]
  exact (norm_sub_le _ _).trans (add_le_add hband hshell)

/-- **Free-parameter `L²(Ω₁ ∩ Ω₂)` interior stability under boundary mismatch.**
The `Ḣ^α` Sobolev bound is required ONLY on the interior contrast `f_I` over `Ω₁ ∩ Ω₂`, not on
the sharp air–tissue jump across `symmDiff Ω₁ Ω₂`. -/
theorem knownBoundary_helmholtz_L2_stability_free {Ω₁ Ω₂ : Set R3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) {R : ℝ} (hR : 0 < R)
    (hΩ₁sub : Ω₁ ⊆ closedBall (0 : R3) R) (hΩ₂sub : Ω₂ ⊆ closedBall (0 : R3) R)
    (k : ℝ) (η₁ η₂ : LInfR3 (Ω₁ ∪ Ω₂)) {L M δ T α S_H J : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ : 0 ≤ δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k
        (cgoPotential k (Ω₁ ∪ Ω₂) η₁) (cgoPotential k (Ω₁ ∪ Ω₂) η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hJ : 0 ≤ J)
    (hfJ : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ Ω₂),
      ‖contrastExt (Ω₁ ∪ Ω₂) (((k : ℂ) ^ 2) • (η₁ - η₂)) x‖ ≤ J)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hT1 : 8 * L ≤ T) (hT2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ T)
    (hT3 : 8 * Real.pi * L * bandRadius α T ≤ T) :
    ‖(memLp_two_contrastExt (hΩ₁.inter hΩ₂) hR
        (Set.inter_subset_left.trans hΩ₁sub)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))).toLp
        (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂))))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2 +
            J * (volume (symmDiff Ω₁ Ω₂)).toReal) *
          bandRadius α T ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) * (T⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM₁
  have hT0 : 0 < T := by linarith
  set ρ := bandRadius α T with hρdef
  have hρ : 0 < ρ := bandRadius_pos hT0
  set D := δ * Real.exp (T / 2) * (helmP0 L k M + helmP1 L * (T / (8 * L))) ^ 2 +
    J * (volume (symmDiff Ω₁ Ω₂)).toReal with hD
  have hD0 : 0 ≤ D := by positivity
  have hCE := helmCE_nonneg (k := k) hL.le hM0
  have hE : 0 ≤ D + helmCE L k M / T := by positivity
  have hF : ∀ ζ ∈ closedBall (0 : R3) ρ,
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ≤
        D + helmCE L k M / T := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    have h := norm_fourier_interior_le_of_dataDist_band hΩ₁ hΩ₂ hR hΩ₁sub hΩ₂sub k η₁ η₂
      hRL hM₁ hM₂ hδ hdata hT1 hT2 hT3 hJ hfJ ζ hζ
    linarith
  have hL2 := norm_contrastL2_le_of_fourier_ball' (hΩ₁.inter hΩ₂) hR
    (Set.inter_subset_left.trans hΩ₁sub) _ hα hSH hρ hE hF hsob_int hsob_le
  have hbal := optimal_cutoff_balance (A := Real.sqrt (4 * Real.pi / 3) * helmCE L k M)
    (B := S_H) hα (inv_pos.mpr hT0)
  have hbal' : Real.sqrt (4 * Real.pi / 3) * helmCE L k M * T⁻¹ * ρ ^ ((3 : ℝ) / 2) +
      S_H / ρ ^ α = (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
        (T⁻¹) ^ (2 * α / (2 * α + 3)) := hbal
  calc _ ≤ Real.sqrt (4 * Real.pi / 3) * (D + helmCE L k M / T) * ρ ^ ((3 : ℝ) / 2) +
        S_H / ρ ^ α := hL2
    _ = Real.sqrt (4 * Real.pi / 3) * D * ρ ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M * T⁻¹ * ρ ^ ((3 : ℝ) / 2) +
          S_H / ρ ^ α) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hbal']

/-- **Joint logarithmic interior stability under data error `δ` and boundary mismatch `Ω₁ △ Ω₂`.**
Schedule `T = log(1/δ)`: the surface-error term enters linearly with only the polylogarithmic
factor `bandRadius α (log(1/δ)) ^ (3/2)`. -/
theorem knownBoundary_helmholtz_log_stability {Ω₁ Ω₂ : Set R3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) {R : ℝ} (hR : 0 < R)
    (hΩ₁sub : Ω₁ ⊆ closedBall (0 : R3) R) (hΩ₂sub : Ω₂ ⊆ closedBall (0 : R3) R)
    (k : ℝ) (η₁ η₂ : LInfR3 (Ω₁ ∪ Ω₂)) {L M δ α S_H J : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k
        (cgoPotential k (Ω₁ ∪ Ω₂) η₁) (cgoPotential k (Ω₁ ∪ Ω₂) η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hJ : 0 ≤ J)
    (hfJ : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ Ω₂),
      ‖contrastExt (Ω₁ ∪ Ω₂) (((k : ℂ) ^ 2) • (η₁ - η₂)) x‖ ≤ J)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    ‖(memLp_two_contrastExt (hΩ₁.inter hΩ₂) hR
        (Set.inter_subset_left.trans hΩ₁sub)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))).toLp
        (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂))))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (Real.sqrt δ * (helmP0 L k M + helmP1 L * (Real.log (1 / δ) / (8 * L))) ^ 2 +
            J * (volume (symmDiff Ω₁ Ω₂)).toReal) *
          bandRadius α (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hℓ0 : 0 < Real.log (1 / δ) := by linarith
  have h := knownBoundary_helmholtz_L2_stability_free hΩ₁ hΩ₂ hR hΩ₁sub hΩ₂sub k η₁ η₂ hRL
    hM₁ hM₂ hδ0.le hdata hα hSH hJ hfJ hsob_int hsob_le hℓ1 hℓ2
    (eightPiL_bandRadius_le hL hα hℓ0 hℓ3)
  rwa [mul_exp_half_log_inv hδ0] at h

/-- **Joint Krupchyk–Uhlmann `k`-increasing stability under data error and boundary mismatch.**
Schedule `T = log(1/δ) + 8 L |k|`: the surface-error term incurs NO `exp(4 L |k|)` factor. -/
theorem knownBoundary_helmholtz_increasing_stability_KU {Ω₁ Ω₂ : Set R3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) {R : ℝ} (hR : 0 < R)
    (hΩ₁sub : Ω₁ ⊆ closedBall (0 : R3) R) (hΩ₂sub : Ω₂ ⊆ closedBall (0 : R3) R)
    (k : ℝ) (η₁ η₂ : LInfR3 (Ω₁ ∪ Ω₂)) {L M δ α S_H J : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k
        (cgoPotential k (Ω₁ ∪ Ω₂) η₁) (cgoPotential k (Ω₁ ∪ Ω₂) η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hJ : 0 ≤ J)
    (hfJ : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ Ω₂),
      ‖contrastExt (Ω₁ ∪ Ω₂) (((k : ℂ) ^ 2) • (η₁ - η₂)) x‖ ≤ J)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    ‖(memLp_two_contrastExt (hΩ₁.inter hΩ₂) hR
        (Set.inter_subset_left.trans hΩ₁sub)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))).toLp
        (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂))))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (Real.exp (4 * L * |k|) * Real.sqrt δ *
            (helmP0 L k M + helmP1 L * ((Real.log (1 / δ) + 8 * L * |k|) / (8 * L))) ^ 2 +
            J * (volume (symmDiff Ω₁ Ω₂)).toReal) *
          bandRadius α (Real.log (1 / δ) + 8 * L * |k|) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ) + 8 * L * |k|)⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hk : 0 ≤ 8 * L * |k| := by positivity
  set T := Real.log (1 / δ) + 8 * L * |k| with hTdef
  have hT0 : 0 < T := by linarith
  have h := knownBoundary_helmholtz_L2_stability_free hΩ₁ hΩ₂ hR hΩ₁sub hΩ₂sub k η₁ η₂ hRL
    hM₁ hM₂ hδ0.le hdata hα hSH hJ hfJ hsob_int hsob_le (by linarith) (by linarith)
    (eightPiL_bandRadius_le hL hα hT0 (by linarith))
  have he : δ * Real.exp (T / 2) = Real.exp (4 * L * |k|) * Real.sqrt δ := by
    rw [← mul_exp_half_log_inv hδ0, hTdef, show (Real.log (1 / δ) + 8 * L * |k|) / 2 =
      Real.log (1 / δ) / 2 + 4 * L * |k| by ring, Real.exp_add]
    ring
  rwa [he] at h

/-- **Pure surface-error Hölder stability (`δ = 0`).**
When boundary data are exact (`δ = 0`) and `V_err = J · |Ω₁ △ Ω₂| > 0`, balancing at `T = V_err⁻¹`
gives an explicit Hölder rate `O(V_err^{2α / (2α + 3)})` for the interior `L²(Ω₁ ∩ Ω₂)` contrast. -/
theorem knownBoundary_pure_surface_holder_stability {Ω₁ Ω₂ : Set R3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) {R : ℝ} (hR : 0 < R)
    (hΩ₁sub : Ω₁ ⊆ closedBall (0 : R3) R) (hΩ₂sub : Ω₂ ⊆ closedBall (0 : R3) R)
    (k : ℝ) (η₁ η₂ : LInfR3 (Ω₁ ∪ Ω₂)) {L M α S_H J : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k
        (cgoPotential k (Ω₁ ∪ Ω₂) η₁) (cgoPotential k (Ω₁ ∪ Ω₂) η₂) 0)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hJ : 0 ≤ J)
    (hVpos : 0 < J * (volume (symmDiff Ω₁ Ω₂)).toReal)
    (hfJ : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ Ω₂),
      ‖contrastExt (Ω₁ ∪ Ω₂) (((k : ℂ) ^ 2) • (η₁ - η₂)) x‖ ≤ J)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hT1 : 8 * L ≤ (J * (volume (symmDiff Ω₁ Ω₂)).toReal)⁻¹)
    (hT2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ (J * (volume (symmDiff Ω₁ Ω₂)).toReal)⁻¹)
    (hT3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤
      (J * (volume (symmDiff Ω₁ Ω₂)).toReal)⁻¹) :
    ‖(memLp_two_contrastExt (hΩ₁.inter hΩ₂) hR
        (Set.inter_subset_left.trans hΩ₁sub)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))).toLp
        (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂))))‖ ≤
      (Real.sqrt (4 * Real.pi / 3) * (1 + helmCE L k M) + S_H) *
        (J * (volume (symmDiff Ω₁ Ω₂)).toReal) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  set V := J * (volume (symmDiff Ω₁ Ω₂)).toReal with hVdef
  have h := knownBoundary_helmholtz_L2_stability_free hΩ₁ hΩ₂ hR hΩ₁sub hΩ₂sub k η₁ η₂ hRL
    hM₁ hM₂ le_rfl hdata hα hSH hJ hfJ hsob_int hsob_le hT1 hT2
    (eightPiL_bandRadius_le hL hα (inv_pos.mpr hVpos) hT3)
  simp only [zero_mul, zero_add, inv_inv] at h
  have hexp : V * bandRadius α V⁻¹ ^ ((3 : ℝ) / 2) = V ^ (2 * α / (2 * α + 3)) := by
    unfold bandRadius
    rw [inv_inv, ← Real.rpow_mul hVpos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one V]
    rw [← Real.rpow_add hVpos]
    congr 1; field_simp; ring
  calc _ ≤ Real.sqrt (4 * Real.pi / 3) * V * bandRadius α V⁻¹ ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) * V ^ (2 * α / (2 * α + 3)) := h
    _ = Real.sqrt (4 * Real.pi / 3) * (V * bandRadius α V⁻¹ ^ ((3 : ℝ) / 2)) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) * V ^ (2 * α / (2 * α + 3)) := by ring
    _ = _ := by rw [hexp]; ring

/-! ### Section 4: non-vacuity consistency witness -/

/-- **Consistency witness with distinct supports `Ω₁ ≠ Ω₂`.**
All hypotheses of `knownBoundary_helmholtz_log_stability` hold simultaneously for
`Ω₁ = closedBall 0 (R / 2)` and `Ω₂ = closedBall 0 (3 * R / 4)`. -/
theorem knownBoundary_hyps_consistent (k : ℝ) {R L α : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (_hα : 0 < α) :
    ∃ (Ω₁ Ω₂ : Set R3), MeasurableSet Ω₁ ∧ MeasurableSet Ω₂ ∧ Ω₁ ≠ Ω₂ ∧
      Ω₁ ⊆ closedBall (0 : R3) R ∧ Ω₂ ⊆ closedBall (0 : R3) R ∧
      ∃ (η : LInfR3 (Ω₁ ∪ Ω₂)) (M δ S_H J : ℝ), ‖η‖ ≤ M ∧ 0 < δ ∧ 0 ≤ S_H ∧ 0 ≤ J ∧
        (∀ ξ : R3,
          HasBoxDataDistLe (cgoFrame ξ) L k
            (cgoPotential k (Ω₁ ∪ Ω₂) η) (cgoPotential k (Ω₁ ∪ Ω₂) η) δ) ∧
        (∀ᵐ x ∂volume.restrict (symmDiff Ω₁ Ω₂),
          ‖contrastExt (Ω₁ ∪ Ω₂) (((k : ℂ) ^ 2) • (η - η)) x‖ ≤ J) ∧
        Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η - η)))) ζ‖ ^ 2) volume ∧
        (∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η - η)))) ζ‖ ^ 2) ≤
          S_H ^ 2 ∧
        8 * L ≤ Real.log (1 / δ) ∧
        8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ) ∧
        (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ) := by
  let Ω₁ : Set R3 := closedBall (0 : R3) (R / 2)
  let Ω₂ : Set R3 := closedBall (0 : R3) (3 * R / 4)
  have hne : Ω₁ ≠ Ω₂ := by
    intro heq
    let p : R3 := EuclideanSpace.single 0 (3 * R / 4)
    have hp2 : p ∈ Ω₂ := by
      simp [Ω₂, p, PiLp.norm_single, abs_of_pos hR]
    have hp1 : p ∉ Ω₁ := by
      simp only [Ω₁, p, mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 3 * R / 4)]
      linarith
    exact hp1 (heq ▸ hp2)
  have hL : 0 < L := by linarith
  have hΩ₁m : MeasurableSet Ω₁ := isClosed_closedBall.measurableSet
  have hΩ₂m : MeasurableSet Ω₂ := isClosed_closedBall.measurableSet
  set ℓ := 8 * L + (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) with hℓdef
  have h2 : 0 ≤ (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) :=
    Real.rpow_nonneg (by positivity) _
  have hlog : Real.log (1 / Real.exp (-ℓ)) = ℓ := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hz : (((k : ℂ) ^ 2) • ((0 : LInfR3 (Ω₁ ∪ Ω₂)) - 0)) = 0 := by simp
  have hF0 : ∀ ζ : R3, 𝓕 (contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict 0)) ζ = 0 := by
    intro ζ
    have h0 : (interiorRestrict (0 : LInfR3 (Ω₁ ∪ Ω₂)) : R3 → ℂ) =ᵐ[volume.restrict (Ω₁ ∩ Ω₂)]
        0 := by
      have h1 : (interiorRestrict (0 : LInfR3 (Ω₁ ∪ Ω₂)) : R3 → ℂ) =ᵐ[volume.restrict (Ω₁ ∩ Ω₂)]
          ((0 : LInfR3 (Ω₁ ∪ Ω₂)) : R3 → ℂ) := MemLp.coeFn_toLp _
      have h2' : ((0 : LInfR3 (Ω₁ ∪ Ω₂)) : R3 → ℂ) =ᵐ[volume.restrict (Ω₁ ∩ Ω₂)] 0 :=
        ae_mono (Measure.restrict_mono (Set.inter_subset_left.trans Set.subset_union_left) le_rfl)
          (Lp.coeFn_zero _ _ _)
      exact h1.trans h2'
    have hae : contrastExt (Ω₁ ∩ Ω₂) (interiorRestrict 0) =ᵐ[volume] fun _ => (0 : ℂ) := by
      filter_upwards [(ae_restrict_iff' (hΩ₁m.inter hΩ₂m)).mp h0] with x hx
      unfold contrastExt
      by_cases hxI : x ∈ Ω₁ ∩ Ω₂
      · rw [indicator_of_mem hxI, hx hxI]; rfl
      · rw [indicator_of_notMem hxI]
    rw [Real.fourier_eq]
    refine (integral_congr_ae ?_).trans (integral_zero R3 ℂ)
    filter_upwards [hae] with x hx
    simp [hx]
  have hnorm0 : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ Ω₂),
      ‖contrastExt (Ω₁ ∪ Ω₂) (0 : LInfR3 (Ω₁ ∪ Ω₂)) x‖ ≤ 0 := by
    have h0 : ((0 : LInfR3 (Ω₁ ∪ Ω₂)) : R3 → ℂ) =ᵐ[volume.restrict (Ω₁ ∪ Ω₂)] 0 :=
      Lp.coeFn_zero _ _ _
    have hae : contrastExt (Ω₁ ∪ Ω₂) (0 : LInfR3 (Ω₁ ∪ Ω₂)) =ᵐ[volume] fun _ => (0 : ℂ) := by
      filter_upwards [(ae_restrict_iff' (hΩ₁m.union hΩ₂m)).mp h0] with x hx
      unfold contrastExt
      by_cases hxU : x ∈ Ω₁ ∪ Ω₂
      · rw [indicator_of_mem hxU, hx hxU]; rfl
      · rw [indicator_of_notMem hxU]
    filter_upwards [ae_restrict_of_ae hae] with x hx
    simp [hx]
  refine ⟨Ω₁, Ω₂, hΩ₁m, hΩ₂m, hne,
    closedBall_subset_closedBall (by linarith), closedBall_subset_closedBall (by linarith),
    0, 0, Real.exp (-ℓ), 0, 0, by simp, Real.exp_pos _, le_rfl, le_rfl,
    fun ξ => (hasBoxDataDistLe_self k _).mono (Real.exp_pos _).le,
    by rw [hz]; exact hnorm0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    simp only [hF0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact integrable_zero _ _ _
  · rw [hz]; simp [hF0]
  · rw [hlog]; linarith
  · rw [hlog]; simp only [mul_zero, zero_div]; linarith
  · rw [hlog]; linarith

end MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D
