/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D

/-!
# Step 6 (ii): a field the ray transform does not kill (tensor rigidity 5d)

On the witness chart `chart₁ (1/40)` with the true family `fam40`
(`TrueFamWitnessFamily3D.trueFam_fam40`), the smooth compactly supported field
`f = φ · I` (`φ` a smooth bump supported in a ball inside the region around
`z₀ = (log (48/47), 0, 0)`, `I` the identity in `Sym6`) has nonzero ray transform along the launch
`(z₀, 0, 0)`: the integrand is `φ(γ t) ‖vel t‖² ≥ 0`, continuous with compact support, and equal
to `1` at `t = 0` (`rayI_fbump_ne`). So the hypothesis `∀ z λ θ, χ λ ≠ 0 → rayI fam f z λ θ = 0` of
the headline is not automatic.

Route: `HANDOFF_STEP6_II.md` (herglotz-d1/t3-scat-4f/5d/step6). No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.TrueFamStep6ii3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D
open MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D (c40 z₀ xc_z₀ Ψ_z₀)
open MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D

/-- The identity of `Sym6`. -/
def Id6 : Sym6 := toSym6 fun i j => if i = j then 1 else 0

lemma inner_symPair_Id6 (a : E3) : inner ℂ (symPair a) Id6 = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [symPair, Id6, toSym6, PiLp.inner_apply, Fin.sum_univ_succ, symIdx, symCoef,
    Real.norm_eq_abs, sq_abs]
  ring

lemma z₀_mem : z₀ ∈ reg40 := by
  rw [mem_regη, xc_z₀, Ψ_z₀]
  refine ⟨by norm_num, ?_⟩
  simp [e]

lemma exists_ball : ∃ ε > 0, Metric.ball z₀ ε ⊆ reg40 :=
  Metric.isOpen_iff.1 c40.ch.isOpen_region z₀ z₀_mem

/-- The bump's radius. -/
def εb : ℝ := exists_ball.choose

lemma εb_pos : 0 < εb := exists_ball.choose_spec.1

/-- A smooth bump at `z₀` supported in the region. -/
def φb : ContDiffBump z₀ := ⟨εb / 2, εb, by linarith [εb_pos], by linarith [εb_pos]⟩

lemma support_φb : Function.support φb ⊆ reg40 := by
  rw [φb.support_eq]; exact exists_ball.choose_spec.2

/-- **The field**: `f = φ · I`, smooth with compact support in the region. -/
def fbump (y : E3) : Sym6 := ((φb y : ℝ) : ℂ) • Id6

lemma contDiff_fbump : ContDiff ℝ ∞ fbump := by
  change ContDiff ℝ ∞ fun y => ((φb y : ℝ) : ℂ) • Id6
  have h1 : ContDiff ℝ ∞ fun y => (φb y : ℝ) := φb.contDiff
  exact (Complex.ofRealCLM.contDiff.comp h1).smul (contDiff_const (c := Id6))

lemma hasCompactSupport_fbump : HasCompactSupport fbump :=
  φb.hasCompactSupport.smul_right

/-- **Step 6 (ii): the ray transform of `fbump` along the launch `(z₀, 0, 0)` is not zero.** -/
theorem rayI_fbump_ne : rayI fam40 fbump z₀ 0 0 ≠ 0 := by
  have hx : xc 1 (1 / 5) (1 / 40) z₀ ≠ 0 := by rw [xc_z₀]; norm_num
  have hlam : |(0 : ℝ)| < 1 / 2 := by norm_num
  set h : ℝ → ℝ := fun t => φb (γf (1 / 40) z₀ 0 0 t) * ‖velf (1 / 40) z₀ 0 0 t‖ ^ 2 with hh
  -- the integrand is the real function `h`
  have hint : ∀ t, c40.ch.region.indicator (fun _ => (1 : ℂ)) (fam40.γ z₀ 0 0 t) *
      inner ℂ (symPair (fam40.vel z₀ 0 0 t)) (fbump (fam40.γ z₀ 0 0 t)) = ((h t : ℝ) : ℂ) := by
    intro t
    change reg40.indicator (fun _ => (1 : ℂ)) (γf (1 / 40) z₀ 0 0 t) *
      inner ℂ (symPair (velf (1 / 40) z₀ 0 0 t)) (fbump (γf (1 / 40) z₀ 0 0 t)) = _
    rw [fbump, inner_smul_right, inner_symPair_Id6, hh]
    by_cases hr : γf (1 / 40) z₀ 0 0 t ∈ reg40
    · rw [indicator_of_mem hr]; push_cast; ring
    · have h0 : φb (γf (1 / 40) z₀ 0 0 t) = 0 := by
        by_contra hne; exact hr (support_φb hne)
      simp only [h0, Complex.ofReal_zero, zero_mul, mul_zero]
  have hray : rayI fam40 fbump z₀ 0 0 = ((∫ t, h t : ℝ) : ℂ) := by
    rw [rayI]
    simp only [hint]
    exact integral_ofReal
  rw [hray, Complex.ofReal_ne_zero]
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) ?_ ?_ ?_ ?_).ne'
  · exact (φb.continuous.comp (continuous_γf hx 0 0)).mul
      ((continuous_velf (η := 1 / 40) z₀ 0 0).norm.pow 2)
  · refine HasCompactSupport.intro (K := Icc (cd (1 / 40) z₀ 0 0).1 (cd (1 / 40) z₀ 0 0).2.1)
      isCompact_Icc fun t ht => ?_
    have h0 : φb (γf (1 / 40) z₀ 0 0 t) = 0 := by
      by_contra hne
      exact ht (Ioo_subset_Icc_self (mem_Ioo_of_reg hx hlam (support_φb hne)))
    simp only [hh, h0, zero_mul]
  · intro t
    exact mul_nonneg φb.nonneg (sq_nonneg _)
  · have hγ0 : γf (1 / 40) z₀ 0 0 0 = z₀ := fam40.start z₀ 0 0
    have hv0 : velf (1 / 40) z₀ 0 0 0 = WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0] :=
      launch_fam40.2 z₀ 0 0
    simp only [hh, hγ0, hv0, φb.one_of_mem_closedBall (Metric.mem_closedBall_self
      (by linarith [εb_pos] : (0 : ℝ) ≤ εb / 2))]
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]

end MathlibExt.Analysis.Scattering.TrueFamStep6ii3D
