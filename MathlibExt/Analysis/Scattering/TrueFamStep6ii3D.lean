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

On every witness chart `cη η = chart₁ η`, `η ∈ (0, 1/40]`, with the true family `famη η`
(`TrueFamWitnessFamily3D.trueFam_famη`), the smooth compactly supported field `f = φ · I` (`φ` a
smooth bump supported in a ball inside `region ∩ {‖Ψ‖ < r}`, so inside `M ∩ region`, around the base
point `zb η` with `Ψ (zb η) = (1 - η/2) e₀`, `x (zb η) = η/2`; `I` the identity in `Sym6`) has
nonzero ray transform along the kept launch `(zb η, 0, 0)` (`χ₁ 0 ≠ 0`): the integrand is
`φ(γ t) ‖vel t‖² ≥ 0`, continuous with compact support, and equal to `1` at `t = 0`
(`rayI_fbump_ne`, `step6ii_all`). So the hypothesis `∀ z λ θ, χ λ ≠ 0 → rayI fam f z λ θ = 0` of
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
open MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D
open MathlibExt.Analysis.Scattering.TrueFamMiss3D (Rη s₀η hsη)

/-- The identity of `Sym6`. -/
def Id6 : Sym6 := toSym6 fun i j => if i = j then 1 else 0

lemma inner_symPair_Id6 (a : E3) : inner ℂ (symPair a) Id6 = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [symPair, Id6, toSym6, PiLp.inner_apply, Fin.sum_univ_succ, symIdx, symCoef,
    Real.norm_eq_abs, sq_abs]
  ring

/-! ## The base point -/

/-- The base point `zb η = (log ((6/5 - η/2)/(6/5 - η)), 0, 0)`. -/
def zb (η : ℝ) : E3 := EuclideanSpace.single 0 (Real.log ((6 / 5 - η / 2) / (6 / 5 - η)))

variable {η : ℝ} [Fact (η ∈ Ioc 0 (1 / 40))]

lemma hη_mem : η ∈ Ioc 0 (1 / 40) := Fact.out

lemma exp_zb : rexp (zb η 0) = (6 / 5 - η / 2) / (6 / 5 - η) := by
  have h := (hη_mem (η := η))
  have h0 : zb η 0 = Real.log ((6 / 5 - η / 2) / (6 / 5 - η)) := by simp [zb]
  rw [h0]
  exact Real.exp_log (div_pos (by linarith [h.2]) (by linarith [h.2]))

lemma xc_zb : xc 1 (1 / 5) η (zb η) = η / 2 := by
  have h := (hη_mem (η := η))
  have hne : (6 / 5 - η) ≠ 0 := by linarith [h.2]
  have hne' : (6 - 5 * η) ≠ 0 := by linarith [h.2]
  have hne'' : (6 - η * 5) ≠ 0 := by linarith [h.2]
  rw [xc, exp_zb, s₀η η]
  field_simp
  ring

lemma ρc_zb : ρc 1 (1 / 5) η (zb η) = 6 / 5 - η / 2 := by
  have h := (hη_mem (η := η))
  have hne : (6 / 5 - η) ≠ 0 := by linarith [h.2]
  have hne' : (6 - 5 * η) ≠ 0 := by linarith [h.2]
  rw [ρc, exp_zb, s₀η η]
  field_simp

lemma Ψ_zb : Ψ O₁ 1 (1 / 5) η (zb η) = (1 - η / 2) • e 0 := by
  have hu : uhat (zb η) = e 0 := by simp [uhat, lift, zb]
  rw [Ψ, ρc_zb, hu]
  simp only [x₀, O₁, LinearIsometryEquiv.coe_refl, id, one_smul]
  module

lemma norm_Ψ_zb : ‖Ψ O₁ 1 (1 / 5) η (zb η)‖ = 1 - η / 2 := by
  have h := (hη_mem (η := η))
  rw [Ψ_zb, norm_smul, show ‖e 0‖ = 1 by simp [e], mul_one, Real.norm_of_nonneg (by linarith [h.2])]

/-- The open set `region ∩ {‖Ψ‖ < r}` (inside `M ∩ region`). -/
def Ωb (η : ℝ) [Fact (η ∈ Ioc 0 (1 / 40))] : Set E3 :=
  regη η ∩ {w | ‖Ψ O₁ 1 (1 / 5) η w‖ < 1}

lemma isOpen_Ωb : IsOpen (Ωb η) :=
  (cη η).ch.isOpen_region.inter (isOpen_lt (contDiff_Ψ (n := 0)).continuous.norm continuous_const)

lemma zb_mem : zb η ∈ Ωb η := by
  have h := (hη_mem (η := η))
  refine ⟨?_, ?_⟩
  · rw [mem_regη, xc_zb, norm_Ψ_zb]
    exact ⟨by linarith [h.1], by unfold Rη; linarith [h.1]⟩
  · change ‖Ψ O₁ 1 (1 / 5) η (zb η)‖ < 1
    rw [norm_Ψ_zb]; linarith [h.1]

lemma Ωb_sub : Ωb η ⊆ (cη η).M ∩ (cη η).ch.region := fun w hw =>
  ⟨(le_of_lt hw.2 : ‖Ψ O₁ 1 (1 / 5) η w‖ ≤ 1), hw.1⟩

lemma exists_ball : ∃ ε > 0, Metric.ball (zb η) ε ⊆ Ωb η :=
  Metric.isOpen_iff.1 isOpen_Ωb (zb η) zb_mem

/-- The bump's radius. -/
def εb (η : ℝ) [Fact (η ∈ Ioc 0 (1 / 40))] : ℝ := (exists_ball (η := η)).choose

lemma εb_pos : 0 < εb η := (exists_ball (η := η)).choose_spec.1

/-- A smooth bump at `zb η` supported in `Ωb η`. -/
def φb (η : ℝ) [Fact (η ∈ Ioc 0 (1 / 40))] : ContDiffBump (zb η) :=
  ⟨εb η / 2, εb η, by linarith [εb_pos (η := η)], by linarith [εb_pos (η := η)]⟩

lemma support_φb : Function.support (φb η) ⊆ Ωb η := by
  rw [(φb η).support_eq]; exact (exists_ball (η := η)).choose_spec.2

/-- **The field**: `f = φ · I`, smooth with compact support in `M ∩ region`. -/
def fbump (η : ℝ) [Fact (η ∈ Ioc 0 (1 / 40))] (y : E3) : Sym6 := ((φb η y : ℝ) : ℂ) • Id6

lemma contDiff_fbump : ContDiff ℝ ∞ (fbump η) := by
  change ContDiff ℝ ∞ fun y => ((φb η y : ℝ) : ℂ) • Id6
  have h1 : ContDiff ℝ ∞ fun y => (φb η y : ℝ) := (φb η).contDiff
  exact (Complex.ofRealCLM.contDiff.comp h1).smul (contDiff_const (c := Id6))

lemma hasCompactSupport_fbump : HasCompactSupport (fbump η) :=
  (φb η).hasCompactSupport.smul_right

lemma support_fbump : Function.support (fbump η) ⊆ (cη η).M ∩ (cη η).ch.region := by
  intro y hy
  refine Ωb_sub (support_φb fun h0 => hy ?_)
  simp [fbump, h0]

/-- **Step 6 (ii): the ray transform of `fbump η` along the launch `(zb η, 0, 0)` is not zero.** -/
theorem rayI_fbump_ne : rayI (famη η) (fbump η) (zb η) 0 0 ≠ 0 := by
  have hx : xc 1 (1 / 5) η (zb η) ≠ 0 := by
    rw [xc_zb]; linarith [(hη_mem (η := η)).1]
  have hlam : |(0 : ℝ)| < 1 / 2 := by norm_num
  set h : ℝ → ℝ := fun t => φb η (γf η (zb η) 0 0 t) * ‖velf η (zb η) 0 0 t‖ ^ 2 with hh
  have hsupp : ∀ t, φb η (γf η (zb η) 0 0 t) ≠ 0 → γf η (zb η) 0 0 t ∈ regη η :=
    fun t hne => (support_φb hne).1
  -- the integrand is the real function `h`
  have hint : ∀ t, (cη η).ch.region.indicator (fun _ => (1 : ℂ)) ((famη η).γ (zb η) 0 0 t) *
      inner ℂ (symPair ((famη η).vel (zb η) 0 0 t)) (fbump η ((famη η).γ (zb η) 0 0 t)) =
        ((h t : ℝ) : ℂ) := by
    intro t
    change (regη η).indicator (fun _ => (1 : ℂ)) (γf η (zb η) 0 0 t) *
      inner ℂ (symPair (velf η (zb η) 0 0 t)) (fbump η (γf η (zb η) 0 0 t)) = _
    rw [fbump, inner_smul_right, inner_symPair_Id6, hh]
    by_cases hr : γf η (zb η) 0 0 t ∈ regη η
    · rw [indicator_of_mem hr]; push_cast; ring
    · have h0 : φb η (γf η (zb η) 0 0 t) = 0 := by
        by_contra hne; exact hr (hsupp t hne)
      simp only [h0, Complex.ofReal_zero, zero_mul, mul_zero]
  have hray : rayI (famη η) (fbump η) (zb η) 0 0 = ((∫ t, h t : ℝ) : ℂ) := by
    rw [rayI]
    simp only [hint]
    exact integral_ofReal
  rw [hray, Complex.ofReal_ne_zero]
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) ?_ ?_ ?_ ?_).ne'
  · exact ((φb η).continuous.comp (continuous_γf hx 0 0)).mul
      ((continuous_velf (η := η) (zb η) 0 0).norm.pow 2)
  · refine HasCompactSupport.intro
      (K := Icc (cd η (zb η) 0 0).1 (cd η (zb η) 0 0).2.1) isCompact_Icc fun t ht => ?_
    have h0 : φb η (γf η (zb η) 0 0 t) = 0 := by
      by_contra hne
      exact ht (Ioo_subset_Icc_self (mem_Ioo_of_reg hx hlam (hsupp t hne)))
    simp only [hh, h0, zero_mul]
  · intro t
    exact mul_nonneg (φb η).nonneg (sq_nonneg _)
  · have hγ0 : γf η (zb η) 0 0 0 = zb η := (famη η).start (zb η) 0 0
    have hv0 : velf η (zb η) 0 0 0 = WithLp.toLp 2 ![0, Real.cos 0, Real.sin 0] :=
      (launch_famη (η := η)).2 (zb η) 0 0
    simp only [hh, hγ0, hv0, (φb η).one_of_mem_closedBall (Metric.mem_closedBall_self
      (by linarith [εb_pos (η := η)] : (0 : ℝ) ≤ εb η / 2))]
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]

/-- **Step 6 (ii) at every height `η ∈ (0, 1/40]`**: on the headline's chart `chart₁ η` there are a
true family and a smooth compactly supported field supported in `M ∩ region` whose ray transform is
nonzero on a kept launch. -/
theorem step6ii_all (η : ℝ) (hη : η ∈ Ioc 0 K₁.ηbar) (hη' : η ≤ 1 / 40) :
    ∃ fam : CurveFamily (chart₁ η hη).ch, TrueFam K₁' fam ∧
      ∃ f : E3 → Sym6, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        Function.support f ⊆ (chart₁ η hη).M ∩ (chart₁ η hη).ch.region ∧
        ∃ z lam θ, K₁'.χ lam ≠ 0 ∧ rayI fam f z lam θ ≠ 0 := by
  have : Fact (η ∈ Ioc 0 (1 / 40)) := ⟨⟨hη.1, hη'⟩⟩
  refine ⟨famη η, trueFam_famη, fbump η, contDiff_fbump, hasCompactSupport_fbump,
    support_fbump, zb η, 0, 0, ?_, rayI_fbump_ne⟩
  change χ₁ 0 ≠ 0
  norm_num [χ₁]

end MathlibExt.Analysis.Scattering.TrueFamStep6ii3D
