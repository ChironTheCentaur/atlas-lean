/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.TrueFamNoGoCore3D
public import MathlibExt.Analysis.Scattering.TensorChartClassWitness3D
public import MathlibExt.Analysis.Scattering.CapToEuclid3D

/-!
# The former true-family condition is empty on the witness chart (5d step 6, red control)

On the witness chart `chart₁ (1/40)` (flat metric, `r = 1`, `d = 1/5`, `η = 1/40`, `η₂ = 1/10`) no
curve family is geodesic while in the region for every launch and launched by `Launch`. Hence the
former `TrueFamAll K₁'` is empty there (`trueFamAll_empty`), and every statement
`∀ fam, TrueFamAll K fam → …` was vacuous on this chart. This is the planted red control of the
restatement (c′) of `LocalInjectivity3D.TrueFam` (FAMILY_PLAN.md §0, REVIEW_FAMILY_PLAN_SECOND).

The launch: base point `z₀ = (log (48/47), 0, 0)` (so `x = 1/40`, `ρ = 6/5`, `Ψ z₀ = e₀`),
`λ = -20`, `θ = 0`. Its affine geodesic is the line `e₀ + τ(-1/80, 3/100, 0)`, which stays in
`‖·‖ ≤ 1 < 11/10` and reaches the artificial boundary `‖· + e₀/5‖ = s₀ = 47/40` before `τ = 5`.
A frame curve can never reach `x = 0` (`(x ∘ γ)' = (x ∘ γ)² vel₀`).

No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D
open MathlibExt.Analysis.Scattering.TrueFamNoGoCore3D
open MathlibExt.Analysis.Scattering.CapToEuclid3D (chrMap chrMap_apply chrMap_pullBy pullBy
  pullMetric_eq_pullBy)

/-- The height of the witness chart used here. -/
lemma hη40 : (1 / 40 : ℝ) ∈ Ioc 0 K₁.ηbar := by
  change (1 / 40 : ℝ) ∈ Ioc 0 (1 / 10); constructor <;> norm_num

/-- The chart. -/
abbrev c40 : ChartAt K₁' := chart₁ (1 / 40) hη40

lemma hs40 : 0 < s₀ 1 (1 / 5) (1 / 40) := by norm_num [s₀]

lemma s₀_40 : s₀ 1 (1 / 5) (1 / 40) = 47 / 40 := by norm_num [s₀]

lemma c40_ch : c40.ch = polarCapChart O₁ 1 (1 / 5) (1 / 40) (4 * (1 / 40)) G₁ c40.s₀_pos
    c40.mem.metric := rfl

/-! ## The connection facts of the flat chart -/

lemma chr_G₁ (w : E3) (m i j : Fin 3) : chr G₁ w m i j = 0 := by
  simp [chr, chrL, dg, fderiv_G₁]

lemma chrMap_G₁ (w : E3) : chrMap G₁ w = 0 := by
  ext a b k
  simp [chrMap_apply, chr_G₁]

section AnyHeight

variable {η : ℝ} (hs : 0 < s₀ 1 (1 / 5) η)
include hs

/-- `DΨ` is onto, at any height `η` with `s₀ > 0`. -/
lemma surj_fderiv_Ψη (w : E3) : Function.Surjective (fderiv ℝ (Ψ O₁ 1 (1 / 5) η) w) := by
  have hinj : Function.Injective (fderiv ℝ (Ψ O₁ 1 (1 / 5) η) w) := by
    intro a b h
    have := fderiv_Ψ_injective hs w (a := a - b) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.1 this
  exact (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (Ψ O₁ 1 (1 / 5) η) w : E3 →ₗ[ℝ] E3))).1 hinj

/-- The Christoffel law of the flat pullback: `DΨ Γ(a, b) = D²Ψ(a, b)`. -/
lemma lawη (w a b : E3) :
    fderiv ℝ (Ψ O₁ 1 (1 / 5) η) w
        (chrMap (pullMetric O₁ 1 (1 / 5) η G₁) w a b) =
      fderiv ℝ (fderiv ℝ (Ψ O₁ 1 (1 / 5) η)) w a b := by
  rw [pullMetric_eq_pullBy]
  have h := chrMap_pullBy (Ψ := Ψ O₁ 1 (1 / 5) η) (G := G₁) contDiff_Ψ
    (fun z => by unfold G₁; exact differentiableAt_const _)
    (fun z a b => by simp [G₁, real_inner_comm])
    (fun z a ha => by simpa [G₁] using real_inner_self_pos.2 ha) (surj_fderiv_Ψη hs w) a b
  rw [h, chrMap_G₁]
  simp

/-- `∇_{V_i} V_j = Σ_k Γ k i j V_k` in the form of the core lemma. -/
lemma covη (w : E3) (i j : Fin 3) :
    fderiv ℝ (fun w => frame 1 (1 / 5) η w j) w (frame 1 (1 / 5) η w i) +
        chrMap (pullMetric O₁ 1 (1 / 5) η G₁) w (frame 1 (1 / 5) η w i)
          (frame 1 (1 / 5) η w j) =
      ∑ k, Γp 1 (1 / 5) η (pullMetric O₁ 1 (1 / 5) η G₁) w k i j •
        frame 1 (1 / 5) η w k := by
  rw [← cov_frame hs w i j, cov, chrMap_apply]
  simp only [Finset.sum_smul]

end AnyHeight

lemma surj_fderiv_Ψ (w : E3) : Function.Surjective (fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) w) :=
  surj_fderiv_Ψη hs40 w

lemma law40 (w a b : E3) :
    fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) w
        (chrMap (pullMetric O₁ 1 (1 / 5) (1 / 40) G₁) w a b) =
      fderiv ℝ (fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40))) w a b := lawη hs40 w a b

lemma cov40 (w : E3) (i j : Fin 3) :
    fderiv ℝ (fun w => frame 1 (1 / 5) (1 / 40) w j) w (frame 1 (1 / 5) (1 / 40) w i) +
        chrMap (pullMetric O₁ 1 (1 / 5) (1 / 40) G₁) w (frame 1 (1 / 5) (1 / 40) w i)
          (frame 1 (1 / 5) (1 / 40) w j) =
      ∑ k, Γp 1 (1 / 5) (1 / 40) (pullMetric O₁ 1 (1 / 5) (1 / 40) G₁) w k i j •
        frame 1 (1 / 5) (1 / 40) w k := covη hs40 w i j

/-! ## The base point and the launch line -/

/-- The base point `z₀ = (log (48/47), 0, 0)`. -/
def z₀ : E3 := EuclideanSpace.single 0 (Real.log (48 / 47))

@[simp] lemma z₀_0 : z₀ 0 = Real.log (48 / 47) := by simp [z₀]
@[simp] lemma z₀_1 : z₀ 1 = 0 := by simp [z₀]
@[simp] lemma z₀_2 : z₀ 2 = 0 := by simp [z₀]

lemma exp_z₀ : rexp (z₀ 0) = 48 / 47 := by
  rw [z₀_0, Real.exp_log (by norm_num)]

lemma xc_z₀ : xc 1 (1 / 5) (1 / 40) z₀ = 1 / 40 := by
  rw [xc, exp_z₀, s₀_40]; norm_num

lemma ρc_z₀ : ρc 1 (1 / 5) (1 / 40) z₀ = 6 / 5 := by
  rw [ρc, exp_z₀, s₀_40]; norm_num

lemma uhat_z₀ : uhat z₀ = e 0 := by
  simp [uhat, lift]

lemma Ψ_z₀ : Ψ O₁ 1 (1 / 5) (1 / 40) z₀ = e 0 := by
  rw [Ψ, ρc_z₀, uhat_z₀]
  simp only [x₀, O₁, LinearIsometryEquiv.coe_refl, id, one_smul]
  ext k
  fin_cases k <;> norm_num [e_apply]

lemma c_eq : (1 / 5 : ℝ) • x₀ O₁ 1 = (1 / 5 : ℝ) • e 0 := by
  simp [x₀, O₁]

/-- `DΨ z₀ e₀ = (6/5) e₀`. -/
lemma fderiv_Ψ_e0 : fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) z₀ (e 0) = (6 / 5 : ℝ) • e 0 := by
  have hΨ : HasFDerivAt (Ψ O₁ 1 (1 / 5) (1 / 40)) (fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) z₀) z₀ :=
    ((contDiff_Ψ (n := 1)).differentiable one_ne_zero z₀).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => z₀ + t • e 0) (e 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 0)).const_add z₀
  have h1 := hΨ.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hform : ∀ t : ℝ, Ψ O₁ 1 (1 / 5) (1 / 40) (z₀ + t • e 0) =
      (-(1 / 5 : ℝ) + 6 / 5 * rexp t) • e 0 := by
    intro t
    have hu : uhat (z₀ + t • e 0) = e 0 := by simp [uhat, lift, e_apply]
    rw [Ψ, hu]
    simp only [ρc, x₀, O₁, LinearIsometryEquiv.coe_refl, id, one_smul]
    have : (z₀ + t • e 0) 0 = Real.log (48 / 47) + t := by simp [e_apply]
    rw [this, Real.exp_add, Real.exp_log (by norm_num), s₀_40]
    module
  have h2 : HasDerivAt (fun t : ℝ => (-(1 / 5 : ℝ) + 6 / 5 * rexp t) • e 0)
      ((6 / 5 * rexp 0) • e 0) 0 := by
    have := ((Real.hasDerivAt_exp 0).const_mul (6 / 5 : ℝ)).const_add (-(1 / 5 : ℝ))
    exact this.smul_const (e 0)
  have h3 : HasDerivAt (fun t : ℝ => Ψ O₁ 1 (1 / 5) (1 / 40) (z₀ + t • e 0))
      ((6 / 5 * rexp 0) • e 0) 0 := by
    simpa only [hform] using h2
  have := h1.unique h3
  rw [this, Real.exp_zero, mul_one]

/-- `DΨ z₀ e₁ = (6/5) e₁`. -/
lemma fderiv_Ψ_e1 : fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) z₀ (e 1) = (6 / 5 : ℝ) • e 1 := by
  have hΨ : HasFDerivAt (Ψ O₁ 1 (1 / 5) (1 / 40)) (fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) z₀) z₀ :=
    ((contDiff_Ψ (n := 1)).differentiable one_ne_zero z₀).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => z₀ + t • e 1) (e 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add z₀
  have h1 := hΨ.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hform : ∀ t : ℝ, Ψ O₁ 1 (1 / 5) (1 / 40) (z₀ + t • e 1) =
      -((1 / 5 : ℝ) • e 0) + (6 / 5 : ℝ) • ((√(1 + t ^ 2))⁻¹ • (e 0 + t • e 1)) := by
    intro t
    have h0 : (z₀ + t • e 1) 0 = Real.log (48 / 47) := by simp [e_apply]
    have h1' : (z₀ + t • e 1) 1 = t := by simp [e_apply]
    have h2' : (z₀ + t • e 1) 2 = 0 := by simp [e_apply]
    simp only [Ψ, ρc, uhat, lift, h0, h1', h2', x₀, O₁, LinearIsometryEquiv.coe_refl, id,
      one_smul, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rw [Real.exp_log (by norm_num), s₀_40]
    norm_num
  have hsq : HasDerivAt (fun t : ℝ => (√(1 + t ^ 2))⁻¹) 0 0 := by
    have hs : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * 0) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ))).const_add 1
    have hr := (hs.sqrt (by norm_num)).inv (by norm_num)
    convert hr using 1
    simp
  have hv : HasDerivAt (fun t : ℝ => e 0 + t • e 1) (e 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add (e 0)
  have h2 : HasDerivAt (fun t : ℝ =>
      -((1 / 5 : ℝ) • e 0) + (6 / 5 : ℝ) • ((√(1 + t ^ 2))⁻¹ • (e 0 + t • e 1)))
      ((6 / 5 : ℝ) • ((√(1 + 0 ^ 2))⁻¹ • e 1 + (0 : ℝ) • (e 0 + (0 : ℝ) • e 1))) 0 :=
    ((hsq.smul hv).const_smul (6 / 5 : ℝ)).const_add _
  have h3 : HasDerivAt (fun t : ℝ => Ψ O₁ 1 (1 / 5) (1 / 40) (z₀ + t • e 1))
      ((6 / 5 : ℝ) • ((√(1 + 0 ^ 2))⁻¹ • e 1 + (0 : ℝ) • (e 0 + (0 : ℝ) • e 1))) 0 := by
    simpa only [hform] using h2
  rw [h1.unique h3]
  simp

/-- The launch velocity `(-20, cos 0, sin 0)` in box coordinates:
`Σ vel_i V_i(z₀) = -(1/96) e₀ + (1/40) e₁`. -/
lemma W₀_eq : ∑ i, (WithLp.toLp 2 ![(-20 : ℝ), Real.cos 0, Real.sin 0] : E3) i •
      frame 1 (1 / 5) (1 / 40) z₀ i = (-(1 / 96) : ℝ) • e 0 + (1 / 40 : ℝ) • e 1 := by
  simp only [Fin.sum_univ_three, frame, scale, xc_z₀, ρc_z₀, Real.cos_zero, Real.sin_zero]
  simp [smul_smul]
  norm_num

lemma dΨ_W₀ : fderiv ℝ (Ψ O₁ 1 (1 / 5) (1 / 40)) z₀
      ((-(1 / 96) : ℝ) • e 0 + (1 / 40 : ℝ) • e 1) =
        (-(1 / 80) : ℝ) • e 0 + (3 / 100 : ℝ) • e 1 := by
  rw [map_add, map_smul, map_smul, fderiv_Ψ_e0, fderiv_Ψ_e1, smul_smul, smul_smul]
  norm_num

lemma norm_sq_e01 (a b : ℝ) : ‖a • e 0 + b • e 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, e_apply]

lemma line_norm (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 5) :
    ‖e 0 + τ • ((-(1 / 80) : ℝ) • e 0 + (3 / 100 : ℝ) • e 1)‖ < 1 + 4 * (1 / 40) := by
  have heq : e 0 + τ • ((-(1 / 80) : ℝ) • e 0 + (3 / 100 : ℝ) • e 1) =
      (1 - τ / 80) • e 0 + (3 * τ / 100) • e 1 := by
    module
  rw [heq]
  have hsq := norm_sq_e01 (1 - τ / 80) (3 * τ / 100)
  have hn := norm_nonneg ((1 - τ / 80) • e 0 + (3 * τ / 100) • e 1)
  nlinarith [hτ.1, hτ.2]

lemma line_hit :
    ‖e 0 + (5 : ℝ) • ((-(1 / 80) : ℝ) • e 0 + (3 / 100 : ℝ) • e 1) + (1 / 5 : ℝ) • e 0‖ ≤
      47 / 40 := by
  have heq : e 0 + (5 : ℝ) • ((-(1 / 80) : ℝ) • e 0 + (3 / 100 : ℝ) • e 1) + (1 / 5 : ℝ) • e 0 =
      (91 / 80 : ℝ) • e 0 + (3 / 20 : ℝ) • e 1 := by module
  rw [heq]
  have hsq := norm_sq_e01 (91 / 80) (3 / 20)
  have hn := norm_nonneg ((91 / 80 : ℝ) • e 0 + (3 / 20 : ℝ) • e 1)
  nlinarith

/-! ## The no-go -/

/-- **No frame family on `chart₁ (1/40)` is geodesic while in the region for every launch and
launched by `Launch`** (the brief's option (c), and a fortiori option (b)). -/
theorem no_geodesicOn_launch (fam : CurveFamily c40.ch)
    (hg : IsGeodesicOn fam univ c40.ch.region) (hL : Launch (K := K₁') fam) : False := by
  set γ := fam.γ z₀ (-20) 0 with hγdef
  set vel := fam.vel z₀ (-20) 0 with hveldef
  obtain ⟨hvc, hode⟩ := hg z₀ (-20) 0 (mem_univ _)
  have hγ : ∀ t, HasDerivAt γ (∑ i, vel t i • frame 1 (1 / 5) (1 / 40) (γ t) i) t :=
    fam.hasDerivAt_γ z₀ (-20) 0
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  -- the region
  have hRmem : ∀ w, w ∈ c40.ch.region ↔
      s₀ 1 (1 / 5) (1 / 40) < ‖Ψ O₁ 1 (1 / 5) (1 / 40) w + (1 / 5 : ℝ) • x₀ O₁ 1‖ ∧
        ‖Ψ O₁ 1 (1 / 5) (1 / 40) w‖ < 1 + 4 * (1 / 40) := by
    intro w
    change 0 < xc 1 (1 / 5) (1 / 40) w ∧ _ ↔ _
    rw [xc_eq (O := O₁) hs40 w]
    simp only [s₀]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  -- `x ∘ γ > 0` for all times
  have hxpos : ∀ t, 0 < xc 1 (1 / 5) (1 / 40) (γ t) := by
    have hu : ∀ t, HasDerivAt (fun s => xc 1 (1 / 5) (1 / 40) (γ s))
        (xc 1 (1 / 5) (1 / 40) (γ t) * (xc 1 (1 / 5) (1 / 40) (γ t) * vel t 0)) t := by
      intro t
      have h0 : HasDerivAt (fun s => γ s 0)
          ((∑ i, vel t i • frame 1 (1 / 5) (1 / 40) (γ t) i) 0) t := by
        have := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hγ t)
        simpa [Function.comp_def] using this
      have hval : (∑ i, vel t i • frame 1 (1 / 5) (1 / 40) (γ t) i) 0 =
          vel t 0 * scale 1 (1 / 5) (1 / 40) (γ t) 0 := by
        rw [sum_frame_apply (fun i => vel t i)]
      have hx := ((Real.hasDerivAt_exp _).comp t h0).sub_const 1 |>.const_mul
        (s₀ 1 (1 / 5) (1 / 40))
      refine hx.congr_deriv ?_
      rw [hval]
      rw [show scale 1 (1 / 5) (1 / 40) (γ t) 0 =
        xc 1 (1 / 5) (1 / 40) (γ t) ^ 2 / ρc 1 (1 / 5) (1 / 40) (γ t) by simp [scale]]
      have hρ : ρc 1 (1 / 5) (1 / 40) (γ t) = s₀ 1 (1 / 5) (1 / 40) * rexp (γ t 0) := rfl
      have hρ0 : ρc 1 (1 / 5) (1 / 40) (γ t) ≠ 0 := (ρc_pos hs40 _).ne'
      field_simp
      rw [hρ]
      simp only [xc]
      ring
    have ha : Continuous fun t => xc 1 (1 / 5) (1 / 40) (γ t) * vel t 0 :=
      (continuous_iff_continuousAt.2 fun t => (hu t).continuousAt).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hvc)
    intro t
    refine pos_of_hasDerivAt_mul ha hu ?_ t
    rw [show γ 0 = z₀ from fam.start _ _ _, xc_z₀]; norm_num
  have hpos : ∀ t, s₀ 1 (1 / 5) (1 / 40) <
      ‖Ψ O₁ 1 (1 / 5) (1 / 40) (γ t) + (1 / 5 : ℝ) • x₀ O₁ 1‖ := by
    intro t
    have := hxpos t
    rw [xc_eq (O := O₁) hs40] at this
    simp only [s₀]; linarith
  have hz : γ 0 = z₀ := fam.start _ _ _
  have hv0 : vel 0 = WithLp.toLp 2 ![(-20 : ℝ), Real.cos 0, Real.sin 0] := hL.2 z₀ (-20) 0
  have hW0 : ∑ i, vel 0 i • frame 1 (1 / 5) (1 / 40) (γ 0) i =
      (-(1 / 96) : ℝ) • e 0 + (1 / 40 : ℝ) • e 1 := by
    rw [hv0, hz, W₀_eq]
  have h0mem : γ 0 ∈ c40.ch.region := by
    rw [hz, hRmem, Ψ_z₀, c_eq, s₀_40]
    have he : e 0 + (1 / 5 : ℝ) • e 0 = (6 / 5 : ℝ) • e 0 + (0 : ℝ) • e 1 := by module
    have he' : e 0 = (1 : ℝ) • e 0 + (0 : ℝ) • e 1 := by module
    have h1 := norm_sq_e01 (6 / 5) 0
    have h2 := norm_sq_e01 1 0
    rw [← he] at h1
    rw [← he'] at h2
    constructor
    · nlinarith [norm_nonneg (e 0 + (1 / 5 : ℝ) • e 0)]
    · nlinarith [norm_nonneg (e 0)]
  refine no_frame_geodesic (Ψ := Ψ O₁ 1 (1 / 5) (1 / 40)) contDiff_Ψ
    (C := chrMap (pullMetric O₁ 1 (1 / 5) (1 / 40) G₁)) law40
    (V := frame 1 (1 / 5) (1 / 40)) (fun i => (contDiff_frame (n := 1) hs40 i).differentiable
      one_ne_zero)
    (Γ := Γp 1 (1 / 5) (1 / 40) (pullMetric O₁ 1 (1 / 5) (1 / 40) G₁)) cov40
    c40.ch.isOpen_region hRmem hγ (fun t ht => hode t ht) hpos
    h0mem
    (T := 5) (by norm_num) ?_ ?_
  · intro τ hτ
    rw [hW0, hz, Ψ_z₀, dΨ_W₀]
    exact line_norm τ hτ
  · rw [hW0, hz, Ψ_z₀, dΨ_W₀, c_eq, s₀_40]
    exact line_hit

/-- **The former true-family condition is empty on `chart₁ (1/40)`** (red control of the
restatement (c′)). -/
theorem trueFamAll_empty (fam : CurveFamily c40.ch) : ¬ TrueFamAll K₁' fam := fun h =>
  no_geodesicOn_launch fam (isGeodesicOn_of_isGeodesic h.1 _ _) h.2.2

end MathlibExt.Analysis.Scattering.TrueFamNoGoWitness3D
