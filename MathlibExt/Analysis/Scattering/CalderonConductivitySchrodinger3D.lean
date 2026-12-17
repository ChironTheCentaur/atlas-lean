/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# Calderón Conductivity via the Liouville Gauge: Schrödinger Reduction in 3D

Track D, rung D4. For a conductivity `γ : ℝ³ → ℝ` of class `C²` with `γ > 0`, write
`σ = γ^{1/2}` and `q = Δσ / σ` (the **Liouville potential**, `liouvillePotential`).

1. **Liouville gauge (`condOp_eq_sqrt_mul_schrodinger`, `conductivity_iff_schrodinger`).**
   For every `C²` function `u`, `div(γ ∇u) = σ (Δ(σ u) - q σ u)` pointwise, with the divergence
   written in standard coordinates (`condOp`) and `Δ` Mathlib's Laplacian. Hence for every `C²`
   function `v`, the gauge `u = γ^{-1/2} v` gives `div(γ ∇u) = 0 ⇔ (-Δ + q) v = 0` on all of `ℝ³`.
2. **Picone uniqueness of `γ` from `q` (`picone_energy_eq_zero`, `picone_liouville_energy_eq_zero`,
   `liouvillePotential_injective`).** If `γ₁, γ₂` are `C²`, positive, `≡ 1` outside the ball
   `B_R`, and have the same Liouville potential, then `w = σ₂ / σ₁` satisfies
   `div(γ₁ ∇w) = 0`, the Picone energy `∫ γ₁ ‖∇w‖² = 0`, so `w ≡ 1` and `γ₁ = γ₂`.
3. **Coupling to the 3D Faddeev–CGO inversion (`liouvilleContrast`,
   `calderon_liouville_cgo_uniqueness_3D`, `calderon_liouville_cgo_log_stability`).** The
   potential `q` is continuous and vanishes off `B_R`; `-q` defines a bounded contrast on
   `closedBall 0 R`. Equality of the high-`s` Faddeev–CGO scattering transforms
   (`k = 1`, contrast `η = -q`) at every frequency determines `γ`; the Alessandrini log-stability
   estimate of `NoisyFaddeevCGOInversion3D` applies verbatim to `η = -q`
   (`contrastExt_liouvilleContrast_ae` identifies its `L²` target with `-q`).
4. **Non-vacuity (`exists_nontrivial_liouville_conductivity`).** A smooth bump conductivity
   `γ = (1 + φ)²` with `γ(0) = 4`, `γ ≡ 1` off `B_1`, whose Liouville potential is not
   identically zero.

## Scope (what is NOT proved here)

The data in `calderon_liouville_cgo_uniqueness_3D` are the Faddeev–CGO scattering transforms of the
potential `q` for `(Δ + 1 - q) u = 0` (the Helmholtz CGO operator of `FaddeevCGOInversion3D` with
`k = 1`, `η = -q`), i.e. Schrödinger data at energy `1`. They are **not** the Dirichlet-to-Neumann
map of `γ`: the link "DtN map of `γ` determines these transforms" (Alessandrini's identity plus
boundary determination) is not formalized. This file therefore proves uniqueness and stability of
`γ` from CGO data of its Liouville potential, not the full Calderón problem from boundary data.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D

open MeasureTheory Metric Set Filter Topology _root_.InnerProductSpace Laplacian FourierTransform

open scoped ENNReal

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ### Section 1: coordinate calculus and the Liouville gauge -/

section Gauge

theorem mul_div_self_cancel {a b : ℝ} (ha : a ≠ 0) : a * (b / a) = b := by
  field_simp

/-- The standard orthonormal coordinate basis of `ℝ³`. -/
abbrev e3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- Directional derivative `∂_v f`. -/
def pd (v : R3) (f : R3 → ℝ) : R3 → ℝ := fun x => fderiv ℝ f x v

/-- The conductivity operator `div(γ ∇u) = ∑ᵢ ∂ᵢ (γ ∂ᵢ u)` in standard coordinates. -/
def condOp (γ u : R3 → ℝ) (x : R3) : ℝ :=
  ∑ i, pd (e3 i) (fun y => γ y * pd (e3 i) u y) x

/-- The Liouville potential `q = Δ(γ^{1/2}) / γ^{1/2}`. -/
def liouvillePotential (γ : R3 → ℝ) (x : R3) : ℝ :=
  Δ (fun y => √(γ y)) x / √(γ x)

theorem contDiff_pd {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (v : R3) : ContDiff ℝ 1 (pd v f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem continuous_pd {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (v : R3) : Continuous (pd v f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem pd_mul {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : R3) :
    pd v (fun y => f y * g y) = fun y => pd v f y * g y + f y * pd v g y := by
  funext y
  simp only [pd, fderiv_fun_mul (hf y) (hg y)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem pd_add {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : R3) :
    pd v (fun y => f y + g y) = fun y => pd v f y + pd v g y := by
  funext y
  simp only [pd, fderiv_fun_add (hf y) (hg y), _root_.add_apply]

/-- Mathlib's Laplacian in standard coordinates: `Δ f = ∑ᵢ ∂ᵢ ∂ᵢ f` for `f ∈ C²`. -/
theorem laplacian_eq_sum_pd {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (x : R3) :
    Δ f x = ∑ i, pd (e3 i) (pd (e3 i) f) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e3]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ f) x (e3 i) (e3 i) = fderiv ℝ (fun y => fderiv ℝ f y (e3 i)) x (e3 i)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- One-direction gauge identity:
`∂(σ² ∂u) = σ ∂∂(σ u) - σ u ∂∂σ`. -/
theorem pd_sq_mul_pd {σ u : R3 → ℝ} (hσ : ContDiff ℝ 2 σ) (hu : ContDiff ℝ 2 u) (v x : R3) :
    pd v (fun y => σ y ^ 2 * pd v u y) x =
      σ x * pd v (pd v (fun y => σ y * u y)) x - σ x * u x * pd v (pd v σ) x := by
  have dσ : Differentiable ℝ σ := hσ.differentiable two_ne_zero
  have du : Differentiable ℝ u := hu.differentiable two_ne_zero
  have dσ' : Differentiable ℝ (pd v σ) := (contDiff_pd hσ v).differentiable one_ne_zero
  have du' : Differentiable ℝ (pd v u) := (contDiff_pd hu v).differentiable one_ne_zero
  have hL : (fun y => σ y ^ 2 * pd v u y) = fun y => σ y * (σ y * pd v u y) :=
    funext fun y => by ring
  have h1 : pd v (fun y => σ y * (σ y * pd v u y)) = fun y =>
      pd v σ y * (σ y * pd v u y) + σ y * pd v (fun y => σ y * pd v u y) y :=
    pd_mul dσ (dσ.mul du') v
  have h2 : pd v (fun y => σ y * pd v u y) = fun y =>
      pd v σ y * pd v u y + σ y * pd v (pd v u) y := pd_mul dσ du' v
  have h3 : pd v (fun y => σ y * u y) = fun y => pd v σ y * u y + σ y * pd v u y :=
    pd_mul dσ du v
  have h4 : pd v (fun y => pd v σ y * u y + σ y * pd v u y) = fun y =>
      pd v (fun y => pd v σ y * u y) y + pd v (fun y => σ y * pd v u y) y :=
    pd_add (dσ'.mul du) (dσ.mul du') v
  have h5 : pd v (fun y => pd v σ y * u y) = fun y =>
      pd v (pd v σ) y * u y + pd v σ y * pd v u y := pd_mul dσ' du v
  simp only [hL, h1, h2, h3, h4, h5]
  ring

/-- **Coordinate gauge identity.** For `σ, u ∈ C²`:
`div(σ² ∇u) = σ Δ(σ u) - σ u Δσ`. -/
theorem condOp_sq_eq {σ u : R3 → ℝ} (hσ : ContDiff ℝ 2 σ) (hu : ContDiff ℝ 2 u) (x : R3) :
    condOp (fun y => σ y ^ 2) u x = σ x * Δ (fun y => σ y * u y) x - σ x * u x * Δ σ x := by
  rw [laplacian_eq_sum_pd (hσ.mul hu), laplacian_eq_sum_pd hσ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => pd_sq_mul_pd hσ hu (e3 i) x

theorem contDiff_sqrt {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) :
    ContDiff ℝ 2 (fun y => √(γ y)) :=
  hγ.sqrt fun y => (hpos y).ne'

/-- **Liouville gauge identity.** For `γ ∈ C²`, `γ > 0`, and `u ∈ C²`:
`div(γ ∇u) = γ^{1/2} (Δ(γ^{1/2} u) - q γ^{1/2} u)` with `q = Δ(γ^{1/2}) / γ^{1/2}`. -/
theorem condOp_eq_sqrt_mul_schrodinger {γ u : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hpos : ∀ x, 0 < γ x) (hu : ContDiff ℝ 2 u) (x : R3) :
    condOp γ u x = √(γ x) *
      (Δ (fun y => √(γ y) * u y) x - liouvillePotential γ x * (√(γ x) * u x)) := by
  have hγeq : γ = fun y => √(γ y) ^ 2 := funext fun y => (Real.sq_sqrt (hpos y).le).symm
  have hs : 0 < √(γ x) := Real.sqrt_pos.mpr (hpos x)
  rw [show condOp γ u x = condOp (fun y => √(γ y) ^ 2) u x from
    congrArg (fun g => condOp g u x) hγeq, condOp_sq_eq (contDiff_sqrt hγ hpos) hu x]
  unfold liouvillePotential
  field_simp

/-- **Conductivity ⇔ Schrödinger (Liouville gauge `u = γ^{-1/2} v`).** For `γ ∈ C²`, `γ > 0`, and
every `v ∈ C²`: `div(γ ∇(γ^{-1/2} v)) = 0` on `ℝ³` iff `(-Δ + q) v = 0` on `ℝ³`. -/
theorem conductivity_iff_schrodinger {γ v : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hpos : ∀ x, 0 < γ x) (hv : ContDiff ℝ 2 v) :
    (∀ x, condOp γ (fun y => v y / √(γ y)) x = 0) ↔
      ∀ x, -Δ v x + liouvillePotential γ x * v x = 0 := by
  have hσ := contDiff_sqrt hγ hpos
  have hne : ∀ y, √(γ y) ≠ 0 := fun y => (Real.sqrt_pos.mpr (hpos y)).ne'
  have hu : ContDiff ℝ 2 (fun y => v y / √(γ y)) := hv.div hσ hne
  have hσu : (fun y => √(γ y) * (v y / √(γ y))) = v :=
    funext fun y => mul_div_self_cancel (hne y)
  refine forall_congr' fun x => ?_
  rw [condOp_eq_sqrt_mul_schrodinger hγ hpos hu x, hσu, mul_div_self_cancel (hne x)]
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_left (hne x)
    linarith
  · intro h
    have : Δ v x - liouvillePotential γ x * v x = 0 := by linarith
    rw [this, mul_zero]

end Gauge

/-! ### Section 2: Picone energy and uniqueness of `γ` from `q` -/

section Picone

/-- **Picone energy identity.** If `γ ∈ C¹`, `w ∈ C²`, `w ≡ 1` outside `B_R`, and
`div(γ ∇w) = 0` on `ℝ³`, then `∫ γ ‖∇w‖² = 0` (with `‖∇w‖² = ∑ᵢ (∂ᵢ w)²`). -/
theorem picone_energy_eq_zero {γ w : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hw : ContDiff ℝ 2 w)
    {R : ℝ} (hw1 : ∀ x, R < ‖x‖ → w x = 1) (hdiv : ∀ x, condOp γ w x = 0) :
    ∫ x, γ x * ∑ i, pd (e3 i) w x ^ 2 = 0 := by
  set h : R3 → ℝ := fun y => w y - 1 with hh
  have hsupp : HasCompactSupport h := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp [h, hw1 x hx]
  have dw : Differentiable ℝ w := hw.differentiable two_ne_zero
  have dh : Differentiable ℝ h := dw.sub_const 1
  have hpdh : ∀ v, pd v h = pd v w := fun v => funext fun y => by
    simp only [pd, h, fderiv_sub_const]
  have hsuppD : ∀ v, HasCompactSupport (pd v w) := fun v => by
    rw [← hpdh v]; exact hsupp.fderiv_apply (𝕜 := ℝ) v
  have hcont_h : Continuous h := hw.continuous.sub continuous_const
  let F : Fin 3 → R3 → ℝ := fun i y => γ y * pd (e3 i) w y
  have hF : ∀ i, ContDiff ℝ 1 (F i) := fun i => hγ.mul (contDiff_pd hw (e3 i))
  have hint1 : ∀ i, Integrable (fun x => h x * pd (e3 i) (F i) x) := fun i =>
    (hcont_h.mul (continuous_pd (hF i) (e3 i))).integrable_of_hasCompactSupport
      (hsupp.mul_right)
  have key : ∀ i, ∫ x, h x * pd (e3 i) (F i) x = -∫ x, γ x * pd (e3 i) w x ^ 2 := by
    intro i
    have hcF : Continuous (F i) := (hF i).continuous
    have hcD : Continuous (pd (e3 i) w) := continuous_pd (hw.of_le (by norm_num)) (e3 i)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := h) (g := F i) (v := e3 i)
      (by
        rw [show (fun x => fderiv ℝ h x (e3 i) * F i x) = fun x => pd (e3 i) w x * F i x from
          funext fun x => by rw [← hpdh]; rfl]
        exact (hcD.mul hcF).integrable_of_hasCompactSupport (hsuppD (e3 i)).mul_right)
      (hint1 i)
      ((hcont_h.mul hcF).integrable_of_hasCompactSupport hsupp.mul_right)
      (fun x _ => dh x) (fun x _ => (hF i).differentiable one_ne_zero x)
    change ∫ x, h x * pd (e3 i) (F i) x = _ at hibp
    rw [hibp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change pd (e3 i) h x * F i x = γ x * pd (e3 i) w x ^ 2
    rw [hpdh]
    simp only [F]
    ring
  have hzero : ∫ x, ∑ i, h x * pd (e3 i) (F i) x = 0 := by
    rw [show (fun x => ∑ i, h x * pd (e3 i) (F i) x) = fun _ => (0 : ℝ) from
      funext fun x => by rw [← Finset.mul_sum]; simp only [F]; rw [← condOp, hdiv x, mul_zero]]
    simp
  rw [integral_finsetSum _ fun i _ => hint1 i] at hzero
  simp only [key, Finset.sum_neg_distrib, neg_eq_zero] at hzero
  have hint2 : ∀ i, Integrable (fun x => γ x * pd (e3 i) w x ^ 2) := fun i =>
    (hγ.continuous.mul ((continuous_pd (hw.of_le (by norm_num)) (e3 i)).pow 2))
      |>.integrable_of_hasCompactSupport (by
        refine HasCompactSupport.mul_left ?_
        exact (hsuppD (e3 i)).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hint2 i]
  exact hzero

/-- **Picone rigidity.** If `γ ∈ C¹`, `γ > 0`, `w ∈ C²`, `w ≡ 1` outside `B_R` and
`div(γ ∇w) = 0` on `ℝ³`, then `w ≡ 1`. -/
theorem eq_one_of_condOp_eq_zero {γ w : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hpos : ∀ x, 0 < γ x)
    (hw : ContDiff ℝ 2 w) {R : ℝ} (hw1 : ∀ x, R < ‖x‖ → w x = 1)
    (hdiv : ∀ x, condOp γ w x = 0) (x : R3) : w x = 1 := by
  have hE := picone_energy_eq_zero hγ hw hw1 hdiv
  set g : R3 → ℝ := fun x => γ x * ∑ i, pd (e3 i) w x ^ 2 with hg
  have hcD : ∀ i, Continuous (pd (e3 i) w) := fun i =>
    continuous_pd (hw.of_le (by norm_num)) (e3 i)
  have hgc : Continuous g :=
    hγ.continuous.mul (continuous_finsetSum _ fun i _ => (hcD i).pow 2)
  have hg0 : 0 ≤ g := fun x =>
    mul_nonneg (hpos x).le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hgsupp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    have hloc : w =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact hw1 z hz
    have hd : fderiv ℝ w y = 0 := by rw [hloc.fderiv_eq]; simp
    simp [g, pd, hd]
  have hae := (integral_eq_zero_iff_of_nonneg hg0
    (hgc.integrable_of_hasCompactSupport hgsupp)).mp hE
  have hgz : g = 0 := (Continuous.ae_eq_iff_eq volume hgc continuous_const).mp hae
  have hpd0 : ∀ y i, pd (e3 i) w y = 0 := by
    intro y i
    have h1 : γ y * ∑ i, pd (e3 i) w y ^ 2 = 0 := congrFun hgz y
    have h2 : ∑ i, pd (e3 i) w y ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (hpos y).ne'
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (pd (e3 i) w y)).mp h2 i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
  have hfd : ∀ y, fderiv ℝ w y = 0 := by
    intro y
    apply ContinuousLinearMap.coe_injective
    refine (e3.toBasis).ext fun i => ?_
    simpa [OrthonormalBasis.coe_toBasis, pd] using hpd0 y i
  set y0 : R3 := (|R| + 1) • e3 0
  have hy0 : R < ‖y0‖ := by
    have hpos' : (0 : ℝ) < |R| + 1 := by positivity
    rw [norm_smul, e3.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_of_pos hpos']
    linarith [le_abs_self R]
  rw [is_const_of_fderiv_eq_zero (hw.differentiable two_ne_zero) hfd x y0, hw1 y0 hy0]

/-- **Picone identity for two conductivities with the same Liouville potential.** With
`σⱼ = γⱼ^{1/2}` and `q₁ = q₂`: `div(γ₁ ∇(σ₂/σ₁)) = 0`. -/
theorem condOp_ratio_eq_zero {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hq : ∀ x, liouvillePotential γ₁ x = liouvillePotential γ₂ x) (x : R3) :
    condOp γ₁ (fun y => √(γ₂ y) / √(γ₁ y)) x = 0 := by
  have hne₁ : ∀ y, √(γ₁ y) ≠ 0 := fun y => (Real.sqrt_pos.mpr (hpos₁ y)).ne'
  have hne₂ : √(γ₂ x) ≠ 0 := (Real.sqrt_pos.mpr (hpos₂ x)).ne'
  have hw : ContDiff ℝ 2 (fun y => √(γ₂ y) / √(γ₁ y)) :=
    (contDiff_sqrt hγ₂ hpos₂).div (contDiff_sqrt hγ₁ hpos₁) hne₁
  have hσw : (fun y => √(γ₁ y) * (√(γ₂ y) / √(γ₁ y))) = fun y => √(γ₂ y) :=
    funext fun y => mul_div_self_cancel (hne₁ y)
  rw [condOp_eq_sqrt_mul_schrodinger hγ₁ hpos₁ hw x, hσw, mul_div_self_cancel (hne₁ x), hq x]
  have : Δ (fun y => √(γ₂ y)) x = liouvillePotential γ₂ x * √(γ₂ x) := by
    unfold liouvillePotential; field_simp
  rw [this, sub_self, mul_zero]

/-- **Picone energy for two conductivities**: if `q₁ = q₂` and `γ₁ ≡ γ₂ ≡ 1` outside `B_R`, then
`∫ γ₁ ‖∇(γ₂^{1/2} / γ₁^{1/2})‖² = 0`. -/
theorem picone_liouville_energy_eq_zero {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁)
    (hγ₂ : ContDiff ℝ 2 γ₂) (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x) {R : ℝ}
    (h₁ : ∀ x, R < ‖x‖ → γ₁ x = 1) (h₂ : ∀ x, R < ‖x‖ → γ₂ x = 1)
    (hq : ∀ x, liouvillePotential γ₁ x = liouvillePotential γ₂ x) :
    ∫ x, γ₁ x * ∑ i, pd (e3 i) (fun y => √(γ₂ y) / √(γ₁ y)) x ^ 2 = 0 := by
  have hne₁ : ∀ y, √(γ₁ y) ≠ 0 := fun y => (Real.sqrt_pos.mpr (hpos₁ y)).ne'
  refine picone_energy_eq_zero (hγ₁.of_le (by norm_num))
    ((contDiff_sqrt hγ₂ hpos₂).div (contDiff_sqrt hγ₁ hpos₁) hne₁) (R := R) (fun x hx => ?_)
    (condOp_ratio_eq_zero hγ₁ hγ₂ hpos₁ hpos₂ hq)
  simp [h₁ x hx, h₂ x hx]

/-- **Uniqueness of the conductivity from its Liouville potential.** If `γ₁, γ₂ ∈ C²` are positive,
`≡ 1` outside `B_R`, and `Δ(γ₁^{1/2})/γ₁^{1/2} = Δ(γ₂^{1/2})/γ₂^{1/2}` on `ℝ³`, then `γ₁ = γ₂`. -/
theorem liouvillePotential_injective {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁)
    (hγ₂ : ContDiff ℝ 2 γ₂) (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x) {R : ℝ}
    (h₁ : ∀ x, R < ‖x‖ → γ₁ x = 1) (h₂ : ∀ x, R < ‖x‖ → γ₂ x = 1)
    (hq : ∀ x, liouvillePotential γ₁ x = liouvillePotential γ₂ x) : γ₁ = γ₂ := by
  have hne₁ : ∀ y, √(γ₁ y) ≠ 0 := fun y => (Real.sqrt_pos.mpr (hpos₁ y)).ne'
  have hw1 := eq_one_of_condOp_eq_zero (hγ₁.of_le (by norm_num)) hpos₁
    ((contDiff_sqrt hγ₂ hpos₂).div (contDiff_sqrt hγ₁ hpos₁) hne₁) (R := R)
    (fun x hx => by simp [h₁ x hx, h₂ x hx]) (condOp_ratio_eq_zero hγ₁ hγ₂ hpos₁ hpos₂ hq)
  funext x
  have hs : √(γ₂ x) = √(γ₁ x) := (div_eq_one_iff_eq (hne₁ x)).mp (hw1 x)
  rw [← Real.sq_sqrt (hpos₁ x).le, ← Real.sq_sqrt (hpos₂ x).le, hs]

end Picone

/-! ### Section 3: the Liouville potential as a Faddeev–CGO contrast -/

section Coupling

theorem liouvillePotential_eq_zero_of_far {γ : R3 → ℝ} {R : ℝ}
    (h : ∀ x, R < ‖x‖ → γ x = 1) {x : R3} (hx : R < ‖x‖) : liouvillePotential γ x = 0 := by
  have hloc : (fun y => √(γ y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    simp [h y hy]
  unfold liouvillePotential
  rw [(laplacian_congr_nhds hloc).eq_of_nhds, laplacian_const]
  simp

theorem continuous_liouvillePotential {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) :
    Continuous (liouvillePotential γ) := by
  have hσ := contDiff_sqrt hγ hpos
  have hΔ : Continuous (Δ fun y => √(γ y)) := by
    rw [show (Δ fun y => √(γ y)) = fun x => ∑ i, pd (e3 i) (pd (e3 i) fun y => √(γ y)) x from
      funext fun x => laplacian_eq_sum_pd hσ x]
    exact continuous_finsetSum _ fun i _ => continuous_pd (contDiff_pd hσ (e3 i)) (e3 i)
  exact hΔ.div hσ.continuous fun x => (Real.sqrt_pos.mpr (hpos x)).ne'

theorem memLp_liouvilleContrast {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    (R : ℝ) :
    MemLp (fun x => -((liouvillePotential γ x : ℝ) : ℂ)) ∞
      ((volume : Measure R3).restrict (closedBall (0 : R3) R)) := by
  have hc : Continuous fun x => -((liouvillePotential γ x : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_liouvillePotential hγ hpos)).neg
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn hc.continuousOn
  exact memLp_top_of_bound hc.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_closedBall hC)

/-- The bounded contrast `η = -q ∈ L^∞(closedBall 0 R)` of a `C²` positive conductivity. -/
def liouvilleContrast (γ : R3 → ℝ) (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) (R : ℝ) :
    LInfR3 (closedBall (0 : R3) R) :=
  (memLp_liouvilleContrast hγ hpos R).toLp _

/-- The zero-extended contrast of `liouvilleContrast` is `-q` almost everywhere on `ℝ³`
(when `γ ≡ 1` outside `B_R`). -/
theorem contrastExt_liouvilleContrast_ae {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hpos : ∀ x, 0 < γ x) {R : ℝ} (h : ∀ x, R < ‖x‖ → γ x = 1) :
    contrastExt (closedBall (0 : R3) R) (liouvilleContrast γ hγ hpos R) =ᵐ[volume]
      fun x => -((liouvillePotential γ x : ℝ) : ℂ) := by
  have hae := (memLp_liouvilleContrast hγ hpos R).coeFn_toLp
  rw [EventuallyEq, ae_restrict_iff' measurableSet_closedBall] at hae
  filter_upwards [hae] with x hx
  by_cases hxb : x ∈ closedBall (0 : R3) R
  · simp only [contrastExt, Set.indicator_of_mem hxb]
    exact hx hxb
  · have hfar : R < ‖x‖ := by rwa [mem_closedBall_zero_iff, not_le] at hxb
    simp [contrastExt, Set.indicator_of_notMem hxb, liouvillePotential_eq_zero_of_far h hfar]

/-- **Conductivity uniqueness from the Faddeev–CGO data of the Liouville potential (3D).**
Let `γ₁, γ₂ ∈ C²(ℝ³)` be positive with `γⱼ ≡ 1` outside `B_R`, and `L > 2R`. If for every
frequency `ξ ∈ ℝ³` the high-`s` Faddeev–CGO scattering transforms at `k = 1` of the contrasts
`ηⱼ = -qⱼ` (`qⱼ = Δ(γⱼ^{1/2})/γⱼ^{1/2}`) eventually agree, then `γ₁ = γ₂`.

The data are CGO transforms for `(Δ + 1 - q) u = 0`, not the Dirichlet-to-Neumann map of `γ`. -/
theorem calderon_liouville_cgo_uniqueness_3D {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁)
    (hγ₂ : ContDiff ℝ 2 γ₂) (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x) {R : ℝ}
    (hR : 0 < R) (h₁ : ∀ x, R < ‖x‖ → γ₁ x = 1) (h₂ : ∀ x, R < ‖x‖ → γ₂ x = 1) {L : ℝ}
    (hRL : 2 * R < L)
    (hdata : ∀ ξ : R3, ∀ᶠ s in atTop,
      cgoScatteringTransform measurableSet_closedBall hR subset_rfl 1
          (liouvilleContrast γ₁ hγ₁ hpos₁ R) ξ s hRL =
        cgoScatteringTransform measurableSet_closedBall hR subset_rfl 1
          (liouvilleContrast γ₂ hγ₂ hpos₂ R) ξ s hRL) :
    γ₁ = γ₂ := by
  have hη := sylvester_uhlmann_global_uniqueness_3D measurableSet_closedBall hR subset_rfl
    one_ne_zero hRL hdata
  have hae1 := contrastExt_liouvilleContrast_ae hγ₁ hpos₁ h₁
  have hae2 := contrastExt_liouvilleContrast_ae hγ₂ hpos₂ h₂
  rw [hη] at hae1
  have hq : liouvillePotential γ₁ =ᵐ[volume] liouvillePotential γ₂ := by
    filter_upwards [hae1, hae2] with x hx1 hx2
    have := hx1.symm.trans hx2
    exact_mod_cast neg_injective this
  have hq' := (Continuous.ae_eq_iff_eq volume (continuous_liouvillePotential hγ₁ hpos₁)
    (continuous_liouvillePotential hγ₂ hpos₂)).mp hq
  exact liouvillePotential_injective hγ₁ hγ₂ hpos₁ hpos₂ h₁ h₂ (congrFun hq')

/-- **Alessandrini–Novikov logarithmic `L²` stability for the Liouville potential.** The noisy
closed-form CGO reconstruction of `NoisyFaddeevCGOInversion3D` at `k = 1` recovers the contrast
`-q` of a `C²` positive conductivity (as the `L²` class of `contrastExt`, which is `-q` a.e. by
`contrastExt_liouvilleContrast_ae`) with error `O((log(1/δ))^{-2α/(2α+3)})`. -/
theorem calderon_liouville_cgo_log_stability {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hpos : ∀ x, 0 < γ x) {R : ℝ} (hR : 0 < R) {M α S_H : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hη : ‖liouvilleContrast γ hγ hpos R‖ ≤ M) {L c : ℝ} (hRL : 2 * R < L)
    (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L 1 M c R)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (closedBall (0 : R3) R) (liouvilleContrast γ hγ hpos R)) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (closedBall (0 : R3) R) (liouvilleContrast γ hγ hpos R)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {T_tilde : R3 → ℂ} (hT_meas : AEStronglyMeasurable T_tilde volume)
    (hnoise : ∀ ζ ∈ closedBall (0 : R3) ((Real.log (1 / δ)) ^ (2 / (2 * α + 3))),
      ‖T_tilde ((2 * Real.pi) • ζ) -
        cgoScatteringTransformTrunc (alessandriniTruncOrder δ) measurableSet_closedBall hR
          subset_rfl 1 (liouvilleContrast γ hγ hpos R) ((2 * Real.pi) • ζ)
          (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + 3))
    let F_noisy : R3 → ℂ := fun ζ => (((1 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
    let η_L2 : L2R 3 := (memLp_two_contrastExt measurableSet_closedBall hR subset_rfl
      (liouvilleContrast γ hγ hpos R)).toLp
        (contrastExt (closedBall (0 : R3) R) (liouvilleContrast γ hγ hpos R))
    ∃ hmem : MemLp ((closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (4 * Real.pi / 3) *
          (2 * ((1 : ℝ) ^ 2)⁻¹ + 2 * c * R * L ^ 4 * (1 : ℝ) ^ 2 * M ^ 2 / Real.pi) + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) :=
  noisy_cgo_alessandrini_L2_log_stability measurableSet_closedBall hR subset_rfl one_ne_zero hM hα
    hSH hη hRL hc hδ0 hδ_le hsob_int hsob_le hT_meas hnoise

end Coupling

/-! ### Section 4: non-vacuity -/

section Witness

theorem liouvillePotential_one (x : R3) : liouvillePotential (fun _ => (1 : ℝ)) x = 0 := by
  simp [liouvillePotential]

/-- **Non-vacuity.** There is a smooth conductivity `γ ≥ 1`, `γ ≡ 1` off `B_1`, `γ(0) = 4`, whose
Liouville potential is not identically zero (so its CGO contrast `-q` is a genuine scatterer). -/
theorem exists_nontrivial_liouville_conductivity :
    ∃ γ : R3 → ℝ, ContDiff ℝ 2 γ ∧ (∀ x, 1 ≤ γ x) ∧ (∀ x, 1 < ‖x‖ → γ x = 1) ∧ γ 0 = 4 ∧
      ∃ x, liouvillePotential γ x ≠ 0 := by
  let φ : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let γ : R3 → ℝ := fun x => (1 + φ x) ^ 2
  have hγ : ContDiff ℝ 2 γ := (contDiff_const.add φ.contDiff).pow 2
  have hge : ∀ x, 1 ≤ γ x := fun x => by
    have := φ.nonneg (x := x)
    simp only [γ]; nlinarith
  have hpos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le one_pos (hge x)
  have hfar : ∀ x, 1 < ‖x‖ → γ x = 1 := fun x hx => by
    have : φ x = 0 := φ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
    simp [γ, this]
  have h0 : γ 0 = 4 := by
    have : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp only [γ, this]; norm_num
  refine ⟨γ, hγ, hge, hfar, h0, ?_⟩
  by_contra hcon
  push Not at hcon
  have heq := liouvillePotential_injective hγ contDiff_const hpos (fun _ => one_pos) hfar
    (fun _ _ => rfl) (fun x => by rw [hcon x, liouvillePotential_one])
  have := congrFun heq 0
  rw [h0] at this
  norm_num at this

end Witness

end MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D
