/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Magnetic Resonance Elastography Tomography in 3D

Track W, rung W4. MR elastography (MRE) images the time-harmonic displacement `u` of tissue
driven at frequency `ω` and seeks the shear modulus `μ` from the shear-wave equation
`∇·(μ∇u) + ρω²u = 0` (density `ρ` known). Fields may be real or complex (`RCLike 𝕜`; complex
`μ` covers the viscoelastic modulus `G' + iG''`).

## Model (pinned)

* `E3 = ℝ³`; `pd l f x = Df(x) e_l` (real Fréchet derivative), `lap`, `gradDot`,
  `flux μ u = ∇·(μ∇u)`, `mreResidual ρ ω μ u = ∇·(μ∇u) + ρω²u`,
  `algInv ρ ω u = −ρω²u/Δu` (direct algebraic inversion).
* Vector form (curl filtering): homogeneous isotropic Navier operator
  `navier λ μ ρ ω U j = μ ΔU_j + (λ+μ) ∂_j(∇·U) + ρω²U_j`; `curl`, `gradV`, `divV`.
* Noise: `conv e φ = e ⋆ φ` (Lebesgue measure on `ℝ³`), mollifier `φ_ε(y) = ε⁻³ φ(y/ε)`.
* Transport: characteristics `γ' = ∇u(γ)` (`gradE`).

## Main results

* **Exact identity** (`flux_eq`): `∇·(μ∇u) = μΔu + ∇μ·∇u` for `μ` differentiable, `u ∈ C²`.
* **Algebraic inversion, exactly when it is exact** (`algInv_sub`, `algInv_eq_iff`,
  `algInv_eq_of_grad_zero`, `algInv_eq_on_open`, `norm_algInv_sub_le`): if the equation holds
  and `Δu ≠ 0`, then `μ_alg − μ = (∇μ·∇u)/Δu` exactly; so `μ_alg = μ` iff `∇μ·∇u = 0`, in
  particular under local homogeneity `∇μ = 0` and on any open set where `μ` is constant; and
  `‖μ_alg − μ‖ ≤ Σ‖∂_lμ‖‖∂_lu‖/‖Δu‖`.
* **Homogeneity cannot be dropped** (`algInv_witness`): `μ = (1+x₁)²`, `u = (1+x₁)^{-1/2}`,
  `ρ = 1`, `ω = 1/2` solve the equation on `x₁ > −1` with `Δu ≠ 0`, yet `μ_alg = −μ/3`.
* **Curl filtering** (`curl_grad`, `curl_grad_add`, `navier_curlPair`, `navier_curl`,
  `curl_algInv`): `∇×∇p = 0`, so the curl of `∇p + V` sees only `V`; for a `C³` solution of
  the homogeneous Navier equation near `x`, every curl component solves
  `μΔq + ρω²q = 0` (`λ` and the pressure term drop out exactly), and `μ = −ρω²q/Δq` wherever
  `Δq ≠ 0`, whatever `λ`.
* **Mollified noise** (`pd_conv`, `lap_conv`, `abs_conv_le`, `integral_abs_pd_pd_mollifier`,
  `abs_lap_conv_mollifier_le`): for `φ ∈ C²_c` and noise `|e| ≤ δ`,
  `|Δ(e ⋆ φ_ε)(x)| ≤ ε⁻² δ Σ_l ‖∂_l²φ‖_{L¹}`: derivatives move to the kernel and the
  `L¹` norm of `∂_l²φ_ε` scales exactly as `ε⁻²`.
* **Transport (no homogeneity)** (`hasDerivAt_along`, `transport_unique`): along a
  characteristic `γ' = ∇u(γ)`, `μ∘γ` solves `(μ∘γ)' = −Δu(γ)(μ∘γ) − ρω²u(γ)`; two moduli for
  the same `u ∈ C²` that agree at `γ(0)` agree along `γ` on `[0, T]`.

## Scope (honest)

Pointwise classical calculus on all of `ℝ³`. NOT ATTACKED: the bias term
`Δ(u ⋆ φ_ε) − Δu` and the resulting `ε`-`δ` trade-off; existence of solutions of the MRE or
Navier equations (they are hypotheses); boundary-value problems, finite fields of view and
discrete data; transport existence (characteristics are given), stalling where `∇u = 0`, and
covering a region by characteristics; heterogeneous Navier (the curl filter assumes constant
`λ, μ` near `x`). Homogeneous isotropic Navier plane waves are in Track M5 (PR #623) and E3
(PR #565), cited, not re-proved.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D

open Filter Topology

/-- Physical space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Coordinate unit vector `e_l`. -/
def ev (l : Fin 3) : E3 := EuclideanSpace.single l 1

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Coordinate partial derivative `∂_l f(x) = Df(x) e_l` (real Fréchet derivative). -/
def pd (l : Fin 3) (f : E3 → 𝕜) (x : E3) : 𝕜 := fderiv ℝ f x (ev l)
/-- Laplacian `Δu = Σ_l ∂_l²u`. -/
def lap (u : E3 → 𝕜) (x : E3) : 𝕜 := ∑ l, pd l (fun y => pd l u y) x
/-- `∇f·∇g` (bilinear, no conjugation). -/
def gradDot (f g : E3 → 𝕜) (x : E3) : 𝕜 := ∑ l, pd l f x * pd l g x
/-- Divergence of the shear flux, `∇·(μ∇u)`. -/
def flux (μ u : E3 → 𝕜) (x : E3) : 𝕜 := ∑ l, pd l (fun y => μ y * pd l u y) x
/-- Residual of the time-harmonic MRE equation `∇·(μ∇u) + ρω²u`. -/
def mreResidual (ρ ω : ℝ) (μ u : E3 → 𝕜) (x : E3) : 𝕜 :=
  flux μ u x + ((ρ * ω ^ 2 : ℝ) : 𝕜) * u x
/-- Direct algebraic inversion `μ_alg = −ρω²u/Δu`. -/
def algInv (ρ ω : ℝ) (u : E3 → 𝕜) (x : E3) : 𝕜 := -(((ρ * ω ^ 2 : ℝ) : 𝕜) * u x) / lap u x

theorem differentiableAt_pd (l : Fin 3) {u : E3 → 𝕜} {x : E3} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fun y => pd l u y) x :=
  ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

theorem pd_mul (l : Fin 3) {f g : E3 → 𝕜} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd l (fun y => f y * g y) x = pd l f x * g x + f x * pd l g x := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp
  ring

/-- Exact product rule: `∇·(μ∇u) = μ Δu + ∇μ·∇u`. -/
theorem flux_eq {μ u : E3 → 𝕜} {x : E3} (hμ : DifferentiableAt ℝ μ x)
    (hu : ContDiffAt ℝ 2 u x) : flux μ u x = μ x * lap u x + gradDot μ u x := by
  simp only [flux, lap, gradDot, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_mul l hμ (differentiableAt_pd l hu)]
  ring

theorem mreResidual_eq {ρ ω : ℝ} {μ u : E3 → 𝕜} {x : E3} (hμ : DifferentiableAt ℝ μ x)
    (hu : ContDiffAt ℝ 2 u x) : mreResidual ρ ω μ u x =
      μ x * lap u x + gradDot μ u x + ((ρ * ω ^ 2 : ℝ) : 𝕜) * u x := by
  rw [mreResidual, flux_eq hμ hu]

/-- Exact error of the algebraic inversion: `μ_alg − μ = (∇μ·∇u)/Δu`. -/
theorem algInv_sub {ρ ω : ℝ} {μ u : E3 → 𝕜} {x : E3} (hμ : DifferentiableAt ℝ μ x)
    (hu : ContDiffAt ℝ 2 u x) (heq : mreResidual ρ ω μ u x = 0) (hΔ : lap u x ≠ 0) :
    algInv ρ ω u x - μ x = gradDot μ u x / lap u x := by
  rw [mreResidual_eq hμ hu] at heq
  rw [algInv, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
  linear_combination -heq

/-- The algebraic inversion is exact at `x` iff `∇μ·∇u = 0` there. -/
theorem algInv_eq_iff {ρ ω : ℝ} {μ u : E3 → 𝕜} {x : E3} (hμ : DifferentiableAt ℝ μ x)
    (hu : ContDiffAt ℝ 2 u x) (heq : mreResidual ρ ω μ u x = 0) (hΔ : lap u x ≠ 0) :
    algInv ρ ω u x = μ x ↔ gradDot μ u x = 0 := by
  rw [← sub_eq_zero, algInv_sub hμ hu heq hΔ, div_eq_zero_iff]
  simp [hΔ]

/-- Algebraic inversion under local homogeneity `∇μ(x) = 0`. -/
theorem algInv_eq_of_grad_zero {ρ ω : ℝ} {μ u : E3 → 𝕜} {x : E3} (hμ : DifferentiableAt ℝ μ x)
    (hu : ContDiffAt ℝ 2 u x) (heq : mreResidual ρ ω μ u x = 0) (hΔ : lap u x ≠ 0)
    (hgrad : ∀ l, pd l μ x = 0) : algInv ρ ω u x = μ x :=
  (algInv_eq_iff hμ hu heq hΔ).2 (by simp [gradDot, hgrad])

theorem pd_eq_zero_of_eventuallyEq_const {μ : E3 → 𝕜} {x : E3} {c : 𝕜}
    (h : μ =ᶠ[𝓝 x] fun _ => c) (l : Fin 3) : pd l μ x = 0 := by
  simp [pd, h.fderiv_eq]

/-- Locally homogeneous region: on an open set where `μ` is constant, the algebraic inversion
recovers `μ` wherever `Δu ≠ 0`. -/
theorem algInv_eq_on_open {ρ ω : ℝ} {μ u : E3 → 𝕜} {U : Set E3} {c : 𝕜} (hU : IsOpen U)
    (hc : ∀ y ∈ U, μ y = c) {x : E3} (hx : x ∈ U) (hu : ContDiffAt ℝ 2 u x)
    (heq : mreResidual ρ ω μ u x = 0) (hΔ : lap u x ≠ 0) : algInv ρ ω u x = μ x := by
  have hev : μ =ᶠ[𝓝 x] fun _ => c := Filter.eventually_of_mem (hU.mem_nhds hx) hc
  exact algInv_eq_of_grad_zero (hev.differentiableAt_iff.2 (differentiableAt_const c)) hu heq hΔ
    (pd_eq_zero_of_eventuallyEq_const hev)

/-- Quantitative error bound: `‖μ_alg − μ‖ ≤ (∑ ‖∂μ‖‖∂u‖)/‖Δu‖`. -/
theorem norm_algInv_sub_le {ρ ω : ℝ} {μ u : E3 → 𝕜} {x : E3} (hμ : DifferentiableAt ℝ μ x)
    (hu : ContDiffAt ℝ 2 u x) (heq : mreResidual ρ ω μ u x = 0) (hΔ : lap u x ≠ 0) :
    ‖algInv ρ ω u x - μ x‖ ≤ (∑ l, ‖pd l μ x‖ * ‖pd l u x‖) / ‖lap u x‖ := by
  rw [algInv_sub hμ hu heq hΔ, norm_div]
  gcongr
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_mul]


/-! ## Witness: algebraic inversion fails without local homogeneity -/

theorem hasFDerivAt_coord0 (x : E3) :
    HasFDerivAt (fun y : E3 => y 0) (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) x := by
  simpa using (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)

theorem contDiff_coord0 : ContDiff ℝ 2 (fun y : E3 => y 0) := by
  simpa using (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)

theorem pd_lift {F : ℝ → ℝ} {d : ℝ} {x : E3} (hF : HasDerivAt F d (1 + x 0)) (l : Fin 3) :
    pd l (fun y => F (1 + y 0)) x = if l = 0 then d else 0 := by
  have hc : HasFDerivAt (fun y : E3 => 1 + y 0) (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)
      x := (hasFDerivAt_coord0 x).const_add (1 : ℝ)
  have h := (hF.comp_hasFDerivAt x hc).fderiv
  simp only [Function.comp_def] at h
  simp only [pd, h, ev]
  fin_cases l <;> simp

theorem pd_pd_lift {F F' : ℝ → ℝ} {d : ℝ} {x : E3} (hx : 0 < 1 + x 0)
    (hF : ∀ t, 0 < t → HasDerivAt F (F' t) t) (hF' : HasDerivAt F' d (1 + x 0)) (l : Fin 3) :
    pd l (fun y => pd l (fun z => F (1 + z 0)) y) x = if l = 0 then d else 0 := by
  have hev : (fun y => pd l (fun z => F (1 + z 0)) y) =ᶠ[𝓝 x]
      fun y => if l = 0 then F' (1 + y 0) else 0 := by
    have hopen : IsOpen {y : E3 | 0 < 1 + y 0} :=
      isOpen_lt continuous_const (continuous_const.add contDiff_coord0.continuous)
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact pd_lift (hF _ hy) l
  have : pd l (fun y => pd l (fun z => F (1 + z 0)) y) x =
      pd l (fun y => if l = 0 then F' (1 + y 0) else 0) x := by
    have h2 := hev.fderiv_eq (𝕜 := ℝ)
    simp only [pd] at h2 ⊢
    rw [h2]
  rw [this]
  by_cases hl : l = 0
  · subst hl; simpa using pd_lift hF' 0
  · simp [hl, pd]

/-- Witness modulus `μ = (1 + x₁)²` (positive on `x₁ > −1`). -/
def muW (y : E3) : ℝ := (1 + y 0) ^ 2
/-- Witness displacement `u = (1 + x₁)^{-1/2}`. -/
def uW (y : E3) : ℝ := (1 + y 0) ^ (-(1 / 2) : ℝ)

theorem rpow_aux {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2) - 1 : ℝ) = t ^ (-(1 / 2) : ℝ) / t ∧
      t ^ (-(1 / 2) - 1 - 1 : ℝ) = t ^ (-(1 / 2) : ℝ) / t ^ 2 := by
  have h1 : t ^ (-(1 / 2) - 1 : ℝ) = t ^ (-(1 / 2) : ℝ) / t := by
    rw [Real.rpow_sub_one ht.ne']
  refine ⟨h1, ?_⟩
  rw [Real.rpow_sub_one ht.ne', h1, div_div, sq]

theorem hasDerivAt_uW {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (-(1 / 2) * (t ^ (-(1 / 2) : ℝ) / t)) t := by
  have := Real.hasDerivAt_rpow_const (x := t) (p := -(1 / 2)) (Or.inl ht.ne')
  rwa [(rpow_aux ht).1] at this

theorem hasDerivAt_uW' {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => -(1 / 2) * (s ^ (-(1 / 2) : ℝ) / s))
      (3 / 4 * (t ^ (-(1 / 2) : ℝ) / t ^ 2)) t := by
  have h := ((Real.hasDerivAt_rpow_const (x := t) (p := -(1 / 2)) (Or.inl ht.ne')).div
    (hasDerivAt_id t) ht.ne').const_mul (-(1 / 2) : ℝ)
  convert h using 1
  · funext s; simp
  · rw [(rpow_aux ht).1]; simp only [id]; field_simp; ring

/-- **Witness.** For `μ = (1+x₁)²`, `u = (1+x₁)^{-1/2}`, `ρ = 1`, `ω = 1/2`, the MRE equation
`∇·(μ∇u) + ρω²u = 0` holds on `x₁ > −1`, `Δu ≠ 0`, yet the algebraic inversion returns
`−μ/3` (wrong sign and size): local homogeneity cannot be dropped. -/
theorem algInv_witness (x : E3) (hx : 0 < 1 + x 0) :
    mreResidual 1 (1 / 2) muW uW x = 0 ∧ lap uW x ≠ 0 ∧ 0 < muW x ∧
      algInv 1 (1 / 2) uW x = -(muW x / 3) ∧ algInv 1 (1 / 2) uW x ≠ muW x := by
  set t := 1 + x 0 with ht
  have hs : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
  have hcu : ContDiffAt ℝ 2 uW x := by
    have hc : ContDiffAt ℝ 2 (fun y : E3 => 1 + y 0) x :=
      contDiffAt_const.add contDiff_coord0.contDiffAt
    exact (Real.contDiffAt_rpow_const_of_ne hx.ne').comp x hc
  have hdμ : DifferentiableAt ℝ muW x := by
    exact ((hasFDerivAt_coord0 x).const_add (1 : ℝ)).differentiableAt.pow 2
  have hpu : ∀ l, pd l uW x = if l = 0 then -(1 / 2) * (t ^ (-(1 / 2) : ℝ) / t) else 0 :=
    fun l => pd_lift (F := fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (hasDerivAt_uW hx) l
  have hpμ : ∀ l, pd l muW x = if l = 0 then 2 * t else 0 := by
    intro l
    change pd l (fun y => (fun s : ℝ => s ^ 2) (1 + y 0)) x = _
    have := pd_lift (F := fun s : ℝ => s ^ 2) (d := 2 * t) (x := x)
      (by simpa using hasDerivAt_pow 2 t) l
    exact this
  have hlap : lap uW x = 3 / 4 * (t ^ (-(1 / 2) : ℝ) / t ^ 2) := by
    simp only [lap, Fin.sum_univ_three]
    rw [show (uW : E3 → ℝ) = fun z => (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (1 + z 0) from rfl]
    rw [pd_pd_lift hx (fun s hs => hasDerivAt_uW hs) (hasDerivAt_uW' hx),
      pd_pd_lift hx (fun s hs => hasDerivAt_uW hs) (hasDerivAt_uW' hx),
      pd_pd_lift hx (fun s hs => hasDerivAt_uW hs) (hasDerivAt_uW' hx)]
    simp [ht]
  have hΔ : lap uW x ≠ 0 := by rw [hlap]; positivity
  have hres : mreResidual 1 (1 / 2) muW uW x = 0 := by
    rw [mreResidual_eq hdμ hcu, hlap]
    simp only [gradDot, Fin.sum_univ_three, hpu, hpμ, muW, uW, ← ht]
    simp
    field_simp
    ring
  have hμpos : 0 < muW x := by unfold muW; positivity
  have halg : algInv 1 (1 / 2) uW x = -(muW x / 3) := by
    rw [algInv, hlap]
    simp only [muW, uW, ← ht]
    push_cast
    field_simp
    ring
  refine ⟨hres, hΔ, hμpos, halg, ?_⟩
  rw [halg]; intro h; linarith


/-! ## Curl filtering -/

/-- Componentwise smoothness of a vector field `U : E3 → Fin 3 → 𝕜`. -/
def VecCD (n : ℕ) (U : E3 → Fin 3 → 𝕜) : Prop := ∀ j, ContDiff ℝ n (fun y => U y j)

theorem contDiff_pd {n : ℕ} (l : Fin 3) {f : E3 → 𝕜} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (fun y => pd l f y) :=
  (hf.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

theorem pd_sub (l : Fin 3) {f g : E3 → 𝕜} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : pd l (fun y => f y - g y) x = pd l f x - pd l g x := by
  simp [pd, fderiv_fun_sub hf hg]

theorem pd_add (l : Fin 3) {f g : E3 → 𝕜} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : pd l (fun y => f y + g y) x = pd l f x + pd l g x := by
  simp [pd, fderiv_fun_add hf hg]

theorem pd_const_mul (l : Fin 3) (c : 𝕜) {f : E3 → 𝕜} {x : E3} (hf : DifferentiableAt ℝ f x) :
    pd l (fun y => c * f y) x = c * pd l f x := by
  simp [pd, fderiv_const_mul hf]

theorem pd_sum (l : Fin 3) {f : Fin 3 → E3 → 𝕜} {x : E3}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    pd l (fun y => ∑ i, f i y) x = ∑ i, pd l (f i) x := by
  unfold pd
  rw [fderiv_fun_sum (fun i _ => hf i)]
  simp

/-- Schwarz symmetry of coordinate partials. -/
theorem pd_pd_comm (a b : Fin 3) {f : E3 → 𝕜} (hf : ContDiff ℝ 2 f) (x : E3) :
    pd a (fun y => pd b f y) x = pd b (fun y => pd a f y) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have key : ∀ a b, pd a (fun y => pd b f y) x = fderiv ℝ (fderiv ℝ f) x (ev a) (ev b) := by
    intro a b
    simp only [pd]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) _ _

/-- The gradient of a scalar potential. -/
def gradV (p : E3 → 𝕜) (x : E3) : Fin 3 → 𝕜 := fun l => pd l p x

/-- Curl component `(∇×U)` written through the antisymmetric pair `∂_a U_b − ∂_b U_a`. -/
def curlPair (a b : Fin 3) (U : E3 → Fin 3 → 𝕜) (x : E3) : 𝕜 :=
  pd a (fun y => U y b) x - pd b (fun y => U y a) x

/-- Curl `∇×U`. -/
def curl (U : E3 → Fin 3 → 𝕜) (x : E3) : Fin 3 → 𝕜 :=
  ![curlPair 1 2 U x, curlPair 2 0 U x, curlPair 0 1 U x]

/-- **Curl filtering is exact on the compressional part**: `∇×∇p = 0`. -/
theorem curlPair_grad (a b : Fin 3) {p : E3 → 𝕜} (hp : ContDiff ℝ 2 p) (x : E3) :
    curlPair a b (gradV p) x = 0 := by
  simp only [curlPair, gradV]
  rw [pd_pd_comm a b hp x, sub_self]

theorem curl_grad {p : E3 → 𝕜} (hp : ContDiff ℝ 2 p) (x : E3) : curl (gradV p) x = 0 := by
  ext i; fin_cases i <;> simp [curl, curlPair_grad _ _ hp]

/-- Curl of `∇p + V` sees only `V`. -/
theorem curl_grad_add {p : E3 → 𝕜} {V : E3 → Fin 3 → 𝕜} (hp : ContDiff ℝ 2 p) (hV : VecCD 1 V)
    (x : E3) : curl (fun y => gradV p y + V y) x = curl V x := by
  have hpd : ∀ l, Differentiable ℝ (fun y => pd l p y) := fun l =>
    (contDiff_pd (n := 1) l (hp.of_le (by norm_num))).differentiable (by norm_num)
  have hVd : ∀ j, Differentiable ℝ (fun y => V y j) := fun j => (hV j).differentiable (by norm_num)
  have h : ∀ a b, curlPair a b (fun y => gradV p y + V y) x = curlPair a b V x := by
    intro a b
    have := curlPair_grad a b hp x
    simp only [curlPair, gradV, Pi.add_apply] at this ⊢
    rw [pd_add a (hpd b x) (hVd b x), pd_add b (hpd a x) (hVd a x)]
    linear_combination this
  ext i; fin_cases i <;> simp [curl, h]

/-- Divergence `∇·U`. -/
def divV (U : E3 → Fin 3 → 𝕜) (x : E3) : 𝕜 := ∑ l, pd l (fun y => U y l) x

/-- Homogeneous isotropic time-harmonic Navier operator (component `j`):
`μ ΔU_j + (λ + μ) ∂_j(∇·U) + ρω² U_j`. -/
def navier (lam μ : 𝕜) (ρ ω : ℝ) (U : E3 → Fin 3 → 𝕜) (x : E3) (j : Fin 3) : 𝕜 :=
  μ * lap (fun y => U y j) x + (lam + μ) * pd j (divV U) x + ((ρ * ω ^ 2 : ℝ) : 𝕜) * U x j

theorem pd_lap (a : Fin 3) {f : E3 → 𝕜} (hf : ContDiff ℝ 3 f) (x : E3) :
    pd a (lap f) x = lap (fun y => pd a f y) x := by
  have h2 : ∀ l, ContDiff ℝ 2 (fun y => pd l f y) := fun l => contDiff_pd l hf
  have h1 : ∀ l, ContDiff ℝ 1 (fun y => pd l (fun z => pd l f z) y) := fun l =>
    contDiff_pd l (h2 l)
  have hfun : lap f = fun y => ∑ l, pd l (fun z => pd l f z) y := rfl
  rw [hfun, pd_sum a (fun l => ((h1 l).differentiable (by norm_num)) x)]
  simp only [lap]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_pd_comm a l (h2 l) x]
  congr 1
  funext y
  exact pd_pd_comm a l (hf.of_le (by norm_num)) y


theorem lap_sub {f g : E3 → 𝕜} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E3) :
    lap (fun y => f y - g y) x = lap f x - lap g x := by
  have hf1 : ∀ l, Differentiable ℝ (fun y => pd l f y) := fun l =>
    (contDiff_pd (n := 1) l hf).differentiable (by norm_num)
  have hg1 : ∀ l, Differentiable ℝ (fun y => pd l g y) := fun l =>
    (contDiff_pd (n := 1) l hg).differentiable (by norm_num)
  have hin : ∀ l, (fun y => pd l (fun z => f z - g z) y) = fun y => pd l f y - pd l g y := by
    intro l; funext y
    exact pd_sub l (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  simp only [lap, hin, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => pd_sub l (hf1 l x) (hg1 l x)

theorem contDiff_lap {n : ℕ} {f : E3 → 𝕜} (hf : ContDiff ℝ (n + 2) f) :
    ContDiff ℝ n (lap f) := by
  have : lap f = fun y => ∑ l, pd l (fun z => pd l f z) y := rfl
  rw [this]
  exact ContDiff.sum fun l _ =>
    contDiff_pd l (contDiff_pd (n := n + 1) l (by convert hf using 1; push_cast; ring))

theorem contDiff_divV {n : ℕ} {U : E3 → Fin 3 → 𝕜} (hU : VecCD (n + 1) U) :
    ContDiff ℝ n (divV U) := by
  have : divV U = fun y => ∑ l, pd l (fun z => U z l) y := rfl
  rw [this]
  exact ContDiff.sum fun l _ => contDiff_pd l (hU l)

/-- **Curl filtering of the Navier equation.** In a locally homogeneous isotropic region,
every curl component `q = ∂_a U_b − ∂_b U_a` of a `C³` displacement solves the scalar
Helmholtz equation `μ Δq + ρω² q = 0`: the compressional modulus `λ` (and the pressure term
`(λ+μ)∇(∇·U)`) is removed exactly. -/
theorem navier_curlPair {lam μ : 𝕜} {ρ ω : ℝ} {U : E3 → Fin 3 → 𝕜} (hU : VecCD 3 U) {x : E3}
    (hN : ∀ᶠ y in 𝓝 x, ∀ j, navier lam μ ρ ω U y j = 0) (a b : Fin 3) :
    μ * lap (curlPair a b U) x + ((ρ * ω ^ 2 : ℝ) : 𝕜) * curlPair a b U x = 0 := by
  set c : 𝕜 := ((ρ * ω ^ 2 : ℝ) : 𝕜)
  have hU2 : ∀ j, ContDiff ℝ 2 (fun y => U y j) := fun j => (hU j).of_le (by norm_num)
  have hdiv : ContDiff ℝ 2 (divV U) := contDiff_divV (n := 2) hU
  -- derivative of one Navier component
  have hpdN : ∀ a b, pd a (fun y => navier lam μ ρ ω U y b) x =
      μ * lap (fun y => pd a (fun z => U z b) y) x +
        (lam + μ) * pd a (fun y => pd b (divV U) y) x + c * pd a (fun y => U y b) x := by
    intro a b
    have d1 : DifferentiableAt ℝ (fun y => μ * lap (fun z => U z b) y) x :=
      ((contDiff_lap (n := 1) (hU b)).differentiable (by norm_num) x).const_mul μ
    have d2 : DifferentiableAt ℝ (fun y => (lam + μ) * pd b (divV U) y) x :=
      ((contDiff_pd (n := 1) b hdiv).differentiable (by norm_num) x).const_mul _
    have d3 : DifferentiableAt ℝ (fun y => c * U y b) x :=
      ((hU b).differentiable (by norm_num) x).const_mul c
    change pd a (fun y => (μ * lap (fun z => U z b) y + (lam + μ) * pd b (divV U) y) +
      c * U y b) x = _
    rw [pd_add (f := fun y => μ * lap (fun z => U z b) y + (lam + μ) * pd b (divV U) y)
      (g := fun y => c * U y b) a (d1.add d2) d3, pd_add a d1 d2,
      pd_const_mul a μ ((contDiff_lap (n := 1) (hU b)).differentiable (by norm_num) x),
      pd_const_mul a _ ((contDiff_pd (n := 1) b hdiv).differentiable (by norm_num) x),
      pd_const_mul a c ((hU b).differentiable (by norm_num) x), pd_lap a (hU b) x]
  have hz : ∀ a b, pd a (fun y => navier lam μ ρ ω U y b) x = 0 := by
    intro a b
    exact pd_eq_zero_of_eventuallyEq_const (c := (0 : 𝕜)) (hN.mono fun y hy => hy b) a
  have e1 := hz a b
  have e2 := hz b a
  rw [hpdN] at e1 e2
  have hsym := pd_pd_comm a b hdiv x
  have hlap : lap (curlPair a b U) x = lap (fun y => pd a (fun z => U z b) y) x -
      lap (fun y => pd b (fun z => U z a) y) x :=
    lap_sub (contDiff_pd a (hU b)) (contDiff_pd b (hU a)) x
  rw [hlap]
  simp only [curlPair]
  linear_combination e1 - e2 - (lam + μ) * hsym

/-- The curl vector solves the shear Helmholtz equation componentwise. -/
theorem navier_curl {lam μ : 𝕜} {ρ ω : ℝ} {U : E3 → Fin 3 → 𝕜} (hU : VecCD 3 U) {x : E3}
    (hN : ∀ᶠ y in 𝓝 x, ∀ j, navier lam μ ρ ω U y j = 0) (j : Fin 3) :
    μ * lap (fun y => curl U y j) x + ((ρ * ω ^ 2 : ℝ) : 𝕜) * curl U x j = 0 := by
  fin_cases j
  · exact navier_curlPair hU hN 1 2
  · exact navier_curlPair hU hN 2 0
  · exact navier_curlPair hU hN 0 1

/-- **Curl-filtered algebraic inversion** (homogeneous region): wherever a curl component has
`Δq ≠ 0`, `μ = −ρω² q/Δq`, whatever the (possibly huge, unknown) `λ`. -/
theorem curl_algInv {lam μ : 𝕜} {ρ ω : ℝ} {U : E3 → Fin 3 → 𝕜} (hU : VecCD 3 U) {x : E3}
    (hN : ∀ᶠ y in 𝓝 x, ∀ j, navier lam μ ρ ω U y j = 0) (j : Fin 3)
    (hΔ : lap (fun y => curl U y j) x ≠ 0) :
    algInv ρ ω (fun y => curl U y j) x = μ := by
  have h := navier_curl hU hN j
  rw [algInv, div_eq_iff hΔ]
  linear_combination -h


/-! ## Mollified Laplacian of noise -/

section Mollify

open MeasureTheory
open scoped Convolution

/-- Convolution `e ⋆ φ` of a real field with a real kernel on `ℝ³` (Lebesgue measure). -/
def conv (e φ : E3 → ℝ) : E3 → ℝ := e ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ

/-- Scaled mollifier `φ_ε(y) = ε⁻³ φ(y/ε)`. -/
def mollifier (φ : E3 → ℝ) (ε : ℝ) (y : E3) : ℝ := ε⁻¹ ^ 3 * φ (ε⁻¹ • y)

theorem pd_conv (l : Fin 3) {e g : E3 → ℝ} (he : LocallyIntegrable e volume)
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (x : E3) :
    pd l (conv e g) x = conv e (fun y => pd l g y) x := by
  have h := hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) he hg x
  simp only [pd, conv, h.fderiv]
  exact convolution_precompR_apply _ he (hcg.fderiv (𝕜 := ℝ)) (hg.continuous_fderiv one_ne_zero) x
    (ev l)

/-- Derivatives move onto the kernel: `Δ(e ⋆ φ) = Σ_l e ⋆ ∂_l²φ`. -/
theorem lap_conv {e φ : E3 → ℝ} (he : LocallyIntegrable e volume) (hcφ : HasCompactSupport φ)
    (hφ : ContDiff ℝ 2 φ) (x : E3) :
    lap (conv e φ) x = ∑ l, conv e (fun y => pd l (fun z => pd l φ z) y) x := by
  simp only [lap]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hin : (fun y => pd l (conv e φ) y) = conv e (fun y => pd l φ y) := by
    funext y; exact pd_conv l he hcφ (hφ.of_le (by norm_num)) y
  rw [hin]
  exact pd_conv l he (hcφ.fderiv_apply (𝕜 := ℝ) (ev l)) (contDiff_pd l hφ) x

theorem abs_conv_le {e K : E3 → ℝ} {δ : ℝ} (he : ∀ t, |e t| ≤ δ) (hK : Continuous K)
    (hcK : HasCompactSupport K) (x : E3) : |conv e K x| ≤ δ * ∫ y, |K y| := by
  have hint : Integrable (fun t => δ * |K (x - t)|) volume :=
    (((hK.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hcK.comp_homeomorph (Homeomorph.subLeft x))).abs.const_mul δ)
  have hb : ∀ t, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (e t) (K (x - t))‖ ≤ δ * |K (x - t)| := by
    intro t
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (he t) (abs_nonneg _)
  have := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hb)
  simp only [conv, convolution_def, Real.norm_eq_abs] at this ⊢
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  have h1 : (fun t : E3 => |K (x - t)|) = fun t => (fun s => |K (x + s)|) ((-1 : ℝ) • t) := by
    funext t; simp [sub_eq_add_neg]
  rw [h1, Measure.integral_comp_smul volume (fun s => |K (x + s)|) (-1 : ℝ),
    MeasureTheory.integral_add_left_eq_self (fun s => |K s|) x]
  simp

theorem pd_comp_smul (l : Fin 3) {φ : E3 → ℝ} (c : ℝ) {y : E3}
    (hφ : DifferentiableAt ℝ φ (c • y)) :
    pd l (fun z => φ (c • z)) y = c * pd l φ (c • y) := by
  have hs : HasFDerivAt (fun z : E3 => c • z) (c • ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).const_smul c
  have h := hφ.hasFDerivAt.comp y hs
  simp only [pd, Function.comp_def] at h ⊢
  rw [h.fderiv]
  simp

theorem pd_mollifier (l : Fin 3) {φ : E3 → ℝ} (hφ : Differentiable ℝ φ) (ε : ℝ) (y : E3) :
    pd l (mollifier φ ε) y = ε⁻¹ ^ 3 * (ε⁻¹ * pd l φ (ε⁻¹ • y)) := by
  unfold mollifier
  rw [pd_const_mul (f := fun z => φ (ε⁻¹ • z)) l _
      ((hφ _).comp y (by fun_prop)), pd_comp_smul l _ (hφ _)]

theorem pd_pd_mollifier (l : Fin 3) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (ε : ℝ) (y : E3) :
    pd l (fun z => pd l (mollifier φ ε) z) y =
      ε⁻¹ ^ 5 * pd l (fun z => pd l φ z) (ε⁻¹ • y) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (fun z => pd l φ z) :=
    (contDiff_pd (n := 1) l hφ).differentiable (by norm_num)
  have hin : (fun z => pd l (mollifier φ ε) z) =
      fun z => ε⁻¹ ^ 3 * ε⁻¹ * (fun w => pd l φ w) (ε⁻¹ • z) := by
    funext z; rw [pd_mollifier l hd, mul_assoc]
  rw [hin, pd_const_mul (f := fun z => (fun w => pd l φ w) (ε⁻¹ • z)) l _
      ((hd1 _).comp y (by fun_prop)),
    pd_comp_smul l _ (hd1 _)]
  ring

theorem integral_abs_pd_pd_mollifier (l : Fin 3) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ y, |pd l (fun z => pd l (mollifier φ ε) z) y| =
      ε⁻¹ ^ 2 * ∫ y, |pd l (fun z => pd l φ z) y| := by
  simp only [pd_pd_mollifier l hφ ε, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hε) 5)]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => |pd l (fun z => pd l φ z) y|) hε.le, finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

theorem hasCompactSupport_mollifier {φ : E3 → ℝ} (hcφ : HasCompactSupport φ) {ε : ℝ}
    (hε : ε ≠ 0) : HasCompactSupport (mollifier φ ε) :=
  (hcφ.comp_smul (inv_ne_zero hε)).mul_left

theorem contDiff_mollifier {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (ε : ℝ) :
    ContDiff ℝ 2 (mollifier φ ε) :=
  contDiff_const.mul (hφ.comp (contDiff_const_smul _))

/-- **Mollified noise bound.** If the noise satisfies `|e| ≤ δ`, then for the scaled mollifier
`φ_ε(y) = ε⁻³φ(y/ε)` (`φ ∈ C²_c`), `|Δ(e ⋆ φ_ε)(x)| ≤ C ε⁻² δ` with the explicit constant
`C = Σ_l ‖∂_l²φ‖_{L¹}` (independent of `ε`, `δ`, `x`). -/
theorem abs_lap_conv_mollifier_le {e φ : E3 → ℝ} {δ : ℝ} (he : LocallyIntegrable e volume)
    (heδ : ∀ t, |e t| ≤ δ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ 2 φ) {ε : ℝ}
    (hε : 0 < ε) (x : E3) :
    |lap (conv e (mollifier φ ε)) x| ≤
      ε⁻¹ ^ 2 * δ * ∑ l, ∫ y, |pd l (fun z => pd l φ z) y| := by
  have hcm := hasCompactSupport_mollifier hcφ hε.ne'
  have hcd := contDiff_mollifier hφ ε
  rw [lap_conv he hcm hcd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hK : Continuous (fun y => pd l (fun z => pd l (mollifier φ ε) z) y) :=
    (contDiff_pd (n := 0) l (contDiff_pd (n := 1) l hcd)).continuous
  have hcK : HasCompactSupport (fun y => pd l (fun z => pd l (mollifier φ ε) z) y) :=
    (hcm.fderiv_apply (𝕜 := ℝ) (ev l)).fderiv_apply (𝕜 := ℝ) (ev l)
  refine (abs_conv_le heδ hK hcK x).trans (le_of_eq ?_)
  rw [integral_abs_pd_pd_mollifier l hφ hε]
  ring

end Mollify


/-! ## Transport equation along `∇u` (no homogeneity assumed) -/

section Transport

open Set

/-- Gradient as a vector of `ℝ³`. -/
def gradE (u : E3 → ℝ) (y : E3) : E3 := ∑ l, pd l u y • ev l

theorem fderiv_gradE {μ : E3 → ℝ} (u : E3 → ℝ) (y : E3) :
    fderiv ℝ μ y (gradE u y) = gradDot μ u y := by
  simp only [gradE, map_sum, map_smul, smul_eq_mul, gradDot, pd]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Along a characteristic `γ' = ∇u(γ)`, any modulus solving the MRE equation obeys the linear
ODE `(μ∘γ)' = −Δu(γ) (μ∘γ) − ρω² u(γ)` (exact, from `∇·(μ∇u) = μΔu + ∇μ·∇u`). -/
theorem hasDerivAt_along {ρ ω : ℝ} {u μ : E3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hμ : Differentiable ℝ μ) (heq : ∀ y, mreResidual ρ ω μ u y = 0) {γ : ℝ → E3}
    (hγ : ∀ t, HasDerivAt γ (gradE u (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s => μ (γ s)) (-(lap u (γ t)) * μ (γ t) - ρ * ω ^ 2 * u (γ t)) t := by
  have h := (hμ (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  rw [fderiv_gradE] at h
  have he := heq (γ t)
  rw [mreResidual_eq (hμ _) hu.contDiffAt] at he
  simp only [RCLike.ofReal_real_eq_id, id_eq] at he
  have hv : -(lap u (γ t)) * μ (γ t) - ρ * ω ^ 2 * u (γ t) = gradDot μ u (γ t) := by
    linear_combination -he
  rw [hv]
  exact h

/-- **Uniqueness along characteristics.** Two moduli solving the MRE equation with the same
displacement field `u ∈ C²` and agreeing at the foot `γ(0)` of a characteristic `γ' = ∇u(γ)`
agree along it: `μ` is fixed by its inflow value, with no local-homogeneity assumption. -/
theorem transport_unique {ρ ω : ℝ} {u μ₁ μ₂ : E3 → ℝ} (hu : ContDiff ℝ 2 u)
    (h₁ : Differentiable ℝ μ₁) (h₂ : Differentiable ℝ μ₂)
    (e₁ : ∀ y, mreResidual ρ ω μ₁ u y = 0) (e₂ : ∀ y, mreResidual ρ ω μ₂ u y = 0)
    {γ : ℝ → E3} (hγ : ∀ t, HasDerivAt γ (gradE u (γ t)) t) (h0 : μ₁ (γ 0) = μ₂ (γ 0))
    {T : ℝ} : ∀ t ∈ Icc 0 T, μ₁ (γ t) = μ₂ (γ t) := by
  set a : ℝ → ℝ := fun t => lap u (γ t)
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have ha : Continuous a := (contDiff_lap (n := 0) (by simpa using hu)).continuous.comp hγc
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    ha.continuousOn
  set d : ℝ → ℝ := fun t => μ₁ (γ t) - μ₂ (γ t)
  have hd : ∀ t, HasDerivAt d (-(a t) * d t) t := by
    intro t
    have := (hasDerivAt_along hu h₁ e₁ hγ t).sub (hasDerivAt_along hu h₂ e₂ hγ t)
    convert this using 1
    simp only [d, a]; ring
  have hlip : ∀ t ∈ Ico (0 : ℝ) T,
      LipschitzOnWith (Real.toNNReal C) (fun z => -(a t) * z) (univ : Set ℝ) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun z _ w _ => ?_
    have hb := hC t (Ico_subset_Icc_self ht)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hb).trans (Real.le_coe_toNNReal C))
      (abs_nonneg _)
  have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun t z => -(a t) * z)
    (s := fun _ => (univ : Set ℝ)) (f := d) (g := fun _ => (0 : ℝ)) hlip
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by simpa using (hasDerivWithinAt_const t (Ici t) (0 : ℝ)))
    (fun _ _ => mem_univ _) (by simp [d, h0])
  intro t ht
  have := huniq ht
  simp only [d] at this
  linarith

end Transport

end MathlibExt.Analysis.Scattering.MagneticResonanceElastographyTomography3D
