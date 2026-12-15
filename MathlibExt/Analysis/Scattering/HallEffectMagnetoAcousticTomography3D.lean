/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Hall-Effect Magneto-Acoustic Tomography in 3D (MAT-MI)

Track U, rung U2. Magneto-acoustic tomography with magnetic induction (MAT-MI): a pulsed
eddy current `J = σE` in a static uniform field `B₀` feels the Lorentz force `J × B₀`, which
launches an acoustic wave with source `∇·(J × B₀)`; the pressure is measured and `σ` is sought.

## Model (pinned)

* Quasi-static field `E = −∇φ` (`efield`), `φ ∈ C²`; Ohmic current `J = σE` (`current`);
  uniform `B₀`; Lorentz force `lorentz B₀ J = J × B₀`; acoustic source
  `source B₀ J = ∇·(J × B₀)`. Derivatives are Fréchet derivatives along coordinate vectors (`pd`).
* Acoustics (Fourier side): `p_tt − c²Δp = −c² S δ(t)`, i.e. `p(0) = 0`, `∂ₜp(0) = −c²S`; with
  Mathlib's `𝓕` (`Δ ↦ −4π²|ξ|²`) this is `pressureHat c S t ξ = −c² W(t) 𝓕S(ξ)`,
  `W(t) = sin(2πc|ξ|t)/(2πc|ξ|) = t·sinc(2πc|ξ|t)` (`waveKernel`).

## Main results

* **Source identity** (`source_eq_dot_curl`, `curl_current`, `source_current`):
  `∇·(J × B₀) = B₀·(∇×J)`, `∇×(σE) = ∇σ × E` (Schwarz symmetry kills `σ∇×E`), hence
  `∇·(σE × B₀) = ∇σ·(E × B₀)`: each experiment sees one directional derivative of `σ`.
  The Lorentz force is perpendicular to `B₀` (`lorentz_perp`).
* **Obstructions** (`source_const`, `source_add_const`, `source_parallel`, `source_eq_iff`):
  constant `σ` gives zero source for every curl-free `E` (the brief's obstruction);
  `σ ↦ σ + c` is invisible; where `E ∥ B₀` nothing is seen; two conductivities agree at `x` iff
  `∇(σ₁ − σ₂)(x) ⊥ E × B₀`.
* **Self-consistent invisible witness** (`invisible_witness`): `σ = e^{x₃}`, `E = e₁`,
  `B₀ = e₃` — positive, non-constant, current-conserving (`∇·(σE) = 0`), with zero data
  identical to `σ ≡ 1`; the same `σ` is seen when `B₀ = e₂`.
* **Two experiments never suffice** (`two_experiments_insufficient`): for any two uniform
  experiments there is a non-constant affine conductivity invisible to both.
* **Three experiments** (`grad_recover`, `sigma_unique_up_to_const`, `sources_eq_iff`,
  `sigma_unique`): if `det [E_k × B_k] ≠ 0` everywhere, `∇σ = [E_k × B_k]⁻¹(sources)` pointwise,
  the data determine `σ` exactly up to an additive constant (and that class is sharp), and one
  known value fixes it. A concrete design with `det = 1` is `designB`, `designPhi`
  (`design_det`).
* **Acoustic forward map** (`pressureHat_ode`): the Fourier-side pressure solves the wave ODE
  with the pinned initial data. **Snapshot obstruction** (`waveKernel_sphere_zero`): one time `t`
  loses the spheres `|ξ| = n/(2ct)`. **Window recovery** (`readTime_mem`,
  `fourier_source_recover`, `source_unique_of_pressure`): data on any `(0, T]` give
  `𝓕S(ξ) = −p̂(ξ, t_ξ)/(c²W(t_ξ))` exactly and determine `S` (Fourier inversion).
* **Capstone** (`mat_mi_tomography`, with `pressure_add_const`): three admissible experiments
  plus pressure data on `(0, T]` determine `σ` up to the (invisible) constant, and exactly given
  `σ(x₀)`.

## Scope (honest)

`E` is treated as a **known, fixed** quasi-static field: the self-consistency of `E` with `σ`
(`∇·(σ∇φ) = 0` plus boundary data, and the induction law producing `E` from `∂ₜB`) is used only
in the witness, not in the recovery theorems. The admissibility `det [E_k × B_k] ≠ 0` is a
hypothesis (verified for the uniform design). The acoustic model is the Fourier-side solution
in a homogeneous, lossless, unbounded medium with full-space data (as in the photoacoustic rung
O1, PR #636, which is cited, not re-proved); the real-space wave field, finite apertures,
attenuation and stability estimates are NOT ATTACKED. Regularity of the sources
(`FourierRegular`) is a hypothesis.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D

open Matrix Real
open scoped FourierTransform

/-! ## Vector calculus along coordinate directions -/

/-- Physical space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate unit vector `e_l`. -/
def ev (l : Fin 3) : E3 := EuclideanSpace.single l 1

/-- Coordinate partial derivative `∂_l f(x) = Df(x) e_l`. -/
def pd (l : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (ev l)

/-- Gradient `∇f(x)` as a coordinate vector. -/
def grad (f : E3 → ℝ) (x : E3) : Fin 3 → ℝ := fun l => pd l f x

/-- Divergence `∇·F`. -/
def divg (F : E3 → Fin 3 → ℝ) (x : E3) : ℝ := ∑ l, pd l (fun y => F y l) x

/-- Curl `∇×J`. -/
def curl (J : E3 → Fin 3 → ℝ) (x : E3) : Fin 3 → ℝ :=
  ![pd 1 (fun y => J y 2) x - pd 2 (fun y => J y 1) x,
    pd 2 (fun y => J y 0) x - pd 0 (fun y => J y 2) x,
    pd 0 (fun y => J y 1) x - pd 1 (fun y => J y 0) x]

/-- Lorentz force density `J × B₀` in a static uniform field `B₀`. -/
def lorentz (B₀ : Fin 3 → ℝ) (J : E3 → Fin 3 → ℝ) (x : E3) : Fin 3 → ℝ := J x ⨯₃ B₀

/-- MAT-MI acoustic source `∇·(J × B₀)`. -/
def source (B₀ : Fin 3 → ℝ) (J : E3 → Fin 3 → ℝ) (x : E3) : ℝ := divg (lorentz B₀ J) x

/-- Quasi-static electric field `E = −∇φ`. -/
def efield (φ : E3 → ℝ) (x : E3) : Fin 3 → ℝ := -grad φ x

/-- Ohmic eddy current `J = σE`. -/
def current (σ φ : E3 → ℝ) (x : E3) : Fin 3 → ℝ := σ x • efield φ x

/-- The Lorentz force is perpendicular to the static field. -/
theorem lorentz_perp (B₀ : Fin 3 → ℝ) (J : E3 → Fin 3 → ℝ) (x : E3) :
    lorentz B₀ J x ⬝ᵥ B₀ = 0 := by
  rw [lorentz, dotProduct_comm, dot_cross_self]

theorem pd_sub_mul (l : Fin 3) {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (b c : ℝ) :
    pd l (fun y => f y * b - g y * c) x = pd l f x * b - pd l g x * c := by
  unfold pd
  rw [fderiv_fun_sub (hf.mul_const b) (hg.mul_const c), fderiv_mul_const hf,
    fderiv_mul_const hg]
  simp [mul_comm]

theorem pd_mul (l : Fin 3) {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd l (fun y => f y * g y) x = pd l f x * g x + f x * pd l g x := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp; ring

theorem pd_const (l : Fin 3) (c : ℝ) (x : E3) : pd l (fun _ => c) x = 0 := by
  simp [pd]

/-- `∇·(J × B₀) = B₀ · (∇ × J)` for a uniform `B₀`. -/
theorem source_eq_dot_curl (B₀ : Fin 3 → ℝ) {J : E3 → Fin 3 → ℝ} {x : E3}
    (hJ : ∀ j, DifferentiableAt ℝ (fun y => J y j) x) :
    source B₀ J x = B₀ ⬝ᵥ curl J x := by
  simp only [source, divg, lorentz, cross_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, head_cons, tail_cons]
  rw [pd_sub_mul 0 (hJ 1) (hJ 2), pd_sub_mul 1 (hJ 2) (hJ 0), pd_sub_mul 2 (hJ 0) (hJ 1)]
  simp only [curl, dotProduct, Fin.sum_univ_three, Fin.isValue, cons_val_zero, cons_val_one,
    cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, head_cons, tail_cons]
  ring

/-- `∂_l ∂_m φ = D²φ(x)(e_l, e_m)`. -/
theorem pd_pd (l m : Fin 3) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E3) :
    pd l (fun y => pd m φ y) x = fderiv ℝ (fderiv ℝ φ) x (ev l) (ev m) := by
  have h1 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold pd
  rw [fderiv_clm_apply (h1 x) (differentiableAt_const _)]
  simp

/-- Symmetry of second partials (Schwarz) for `C²` potentials. -/
theorem pd_pd_comm (l m : Fin 3) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E3) :
    pd l (fun y => pd m φ y) x = pd m (fun y => pd l φ y) x := by
  rw [pd_pd l m hφ, pd_pd m l hφ]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) _ _

theorem differentiable_pd (m : Fin 3) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Differentiable ℝ (fun y => pd m φ y) := by
  have h1 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact fun y => (h1 y).clm_apply (differentiableAt_const _)

theorem current_apply (σ φ : E3 → ℝ) (y : E3) (m : Fin 3) :
    current σ φ y m = σ y * -pd m φ y := by
  simp [current, efield, grad]

theorem differentiable_current {σ φ : E3 → ℝ} (hσ : Differentiable ℝ σ)
    (hφ : ContDiff ℝ 2 φ) (m : Fin 3) : Differentiable ℝ (fun y => current σ φ y m) := by
  simp only [current_apply]
  exact hσ.mul (differentiable_pd m hφ).neg

theorem pd_current (l m : Fin 3) {σ φ : E3 → ℝ} (hσ : Differentiable ℝ σ)
    (hφ : ContDiff ℝ 2 φ) (x : E3) :
    pd l (fun y => current σ φ y m) x =
      pd l σ x * -pd m φ x + σ x * -pd l (fun y => pd m φ y) x := by
  simp only [current_apply]
  rw [pd_mul (g := fun y => -pd m φ y) l (hσ x) (differentiable_pd m hφ x).fun_neg]
  congr 2
  unfold pd
  rw [fderiv_fun_neg]; rfl

/-- `∇×(σE) = ∇σ × E` for `E = −∇φ`, `φ ∈ C²`: the `σ∇×E` term vanishes. -/
theorem curl_current {σ φ : E3 → ℝ} (hσ : Differentiable ℝ σ) (hφ : ContDiff ℝ 2 φ)
    (x : E3) : curl (current σ φ) x = grad σ x ⨯₃ efield φ x := by
  have c01 := pd_pd_comm 0 1 hφ x
  have c02 := pd_pd_comm 0 2 hφ x
  have c12 := pd_pd_comm 1 2 hφ x
  ext i
  fin_cases i
  · simp [curl, cross_apply, pd_current _ _ hσ hφ, grad, efield]
    linear_combination -σ x * c12
  · simp [curl, cross_apply, pd_current _ _ hσ hφ, grad, efield]
    linear_combination σ x * c02
  · simp [curl, cross_apply, pd_current _ _ hσ hφ, grad, efield]
    linear_combination -σ x * c01

/-- **MAT-MI source identity**: `∇·(σE × B₀) = ∇σ · (E × B₀)`. -/
theorem source_current (B₀ : Fin 3 → ℝ) {σ φ : E3 → ℝ} (hσ : Differentiable ℝ σ)
    (hφ : ContDiff ℝ 2 φ) (x : E3) :
    source B₀ (current σ φ) x = grad σ x ⬝ᵥ (efield φ x ⨯₃ B₀) := by
  rw [source_eq_dot_curl B₀ (fun j => differentiable_current hσ hφ j x), curl_current hσ hφ,
    triple_product_permutation]

/-! ## Obstructions: what a single MAT-MI experiment cannot see -/

theorem grad_const (c : ℝ) (x : E3) : grad (fun _ => c) x = 0 := by
  funext l; simp [grad, pd]

/-- **Constant conductivity is invisible**: `∇·(cE × B₀) = 0` for every `C²` potential. -/
theorem source_const (B₀ : Fin 3 → ℝ) (c : ℝ) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E3) :
    source B₀ (current (fun _ => c) φ) x = 0 := by
  rw [source_current B₀ (differentiable_const c) hφ, grad_const, zero_dotProduct]

theorem grad_add_const (σ : E3 → ℝ) (c : ℝ) (x : E3) :
    grad (fun y => σ y + c) x = grad σ x := by
  funext l; simp [grad, pd, fderiv_add_const]

/-- With `E` held fixed, `σ ↦ σ + c` does not change the data. -/
theorem source_add_const (B₀ : Fin 3 → ℝ) {σ φ : E3 → ℝ} (hσ : Differentiable ℝ σ)
    (hφ : ContDiff ℝ 2 φ) (c : ℝ) (x : E3) :
    source B₀ (current (fun y => σ y + c) φ) x = source B₀ (current σ φ) x := by
  rw [source_current B₀ (hσ.add_const c) hφ, source_current B₀ hσ hφ, grad_add_const]

/-- Where `E ∥ B₀` the source vanishes whatever `σ` is. -/
theorem source_parallel (B₀ : Fin 3 → ℝ) {σ φ : E3 → ℝ} (hσ : Differentiable ℝ σ)
    (hφ : ContDiff ℝ 2 φ) {x : E3} {t : ℝ} (hE : efield φ x = t • B₀) :
    source B₀ (current σ φ) x = 0 := by
  rw [source_current B₀ hσ hφ, hE, LinearMap.map_smul₂, cross_self, smul_zero,
    dotProduct_zero]

/-- A single experiment sees only the directional derivative of `σ` along `E × B₀`:
two conductivities give the same source at `x` iff `∇(σ₁ − σ₂)(x) ⊥ E × B₀`. -/
theorem source_eq_iff (B₀ : Fin 3 → ℝ) {σ₁ σ₂ φ : E3 → ℝ} (h₁ : Differentiable ℝ σ₁)
    (h₂ : Differentiable ℝ σ₂) (hφ : ContDiff ℝ 2 φ) (x : E3) :
    source B₀ (current σ₁ φ) x = source B₀ (current σ₂ φ) x ↔
      (grad σ₁ x - grad σ₂ x) ⬝ᵥ (efield φ x ⨯₃ B₀) = 0 := by
  rw [source_current B₀ h₁ hφ, source_current B₀ h₂ hφ, sub_dotProduct, sub_eq_zero]

/-! ## Linear potentials and a self-consistent invisible conductivity -/

/-- The linear functional `x ↦ Σ_l n_l x_l`. -/
def linFun (n : Fin 3 → ℝ) : E3 →L[ℝ] ℝ := ∑ l, n l • EuclideanSpace.proj l

theorem linFun_apply (n : Fin 3 → ℝ) (y : E3) : linFun n y = ∑ l, n l * y l := by
  simp [linFun]

theorem pd_linFun (l : Fin 3) (n : Fin 3 → ℝ) (c : ℝ) (x : E3) :
    pd l (fun y => c + linFun n y) x = n l := by
  unfold pd
  rw [fderiv_const_add, ContinuousLinearMap.fderiv, linFun_apply]
  simp [ev, PiLp.single_apply]

/-- Uniform applied field `E`: potential `φ(x) = −E·x`. -/
def linPot (E : Fin 3 → ℝ) (x : E3) : ℝ := 0 + linFun (-E) x

theorem contDiff_linPot (E : Fin 3 → ℝ) : ContDiff ℝ 2 (linPot E) :=
  contDiff_const.add (linFun (-E)).contDiff

theorem efield_linPot (E : Fin 3 → ℝ) (x : E3) : efield (linPot E) x = E := by
  funext l
  change -pd l (fun y => 0 + linFun (-E) y) x = E l
  rw [pd_linFun]; simp

theorem grad_affine (n : Fin 3 → ℝ) (c : ℝ) (x : E3) : grad (fun y => c + linFun n y) x = n := by
  funext l; exact pd_linFun l n c x

/-- `∂_l e^{x_j} = e^{x_j} δ_{lj}`. -/
theorem pd_exp_coord (l j : Fin 3) (x : E3) :
    pd l (fun y => Real.exp (y j)) x = Real.exp (x j) * (ev l) j := by
  have h : HasFDerivAt (fun y : E3 => Real.exp (EuclideanSpace.proj j y))
      (Real.exp (EuclideanSpace.proj j x) • (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)) x :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  unfold pd
  rw [show (fun y : E3 => Real.exp (y j)) = fun y => Real.exp (EuclideanSpace.proj j y) from rfl,
    h.fderiv]
  simp

/-- Witness conductivity `σ(x) = e^{x₃}` (positive, varies along `B₀ = e₃`). -/
def sigmaW (x : E3) : ℝ := Real.exp (x 2)

/-- Witness applied potential `φ(x) = −x₁` (uniform `E = e₁ ⊥ B₀`). -/
def phiW : E3 → ℝ := linPot ![1, 0, 0]

theorem differentiable_sigmaW : Differentiable ℝ sigmaW :=
  Real.differentiable_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiable

theorem grad_sigmaW (x : E3) : grad sigmaW x = ![0, 0, Real.exp (x 2)] := by
  funext l
  have h := pd_exp_coord l 2 x
  simp only [grad]
  rw [show sigmaW = fun y : E3 => Real.exp (y 2) from rfl, h]
  fin_cases l <;> simp [ev]

/-- **Self-consistent invisible conductivity**: `σ = e^{x₃}` is positive and non-constant,
the current `σE` is conserved (`∇·(σE) = 0`, so `E` is the true quasi-static field for this `σ`),
and yet its MAT-MI source in `B₀ = e₃` vanishes identically — the same data as `σ ≡ 1`.
Rotating the field to `B₀ = e₂` makes it visible. -/
theorem invisible_witness :
    (∀ x, 0 < sigmaW x) ∧ sigmaW 0 ≠ sigmaW (ev 2) ∧
    (∀ x, divg (current sigmaW phiW) x = 0) ∧
    (∀ x, source ![0, 0, 1] (current sigmaW phiW) x = 0) ∧
    (∀ x, source ![0, 0, 1] (current (fun _ => 1) phiW) x = 0) ∧
    (∀ x, source ![0, 1, 0] (current sigmaW phiW) x = Real.exp (x 2)) := by
  have hφ : ContDiff ℝ 2 phiW := contDiff_linPot _
  have hE : ∀ x, efield phiW x = ![1, 0, 0] := fun x => efield_linPot _ x
  refine ⟨fun x => Real.exp_pos _, ?_, ?_, ?_, fun x => source_const _ 1 hφ x, ?_⟩
  · simp only [sigmaW, ev]
    simp only [PiLp.zero_apply, Real.exp_zero, PiLp.single_apply, ite_true]
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    exact (by linarith : (1 : ℝ) < Real.exp 1).ne
  · intro x
    have hc0 : (fun y => current sigmaW phiW y 0) = sigmaW := by
      funext y; simp [current, hE]
    have hc1 : (fun y => current sigmaW phiW y 1) = fun _ => 0 := by
      funext y; simp [current, hE]
    have hc2 : (fun y => current sigmaW phiW y 2) = fun _ => 0 := by
      funext y; simp [current, hE]
    have h0 : pd 0 sigmaW x = 0 := by
      have := congrFun (grad_sigmaW x) 0
      simpa [grad] using this
    simp only [divg, Fin.sum_univ_three, hc0, hc1, hc2, pd_const, h0, add_zero]
  · intro x
    rw [source_current _ differentiable_sigmaW hφ, hE, grad_sigmaW]
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
  · intro x
    rw [source_current _ differentiable_sigmaW hφ, hE, grad_sigmaW]
    simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- **Two experiments never suffice** (uniform fields): for any two uniform experiments
`(E₀, B₀)`, `(E₁, B₁)` there is a non-constant affine conductivity invisible to both. -/
theorem two_experiments_insufficient (E B : Fin 2 → Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ k x,
      source (B k) (current (fun y => 1 + linFun n y) (linPot (E k))) x = 0 := by
  let w : Fin 3 → Fin 3 → ℝ := ![E 0 ⨯₃ B 0, E 1 ⨯₃ B 1, E 1 ⨯₃ B 1]
  have hdet : (Matrix.of w).det = 0 :=
    Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
  obtain ⟨n, hn, hMn⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨n, hn, fun k x => ?_⟩
  have hσ : Differentiable ℝ (fun y => 1 + linFun n y) :=
    (differentiable_const _).add (linFun n).differentiable
  rw [source_current _ hσ (contDiff_linPot _), grad_affine, efield_linPot, dotProduct_comm]
  have h0 := congrFun hMn 0
  have h1 := congrFun hMn 1
  fin_cases k
  · simpa [mulVec, w] using h0
  · simpa [mulVec, w] using h1

/-! ## Recovery of `σ` from three experiments -/

/-- Data matrix: row `k` is `E_k(x) × B_k` for experiment `k` (field `B_k`, potential `φ_k`). -/
def dataMatrix (B : Fin 3 → Fin 3 → ℝ) (φ : Fin 3 → E3 → ℝ) (x : E3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k => efield (φ k) x ⨯₃ B k

/-- The three MAT-MI sources at `x`. -/
def sources (B : Fin 3 → Fin 3 → ℝ) (φ : Fin 3 → E3 → ℝ) (σ : E3 → ℝ) (x : E3) :
    Fin 3 → ℝ :=
  fun k => source (B k) (current σ (φ k)) x

theorem dataMatrix_mulVec (B : Fin 3 → Fin 3 → ℝ) {φ : Fin 3 → E3 → ℝ} {σ : E3 → ℝ}
    (hσ : Differentiable ℝ σ) (hφ : ∀ k, ContDiff ℝ 2 (φ k)) (x : E3) :
    dataMatrix B φ x *ᵥ grad σ x = sources B φ σ x := by
  funext k
  simp only [mulVec, dataMatrix, sources, of_apply]
  rw [source_current _ hσ (hφ k), dotProduct_comm]

/-- **Pointwise gradient reconstruction**: where `det [E_k × B_k] ≠ 0`,
`∇σ(x) = [E_k × B_k]⁻¹ (∇·(σE_k × B_k))_k`. -/
theorem grad_recover (B : Fin 3 → Fin 3 → ℝ) {φ : Fin 3 → E3 → ℝ} {σ : E3 → ℝ}
    (hσ : Differentiable ℝ σ) (hφ : ∀ k, ContDiff ℝ 2 (φ k)) {x : E3}
    (hdet : (dataMatrix B φ x).det ≠ 0) :
    grad σ x = (dataMatrix B φ x)⁻¹ *ᵥ sources B φ σ x := by
  rw [← dataMatrix_mulVec B hσ hφ, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]

theorem fderiv_eq_zero_of_grad {f : E3 → ℝ} {x : E3} (h : grad f x = 0) :
    fderiv ℝ f x = 0 := by
  ext v
  have hv : v = ∑ l, v l • ev l := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simpa [ev] using this.symm
  rw [hv, map_sum]
  simp only [map_smul]
  refine Finset.sum_eq_zero fun l _ => ?_
  have := congrFun h l
  simp only [grad, pd, Pi.zero_apply] at this
  rw [this, smul_zero]

theorem grad_sub {σ₁ σ₂ : E3 → ℝ} (h₁ : Differentiable ℝ σ₁) (h₂ : Differentiable ℝ σ₂)
    (x : E3) : grad (fun y => σ₁ y - σ₂ y) x = grad σ₁ x - grad σ₂ x := by
  funext l; simp [grad, pd, fderiv_fun_sub (h₁ x) (h₂ x)]

/-- **Uniqueness up to the constant**: if three experiments have `det [E_k × B_k] ≠ 0`
everywhere, equal sources force `σ₁ − σ₂` to be constant. -/
theorem sigma_unique_up_to_const (B : Fin 3 → Fin 3 → ℝ) {φ : Fin 3 → E3 → ℝ}
    {σ₁ σ₂ : E3 → ℝ} (h₁ : Differentiable ℝ σ₁) (h₂ : Differentiable ℝ σ₂)
    (hφ : ∀ k, ContDiff ℝ 2 (φ k)) (hdet : ∀ x, (dataMatrix B φ x).det ≠ 0)
    (hdata : ∀ x, sources B φ σ₁ x = sources B φ σ₂ x) :
    ∃ c, ∀ y, σ₁ y = σ₂ y + c := by
  have hD : Differentiable ℝ (fun y => σ₁ y - σ₂ y) := h₁.sub h₂
  have hz : ∀ x, fderiv ℝ (fun y => σ₁ y - σ₂ y) x = 0 := fun x => by
    apply fderiv_eq_zero_of_grad
    rw [grad_sub h₁ h₂, grad_recover B h₁ hφ (hdet x), grad_recover B h₂ hφ (hdet x),
      hdata x, sub_self]
  refine ⟨σ₁ 0 - σ₂ 0, fun y => ?_⟩
  have := is_const_of_fderiv_eq_zero hD hz y 0
  linarith

/-- **Exact identifiability class**: under the three-experiment condition, two
conductivities give the same sources iff they differ by a constant (`source_add_const`). -/
theorem sources_eq_iff (B : Fin 3 → Fin 3 → ℝ) {φ : Fin 3 → E3 → ℝ}
    {σ₁ σ₂ : E3 → ℝ} (h₁ : Differentiable ℝ σ₁) (h₂ : Differentiable ℝ σ₂)
    (hφ : ∀ k, ContDiff ℝ 2 (φ k)) (hdet : ∀ x, (dataMatrix B φ x).det ≠ 0) :
    (∀ x, sources B φ σ₁ x = sources B φ σ₂ x) ↔ ∃ c, ∀ y, σ₁ y = σ₂ y + c := by
  refine ⟨sigma_unique_up_to_const B h₁ h₂ hφ hdet, ?_⟩
  rintro ⟨c, hc⟩ x
  have : σ₁ = fun y => σ₂ y + c := funext hc
  subst this
  funext k
  exact source_add_const (B k) h₂ (hφ k) c x

/-- With `σ` known at one point, the three experiments determine `σ` exactly. -/
theorem sigma_unique (B : Fin 3 → Fin 3 → ℝ) {φ : Fin 3 → E3 → ℝ}
    {σ₁ σ₂ : E3 → ℝ} (h₁ : Differentiable ℝ σ₁) (h₂ : Differentiable ℝ σ₂)
    (hφ : ∀ k, ContDiff ℝ 2 (φ k)) (hdet : ∀ x, (dataMatrix B φ x).det ≠ 0)
    (hdata : ∀ x, sources B φ σ₁ x = sources B φ σ₂ x) {x₀ : E3} (h0 : σ₁ x₀ = σ₂ x₀) :
    σ₁ = σ₂ := by
  obtain ⟨c, hc⟩ := sigma_unique_up_to_const B h₁ h₂ hφ hdet hdata
  have : c = 0 := by have := hc x₀; linarith
  funext y; rw [hc y, this, add_zero]

/-- A concrete admissible design: uniform fields `E_k = e_k`, `B_k = e_{k+1}`
(so `E_k × B_k = e_{k+2}`) give `det = 1` everywhere. -/
def designB : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- Potentials of the concrete design, `φ_k(x) = −x_k`. -/
def designPhi : Fin 3 → E3 → ℝ := fun k => linPot (Pi.single k 1)

theorem design_det (x : E3) : (dataMatrix designB designPhi x).det = 1 := by
  simp only [dataMatrix, designPhi, efield_linPot]
  rw [Matrix.det_fin_three]
  simp [designB, cross_apply, Pi.single_apply]

/-! ## Acoustic forward map (Fourier side) and source recovery

Convention (pinned): pressure `p` solves `p_tt − c²Δp = −c² S δ(t)`, i.e. `p(0) = 0`,
`∂ₜp(0) = −c² S`, with Mathlib's Fourier transform `𝓕S(ξ) = ∫ e^{−2πi⟨x,ξ⟩} S(x) dx`, under
which `Δ ↦ −4π²|ξ|²`. Then `p̂(ξ,t) = −c² sin(2πc|ξ|t)/(2πc|ξ|) 𝓕S(ξ)`. -/

/-- Wave kernel `sin(2πcrt)/(2πcr)`, written as `t · sinc(2πcrt)` (equal to `t` at `r = 0`). -/
def waveKernel (c r t : ℝ) : ℝ := t * sinc (2 * π * c * r * t)

/-- Fourier-side MAT-MI pressure. -/
def pressureHat (c : ℝ) (S : E3 → ℂ) (t : ℝ) (ξ : E3) : ℂ :=
  ((-(c ^ 2 * waveKernel c ‖ξ‖ t) : ℝ) : ℂ) * 𝓕 S ξ

theorem waveKernel_eq {c r : ℝ} (ha : 2 * π * c * r ≠ 0) (t : ℝ) :
    waveKernel c r t = Real.sin (2 * π * c * r * t) / (2 * π * c * r) := by
  unfold waveKernel
  by_cases ht : t = 0
  · simp [ht]
  · rw [sinc_of_ne_zero (mul_ne_zero ha ht)]
    field_simp

theorem waveKernel_zero (c r : ℝ) : waveKernel c r 0 = 0 := by simp [waveKernel]

theorem hasDerivAt_waveKernel (c r t : ℝ) :
    HasDerivAt (waveKernel c r) (Real.cos (2 * π * c * r * t)) t := by
  by_cases ha : 2 * π * c * r = 0
  · have : waveKernel c r = fun t => t := by funext t; simp [waveKernel, ha]
    rw [this, ha, zero_mul, Real.cos_zero]
    exact hasDerivAt_id t
  · have : waveKernel c r = fun t => Real.sin (2 * π * c * r * t) / (2 * π * c * r) := by
      funext t; exact waveKernel_eq ha t
    rw [this]
    have h := ((hasDerivAt_id t).const_mul (2 * π * c * r)).sin.div_const (2 * π * c * r)
    refine h.congr_deriv ?_
    simp only [id]; rw [mul_one, mul_div_assoc, div_self ha, mul_one]

theorem hasDerivAt_cosPart (c r t : ℝ) :
    HasDerivAt (fun t => Real.cos (2 * π * c * r * t))
      (-(2 * π * c * r) ^ 2 * waveKernel c r t) t := by
  have h := ((hasDerivAt_id t).const_mul (2 * π * c * r)).cos
  refine h.congr_deriv ?_
  by_cases ha : 2 * π * c * r = 0
  · simp [ha]
  · rw [waveKernel_eq ha]; simp only [id]; field_simp

/-- **The forward map solves the acoustic problem**: for each `ξ`, `t ↦ p̂(ξ,t)` solves
`p̂'' = −(2πc|ξ|)² p̂`, `p̂(0) = 0`, `p̂'(0) = −c² 𝓕S(ξ)`. -/
theorem pressureHat_ode (c : ℝ) (S : E3 → ℂ) (ξ : E3) (t : ℝ) :
    HasDerivAt (fun t => pressureHat c S t ξ)
        (((-(c ^ 2 * Real.cos (2 * π * c * ‖ξ‖ * t))) : ℝ) * 𝓕 S ξ) t ∧
      HasDerivAt (fun t => (((-(c ^ 2 * Real.cos (2 * π * c * ‖ξ‖ * t))) : ℝ) : ℂ) * 𝓕 S ξ)
        (-(2 * π * c * ‖ξ‖ : ℂ) ^ 2 * pressureHat c S t ξ) t ∧
      pressureHat c S 0 ξ = 0 ∧
      (((-(c ^ 2 * Real.cos (2 * π * c * ‖ξ‖ * 0))) : ℝ) : ℂ) * 𝓕 S ξ = -(c : ℂ) ^ 2 * 𝓕 S ξ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((hasDerivAt_waveKernel c ‖ξ‖ t).const_mul (c ^ 2)).neg.ofReal_comp).mul_const _
  · have h := (((hasDerivAt_cosPart c ‖ξ‖ t).const_mul (c ^ 2)).neg.ofReal_comp).mul_const
      (𝓕 S ξ)
    convert h using 1
    simp only [pressureHat]; push_cast; ring
  · simp [pressureHat, waveKernel_zero]
  · simp

theorem waveKernel_pos {c r t : ℝ} (ht : 0 < t) (h : |2 * π * c * r * t| < π) :
    0 < waveKernel c r t :=
  mul_pos ht (sinc_pos h)

/-- **Single-snapshot obstruction**: at a fixed time `t`, the spheres `|ξ| = n/(2ct)`,
`n ≥ 1`, are lost (the kernel vanishes there). -/
theorem waveKernel_sphere_zero {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    waveKernel c (n / (2 * c * t)) t = 0 := by
  have hpi : 2 * π * c * (n / (2 * c * t)) * t = n * π := by
    field_simp
  have hne : (n : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Real.pi_ne_zero
  rw [waveKernel, hpi, sinc_of_ne_zero hne, Real.sin_nat_mul_pi, zero_div, mul_zero]

/-- Time at which frequency `ξ` is read off from data on `(0, T]`. -/
def readTime (c T : ℝ) (ξ : E3) : ℝ := min T (1 / (4 * c * (‖ξ‖ + 1)))

theorem readTime_mem {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (ξ : E3) :
    0 < readTime c T ξ ∧ readTime c T ξ ≤ T ∧
      |2 * π * c * ‖ξ‖ * readTime c T ξ| < π := by
  have hξ : 0 < ‖ξ‖ + 1 := by positivity
  have hpos : 0 < readTime c T ξ := lt_min hT (by positivity)
  refine ⟨hpos, min_le_left _ _, ?_⟩
  have hle : readTime c T ξ ≤ 1 / (4 * c * (‖ξ‖ + 1)) := min_le_right _ _
  rw [abs_of_nonneg (by positivity)]
  calc 2 * π * c * ‖ξ‖ * readTime c T ξ ≤ 2 * π * c * ‖ξ‖ * (1 / (4 * c * (‖ξ‖ + 1))) := by
        gcongr
    _ = π / 2 * (‖ξ‖ / (‖ξ‖ + 1)) := by field_simp; ring
    _ < π := by
        have : ‖ξ‖ / (‖ξ‖ + 1) < 1 := (div_lt_one hξ).mpr (by linarith)
        nlinarith [Real.pi_pos]

/-- **Exact source recovery in Fourier space** from data on any window `(0, T]`:
`𝓕S(ξ) = −p̂(ξ, t_ξ) / (c² W(t_ξ))`. -/
theorem fourier_source_recover {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (S : E3 → ℂ) (ξ : E3) :
    𝓕 S ξ = -pressureHat c S (readTime c T ξ) ξ /
      ((c ^ 2 * waveKernel c ‖ξ‖ (readTime c T ξ) : ℝ) : ℂ) := by
  obtain ⟨h0, -, h1⟩ := readTime_mem hc hT ξ
  have hW : (c ^ 2 * waveKernel c ‖ξ‖ (readTime c T ξ) : ℝ) ≠ 0 :=
    (mul_pos (by positivity) (waveKernel_pos h0 h1)).ne'
  have hW' : ((c ^ 2 * waveKernel c ‖ξ‖ (readTime c T ξ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW
  rw [pressureHat, eq_div_iff hW']; push_cast; ring

/-- **Source uniqueness**: pressure data on `(0, T]` determine the source. -/
theorem source_unique_of_pressure {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {S₁ S₂ : E3 → ℂ}
    (hc₁ : Continuous S₁) (hi₁ : MeasureTheory.Integrable S₁)
    (hf₁ : MeasureTheory.Integrable (𝓕 S₁))
    (hc₂ : Continuous S₂) (hi₂ : MeasureTheory.Integrable S₂)
    (hf₂ : MeasureTheory.Integrable (𝓕 S₂))
    (hdata : ∀ t ∈ Set.Ioc 0 T, ∀ ξ, pressureHat c S₁ t ξ = pressureHat c S₂ t ξ) :
    S₁ = S₂ := by
  have hF : 𝓕 S₁ = 𝓕 S₂ := by
    funext ξ
    obtain ⟨h0, hle, -⟩ := readTime_mem hc hT ξ
    rw [fourier_source_recover hc hT S₁ ξ, fourier_source_recover hc hT S₂ ξ,
      hdata _ ⟨h0, hle⟩ ξ]
  rw [← hc₁.fourierInv_fourier_eq hi₁ hf₁, ← hc₂.fourierInv_fourier_eq hi₂ hf₂, hF]

/-! ## Capstone -/

/-- Complexified MAT-MI source `∇·(σE × B₀)` of one experiment. -/
def sourceC (B₀ : Fin 3 → ℝ) (φ σ : E3 → ℝ) (x : E3) : ℂ := (source B₀ (current σ φ) x : ℂ)

/-- Regularity under which Fourier inversion applies to a source. -/
def FourierRegular (S : E3 → ℂ) : Prop :=
  Continuous S ∧ MeasureTheory.Integrable S ∧ MeasureTheory.Integrable (𝓕 S)

/-- The constant is invisible in the pressure data as well. -/
theorem pressure_add_const (c : ℝ) (B₀ : Fin 3 → ℝ) {σ φ : E3 → ℝ}
    (hσ : Differentiable ℝ σ) (hφ : ContDiff ℝ 2 φ) (κ t : ℝ) (ξ : E3) :
    pressureHat c (sourceC B₀ φ (fun y => σ y + κ)) t ξ = pressureHat c (sourceC B₀ φ σ) t ξ := by
  have : sourceC B₀ φ (fun y => σ y + κ) = sourceC B₀ φ σ := by
    funext x; simp only [sourceC, source_add_const B₀ hσ hφ κ x]
  rw [this]

/-- **Hall-effect magneto-acoustic tomography (MAT-MI), capstone.** Three experiments
`(B_k, φ_k)` with `det [E_k × B_k] ≠ 0` everywhere; acoustic pressure data (Fourier side) on a
time window `(0, T]`; Fourier-regular sources. Then the data determine the three sources
(`source_unique_of_pressure`), hence `∇σ` pointwise (`grad_recover`), hence `σ` up to the
constant that is provably invisible (`pressure_add_const`); one known value fixes it. -/
theorem mat_mi_tomography {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (B : Fin 3 → Fin 3 → ℝ)
    {φ : Fin 3 → E3 → ℝ} {σ₁ σ₂ : E3 → ℝ} (h₁ : Differentiable ℝ σ₁)
    (h₂ : Differentiable ℝ σ₂) (hφ : ∀ k, ContDiff ℝ 2 (φ k))
    (hdet : ∀ x, (dataMatrix B φ x).det ≠ 0)
    (hreg₁ : ∀ k, FourierRegular (sourceC (B k) (φ k) σ₁))
    (hreg₂ : ∀ k, FourierRegular (sourceC (B k) (φ k) σ₂))
    (hdata : ∀ k, ∀ t ∈ Set.Ioc 0 T, ∀ ξ,
      pressureHat c (sourceC (B k) (φ k) σ₁) t ξ = pressureHat c (sourceC (B k) (φ k) σ₂) t ξ)
    {x₀ : E3} (h0 : σ₁ x₀ = σ₂ x₀) :
    σ₁ = σ₂ := by
  refine sigma_unique B h₁ h₂ hφ hdet (fun x => ?_) h0
  funext k
  have hS := source_unique_of_pressure hc hT (hreg₁ k).1 (hreg₁ k).2.1 (hreg₁ k).2.2
    (hreg₂ k).1 (hreg₂ k).2.1 (hreg₂ k).2.2 (hdata k)
  have := congrFun hS x
  simp only [sourceC, Complex.ofReal_inj] at this
  exact this

end MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D
