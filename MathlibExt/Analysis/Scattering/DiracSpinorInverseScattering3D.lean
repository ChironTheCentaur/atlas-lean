/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-!
# 3D Dirac Spinor Inverse Scattering

Track L, rung L2. The stationary Dirac equation `(-i α·∇ + m β + V) ψ = E ψ` for 4-spinors
`ψ : ℝ³ → ℂ⁴`, in the Dirac representation, with an electrostatic potential `V I₄`
(and, for the Born step, also a Lorentz-scalar potential `S β`).

1. **Dirac matrices and Clifford relations** (`alpha`, `beta`, `alpha_anticomm`,
   `alpha_beta_anticomm`, `beta_sq`): `{α_j, α_k} = 2 δ_jk I₄`, `{α_j, β} = 0`, `β² = I₄`;
   the symbol identity `(α·ξ + m β)² = (|ξ|² + m²) I₄` (`sym_sq`, `symR_mul_self`).
2. **Squaring** (`dirac_dirac`): `D_m (D_m ψ) = -Δψ + m² ψ` for every `C²` spinor field, where
   `D_m = -i α·∇ + m β` (mixed partials commute: `pd_pd_comm`). With a differentiable
   potential (`dirac_squared_potential`): a solution of `D_m ψ + V ψ = E ψ` satisfies
   `-Δψ + (m² - (E - V)²) ψ = i (α·∇V) ψ`. The right side is the commutator term; the system is
   the Klein–Gordon / Helmholtz equation `(Δ + E² - m²) ψ = 0` only when `∇V = 0`.
3. **Spinor resolvent and Lippmann–Schwinger form** (`dirac_resolvent_factor`,
   `lsSpinor_solves`): `(D_m - E)(D_m + E) φ = (-Δ + m² - E²) φ`, so
   `ψ = ψ₀ + (D_m + E) φ` solves the full Dirac equation whenever `D_m ψ₀ = E ψ₀` and `φ` solves
   the scalar Helmholtz equation `(-Δ - k²) φ = -V ψ`, `k² = E² - m²`. The existence of such `φ`
   (the outgoing volume potential) is a hypothesis here, not constructed.
4. **Free spinors** (`dirac_pw`, `symR_spinorAmp`, `dirac_pw_spinorAmp`): the plane-wave
   spinors `e^{i⟨ξ,x⟩} (α·ξ + m β + E(ξ)) w`, `E(ξ) = √(|ξ|² + m²)`, solve the free equation.
5. **Born inversion** (`bornAmp_potential`, `born_recovery`, `born_recovery_stable`,
   `born_uniqueness`): the first-Born amplitude `⟨ψ_{ξ'}, (V A) ψ_ξ⟩` of a potential `V A`
   (`A = I₄` electrostatic, `A = β` Lorentz scalar) equals the spinor overlap times
   `∫ e^{-i⟨ξ'-ξ,x⟩} V`, `= 𝓕 V ((ξ' - ξ)/(2π))` (`ftI_eq_fourier`). For `m > 0` the
   `e₀`-polarized overlap has modulus `≥ 3 m²`, giving closed-form recovery, `O(δ)` stability
   with constant `1/(3m²)`, and uniqueness of continuous integrable `V` from elastic data.
   For `m = 0` the backscatter overlap vanishes (`overlap_one_massless_backscatter`), so `m > 0`
   is needed for this polarization. Recovery is Born-level (linearized), not the nonlinear map.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D

open Complex Matrix MeasureTheory FourierTransform
open scoped RealInnerProductSpace

/-- Complex `4 × 4` matrices. -/
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
/-- Dirac-representation matrices `α_j = [[0, σ_j], [σ_j, 0]]` (Pauli `σ_j`, 0-indexed). -/
def alpha : Fin 3 → Mat4
  | 0 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
  | 1 => !![0, 0, 0, -I; 0, 0, I, 0; 0, -I, 0, 0; I, 0, 0, 0]
  | 2 => !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]
/-- Dirac-representation `β = diag(1, 1, -1, -1)`. -/
def beta : Mat4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- `{α_0, α_0}` entrywise. -/
theorem alpha_anticomm_00 : alpha 0 * alpha 0 + alpha 0 * alpha 0 = (2 : ℂ) • (1 : Mat4) := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha] <;> norm_num

/-- `{α_0, α_1}` entrywise. -/
theorem alpha_anticomm_01 : alpha 0 * alpha 1 + alpha 1 * alpha 0 = 0 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha]

/-- `{α_0, α_2}` entrywise. -/
theorem alpha_anticomm_02 : alpha 0 * alpha 2 + alpha 2 * alpha 0 = 0 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha]

/-- `{α_1, α_0}` entrywise. -/
theorem alpha_anticomm_10 : alpha 1 * alpha 0 + alpha 0 * alpha 1 = 0 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha]

/-- `{α_1, α_1}` entrywise. -/
theorem alpha_anticomm_11 : alpha 1 * alpha 1 + alpha 1 * alpha 1 = (2 : ℂ) • (1 : Mat4) := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha] <;> norm_num

/-- `{α_1, α_2}` entrywise. -/
theorem alpha_anticomm_12 : alpha 1 * alpha 2 + alpha 2 * alpha 1 = 0 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha]

/-- `{α_2, α_0}` entrywise. -/
theorem alpha_anticomm_20 : alpha 2 * alpha 0 + alpha 0 * alpha 2 = 0 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha]

/-- `{α_2, α_1}` entrywise. -/
theorem alpha_anticomm_21 : alpha 2 * alpha 1 + alpha 1 * alpha 2 = 0 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha]

/-- `{α_2, α_2}` entrywise. -/
theorem alpha_anticomm_22 : alpha 2 * alpha 2 + alpha 2 * alpha 2 = (2 : ℂ) • (1 : Mat4) := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [alpha] <;> norm_num

/-- Clifford relations `{α_j, α_k} = 2 δ_jk I₄`. -/
theorem alpha_anticomm (j k : Fin 3) :
    alpha j * alpha k + alpha k * alpha j = if j = k then (2 : ℂ) • (1 : Mat4) else 0 := by
  fin_cases j <;> fin_cases k
  exacts [alpha_anticomm_00, alpha_anticomm_01, alpha_anticomm_02, alpha_anticomm_10,
    alpha_anticomm_11, alpha_anticomm_12, alpha_anticomm_20, alpha_anticomm_21, alpha_anticomm_22]

/-- Clifford relation `{α_j, β} = 0`. -/
theorem alpha_beta_anticomm (j : Fin 3) : alpha j * beta + beta * alpha j = 0 := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [alpha, beta]
/-- Clifford relation `β² = I₄`. -/
theorem beta_sq : beta * beta = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [beta]

/-- Dirac 4-spinors `ℂ⁴`. -/
abbrev Spinor := Fin 4 → ℂ

/-- Dirac symbol `α·ξ + m β`. -/
def sym (m : ℝ) (ξ : Fin 3 → ℝ) : Mat4 := ∑ j, (ξ j : ℂ) • alpha j + (m : ℂ) • beta

/-- Symbol square `(α·ξ + m β)² = (|ξ|² + m²) I₄`. -/
theorem sym_sq (m : ℝ) (ξ : Fin 3 → ℝ) :
    sym m ξ * sym m ξ = ((∑ j, ξ j ^ 2 + m ^ 2 : ℝ) : ℂ) • (1 : Mat4) := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [sym, alpha, beta, Fin.sum_univ_three] <;> ring_nf <;>
    simp [Complex.I_sq]

/-- Pointwise algebra behind `D_m² = -Δ + m²`: with symmetric second derivatives `D j k`
the cross terms cancel by the Clifford relations. -/
theorem dirac_algebra (m : ℝ) (D : Fin 3 → Fin 3 → Spinor) (hD : ∀ j k, D j k = D k j)
    (d : Fin 3 → Spinor) (v : Spinor) :
    -I • ∑ j, alpha j *ᵥ (-I • ∑ k, alpha k *ᵥ D j k + (m : ℂ) • beta *ᵥ d j) +
      (m : ℂ) • beta *ᵥ (-I • ∑ k, alpha k *ᵥ d k + (m : ℂ) • beta *ᵥ v) =
      -∑ j, D j j + ((m : ℂ) ^ 2) • v := by
  have h10 := hD 1 0; have h20 := hD 2 0; have h21 := hD 2 1
  funext p
  fin_cases p <;>
    simp [alpha, beta, Fin.sum_univ_three, dotProduct, Fin.sum_univ_four, h10, h20, h21] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate unit vector `e_j`. -/
def ev (j : Fin 3) : R3 := EuclideanSpace.single j 1

/-- Partial derivative `∂_j f`. -/
def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin 3) (f : R3 → F) (x : R3) :
    F := fderiv ℝ f x (ev j)

/-- Free Dirac operator `D_m ψ = -i α·∇ψ + m β ψ`. -/
def dirac (m : ℝ) (ψ : R3 → Spinor) (x : R3) : Spinor :=
  -I • ∑ j, alpha j *ᵥ pd j ψ x + (m : ℂ) • beta *ᵥ ψ x

/-- Laplacian `Δψ = Σ_j ∂_j ∂_j ψ`. -/
def lap (ψ : R3 → Spinor) (x : R3) : Spinor := ∑ j, pd j (pd j ψ) x

/-- Matrix-vector multiplication as a continuous `ℝ`-linear map. -/
def mvL (A : Mat4) : Spinor →L[ℝ] Spinor :=
  LinearMap.toContinuousLinearMap ((Matrix.mulVecLin A).restrictScalars ℝ)

/-- `∂_j (A ψ) = A ∂_j ψ`. -/
theorem pd_mulVec (A : Mat4) {f : R3 → Spinor} {x : R3} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    pd j (fun y => A *ᵥ f y) x = A *ᵥ pd j f x := by
  have h : HasFDerivAt (fun y => A *ᵥ f y) ((mvL A).comp (fderiv ℝ f x)) x :=
    (mvL A).hasFDerivAt.comp x hf.hasFDerivAt
  simp [pd, h.fderiv, mvL]

/-- `A ψ` is differentiable where `ψ` is. -/
theorem differentiableAt_mulVec (A : Mat4) {f : R3 → Spinor} {x : R3}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y => A *ᵥ f y) x :=
  (mvL A).differentiableAt.comp x hf

/-- Partials of a `C²` field are differentiable. -/
theorem differentiable_pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → F}
    (hf : ContDiff ℝ 2 f) (j : Fin 3) : Differentiable ℝ (pd j f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (h1.clm_apply contDiff_const).differentiable (by norm_num)

/-- Mixed partials of a `C²` field commute. -/
theorem pd_pd_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → F}
    (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : R3) : pd j (pd k f) x = pd k (pd j f) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (h1.differentiable (by norm_num)) x
  have e : ∀ a b, pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x (ev a) (ev b) := by
    intro a b
    change fderiv ℝ (fun y => fderiv ℝ f y (ev b)) x (ev a) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (ev j) (ev k)

/-- `∂_j (D_m ψ)` for a `C²` spinor field. -/
theorem pd_dirac {m : ℝ} {ψ : R3 → Spinor} (hψ : ContDiff ℝ 2 ψ) (j : Fin 3) (x : R3) :
    pd j (dirac m ψ) x = -I • ∑ k, alpha k *ᵥ pd j (pd k ψ) x + (m : ℂ) • beta *ᵥ pd j ψ x := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hdk : ∀ k, Differentiable ℝ (pd k ψ) := differentiable_pd hψ
  have hs : ∀ k, DifferentiableAt ℝ (fun y => alpha k *ᵥ pd k ψ y) x :=
    fun k => differentiableAt_mulVec _ (hdk k x)
  have hS : DifferentiableAt ℝ (fun y => ∑ k, alpha k *ᵥ pd k ψ y) x :=
    DifferentiableAt.fun_sum fun k _ => hs k
  have hB : DifferentiableAt ℝ (fun y => beta *ᵥ ψ y) x := differentiableAt_mulVec _ (hd1 x)
  simp only [pd]
  change fderiv ℝ (fun y => -I • (∑ k, alpha k *ᵥ pd k ψ y) + (m : ℂ) • (beta *ᵥ ψ y)) x (ev j) = _
  have hS' : DifferentiableAt ℝ (fun y => -I • ∑ k, alpha k *ᵥ pd k ψ y) x := hS.fun_const_smul _
  have hB' : DifferentiableAt ℝ (fun y => (m : ℂ) • beta *ᵥ ψ y) x := hB.fun_const_smul _
  rw [fderiv_fun_add hS' hB', fderiv_fun_const_smul hS,
    fderiv_fun_const_smul hB, fderiv_fun_sum fun k _ => hs k]
  simp only [add_apply, smul_apply, sum_apply]
  have ha : ∀ k, fderiv ℝ (fun y => alpha k *ᵥ pd k ψ y) x (ev j) =
      alpha k *ᵥ fderiv ℝ (pd k ψ) x (ev j) := fun k => pd_mulVec _ (hdk k x) j
  have hb : fderiv ℝ (fun y => beta *ᵥ ψ y) x (ev j) = beta *ᵥ fderiv ℝ ψ x (ev j) :=
    pd_mulVec _ (hd1 x) j
  simp only [ha, hb]

/-- Squaring: `D_m (D_m ψ) = -Δψ + m² ψ` for every `C²` spinor field. -/
theorem dirac_dirac (m : ℝ) {ψ : R3 → Spinor} (hψ : ContDiff ℝ 2 ψ) (x : R3) :
    dirac m (dirac m ψ) x = -lap ψ x + ((m : ℂ) ^ 2) • ψ x := by
  change -I • ∑ j, alpha j *ᵥ pd j (dirac m ψ) x + (m : ℂ) • beta *ᵥ dirac m ψ x = _
  simp only [pd_dirac hψ]
  exact dirac_algebra m (fun j k => pd j (pd k ψ) x) (fun j k => pd_pd_comm hψ j k x)
    (fun j => pd j ψ x) (ψ x)

/-- `∂_j (f + g) = ∂_j f + ∂_j g`. -/
theorem pd_add {f g : R3 → Spinor} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd j (fun y => f y + g y) x = pd j f x + pd j g x := by
  simp [pd, fderiv_fun_add hf hg]

/-- `∂_j (c f) = c ∂_j f`. -/
theorem pd_const_smul (c : ℂ) {f : R3 → Spinor} {x : R3} (hf : DifferentiableAt ℝ f x)
    (j : Fin 3) : pd j (fun y => c • f y) x = c • pd j f x := by
  simp [pd, fderiv_fun_const_smul hf]

/-- Product rule `∂_j (c f) = c ∂_j f + (∂_j c) f` for a scalar field `c`. -/
theorem pd_smul {c : R3 → ℂ} {f : R3 → Spinor} {x : R3} (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    pd j (fun y => c y • f y) x = c x • pd j f x + pd j c x • f x := by
  simp [pd, fderiv_fun_smul hc hf]

/-- `D_m` is additive. -/
theorem dirac_add (m : ℝ) {f g : R3 → Spinor} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dirac m (fun y => f y + g y) x = dirac m f x + dirac m g x := by
  simp only [dirac, pd_add hf hg, mulVec_add, Finset.sum_add_distrib, smul_add]
  abel

/-- `D_m` commutes with constant scalars. -/
theorem dirac_const_smul (m : ℝ) (c : ℂ) {f : R3 → Spinor} {x : R3}
    (hf : DifferentiableAt ℝ f x) : dirac m (fun y => c • f y) x = c • dirac m f x := by
  simp only [dirac, pd_const_smul c hf, mulVec_smul, ← Finset.smul_sum, smul_add]
  rw [smul_comm (-I) c, smul_comm (m : ℂ) c]

/-- Commutator: `D_m (c f) = c D_m f - i (α·∇c) f`. -/
theorem dirac_smul (m : ℝ) {c : R3 → ℂ} {f : R3 → Spinor} {x : R3}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    dirac m (fun y => c y • f y) x = c x • dirac m f x - I • ∑ j, pd j c x • alpha j *ᵥ f x := by
  simp only [dirac, pd_smul hc hf]
  funext p
  fin_cases p <;>
    simp [alpha, beta, Fin.sum_univ_three, dotProduct, Fin.sum_univ_four] <;> ring

/-- `D_m ψ` is differentiable for `C²` `ψ`. -/
theorem differentiable_dirac (m : ℝ) {ψ : R3 → Spinor} (hψ : ContDiff ℝ 2 ψ) :
    Differentiable ℝ (dirac m ψ) := by
  intro x
  have hdk : ∀ k, Differentiable ℝ (pd k ψ) := differentiable_pd hψ
  have hS : DifferentiableAt ℝ (fun y => ∑ k, alpha k *ᵥ pd k ψ y) x :=
    DifferentiableAt.fun_sum fun k _ => differentiableAt_mulVec _ (hdk k x)
  exact (hS.fun_const_smul _).add
    ((differentiableAt_mulVec beta ((hψ.differentiable (by norm_num)) x)).fun_const_smul _)

/-- Squaring the Dirac equation with an electrostatic potential `V I₄`. -/
theorem dirac_squared_potential (m : ℝ) (E : ℂ) {V : R3 → ℂ} {ψ : R3 → Spinor}
    (hV : Differentiable ℝ V) (hψ : ContDiff ℝ 2 ψ)
    (heq : ∀ y, dirac m ψ y + V y • ψ y = E • ψ y) (x : R3) :
    -lap ψ x + ((m : ℂ) ^ 2 - (E - V x) ^ 2) • ψ x = I • ∑ j, pd j V x • alpha j *ᵥ ψ x := by
  have hD : ∀ y, dirac m ψ y = (E - V y) • ψ y := fun y => by
    rw [sub_smul, ← heq y]; abel
  have hfun : dirac m ψ = fun y => (E - V y) • ψ y := funext hD
  have h1 := dirac_dirac m hψ x
  rw [hfun, dirac_smul m (c := fun y => E - V y) ((differentiableAt_const E).sub (hV x))
    ((hψ.differentiable (by norm_num)) x), hD x] at h1
  have hc : ∀ j, pd j (fun y => E - V y) x = -pd j V x := fun j => by
    simp [pd, fderiv_const_sub]
  simp only [hc, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add] at h1
  linear_combination (norm := module) -h1

/-- Resolvent factorization `(D_m - E)(D_m + E) = -Δ + m² - E²`. -/
theorem dirac_resolvent_factor (m : ℝ) (E : ℂ) {φ : R3 → Spinor} (hφ : ContDiff ℝ 2 φ) (x : R3) :
    dirac m (fun y => dirac m φ y + E • φ y) x - E • (dirac m φ x + E • φ x) =
      -lap φ x + ((m : ℂ) ^ 2 - E ^ 2) • φ x := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  rw [dirac_add m (g := fun y => E • φ y) (differentiable_dirac m hφ x) ((hd x).fun_const_smul E),
    dirac_const_smul m E (hd x), dirac_dirac m hφ x]
  module

/-- Lippmann–Schwinger spinor `ψ₀ + (D_m + E) φ`. -/
def lsSpinor (m : ℝ) (E : ℂ) (ψ₀ φ : R3 → Spinor) (y : R3) : Spinor :=
  ψ₀ y + (dirac m φ y + E • φ y)

/-- Lippmann–Schwinger form of the spinor resolvent. -/
theorem lsSpinor_solves (m : ℝ) (E : ℂ) {V : R3 → ℂ} {ψ₀ φ : R3 → Spinor}
    (hψ₀ : Differentiable ℝ ψ₀) (h₀ : ∀ y, dirac m ψ₀ y = E • ψ₀ y) (hφ : ContDiff ℝ 2 φ)
    (hφeq : ∀ y, -lap φ y + ((m : ℂ) ^ 2 - E ^ 2) • φ y = -(V y • lsSpinor m E ψ₀ φ y))
    (x : R3) :
    dirac m (lsSpinor m E ψ₀ φ) x + V x • lsSpinor m E ψ₀ φ x = E • lsSpinor m E ψ₀ φ x := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h2 := dirac_resolvent_factor m E hφ x
  have h3 : dirac m (lsSpinor m E ψ₀ φ) x =
      dirac m ψ₀ x + dirac m (fun y => dirac m φ y + E • φ y) x :=
    dirac_add m (g := fun y => dirac m φ y + E • φ y) (hψ₀ x)
      ((differentiable_dirac m hφ x).add ((hd x).fun_const_smul E))
  rw [h3, h₀ x]
  rw [hφeq x] at h2
  simp only [lsSpinor] at h2 ⊢
  linear_combination (norm := module) h2

/-- Plane-wave spinor `e^{i⟨ξ,x⟩} u`. -/
def pw (ξ : R3) (u : Spinor) (x : R3) : Spinor := cexp (I * (⟪ξ, x⟫ : ℝ)) • u

/-- `∂_j` of a plane wave. -/
theorem pd_pw (ξ : R3) (u : Spinor) (j : Fin 3) (x : R3) :
    pd j (pw ξ u) x = (I * (ξ j : ℂ)) • pw ξ u x := by
  have h1 : HasFDerivAt (fun y : R3 => ((⟪ξ, y⟫ : ℝ) : ℂ)) (ofRealCLM.comp (innerSL ℝ ξ)) x :=
    ofRealCLM.hasFDerivAt.comp x (innerSL ℝ ξ).hasFDerivAt
  have h2 := ((h1.const_mul I).cexp).smul_const u
  change fderiv ℝ (fun y => cexp (I * (⟪ξ, y⟫ : ℝ)) • u) x (ev j) = _
  rw [h2.fderiv]
  simp [ev, pw, smul_smul, EuclideanSpace.inner_single_right]
  ring_nf

/-- Dirac symbol at `ξ ∈ ℝ³`. -/
def symR (m : ℝ) (ξ : R3) : Mat4 := sym m (fun j => ξ j)

/-- `D_m (e^{i⟨ξ,x⟩} u) = e^{i⟨ξ,x⟩} (α·ξ + m β) u`. -/
theorem dirac_pw (m : ℝ) (ξ : R3) (u : Spinor) (x : R3) :
    dirac m (pw ξ u) x = cexp (I * (⟪ξ, x⟫ : ℝ)) • (symR m ξ *ᵥ u) := by
  simp only [dirac, pd_pw]
  funext p
  fin_cases p <;>
    simp [pw, symR, sym, alpha, beta, Fin.sum_univ_three, dotProduct, Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Positive energy `E(ξ) = √(|ξ|² + m²)`. -/
def energy (m : ℝ) (ξ : R3) : ℝ := √(‖ξ‖ ^ 2 + m ^ 2)

/-- `E(ξ)² = |ξ|² + m²`. -/
theorem energy_sq (m : ℝ) (ξ : R3) : energy m ξ ^ 2 = ‖ξ‖ ^ 2 + m ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Positive-energy spinor amplitude `(α·ξ + m β + E(ξ)) w`. -/
def spinorAmp (m : ℝ) (ξ : R3) (w : Spinor) : Spinor := symR m ξ *ᵥ w + (energy m ξ : ℂ) • w

/-- Symbol square in terms of the energy. -/
theorem symR_mul_self (m : ℝ) (ξ : R3) :
    symR m ξ * symR m ξ = ((energy m ξ : ℂ) ^ 2) • (1 : Mat4) := by
  rw [symR, sym_sq, ← ofReal_pow, energy_sq, EuclideanSpace.real_norm_sq_eq]

/-- `(α·ξ + m β) u(ξ, w) = E(ξ) u(ξ, w)`. -/
theorem symR_spinorAmp (m : ℝ) (ξ : R3) (w : Spinor) :
    symR m ξ *ᵥ spinorAmp m ξ w = (energy m ξ : ℂ) • spinorAmp m ξ w := by
  simp only [spinorAmp, mulVec_add, mulVec_smul, mulVec_mulVec, symR_mul_self, smul_mulVec,
    one_mulVec, smul_add, smul_smul, sq]
  abel

/-- Free positive-energy plane-wave spinors solve the free Dirac equation. -/
theorem dirac_pw_spinorAmp (m : ℝ) (ξ : R3) (w : Spinor) (x : R3) :
    dirac m (pw ξ (spinorAmp m ξ w)) x = (energy m ξ : ℂ) • pw ξ (spinorAmp m ξ w) x := by
  rw [dirac_pw, symR_spinorAmp, pw, smul_comm]

/-- `∫ e^{-i⟨q,x⟩} V(x) dx`. -/
def ftI (V : R3 → ℂ) (q : R3) : ℂ := ∫ x, cexp (-(I * (⟪q, x⟫ : ℝ))) * V x

/-- `∫ e^{-i⟨q,x⟩} V = 𝓕 V (q / (2π))` (Mathlib convention `𝓕 f w = ∫ e^{-2πi⟨x,w⟩} f`). -/
theorem ftI_eq_fourier (V : R3 → ℂ) (q : R3) : ftI V q = 𝓕 V ((2 * Real.pi)⁻¹ • q) := by
  rw [Real.fourier_eq', ftI]
  congr 1
  funext v
  rw [smul_eq_mul, inner_smul_right, real_inner_comm]
  congr 2
  push_cast
  field_simp

/-- First-Born amplitude `⟨ψ_{ξ'}, M ψ_ξ⟩ = ∫ (ψ_{ξ'})^* · M ψ_ξ` between free spinors. -/
def bornAmp (M : R3 → Mat4) (m : ℝ) (ξ' : R3) (w' : Spinor) (ξ : R3) (w : Spinor) : ℂ :=
  ∫ x, star (pw ξ' (spinorAmp m ξ' w') x) ⬝ᵥ (M x *ᵥ pw ξ (spinorAmp m ξ w) x)

/-- Pointwise integrand of the Born amplitude. -/
theorem pw_overlap (ξ' ξ : R3) (u' u : Spinor) (A : Mat4) (c : ℂ) (x : R3) :
    star (pw ξ' u' x) ⬝ᵥ ((c • A) *ᵥ pw ξ u x) =
      (star u' ⬝ᵥ (A *ᵥ u)) * (cexp (-(I * (⟪ξ' - ξ, x⟫ : ℝ))) * c) := by
  have he : star (cexp (I * (⟪ξ', x⟫ : ℝ))) * cexp (I * (⟪ξ, x⟫ : ℝ)) =
      cexp (-(I * (⟪ξ' - ξ, x⟫ : ℝ))) := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [← he]
  simp only [pw, star_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

/-- Born amplitude of `V A` = spinor overlap × `∫ e^{-i⟨ξ'-ξ,x⟩} V`. -/
theorem bornAmp_potential (V : R3 → ℂ) (A : Mat4) (m : ℝ) (ξ' : R3) (w' : Spinor) (ξ : R3)
    (w : Spinor) :
    bornAmp (fun x => V x • A) m ξ' w' ξ w =
      (star (spinorAmp m ξ' w') ⬝ᵥ (A *ᵥ spinorAmp m ξ w)) * ftI V (ξ' - ξ) := by
  rw [bornAmp, ftI, ← integral_const_mul]
  simp only [pw_overlap]

/-- Upper-component polarization `w = e₀`. -/
def e0 : Spinor := Pi.single 0 1

/-- `e₀`-polarized spinor overlap `u(ξ', e₀)^* A u(ξ, e₀)`. -/
def overlap (m : ℝ) (A : Mat4) (ξ' ξ : R3) : ℂ :=
  star (spinorAmp m ξ' e0) ⬝ᵥ (A *ᵥ spinorAmp m ξ e0)

/-- Explicit `u(ξ, e₀) = (E + m, 0, ξ₂, ξ₀ + i ξ₁)`. -/
theorem spinorAmp_e0 (m : ℝ) (ξ : R3) :
    spinorAmp m ξ e0 = ![(energy m ξ : ℂ) + m, 0, (ξ 2 : ℂ), (ξ 0 : ℂ) + I * ξ 1] := by
  funext p
  fin_cases p <;> simp [spinorAmp, symR, sym, alpha, beta, e0, Fin.sum_univ_three] <;> ring

/-- Coordinate form of `⟪ξ', ξ⟫`. -/
theorem inner_eq_sum (ξ' ξ : R3) : ⟪ξ', ξ⟫ = ξ' 0 * ξ 0 + ξ' 1 * ξ 1 + ξ' 2 * ξ 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Real part of the electrostatic overlap. -/
theorem overlap_one_re (m : ℝ) (ξ' ξ : R3) :
    (overlap m 1 ξ' ξ).re = (energy m ξ' + m) * (energy m ξ + m) + ⟪ξ', ξ⟫ := by
  rw [overlap, one_mulVec, spinorAmp_e0, spinorAmp_e0, inner_eq_sum]
  simp [dotProduct, Fin.sum_univ_four]
  ring

/-- Real part of the Lorentz-scalar overlap. -/
theorem overlap_beta_re (m : ℝ) (ξ' ξ : R3) :
    (overlap m beta ξ' ξ).re = (energy m ξ' + m) * (energy m ξ + m) - ⟪ξ', ξ⟫ := by
  rw [overlap, spinorAmp_e0, spinorAmp_e0, inner_eq_sum]
  simp [dotProduct, Fin.sum_univ_four, beta]
  ring

/-- `|ξ| ≤ E(ξ)`. -/
theorem norm_le_energy (m : ℝ) (ξ : R3) : ‖ξ‖ ≤ energy m ξ :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg m])

/-- `m ≤ E(ξ)`. -/
theorem le_energy (m : ℝ) (ξ : R3) : m ≤ energy m ξ :=
  le_trans (le_abs_self m) (Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖ξ‖]))

/-- `(E' + m)(E + m) - |⟪ξ', ξ⟫| ≥ 3 m²` for `m ≥ 0`. -/
theorem three_sq_le_energy_prod {m : ℝ} (hm : 0 ≤ m) (ξ' ξ : R3) :
    3 * m ^ 2 ≤ (energy m ξ' + m) * (energy m ξ + m) - |⟪ξ', ξ⟫| := by
  have h1 := abs_real_inner_le_norm ξ' ξ
  have a1 := norm_le_energy m ξ'; have a2 := norm_le_energy m ξ
  have b1 := le_energy m ξ'; have b2 := le_energy m ξ
  have n1 := norm_nonneg ξ'; have n2 := norm_nonneg ξ
  nlinarith [mul_le_mul a1 a2 n2 (n1.trans a1)]

/-- `|overlap| ≥ 3 m²` (electrostatic). -/
theorem three_sq_le_norm_overlap_one {m : ℝ} (hm : 0 ≤ m) (ξ' ξ : R3) :
    3 * m ^ 2 ≤ ‖overlap m 1 ξ' ξ‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [overlap_one_re]
  linarith [three_sq_le_energy_prod hm ξ' ξ, neg_abs_le ⟪ξ', ξ⟫]

/-- `|overlap| ≥ 3 m²` (Lorentz scalar). -/
theorem three_sq_le_norm_overlap_beta {m : ℝ} (hm : 0 ≤ m) (ξ' ξ : R3) :
    3 * m ^ 2 ≤ ‖overlap m beta ξ' ξ‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [overlap_beta_re]
  linarith [three_sq_le_energy_prod hm ξ' ξ, le_abs_self ⟪ξ', ξ⟫]

/-- For `m = 0` the `e₀`-polarized backscatter overlap vanishes (helicity): the hypothesis
`0 < m` in the recovery theorems is not removable for this polarization. -/
theorem overlap_one_massless_backscatter (ξ : R3) : overlap 0 1 (-ξ) ξ = 0 := by
  have hE : energy 0 (-ξ) = energy 0 ξ := by simp [energy]
  have hE2 := energy_sq 0 ξ
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hE2
  rw [overlap, one_mulVec, spinorAmp_e0, spinorAmp_e0, hE]
  apply Complex.ext <;> simp [dotProduct, Fin.sum_univ_four] <;> nlinarith [hE2]

/-- The overlap is nonzero for `m > 0`. -/
theorem overlap_ne_zero {m : ℝ} (hm : 0 < m) {A : Mat4} (hA : A = 1 ∨ A = beta) (ξ' ξ : R3) :
    overlap m A ξ' ξ ≠ 0 := by
  have h : 3 * m ^ 2 ≤ ‖overlap m A ξ' ξ‖ := by
    rcases hA with rfl | rfl
    exacts [three_sq_le_norm_overlap_one hm.le ξ' ξ, three_sq_le_norm_overlap_beta hm.le ξ' ξ]
  intro h0
  rw [h0, norm_zero] at h
  nlinarith

/-- Closed-form Born recovery of `∫ e^{-i⟨q,x⟩} V` at `q = ξ' - ξ`, for an electrostatic
(`A = I₄`) or Lorentz-scalar (`A = β`) potential `V A`. -/
theorem born_recovery {m : ℝ} (hm : 0 < m) {A : Mat4} (hA : A = 1 ∨ A = beta) (V : R3 → ℂ)
    (ξ' ξ : R3) :
    ftI V (ξ' - ξ) = bornAmp (fun x => V x • A) m ξ' e0 ξ e0 / overlap m A ξ' ξ := by
  rw [bornAmp_potential, ← overlap, mul_div_cancel_left₀ _ (overlap_ne_zero hm hA ξ' ξ)]

/-- `O(δ)` stability of the closed-form recovery, constant `1 / (3 m²)`. -/
theorem born_recovery_stable {m : ℝ} (hm : 0 < m) {A : Mat4} (hA : A = 1 ∨ A = beta)
    (V : R3 → ℂ) (ξ' ξ : R3) {B : ℂ} {δ : ℝ}
    (hB : ‖B - bornAmp (fun x => V x • A) m ξ' e0 ξ e0‖ ≤ δ) :
    ‖B / overlap m A ξ' ξ - ftI V (ξ' - ξ)‖ ≤ δ / (3 * m ^ 2) := by
  have hc := overlap_ne_zero hm hA ξ' ξ
  have hlow : 3 * m ^ 2 ≤ ‖overlap m A ξ' ξ‖ := by
    rcases hA with rfl | rfl
    exacts [three_sq_le_norm_overlap_one hm.le ξ' ξ, three_sq_le_norm_overlap_beta hm.le ξ' ξ]
  rw [born_recovery hm hA, ← sub_div, norm_div]
  have h3 : 0 < 3 * m ^ 2 := by positivity
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) hB
  calc ‖B - bornAmp (fun x => V x • A) m ξ' e0 ξ e0‖ / ‖overlap m A ξ' ξ‖
      ≤ δ / ‖overlap m A ξ' ξ‖ := by gcongr
    _ ≤ δ / (3 * m ^ 2) := div_le_div_of_nonneg_left hδ h3 hlow

/-- `e^{-i⟨q,x⟩} V` is integrable for integrable `V`. -/
theorem integrable_ftI_integrand {V : R3 → ℂ} (hV : Integrable V) (q : R3) :
    Integrable (fun x => cexp (-(I * (⟪q, x⟫ : ℝ))) * V x) := by
  refine hV.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Continuous.cexp (by fun_prop)).aestronglyMeasurable
  · rw [show -(I * ((⟪q, x⟫ : ℝ) : ℂ)) = ((-⟪q, x⟫ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- Uniqueness: elastic (`‖ξ'‖ = ‖ξ‖`, all energies) `e₀`-polarized Born data determine a
continuous integrable electrostatic or Lorentz-scalar potential. -/
theorem born_uniqueness {m : ℝ} (hm : 0 < m) {A : Mat4} (hA : A = 1 ∨ A = beta)
    {V V' : R3 → ℂ} (hVc : Continuous V) (hV'c : Continuous V') (hVi : Integrable V)
    (hV'i : Integrable V')
    (h : ∀ ξ' ξ : R3, ‖ξ'‖ = ‖ξ‖ →
      bornAmp (fun x => V x • A) m ξ' e0 ξ e0 = bornAmp (fun x => V' x • A) m ξ' e0 ξ e0) :
    V = V' := by
  have hq : ∀ q : R3, ftI V q = ftI V' q := by
    intro q
    have hsub : (2⁻¹ : ℝ) • q - -((2⁻¹ : ℝ) • q) = q := by
      rw [sub_neg_eq_add, ← add_smul]; norm_num
    have := h ((2⁻¹ : ℝ) • q) (-((2⁻¹ : ℝ) • q)) (norm_neg _).symm
    rw [← hsub, born_recovery hm hA, born_recovery hm hA, this]
  set W : R3 → ℂ := fun x => V x - V' x with hW
  have hWi : Integrable W := hVi.sub hV'i
  have hFW : 𝓕 W = 0 := by
    funext w
    have e := ftI_eq_fourier W ((2 * Real.pi) • w)
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at e
    rw [← e, Pi.zero_apply, ftI]
    simp only [hW, mul_sub]
    rw [integral_sub (integrable_ftI_integrand hVi _) (integrable_ftI_integrand hV'i _)]
    have := hq ((2 * Real.pi) • w)
    simp only [ftI] at this
    rw [this, sub_self]
  have hWc : Continuous W := hVc.sub hV'c
  have hinv := hWc.fourierInv_fourier_eq hWi (by rw [hFW]; exact integrable_zero _ _ _)
  funext x
  have hx := congrFun hinv x
  rw [hFW] at hx
  simp [Real.fourierInv_eq, hW] at hx
  exact sub_eq_zero.mp hx.symm

end MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D
