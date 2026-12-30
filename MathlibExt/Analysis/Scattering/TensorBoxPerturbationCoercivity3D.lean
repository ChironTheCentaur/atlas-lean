/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D
public import MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D

/-!
# Single-box `H^{-1/2}` coercivity of a perturbed tensor operator (BR-10i)

On `L²(ℝ³; F)` write `Q_λ(f) = ∫ ‖𝓕 f(ξ)‖² / √(λ + π² |ξ|²)` for the `H^{-1/2}_λ` form
of a Schwartz field `f` (`hmQ`). This file proves that `H^{-1/2}`-coercivity survives small
remainders, and applies it to the two remainders of BR-10h on symmetric 2-tensor fields.

## Main statements

* `HalfCoercive.add_family`: if `c Q_λ(f) ≤ Re ⟨P f, f⟩` for every Schwartz `f`, and every
  remainder `R_m` (a finite family) satisfies `|⟨R_m f, f⟩| ≤ ε_m Q_λ(f)`, then
  `(c - Σ ε_m) Q_λ(f) ≤ Re ⟨(P + Σ R_m) f, f⟩`.
* `HalfCoercive.add_two_half`: with two remainders and `ε₁ + ε₂ ≤ c / 2`, the perturbed
  operator is coercive with constant `c / 2`.
* `halfFormBound_of_weak`: BR-10e's (#1568) three hypotheses (symmetric, `L²`-bounded by `C₀`,
  weak coordinate derivatives bounded by `C₁`) give the form bound with
  `ε = √(λ C₀² + 3 C₁² / 4)`.
* `tensor_box_coercive` (**headline**): on `L²(ℝ³; ℂⁿ)` (`n = 6` is `Sym²(ℂ³)` in
  Frobenius coordinates, `tensor_box_coercive_sym2`), for **any** operator `P` with an
  `H^{-1/2}_ν` lower bound `c`, the symmetric parts `R_fac` of BR-10h's matrix factorized
  operator and `R_diag` of its matrix kernel operator satisfy: if `epsFac + epsKer ≤ c / 2`
  (explicit constants), then
  `(c / 2) Q_ν(f) ≤ Re ⟨(P + R_fac + R_diag) f, f⟩` for every Schwartz field `f`.
* `halfCoercive_fmul_inv`, `HalfCoercive.smul`: the hypothesis on `P` is not vacuous. The
  Fourier multiplier `𝓕⁻¹ (λ + π²|ξ|²)^{-1/2} 𝓕` satisfies it with `c = 1` (with
  equality), so
  `t` times it satisfies it with `c = t`, and the threshold is met for `t` large.

## Scope

* **The main operator is abstract.** `P` enters only through `HalfCoercive ν c P`: no symbol, no
  penalty and no shift is fixed, so a shifted (conjugated) penalty fits as well as `‖Hξ‖²`.
  In particular the chord model (#1572) is **not** cited as discharging this hypothesis: there
  the symbol pairs `H` with the chord of the ray, and with the ray's tangents the plain penalty's
  lower bound fails at `ξ = 0`. So the tangent form needs a **shifted** penalty, and which
  shift (and which `P` of the tensor problem is coercive) is BR-10f's open question.
* **How the threshold is met in use.** `c` and `ν` are fixed by the use. Both `epsKer` and
  `epsFac` are linear under scaling the amplitudes and coefficients by `δ` (`epsKer_smul`,
  `epsFac_smul`), so small remainders meet `epsFac + epsKer ≤ c / 2` (twin: `P` the multiplier,
  `c = 1`). `epsKer` is `O(D)` only at fixed `C₁`: a cut-off at scale `D` puts `4 M C₀` into
  `C₁` with `M ~ 1 / D`, so a small box alone does not make it small; small amplitude does.
  Both constants grow like `√ν`.
* `P` need not be symmetric or bounded; only `Re ⟨P f, f⟩` on Schwartz `f` is used.
* The remainder hypotheses are those of BR-10h (#1574): #1550 amplitudes for the kernel entries
  and of their transpose, and #1542 / #1562 coefficients for the factorized entries. All
  constants are explicit and not sharp; the factor `n` comes from BR-10h's entrywise bounds.
* Single box only: no partition of unity, no gluing across boxes.
* Mathematics classical (a lower bound minus form-bounded perturbations); first formalization
  here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (ej)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (halfWeight measurable_halfWeight
  sqrt_le_halfWeight)
open MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D (fmul fmul_apply mulOp mulOp_ae
  norm_inner_le_halfSobolev_of_weak C6)
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform

/-! ## The abstract perturbation lemma -/

section Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `L²(ℝ³; F)`. -/
local notation "L2" => Lp (α := E3) F 2 volume

/-- The Fourier transform on `L²(ℝ³; F)`. -/
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 F

/-- The `H^{-1/2}_λ` form `Q_λ(f) = ∫ ‖𝓕 f(ξ)‖² / √(λ + π² |ξ|²)` of a Schwartz
field. -/
def hmQ (lam : ℝ) (f : 𝓢(E3, F)) : ℝ :=
  ∫ ξ, ‖𝓕 (f : E3 → F) ξ‖ ^ 2 / halfWeight lam ξ

theorem hmQ_nonneg (lam : ℝ) (f : 𝓢(E3, F)) : 0 ≤ hmQ lam f :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

/-- `P` is `H^{-1/2}_λ`-coercive with constant `c`: `c Q_λ(f) ≤ Re ⟨P f, f⟩` for every
Schwartz `f`. Nothing else about `P` is assumed. -/
def HalfCoercive (lam c : ℝ) (P : L2 →ₗ[ℂ] L2) : Prop :=
  ∀ f : 𝓢(E3, F), c * hmQ lam f ≤ (⟪P (f.toLp 2), f.toLp 2⟫).re

/-- `R` is form-bounded by `ε` relative to `H^{-1/2}_λ`: `|⟨R f, f⟩| ≤ ε Q_λ(f)`. -/
def HalfFormBound (lam ε : ℝ) (R : L2 →ₗ[ℂ] L2) : Prop :=
  ∀ f : 𝓢(E3, F), ‖⟪R (f.toLp 2), f.toLp 2⟫‖ ≤ ε * hmQ lam f

/-- A smaller constant is still a lower bound. -/
theorem HalfCoercive.mono {lam c c' : ℝ} {P : L2 →ₗ[ℂ] L2} (hP : HalfCoercive lam c P)
    (hc : c' ≤ c) : HalfCoercive lam c' P := fun f =>
  (mul_le_mul_of_nonneg_right hc (hmQ_nonneg lam f)).trans (hP f)

/-- Nonnegative multiples. -/
theorem HalfCoercive.smul {lam c t : ℝ} {P : L2 →ₗ[ℂ] L2} (hP : HalfCoercive lam c P)
    (ht : 0 ≤ t) : HalfCoercive lam (t * c) ((t : ℂ) • P) := fun f => by
  rw [LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP f) ht

/-- **Coercivity minus form-bounded remainders.** For a finite family of remainders `R_m` with
`|⟨R_m f, f⟩| ≤ ε_m Q_λ(f)`, `(c - Σ ε_m) Q_λ(f) ≤ Re ⟨(P + Σ R_m) f, f⟩`. -/
theorem HalfCoercive.add_family {lam c : ℝ} {P : L2 →ₗ[ℂ] L2} (hP : HalfCoercive lam c P)
    {ι : Type*} (s : Finset ι) (R : ι → L2 →ₗ[ℂ] L2) (ε : ι → ℝ)
    (hR : ∀ m ∈ s, HalfFormBound lam (ε m) (R m)) :
    HalfCoercive lam (c - ∑ m ∈ s, ε m) (P + ∑ m ∈ s, R m) := fun f => by
  rw [LinearMap.add_apply, LinearMap.sum_apply, inner_add_left, sum_inner,
    Complex.add_re, Complex.re_sum, sub_mul, Finset.sum_mul]
  have h := Finset.sum_le_sum fun m (hm : m ∈ s) =>
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hR m hm f))
  rw [Finset.sum_neg_distrib] at h
  linarith [hP f]

/-- Two remainders: `(c - ε₁ - ε₂) Q_λ(f) ≤ Re ⟨(P + R₁ + R₂) f, f⟩`. -/
theorem HalfCoercive.add_two {lam c ε₁ ε₂ : ℝ} {P : L2 →ₗ[ℂ] L2}
    {R₁ : L2 →ₗ[ℂ] L2} {R₂ : L2 →ₗ[ℂ] L2} (hP : HalfCoercive lam c P)
    (h₁ : HalfFormBound lam ε₁ R₁) (h₂ : HalfFormBound lam ε₂ R₂) :
    HalfCoercive lam (c - ε₁ - ε₂) (P + R₁ + R₂) := fun f => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_left, Complex.add_re,
    Complex.add_re, sub_mul, sub_mul]
  have a₁ := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (h₁ f))
  have a₂ := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (h₂ f))
  linarith [hP f]

/-- **Half the coercivity survives.** If `ε₁ + ε₂ ≤ c / 2`, then `P + R₁ + R₂` is
`H^{-1/2}_λ`-coercive with constant `c / 2`. -/
theorem HalfCoercive.add_two_half {lam c ε₁ ε₂ : ℝ} {P : L2 →ₗ[ℂ] L2}
    {R₁ : L2 →ₗ[ℂ] L2} {R₂ : L2 →ₗ[ℂ] L2} (hP : HalfCoercive lam c P)
    (h₁ : HalfFormBound lam ε₁ R₁) (h₂ : HalfFormBound lam ε₂ R₂)
    (hsmall : ε₁ + ε₂ ≤ c / 2) : HalfCoercive lam (c / 2) (P + R₁ + R₂) :=
  (hP.add_two h₁ h₂).mono (by linarith)

variable [CompleteSpace F]

/-- **BR-10e's hypotheses give the form bound** `ε = √(λ C₀² + 3 C₁² / 4)` (#1568). -/
theorem halfFormBound_of_weak {lam : ℝ} (hlam : 0 < lam) (R : L2 →ₗ[ℂ] L2)
    (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖)
    (hW : ∀ j (u ψ : 𝓢(E3, F)),
      ‖⟪(∂_{ej j} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤
        C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖) :
    HalfFormBound lam √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) R :=
  norm_inner_le_halfSobolev_of_weak hlam R hR hC₁ hR0 hW

/-! ### Non-vacuity: the `H^{-1/2}_λ` multiplier itself -/

theorem measurable_invHalfWeight (lam : ℝ) : Measurable fun ξ : E3 => (halfWeight lam ξ)⁻¹ :=
  (measurable_halfWeight lam).inv

theorem abs_invHalfWeight_le {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    |(halfWeight lam ξ)⁻¹| ≤ (√lam)⁻¹ := by
  have h0 : 0 < √lam := Real.sqrt_pos.2 hlam
  have h1 := sqrt_le_halfWeight (lam := lam) ξ
  rw [abs_of_pos (inv_pos.2 (h0.trans_le h1))]
  exact inv_anti₀ h0 h1

/-- The multiplier `𝓕⁻¹ (λ + π²|ξ|²)^{-1/2} 𝓕`, whose form is `Q_λ`. -/
def invHalf {lam : ℝ} (hlam : 0 < lam) : L2 →ₗ[ℂ] L2 :=
  fmul (measurable_invHalfWeight lam) (abs_invHalfWeight_le hlam)

/-- `⟨𝓕⁻¹ m 𝓕 f, f⟩ = ∫ m ‖𝓕 f‖²` for real `m`. -/
theorem inner_fmul_eq_integral {m : E3 → ℝ} {M : ℝ} (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (f : L2) :
    ⟪fmul hm hb f, f⟫ = ((∫ ξ, m ξ * ‖(𝓕₂ f : L2) ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fmul_apply, ← LinearIsometryEquiv.inner_map_map (𝓕₂),
    LinearIsometryEquiv.apply_symm_apply, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae hm hb (𝓕₂ f)] with ξ hξ
  rw [hξ, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact (Complex.ofReal_mul _ _).symm

/-- **The hypothesis on `P` is satisfiable**:
`Re ⟨𝓕⁻¹ (λ + π²|ξ|²)^{-1/2} 𝓕 f, f⟩ = Q_λ(f)`, so `invHalf` is `H^{-1/2}_λ`-coercive
with `c = 1`. -/
theorem re_inner_invHalf {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, F)) :
    (⟪invHalf hlam (f.toLp 2), f.toLp 2⟫).re = hmQ lam f := by
  rw [invHalf, inner_fmul_eq_integral, Complex.ofReal_re, hmQ]
  have e : (𝓕₂ (f.toLp 2) : L2) = (𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq f
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
  rw [e, hξ, SchwartzMap.fourier_coe, inv_mul_eq_div]

theorem halfCoercive_invHalf {lam : ℝ} (hlam : 0 < lam) :
    HalfCoercive lam 1 (invHalf (F := F) hlam) := fun f => by
  rw [one_mul, re_inner_invHalf]

/-- `t` times the multiplier is coercive with constant `t`. -/
theorem halfCoercive_fmul_inv {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    HalfCoercive lam t ((t : ℂ) • invHalf (F := F) hlam) := by
  simpa using (halfCoercive_invHalf (F := F) hlam).smul ht

end Abstract

/-! ## The tensor instance: BR-10h's two remainders -/

section Tensor

open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D (kerSym kerSym_halfSobolev_hyps
  kerWeak_nonneg factSymMat factSymMat_halfSobolev_hyps B_nonneg)

/-- The kernel remainder's `H^{-1/2}_ν` constant: #1568's `√(ν C₀² + 3 C₁² / 4)` at
BR-10h's constants `C₀ = n · 4πD²C₀`, `C₁ = n · 4πD(C₁ + 2C₀)`. -/
def epsKer (n : ℕ) (ν C₀ C₁ D : ℝ) : ℝ :=
  √(ν * (n * (4 * π * D ^ 2 * C₀)) ^ 2 + 3 * (n * (4 * π * D * (C₁ + 2 * C₀))) ^ 2 / 4)

/-- The factorized remainder's `H^{-1/2}_ν` constant: #1568's `√(ν C₀² + 3 C₁² / 4)`
at BR-10h's constants `C₀ = n Σ_k B_k ‖W_k‖₁`, `C₁ = n · weakConst`. -/
def epsFac {ι : Type*} (n : ℕ) (ν lam κm K a₀ G₁ : ℝ) (κ χ : ℝ → ℝ)
    (S : Finset ι)
    (φ : ι → ℝ → ℝ → ℝ) (B : ι → ℝ) : ℝ :=
  √(ν * (n * (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k)))) ^ 2 +
    3 * (n * weakConst lam κm K a₀ G₁ S B) ^ 2 / 4)

theorem sqrt_sq_mul_eq {δ : ℝ} (hδ : 0 ≤ δ) (X : ℝ) : √(δ ^ 2 * X) = δ * √X := by
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]

/-- **`epsKer` is linear under scaling the amplitude**: `C₀, C₁ ↦ δ C₀, δ C₁` (at fixed `D`). -/
theorem epsKer_smul {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (ν C₀ C₁ D : ℝ) :
    epsKer n ν (δ * C₀) (δ * C₁) D = δ * epsKer n ν C₀ C₁ D := by
  unfold epsKer
  rw [← sqrt_sq_mul_eq hδ]
  congr 1
  ring

/-- `weakConst` is linear in `(B, G₁)`. -/
theorem weakConst_smul {ι : Type*} (δ lam κm K a₀ G₁ : ℝ) (S : Finset ι) (B : ι → ℝ) :
    weakConst lam κm K a₀ (δ * G₁) S (fun k => δ * B k) =
      δ * weakConst lam κm K a₀ G₁ S B := by
  unfold weakConst
  rw [← Finset.mul_sum]
  ring

/-- **`epsFac` is linear under scaling the coefficients**: `B, G₁ ↦ δ B, δ G₁`. -/
theorem epsFac_smul {ι : Type*} {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (ν lam κm K a₀ G₁ : ℝ)
    (κ χ : ℝ → ℝ) (S : Finset ι) (φ : ι → ℝ → ℝ → ℝ) (B : ι → ℝ) :
    epsFac n ν lam κm K a₀ (δ * G₁) κ χ S φ (fun k => δ * B k) =
      δ * epsFac n ν lam κm K a₀ G₁ κ χ S φ B := by
  unfold epsFac
  rw [weakConst_smul, ← sqrt_sq_mul_eq hδ]
  simp_rw [mul_assoc δ, ← Finset.mul_sum]
  congr 1
  ring

variable {n : ℕ}
  -- the kernel remainder (#1550 amplitudes, entrywise and for the transpose)
  {c : Fin n → Fin n → E3 → E3 → ℝ}
  {c' cT' : Fin n → Fin n → E3 → E3 → (E3 →L[ℝ] ℝ)}
  {C₀ C₁ D : ℝ} (hK : ∀ i j, OffDiagAmplitude (c i j) (c' i j) C₀ C₁ D)
  (hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x) (cT' i j) C₀ C₁ D)
  -- the factorized remainder (#1542 / #1562 coefficients)
  {ι : Type*} (S : Finset ι) {lam κm K : ℝ} {κ χ : ℝ → ℝ}
  (hAd : AnisoAdm lam κm K κ χ) {b : ι → Fin n → Fin n → E3 → ℝ}
  {φ : ι → ℝ → ℝ → ℝ}
  {B : ι → ℝ} (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2)
  (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1) (hb : ∀ k i j, (b k i j).HasTemperateGrowth)
  (hB : ∀ k i j x, |b k i j x| ≤ B k) (A : Matrix (Fin 2) (Fin 2) ℝ)
  {B' : ι → ℝ} (hB' : ∀ k i j x w, |fderiv ℝ (b k i j) x w| ≤ B' k * ‖w‖)
  {G₁ : ℝ} (hG₁ : 0 ≤ G₁)
  (hgrad : ∀ i j v x p, |gradAmp S (fun k => b k i j) φ v x p| ≤ G₁ * ‖v‖)
  {a₀ : ℝ} (ha₀ : 0 < a₀)
  (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)

/-- The kernel remainder `R_diag` (symmetric part of BR-10h's matrix kernel) is form-bounded
by `epsKer`. -/
theorem halfFormBound_kerSym {ν : ℝ} (hν : 0 < ν) (hn : 0 < n) :
    HalfFormBound ν (epsKer n ν C₀ C₁ D) (kerSym hK hT) :=
  have H := kerSym_halfSobolev_hyps hK hT hn
  halfFormBound_of_weak hν _ H.1 (kerWeak_nonneg hK hn) H.2.1 H.2.2

include hB' hG₁ hgrad ha₀ hA in
/-- The factorized remainder `R_fac` (symmetric part of BR-10h's matrix factorized operator) is
form-bounded by `epsFac`. -/
theorem halfFormBound_factSymMat {ν : ℝ} (hν : 0 < ν) (hn : 0 < n) :
    HalfFormBound ν (epsFac n ν lam κm K a₀ G₁ κ χ S φ B)
      (factSymMat S hAd hφc hφ1 hb hB A) :=
  have H := factSymMat_halfSobolev_hyps S hAd hφc hφ1 hb hB A hB' hG₁ hgrad ha₀ hA hn
  halfFormBound_of_weak hν _ H.1
    (mul_nonneg (Nat.cast_nonneg n) (weakConst_nonneg S hG₁ (B_nonneg hB hn))) H.2.1 H.2.2

include hB' hG₁ hgrad ha₀ hA in
/-- **Headline (BR-10i), general `n`.** For **any** operator `P` on `L²(ℝ³; ℂⁿ)` with
`c Q_ν(f) ≤ Re ⟨P f, f⟩` on Schwartz fields, the perturbation by BR-10h's factorized
remainder `R_fac` and kernel remainder `R_diag` satisfies
`(c - epsFac - epsKer) Q_ν(f) ≤ Re ⟨(P + R_fac + R_diag) f, f⟩`. -/
theorem tensor_box_lower {ν c₀ : ℝ} (hν : 0 < ν) (hn : 0 < n)
    (P : Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2 volume →ₗ[ℂ]
      Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2 volume)
    (hP : HalfCoercive ν c₀ P) :
    HalfCoercive ν (c₀ - epsFac n ν lam κm K a₀ G₁ κ χ S φ B - epsKer n ν C₀ C₁ D)
      (P + factSymMat S hAd hφc hφ1 hb hB A + kerSym hK hT) :=
  hP.add_two (halfFormBound_factSymMat S hAd hφc hφ1 hb hB A hB' hG₁ hgrad ha₀ hA hν hn)
    (halfFormBound_kerSym hK hT hν hn)

include hB' hG₁ hgrad ha₀ hA in
/-- **Headline (BR-10i): single-box coercivity under small remainders.** If moreover
`epsFac + epsKer ≤ c / 2`, then `(c / 2) Q_ν(f) ≤ Re ⟨(P + R_fac + R_diag) f, f⟩` for every
Schwartz field `f`. -/
theorem tensor_box_coercive {ν c₀ : ℝ} (hν : 0 < ν) (hn : 0 < n)
    (P : Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2 volume →ₗ[ℂ]
      Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2 volume)
    (hP : HalfCoercive ν c₀ P)
    (hsmall : epsFac n ν lam κm K a₀ G₁ κ χ S φ B + epsKer n ν C₀ C₁ D ≤ c₀ / 2) :
    HalfCoercive ν (c₀ / 2) (P + factSymMat S hAd hφc hφ1 hb hB A + kerSym hK hT) :=
  (tensor_box_lower hK hT S hAd hφc hφ1 hb hB A hB' hG₁ hgrad ha₀ hA hν hn P hP).mono
    (by linarith)

end Tensor

/-! ## Symmetric 2-tensors: `n = 6` -/

section Sym2

open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D (kerSym factSymMat)

/-- **Headline on `L²(ℝ³; Sym²(ℂ³))`**, in the Frobenius coordinates `ℂ⁶` of BR-10e
(`C6`, `symVec`): `tensor_box_coercive` at `n = 6`. -/
theorem tensor_box_coercive_sym2
    {c : Fin 6 → Fin 6 → E3 → E3 → ℝ}
    {c' cT' : Fin 6 → Fin 6 → E3 → E3 → (E3 →L[ℝ] ℝ)}
    {C₀ C₁ D : ℝ} (hK : ∀ i j, OffDiagAmplitude (c i j) (c' i j) C₀ C₁ D)
    (hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x) (cT' i j) C₀ C₁ D)
    {ι : Type*} (S : Finset ι) {lam κm K : ℝ} {κ χ : ℝ → ℝ}
    (hAd : AnisoAdm lam κm K κ χ) {b : ι → Fin 6 → Fin 6 → E3 → ℝ}
    {φ : ι → ℝ → ℝ → ℝ}
    {B : ι → ℝ} (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2)
    (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1) (hb : ∀ k i j, (b k i j).HasTemperateGrowth)
    (hB : ∀ k i j x, |b k i j x| ≤ B k) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {B' : ι → ℝ} (hB' : ∀ k i j x w, |fderiv ℝ (b k i j) x w| ≤ B' k * ‖w‖)
    {G₁ : ℝ} (hG₁ : 0 ≤ G₁)
    (hgrad : ∀ i j v x p, |gradAmp S (fun k => b k i j) φ v x p| ≤ G₁ * ‖v‖)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {ν c₀ : ℝ} (hν : 0 < ν)
    (P : Lp (α := E3) C6 2 volume →ₗ[ℂ] Lp (α := E3) C6 2 volume)
    (hP : HalfCoercive ν c₀ P)
    (hsmall : epsFac 6 ν lam κm K a₀ G₁ κ χ S φ B + epsKer 6 ν C₀ C₁ D ≤ c₀ / 2) :
    HalfCoercive ν (c₀ / 2) (P + factSymMat S hAd hφc hφ1 hb hB A + kerSym hK hT) :=
  tensor_box_coercive hK hT S hAd hφc hφ1 hb hB A hB' hG₁ hgrad ha₀ hA hν (by norm_num) P hP
    hsmall

end Sym2

end MathlibExt.Analysis.Scattering.TensorBoxPerturbationCoercivity3D
