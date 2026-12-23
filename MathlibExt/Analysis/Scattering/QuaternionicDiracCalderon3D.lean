/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# First-order quaternionic Dirac form of the 3D conductivity equation (AH87, rung 1)

For a conductivity `γ = s² > 0` on `ℝ³` and `u` with `div(γ ∇u) = 0`, set
`Φ = s ∇u` (as a pure quaternion `Σ_k s ∂_k u e_k`) and `a = (∇s / s)^ = (½ ∇ log γ)^`.
Then `Φ` solves the FIRST-ORDER system `(D + Q) Φ := D Φ + Φ a = 0`, where
`D = Σ_j e_j ∂_j` is the Dirac operator (left multiplication by the units `e_j`, `D² = -Δ`) and
the potential `Q` acts by RIGHT multiplication by `a`. The system contains only `∇ log γ`.
This is the 3D quaternionic form of the Brown–Uhlmann reduction used by Knudsen–Tamasan and
by Caro–García–Reyes for rough conductivities.

## Correction to the brief

The brief states `(D + Q)(D - Q) = (-Δ + q) I₄` with `Q` built from `∇ log γ` only and "zero
second derivatives". That is false. The correct identity (`dplus_dminus`) is
`(D + Q)(D - Q) F = -Δ F + W(F)`, `W(X) = -Σ_j e_j X (∂_j a) - X a²`.
* `W` contains `∂_j a`, i.e. the Hessian of `φ = ½ log γ`: second derivatives of `γ` do NOT
  drop out of the second-order product. They drop out only of the first-order system itself.
* `W` is a two-sided product `X ↦ e_j X ∂_j a`, not a scalar. On the scalar block it is
  `|∇φ|² + Δφ = Δ γ^{1/2} / γ^{1/2}` (`weyl_one`, the usual Liouville potential); on `e_m`, for
  a diagonal Hessian, it is `|∇φ|² - Δφ + 2 ∂_m² φ` (`weyl_unit_diag`): a different potential
  in each block, and off-diagonal Hessian entries couple the blocks.
* `not_scalar_potential`: for `γ = exp(x₀²)` (`aCond_expSq`) no scalar `q` makes
  `(D + Q)(D - Q) F (0) = -ΔF(0) + q F(0)` for all `F`; the scalar block forces `q = 1`, the
  `j` block `q = -1`.
The other order is `dminus_dplus`. Any zeroth-order `Q` commuting with `D`'s symbol gives a
zeroth-order term containing `∂Q`, so no first-order factorization can have a potential free of
second derivatives; the point of the Dirac form is to work with `(D + Q) Φ = 0` directly.

## Main results

* `dirac_dirac`: `D² = -Δ` on `C²` functions, for any Clifford triple (`IsCliffordTriple`).
* `dplus_dminus`, `dminus_dplus`: the two exact factorization identities.
* `weyl_one`, `weyl_unit_diag`, `not_scalar_potential`: the block structure and the refutation.
* `dplus_phiCond`: `(D + Q) Φ = -s⁻¹ div(s² ∇u) · 1` pointwise for `C²` `u`, `C¹` `s ≠ 0`
  (the vector part vanishes identically); `dplus_phiCond_eq_zero_iff`.
* `weakDirac_mul_eq`, `weakCond_iff_weakDirac`: weak form. For `C¹` `s > 0` and ANY gradient
  field `g` (e.g. the weak gradient of `u ∈ H¹`), `∫ s² g · ∇χ = 0` for all `C¹_c` tests iff
  `∫ Φ · (∇ψ - ψ a) = 0` for all `C¹_c` tests (`Φ = s g`), via `ψ = s χ`.
* CGO layer over any normed `ℂ`-algebra: `zetaHat` (`ζ̂ = Σ ζ_j e_j`), `zetaHat_sq`
  (`ζ̂² = -ζ·ζ`), `pd_ePhase`, `dirac_ePhase_smul` (`e^{-x·ζ} D e^{x·ζ} = D + ζ̂`),
  `dplus_cgo` and `dplus_cgo_eq_zero_iff` (`U = e^{x·ζ}(A + R)` solves `(D + Q)U = 0` iff
  `(D + ζ̂ + Q) R = -(ζ̂ A + A a)`), `dirac_zetaHat_sq` (`(D + ζ̂)² = -(Δ + 2ζ·∇) = -Δ_ζ`, which is
  AH81's `habDeltaZeta`, when `ζ·ζ = 0`; AH81's `habZeta τ F : Fin 3 → ℂ` is such a `ζ`).
* `qUnits` (`i, j, k` in `ℍ`), `pauliUnits` (in `M₂(ℂ) ≅ ℍ ⊗ ℂ`) with `qUnits_clifford`,
  `pauliUnits_clifford`, `pauli_zetaHat_sq_eq_zero`, `pauli_zetaHat_ne_zero`.

## Scope (what is NOT proved here)

* The converse of the strong equivalence (a pure `Φ` with `(D + Q) Φ = 0` is `s ∇u` on a simply
  connected domain) needs a Poincaré lemma and is not stated.
* No `W^{1,p}` (`p < 3`) theory: the CGO remainder `R` is not constructed, and no estimate for
  `(D + ζ̂ + Q)⁻¹` is proved. The weak form is stated for `C¹` `s` (Lipschitz `γ` would need
  `W^{1,∞}` test-function multipliers).
* Calculus is at `C²`/`C¹` regularity with Fréchet derivatives; distributions are not used.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open scoped Quaternion

section Defs

variable {𝔸 : Type*} [Ring 𝔸]

/-- Three elements `e₀, e₁, e₂` of `𝔸` with the Clifford relations `e_j² = -1` and
`e_i e_j = -e_j e_i` for `i ≠ j` (the quaternion units `i, j, k`). -/
structure IsCliffordTriple (e : Fin 3 → 𝔸) : Prop where
  sq : ∀ j, e j * e j = -1
  anti : ∀ i j, i ≠ j → e i * e j = -(e j * e i)

/-- The pure element `v̂ = Σ_k v_k e_k` of a real vector `v`. -/
def vecQ [Algebra ℝ 𝔸] (e : Fin 3 → 𝔸) (v : Fin 3 → ℝ) : 𝔸 := ∑ k, v k • e k

end Defs

/-! ## Section 1: partial derivatives, the Dirac operator and Clifford triples -/

section Calculus

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The coordinate vector `e_j ∈ ℝ³`. -/
def bv (j : Fin 3) : R3 := EuclideanSpace.single j 1

/-- The partial derivative `∂_j F (x) = DF(x) e_j`. -/
def pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin 3) (F : R3 → V)
    (x : R3) : V :=
  fderiv ℝ F x (bv j)

/-- The Dirac operator `D F = Σ_j e_j ∂_j F` (left multiplication by the units). -/
def dirac (e : Fin 3 → 𝔸) (F : R3 → 𝔸) (x : R3) : 𝔸 := ∑ j, e j * pd j F x

/-- The Laplacian `Δ F = Σ_j ∂_j² F`. -/
def lap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : R3 → V) (x : R3) : V :=
  ∑ j, pd j (pd j F) x

/-- `(D + Q) G = D G + G a`: the potential acts by RIGHT multiplication by `a`. -/
def dplus (e : Fin 3 → 𝔸) (a G : R3 → 𝔸) (x : R3) : 𝔸 := dirac e G x + G x * a x

/-- `(D - Q) G = D G - G a`. -/
def dminus (e : Fin 3 → 𝔸) (a G : R3 → 𝔸) (x : R3) : 𝔸 := dirac e G x - G x * a x

theorem pd_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F G : R3 → V} {x : R3}
    (j : Fin 3) (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pd j (fun y ↦ F y + G y) x = pd j F x + pd j G x := by
  simp [pd, fderiv_fun_add hF hG]

theorem pd_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F G : R3 → V} {x : R3}
    (j : Fin 3) (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pd j (fun y ↦ F y - G y) x = pd j F x - pd j G x := by
  simp [pd, fderiv_fun_sub hF hG]

theorem pd_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) (j : Fin 3)
    (x : R3) : pd j (fun _ ↦ c) x = 0 := by
  simp [pd]

theorem pd_const_mul {F : R3 → 𝔸} {x : R3} (c : 𝔸) (j : Fin 3) (hF : DifferentiableAt ℝ F x) :
    pd j (fun y ↦ c * F y) x = c * pd j F x := by
  simp [pd, fderiv_const_mul hF]

theorem pd_mul {F a : R3 → 𝔸} {x : R3} (j : Fin 3) (hF : DifferentiableAt ℝ F x)
    (ha : DifferentiableAt ℝ a x) :
    pd j (fun y ↦ F y * a y) x = pd j F x * a x + F x * pd j a x := by
  simp only [pd, fderiv_fun_mul' hF ha]
  simp [add_comm]

theorem pd_smul_const {f : R3 → ℝ} {x : R3} (c : 𝔸) (j : Fin 3) (hf : DifferentiableAt ℝ f x) :
    pd j (fun y ↦ f y • c) x = pd j f x • c := by
  simp [pd, fderiv_smul_const hf]

theorem pd_sum {ι : Type*} (s : Finset ι) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ι → R3 → V} {x : R3} (j : Fin 3) (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd j (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd j (F i) x := by
  simp only [pd]
  rw [fderiv_fun_sum hF]
  simp

/-- `∂_j` of a `C²` function is `C¹`. -/
theorem contDiff_pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : R3 → V}
    (hF : ContDiff ℝ 2 F) (j : Fin 3) : ContDiff ℝ 1 (pd j F) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact h1.clm_apply contDiff_const

/-- Schwarz: `∂_j ∂_i F = ∂_i ∂_j F` for `C²` functions. -/
theorem pd_pd_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : R3 → V}
    (hF : ContDiff ℝ 2 F) (i j : Fin 3) (x : R3) : pd j (pd i F) x = pd i (pd j F) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have key : ∀ a b : Fin 3, pd b (pd a F) x = fderiv ℝ (fderiv ℝ F) x (bv b) (bv a) := by
    intro a b
    change fderiv ℝ (fun y ↦ fderiv ℝ F y (bv a)) x (bv b) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) (bv j) (bv i)

end Calculus

/-! ## Section 2: Clifford algebra identities -/

section Clifford

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {e : Fin 3 → 𝔸}

omit [Algebra ℝ 𝔸] in
/-- `Σ_{j,i} e_j e_i X_{ji} = -Σ_j X_{jj}` for a symmetric array `X` (this is `D² = -Δ`). -/
theorem clifford_double_sum (he : IsCliffordTriple e) (X : Fin 3 → Fin 3 → 𝔸)
    (hX : ∀ i j, X i j = X j i) : ∑ j, e j * ∑ i, e i * X j i = -∑ j, X j j := by
  have h10 := he.anti 1 0 (by decide)
  have h20 := he.anti 2 0 (by decide)
  have h21 := he.anti 2 1 (by decide)
  have s0 := he.sq 0
  have s1 := he.sq 1
  have s2 := he.sq 2
  simp only [Fin.sum_univ_three, mul_add, ← mul_assoc, s0, s1, s2, h10, h20, h21, neg_mul,
    one_mul, hX 1 0, hX 2 0, hX 2 1]
  abel

/-- `v̂ ŵ + ŵ v̂ = -2 (v · w)`. -/
theorem vecQ_anticomm (he : IsCliffordTriple e) (v w : Fin 3 → ℝ) :
    vecQ e v * vecQ e w + vecQ e w * vecQ e v = (-2 * ∑ k, v k * w k) • (1 : 𝔸) := by
  have h10 := he.anti 1 0 (by decide)
  have h20 := he.anti 2 0 (by decide)
  have h21 := he.anti 2 1 (by decide)
  have s0 := he.sq 0
  have s1 := he.sq 1
  have s2 := he.sq 2
  simp only [vecQ, Fin.sum_univ_three, add_mul, mul_add, smul_mul_smul_comm, s0, s1, s2,
    h10, h20, h21, smul_neg, add_smul, mul_smul, neg_smul]
  module

/-- `v̂² = -|v|²`. -/
theorem vecQ_sq (he : IsCliffordTriple e) (v : Fin 3 → ℝ) :
    vecQ e v * vecQ e v = (-∑ k, v k ^ 2) • (1 : 𝔸) := by
  have h := vecQ_anticomm he v v
  have h2 : (2 : ℝ) • (vecQ e v * vecQ e v) = (2 : ℝ) • ((-∑ k, v k ^ 2) • (1 : 𝔸)) := by
    rw [two_smul, h, smul_smul]
    congr 1
    simp only [pow_two]
    ring
  exact smul_right_injective 𝔸 (two_ne_zero) h2

/-- The zeroth-order term `W(X) = -Σ_j e_j X (∂_j a) - X a²` of `(D+Q)(D-Q)`. -/
def weyl (e : Fin 3 → 𝔸) (da : Fin 3 → 𝔸) (a X : 𝔸) : 𝔸 :=
  -(∑ j, e j * X * da j) - X * a * a

/-- On the scalar block, `W(1) = (|b|² + Σ_j H_jj) · 1` when `a = b̂` and `∂_j a = Σ_k H_jk e_k`
with `H` symmetric (`H = Hess φ`, `b = ∇φ`): this is `|∇φ|² + Δφ = Δe^φ / e^φ`. -/
theorem weyl_one (he : IsCliffordTriple e) (b : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j, H i j = H j i) :
    weyl e (fun j ↦ vecQ e (H j)) (vecQ e b) 1 =
      ((∑ k, b k ^ 2) + ∑ j, H j j) • (1 : 𝔸) := by
  have h10 := he.anti 1 0 (by decide)
  have h20 := he.anti 2 0 (by decide)
  have h21 := he.anti 2 1 (by decide)
  have s0 := he.sq 0
  have s1 := he.sq 1
  have s2 := he.sq 2
  have hsq := vecQ_sq he b
  simp only [weyl, one_mul, mul_assoc, hsq] at *
  simp only [vecQ, Fin.sum_univ_three, mul_add, mul_smul_comm, s0, s1, s2, h10, h20, h21,
    hH 1 0, hH 2 0, hH 2 1, smul_neg] at *
  module

/-- On the unit `e_m`, for a DIAGONAL Hessian, `W(e_m) = (|b|² - Σ_j H_jj + 2 H_mm) e_m`:
the potential depends on the block `m`. -/
theorem weyl_unit_diag (he : IsCliffordTriple e) (b : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j, i ≠ j → H i j = 0) (m : Fin 3) :
    weyl e (fun j ↦ vecQ e (H j)) (vecQ e b) (e m) =
      ((∑ k, b k ^ 2) - (∑ j, H j j) + 2 * H m m) • e m := by
  have h10 := he.anti 1 0 (by decide)
  have h20 := he.anti 2 0 (by decide)
  have h21 := he.anti 2 1 (by decide)
  have s0 := he.sq 0
  have s1 := he.sq 1
  have s2 := he.sq 2
  have hsq := vecQ_sq he b
  have e01 : e 0 * e 1 = -(e 1 * e 0) := he.anti 0 1 (by decide)
  have z01 := hH 0 1 (by decide)
  have z02 := hH 0 2 (by decide)
  have z10 := hH 1 0 (by decide)
  have z12 := hH 1 2 (by decide)
  have z20 := hH 2 0 (by decide)
  have z21 := hH 2 1 (by decide)
  simp only [weyl, mul_assoc, hsq]
  fin_cases m <;>
  simp only [vecQ, Fin.sum_univ_three, mul_add, mul_smul_comm, ← mul_assoc, s0, s1, s2, h10,
    h20, h21, z01, z02, z10, z12, z20, z21, zero_smul, add_zero, zero_add, neg_mul, mul_neg,
    neg_neg, one_mul, mul_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  simp only [mul_assoc, s1, s2, mul_neg, mul_one, neg_neg, smul_neg] <;>
  module

end Clifford


/-! ## Section 3: the factorization `(D + Q)(D - Q) = -Δ + W` -/

section Factorization

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {e : Fin 3 → 𝔸}

theorem differentiable_pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : R3 → V}
    (hF : ContDiff ℝ 2 F) (j : Fin 3) : Differentiable ℝ (pd j F) :=
  (contDiff_pd hF j).differentiable one_ne_zero

theorem differentiable_dirac {F : R3 → 𝔸} (hF : ContDiff ℝ 2 F) :
    Differentiable ℝ (dirac e F) := by
  intro x
  have : dirac e F = fun y ↦ ∑ j, e j * pd j F y := rfl
  rw [this]
  exact DifferentiableAt.fun_sum fun j _ ↦ ((differentiable_pd hF j) x).const_mul (e j)

theorem dirac_add {F G : R3 → 𝔸} {x : R3} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    dirac e (fun y ↦ F y + G y) x = dirac e F x + dirac e G x := by
  simp only [dirac, pd_add _ hF hG, mul_add, Finset.sum_add_distrib]

theorem dirac_sub {F G : R3 → 𝔸} {x : R3} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    dirac e (fun y ↦ F y - G y) x = dirac e F x - dirac e G x := by
  simp only [dirac, pd_sub _ hF hG, mul_sub, Finset.sum_sub_distrib]

theorem dirac_const_mul {F : R3 → 𝔸} {x : R3} (c : 𝔸) (hF : DifferentiableAt ℝ F x) :
    dirac e (fun y ↦ c * F y) x = ∑ j, e j * c * pd j F x := by
  simp only [dirac, pd_const_mul c _ hF, mul_assoc]

/-- Product rule for `D` with a right factor: `D(F a) = (DF) a + Σ_j e_j F ∂_j a`. -/
theorem dirac_mul {F a : R3 → 𝔸} {x : R3} (hF : DifferentiableAt ℝ F x)
    (ha : DifferentiableAt ℝ a x) :
    dirac e (fun y ↦ F y * a y) x = dirac e F x * a x + ∑ j, e j * F x * pd j a x := by
  simp only [dirac, pd_mul _ hF ha, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

/-- `D² = -Δ` on `C²` functions (uses the symmetry of the Hessian). -/
theorem dirac_dirac (he : IsCliffordTriple e) {F : R3 → 𝔸} (hF : ContDiff ℝ 2 F) (x : R3) :
    dirac e (dirac e F) x = -lap F x := by
  have hpd : ∀ j, pd j (dirac e F) x = ∑ i, e i * pd j (pd i F) x := by
    intro j
    have : dirac e F = fun y ↦ ∑ i, e i * pd i F y := rfl
    rw [this, pd_sum _ _ fun i _ ↦ ((differentiable_pd hF i) x).const_mul (e i)]
    exact Finset.sum_congr rfl fun i _ ↦ pd_const_mul _ _ ((differentiable_pd hF i) x)
  simp only [dirac.eq_1 e (dirac e F), hpd]
  exact clifford_double_sum he (fun j i ↦ pd j (pd i F) x) fun i j ↦ (pd_pd_comm hF i j x).symm

/-- **The factorization, corrected.** For `C²` `F` and `C¹` `a`,
`(D + Q)(D - Q) F = -Δ F + W(F)` with `W(X) = -Σ_j e_j X (∂_j a) - X a²`.
The zeroth-order term contains `∂_j a`, i.e. SECOND derivatives of `log γ` when
`a = ½ ∇ log γ`, and it acts by a two-sided product `X ↦ e_j X ∂_j a`, not by a scalar. -/
theorem dplus_dminus (he : IsCliffordTriple e) {F a : R3 → 𝔸} (hF : ContDiff ℝ 2 F)
    (ha : ContDiff ℝ 1 a) (x : R3) :
    dplus e a (dminus e a F) x = -lap F x + weyl e (fun j ↦ pd j a x) (a x) (F x) := by
  have hdF : DifferentiableAt ℝ (dirac e F) x := (differentiable_dirac hF) x
  have hF1 : DifferentiableAt ℝ F x := (hF.differentiable (by norm_num)) x
  have ha1 : DifferentiableAt ℝ a x := (ha.differentiable one_ne_zero) x
  have hm : dminus e a F = fun y ↦ dirac e F y - F y * a y := rfl
  have hFa : DifferentiableAt ℝ (fun y ↦ F y * a y) x := hF1.mul ha1
  rw [dplus, hm]
  beta_reduce
  rw [dirac_sub hdF hFa, dirac_mul hF1 ha1, dirac_dirac he hF]
  simp only [weyl, sub_mul, mul_assoc]
  abel

/-- The other order: `(D - Q)(D + Q) F = -Δ F + Σ_j e_j F ∂_j a - F a²`. -/
theorem dminus_dplus (he : IsCliffordTriple e) {F a : R3 → 𝔸} (hF : ContDiff ℝ 2 F)
    (ha : ContDiff ℝ 1 a) (x : R3) :
    dminus e a (dplus e a F) x =
      -lap F x + (∑ j, e j * F x * pd j a x) - F x * a x * a x := by
  have hdF : DifferentiableAt ℝ (dirac e F) x := (differentiable_dirac hF) x
  have hF1 : DifferentiableAt ℝ F x := (hF.differentiable (by norm_num)) x
  have ha1 : DifferentiableAt ℝ a x := (ha.differentiable one_ne_zero) x
  have hm : dplus e a F = fun y ↦ dirac e F y + F y * a y := rfl
  have hFa : DifferentiableAt ℝ (fun y ↦ F y * a y) x := hF1.mul ha1
  rw [dminus, hm]
  beta_reduce
  rw [dirac_add hdF hFa, dirac_mul hF1 ha1, dirac_dirac he hF]
  simp only [add_mul, mul_assoc]
  abel

end Factorization

/-! ## Section 4: the brief's form `(D + Q)(D - Q) = (-Δ + q) I₄` is false -/

section Counterexample

/-- The quaternion units `i, j, k` in `ℍ = ℝ⁴`. -/
def qUnits : Fin 3 → ℍ[ℝ] := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

theorem qUnits_clifford : IsCliffordTriple qUnits := by
  constructor
  · intro j
    fin_cases j <;> ext <;> simp [qUnits]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (ext <;> simp [qUnits])

/-- `a(x) = x₀ i`, which is `∇ log s` for `s = exp(x₀²/2)`, i.e. `½ ∇ log γ` for
`γ = exp(x₀²)` (see `aCond_expSq`). -/
def aEx (x : R3) : ℍ[ℝ] := x 0 • qUnits 0

theorem pd_coord (k j : Fin 3) (x : R3) :
    pd j (fun y : R3 ↦ y k) x = if j = k then 1 else 0 := by
  have h : fderiv ℝ (fun y : R3 ↦ y k) x = (EuclideanSpace.proj k : R3 →L[ℝ] ℝ) :=
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).fderiv
  rw [pd, h]
  simp [bv, PiLp.single_apply, eq_comm]

theorem pd_aEx (j : Fin 3) (x : R3) : pd j aEx x = if j = 0 then qUnits 0 else 0 := by
  have : aEx = fun y : R3 ↦ y 0 • qUnits 0 := rfl
  have hd : DifferentiableAt ℝ (fun y : R3 ↦ y 0) x :=
    (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ).differentiableAt
  rw [this, pd_smul_const _ _ hd, pd_coord]
  split_ifs <;> simp

theorem contDiff_aEx : ContDiff ℝ 1 aEx := by
  have : aEx = fun y : R3 ↦ y 0 • qUnits 0 := rfl
  rw [this]
  exact (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ).contDiff.smul contDiff_const

theorem lap_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) (x : R3) :
    lap (fun _ : R3 ↦ c) x = 0 := by
  have h : ∀ j, pd j (fun _ : R3 ↦ c) = fun _ ↦ 0 := fun j ↦ funext fun y ↦ pd_const c j y
  simp [lap, h, pd_const]

/-- **Refutation of the brief's identity.** For `γ = exp(x₀²)` (`a = aEx`), there is no scalar
`q` with `(D + Q)(D - Q) F (0) = -ΔF(0) + q F(0)` for all `C²` `F : ℝ³ → ℍ`: the scalar block
sees `q = 1` and the `j`-block sees `q = -1`. -/
theorem not_scalar_potential :
    ¬ ∃ q : ℝ, ∀ F : R3 → ℍ[ℝ], ContDiff ℝ 2 F →
      dplus qUnits aEx (dminus qUnits aEx F) 0 = -lap F 0 + q • F 0 := by
  rintro ⟨q, hq⟩
  have h1 := hq (fun _ ↦ 1) contDiff_const
  have h2 := hq (fun _ ↦ qUnits 1) contDiff_const
  rw [dplus_dminus qUnits_clifford contDiff_const contDiff_aEx, lap_const] at h1 h2
  have ha0 : aEx 0 = 0 := by simp [aEx]
  simp only [neg_zero, weyl, mul_one, pd_aEx, Fin.isValue, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ha0, sub_zero, zero_add] at h1 h2
  have r1 := congrArg QuaternionAlgebra.re h1
  have r2 := congrArg QuaternionAlgebra.imJ h2
  simp [qUnits] at r1 r2
  linarith

end Counterexample

/-! ## Section 5: the first-order system is the conductivity equation (strong form) -/

section Conductivity

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {e : Fin 3 → 𝔸}

/-- `Φ = s v̂` with `v = ∇u`: for `s = γ^{1/2}` this is `γ^{1/2} ∇u` as a pure element. -/
def phiCond (e : Fin 3 → 𝔸) (s u : R3 → ℝ) (y : R3) : 𝔸 :=
  s y • vecQ e (fun k ↦ pd k u y)

/-- The potential `a = (∇s / s)^ = (½ ∇ log γ)^` for `γ = s²`: FIRST derivatives of `s` only. -/
def aCond (e : Fin 3 → 𝔸) (s : R3 → ℝ) (y : R3) : 𝔸 :=
  vecQ e (fun k ↦ pd k s y / s y)

theorem pd_vecQ {g : R3 → Fin 3 → ℝ} {x : R3} (j : Fin 3)
    (hg : ∀ k, DifferentiableAt ℝ (fun y ↦ g y k) x) :
    pd j (fun y ↦ vecQ e (g y)) x = vecQ e (fun k ↦ pd j (fun y ↦ g y k) x) := by
  simp only [vecQ]
  rw [pd_sum _ _ fun k _ ↦ (hg k).smul_const (e k)]
  exact Finset.sum_congr rfl fun k _ ↦ pd_smul_const _ _ (hg k)

theorem sum_e_mul_smul (c : Fin 3 → ℝ) (V : 𝔸) :
    ∑ j, e j * (c j • V) = vecQ e c * V := by
  simp only [vecQ, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem sum_e_vecQ (he : IsCliffordTriple e) (H : Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j, H i j = H j i) : ∑ j, e j * vecQ e (H j) = (-∑ j, H j j) • (1 : 𝔸) := by
  have h10 := he.anti 1 0 (by decide)
  have h20 := he.anti 2 0 (by decide)
  have h21 := he.anti 2 1 (by decide)
  have s0 := he.sq 0
  have s1 := he.sq 1
  have s2 := he.sq 2
  simp only [vecQ, Fin.sum_univ_three, mul_add, mul_smul_comm, s0, s1, s2, h10, h20, h21,
    hH 1 0, hH 2 0, hH 2 1, smul_neg]
  module

/-- **Strong equivalence.** For `C²` `u`, `C¹` `s` with `s(x) ≠ 0`, `γ = s²`:
`(D + Q) Φ = D Φ + Φ a = -s⁻¹ div(γ ∇u) · 1`. The vector part vanishes identically, and the
scalar part is the conductivity operator; only `∇s` enters `a`, and `Δγ` never appears. -/
theorem dplus_phiCond (he : IsCliffordTriple e) {s u : R3 → ℝ} (hs : ContDiff ℝ 1 s)
    (hu : ContDiff ℝ 2 u) {x : R3} (hx : s x ≠ 0) :
    dplus e (aCond e s) (phiCond e s u) x =
      (-(s x)⁻¹ * ∑ j, pd j (fun y ↦ s y ^ 2 * pd j u y) x) • (1 : 𝔸) := by
  have hs1 : ∀ y, DifferentiableAt ℝ s y := fun y ↦ (hs.differentiable one_ne_zero) y
  have hpu : ∀ k, Differentiable ℝ (pd k u) := differentiable_pd hu
  have hV : DifferentiableAt ℝ (fun y ↦ vecQ e (fun k ↦ pd k u y)) x := by
    simp only [vecQ]
    exact DifferentiableAt.fun_sum fun k _ ↦ ((hpu k) x).smul_const (e k)
  -- derivative of Φ
  have hpdΦ : ∀ j, pd j (phiCond e s u) x =
      pd j s x • vecQ e (fun k ↦ pd k u x) + s x • vecQ e (fun k ↦ pd j (pd k u) x) := by
    intro j
    have : phiCond e s u = fun y ↦ s y • vecQ e (fun k ↦ pd k u y) := rfl
    rw [this]
    change fderiv ℝ (fun y ↦ s y • vecQ e (fun k ↦ pd k u y)) x (bv j) = _
    rw [fderiv_fun_smul (hs1 x) hV]
    change s x • fderiv ℝ (fun y ↦ vecQ e (fun k ↦ pd k u y)) x (bv j) +
      fderiv ℝ s x (bv j) • vecQ e (fun k ↦ pd k u x) = _
    have h := pd_vecQ (e := e) (g := fun y k ↦ pd k u y) (x := x) j fun k ↦ (hpu k) x
    rw [show fderiv ℝ (fun y ↦ vecQ e (fun k ↦ pd k u y)) x (bv j) =
      pd j (fun y ↦ vecQ e (fun k ↦ pd k u y)) x from rfl, h, add_comm]
    rfl
  have hD : dirac e (phiCond e s u) x =
      vecQ e (fun k ↦ pd k s x) * vecQ e (fun k ↦ pd k u x) +
        s x • ((-∑ j, pd j (pd j u) x) • (1 : 𝔸)) := by
    simp only [dirac, hpdΦ, mul_add, Finset.sum_add_distrib, sum_e_mul_smul]
    simp only [mul_smul_comm]
    rw [← Finset.smul_sum, sum_e_vecQ he (fun j k ↦ pd j (pd k u) x)
      fun i j ↦ (pd_pd_comm hu i j x).symm]
  have hA : phiCond e s u x * aCond e s x =
      vecQ e (fun k ↦ pd k u x) * vecQ e (fun k ↦ pd k s x) := by
    simp only [phiCond, aCond, smul_mul_assoc, ← mul_smul_comm]
    congr 1
    simp only [vecQ, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_cancel₀ _ hx]
  -- derivative of s² ∂_j u
  have hR : ∀ j, pd j (fun y ↦ s y ^ 2 * pd j u y) x =
      (2 * s x * pd j s x) * pd j u x + s x ^ 2 * pd j (pd j u) x := by
    intro j
    have hsq : (fun y ↦ s y ^ 2 * pd j u y) = fun y ↦ (s y * s y) * pd j u y := by
      funext y; ring
    have hss : DifferentiableAt ℝ (fun y ↦ s y * s y) x := (hs1 x).mul (hs1 x)
    rw [hsq, pd_mul _ hss ((hpu j) x), pd_mul _ (hs1 x) (hs1 x)]
    ring
  rw [dplus, hD, hA, add_right_comm, vecQ_anticomm he, smul_smul, ← add_smul]
  congr 1
  simp only [hR, Fin.sum_univ_three]
  field_simp
  ring

/-- Corollary: `(D + Q) Φ = 0` at `x` iff `div(γ ∇u)(x) = 0`. -/
theorem dplus_phiCond_eq_zero_iff [Nontrivial 𝔸] (he : IsCliffordTriple e) {s u : R3 → ℝ}
    (hs : ContDiff ℝ 1 s) (hu : ContDiff ℝ 2 u) {x : R3} (hx : s x ≠ 0) :
    dplus e (aCond e s) (phiCond e s u) x = 0 ↔
      ∑ j, pd j (fun y ↦ s y ^ 2 * pd j u y) x = 0 := by
  rw [dplus_phiCond he hs hu hx, Algebra.smul_def, mul_one,
    map_eq_zero_iff _ (algebraMap ℝ 𝔸).injective]
  constructor
  · intro h
    have := mul_eq_zero.1 h
    rcases this with h | h
    · exact absurd (neg_eq_zero.1 h) (inv_ne_zero hx)
    · exact h
  · intro h; rw [h, mul_zero]

/-- For `s = exp(x₀²/2)` (`γ = exp(x₀²)`), `aCond = aEx`: the counterexample of Section 4 is the
Dirac potential of a genuine smooth positive conductivity. -/
theorem aCond_expSq (x : R3) :
    aCond qUnits (fun y : R3 ↦ Real.exp (y 0 ^ 2 / 2)) x = aEx x := by
  have hpd : ∀ k, pd k (fun y : R3 ↦ Real.exp (y 0 ^ 2 / 2)) x =
      Real.exp (x 0 ^ 2 / 2) * (if k = 0 then x 0 else 0) := by
    intro k
    have hd : HasFDerivAt (fun y : R3 ↦ y 0 ^ 2 / 2)
        ((x 0) • (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ)) x := by
      have h0 : HasFDerivAt (fun y : R3 ↦ y 0) (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ).hasFDerivAt
      convert HasFDerivAt.mul_const (HasFDerivAt.pow h0 2) (2⁻¹ : ℝ) using 1
      · funext y; ring
      · ext v
        simp
        ring
    rw [pd, (HasFDerivAt.exp hd).fderiv]
    simp [bv, PiLp.single_apply, eq_comm]
  simp only [aCond, hpd, aEx, vecQ, Fin.sum_univ_three]
  field_simp
  simp

end Conductivity

/-! ## Section 6: weak `H¹` form -/

section Weak

open MeasureTheory

/-- `C¹` compactly supported test functions. -/
def IsTestC1 (ψ : R3 → ℝ) : Prop := ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ

/-- The weak conductivity form `∫ γ ∇u · ∇χ`, with `γ = s²` and `g` the (weak) gradient of `u`. -/
def weakCond (s : R3 → ℝ) (g : R3 → Fin 3 → ℝ) (χ : R3 → ℝ) : ℝ :=
  ∫ x, s x ^ 2 * ∑ j, g x j * pd j χ x

/-- The weak scalar part of `(D + Q) Φ = 0`, `Φ = s g`, `a = ∇s / s`:
`∫ Φ · ∇ψ - ψ Φ · a` (the scalar part of `DΦ + Φa` is `-div Φ - Φ · a`). -/
def weakDirac (s : R3 → ℝ) (g : R3 → Fin 3 → ℝ) (ψ : R3 → ℝ) : ℝ :=
  ∫ x, ∑ j, (s x * g x j) * (pd j ψ x - ψ x * (pd j s x / s x))

/-- Pointwise identity behind the weak equivalence: testing the Dirac form with `ψ = s χ` gives
the conductivity form tested with `χ`. Only `∇s` appears. -/
theorem weakDirac_mul_eq (s : R3 → ℝ) (g : R3 → Fin 3 → ℝ) {χ : R3 → ℝ}
    (hs : Differentiable ℝ s) (hpos : ∀ x, s x ≠ 0) (hχ : Differentiable ℝ χ) :
    weakDirac s g (fun x ↦ s x * χ x) = weakCond s g χ := by
  unfold weakDirac weakCond
  congr 1
  funext x
  simp only [pd_mul _ (hs x) (hχ x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hpos x]
  ring

/-- **Weak equivalence.** For `C¹` `s > 0` and ANY gradient field `g` (no regularity), `u`
solves `div(s² ∇u) = 0` weakly against `C¹_c` tests iff `Φ = s g` solves the scalar part of
`(D + Q) Φ = 0` weakly against `C¹_c` tests. -/
theorem weakCond_iff_weakDirac (s : R3 → ℝ) (g : R3 → Fin 3 → ℝ) (hs : ContDiff ℝ 1 s)
    (hpos : ∀ x, 0 < s x) :
    (∀ χ, IsTestC1 χ → weakCond s g χ = 0) ↔ (∀ ψ, IsTestC1 ψ → weakDirac s g ψ = 0) := by
  have hs1 : Differentiable ℝ s := hs.differentiable one_ne_zero
  have hne : ∀ x, s x ≠ 0 := fun x ↦ (hpos x).ne'
  constructor
  · intro h ψ hψ
    have hχ : IsTestC1 (fun x ↦ ψ x / s x) := by
      refine ⟨hψ.1.div hs hne, hψ.2.mono ?_⟩
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      intro h0; exact hx (by rw [h0, zero_div])
    have heq : (fun x ↦ s x * (ψ x / s x)) = ψ := by
      funext x; field_simp [hne x]
    rw [← heq, weakDirac_mul_eq s g hs1 hne (hχ.1.differentiable one_ne_zero)]
    exact h _ hχ
  · intro h χ hχ
    rw [← weakDirac_mul_eq s g hs1 hne (hχ.1.differentiable one_ne_zero)]
    exact h _ ⟨hs.mul hχ.1, hχ.2.mul_left⟩

end Weak

/-! ## Section 7: the CGO ansatz `U = e^{x·ζ} (A + R)` -/

section CGO

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {e : Fin 3 → 𝔸}

/-- `ζ̂ = Σ_j ζ_j e_j` for `ζ ∈ ℂ³` (AH81's `habZeta τ F` is such a `ζ`). -/
def zetaHat (e : Fin 3 → 𝔸) (ζ : Fin 3 → ℂ) : 𝔸 := ∑ j, ζ j • e j

theorem zetaHat_anticomm (he : IsCliffordTriple e) (ζ : Fin 3 → ℂ) (j : Fin 3) :
    e j * zetaHat e ζ + zetaHat e ζ * e j = (-2 * ζ j) • (1 : 𝔸) := by
  have h10 := he.anti 1 0 (by decide)
  have h20 := he.anti 2 0 (by decide)
  have h21 := he.anti 2 1 (by decide)
  have s0 := he.sq 0
  have s1 := he.sq 1
  have s2 := he.sq 2
  fin_cases j <;>
  simp only [zetaHat, Fin.sum_univ_three, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, s0,
    s1, s2, h10, h20, h21, smul_neg, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  module

/-- `ζ̂² = -(ζ · ζ)`; in particular `ζ̂² = 0` when `ζ · ζ = 0`. -/
theorem zetaHat_sq (he : IsCliffordTriple e) (ζ : Fin 3 → ℂ) :
    zetaHat e ζ * zetaHat e ζ = (-∑ j, ζ j ^ 2) • (1 : 𝔸) := by
  have h10 := he.anti 1 0 (by decide)
  have h20 := he.anti 2 0 (by decide)
  have h21 := he.anti 2 1 (by decide)
  have s0 := he.sq 0
  have s1 := he.sq 1
  have s2 := he.sq 2
  simp only [zetaHat, Fin.sum_univ_three, mul_add, add_mul, smul_mul_smul_comm, s0, s1, s2,
    h10, h20, h21, smul_neg]
  module

/-- The real-linear phase `x ↦ x · ζ = Σ_j ζ_j x_j`. -/
def phaseCLM (ζ : Fin 3 → ℂ) : R3 →L[ℝ] ℂ :=
  (∑ j : Fin 3, ζ j • ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)) : R3 →L[ℝ] ℂ)

theorem phaseCLM_apply (ζ : Fin 3 → ℂ) (x : R3) : phaseCLM ζ x = ∑ j, ζ j * (x j : ℂ) := by
  simp [phaseCLM]

/-- `e^{x·ζ}`. -/
def ePhase (ζ : Fin 3 → ℂ) (x : R3) : ℂ := Complex.exp (phaseCLM ζ x)

theorem hasFDerivAt_ePhase (ζ : Fin 3 → ℂ) (x : R3) :
    HasFDerivAt (ePhase ζ) (ePhase ζ x • phaseCLM ζ) x :=
  HasFDerivAt.cexp (phaseCLM ζ).hasFDerivAt

theorem pd_ePhase (ζ : Fin 3 → ℂ) (j : Fin 3) (x : R3) :
    pd j (ePhase ζ) x = ζ j * ePhase ζ x := by
  rw [pd, (hasFDerivAt_ePhase ζ x).fderiv]
  change ePhase ζ x • phaseCLM ζ (bv j) = _
  rw [phaseCLM_apply, smul_eq_mul, mul_comm]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [bv]
  · intro i _ hi
    simp [bv, hi]
  · simp

/-- Conjugation: `D(e^{x·ζ} V) = e^{x·ζ} (ζ̂ V + D V)`. -/
theorem dirac_ePhase_smul {V : R3 → 𝔸} {x : R3} (ζ : Fin 3 → ℂ) (hV : DifferentiableAt ℝ V x) :
    dirac e (fun y ↦ ePhase ζ y • V y) x = ePhase ζ x • (zetaHat e ζ * V x + dirac e V x) := by
  have hE : DifferentiableAt ℝ (ePhase ζ) x := (hasFDerivAt_ePhase ζ x).differentiableAt
  have hpd : ∀ j, pd j (fun y ↦ ePhase ζ y • V y) x =
      ePhase ζ x • pd j V x + (ζ j * ePhase ζ x) • V x := by
    intro j
    rw [← pd_ePhase]
    simp only [pd]
    rw [fderiv_fun_smul hE hV]
    simp
  simp only [dirac, hpd, mul_add, Finset.sum_add_distrib, mul_smul_comm, zetaHat,
    Finset.sum_mul, smul_mul_assoc, smul_add, Finset.smul_sum, smul_smul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- **CGO ansatz.** For `U = e^{x·ζ}(A + R)` with constant `A`,
`(D + Q) U = e^{x·ζ} ((D + ζ̂ + Q) R + ζ̂ A + A a)`. -/
theorem dplus_cgo {R a : R3 → 𝔸} {x : R3} (ζ : Fin 3 → ℂ) (A : 𝔸)
    (hR : DifferentiableAt ℝ R x) :
    dplus e a (fun y ↦ ePhase ζ y • (A + R y)) x =
      ePhase ζ x • (dirac e R x + zetaHat e ζ * R x + R x * a x +
        (zetaHat e ζ * A + A * a x)) := by
  have hAR : DifferentiableAt ℝ (fun y ↦ A + R y) x := hR.const_add A
  have hD : dirac e (fun y ↦ A + R y) x = dirac e R x := by
    rw [dirac_add (differentiableAt_const A) hR]
    simp [dirac, pd_const]
  rw [dplus, dirac_ePhase_smul ζ hAR, hD, smul_mul_assoc, ← smul_add]
  congr 1
  simp only [mul_add, add_mul]
  abel

/-- The CGO ansatz solves `(D + Q) U = 0` iff `R` solves the conjugated system
`(D + ζ̂ + Q) R = -(ζ̂ A + A a)`. -/
theorem dplus_cgo_eq_zero_iff {R a : R3 → 𝔸} {x : R3} (ζ : Fin 3 → ℂ) (A : 𝔸)
    (hR : DifferentiableAt ℝ R x) :
    dplus e a (fun y ↦ ePhase ζ y • (A + R y)) x = 0 ↔
      dirac e R x + zetaHat e ζ * R x + R x * a x = -(zetaHat e ζ * A + A * a x) := by
  rw [dplus_cgo ζ A hR]
  have hE : ePhase ζ x ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro h
    have h' := congrArg (fun v ↦ (ePhase ζ x)⁻¹ • v) h
    simp only [inv_smul_smul₀ hE, smul_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'
  · intro h
    rw [h, neg_add_cancel, smul_zero]

/-- The conjugated operator squares to `-Δ_ζ`: `(D + ζ̂)² R = -(ΔR + 2 ζ·∇R)` when `ζ·ζ = 0`
(`Δ_ζ = Δ + 2ζ·∇` is AH81's `habDeltaZeta`). -/
theorem dirac_zetaHat_sq (he : IsCliffordTriple e) {ζ : Fin 3 → ℂ} (hζ : ∑ j, ζ j ^ 2 = 0)
    {R : R3 → 𝔸} (hR : ContDiff ℝ 2 R) (x : R3) :
    dirac e (fun y ↦ dirac e R y + zetaHat e ζ * R y) x +
        zetaHat e ζ * (dirac e R x + zetaHat e ζ * R x) =
      -(lap R x + ∑ j, (2 * ζ j) • pd j R x) := by
  have hR1 : DifferentiableAt ℝ R x := (hR.differentiable (by norm_num)) x
  rw [dirac_add ((differentiable_dirac hR) x) (hR1.const_mul _), dirac_dirac he hR,
    dirac_const_mul _ hR1, mul_add, ← mul_assoc, zetaHat_sq he, hζ, neg_zero, zero_smul,
    zero_mul, add_zero]
  have key : ∑ j, e j * zetaHat e ζ * pd j R x + zetaHat e ζ * dirac e R x =
      ∑ j, (-2 * ζ j) • pd j R x := by
    simp only [dirac, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← add_mul,
      zetaHat_anticomm he, smul_mul_assoc, one_mul]
  rw [add_assoc, key]
  simp only [neg_mul, neg_smul, Finset.sum_neg_distrib, neg_add]

end CGO

/-! ## Section 8: a complex Clifford triple (Pauli units in `M₂(ℂ) ≅ ℍ ⊗ ℂ`) -/

section Pauli

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `i ↦ diag(i, -i)`, `j ↦ [[0,1],[-1,0]]`, `k ↦ [[0,i],[i,0]]`. -/
def pauliUnits : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0], !![0, Complex.I; Complex.I, 0]]

theorem pauliUnits_clifford : IsCliffordTriple pauliUnits := by
  constructor
  · intro j
    fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [pauliUnits, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliUnits, Matrix.mul_apply, Fin.sum_univ_two])

/-- Nonvacuity of the CGO layer: for `ζ · ζ = 0`, `ζ̂` is nilpotent in `M₂(ℂ)`. -/
theorem pauli_zetaHat_sq_eq_zero {ζ : Fin 3 → ℂ} (hζ : ∑ j, ζ j ^ 2 = 0) :
    zetaHat pauliUnits ζ * zetaHat pauliUnits ζ = 0 := by
  rw [zetaHat_sq pauliUnits_clifford, hζ, neg_zero, zero_smul]

/-- `ζ = (1, i, 0)` has `ζ · ζ = 0` and `ζ̂ ≠ 0`. -/
theorem pauli_zetaHat_ne_zero :
    zetaHat pauliUnits ![1, Complex.I, 0] ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [zetaHat, pauliUnits, Fin.sum_univ_three] at this

end Pauli

end MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D
