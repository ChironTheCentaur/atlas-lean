/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# 3D Limiting Carleman Weights: the CTA direction and the Cotton–York Obstruction (AH83)

Coordinate (differential-algebra) formalization of the objects in the limiting Carleman weight
(LCW) problem for a 3D Riemannian metric, following

* [DKSU] Dos Santos Ferreira, Kenig, Salo, Uhlmann, *Limiting Carleman weights and anisotropic
  inverse problems*, Invent. Math. 178 (2009), Def. 1.1 and Thm 1.2;
* [AFGR] Angulo-Ardoy, Faraco, Guijarro, Ruiz, *Obstructions to the existence of limiting
  Carleman weights*, Anal. PDE 9 (2016) 575–596 (arXiv:1411.4887), eq. (9), Thm 1.6, Cor 1.7,
  Thm 5.3;
* [AFG] Angulo-Ardoy, Faraco, Guijarro, *Sufficient conditions for the existence of limiting
  Carleman weights*, arXiv:1603.04201, Thm 1.6.

## Setting

A metric is a `Metric3 R`: a commutative `ℝ`-algebra `R` ("functions"), three derivations
`d i : Derivation ℝ R R` ("`∂/∂xᵢ`"), and matrices `g`, `ginv` with `g * ginv = 1`.  The model
instance is `R3 = MvPolynomial (Fin 3) ℝ` (polynomial functions on `ℝ³`) with `d i = pderiv i`;
its `ℝ`-algebra maps to `ℝ` are exactly the point evaluations.

To stay inside `R` (no division) every tensor is stored with an integer scale factor, recorded in
its name: `chr2 = 2Γ`, `ric4 = 4·Ric`, `scal4 = 4·scal`, `sch16 = 16·S` with
`S = Ric - (scal/4) g` the 3D Schouten tensor, `cotton32 = 32·C` with
`C_ijk = (∇_i S)_jk - (∇_j S)_ik` ([AFGR] eq. (9)), and
`cy64 = 64·√(det g)·CY` with `CY_ij = ½ C_kli g_jm ε^{klm}/√(det g)` ([AFGR] eq. (9)).
Positive scale factors do not change whether a tensor or its determinant vanishes.

`IsLCW M f` is [DKSU] Def. 1.1 verbatim in real-symbol form: with `p_φ = a + i b`,
`a = |ξ|² - |dφ|²`, `b = 2⟨ξ, dφ⟩`, one has `{p̄_φ, p_φ} = 2i{a, b}`, so the LCW condition
"`{p̄_φ, p_φ} = 0` on `p_φ = 0`" is "`{a, b} = 0` where `a = b = 0`", at every point
(every `ℝ`-algebra map `R → ℝ`) and every real covector `ξ`, together with `dφ ≠ 0`.

## Main results, and which direction each proves

* `pbracket_cta` / `isLCW_cta` (**CTA ⇒ LCW**, sufficiency): if `g⁻¹ = u · (1 ⊕ h)` with
  `∂₀ h = 0` (i.e. `g = c (e ⊕ g₀)`, `u = c⁻¹`, `g₀` independent of `x₀`), then
  `{a, b} = (-2 ∂₀u)·a + β·b` identically, so `φ = x₀` is a limiting Carleman weight.
  This is the easy half of [DKSU] Thm 1.2 for the linear weight; it is unconditional.
* `nil_cy64`, `nil_det_cy64_ne_zero`: for the Nil metric `dx² + dy² + (dz - x dy)²` our
  Cotton–York tensor equals 64× the matrix in [AFGR] §5 (an independent check of the
  conventions), and `det CY = -1/4 ≠ 0` at **every** point.
* `prod_cotton_ne_zero`, `prod_det_cy64_eq_zero`, `prod_isLCW`: the product
  `g = dx₀² + g₀(x₁)` with `g₀ = [[1+x₁², x₁³+2x₁],[x₁³+2x₁, x₁⁴+3x₁²+1]]` (det 1) has
  nonzero Cotton tensor (so it is **not conformally flat**), `det CY ≡ 0`, and **does admit the
  LCW `x₀`**.  So `C ≠ 0` alone does NOT obstruct an LCW in 3D; the sharp pointwise obstruction
  is `det CY ≠ 0` ([AFGR] Thm 1.6 / Cor 1.7).
* `nil_not_isLCW_of_necessity` (**Nil has no LCW, CONDITIONAL**): the necessity direction
  "LCW ⇒ `det CY = 0` everywhere" ([AFGR] Thm 1.6, via [DKSU] Thm 1.2) is NOT formalized here.
  It enters as the explicit hypothesis `DetCYNecessary nilM`; from it, Nil has no LCW.

## Not proved here

* Necessity "LCW ⇒ conformal parallel field ⇒ `det CY = 0`" ([DKSU] Thm 1.2 forward direction,
  [AFGR] Thm 1.6).  Needs Frobenius/de Rham splitting; open in this file.
* Sufficiency beyond CTA ([AFG] Thm 1.6(2): `det CY = 0`, `CY ≠ 0` plus an eigenflag
  distribution condition).  `det CY = 0` is NOT sufficient by itself.
* Conformal invariance of `C` in 3D, and the smooth (non-polynomial) function algebra instance.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/-- Coordinate data of a 3D metric over a differential `ℝ`-algebra `R`. -/
structure Metric3 (R : Type*) [CommRing R] [Algebra ℝ R] where
  /-- The coordinate derivations `∂/∂xᵢ`. -/
  d : Fin 3 → Derivation ℝ R R
  /-- The metric `g_ij`. -/
  g : Matrix (Fin 3) (Fin 3) R
  /-- The inverse metric `g^ij`. -/
  ginv : Matrix (Fin 3) (Fin 3) R
  mul_ginv : g * ginv = 1

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- `2 Γ^k_ij = g^{kl} (∂_i g_jl + ∂_j g_il - ∂_l g_ij)`. -/
def chr2 (M : Metric3 R) (k i j : Fin 3) : R :=
  ∑ l, M.ginv k l * (M.d i (M.g j l) + M.d j (M.g i l) - M.d l (M.g i j))

/-- `4 R_jk`, `R_jk = ∂_p Γ^p_jk - ∂_k Γ^p_jp + Γ^p_pq Γ^q_jk - Γ^p_kq Γ^q_jp`. -/
def ric4 (M : Metric3 R) (j k : Fin 3) : R :=
  2 * ∑ p, (M.d p (chr2 M p j k) - M.d k (chr2 M p j p)) +
    ∑ p, ∑ q, (chr2 M p p q * chr2 M q j k - chr2 M p k q * chr2 M q j p)

/-- `4 scal = g^{jk} (4 R_jk)`. -/
def scal4 (M : Metric3 R) : R := ∑ j, ∑ k, M.ginv j k * ric4 M j k

/-- `16 S_jk` for the 3D Schouten tensor `S = Ric - (scal/4) g`. -/
def sch16 (M : Metric3 R) (j k : Fin 3) : R := 4 * ric4 M j k - scal4 M * M.g j k

/-- `32 (∇_i S)_jk`, `(∇_i S)_jk = ∂_i S_jk - Γ^p_ij S_pk - Γ^p_ik S_jp`. -/
def covSch32 (M : Metric3 R) (i j k : Fin 3) : R :=
  2 * M.d i (sch16 M j k) - ∑ p, (chr2 M p i j * sch16 M p k + chr2 M p i k * sch16 M j p)

/-- `32 C_ijk`, Cotton tensor `C_ijk = (∇_i S)_jk - (∇_j S)_ik` ([AFGR] eq. (9)). -/
def cotton32 (M : Metric3 R) (i j k : Fin 3) : R := covSch32 M i j k - covSch32 M j i k

/-- The Levi-Civita symbol `ε^{klm}`, `ε^{012} = 1`. -/
def levi (k l m : Fin 3) : ℤ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] k l m

/-- `64 √(det g) CY_ij = ε^{klm} (32 C_kli) g_jm`, the densitized Cotton–York tensor
(`CY_ij = ½ C_kli g_jm ε^{klm} / √(det g)`). -/
def cy64 (M : Metric3 R) (i j : Fin 3) : R :=
  ∑ k, ∑ l, ∑ m, (levi k l m : R) * cotton32 M k l i * M.g j m

/-! ### The LCW condition ([DKSU] Def. 1.1) -/

/-- A real covector as constants of `R`. -/
def cst (ξ : Fin 3 → ℝ) (i : Fin 3) : R := algebraMap ℝ R (ξ i)

/-- `a = |ξ|²_g - |dφ|²_g` (real part of `p_φ`). -/
def symA (M : Metric3 R) (f : R) (ξ : Fin 3 → ℝ) : R :=
  ∑ i, ∑ j, M.ginv i j * (cst ξ i * cst ξ j - M.d i f * M.d j f)

/-- `b = 2 ⟨ξ, dφ⟩_g` (imaginary part of `p_φ`). -/
def symB (M : Metric3 R) (f : R) (ξ : Fin 3 → ℝ) : R :=
  2 * ∑ i, ∑ j, M.ginv i j * cst ξ i * M.d j f

/-- `∂a/∂ξ_k`. -/
def dξA (M : Metric3 R) (ξ : Fin 3 → ℝ) (k : Fin 3) : R :=
  ∑ j, (M.ginv k j + M.ginv j k) * cst ξ j

/-- `∂a/∂x_k`. -/
def dxA (M : Metric3 R) (f : R) (ξ : Fin 3 → ℝ) (k : Fin 3) : R :=
  ∑ i, ∑ j, M.d k (M.ginv i j) * cst ξ i * cst ξ j -
    M.d k (∑ i, ∑ j, M.ginv i j * M.d i f * M.d j f)

/-- `∂b/∂ξ_k`. -/
def dξB (M : Metric3 R) (f : R) (k : Fin 3) : R := 2 * ∑ j, M.ginv k j * M.d j f

/-- `∂b/∂x_k`. -/
def dxB (M : Metric3 R) (f : R) (ξ : Fin 3 → ℝ) (k : Fin 3) : R :=
  2 * ∑ i, cst ξ i * M.d k (∑ j, M.ginv i j * M.d j f)

/-- The Poisson bracket `{a, b} = Σ_k (∂_{ξ_k} a ∂_{x_k} b - ∂_{x_k} a ∂_{ξ_k} b)`. -/
def pbracket (M : Metric3 R) (f : R) (ξ : Fin 3 → ℝ) : R :=
  ∑ k, (dξA M ξ k * dxB M f ξ k - dxA M f ξ k * dξB M f k)

/-- [DKSU] Def. 1.1: `f` is a limiting Carleman weight: `df ≠ 0` at every point, and
`{p̄_f, p_f} = 2i{a, b}` vanishes wherever `p_f = a + i b` does, at every point and covector. -/
def IsLCW (M : Metric3 R) (f : R) : Prop :=
  (∀ ev : R →ₐ[ℝ] ℝ, ∃ j, ev (M.d j f) ≠ 0) ∧
  ∀ (ev : R →ₐ[ℝ] ℝ) (ξ : Fin 3 → ℝ), ev (symA M f ξ) = 0 → ev (symB M f ξ) = 0 →
    ev (pbracket M f ξ) = 0

/-- The densitized Cotton–York matrix evaluated at a point. -/
def cyAt (M : Metric3 R) (ev : R →ₐ[ℝ] ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ev (cy64 M i j)

/-- The necessity statement of [AFGR] Thm 1.6 / Cor 1.7 for `M`: an LCW forces
`det CY = 0` at every point. NOT proved in this file; used only as an explicit hypothesis. -/
def DetCYNecessary (M : Metric3 R) : Prop :=
  ∀ f, IsLCW M f → ∀ ev : R →ₐ[ℝ] ℝ, (cyAt M ev).det = 0

/-! ### CTA ⇒ LCW -/

@[simp] lemma d_cst (D : Derivation ℝ R R) (ξ : Fin 3 → ℝ) (i : Fin 3) : D (cst ξ i) = 0 :=
  D.map_algebraMap _

/-- **CTA ⇒ LCW, bracket identity.** If `g⁻¹ = u • H` with `H = 1 ⊕ h` and `∂₀ H = 0`, and
`∂f = (1, 0, 0)`, then `{a, b} = (-2 ∂₀ u) a + β b` with `β = Σ_k (Σ_j (H_kj + H_jk) ξ_j) ∂_k u`. -/
theorem pbracket_cta (M : Metric3 R) (u : R) (H : Matrix (Fin 3) (Fin 3) R)
    (hginv : ∀ i j, M.ginv i j = u * H i j) (h00 : H 0 0 = 1)
    (h01 : H 0 1 = 0) (h02 : H 0 2 = 0) (h10 : H 1 0 = 0) (h20 : H 2 0 = 0)
    (hd0 : ∀ i j, M.d 0 (H i j) = 0) (f : R)
    (hf0 : M.d 0 f = 1) (hf1 : M.d 1 f = 0) (hf2 : M.d 2 f = 0) (ξ : Fin 3 → ℝ) :
    pbracket M f ξ = (-2 * M.d 0 u) * symA M f ξ +
      (∑ k, (∑ j, (H k j + H j k) * cst ξ j) * M.d k u) * symB M f ξ := by
  simp only [pbracket, dξA, dxB, dxA, dξB, symA, symB, hginv, Fin.sum_univ_three, hf0, hf1, hf2,
    h00, h01, h02, h10, h20, mul_zero, mul_one, zero_mul, add_zero, zero_add, Derivation.leibniz,
    smul_eq_mul, map_zero, hd0, Derivation.map_one_eq_zero]
  ring

/-- **CTA ⇒ LCW.** Under the hypotheses of `pbracket_cta`, `f` (with `∂f = (1,0,0)`, e.g.
`f = x₀`) is a limiting Carleman weight. -/
theorem isLCW_cta (M : Metric3 R) (u : R) (H : Matrix (Fin 3) (Fin 3) R)
    (hginv : ∀ i j, M.ginv i j = u * H i j) (h00 : H 0 0 = 1)
    (h01 : H 0 1 = 0) (h02 : H 0 2 = 0) (h10 : H 1 0 = 0) (h20 : H 2 0 = 0)
    (hd0 : ∀ i j, M.d 0 (H i j) = 0) (f : R)
    (hf0 : M.d 0 f = 1) (hf1 : M.d 1 f = 0) (hf2 : M.d 2 f = 0) : IsLCW M f := by
  refine ⟨fun ev => ⟨0, by simp [hf0]⟩, fun ev ξ ha hb => ?_⟩
  rw [pbracket_cta M u H hginv h00 h01 h02 h10 h20 hd0 f hf0 hf1 hf2 ξ]
  simp only [map_add, map_mul, ha, hb, mul_zero, add_zero]

/-! ### Polynomial witnesses on `ℝ³` -/

/-- Polynomial functions on `ℝ³`. -/
abbrev R3 := MvPolynomial (Fin 3) ℝ

@[simp] lemma pderiv_ofNat (i : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n) : R3) = 0 := by
  simpa using (pderiv i).map_natCast (OfNat.ofNat n : ℕ)


/-- The Nil metric `dx₀² + dx₁² + (dx₂ - x₀ dx₁)²` ([AFGR] §5, coordinates
`(x, y, z) = (x₀, x₁, x₂)`). -/
def nilM : Metric3 R3 where
  d := pderiv
  g := !![1, 0, 0; 0, 1 + X 0 ^ 2, -X 0; 0, -X 0, 1]
  ginv := !![1, 0, 0; 0, 1, X 0; 0, X 0, 1 + X 0 ^ 2]
  mul_ginv := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The product metric `dx₀² + g₀(x₁)`, `g₀ = [[1+x₁², x₁³+2x₁],[x₁³+2x₁, x₁⁴+3x₁²+1]]`. -/
def prodM : Metric3 R3 where
  d := pderiv
  g := !![1, 0, 0; 0, 1 + X 1 ^ 2, X 1 ^ 3 + 2 * X 1;
    0, X 1 ^ 3 + 2 * X 1, X 1 ^ 4 + 3 * X 1 ^ 2 + 1]
  ginv := !![1, 0, 0; 0, X 1 ^ 4 + 3 * X 1 ^ 2 + 1, -(X 1 ^ 3 + 2 * X 1); 0, -(X 1 ^ 3 + 2 * X 1),
    1 + X 1 ^ 2]
  mul_ginv := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `chr2` table for `nil` (generated, checked by `nil_chr2`). -/
def nilChr2 : Fin 3 → Fin 3 → Fin 3 → R3 :=
  ![![![0, 0, 0], ![0, (-(2 : R3) * X 0), ((1 : R3))], ![0, ((1 : R3)), 0]], ![![0, (X 0),
    (-(1 : R3))], ![(X 0), 0, 0], ![(-(1 : R3)), 0, 0]], ![![0, (X 0 ^ 2 - (1 : R3)), (-X 0)],
    ![(X 0 ^ 2 - (1 : R3)), 0, 0], ![(-X 0), 0, 0]]]
/-- `ric4` table for `nilM` (generated, checked by `nil_ric4`). -/
def nilRic4 : Fin 3 → Fin 3 → R3 :=
  ![![(-(2 : R3)), 0, 0], ![0, ((2 : R3) * X 0 ^ 2 - (2 : R3)), (-(2 : R3) * X 0)], ![0,
    (-(2 : R3) * X 0), ((2 : R3))]]
/-- `scal4` table for `nilM` (generated, checked by `nil_scal4`). -/
def nilScal4 : R3 := (-(2 : R3))
/-- `sch16` table for `nilM` (generated, checked by `nil_sch16`). -/
def nilSch16 : Fin 3 → Fin 3 → R3 :=
  ![![(-(6 : R3)), 0, 0], ![0, ((10 : R3) * X 0 ^ 2 - (6 : R3)), (-(10 : R3) * X 0)], ![0,
    (-(10 : R3) * X 0), ((10 : R3))]]
/-- `cotton32` table for `nilM` (generated, checked by `nil_cotton32`). -/
def nilCotton32 : Fin 3 → Fin 3 → Fin 3 → R3 :=
  ![![![0, 0, 0], ![0, ((48 : R3) * X 0), (-(32 : R3))], ![0, (-(16 : R3)), 0]], ![![0,
    (-(48 : R3) * X 0), ((32 : R3))], ![0, 0, 0], ![((16 : R3)), 0, 0]], ![![0, ((16 : R3)), 0],
    ![(-(16 : R3)), 0, 0], ![0, 0, 0]]]
/-- `cy64` table for `nilM` (generated, checked by `nil_cy64`). -/
def nilCY64 : Fin 3 → Fin 3 → R3 :=
  ![![((32 : R3)), 0, 0], ![0, (-(64 : R3) * X 0 ^ 2 + (32 : R3)), ((64 : R3) * X 0)], ![0,
    ((64 : R3) * X 0), (-(64 : R3))]]
/-- `chr2` table for `prod` (generated, checked by `prod_chr2`). -/
def prodChr2 : Fin 3 → Fin 3 → Fin 3 → R3 :=
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, (-(4 : R3) * X 1 ^ 5
    - (10 : R3) * X 1 ^ 3 - (6 : R3) * X 1), (-(4 : R3) * X 1 ^ 6 - (14 : R3) * X 1 ^ 4
    - (12 : R3) * X 1 ^ 2)], ![0, (-(4 : R3) * X 1 ^ 6 - (14 : R3) * X 1 ^ 4
    - (12 : R3) * X 1 ^ 2), (-(4 : R3) * X 1 ^ 7 - (18 : R3) * X 1 ^ 5 - (22 : R3) * X 1 ^ 3
    - (6 : R3) * X 1)]], ![![0, 0, 0], ![0, ((4 : R3) * X 1 ^ 4 + (6 : R3) * X 1 ^ 2 + (4 : R3)),
    ((4 : R3) * X 1 ^ 5 + (10 : R3) * X 1 ^ 3 + (6 : R3) * X 1)], ![0, ((4 : R3) * X 1 ^ 5
    + (10 : R3) * X 1 ^ 3 + (6 : R3) * X 1), ((4 : R3) * X 1 ^ 6 + (14 : R3) * X 1 ^ 4
    + (12 : R3) * X 1 ^ 2)]]]
/-- `ric4` table for `prodM` (generated, checked by `prod_ric4`). -/
def prodRic4 : Fin 3 → Fin 3 → R3 :=
  ![![0, 0, 0], ![0, (-(24 : R3) * X 1 ^ 4 - (36 : R3) * X 1 ^ 2 - (12 : R3)), (-(24 : R3) * X 1 ^ 5
    - (60 : R3) * X 1 ^ 3 - (24 : R3) * X 1)], ![0, (-(24 : R3) * X 1 ^ 5 - (60 : R3) * X 1 ^ 3
    - (24 : R3) * X 1), (-(24 : R3) * X 1 ^ 6 - (84 : R3) * X 1 ^ 4 - (60 : R3) * X 1 ^ 2
    - (12 : R3))]]
/-- `scal4` table for `prodM` (generated, checked by `prod_scal4`). -/
def prodScal4 : R3 := (-(48 : R3) * X 1 ^ 2 - (24 : R3))
/-- `sch16` table for `prodM` (generated, checked by `prod_sch16`). -/
def prodSch16 : Fin 3 → Fin 3 → R3 :=
  ![![((48 : R3) * X 1 ^ 2 + (24 : R3)), 0, 0], ![0, (-(48 : R3) * X 1 ^ 4 - (72 : R3) * X 1 ^ 2
    - (24 : R3)), (-(48 : R3) * X 1 ^ 5 - (120 : R3) * X 1 ^ 3 - (48 : R3) * X 1)], ![0,
    (-(48 : R3) * X 1 ^ 5 - (120 : R3) * X 1 ^ 3 - (48 : R3) * X 1), (-(48 : R3) * X 1 ^ 6
    - (168 : R3) * X 1 ^ 4 - (120 : R3) * X 1 ^ 2 - (24 : R3))]]
/-- `cotton32` table for `prodM` (generated, checked by `prod_cotton32`). -/
def prodCotton32 : Fin 3 → Fin 3 → Fin 3 → R3 :=
  ![![![0, 0, 0], ![(-(192 : R3) * X 1), 0, 0], ![0, 0, 0]], ![![((192 : R3) * X 1), 0, 0], ![0, 0,
    0], ![0, (-(192 : R3) * X 1 ^ 4 - (384 : R3) * X 1 ^ 2), (-(192 : R3) * X 1 ^ 5
    - (576 : R3) * X 1 ^ 3 - (192 : R3) * X 1)]], ![![0, 0, 0], ![0, ((192 : R3) * X 1 ^ 4
    + (384 : R3) * X 1 ^ 2), ((192 : R3) * X 1 ^ 5 + (576 : R3) * X 1 ^ 3 + (192 : R3) * X 1)],
    ![0, 0, 0]]]
/-- `cy64` table for `prodM` (generated, checked by `prod_cy64`). -/
def prodCY64 : Fin 3 → Fin 3 → R3 :=
  ![![0, (-(384 : R3) * X 1 ^ 4 - (768 : R3) * X 1 ^ 2), (-(384 : R3) * X 1 ^ 5
    - (1152 : R3) * X 1 ^ 3 - (384 : R3) * X 1)], ![(-(384 : R3) * X 1 ^ 4 - (768 : R3) * X 1 ^ 2),
    0, 0], ![(-(384 : R3) * X 1 ^ 5 - (1152 : R3) * X 1 ^ 3 - (384 : R3) * X 1), 0, 0]]


/-! #### `nilM`: staged computation -/

lemma nil_chr2 : chr2 nilM = nilChr2 := by
  funext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [chr2, nilM, nilChr2, Fin.sum_univ_three, pderiv_X, Pi.single_apply] <;> ring

lemma nil_ric4 : ric4 nilM = nilRic4 := by
  funext j k
  simp only [ric4, nil_chr2]
  fin_cases j <;> fin_cases k <;>
    simp [nilM, nilChr2, nilRic4, Fin.sum_univ_three, pderiv_X, pderiv_ofNat] <;> ring

lemma nil_scal4 : scal4 nilM = nilScal4 := by
  simp only [scal4, nil_ric4]
  simp [nilM, nilRic4, nilScal4, Fin.sum_univ_three]
  ring

lemma nil_sch16 : sch16 nilM = nilSch16 := by
  funext j k
  simp only [sch16, nil_ric4, nil_scal4]
  fin_cases j <;> fin_cases k <;> simp [nilM, nilRic4, nilScal4, nilSch16] <;> ring

lemma nil_cotton32 : cotton32 nilM = nilCotton32 := by
  funext i j k
  simp only [cotton32, covSch32, nil_sch16, nil_chr2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [nilM, nilChr2, nilSch16, nilCotton32, Fin.sum_univ_three, pderiv_X, pderiv_ofNat] <;>
    ring

lemma nil_cy64 : cy64 nilM = nilCY64 := by
  funext i j
  simp only [cy64, nil_cotton32]
  fin_cases i <;> fin_cases j <;>
    simp [nilM, nilCotton32, nilCY64, levi, Fin.sum_univ_three] <;> ring

/-- Sanity: the Cotton–York tensor of `nilM` is trace-free, `g^ij CY_ij = 0`. -/
theorem nil_cy64_traceFree : ∑ i, ∑ j, nilM.ginv i j * cy64 nilM i j = 0 := by
  simp only [nil_cy64]
  simp [nilM, nilCY64, Fin.sum_univ_three]
  ring

/-! #### `prodM`: staged computation -/

lemma prod_chr2 : chr2 prodM = prodChr2 := by
  funext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [chr2, prodM, prodChr2, Fin.sum_univ_three, pderiv_X, Pi.single_apply, pderiv_ofNat] <;>
    ring

lemma prod_ric4 : ric4 prodM = prodRic4 := by
  funext j k
  simp only [ric4, prod_chr2]
  fin_cases j <;> fin_cases k <;>
    simp [prodM, prodChr2, prodRic4, Fin.sum_univ_three, pderiv_X, pderiv_ofNat] <;> ring

lemma prod_scal4 : scal4 prodM = prodScal4 := by
  simp only [scal4, prod_ric4]
  simp [prodM, prodRic4, prodScal4, Fin.sum_univ_three]
  ring

lemma prod_sch16 : sch16 prodM = prodSch16 := by
  funext j k
  simp only [sch16, prod_ric4, prod_scal4]
  fin_cases j <;> fin_cases k <;> simp [prodM, prodRic4, prodScal4, prodSch16] <;> ring

lemma prod_cotton32 : cotton32 prodM = prodCotton32 := by
  funext i j k
  simp only [cotton32, covSch32, prod_sch16, prod_chr2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [prodM, prodChr2, prodSch16, prodCotton32, Fin.sum_univ_three, pderiv_X, pderiv_ofNat] <;>
    ring

lemma prod_cy64 : cy64 prodM = prodCY64 := by
  funext i j
  simp only [cy64, prod_cotton32]
  fin_cases i <;> fin_cases j <;>
    simp [prodM, prodCotton32, prodCY64, levi, Fin.sum_univ_three] <;> ring

/-- Sanity: the Cotton–York tensor of `prodM` is trace-free, `g^ij CY_ij = 0`. -/
theorem prod_cy64_traceFree : ∑ i, ∑ j, prodM.ginv i j * cy64 prodM i j = 0 := by
  simp only [prod_cy64]
  simp [prodM, prodCY64, Fin.sum_univ_three]

/-! ### Main witness theorems -/

/-- **Convention check against [AFGR] §5.** At every point `x`, the (densitized, here
`det g = 1`) Cotton–York matrix of Nil is `64 ×` the published
`[[1/2, 0, 0], [0, -x² + 1/2, x], [0, x, -1]]`. -/
theorem nil_cyAt (ev : R3 →ₐ[ℝ] ℝ) :
    cyAt nilM ev = (64 : ℝ) • !![1 / 2, 0, 0; 0, -ev (X 0) ^ 2 + 1 / 2, ev (X 0);
      0, ev (X 0), -1] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [cyAt, nil_cy64, nilCY64, map_ofNat] <;> ring

/-- **Nil: `det CY ≠ 0` at every point** (`det CY = -1/4`, [AFGR] Thm 5.3). -/
theorem nil_det_cyAt (ev : R3 →ₐ[ℝ] ℝ) : (cyAt nilM ev).det = -65536 := by
  rw [nil_cyAt, Matrix.det_fin_three]
  simp
  ring

theorem nil_det_cy64_ne_zero (ev : R3 →ₐ[ℝ] ℝ) : (cyAt nilM ev).det ≠ 0 := by
  rw [nil_det_cyAt]; norm_num

/-- **Nil has no LCW, conditional on the necessity direction** ([AFGR] Thm 1.6), which is the
explicit hypothesis `h` and is NOT proved in this file. -/
theorem nil_not_isLCW_of_necessity (h : DetCYNecessary nilM) (f : R3) : ¬ IsLCW nilM f :=
  fun hf => nil_det_cy64_ne_zero (aeval 0) (h f hf (aeval 0))

/-- The product witness has a nonzero Cotton tensor: `32 C_010 = -192 x₁`, nonzero at
`x = (0, 1, 0)`. (By the Weyl–Schouten theorem this means it is not conformally flat; that
classical equivalence is not formalized here.) -/
theorem prod_cotton_ne_zero : aeval (![0, 1, 0] : Fin 3 → ℝ) (cotton32 prodM 0 1 0) ≠ 0 := by
  rw [prod_cotton32]; simp [prodCotton32]

/-- **The product witness has `det CY = 0` at every point**, consistent with [AFGR] Thm 1.6. -/
theorem prod_det_cy64_eq_zero (ev : R3 →ₐ[ℝ] ℝ) : (cyAt prodM ev).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [cyAt, prod_cy64, prodCY64]

/-- **The product witness admits the limiting Carleman weight `x₀`** (CTA with `c = 1`). -/
theorem prod_isLCW : IsLCW prodM (X 0) := by
  have hd0 : ∀ i j, prodM.d 0 (prodM.ginv i j) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [prodM, pderiv_X]
  refine isLCW_cta prodM 1 prodM.ginv (fun i j => (one_mul _).symm) ?_ ?_ ?_ ?_ ?_ hd0 (X 0)
    ?_ ?_ ?_ <;> simp [prodM, pderiv_X]

/-- **`C ≠ 0` does not obstruct an LCW in 3D**: a metric with nonzero Cotton tensor that admits
an LCW. -/
theorem exists_cotton_ne_zero_isLCW :
    ∃ (M : Metric3 R3) (f : R3) (ev : R3 →ₐ[ℝ] ℝ) (i j k : Fin 3),
      ev (cotton32 M i j k) ≠ 0 ∧ IsLCW M f :=
  ⟨prodM, X 0, aeval (![0, 1, 0] : Fin 3 → ℝ), 0, 1, 0, prod_cotton_ne_zero, prod_isLCW⟩

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
