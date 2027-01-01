/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DivL2Extension3D

/-!
# The cut-off split of the frozen divergence on `L²` (tensor rigidity 4f, C3)

`#1713`'s `SolBoxInputs.div` asks, in box `j`, for
`‖δ_j(φ_j u)‖ ≤ ‖φ_j δ_F u‖ + b0_j + b1_j` with `b0` of H-zero shape and `b1` of H-first shape.
The Hodge rung's H-first (`sqrt_negSob1_errOp_le_split`) is already the abstract form: it bounds
`errOp c d (φ_j u)` for any deviation coefficients `c, d`. So this file only instantiates it.

* `divScatCurvedOp_eq_errOp`: the frozen divergence is `errOp cFr (dFr F a₁ a₂ b)` with explicit
  constant coefficients.
* `errOp_cut`: Leibniz, `errOp C D (φ u) = φ errOp C D u + Σ C (∂φ) u`.
* `divScatCurvedOp_cut_split`: with `trueDiv = divScatCurvedOp + errOp c d`,
  `δ_j(φ u) = φ trueDiv u − Z u − errOp c d (φ u)`, where `Z u = −Σ (cFr + c)(∂φ) u` is
  zeroth order (the commutator `[trueDiv, φ]`).
* `frozenDiv_cut_eq`: the same identity between continuous linear maps `L² → Hm1F`
  (`frozenDivL ∘ cutL φ = Dop − Zop − Fop`), checked on smooth compactly supported fields.
* `solDiv_zero_first`: for a family of boxes, the `div`, `zero` and `first` fields of
  `SolBoxInputs` at `hj = ‖δ_j(φ_j u_j)‖`, `b0 = ‖Z_j u_j‖`, `b1 = ‖errOp c d (φ_j u_j)‖`, with
  `G = 18 (1 + A τ) G₀` (`|∂φ_j| ≤ G₀/R`), `Cz = 0` and `C₁ = firstConst A A₁ A₂`.

The coefficients `c, d` are the box-chart deviation of the true divergence from the frozen one;
that they are the coefficients of the true `δ_F` (the chain rule through the box map) is C1, and
their bounds on the polar chart are C2. Neither is proved here.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.DivCutSplit3D

open Real MeasureTheory
open MathlibExt.Analysis.Scattering.DivL2Extension3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 S6 V3 L2S Admissible)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (errOp trueDiv dphi coordDeriv_mul)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D (coordDeriv divScatCurvedOp)

/-! ## 1. The frozen divergence as a first-order operator with constant coefficients -/

/-- The first-order coefficients of `divScatCurvedOp` (`(δ u)_j = Σ cFr_{jik} ∂_k u_i + …`). -/
def cFr (j : Fin 3) (i : Fin 6) (k : Fin 3) (_x : E3) : ℝ :=
  match j, i, k with
  | 0, 0, 0 => -1
  | 0, 3, 1 => -(1 / √2)
  | 0, 4, 2 => -(1 / √2)
  | 1, 1, 1 => -1
  | 1, 3, 0 => -(1 / √2)
  | 1, 5, 2 => -(1 / √2)
  | 2, 2, 2 => -1
  | 2, 4, 0 => -(1 / √2)
  | 2, 5, 1 => -(1 / √2)
  | _, _, _ => 0

/-- The zeroth-order coefficients of `divScatCurvedOp`. -/
def dFr (F a₁ a₂ b : ℝ) (j : Fin 3) (i : Fin 6) (_x : E3) : ℝ :=
  match j, i with
  | 0, 0 => -F
  | 0, 1 => 2 * a₁
  | 0, 2 => 2 * a₂
  | 0, 5 => 2 * √2 * b
  | 1, 3 => -(F / √2)
  | 2, 4 => -(F / √2)
  | _, _ => 0

theorem divScatCurvedOp_eq_errOp (F a₁ a₂ b : ℝ) (u : Fin 6 → E3 → ℂ) :
    divScatCurvedOp F a₁ a₂ b u = errOp cFr (dFr F a₁ a₂ b) u := by
  funext j x
  fin_cases j <;>
    simp [divScatCurvedOp, errOp, cFr, dFr, Fin.sum_univ_succ] <;> ring

lemma cFr_const (j : Fin 3) (i : Fin 6) (k : Fin 3) : cFr j i k = fun _ => cFr j i k 0 := rfl

lemma dFr_const (F a₁ a₂ b : ℝ) (j : Fin 3) (i : Fin 6) :
    dFr F a₁ a₂ b j i = fun _ => dFr F a₁ a₂ b j i 0 := rfl

lemma contDiff_cFr (j : Fin 3) (i : Fin 6) (k : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cFr j i k) := by
  rw [cFr_const]; exact contDiff_const

lemma continuous_dFr (F a₁ a₂ b : ℝ) (j : Fin 3) (i : Fin 6) : Continuous (dFr F a₁ a₂ b j i) := by
  rw [dFr_const]; exact continuous_const

lemma dphi_cFr (j : Fin 3) (i : Fin 6) (k k' : Fin 3) (x : E3) : dphi (cFr j i k) k' x = 0 := by
  rw [cFr_const]; simp [dphi]

lemma abs_inv_sqrt_two_le : |-(1 / √2)| ≤ 1 := by
  rw [abs_neg, abs_of_pos (by positivity), one_div]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))

lemma abs_cFr_le (j : Fin 3) (i : Fin 6) (k : Fin 3) (x : E3) : |cFr j i k x| ≤ 1 := by
  have h := abs_inv_sqrt_two_le
  fin_cases j <;> fin_cases i <;> fin_cases k <;> simp [cFr] <;> simpa using h

/-- The size of the frozen zeroth-order coefficients. -/
def dFrBound (F a₁ a₂ b : ℝ) : ℝ := F + 2 * |a₁| + 2 * |a₂| + 3 * |b|

lemma abs_dFr_le {F : ℝ} (hF : 0 ≤ F) (a₁ a₂ b : ℝ) (j : Fin 3) (i : Fin 6) (x : E3) :
    |dFr F a₁ a₂ b j i x| ≤ dFrBound F a₁ a₂ b := by
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have h3 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hF' : |F| ≤ F := (abs_of_nonneg hF).le
  have hFs : |F / √2| ≤ F := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self hF h2
  have ha₁ := abs_nonneg a₁; have ha₂ := abs_nonneg a₂; have hb := abs_nonneg b
  have hbs : 2 * |√2| * |b| ≤ 3 * |b| := by
    rw [abs_of_pos (by positivity)]; nlinarith
  unfold dFrBound
  have hFs2 : |F| / √2 ≤ F := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < √2), ← abs_div]; exact hFs
  have hbs2 : 2 * √2 * |b| ≤ 3 * |b| := by nlinarith
  fin_cases j <;> fin_cases i <;> simp [dFr] <;> linarith

/-! ## 2. Leibniz and the pointwise split -/

/-- `errOp` is additive in its coefficients. -/
lemma errOp_add_coef (C C' : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ) (D D' : Fin 3 → Fin 6 → E3 → ℝ)
    (u : Fin 6 → E3 → ℂ) (l : Fin 3) (x : E3) :
    errOp (fun j i k y => C j i k y + C' j i k y) (fun j i y => D j i y + D' j i y) u l x =
      errOp C D u l x + errOp C' D' u l x := by
  simp only [errOp]; push_cast
  simp only [add_mul, Finset.sum_add_distrib]; ring

/-- The cut-off field `φ u`. -/
def cutF (φ : E3 → ℝ) (u : Fin 6 → E3 → ℂ) : Fin 6 → E3 → ℂ := fun i x => (φ x : ℂ) * u i x

/-- **Leibniz**: `errOp C D (φ u) = φ errOp C D u + Σ C (∂φ) u`. -/
lemma errOp_cut (C : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ) (D : Fin 3 → Fin 6 → E3 → ℝ) {φ : E3 → ℝ}
    {u : Fin 6 → E3 → ℂ} (hφ : Differentiable ℝ φ) (hu : ∀ i, Differentiable ℝ (u i))
    (l : Fin 3) (x : E3) :
    errOp C D (cutF φ u) l x = (φ x : ℂ) * errOp C D u l x +
      ∑ i, ∑ k, (C l i k x : ℂ) * ((dphi φ k x : ℂ) * u i x) := by
  have hd : ∀ i k, coordDeriv k (cutF φ u i) x =
      (φ x : ℂ) * coordDeriv k (u i) x + (dphi φ k x : ℂ) * u i x := fun i k =>
    coordDeriv_mul (hφ x) (hu i x) k
  simp only [errOp, hd, cutF]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

/-- The full coefficients of the true divergence, `cFr + c` and `dFr + d`. -/
def cTot (c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ) : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ :=
  fun j i k y => cFr j i k y + c j i k y

def dTot (F a₁ a₂ b : ℝ) (d : Fin 3 → Fin 6 → E3 → ℝ) : Fin 3 → Fin 6 → E3 → ℝ :=
  fun j i y => dFr F a₁ a₂ b j i y + d j i y

/-- The commutator coefficient `dZ_{ji} = −Σ_k (cFr + c)_{jik} ∂_k φ` (zeroth order). -/
def dZ (φ : E3 → ℝ) (c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ) : Fin 3 → Fin 6 → E3 → ℝ :=
  fun j i y => -∑ k, cTot c j i k y * dphi φ k y

/-- The zero first-order coefficient. -/
def c0 : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ := fun _ _ _ _ => 0

lemma continuous_c0 (j : Fin 3) (i : Fin 6) (k : Fin 3) : Continuous (c0 j i k) := continuous_const

lemma contDiff_c0 (j : Fin 3) (i : Fin 6) (k : Fin 3) : ContDiff ℝ 1 (c0 j i k) := contDiff_const

lemma abs_c0_le (j : Fin 3) (i : Fin 6) (k : Fin 3) (y : E3) : |c0 j i k y| ≤ 0 := by simp [c0]

lemma abs_dphi_c0_le (j : Fin 3) (i : Fin 6) (k : Fin 3) (y : E3) : |dphi (c0 j i k) k y| ≤ 0 := by
  rw [show c0 j i k = fun _ => (0 : ℝ) from rfl]; simp [dphi]

lemma trueDiv_eq_errOp (F a₁ a₂ b : ℝ) (c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ)
    (d : Fin 3 → Fin 6 → E3 → ℝ) (u : Fin 6 → E3 → ℂ) (l : Fin 3) (x : E3) :
    trueDiv F a₁ a₂ b c d u l x = errOp (cTot c) (dTot F a₁ a₂ b d) u l x := by
  rw [trueDiv, divScatCurvedOp_eq_errOp]; unfold cTot dTot; rw [errOp_add_coef]

/-- **The pointwise split** of the frozen divergence of a cut-off field:
`δ_j(φ u) = errOp (φ cTot) (φ dTot) u − errOp 0 (dZ φ c) u − errOp c d (φ u)`, i.e.
`δ_j(φ u) = φ trueDiv u − Z u − (δ_j − δ_true)(φ u)` read backwards. -/
theorem divScatCurvedOp_cut_split (F a₁ a₂ b : ℝ) (c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ)
    (d : Fin 3 → Fin 6 → E3 → ℝ) {φ : E3 → ℝ} {u : Fin 6 → E3 → ℂ}
    (hφ : Differentiable ℝ φ) (hu : ∀ i, Differentiable ℝ (u i)) (l : Fin 3) (x : E3) :
    divScatCurvedOp F a₁ a₂ b (cutF φ u) l x =
      errOp (fun j i k y => φ y * cTot c j i k y) (fun j i y => φ y * dTot F a₁ a₂ b d j i y) u l x
        - errOp c0 (dZ φ c) u l x - errOp c d (cutF φ u) l x := by
  have h1 : divScatCurvedOp F a₁ a₂ b (cutF φ u) l x =
      trueDiv F a₁ a₂ b c d (cutF φ u) l x - errOp c d (cutF φ u) l x := by
    rw [trueDiv]; ring
  rw [h1, trueDiv_eq_errOp, errOp_cut _ _ hφ hu]
  simp only [errOp, dZ, c0, cTot, dTot]; push_cast
  simp only [zero_mul, Finset.sum_const_zero, zero_add]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

/-! ## 3. Calculus facts for the coefficients -/

lemma continuous_dphi {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (k : Fin 3) : Continuous (dphi f k) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dphi_mul {f g : E3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (k : Fin 3)
    (x : E3) : dphi (fun y => f y * g y) k x = f x * dphi g k x + g x * dphi f k x := by
  unfold dphi
  rw [show (fun y => f y * g y) = f * g from rfl, fderiv_mul (hf x) (hg x)]
  simp [smul_eq_mul]

lemma dphi_cTot (c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ) (j : Fin 3) (i : Fin 6) (k k' : Fin 3)
    (x : E3) : dphi (cTot c j i k) k' x = dphi (c j i k) k' x := by
  unfold dphi
  rw [show cTot c j i k = fun y => cFr j i k 0 + c j i k y from rfl, fderiv_const_add]

lemma abs_cTot_le {c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ} {A : ℝ} (h₀ : ∀ j i k y, |c j i k y| ≤ A)
    (j : Fin 3) (i : Fin 6) (k : Fin 3) (y : E3) : |cTot c j i k y| ≤ 1 + A :=
  (abs_add_le _ _).trans (add_le_add (abs_cFr_le j i k y) (h₀ j i k y))

/-! ## 4. One box's data and the three operators on `L²` -/

/-- One box: a smooth cut-off `φ` with `|φ| ≤ 1` and `|∂φ| ≤ G1`, and the deviation coefficients
`c, d` of the true divergence from the frozen one, with global bounds `A, A₁, A₂`. -/
structure CutData where
  φ : E3 → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  le_one : ∀ y, |φ y| ≤ 1
  G1 : ℝ
  dphi_le : ∀ k y, |dphi φ k y| ≤ G1
  c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ
  d : Fin 3 → Fin 6 → E3 → ℝ
  hc : ∀ j i k, ContDiff ℝ 1 (c j i k)
  hd : ∀ j i, Continuous (d j i)
  A : ℝ
  A₁ : ℝ
  A₂ : ℝ
  h₀ : ∀ j i k y, |c j i k y| ≤ A
  h₁ : ∀ j i k y, |dphi (c j i k) k y| ≤ A₁
  h₂ : ∀ j i y, |d j i y| ≤ A₂

namespace CutData

variable (B : CutData)

lemma contDiff1 : ContDiff ℝ 1 B.φ := B.smooth.of_le (by norm_cast)

lemma differentiable : Differentiable ℝ B.φ := B.contDiff1.differentiable one_ne_zero

lemma A_nonneg : 0 ≤ B.A := (abs_nonneg _).trans (B.h₀ 0 0 0 0)

lemma G1_nonneg : 0 ≤ B.G1 := (abs_nonneg _).trans (B.dphi_le 0 0)

/-- The first-order coefficients of `φ · trueDiv`. -/
def cD : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ := fun j i k y => B.φ y * cTot B.c j i k y

/-- The zeroth-order coefficients of `φ · trueDiv`. -/
def dD (F a₁ a₂ b : ℝ) : Fin 3 → Fin 6 → E3 → ℝ := fun j i y => B.φ y * dTot F a₁ a₂ b B.d j i y

lemma contDiff_cD (j : Fin 3) (i : Fin 6) (k : Fin 3) : ContDiff ℝ 1 (B.cD j i k) :=
  B.contDiff1.mul ((contDiff_cFr j i k).add (B.hc j i k))

lemma continuous_dD (F a₁ a₂ b : ℝ) (j : Fin 3) (i : Fin 6) : Continuous (B.dD F a₁ a₂ b j i) :=
  B.contDiff1.continuous.mul ((continuous_dFr F a₁ a₂ b j i).add (B.hd j i))

lemma abs_cD_le (j : Fin 3) (i : Fin 6) (k : Fin 3) (y : E3) : |B.cD j i k y| ≤ 1 + B.A := by
  rw [cD, abs_mul]
  have := B.A_nonneg
  calc |B.φ y| * |cTot B.c j i k y| ≤ 1 * (1 + B.A) :=
        mul_le_mul (B.le_one y) (abs_cTot_le B.h₀ j i k y) (abs_nonneg _) zero_le_one
    _ = 1 + B.A := one_mul _

lemma abs_dphi_cD_le (j : Fin 3) (i : Fin 6) (k : Fin 3) (y : E3) :
    |dphi (B.cD j i k) k y| ≤ B.A₁ + (1 + B.A) * B.G1 := by
  have hcT : Differentiable ℝ (cTot B.c j i k) :=
    ((contDiff_cFr j i k).add (B.hc j i k)).differentiable one_ne_zero
  rw [show B.cD j i k = fun y => B.φ y * cTot B.c j i k y from rfl,
    dphi_mul B.differentiable hcT, dphi_cTot]
  have := B.A_nonneg
  calc |B.φ y * dphi (B.c j i k) k y + cTot B.c j i k y * dphi B.φ k y|
      ≤ |B.φ y| * |dphi (B.c j i k) k y| + |cTot B.c j i k y| * |dphi B.φ k y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * B.A₁ + (1 + B.A) * B.G1 :=
        add_le_add (mul_le_mul (B.le_one y) (B.h₁ j i k y) (abs_nonneg _) zero_le_one)
          (mul_le_mul (abs_cTot_le B.h₀ j i k y) (B.dphi_le k y) (abs_nonneg _) (by linarith))
    _ = B.A₁ + (1 + B.A) * B.G1 := by ring

lemma abs_dD_le {F : ℝ} (hF : 0 ≤ F) (a₁ a₂ b : ℝ) (j : Fin 3) (i : Fin 6) (y : E3) :
    |B.dD F a₁ a₂ b j i y| ≤ dFrBound F a₁ a₂ b + B.A₂ := by
  rw [dD, abs_mul]
  have h := (abs_add_le _ _).trans (add_le_add (abs_dFr_le hF a₁ a₂ b j i y) (B.h₂ j i y))
  have h0 : 0 ≤ dFrBound F a₁ a₂ b + B.A₂ := (abs_nonneg _).trans h
  calc |B.φ y| * |dTot F a₁ a₂ b B.d j i y| ≤ 1 * (dFrBound F a₁ a₂ b + B.A₂) :=
        mul_le_mul (B.le_one y) h (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma continuous_dZ (j : Fin 3) (i : Fin 6) : Continuous (dZ B.φ B.c j i) :=
  (continuous_finsetSum _ fun k _ =>
    (((contDiff_cFr (n := 0) j i k).continuous).add (B.hc j i k).continuous).mul
      (continuous_dphi B.contDiff1 k)).neg

lemma abs_dZ_le (j : Fin 3) (i : Fin 6) (y : E3) :
    |dZ B.φ B.c j i y| ≤ 3 * ((1 + B.A) * B.G1) := by
  rw [dZ, abs_neg]
  have := B.A_nonneg
  calc |∑ k, cTot B.c j i k y * dphi B.φ k y| ≤ ∑ k, |cTot B.c j i k y * dphi B.φ k y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, (1 + B.A) * B.G1 := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_cTot_le B.h₀ j i k y) (B.dphi_le k y) (abs_nonneg _) (by linarith)
    _ = 3 * ((1 + B.A) * B.G1) := by simp

/-- `D_j`: `φ_j · trueDiv` on `L²` (the box entry of `δ_F u`). -/
def Dop {F : ℝ} (hF : 0 < F) (a₁ a₂ b : ℝ) : L2S →L[ℂ] Hm1F F :=
  errOpL (c := B.cD) (d := B.dD F a₁ a₂ b) hF B.contDiff_cD (B.continuous_dD F a₁ a₂ b)
    B.abs_cD_le B.abs_dphi_cD_le (B.abs_dD_le hF.le a₁ a₂ b)

/-- `Z_j`: the zeroth-order commutator `−Σ (cFr + c)(∂φ) u` on `L²`. -/
def Zop {F : ℝ} (hF : 0 < F) : L2S →L[ℂ] Hm1F F :=
  errOpL hF contDiff_c0 B.continuous_dZ abs_c0_le abs_dphi_c0_le B.abs_dZ_le

/-- `Fst_j`: the first-order deviation `errOp c d (φ u)` on `L²`. -/
def Fop {F : ℝ} (hF : 0 < F) : L2S →L[ℂ] Hm1F F :=
  (errOpL hF B.hc B.hd B.h₀ B.h₁ B.h₂).comp (cutL B.φ B.contDiff1 B.le_one)

lemma isBoxFn_l12 (C : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ) (D : Fin 3 → Fin 6 → E3 → ℝ)
    (hC : ∀ j i k, Continuous (C j i k)) (hD : ∀ j i, Continuous (D j i)) (t : C1c) :
    L12 (errOp C D t) :=
  L12.of_isBoxFn (MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.isBoxFn_errOp
    hC hD (fun i => (t.2 i).1) (fun i => (t.2 i).2))

theorem Dop_toL2 {F : ℝ} (hF : 0 < F) (a₁ a₂ b : ℝ) (t : C1c) :
    B.Dop hF a₁ a₂ b (toL2 t) = toHm1 hF (errOp B.cD (B.dD F a₁ a₂ b) t)
      (isBoxFn_l12 _ _ (fun j i k => (B.contDiff_cD j i k).continuous)
        (B.continuous_dD F a₁ a₂ b) t) :=
  errOpL_toL2 hF B.contDiff_cD (B.continuous_dD F a₁ a₂ b) B.abs_cD_le B.abs_dphi_cD_le
    (B.abs_dD_le hF.le a₁ a₂ b) t

theorem Zop_toL2 {F : ℝ} (hF : 0 < F) (t : C1c) :
    B.Zop hF (toL2 t) = toHm1 hF (errOp c0 (dZ B.φ B.c) t)
      (isBoxFn_l12 _ _ continuous_c0 B.continuous_dZ t) :=
  errOpL_toL2 hF contDiff_c0 B.continuous_dZ abs_c0_le abs_dphi_c0_le B.abs_dZ_le t

theorem Fop_toL2 {F : ℝ} (hF : 0 < F) (t : C1c) :
    B.Fop hF (toL2 t) = toHm1 hF (errOp B.c B.d (cutLin B.φ B.contDiff1 t))
      (isBoxFn_l12 _ _ (fun j i k => (B.hc j i k).continuous) B.hd _) := by
  rw [Fop, ContinuousLinearMap.comp_apply, cutL_toL2]
  exact errOpL_toL2 hF B.hc B.hd B.h₀ B.h₁ B.h₂ _

end CutData

/-! ## 5. The split as an identity of operators on `L²` -/

lemma L12_sub {g h : Fin 3 → E3 → ℂ} (hg : L12 g) (hh : L12 h) :
    L12 (fun l x => g l x - h l x) :=
  ⟨fun l => (hg.int l).sub (hh.int l), fun l => (hg.memLp l).sub (hh.memLp l)⟩

theorem toHm1_sub {F : ℝ} (hF : 0 < F) {g h : Fin 3 → E3 → ℂ} (hg : L12 g) (hh : L12 h) :
    toHm1 hF (fun l x => g l x - h l x) (L12_sub hg hh) = toHm1 hF g hg - toHm1 hF h hh := by
  have e := toHm1_add hF hg (hh.const_mul (-1))
  rw [toHm1_const_mul hF hh, neg_one_smul, ← sub_eq_add_neg] at e
  rw [← e]
  exact toHm1_congr hF (by funext l x; ring) _ _

lemma contDiff_ofReal_smul {φ : E3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    {g : E3 → S6} (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (φ x : ℂ) • g x) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ
  exact h.smul hgd

lemma hasCompactSupport_ofReal_smul (φ : E3 → ℝ) {g : E3 → S6} (hgc : HasCompactSupport g) :
    HasCompactSupport (fun x => (φ x : ℂ) • g x) :=
  hgc.smul_left (f := fun x => (φ x : ℂ))

lemma cutLin_smoothC1c {φ : E3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφ1 : ContDiff ℝ 1 φ) (g : E3 → S6) (hgc : HasCompactSupport g)
    (hgd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    cutLin φ hφ1 (smoothC1c g hgc hgd) =
      smoothC1c (fun x => (φ x : ℂ) • g x) (hasCompactSupport_ofReal_smul φ hgc)
        (contDiff_ofReal_smul hφ hgd) := by
  ext i x
  simp [cutLin, smoothC1c]

variable {K F a₁ a₂ b : ℝ}

/-- **C3, the cut-off split on `L²`**: `δ_j ∘ φ = D − Z − Fst` as continuous linear maps
`L² → Hm1F`, with `D = φ · trueDiv`, `Z` the zeroth-order commutator and `Fst = errOp c d ∘ φ`
(the operator H-first bounds). Checked on smooth compactly supported fields. -/
theorem frozenDiv_cut_eq (hp : Admissible K F a₁ a₂ b) (B : CutData) :
    (frozenDivL hp).comp (cutL B.φ B.contDiff1 B.le_one) =
      B.Dop hp.F_pos a₁ a₂ b - B.Zop hp.F_pos - B.Fop hp.F_pos := by
  refine eq_of_eq_on_smooth fun g hgc hgd => ?_
  set s := smoothC1c g hgc hgd
  have hu : ∀ i, Differentiable ℝ ((s : Fin 6 → E3 → ℂ) i) := fun i =>
    (s.2 i).1.differentiable one_ne_zero
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply]
  rw [cutL_toL2, B.Dop_toL2, B.Zop_toL2, B.Fop_toL2,
    cutLin_smoothC1c B.smooth B.contDiff1 g hgc hgd, frozenDivL_smooth,
    ← cutLin_smoothC1c B.smooth B.contDiff1 g hgc hgd, ← toHm1_sub, ← toHm1_sub]
  refine toHm1_congr hp.F_pos ?_ _ _
  have e1 : ((cutLin B.φ B.contDiff1 s : C1c) : Fin 6 → E3 → ℂ) = cutF B.φ s := rfl
  rw [e1]
  funext l x
  exact divScatCurvedOp_cut_split F a₁ a₂ b B.c B.d B.differentiable hu l x

/-- The `div` inequality of one box, from the operator identity. -/
theorem norm_frozenDiv_cut_le (hp : Admissible K F a₁ a₂ b) (B : CutData) (w : L2S) :
    ‖frozenDivL hp (cutL B.φ B.contDiff1 B.le_one w)‖ ≤
      ‖B.Dop hp.F_pos a₁ a₂ b w‖ + ‖B.Zop hp.F_pos w‖ + ‖B.Fop hp.F_pos w‖ := by
  have h := congrArg (fun T : L2S →L[ℂ] Hm1F F => T w) (frozenDiv_cut_eq hp B)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply] at h
  rw [h]
  calc ‖B.Dop hp.F_pos a₁ a₂ b w - B.Zop hp.F_pos w - B.Fop hp.F_pos w‖
      ≤ ‖B.Dop hp.F_pos a₁ a₂ b w - B.Zop hp.F_pos w‖ + ‖B.Fop hp.F_pos w‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [norm_sub_le (B.Dop hp.F_pos a₁ a₂ b w) (B.Zop hp.F_pos w)]

/-- The zeroth-order commutator on `L²`: `‖Z w‖ ≤ (18 (1 + A) G1 / F) ‖w‖`. -/
theorem norm_Zop_le {F : ℝ} (hF : 0 < F) (B : CutData) (w : L2S) :
    ‖B.Zop hF w‖ ≤ 18 * ((1 + B.A) * B.G1) / F * ‖w‖ := by
  have h0 : 0 ≤ 3 * ((1 + B.A) * B.G1) := by
    have := B.A_nonneg; have := B.G1_nonneg; positivity
  have h := norm_errOpL_zero_le hF h0 B.continuous_dZ B.abs_dZ_le w
  calc ‖B.Zop hF w‖ ≤ 6 * (3 * ((1 + B.A) * B.G1)) / F * ‖w‖ := h
    _ = _ := by ring

/-! ## 6. The `div`, `zero` and `first` fields of `#1713`'s `SolBoxInputs` -/

/-- **C3 for a family of boxes.** With box `n`'s cut-off `φ_n` (`|∂φ_n| ≤ G₀/R`) and deviation
coefficients of H-first size (`|c| ≤ A τ x_n R`, `|∂c| ≤ A₁ x_n`, `|d| ≤ A₂ x_n`), the box fields
`w n` (`‖w n‖² ≤ N_n`), `hj = ‖δ_n(φ_n w_n)‖`, `b0 = ‖Z_n w_n‖`, `b1 = ‖Fst_n w_n‖`, and
`U_n = ‖φ_n w_n‖²` satisfy `div` (with the box entry `‖D_n w_n‖` of `δ_F u`), `HZero` with
`G = 18 (1 + A τ) G₀`, `Cz = 0`, and `HFirst` with `C₁ = firstConst A A₁ A₂`. The `b0` of `zero`
and the `Z` of `div` are one operator (REVIEW_1729 D1). -/
theorem solDiv_zero_first {ι : Type*} {F A A₁ A₂ τ R G₀ : ℝ} (hF : 1 ≤ F) (hA : 0 ≤ A)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hτ : 0 ≤ τ) (hR : 0 < R) (x : ι → ℝ) (hx : ∀ n, 0 ≤ x n)
    (hxR : ∀ n, x n ≤ 1 / R) (K a₁ a₂ b : ι → ℝ) (hp : ∀ n, Admissible (K n) F (a₁ n) (a₂ n) (b n))
    (B : ι → CutData) (hBA : ∀ n, (B n).A = A * (τ * x n * R)) (hBA₁ : ∀ n, (B n).A₁ = A₁ * x n)
    (hBA₂ : ∀ n, (B n).A₂ = A₂ * x n) (hBG : ∀ n, (B n).G1 = G₀ / R)
    (w : ι → L2S) (Nj : ι → ℝ) (hv : ∀ n, ‖w n‖ ^ 2 ≤ Nj n) :
    (∀ n, ‖frozenDivL (hp n) (cutL (B n).φ (B n).contDiff1 (B n).le_one (w n))‖ ≤
        ‖(B n).Dop (hp n).F_pos (a₁ n) (a₂ n) (b n) (w n)‖ + ‖(B n).Zop (hp n).F_pos (w n)‖ +
          ‖(B n).Fop (hp n).F_pos (w n)‖) ∧
    ScatStarSolBound3D.HZero (18 * (1 + A * τ) * G₀) 0 R F x Nj
      (fun n => ‖cutL (B n).φ (B n).contDiff1 (B n).le_one (w n)‖ ^ 2)
      (fun n => ‖(B n).Zop (hp n).F_pos (w n)‖) ∧
    ScatStarSolBound3D.HFirst (firstConst A A₁ A₂) τ R x
      (fun n => ‖cutL (B n).φ (B n).contDiff1 (B n).le_one (w n)‖ ^ 2)
      (fun n => ‖(B n).Fop (hp n).F_pos (w n)‖) := by
  have hF0 : (0 : ℝ) < F := by linarith
  refine ⟨fun n => norm_frozenDiv_cut_le (hp n) (B n) (w n), fun n => ?_, ?_⟩
  · -- zero
    have hG₀ : 0 ≤ G₀ := by
      have h := (B n).G1_nonneg; rw [hBG n] at h
      exact (div_nonneg_iff.1 h).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hR)
    have hxR' : τ * x n * R ≤ τ := by
      have : x n * R ≤ 1 := (le_div_iff₀ hR).1 (hxR n)
      nlinarith
    have hv' : ‖w n‖ ≤ √(Nj n) := by
      rw [← Real.sqrt_sq (norm_nonneg (w n))]; exact Real.sqrt_le_sqrt (hv n)
    have h := norm_Zop_le (hp n).F_pos (B n) (w n)
    rw [hBA n, hBG n] at h
    have k : 18 * ((1 + A * (τ * x n * R)) * (G₀ / R)) / F ≤ 18 * (1 + A * τ) * G₀ / (R * F) := by
      rw [show 18 * (1 + A * τ) * G₀ / (R * F) = 18 * ((1 + A * τ) * (G₀ / R)) / F by
        field_simp]
      gcongr
    have hpos : 0 ≤ 18 * (1 + A * τ) * G₀ / (R * F) := by positivity
    simp only [zero_mul, zero_div, add_zero]
    calc ‖(B n).Zop (hp n).F_pos (w n)‖
        ≤ 18 * ((1 + A * (τ * x n * R)) * (G₀ / R)) / F * ‖w n‖ := h
      _ ≤ 18 * (1 + A * τ) * G₀ / (R * F) * ‖w n‖ := mul_le_mul_of_nonneg_right k (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hv' hpos
  · -- first
    have h₀ : ∀ n j i k y, |(B n).c j i k y| ≤ A * (τ * x n * R) := fun n j i k y =>
      hBA n ▸ (B n).h₀ j i k y
    have h₁ : ∀ n j i k y, |dphi ((B n).c j i k) k y| ≤ A₁ * x n := fun n j i k y =>
      hBA₁ n ▸ (B n).h₁ j i k y
    have h₂ : ∀ n j i y, |(B n).d j i y| ≤ A₂ * x n := fun n j i y => hBA₂ n ▸ (B n).h₂ j i y
    exact hFirst_of_errOpL hF hA hA₁ hA₂ hτ hR x hx hxR (fun n => (B n).c) (fun n => (B n).d)
      (fun n => (B n).hc) (fun n => (B n).hd) h₀ h₁ h₂
      (fun n => cutL (B n).φ (B n).contDiff1 (B n).le_one (w n))

end MathlibExt.Analysis.Scattering.DivCutSplit3D
