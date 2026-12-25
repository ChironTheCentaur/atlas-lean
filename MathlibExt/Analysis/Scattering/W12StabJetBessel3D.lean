/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabJetMul3D
public import MathlibExt.Analysis.Scattering.W12StabBoxRealise3D
public import MathlibExt.Analysis.Scattering.W12StabPairingErr3D

/-!
# Split jet bounds and the conjugate side (CAL-STAB-ROUGH-W12, SB4 slice 3c, R2b + split)

`W12StabJetMul3D.cgoCutNorm_le_cutExpL` bounds the cut CGO size by `2 ‖cutExpL J‖` for any
`L²(Q_L; ℂ⁴)` jet `J`. Using `‖cutExpL‖ ≤ M e^{|τ|ρ}(7 + 6|τ|)` crudely would put the factor
`(1 + |τ|)` on the gradient coordinates too, and the trace bound would come out `O(T⁵)`. This file
puts it on the value coordinate only, and builds the tools for the conjugate (medium-2) side.

* `besselBound_of_norm_le`, `norm_sq_eq_sum_proj`, `besselBound_of_proj`: Bessel bounds through
  coordinate projections `L²(μ; ℂ⁴) → L²(μ)`;
* `diagW`, `diagL`, `valW τ = (4 + 6|τ|, 1, 1, 1)` and **the split bound**
  `norm_cutExpL_le_diag : ‖cutExpL J‖ ≤ 2 M e^{|τ|ρ} ‖diag(4 + 6|τ|, 1, 1, 1) J‖`;
* `besselBound_diagL_comp : ‖diag(w) ∘ A‖²_{𝔖₂} ≤ Σ_k w_k² ‖proj_k ∘ A‖²_{𝔖₂}`;
* conjugation: `conjE4`, `conjLp` (antilinear isometry of `L²(μ; ℂ⁴)`), `starW` (antilinear
  isometry of the weights, `starW k = star k`), and `conjOp Y = conjLp ∘ Y ∘ starW`, a
  **complex-linear** map with `‖conjOp Y k‖ = ‖Y (star k)‖` and the same Bessel bound as `Y`
  (`besselBound_conjOp`). This is how the antilinear medium-2 size `k ↦ B k` is dominated by a
  complex-linear map.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabJetBessel3D

open MeasureTheory Filter ContinuousLinearMap
open scoped _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12StabBoxRealise3D
open MathlibExt.Analysis.Scattering.W12StabJetMul3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12StabSizes3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12PairingIdentity3D
open MathlibExt.Analysis.Scattering.W12StabPairingErr3D
open MathlibExt.Analysis.InnerProductSpace.HSCalculus

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "E4C" => EuclideanSpace ℂ (Fin 4)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: Bessel bounds through pointwise norms and coordinates -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace G] [CompleteSpace K] in
/-- A map dominated pointwise by `c` times another inherits `c²` times its Bessel bound. -/
theorem besselBound_of_norm_le {A : H →L[ℂ] K} {B : H →L[ℂ] G} {c M : ℝ} (hB : BesselBound B M)
    (_hc : 0 ≤ c) (h : ∀ x, ‖A x‖ ≤ c * ‖B x‖) : BesselBound A (c ^ 2 * M) := by
  intro n v hv
  calc ∑ j, ‖A (v j)‖ ^ 2 ≤ ∑ j, c ^ 2 * ‖B (v j)‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2
    _ = c ^ 2 * ∑ j, ‖B (v j)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ c ^ 2 * M := mul_le_mul_of_nonneg_left (hB n v hv) (by positivity)

end Generic

section Coord

variable {μ : Measure R3}

/-- The coordinate projection `L²(μ; ℂ⁴) → L²(μ)`. -/
abbrev projL (μ : Measure R3) (k : Fin 4) : Lp E4C 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (EuclideanSpace.proj k : E4C →L[ℂ] ℂ).compLpL 2 μ

theorem projL_ae (k : Fin 4) (J : Lp E4C 2 μ) : ∀ᵐ x ∂μ, projL μ k J x = J x k :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- `‖J‖² = Σ_k ‖proj_k J‖²` in `L²(μ; ℂ⁴)`. -/
theorem norm_sq_eq_sum_proj (J : Lp E4C 2 μ) : ‖J‖ ^ 2 = ∑ k, ‖projL μ k J‖ ^ 2 := by
  simp_rw [norm_sq_eq_integral]
  have hi : ∀ k, Integrable (fun x => ‖projL μ k J x‖ ^ 2) μ := fun k =>
    (Lp.memLp (projL μ k J)).integrable_norm_pow (by norm_num)
  rw [← integral_finsetSum _ fun k _ => hi k]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun k => projL_ae k J] with x hx
  simp only [hx, EuclideanSpace.norm_sq_eq]

theorem norm_le_sum_proj (J : Lp E4C 2 μ) : ‖J‖ ≤ ∑ k, ‖projL μ k J‖ := by
  have hsq := norm_sq_eq_sum_proj J
  have h0 : 0 ≤ ∑ k, ‖projL μ k J‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [hsq, Fin.sum_univ_four, Fin.sum_univ_four]
  have n0 := norm_nonneg (projL μ 0 J); have n1 := norm_nonneg (projL μ 1 J)
  have n2 := norm_nonneg (projL μ 2 J); have n3 := norm_nonneg (projL μ 3 J)
  nlinarith [mul_nonneg n0 n1, mul_nonneg n0 n2, mul_nonneg n0 n3, mul_nonneg n1 n2,
    mul_nonneg n1 n3, mul_nonneg n2 n3]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Bessel bound from the coordinates**: `‖A‖²_{𝔖₂} ≤ Σ_k ‖proj_k ∘ A‖²_{𝔖₂}`. -/
theorem besselBound_of_proj {A : H →L[ℂ] Lp E4C 2 μ} {M : Fin 4 → ℝ}
    (h : ∀ k, BesselBound (projL μ k ∘L A) (M k)) : BesselBound A (∑ k, M k) := by
  intro n v hv
  calc ∑ j, ‖A (v j)‖ ^ 2 = ∑ k, ∑ j, ‖(projL μ k ∘L A) (v j)‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => norm_sq_eq_sum_proj _
    _ ≤ ∑ k, M k := Finset.sum_le_sum fun k _ => h k n v hv

end Coord

/-! ## Section 2: the diagonal weight and the split bound -/

section Diag

/-- The diagonal map `a ↦ (w_k a_k)_k` on `ℂ⁴`. -/
def diagW (w : Fin 4 → ℝ) : E4C →L[ℂ] E4C :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (fun k => (w k : ℂ) * a k)
      map_add' := fun a b => by
        refine PiLp.ext fun k => ?_
        simp only [PiLp.add_apply]; ring
      map_smul' := fun c a => by
        refine PiLp.ext fun k => ?_
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

@[simp]
theorem diagW_apply (w : Fin 4 → ℝ) (a : E4C) (k : Fin 4) :
    diagW w a k = (w k : ℂ) * a k :=
  rfl

variable {μ : Measure R3}

/-- The diagonal multiplier on `L²(μ; ℂ⁴)`. -/
abbrev diagL (w : Fin 4 → ℝ) (μ : Measure R3) : Lp E4C 2 μ →L[ℂ] Lp E4C 2 μ :=
  (diagW w).compLpL 2 μ

theorem norm_proj_diagL_le (w : Fin 4 → ℝ) (k : Fin 4) (J : Lp E4C 2 μ) :
    ‖projL μ k (diagL w μ J)‖ ≤ |w k| * ‖projL μ k J‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [projL_ae k (diagL w μ J), projL_ae k J,
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) (diagW w) J] with x h1 h2 h3
  rw [h1, h2, h3, diagW_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- `‖diag(w) ∘ A‖²_{𝔖₂} ≤ Σ_k w_k² ‖proj_k ∘ A‖²_{𝔖₂}`. -/
theorem besselBound_diagL_comp (w : Fin 4 → ℝ) {A : H →L[ℂ] Lp E4C 2 μ} {M : Fin 4 → ℝ}
    (h : ∀ k, BesselBound (projL μ k ∘L A) (M k)) :
    BesselBound (diagL w μ ∘L A) (∑ k, w k ^ 2 * M k) := by
  refine besselBound_of_proj fun k => ?_
  have := besselBound_of_norm_le (A := projL μ k ∘L (diagL w μ ∘L A)) (h k) (abs_nonneg (w k))
    fun x => by
    rw [comp_apply, comp_apply, comp_apply]
    exact norm_proj_diagL_le w k (A x)
  rwa [sq_abs] at this

/-- The weight `(4 + 6|τ|, 1, 1, 1)`: the factor `1 + |τ|` hits the value coordinate only. -/
def valW (τ : ℝ) : Fin 4 → ℝ := Fin.cases (4 + 6 * |τ|) (fun _ => 1)

@[simp]
theorem valW_zero (τ : ℝ) : valW τ 0 = 4 + 6 * |τ| :=
  rfl

@[simp]
theorem valW_succ (τ : ℝ) (j : Fin 3) : valW τ j.succ = 1 :=
  rfl

theorem sum_norm_le_two_norm (b : E4C) : ∑ k, ‖b k‖ ≤ 2 * ‖b‖ := by
  have hsq : ‖b‖ ^ 2 = ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2 + ‖b 3‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  rw [Fin.sum_univ_four]
  have hn := norm_nonneg b
  have n0 := norm_nonneg (b 0); have n1 := norm_nonneg (b 1)
  have n2 := norm_nonneg (b 2); have n3 := norm_nonneg (b 3)
  nlinarith [sq_nonneg (‖b 0‖ - ‖b 1‖), sq_nonneg (‖b 0‖ - ‖b 2‖), sq_nonneg (‖b 0‖ - ‖b 3‖),
    sq_nonneg (‖b 1‖ - ‖b 2‖), sq_nonneg (‖b 1‖ - ‖b 3‖), sq_nonneg (‖b 2‖ - ‖b 3‖),
    sq_nonneg (‖b 0‖ + ‖b 1‖ + ‖b 2‖ + ‖b 3‖ - 2 * ‖b‖)]

variable (τ : ℝ) (F : HabFrame)

/-- **Split pointwise bound.** For `‖x‖ ≤ ρ`,
`‖cutExpVec x a‖ ≤ M e^{|τ|ρ}((4 + 6|τ|)‖a₀‖ + Σ_j ‖a_{j+1}‖) ≤ 2 M e^{|τ|ρ} ‖diag(valW τ) a‖`. -/
theorem norm_cutExpVec_le_diag {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) {x : R3} {ρ : ℝ}
    (hx : ‖x‖ ≤ ρ) (a : E4C) :
    ‖cutExpVec τ F χ x a‖ ≤ 2 * (M * Real.exp (|τ| * ρ)) * ‖diagW (valW τ) a‖ := by
  set E := Real.exp (|τ| * ρ)
  have hE : ‖habCGOExp τ F x‖ ≤ E :=
    (norm_habCGOExp_le τ F x).trans (Real.exp_le_exp.2 (by gcongr))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hχ : ‖(χ x : ℂ)‖ ≤ M := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc.bound x
  have hg : ∀ j, ‖(gradVec χ x j : ℂ)‖ ≤ M := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hc.gbound x j
  have hM := hc.nonneg
  have hz : ∀ j, ‖habZeta τ F j‖ ≤ 2 * |τ| := fun j => norm_habZeta_le τ F j
  have ht : 0 ≤ |τ| := abs_nonneg τ
  have c0 : ‖cutExpVec τ F χ x a 0‖ ≤ M * E * ‖a 0‖ := by
    rw [cutExpVec_zero, norm_mul, norm_mul]
    have h1 : ‖habCGOExp τ F x‖ * ‖a 0‖ ≤ E * ‖a 0‖ :=
      mul_le_mul_of_nonneg_right hE (norm_nonneg _)
    calc ‖(χ x : ℂ)‖ * (‖habCGOExp τ F x‖ * ‖a 0‖) ≤ M * (E * ‖a 0‖) :=
          mul_le_mul hχ h1 (by positivity) hM
      _ = M * E * ‖a 0‖ := by ring
  have cj : ∀ j : Fin 3, ‖cutExpVec τ F χ x a j.succ‖ ≤
      M * E * (‖a j.succ‖ + (1 + 2 * |τ|) * ‖a 0‖) := fun j => by
    rw [cutExpVec_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 : ‖a j.succ + habZeta τ F j * a 0‖ ≤ ‖a j.succ‖ + 2 * |τ| * ‖a 0‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hz j) (norm_nonneg _))
    have h2 : ‖habCGOExp τ F x‖ * ‖a j.succ + habZeta τ F j * a 0‖ ≤
        E * (‖a j.succ‖ + 2 * |τ| * ‖a 0‖) := mul_le_mul hE h1 (norm_nonneg _) hE0
    have h3 : ‖habCGOExp τ F x‖ * ‖a 0‖ ≤ E * ‖a 0‖ :=
      mul_le_mul_of_nonneg_right hE (norm_nonneg _)
    have h4 := mul_le_mul hχ h2 (by positivity) hM
    have h5 := mul_le_mul (hg j) h3 (by positivity) hM
    nlinarith [norm_nonneg (a 0)]
  have hd : ∑ k, ‖diagW (valW τ) a k‖ =
      (4 + 6 * |τ|) * ‖a 0‖ + ‖a 1‖ + ‖a 2‖ + ‖a 3‖ := by
    rw [Fin.sum_univ_four]
    simp only [diagW_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have e1 : (1 : Fin 4) = Fin.succ 0 := rfl
    have e2 : (2 : Fin 4) = Fin.succ 1 := rfl
    have e3 : (3 : Fin 4) = Fin.succ 2 := rfl
    rw [e1, e2, e3, valW_zero, valW_succ, valW_succ, valW_succ, abs_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 + 6 * |τ|)]
    ring
  have hsum := sum_norm_le_two_norm (diagW (valW τ) a)
  rw [hd] at hsum
  refine (norm_le_sum_E4C _).trans ?_
  rw [Fin.sum_univ_four]
  have e1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have e2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have e3 : (3 : Fin 4) = Fin.succ 2 := rfl
  have hME : 0 ≤ M * E := mul_nonneg hM hE0
  rw [e1, e2, e3] at hsum ⊢
  calc _ ≤ M * E * ‖a 0‖ + M * E * (‖a (Fin.succ 0)‖ + (1 + 2 * |τ|) * ‖a 0‖) +
        M * E * (‖a (Fin.succ 1)‖ + (1 + 2 * |τ|) * ‖a 0‖) +
        M * E * (‖a (Fin.succ 2)‖ + (1 + 2 * |τ|) * ‖a 0‖) :=
        add_le_add (add_le_add (add_le_add c0 (cj 0)) (cj 1)) (cj 2)
    _ = M * E * ((4 + 6 * |τ|) * ‖a 0‖ + ‖a (Fin.succ 0)‖ + ‖a (Fin.succ 1)‖ +
        ‖a (Fin.succ 2)‖) := by ring
    _ ≤ M * E * (2 * ‖diagW (valW τ) a‖) := mul_le_mul_of_nonneg_left hsum hME
    _ = _ := by ring

variable {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) {L ρ : ℝ} (hρ : ∀ x ∈ boxSetND b3 L, ‖x‖ ≤ ρ)

include hc hρ in
/-- **The split bound.** `‖cutExpL J‖ ≤ 2 M e^{|τ|ρ} ‖diag(4 + 6|τ|, 1, 1, 1) J‖`. -/
theorem norm_cutExpL_le_diag (J : Lp E4C 2 (μBox3 L)) :
    ‖cutExpL τ F hc hρ J‖ ≤ 2 * (M * Real.exp (|τ| * ρ)) * ‖diagL (valW τ) (μBox3 L) J‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ boxSetND b3 L := ae_restrict_mem (measurableSet_boxSetND b3 L)
  filter_upwards [cutExpL_ae τ F hc hρ J, ContinuousLinearMap.coeFn_compLpL (p := 2)
    (μ := μBox3 L) (diagW (valW τ)) J, hbox] with x h1 h2 hx
  rw [h1, h2]
  exact norm_cutExpVec_le_diag τ F hc (hρ x hx) (J x)

end Diag

/-! ## Section 3: conjugation -/

section Conj

/-- Coordinatewise conjugation on `ℂ⁴`, an antilinear isometry. -/
def conjE4 : E4C →L⋆[ℂ] E4C :=
  LinearMap.mkContinuous
    { toFun := fun a => WithLp.toLp 2 (fun k => conj (a k))
      map_add' := fun a b => by
        refine PiLp.ext fun k => ?_
        simp only [PiLp.add_apply, map_add]
      map_smul' := fun c a => by
        refine PiLp.ext fun k => ?_
        simp only [PiLp.smul_apply, smul_eq_mul, map_mul] }
    1 fun a => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [Complex.norm_conj, le_refl]

@[simp]
theorem conjE4_apply (a : E4C) (k : Fin 4) : conjE4 a k = conj (a k) :=
  rfl

theorem norm_conjE4 (a : E4C) : ‖conjE4 a‖ = ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [conjE4_apply, Complex.norm_conj]

variable {μ : Measure R3}

/-- Pointwise conjugation on `L²(μ; ℂ⁴)`. -/
abbrev conjLp (μ : Measure R3) : Lp E4C 2 μ →L⋆[ℂ] Lp E4C 2 μ := conjE4.compLpL 2 μ

theorem conjLp_ae (J : Lp E4C 2 μ) : ∀ᵐ x ∂μ, conjLp μ J x = conjE4 (J x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

theorem norm_conjLp (J : Lp E4C 2 μ) : ‖conjLp μ J‖ = ‖J‖ := by
  refine le_antisymm ?_ ?_
  · refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    filter_upwards [conjLp_ae J] with x hx
    rw [hx, norm_conjE4, one_mul]
  · refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    filter_upwards [conjLp_ae J] with x hx
    rw [hx, norm_conjE4, one_mul]

/-- Conjugation of the weights, an antilinear map with `starW k = star k`. -/
abbrev starW : Weights →L⋆[ℂ] Weights :=
  (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.compLpL 2 circleMeasure

theorem starW_eq (k : Weights) : starW k = star k := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := circleMeasure)
    (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap k, Lp.coeFn_star k] with x h1 h2
  rw [h1, h2]; rfl

theorem inner_starW (f g : Weights) : ⟪starW f, starW g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := circleMeasure)
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap f,
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := circleMeasure)
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap g] with x h1 h2
  rw [h1, h2]
  simp only [ContinuousLinearEquiv.coe_coe, starL_apply, RCLike.inner_apply, RCLike.star_def,
    Complex.conj_conj]
  ring

theorem orthonormal_starW {n : ℕ} {v : Fin n → Weights} (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun j => starW (v j)) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  rw [inner_starW, hv j i]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `conjOp Y = conjLp ∘ Y ∘ starW`, complex-linear. -/
abbrev conjOp (Y : Weights →L[ℂ] Lp E4C 2 μ) : Weights →L[ℂ] Lp E4C 2 μ :=
  (conjLp μ).comp (Y.comp starW)

theorem norm_conjOp_apply (Y : Weights →L[ℂ] Lp E4C 2 μ) (k : Weights) :
    ‖conjOp Y k‖ = ‖Y (star k)‖ := by
  rw [comp_apply, comp_apply, norm_conjLp, starW_eq]

/-- **`conjOp` keeps the Bessel bound.** -/
theorem besselBound_conjOp {Y : Weights →L[ℂ] Lp E4C 2 μ} {M : ℝ} (hY : BesselBound Y M) :
    BesselBound (conjOp Y) M := by
  intro n v hv
  have h := hY n _ (orthonormal_starW hv)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h
  rw [norm_conjOp_apply, starW_eq]

end Conj

/-! ## Section 4: the box realisation `ψ ↦ (Φ ψ, DΦ ψ)|_{Q_L}` -/

section BoxJoin

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- `c ↦ c eₖ`, `ℂ → ℂ⁴`. -/
abbrev singleL (k : Fin 4) : ℂ →L[ℂ] E4C := (1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single k (1 : ℂ))

theorem sum_singleL_apply (c : Fin 4 → ℂ) (j : Fin 4) : (∑ k, singleL k (c k)) j = c j := by
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp

variable (L4 : Fin 4 → X →L[ℂ] L2) (L : ℝ)

/-- The pointwise join `x ↦ (L₀ ψ x, …, L₃ ψ x)`. -/
def boxJoinFun (ψ : X) (x : R3) : E4C := ∑ k, singleL k ((L4 k ψ : R3 → ℂ) x)

theorem boxJoinFun_apply (ψ : X) (x : R3) (j : Fin 4) :
    boxJoinFun L4 ψ x j = (L4 j ψ : R3 → ℂ) x :=
  sum_singleL_apply _ j

theorem memLp_boxJoinFun (ψ : X) : MemLp (boxJoinFun L4 ψ) 2 (μBox3 L) := by
  have h : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      MemLp (fun x => singleL k ((L4 k ψ : R3 → ℂ) x)) 2 (μBox3 L) := fun k _ =>
    (singleL k).comp_memLp' ((Lp.memLp (L4 k ψ)).restrict _)
  have := memLp_finsetSum' Finset.univ h
  refine this.congr_norm ?_ ?_
  · exact this.aestronglyMeasurable.congr (Eventually.of_forall fun x => by simp [boxJoinFun])
  · exact Eventually.of_forall fun x => by simp [boxJoinFun]

theorem norm_le_of_ae_eq_restrict {s : Set R3} (u : Lp ℂ 2 (volume.restrict s)) (g : L2)
    (h : ∀ᵐ x ∂(volume.restrict s), u x = g x) : ‖u‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
  exact (eLpNorm_congr_ae h).le.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- The join as a linear map into `L²(Q_L; ℂ⁴)`. -/
def boxJoinLin : X →ₗ[ℂ] Lp E4C 2 (μBox3 L) where
  toFun ψ := (memLp_boxJoinFun L4 L ψ).toLp _
  map_add' ψ φ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_boxJoinFun L4 L (ψ + φ)).coeFn_toLp,
      (memLp_boxJoinFun L4 L ψ).coeFn_toLp, (memLp_boxJoinFun L4 L φ).coeFn_toLp,
      Lp.coeFn_add ((memLp_boxJoinFun L4 L ψ).toLp _) ((memLp_boxJoinFun L4 L φ).toLp _),
      ae_restrict_of_ae (ae_all_iff.2 fun k => Lp.coeFn_add (L4 k ψ) (L4 k φ))]
      with x h1 h2 h3 h4 h5
    rw [h4, Pi.add_apply, h1, h2, h3]
    refine PiLp.ext fun j => ?_
    rw [PiLp.add_apply, boxJoinFun_apply, boxJoinFun_apply, boxJoinFun_apply, map_add,
      h5 j, Pi.add_apply]
  map_smul' c ψ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_boxJoinFun L4 L (c • ψ)).coeFn_toLp,
      (memLp_boxJoinFun L4 L ψ).coeFn_toLp, Lp.coeFn_smul c ((memLp_boxJoinFun L4 L ψ).toLp _),
      ae_restrict_of_ae (ae_all_iff.2 fun k => Lp.coeFn_smul c (L4 k ψ))] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h3, Pi.smul_apply, h1, h2]
    refine PiLp.ext fun j => ?_
    rw [PiLp.smul_apply, boxJoinFun_apply, boxJoinFun_apply, map_smul, h4 j, Pi.smul_apply]

theorem boxJoinLin_ae (ψ : X) :
    ∀ᵐ x ∂(μBox3 L), ∀ j, boxJoinLin L4 L ψ x j = (L4 j ψ : R3 → ℂ) x := by
  filter_upwards [(memLp_boxJoinFun L4 L ψ).coeFn_toLp] with x hx j
  change ((memLp_boxJoinFun L4 L ψ).toLp _ : Lp E4C 2 (μBox3 L)) x j = _
  rw [hx, boxJoinFun_apply]

theorem norm_proj_boxJoinLin_le (ψ : X) (k : Fin 4) :
    ‖projL (μBox3 L) k (boxJoinLin L4 L ψ)‖ ≤ ‖L4 k ψ‖ := by
  refine norm_le_of_ae_eq_restrict _ _ ?_
  filter_upwards [projL_ae k (boxJoinLin L4 L ψ), boxJoinLin_ae L4 L ψ] with x h1 h2
  rw [h1, h2 k]

theorem norm_boxJoinLin_le (ψ : X) : ‖boxJoinLin L4 L ψ‖ ≤ (∑ k, ‖L4 k‖) * ‖ψ‖ := by
  refine (norm_le_sum_proj _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => (norm_proj_boxJoinLin_le L4 L ψ k).trans ((L4 k).le_opNorm ψ)

/-- **The box join** `ψ ↦ (L₀ψ, …, L₃ψ)|_{Q_L} ∈ L²(Q_L; ℂ⁴)`. -/
def boxJoin : X →L[ℂ] Lp E4C 2 (μBox3 L) :=
  (boxJoinLin L4 L).mkContinuous (∑ k, ‖L4 k‖) (norm_boxJoinLin_le L4 L)

theorem boxJoin_ae (ψ : X) :
    ∀ᵐ x ∂(μBox3 L), ∀ j, boxJoin L4 L ψ x j = (L4 j ψ : R3 → ℂ) x :=
  boxJoinLin_ae L4 L ψ

theorem norm_proj_boxJoin_le (ψ : X) (k : Fin 4) :
    ‖projL (μBox3 L) k (boxJoin L4 L ψ)‖ ≤ ‖L4 k ψ‖ :=
  norm_proj_boxJoinLin_le L4 L ψ k

end BoxJoin

/-! ## Section 5: a cut-off equal to `1` on the box, and its realisation pieces -/

section BoxPiece

variable {τ : ℝ} {F : HabFrame} {L : ℝ}

/-- A smooth bump, `1` on `‖x‖ ≤ 3L/2 ⊇ Q_L`, supported in `‖x‖ < 3L`. -/
def boxBump (hL : 0 < L) : ContDiffBump (0 : R3) :=
  ⟨3 * L / 2, 3 * L, by positivity, by linarith⟩

theorem boxBump_eq_one (hL : 0 < L) {x : R3} (hx : x ∈ boxSetND b3 L) : boxBump hL x = 1 :=
  (boxBump hL).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_of_mem_box hx)

theorem abs_boxBump_le (hL : 0 < L) (x : R3) : |boxBump hL x| ≤ 1 := by
  rw [abs_of_nonneg (boxBump hL).nonneg]; exact (boxBump hL).le_one

/-- `P` with its cut-off replaced by `boxBump` (same realisation `Φ, DΦ`). -/
def boxPiece (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ) (hL : 0 < L) : PieceData τ F where
  Φ := P.Φ
  DΦ := P.DΦ
  hΦ := P.hΦ
  hD := P.hD
  η := boxBump hL
  hη := (boxBump hL).contDiff
  hηc := (boxBump hL).hasCompactSupport
  Lφ := (hR.2.2.1 (fun x => ((boxBump hL x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (boxBump hL).continuous)
    ((boxBump hL).hasCompactSupport.comp_left Complex.ofReal_zero)).choose
  Ld i := (hR.2.2.2.1 (unitE i) (fun x => ((boxBump hL x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (boxBump hL).continuous)
    ((boxBump hL).hasCompactSupport.comp_left Complex.ofReal_zero)).choose
  hLφ := (hR.2.2.1 (fun x => ((boxBump hL x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (boxBump hL).continuous)
    ((boxBump hL).hasCompactSupport.comp_left Complex.ofReal_zero)).choose_spec
  hLd i := (hR.2.2.2.1 (unitE i) (fun x => ((boxBump hL x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (boxBump hL).continuous)
    ((boxBump hL).hasCompactSupport.comp_left Complex.ofReal_zero)).choose_spec

/-- The four realisation pieces `(Lφ, Ld₀, Ld₁, Ld₂)` of a piece datum. -/
def pieces4 (P : PieceData τ F) : Fin 4 → HabXDotSp τ F →L[ℂ] L2 := Fin.cases P.Lφ P.Ld

end BoxPiece

/-! ## Section 6: the complex-linear jets dominating the two CGO sizes -/

section Jets

variable {τ : ℝ} (hτ : τ ≠ 0) {F : HabFrame} {e3 : R3} (he3 : ‖e3‖ = 1) {L : ℝ} (hL : 0 < L)

/-- The constant `4 M e^{|τ| 3L/2}`. -/
def jetC (τ M L : ℝ) : ℝ := 4 * (M * Real.exp (|τ| * (3 * L / 2)))

theorem jetC_nonneg {τ M L : ℝ} (hM : 0 ≤ M) : 0 ≤ jetC τ M L := by
  unfold jetC; positivity

/-- **The medium-1 jet** `α = 4Me^{|τ|ρ} · diag(valW) ∘ (planeJet − boxJoin ∘ 𝒜 ∘ C)`. -/
def alphaJ (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ) (M : ℝ)
    (C : Weights →L[ℂ] L2) : Weights →L[ℂ] Lp E4C 2 (μBox3 L) :=
  ((jetC τ M L : ℝ) : ℂ) • (diagL (valW τ) (μBox3 L) ∘L planeJet τ F he3 L -
    diagL (valW τ) (μBox3 L) ∘L boxJoin (pieces4 (boxPiece P hR hL)) L ∘L opAL hτ F ∘L C)

/-- **The medium-2 jet** (complex-linear in `k`, although `B k` is antilinear):
`β = 4Me^{|τ|ρ} · (conjOp (diag ∘ planeJet_{−F}) − diag ∘ boxJoin ∘ 𝒜 ∘ C)`. -/
def betaJ (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ) (M : ℝ)
    (C : Weights →L[ℂ] L2) : Weights →L[ℂ] Lp E4C 2 (μBox3 L) :=
  ((jetC τ M L : ℝ) : ℂ) • (conjOp (diagL (valW τ) (μBox3 L) ∘L planeJet τ F.neg he3 L) -
    diagL (valW τ) (μBox3 L) ∘L boxJoin (pieces4 (boxPiece P hR hL)) L ∘L opAL hτ F ∘L C)

theorem hρ_box : ∀ x ∈ boxSetND b3 L, ‖x‖ ≤ 3 * L / 2 :=
  fun _ hx => norm_le_of_mem_box hx

/-- On the box, the box join of `ψ` is `(Φ ψ, DΦ_m ψ)`. -/
theorem boxJoin_boxPiece_ae (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ) (ψ : HabXDotSp τ F) :
    ∀ᵐ x ∂(μBox3 L), boxJoin (pieces4 (boxPiece P hR hL)) L ψ x 0 = P.Φ ψ x ∧
      ∀ m : Fin 3, boxJoin (pieces4 (boxPiece P hR hL)) L ψ x m.succ = P.DΦ (unitE m) ψ x := by
  have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ boxSetND b3 L := ae_restrict_mem (measurableSet_boxSetND b3 L)
  filter_upwards [boxJoin_ae (pieces4 (boxPiece P hR hL)) L ψ, hbox,
    ae_restrict_of_ae ((boxPiece P hR hL).hLφ ψ),
    ae_restrict_of_ae (ae_all_iff.2 fun i => (boxPiece P hR hL).hLd i ψ)] with x h1 hx h2 h3
  have h1' : ((boxPiece P hR hL).η x : ℂ) = 1 := by
    change ((boxBump hL x : ℝ) : ℂ) = 1; rw [boxBump_eq_one hL hx]; simp
  refine ⟨?_, fun m => ?_⟩
  · rw [h1 0]; change ((boxPiece P hR hL).Lφ ψ : R3 → ℂ) x = _; rw [h2, h1', one_mul]; rfl
  · rw [h1 m.succ]; change ((boxPiece P hR hL).Ld m ψ : R3 → ℂ) x = _; rw [h3 m, h1', one_mul]; rfl

variable {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M)

/-- **`A ≤ ‖α ·‖`.** The medium-1 cut CGO size at `z = C g` is at most `‖alphaJ C g‖`. -/
theorem cgoCutNorm_le_alphaJ (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ)
    (C : Weights →L[ℂ] L2) (g : Weights) :
    cgoCutNorm hτ hR he3 hL hc (C g) g ≤ ‖alphaJ hτ he3 hL P hR M C g‖ := by
  set J := planeJet τ F he3 L g - boxJoin (pieces4 (boxPiece P hR hL)) L (opAL hτ F (C g))
  have hJ : ∀ᵐ x ∂(μBox3 L),
      J x 0 = planeFun (circleFreq τ F e3) circleMeasure g x - P.Φ (opA hτ F (C g)) x ∧
      ∀ m : Fin 3, J x m.succ = fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x
        (unitE m) - P.DΦ (unitE m) (opA hτ F (C g)) x := by
    filter_upwards [Lp.coeFn_sub (planeJet τ F he3 L g)
        (boxJoin (pieces4 (boxPiece P hR hL)) L (opAL hτ F (C g))),
      planeJet_apply_ae τ F he3 L g, boxJoin_boxPiece_ae hL P hR (opAL hτ F (C g))]
      with x h1 h2 h3
    refine ⟨?_, fun m => ?_⟩
    · rw [h1, Pi.sub_apply, PiLp.sub_apply, h2.1, h3.1]; rfl
    · rw [h1, Pi.sub_apply, PiLp.sub_apply, h2.2 m, h3.2 m]; rfl
  have h1 := cgoCutNorm_le_cutExpL hτ hR he3 hL hc (hρ_box (L := L)) (C g) g J hJ
  have h2 := norm_cutExpL_le_diag τ F hc (hρ_box (L := L)) J
  have hM := hc.nonneg
  have e : alphaJ hτ he3 hL P hR M C g = ((jetC τ M L : ℝ) : ℂ) • diagL (valW τ) (μBox3 L) J := by
    simp only [alphaJ, J, smul_apply, sub_apply, comp_apply, map_sub]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (jetC_nonneg hM)]
  unfold jetC
  nlinarith [norm_nonneg (diagL (valW τ) (μBox3 L) J)]

theorem diagW_conjE4 (w : Fin 4 → ℝ) (a : E4C) : diagW w (conjE4 a) = conjE4 (diagW w a) := by
  refine PiLp.ext fun k => ?_
  simp only [diagW_apply, conjE4_apply, map_mul, Complex.conj_ofReal]

theorem conjE4_conjE4 (a : E4C) : conjE4 (conjE4 a) = a := by
  refine PiLp.ext fun k => ?_
  simp only [conjE4_apply, Complex.conj_conj]

/-- **`B ≤ ‖β ·‖`.** The medium-2 cut CGO size (frame `−F`, realisation `conj Φ`, at
`(star (C k), star k)`) is at most `‖betaJ C k‖`. -/
theorem cgoCutNorm_conj_le_betaJ (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ)
    (C : Weights →L[ℂ] L2) (k : Weights) :
    cgoCutNorm hτ (habRealise6_conj hR) he3 hL hc (star (C k)) (star k) ≤
      ‖betaJ hτ he3 hL P hR M C k‖ := by
  set b := boxJoin (pieces4 (boxPiece P hR hL)) L (opAL hτ F (C k))
  set J := planeJet τ F.neg he3 L (star k) - conjLp (μBox3 L) b
  have hJ : ∀ᵐ x ∂(μBox3 L),
      J x 0 = planeFun (circleFreq τ F.neg e3) circleMeasure ((star k : Weights) : ℝ → ℂ) x -
        conjReal P.Φ (opA hτ F.neg (star (C k))) x ∧
      ∀ m : Fin 3, J x m.succ = fderiv ℝ (planeFun (circleFreq τ F.neg e3) circleMeasure
        ((star k : Weights) : ℝ → ℂ)) x (unitE m) -
          conjRealD P.DΦ (unitE m) (opA hτ F.neg (star (C k))) x := by
    filter_upwards [Lp.coeFn_sub (planeJet τ F.neg he3 L (star k)) (conjLp (μBox3 L) b),
      planeJet_apply_ae τ F.neg he3 L (star k), conjLp_ae b,
      boxJoin_boxPiece_ae hL P hR (opAL hτ F (C k))] with x h1 h2 h3 h4
    refine ⟨?_, fun m => ?_⟩
    · rw [conjReal_opA_star hτ, h1, Pi.sub_apply, PiLp.sub_apply, h2.1, h3, conjE4_apply, h4.1]
      rfl
    · rw [conjRealD_opA_star hτ, h1, Pi.sub_apply, PiLp.sub_apply, h2.2 m, h3, conjE4_apply,
        h4.2 m]
      rfl
  have h1 := cgoCutNorm_le_cutExpL hτ (habRealise6_conj hR) he3 hL hc (hρ_box (L := L))
    (star (C k)) (star k) J hJ
  have h2 := norm_cutExpL_le_diag τ F.neg hc (hρ_box (L := L)) J
  have hM := hc.nonneg
  -- `‖diag J‖ ≤ ‖β' k‖`: pointwise `β' k = conj (diag J)`
  set β' := conjOp (diagL (valW τ) (μBox3 L) ∘L planeJet τ F.neg he3 L) -
    diagL (valW τ) (μBox3 L) ∘L boxJoin (pieces4 (boxPiece P hR hL)) L ∘L opAL hτ F ∘L C
  have h3 : ‖diagL (valW τ) (μBox3 L) J‖ ≤ ‖β' k‖ := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    have hp : β' k = conjLp (μBox3 L) (diagL (valW τ) (μBox3 L) (planeJet τ F.neg he3 L (star k))) -
        diagL (valW τ) (μBox3 L) b := by
      simp only [β', sub_apply, comp_apply, starW_eq, b]
    rw [hp]
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μBox3 L) (diagW (valW τ)) J,
      Lp.coeFn_sub (planeJet τ F.neg he3 L (star k)) (conjLp (μBox3 L) b), conjLp_ae b,
      Lp.coeFn_sub (conjLp (μBox3 L) (diagL (valW τ) (μBox3 L) (planeJet τ F.neg he3 L (star k))))
        (diagL (valW τ) (μBox3 L) b),
      conjLp_ae (diagL (valW τ) (μBox3 L) (planeJet τ F.neg he3 L (star k))),
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μBox3 L) (diagW (valW τ))
        (planeJet τ F.neg he3 L (star k)),
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μBox3 L) (diagW (valW τ)) b]
      with x e1 e2 e3 e4 e5 e6 e7
    rw [e1, e4, Pi.sub_apply, e5, e6, e7, one_mul, e2, Pi.sub_apply, e3]
    rw [← norm_conjE4 (diagW (valW τ) _), map_sub, map_sub, diagW_conjE4, conjE4_conjE4]
  have e : betaJ hτ he3 hL P hR M C k = ((jetC τ M L : ℝ) : ℂ) • β' k := by
    simp only [betaJ, β', smul_apply]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (jetC_nonneg hM)]
  unfold jetC
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (M * Real.exp (|τ| * (3 * L / 2))))
  nlinarith [norm_nonneg (diagL (valW τ) (μBox3 L) J)]

end Jets

/-! ## Section 7: the Bessel bounds of the two jets (R4) -/

section Bessel

variable {τ : ℝ} (hτ : τ ≠ 0) {F : HabFrame} {e3 : R3} (he3 : ‖e3‖ = 1) {L : ℝ} (hL : 0 < L)

theorem sum_valW_sq_mul (A B : ℝ) :
    ∑ k, valW τ k ^ 2 * (Fin.cases A (fun _ : Fin 3 => B) k : ℝ) = (4 + 6 * |τ|) ^ 2 * A + 3 * B := by
  rw [Fin.sum_univ_four]
  have e1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have e2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have e3 : (3 : Fin 4) = Fin.succ 2 := rfl
  rw [e1, e2, e3]
  simp only [valW_zero, valW_succ, Fin.cases_zero, Fin.cases_succ]
  ring

variable (τ F) in
/-- `‖diag(valW) ∘ planeJet‖²_{𝔖₂} ≤ ((4 + 6|τ|)² + 27τ²) |Q_L|` (any frame). -/
theorem besselBound_diag_planeJet :
    BesselBound (diagL (valW τ) (μBox3 L) ∘L planeJet τ F he3 L)
      (((4 + 6 * |τ|) ^ 2 + 27 * τ ^ 2) * (μBox3 L).real Set.univ) := by
  have h := besselBound_diagL_comp (valW τ) (A := planeJet τ F he3 L)
    (M := Fin.cases ((μBox3 L).real Set.univ) (fun _ : Fin 3 => 9 * τ ^ 2 * (μBox3 L).real Set.univ))
    (fun k => by
      refine Fin.cases ?_ (fun m => ?_) k
      · exact besselBound_planeJet_val τ F he3 L
      · exact besselBound_planeJet_grad τ F he3 L m)
  refine besselBound_mono h (le_of_eq ?_)
  rw [sum_valW_sq_mul]; ring

/-- `‖diag(valW) ∘ boxJoin ∘ 𝒜 ∘ C‖²_{𝔖₂} ≤ ((4 + 6|τ|)² a² + 3 b²) M_C` for
`‖Lφ 𝒜‖ ≤ a`, `‖Ld_i 𝒜‖ ≤ b`. -/
theorem besselBound_diag_box (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ)
    {C : Weights →L[ℂ] L2} {MC : ℝ} (hC : BesselBound C MC) {a b : ℝ}
    (ha : ‖(boxPiece P hR hL).Lφ ∘L opAL hτ F‖ ≤ a)
    (hb : ∀ i, ‖(boxPiece P hR hL).Ld i ∘L opAL hτ F‖ ≤ b) :
    BesselBound (diagL (valW τ) (μBox3 L) ∘L boxJoin (pieces4 (boxPiece P hR hL)) L ∘L
      opAL hτ F ∘L C) (((4 + 6 * |τ|) ^ 2 * a ^ 2 + 3 * b ^ 2) * MC) := by
  have hMC := besselBound_nonneg hC
  have hk : ∀ k, BesselBound (projL (μBox3 L) k ∘L (boxJoin (pieces4 (boxPiece P hR hL)) L ∘L
      opAL hτ F ∘L C)) ((Fin.cases (a ^ 2) (fun _ : Fin 3 => b ^ 2) k : ℝ) * MC) := fun k => by
    have h := besselBound_of_norm_le (A := projL (μBox3 L) k ∘L
      (boxJoin (pieces4 (boxPiece P hR hL)) L ∘L opAL hτ F ∘L C)) hC (norm_nonneg
        (pieces4 (boxPiece P hR hL) k ∘L opAL hτ F)) fun g => by
      simp only [comp_apply]
      exact (norm_proj_boxJoin_le _ L _ k).trans ((pieces4 (boxPiece P hR hL) k ∘L opAL hτ F).le_opNorm
        (C g))
    refine besselBound_mono h (mul_le_mul_of_nonneg_right ?_ hMC)
    refine Fin.cases ?_ (fun i => ?_) k
    · exact pow_le_pow_left₀ (norm_nonneg _) ha 2
    · exact pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
  refine besselBound_mono (besselBound_diagL_comp (valW τ) hk) (le_of_eq ?_)
  rw [Fin.sum_univ_four]
  have e1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have e2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have e3 : (3 : Fin 4) = Fin.succ 2 := rfl
  rw [e1, e2, e3]
  simp only [valW_zero, valW_succ, Fin.cases_zero, Fin.cases_succ]
  ring

/-- The Bessel constant of a jet: `2((4+6|τ|)² + 27τ²)|Q| + 2((4+6|τ|)² a² + 3b²) M_C`. -/
def jetK (τ Q a b MC : ℝ) : ℝ :=
  2 * (((4 + 6 * |τ|) ^ 2 + 27 * τ ^ 2) * Q) + 2 * (((4 + 6 * |τ|) ^ 2 * a ^ 2 + 3 * b ^ 2) * MC)

/-- **R4, medium 1.** `‖α‖²_{𝔖₂} ≤ (4Me^{|τ|ρ})² jetK`. -/
theorem besselBound_alphaJ (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ) (M : ℝ)
    {C : Weights →L[ℂ] L2} {MC : ℝ} (hC : BesselBound C MC) {a b : ℝ}
    (ha : ‖(boxPiece P hR hL).Lφ ∘L opAL hτ F‖ ≤ a)
    (hb : ∀ i, ‖(boxPiece P hR hL).Ld i ∘L opAL hτ F‖ ≤ b) :
    BesselBound (alphaJ hτ he3 hL P hR M C)
      (jetC τ M L ^ 2 * jetK τ ((μBox3 L).real Set.univ) a b MC) := by
  have h := besselBound_smul (besselBound_sub (besselBound_diag_planeJet τ F he3 (L := L))
    (besselBound_diag_box hτ hL P hR hC ha hb)) ((jetC τ M L : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- **R4, medium 2.** `‖β‖²_{𝔖₂} ≤ (4Me^{|τ|ρ})² jetK`. -/
theorem besselBound_betaJ (P : PieceData τ F) (hR : HabRealise6 τ F P.Φ P.DΦ) (M : ℝ)
    {C : Weights →L[ℂ] L2} {MC : ℝ} (hC : BesselBound C MC) {a b : ℝ}
    (ha : ‖(boxPiece P hR hL).Lφ ∘L opAL hτ F‖ ≤ a)
    (hb : ∀ i, ‖(boxPiece P hR hL).Ld i ∘L opAL hτ F‖ ≤ b) :
    BesselBound (betaJ hτ he3 hL P hR M C)
      (jetC τ M L ^ 2 * jetK τ ((μBox3 L).real Set.univ) a b MC) := by
  have h := besselBound_smul (besselBound_sub
    (besselBound_conjOp (besselBound_diag_planeJet τ F.neg he3 (L := L)))
    (besselBound_diag_box hτ hL P hR hC ha hb)) ((jetC τ M L : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

end Bessel

end MathlibExt.Analysis.Scattering.W12StabJetBessel3D
