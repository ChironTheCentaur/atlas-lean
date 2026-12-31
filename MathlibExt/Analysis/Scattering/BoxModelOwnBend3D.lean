/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxCurveTaylor3D

/-!
# The inverse launch map in box units is the own-bend frozen model up to `O(x_j)` (K2B-4c)

`BoxCurveTaylor3D.box_taylor_remainder_le` compares `ψ(z, z + diag(s) Δ)` in box units with its
second-order Taylor polynomial at `(z, z)`. Here that polynomial is identified with the frozen
parabola of `LaunchKernelFrozen3D.frozenPsi` at the **own-point bend**, read off the normal part of
`D²ψ(z, z)` on the tangential plane:

* `bil ψ z u v = D²ψ(z,z)((0,u),(0,v))`, the second `y`-derivative at the diagonal, as a
  bilinear map;
* `ownA₁ = −(1/(2a)) bil(e₁,e₁)₀`, `ownA₂ = −(1/(2a)) bil(e₂,e₂)₀`,
  `ownB = −(1/(4a)) (bil(e₁,e₂)₀ + bil(e₂,e₁)₀)`, so that `bendForm ownA₁ ownA₂ ownB` equals
  `−(1/(2a)) bil(Δ',Δ')₀` on tangential `Δ'` (`ownBend_eq`, no symmetry of `D²ψ` needed);
* `box_taylor2_model_le`: with `s = (a t², t, t)`, `a t ≤ 1`, `ψ(z,z) = 0` and `∂_yψ(z,z) = id`,
  `‖diag(s)⁻¹ taylor2 − frozenPsi(own) 0 Δ‖ ≤ 2 t M₂ ‖Δ‖²` (`M₂ ≥ ‖D²ψ(z,z)‖`). The tangential rows
  of `diag(s)⁻¹ ½ bil(D,D)` are `≤ (t/2) M₂ ‖Δ‖²`; in the normal row the tangential-tangential part
  is cancelled exactly by the own bend, and the parts with a `Δ₀` carry `t` (cross terms) or
  `a t² ≤ t` (the `Δ₀²` term). So every non-normal-tangential part carries a factor `t`;
* `box_model_le` (headline, step 1 of `STATEMENT_K2B4C.md`):
  `‖diag(s)⁻¹ ψ(z, z + diag(s) Δ) − frozenPsi(own) 0 Δ‖ ≤ t (2 M₂ ‖Δ‖² + M₃/(2a) ‖Δ‖³)`.

With `t = x_j` and `a = 1/ρ_j` this is the `O(x_j(|Δ|² + |Δ|³))` of the paper answer.
-/

@[expose] public section

noncomputable section

open Set Nat
open scoped Interval
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0 e0_apply bendQ frozenPsi)
open MathlibExt.Analysis.Scattering.BoxCurveTaylor3D (taylor2 box_taylor_remainder_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.BoxModelOwnBend3D

/-- The coordinate vector `eᵢ`. -/
def ei (i : Fin 3) : E3 := EuclideanSpace.single i 1

theorem ei_zero : ei 0 = e0 := rfl

/-- The second `y`-derivative of `ψ` at `(z, z)`, `bil u v = D²ψ(z,z)((0,u),(0,v))`. -/
def bil (ψ : E3 × E3 → E3) (z : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip (ContinuousLinearMap.inr ℝ E3 E3)).comp
    ((fderiv ℝ (fderiv ℝ ψ) (z, z)).comp (ContinuousLinearMap.inr ℝ E3 E3))

theorem bil_apply (ψ : E3 × E3 → E3) (z u v : E3) :
    bil ψ z u v = fderiv ℝ (fderiv ℝ ψ) (z, z) ((0 : E3), u) ((0 : E3), v) := rfl

theorem norm_bil_le (ψ : E3 × E3 → E3) (z u v : E3) :
    ‖bil ψ z u v‖ ≤ ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ * ‖u‖ * ‖v‖ := by
  have he : bil ψ z u v = iteratedFDeriv ℝ 2 ψ (z, z) ![((0 : E3), u), ((0 : E3), v)] := by
    rw [iteratedFDeriv_two_apply, bil_apply]; rfl
  rw [he]
  have h := (iteratedFDeriv ℝ 2 ψ (z, z)).le_opNorm ![((0 : E3), u), ((0 : E3), v)]
  simpa [Fin.prod_univ_two, Prod.norm_def, mul_assoc] using h

/-- Own-point bend coefficients (the own-point freeze at `z`). -/
def ownA₁ (a : ℝ) (ψ : E3 × E3 → E3) (z : E3) : ℝ := -(1 / (2 * a)) * bil ψ z (ei 1) (ei 1) 0
def ownA₂ (a : ℝ) (ψ : E3 × E3 → E3) (z : E3) : ℝ := -(1 / (2 * a)) * bil ψ z (ei 2) (ei 2) 0
def ownB (a : ℝ) (ψ : E3 × E3 → E3) (z : E3) : ℝ :=
  -(1 / (4 * a)) * (bil ψ z (ei 1) (ei 2) 0 + bil ψ z (ei 2) (ei 1) 0)

/-- The tangential part `Δ' = Δ − Δ₀ e₀ = Δ₁ e₁ + Δ₂ e₂`. -/
def tan (Δ : E3) : E3 := Δ - Δ 0 • e0

theorem tan_eq (Δ : E3) : tan Δ = Δ 1 • ei 1 + Δ 2 • ei 2 := by
  ext i; fin_cases i <;> simp [tan, ei, e0_apply]

theorem norm_tan_le (Δ : E3) : ‖tan Δ‖ ≤ ‖Δ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, tan, PiLp.sub_apply, PiLp.smul_apply, e0_apply, smul_eq_mul]
  norm_num
  positivity

theorem abs_apply_le (v : E3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- **The own bend is the normal part of `D²ψ`**: `bendQ(own)(Δ) = −(1/(2a)) bil(Δ',Δ')₀`. -/
theorem ownBend_eq {a : ℝ} (ha : a ≠ 0) (ψ : E3 × E3 → E3) (z Δ : E3) :
    bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ =
      -(1 / (2 * a)) * bil ψ z (tan Δ) (tan Δ) 0 := by
  rw [tan_eq]
  simp only [map_add, map_smul, add_apply, smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [bendQ, MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm, ownA₁, ownA₂,
    ownB]
  field_simp
  ring

/-- `diag(s)⁻¹ v = (v₀/(a t²)) e₀ + (1/t) (v − v₀ e₀)`. -/
theorem diag_inv_split {a t : ℝ} (v : E3) :
    diagLin (fun i => (boxScaleA a t i)⁻¹) v = (v 0 / (a * t ^ 2)) • e0 + t⁻¹ • tan v := by
  ext i; fin_cases i <;> simp [diagLin_apply, boxScaleA, tan, e0_apply, div_eq_inv_mul]

/-- `diag(s) Δ = t Δ' + (a t² Δ₀) e₀`. -/
theorem diag_split {a t : ℝ} (Δ : E3) :
    diagLin (boxScaleA a t) Δ = t • tan Δ + (a * t ^ 2 * Δ 0) • e0 := by
  ext i; fin_cases i <;> simp [diagLin_apply, boxScaleA, tan, e0_apply]

theorem tan_tan (v : E3) : tan (tan v) = tan v := by
  ext i; fin_cases i <;> simp [tan, e0_apply]

theorem tan_e0 : tan e0 = 0 := by
  ext i; fin_cases i <;> simp [tan, e0_apply]

theorem tan_apply_zero (v : E3) : tan v 0 = 0 := by simp [tan, e0_apply]

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

/-- The second-order Taylor polynomial at the diagonal, in launch terms. -/
theorem taylor2_eq (ψ : E3 × E3 → E3) (z D : E3) :
    taylor2 ψ (z, z) ((0 : E3), D) =
      ψ (z, z) + fderiv ℝ ψ (z, z) ((0 : E3), D) + (1 / 2 : ℝ) • bil ψ z D D := by
  simp only [taylor2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, bil_apply]
  norm_num [Nat.factorial]

/-- **The model step.** The second-order polynomial in box units is the frozen parabola at the own
bend up to `2 t M₂ ‖Δ‖²`. -/
theorem box_taylor2_model_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1) (hψ0 : ψ (z, z) = 0)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂) :
    ‖diagLin (fun i => (boxScaleA a t i)⁻¹)
        (taylor2 ψ (z, z) ((0 : E3), diagLin (boxScaleA a t) Δ)) -
      frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ‖ ≤ 2 * t * M₂ * ‖Δ‖ ^ 2 := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  set L := bil ψ z
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hL : ∀ u v, ‖L u v‖ ≤ M₂ * ‖u‖ * ‖v‖ := fun u v =>
    (norm_bil_le ψ z u v).trans (by gcongr)
  rw [taylor2_eq, hψ0, hψ1, zero_add]
  -- the difference is a normal scalar times e₀ plus a tangential vector
  have hsplit : diagLin (fun i => (boxScaleA a t i)⁻¹) (D + (1 / 2 : ℝ) • L D D) -
      frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ =
      ((L D D 0 / (2 * (a * t ^ 2)) + bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ) • e0 +
        (2 * t)⁻¹ • tan (L D D)) := by
    rw [map_add, map_smul, diag_inv_split D, diag_inv_split (L D D)]
    have hD0 : D 0 / (a * t ^ 2) = Δ 0 := by
      rw [hDdef, diagLin_apply]; simp [boxScaleA]; field_simp
    have hDt : t⁻¹ • tan D = tan Δ := by
      rw [hDdef]; ext i
      fin_cases i <;> simp [tan, diagLin_apply, boxScaleA, e0_apply] <;> field_simp
    rw [hD0, hDt]
    simp only [frozenPsi, sub_zero]
    have : Δ = Δ 0 • e0 + tan Δ := by simp [tan]
    conv_rhs => rw [this]
    ext i
    fin_cases i <;> simp [e0_apply, tan, div_eq_inv_mul] <;> ring
  rw [hsplit]
  -- normal scalar: expand L D D with D = t Δ' + (a t² Δ₀) e₀
  have hLDD : L D D = (t ^ 2) • L (tan Δ) (tan Δ) +
      (a * t ^ 3 * Δ 0) • (L (tan Δ) e0 + L e0 (tan Δ)) +
      (a ^ 2 * t ^ 4 * Δ 0 ^ 2) • L e0 e0 := by
    rw [hDdef, diag_split]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_add, smul_smul]
    module
  have hnorm : L D D 0 / (2 * (a * t ^ 2)) + bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ =
      t / 2 * Δ 0 * (L (tan Δ) e0 + L e0 (tan Δ)) 0 + a * t ^ 2 / 2 * Δ 0 ^ 2 * L e0 e0 0 := by
    rw [ownBend_eq ha.ne', hLDD]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [hnorm]
  have hΔ0 := abs_apply_le Δ 0
  have htan := norm_tan_le Δ
  have hX : |(L (tan Δ) e0 + L e0 (tan Δ)) 0| ≤ 2 * M₂ * ‖Δ‖ := by
    refine (abs_apply_le _ 0).trans ((norm_add_le _ _).trans ?_)
    have h1 := hL (tan Δ) e0; have h2 := hL e0 (tan Δ)
    rw [norm_e0] at h1 h2
    nlinarith [norm_nonneg (tan Δ)]
  have hY : |L e0 e0 0| ≤ M₂ := by
    have := hL e0 e0; rw [norm_e0] at this; linarith [abs_apply_le (L e0 e0) 0]
  have hT : ‖tan (L D D)‖ ≤ M₂ * t ^ 2 * ‖Δ‖ ^ 2 := by
    have hs : ∀ i, |boxScaleA a t i| ≤ t := by
      intro i
      fin_cases i <;>
        simp [boxScaleA, abs_of_pos ht, abs_of_pos (by positivity : 0 < a * t ^ 2)]
      nlinarith
    have hD : ‖D‖ ≤ t * ‖Δ‖ := BoxCurveTaylor3D.norm_diagLin_le hs Δ
    calc ‖tan (L D D)‖ ≤ ‖L D D‖ := norm_tan_le _
      _ ≤ M₂ * ‖D‖ * ‖D‖ := hL D D
      _ ≤ M₂ * (t * ‖Δ‖) * (t * ‖Δ‖) := by gcongr
      _ = M₂ * t ^ 2 * ‖Δ‖ ^ 2 := by ring
  have hnΔ := norm_nonneg Δ
  calc ‖(t / 2 * Δ 0 * (L (tan Δ) e0 + L e0 (tan Δ)) 0 + a * t ^ 2 / 2 * Δ 0 ^ 2 * L e0 e0 0) • e0
        + (2 * t)⁻¹ • tan (L D D)‖
      ≤ |t / 2 * Δ 0 * (L (tan Δ) e0 + L e0 (tan Δ)) 0 + a * t ^ 2 / 2 * Δ 0 ^ 2 * L e0 e0 0|
        + (2 * t)⁻¹ * ‖tan (L D D)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < (2 * t)⁻¹)]
    _ ≤ (t / 2 * ‖Δ‖ * (2 * M₂ * ‖Δ‖) + a * t ^ 2 / 2 * ‖Δ‖ ^ 2 * M₂) +
        (2 * t)⁻¹ * (M₂ * t ^ 2 * ‖Δ‖ ^ 2) := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_pos (by positivity : 0 < t / 2), abs_of_pos (by positivity : 0 < a * t ^ 2 / 2)]
        gcongr
    _ ≤ 2 * t * M₂ * ‖Δ‖ ^ 2 := by
        have : a * t ^ 2 ≤ t := by nlinarith
        field_simp
        nlinarith [mul_nonneg hM₀ (sq_nonneg ‖Δ‖),
          mul_nonneg (mul_nonneg hM₀ (sq_nonneg ‖Δ‖)) ht.le]

/-- **K2B-4c step 1 (headline).** The inverse launch map in box units is the frozen parabola at
the own-point bend up to `t (2 M₂ ‖Δ‖² + M₃/(2a) ‖Δ‖³)`. -/
theorem box_model_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1) (hψ0 : ψ (z, z) = 0)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) :
    ‖diagLin (fun i => (boxScaleA a t i)⁻¹) (ψ (z, z + diagLin (boxScaleA a t) Δ)) -
      frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ‖ ≤
      t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) := by
  have h1 := box_taylor_remainder_le ha ht hat hψ hM₃
  have h2 := box_taylor2_model_le (Δ := Δ) ha ht hat hψ0 hψ1 hM₂
  rw [map_sub] at h1
  calc _ = ‖(diagLin (fun i => (boxScaleA a t i)⁻¹) (ψ (z, z + diagLin (boxScaleA a t) Δ)) -
          diagLin (fun i => (boxScaleA a t i)⁻¹)
            (taylor2 ψ (z, z) ((0 : E3), diagLin (boxScaleA a t) Δ))) +
        (diagLin (fun i => (boxScaleA a t i)⁻¹)
            (taylor2 ψ (z, z) ((0 : E3), diagLin (boxScaleA a t) Δ)) -
          frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ)‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ M₃ / (2 * a) * t * ‖Δ‖ ^ 3 + 2 * t * M₂ * ‖Δ‖ ^ 2 := add_le_add h1 h2
    _ = _ := by ring

/-! ## Step 2: the derivative remainder -/

/-- `D²ψ` is symmetric at a `C²` point, so `bil` is symmetric. -/
theorem bil_symm {ψ : E3 × E3 → E3} {z : E3} (hψ : ContDiffAt ℝ 3 ψ (z, z)) (u v : E3) :
    bil ψ z u v = bil ψ z v u := by
  have h := hψ.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  simp only [bil_apply]
  exact h _ _

/-- The polar form of the bend, `bendPol Δ h = D(bendQ)(Δ) h`. -/
def bendPol (a₁ a₂ b : ℝ) (Δ h : E3) : ℝ :=
  2 * a₁ * Δ 1 * h 1 + 2 * b * (Δ 1 * h 2 + Δ 2 * h 1) + 2 * a₂ * Δ 2 * h 2

theorem hasFDerivAt_bendQ (a₁ a₂ b : ℝ) (Δ : E3) :
    HasFDerivAt (bendQ a₁ a₂ b)
      ((2 * a₁ * Δ 1 + 2 * b * Δ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
        (2 * b * Δ 1 + 2 * a₂ * Δ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) Δ := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := Δ)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := Δ)
  have h := ((((h1.mul h1).const_mul a₁).add (((h1.mul h2).const_mul (2 * b)))).add
    ((h2.mul h2).const_mul a₂))
  convert h using 1
  · ext w; simp [bendQ, MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm]; ring
  · ext w; simp; ring

theorem fderiv_bendQ_apply (a₁ a₂ b : ℝ) (Δ h : E3) :
    fderiv ℝ (bendQ a₁ a₂ b) Δ h = bendPol a₁ a₂ b Δ h := by
  rw [(hasFDerivAt_bendQ a₁ a₂ b Δ).fderiv]
  simp [bendPol]; ring

/-- **The own bend's polar form is the normal part of `D²ψ`** (uses symmetry). -/
theorem ownBendPol_eq {a : ℝ} (ha : a ≠ 0) {ψ : E3 × E3 → E3} {z : E3}
    (hsym : ∀ u v, bil ψ z u v = bil ψ z v u) (Δ h : E3) :
    bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ h =
      -(1 / a) * bil ψ z (tan Δ) (tan h) 0 := by
  rw [tan_eq, tan_eq]
  have h21 := hsym (ei 2) (ei 1)
  simp only [map_add, map_smul, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  simp only [bendPol, ownA₁, ownA₂, ownB, h21]
  field_simp
  ring

/-- **First-order Taylor remainder** with the crude constant `M`. -/
theorem taylor1_remainder_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x y : E} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • y))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + t • y)‖ ≤ M) :
    ‖f (x + y) - (f x + fderiv ℝ f x y)‖ ≤ M * ‖y‖ ^ 2 := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := f) (x := x) (y := y)
    (fun t ht => hf t ht)
  have hs : ∑ k ∈ Finset.range 2, (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y) =
      f x + fderiv ℝ f x y := by
    simp [Finset.sum_range_succ, iteratedFDeriv_one_apply]
  rw [h, hs, add_sub_cancel_left, norm_smul]
  have hpt : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖(1 - t) ^ 1 • iteratedFDeriv ℝ (1 + 1) f (x + t • y) (fun _ => y)‖ ≤ M * ‖y‖ ^ 2 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have h1 : |1 - t| ^ 1 ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have h2 : ‖iteratedFDeriv ℝ 2 f (x + t • y) (fun _ => y)‖ ≤ M * ‖y‖ ^ 2 := by
      calc _ ≤ ‖iteratedFDeriv ℝ 2 f (x + t • y)‖ * ∏ _i : Fin 2, ‖y‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 f (x + t • y)‖ * ‖y‖ ^ 2 := by simp
        _ ≤ M * ‖y‖ ^ 2 := by gcongr; exact hM t htI
    calc |1 - t| ^ 1 * ‖iteratedFDeriv ℝ (1 + 1) f (x + t • y) (fun _ => y)‖
        ≤ 1 * (M * ‖y‖ ^ 2) := by gcongr
      _ = M * ‖y‖ ^ 2 := one_mul _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simp only [sub_zero, abs_one, mul_one] at hI
  simpa using hI

/-- The model part of step 2, split out of `box_model_fderiv_le` so that each proof fits the
default heartbeat budget (the statement of `box_model_fderiv_le` is unchanged). -/
theorem box_model_fderiv_model_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1) (hM₀ : 0 ≤ M₂)
    (hL : ∀ u v, ‖bil ψ z u v‖ ≤ M₂ * ‖u‖ * ‖v‖) (hsym : ∀ u v, bil ψ z u v = bil ψ z v u)
    (h : E3) :
    ‖diagLin (fun i => (boxScaleA a t i)⁻¹) (diagLin (boxScaleA a t) h) +
      diagLin (fun i => (boxScaleA a t i)⁻¹)
        (bil ψ z (diagLin (boxScaleA a t) Δ) (diagLin (boxScaleA a t) h)) -
        (h - bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ h • e0)‖ ≤
      4 * t * M₂ * ‖Δ‖ * ‖h‖ := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  set H := diagLin (boxScaleA a t) h with hHdef
  have hs : ∀ i, |boxScaleA a t i| ≤ t := by
    intro i
    fin_cases i <;>
      simp [boxScaleA, abs_of_pos ht, abs_of_pos (by positivity : 0 < a * t ^ 2)]
    nlinarith
  have hD : ‖D‖ ≤ t * ‖Δ‖ := BoxCurveTaylor3D.norm_diagLin_le hs Δ
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le hs h
  have hat2 : 0 < a * t ^ 2 := by positivity
  set L := bil ψ z
  have hsplit : diagLin (fun i => (boxScaleA a t i)⁻¹) H +
      diagLin (fun i => (boxScaleA a t i)⁻¹) (L D H) -
        (h - bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ h • e0) =
      ((L D H 0 / (a * t ^ 2) + bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ h) • e0 +
        t⁻¹ • tan (L D H)) := by
    have hHh : diagLin (fun i => (boxScaleA a t i)⁻¹) H = h := by
      rw [hHdef]; ext i
      fin_cases i <;> simp [diagLin_apply, boxScaleA] <;> field_simp
    rw [hHh, diag_inv_split (L D H)]
    ext i; fin_cases i <;> simp [e0_apply, tan]
  have hLDH : L D H = (t ^ 2) • L (tan Δ) (tan h) +
      (a * t ^ 3) • (Δ 0 • L e0 (tan h) + h 0 • L (tan Δ) e0) +
      (a ^ 2 * t ^ 4 * Δ 0 * h 0) • L e0 e0 := by
    rw [hDdef, hHdef, diag_split, diag_split]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
    module
  have hnorm : L D H 0 / (a * t ^ 2) + bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ h =
      t * (Δ 0 * L e0 (tan h) 0 + h 0 * L (tan Δ) e0 0) + a * t ^ 2 * Δ 0 * h 0 * L e0 e0 0 := by
    rw [ownBendPol_eq ha.ne' hsym, hLDH]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hΔ0 := abs_apply_le Δ 0
  have hh0 := abs_apply_le h 0
  have htΔ := norm_tan_le Δ
  have hth := norm_tan_le h
  have hnΔ := norm_nonneg Δ
  have hnh := norm_nonneg h
  have hX : |Δ 0 * L e0 (tan h) 0 + h 0 * L (tan Δ) e0 0| ≤ 2 * M₂ * ‖Δ‖ * ‖h‖ := by
    have h1 : |L e0 (tan h) 0| ≤ M₂ * ‖h‖ := by
      have := hL e0 (tan h); rw [norm_e0] at this
      refine (abs_apply_le _ 0).trans (this.trans ?_); nlinarith
    have h2 : |L (tan Δ) e0 0| ≤ M₂ * ‖Δ‖ := by
      have := hL (tan Δ) e0; rw [norm_e0] at this
      refine (abs_apply_le _ 0).trans (this.trans ?_); nlinarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul hΔ0 h1 (abs_nonneg _) hnΔ, mul_le_mul hh0 h2 (abs_nonneg _) hnh]
  have hY : |L e0 e0 0| ≤ M₂ := by
    have := hL e0 e0; rw [norm_e0] at this; linarith [abs_apply_le (L e0 e0) 0]
  have hT : ‖tan (L D H)‖ ≤ M₂ * t ^ 2 * ‖Δ‖ * ‖h‖ := by
    calc ‖tan (L D H)‖ ≤ ‖L D H‖ := norm_tan_le _
      _ ≤ M₂ * ‖D‖ * ‖H‖ := hL D H
      _ ≤ M₂ * (t * ‖Δ‖) * (t * ‖h‖) := by gcongr
      _ = M₂ * t ^ 2 * ‖Δ‖ * ‖h‖ := by ring
  rw [hsplit, hnorm]
  calc _ ≤ |t * (Δ 0 * L e0 (tan h) 0 + h 0 * L (tan Δ) e0 0) + a * t ^ 2 * Δ 0 * h 0 * L e0 e0 0|
        + t⁻¹ * ‖tan (L D H)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < t⁻¹)]
    _ ≤ (t * (2 * M₂ * ‖Δ‖ * ‖h‖) + a * t ^ 2 * ‖Δ‖ * ‖h‖ * M₂) +
        t⁻¹ * (M₂ * t ^ 2 * ‖Δ‖ * ‖h‖) := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos hat2]
        gcongr
    _ ≤ 4 * t * M₂ * ‖Δ‖ * ‖h‖ := by
        have : a * t ^ 2 ≤ t := by nlinarith
        have hp : 0 ≤ M₂ * ‖Δ‖ * ‖h‖ := by positivity
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right this hp]

/-- The remainder part of step 2: `diag(s)⁻¹ R (0, diag(s) h)` for `‖R‖ ≤ M₃ ‖diag(s) Δ‖²`. -/
theorem box_model_fderiv_rem_le {Δ : E3} {a t M₃ : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a * t ≤ 1)
    {R : E3 × E3 →L[ℝ] E3} (hR : ‖R‖ ≤ M₃ * ‖diagLin (boxScaleA a t) Δ‖ ^ 2) (hM₃0 : 0 ≤ M₃)
    (h : E3) :
    ‖diagLin (fun i => (boxScaleA a t i)⁻¹) (R ((0 : E3), diagLin (boxScaleA a t) h))‖ ≤
      M₃ / a * t * ‖Δ‖ ^ 2 * ‖h‖ := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  set H := diagLin (boxScaleA a t) h with hHdef
  have hs : ∀ i, |boxScaleA a t i| ≤ t := by
    intro i
    fin_cases i <;>
      simp [boxScaleA, abs_of_pos ht, abs_of_pos (by positivity : 0 < a * t ^ 2)]
    nlinarith
  have hD : ‖D‖ ≤ t * ‖Δ‖ := BoxCurveTaylor3D.norm_diagLin_le hs Δ
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le hs h
  have hat2 : 0 < a * t ^ 2 := by positivity
  have hRH : ‖R ((0 : E3), H)‖ ≤ M₃ * t ^ 3 * ‖Δ‖ ^ 2 * ‖h‖ := by
    calc ‖R ((0 : E3), H)‖ ≤ ‖R‖ * ‖((0 : E3), H)‖ := R.le_opNorm _
      _ ≤ (M₃ * ‖D‖ ^ 2) * ‖H‖ := by
          gcongr; · simp [Prod.norm_def]
      _ ≤ (M₃ * (t * ‖Δ‖) ^ 2) * (t * ‖h‖) := by gcongr
      _ = M₃ * t ^ 3 * ‖Δ‖ ^ 2 * ‖h‖ := by ring
  have hge : ∀ i, a * t ^ 2 ≤ boxScaleA a t i := by
    intro i; fin_cases i <;> simp [boxScaleA] <;> nlinarith
  have hsi : ∀ i, |(boxScaleA a t i)⁻¹| ≤ (a * t ^ 2)⁻¹ := by
    intro i
    rw [abs_inv, abs_of_pos (hat2.trans_le (hge i))]
    exact inv_anti₀ hat2 (hge i)
  calc _ ≤ (a * t ^ 2)⁻¹ * ‖R ((0 : E3), H)‖ := BoxCurveTaylor3D.norm_diagLin_le hsi _
    _ ≤ (a * t ^ 2)⁻¹ * (M₃ * t ^ 3 * ‖Δ‖ ^ 2 * ‖h‖) := by gcongr
    _ = M₃ / a * t * ‖Δ‖ ^ 2 * ‖h‖ := by field_simp

/-- **K2B-4c step 2.** The Δ-derivative of the inverse launch map in box units,
`h ↦ diag(s)⁻¹ ∂_yψ(z, z + diag(s)Δ) diag(s) h`, is the derivative of the own-bend frozen model,
`h ↦ h − D(bendQ)(Δ) h · e₀`, up to `t (4 M₂ ‖Δ‖ + M₃/a ‖Δ‖²) ‖h‖`. -/
theorem box_model_fderiv_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (h : E3) :
    ‖diagLin (fun i => (boxScaleA a t i)⁻¹)
        (fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ) ((0 : E3), diagLin (boxScaleA a t) h)) -
      (h - fderiv ℝ (bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z)) Δ h • e0)‖ ≤
      t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) * ‖h‖ := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  set H := diagLin (boxScaleA a t) h with hHdef
  set L := bil ψ z
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hL : ∀ u v, ‖L u v‖ ≤ M₂ * ‖u‖ * ‖v‖ := fun u v =>
    (norm_bil_le ψ z u v).trans (by gcongr)
  have hsym : ∀ u v, L u v = L v u := bil_symm (by simpa using hψ 0 ⟨le_rfl, zero_le_one⟩)
  have hs : ∀ i, |boxScaleA a t i| ≤ t := by
    intro i
    fin_cases i <;>
      simp [boxScaleA, abs_of_pos ht, abs_of_pos (by positivity : 0 < a * t ^ 2)]
    nlinarith
  have hD : ‖D‖ ≤ t * ‖Δ‖ := BoxCurveTaylor3D.norm_diagLin_le hs Δ
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le hs h
  have hat2 : 0 < a * t ^ 2 := by positivity
  -- Taylor remainder of fderiv ψ along the segment
  set R := fderiv ℝ ψ (z, z + D) - (fderiv ℝ ψ (z, z) + fderiv ℝ (fderiv ℝ ψ) (z, z) ((0 : E3), D))
    with hRdef
  have hR : ‖R‖ ≤ M₃ * ‖D‖ ^ 2 := by
    have : CompleteSpace (E3 × E3 →L[ℝ] E3) := ContinuousLinearMap.instCompleteSpace
    have hpair : ((z, z) : E3 × E3) + ((0 : E3), D) = (z, z + D) := by ext <;> simp
    have h1 := taylor1_remainder_le (f := fderiv ℝ ψ) (x := (z, z)) (y := ((0 : E3), D)) (M := M₃)
      (fun r hr => (hψ r hr).fderiv_right (m := 2) (by norm_num))
      (fun r hr => by rw [norm_iteratedFDeriv_fderiv]; exact hM₃ r hr)
    rw [hpair] at h1
    have hn : ‖((0 : E3), D)‖ = ‖D‖ := by simp [Prod.norm_def]
    rwa [hn] at h1
  have hfd : fderiv ℝ ψ (z, z + D) ((0 : E3), H) = H + L D H + R ((0 : E3), H) := by
    rw [hRdef]; simp only [sub_apply, add_apply]; rw [hψ1]; simp [L, bil_apply]
  rw [hfd, map_add, map_add, fderiv_bendQ_apply]
  -- model part
  have hmodel := box_model_fderiv_model_le (Δ := Δ) ha ht hat hM₀ hL hsym h
  have hRbox := box_model_fderiv_rem_le (Δ := Δ) ha ht hat hR hM₃0 h
  calc _ = ‖(diagLin (fun i => (boxScaleA a t i)⁻¹) H +
        diagLin (fun i => (boxScaleA a t i)⁻¹) (L D H) -
          (h - bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ h • e0)) +
        diagLin (fun i => (boxScaleA a t i)⁻¹) (R ((0 : E3), H))‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ 4 * t * M₂ * ‖Δ‖ * ‖h‖ + M₃ / a * t * ‖Δ‖ ^ 2 * ‖h‖ := add_le_add hmodel hRbox
    _ = _ := by ring

/-! ## The own bend `κ_z`: what `normalFn` is fed, positivity, `C¹` in `z` (planner 03:35Z) -/

/-- The unit tangential direction `ω(θ) = cos θ e₁ + sin θ e₂`. -/
def omegaθ (θ : ℝ) : E3 := Real.cos θ • ei 1 + Real.sin θ • ei 2

theorem tan_omegaθ (θ : ℝ) : tan (omegaθ θ) = omegaθ θ := by
  ext i; fin_cases i <;> simp [tan, omegaθ, ei]

/-- The own bend in direction `θ`, `κ_z(θ) = bendForm(own)(cos θ, sin θ)`: the `κ` the plan feeds
to `normalFn` (planner condition 1). -/
def ownKappa (a : ℝ) (ψ : E3 × E3 → E3) (z : E3) (θ : ℝ) : ℝ :=
  LaunchKernelFrozen3D.kθ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) θ

/-- **Tie: `κ_z(θ) = −(1/(2a)) D²ψ(z,z)(ω,ω)₀`**, the normal part of the second `y`-derivative in
the direction `ω(θ)`, scaled by `1/(2a) = ρ_j/2` (box-normal units; the bend of the true curve in
the chart's own units is `a κ_z = −½ D²ψ(ω,ω)₀`). -/
theorem ownKappa_eq {a : ℝ} (ha : a ≠ 0) (ψ : E3 × E3 → E3) (z : E3) (θ : ℝ) :
    ownKappa a ψ z θ = -(1 / (2 * a)) * bil ψ z (omegaθ θ) (omegaθ θ) 0 := by
  have h := ownBend_eq ha ψ z (omegaθ θ)
  rw [tan_omegaθ] at h
  rw [← h, ownKappa, LaunchKernelFrozen3D.kθ, bendQ]
  simp [omegaθ, ei]

/-- **Tie lemma: `normalFn` is fed exactly this `κ_z`.** With `κ z θ := ownKappa (a z) (ψ) z θ`,
the operator is `normalFnW` with the cut own-bend weight at `−(1/(2a)) D²ψ(z,z)(ω,ω)₀`. -/
theorem normalFn_ownKappa {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (F S : ℝ)
    (χ ζ : ℝ → ℝ) (xf a : E3 → ℝ) (ha : ∀ z, a z ≠ 0) (ψ : E3 × E3 → E3)
    (p : E3 → ℝ → ℝ → V) (b : E3 → ℝ → ℝ → ℂ) (z : E3) :
    KernelToBox3D.normalFn F S χ ζ xf (fun z θ => ownKappa (a z) ψ z θ) p b z =
      KernelToBox3D.normalFnW (fun z l θ => KernelToBox3D.ownBendWeightCut F S χ ζ (xf z)
        (-(1 / (2 * a z)) * bil ψ z (omegaθ θ) (omegaθ θ) 0) l) p b z := by
  simp only [KernelToBox3D.normalFn, ownKappa_eq (ha _)]

/-- **Positivity (planner condition 2).** If the true bend is at least `κ_min` on unit tangential
directions, `−½ D²ψ(z,z)(ω,ω)₀ ≥ κ_min`, then `κ_z(θ) ≥ κ_min / a > 0`. -/
theorem ownKappa_ge {a κmin : ℝ} (ha : 0 < a) {ψ : E3 × E3 → E3} {z : E3}
    (hκ : ∀ θ, κmin ≤ -(1 / 2) * bil ψ z (omegaθ θ) (omegaθ θ) 0) (θ : ℝ) :
    κmin / a ≤ ownKappa a ψ z θ := by
  rw [ownKappa_eq ha.ne']
  have := hκ θ
  rw [div_le_iff₀ ha]
  have e : -(1 / (2 * a)) * bil ψ z (omegaθ θ) (omegaθ θ) 0 * a =
      -(1 / 2) * bil ψ z (omegaθ θ) (omegaθ θ) 0 := by field_simp
  linarith

theorem ownKappa_pos {a κmin : ℝ} (ha : 0 < a) (hκmin : 0 < κmin) {ψ : E3 × E3 → E3} {z : E3}
    (hκ : ∀ θ, κmin ≤ -(1 / 2) * bil ψ z (omegaθ θ) (omegaθ θ) 0) (θ : ℝ) :
    0 < ownKappa a ψ z θ :=
  (div_pos hκmin ha).trans_le (ownKappa_ge ha hκ θ)

/-- `z ↦ bil ψ z u v` is `C¹` where `ψ` is `C³` at the diagonal. -/
theorem contDiffAt_bil_apply {ψ : E3 × E3 → E3} {z : E3} (hψ : ContDiffAt ℝ 3 ψ (z, z))
    (u v : E3) : ContDiffAt ℝ 1 (fun z' => bil ψ z' u v) z := by
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) (z, z) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hd : ContDiffAt ℝ 1 (fun z' : E3 => (z', z')) z := by fun_prop
  have hc : ContDiffAt ℝ 1 (fun z' : E3 => fderiv ℝ (fderiv ℝ ψ) (z', z')) z :=
    ContDiffAt.comp (f := fun z' : E3 => (z', z')) z h2 hd
  exact (hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const

/-- **`κ_z` is `C¹` in `z`** (planner condition 2 / C3), from `C³` of `ψ` at `(z, z)` (#1750). -/
theorem contDiffAt_ownKappa {a : ℝ} {ψ : E3 × E3 → E3} {z : E3} (hψ : ContDiffAt ℝ 3 ψ (z, z))
    (θ : ℝ) : ContDiffAt ℝ 1 (fun z' => ownKappa a ψ z' θ) z := by
  have hp : ∀ u v, ContDiffAt ℝ 1 (fun z' => bil ψ z' u v 0) z := fun u v =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp z
      (contDiffAt_bil_apply hψ u v)
  simp only [ownKappa, LaunchKernelFrozen3D.kθ,
    MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm, ownA₁, ownA₂, ownB]
  have h11 := hp (ei 1) (ei 1); have h22 := hp (ei 2) (ei 2)
  have h12 := hp (ei 1) (ei 2); have h21 := hp (ei 2) (ei 1)
  fun_prop

end MathlibExt.Analysis.Scattering.BoxModelOwnBend3D
