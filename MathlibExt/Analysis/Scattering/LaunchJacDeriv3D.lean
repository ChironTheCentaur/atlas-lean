/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D

/-!
# The `Δ`-derivative of the box-unit Jacobian (K2B-4c, step 3, part g)

The launch density needs `det` of the box-unit Jacobian `boxU′ Δ = diag(s)⁻¹ ∂_yψ(z, z+diag(s)Δ)
diag(s)` together with its `Δ`-derivative. `box_model_fderiv_le` compares `boxU′` with the frozen
shear `frozenV′ = I − D(bendQ)(Δ) ⊗ e₀`. Here the derivatives are compared:

* `boxU''`: `k ↦ (h ↦ diag(s)⁻¹ D²ψ(z, z+diag(s)Δ)((0, diag(s)k), (0, diag(s)h)))`;
  `hasFDerivAt_boxU'`: it is the derivative of `boxU′` (`ψ` is `C²` at the point).
* `frozenV''`: `k ↦ (h ↦ −bendPol k h • e₀)`; `hasFDerivAt_frozenV'` (the model is affine in `Δ`).
* `norm_d2_sub_le`: along the segment, `‖D²ψ(z, z+D) − D²ψ(z,z)‖ ≤ M₃ ‖D‖` (mean value).
* `box_hess_le` (headline): `‖boxU'' Δ k h − frozenV'' k h‖ ≤ t (4M₂ + M₃/a ‖Δ‖) ‖k‖ ‖h‖`,
  under the hypotheses of `box_model_fderiv_le`. The normal-tangential-tangential part of
  `diag(s)⁻¹ D²ψ(z,z)` is cancelled exactly by the own bend (`box_model_fderiv_model_le` with
  `Δ := k`); every other part carries a factor `t`.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0 e0_apply bendQ frozenPsi)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (bil bil_apply norm_bil_le bil_symm ownA₁
  ownA₂ ownB bendPol fderiv_bendQ_apply box_model_fderiv_model_le norm_e0)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (boxU' frozenV')

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchJacDeriv3D

/-- Bilinear maps on `E3 × E3`, with their normed structure named once (instance search on the
triply nested space otherwise gives up). -/
abbrev B2 := E3 × E3 →L[ℝ] E3 × E3 →L[ℝ] E3

instance : NormedAddCommGroup B2 := ContinuousLinearMap.toNormedAddCommGroup
instance : NormedSpace ℝ B2 := ContinuousLinearMap.toNormedSpace

/-- The box scaling as a continuous linear map. -/
def Sc (a t : ℝ) : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (diagLin (boxScaleA a t))

/-- Its inverse scaling. -/
def Si (a t : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap (diagLin (fun i => (boxScaleA a t i)⁻¹))

/-- `T ↦ diag(s)⁻¹ ∘ T ∘ (0, diag(s) ·)`. -/
def Φ (a t : ℝ) : (E3 × E3 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] E3) :=
  (ContinuousLinearMap.compL ℝ E3 E3 E3 (Si a t)).comp
    ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip
      ((ContinuousLinearMap.inr ℝ E3 E3).comp (Sc a t)))

theorem boxU'_eq (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) :
    boxU' ψ z a t Δ = Φ a t (fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)) := rfl

/-- The second `Δ`-derivative of the box map. -/
def boxU'' (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  (Φ a t).comp ((fderiv ℝ (fderiv ℝ ψ) (z, z + diagLin (boxScaleA a t) Δ)).comp
    ((ContinuousLinearMap.inr ℝ E3 E3).comp (Sc a t)))

theorem boxU''_apply (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ k h : E3) :
    boxU'' ψ z a t Δ k h = diagLin (fun i => (boxScaleA a t i)⁻¹)
      (fderiv ℝ (fderiv ℝ ψ) (z, z + diagLin (boxScaleA a t) Δ)
        ((0 : E3), diagLin (boxScaleA a t) k) ((0 : E3), diagLin (boxScaleA a t) h)) := rfl

theorem hasFDerivAt_boxU' {ψ : E3 × E3 → E3} {z Δ : E3} {a t : ℝ}
    (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) (z, z + diagLin (boxScaleA a t) Δ)) :
    HasFDerivAt (boxU' ψ z a t) (boxU'' ψ z a t Δ) Δ := by
  have hin : HasFDerivAt (fun Δ : E3 => ((z, z + diagLin (boxScaleA a t) Δ) : E3 × E3))
      ((ContinuousLinearMap.inr ℝ E3 E3).comp (Sc a t)) Δ := by
    have := (((ContinuousLinearMap.inr ℝ E3 E3).comp (Sc a t)).hasFDerivAt (x := Δ)).const_add
      ((z, z) : E3 × E3)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    ext <;> simp [Sc]
  have h := (Φ a t).hasFDerivAt.comp Δ (hψ.hasFDerivAt.comp Δ hin)
  exact h

/-- The bend's polar form in `h`, as a functional, at `k`. -/
def polL (a₁ a₂ b : ℝ) (k : E3) : E3 →L[ℝ] ℝ :=
  (2 * a₁ * k 1 + 2 * b * k 2) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
    (2 * b * k 1 + 2 * a₂ * k 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))

theorem polL_apply (a₁ a₂ b : ℝ) (k h : E3) : polL a₁ a₂ b k h = bendPol a₁ a₂ b k h := by
  simp [polL, bendPol]; ring

/-- `k ↦ (h ↦ −bendPol k h • e₀)` as a linear map. -/
def frozenV''ₗ (a₁ a₂ b : ℝ) : E3 →ₗ[ℝ] (E3 →L[ℝ] E3) where
  toFun k := -((polL a₁ a₂ b k).smulRight e0)
  map_add' k₁ k₂ := by
    ext h i; simp [polL_apply, bendPol]; ring
  map_smul' c k := by
    ext h i; simp [polL_apply, bendPol]; ring

/-- The frozen model's second derivative. -/
def frozenV'' (a₁ a₂ b : ℝ) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap (frozenV''ₗ a₁ a₂ b)

theorem frozenV''_apply (a₁ a₂ b : ℝ) (k h : E3) :
    frozenV'' a₁ a₂ b k h = -(bendPol a₁ a₂ b k h • e0) := by
  simp [frozenV'', frozenV''ₗ, polL_apply]

theorem frozenV'_eq (a₁ a₂ b : ℝ) (Δ : E3) :
    frozenV' a₁ a₂ b Δ = ContinuousLinearMap.id ℝ E3 + frozenV'' a₁ a₂ b Δ := by
  ext h i
  simp [frozenV', frozenV'', frozenV''ₗ, polL_apply, fderiv_bendQ_apply, sub_eq_add_neg]

theorem hasFDerivAt_frozenV' (a₁ a₂ b : ℝ) (Δ : E3) :
    HasFDerivAt (frozenV' a₁ a₂ b) (frozenV'' a₁ a₂ b) Δ := by
  have h := ((frozenV'' a₁ a₂ b).hasFDerivAt (x := Δ)).const_add (ContinuousLinearMap.id ℝ E3)
  convert h using 1
  funext Δ; exact frozenV'_eq a₁ a₂ b Δ

/-! ## The second derivative along the segment -/

theorem norm_fderiv3_eq (ψ : E3 × E3 → E3) (x : E3 × E3) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x‖ = ‖iteratedFDeriv ℝ 3 ψ x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]

/-- **Mean value for `D²ψ`** along `r ↦ (z, z) + r (0, D)`. -/
theorem norm_d2_sub_le {ψ : E3 × E3 → E3} {z D : E3} {M₃ : ℝ}
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), D)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), D))‖ ≤ M₃) :
    ‖fderiv ℝ (fderiv ℝ ψ) (z, z + D) - fderiv ℝ (fderiv ℝ ψ) (z, z)‖ ≤ M₃ * ‖D‖ := by
  set γ : ℝ → E3 × E3 := fun r => (z, z) + r • ((0 : E3), D)
  have hγ : ∀ r : ℝ, HasDerivAt γ ((0 : E3), D) r := fun r => by
    have h := ((hasDerivAt_id' r).smul_const ((0 : E3), D)).const_add ((z, z) : E3 × E3)
    rw [one_smul] at h
    exact h
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ψ)) (γ r) := fun r hr =>
    (((hψ r hr).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hD : ‖((0 : E3), D)‖ = ‖D‖ := by simp [Prod.norm_def]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => fderiv ℝ (fderiv ℝ ψ) (γ r))
    (f' := fun r => fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) (γ r) ((0 : E3), D)) (C := M₃ * ‖D‖)
    (fun r hr => ((hd r hr).hasFDerivAt.comp_hasDerivAt r (hγ r)).hasDerivWithinAt)
    (fun r hr => by
      have hr' : r ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hr
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) (γ r)‖ * ‖((0 : E3), D)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₃ * ‖D‖ := by
            rw [norm_fderiv3_eq, hD]
            exact mul_le_mul_of_nonneg_right (hM₃ r hr') (norm_nonneg _))
    1 ⟨zero_le_one, le_rfl⟩
  have h1 : γ 1 = (z, z + D) := by ext <;> simp [γ]
  have h0 : γ 0 = (z, z) := by simp [γ]
  simp only [h1, h0, sub_zero, mul_one] at h
  exact h

/-! ## Headline -/

theorem diag_inv_diag {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (h : E3) :
    diagLin (fun i => (boxScaleA a t i)⁻¹) (diagLin (boxScaleA a t) h) = h := by
  ext i
  fin_cases i <;> simp [diagLin_apply, boxScaleA] <;> field_simp

/-- **The box-unit Jacobian's `Δ`-derivative is the model's, up to `t (4M₂ + M₃/a ‖Δ‖)`.** -/
theorem box_hess_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (k h : E3) :
    ‖boxU'' ψ z a t Δ k h - frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) k h‖ ≤
      t * (4 * M₂ + M₃ / a * ‖Δ‖) * ‖k‖ * ‖h‖ := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  set K := diagLin (boxScaleA a t) k with hKdef
  set H := diagLin (boxScaleA a t) h with hHdef
  set L := bil ψ z
  set Sinv := diagLin (fun i => (boxScaleA a t i)⁻¹)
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
  have hK : ‖K‖ ≤ t * ‖k‖ := BoxCurveTaylor3D.norm_diagLin_le hs k
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le hs h
  have hat2 : 0 < a * t ^ 2 := by positivity
  have hge : ∀ i, a * t ^ 2 ≤ boxScaleA a t i := by
    intro i; fin_cases i <;> simp [boxScaleA] <;> nlinarith
  have hsi : ∀ i, |(boxScaleA a t i)⁻¹| ≤ (a * t ^ 2)⁻¹ := by
    intro i
    rw [abs_inv, abs_of_pos (hat2.trans_le (hge i))]
    exact inv_anti₀ hat2 (hge i)
  -- split D²ψ(z, z+D) = D²ψ(z,z) + R₂
  set R₂ := fderiv ℝ (fderiv ℝ ψ) (z, z + D) - fderiv ℝ (fderiv ℝ ψ) (z, z) with hR₂
  have hR₂n : ‖R₂‖ ≤ M₃ * ‖D‖ := norm_d2_sub_le hψ hM₃
  have hsplit : boxU'' ψ z a t Δ k h = Sinv (L K H) + Sinv (R₂ ((0 : E3), K) ((0 : E3), H)) := by
    rw [boxU''_apply, ← map_add]
    congr 1
    simp [R₂, L, bil_apply, D, K, H]
  -- model part: box_model_fderiv_model_le at Δ := k
  have hmodel := box_model_fderiv_model_le (ψ := ψ) (z := z) (Δ := k) ha ht hat hM₀ hL hsym h
  rw [diag_inv_diag ha ht h] at hmodel
  have hmodel' : ‖Sinv (L K H) + bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) k h • e0‖ ≤
      4 * t * M₂ * ‖k‖ * ‖h‖ := by
    have e : h + Sinv (L K H) - (h - bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) k h • e0) =
        Sinv (L K H) + bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) k h • e0 := by abel
    rw [← e]; exact hmodel
  -- remainder part
  have hrem : ‖Sinv (R₂ ((0 : E3), K) ((0 : E3), H))‖ ≤ M₃ / a * t * ‖Δ‖ * ‖k‖ * ‖h‖ := by
    have hRKH : ‖R₂ ((0 : E3), K) ((0 : E3), H)‖ ≤ M₃ * t ^ 3 * ‖Δ‖ * ‖k‖ * ‖h‖ := by
      calc _ ≤ ‖R₂ ((0 : E3), K)‖ * ‖((0 : E3), H)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖R₂‖ * ‖((0 : E3), K)‖) * ‖((0 : E3), H)‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖R₂‖ * ‖K‖ * ‖H‖ := by simp [Prod.norm_def]
        _ ≤ (M₃ * (t * ‖Δ‖)) * (t * ‖k‖) * (t * ‖h‖) := by
            gcongr; exact hR₂n.trans (by gcongr)
        _ = M₃ * t ^ 3 * ‖Δ‖ * ‖k‖ * ‖h‖ := by ring
    calc _ ≤ (a * t ^ 2)⁻¹ * ‖R₂ ((0 : E3), K) ((0 : E3), H)‖ :=
          BoxCurveTaylor3D.norm_diagLin_le hsi _
      _ ≤ (a * t ^ 2)⁻¹ * (M₃ * t ^ 3 * ‖Δ‖ * ‖k‖ * ‖h‖) := by gcongr
      _ = M₃ / a * t * ‖Δ‖ * ‖k‖ * ‖h‖ := by field_simp
  rw [hsplit, frozenV''_apply]
  calc _ = ‖(Sinv (L K H) + bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) k h • e0) +
        Sinv (R₂ ((0 : E3), K) ((0 : E3), H))‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ 4 * t * M₂ * ‖k‖ * ‖h‖ + M₃ / a * t * ‖Δ‖ * ‖k‖ * ‖h‖ := add_le_add hmodel' hrem
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.LaunchJacDeriv3D
