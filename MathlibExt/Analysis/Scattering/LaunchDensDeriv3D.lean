/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacDeriv3D
public import MathlibExt.Analysis.Scattering.LaunchDensRel3D
public import MathlibExt.Analysis.Scattering.LaunchDensCompare3D

/-!
# The launch density's Jacobian factor with its `Δ`-derivative (K2B-4c, step 3, part g)

The `Δ`-half of the density factor. With `ε = t (4M₂‖Δ‖ + M₃/a ‖Δ‖²)` (values, from
`box_model_fderiv_le`), `ε′ = t (4M₂ + M₃/a ‖Δ‖)` (derivatives, from `box_hess_le`),
`m = 1 + 2K‖Δ‖`, `K = |A₁| + 2|B| + |A₂|` (own-bend coefficients):

* `abs_bendPol_le`: `|bendPol k h| ≤ 2K ‖k‖ ‖h‖`;
* `rel_boxJac_entry`: each entry of the box-unit Jacobian `boxJacMat` against the shear model
  `modelMat` is a `Rel` pair in `Δ`, against `m + ε + 1`, with `ε`, `ε′`, `2K + ε′`;
* `rel_boxJac_det` (headline): `det boxJacMat` against `det modelMat = 1`: `Rel` against
  `6G³`, `G = m + ε + 1`, with `3ε`, `η₃′`, `3(2K + ε′)` (`rel_det3`);
* `cmp_boxJac_det_inv`: the inverse `(det ∂_yψ)⁻¹ = |det e′(ψ y)|` (`det_fderiv_inv_mul`) as a
  `Cmp` pair against `1`, once `3ε · 6G³ ≤ 1/2`. NOTE: `launchDens` carries `|det ∂_yψ|` itself,
  not this inverse (review of #1793, 02:54Z); the density factor is `rel_boxJac_det`.

The `z`-half (derivative in the launch point) is NOT here.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0 e0_apply)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB bendPol
  fderiv_bendQ_apply box_model_fderiv_le)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (boxU' frozenV')
open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D (boxU'' frozenV'' hasFDerivAt_boxU'
  hasFDerivAt_frozenV' frozenV''_apply box_hess_le)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat modelMat abs_modelMat_le
  det_modelMat)
open MathlibExt.Analysis.Scattering.LaunchDensRel3D (det3 det3_eq rel_det3 Rel.toCmp)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchDensDeriv3D

theorem abs_bendPol_le (a₁ a₂ b : ℝ) (k h : E3) :
    |bendPol a₁ a₂ b k h| ≤ 2 * (|a₁| + 2 * |b| + |a₂|) * ‖k‖ * ‖h‖ := by
  have k1 : |k 1| ≤ ‖k‖ := by simpa using PiLp.norm_apply_le k 1
  have k2 : |k 2| ≤ ‖k‖ := by simpa using PiLp.norm_apply_le k 2
  have h1 : |h 1| ≤ ‖h‖ := by simpa using PiLp.norm_apply_le h 1
  have h2 : |h 2| ≤ ‖h‖ := by simpa using PiLp.norm_apply_le h 2
  have hk := norm_nonneg k; have hh := norm_nonneg h
  have ha₁ := abs_nonneg a₁; have hb := abs_nonneg b; have ha₂ := abs_nonneg a₂
  unfold bendPol
  calc _ ≤ |2 * a₁ * k 1 * h 1| + |2 * b * (k 1 * h 2 + k 2 * h 1)| + |2 * a₂ * k 2 * h 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * |a₁| * (‖k‖ * ‖h‖) + 2 * |b| * (‖k‖ * ‖h‖ + ‖k‖ * ‖h‖) +
        2 * |a₂| * (‖k‖ * ‖h‖) := by
        gcongr
        · rw [abs_mul, abs_mul, abs_mul, abs_two, mul_assoc]; gcongr
        · rw [abs_mul, abs_mul, abs_two]
          gcongr
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> gcongr
        · rw [abs_mul, abs_mul, abs_mul, abs_two, mul_assoc]; gcongr
    _ = _ := by ring

/-- The entry functional `T ↦ (T e_j)_i`. -/
def entL (i j : Fin 3) : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1))

theorem boxJacMat_eq (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) (i j : Fin 3) :
    boxJacMat ψ z a t Δ i j = entL i j (boxU' ψ z a t Δ) := rfl

theorem modelMat_eq (a₁ a₂ b : ℝ) (Δ : E3) (i j : Fin 3) :
    modelMat a₁ a₂ b Δ i j = entL i j (frozenV' a₁ a₂ b Δ) := by
  simp [modelMat, entL, frozenV', fderiv_bendQ_apply]

theorem abs_entL_le (i j : Fin 3) (T : E3 →L[ℝ] E3) :
    |entL i j T| ≤ ‖T (EuclideanSpace.single j 1)‖ := by
  simpa [entL] using PiLp.norm_apply_le (T (EuclideanSpace.single j 1)) i

/-- **One entry of the box-unit Jacobian as a relative comparison in `Δ`.** -/
theorem rel_boxJac_entry {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (i j : Fin 3) :
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let ε := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let ε' := t * (4 * M₂ + M₃ / a * ‖Δ‖)
    Rel (fun Δ => boxJacMat ψ z a t Δ i j) (fun Δ => modelMat (ownA₁ a ψ z) (ownA₂ a ψ z)
        (ownB a ψ z) Δ i j) ((entL i j).comp (boxU'' ψ z a t Δ))
      ((entL i j).comp (frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z))) Δ
      (1 + 2 * K * ‖Δ‖ + ε + 1) ε ε' (2 * K + ε') := by
  intro K ε ε'
  have hpt : (z, z) + (1 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) =
      (z, z + diagLin (boxScaleA a t) Δ) := by ext <;> simp
  have hd2 : DifferentiableAt ℝ (fderiv ℝ ψ) (z, z + diagLin (boxScaleA a t) Δ) := by
    have := hψ 1 ⟨zero_le_one, le_rfl⟩
    rw [hpt] at this
    exact (this.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hK0 : 0 ≤ K := by positivity
  have hnej : ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ = 1 := by simp
  have hfd : HasFDerivAt (fun Δ => boxJacMat ψ z a t Δ i j)
      ((entL i j).comp (boxU'' ψ z a t Δ)) Δ :=
    (entL i j).hasFDerivAt.comp Δ (hasFDerivAt_boxU' hd2)
  have hgd : HasFDerivAt (fun Δ => modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j)
      ((entL i j).comp (frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z))) Δ := by
    have h := (entL i j).hasFDerivAt.comp Δ
      (hasFDerivAt_frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    exact modelMat_eq _ _ _ w i j
  have c1 : |boxJacMat ψ z a t Δ i j - modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j|
      ≤ ε := by
    rw [boxJacMat_eq, modelMat_eq, ← map_sub]
    refine (abs_entL_le i j _).trans ?_
    have h := box_model_fderiv_le ha ht hat hψ1 hM₂ hψ hM₃ (EuclideanSpace.single j 1)
    rw [hnej, mul_one] at h
    refine le_of_eq_of_le ?_ h
    congr 1
  have c2 : ‖(entL i j).comp (boxU'' ψ z a t Δ) -
      (entL i j).comp (frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z))‖ ≤ ε' := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← map_sub, Real.norm_eq_abs]
    refine (abs_entL_le i j _).trans ?_
    have h := box_hess_le ha ht hat hM₂ hψ hM₃ k (EuclideanSpace.single j 1)
    rw [hnej, mul_one] at h
    exact h
  have c3 : |modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j| ≤ 1 + 2 * K * ‖Δ‖ :=
    abs_modelMat_le _ _ _ Δ i j
  have c4 : ‖(entL i j).comp (frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z))‖ ≤ 2 * K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
    rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
    refine (abs_entL_le i j _).trans ?_
    rw [frozenV''_apply, norm_neg, norm_smul, BoxModelOwnBend3D.norm_e0, mul_one,
      Real.norm_eq_abs]
    have := abs_bendPol_le (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) k (EuclideanSpace.single j 1)
    rw [hnej, mul_one] at this
    exact this
  have hc : Cmp (fun Δ => boxJacMat ψ z a t Δ i j)
      (fun Δ => modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j)
      ((entL i j).comp (boxU'' ψ z a t Δ))
      ((entL i j).comp (frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z))) Δ
      ε ε' (1 + 2 * K * ‖Δ‖) (2 * K) := ⟨hfd, hgd, c1, c2, c3, c4⟩
  exact Rel.of_cmp hc

/-- **Headline: the Jacobian determinant in box units against the model's `1`.** -/
theorem rel_boxJac_det {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) :
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let ε := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let ε' := t * (4 * M₂ + M₃ / a * ‖Δ‖)
    let G := 1 + 2 * K * ‖Δ‖ + ε + 1
    let L := 2 * K + ε'
    ∃ D₁ D₀ : E3 →L[ℝ] ℝ,
      Rel (fun Δ => (boxJacMat ψ z a t Δ).det)
        (fun Δ => (modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ).det) D₁ D₀ Δ
        (6 * (G * G * G)) (ε + ε + ε)
        ((ε + ε) * L + ε' + ε * (L + L) + (ε * L + ε' + ε * L + ε')) (L + L + L) := by
  intro K ε ε' G L
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hK0 : 0 ≤ K := by positivity
  have hε : 0 ≤ ε := by positivity
  have hε' : 0 ≤ ε' := by positivity
  have hL : 0 ≤ L := by positivity
  obtain ⟨D₁, D₀, r⟩ := rel_det3 (A := fun i j Δ => boxJacMat ψ z a t Δ i j)
    (B := fun i j Δ => modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j) hε hε' hL
    (fun i j => rel_boxJac_entry ha ht hat hψ1 hM₂ hψ hM₃ i j)
  have e1 : (fun Δ => (boxJacMat ψ z a t Δ).det) =
      fun Δ => det3 fun i j => boxJacMat ψ z a t Δ i j := by
    funext Δ; exact det3_eq _
  have e2 : (fun Δ => (modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ).det) =
      fun Δ => det3 fun i j => modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j := by
    funext Δ; exact det3_eq _
  rw [e1, e2]
  exact ⟨D₁, D₀, r⟩

/-- **The inverse determinant** (`|det e′(ψ y)|`, which `launchDens` divides by) against `1`, once
the determinant's absolute error is at most `1/2`. -/
theorem cmp_boxJac_det_inv {f g : E3 → ℝ} {f' g' : E3 →L[ℝ] ℝ} {Δ : E3} {G η η' L : ℝ}
    (h : Rel f g f' g' Δ G η η' L) (hg1 : g Δ = 1) (hsmall : η * G ≤ 1 / 2) :
    Cmp (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) ((-(f Δ ^ 2)⁻¹) • f') ((-(g Δ ^ 2)⁻¹) • g') Δ
      (4 / 1 ^ 2 * (η * G)) (16 / 1 ^ 3 * (η * G) * (L * G + η' * G) + 4 / 1 ^ 2 * (η' * G))
      (1 / 1) (4 / 1 ^ 2 * (L * G)) :=
  (Rel.toCmp h).inv one_pos (by rw [hg1, abs_one]) hsmall

end MathlibExt.Analysis.Scattering.LaunchDensDeriv3D
