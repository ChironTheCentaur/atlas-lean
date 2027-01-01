/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacJoint3D
public import MathlibExt.Analysis.Scattering.LaunchShearBox3D
public import MathlibExt.Analysis.Scattering.LaunchRowHess3D
public import MathlibExt.Analysis.Scattering.LaunchShearDeriv3D

/-!
# The sharp joint box determinant (K2B-4c, step 3, part y)

`rel_jointJac_det_sharp`: on `E3 × E3`, `p ↦ det ∂_yψ` in box units against the constant `1`,
through the shear form `det (I + shearF g E)` (`LaunchShearDeriv3D.rel_det_shear`), with
`E = boxJacMat − modelMat`, `g = modelG` (so `modelMat₀ₖ = δ₀ₖ − gₖ`):

* `ε₀ = t (4M₂‖Δ‖ + M₃/a ‖Δ‖²)`, `ε₁ = t (M₂‖Δ‖ + M₃ t ‖Δ‖²)` (value, all entries / rows `1, 2`);
* `ε₀′ = t (4M₂ + M₃/a ‖Δ‖) + 5 (M₃/a) t ‖Δ‖` (`cmp_jointJac_entry`),
  `ε₁′ = M₃ t² ‖Δ‖ + t (M₂ + M₃ t ‖Δ‖)` (rows `1, 2`: `Z`-partial `jacZ_sub_row_le` plus
  `Δ`-partial `box_hess_row_le`, in the joint norm);
* `γ = 2K‖Δ‖`, `L_g = 2K + 4 (M₃/a) t ‖Δ‖`.

Then `φ = ε₀ + 2γε₁`, `φ′ = ε₀′ + 2 (L_g ε₁ + γ ε₁′)`; at `‖Δ‖ ≤ t^{−2/5}` (with `a, M₂, M₃, K`
fixed), `φ = O(t^{1/5})` and `φ′ = O(t^{3/5})`.
-/

@[expose] public section

noncomputable section

open Set Filter

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA e0)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB bendPol
  box_model_fderiv_le fderiv_bendQ_apply)
open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D (boxU'' frozenV'')
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat modelMat)
open MathlibExt.Analysis.Scattering.LaunchDensRel3D (det3 det3_eq)
open MathlibExt.Analysis.Scattering.LaunchDensDeriv3D (entL)
open MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D (boxUZΔ)
open MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D (frozenVZΔ)
open MathlibExt.Analysis.Scattering.LaunchJacJoint3D (jU' jV' jU'_apply jV'_apply
  cmp_jointJac_entry)
open MathlibExt.Analysis.Scattering.LaunchRowSplit3D (box_model_fderiv_row_le jacZ_sub_row_le)
open MathlibExt.Analysis.Scattering.LaunchRowHess3D (box_hess_row_le)
open MathlibExt.Analysis.Scattering.LaunchShearDet3D (shearF shearMat modelG modelMat_eq_shearMat
  det_boxJac_shear)
open MathlibExt.Analysis.Scattering.LaunchShearBox3D (abs_modelG_le)
open MathlibExt.Analysis.Scattering.LaunchShearDeriv3D (rel_det_shear)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchShearJoint3D

theorem modelMat_zero_apply (a₁ a₂ b : ℝ) (Δ : E3) (k : Fin 3) :
    modelMat a₁ a₂ b Δ 0 k = (if (0 : Fin 3) = k then (1 : ℝ) else 0) - modelG a₁ a₂ b Δ k := by
  rw [modelMat_eq_shearMat]; simp [shearMat]

/-- Rows `1, 2` of the box Jacobian error, entrywise. -/
theorem abs_boxJac_sub_row_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (i j : Fin 3) (hi : i ≠ 0) :
    |boxJacMat ψ z a t Δ i j - modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j| ≤
      t * (M₂ * ‖Δ‖ + M₃ * t * ‖Δ‖ ^ 2) := by
  have h := box_model_fderiv_row_le ha ht hat hψ1 hM₂ hψ hM₃ (EuclideanSpace.single j 1) i hi
  rw [PiLp.norm_single, norm_one, mul_one, fderiv_bendQ_apply] at h
  simpa [boxJacMat, modelMat] using h

/-- **Headline: the sharp joint box determinant against `1`.** -/
theorem rel_jointJac_det_sharp {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (boxMapA a t c Z, boxMapA a t c Z) ((0 : E3), v) = v)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (boxMapA a t c Z, boxMapA a t c Z) (k, k)
      ((0 : E3), v) = 0)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (boxMapA a t c Z, boxMapA a t c Z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 ψ
      ((boxMapA a t c Z, boxMapA a t c Z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ
      ((boxMapA a t c Z, boxMapA a t c Z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) :
    let z := boxMapA a t c Z
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let ε₀ := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let ε₁ := t * (M₂ * ‖Δ‖ + M₃ * t * ‖Δ‖ ^ 2)
    let ε₀' := t * (4 * M₂ + M₃ / a * ‖Δ‖) + 5 * (M₃ / a) * t * ‖Δ‖
    let ε₁' := M₃ * t ^ 2 * ‖Δ‖ + t * (M₂ + M₃ * t * ‖Δ‖)
    let γ := 2 * K * ‖Δ‖
    let Lg := 2 * K + 4 * (M₃ / a) * t * ‖Δ‖
    let φ := ε₀ + 2 * γ * ε₁
    let φ' := ε₀' + 2 * (Lg * ε₁ + γ * ε₁')
    let G := 1 + φ + 1
    let L := 0 + φ'
    ∃ D₁ D₀ : E3 × E3 →L[ℝ] ℝ,
      Rel (fun p : E3 × E3 => (boxJacMat ψ (boxMapA a t c p.1) a t p.2).det) (fun _ => 1)
        D₁ D₀ (Z, Δ) (6 * (G * G * G)) (φ + φ + φ)
        ((φ + φ) * L + φ' + φ * (L + L) + (φ * L + φ' + φ * L + φ')) (L + L + L) := by
  intro z K ε₀ ε₁ ε₀' ε₁' γ Lg φ φ' G L
  have ce := fun i j => cmp_jointJac_entry ha ht hat hψ1 hG1 hM₂ hψ hM₃ i j
  let E : Fin 3 → Fin 3 → E3 × E3 → ℝ := fun i j y =>
    boxJacMat ψ (boxMapA a t c y.1) a t y.2 i j -
      modelMat (ownA₁ a ψ (boxMapA a t c y.1)) (ownA₂ a ψ (boxMapA a t c y.1))
        (ownB a ψ (boxMapA a t c y.1)) y.2 i j
  let E' : Fin 3 → Fin 3 → E3 × E3 →L[ℝ] ℝ := fun i j =>
    (entL i j).comp (jU' ψ c a t (Z, Δ)) - (entL i j).comp (jV' ψ c a t (Z, Δ))
  let g : Fin 3 → E3 × E3 → ℝ := fun k y =>
    modelG (ownA₁ a ψ (boxMapA a t c y.1)) (ownA₂ a ψ (boxMapA a t c y.1))
      (ownB a ψ (boxMapA a t c y.1)) y.2 k
  let g' : Fin 3 → E3 × E3 →L[ℝ] ℝ := fun k => -((entL 0 k).comp (jV' ψ c a t (Z, Δ)))
  have hEd : ∀ i j, HasFDerivAt (E i j) (E' i j) (Z, Δ) := fun i j => (ce i j).1.sub (ce i j).2.1
  have hgd : ∀ k, HasFDerivAt (g k) (g' k) (Z, Δ) := by
    intro k
    have h0 : HasFDerivAt (fun _ : E3 × E3 => if (0 : Fin 3) = k then (1 : ℝ) else 0)
        (0 : E3 × E3 →L[ℝ] ℝ) (Z, Δ) := hasFDerivAt_const _ _
    have h := h0.sub (ce 0 k).2.1
    have e : g k = fun y => (if (0 : Fin 3) = k then (1 : ℝ) else 0) -
        modelMat (ownA₁ a ψ (boxMapA a t c y.1)) (ownA₂ a ψ (boxMapA a t c y.1))
          (ownB a ψ (boxMapA a t c y.1)) y.2 0 k := by
      funext y; rw [modelMat_zero_apply]; ring
    rw [e]
    convert h using 1
    simp [g']
  have hE : ∀ i j, |E i j (Z, Δ)| ≤ ε₀ := fun i j => (ce i j).2.2.1
  have hE' : ∀ i j, ‖E' i j‖ ≤ ε₀' := fun i j => (ce i j).2.2.2.1
  have hE₁ : ∀ i j, i ≠ 0 → |E i j (Z, Δ)| ≤ ε₁ := fun i j hi =>
    abs_boxJac_sub_row_le ha ht hat hψ1 hM₂ hψ hM₃ i j hi
  have hE₁' : ∀ i j, i ≠ 0 → ‖E' i j‖ ≤ ε₁' := by
    intro i j hi
    have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
    have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
    have hM₂z : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂ := hM₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [Real.norm_eq_abs]
    have e : E' i j x = (boxUZΔ ψ z a t Δ x.1 (EuclideanSpace.single j 1) -
          frozenVZΔ ψ z a t Δ x.1 (EuclideanSpace.single j 1)) i +
        (boxU'' ψ z a t Δ x.2 (EuclideanSpace.single j 1) -
          frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) x.2
            (EuclideanSpace.single j 1)) i := by
      simp [E', entL, jU'_apply, jV'_apply]
      ring
    rw [e]
    have hZ := jacZ_sub_row_le ha ht hat hG1 hψ hM₃ x.1 (EuclideanSpace.single j 1) i hi
    have hD := box_hess_row_le ha ht hat hM₂z hψ hM₃ x.2 (EuclideanSpace.single j 1) i hi
    have hnej : ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ = 1 := by simp
    rw [hnej, mul_one] at hZ hD
    have n1 := norm_fst_le x; have n2 := norm_snd_le x
    have hx := norm_nonneg x
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ M₃ * t ^ 2 * ‖Δ‖ * ‖x.1‖ + t * (M₂ + M₃ * t * ‖Δ‖) * ‖x.2‖ := add_le_add hZ hD
      _ ≤ M₃ * t ^ 2 * ‖Δ‖ * ‖x‖ + t * (M₂ + M₃ * t * ‖Δ‖) * ‖x‖ := by gcongr
      _ = _ := by ring
  have hg1 : |g 1 (Z, Δ)| ≤ γ := abs_modelG_le _ _ _ Δ 1 (by decide)
  have hg2 : |g 2 (Z, Δ)| ≤ γ := abs_modelG_le _ _ _ Δ 2 (by decide)
  have hg1' : ‖g' 1‖ ≤ Lg := by rw [norm_neg]; exact (ce 0 1).2.2.2.2.2
  have hg2' : ‖g' 2‖ ≤ Lg := by rw [norm_neg]; exact (ce 0 2).2.2.2.2.2
  obtain ⟨D₁, D₀, r⟩ := rel_det_shear hEd hgd hE hE₁ hE' hE₁' hg1 hg2 hg1' hg2'
  have ef : (fun p : E3 × E3 => (boxJacMat ψ (boxMapA a t c p.1) a t p.2).det) =
      fun y => det3 fun i j =>
        (if i = j then (1 : ℝ) else 0) + shearF (fun k => g k y) (fun k l => E k l y) i j := by
    funext y
    rw [det_boxJac_shear ψ (boxMapA a t c y.1) a t y.2 (ownA₁ a ψ (boxMapA a t c y.1))
      (ownA₂ a ψ (boxMapA a t c y.1)) (ownB a ψ (boxMapA a t c y.1)), det3_eq]
    congr 1
  rw [ef]
  exact ⟨D₁, D₀, r⟩

end MathlibExt.Analysis.Scattering.LaunchShearJoint3D
