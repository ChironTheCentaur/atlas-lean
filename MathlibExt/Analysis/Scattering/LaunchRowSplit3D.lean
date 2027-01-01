/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxModelOwnBend3D

/-!
# The row split of the Δ-Jacobian error (K2B-4c, step 3, part t; review of #1793, R1)

`BoxModelOwnBend3D.box_model_fderiv_le` bounds the WHOLE error of the Δ-derivative of the launch
map in box units by `t (4 M₂ ‖Δ‖ + M₃/a ‖Δ‖²) ‖h‖`; the `1/a` comes from row `0` only (its scale is
`a t²`). The shear form of the determinant (`det(I + V′⁻¹E)`, `V′⁻¹ = I + e₀ ⊗ ∇Q`) uses rows `1, 2`
of `E` against the large `∇Q`, so it needs those rows without the `1/a` and with an extra `t`:

* `box_model_fderiv_row_le`: for `i = 1, 2`,
  `|E(h)ᵢ| ≤ t (M₂ ‖Δ‖ + M₃ t ‖Δ‖²) ‖h‖`.

(Rows `1, 2` of the model `h − D bendQ(Δ) h · e₀` are `hᵢ`; of the true derivative,
`hᵢ + (D²ψ(D, H))ᵢ / t + R(0, H)ᵢ / t` with `‖D‖, ‖H‖ ≤ t`.)
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0 e0_apply bendQ)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (bil bil_apply norm_bil_le abs_apply_le
  taylor1_remainder_le ownA₁ ownA₂ ownB fderiv_bendQ_apply)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchRowSplit3D

/-- **Row split, R1.** Rows `1, 2` of the Δ-Jacobian error carry `t (M₂‖Δ‖ + M₃ t ‖Δ‖²)`,
no `1/a`. -/
theorem box_model_fderiv_row_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (h : E3) (i : Fin 3) (hi : i ≠ 0) :
    |(diagLin (fun i => (boxScaleA a t i)⁻¹)
        (fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ) ((0 : E3), diagLin (boxScaleA a t) h)) -
      (h - fderiv ℝ (bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z)) Δ h • e0)) i| ≤
      t * (M₂ * ‖Δ‖ + M₃ * t * ‖Δ‖ ^ 2) * ‖h‖ := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  set H := diagLin (boxScaleA a t) h with hHdef
  set L := bil ψ z
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hs : ∀ i, |boxScaleA a t i| ≤ t := by
    intro i
    fin_cases i <;>
      simp [boxScaleA, abs_of_pos ht, abs_of_pos (by positivity : 0 < a * t ^ 2)]
    nlinarith
  have hD : ‖D‖ ≤ t * ‖Δ‖ := BoxCurveTaylor3D.norm_diagLin_le hs Δ
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le hs h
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
    rw [hRdef]; simp only [sub_apply, add_apply]
    rw [hψ1]; simp [L, bil_apply]
  have hsi : boxScaleA a t i = t := by
    fin_cases i
    · exact absurd rfl hi
    · simp [boxScaleA]
    · simp [boxScaleA]
  have he0 : e0 i = 0 := by
    fin_cases i
    · exact absurd rfl hi
    · simp [e0_apply]
    · simp [e0_apply]
  have hHi : H i = t * h i := by rw [hHdef, diagLin_apply, hsi]
  have hLDH : ‖L D H‖ ≤ M₂ * (t * ‖Δ‖) * (t * ‖h‖) :=
    ((norm_bil_le ψ z D H).trans (by gcongr)).trans (by gcongr)
  have hRH : ‖R ((0 : E3), H)‖ ≤ M₃ * (t * ‖Δ‖) ^ 2 * (t * ‖h‖) := by
    calc ‖R ((0 : E3), H)‖ ≤ ‖R‖ * ‖((0 : E3), H)‖ := R.le_opNorm _
      _ ≤ (M₃ * ‖D‖ ^ 2) * ‖H‖ := by
          gcongr; · simp [Prod.norm_def]
      _ ≤ M₃ * (t * ‖Δ‖) ^ 2 * (t * ‖h‖) := by gcongr
  have hcomp : (diagLin (fun i => (boxScaleA a t i)⁻¹) (fderiv ℝ ψ (z, z + D) ((0 : E3), H)) -
      (h - fderiv ℝ (bendQ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z)) Δ h • e0)) i =
      t⁻¹ * ((L D H) i + (R ((0 : E3), H)) i) := by
    rw [hfd]
    simp only [PiLp.sub_apply, PiLp.smul_apply, diagLin_apply, PiLp.add_apply, hsi, he0, hHi,
      smul_eq_mul, mul_zero, sub_zero]
    field_simp
    ring
  rw [hcomp, abs_mul, abs_inv, abs_of_pos ht]
  have h1 := (abs_apply_le (L D H) i).trans hLDH
  have h2 := (abs_apply_le (R ((0 : E3), H)) i).trans hRH
  have h3 := abs_add_le ((L D H) i) ((R ((0 : E3), H)) i)
  rw [inv_mul_le_iff₀ ht]
  have hn : 0 ≤ ‖Δ‖ := norm_nonneg _
  have hnh : 0 ≤ ‖h‖ := norm_nonneg _
  nlinarith

end MathlibExt.Analysis.Scattering.LaunchRowSplit3D
