/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D
public import MathlibExt.Analysis.Scattering.ChordFTCWeak3D

/-!
# The chord integrand of `d^s w` in `Sym6` form

`inner_symPair_dsMat`: for a weak field value `y = (y₁, y₂)` and a bilinear `Γ z`, the Frobenius
pairing of `v ⊗ v` with the symmetric matrix
`(y₂ eᵢ eⱼ + y₂ eⱼ eᵢ − 2 y₁ (Γ z eᵢ eⱼ)) / 2` (this is `GlobalTensorRigidity3D.dsE` at one point,
with `edsE` unfolded) is `ChordFTCWeak3D.pair Γ y z v = y₂ v v − y₁ (Γ z v v)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordSymPair3D

open MathlibExt.Analysis.Scattering.ChordFTCWeak3D (EField pair)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open scoped InnerProductSpace ComplexConjugate

/-- The standard basis vector `eᵢ` of `ℝ³`. -/
abbrev eb (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The symmetric matrix of `d^s` at one point (twice the symmetric part of `y₂`, minus the
Christoffel term, halved). -/
def dsMat (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (y : EField) (z : E3) : Fin 3 → Fin 3 → ℂ :=
  fun i j => (y.2 (eb i) (eb j) + y.2 (eb j) (eb i) - 2 * y.1 (Γ z (eb i) (eb j))) / 2

theorem sum_smul_eb (v : E3) : ∑ i, v i • eb i = v := by
  ext l; simp [eb, Pi.single_apply]

/-- A real bilinear map into `ℂ` in coordinates. -/
theorem bilin_expand (B : E3 →L[ℝ] E3 →L[ℝ] ℂ) (v w : E3) :
    B v w = ∑ i, ∑ j, ((v i * w j : ℝ) : ℂ) * B (eb i) (eb j) := by
  conv_lhs => rw [← sum_smul_eb v, ← sum_smul_eb w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    Finset.smul_sum, Complex.real_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem inner_symPair_dsMat {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} {z : E3}
    (hΓ : ∀ a b, Γ z a b = Γ z b a) (y : EField) (v : E3) :
    ⟪symPair v, toSym6 (dsMat Γ y z)⟫_ℂ = pair Γ y z v := by
  have hsym : ∀ i j, dsMat Γ y z i j = dsMat Γ y z j i := by
    intro i j; simp only [dsMat]; rw [add_comm (y.2 (eb i) (eb j)), hΓ (eb i) (eb j)]
  rw [symPair, inner_toSym6 _ (fun i j => by rw [mul_comm])]
  simp_rw [unsym_toSym6 hsym, Complex.conj_ofReal]
  have h2 := bilin_expand y.2 v v
  have h1 := bilin_expand ((ContinuousLinearMap.compL ℝ E3 E3 ℂ y.1).comp (Γ z)) v v
  -- `y₁ ∘ Γ z` as a bilinear map
  have h1' : y.1 (Γ z v v) = ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * y.1 (Γ z (eb i) (eb j)) := by
    simpa using h1
  have h2' : y.2 v v = ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * y.2 (eb j) (eb i) := by
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (v j) (v i)]
  rw [pair]
  have hsplit : ∀ i j, ((v i * v j : ℝ) : ℂ) * dsMat Γ y z i j =
      (((v i * v j : ℝ) : ℂ) * y.2 (eb i) (eb j) + ((v i * v j : ℝ) : ℂ) * y.2 (eb j) (eb i)) / 2 -
        ((v i * v j : ℝ) : ℂ) * y.1 (Γ z (eb i) (eb j)) := by
    intro i j; simp only [dsMat]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← h2, ← h2', ← h1']
  ring

end MathlibExt.Analysis.Scattering.ChordSymPair3D
