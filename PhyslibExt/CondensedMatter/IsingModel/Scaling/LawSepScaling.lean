/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensity

/-!
# The planar scaling of Qiu's block (rung SD4b of `SepBlockIdentity`)

Qiu's block at scale `h` is `h⁻² ρ(L z / h, Y z / h) f(z)` (shifted by `2h e`). Scaling the
plane `span {e, u}` of a `PlanarFrame` by `h` has Jacobian `h²`, which cancels the `h⁻²`, so the
block value at the moved centre does not depend on `h`: it is the line value
`∫ w, ρ(L w, Y w) f(w) K(perp w)`, provided `f` is constant along the plane where `ρ` lives.
This is the `h`-independence (stationarity) of Qiu's `Q`.

* `det_id_add_smulRight`: `det (id + a • (φ ⊗ v)) = 1 + a φ(v)` (matrix determinant lemma);
* `planarScale`, `det_planarScale`: the planar scaling by `s` and its determinant `s²`;
* `integral_comp_planarScale`: `∫ g (T_s w) dw = (s²)⁻¹ ∫ g`;
* `integral_block_planar`: the block value at scale `h` equals the line value.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ}

/-- **Matrix determinant lemma for a rank-one perturbation of the identity**. -/
theorem det_id_add_smulRight (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (v : Fin d → ℝ) (a : ℝ) :
    LinearMap.det (LinearMap.id + a • φ.smulRight v) = 1 + a * φ v := by
  classical
  rw [← LinearMap.det_toMatrix']
  have e : LinearMap.toMatrix' (LinearMap.id + a • φ.smulRight v) =
      1 + Matrix.replicateCol (Fin 1) (a • v) *
        Matrix.replicateRow (Fin 1) (fun j => φ (Pi.single j 1)) := by
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      mul_comm]
  rw [e]
  refine (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) _ _).trans ?_
  congr 1
  rw [LinearMap.pi_apply_eq_sum_univ φ v, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext k; simp [Pi.single_apply, eq_comm]
  rw [this, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- **The planar scaling by `s`**: `T_s w = w + (s - 1) L w • e + (s - 1) Y w • u`, i.e. the
plane `span {e, u}` is scaled by `s` and the axis `{L = Y = 0}` is fixed. -/
noncomputable def planarScale (P : PlanarFrame d) (s : ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  (LinearMap.id + (s - 1) • P.L.smulRight P.e) ∘ₗ (LinearMap.id + (s - 1) • P.Y.smulRight P.u)

theorem planarScale_apply (P : PlanarFrame d) (s : ℝ) (w : Fin d → ℝ) :
    planarScale P s w = w + (s - 1) • (P.L w • P.e) + (s - 1) • (P.Y w • P.u) := by
  simp only [planarScale, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, map_add, map_smul, P.L_u, zero_smul,
    smul_zero, add_zero, add_assoc]

theorem det_planarScale (P : PlanarFrame d) (s : ℝ) : LinearMap.det (planarScale P s) = s ^ 2 := by
  rw [planarScale, LinearMap.det_comp, det_id_add_smulRight, det_id_add_smulRight, P.L_e, P.Y_u]
  ring

theorem L_planarScale (P : PlanarFrame d) (s : ℝ) (w : Fin d → ℝ) :
    P.L (planarScale P s w) = s * P.L w := by
  rw [planarScale_apply]; simp [P.L_e, P.L_u]; ring

theorem Y_planarScale (P : PlanarFrame d) (s : ℝ) (w : Fin d → ℝ) :
    P.Y (planarScale P s w) = s * P.Y w := by
  rw [planarScale_apply]; simp [P.Y_e, P.Y_u]; ring

theorem perp_planarScale (P : PlanarFrame d) (s : ℝ) (w : Fin d → ℝ) :
    P.perp (planarScale P s w) = P.perp w := by
  rw [PlanarFrame.perp, L_planarScale, Y_planarScale, planarScale_apply, PlanarFrame.perp]
  simp only [smul_smul]
  module

/-- **Change of variables under the planar scaling**: `∫ g (T_s w) dw = (s²)⁻¹ ∫ g`. -/
theorem integral_comp_planarScale (P : PlanarFrame d) {s : ℝ} (hs : s ≠ 0)
    (g : (Fin d → ℝ) → ℂ) :
    ∫ w, g (planarScale P s w) = ((s ^ 2)⁻¹ : ℝ) • ∫ z, g z := by
  have hdet : LinearMap.det (planarScale P s) ≠ 0 := by rw [det_planarScale]; positivity
  set T := ((planarScale P s).equivOfDetNeZero hdet).toContinuousLinearEquiv
  have hT : ∀ w, T w = planarScale P s w := fun w => rfl
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Fin d → ℝ)) hdet
  have e := integral_map_equiv T.toHomeomorph.toMeasurableEquiv g (μ := volume)
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
    hT] at e
  rw [← e]
  have hm : Measure.map (⇑T) (volume : Measure (Fin d → ℝ)) =
      Measure.map (planarScale P s) volume := by
    congr 1
  rw [hm, hmap, integral_smul_measure, det_planarScale]
  congr 1
  rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity)]

/-- The planar position of a point `z` in Qiu's block at scale `h` (shifted by `2h e`):
`((L, Y)(z - 2h e)) / h`. -/
noncomputable def blockPos (P : PlanarFrame d) (h : ℝ) (z : Fin d → ℝ) : ℝ × ℝ :=
  (P.L (z - (2 * h) • P.e) / h, P.Y (z - (2 * h) • P.e) / h)

/-- The translation of the outer tests at offset `a` (`IsOffsetTranslate`, left side):
`h ((2 + a₁) e + a₂ u)`. -/
def blockShift (P : PlanarFrame d) (h : ℝ) (a : ℝ × ℝ) : Fin d → ℝ :=
  h • ((2 + a.1) • P.e + a.2 • P.u)

/-- The block profile at scale `h`: `h⁻² ρ(blockPos z) f(z - 2h e)` (Qiu's `qiuAmp` shifted). -/
noncomputable def blockAmp (P : PlanarFrame d) (h : ℝ) (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (z : Fin d → ℝ) : ℝ :=
  (h ^ 2)⁻¹ * ρ (blockPos P h z) * f (z - (2 * h) • P.e)

/-- **The centre moved back by the block shift is the axis projection**:
`z - blockShift (blockPos z) = perp z`. -/
theorem sub_blockShift_blockPos (P : PlanarFrame d) {h : ℝ} (hh : h ≠ 0) (z : Fin d → ℝ) :
    z - blockShift P h (blockPos P h z) = P.perp z := by
  simp only [blockShift, blockPos, PlanarFrame.perp, map_sub, map_smul, P.L_e, P.Y_e,
    smul_eq_mul, mul_one, mul_zero, sub_zero, smul_add, smul_smul]
  have e1 : h * (2 + (P.L z - 2 * h) / h) = P.L z := by field_simp; ring
  have e2 : h * (P.Y z / h) = P.Y z := by field_simp
  rw [e1, e2]; abel

/-- **Stationarity of Qiu's block value under the scale `h`** (planar scaling, Jacobian `h²`):
with `ρ` supported in `(-1, 1)²`, `χ = 1` on the support of `ρ` and `f` constant along the plane
on `(-1, 1)²`, the block value at the moved centre is the `h`-independent line value
`∫ w, ρ(L w, Y w) f(w) K(perp w)`. -/
theorem integral_block_planar (P : PlanarFrame d) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {ρ : ℝ × ℝ → ℝ} {f : (Fin d → ℝ) → ℝ} (hρ : ∀ p, ρ p ≠ 0 → |p.1| < 1 ∧ |p.2| < 1)
    (hf : ∀ z, |P.L z| < 1 → |P.Y z| < 1 → f z = f (P.perp z)) {χ : ℝ × ℝ → ℝ}
    (hχ : ∀ p, ρ p ≠ 0 → χ p = 1) (K : (Fin d → ℝ) → ℂ) :
    ∫ z, (blockAmp P h ρ f z : ℂ) * ((χ (blockPos P h z) : ℂ) * ((χ (blockPos P h z) : ℂ) *
        K (z - blockShift P h (blockPos P h z)))) =
      ∫ w, ((ρ (P.L w, P.Y w) * f w : ℝ) : ℂ) * K (P.perp w) := by
  have hh0 : h ≠ 0 := hh.ne'
  simp only [sub_blockShift_blockPos P hh0]
  set G : (Fin d → ℝ) → ℂ := fun z => (blockAmp P h ρ f z : ℂ) *
    ((χ (blockPos P h z) : ℂ) * ((χ (blockPos P h z) : ℂ) * K (P.perp z))) with hG
  rw [← integral_add_right_eq_self G ((2 * h) • P.e)]
  have hsc := integral_comp_planarScale P hh0 (fun z => G (z + (2 * h) • P.e))
  have hsc' : ∫ z, G (z + (2 * h) • P.e) =
      ((h ^ 2 : ℝ) : ℂ) * ∫ w, G (planarScale P h w + (2 * h) • P.e) := by
    rw [hsc, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  rw [hsc', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hpos : blockPos P h (planarScale P h w + (2 * h) • P.e) = (P.L w, P.Y w) := by
    simp only [blockPos, add_sub_cancel_right, L_planarScale, Y_planarScale]
    congr 1 <;> field_simp
  have hperp : P.perp (planarScale P h w + (2 * h) • P.e) = P.perp w := by
    rw [← perp_planarScale P h w]
    simp [PlanarFrame.perp, P.L_e, P.Y_e]
    module
  simp only [hG, blockAmp, hpos, hperp, add_sub_cancel_right]
  by_cases hρ0 : ρ (P.L w, P.Y w) = 0
  · simp [hρ0]
  obtain ⟨h1, h2⟩ := hρ _ hρ0
  have hfw : f (planarScale P h w) = f w := by
    have a1 : |P.L (planarScale P h w)| < 1 := by
      rw [L_planarScale, abs_mul, abs_of_pos hh]; nlinarith [abs_nonneg (P.L w)]
    have a2 : |P.Y (planarScale P h w)| < 1 := by
      rw [Y_planarScale, abs_mul, abs_of_pos hh]; nlinarith [abs_nonneg (P.Y w)]
    rw [hf _ a1 a2, perp_planarScale, ← hf w h1 h2]
  rw [hχ _ hρ0, hfw]
  have : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh0
  push_cast
  field_simp

end StatMech.Ising.Scaling.Law.SepBlock
