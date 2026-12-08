/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Geometry.CohnElkiesBound

/-!
# Tests for `MathlibExt.Geometry.CohnElkiesBound`

Verifies:
1. Exact 1D tightness: `optimalPackingDensity 1 = 1`, combining `density_le_one` with the lattice
   lower bound `optimalPackingDensity_ge_of_lattice` on the scaled integer lattice `2 ℤ ⊆ ℝ¹`.
2. Direct instantiation of `optimalPackingDensity_le_of_cohnElkies_even` in dimensions `8`
   (`r = √2`, yielding `π⁴ / 384`) and `24` (`r = 2`, yielding `π¹² / 12!`).
3. Standard axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

namespace MathlibExtTest.Geometry.CohnElkiesBound

open MathlibExt.Geometry.CohnElkiesBound MeasureTheory
open scoped SchwartzMap

/-- Concrete 1D tightness check: the lattice `2 ℤ ⊆ ℝ¹` gives `optimalPackingDensity 1 = 1`. -/
example : optimalPackingDensity 1 = 1 := by
  apply le_antisymm
  · exact csSup_le (nonempty_packingDensities 1) fun δ ⟨X, _, hδ⟩ => hδ ▸ density_le_one X
  · let b₀ : Module.Basis (Fin 1) ℝ (E 1) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    let b : Module.Basis (Fin 1) ℝ (E 1) := b₀.unitsSMul (fun _ => Units.mk0 (2 : ℝ) (by norm_num))
    have hmin : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → (2 : ℝ) ≤ ‖v‖ := by
      intro v hv hv0
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      have hc0 : c 0 ≠ 0 := by
        intro h0
        apply hv0
        simp [h0]
      have habs : (1 : ℝ) ≤ |(c 0 : ℝ)| := by
        exact_mod_cast Int.one_le_abs hc0
      have hb0 : b 0 = (2 : ℝ) • b₀ 0 := by
        simp [b, Module.Basis.unitsSMul_apply]
      have hnorm_b0 : ‖b₀ 0‖ = 1 :=
        (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0
      have hnorm : ‖∑ i : Fin 1, c i • b i‖ = |(c 0 : ℝ)| * 2 := by
        rw [Fin.sum_univ_one, hb0, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, norm_smul, hnorm_b0,
          mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hnorm]
      linarith
    have hdet : |b₀.det b| = 2 := by
      rw [Module.Basis.det_apply]
      have hmat : b₀.toMatrix b = Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)) := by
        ext i j
        fin_cases i; fin_cases j
        simp [b, Module.Basis.toMatrix_apply, Module.Basis.unitsSMul_apply]
      rw [hmat, Matrix.det_diagonal]
      norm_num
    have hvol : (volume (Metric.ball (0 : E 1) 1)).toReal = 2 := by
      have hfin : Module.finrank ℝ (E 1) = 1 := finrank_euclideanSpace_fin
      rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by omega) (0 : E 1) 1,
        ENNReal.ofReal_one, one_pow, one_mul, hfin]
      norm_num [Nat.doubleFactorial]
    have hge := optimalPackingDensity_ge_of_lattice b hmin
    rw [hvol, hdet] at hge
    norm_num at hge
    exact hge

/-- Dimension-8 specialization: any Cohn–Elkies test function with `r = √2` bounds
`optimalPackingDensity 8 ≤ π⁴ / 384`. -/
example {f : 𝓢(E 8, ℝ)} (hf : IsCohnElkiesTestFunction (Real.sqrt 2) f) :
    optimalPackingDensity 8 ≤ Real.pi ^ 4 / 384 := by
  have h := optimalPackingDensity_le_of_cohnElkies_even (k := 4) (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) hf
  have hpow : (Real.sqrt 2 / 2) ^ 8 = (1 : ℝ) / 16 := by
    rw [div_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [show 2 * 4 = 8 by rfl, hpow] at h
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at h
  linarith

/-- Dimension-24 specialization: any Cohn–Elkies test function with `r = 2` bounds
`optimalPackingDensity 24 ≤ π¹² / 12!`. -/
example {f : 𝓢(E 24, ℝ)} (hf : IsCohnElkiesTestFunction 2 f) :
    optimalPackingDensity 24 ≤ Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  have h := optimalPackingDensity_le_of_cohnElkies_even (k := 12) (by norm_num)
    (by norm_num) hf
  simpa using h

#print axioms MathlibExt.Geometry.CohnElkiesBound.density_le_of_cohnElkies
#print axioms MathlibExt.Geometry.CohnElkiesBound.optimalPackingDensity_le_of_cohnElkies
#print axioms MathlibExt.Geometry.CohnElkiesBound.optimalPackingDensity_le_of_cohnElkies_even
#print axioms MathlibExt.Geometry.CohnElkiesBound.density_lattice_ge
#print axioms MathlibExt.Geometry.CohnElkiesBound.optimalPackingDensity_ge_of_lattice
#print axioms MathlibExt.Geometry.CohnElkiesBound.optimalPackingDensity_ge_of_lattice_even

end MathlibExtTest.Geometry.CohnElkiesBound
