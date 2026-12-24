/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D

/-!
# AH80 rung 7c, R5 piece T2: the Schrödinger form under a Kelvin inversion (ℝ³)

With `T = kelvinH1` (piece T1), `k = R / ‖y - a‖`, `q̃ = k⁴ · q ∘ I`:

* **potential term:** `∫_{I⁻¹Ω} q̃ (T u)₀ (T v)₀ = ∫_Ω q u₀ v₀`;
* **gradient term on `H¹₀`:** `⟪∇ T u, ∇ T v⟫_{I⁻¹Ω} = ⟪∇ u, ∇ v⟫_Ω` when `u ∈ H10Dom Ω`.

Both rest on the pointwise jet identity `grad_pointwise` (with `w = (y - a)/‖y - a‖²`)
```
  ∇ũ · ∇ṽ = (R/r)⁶ ⟨g, h⟩ - (ũ ∇ṽ · w + ṽ ∇ũ · w + ũ ṽ |w|²),
```
whose bracket integrates to zero against `H¹₀` by the weak-derivative identity of `T v`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinFormIdentity3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kAmp kelvin_kelvin kelvin_ne norm_kelvin_sub contDiffAt_kelvin contDiffAt_kAmp
    kelvinD fderiv_kelvin_apply kAmp_sq_mul_norm_sq)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D (ibpTestVec)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — The pointwise jet identity -/

section Pointwise

variable {a : E3} {R : ℝ}

/-- `w(y) = (y - a) / ‖y - a‖²`, coordinate `j`; `∇k = -k w`. -/
def wv (a y : E3) (j : Fin 3) : ℝ := kAmp a y ^ 2 * (y - a) j

/-- `sU = ⟨g, y - a⟩`. -/
def sJ (a y : E3) (U : EuclideanSpace ℝ (Fin 4)) : ℝ := ∑ i : Fin 3, U i.succ * (y - a) i

theorem mulJet_pullJet_zero (U : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    mulJet a R (pullJet a R U y) y 0 = R * kAmp a y * U 0 := by
  simp [mulJet, pullJet, kel]

theorem mulJet_pullJet_succ {y : E3} (hy : y ≠ a) (U : EuclideanSpace ℝ (Fin 4)) (j : Fin 3) :
    mulJet a R (pullJet a R U y) y j.succ = R * kAmp a y ^ 3 *
      (R ^ 2 * U j.succ - (2 * R ^ 2 * kAmp a y ^ 2 * sJ a y U + U 0) * (y - a) j) := by
  simp only [mulJet, pullJet, PiLp.toLp_apply, Fin.cases_zero, Fin.cases_succ, gradVec_kel hy,
    kel, kelvinD, sJ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, PiLp.single_apply, Fin.sum_univ_three, conj_trivial]
  fin_cases j <;> simp <;> ring

/-- **Pointwise gradient identity.** For `y ≠ a`, `Ũ = G_y U`, `Ṽ = G_y V`:
`∇ũ · ∇ṽ = (R/r)⁶ ⟨g, h⟩ - Σⱼ (ũ ∂ⱼṽ wⱼ + ṽ ∂ⱼũ wⱼ + ũ ṽ wⱼ²)`. -/
theorem grad_pointwise {y : E3} (hy : y ≠ a) (U V : EuclideanSpace ℝ (Fin 4)) :
    ∑ j : Fin 3, mulJet a R (pullJet a R U y) y j.succ * mulJet a R (pullJet a R V y) y j.succ =
      (R / ‖y - a‖) ^ 6 * ∑ i : Fin 3, U i.succ * V i.succ -
        ∑ j : Fin 3, (mulJet a R (pullJet a R U y) y 0 * mulJet a R (pullJet a R V y) y j.succ *
            wv a y j +
          mulJet a R (pullJet a R V y) y 0 * mulJet a R (pullJet a R U y) y j.succ * wv a y j +
          mulJet a R (pullJet a R U y) y 0 * mulJet a R (pullJet a R V y) y 0 *
            (wv a y j * wv a y j)) := by
  have hrel := kAmp_sq_mul_norm_sq hy
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three] at hrel
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at hrel
  have hJ : (R / ‖y - a‖) ^ 6 = R ^ 6 * kAmp a y ^ 6 := by
    simp only [kAmp]; rw [div_eq_mul_inv, mul_pow]
  rw [hJ]
  simp only [mulJet_pullJet_zero, mulJet_pullJet_succ hy, wv]
  generalize hsU : sJ a y U = sU
  generalize hsV : sJ a y V = sV
  have eU : sU = U (Fin.succ 0) * (y 0 - a 0) + U (Fin.succ 1) * (y 1 - a 1) +
      U (Fin.succ 2) * (y 2 - a 2) := by
    rw [← hsU]; simp [sJ, Fin.sum_univ_three]
  have eV : sV = V (Fin.succ 0) * (y 0 - a 0) + V (Fin.succ 1) * (y 1 - a 1) +
      V (Fin.succ 2) * (y 2 - a 2) := by
    rw [← hsV]; simp [sJ, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, PiLp.sub_apply]
  subst eU eV
  linear_combination 4 * R ^ 6 * kAmp a y ^ 8 *
    (U (Fin.succ 0) * (y 0 - a 0) + U (Fin.succ 1) * (y 1 - a 1) + U (Fin.succ 2) * (y 2 - a 2)) *
    (V (Fin.succ 0) * (y 0 - a 0) + V (Fin.succ 1) * (y 1 - a 1) + V (Fin.succ 2) * (y 2 - a 2)) *
      hrel

end Pointwise

end MathlibExt.Analysis.Scattering.SphericalKelvinFormIdentity3D
