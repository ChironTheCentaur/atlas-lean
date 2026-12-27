/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# MHD Alfvén-wave scattering tomography in `ℝ³` (homogeneous ideal linear MHD)

Pinned model: ideal compressible linear MHD about a homogeneous, current-free background
(density `ρ`, pressure `p₀`, adiabatic index `γ`, permeability `μ₀`, field `B₀`), displacement
`ξ`, time factor `e^{-iωt}`:
`ρ ∂ₜ² ξ = ∇(γp₀ ∇·ξ) + μ₀⁻¹ (∇ × (∇ × (ξ × B₀))) × B₀`.
With `c² = γp₀/ρ` and `v_A = B₀/√(μ₀ρ)` a plane wave `a e^{i(k·x - ωt)}` solves it iff
`ω² a = K(k) a`, where
`K(k)ξ = (k·v_A)² ξ + ((c² + v_A²)(k·ξ) - (k·v_A)(v_A·ξ)) k - (k·v_A)(k·ξ) v_A`.

## Main results

* `mhd_dispersion`: a nonzero plane wave exists iff `ω² = (k·v_A)²` (Alfvén) or `ω²` is a root of
  `z² - |k|²(c² + v_A²) z + c²|k|²(k·v_A)²` (fast / slow magnetosonic); `timeHarmonic_iff` links
  it to the time-domain system, `eigen_iff` is the algebraic core over any field.
* Roots and ordering: `disc_nonneg`, `msPoly_eq_zero_iff`, `zSlow_nonneg`,
  `zSlow_le_alfven_le_zFast` (`0 ≤ ω_s² ≤ ω_A² ≤ ω_f²`), `sound_mem_Icc`, `alfvenIso_mem_Icc`,
  `zFast_le`, `perpendicular`, `parallel`.
* `alfven_planeWave`: Alfvén waves are polarised `⊥ k, B₀` and incompressible.
* `perpendicular_modes`: for `k ⊥ B₀` the Alfvén and slow frequencies vanish.
* Identifiability: `data_eq_iff` (mode-resolved data for all `k` ⟺ same `c²` and `v_A = ±v_A'`),
  `data_scale` / `rho_not_identifiable` (`(ρ, p₀, B₀) ↦ (sρ, s p₀, √s B₀)` is invisible: waves
  see only `γp₀/ρ` and `B₀ ⊗ B₀ / ρ`), `field_recovery`, `density_recovery`,
  `pressure_recovery`, density / magnetic contrast recovery `density_contrast_eq`,
  `field_contrast_eq`.
* Capstone `mhd_alfven_wave_tomography`.

## Scope

Homogeneous medium, plane waves, mode-resolved data (which branch each `ω²` belongs to).
Not attacked: heterogeneous media (Born / ray / full-waveform MHD scattering), the MHD Green
tensor, resistive or Hall MHD, recovery from unlabelled frequency sets.
-/

@[expose] public section

open Matrix

namespace MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D
variable {𝕜 : Type*} [Field 𝕜]

/-- The ideal-MHD plane-wave operator `K(k)ξ` (sound speed² `c2`, Alfvén velocity `v`): the
plane wave `ξ e^{i(k·x-ωt)}` solves linear ideal MHD iff `ω² ξ = K(k) ξ`. -/
def waveOp (c2 : 𝕜) (v k ξ : Fin 3 → 𝕜) : Fin 3 → 𝕜 :=
  (k ⬝ᵥ v) ^ 2 • ξ + ((c2 + v ⬝ᵥ v) * (k ⬝ᵥ ξ) - (k ⬝ᵥ v) * (v ⬝ᵥ ξ)) • k
    - ((k ⬝ᵥ v) * (k ⬝ᵥ ξ)) • v

/-- Magnetosonic polynomial in `z = ω²`: `z² - |k|²(c² + v_A²) z + c² |k|² (k·v_A)²`. -/
def msPoly (c2 : 𝕜) (v k : Fin 3 → 𝕜) (z : 𝕜) : 𝕜 :=
  z ^ 2 - (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) * z + c2 * (k ⬝ᵥ k) * (k ⬝ᵥ v) ^ 2

/-- Symbol of the magnetic force `(k × (k × (ξ × v))) × v` in dot-product form. -/
theorem magnetic_symbol (v k ξ : Fin 3 → 𝕜) :
    (k ⨯₃ (k ⨯₃ (ξ ⨯₃ v))) ⨯₃ v = (k ⬝ᵥ v) ^ 2 • ξ
      + ((v ⬝ᵥ v) * (k ⬝ᵥ ξ) - (k ⬝ᵥ v) * (v ⬝ᵥ ξ)) • k - ((k ⬝ᵥ v) * (k ⬝ᵥ ξ)) • v := by
  funext i
  fin_cases i <;>
  simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- Longitudinal projection `k·K(k)ξ`. -/
theorem dot_waveOp_k (c2 : 𝕜) (v k ξ : Fin 3 → 𝕜) :
    k ⬝ᵥ waveOp c2 v k ξ =
      (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) * (k ⬝ᵥ ξ) - (k ⬝ᵥ k) * (k ⬝ᵥ v) * (v ⬝ᵥ ξ) := by
  simp only [waveOp, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm k v]; ring

/-- Projection of `K(k)ξ` on the Alfvén velocity. -/
theorem dot_waveOp_v (c2 : 𝕜) (v k ξ : Fin 3 → 𝕜) :
    v ⬝ᵥ waveOp c2 v k ξ = c2 * (k ⬝ᵥ v) * (k ⬝ᵥ ξ) := by
  simp only [waveOp, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v k]; ring

/-- In three dimensions some nonzero vector is orthogonal to both `k` and `v`. -/
theorem exists_perp (k v : Fin 3 → 𝕜) : ∃ ξ : Fin 3 → 𝕜, ξ ≠ 0 ∧ k ⬝ᵥ ξ = 0 ∧ v ⬝ᵥ ξ = 0 := by
  obtain ⟨ξ, hξ, h⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.of ![k, v, 0])).2 (by
    simp [Matrix.det_fin_three])
  refine ⟨ξ, hξ, ?_, ?_⟩
  · simpa [mulVec] using congrFun h 0
  · simpa [mulVec] using congrFun h 1

/-- Dispersion relation (any field): `K(k)` has eigenvalue `z` iff `z = (k·v_A)²` (Alfvén) or `z`
is a root of the magnetosonic polynomial. -/
theorem eigen_iff (c2 : 𝕜) (v k : Fin 3 → 𝕜) (z : 𝕜) :
    (∃ ξ : Fin 3 → 𝕜, ξ ≠ 0 ∧ waveOp c2 v k ξ = z • ξ) ↔
      z = (k ⬝ᵥ v) ^ 2 ∨ msPoly c2 v k z = 0 := by
  constructor
  · rintro ⟨ξ, hξ, h⟩
    by_contra hc
    push Not at hc
    have e1 := dot_waveOp_k c2 v k ξ
    have e2 := dot_waveOp_v c2 v k ξ
    rw [h, dotProduct_smul, smul_eq_mul] at e1 e2
    have ha : k ⬝ᵥ ξ = 0 := by
      have : msPoly c2 v k z * (k ⬝ᵥ ξ) = 0 := by
        unfold msPoly; linear_combination z * e1 - (k ⬝ᵥ k) * (k ⬝ᵥ v) * e2
      exact (mul_eq_zero.1 this).resolve_left hc.2
    have hb : v ⬝ᵥ ξ = 0 := by
      have : msPoly c2 v k z * (v ⬝ᵥ ξ) = 0 := by
        unfold msPoly
        linear_combination (c2 * (k ⬝ᵥ v)) * e1 - ((k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) - z) * e2
      exact (mul_eq_zero.1 this).resolve_left hc.2
    have : (z - (k ⬝ᵥ v) ^ 2) • ξ = 0 := by
      rw [sub_smul, ← h]; simp [waveOp, ha, hb]
    exact hξ ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc.1))
  · rintro (hz | hz)
    · obtain ⟨ξ, hξ, ha, hb⟩ := exists_perp k v
      exact ⟨ξ, hξ, by simp [waveOp, ha, hb, hz]⟩
    · by_cases hA : z = (k ⬝ᵥ v) ^ 2
      · obtain ⟨ξ, hξ, ha, hb⟩ := exists_perp k v
        exact ⟨ξ, hξ, by simp [waveOp, ha, hb, hA]⟩
      have hd : z - (k ⬝ᵥ v) ^ 2 ≠ 0 := sub_ne_zero.2 hA
      -- a 2x2 eigenvector (a, b)
      obtain ⟨a, b, hab, r1, r2⟩ : ∃ a b : 𝕜, (a ≠ 0 ∨ b ≠ 0) ∧
          (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) * a - (k ⬝ᵥ k) * (k ⬝ᵥ v) * b = z * a ∧
          c2 * (k ⬝ᵥ v) * a = z * b := by
        by_cases hz0 : z = 0
        · subst hz0
          have hkv : k ⬝ᵥ v ≠ 0 := by
            intro h0; exact hA (by rw [h0]; ring)
          by_cases hkk : k ⬝ᵥ k = 0
          · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hkk], by simp⟩
          refine ⟨(k ⬝ᵥ v) * (k ⬝ᵥ k), (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v),
            Or.inl (mul_ne_zero hkv hkk), ?_, ?_⟩
          · ring
          · unfold msPoly at hz; linear_combination hz
        · refine ⟨z, c2 * (k ⬝ᵥ v), Or.inl hz0, ?_, by ring⟩
          unfold msPoly at hz; linear_combination -hz
      set ξ : Fin 3 → 𝕜 :=
        (z - (k ⬝ᵥ v) ^ 2)⁻¹ • (((c2 + v ⬝ᵥ v) * a - (k ⬝ᵥ v) * b) • k - ((k ⬝ᵥ v) * a) • v) with hξ
      have hka : k ⬝ᵥ ξ = a := by
        rw [hξ]
        simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul]
        field_simp
        linear_combination r1
      have hvb : v ⬝ᵥ ξ = b := by
        rw [hξ]
        simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul]
        rw [dotProduct_comm v k]
        field_simp
        linear_combination r2
      refine ⟨ξ, ?_, ?_⟩
      · intro h0
        rcases hab with h | h
        · exact h (by rw [← hka, h0, dotProduct_zero])
        · exact h (by rw [← hvb, h0, dotProduct_zero])
      · have hdef : (z - (k ⬝ᵥ v) ^ 2) • ξ =
            ((c2 + v ⬝ᵥ v) * a - (k ⬝ᵥ v) * b) • k - ((k ⬝ᵥ v) * a) • v := by
          rw [hξ, smul_smul, mul_inv_cancel₀ hd, one_smul]
        simp only [waveOp, hka, hvb]
        rw [add_sub_assoc, ← hdef, sub_smul]; abel

section Real

/-- Cauchy–Schwarz `(k·v)² ≤ |k|²|v|²` (Lagrange identity). -/
theorem dot_sq_le (k v : Fin 3 → ℝ) : (k ⬝ᵥ v) ^ 2 ≤ (k ⬝ᵥ k) * (v ⬝ᵥ v) := by
  have h := cross_dot_cross k v k v
  have h0 : 0 ≤ (k ⨯₃ v) ⬝ᵥ (k ⨯₃ v) := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  rw [dotProduct_comm v k] at h; nlinarith

/-- `|k|² ≥ 0` for the dot product. -/
theorem dot_self_nonneg (k : Fin 3 → ℝ) : 0 ≤ k ⬝ᵥ k := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Discriminant of the magnetosonic polynomial. -/
def disc (c2 : ℝ) (v k : Fin 3 → ℝ) : ℝ :=
  ((k ⬝ᵥ k) * (c2 + v ⬝ᵥ v)) ^ 2 - 4 * (c2 * (k ⬝ᵥ k) * (k ⬝ᵥ v) ^ 2)

/-- Fast magnetosonic `ω²`. -/
noncomputable def zFast (c2 : ℝ) (v k : Fin 3 → ℝ) : ℝ :=
  ((k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) + Real.sqrt (disc c2 v k)) / 2

/-- Slow magnetosonic `ω²`. -/
noncomputable def zSlow (c2 : ℝ) (v k : Fin 3 → ℝ) : ℝ :=
  ((k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) - Real.sqrt (disc c2 v k)) / 2

/-- Discriminant as `(|k|²(c² - v_A²))² + 4c²|k|²(|k|²v_A² - (k·v_A)²)`. -/
theorem disc_eq (c2 : ℝ) (v k : Fin 3 → ℝ) : disc c2 v k =
    ((k ⬝ᵥ k) * (c2 - v ⬝ᵥ v)) ^ 2 + 4 * c2 * (k ⬝ᵥ k) * ((k ⬝ᵥ k) * (v ⬝ᵥ v) - (k ⬝ᵥ v) ^ 2) := by
  unfold disc; ring

/-- The discriminant is nonnegative, so both magnetosonic roots are real. -/
theorem disc_nonneg {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) : 0 ≤ disc c2 v k := by
  rw [disc_eq]
  have := mul_nonneg (mul_nonneg hc (dot_self_nonneg k)) (sub_nonneg.2 (dot_sq_le k v))
  nlinarith [sq_nonneg ((k ⬝ᵥ k) * (c2 - v ⬝ᵥ v))]

/-- Factorisation of the magnetosonic polynomial through its two real roots. -/
theorem msPoly_eq_mul {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) (z : ℝ) :
    msPoly c2 v k z = (z - zFast c2 v k) * (z - zSlow c2 v k) := by
  have hs := Real.sq_sqrt (disc_nonneg hc v k)
  have hd : disc c2 v k = ((k ⬝ᵥ k) * (c2 + v ⬝ᵥ v)) ^ 2 - 4 * (c2 * (k ⬝ᵥ k) * (k ⬝ᵥ v) ^ 2) := rfl
  unfold msPoly zFast zSlow
  linear_combination (1 / 4 : ℝ) * hs + (1 / 4 : ℝ) * hd

/-- The magnetosonic roots are exactly the fast and slow `ω²`. -/
theorem msPoly_eq_zero_iff {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) (z : ℝ) :
    msPoly c2 v k z = 0 ↔ z = zFast c2 v k ∨ z = zSlow c2 v k := by
  rw [msPoly_eq_mul hc, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Slow ≤ fast. -/
theorem zSlow_le_zFast (c2 : ℝ) (v k : Fin 3 → ℝ) : zSlow c2 v k ≤ zFast c2 v k := by
  unfold zSlow zFast; linarith [Real.sqrt_nonneg (disc c2 v k)]

/-- Vieta: sum of the magnetosonic roots. -/
theorem zFast_add_zSlow (c2 : ℝ) (v k : Fin 3 → ℝ) :
    zFast c2 v k + zSlow c2 v k = (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) := by
  unfold zFast zSlow; ring

/-- Vieta: product of the magnetosonic roots. -/
theorem zFast_mul_zSlow {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) :
    zFast c2 v k * zSlow c2 v k = c2 * (k ⬝ᵥ k) * (k ⬝ᵥ v) ^ 2 := by
  have hs := Real.sq_sqrt (disc_nonneg hc v k)
  have hd : disc c2 v k = ((k ⬝ᵥ k) * (c2 + v ⬝ᵥ v)) ^ 2 - 4 * (c2 * (k ⬝ᵥ k) * (k ⬝ᵥ v) ^ 2) := rfl
  unfold zFast zSlow
  linear_combination (-1 / 4 : ℝ) * hs - (1 / 4 : ℝ) * hd

/-- A point where the magnetosonic polynomial is `≤ 0` lies between the roots. -/
theorem mem_Icc_of_msPoly_nonpos {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) {x : ℝ}
    (hx : msPoly c2 v k x ≤ 0) : zSlow c2 v k ≤ x ∧ x ≤ zFast c2 v k := by
  rw [msPoly_eq_mul hc] at hx
  have h := zSlow_le_zFast c2 v k
  constructor
  · by_contra hlt; push Not at hlt; nlinarith
  · by_contra hlt; push Not at hlt; nlinarith

/-- Value of the magnetosonic polynomial at the Alfvén `ω²`. -/
theorem msPoly_alfven (c2 : ℝ) (v k : Fin 3 → ℝ) :
    msPoly c2 v k ((k ⬝ᵥ v) ^ 2) = (k ⬝ᵥ v) ^ 2 * ((k ⬝ᵥ v) ^ 2 - (k ⬝ᵥ k) * (v ⬝ᵥ v)) := by
  unfold msPoly; ring

/-- The slow `ω²` is nonnegative (no unstable mode). -/
theorem zSlow_nonneg {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) : 0 ≤ zSlow c2 v k := by
  have hA : 0 ≤ (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) :=
    mul_nonneg (dot_self_nonneg k) (add_nonneg hc (dot_self_nonneg v))
  have hd : disc c2 v k ≤ ((k ⬝ᵥ k) * (c2 + v ⬝ᵥ v)) ^ 2 := by
    unfold disc; nlinarith [mul_nonneg (mul_nonneg hc (dot_self_nonneg k)) (sq_nonneg (k ⬝ᵥ v))]
  have := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq hA] at this
  unfold zSlow; linarith

/-- Mode ordering `ω_s² ≤ ω_A² ≤ ω_f²`. -/
theorem zSlow_le_alfven_le_zFast {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) :
    zSlow c2 v k ≤ (k ⬝ᵥ v) ^ 2 ∧ (k ⬝ᵥ v) ^ 2 ≤ zFast c2 v k := by
  apply mem_Icc_of_msPoly_nonpos hc
  rw [msPoly_alfven]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 (dot_sq_le k v))

/-- `|k|² c²` lies between the slow and fast `ω²`. -/
theorem sound_mem_Icc {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) :
    zSlow c2 v k ≤ (k ⬝ᵥ k) * c2 ∧ (k ⬝ᵥ k) * c2 ≤ zFast c2 v k := by
  apply mem_Icc_of_msPoly_nonpos hc
  have : msPoly c2 v k ((k ⬝ᵥ k) * c2) = c2 * (k ⬝ᵥ k) * ((k ⬝ᵥ v) ^ 2 - (k ⬝ᵥ k) * (v ⬝ᵥ v)) := by
    unfold msPoly; ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc (dot_self_nonneg k))
    (sub_nonpos.2 (dot_sq_le k v))

/-- `|k|² v_A²` lies between the slow and fast `ω²`. -/
theorem alfvenIso_mem_Icc {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) :
    zSlow c2 v k ≤ (k ⬝ᵥ k) * (v ⬝ᵥ v) ∧ (k ⬝ᵥ k) * (v ⬝ᵥ v) ≤ zFast c2 v k := by
  apply mem_Icc_of_msPoly_nonpos hc
  have : msPoly c2 v k ((k ⬝ᵥ k) * (v ⬝ᵥ v)) =
      c2 * (k ⬝ᵥ k) * ((k ⬝ᵥ v) ^ 2 - (k ⬝ᵥ k) * (v ⬝ᵥ v)) := by
    unfold msPoly; ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc (dot_self_nonneg k))
    (sub_nonpos.2 (dot_sq_le k v))

/-- `ω_f² ≤ |k|²(c² + v_A²)`. -/
theorem zFast_le {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) :
    zFast c2 v k ≤ (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) := by
  linarith [zFast_add_zSlow c2 v k, zSlow_nonneg hc v k]

/-- `k ⊥ v_A`: slow mode degenerate (`ω_s = 0`), fast `ω_f² = |k|²(c² + v_A²)`. -/
theorem perpendicular {c2 : ℝ} (hc : 0 ≤ c2) (v k : Fin 3 → ℝ) (h : k ⬝ᵥ v = 0) :
    zSlow c2 v k = 0 ∧ zFast c2 v k = (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) := by
  have hA : 0 ≤ (k ⬝ᵥ k) * (c2 + v ⬝ᵥ v) :=
    mul_nonneg (dot_self_nonneg k) (add_nonneg hc (dot_self_nonneg v))
  have hd : disc c2 v k = ((k ⬝ᵥ k) * (c2 + v ⬝ᵥ v)) ^ 2 := by unfold disc; rw [h]; ring
  unfold zSlow zFast; rw [hd, Real.sqrt_sq hA]; constructor <;> ring

/-- `k ∥ v_A`: the magnetosonic roots are `|k|² max(c², v_A²)` and `|k|² min(c², v_A²)`. -/
theorem parallel {c2 : ℝ} (v k : Fin 3 → ℝ) (h : (k ⬝ᵥ v) ^ 2 = (k ⬝ᵥ k) * (v ⬝ᵥ v)) :
    zFast c2 v k = (k ⬝ᵥ k) * max c2 (v ⬝ᵥ v) ∧ zSlow c2 v k = (k ⬝ᵥ k) * min c2 (v ⬝ᵥ v) := by
  have hd : disc c2 v k = ((k ⬝ᵥ k) * (c2 - v ⬝ᵥ v)) ^ 2 := by rw [disc_eq, h]; ring
  have hk := dot_self_nonneg k
  unfold zSlow zFast; rw [hd, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hk]
  rcases le_total c2 (v ⬝ᵥ v) with h1 | h1
  · rw [abs_of_nonpos (sub_nonpos.2 h1), max_eq_right h1, min_eq_left h1]; constructor <;> ring
  · rw [abs_of_nonneg (sub_nonneg.2 h1), max_eq_left h1, min_eq_right h1]; constructor <;> ring

end Real

/-- The wave operator only sees `v_A` up to sign. -/
theorem waveOp_neg (c2 : 𝕜) (v k ξ : Fin 3 → 𝕜) : waveOp c2 (-v) k ξ = waveOp c2 v k ξ := by
  simp only [waveOp, dotProduct_neg, neg_dotProduct, neg_neg, smul_neg]
  rw [show (-(k ⬝ᵥ v)) ^ 2 = (k ⬝ᵥ v) ^ 2 by ring, neg_mul, neg_mul, neg_smul, sub_neg_eq_add,
    mul_neg, neg_neg]
  module

/-- The quadratic form `k ↦ (k·v)²` determines `v` up to sign. -/
theorem sq_dot_eq_iff (v w : Fin 3 → ℝ) :
    (∀ k : Fin 3 → ℝ, (k ⬝ᵥ v) ^ 2 = (k ⬝ᵥ w) ^ 2) ↔ v = w ∨ v = -w := by
  constructor
  · intro h
    have hij : ∀ i j, v i * v j = w i * w j := by
      intro i j
      have h1 := h (Pi.single i 1)
      have h2 := h (Pi.single j 1)
      have h3 := h (Pi.single i 1 + Pi.single j 1)
      simp only [add_dotProduct, single_dotProduct, one_mul] at h1 h2 h3
      linear_combination (1 / 2 : ℝ) * h3 - (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2
    by_cases hv : ∃ i, v i ≠ 0
    · obtain ⟨i, hi⟩ := hv
      have hii := hij i i
      rcases (sq_eq_sq_iff_eq_or_eq_neg).1 (show w i ^ 2 = v i ^ 2 by linear_combination -hii)
        with hw | hw
      · left; funext j
        have := hij i j; rw [hw] at this
        exact mul_left_cancel₀ hi this
      · right; funext j
        have := hij i j; rw [hw] at this
        simp only [Pi.neg_apply]
        exact mul_left_cancel₀ hi (by linear_combination this)
    · push Not at hv
      left; funext j
      have := hij j j; rw [hv j] at this
      simp only [mul_zero] at this
      rw [hv j]; exact (mul_self_eq_zero.1 this.symm).symm
  · rintro (rfl | rfl) k
    · rfl
    · simp [dotProduct_neg]

/-- Ideal compressible MHD background. -/
structure MHDMedium where
  rho : ℝ
  p0 : ℝ
  gamma : ℝ
  mu0 : ℝ
  B0 : Fin 3 → ℝ

namespace MHDMedium

variable (m : MHDMedium)

/-- Physical background: `ρ, p₀, γ, μ₀ > 0`. -/
def IsPhysical : Prop := 0 < m.rho ∧ 0 < m.p0 ∧ 0 < m.gamma ∧ 0 < m.mu0

/-- Adiabatic sound speed² `γ p₀ / ρ`. -/
noncomputable def cs2 : ℝ := m.gamma * m.p0 / m.rho

/-- Alfvén velocity `B₀ / √(μ₀ ρ)`. -/
noncomputable def vA : Fin 3 → ℝ := (Real.sqrt (m.mu0 * m.rho))⁻¹ • m.B0

/-- Alfvén `ω² = (k·v_A)²`. -/
noncomputable def alfvenSq (k : Fin 3 → ℝ) : ℝ := (k ⬝ᵥ m.vA) ^ 2
/-- Fast magnetosonic `ω²`. -/
noncomputable def fastSq (k : Fin 3 → ℝ) : ℝ := zFast m.cs2 m.vA k
/-- Slow magnetosonic `ω²`. -/
noncomputable def slowSq (k : Fin 3 → ℝ) : ℝ := zSlow m.cs2 m.vA k

/-- Mode-resolved dispersion data `(ω_A², ω_f², ω_s²)` at wave vector `k`. -/
noncomputable def data (k : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (m.alfvenSq k, m.fastSq k, m.slowSq k)

variable {m}

/-- Positive sound speed². -/
theorem cs2_pos (hm : m.IsPhysical) : 0 < m.cs2 := by
  obtain ⟨h1, h2, h3, -⟩ := hm; unfold cs2; positivity

/-- `v_A² = |B₀|² / (μ₀ ρ)`. -/
theorem vA_dot_vA (hm : m.IsPhysical) : m.vA ⬝ᵥ m.vA = m.B0 ⬝ᵥ m.B0 / (m.mu0 * m.rho) := by
  obtain ⟨h1, -, -, h4⟩ := hm
  have hp : 0 ≤ m.mu0 * m.rho := by positivity
  simp only [vA, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp]; field_simp

/-- `ω_A² = (k·B₀)² / (μ₀ ρ)`. -/
theorem alfvenSq_eq (hm : m.IsPhysical) (k : Fin 3 → ℝ) :
    m.alfvenSq k = (k ⬝ᵥ m.B0) ^ 2 / (m.mu0 * m.rho) := by
  obtain ⟨h1, -, -, h4⟩ := hm
  have hp : 0 ≤ m.mu0 * m.rho := by positivity
  simp only [alfvenSq, vA, dotProduct_smul, smul_eq_mul]
  rw [mul_pow, inv_pow, Real.sq_sqrt hp]; field_simp

end MHDMedium

/-- Scaling of the discriminant. -/
theorem disc_smul (u c2 : ℝ) (v k : Fin 3 → ℝ) :
    disc (u ^ 2 * c2) (u • v) k = (u ^ 2) ^ 2 * disc c2 v k := by
  simp only [disc, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

/-- Homogeneity of the fast root under `(c², v) ↦ (u² c², u v)`. -/
theorem zFast_smul (u c2 : ℝ) (v k : Fin 3 → ℝ) :
    zFast (u ^ 2 * c2) (u • v) k = u ^ 2 * zFast c2 v k := by
  have h : Real.sqrt (disc (u ^ 2 * c2) (u • v) k) = u ^ 2 * Real.sqrt (disc c2 v k) := by
    rw [disc_smul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold zFast; rw [h]; simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

/-- Homogeneity of the slow root under `(c², v) ↦ (u² c², u v)`. -/
theorem zSlow_smul (u c2 : ℝ) (v k : Fin 3 → ℝ) :
    zSlow (u ^ 2 * c2) (u • v) k = u ^ 2 * zSlow c2 v k := by
  have h : Real.sqrt (disc (u ^ 2 * c2) (u • v) k) = u ^ 2 * Real.sqrt (disc c2 v k) := by
    rw [disc_smul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold zSlow; rw [h]; simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

/-- The fast root only sees `v_A` up to sign. -/
theorem zFast_neg (c2 : ℝ) (v k : Fin 3 → ℝ) : zFast c2 (-v) k = zFast c2 v k := by
  simp [zFast, disc, dotProduct_neg]

/-- The slow root only sees `v_A` up to sign. -/
theorem zSlow_neg (c2 : ℝ) (v k : Fin 3 → ℝ) : zSlow c2 (-v) k = zSlow c2 v k := by
  simp [zSlow, disc, dotProduct_neg]

namespace MHDMedium

variable {m m' : MHDMedium}

/-- Identifiability: the dispersion data of two media agree for every `k` iff they have the
same sound speed and the same Alfvén velocity up to sign. -/
theorem data_eq_iff (m m' : MHDMedium) :
    (∀ k, m.data k = m'.data k) ↔ m.cs2 = m'.cs2 ∧ (m.vA = m'.vA ∨ m.vA = -m'.vA) := by
  constructor
  · intro h
    have hv : m.vA = m'.vA ∨ m.vA = -m'.vA :=
      (sq_dot_eq_iff _ _).1 fun k => congrArg Prod.fst (h k)
    refine ⟨?_, hv⟩
    have hk := h (Pi.single 0 1)
    simp only [data, Prod.mk.injEq] at hk
    have e := zFast_add_zSlow m.cs2 m.vA (Pi.single 0 1)
    have e' := zFast_add_zSlow m'.cs2 m'.vA (Pi.single 0 1)
    have hvv : m.vA ⬝ᵥ m.vA = m'.vA ⬝ᵥ m'.vA := by
      rcases hv with hv | hv <;> rw [hv]; simp
    simp only [fastSq, slowSq] at hk
    rw [hk.2.1, hk.2.2, e'] at e
    simp only [single_dotProduct, one_mul, Pi.single_eq_same] at e
    linarith
  · rintro ⟨hc, hv | hv⟩ k
    · simp [data, alfvenSq, fastSq, slowSq, hc, hv]
    · simp [data, alfvenSq, fastSq, slowSq, hc, hv, zFast_neg, zSlow_neg, dotProduct_neg]

/-- Rescale `(ρ, p₀, B₀) ↦ (sρ, s p₀, √s B₀)`. -/
noncomputable def scale (m : MHDMedium) (s : ℝ) : MHDMedium :=
  ⟨s * m.rho, s * m.p0, m.gamma, m.mu0, Real.sqrt s • m.B0⟩

/-- Rescaling preserves physicality. -/
theorem scale_isPhysical (hm : m.IsPhysical) {s : ℝ} (hs : 0 < s) : (m.scale s).IsPhysical := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  exact ⟨mul_pos hs h1, mul_pos hs h2, h3, h4⟩

/-- The rescaling `(ρ, p₀, B₀) ↦ (sρ, s p₀, √s B₀)` is invisible to every wave. -/
theorem data_scale (hm : m.IsPhysical) {s : ℝ} (hs : 0 < s) (k : Fin 3 → ℝ) :
    (m.scale s).data k = m.data k := by
  have hc : (m.scale s).cs2 = m.cs2 := by
    simp only [cs2, scale]; field_simp [hs.ne', hm.1.ne']
  have hv : (m.scale s).vA = m.vA := by
    simp only [vA, scale, smul_smul]
    congr 1
    rw [show m.mu0 * (s * m.rho) = s * (m.mu0 * m.rho) by ring, Real.sqrt_mul hs.le, mul_inv]
    field_simp [(Real.sqrt_pos.2 hs).ne']
  simp [data, alfvenSq, fastSq, slowSq, hc, hv]

/-- Density is not identifiable from wave data alone. -/
theorem rho_not_identifiable (hm : m.IsPhysical) :
    ∃ m' : MHDMedium, m'.IsPhysical ∧ (∀ k, m'.data k = m.data k) ∧ m'.rho ≠ m.rho :=
  ⟨m.scale 2, scale_isPhysical hm two_pos, data_scale hm two_pos, by
    simp only [scale]; have := hm.1; intro h; linarith⟩

/-- Same background with the density replaced by `r`. -/
def withRho (m : MHDMedium) (r : ℝ) : MHDMedium := ⟨r, m.p0, m.gamma, m.mu0, m.B0⟩

/-- Sound speed² under a density contrast `s`. -/
theorem cs2_withRho (hm : m.IsPhysical) {s : ℝ} (hs : 0 < s) :
    (m.withRho (s * m.rho)).cs2 = (Real.sqrt s)⁻¹ ^ 2 * m.cs2 := by
  simp only [cs2, withRho, inv_pow, Real.sq_sqrt hs.le]; field_simp [hs.ne', hm.1.ne']

/-- Alfvén velocity under a density contrast `s`. -/
theorem vA_withRho {s : ℝ} (hs : 0 < s) :
    (m.withRho (s * m.rho)).vA = (Real.sqrt s)⁻¹ • m.vA := by
  simp only [vA, withRho, smul_smul]
  congr 1
  rw [show m.mu0 * (s * m.rho) = s * (m.mu0 * m.rho) by ring, Real.sqrt_mul hs.le, mul_inv]

/-- A density contrast `s` (fixed `p₀, B₀`) divides every `ω²` by `s`. -/
theorem data_withRho (hm : m.IsPhysical) {s : ℝ} (hs : 0 < s) (k : Fin 3 → ℝ) :
    (m.withRho (s * m.rho)).data k = (m.alfvenSq k / s, m.fastSq k / s, m.slowSq k / s) := by
  have hu : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  simp only [data, alfvenSq, fastSq, slowSq, cs2_withRho hm hs, vA_withRho hs, zFast_smul,
    zSlow_smul, dotProduct_smul, smul_eq_mul, mul_pow]
  rw [hu]; simp only [div_eq_inv_mul]

/-- Density contrast recovery from one Alfvén datum with `k·B₀ ≠ 0`. -/
theorem density_contrast_eq (hm : m.IsPhysical) {s : ℝ} (hs : 0 < s) {k : Fin 3 → ℝ}
    (hk : k ⬝ᵥ m.B0 ≠ 0) : s = m.alfvenSq k / (m.withRho (s * m.rho)).alfvenSq k := by
  have h := congrArg Prod.fst (data_withRho hm hs k)
  simp only [data] at h
  have hA : m.alfvenSq k ≠ 0 := by
    rw [alfvenSq_eq hm]; have := hm.1; have := hm.2.2.2; positivity
  rw [h]; field_simp

/-- Known density: `B₀` is recovered up to sign. -/
theorem field_recovery (hm : m.IsPhysical) (hrho : m'.rho = m.rho) (hmu : m'.mu0 = m.mu0)
    (h : ∀ k, m'.data k = m.data k) : m'.B0 = m.B0 ∨ m'.B0 = -m.B0 := by
  have hpos : 0 < Real.sqrt (m.mu0 * m.rho) := Real.sqrt_pos.2 (mul_pos hm.2.2.2 hm.1)
  rcases ((data_eq_iff m' m).1 h).2 with hv | hv <;>
    simp only [vA, hrho, hmu] at hv
  · left; exact smul_right_injective _ (inv_ne_zero hpos.ne') hv
  · right; rw [← smul_neg] at hv; exact smul_right_injective _ (inv_ne_zero hpos.ne') hv

/-- Known nonzero field: the density is recovered. -/
theorem density_recovery (hm : m.IsPhysical) (hm' : m'.IsPhysical) (hB : m'.B0 = m.B0)
    (hmu : m'.mu0 = m.mu0) (hB0 : m.B0 ≠ 0) (h : ∀ k, m'.data k = m.data k) : m'.rho = m.rho := by
  have hvv : m'.vA ⬝ᵥ m'.vA = m.vA ⬝ᵥ m.vA := by
    rcases ((data_eq_iff m' m).1 h).2 with hv | hv <;> rw [hv]; simp
  rw [vA_dot_vA hm', vA_dot_vA hm, hB, hmu] at hvv
  have hbb : m.B0 ⬝ᵥ m.B0 ≠ 0 := fun h0 => hB0 (dotProduct_self_eq_zero.1 h0)
  have h1 := hm.1; have h1' := hm'.1; have h4 := hm.2.2.2
  field_simp at hvv
  exact hvv.symm

/-- Known density and `γ`: the background pressure is recovered. -/
theorem pressure_recovery (hm : m.IsPhysical) (hrho : m'.rho = m.rho)
    (hg : m'.gamma = m.gamma) (h : ∀ k, m'.data k = m.data k) : m'.p0 = m.p0 := by
  have hc := ((data_eq_iff m' m).1 h).1
  simp only [cs2, hrho, hg] at hc
  have := hm.1; have := hm.2.2.1
  field_simp at hc
  exact hc

end MHDMedium
/-- The wave operator in terms of the field: `K(k)ξ` with `v = c B` in curl form. -/
theorem waveOp_smul (c2 c : 𝕜) (v k ξ : Fin 3 → 𝕜) :
    waveOp c2 (c • v) k ξ = c2 • ((k ⬝ᵥ ξ) • k) + c ^ 2 • ((k ⨯₃ (k ⨯₃ (ξ ⨯₃ v))) ⨯₃ v) := by
  rw [magnetic_symbol]
  simp only [waveOp, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub, smul_add, smul_smul]
  module

section PDE

open Complex

/-- Coordinate partial derivative `∂_j`. -/
noncomputable def pd (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  deriv (fun s : ℝ => f (x + s • Pi.single j 1)) 0

/-- Gradient. -/
noncomputable def grad (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℂ := fun j => pd j f x

/-- Divergence. -/
noncomputable def div (F : (Fin 3 → ℝ) → Fin 3 → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  ∑ j, pd j (fun y => F y j) x

/-- Curl. -/
noncomputable def curl (F : (Fin 3 → ℝ) → Fin 3 → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  ![pd 1 (fun y => F y 2) x - pd 2 (fun y => F y 1) x,
    pd 2 (fun y => F y 0) x - pd 0 (fun y => F y 2) x,
    pd 0 (fun y => F y 1) x - pd 1 (fun y => F y 0) x]

/-- Real vector as a complex vector. -/
def ofR (v : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (v i : ℂ)

/-- Linearised ideal-MHD force `F(ξ) = ∇(γp₀ ∇·ξ) + μ₀⁻¹ (∇ × (∇ × (ξ × B₀))) × B₀`
(homogeneous, current-free background). -/
noncomputable def force (m : MHDMedium) (ξ : (Fin 3 → ℝ) → Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    Fin 3 → ℂ :=
  ((m.gamma * m.p0 : ℝ) : ℂ) • grad (div ξ) x
    + ((m.mu0⁻¹ : ℝ) : ℂ) • (curl (curl fun y => ξ y ⨯₃ ofR m.B0) x ⨯₃ ofR m.B0)

/-- Time-harmonic linear ideal MHD (`e^{-iωt}`): `ρω² ξ + F(ξ) = 0`. -/
def SolvesMHD (m : MHDMedium) (ω : ℝ) (ξ : (Fin 3 → ℝ) → Fin 3 → ℂ) : Prop :=
  ∀ x, ((m.rho * ω ^ 2 : ℝ) : ℂ) • ξ x + force m ξ x = 0

/-- Plane wave `a e^{i k·x}`. -/
noncomputable def planeWave (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  cexp (I * ((k ⬝ᵥ x : ℝ) : ℂ)) • a

/-- `∂_j e^{ik·x} c = i k_j e^{ik·x} c`. -/
theorem pd_exp (k : Fin 3 → ℝ) (c : ℂ) (j : Fin 3) (x : Fin 3 → ℝ) :
    pd j (fun y => cexp (I * ((k ⬝ᵥ y : ℝ) : ℂ)) * c) x
      = I * k j * (cexp (I * ((k ⬝ᵥ x : ℝ) : ℂ)) * c) := by
  unfold pd
  have hf : (fun s : ℝ => cexp (I * ((k ⬝ᵥ (x + s • Pi.single j 1) : ℝ) : ℂ)) * c)
      = fun s : ℝ => cexp (I * ((k ⬝ᵥ x + s * k j : ℝ) : ℂ)) * c := by
    funext s; simp [dotProduct_add, dotProduct_smul, dotProduct_single, mul_comm]
  rw [hf]
  have h1 : HasDerivAt (fun s : ℝ => k ⬝ᵥ x + s * k j) (1 * k j) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (k j)).const_add _
  have h2 := ((h1.ofReal_comp.const_mul I).cexp).mul_const c
  rw [h2.deriv]; simp; ring

/-- Components of a plane wave. -/
theorem planeWave_apply (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) (y : Fin 3 → ℝ) (i : Fin 3) :
    planeWave k a y i = cexp (I * ((k ⬝ᵥ y : ℝ) : ℂ)) * a i := rfl

/-- Partial derivatives of plane-wave components. -/
theorem pd_planeWave (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    pd j (fun y => planeWave k a y i) x = I * k j * planeWave k a x i := by
  simp only [planeWave_apply]; exact pd_exp k (a i) j x

/-- `∇ × (a e^{ik·x}) = (ik × a) e^{ik·x}`. -/
theorem curl_planeWave (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) :
    curl (planeWave k a) = planeWave k (I • (ofR k ⨯₃ a)) := by
  funext x i
  simp only [curl, pd_planeWave]
  fin_cases i <;> simp [planeWave_apply, cross_apply, ofR] <;> ring

/-- `∇·(a e^{ik·x}) = i(k·a) e^{ik·x}`. -/
theorem div_planeWave (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) :
    div (planeWave k a) = fun y => cexp (I * ((k ⬝ᵥ y : ℝ) : ℂ)) * (I * (ofR k ⬝ᵥ a)) := by
  funext x
  simp only [div, pd_planeWave]
  simp only [planeWave_apply, Fin.sum_univ_three, dotProduct, ofR]; ring

/-- `∇∇·(a e^{ik·x}) = -(k·a) k e^{ik·x}`. -/
theorem grad_div_planeWave (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    grad (div (planeWave k a)) x = planeWave k (-(ofR k ⬝ᵥ a) • ofR k) x := by
  rw [div_planeWave]; funext j
  simp only [grad, pd_exp, planeWave_apply, ofR, Pi.smul_apply, smul_eq_mul]
  ring_nf; rw [I_sq]; ring

/-- Cross product of a plane wave with a constant vector. -/
theorem cross_planeWave (k : Fin 3 → ℝ) (a b : Fin 3 → ℂ) :
    (fun y => planeWave k a y ⨯₃ b) = planeWave k (a ⨯₃ b) := by
  funext y i
  fin_cases i <;> simp [planeWave_apply, cross_apply] <;> ring

/-- The MHD force on a plane wave. -/
theorem force_planeWave (m : MHDMedium) (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    force m (planeWave k a) x = cexp (I * ((k ⬝ᵥ x : ℝ) : ℂ)) •
      -(((m.gamma * m.p0 : ℝ) : ℂ) • ((ofR k ⬝ᵥ a) • ofR k)
        + ((m.mu0⁻¹ : ℝ) : ℂ) • ((ofR k ⨯₃ (ofR k ⨯₃ (a ⨯₃ ofR m.B0))) ⨯₃ ofR m.B0)) := by
  have hc : curl (curl (planeWave k (a ⨯₃ ofR m.B0))) x
      = planeWave k (-(ofR k ⨯₃ (ofR k ⨯₃ (a ⨯₃ ofR m.B0)))) x := by
    rw [curl_planeWave, curl_planeWave]
    simp only [planeWave, map_smul, smul_smul]
    rw [I_mul_I, mul_neg_one, neg_smul, smul_neg]
  rw [force, cross_planeWave, hc, grad_div_planeWave]
  simp only [planeWave, neg_smul, smul_neg, map_smul, LinearMap.smul_apply, LinearMap.neg_apply,
    map_neg]
  rw [smul_comm _ (cexp _), smul_comm _ (cexp _)]
  module

/-- Dot products commute with the real-to-complex cast. -/
theorem ofR_dot (u w : Fin 3 → ℝ) : ofR u ⬝ᵥ ofR w = ((u ⬝ᵥ w : ℝ) : ℂ) := by
  simp [dotProduct, ofR]

/-- The magnetosonic polynomial commutes with the cast. -/
theorem msPoly_ofR (c2 z : ℝ) (v k : Fin 3 → ℝ) :
    msPoly (c2 : ℂ) (ofR v) (ofR k) (z : ℂ) = ((msPoly c2 v k z : ℝ) : ℂ) := by
  simp only [msPoly, ofR_dot]; push_cast; ring

/-- `ρ K(k) a` equals the force symbol written with `γp₀` and `μ₀⁻¹`. -/
theorem rho_smul_waveOp (m : MHDMedium) (hm : m.IsPhysical) (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) :
    ((m.rho : ℝ) : ℂ) • waveOp (m.cs2 : ℂ) (ofR m.vA) (ofR k) a =
      ((m.gamma * m.p0 : ℝ) : ℂ) • ((ofR k ⬝ᵥ a) • ofR k)
        + ((m.mu0⁻¹ : ℝ) : ℂ) • ((ofR k ⨯₃ (ofR k ⨯₃ (a ⨯₃ ofR m.B0))) ⨯₃ ofR m.B0) := by
  obtain ⟨h1, -, -, h4⟩ := hm
  have hvA : ofR m.vA = (((Real.sqrt (m.mu0 * m.rho))⁻¹ : ℝ) : ℂ) • ofR m.B0 := by
    funext i; simp [ofR, MHDMedium.vA]
  have e1 : ((m.rho : ℝ) : ℂ) * (m.cs2 : ℂ) = ((m.gamma * m.p0 : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1; unfold MHDMedium.cs2; field_simp
  have e2 : ((m.rho : ℝ) : ℂ) * (((Real.sqrt (m.mu0 * m.rho))⁻¹ : ℝ) : ℂ) ^ 2 =
      ((m.mu0⁻¹ : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← ofReal_mul]; congr 1
    rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [hvA, waveOp_smul, ← e1, ← e2]
  module

/-- A plane wave at the origin. -/
theorem planeWave_zero (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) : planeWave k a 0 = a := by
  simp [planeWave]

/-- A plane wave solves time-harmonic linear ideal MHD iff `K(k) a = ω² a`. -/
theorem solves_planeWave_iff (m : MHDMedium) (hm : m.IsPhysical) (ω : ℝ) (k : Fin 3 → ℝ)
    (a : Fin 3 → ℂ) :
    SolvesMHD m ω (planeWave k a) ↔
      waveOp (m.cs2 : ℂ) (ofR m.vA) (ofR k) a = ((ω ^ 2 : ℝ) : ℂ) • a := by
  have hr : ((m.rho : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.1.ne'
  have hw := rho_smul_waveOp m hm k a
  have hcast : ((m.rho * ω ^ 2 : ℝ) : ℂ) • a = ((m.rho : ℝ) : ℂ) • (((ω ^ 2 : ℝ) : ℂ) • a) := by
    rw [smul_smul, ← ofReal_mul]
  constructor
  · intro h
    have h0 := h 0
    rw [force_planeWave, planeWave_zero] at h0
    simp only [dotProduct_zero, ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h0
    rw [← hw, hcast, ← sub_eq_add_neg, sub_eq_zero] at h0
    exact (smul_right_injective _ hr h0).symm
  · intro h x
    rw [force_planeWave, ← hw, h, ← hcast]
    simp only [planeWave]
    rw [smul_neg, smul_comm, add_neg_cancel]

/-- Plane-wave dispersion relation of ideal linear MHD (`e^{-iωt}`). -/
theorem mhd_dispersion (m : MHDMedium) (hm : m.IsPhysical) (ω : ℝ) (k : Fin 3 → ℝ) :
    (∃ a : Fin 3 → ℂ, a ≠ 0 ∧ SolvesMHD m ω (planeWave k a)) ↔
      ω ^ 2 = m.alfvenSq k ∨ ω ^ 2 = m.fastSq k ∨ ω ^ 2 = m.slowSq k := by
  have : (∃ a : Fin 3 → ℂ, a ≠ 0 ∧ SolvesMHD m ω (planeWave k a)) ↔
      ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ waveOp (m.cs2 : ℂ) (ofR m.vA) (ofR k) a = ((ω ^ 2 : ℝ) : ℂ) • a := by
    simp only [solves_planeWave_iff m hm]
  rw [this, eigen_iff, ofR_dot, msPoly_ofR, ← ofReal_pow, ofReal_inj, ofReal_eq_zero,
    msPoly_eq_zero_iff (m.cs2_pos hm).le]
  rfl

/-- Alfvén waves: polarised `⊥ k, B₀`, they solve the system at `ω² = (k·v_A)²` and are
incompressible (no density perturbation `δρ = -ρ ∇·ξ`). -/
theorem alfven_planeWave (m : MHDMedium) (hm : m.IsPhysical) {ω : ℝ} (k : Fin 3 → ℝ)
    {a : Fin 3 → ℂ} (hka : ofR k ⬝ᵥ a = 0) (hBa : ofR m.B0 ⬝ᵥ a = 0)
    (hω : ω ^ 2 = m.alfvenSq k) :
    SolvesMHD m ω (planeWave k a) ∧ div (planeWave k a) = 0 := by
  have hva : ofR m.vA ⬝ᵥ a = 0 := by
    have : ofR m.vA = (((Real.sqrt (m.mu0 * m.rho))⁻¹ : ℝ) : ℂ) • ofR m.B0 := by
      funext i; simp [ofR, MHDMedium.vA]
    rw [this, smul_dotProduct, hBa, smul_zero]
  refine ⟨(solves_planeWave_iff m hm ω k a).2 ?_, ?_⟩
  · simp [waveOp, hka, hva, hω, MHDMedium.alfvenSq, ofR_dot]
  · rw [div_planeWave, hka]; funext y; simp

/-- Time-domain linear ideal MHD: `ρ ∂ₜ² ξ = F(ξ)`. -/
def SolvesMHDTime (m : MHDMedium) (Ξ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℂ) : Prop :=
  ∀ t x, ((m.rho : ℝ) : ℂ) • deriv (fun s => deriv (fun r => Ξ r x) s) t = force m (Ξ t) x

/-- First time derivative of `e^{-iωt} v`. -/
theorem deriv_deriv_exp (ω : ℝ) (v : Fin 3 → ℂ) :
    (fun s : ℝ => deriv (fun r : ℝ => cexp (-I * ω * (r : ℂ)) • v) s)
      = fun s : ℝ => (cexp (-I * ω * (s : ℂ)) * (-I * ω)) • v := by
  funext s
  have h : HasDerivAt (fun r : ℝ => -I * ω * (r : ℂ)) (-I * ω * 1) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (-I * ω))
  rw [(h.cexp.smul_const v).deriv, mul_one]

/-- The force is linear in the plane-wave amplitude. -/
theorem force_smul_planeWave (m : MHDMedium) (k : Fin 3 → ℝ) (e : ℂ) (a : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) : force m (planeWave k (e • a)) x = e • force m (planeWave k a) x := by
  rw [force_planeWave, force_planeWave]
  simp only [map_smul, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
  rw [smul_comm e (cexp _)]
  congr 1
  module

/-- `e^{-iωt} ξ` solves the time-domain system iff `ξ` solves the time-harmonic one. -/
theorem timeHarmonic_iff (m : MHDMedium) (ω : ℝ) (k : Fin 3 → ℝ)
    (a : Fin 3 → ℂ) :
    SolvesMHDTime m (fun t => planeWave k (cexp (-I * ω * t) • a)) ↔
      SolvesMHD m ω (planeWave k a) := by
  have hT : ∀ x, (fun r : ℝ => planeWave k (cexp (-I * ω * (r : ℂ)) • a) x)
      = fun r : ℝ => cexp (-I * ω * (r : ℂ)) • planeWave k a x := by
    intro x; funext r; simp only [planeWave]; rw [smul_comm]
  have hdd : ∀ (t : ℝ) x,
      deriv (fun s : ℝ => deriv (fun r : ℝ => planeWave k (cexp (-I * ω * (r : ℂ)) • a) x) s) t
        = cexp (-I * ω * (t : ℂ)) • (-((ω ^ 2 : ℝ) : ℂ) • planeWave k a x) := by
    intro t x
    simp only [hT, deriv_deriv_exp]
    have h : HasDerivAt (fun r : ℝ => -I * ω * (r : ℂ)) (-I * ω * 1) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-I * ω))
    rw [((h.cexp.mul_const (-I * ω)).smul_const _).deriv, smul_smul]
    congr 1; push_cast; ring_nf; rw [I_sq]; ring
  constructor
  · intro h x
    have h0 := h 0 x
    beta_reduce at h0
    rw [hdd, force_smul_planeWave] at h0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h0
    rw [ofReal_mul, ← smul_smul, ← h0]
    module
  · intro h t x
    beta_reduce
    rw [hdd, force_smul_planeWave, smul_comm]
    congr 1
    have := h x
    rw [ofReal_mul, ← smul_smul] at this
    rw [eq_neg_of_add_eq_zero_right this]
    module

end PDE

namespace MHDMedium

variable {m : MHDMedium}

/-- Definition of the Alfvén velocity. -/
theorem vA_eq_smul (m : MHDMedium) : m.vA = (Real.sqrt (m.mu0 * m.rho))⁻¹ • m.B0 := rfl

/-- Slow `ω² ≥ 0`. -/
theorem slowSq_nonneg (hm : m.IsPhysical) (k : Fin 3 → ℝ) : 0 ≤ m.slowSq k :=
  zSlow_nonneg (m.cs2_pos hm).le _ _

/-- Slow ≤ Alfvén. -/
theorem slowSq_le_alfvenSq (hm : m.IsPhysical) (k : Fin 3 → ℝ) : m.slowSq k ≤ m.alfvenSq k :=
  (zSlow_le_alfven_le_zFast (m.cs2_pos hm).le _ _).1

/-- Alfvén ≤ fast. -/
theorem alfvenSq_le_fastSq (hm : m.IsPhysical) (k : Fin 3 → ℝ) : m.alfvenSq k ≤ m.fastSq k :=
  (zSlow_le_alfven_le_zFast (m.cs2_pos hm).le _ _).2

/-- Propagation `⊥ B₀`: Alfvén and slow `ω = 0`; only the fast wave propagates. -/
theorem perpendicular_modes (hm : m.IsPhysical) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ m.B0 = 0) :
    m.alfvenSq k = 0 ∧ m.slowSq k = 0 ∧ m.fastSq k = (k ⬝ᵥ k) * (m.cs2 + m.vA ⬝ᵥ m.vA) := by
  have h : k ⬝ᵥ m.vA = 0 := by rw [vA_eq_smul, dotProduct_smul, hk, smul_zero]
  obtain ⟨h1, h2⟩ := perpendicular (m.cs2_pos hm).le m.vA k h
  exact ⟨by simp [alfvenSq, h], h1, h2⟩

/-- Same background with the magnetic field replaced by `B`. -/
def withB (m : MHDMedium) (B : Fin 3 → ℝ) : MHDMedium := ⟨m.rho, m.p0, m.gamma, m.mu0, B⟩

/-- Magnetic contrast `B₀ ↦ t B₀` multiplies `ω_A²` by `t²`. -/
theorem alfvenSq_withB (m : MHDMedium) (t : ℝ) (k : Fin 3 → ℝ) :
    (m.withB (t • m.B0)).alfvenSq k = t ^ 2 * m.alfvenSq k := by
  simp only [alfvenSq, vA, withB, smul_comm _ t, dotProduct_smul, smul_eq_mul]; ring

/-- Magnetic contrast recovery (`t²`) from one Alfvén datum with `k·B₀ ≠ 0`. -/
theorem field_contrast_eq (hm : m.IsPhysical) (t : ℝ) {k : Fin 3 → ℝ} (hk : k ⬝ᵥ m.B0 ≠ 0) :
    t ^ 2 = (m.withB (t • m.B0)).alfvenSq k / m.alfvenSq k := by
  have hA : m.alfvenSq k ≠ 0 := by
    rw [alfvenSq_eq hm]; have := hm.1; have := hm.2.2.2; positivity
  rw [alfvenSq_withB]; field_simp

end MHDMedium

/-- Capstone: dispersion, mode ordering, perpendicular degeneracy and identifiability. -/
theorem mhd_alfven_wave_tomography (m : MHDMedium) (hm : m.IsPhysical) :
    (∀ (k : Fin 3 → ℝ) (ω : ℝ), (∃ a : Fin 3 → ℂ, a ≠ 0 ∧ SolvesMHD m ω (planeWave k a)) ↔
      ω ^ 2 = m.alfvenSq k ∨ ω ^ 2 = m.fastSq k ∨ ω ^ 2 = m.slowSq k) ∧
    (∀ k, 0 ≤ m.slowSq k ∧ m.slowSq k ≤ m.alfvenSq k ∧ m.alfvenSq k ≤ m.fastSq k) ∧
    (∀ k, k ⬝ᵥ m.B0 = 0 → m.alfvenSq k = 0 ∧ m.slowSq k = 0) ∧
    (∀ m' : MHDMedium, (∀ k, m'.data k = m.data k) ↔
      m'.cs2 = m.cs2 ∧ (m'.vA = m.vA ∨ m'.vA = -m.vA)) ∧
    (∃ m' : MHDMedium, m'.IsPhysical ∧ (∀ k, m'.data k = m.data k) ∧ m'.rho ≠ m.rho) :=
  ⟨fun k ω => mhd_dispersion m hm ω k,
    fun k => ⟨m.slowSq_nonneg hm k, m.slowSq_le_alfvenSq hm k, m.alfvenSq_le_fastSq hm k⟩,
    fun _ hk => ⟨(MHDMedium.perpendicular_modes hm hk).1,
      (MHDMedium.perpendicular_modes hm hk).2.1⟩,
    fun m' => MHDMedium.data_eq_iff m' m, MHDMedium.rho_not_identifiable hm⟩

end MathlibExt.Analysis.Scattering.MHDAlfvenWaveScatteringTomography3D
