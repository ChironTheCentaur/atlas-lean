/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Concrete Herglotz Background Connection, Geodesic ODE & Non-Radial Conformal Flow in 3D

This module discharges the abstract background differential-geometric hypotheses of
`NonRadialMetricGeodesicVariation3D` (`B2a`) and `NonRadialConformalGeodesicShooting3D`
(`B2b-conf`) for arbitrary-amplitude curved radial Herglotz metrics `g₀ = n(‖x‖)² |dx|²`
on `B_R ⊂ ℝ³`, and constructs the non-radial conformal geodesic flow and Hamiltonian/Liouville
infrastructure for `g₁ = (1 + f) · g₀` (equivalently `c² · g₀`):

1. **Section 1 — Explicit Radial Herglotz Derivative `Dg₀`, Levi-Civita Connection `Γ₀`, Exact
   Koszul Verification & Closed-Form Lipschitz Bound `L_Γ`:**
   - Proves `hasFDerivAt_norm_sq_real` and constructs the coordinate-free directional metric
     derivative `radialConformalDg β` and explicit Levi-Civita connection
     `radialConformalChristoffel n β z v = (β z / n ‖z‖²) • (⟨z, v⟩ v - (1/2) ‖v‖² z)`.
   - Proves exact Koszul verification (`radialConformalChristoffel_koszul`) and a closed-form
     Lipschitz constant `L_Γ` (`radialConformalChristoffel_lipschitz`) valid both on radial
     shells `r₀ ≤ ‖z‖ ≤ R` (for general `C²` Herglotz `n`) and globally on `closedBall 0 R`
     (for smooth even profiles `n(r) = φ(r²)` such as `quadIndex c₀ c₁`).
   - Proves `radialMetric_sq_hasFDerivWithinAt_of_deriv`, giving `β z = 2 n(‖z‖) n'(‖z‖) / ‖z‖`
     for every `C¹` radial refractive index `n` on `closedBall 0 R \ {0}`.

2. **Section 2 — Travel-Time Constant-Speed Reparameterization of Clairaut Geodesics:**
   - Proves `geodesicXRayIntegral_reparam` (orientation-preserving `C¹` reparameterization
     invariance of `geodesicXRayIntegral`).
   - Proves `clairaut_sym_radius_second_deriv`: the turning-point square-root singularity
     `√(ρ(r)² - p²)` cancels identically upon differentiation, making the symmetric Clairaut
     radius `R_sym(a) = r_rad |a|` globally `C²` on `[-Φ, Φ]` (including at `a = 0`).
   - **CROWN JEWEL 1 (`exists_constant_speed_clairaut_geodesic`):** Reparameterizes D6's
     polar-angle Clairaut curve by travel time `τ(a)` to produce a true constant-speed `C²`
     minimizing `g₀`-geodesic satisfying `γ₀'' + Γ₀(γ₀, γ₀') = 0`, `IsNonRadialGeodesic`,
     `n ‖γ₀ t‖ * ‖γ₀' t‖ = radialBdryDist n R x y`, and matching D6's exact Clairaut X-ray
     integral.

3. **Section 3 — Non-Radial Conformal `g₁ = (1 + f) · g₀` Geodesic Flow & Speed Conservation:**
   - Constructs `conformalPerturbChristoffel` (`Γ₁ = Γ₀ + ΔΓ`) and the phase-space geodesic
     vector field `conformalGeodesicVF : V × V → V × V`, with explicit closed-form norm and
     Lipschitz bounds (`conformalChristoffelDiff_lipschitz`, `conformalGeodesicVF_norm_le`,
     `conformalGeodesicVF_lipschitzOnWith`).
   - **CROWN JEWEL 2A (`exists_nonradial_conformal_geodesic_flow`):** Applies Mathlib's
     Picard–Lindelöf theorem to produce a Lipschitz-continuous local non-radial `g₁`-geodesic
     flow solving `γ₁'' + Γ₁(γ₁, γ₁') = 0`.
   - **CROWN JEWEL 2B–2C (`nonradial_conformal_geodesic_ode_unique`,
     `nonradial_conformal_geodesic_speed_const`):** Proves global-in-ball uniqueness on `[0, 1]`
     and exact conservation of `g₁`-speed `(1 + f(γ₁ t)) n(‖γ₁ t‖)² ‖γ₁' t‖² = const` (strict
     invariance of the unit sphere bundle `S(B_R, g₁)`).

4. **Section 4 — Hamiltonian Geodesic Flow on `T^* B_R`, Legendre Equivalence & 3D Liouville
   Divergence-Free Theorem:**
   - Defines `conformalHamiltonian lam (x, p) = ‖p‖² / (2 lam x)` and its Hamiltonian vector
     field `conformalHamiltonianVF`.
   - **CROWN JEWEL 3A (`conformal_geodesic_iff_hamilton`):** Exact Legendre equivalence
     `p(t) = lam(γ t) • γ'(t)` between the Lagrangian geodesic ODE and Hamilton's equations.
   - **CROWN JEWEL 3B (`conformal_hamiltonian_const`):** Exact energy conservation along
     Hamiltonian trajectories.
   - **CROWN JEWEL 3C (`conformal_hamiltonianVF_div_eq_zero_3D`):** Exact 6D phase-space
     incompressibility `div_{(x,p)} X_{H₁} = 0` on `T^* B_R ⊂ ℝ³ × ℝ³` for every `C¹` conformal
     factor `lam > 0` (the infinitesimal Liouville theorem).

5. **Section 5 — Concrete Strongly Curved 3D Witness (`quadIndex c₀ c₁` & `quadIndex 1 10`):**
   - Explicitly discharges `hDg₀`, `hΓ₀`, `hLip`, and `hgeo₀` on `closedBall 0 R` for
     `quadIndex c₀ c₁`, and instantiates `#1504`'s shooting stability and pseudolinearization
     theorems on `quadIndex 1 10` (`n(r) = 1 + 10 r²` on `B_1 ⊂ ℝ³`). The perturbed geodesic is
     given there as a hypothesis; its existence is not proved.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D

open MeasureTheory Real Set Filter Topology ContinuousLinearMap InnerProductGeometry
open scoped NNReal
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Explicit Radial Herglotz `Dg₀`, Levi-Civita `Γ₀` & Closed-Form `L_Γ` -/

omit [CompleteSpace V] in
/-- Fréchet derivative of the squared Euclidean norm `x ↦ ‖x‖²` in a real inner product space:
`D(‖·‖²)(x)(d) = 2 ⟨x, d⟩`. -/
theorem hasFDerivAt_norm_sq_real (x : V) :
    HasFDerivAt (fun p : V => ‖p‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have heq : (fun t : V => inner ℝ (id t) (id t)) = (fun p : V => ‖p‖ ^ 2) :=
    funext fun p => real_inner_self_eq_norm_sq p
  rw [heq] at h1
  convert h1 using 1
  ext d
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply]
  rw [real_inner_comm x d]
  ring

omit [CompleteSpace V] in
/-- Fréchet derivative of the Euclidean norm `x ↦ ‖x‖` at any nonzero `x : V`:
`D(‖·‖)(x)(d) = ‖x‖⁻¹ ⟨x, d⟩`. -/
theorem hasFDerivAt_norm_real {x : V} (hx : x ≠ 0) :
    HasFDerivAt (fun p : V => ‖p‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsqrt := Real.hasDerivAt_sqrt hsq_pos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt x (hasFDerivAt_norm_sq_real x)
  have heq : ((fun t : ℝ => √t) ∘ fun p : V => ‖p‖ ^ 2) = (fun p : V => ‖p‖) :=
    funext fun p => Real.sqrt_sq (norm_nonneg p)
  rw [heq] at hcomp
  convert hcomp using 1
  ext d
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq hnorm_pos.le]
  field_simp [hnorm_pos.ne']

omit [CompleteSpace V] in
/-- Coordinate-free directional derivative `Dg₀(z)(a, b)(d) = β(z) ⟨a, b⟩ ⟨z, d⟩` of a radial
conformal metric `g₀(z)(a, b) = n(‖z‖)² ⟨a, b⟩` whose squared conformal factor has gradient
`β(z) • z`. -/
noncomputable def radialConformalDg (β : V → ℝ) (z a b : V) : V →L[ℝ] ℝ :=
  (β z * inner ℝ a b) • innerSL ℝ z

omit [CompleteSpace V] in
theorem radialConformalDg_apply (β : V → ℝ) (z a b d : V) :
    radialConformalDg β z a b d = β z * inner ℝ a b * inner ℝ z d := by
  simp only [radialConformalDg, smul_apply, smul_eq_mul, innerSL_apply_apply]

omit [CompleteSpace V] in
/-- If `p ↦ n(‖p‖)²` has Fréchet derivative `β(z) • innerSL ℝ z` within `S` at `z`, then
`p ↦ conformalMetric n p a b` has Fréchet derivative `radialConformalDg β z a b` within `S`. -/
theorem radialConformalMetric_hasFDerivWithinAt {n : ℝ → ℝ} {β : V → ℝ} {S : Set V} {z : V}
    (hsq : HasFDerivWithinAt (fun p : V => n ‖p‖ ^ 2) (β z • innerSL ℝ z) S z) (a b : V) :
    HasFDerivWithinAt (fun p : V => conformalMetric n p a b)
      (radialConformalDg β z a b) S z := by
  have h1 := hsq.mul_const (inner ℝ a b)
  have heq : (fun p : V => n ‖p‖ ^ 2 * inner ℝ a b) = (fun p : V => conformalMetric n p a b) :=
    funext fun p => (conformalMetric_apply n p a b).symm
  rw [heq] at h1
  convert h1 using 1
  ext d
  simp only [radialConformalDg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

omit [CompleteSpace V] in
/-- Explicit Fréchet derivative of `p ↦ n(‖p‖)²` within `closedBall 0 R` at any nonzero
`z ∈ closedBall 0 R`, for any radial refractive index `n` differentiable within `Icc 0 R`. -/
theorem radialMetric_sq_hasFDerivWithinAt_of_deriv {n n' : ℝ → ℝ} {R : ℝ} {z : V}
    (hz_ne : z ≠ 0)
    (hn_d : HasDerivWithinAt n (n' ‖z‖) (Icc 0 R) ‖z‖) :
    HasFDerivWithinAt (fun p : V => n ‖p‖ ^ 2)
      ((2 * n ‖z‖ * n' ‖z‖ / ‖z‖) • innerSL ℝ z) (Metric.closedBall 0 R) z := by
  have hmaps : MapsTo (fun p : V => ‖p‖) (Metric.closedBall (0 : V) R) (Icc 0 R) := fun p hp =>
    ⟨norm_nonneg p, by simpa [Metric.mem_closedBall, dist_zero_right] using hp⟩
  have hn_comp : HasFDerivWithinAt (fun p : V => n ‖p‖)
      (n' ‖z‖ • (‖z‖⁻¹ • innerSL ℝ z)) (Metric.closedBall 0 R) z :=
    hn_d.comp_hasFDerivWithinAt z (hasFDerivAt_norm_real hz_ne).hasFDerivWithinAt hmaps
  have hsq := hn_comp.pow 2
  convert hsq using 1
  ext d
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

omit [CompleteSpace V] in
/-- Explicit Levi-Civita connection `Γ₀(z, v)` of the radial conformal metric
`g₀(z) = n(‖z‖)² |dx|²` with `∇(n(‖z‖)²) = β(z) z`:
`Γ₀(z, v) = (β(z) / n(‖z‖)²) (⟨z, v⟩ v - (1/2) ‖v‖² z)`. -/
noncomputable def radialConformalChristoffel (n : ℝ → ℝ) (β : V → ℝ) (z v : V) : V :=
  (β z / n ‖z‖ ^ 2) • (inner ℝ z v • v - ((1 / 2 : ℝ) * ‖v‖ ^ 2) • z)

omit [CompleteSpace V] in
/-- **Exact Koszul Identity for Radial Herglotz Metrics:** `radialConformalChristoffel n β`
satisfies `g₀(z)(Γ₀(z, v), w) = koszulForm (radialConformalDg β) z v w` identically whenever
`n ‖z‖ ≠ 0`. -/
theorem radialConformalChristoffel_koszul {n : ℝ → ℝ} {β : V → ℝ} {z v w : V}
    (hn : n ‖z‖ ≠ 0) :
    conformalMetric n z (radialConformalChristoffel n β z v) w =
      koszulForm (radialConformalDg β) z v w := by
  have hn2 : n ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
  rw [conformalMetric_apply, radialConformalChristoffel, koszulForm,
    radialConformalDg_apply, radialConformalDg_apply,
    inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp [hn2]

omit [CompleteSpace V] in
/-- Pointwise norm bound for `radialConformalChristoffel n β z v`. -/
theorem radialConformalChristoffel_norm_le {n : ℝ → ℝ} {β : V → ℝ} {R V₀ M_κ : ℝ} {z v : V}
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀) (hz : ‖z‖ ≤ R) (hv : ‖v‖ ≤ V₀)
    (hκ : |β z / n ‖z‖ ^ 2| ≤ M_κ) :
    ‖radialConformalChristoffel n β z v‖ ≤ (3 / 2) * M_κ * R * V₀ ^ 2 := by
  have hQ : ‖inner ℝ z v • v - ((1 / 2 : ℝ) * ‖v‖ ^ 2) • z‖ ≤ (3 / 2) * R * V₀ ^ 2 := by
    have h1 : ‖inner ℝ z v • v‖ ≤ R * V₀ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hcs : |inner ℝ z v| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
      have hmul : ‖z‖ * ‖v‖ ≤ R * V₀ := mul_le_mul hz hv (norm_nonneg v) hR
      calc |inner ℝ z v| * ‖v‖ ≤ (R * V₀) * V₀ :=
            mul_le_mul (hcs.trans hmul) hv (norm_nonneg v) (mul_nonneg hR hV₀)
        _ = R * V₀ ^ 2 := by ring
    have h2 : ‖((1 / 2 : ℝ) * ‖v‖ ^ 2) • z‖ ≤ (1 / 2) * R * V₀ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv2 : ‖v‖ ^ 2 ≤ V₀ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hv
      nlinarith [norm_nonneg z]
    calc ‖inner ℝ z v • v - ((1 / 2 : ℝ) * ‖v‖ ^ 2) • z‖
        ≤ ‖inner ℝ z v • v‖ + ‖((1 / 2 : ℝ) * ‖v‖ ^ 2) • z‖ := norm_sub_le _ _
      _ ≤ R * V₀ ^ 2 + (1 / 2) * R * V₀ ^ 2 := add_le_add h1 h2
      _ = (3 / 2) * R * V₀ ^ 2 := by ring
  rw [radialConformalChristoffel, norm_smul, Real.norm_eq_abs]
  calc |β z / n ‖z‖ ^ 2| * ‖inner ℝ z v • v - ((1 / 2 : ℝ) * ‖v‖ ^ 2) • z‖
      ≤ M_κ * ((3 / 2) * R * V₀ ^ 2) :=
        mul_le_mul hκ hQ (norm_nonneg _) (le_trans (abs_nonneg _) hκ)
    _ = (3 / 2) * M_κ * R * V₀ ^ 2 := by ring

omit [CompleteSpace V] in
/-- Auxiliary Lipschitz bound for the quadratic polynomial
`Q(z, v) = ⟨z, v⟩ v - (1/2) ‖v‖² z` on `closedBall 0 R × closedBall 0 V₀`. -/
theorem quad_radial_christoffel_sub_norm_le {R V₀ : ℝ} {z₁ z₂ v₁ v₂ : V}
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀)
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) (hv₁ : ‖v₁‖ ≤ V₀) (hv₂ : ‖v₂‖ ≤ V₀) :
    ‖(inner ℝ z₁ v₁ • v₁ - ((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁) -
      (inner ℝ z₂ v₂ • v₂ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • z₂)‖ ≤
      (3 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ + 3 * R * V₀ * ‖v₁ - v₂‖ := by
  have hterm1 : ‖inner ℝ z₁ v₁ • v₁ - inner ℝ z₂ v₂ • v₂‖ ≤
      V₀ ^ 2 * ‖z₁ - z₂‖ + 2 * R * V₀ * ‖v₁ - v₂‖ := by
    have hsplit : inner ℝ z₁ v₁ • v₁ - inner ℝ z₂ v₂ • v₂ =
        (inner ℝ (z₁ - z₂) v₁ • v₁ + inner ℝ z₂ (v₁ - v₂) • v₁) +
          inner ℝ z₂ v₂ • (v₁ - v₂) := by
      simp only [inner_sub_left, inner_sub_right, sub_smul, smul_sub]
      abel
    rw [hsplit]
    have ha : ‖inner ℝ (z₁ - z₂) v₁ • v₁‖ ≤ V₀ ^ 2 * ‖z₁ - z₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |inner ℝ (z₁ - z₂) v₁| ≤ ‖z₁ - z₂‖ * V₀ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv₁ (norm_nonneg _))
      calc |inner ℝ (z₁ - z₂) v₁| * ‖v₁‖ ≤ (‖z₁ - z₂‖ * V₀) * V₀ :=
            mul_le_mul h1 hv₁ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hV₀)
        _ = V₀ ^ 2 * ‖z₁ - z₂‖ := by ring
    have hb : ‖inner ℝ z₂ (v₁ - v₂) • v₁‖ ≤ R * V₀ * ‖v₁ - v₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |inner ℝ z₂ (v₁ - v₂)| ≤ R * ‖v₁ - v₂‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz₂ (norm_nonneg _))
      calc |inner ℝ z₂ (v₁ - v₂)| * ‖v₁‖ ≤ (R * ‖v₁ - v₂‖) * V₀ :=
            mul_le_mul h1 hv₁ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))
        _ = R * V₀ * ‖v₁ - v₂‖ := by ring
    have hc : ‖inner ℝ z₂ v₂ • (v₁ - v₂)‖ ≤ R * V₀ * ‖v₁ - v₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |inner ℝ z₂ v₂| ≤ R * V₀ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hz₂ hv₂ (norm_nonneg _) hR)
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    calc ‖(inner ℝ (z₁ - z₂) v₁ • v₁ + inner ℝ z₂ (v₁ - v₂) • v₁) +
            inner ℝ z₂ v₂ • (v₁ - v₂)‖
        ≤ ‖inner ℝ (z₁ - z₂) v₁ • v₁ + inner ℝ z₂ (v₁ - v₂) • v₁‖ +
            ‖inner ℝ z₂ v₂ • (v₁ - v₂)‖ := norm_add_le _ _
      _ ≤ (‖inner ℝ (z₁ - z₂) v₁ • v₁‖ + ‖inner ℝ z₂ (v₁ - v₂) • v₁‖) +
            ‖inner ℝ z₂ v₂ • (v₁ - v₂)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (V₀ ^ 2 * ‖z₁ - z₂‖ + R * V₀ * ‖v₁ - v₂‖) + R * V₀ * ‖v₁ - v₂‖ :=
            add_le_add (add_le_add ha hb) hc
      _ = V₀ ^ 2 * ‖z₁ - z₂‖ + 2 * R * V₀ * ‖v₁ - v₂‖ := by ring
  have hterm2 : ‖((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • z₂‖ ≤
      (1 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ + R * V₀ * ‖v₁ - v₂‖ := by
    have hsplit : ((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • z₂ =
        ((1 / 2 : ℝ) * (‖v₁‖ ^ 2 - ‖v₂‖ ^ 2)) • z₁ +
          ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • (z₁ - z₂) := by
      simp only [mul_sub, sub_smul, smul_sub]
      abel
    rw [hsplit]
    have ha : ‖((1 / 2 : ℝ) * (‖v₁‖ ^ 2 - ‖v₂‖ ^ 2)) • z₁‖ ≤ R * V₀ * ‖v₁ - v₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hsq_diff : |‖v₁‖ ^ 2 - ‖v₂‖ ^ 2| ≤ 2 * V₀ * ‖v₁ - v₂‖ := by
        have hf : ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2 = (‖v₁‖ - ‖v₂‖) * (‖v₁‖ + ‖v₂‖) := by ring
        rw [hf, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have htri : |‖v₁‖ - ‖v₂‖| ≤ ‖v₁ - v₂‖ := abs_norm_sub_norm_le v₁ v₂
        have hsum : ‖v₁‖ + ‖v₂‖ ≤ 2 * V₀ := by linarith
        calc |‖v₁‖ - ‖v₂‖| * (‖v₁‖ + ‖v₂‖) ≤ ‖v₁ - v₂‖ * (2 * V₀) :=
              mul_le_mul htri hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
          _ = 2 * V₀ * ‖v₁ - v₂‖ := by ring
      calc (1 / 2) * |‖v₁‖ ^ 2 - ‖v₂‖ ^ 2| * ‖z₁‖
          ≤ ((1 / 2) * (2 * V₀ * ‖v₁ - v₂‖)) * R :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq_diff (by positivity)) hz₁
              (norm_nonneg _) (by positivity)
        _ = R * V₀ * ‖v₁ - v₂‖ := by ring
    have hb : ‖((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • (z₁ - z₂)‖ ≤ (1 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv2 : ‖v₂‖ ^ 2 ≤ V₀ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v₂]) hv₂
      nlinarith [norm_nonneg (z₁ - z₂)]
    calc ‖((1 / 2 : ℝ) * (‖v₁‖ ^ 2 - ‖v₂‖ ^ 2)) • z₁ +
            ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • (z₁ - z₂)‖
        ≤ ‖((1 / 2 : ℝ) * (‖v₁‖ ^ 2 - ‖v₂‖ ^ 2)) • z₁‖ +
            ‖((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • (z₁ - z₂)‖ := norm_add_le _ _
      _ ≤ R * V₀ * ‖v₁ - v₂‖ + (1 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ := add_le_add ha hb
      _ = (1 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ + R * V₀ * ‖v₁ - v₂‖ := by ring
  have hre : (inner ℝ z₁ v₁ • v₁ - ((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁) -
      (inner ℝ z₂ v₂ • v₂ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • z₂) =
      (inner ℝ z₁ v₁ • v₁ - inner ℝ z₂ v₂ • v₂) -
      (((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • z₂) := by abel
  rw [hre]
  calc ‖(inner ℝ z₁ v₁ • v₁ - inner ℝ z₂ v₂ • v₂) -
          (((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • z₂)‖
      ≤ ‖inner ℝ z₁ v₁ • v₁ - inner ℝ z₂ v₂ • v₂‖ +
          ‖((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • z₂‖ := norm_sub_le _ _
    _ ≤ (V₀ ^ 2 * ‖z₁ - z₂‖ + 2 * R * V₀ * ‖v₁ - v₂‖) +
          ((1 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ + R * V₀ * ‖v₁ - v₂‖) := add_le_add hterm1 hterm2
    _ = (3 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ + 3 * R * V₀ * ‖v₁ - v₂‖ := by ring

omit [CompleteSpace V] in
/-- **Explicit Closed-Form Lipschitz Bound `L_Γ` for the Radial Herglotz Connection `Γ₀`:**
Directly discharges the `hLip` hypothesis of `NonRadialConformalGeodesicShooting3D` (`#1504`)
whenever `κ(z) = β(z) / n(‖z‖)²` is bounded by `M_κ` and `L_κ`-Lipschitz on `S ⊆ closedBall 0 R`. -/
theorem radialConformalChristoffel_lipschitz {n : ℝ → ℝ} {β : V → ℝ}
    {R V₀ M_κ L_κ : ℝ} {z₁ z₂ v₁ v₂ : V}
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀) (hMκ : 0 ≤ M_κ) (hLκ : 0 ≤ L_κ)
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) (hv₁ : ‖v₁‖ ≤ V₀) (hv₂ : ‖v₂‖ ≤ V₀)
    (hκ₂ : |β z₂ / n ‖z₂‖ ^ 2| ≤ M_κ)
    (hκ_lip : |β z₁ / n ‖z₁‖ ^ 2 - β z₂ / n ‖z₂‖ ^ 2| ≤ L_κ * ‖z₁ - z₂‖) :
    ‖radialConformalChristoffel n β z₁ v₁ - radialConformalChristoffel n β z₂ v₂‖ ≤
      ((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2 + 3 * M_κ * R * V₀) *
        max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := by
  set Q₁ := inner ℝ z₁ v₁ • v₁ - ((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁
  set Q₂ := inner ℝ z₂ v₂ • v₂ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • z₂
  set κ₁ := β z₁ / n ‖z₁‖ ^ 2
  set κ₂ := β z₂ / n ‖z₂‖ ^ 2
  have hQ₁_bd : ‖Q₁‖ ≤ (3 / 2) * R * V₀ ^ 2 := by
    have h1 : ‖inner ℝ z₁ v₁ • v₁‖ ≤ R * V₀ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hcs := (abs_real_inner_le_norm z₁ v₁).trans (mul_le_mul hz₁ hv₁ (norm_nonneg _) hR)
      calc |inner ℝ z₁ v₁| * ‖v₁‖ ≤ (R * V₀) * V₀ :=
            mul_le_mul hcs hv₁ (norm_nonneg _) (mul_nonneg hR hV₀)
        _ = R * V₀ ^ 2 := by ring
    have h2 : ‖((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁‖ ≤ (1 / 2) * R * V₀ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv1sq : ‖v₁‖ ^ 2 ≤ V₀ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v₁]) hv₁
      nlinarith [norm_nonneg z₁]
    calc ‖Q₁‖ ≤ ‖inner ℝ z₁ v₁ • v₁‖ + ‖((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • z₁‖ := norm_sub_le _ _
      _ ≤ R * V₀ ^ 2 + (1 / 2) * R * V₀ ^ 2 := add_le_add h1 h2
      _ = (3 / 2) * R * V₀ ^ 2 := by ring
  have hQ_sub : ‖Q₁ - Q₂‖ ≤ (3 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ + 3 * R * V₀ * ‖v₁ - v₂‖ :=
    quad_radial_christoffel_sub_norm_le hR hV₀ hz₁ hz₂ hv₁ hv₂
  have hsplit : radialConformalChristoffel n β z₁ v₁ - radialConformalChristoffel n β z₂ v₂ =
      (κ₁ - κ₂) • Q₁ + κ₂ • (Q₁ - Q₂) := by
    simp only [radialConformalChristoffel, κ₁, κ₂, Q₁, Q₂, sub_smul, smul_sub]
    abel
  rw [hsplit]
  have hA : ‖(κ₁ - κ₂) • Q₁‖ ≤ (3 / 2) * L_κ * R * V₀ ^ 2 * ‖z₁ - z₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |κ₁ - κ₂| * ‖Q₁‖ ≤ (L_κ * ‖z₁ - z₂‖) * ((3 / 2) * R * V₀ ^ 2) :=
          mul_le_mul hκ_lip hQ₁_bd (norm_nonneg _) (mul_nonneg hLκ (norm_nonneg _))
      _ = (3 / 2) * L_κ * R * V₀ ^ 2 * ‖z₁ - z₂‖ := by ring
  have hB : ‖κ₂ • (Q₁ - Q₂)‖ ≤
      M_κ * ((3 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ + 3 * R * V₀ * ‖v₁ - v₂‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hκ₂ hQ_sub (norm_nonneg _) hMκ
  have hm1 : ‖z₁ - z₂‖ ≤ max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := le_max_left _ _
  have hm2 : ‖v₁ - v₂‖ ≤ max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := le_max_right _ _
  have hsum : ‖(κ₁ - κ₂) • Q₁ + κ₂ • (Q₁ - Q₂)‖ ≤
      ((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2) * ‖z₁ - z₂‖ +
        (3 * M_κ * R * V₀) * ‖v₁ - v₂‖ := by
    calc ‖(κ₁ - κ₂) • Q₁ + κ₂ • (Q₁ - Q₂)‖
        ≤ ‖(κ₁ - κ₂) • Q₁‖ + ‖κ₂ • (Q₁ - Q₂)‖ := norm_add_le _ _
      _ ≤ (3 / 2) * L_κ * R * V₀ ^ 2 * ‖z₁ - z₂‖ +
          M_κ * ((3 / 2) * V₀ ^ 2 * ‖z₁ - z₂‖ + 3 * R * V₀ * ‖v₁ - v₂‖) := add_le_add hA hB
      _ = ((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2) * ‖z₁ - z₂‖ +
          (3 * M_κ * R * V₀) * ‖v₁ - v₂‖ := by ring
  have hc1 : 0 ≤ (3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2 := by positivity
  have hc2 : 0 ≤ 3 * M_κ * R * V₀ := by positivity
  calc ‖(κ₁ - κ₂) • Q₁ + κ₂ • (Q₁ - Q₂)‖
      ≤ ((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2) * max ‖z₁ - z₂‖ ‖v₁ - v₂‖ +
          (3 * M_κ * R * V₀) * max ‖z₁ - z₂‖ ‖v₁ - v₂‖ :=
        hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hm1 hc1)
          (mul_le_mul_of_nonneg_left hm2 hc2))
    _ = ((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2 + 3 * M_κ * R * V₀) *
          max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := by ring

/-! ## Section 2: Constant-Speed Travel-Time Clairaut Geodesic ODE Witness -/

omit [CompleteSpace V] in
/-- **Reparameterization Invariance of `geodesicXRayIntegral`:**
For any `C¹` nondecreasing reparameterization `φ : [0, 1] → [0, 1]` with `φ(0) = 0`, `φ(1) = 1`,
and any continuous integrand `f` and `n`, the Riemannian X-ray integral along `(γ ∘ φ, φ' • γ' ∘ φ)`
equals `geodesicXRayIntegral n f γ γ'`. -/
theorem geodesicXRayIntegral_reparam {n : ℝ → ℝ} {R : ℝ} {f : V → ℝ}
    {γ γ' : ℝ → V} {φ φ' : ℝ → ℝ}
    (hn_c : ContinuousOn n (Icc 0 R)) (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R)
    (hγ_c : ContinuousOn γ (Icc 0 1)) (hγ'_c : ContinuousOn γ' (Icc 0 1))
    (hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t)
    (hφ'_c : ContinuousOn φ' (Icc 0 1))
    (hφ'_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ' t)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    geodesicXRayIntegral n f (fun t => γ (φ t)) (fun t => φ' t • γ' (φ t)) =
      geodesicXRayIntegral n f γ γ' := by
  let g : ℝ → ℝ := fun s => f (γ s) * n ‖γ s‖ * ‖γ' s‖
  have hg_c : ContinuousOn g (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => f (γ s)) (Icc 0 1) :=
      hf_c.comp hγ_c fun s hs => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hγ_ball s hs
    have h2 : ContinuousOn (fun s => n ‖γ s‖) (Icc 0 1) :=
      hn_c.comp hγ_c.norm fun s hs => ⟨norm_nonneg _, hγ_ball s hs⟩
    exact (h1.mul h2).mul hγ'_c.norm
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := (0 : ℝ)) (b := 1)
    (f := φ) (f' := φ') (g := g)
    (by rw [uIcc_of_le zero_le_one]; exact fun t ht => (hφ_d t ht).continuousWithinAt)
    (fun t ht => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      exact ((hφ_d t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (by rw [uIcc_of_le zero_le_one]; exact hφ'_c)
    (by
      have himg : φ '' uIcc (0 : ℝ) 1 ⊆ Icc 0 1 := by
        rw [uIcc_of_le zero_le_one]; exact hφ_maps.image_subset
      exact hg_c.mono himg)
  rw [hφ0, hφ1] at hsub
  rw [geodesicXRayIntegral, geodesicXRayIntegral, ← hsub]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [g, Function.comp_apply, norm_smul, Real.norm_of_nonneg (hφ'_nn t ht)]
  ring

/-- Fundamental theorem of calculus within a closed interval `[a, b]` (including both
endpoints `a` and `b`) for any continuous integrand `g` on `[a, b]`. -/
theorem hasDerivWithinAt_integral_Icc {g : ℝ → ℝ} {a b c x : ℝ}
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    HasDerivWithinAt (fun y => ∫ s in c..y, g s) (g x) (Icc a b) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hg x hx) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  have hy_icc : y ∈ Icc a b := hy.1
  have hy_ne : y ≠ x := hy.2
  have h1 : IntervalIntegrable g volume c x :=
    (hg.mono (uIcc_subset_Icc hc hx)).intervalIntegrable
  have h2 : IntervalIntegrable g volume x y :=
    (hg.mono (uIcc_subset_Icc hx hy_icc)).intervalIntegrable
  have hdiff : (∫ s in c..y, g s) - (∫ s in c..x, g s) = ∫ s in x..y, g s := by
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hslope_eq : slope (fun z => ∫ s in c..z, g s) x y - g x =
      (y - x)⁻¹ * ∫ s in x..y, (g s - g x) := by
    rw [slope_def_field, hdiff, intervalIntegral.integral_sub h2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hne : y - x ≠ 0 := sub_ne_zero.2 hy_ne
    field_simp [hne]
  have hbd : ‖∫ s in x..y, (g s - g x)‖ ≤ (ε / 2) * |y - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs_u : s ∈ uIcc x y := Ioc_subset_Icc_self hs
    have hs_icc : s ∈ Icc a b := uIcc_subset_Icc hx hy_icc hs_u
    have hs_dist : dist s x < δ := by
      rw [Real.dist_eq] at hdist ⊢
      rcases le_total x y with hle | hle
      · rw [uIcc_of_le hle] at hs_u
        have h1' : |s - x| ≤ |y - x| := by
          rw [abs_of_nonneg (sub_nonneg.2 hs_u.1), abs_of_nonneg (sub_nonneg.2 hle)]
          linarith [hs_u.2]
        exact h1'.trans_lt hdist
      · rw [uIcc_of_ge hle] at hs_u
        have h1' : |s - x| ≤ |y - x| := by
          rw [abs_of_nonpos (sub_nonpos.2 hs_u.2), abs_of_nonpos (sub_nonpos.2 hle)]
          linarith [hs_u.1]
        exact h1'.trans_lt hdist
    have hgx := hcont hs_icc hs_dist
    rw [Real.dist_eq] at hgx
    simpa [Real.norm_eq_abs] using hgx.le
  rw [Real.dist_eq, hslope_eq, abs_mul, abs_inv]
  have hyx_pos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hy_ne)
  calc |y - x|⁻¹ * |∫ s in x..y, (g s - g x)|
      ≤ |y - x|⁻¹ * ((ε / 2) * |y - x|) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbd) (inv_nonneg.2 hyx_pos.le)
    _ = ε / 2 := by field_simp [hyx_pos.ne']
    _ < ε := half_lt_self hε

/-- **Global `C²` Regularity of the Symmetric Clairaut Radius `R_sym(a) = r_rad |a|`:**
The square-root singularity `√(ρ(r)² - p²)` at the turning point `a = 0` cancels identically upon
differentiation, so `R_sym'` has continuous derivative
`F(r) = (r / p²) (ρ(r)² - p² + r ρ(r) ρ'(r))` at EVERY `a ∈ [-Φ, Φ]`, including `a = 0`. -/
theorem clairaut_sym_radius_second_deriv {n ρ' r_rad : ℝ → ℝ} {R p Φ r_p : ℝ}
    (hR : 0 < R) (hΦ0 : 0 < Φ) (hp : p ∈ Ioo 0 (rho n R))
    (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hrp : r_p ∈ Ioo 0 R) (hρrp : rho n r_p = p)
    (hr_mem : ∀ β ∈ Icc 0 Φ, r_rad β ∈ Icc r_p R ∧
      (∫ s in r_p..(r_rad β), p / (s * √(rhoE n R s ^ 2 - p ^ 2))) = β)
    (hr_cont : ContinuousOn r_rad (Icc 0 Φ)) (hr_0 : r_rad 0 = r_p)
    (hr_deriv : ∀ β ∈ Icc 0 Φ, HasDerivWithinAt r_rad
      (r_rad β * √(rhoE n R (r_rad β) ^ 2 - p ^ 2) / p) (Icc 0 Φ) β) :
    let g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
    let R_sym : ℝ → ℝ := fun a => r_rad |a|
    let R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
    let F : ℝ → ℝ := fun r => (r / p ^ 2) * (rhoE n R r ^ 2 - p ^ 2 + r * rhoE n R r * ρ' r)
    ContinuousOn (fun a => F (R_sym a)) (Icc (-Φ) Φ) ∧
      ∀ a ∈ Icc (-Φ) Φ, HasDerivWithinAt R_sym' (F (R_sym a)) (Icc (-Φ) Φ) a := by
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hp0 : 0 < p := hp.1
  have hcE := rhoE_continuous hR.le hn
  set g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
  set R_sym : ℝ → ℝ := fun a => r_rad |a|
  set R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  set F : ℝ → ℝ := fun r => (r / p ^ 2) * (rhoE n R r ^ 2 - p ^ 2 + r * rhoE n R r * ρ' r)
  have hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, R_sym a ∈ Icc r_p R := fun a ha =>
    (hr_mem |a| ⟨abs_nonneg a, abs_le.2 ha⟩).1
  have hRsym_Icc : MapsTo R_sym (Icc (-Φ) Φ) (Icc 0 R) := fun a ha =>
    ⟨hrp.1.le.trans (hRsym_mem a ha).1, (hRsym_mem a ha).2⟩
  have hRsym_cont : ContinuousOn R_sym (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
  have hF_cont : ContinuousOn F (Icc 0 R) :=
    ((continuousOn_id.div_const (p ^ 2)).mul
      ((((hcE.continuousOn.pow 2).sub continuousOn_const).add
        ((continuousOn_id.mul hcE.continuousOn).mul hρ'c))))
  have hFR_cont : ContinuousOn (fun a => F (R_sym a)) (Icc (-Φ) Φ) :=
    hF_cont.comp hRsym_cont hRsym_Icc
  have hFr_cont : ContinuousOn (fun s => F (r_rad s)) (Icc 0 Φ) :=
    hF_cont.comp hr_cont fun s hs => ⟨hrp.1.le.trans (hr_mem s hs).1.1, (hr_mem s hs).1.2⟩
  have hg_cont : Continuous g_rad :=
    (continuous_id.mul (((hcE.pow 2).sub continuous_const).sqrt)).div_const p
  have hg0 : g_rad r_p = 0 := by simp [g_rad, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]
  have hgrad_pos_deriv : ∀ b ∈ Ioo 0 Φ,
      HasDerivAt (fun s => g_rad (r_rad s)) (F (r_rad b)) b := by
    intro b hb
    have hb_icc : b ∈ Icc 0 Φ := Ioo_subset_Icc_self hb
    have hr_b : r_rad b ∈ Icc r_p R := (hr_mem b hb_icc).1
    have hr_gt : r_p < r_rad b := by
      rcases eq_or_lt_of_le hr_b.1 with heq | hlt
      · exfalso
        have hψb := (hr_mem b hb_icc).2
        rw [← heq, intervalIntegral.integral_same] at hψb
        linarith [hb.1]
      · exact hlt
    have hr_Icc : r_rad b ∈ Icc 0 R := ⟨hrp.1.le.trans hr_b.1, hr_b.2⟩
    have hρ_gt : p < rho n (r_rad b) := by
      rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hr_Icc hr_gt
    have hrad_pos : 0 < rhoE n R (r_rad b) ^ 2 - p ^ 2 := by
      rw [rhoE_eq hr_Icc]; nlinarith
    have hρE_d : HasDerivWithinAt (rhoE n R) (ρ' (r_rad b)) (Icc 0 R) (r_rad b) :=
      (hρd (r_rad b) hr_Icc).congr (fun s hs => rhoE_eq hs) (rhoE_eq hr_Icc)
    have hsq_d : HasDerivWithinAt (fun r => rhoE n R r ^ 2 - p ^ 2)
        (2 * rhoE n R (r_rad b) * ρ' (r_rad b)) (Icc 0 R) (r_rad b) := by
      have h1 := (hρE_d.pow 2).sub_const (p ^ 2)
      convert h1 using 1; ring
    have hrt_d := (Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasDerivWithinAt (r_rad b) hsq_d
    have hid_r : HasDerivWithinAt (fun r : ℝ => r) 1 (Icc 0 R) (r_rad b) :=
      hasDerivWithinAt_id (r_rad b) (Icc 0 R)
    have hg_d := (hid_r.mul hrt_d).div_const p
    have hmaps_r : MapsTo r_rad (Icc 0 Φ) (Icc 0 R) := fun s hs =>
      ⟨hrp.1.le.trans (hr_mem s hs).1.1, (hr_mem s hs).1.2⟩
    have hcomp := hg_d.comp b (hr_deriv b hb_icc) hmaps_r
    have hcomp_at := hcomp.hasDerivAt (Icc_mem_nhds hb.1 hb.2)
    convert hcomp_at using 1
    · funext s; rfl
    · have hrt_ne : √(rhoE n R (r_rad b) ^ 2 - p ^ 2) ≠ 0 := (sqrt_pos.2 hrad_pos).ne'
      dsimp only [F, g_rad, Function.comp_apply]
      have hsq_rt : √(rhoE n R (r_rad b) ^ 2 - p ^ 2) ^ 2 = rhoE n R (r_rad b) ^ 2 - p ^ 2 :=
        sq_sqrt hrad_pos.le
      field_simp [hp0.ne', hrt_ne]
      rw [hsq_rt]
  have hint_pos : ∀ b ∈ Icc 0 Φ, g_rad (r_rad b) = ∫ s in (0 : ℝ)..b, F (r_rad s) := by
    intro b hb
    rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
    · rw [hr_0, hg0, intervalIntegral.integral_same]
    · have hsub_eq : ∀ ε ∈ Ioo 0 b,
          g_rad (r_rad b) - g_rad (r_rad ε) = ∫ s in ε..b, F (r_rad s) := by
        intro ε hε
        have hsub_icc : Icc ε b ⊆ Icc 0 Φ := Icc_subset_Icc hε.1.le hb.2
        have hc_gr : ContinuousOn (fun s => g_rad (r_rad s)) (Icc ε b) :=
          hg_cont.continuousOn.comp (hr_cont.mono hsub_icc) (mapsTo_univ _ _)
        have hd_gr : ∀ s ∈ Ioo ε b, HasDerivAt (fun t => g_rad (r_rad t)) (F (r_rad s)) s :=
          fun s hs => hgrad_pos_deriv s ⟨hε.1.trans hs.1, hs.2.trans_le hb.2⟩
        have hint_F : IntervalIntegrable (fun s => F (r_rad s)) volume ε b :=
          (hFr_cont.mono hsub_icc).intervalIntegrable_of_Icc (μ := volume) hε.2.le
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hc_gr hd_gr hint_F).symm
      have hlhs : Tendsto (fun ε => g_rad (r_rad b) - g_rad (r_rad ε)) (𝓝[>] 0)
          (𝓝 (g_rad (r_rad b))) := by
        have hc0 : ContinuousWithinAt (fun ε => g_rad (r_rad ε)) (Icc 0 Φ) 0 :=
          (hg_cont.continuousOn.comp hr_cont (mapsTo_univ _ _)) 0 ⟨le_rfl, hΦ0.le⟩
        have hmem : Icc 0 Φ ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin.2 ⟨Iio Φ, isOpen_Iio, hΦ0, fun x hx => ⟨hx.2.le, hx.1.le⟩⟩
        have h0 : Tendsto (fun ε => g_rad (r_rad ε)) (𝓝[>] 0) (𝓝 0) := by
          simpa [hr_0, hg0] using hc0.tendsto.mono_left (nhdsWithin_le_iff.2 hmem)
        simpa using tendsto_const_nhds.sub h0
      have hrhs : Tendsto (fun ε => ∫ s in ε..b, F (r_rad s)) (𝓝[>] 0)
          (𝓝 (∫ s in (0 : ℝ)..b, F (r_rad s))) := by
        have hint0b : IntervalIntegrable (fun s => F (r_rad s)) volume 0 b :=
          (hFr_cont.mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc (μ := volume) hb.1
        have hsplit : ∀ ε ∈ Ioo 0 b,
            (∫ s in ε..b, F (r_rad s)) =
              (∫ s in (0 : ℝ)..b, F (r_rad s)) - (∫ s in (0 : ℝ)..ε, F (r_rad s)) := by
          intro ε hε
          have h1 : IntervalIntegrable (fun s => F (r_rad s)) volume 0 ε :=
            (hFr_cont.mono (Icc_subset_Icc_right (hε.2.le.trans hb.2))).intervalIntegrable_of_Icc
              (μ := volume) hε.1.le
          have h2 : IntervalIntegrable (fun s => F (r_rad s)) volume ε b :=
            (hFr_cont.mono (Icc_subset_Icc hε.1.le hb.2)).intervalIntegrable_of_Icc
              (μ := volume) hε.2.le
          linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hprim_c : ContinuousOn (fun ε => ∫ s in (0 : ℝ)..ε, F (r_rad s)) (Icc 0 Φ) := by
          have hc := intervalIntegral.continuousOn_primitive_interval'
            (hFr_cont.intervalIntegrable_of_Icc (μ := volume) hΦ0.le)
            (by rw [uIcc_of_le hΦ0.le]; exact ⟨le_rfl, hΦ0.le⟩)
          rwa [uIcc_of_le hΦ0.le] at hc
        have hmem_b : Ioo 0 b ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hb_pos
        have hmem_Φ : Icc 0 Φ ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin.2 ⟨Iio Φ, isOpen_Iio, hΦ0, fun x hx => ⟨hx.2.le, hx.1.le⟩⟩
        have hzero : Tendsto (fun ε => ∫ s in (0 : ℝ)..ε, F (r_rad s)) (𝓝[>] 0) (𝓝 0) := by
          simpa [intervalIntegral.integral_same] using
            (hprim_c 0 ⟨le_rfl, hΦ0.le⟩).tendsto.mono_left (nhdsWithin_le_iff.2 hmem_Φ)
        have hsub_tend : Tendsto (fun ε => (∫ s in (0 : ℝ)..b, F (r_rad s)) -
            (∫ s in (0 : ℝ)..ε, F (r_rad s))) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..b, F (r_rad s))) := by
          simpa using tendsto_const_nhds.sub hzero
        exact hsub_tend.congr' (by filter_upwards [hmem_b] with ε hε; exact (hsplit ε hε).symm)
      have hev : (fun ε => g_rad (r_rad b) - g_rad (r_rad ε)) =ᶠ[𝓝[>] 0]
          (fun ε => ∫ s in ε..b, F (r_rad s)) := by
        filter_upwards [Ioo_mem_nhdsGT hb_pos] with ε hε; exact hsub_eq ε hε
      exact tendsto_nhds_unique (hlhs.congr' hev) hrhs
  have hRsym'_eq : ∀ a ∈ Icc (-Φ) Φ, R_sym' a = ∫ s in (0 : ℝ)..a, F (R_sym s) := by
    intro a ha
    by_cases h0 : 0 ≤ a
    · simp only [R_sym', ite_eq_left h0]
      rw [hint_pos a ⟨h0, ha.2⟩]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le h0] at hs
      simp only [R_sym, abs_of_nonneg hs.1]
    · have ha_neg : a < 0 := lt_of_not_ge h0
      simp only [R_sym', ite_eq_right h0]
      rw [hint_pos (-a) ⟨by linarith, by linarith [ha.1]⟩]
      have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := -a)
        (f := fun s => F (R_sym s))
      rw [neg_zero, neg_neg, intervalIntegral.integral_symm 0 a] at hcomp
      have heq_int : ∫ s in (0 : ℝ)..(-a), F (r_rad s) = ∫ s in (0 : ℝ)..(-a), F (R_sym (-s)) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ -a)] at hs
        simp only [R_sym, abs_neg, abs_of_nonneg hs.1]
      linarith
  refine ⟨hFR_cont, fun a ha => ?_⟩
  have hprim := hasDerivWithinAt_integral_Icc ⟨neg_nonpos.2 hΦ0.le, hΦ0.le⟩ ha hFR_cont
  exact hprim.congr hRsym'_eq (hRsym'_eq a ha)

/-- **CROWN JEWEL 1 — Constant-Speed `C²` Minimizing Clairaut Geodesic ODE Witness:**
Given any `C¹` simple Herglotz radial refractive index `n` on `[0, R]` (`n'`, `ρ' = n + r n'`
continuous, `ρ' > 0`, `rayAngle` antitone), ray parameter `p ∈ (0, ρ(R))` with
`rayAngle n R p < π`, and orthonormal pair `(u₁, u₂)` in `V`, reparameterizing D6's Clairaut
curve by travel time produces a **true constant-speed `C²` minimizing `g₀`-geodesic**
`(c : AdmissibleRadialCurve R x y, γ'' : ℝ → V)` staying in the shell `turn n R p ≤ ‖c.γ t‖ ≤ R`
and satisfying:
1. Constant `g₀`-speed `n ‖c.γ t‖ * ‖c.γ' t‖ = radialBdryDist n R x y`;
2. Minimizing length `radialLen n c.γ c.γ' = radialBdryDist n R x y`;
3. Exact Levi-Civita geodesic ODE `γ'' t + radialConformalChristoffel n β (c.γ t) (c.γ' t) = 0`;
4. Full `IsNonRadialGeodesic (conformalMetric n) (radialConformalDg β) c.γ c.γ' γ'' R` witness;
5. Exact equality of `geodesicXRayIntegral n f c.γ c.γ'` with the D6 Clairaut radial integral. -/
theorem exists_constant_speed_clairaut_geodesic {n n' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hnd : ∀ r ∈ Icc 0 R, HasDerivWithinAt n (n' r) (Icc 0 R) r)
    (hn'c : ContinuousOn n' (Icc 0 R))
    (hρ'pos : ∀ r ∈ Icc 0 R, 0 < n r + r * n' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    let β : V → ℝ := fun z => 2 * n ‖z‖ * n' ‖z‖ / ‖z‖
    ∃ (x y : V) (c : AdmissibleRadialCurve R x y) (γ'' : ℝ → V),
      x ∈ Metric.sphere (0 : V) R ∧ y ∈ Metric.sphere (0 : V) R ∧
      angle x y = rayAngle n R p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, turn n R p ≤ ‖c.γ t‖) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, n ‖c.γ t‖ * ‖c.γ' t‖ = radialBdryDist n R x y) ∧
      radialLen n c.γ c.γ' = radialBdryDist n R x y ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        γ'' t + radialConformalChristoffel n β (c.γ t) (c.γ' t) = 0) ∧
      IsNonRadialGeodesic (conformalMetric n) (radialConformalDg β) c.γ c.γ' γ'' R := by
  let ρ' : ℝ → ℝ := fun r => n r + r * n' r
  have hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r := fun r hr => by
    have hid_r : HasDerivWithinAt (fun s : ℝ => s) 1 (Icc 0 R) r :=
      hasDerivWithinAt_id r (Icc 0 R)
    have h1 := hid_r.mul (hnd r hr)
    convert h1 using 1
    · funext s; rfl
    · dsimp only [ρ']; ring
  have hρ'c : ContinuousOn ρ' (Icc 0 R) := hn.add (continuousOn_id.mul hn'c)
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, -, -, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦI : Φ ∈ Ioo 0 (π / 2) := ⟨by linarith, by linarith⟩
  have hΦ0 : 0 < Φ := hΦI.1
  have hp0 : 0 < p := hp.1
  have hcE := rhoE_continuous hR.le hn
  obtain ⟨r_rad, hr_mem, hrr_inv, hr_cont, hr_0, hr_Φ, hr_deriv⟩ :=
    exists_clairaut_radial_inv hR hn hρd hρ'c hρ'pos hp hπ
  set g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
  have hgrad_cont : Continuous g_rad :=
    (continuous_id.mul (((hcE.pow 2).sub continuous_const).sqrt)).div_const p
  have hgrad_0 : g_rad r_p = 0 := by
    simp [g_rad, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]
  obtain ⟨hRsym'_cont, hRsym_deriv⟩ :=
    clairaut_sym_radius_deriv hΦ0 hgrad_cont hr_cont hr_0 hgrad_0 hr_deriv
  obtain ⟨hFR_cont, hRsym'_deriv⟩ :=
    clairaut_sym_radius_second_deriv hR hΦ0 hp hn hρd hρ'c hρ'pos hrp hρrp hr_mem hr_cont hr_0
      hr_deriv
  set R_sym : ℝ → ℝ := fun a => r_rad |a|
  set R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  set F : ℝ → ℝ := fun r => (r / p ^ 2) * (rhoE n R r ^ 2 - p ^ 2 + r * rhoE n R r * ρ' r)
  have hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, R_sym a ∈ Icc r_p R := fun a ha =>
    (hr_mem |a| ⟨abs_nonneg a, abs_le.2 ha⟩).1
  have hRsym_cont : ContinuousOn R_sym (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
  have hRsym_Icc : MapsTo R_sym (Icc (-Φ) Φ) (Icc 0 R) := fun a ha =>
    ⟨hrp.1.le.trans (hRsym_mem a ha).1, (hRsym_mem a ha).2⟩
  have hρ_ge_p : ∀ a ∈ Icc (-Φ) Φ, p ≤ rhoE n R (R_sym a) := fun a ha => by
    have hmem := hRsym_mem a ha
    have hI := hRsym_Icc ha
    rw [rhoE_eq hI, ← hρrp]
    rcases eq_or_lt_of_le hmem.1 with heq | hlt
    · rw [heq]
    · exact (hm ⟨hrp.1.le, hrp.2.le⟩ hI hlt).le
  -- Travel-time parameter τ : [-Φ, Φ] → [0, 1]
  set w_dens : ℝ → ℝ := fun a => rhoE n R (R_sym a) ^ 2 / p
  have hw_cont : ContinuousOn w_dens (Icc (-Φ) Φ) :=
    ((hcE.continuousOn.comp hRsym_cont (mapsTo_univ _ _)).pow 2).div_const p
  have hw_pos : ∀ a ∈ Icc (-Φ) Φ, p ≤ w_dens a := fun a ha => by
    have hge := hρ_ge_p a ha
    dsimp only [w_dens]
    rw [le_div_iff₀ hp0]
    nlinarith
  set L : ℝ := ∫ s in (-Φ)..Φ, w_dens s
  have hL_pos : 0 < L := by
    have hint_w : IntervalIntegrable w_dens volume (-Φ) Φ :=
      hw_cont.intervalIntegrable_of_Icc (μ := volume) (by linarith)
    have hle := intervalIntegral.integral_mono_on (by linarith : -Φ ≤ Φ)
      intervalIntegrable_const hint_w hw_pos
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    nlinarith
  set τ : ℝ → ℝ := fun a => (1 / L) * ∫ s in (-Φ)..a, w_dens s
  set τ' : ℝ → ℝ := fun a => w_dens a / L
  have hτ_negΦ : τ (-Φ) = 0 := by simp [τ]
  have hτ_Φ : τ Φ = 1 := by simp [τ, L, hL_pos.ne']
  have hτ_deriv : ∀ a ∈ Icc (-Φ) Φ, HasDerivWithinAt τ (τ' a) (Icc (-Φ) Φ) a := fun a ha => by
    have hprim := hasDerivWithinAt_integral_Icc ⟨le_rfl, by linarith⟩ ha hw_cont
    have hmul := hprim.const_mul (1 / L)
    convert hmul using 1; dsimp only [τ']; ring
  have hτ_cont : ContinuousOn τ (Icc (-Φ) Φ) := fun a ha => (hτ_deriv a ha).continuousWithinAt
  have hτ'_pos : ∀ a ∈ Icc (-Φ) Φ, 0 < τ' a := fun a ha =>
    div_pos (hp0.trans_le (hw_pos a ha)) hL_pos
  have hτ_mono : StrictMonoOn τ (Icc (-Φ) Φ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-Φ) Φ) hτ_cont fun a ha => ?_
    rw [interior_Icc] at ha
    have hd := (hτ_deriv a (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
    rw [hd.deriv]; exact hτ'_pos a (Ioo_subset_Icc_self ha)
  -- Construct C² inverse α : [0, 1] → [-Φ, Φ] of τ
  have hsurj : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a ∈ Icc (-Φ) Φ, τ a = t := fun t ht => by
    have hmem : t ∈ Icc (τ (-Φ)) (τ Φ) := by rwa [hτ_negΦ, hτ_Φ]
    exact intermediate_value_Icc (by linarith : -Φ ≤ Φ) hτ_cont hmem
  classical
  let α : ℝ → ℝ := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then (hsurj t ht).choose else 0
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ ∧ τ (α t) = t := fun t ht => by
    dsimp only [α]; rw [dite_eq_left ht]; exact (hsurj t ht).choose_spec
  have hα_inv : ∀ a ∈ Icc (-Φ) Φ, α (τ a) = a := fun a ha => by
    have hτa : τ a ∈ Icc (0 : ℝ) 1 := by
      have h1 : τ (-Φ) ≤ τ a := by
        rcases eq_or_lt_of_le ha.1 with rfl | hlt
        · exact le_rfl
        · exact (hτ_mono ⟨le_rfl, by linarith⟩ ha hlt).le
      have h2 : τ a ≤ τ Φ := by
        rcases eq_or_lt_of_le ha.2 with rfl | hlt
        · exact le_rfl
        · exact (hτ_mono ha ⟨by linarith, le_rfl⟩ hlt).le
      exact ⟨by linarith [hτ_negΦ], by linarith [hτ_Φ]⟩
    exact hτ_mono.injOn (hα_mem (τ a) hτa).1 ha (hα_mem (τ a) hτa).2
  have hα0 : α 0 = -Φ := by rw [← hτ_negΦ]; exact hα_inv (-Φ) ⟨le_rfl, by linarith⟩
  have hα1 : α 1 = Φ := by rw [← hτ_Φ]; exact hα_inv Φ ⟨by linarith, le_rfl⟩
  have hα_mono : StrictMonoOn α (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ hlt => by
    by_contra hle
    push Not at hle
    have hτle : τ (α t₂) ≤ τ (α t₁) := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]
      · exact (hτ_mono (hα_mem t₂ ht₂).1 (hα_mem t₁ ht₁).1 hlt').le
    rw [(hα_mem t₁ ht₁).2, (hα_mem t₂ ht₂).2] at hτle
    linarith
  have hα_cont : ContinuousOn α (Icc 0 1) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set a := α t
    have ha : a ∈ Icc (-Φ) Φ := (hα_mem t ht).1
    have hτa : τ a = t := (hα_mem t ht).2
    have hlo : ∃ δ₁ > 0, ∀ s ∈ Icc (0 : ℝ) 1, t - δ₁ < s → a - ε < α s := by
      by_cases hleft : a - ε < -Φ
      · exact ⟨1, one_pos, fun s hs _ => hleft.trans_le (hα_mem s hs).1.1⟩
      · push Not at hleft
        have hmem_l : a - ε ∈ Icc (-Φ) Φ := ⟨hleft, by linarith [ha.2]⟩
        have hlt_l : τ (a - ε) < t := by rw [← hτa]; exact hτ_mono hmem_l ha (by linarith)
        refine ⟨t - τ (a - ε), sub_pos.2 hlt_l, fun s hs hgt => ?_⟩
        by_contra hle'
        push Not at hle'
        have hτle : τ (α s) ≤ τ (a - ε) := by
          rcases eq_or_lt_of_le hle' with heq | hlt'
          · rw [heq]
          · exact (hτ_mono (hα_mem s hs).1 hmem_l hlt').le
        rw [(hα_mem s hs).2] at hτle; linarith
    have hhi : ∃ δ₂ > 0, ∀ s ∈ Icc (0 : ℝ) 1, s < t + δ₂ → α s < a + ε := by
      by_cases hright : Φ < a + ε
      · exact ⟨1, one_pos, fun s hs _ => (hα_mem s hs).1.2.trans_lt hright⟩
      · push Not at hright
        have hmem_r : a + ε ∈ Icc (-Φ) Φ := ⟨by linarith [ha.1], hright⟩
        have hlt_r : t < τ (a + ε) := by rw [← hτa]; exact hτ_mono ha hmem_r (by linarith)
        refine ⟨τ (a + ε) - t, sub_pos.2 hlt_r, fun s hs hlt' => ?_⟩
        by_contra hge'
        push Not at hge'
        have hτge : τ (a + ε) ≤ τ (α s) := by
          rcases eq_or_lt_of_le hge' with heq | hlt''
          · rw [heq]
          · exact (hτ_mono hmem_r (hα_mem s hs).1 hlt'').le
        rw [(hα_mem s hs).2] at hτge; linarith
    obtain ⟨δ₁, hδ₁, hlo'⟩ := hlo
    obtain ⟨δ₂, hδ₂, hhi'⟩ := hhi
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    exact ⟨by linarith [hlo' s hs (by linarith [min_le_left δ₁ δ₂])],
      by linarith [hhi' s hs (by linarith [min_le_right δ₁ δ₂])]⟩
  set α' : ℝ → ℝ := fun t => p * L / rhoE n R (R_sym (α t)) ^ 2
  have hα_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (α' t) (Icc 0 1) t := by
    intro t ht
    set a := α t
    have ha : a ∈ Icc (-Φ) Φ := (hα_mem t ht).1
    have hτa : τ a = t := (hα_mem t ht).2
    have hτ'_ne : τ' a ≠ 0 := (hτ'_pos a ha).ne'
    have hinv_eq : (τ' a)⁻¹ = α' t := by
      dsimp only [τ', w_dens, α', a]; field_simp [hp0.ne', hL_pos.ne']
    rw [← hinv_eq]
    have hslope_τ : Tendsto (slope τ a) (𝓝[Icc (-Φ) Φ \ {a}] a) (𝓝 (τ' a)) :=
      hasDerivWithinAt_iff_tendsto_slope.1 (hτ_deriv a ha)
    have hα_tendsto : Tendsto α (𝓝[Icc 0 1 \ {t}] t) (𝓝[Icc (-Φ) Φ \ {a}] a) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(hα_cont t ht).mono_left (nhdsWithin_mono t sdiff_subset), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine ⟨(hα_mem s hs.1).1, fun h => hs.2 ?_⟩
      have hs' := (hα_mem s hs.1).2
      rw [h, hτa] at hs'; exact hs'.symm
    have hinv_comp : Tendsto (fun s => (slope τ a (α s))⁻¹) (𝓝[Icc 0 1 \ {t}] t)
        (𝓝 (τ' a)⁻¹) := (hslope_τ.comp hα_tendsto).inv₀ hτ'_ne
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine hinv_comp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' := (hα_mem s hs.1).2
    rw [slope_def_field, slope_def_field, hs', hτa, inv_div]
  -- Derivatives of r(t) = R_sym(α t), r'(t), α'(t)
  set r : ℝ → ℝ := fun t => R_sym (α t)
  set r' : ℝ → ℝ := fun t => R_sym' (α t) * α' t
  set α'' : ℝ → ℝ := fun t => -(2 * ρ' (r t) / rhoE n R (r t)) * r' t * α' t
  set r'' : ℝ → ℝ := fun t => F (r t) * α' t ^ 2 + R_sym' (α t) * α'' t
  have hr_maps_Icc : MapsTo r (Icc 0 1) (Icc 0 R) := fun t ht => hRsym_Icc (hα_mem t ht).1
  have hr_ge_rp : ∀ t ∈ Icc (0 : ℝ) 1, r_p ≤ r t := fun t ht => (hRsym_mem (α t) (hα_mem t ht).1).1
  have hr_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r t := fun t ht => hrp.1.trans_le (hr_ge_rp t ht)
  have hρr_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < rhoE n R (r t) := fun t ht =>
    hp0.trans_le (hρ_ge_p (α t) (hα_mem t ht).1)
  have hα_maps : MapsTo α (Icc 0 1) (Icc (-Φ) Φ) := fun t ht => (hα_mem t ht).1
  have hr_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt r (r' t) (Icc 0 1) t := fun t ht =>
    (hRsym_deriv (α t) (hα_maps ht)).comp t (hα_deriv t ht) hα_maps
  have hρr_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => rhoE n R (r s)) (ρ' (r t) * r' t) (Icc 0 1) t := fun t ht => by
    have hρE_d : HasDerivWithinAt (rhoE n R) (ρ' (r t)) (Icc 0 R) (r t) :=
      (hρd (r t) (hr_maps_Icc ht)).congr (fun s hs => rhoE_eq hs) (rhoE_eq (hr_maps_Icc ht))
    exact hρE_d.comp t (hr_deriv t ht) hr_maps_Icc
  have hα'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α' (α'' t) (Icc 0 1) t := fun t ht => by
    have hsq_d : HasDerivWithinAt (fun s => rhoE n R (r s) ^ 2)
        (2 * rhoE n R (r t) * (ρ' (r t) * r' t)) (Icc 0 1) t := by
      have h1 := (hρr_deriv t ht).pow 2
      convert h1 using 1; ring
    have hdiv := (hasDerivWithinAt_const t (Icc 0 1) (p * L)).div hsq_d
      (pow_ne_zero 2 (hρr_pos t ht).ne')
    convert hdiv using 1
    have hρ0 := hρr_pos t ht
    dsimp only [α'', α', r] at hρ0 ⊢
    field_simp [hρ0.ne']; ring
  have hr'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt r' (r'' t) (Icc 0 1) t := fun t ht => by
    have hR'_comp : HasDerivWithinAt (fun s => R_sym' (α s)) (F (r t) * α' t) (Icc 0 1) t :=
      (hRsym'_deriv (α t) (hα_maps ht)).comp t (hα_deriv t ht) hα_maps
    have hmul := hR'_comp.mul (hα'_deriv t ht)
    convert hmul using 1
    dsimp only [r'']; ring
  -- Orthonormal moving frame u(t), w(t) in span{u₁, u₂}
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
  have hu₂₁ : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm, hu₁₂]
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => by
    have hsq : ‖u_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ a : ℝ, ‖w_dir a‖ = 1 := fun a => by
    have hsq : ‖w_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have huw_orth : ∀ a : ℝ, inner ℝ (u_dir a) (w_dir a) = 0 := fun a => by
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
    simp only [conj_trivial]; ring
  have hu_dir_deriv : ∀ a : ℝ, HasDerivAt u_dir (w_dir a) a := fun a =>
    ((Real.hasDerivAt_cos a).smul_const u₁).add ((Real.hasDerivAt_sin a).smul_const u₂)
  have hw_dir_deriv : ∀ a : ℝ, HasDerivAt w_dir (-u_dir a) a := fun a => by
    have h := (((Real.hasDerivAt_sin a).neg).smul_const u₁).add
      ((Real.hasDerivAt_cos a).smul_const u₂)
    convert h using 1
    simp only [u_dir, neg_add, neg_smul]
  -- Define constant-speed curve γ₀, γ₀', γ₀''
  set x : V := R • u_dir (-Φ)
  set y : V := R • u_dir Φ
  have hx : ‖x‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hy : ‖y‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hang : angle x y = rayAngle n R p := by
    have hcos : inner ℝ x y = R ^ 2 * Real.cos (2 * Φ) := by
      dsimp only [x, y, u_dir]
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
      simp only [conj_trivial, Real.cos_neg, Real.sin_neg]
      have h1 : Real.cos Φ ^ 2 - Real.sin Φ ^ 2 = Real.cos (2 * Φ) := by
        linarith [Real.cos_two_mul Φ, Real.sin_sq_add_cos_sq Φ]
      rw [← h1]; ring
    have hca := cos_angle x y
    rw [hx, hy, hcos] at hca
    have hcos_eq : Real.cos (angle x y) = Real.cos (2 * Φ) := by
      rw [hca]; field_simp [hR.ne']
    have h1 := Real.injOn_cos ⟨angle_nonneg x y, angle_le_pi x y⟩
      ⟨by linarith [hΦI.1], by linarith [hΦI.2]⟩ hcos_eq
    linarith [hΦdef]
  let γ : ℝ → V := fun t => r t • u_dir (α t)
  let γ' : ℝ → V := fun t => r' t • u_dir (α t) + (r t * α' t) • w_dir (α t)
  let γ'' : ℝ → V := fun t =>
    (r'' t - r t * α' t ^ 2) • u_dir (α t) + (2 * r' t * α' t + r t * α'' t) • w_dir (α t)
  have hu_t_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => u_dir (α s)) (α' t • w_dir (α t)) (Icc 0 1) t := fun t ht =>
    (hu_dir_deriv (α t)).scomp_hasDerivWithinAt t (hα_deriv t ht)
  have hw_t_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => w_dir (α s)) (-(α' t • u_dir (α t))) (Icc 0 1) t := fun t ht => by
    have h := (hw_dir_deriv (α t)).scomp_hasDerivWithinAt t (hα_deriv t ht)
    rw [smul_neg] at h
    exact h
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t := fun t ht => by
    have h := (hr_deriv t ht).smul (hu_t_deriv t ht)
    convert h using 1
    dsimp only [γ']; rw [smul_smul]; abel
  have hγ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ' (γ'' t) (Icc 0 1) t := fun t ht => by
    have h1 := (hr'_deriv t ht).smul (hu_t_deriv t ht)
    have hprod : HasDerivWithinAt (fun s => r s * α' s)
        (r' t * α' t + r t * α'' t) (Icc 0 1) t := (hr_deriv t ht).mul (hα'_deriv t ht)
    have h2' := hprod.smul (hw_t_deriv t ht)
    have hadd := h1.add h2'
    convert hadd using 1
    dsimp only [γ'']
    rw [smul_neg, smul_smul, smul_smul, sub_smul, add_smul]
    have hsq : r t * α' t * α' t = r t * α' t ^ 2 := by ring
    have h2r : r' t * α' t + (r' t * α' t + r t * α'' t) = 2 * r' t * α' t + r t * α'' t := by
      ring
    rw [hsq, ← h2r, add_smul]; abel
  have hα'_cont : ContinuousOn α' (Icc 0 1) :=
    continuousOn_const.div ((hcE.continuousOn.comp (hRsym_cont.comp hα_cont hα_maps)
      (mapsTo_univ _ _)).pow 2) fun t ht => pow_ne_zero 2 (hρr_pos t ht).ne'
  have hr_cont_01 : ContinuousOn r (Icc 0 1) := hRsym_cont.comp hα_cont hα_maps
  have hr'_cont : ContinuousOn r' (Icc 0 1) :=
    (hRsym'_cont.comp hα_cont hα_maps).mul hα'_cont
  have hα''_cont : ContinuousOn α'' (Icc 0 1) :=
    ((((continuousOn_const.mul (hρ'c.comp hr_cont_01 hr_maps_Icc)).div
      (hcE.continuousOn.comp hr_cont_01 (mapsTo_univ _ _))
      fun t ht => (hρr_pos t ht).ne').neg).mul hr'_cont).mul hα'_cont
  have hr''_cont : ContinuousOn r'' (Icc 0 1) :=
    ((hFR_cont.comp hα_cont hα_maps).mul (hα'_cont.pow 2)).add
      ((hRsym'_cont.comp hα_cont hα_maps).mul hα''_cont)
  have hu_cont : ContinuousOn (fun t => u_dir (α t)) (Icc 0 1) :=
    (((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)).continuousOn).comp hα_cont (mapsTo_univ _ _)
  have hw_dir_cont : ContinuousOn (fun t => w_dir (α t)) (Icc 0 1) :=
    ((((Real.continuous_sin.neg).smul continuous_const).add
      (Real.continuous_cos.smul continuous_const)).continuousOn).comp hα_cont (mapsTo_univ _ _)
  have hγ'_cont : ContinuousOn γ' (Icc 0 1) :=
    (hr'_cont.smul hu_cont).add ((hr_cont_01.mul hα'_cont).smul hw_dir_cont)
  have hγ''_cont : ContinuousOn γ'' (Icc 0 1) :=
    ((hr''_cont.sub (hr_cont_01.mul (hα'_cont.pow 2))).smul hu_cont).add
      ((((continuousOn_const.mul hr'_cont).mul hα'_cont).add
        (hr_cont_01.mul hα''_cont)).smul hw_dir_cont)
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = r t := fun t ht => by
    dsimp only [γ]
    rw [norm_smul, Real.norm_of_nonneg (hr_pos t ht).le, hu_norm, mul_one]
  let c : AdmissibleRadialCurve R x y := {
    γ := γ
    γ' := γ'
    hasDeriv := hγ_deriv
    cont_deriv := hγ'_cont
    in_ball := fun t ht => by rw [hγ_norm t ht]; exact (hr_maps_Icc ht).2
    start_eq := by
      change R_sym (α 0) • u_dir (α 0) = x
      rw [hα0]; simp only [R_sym, abs_neg, abs_of_pos hΦ0, x]; rw [hr_Φ]
    end_eq := by
      change R_sym (α 1) • u_dir (α 1) = y
      rw [hα1]; simp only [R_sym, abs_of_pos hΦ0, y]; rw [hr_Φ]
  }
  -- Constant g₀-speed = L
  have hRsym'_sq : ∀ a ∈ Icc (-Φ) Φ,
      R_sym' a ^ 2 = R_sym a ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := fun a ha => by
    have hge := hρ_ge_p a ha
    have hsq : R_sym' a ^ 2 = g_rad (R_sym a) ^ 2 := by
      dsimp only [R_sym', R_sym]
      split_ifs with h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg (lt_of_not_ge h0), neg_sq]
    rw [hsq, div_pow, mul_pow, sq_sqrt (by nlinarith)]
  have hspeed_L : ∀ t ∈ Icc (0 : ℝ) 1, n ‖γ t‖ * ‖γ' t‖ = L := by
    intro t ht
    have ha := hα_maps ht
    have hr0 := hr_pos t ht
    have hrI := hr_maps_Icc ht
    have hρ0 := hρr_pos t ht
    have hα'0 : 0 < α' t := div_pos (mul_pos hp0 hL_pos) (sq_pos_of_pos hρ0)
    have hγ'_norm_sq : ‖γ' t‖ ^ 2 = r' t ^ 2 + (r t * α' t) ^ 2 := by
      dsimp only [γ']
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
    have hr'_sq_eq : r' t ^ 2 + (r t * α' t) ^ 2 = (L / n (r t)) ^ 2 := by
      have hn_eq : n (r t) = rhoE n R (r t) / r t := by
        rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
      have hn_pos_t : 0 < n (r t) := by rw [hn_eq]; exact div_pos hρ0 hr0
      have hRsq := hRsym'_sq (α t) ha
      dsimp only [r', α', r] at hRsq hn_eq hr0 hρ0 ⊢
      rw [mul_pow, hRsq, hn_eq]
      field_simp [hp0.ne', hr0.ne', hρ0.ne']
      ring
    have hn_pos_t : 0 < n (r t) := by
      have hn_eq : n (r t) = rhoE n R (r t) / r t := by
        rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
      rw [hn_eq]; exact div_pos hρ0 hr0
    rw [hγ_norm t ht]
    have hprod_sq : (n (r t) * ‖γ' t‖) ^ 2 = L ^ 2 := by
      rw [mul_pow, hγ'_norm_sq, hr'_sq_eq, div_pow]
      field_simp [hn_pos_t.ne']
    exact (pow_left_inj₀ (mul_nonneg hn_pos_t.le (norm_nonneg _)) hL_pos.le two_ne_zero).1 hprod_sq
  -- Identify L = radialBdryDist n R x y via radialBdryDist_eq_rayTime and ψ-substitution
  have hL_eq_dist : L = radialBdryDist n R x y := by
    have hbdry_eq : radialBdryDist n R x y = rayTime n R p :=
      radialBdryDist_eq_rayTime hR hn hρd hρ'c hρ'pos hanti hp hπ hx hy hang
    rw [hbdry_eq]
    -- Show L = rayTime n R p using the exact symmetric ψ substitution from D6
    set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    set ψ : ℝ → ℝ := fun s => ∫ u in r_p..s, f_ψ u
    have hψ_0 : ψ r_p = 0 := intervalIntegral.integral_same
    have hψ_R : ψ R = Φ := by
      dsimp only [ψ]
      rw [intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, hΦdef,
        rayAngle, setIntegral_rhoE hR.le hp.1.le (fun s z => 1 / (s * √(z ^ 2 - p ^ 2)))]
      have hmul : (2 * p * ∫ s in Ioo r_p R, 1 / (s * √(rhoE n R s ^ 2 - p ^ 2))) / 2 =
          ∫ s in Ioo r_p R, p / (s * √(rhoE n R s ^ 2 - p ^ 2)) := by
        rw [show 2 * p * (∫ s in Ioo r_p R, 1 / (s * √(rhoE n R s ^ 2 - p ^ 2))) / 2 =
          p * ∫ s in Ioo r_p R, 1 / (s * √(rhoE n R s ^ 2 - p ^ 2)) by ring,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => by ring
      exact hmul.symm
    have hsym_w : ∀ a : ℝ, w_dens (-a) = w_dens a := fun a => by
      simp only [w_dens, R_sym, abs_neg]
    have hiL : IntervalIntegrable w_dens volume (-Φ) 0 :=
      (hw_cont.mono (Icc_subset_Icc_right hΦ0.le)).intervalIntegrable_of_Icc
        (μ := volume) (neg_nonpos.2 hΦ0.le)
    have hiR : IntervalIntegrable w_dens volume 0 Φ :=
      (hw_cont.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦ0.le))).intervalIntegrable_of_Icc
        (μ := volume) hΦ0.le
    have hL_twice : L = 2 * ∫ a in (0 : ℝ)..Φ, w_dens a := by
      dsimp only [L]
      rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
      have hflip : ∫ a in (-Φ)..0, w_dens a = ∫ a in (0 : ℝ)..Φ, w_dens a := by
        have hcomp := intervalIntegral.integral_comp_neg (a := -Φ) (b := 0) (f := w_dens)
        rw [neg_zero, neg_neg] at hcomp
        have heq : ∫ a in (-Φ)..0, w_dens (-a) = ∫ a in (-Φ)..0, w_dens a :=
          intervalIntegral.integral_congr fun a _ => hsym_w a
        linarith
      linarith
    obtain ⟨-, -, hAi, -, -, -⟩ := smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
    have hfi : IntervalIntegrable f_ψ volume r_p R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrp.2.le).2 hAi
    have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
      refine continuousOn_const.div (continuousOn_id.mul
        (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
      have hs0 : 0 < s := hrp.1.trans hs
      have hρgt : p < rhoE n R s := by
        rcases le_or_gt s R with hle | hgt
        · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
        · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]; exact hp.2
      exact (mul_pos hs0 (sqrt_pos.2 (by nlinarith))).ne'
    have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
      intro s hs
      have h1 := intervalIntegral.continuousOn_primitive_interval' hfi
        (by rw [uIcc_of_le hrp.2.le]; exact ⟨le_rfl, hrp.2.le⟩)
      rw [uIcc_of_le hrp.2.le] at h1
      exact h1 s hs
    have hψ_deriv : ∀ s ∈ Ioo r_p R, HasDerivAt ψ (f_ψ s) s := fun s hs =>
      intervalIntegral.integral_hasDerivAt_right
        (hfi.mono_set (by rw [uIcc_of_le hrp.2.le, uIcc_of_le hs.1.le]
                          exact Icc_subset_Icc_right hs.2.le))
        (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi s hs.1)
        (hfψ_cont.continuousAt (Ioi_mem_nhds hs.1))
    have hfψ_nn : ∀ s ∈ Ioo r_p R, 0 ≤ f_ψ s := fun s hs => by
      have hs0 : 0 < s := hrp.1.trans hs.1
      have hρgt : p < rhoE n R s := by
        rw [rhoE_eq ⟨hs0.le, hs.2.le⟩, ← hρrp]
        exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hs.2.le⟩ hs.1
      exact div_nonneg hp0.le (mul_nonneg hs0.le (sqrt_nonneg _))
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := ψ) (f' := f_ψ) (g := w_dens) (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
      (fun s hs => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hs; exact hψ_deriv s hs)
      (fun s hs => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hs; exact hfψ_nn s hs)
    rw [hψ_0, hψ_R] at hsub
    rw [hL_twice, ← hsub, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo,
      rayTime, setIntegral_rhoE hR.le hp0.le (fun s z => z ^ 2 / (s * √(z ^ 2 - p ^ 2)))]
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs.1
    have hsI : s ∈ Icc 0 R := ⟨hs0.le, hs.2.le⟩
    have hψ_nn : 0 ≤ ψ s := by
      dsimp only [ψ]
      rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun u hu => hfψ_nn u ⟨hu.1, hu.2.trans hs.2⟩
    have hrr : r_rad (ψ s) = s := hrr_inv s ⟨hs.1.le, hs.2.le⟩
    simp only [Function.comp_apply, w_dens, R_sym, abs_of_nonneg hψ_nn, hrr, f_ψ]
    field_simp [hp0.ne', hs0.ne']
  have hspeed_dist : ∀ t ∈ Icc (0 : ℝ) 1, n ‖c.γ t‖ * ‖c.γ' t‖ = radialBdryDist n R x y :=
    fun t ht => (hspeed_L t ht).trans hL_eq_dist
  have hradLen_eq : radialLen n c.γ c.γ' = radialBdryDist n R x y := by
    rw [radialLen]
    have hcongr : ∫ t in (0 : ℝ)..1, n ‖c.γ t‖ * ‖c.γ' t‖ =
        ∫ _ in (0 : ℝ)..1, radialBdryDist n R x y :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht; exact hspeed_dist t ht
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  -- Exact Levi-Civita geodesic ODE γ'' + Γ₀(γ, γ') = 0
  let β : V → ℝ := fun z => 2 * n ‖z‖ * n' ‖z‖ / ‖z‖
  have hode : ∀ t ∈ Icc (0 : ℝ) 1,
      γ'' t + radialConformalChristoffel n β (γ t) (γ' t) = 0 := by
    intro t ht
    have ha := hα_maps ht
    have hr0 := hr_pos t ht
    have hrI := hr_maps_Icc ht
    have hρ0 := hρr_pos t ht
    have hn_eq : n (r t) = rhoE n R (r t) / r t := by
      rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
    have hn0 : 0 < n (r t) := by rw [hn_eq]; exact div_pos hρ0 hr0
    have hinner_zv : inner ℝ (γ t) (γ' t) = r t * r' t := by
      dsimp only [γ, γ']
      rw [inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hu_norm, huw_orth]
      simp only [conj_trivial]; ring
    have hnorm_v2 : ‖γ' t‖ ^ 2 = r' t ^ 2 + (r t * α' t) ^ 2 := by
      dsimp only [γ']
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
    have hcoeff_eq : β (γ t) / n ‖γ t‖ ^ 2 = 2 * n' (r t) / (n (r t) * r t) := by
      dsimp only [β]
      rw [hγ_norm t ht]
      field_simp [hn0.ne', hr0.ne']
    have hΓ_expand : radialConformalChristoffel n β (γ t) (γ' t) =
        ((n' (r t) / n (r t)) * (r' t ^ 2 - r t ^ 2 * α' t ^ 2)) • u_dir (α t) +
          ((2 * n' (r t) / n (r t)) * r t * r' t * α' t) • w_dir (α t) := by
      rw [radialConformalChristoffel, hcoeff_eq, hinner_zv, hnorm_v2]
      dsimp only [γ, γ']
      rw [smul_add, smul_smul, smul_smul, smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
      have hc1 : 2 * n' (r t) / (n (r t) * r t) * (r t * r' t * r' t) -
          2 * n' (r t) / (n (r t) * r t) * (1 / 2 * (r' t ^ 2 + (r t * α' t) ^ 2)) * r t =
          n' (r t) / n (r t) * (r' t ^ 2 - r t ^ 2 * α' t ^ 2) := by
        field_simp [hn0.ne', hr0.ne']; ring
      have hc2 : 2 * n' (r t) / (n (r t) * r t) * (r t * r' t * (r t * α' t)) =
          2 * n' (r t) / n (r t) * r t * r' t * α' t := by
        field_simp [hn0.ne', hr0.ne']
      rw [smul_smul, sub_eq_add_neg, add_assoc, add_comm ((2 * n' (r t) / (n (r t) * r t) *
        (r t * r' t * (r t * α' t))) • w_dir (α t)), ← add_assoc, ← neg_smul, ← add_smul,
        ← sub_eq_add_neg, hc1, hc2]
    -- Both u_dir and w_dir components vanish identically!
    have hw_zero : (2 * r' t * α' t + r t * α'' t) +
        (2 * n' (r t) / n (r t)) * r t * r' t * α' t = 0 := by
      dsimp only [α'']
      have hρ_eq : rhoE n R (r t) = r t * n (r t) := by rw [rhoE_eq hrI, rho]
      dsimp only [ρ']
      rw [hρ_eq]
      field_simp [hn0.ne', hr0.ne']
      ring
    have hu_zero : (r'' t - r t * α' t ^ 2) +
        (n' (r t) / n (r t)) * (r' t ^ 2 - r t ^ 2 * α' t ^ 2) = 0 := by
      have hRsq := hRsym'_sq (α t) ha
      dsimp only [r'', F, α'', r', r] at hRsq ⊢
      have hρ_eq : rhoE n R (R_sym (α t)) = R_sym (α t) * n (R_sym (α t)) := by
        rw [rhoE_eq hrI, rho]
      have hR'_eq : R_sym' (α t) ^ 2 =
          R_sym (α t) ^ 2 * (rhoE n R (R_sym (α t)) ^ 2 - p ^ 2) / p ^ 2 := hRsq
      -- Rewrite n'/n via ρ' = n + r n'
      dsimp only [r] at hr0 hn0
      have hn'_eq : n' (R_sym (α t)) = (ρ' (R_sym (α t)) - n (R_sym (α t))) / R_sym (α t) := by
        dsimp only [ρ']; field_simp [hr0.ne']; ring
      have h1 : (R_sym' (α t) * α' t) ^ 2 = R_sym' (α t) ^ 2 * α' t ^ 2 := by ring
      have h2 : R_sym' (α t) * (-(2 * ρ' (R_sym (α t)) / rhoE n R (R_sym (α t))) *
          (R_sym' (α t) * α' t) * α' t) =
          -(2 * ρ' (R_sym (α t)) / rhoE n R (R_sym (α t))) * R_sym' (α t) ^ 2 * α' t ^ 2 := by
        ring
      rw [h1, h2, hR'_eq, hn'_eq, hρ_eq]
      field_simp [hp0.ne', hr0.ne', hn0.ne']
      ring
    rw [hΓ_expand]
    dsimp only [γ'']
    rw [add_add_add_comm, ← add_smul, ← add_smul, hu_zero, hw_zero, zero_smul, zero_smul,
      add_zero]
  have hgeo : IsNonRadialGeodesic (conformalMetric n) (radialConformalDg β) c.γ c.γ' γ'' R := {
    in_ball := c.in_ball
    hasDeriv_γ := c.hasDeriv
    hasDeriv_γ' := hγ'_deriv
    cont_γ' := c.cont_deriv
    cont_γ'' := hγ''_cont
    ode := fun t ht w => by
      have hrI := hr_maps_Icc ht
      have hρ0 := hρr_pos t ht
      have hr0 := hr_pos t ht
      have hn_ne : n ‖c.γ t‖ ≠ 0 := by
        rw [show ‖c.γ t‖ = r t from hγ_norm t ht]
        have hn_eq : n (r t) = rhoE n R (r t) / r t := by
          rw [rhoE_eq hrI, rho, mul_div_cancel_left₀ _ hr0.ne']
        rw [hn_eq]; exact (div_pos hρ0 hr0).ne'
      rw [← radialConformalChristoffel_koszul hn_ne]
      have hlin : conformalMetric n (c.γ t) (γ'' t) w +
          conformalMetric n (c.γ t) (radialConformalChristoffel n β (c.γ t) (c.γ' t)) w =
          conformalMetric n (c.γ t) (γ'' t + radialConformalChristoffel n β (c.γ t) (c.γ' t)) w :=
        by simp only [map_add, add_apply]
      rw [hlin, hode t ht, map_zero, zero_apply]
  }
  exact ⟨x, y, c, γ'',
    by simpa [Metric.mem_sphere, dist_zero_right] using hx,
    by simpa [Metric.mem_sphere, dist_zero_right] using hy,
    hang, fun t ht => by rw [hγ_norm t ht]; exact hr_ge_rp t ht,
    hspeed_dist, hradLen_eq, hode, hgeo⟩

/-! ## Section 3: Non-Radial Conformal `g₁ = (1 + f) · g₀` Geodesic Flow & Speed Conservation -/

omit [CompleteSpace V] in
/-- Full Levi-Civita connection `Γ₁ = Γ₀ + ΔΓ` of the non-radial conformal metric
`g₁ = (1 + f) · g₀`. -/
noncomputable def conformalPerturbChristoffel (n : ℝ → ℝ) (β : V → ℝ)
    (f : V → ℝ) (gradf : V → V) (z v : V) : V :=
  radialConformalChristoffel n β z v + conformalChristoffelDiff f gradf z v

omit [CompleteSpace V] in
/-- Exact Koszul verification for `conformalPerturbChristoffel`: `g₁(z)(Γ₁(z, v), w) = K_{g₁}`. -/
theorem conformalPerturbChristoffel_koszul {n : ℝ → ℝ} {β : V → ℝ} {f : V → ℝ} {gradf : V → V}
    {Dg₁ : V → V → V → V →L[ℝ] ℝ} {z v w : V}
    (hn : 0 < n ‖z‖) (h1f : 0 < 1 + f z)
    (hDg₁ : ∀ a b d : V, Dg₁ z a b d =
      (1 + f z) * radialConformalDg β z a b d +
        inner ℝ (gradf z) d * (n ‖z‖ ^ 2 * inner ℝ a b)) :
    conformalPerturbMetric n f z (conformalPerturbChristoffel n β f gradf z v) w =
      koszulForm Dg₁ z v w := by
  rw [conformalPerturbMetric_apply, conformalPerturbChristoffel, inner_add_left, mul_add]
  have h0 : conformalMetric n z (radialConformalChristoffel n β z v) w =
      koszulForm (radialConformalDg β) z v w :=
    radialConformalChristoffel_koszul hn.ne'
  have hdiff : (1 + f z) * n ‖z‖ ^ 2 * inner ℝ (conformalChristoffelDiff f gradf z v) w =
      n ‖z‖ ^ 2 * (inner ℝ (gradf z) v * inner ℝ v w -
        (1 / 2) * ‖v‖ ^ 2 * inner ℝ (gradf z) w) := by
    rw [conformalChristoffelDiff, inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    field_simp [h1f.ne']
  rw [show (1 + f z) * n ‖z‖ ^ 2 * inner ℝ (radialConformalChristoffel n β z v) w =
      (1 + f z) * conformalMetric n z (radialConformalChristoffel n β z v) w by
        rw [conformalMetric_apply]; ring,
    h0, hdiff, koszulForm_conformalPerturb_eq hDg₁]

omit [CompleteSpace V] in
/-- **Explicit Closed-Form Lipschitz Bound for the Conformal Christoffel Perturbation `ΔΓ`:**
Bounds `‖conformalChristoffelDiff f gradf z₁ v₁ - conformalChristoffelDiff f gradf z₂ v₂‖` on
`S × closedBall 0 V₀` with zero dependence on the background refractive index `n`. -/
theorem conformalChristoffelDiff_lipschitz {f : V → ℝ} {gradf : V → V}
    {c_f M_g L_g V₀ : ℝ} {z₁ z₂ v₁ v₂ : V}
    (hcf : 0 < c_f) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g) (hV₀ : 0 ≤ V₀)
    (hf₁ : c_f ≤ 1 + f z₁) (hf₂ : c_f ≤ 1 + f z₂)
    (hf_lip : |f z₁ - f z₂| ≤ M_g * ‖z₁ - z₂‖)
    (hg₁ : ‖gradf z₁‖ ≤ M_g) (hg₂ : ‖gradf z₂‖ ≤ M_g)
    (hg_lip : ‖gradf z₁ - gradf z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hv₁ : ‖v₁‖ ≤ V₀) (hv₂ : ‖v₂‖ ≤ V₀) :
    ‖conformalChristoffelDiff f gradf z₁ v₁ - conformalChristoffelDiff f gradf z₂ v₂‖ ≤
      ((3 / (2 * c_f)) * (L_g + M_g ^ 2 / c_f) * V₀ ^ 2 + (3 * M_g * V₀ / c_f)) *
        max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := by
  have h1f₁ : 0 < 1 + f z₁ := hcf.trans_le hf₁
  have h1f₂ : 0 < 1 + f z₂ := hcf.trans_le hf₂
  set w₁ := gradf z₁
  set w₂ := gradf z₂
  set P₁ := inner ℝ w₁ v₁ • v₁ - ((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • w₁
  set P₂ := inner ℝ w₂ v₂ • v₂ - ((1 / 2 : ℝ) * ‖v₂‖ ^ 2) • w₂
  have hP₁_bd : ‖P₁‖ ≤ (3 / 2) * M_g * V₀ ^ 2 := by
    have h1 : ‖inner ℝ w₁ v₁ • v₁‖ ≤ M_g * V₀ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hcs := (abs_real_inner_le_norm w₁ v₁).trans (mul_le_mul hg₁ hv₁ (norm_nonneg _) hMg)
      calc |inner ℝ w₁ v₁| * ‖v₁‖ ≤ (M_g * V₀) * V₀ :=
            mul_le_mul hcs hv₁ (norm_nonneg _) (mul_nonneg hMg hV₀)
        _ = M_g * V₀ ^ 2 := by ring
    have h2 : ‖((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • w₁‖ ≤ (1 / 2) * M_g * V₀ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv1sq : ‖v₁‖ ^ 2 ≤ V₀ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v₁]) hv₁
      nlinarith [norm_nonneg w₁]
    calc ‖P₁‖ ≤ ‖inner ℝ w₁ v₁ • v₁‖ + ‖((1 / 2 : ℝ) * ‖v₁‖ ^ 2) • w₁‖ := norm_sub_le _ _
      _ ≤ M_g * V₀ ^ 2 + (1 / 2) * M_g * V₀ ^ 2 := add_le_add h1 h2
      _ = (3 / 2) * M_g * V₀ ^ 2 := by ring
  have hP_sub : ‖P₁ - P₂‖ ≤ (3 / 2) * V₀ ^ 2 * ‖w₁ - w₂‖ + 3 * M_g * V₀ * ‖v₁ - v₂‖ :=
    quad_radial_christoffel_sub_norm_le hMg hV₀ hg₁ hg₂ hv₁ hv₂
  have hinv_diff : |(1 + f z₁)⁻¹ - (1 + f z₂)⁻¹| ≤ (M_g / c_f ^ 2) * ‖z₁ - z₂‖ := by
    have heq : (1 + f z₁)⁻¹ - (1 + f z₂)⁻¹ = -(f z₁ - f z₂) / ((1 + f z₁) * (1 + f z₂)) := by
      field_simp [h1f₁.ne', h1f₂.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos h1f₁ h1f₂)]
    have hden : c_f ^ 2 ≤ (1 + f z₁) * (1 + f z₂) := by nlinarith
    calc |f z₁ - f z₂| / ((1 + f z₁) * (1 + f z₂))
        ≤ (M_g * ‖z₁ - z₂‖) / c_f ^ 2 :=
          div_le_div₀ (mul_nonneg hMg (norm_nonneg _)) hf_lip (sq_pos_of_pos hcf) hden
      _ = (M_g / c_f ^ 2) * ‖z₁ - z₂‖ := by ring
  have hΔ_eq : ∀ z v, 1 + f z ≠ 0 → conformalChristoffelDiff f gradf z v =
      (1 + f z)⁻¹ • (inner ℝ (gradf z) v • v - ((1 / 2 : ℝ) * ‖v‖ ^ 2) • gradf z) :=
    fun z v h1f => by
      simp only [conformalChristoffelDiff, smul_sub, smul_smul]
      congr 2 <;> field_simp [h1f]
  have hsplit : conformalChristoffelDiff f gradf z₁ v₁ - conformalChristoffelDiff f gradf z₂ v₂ =
      ((1 + f z₁)⁻¹ - (1 + f z₂)⁻¹) • P₁ + (1 + f z₂)⁻¹ • (P₁ - P₂) := by
    rw [hΔ_eq z₁ v₁ h1f₁.ne', hΔ_eq z₂ v₂ h1f₂.ne']
    simp only [P₁, P₂, w₁, w₂, sub_smul, smul_sub]
    abel
  rw [hsplit]
  have hA : ‖((1 + f z₁)⁻¹ - (1 + f z₂)⁻¹) • P₁‖ ≤
      (3 / (2 * c_f)) * (M_g ^ 2 / c_f) * V₀ ^ 2 * ‖z₁ - z₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |(1 + f z₁)⁻¹ - (1 + f z₂)⁻¹| * ‖P₁‖
        ≤ ((M_g / c_f ^ 2) * ‖z₁ - z₂‖) * ((3 / 2) * M_g * V₀ ^ 2) :=
          mul_le_mul hinv_diff hP₁_bd (norm_nonneg _) (by positivity)
      _ = (3 / (2 * c_f)) * (M_g ^ 2 / c_f) * V₀ ^ 2 * ‖z₁ - z₂‖ := by
          field_simp [hcf.ne']
  have hB : ‖(1 + f z₂)⁻¹ • (P₁ - P₂)‖ ≤
      (3 / (2 * c_f)) * L_g * V₀ ^ 2 * ‖z₁ - z₂‖ + (3 * M_g * V₀ / c_f) * ‖v₁ - v₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1f₂.le)]
    have hinv_le : (1 + f z₂)⁻¹ ≤ c_f⁻¹ := inv_anti₀ hcf hf₂
    have hP_sub' : ‖P₁ - P₂‖ ≤ (3 / 2) * L_g * V₀ ^ 2 * ‖z₁ - z₂‖ + 3 * M_g * V₀ * ‖v₁ - v₂‖ := by
      have hw_le : (3 / 2) * V₀ ^ 2 * ‖w₁ - w₂‖ ≤ (3 / 2) * L_g * V₀ ^ 2 * ‖z₁ - z₂‖ := by
        calc (3 / 2) * V₀ ^ 2 * ‖w₁ - w₂‖ ≤ (3 / 2) * V₀ ^ 2 * (L_g * ‖z₁ - z₂‖) :=
              mul_le_mul_of_nonneg_left hg_lip (by positivity)
          _ = (3 / 2) * L_g * V₀ ^ 2 * ‖z₁ - z₂‖ := by ring
      linarith
    calc (1 + f z₂)⁻¹ * ‖P₁ - P₂‖
        ≤ c_f⁻¹ * ((3 / 2) * L_g * V₀ ^ 2 * ‖z₁ - z₂‖ + 3 * M_g * V₀ * ‖v₁ - v₂‖) :=
          mul_le_mul hinv_le hP_sub' (norm_nonneg _) (inv_nonneg.2 hcf.le)
      _ = (3 / (2 * c_f)) * L_g * V₀ ^ 2 * ‖z₁ - z₂‖ + (3 * M_g * V₀ / c_f) * ‖v₁ - v₂‖ := by
          field_simp [hcf.ne']
  have hm1 : ‖z₁ - z₂‖ ≤ max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := le_max_left _ _
  have hm2 : ‖v₁ - v₂‖ ≤ max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := le_max_right _ _
  have hc1 : 0 ≤ (3 / (2 * c_f)) * (L_g + M_g ^ 2 / c_f) * V₀ ^ 2 := by positivity
  have hc2 : 0 ≤ 3 * M_g * V₀ / c_f := by positivity
  calc ‖((1 + f z₁)⁻¹ - (1 + f z₂)⁻¹) • P₁ + (1 + f z₂)⁻¹ • (P₁ - P₂)‖
      ≤ ‖((1 + f z₁)⁻¹ - (1 + f z₂)⁻¹) • P₁‖ + ‖(1 + f z₂)⁻¹ • (P₁ - P₂)‖ := norm_add_le _ _
    _ ≤ ((3 / (2 * c_f)) * (L_g + M_g ^ 2 / c_f) * V₀ ^ 2) * ‖z₁ - z₂‖ +
          (3 * M_g * V₀ / c_f) * ‖v₁ - v₂‖ := by linarith
    _ ≤ ((3 / (2 * c_f)) * (L_g + M_g ^ 2 / c_f) * V₀ ^ 2) * max ‖z₁ - z₂‖ ‖v₁ - v₂‖ +
          (3 * M_g * V₀ / c_f) * max ‖z₁ - z₂‖ ‖v₁ - v₂‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hm1 hc1) (mul_le_mul_of_nonneg_left hm2 hc2)
    _ = ((3 / (2 * c_f)) * (L_g + M_g ^ 2 / c_f) * V₀ ^ 2 + (3 * M_g * V₀ / c_f)) *
          max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := by ring

omit [CompleteSpace V] in
/-- First-order phase-space geodesic vector field `Φ_VF(x, v) = (v, -Γ₁(x, v))` on `V × V`
for the non-radial conformal metric `g₁ = (1 + f) · g₀`. -/
noncomputable def conformalGeodesicVF (n : ℝ → ℝ) (β : V → ℝ) (f : V → ℝ) (gradf : V → V) :
    V × V → V × V :=
  fun p => (p.2, -conformalPerturbChristoffel n β f gradf p.1 p.2)

omit [CompleteSpace V] in
/-- Explicit norm bound on `conformalGeodesicVF` over `S × closedBall 0 V₀`. -/
theorem conformalGeodesicVF_norm_le {n : ℝ → ℝ} {β : V → ℝ} {f : V → ℝ} {gradf : V → V}
    {R V₀ c_f M_κ M_g : ℝ} {p : V × V}
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀) (hcf : 0 < c_f)
    (hz : ‖p.1‖ ≤ R) (hv : ‖p.2‖ ≤ V₀)
    (hκ : |β p.1 / n ‖p.1‖ ^ 2| ≤ M_κ)
    (hf : c_f ≤ 1 + f p.1) (hg : ‖gradf p.1‖ ≤ M_g) :
    ‖conformalGeodesicVF n β f gradf p‖ ≤
      max V₀ ((3 / 2) * M_κ * R * V₀ ^ 2 + (3 / (2 * c_f)) * M_g * V₀ ^ 2) := by
  rw [conformalGeodesicVF, Prod.norm_def]
  refine max_le_max hv ?_
  rw [norm_neg, conformalPerturbChristoffel]
  have h1 := radialConformalChristoffel_norm_le hR hV₀ hz hv hκ
  have h2 : ‖conformalChristoffelDiff f gradf p.1 p.2‖ ≤ (3 / (2 * c_f)) * M_g * V₀ ^ 2 := by
    have h1f : 0 < 1 + f p.1 := hcf.trans_le hf
    have hbase := conformalChristoffelDiff_norm_le h1f (f := f) (gradf := gradf) (x := p.1)
      (v := p.2)
    have hdiv : 3 / (2 * (1 + f p.1)) ≤ 3 / (2 * c_f) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hv2 : ‖p.2‖ ^ 2 ≤ V₀ ^ 2 := sq_le_sq' (by linarith [norm_nonneg p.2]) hv
    calc ‖conformalChristoffelDiff f gradf p.1 p.2‖
        ≤ 3 / (2 * (1 + f p.1)) * ‖gradf p.1‖ * ‖p.2‖ ^ 2 := hbase
      _ ≤ (3 / (2 * c_f)) * M_g * V₀ ^ 2 := by
          have h12 : 3 / (2 * (1 + f p.1)) * ‖gradf p.1‖ ≤ (3 / (2 * c_f)) * M_g :=
            mul_le_mul hdiv hg (norm_nonneg _) (by positivity)
          exact mul_le_mul h12 hv2 (sq_nonneg _) (mul_nonneg (by positivity)
            (le_trans (norm_nonneg _) hg))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

omit [CompleteSpace V] in
/-- Explicit `LipschitzOnWith` bound for `conformalGeodesicVF` on any phase-space set `U`
contained in `closedBall 0 R × closedBall 0 V₀`. -/
theorem conformalGeodesicVF_lipschitzOnWith {n : ℝ → ℝ} {β : V → ℝ} {f : V → ℝ} {gradf : V → V}
    {R V₀ c_f M_κ L_κ M_g L_g : ℝ} {U : Set (V × V)}
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀) (hcf : 0 < c_f) (hMκ : 0 ≤ M_κ) (hLκ : 0 ≤ L_κ)
    (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hU_ball : ∀ p ∈ U, ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ V₀)
    (hκ_bd : ∀ p ∈ U, |β p.1 / n ‖p.1‖ ^ 2| ≤ M_κ)
    (hκ_lip : ∀ p₁ ∈ U, ∀ p₂ ∈ U,
      |β p₁.1 / n ‖p₁.1‖ ^ 2 - β p₂.1 / n ‖p₂.1‖ ^ 2| ≤ L_κ * ‖p₁.1 - p₂.1‖)
    (hf_lo : ∀ p ∈ U, c_f ≤ 1 + f p.1)
    (hf_lip : ∀ p₁ ∈ U, ∀ p₂ ∈ U, |f p₁.1 - f p₂.1| ≤ M_g * ‖p₁.1 - p₂.1‖)
    (hg_bd : ∀ p ∈ U, ‖gradf p.1‖ ≤ M_g)
    (hg_lip : ∀ p₁ ∈ U, ∀ p₂ ∈ U, ‖gradf p₁.1 - gradf p₂.1‖ ≤ L_g * ‖p₁.1 - p₂.1‖) :
    let K_val : ℝ := max 1
      (((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2 + 3 * M_κ * R * V₀) +
        ((3 / (2 * c_f)) * (L_g + M_g ^ 2 / c_f) * V₀ ^ 2 + (3 * M_g * V₀ / c_f)))
    LipschitzOnWith ⟨K_val, le_trans zero_le_one (le_max_left _ _)⟩
      (conformalGeodesicVF n β f gradf) U := by
  intro K_val
  refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ => ?_
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
  simp only [conformalGeodesicVF, Prod.fst_sub, Prod.snd_sub]
  have hK1 : (1 : ℝ) ≤ K_val := le_max_left _ _
  have hK2 : (((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2 + 3 * M_κ * R * V₀) +
      ((3 / (2 * c_f)) * (L_g + M_g ^ 2 / c_f) * V₀ ^ 2 + (3 * M_g * V₀ / c_f))) ≤ K_val :=
    le_max_right _ _
  have hfst : ‖p₁.2 - p₂.2‖ ≤ K_val * max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ := by
    calc ‖p₁.2 - p₂.2‖ ≤ 1 * max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ := by
          rw [one_mul]; exact le_max_right _ _
      _ ≤ K_val * max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ :=
          mul_le_mul_of_nonneg_right hK1 (le_trans (norm_nonneg _) (le_max_left _ _))
  have hsnd : ‖-conformalPerturbChristoffel n β f gradf p₁.1 p₁.2 -
      -conformalPerturbChristoffel n β f gradf p₂.1 p₂.2‖ ≤
      K_val * max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ := by
    rw [neg_sub_neg, norm_sub_rev]
    have h0 := radialConformalChristoffel_lipschitz hR hV₀ hMκ hLκ
      (hU_ball p₁ hp₁).1 (hU_ball p₂ hp₂).1 (hU_ball p₁ hp₁).2 (hU_ball p₂ hp₂).2
      (hκ_bd p₂ hp₂) (hκ_lip p₁ hp₁ p₂ hp₂)
    have h1 := conformalChristoffelDiff_lipschitz hcf hMg hLg hV₀
      (hf_lo p₁ hp₁) (hf_lo p₂ hp₂) (hf_lip p₁ hp₁ p₂ hp₂)
      (hg_bd p₁ hp₁) (hg_bd p₂ hp₂) (hg_lip p₁ hp₁ p₂ hp₂)
      (hU_ball p₁ hp₁).2 (hU_ball p₂ hp₂).2
    have htri : ‖conformalPerturbChristoffel n β f gradf p₁.1 p₁.2 -
        conformalPerturbChristoffel n β f gradf p₂.1 p₂.2‖ ≤
        ‖radialConformalChristoffel n β p₁.1 p₁.2 - radialConformalChristoffel n β p₂.1 p₂.2‖ +
        ‖conformalChristoffelDiff f gradf p₁.1 p₁.2 -
          conformalChristoffelDiff f gradf p₂.1 p₂.2‖ := by
      rw [conformalPerturbChristoffel, conformalPerturbChristoffel,
        show (radialConformalChristoffel n β p₁.1 p₁.2 +
            conformalChristoffelDiff f gradf p₁.1 p₁.2) -
          (radialConformalChristoffel n β p₂.1 p₂.2 +
            conformalChristoffelDiff f gradf p₂.1 p₂.2) =
          (radialConformalChristoffel n β p₁.1 p₁.2 - radialConformalChristoffel n β p₂.1 p₂.2) +
          (conformalChristoffelDiff f gradf p₁.1 p₁.2 - conformalChristoffelDiff f gradf p₂.1 p₂.2)
          by abel]
      exact norm_add_le _ _
    calc ‖conformalPerturbChristoffel n β f gradf p₁.1 p₁.2 -
            conformalPerturbChristoffel n β f gradf p₂.1 p₂.2‖
        ≤ (((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2 + 3 * M_κ * R * V₀) +
            ((3 / (2 * c_f)) * (L_g + M_g ^ 2 / c_f) * V₀ ^ 2 + (3 * M_g * V₀ / c_f))) *
            max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ := by linarith
      _ ≤ K_val * max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ :=
          mul_le_mul_of_nonneg_right hK2 (le_trans (norm_nonneg _) (le_max_left _ _))
  exact max_le hfst hsnd

/-- **CROWN JEWEL 2A — Picard–Lindelöf Local Geodesic Flow for Non-Radial `g₁ = (1 + f) · g₀`:**
Constructs a genuine local geodesic flow `Φ : (V × V) → ℝ → (V × V)` on `closedBall p₀ r × [-ε, ε]`
solving `γ'' + Γ₁(γ, γ') = 0` that is Lipschitz continuous in the initial data `(x, v)`. -/
theorem exists_nonradial_conformal_geodesic_flow {n : ℝ → ℝ} {β : V → ℝ}
    {f : V → ℝ} {gradf : V → V} {R V₀ c_f M_κ L_κ M_g L_g : ℝ}
    {p₀ : V × V} {a r : ℝ≥0} {ε : ℝ}
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀) (hcf : 0 < c_f) (hMκ : 0 ≤ M_κ) (hLκ : 0 ≤ L_κ)
    (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g) (hε : 0 ≤ ε)
    (hU_ball : ∀ p ∈ Metric.closedBall p₀ a, ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ V₀)
    (hκ_bd : ∀ p ∈ Metric.closedBall p₀ a, |β p.1 / n ‖p.1‖ ^ 2| ≤ M_κ)
    (hκ_lip : ∀ p₁ ∈ Metric.closedBall p₀ a, ∀ p₂ ∈ Metric.closedBall p₀ a,
      |β p₁.1 / n ‖p₁.1‖ ^ 2 - β p₂.1 / n ‖p₂.1‖ ^ 2| ≤ L_κ * ‖p₁.1 - p₂.1‖)
    (hf_lo : ∀ p ∈ Metric.closedBall p₀ a, c_f ≤ 1 + f p.1)
    (hf_lip : ∀ p₁ ∈ Metric.closedBall p₀ a, ∀ p₂ ∈ Metric.closedBall p₀ a,
      |f p₁.1 - f p₂.1| ≤ M_g * ‖p₁.1 - p₂.1‖)
    (hg_bd : ∀ p ∈ Metric.closedBall p₀ a, ‖gradf p.1‖ ≤ M_g)
    (hg_lip : ∀ p₁ ∈ Metric.closedBall p₀ a, ∀ p₂ ∈ Metric.closedBall p₀ a,
      ‖gradf p₁.1 - gradf p₂.1‖ ≤ L_g * ‖p₁.1 - p₂.1‖)
    (htime : max V₀ ((3 / 2) * M_κ * R * V₀ ^ 2 + (3 / (2 * c_f)) * M_g * V₀ ^ 2) * ε ≤
      (a : ℝ) - r) :
    ∃ (Φ : (V × V) → ℝ → (V × V)),
      (∀ p ∈ Metric.closedBall p₀ r,
        Φ p 0 = p ∧
        ∀ t ∈ Icc (-ε) ε,
          HasDerivWithinAt (fun s => (Φ p s).1) (Φ p t).2 (Icc (-ε) ε) t ∧
          HasDerivWithinAt (fun s => (Φ p s).2)
            (-conformalPerturbChristoffel n β f gradf (Φ p t).1 (Φ p t).2) (Icc (-ε) ε) t) ∧
      ∃ L' : ℝ≥0, ∀ t ∈ Icc (-ε) ε,
        LipschitzOnWith L' (fun p => Φ p t) (Metric.closedBall p₀ r) := by
  let L_val : ℝ := max V₀ ((3 / 2) * M_κ * R * V₀ ^ 2 + (3 / (2 * c_f)) * M_g * V₀ ^ 2)
  have hL_nn : 0 ≤ L_val := le_trans hV₀ (le_max_left _ _)
  let L_nn : ℝ≥0 := ⟨L_val, hL_nn⟩
  have hlip := conformalGeodesicVF_lipschitzOnWith hR hV₀ hcf hMκ hLκ hMg hLg
    hU_ball hκ_bd hκ_lip hf_lo hf_lip hg_bd hg_lip
  have hpl : IsPicardLindelof (fun _ => conformalGeodesicVF n β f gradf)
      (tmin := -ε) (tmax := ε) ⟨0, ⟨neg_nonpos.2 hε, hε⟩⟩ p₀ a r L_nn _ :=
    IsPicardLindelof.of_time_independent
      (fun p hp => conformalGeodesicVF_norm_le hR hV₀ hcf
        (hU_ball p hp).1 (hU_ball p hp).2 (hκ_bd p hp) (hf_lo p hp) (hg_bd p hp))
      hlip
      (by
        simp only [L_nn, sub_zero, zero_sub, neg_neg, max_self]
        exact htime)
  obtain ⟨Φ, hΦ_sol, L', hΦ_lip⟩ :=
    hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨Φ, fun p hp => ⟨(hΦ_sol p hp).1, fun t ht => ?_⟩, L', hΦ_lip⟩
  have hd := (hΦ_sol p hp).2 t ht
  exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt t hd,
    (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt t hd⟩

omit [CompleteSpace V] in
/-- **CROWN JEWEL 2B — Global-in-Ball Uniqueness of Non-Radial Conformal Geodesics on `[0, 1]`:**
Any two `C²` geodesics of `g₁ = (1 + f) · g₀` staying in `U ⊆ closedBall 0 R × closedBall 0 V₀`
with the same initial position and velocity `(γ₁ 0, γ₁' 0) = (γ₂ 0, γ₂' 0)` coincide identically
on `[0, 1]`. -/
theorem nonradial_conformal_geodesic_ode_unique {n : ℝ → ℝ} {β : V → ℝ}
    {f : V → ℝ} {gradf : V → V} {R V₀ c_f M_κ L_κ M_g L_g : ℝ} {U : Set (V × V)}
    {γ₁ γ₁' γ₂ γ₂' : ℝ → V}
    (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀) (hcf : 0 < c_f) (hMκ : 0 ≤ M_κ) (hLκ : 0 ≤ L_κ)
    (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hU_ball : ∀ p ∈ U, ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ V₀)
    (hκ_bd : ∀ p ∈ U, |β p.1 / n ‖p.1‖ ^ 2| ≤ M_κ)
    (hκ_lip : ∀ p₁ ∈ U, ∀ p₂ ∈ U,
      |β p₁.1 / n ‖p₁.1‖ ^ 2 - β p₂.1 / n ‖p₂.1‖ ^ 2| ≤ L_κ * ‖p₁.1 - p₂.1‖)
    (hf_lo : ∀ p ∈ U, c_f ≤ 1 + f p.1)
    (hf_lip : ∀ p₁ ∈ U, ∀ p₂ ∈ U, |f p₁.1 - f p₂.1| ≤ M_g * ‖p₁.1 - p₂.1‖)
    (hg_bd : ∀ p ∈ U, ‖gradf p.1‖ ≤ M_g)
    (hg_lip : ∀ p₁ ∈ U, ∀ p₂ ∈ U, ‖gradf p₁.1 - gradf p₂.1‖ ≤ L_g * ‖p₁.1 - p₂.1‖)
    (hγ₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, (γ₁ t, γ₁' t) ∈ U)
    (hγ₂_mem : ∀ t ∈ Icc (0 : ℝ) 1, (γ₂ t, γ₂' t) ∈ U)
    (hγ₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁ (γ₁' t) (Icc 0 1) t)
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ₁' (-conformalPerturbChristoffel n β f gradf (γ₁ t) (γ₁' t)) (Icc 0 1) t)
    (hγ₂_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₂ (γ₂' t) (Icc 0 1) t)
    (hγ₂'_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ₂' (-conformalPerturbChristoffel n β f gradf (γ₂ t) (γ₂' t)) (Icc 0 1) t)
    (hinit : γ₁ 0 = γ₂ 0 ∧ γ₁' 0 = γ₂' 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t ∧ γ₁' t = γ₂' t := by
  have hlip := conformalGeodesicVF_lipschitzOnWith hR hV₀ hcf hMκ hLκ hMg hLg
    hU_ball hκ_bd hκ_lip hf_lo hf_lip hg_bd hg_lip
  have huniq := ODE_solution_unique_of_mem_Icc_right (a := (0 : ℝ)) (b := 1)
    (v := fun _ => conformalGeodesicVF n β f gradf) (s := fun _ => U)
    (f := fun t => (γ₁ t, γ₁' t)) (g := fun t => (γ₂ t, γ₂' t))
    (fun _ _ => hlip)
    (ContinuousOn.prodMk (fun t ht => (hγ₁_d t ht).continuousWithinAt)
      (fun t ht => (hγ₁'_d t ht).continuousWithinAt))
    (fun t ht => by
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t :=
        mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, ht.2, fun x hx => ⟨ht.1.trans hx.2, hx.1.le⟩⟩
      exact ((hγ₁_d t (Ico_subset_Icc_self ht)).prodMk
        (hγ₁'_d t (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin hnhds)
    (fun t ht => hγ₁_mem t (Ico_subset_Icc_self ht))
    (ContinuousOn.prodMk (fun t ht => (hγ₂_d t ht).continuousWithinAt)
      (fun t ht => (hγ₂'_d t ht).continuousWithinAt))
    (fun t ht => by
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t :=
        mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, ht.2, fun x hx => ⟨ht.1.trans hx.2, hx.1.le⟩⟩
      exact ((hγ₂_d t (Ico_subset_Icc_self ht)).prodMk
        (hγ₂'_d t (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin hnhds)
    (fun t ht => hγ₂_mem t (Ico_subset_Icc_self ht))
    (Prod.ext hinit.1 hinit.2)
  intro t ht
  have heq := huniq ht
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

omit [CompleteSpace V] in
/-- **CROWN JEWEL 2C — Exact Conservation of `g₁`-Speed Along Every Non-Radial Conformal
Geodesic (Invariance of the Unit Sphere Bundle `S(B_R, g₁)`):**
Along any solution of `γ₁'' + Γ₁(γ₁, γ₁') = 0`, the squared `g₁`-speed
`(1 + f(γ₁ t)) n(‖γ₁ t‖)² ‖γ₁' t‖²` is identically constant on `[0, 1]`. -/
theorem nonradial_conformal_geodesic_speed_const {n : ℝ → ℝ} {β : V → ℝ}
    {f : V → ℝ} {gradf : V → V} {γ₁ γ₁' γ₁'' : ℝ → V}
    (hn_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < n ‖γ₁ t‖)
    (hf_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + f (γ₁ t))
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₁' (γ₁'' t) (Icc 0 1) t)
    (hn2_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => n ‖γ₁ s‖ ^ 2)
        (β (γ₁ t) * inner ℝ (γ₁ t) (γ₁' t)) (Icc 0 1) t)
    (hf_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => f (γ₁ s)) (inner ℝ (gradf (γ₁ t)) (γ₁' t)) (Icc 0 1) t)
    (hode : ∀ t ∈ Icc (0 : ℝ) 1,
      γ₁'' t + conformalPerturbChristoffel n β f gradf (γ₁ t) (γ₁' t) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (1 + f (γ₁ t)) * n ‖γ₁ t‖ ^ 2 * ‖γ₁' t‖ ^ 2 =
        (1 + f (γ₁ 0)) * n ‖γ₁ 0‖ ^ 2 * ‖γ₁' 0‖ ^ 2 := by
  have hderiv0 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (1 + f (γ₁ s)) * n ‖γ₁ s‖ ^ 2 * ‖γ₁' s‖ ^ 2) 0 (Icc 0 1) t := by
    intro t ht
    have h1f_d : HasDerivWithinAt (fun s => 1 + f (γ₁ s))
        (inner ℝ (gradf (γ₁ t)) (γ₁' t)) (Icc 0 1) t := (hf_d t ht).const_add 1
    have hlam_d := h1f_d.mul (hn2_d t ht)
    have hv2_d : HasDerivWithinAt (fun s => ‖γ₁' s‖ ^ 2) (2 * inner ℝ (γ₁' t) (γ₁'' t))
        (Icc 0 1) t := by
      have h := (hγ₁'_d t ht).inner ℝ (hγ₁'_d t ht)
      have heq : (fun s => inner ℝ (γ₁' s) (γ₁' s)) = (fun s => ‖γ₁' s‖ ^ 2) :=
        funext fun s => real_inner_self_eq_norm_sq _
      rw [heq] at h
      convert h using 1
      rw [real_inner_comm (γ₁' t) (γ₁'' t)]; ring
    have hprod := hlam_d.mul hv2_d
    have hinner_ode : inner ℝ (γ₁' t) (γ₁'' t) =
        -(β (γ₁ t) / n ‖γ₁ t‖ ^ 2 * (inner ℝ (γ₁ t) (γ₁' t) * ‖γ₁' t‖ ^ 2 / 2) +
          inner ℝ (gradf (γ₁ t)) (γ₁' t) * ‖γ₁' t‖ ^ 2 / (2 * (1 + f (γ₁ t)))) := by
      have hγ''_eq : γ₁'' t = -conformalPerturbChristoffel n β f gradf (γ₁ t) (γ₁' t) :=
        eq_neg_of_add_eq_zero_left (hode t ht)
      rw [hγ''_eq, inner_neg_right, conformalPerturbChristoffel, inner_add_right,
        radialConformalChristoffel, conformalChristoffelDiff,
        inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm (γ₁' t) (γ₁ t),
        real_inner_comm (γ₁' t) (gradf (γ₁ t))]
      field_simp [(hf_pos t ht).ne']; ring
    have hzero :
        (inner ℝ (gradf (γ₁ t)) (γ₁' t) * n ‖γ₁ t‖ ^ 2 +
          (1 + f (γ₁ t)) * (β (γ₁ t) * inner ℝ (γ₁ t) (γ₁' t))) * ‖γ₁' t‖ ^ 2 +
        (1 + f (γ₁ t)) * n ‖γ₁ t‖ ^ 2 * (2 * inner ℝ (γ₁' t) (γ₁'' t)) = 0 := by
      rw [hinner_ode]
      field_simp [(hn_pos t ht).ne', (hf_pos t ht).ne']
      ring
    convert hprod using 1
    simp only [Pi.mul_apply]; exact hzero.symm
  intro t ht
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hderiv0 s hs).differentiableWithinAt)
    (fun s hs => by
      have := (hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
      simp [this])
    ht ⟨le_rfl, zero_le_one⟩

/-! ## Section 4: Hamiltonian Geodesic Flow, Legendre Equivalence & 3D Liouville Divergence -/

omit [CompleteSpace V] in
/-- Conformal geodesic Hamiltonian `H₁(x, p) = ‖p‖² / (2 λ(x))` on cotangent phase space
`T^* B_R ≅ V × V`, where `λ(x) = (1 + f(x)) n(‖x‖)² > 0`. -/
noncomputable def conformalHamiltonian (lam : V → ℝ) (q : V × V) : ℝ :=
  (1 / (2 * lam q.1)) * ‖q.2‖ ^ 2

omit [CompleteSpace V] in
/-- Hamiltonian vector field `X_{H₁}(x, p) = (∂_p H₁, -∂_x H₁) = (p / λ(x), (‖p‖²/(2λ(x)²)) ∇λ(x))`
on `T^* B_R ≅ V × V`. -/
noncomputable def conformalHamiltonianVF (lam : V → ℝ) (gradLam : V → V) (q : V × V) : V × V :=
  ((1 / lam q.1) • q.2, (‖q.2‖ ^ 2 / (2 * lam q.1 ^ 2)) • gradLam q.1)

omit [CompleteSpace V] in
/-- **CROWN JEWEL 3A — Exact Legendre Equivalence Between Conformal Geodesic ODE & Hamilton's
Equations:**
Under the Legendre transform `p(t) = λ(γ t) • γ'(t)`, a `C²` curve `(γ, γ', γ'')` solves the
conformal geodesic ODE `γ'' + (⟨∇λ, γ'⟩ / λ) γ' - (‖γ'‖² / (2 λ)) ∇λ = 0` **if and only if**
`(γ, p)` is an integral curve of `conformalHamiltonianVF lam gradLam`. -/
theorem conformal_geodesic_iff_hamilton {lam : V → ℝ} {gradLam : V → V}
    {γ γ' γ'' : ℝ → V}
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < lam (γ t))
    (hγ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hγ'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ' (γ'' t) (Icc 0 1) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => lam (γ s)) (inner ℝ (gradLam (γ t)) (γ' t)) (Icc 0 1) t) :
    let p : ℝ → V := fun t => lam (γ t) • γ' t
    (∀ t ∈ Icc (0 : ℝ) 1,
      γ'' t + ((inner ℝ (gradLam (γ t)) (γ' t) / lam (γ t)) • γ' t -
        (‖γ' t‖ ^ 2 / (2 * lam (γ t))) • gradLam (γ t)) = 0) ↔
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF lam gradLam (γ t, p t)) (Icc 0 1) t) := by
  intro p
  have hp_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt p (inner ℝ (gradLam (γ t)) (γ' t) • γ' t + lam (γ t) • γ'' t)
        (Icc 0 1) t := fun t ht => by
    convert (hlam_d t ht).smul (hγ'_d t ht) using 1
    abel
  have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1, (1 / lam (γ t)) • p t = γ' t := fun t ht => by
    dsimp only [p]
    rw [smul_smul, one_div_mul_cancel (hlam_pos t ht).ne', one_smul]
  have hp_norm : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖p t‖ ^ 2 / (2 * lam (γ t) ^ 2) = ‖γ' t‖ ^ 2 / 2 := fun t ht => by
    dsimp only [p]
    rw [norm_smul, Real.norm_of_nonneg (hlam_pos t ht).le, mul_pow]
    field_simp [(hlam_pos t ht).ne']
  constructor
  · intro hode t ht
    rw [conformalHamiltonianVF, hv_eq t ht, hp_norm t ht]
    refine (hγ_d t ht).prodMk ?_
    have hdp := hp_d t ht
    convert hdp using 1
    have h0 := hode t ht
    have hmul : lam (γ t) • (γ'' t +
        ((inner ℝ (gradLam (γ t)) (γ' t) / lam (γ t)) • γ' t -
          (‖γ' t‖ ^ 2 / (2 * lam (γ t))) • gradLam (γ t))) = 0 := by rw [h0, smul_zero]
    rw [smul_add, smul_sub, smul_smul, smul_smul,
      mul_div_cancel₀ _ (hlam_pos t ht).ne',
      show lam (γ t) * (‖γ' t‖ ^ 2 / (2 * lam (γ t))) = ‖γ' t‖ ^ 2 / 2 by
        field_simp [(hlam_pos t ht).ne']] at hmul
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using hmul)).symm
  · intro hham t ht
    have hdp_ham : HasDerivWithinAt p ((‖γ' t‖ ^ 2 / 2) • gradLam (γ t)) (Icc 0 1) t := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt t (hham t ht)
      convert h using 1
      · rfl
      · change (‖γ' t‖ ^ 2 / 2) • gradLam (γ t) = (conformalHamiltonianVF lam gradLam (γ t, p t)).2
        simp only [conformalHamiltonianVF, hp_norm t ht]
    have heq : inner ℝ (gradLam (γ t)) (γ' t) • γ' t + lam (γ t) • γ'' t =
        (‖γ' t‖ ^ 2 / 2) • gradLam (γ t) := by
      rw [← (hp_d t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
        hdp_ham.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    have hscale := congrArg (fun v : V => (lam (γ t))⁻¹ • v) heq
    simp only [smul_add, smul_smul] at hscale
    rw [inv_mul_cancel₀ (hlam_pos t ht).ne', one_smul] at hscale
    have h1 : (lam (γ t))⁻¹ * inner ℝ (gradLam (γ t)) (γ' t) =
        inner ℝ (gradLam (γ t)) (γ' t) / lam (γ t) := by ring
    have h2 : (lam (γ t))⁻¹ * (‖γ' t‖ ^ 2 / 2) = ‖γ' t‖ ^ 2 / (2 * lam (γ t)) := by ring
    rw [h1, h2] at hscale
    calc γ'' t + ((inner ℝ (gradLam (γ t)) (γ' t) / lam (γ t)) • γ' t -
            (‖γ' t‖ ^ 2 / (2 * lam (γ t))) • gradLam (γ t))
        = ((inner ℝ (gradLam (γ t)) (γ' t) / lam (γ t)) • γ' t + γ'' t) -
            (‖γ' t‖ ^ 2 / (2 * lam (γ t))) • gradLam (γ t) := by abel
      _ = 0 := sub_eq_zero.2 hscale

omit [CompleteSpace V] in
/-- **CROWN JEWEL 3B — Exact Hamiltonian Energy Conservation:**
Along every trajectory `(γ, p)` of `conformalHamiltonianVF lam gradLam`, the Hamiltonian
`H₁(γ t, p t) = ‖p t‖² / (2 λ(γ t))` is identically constant on `[0, 1]`. -/
theorem conformal_hamiltonian_const {lam : V → ℝ} {gradLam : V → V} {γ p : ℝ → V}
    (hlam_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < lam (γ t))
    (hham : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (γ s, p s))
        (conformalHamiltonianVF lam gradLam (γ t, p t)) (Icc 0 1) t)
    (hlam_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => lam (γ s))
        (inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) (Icc 0 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      conformalHamiltonian lam (γ t, p t) = conformalHamiltonian lam (γ 0, p 0) := by
  have hderiv0 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => conformalHamiltonian lam (γ s, p s)) 0 (Icc 0 1) t := by
    intro t ht
    have hp_d : HasDerivWithinAt p
        ((‖p t‖ ^ 2 / (2 * lam (γ t) ^ 2)) • gradLam (γ t)) (Icc 0 1) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivWithinAt t (hham t ht)
    have hp2_d : HasDerivWithinAt (fun s => ‖p s‖ ^ 2)
        (2 * inner ℝ (p t) ((‖p t‖ ^ 2 / (2 * lam (γ t) ^ 2)) • gradLam (γ t))) (Icc 0 1) t := by
      have h := hp_d.inner ℝ hp_d
      have heq : (fun s => inner ℝ (p s) (p s)) = (fun s => ‖p s‖ ^ 2) :=
        funext fun s => real_inner_self_eq_norm_sq _
      rw [heq] at h
      convert h using 1
      rw [real_inner_comm (p t)]; ring
    have hinv_d : HasDerivWithinAt (fun s => 1 / (2 * lam (γ s)))
        (-(2 * inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) / (2 * lam (γ t)) ^ 2)
        (Icc 0 1) t := by
      have h := (hasDerivWithinAt_const t (Icc 0 1) (1 : ℝ)).div
        ((hlam_d t ht).const_mul 2) (by linarith [hlam_pos t ht])
      convert h using 1; ring
    have hprod := hinv_d.mul hp2_d
    have hzero :
        (-(2 * inner ℝ (gradLam (γ t)) ((1 / lam (γ t)) • p t)) / (2 * lam (γ t)) ^ 2) *
          ‖p t‖ ^ 2 +
        (1 / (2 * lam (γ t))) *
          (2 * inner ℝ (p t) ((‖p t‖ ^ 2 / (2 * lam (γ t) ^ 2)) • gradLam (γ t))) = 0 := by
      rw [inner_smul_right, inner_smul_right, real_inner_comm (p t) (gradLam (γ t))]
      field_simp [(hlam_pos t ht).ne']
      ring
    rwa [hzero] at hprod
  intro t ht
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hderiv0 s hs).differentiableWithinAt)
    (fun s hs => by
      have := (hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
      simp [this])
    ht ⟨le_rfl, zero_le_one⟩

/-- **CROWN JEWEL 3C — Exact 6D Liouville Divergence-Free Theorem (`div_{(x, p)} X_{H₁} = 0`):**
For EVERY `C¹` positive conformal factor `lam > 0` on `ℝ³` (with zero `C²` hypothesis required!),
the 6D phase-space divergence of `conformalHamiltonianVF lam gradLam` vanishes coordinatewise and
identically on `T^* ℝ³ ≅ ℝ³ × ℝ³`. -/
theorem conformal_hamiltonianVF_div_eq_zero_3D
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradLam : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x p : EuclideanSpace ℝ (Fin 3)}
    (hlam_pos : 0 < lam x)
    (hlam_d : HasFDerivAt lam (innerSL ℝ (gradLam x)) x) :
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
    let X := conformalHamiltonianVF lam gradLam
    (∀ i : Fin 3,
      deriv (fun s : ℝ => (X (x + s • e i, p)).1 i) 0 +
      deriv (fun s : ℝ => (X (x, p + s • e i)).2 i) 0 = 0) ∧
    (∑ i : Fin 3, deriv (fun s : ℝ => (X (x + s • e i, p)).1 i) 0 +
     ∑ i : Fin 3, deriv (fun s : ℝ => (X (x, p + s • e i)).2 i) 0 = 0) := by
  intro e X
  have he_inner : ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), inner ℝ v (e i) = v i := by
    intro v i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e, dotProduct]
  have hcoord : ∀ i : Fin 3,
      deriv (fun s : ℝ => (X (x + s • e i, p)).1 i) 0 +
      deriv (fun s : ℝ => (X (x, p + s • e i)).2 i) 0 = 0 := by
    intro i
    have hline_x : HasDerivAt (fun s : ℝ => x + s • e i) (e i) 0 := by
      convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const (e i)) using 1
      simp
    have hlam_s : HasDerivAt (fun s : ℝ => lam (x + s • e i)) (gradLam x i) 0 := by
      have hd0 : HasFDerivAt lam (innerSL ℝ (gradLam x)) (x + (0 : ℝ) • e i) := by
        simpa only [zero_smul, add_zero] using hlam_d
      have h := hd0.comp_hasDerivAt (0 : ℝ) hline_x
      rw [innerSL_apply_apply, he_inner] at h
      exact h
    have hX1 : HasDerivAt (fun s : ℝ => (X (x + s • e i, p)).1 i)
        (-(gradLam x i * p i) / lam x ^ 2) 0 := by
      have heq : (fun s : ℝ => (X (x + s • e i, p)).1 i) =
          (fun s : ℝ => p i / lam (x + s • e i)) := funext fun s => by
        simp [X, conformalHamiltonianVF]; ring
      rw [heq]
      have hd := (hasDerivAt_const (0 : ℝ) (p i)).div hlam_s (by simpa using hlam_pos.ne')
      convert hd using 1
      simp only [zero_smul, add_zero]
      ring
    have hline_p : HasDerivAt (fun s : ℝ => p + s • e i) (e i) 0 := by
      convert (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id' (0 : ℝ)).smul_const (e i)) using 1
      simp
    have hp2_s : HasDerivAt (fun s : ℝ => ‖p + s • e i‖ ^ 2) (2 * p i) 0 := by
      have hd0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ‖q‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ p) (p + (0 : ℝ) • e i) := by
        simpa only [zero_smul, add_zero] using hasFDerivAt_norm_sq_real p
      have h := hd0.comp_hasDerivAt (0 : ℝ) hline_p
      rw [smul_apply, smul_eq_mul, innerSL_apply_apply, he_inner] at h
      exact h
    have hX2 : HasDerivAt (fun s : ℝ => (X (x, p + s • e i)).2 i)
        (gradLam x i * p i / lam x ^ 2) 0 := by
      have heq : (fun s : ℝ => (X (x, p + s • e i)).2 i) =
          (fun s : ℝ => (‖p + s • e i‖ ^ 2 / (2 * lam x ^ 2)) * gradLam x i) := funext fun s => by
        simp [X, conformalHamiltonianVF]
      rw [heq]
      have hd := (hp2_s.div_const (2 * lam x ^ 2)).mul_const (gradLam x i)
      convert hd using 1
      field_simp [hlam_pos.ne']
    rw [hX1.deriv, hX2.deriv]
    ring
  refine ⟨hcoord, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => hcoord i

/-! ## Section 5: Concrete Strongly Curved 3D Witness (`quadIndex c₀ c₁` & `quadIndex 1 10`) -/

omit [CompleteSpace V] in
/-- Smooth Fréchet derivative of `p ↦ (quadIndex c₀ c₁ ‖p‖)²` on ALL of `V` (including `z = 0`),
with `β(z) = 4 c₁ (c₀ + c₁ ‖z‖²)`. -/
theorem quadIndex_sq_hasFDerivAt (c₀ c₁ : ℝ) (z : V) :
    HasFDerivAt (fun p : V => quadIndex c₀ c₁ ‖p‖ ^ 2)
      ((4 * c₁ * quadIndex c₀ c₁ ‖z‖) • innerSL ℝ z) z := by
  have hn : HasFDerivAt (fun p : V => quadIndex c₀ c₁ ‖p‖)
      ((2 * c₁) • innerSL ℝ z) z := by
    have h := (hasFDerivAt_const c₀ z).add ((hasFDerivAt_norm_sq_real z).const_mul c₁)
    have hfun : ((fun _ : V => c₀) + fun p : V => c₁ * ‖p‖ ^ 2) =
        (fun p : V => quadIndex c₀ c₁ ‖p‖) := funext fun _ => rfl
    rw [hfun] at h
    convert h using 1
    ext d
    simp only [smul_apply, zero_add, smul_eq_mul, innerSL_apply_apply]
    ring
  have hsq := hn.pow 2
  convert hsq using 1
  ext d
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

omit [CompleteSpace V] in
/-- Exact closed-form global Lipschitz bound `L_Γ` for `quadIndex c₀ c₁` on the ENTIRE closed ball
`closedBall 0 R × closedBall 0 V₀` (zero origin excision needed!). -/
theorem quadIndex_radialConformalChristoffel_lipschitz {c₀ c₁ R V₀ : ℝ} {z₁ z₂ v₁ v₂ : V}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hR : 0 ≤ R) (hV₀ : 0 ≤ V₀)
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) (hv₁ : ‖v₁‖ ≤ V₀) (hv₂ : ‖v₂‖ ≤ V₀) :
    let β : V → ℝ := fun z => 4 * c₁ * quadIndex c₀ c₁ ‖z‖
    let M_κ : ℝ := 4 * c₁ / c₀
    let L_κ : ℝ := 8 * c₁ ^ 2 * R / c₀ ^ 2
    ‖radialConformalChristoffel (quadIndex c₀ c₁) β z₁ v₁ -
      radialConformalChristoffel (quadIndex c₀ c₁) β z₂ v₂‖ ≤
      ((3 / 2) * L_κ * R * V₀ ^ 2 + (3 / 2) * M_κ * V₀ ^ 2 + 3 * M_κ * R * V₀) *
        max ‖z₁ - z₂‖ ‖v₁ - v₂‖ := by
  intro β M_κ L_κ
  have hq_ge : ∀ z : V, c₀ ≤ quadIndex c₀ c₁ ‖z‖ := fun z => by
    dsimp only [quadIndex]; nlinarith [sq_nonneg ‖z‖]
  have hq_pos : ∀ z : V, 0 < quadIndex c₀ c₁ ‖z‖ := fun z => hc₀.trans_le (hq_ge z)
  have hκ_eq : ∀ z : V, β z / quadIndex c₀ c₁ ‖z‖ ^ 2 = 4 * c₁ / quadIndex c₀ c₁ ‖z‖ := fun z => by
    dsimp only [β]; field_simp [(hq_pos z).ne']
  have hκ₂ : |β z₂ / quadIndex c₀ c₁ ‖z₂‖ ^ 2| ≤ M_κ := by
    rw [hκ_eq, abs_of_nonneg (div_nonneg (by positivity) (hq_pos z₂).le)]
    exact div_le_div_of_nonneg_left (by positivity) hc₀ (hq_ge z₂)
  have hκ_lip : |β z₁ / quadIndex c₀ c₁ ‖z₁‖ ^ 2 - β z₂ / quadIndex c₀ c₁ ‖z₂‖ ^ 2| ≤
      L_κ * ‖z₁ - z₂‖ := by
    rw [hκ_eq, hκ_eq]
    have hdiff : 4 * c₁ / quadIndex c₀ c₁ ‖z₁‖ - 4 * c₁ / quadIndex c₀ c₁ ‖z₂‖ =
        -(4 * c₁ ^ 2 * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2)) /
          (quadIndex c₀ c₁ ‖z₁‖ * quadIndex c₀ c₁ ‖z₂‖) := by
      dsimp only [quadIndex]
      field_simp [(hq_pos z₁).ne', (hq_pos z₂).ne']
      ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos (hq_pos z₁) (hq_pos z₂)),
      abs_mul, abs_of_nonneg (by positivity)]
    have hsq_diff : |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2| ≤ 2 * R * ‖z₁ - z₂‖ := by
      have hf : ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ - ‖z₂‖) * (‖z₁‖ + ‖z₂‖) := by ring
      rw [hf, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc |‖z₁‖ - ‖z₂‖| * (‖z₁‖ + ‖z₂‖) ≤ ‖z₁ - z₂‖ * (2 * R) :=
            mul_le_mul (abs_norm_sub_norm_le z₁ z₂) (by linarith)
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = 2 * R * ‖z₁ - z₂‖ := by ring
    have hden : c₀ ^ 2 ≤ quadIndex c₀ c₁ ‖z₁‖ * quadIndex c₀ c₁ ‖z₂‖ := by
      nlinarith [hq_ge z₁, hq_ge z₂]
    calc 4 * c₁ ^ 2 * |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2| / (quadIndex c₀ c₁ ‖z₁‖ * quadIndex c₀ c₁ ‖z₂‖)
        ≤ (4 * c₁ ^ 2 * (2 * R * ‖z₁ - z₂‖)) / c₀ ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_diff (by positivity))
            (sq_pos_of_pos hc₀) hden
      _ = L_κ * ‖z₁ - z₂‖ := by dsimp only [L_κ]; ring
  exact radialConformalChristoffel_lipschitz hR hV₀ (by positivity) (by positivity)
    hz₁ hz₂ hv₁ hv₂ hκ₂ hκ_lip

/-- **Conformal Shooting & Pseudolinearization on `quadIndex 1 10` (`n(r) = 1 + 10 r²` on
`B_1 ⊂ ℝ³`), for Given Geodesics.**
Supplies the background data `Dg₀`, `Γ₀` and `L_Γ` for `quadIndex 1 10`. Let `g₁ = (1 + f) · g₀`
have equal boundary distances `d_{g₁} = d_{g₀}` on `S²_1 × S²_1`. Let `c₀` and `c₁` be minimizing
curves of `g₀` and `g₁` with the same end points that solve the geodesic equations (`hmin₀`,
`hmin₁`, `hode₀`, `hode₁`), have velocities at most `V₀`, and have equal tangential initial velocity
(`htan`). Then `c₁` is `C¹`-close to `c₀` with an explicit constant, and `|I₀(f)(γ₀)|` has the
quadratic bound below.

This proves the closeness that `hcurve_stab` in `#1504` asks for. It does not prove that such a `c₁`
exists, which `hcurve_stab` also asks for. -/
theorem quadIndex_discharged_conformal_shooting_and_pseudolinearization_3D
    {c_f M_f M_g V₀ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x y : EuclideanSpace ℝ (Fin 3)}
    {c₀ c₁ : AdmissibleRadialCurve 1 x y} {γ₀'' γ₁'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hcf : 0 < c_f) (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_g) (hV₀ : 0 ≤ V₀)
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hf_c : ContinuousOn f (Metric.closedBall 0 1))
    (hf_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, c_f ≤ 1 + f z)
    (hf_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, |f z| ≤ M_f)
    (hf_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      HasFDerivWithinAt f (innerSL ℝ (gradf z)) (Metric.closedBall 0 1) z)
    (hgrad_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖gradf z‖ ≤ M_g)
    (hdist : ∀ a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        riemBdryDist (conformalPerturbMetric (quadIndex 1 10) f) 1 a b =
          radialBdryDist (quadIndex 1 10) 1 a b)
    (hmin₀ : radialLen (quadIndex 1 10) c₀.γ c₀.γ' = radialBdryDist (quadIndex 1 10) 1 x y)
    (hmin₁ : riemLen (conformalPerturbMetric (quadIndex 1 10) f) c₁.γ c₁.γ' =
      riemBdryDist (conformalPerturbMetric (quadIndex 1 10) f) 1 x y)
    (hγ₀'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c₀.γ' (γ₀'' t) (Icc 0 1) t)
    (hγ₀''_c : ContinuousOn γ₀'' (Icc 0 1))
    (hγ₁'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c₁.γ' (γ₁'' t) (Icc 0 1) t)
    (hγ₁''_c : ContinuousOn γ₁'' (Icc 0 1))
    (hγ₀'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖c₀.γ' t‖ ≤ V₀)
    (hγ₁'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖c₁.γ' t‖ ≤ V₀)
    (hode₀ : ∀ t ∈ Icc (0 : ℝ) 1,
      γ₀'' t + radialConformalChristoffel (quadIndex 1 10)
        (fun z => 4 * 10 * quadIndex 1 10 ‖z‖) (c₀.γ t) (c₀.γ' t) = 0)
    (hode₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      γ₁'' t + conformalPerturbChristoffel (quadIndex 1 10)
        (fun z => 4 * 10 * quadIndex 1 10 ‖z‖) f gradf (c₁.γ t) (c₁.γ' t) = 0)
    (htan : ∀ u : EuclideanSpace ℝ (Fin 3), inner ℝ u x = 0 →
      conformalPerturbMetric (quadIndex 1 10) f x (c₁.γ' 0) u =
        conformalMetric (quadIndex 1 10) x (c₀.γ' 0) u) :
    let L_Γ : ℝ := (3 / 2) * (8 * 10 ^ 2 * 1 / 1 ^ 2) * 1 * V₀ ^ 2 +
      (3 / 2) * (4 * 10 / 1) * V₀ ^ 2 + 3 * (4 * 10 / 1) * 1 * V₀
    let K : ℝ := max 1 L_Γ
    let δ_shoot : ℝ := ((Real.exp K - 1) / K) * (3 / (2 * c_f) * V₀ ^ 2) * M_g
    (∀ t ∈ Icc (0 : ℝ) 1,
      ‖c₁.γ t - c₀.γ t‖ ≤ δ_shoot ∧ ‖c₁.γ' t - c₀.γ' t‖ ≤ δ_shoot) ∧
    |geodesicXRayIntegral (quadIndex 1 10) f c₀.γ c₀.γ'| ≤
      M_f ^ 2 * radialLen (quadIndex 1 10) c₁.γ c₁.γ' +
        (11 * V₀ * M_g + (20 * V₀ + 11) * M_f) * δ_shoot := by
  intro L_Γ K δ_shoot
  let n := quadIndex 1 10
  let β : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => 4 * 10 * n ‖z‖
  let Dg₀ := radialConformalDg β
  let Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z a b => (1 + f z) • Dg₀ z a b + (n ‖z‖ ^ 2 * inner ℝ a b) • innerSL ℝ (gradf z)
  have hn_c : ContinuousOn n (Icc 0 1) := by unfold n quadIndex; fun_prop
  have hn_pos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < n r := fun r _ => by dsimp only [n, quadIndex]; positivity
  have hn_hi : ∀ r ∈ Icc (0 : ℝ) 1, n r ≤ 11 := fun r hr => by
    dsimp only [n, quadIndex]; nlinarith [hr.1, hr.2]
  have hn_lip : ∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1, |n r₁ - n r₂| ≤ 20 * |r₁ - r₂| := by
    intro r₁ hr₁ r₂ hr₂
    have heq : n r₁ - n r₂ = 10 * (r₁ - r₂) * (r₁ + r₂) := by dsimp only [n, quadIndex]; ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (add_nonneg hr₁.1 hr₂.1)]
    nlinarith [abs_nonneg (r₁ - r₂), hr₁.2, hr₂.2]
  have hg₀_c : ContinuousOn (conformalMetric (V := EuclideanSpace ℝ (Fin 3)) n)
      (Metric.closedBall 0 1) := by
    have h1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => n ‖z‖ ^ 2)
        (Metric.closedBall 0 1) :=
      (hn_c.comp continuous_norm.continuousOn fun z hz =>
        ⟨norm_nonneg z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩).pow 2
    exact h1.smul continuousOn_const
  have hg₀_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => conformalMetric n p a b) (Dg₀ z a b)
          (Metric.closedBall 0 1) z := fun z _ a b =>
    radialConformalMetric_hasFDerivWithinAt (quadIndex_sq_hasFDerivAt 1 10 z).hasFDerivWithinAt a b
  have hg₁_c : ContinuousOn (conformalPerturbMetric n f) (Metric.closedBall 0 1) := by
    have h1f : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) => 1 + f z)
        (Metric.closedBall 0 1) := continuousOn_const.add hf_c
    refine (h1f.smul hg₀_c).congr fun z _ => ?_
    change conformalPerturbMetric n f z = (1 + f z) • conformalMetric n z
    ext u w
    simp only [conformalPerturbMetric_apply, smul_apply, smul_eq_mul, conformalMetric_apply]
    ring
  have hDg₁_eq : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ a b d : EuclideanSpace ℝ (Fin 3),
        Dg₁ z a b d = (1 + f z) * Dg₀ z a b d +
          inner ℝ (gradf z) d * (n ‖z‖ ^ 2 * inner ℝ a b) := fun z _ a b d => by
    simp only [Dg₁, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  have hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => conformalPerturbMetric n f p a b) (Dg₁ z a b)
          (Metric.closedBall 0 1) z := fun z hz a b => by
    have h1f : HasFDerivWithinAt (fun p => 1 + f p) (innerSL ℝ (gradf z))
        (Metric.closedBall 0 1) z := (hf_d z hz).const_add 1
    have hmul : HasFDerivWithinAt (fun p => conformalPerturbMetric n f p a b)
        ((1 + f z) • Dg₀ z a b + conformalMetric n z a b • innerSL ℝ (gradf z))
        (Metric.closedBall 0 1) z :=
      (h1f.mul (hg₀_d z hz a b)).congr
        (fun p _ => by
          simp only [Pi.mul_apply, conformalMetric_apply, conformalPerturbMetric_apply]; ring)
        (by simp only [Pi.mul_apply, conformalMetric_apply, conformalPerturbMetric_apply]; ring)
    convert hmul using 1
    ext d
    simp only [Dg₁, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, conformalMetric_apply]
  have hΓ₀_k : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ v w : EuclideanSpace ℝ (Fin 3),
        conformalMetric n z (radialConformalChristoffel n β z v) w = koszulForm Dg₀ z v w :=
    fun z hz v w => radialConformalChristoffel_koszul
      (hn_pos ‖z‖ ⟨norm_nonneg _, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩).ne'
  have hΓ₁_k : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ v w : EuclideanSpace ℝ (Fin 3),
        conformalPerturbMetric n f z (conformalPerturbChristoffel n β f gradf z v) w =
          koszulForm Dg₁ z v w := fun z hz v w =>
    conformalPerturbChristoffel_koszul
      (hn_pos ‖z‖ ⟨norm_nonneg _, by simpa [Metric.mem_closedBall, dist_zero_right] using hz⟩)
      (hcf.trans_le (hf_lo z hz)) (hDg₁_eq z hz)
  have hgeo₀ : IsNonRadialGeodesic (conformalMetric n) Dg₀ c₀.γ c₀.γ' γ₀'' 1 := {
    in_ball := c₀.in_ball
    hasDeriv_γ := c₀.hasDeriv
    hasDeriv_γ' := hγ₀'_d
    cont_γ' := c₀.cont_deriv
    cont_γ'' := hγ₀''_c
    ode := fun t ht w => by
      have hz : c₀.γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using c₀.in_ball t ht
      rw [← hΓ₀_k (c₀.γ t) hz (c₀.γ' t) w]
      have hlin : conformalMetric n (c₀.γ t) (γ₀'' t) w +
          conformalMetric n (c₀.γ t) (radialConformalChristoffel n β (c₀.γ t) (c₀.γ' t)) w =
          conformalMetric n (c₀.γ t)
            (γ₀'' t + radialConformalChristoffel n β (c₀.γ t) (c₀.γ' t)) w :=
        by simp only [map_add, add_apply]
      rw [hlin, hode₀ t ht, map_zero, zero_apply]
  }
  have hgeo₁ : IsNonRadialGeodesic (conformalPerturbMetric n f) Dg₁ c₁.γ c₁.γ' γ₁'' 1 := {
    in_ball := c₁.in_ball
    hasDeriv_γ := c₁.hasDeriv
    hasDeriv_γ' := hγ₁'_d
    cont_γ' := c₁.cont_deriv
    cont_γ'' := hγ₁''_c
    ode := fun t ht w => by
      have hz : c₁.γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using c₁.in_ball t ht
      rw [← hΓ₁_k (c₁.γ t) hz (c₁.γ' t) w]
      have hlin : conformalPerturbMetric n f (c₁.γ t) (γ₁'' t) w +
          conformalPerturbMetric n f (c₁.γ t)
            (conformalPerturbChristoffel n β f gradf (c₁.γ t) (c₁.γ' t)) w =
          conformalPerturbMetric n f (c₁.γ t)
            (γ₁'' t + conformalPerturbChristoffel n β f gradf (c₁.γ t) (c₁.γ' t)) w :=
        by simp only [map_add, add_apply]
      rw [hlin, hode₁ t ht, map_zero, zero_apply]
  }
  have hLip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖radialConformalChristoffel n β (c₁.γ t) (c₁.γ' t) -
        radialConformalChristoffel n β (c₀.γ t) (c₀.γ' t)‖ ≤
      L_Γ * max ‖c₁.γ t - c₀.γ t‖ ‖c₁.γ' t - c₀.γ' t‖ := fun t ht =>
    quadIndex_radialConformalChristoffel_lipschitz one_pos (by norm_num) zero_le_one hV₀
      (c₁.in_ball t ht) (c₀.in_ball t ht) (hγ₁'_bd t ht) (hγ₀'_bd t ht)
  have hf_x : f x = 0 := nonradial_conformal_boundary_determination_3D one_pos hn_c hn_pos hf_c
    (fun z hz => (hcf.trans_le (hf_lo z hz)).le) hdist x hx
  have hlen_eq : riemLen (conformalPerturbMetric n f) c₁.γ c₁.γ' =
      riemLen (conformalMetric n) c₀.γ c₀.γ' := by
    rw [hmin₁, hdist x hx y hy, ← hmin₀, riemLen_conformalMetric (fun r hr => (hn_pos r hr).le)]
  have hv_eq : c₁.γ' 0 = c₀.γ' 0 :=
    conformal_equal_bdryDist_implies_equal_initial_velocity one_pos hx
      (hn_pos 1 ⟨zero_le_one, le_rfl⟩) hf_x hg₀_c hg₀_d hg₁_c hg₁_d hgeo₀ hgeo₁ hlen_eq htan
  have hshoot := nonradial_conformal_equal_lens_shooting_stability hcf hMg hn_pos hf_lo hgrad_bd
    hDg₁_eq hΓ₀_k hΓ₁_k c₀.hasDeriv hγ₀'_d c₁.hasDeriv hγ₁'_d c₁.in_ball hγ₁'_bd hode₀ hode₁
    hLip (by rw [c₁.start_eq, c₀.start_eq]) hv_eq
  have hpseudo := nonradial_conformal_discharged_pseudolinearization_3D
    (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : (0 : ℝ) ≤ 20) hcf hMf hMg hV₀ hn_c hn_pos
    hn_hi hn_lip hf_c hf_bd hf_lo hf_d hgrad_bd hDg₁_eq hΓ₀_k hΓ₁_k hγ₀'_d hγ₁'_d hγ₁'_bd
    hode₀ hode₁ hLip hv_eq hmin₀ hmin₁ (hdist x hx y hy)
  exact ⟨fun t ht => max_le_iff.1 (hshoot t ht), hpseudo⟩

end MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D
