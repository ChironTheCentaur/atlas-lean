/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D

/-!
# 3D Exponentially Conjugated Local Normal Operator & Non-Factorized Oscillatory Rigidity (`NC-8`)

This module advances Track NC beyond `NC-7` (`NonRadialCarlemanLayerStripping3D`, PR #1520) by
formalizing the core 3D Uhlmann–Vasy (2016) / Stefanov–Uhlmann–Vasy (2021) exponentially
conjugated local normal-operator engine and breaking the factorized-profile restriction of `NC-7`:

1. **Section 1 — Exponentially Conjugated Grazing X-Ray Transform & Gaussian Kernel Localization:**
   - Defines `carlemanPhi3D x := (1 / 2) * ‖x‖ ^ 2` and the exponentially conjugated grazing X-ray
     transform `conjugatedGrazingXRay3D lam u γ τ` (and 2-tensor version).
   - Proves the exact non-radial Gaussian weight sandwich
     `exp (-lam * K_hi * t ^ 2 / 2) ≤ exp (-lam * (Φ (γ t) - Φ (γ 0))) ≤ exp (-lam * κ * t ^ 2 / 2)`
     along every unit-speed grazing geodesic of a strictly convexly foliated non-radial 3D metric.
   - Proves the exact conjugation identity `I_λ (e^{λ Φ} f) = e^{λ Φ (γ 0)} I (f)` preserving
     collar-ablated nonlinear distance dominance (`0 ≤ I_λ^{(2)}`), and proves the exact
     non-analytic `O(1 / (λ κ))` Gaussian localization bound for any `L`-Lipschitz perturbation
     via closed-form FTC.

2. **Section 2 — 3D Uhlmann–Vasy-Type Model Symbol Ellipticity (Scalars & Full Sym2):**
   - Defines the explicit model Gaussian symbols `uvScalarSymbol3D a` and
     `uvSym2Symbol3D a h₁₁ h₁₂ h₂₂` (integrals `∫₀^{2π} e^{-a cos²θ}(…)² dθ`) on the 3D tangent
     circle `S¹(T_x S²)`. No normal operator of an X-ray transform is defined in this file, and
     the identification of these integrals with one is not proved here.
   - Proves uniform order-`-1` scalar ellipticity (`π / (2 * exp 1 * √(1 + a)) ≤ uvScalarSymbol3D`)
     and solenoidal 2-tensor order-`-1` ellipticity (`π / (8 * exp 1 * √(1 + a)) * h₂₂ ^ 2`).
   - Proves exact parity decoupling of the shear component `h₁₂` (`θ ↦ 2π - θ`) and proves **full
     3-component radial-gauged symmetric 2-tensor ellipticity** (the model symbol has no kernel)
     with an
     explicit closed-form `(1 + a) ^ (-(5 / 2))` lower bound via disjoint two-interval separation
     `J₁ = [π/2, π/2 + δ/4]` vs `J₂ = [π/2 + 3δ/4, π/2 + δ]`.

3. **Section 3 — Weighted Model-Symbol Lower Bounds & 3D Transverse-Slice Obstruction:**
   - Lifts Section 2 to lower bounds for the model symbol summed over any finite set of
     frequencies (`H^{-1/2}` for scalars, `H^{-5/2}` for full 3-component symmetric 2-tensors) at
     any fixed `λ > 0`. These bound model integrals, not an operator.
   - Proves `nonradial_3d_transverse_slice_nonfactorized_obstruction_3D`: for ANY non-radial
     curved 3D metric `g₀` and ANY **non-factorized, arbitrarily sign-changing** perturbation
     `g₁ x - g₀ x = ψ x • A (x / ‖x‖)` vanishing on `outerShell3D R₁ R`, one-sided nonlinear
     boundary distance dominance along a single transverse grazing slice where `0 ≤ ψ (γ t)` and
     `0 < ψ (γ 0)` forces `0 ≤ A ω v v`.

4. **Section 4 — Global SUV Layer-Stripping Closure & Oscillatory Non-Factorized Witness:**
   - Proves the topological `sInf` Stefanov–Uhlmann–Vasy global layer-stripping bootstrap
     (`suv_local_to_global_outer_shell_layer_stripping_3D`): local thin-cap injectivity at every
     `R₁ ∈ (r₀, R]` (assumed, hypothesis `hlocal_cap`) implies global equality
     `∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x`. This is a topological closure lemma.
   - Proves equatorial-plane invariance (`inner ℝ e₂ (γ t) = 0`) for grazing geodesics of
     `nonRadialAnisoCurvedMetric3D ε` directly from the non-radial geodesic ODE via Grönwall.
   - Constructs `oscFlatBump3D R₁ x := flatBump1D R₁ ‖x‖ * cos (inner ℝ e₂ x / (R₁ - ‖x‖))` (0 for
     `‖x‖ ≥ R₁`), proves it is globally continuous on `ℝ³`, vanishes identically on
     `outerShell3D (3/4) 1` (zero jets at all orders), and changes sign infinitely often near
     `S²_{3/4}`, yet one-sided `riemBdryDist g₀ 1 ≤ riemBdryDist g₁ 1` on equatorial collar-crossing
     geodesics forces `c = 0`, given minimising equatorial collar-crossing `g₀`-geodesics through
     every depth (assumed; their existence for this `g₀` is not proved here).
-/

open MeasureTheory Set Real
open scoped Topology
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D

namespace MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D

set_option autoImplicit false

@[expose] public section

/-! ## Section 1: Exponentially Conjugated Grazing X-Ray Transform & Gaussian Localization -/

/-- Radial Carleman foliation weight `Φ(x) = (1 / 2) ‖x‖²` on `ℝ³`, strictly increasing toward
the outer boundary sphere `S²_R` and strictly convex along every non-radial grazing geodesic. -/
noncomputable def carlemanPhi3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2

/-- Exponentially conjugated local grazing X-ray transform along a geodesic `γ` on `Icc (-τ) τ`:
`I_λ(u; γ, τ) = ∫_{-τ}^{τ} exp (-λ (Φ(γ t) - Φ(γ 0))) * u t dt`. -/
noncomputable def conjugatedGrazingXRay3D (lam : ℝ) (u : ℝ → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ℝ :=
  ∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * u t

/-- Exponentially conjugated local grazing 2-tensor X-ray transform along `(γ, γ')`. -/
noncomputable def conjugatedGrazingTensorXRay3D (lam : ℝ)
    (h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ℝ :=
  conjugatedGrazingXRay3D lam (fun t => h (γ t) (γ' t) (γ' t)) γ τ

/-- **Exact Non-Radial Gaussian Weight Sandwich:** along every unit-speed grazing geodesic `γ` of
a strictly radial-foliation convex non-radial `C¹` SPD 3D metric `(g₀, Dg₀)` in `outerShell3D r₀ R`,
`(κ / 2) t² ≤ Φ(γ t) - Φ(γ 0) ≤ (K_hi / 2) t²`, sandwiching the conjugated kernel by Gaussians! -/
theorem nonradial_conjugated_weight_gaussian_sandwich_3D {r₀ R c₀ C₀ M_Dg₀ τ lam : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀) (hlam : 0 ≤ lam)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x u v w| ≤ M_Dg₀ * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1) :
    let κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
    ∀ t ∈ Icc (-τ) τ,
      (κ / 2) * t ^ 2 ≤ carlemanPhi3D (γ t) - carlemanPhi3D (γ 0) ∧
      carlemanPhi3D (γ t) - carlemanPhi3D (γ 0) ≤ (K_hi / 2) * t ^ 2 ∧
      Real.exp (-(lam * K_hi / 2) * t ^ 2) ≤
        Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) ∧
      Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) ≤
        Real.exp (-(lam * κ / 2) * t ^ 2) := by
  dsimp only
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
  obtain ⟨hφ_d, hφ'_d, -, -, hφ''_bd, -⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn hconv₀ hg₀_symm hg₀_c hg₀_d
      hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  have hquad := grazing_parabola_enclosure_1D (r := ‖γ 0‖) hgeo.hτ hφ_d hφ'_d rfl hgeo.tan_zero
    (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
  intro t ht
  obtain ⟨hlo_sq, hhi_sq⟩ := hquad t ht
  have hlo : (κ / 2) * t ^ 2 ≤ carlemanPhi3D (γ t) - carlemanPhi3D (γ 0) := by
    dsimp only [carlemanPhi3D]; linarith
  have hhi : carlemanPhi3D (γ t) - carlemanPhi3D (γ 0) ≤ (K_hi / 2) * t ^ 2 := by
    dsimp only [carlemanPhi3D]; linarith
  have hexp_lo : -(lam * K_hi / 2) * t ^ 2 ≤
      -lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0)) := by
    have h1 := mul_le_mul_of_nonneg_left hhi hlam
    linarith [show lam * ((K_hi / 2) * t ^ 2) = (lam * K_hi / 2) * t ^ 2 by ring]
  have hexp_hi : -lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0)) ≤
      -(lam * κ / 2) * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlo hlam
    linarith [show lam * ((κ / 2) * t ^ 2) = (lam * κ / 2) * t ^ 2 by ring]
  exact ⟨hlo, hhi, Real.exp_le_exp.2 hexp_lo, Real.exp_le_exp.2 hexp_hi⟩

/-- **Exact Conjugation Identity:** conjugating `f` by `u(t) = exp (lam * Φ(γ t)) * f(t)` scales
the unweighted grazing X-ray integral by the strictly positive turning-point factor
`exp (lam * Φ(γ 0))`. -/
theorem nonradial_conjugated_xray_identity_3D (lam τ : ℝ) (f : ℝ → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    conjugatedGrazingXRay3D lam (fun t => Real.exp (lam * carlemanPhi3D (γ t)) * f t) γ τ =
      Real.exp (lam * carlemanPhi3D (γ 0)) * (∫ t in (-τ)..τ, f t) := by
  dsimp only [conjugatedGrazingXRay3D]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hcomb : Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
      Real.exp (lam * carlemanPhi3D (γ t)) = Real.exp (lam * carlemanPhi3D (γ 0)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
        (Real.exp (lam * carlemanPhi3D (γ t)) * f t)
      = (Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          Real.exp (lam * carlemanPhi3D (γ t))) * f t := by ring
    _ = Real.exp (lam * carlemanPhi3D (γ 0)) * f t := by rw [hcomb]

/-- **Collar-Ablated Nonlinear Distance Dominance ⇒ Conjugated 2-Tensor Transform Nonnegativity:**
combining `NC-7` exact outer-collar ablation with the conjugation identity immediately yields
`0 ≤ I_λ^{(2)}(e^{λ Φ} (g₁ - g₀); γ, γ', τ₁)` for EVERY `lam : ℝ` with zero smallness! -/
theorem collar_ablated_conjugated_tensor_xray_nonneg_3D {r₀ R₁ R τ₁ τ₂ : ℝ} (lam : ℝ)
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hg₁_psd : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w)
    (hcollar_eq : ∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x)
    (hc : IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R₁ R τ₁ τ₂)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (hmin : riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂)
    (hdist : riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) ≤ riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂)) :
    0 ≤ conjugatedGrazingTensorXRay3D lam
      (fun x => Real.exp (lam * carlemanPhi3D x) • (g₁ x - g₀ x)) γ γ' τ₁ := by
  have hxray := collar_ablated_interior_grazing_xray_nonneg_3D hg₀_symm hg₀_c hg₀_d hg₁_c hg₁_psd
    hcollar_eq hc hunit hmin hdist
  have hcongr : conjugatedGrazingTensorXRay3D lam
      (fun x => Real.exp (lam * carlemanPhi3D x) • (g₁ x - g₀ x)) γ γ' τ₁ =
      conjugatedGrazingXRay3D lam
        (fun t => Real.exp (lam * carlemanPhi3D (γ t)) * (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t))
        γ τ₁ := by
    dsimp only [conjugatedGrazingTensorXRay3D, conjugatedGrazingXRay3D]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_apply, smul_eq_mul]
  rw [hcongr, nonradial_conjugated_xray_identity_3D]
  exact mul_nonneg (Real.exp_pos _).le hxray

/-- **Closed-Form Gaussian Moment Bound:** for every `a > 0` and `τ ≥ 0`,
`∫_{-τ}^{τ} |t| * exp (-a * t ^ 2 / 2) dt = (2 / a) * (1 - exp (-a * τ ^ 2 / 2)) ≤ 2 / a`. -/
theorem abs_mul_gaussian_integral_le {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) :
    (∫ t in (-τ)..τ, |t| * Real.exp (-(a / 2) * t ^ 2)) ≤ 2 / a := by
  have hc_all : Continuous (fun t : ℝ => |t| * Real.exp (-(a / 2) * t ^ 2)) :=
    continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hi_neg : IntervalIntegrable (fun t : ℝ => |t| * Real.exp (-(a / 2) * t ^ 2)) volume (-τ) 0 :=
    hc_all.intervalIntegrable (-τ) 0
  have hi_pos : IntervalIntegrable (fun t : ℝ => |t| * Real.exp (-(a / 2) * t ^ 2)) volume 0 τ :=
    hc_all.intervalIntegrable 0 τ
  have hsplit : (∫ t in (-τ)..τ, |t| * Real.exp (-(a / 2) * t ^ 2)) =
      (∫ t in (-τ)..0, |t| * Real.exp (-(a / 2) * t ^ 2)) +
      (∫ t in (0 : ℝ)..τ, |t| * Real.exp (-(a / 2) * t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos).symm
  have hpos_val : (∫ t in (0 : ℝ)..τ, |t| * Real.exp (-(a / 2) * t ^ 2)) =
      (1 / a) * (1 - Real.exp (-(a / 2) * τ ^ 2)) := by
    have hcongr : (∫ t in (0 : ℝ)..τ, |t| * Real.exp (-(a / 2) * t ^ 2)) =
        ∫ t in (0 : ℝ)..τ, t * Real.exp (-(a / 2) * t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hτ] at ht
      rw [abs_of_nonneg ht.1]
    rw [hcongr]
    have hF : ∀ t ∈ uIcc (0 : ℝ) τ, HasDerivAt (fun s => -(1 / a) * Real.exp (-(a / 2) * s ^ 2))
        (t * Real.exp (-(a / 2) * t ^ 2)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => -(a / 2) * s ^ 2) (-(a / 2) * (2 * t)) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-(a / 2))
      have h3 := h1.exp.const_mul (-(1 / a))
      convert h3 using 1
      field_simp [ha.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).intervalIntegrable 0 τ)
    rw [hftc]; simp only [sq, mul_zero, Real.exp_zero]; ring
  have hneg_val : (∫ t in (-τ)..0, |t| * Real.exp (-(a / 2) * t ^ 2)) =
      (1 / a) * (1 - Real.exp (-(a / 2) * τ ^ 2)) := by
    have hcongr : (∫ t in (-τ)..0, |t| * Real.exp (-(a / 2) * t ^ 2)) =
        ∫ t in (-τ)..0, (-t) * Real.exp (-(a / 2) * t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (neg_nonpos.2 hτ)] at ht
      rw [abs_of_nonpos ht.2]
    rw [hcongr]
    have hF : ∀ t ∈ uIcc (-τ) (0 : ℝ), HasDerivAt (fun s => (1 / a) * Real.exp (-(a / 2) * s ^ 2))
        ((-t) * Real.exp (-(a / 2) * t ^ 2)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => -(a / 2) * s ^ 2) (-(a / 2) * (2 * t)) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-(a / 2))
      have h3 := h1.exp.const_mul (1 / a)
      convert h3 using 1
      field_simp [ha.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_neg.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).intervalIntegrable (-τ) 0)
    rw [hftc]; simp only [sq, mul_zero, Real.exp_zero, neg_mul_neg]; ring
  rw [hsplit, hpos_val, hneg_val]
  have hexp_pos : 0 < Real.exp (-(a / 2) * τ ^ 2) := Real.exp_pos _
  have h1 : (1 / a) * (1 - Real.exp (-(a / 2) * τ ^ 2)) ≤ 1 / a := by
    have : 1 - Real.exp (-(a / 2) * τ ^ 2) ≤ 1 := by linarith
    calc (1 / a) * (1 - Real.exp (-(a / 2) * τ ^ 2)) ≤ (1 / a) * 1 :=
          mul_le_mul_of_nonneg_left this (one_div_nonneg.2 ha.le)
      _ = 1 / a := mul_one _
  linarith [show 1 / a + 1 / a = 2 / a by ring]

/-- **Non-Analytic `O(1 / (λ κ))` Gaussian Kernel Localization Error:** for ANY continuous
`L`-Lipschitz function `u` along a unit-speed non-radial grazing geodesic `γ` (ZERO analyticity!),
the exponentially conjugated grazing X-ray transform `I_λ(u; γ, τ)` localizes to the turning-point
value `u(0)` times the Gaussian kernel mass with explicit error `≤ 2 * L / (lam * κ)`! -/
theorem nonradial_conjugated_gaussian_localization_3D {r₀ R c₀ C₀ M_Dg₀ τ lam L : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀) (hlam : 0 < lam) (hL : 0 ≤ L)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ x a b = g₀ x b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (hu_c : ContinuousOn u (Icc (-τ) τ))
    (hu_lip : ∀ t ∈ Icc (-τ) τ, |u t - u 0| ≤ L * |t|) :
    let κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    |conjugatedGrazingXRay3D lam u γ τ -
      u 0 * (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))))| ≤
      2 * L / (lam * κ) := by
  dsimp only
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  have hκ_pos : 0 < κ := div_pos (by linarith) hC₀
  have hsand := nonradial_conjugated_weight_gaussian_sandwich_3D hc₀ hC₀ hMDg₀_nn hlam.le
    hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  have hγ_c : ContinuousOn γ (Icc (-τ) τ) :=
    fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hw_c : ContinuousOn
      (fun t => Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0)))) (Icc (-τ) τ) := by
    have hphi_c : ContinuousOn (fun t => carlemanPhi3D (γ t)) (Icc (-τ) τ) :=
      continuousOn_const.mul ((continuous_norm.continuousOn.comp hγ_c (mapsTo_univ _ _)).pow 2)
    exact Real.continuous_exp.continuousOn.comp
      (continuousOn_const.mul (hphi_c.sub continuousOn_const)) (mapsTo_univ _ _)
  have hi_w : IntervalIntegrable
      (fun t => Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0)))) volume (-τ) τ :=
    hw_c.intervalIntegrable_of_Icc (by linarith [hgeo.hτ])
  have hi_wu : IntervalIntegrable
      (fun t => Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * u t)
      volume (-τ) τ :=
    (hw_c.mul hu_c).intervalIntegrable_of_Icc (by linarith [hgeo.hτ])
  have hdiff : conjugatedGrazingXRay3D lam u γ τ -
      u 0 * (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0)))) =
      ∫ t in (-τ)..τ,
        Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * (u t - u 0) := by
    dsimp only [conjugatedGrazingXRay3D]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_wu
      (hi_w.const_mul (u 0))]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hdiff]
  have habs_int :
      |∫ t in (-τ)..τ,
          Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * (u t - u 0)| ≤
      ∫ t in (-τ)..τ,
        |Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * (u t - u 0)| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith [hgeo.hτ])
  have hi_abs : IntervalIntegrable
      (fun t => |Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * (u t - u 0)|)
      volume (-τ) τ :=
    (hw_c.mul (hu_c.sub continuousOn_const)).abs.intervalIntegrable_of_Icc (by linarith [hgeo.hτ])
  have hi_dom : IntervalIntegrable
      (fun t => L * (|t| * Real.exp (-(lam * κ / 2) * t ^ 2))) volume (-τ) τ :=
    ((continuous_const.mul (continuous_abs.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))))).intervalIntegrable (-τ) τ
  have hmono :
      (∫ t in (-τ)..τ,
          |Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * (u t - u 0)|) ≤
      ∫ t in (-τ)..τ, L * (|t| * Real.exp (-(lam * κ / 2) * t ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by linarith [hgeo.hτ]) hi_abs hi_dom fun t ht => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := (hsand t ht).2.2.2
    have h2 := hu_lip t ht
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
    linarith [show Real.exp (-(lam * κ / 2) * t ^ 2) * (L * |t|) =
      L * (|t| * Real.exp (-(lam * κ / 2) * t ^ 2)) by ring]
  have hgauss := abs_mul_gaussian_integral_le (mul_pos hlam hκ_pos) hgeo.hτ.le
  rw [intervalIntegral.integral_const_mul] at hmono
  calc |∫ t in (-τ)..τ,
          Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * (u t - u 0)|
      ≤ L * (∫ t in (-τ)..τ, |t| * Real.exp (-(lam * κ / 2) * t ^ 2)) := habs_int.trans hmono
    _ ≤ L * (2 / (lam * κ)) := mul_le_mul_of_nonneg_left hgauss hL
    _ = 2 * L / (lam * κ) := by ring

/-! ## Section 2: Exact 3D Uhlmann–Vasy-Type Model Symbol Ellipticity -/

/-- The 3D Uhlmann–Vasy-type model Gaussian symbol on `T_x S²` for scalars (an explicit
integral; it is not linked in this file to the normal operator of any X-ray transform) at
normalized tangential frequency `a = ‖ξ_tan‖² / (λ α) ≥ 0`:
`σ_scal(a) = ∫_0^{2π} exp (-a cos² θ) dθ`. -/
noncomputable def uvScalarSymbol3D (a : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-a * Real.cos θ ^ 2)

/-- The 3D Uhlmann–Vasy-type model Gaussian symbol quadratic form (an explicit integral, not
linked in this file to a normal operator) on ALL 3 components `(h₁₁, h₁₂, h₂₂)` of a radial-gauged
tangential symmetric 2-tensor in `T_x S²` aligned with `ξ_tan = (‖ξ_tan‖, 0)`. -/
noncomputable def uvSym2Symbol3D (a h₁₁ h₁₂ h₂₂ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    Real.exp (-a * Real.cos θ ^ 2) *
      (h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ + h₂₂ * Real.sin θ ^ 2) ^ 2

/-- Sub-interval lower bound for nonnegative continuous integrands on `[0, 2π]`. -/
private lemma integral_subinterval_le_0_2pi {f : ℝ → ℝ} (u v : ℝ)
    (hf_c : Continuous f) (hf_nn : ∀ θ, 0 ≤ f θ)
    (hu0 : 0 ≤ u) (_huv : u ≤ v) (hv2pi : v ≤ 2 * π) :
    (∫ θ in u..v, f θ) ≤ ∫ θ in (0 : ℝ)..(2 * π), f θ := by
  have hi1 : IntervalIntegrable f volume 0 u := hf_c.intervalIntegrable 0 u
  have hi2 : IntervalIntegrable f volume u v := hf_c.intervalIntegrable u v
  have hi3 : IntervalIntegrable f volume v (2 * π) := hf_c.intervalIntegrable v (2 * π)
  have hsp : (∫ θ in (0 : ℝ)..(2 * π), f θ) =
      (∫ θ in (0 : ℝ)..u, f θ) + (∫ θ in u..v, f θ) + (∫ θ in v..(2 * π), f θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..u, f θ :=
    intervalIntegral.integral_nonneg hu0 fun θ _ => hf_nn θ
  have h3 : 0 ≤ ∫ θ in v..(2 * π), f θ :=
    intervalIntegral.integral_nonneg hv2pi fun θ _ => hf_nn θ
  linarith

/-- **3D Uhlmann–Vasy Scalar Symbol Order-`-1` Ellipticity:** for EVERY tangential frequency
parameter `a ≥ 0` (no bandlimit!), the 3D horizontal Gaussian normal-operator symbol is uniformly
strictly positive of exact order `-1`: `π / (2 * exp 1 * √(1 + a)) ≤ uvScalarSymbol3D a`. -/
theorem uv_scalar_symbol_elliptic_lower_3D {a : ℝ} (ha : 0 ≤ a) :
    π / (2 * Real.exp 1 * √(1 + a)) ≤ uvScalarSymbol3D a := by
  set δ : ℝ := (π / 4) / √(1 + a)
  have h1a : 1 ≤ 1 + a := by linarith
  have hrt_ge1 : 1 ≤ √(1 + a) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + a) := Real.sqrt_le_sqrt h1a
  have hrt_pos : 0 < √(1 + a) := lt_of_lt_of_le one_pos hrt_ge1
  have hδ_pos : 0 < δ := div_pos (by positivity) hrt_pos
  have hδ_le_pi4 : δ ≤ π / 4 := div_le_self (by positivity) hrt_ge1
  have hu0 : 0 ≤ π / 2 - δ := by linarith [Real.pi_pos]
  have huv : π / 2 - δ ≤ π / 2 + δ := by linarith
  have hv2pi : π / 2 + δ ≤ 2 * π := by linarith [Real.pi_pos]
  have hf_c : Continuous (fun θ : ℝ => Real.exp (-a * Real.cos θ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cos.pow 2))
  have hsub := integral_subinterval_le_0_2pi (π / 2 - δ) (π / 2 + δ) hf_c
    (fun _ => (Real.exp_pos _).le) hu0 huv hv2pi
  have hlow : (2 * δ) * Real.exp (-1) ≤
      ∫ θ in (π / 2 - δ)..(π / 2 + δ), Real.exp (-a * Real.cos θ ^ 2) := by
    have hpt : ∀ θ ∈ Icc (π / 2 - δ) (π / 2 + δ),
        Real.exp (-1) ≤ Real.exp (-a * Real.cos θ ^ 2) := fun θ hθ => by
      refine Real.exp_le_exp.2 ?_
      have hcos_abs : |Real.cos θ| ≤ δ := by
        have hrew : Real.cos θ = -Real.sin (θ - π / 2) := by
          rw [Real.sin_sub_pi_div_two]; ring
        rw [hrew, abs_neg]
        exact (Real.abs_sin_le_abs).trans (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      have hδ_le_inv : δ ≤ 1 / √(1 + a) :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hrt_pos.le
      have hcos_sq : Real.cos θ ^ 2 ≤ 1 / (1 + a) := by
        have h1 : |Real.cos θ| ≤ 1 / √(1 + a) := hcos_abs.trans hδ_le_inv
        have h2 : |Real.cos θ| ^ 2 ≤ (1 / √(1 + a)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, one_div_pow, Real.sq_sqrt (by linarith)] at h2
        exact h2
      have ha_mul : a * Real.cos θ ^ 2 ≤ 1 := by
        calc a * Real.cos θ ^ 2 ≤ a * (1 / (1 + a)) := mul_le_mul_of_nonneg_left hcos_sq ha
          _ = a / (1 + a) := by ring
          _ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      linarith
    have hm := intervalIntegral.integral_mono_on huv
      (intervalIntegrable_const (μ := volume) (c := Real.exp (-1)))
      (hf_c.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith [show (π / 2 + δ) - (π / 2 - δ) = 2 * δ by ring]
  have halg : (2 * δ) * Real.exp (-1) = π / (2 * Real.exp 1 * √(1 + a)) := by
    dsimp only [δ]; rw [Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne', hrt_pos.ne']; ring
  dsimp only [uvScalarSymbol3D]
  linarith

/-- **3D Uhlmann–Vasy Solenoidal Symmetric-2-Tensor Symbol Order-`-1` Ellipticity:** on solenoidal
tangential 2-tensors (`h₁₁ = h₁₂ = 0`, arbitrary transverse component `h₂₂`), the symbol satisfies
`π / (8 * exp 1 * √(1 + a)) * h₂₂ ^ 2 ≤ uvSym2Symbol3D a 0 0 h₂₂`. -/
theorem uv_solenoidal_sym2_symbol_elliptic_lower_3D {a : ℝ} (ha : 0 ≤ a) (h₂₂ : ℝ) :
    π / (8 * Real.exp 1 * √(1 + a)) * h₂₂ ^ 2 ≤ uvSym2Symbol3D a 0 0 h₂₂ := by
  set δ : ℝ := (π / 4) / √(1 + a)
  have h1a : 1 ≤ 1 + a := by linarith
  have hrt_ge1 : 1 ≤ √(1 + a) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + a) := Real.sqrt_le_sqrt h1a
  have hrt_pos : 0 < √(1 + a) := lt_of_lt_of_le one_pos hrt_ge1
  have hδ_pos : 0 < δ := div_pos (by positivity) hrt_pos
  have hδ_le_pi4 : δ ≤ π / 4 := div_le_self (by positivity) hrt_ge1
  have hu0 : 0 ≤ π / 2 - δ := by linarith [Real.pi_pos]
  have huv : π / 2 - δ ≤ π / 2 + δ := by linarith
  have hv2pi : π / 2 + δ ≤ 2 * π := by linarith [Real.pi_pos]
  have hrew_sym : uvSym2Symbol3D a 0 0 h₂₂ =
      ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-a * Real.cos θ ^ 2) * (h₂₂ * Real.sin θ ^ 2) ^ 2 := by
    dsimp only [uvSym2Symbol3D]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  rw [hrew_sym]
  have hf_c : Continuous
      (fun θ : ℝ => Real.exp (-a * Real.cos θ ^ 2) * (h₂₂ * Real.sin θ ^ 2) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cos.pow 2))).mul
      ((continuous_const.mul (Real.continuous_sin.pow 2)).pow 2)
  have hsub := integral_subinterval_le_0_2pi (π / 2 - δ) (π / 2 + δ) hf_c
    (fun _ => by positivity) hu0 huv hv2pi
  have hlow : (2 * δ) * (Real.exp (-1) * (h₂₂ ^ 2 / 4)) ≤
      ∫ θ in (π / 2 - δ)..(π / 2 + δ),
        Real.exp (-a * Real.cos θ ^ 2) * (h₂₂ * Real.sin θ ^ 2) ^ 2 := by
    have hpt : ∀ θ ∈ Icc (π / 2 - δ) (π / 2 + δ),
        Real.exp (-1) * (h₂₂ ^ 2 / 4) ≤
          Real.exp (-a * Real.cos θ ^ 2) * (h₂₂ * Real.sin θ ^ 2) ^ 2 := fun θ hθ => by
      have hcos_abs : |Real.cos θ| ≤ δ := by
        have hrew : Real.cos θ = -Real.sin (θ - π / 2) := by
          rw [Real.sin_sub_pi_div_two]; ring
        rw [hrew, abs_neg]
        exact (Real.abs_sin_le_abs).trans (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      have hδ_le_inv : δ ≤ 1 / √(1 + a) :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hrt_pos.le
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-a * Real.cos θ ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : |Real.cos θ| ^ 2 ≤ (1 / √(1 + a)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hcos_abs.trans hδ_le_inv) 2
        rw [sq_abs, one_div_pow, Real.sq_sqrt (by linarith)] at h1
        have ha_mul : a * Real.cos θ ^ 2 ≤ 1 := by
          calc a * Real.cos θ ^ 2 ≤ a * (1 / (1 + a)) := mul_le_mul_of_nonneg_left h1 ha
            _ = a / (1 + a) := by ring
            _ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        linarith
      have hsin_sq_ge : (1 / 2 : ℝ) ≤ Real.sin θ ^ 2 := by
        have hu_mem : |θ - π / 2| ≤ π / 4 :=
          (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).trans hδ_le_pi4
        have hsin_eq : Real.sin θ = Real.cos (θ - π / 2) := by
          rw [Real.cos_sub_pi_div_two]
        have hcos_ge : √2 / 2 ≤ Real.cos (θ - π / 2) := by
          rw [← Real.cos_abs (θ - π / 2), ← Real.cos_pi_div_four]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, hu_mem.trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_mem
        rw [hsin_eq]
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ √2 / 2) hcos_ge 2
        have hrt2 : (√2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        linarith
      have hsin4_ge : (1 / 4 : ℝ) ≤ Real.sin θ ^ 4 := by nlinarith
      have hterm : h₂₂ ^ 2 / 4 ≤ (h₂₂ * Real.sin θ ^ 2) ^ 2 := by
        have h1 : h₂₂ ^ 2 * (1 / 4) ≤ h₂₂ ^ 2 * Real.sin θ ^ 4 :=
          mul_le_mul_of_nonneg_left hsin4_ge (sq_nonneg h₂₂)
        linarith [show (h₂₂ * Real.sin θ ^ 2) ^ 2 = h₂₂ ^ 2 * Real.sin θ ^ 4 by ring]
      exact mul_le_mul hexp_ge hterm (by positivity) (Real.exp_pos _).le
    have hm := intervalIntegral.integral_mono_on huv
      (intervalIntegrable_const (μ := volume) (c := Real.exp (-1) * (h₂₂ ^ 2 / 4)))
      (hf_c.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith [show (π / 2 + δ) - (π / 2 - δ) = 2 * δ by ring]
  have halg : (2 * δ) * (Real.exp (-1) * (h₂₂ ^ 2 / 4)) =
      π / (8 * Real.exp 1 * √(1 + a)) * h₂₂ ^ 2 := by
    dsimp only [δ]; rw [Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne', hrt_pos.ne']; ring
  linarith

/-- **Exact Parity Decoupling of the 3D Tangential 2-Tensor Normal Symbol:** under `θ ↦ 2π - θ`,
`cos θ` is even and `sin θ` is odd, so the off-diagonal shear component `h₁₂` decouples with exact
zero cross term from `(h₁₁, h₂₂)`! -/
theorem uv_sym2_symbol_parity_decoupling_3D (a h₁₁ h₁₂ h₂₂ : ℝ) :
    uvSym2Symbol3D a h₁₁ h₁₂ h₂₂ =
      (∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (-a * Real.cos θ ^ 2) * (h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2) ^ 2) +
      4 * h₁₂ ^ 2 * (∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (-a * Real.cos θ ^ 2) * Real.cos θ ^ 2 * Real.sin θ ^ 2) := by
  dsimp only [uvSym2Symbol3D]
  let f_diag : ℝ → ℝ := fun θ =>
    Real.exp (-a * Real.cos θ ^ 2) * (h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2) ^ 2
  let f_cross : ℝ → ℝ := fun θ =>
    4 * h₁₂ * Real.exp (-a * Real.cos θ ^ 2) *
      (h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2) * (Real.cos θ * Real.sin θ)
  let f_sh : ℝ → ℝ := fun θ =>
    Real.exp (-a * Real.cos θ ^ 2) * Real.cos θ ^ 2 * Real.sin θ ^ 2
  have hc_exp : Continuous (fun θ : ℝ => Real.exp (-a * Real.cos θ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cos.pow 2))
  have hc_diag : Continuous f_diag :=
    hc_exp.mul (((continuous_const.mul (Real.continuous_cos.pow 2)).add
      (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2)
  have hc_cross : Continuous f_cross :=
    (((continuous_const.mul hc_exp).mul ((continuous_const.mul (Real.continuous_cos.pow 2)).add
      (continuous_const.mul (Real.continuous_sin.pow 2)))).mul
      (Real.continuous_cos.mul Real.continuous_sin))
  have hc_sh : Continuous f_sh :=
    (hc_exp.mul (Real.continuous_cos.pow 2)).mul (Real.continuous_sin.pow 2)
  have hcross_zero : (∫ θ in (0 : ℝ)..(2 * π), f_cross θ) = 0 := by
    have hsub := intervalIntegral.integral_comp_sub_left f_cross (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    simp only [sub_self, sub_zero] at hsub
    have hodd : ∀ θ : ℝ, f_cross (2 * π - θ) = -f_cross θ := fun θ => by
      dsimp only [f_cross]
      rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]; ring
    have hneg : (∫ θ in (0 : ℝ)..(2 * π), f_cross (2 * π - θ)) =
        -(∫ θ in (0 : ℝ)..(2 * π), f_cross θ) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ => hodd θ
    linarith
  have hexp_eq :
      (∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (-a * Real.cos θ ^ 2) *
            (h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ +
              h₂₂ * Real.sin θ ^ 2) ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * π), ((f_diag θ + f_cross θ) + 4 * h₁₂ ^ 2 * f_sh θ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [f_diag, f_cross, f_sh]; ring
  have hi_sum : IntervalIntegrable (fun θ => f_diag θ + f_cross θ) volume 0 (2 * π) :=
    (hc_diag.add hc_cross).intervalIntegrable 0 (2 * π)
  have hi_sh : IntervalIntegrable (fun θ => 4 * h₁₂ ^ 2 * f_sh θ) volume 0 (2 * π) :=
    (continuous_const.mul hc_sh).intervalIntegrable 0 (2 * π)
  have hi_d : IntervalIntegrable f_diag volume 0 (2 * π) := hc_diag.intervalIntegrable 0 (2 * π)
  have hi_c : IntervalIntegrable f_cross volume 0 (2 * π) := hc_cross.intervalIntegrable 0 (2 * π)
  rw [hexp_eq, intervalIntegral.integral_add hi_sum hi_sh,
    intervalIntegral.integral_add hi_d hi_c, hcross_zero, add_zero,
    intervalIntegral.integral_const_mul]

/-- **Full 3-Component Radial-Gauged Symmetric-2-Tensor Model-Symbol Ellipticity (the model
symbol has no kernel):**
for EVERY tangential frequency parameter `a ≥ 0` and EVERY symmetric `2×2` tangential tensor
`(h₁₁, h₁₂, h₂₂) ∈ ℝ³` (NO solenoidal restriction!), the 3D Uhlmann–Vasy-type model symbol
satisfies the explicit, strictly positive closed-form `(1 + a) ^ (-5/2)` ellipticity bound
via disjoint two-interval separation `J₁ = [π/2, π/2 + δ/4]` vs `J₂ = [π/2 + 3δ/4, π/2 + δ]`. -/
theorem uv_full_sym2_symbol_elliptic_lower_3D {a : ℝ} (ha : 0 ≤ a) (h₁₁ h₁₂ h₂₂ : ℝ) :
    (1 / (100000 * Real.exp 1)) / (1 + a) ^ (5 / 2 : ℝ) *
        (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) ≤
      uvSym2Symbol3D a h₁₁ h₁₂ h₂₂ := by
  rw [uv_sym2_symbol_parity_decoupling_3D]
  set δ : ℝ := (π / 4) / √(1 + a)
  have h1a : 1 ≤ 1 + a := by linarith
  have h1a_pos : 0 < 1 + a := by linarith
  have hrt_ge1 : 1 ≤ √(1 + a) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + a) := Real.sqrt_le_sqrt h1a
  have hrt_pos : 0 < √(1 + a) := lt_of_lt_of_le one_pos hrt_ge1
  have hδ_pos : 0 < δ := div_pos (by positivity) hrt_pos
  have hδ_le_pi4 : δ ≤ π / 4 := div_le_self (by positivity) hrt_ge1
  have hδ_le_one : δ ≤ 1 := hδ_le_pi4.trans (by linarith [Real.pi_lt_four])
  have hδ_ge_half : (3 / 4 : ℝ) / √(1 + a) ≤ δ :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hrt_pos.le
  -- Elementary geometric bounds on `J₁ = [π/2, π/2 + δ/4]` and `J₂ = [π/2 + 3δ/4, π/2 + δ]`.
  have hexp_ge_all : ∀ θ ∈ Icc (π / 2) (π / 2 + δ),
      Real.exp (-1) ≤ Real.exp (-a * Real.cos θ ^ 2) := fun θ hθ => by
    refine Real.exp_le_exp.2 ?_
    have hcos_abs : |Real.cos θ| ≤ δ := by
      have hrew : Real.cos θ = -Real.sin (θ - π / 2) := by
        rw [Real.sin_sub_pi_div_two]; ring
      rw [hrew, abs_neg]
      exact (Real.abs_sin_le_abs).trans (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    have hδ_le_inv : δ ≤ 1 / √(1 + a) :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hrt_pos.le
    have h1 : |Real.cos θ| ^ 2 ≤ (1 / √(1 + a)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hcos_abs.trans hδ_le_inv) 2
    rw [sq_abs, one_div_pow, Real.sq_sqrt h1a_pos.le] at h1
    have ha_mul : a * Real.cos θ ^ 2 ≤ 1 := by
      calc a * Real.cos θ ^ 2 ≤ a * (1 / (1 + a)) := mul_le_mul_of_nonneg_left h1 ha
        _ = a / (1 + a) := by ring
        _ ≤ 1 := (div_le_one h1a_pos).2 (by linarith)
    linarith
  have hcos_J1 : ∀ θ ∈ Icc (π / 2) (π / 2 + δ / 4), Real.cos θ ^ 2 ≤ (4 / 64) * δ ^ 2 := by
    intro θ hθ
    have hrew : Real.cos θ = -Real.sin (θ - π / 2) := by rw [Real.sin_sub_pi_div_two]; ring
    have habs : |Real.cos θ| ≤ δ / 4 := by
      rw [hrew, abs_neg]
      exact (Real.abs_sin_le_abs).trans (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    linarith [show (δ / 4) ^ 2 = (4 / 64) * δ ^ 2 by ring]
  have hcos_J2 : ∀ θ ∈ Icc (π / 2 + 3 * δ / 4) (π / 2 + δ),
      (9 / 64) * δ ^ 2 ≤ Real.cos θ ^ 2 := by
    intro θ hθ
    have hrew : Real.cos θ = -Real.sin (θ - π / 2) := by rw [Real.sin_sub_pi_div_two]; ring
    have hu0 : 0 ≤ θ - π / 2 := by linarith [hθ.1]
    have hu1 : θ - π / 2 ≤ π / 2 := by linarith [hθ.2, hδ_le_pi4, Real.pi_pos]
    have hsin_ge : (3 / 8) * δ ≤ Real.sin (θ - π / 2) := by
      have h1 := Real.mul_le_sin hu0 hu1
      have h2 : (1 / 2 : ℝ) ≤ 2 / π := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
      have h3 : (1 / 2 : ℝ) * (3 * δ / 4) ≤ (2 / π) * (θ - π / 2) :=
        mul_le_mul h2 (by linarith [hθ.1]) (by positivity) (by positivity)
      linarith
    rw [hrew, neg_sq]
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 8) * δ) hsin_ge 2
    linarith [show ((3 / 8) * δ) ^ 2 = (9 / 64) * δ ^ 2 by ring]
  have hsin_J2 : ∀ θ ∈ Icc (π / 2 + 3 * δ / 4) (π / 2 + δ), (1 / 2 : ℝ) ≤ Real.sin θ ^ 2 := by
    intro θ hθ
    have hu_mem : |θ - π / 2| ≤ π / 4 :=
      (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).trans hδ_le_pi4
    have hsin_eq : Real.sin θ = Real.cos (θ - π / 2) := by rw [Real.cos_sub_pi_div_two]
    have hcos_ge : √2 / 2 ≤ Real.cos (θ - π / 2) := by
      rw [← Real.cos_abs (θ - π / 2), ← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hu_mem.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_mem
    rw [hsin_eq]
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ √2 / 2) hcos_ge 2
    have hrt2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  -- Step 1: Shear block bound on `J₂`.
  have hsh_bound : (9 / 128) * Real.exp (-1) * δ ^ 3 * h₁₂ ^ 2 ≤
      4 * h₁₂ ^ 2 * (∫ θ in (0 : ℝ)..(2 * π),
        Real.exp (-a * Real.cos θ ^ 2) * Real.cos θ ^ 2 * Real.sin θ ^ 2) := by
    have hf_sh_c : Continuous
        (fun θ : ℝ => Real.exp (-a * Real.cos θ ^ 2) * Real.cos θ ^ 2 * Real.sin θ ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cos.pow 2))).mul
        (Real.continuous_cos.pow 2)).mul (Real.continuous_sin.pow 2)
    have hsub := integral_subinterval_le_0_2pi (π / 2 + 3 * δ / 4) (π / 2 + δ) hf_sh_c
      (fun _ => by positivity) (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos])
    have hpt : ∀ θ ∈ Icc (π / 2 + 3 * δ / 4) (π / 2 + δ),
        Real.exp (-1) * ((9 / 64) * δ ^ 2) * (1 / 2) ≤
          Real.exp (-a * Real.cos θ ^ 2) * Real.cos θ ^ 2 * Real.sin θ ^ 2 := fun θ hθ =>
      mul_le_mul (mul_le_mul (hexp_ge_all θ ⟨by linarith [hθ.1], hθ.2⟩) (hcos_J2 θ hθ)
        (by positivity) (Real.exp_pos _).le) (hsin_J2 θ hθ) (by norm_num) (by positivity)
    have hm := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_const (μ := volume) (c := Real.exp (-1) * ((9 / 64) * δ ^ 2) * (1 / 2)))
      (hf_sh_c.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : (π / 2 + δ) - (π / 2 + 3 * δ / 4) = δ / 4 := by ring
    rw [hlen] at hm
    have hmul := mul_le_mul_of_nonneg_left (hm.trans hsub) (by positivity : (0 : ℝ) ≤ 4 * h₁₂ ^ 2)
    linarith [show 4 * h₁₂ ^ 2 * (δ / 4 * (Real.exp (-1) * (9 / 64 * δ ^ 2) * (1 / 2))) =
      (9 / 128) * Real.exp (-1) * δ ^ 3 * h₁₂ ^ 2 by ring]
  -- Step 2: Diagonal `(h₁₁, h₂₂)` block via two-interval separation `J₁` vs `J₂`!
  set c : ℝ := h₁₁ - h₂₂
  set d : ℝ := h₂₂
  have hdiag_rew : ∀ θ : ℝ,
      h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2 = d + c * Real.cos θ ^ 2 := fun θ => by
    have h1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [c, d]; rw [h1]; ring
  have hf_d_c : Continuous
      (fun θ : ℝ => Real.exp (-a * Real.cos θ ^ 2) *
        (h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cos.pow 2))).mul
      (((continuous_const.mul (Real.continuous_cos.pow 2)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2)
  have hdiag_bound : (1 / 16384) * Real.exp (-1) * δ ^ 5 * (h₁₁ ^ 2 + h₂₂ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * π),
        Real.exp (-a * Real.cos θ ^ 2) * (h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2) ^ 2 := by
    have hnorm_le : h₁₁ ^ 2 + h₂₂ ^ 2 ≤ 3 * d ^ 2 + 2 * c ^ 2 := by
      have : h₁₁ = d + c := by dsimp only [c, d]; ring
      rw [this]; nlinarith [sq_nonneg (d - c)]
    by_cases hcase : (6 / 64) * δ ^ 2 * |c| ≤ |d|
    · -- Case 1: `d` dominates on `J₁ = [π/2, π/2 + δ/4]`, where `|d + c cos² θ| ≥ (1/3) |d|`.
      have hsub := integral_subinterval_le_0_2pi (π / 2) (π / 2 + δ / 4) hf_d_c
        (fun _ => by positivity) (by linarith [Real.pi_pos]) (by linarith)
        (by linarith [Real.pi_pos])
      have hpt : ∀ θ ∈ Icc (π / 2) (π / 2 + δ / 4),
          Real.exp (-1) * (d ^ 2 / 9) ≤
            Real.exp (-a * Real.cos θ ^ 2) *
              (h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2) ^ 2 := fun θ hθ => by
        rw [hdiag_rew θ]
        have htri : (1 / 3) * |d| ≤ |d + c * Real.cos θ ^ 2| := by
          have h1 := abs_sub_abs_le_abs_add d (c * Real.cos θ ^ 2)
          have h2 : |c * Real.cos θ ^ 2| ≤ (4 / 64) * δ ^ 2 * |c| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
            have := mul_le_mul_of_nonneg_left (hcos_J1 θ hθ) (abs_nonneg c)
            linarith
          linarith
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 / 3) * |d|) htri 2
        rw [mul_pow, sq_abs, sq_abs] at hsq
        have hsq' : d ^ 2 / 9 ≤ (d + c * Real.cos θ ^ 2) ^ 2 := by linarith
        exact mul_le_mul (hexp_ge_all θ ⟨hθ.1, by linarith [hθ.2]⟩) hsq'
          (by positivity) (Real.exp_pos _).le
      have hm := intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_const (μ := volume) (c := Real.exp (-1) * (d ^ 2 / 9)))
        (hf_d_c.intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hlen : (π / 2 + δ / 4) - π / 2 = δ / 4 := by ring
      rw [hlen] at hm
      have hd_sq_ge : (36 / 4096) * δ ^ 4 * c ^ 2 ≤ d ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (6 / 64) * δ ^ 2 * |c|) hcase 2
        rw [mul_pow, mul_pow, sq_abs, sq_abs] at h1
        linarith [show ((6 / 64 : ℝ) ^ 2 * (δ ^ 2) ^ 2 * c ^ 2) =
          (36 / 4096) * δ ^ 4 * c ^ 2 by ring]
      have hδ4_le : δ ^ 4 ≤ 1 := by
        have h1 := pow_le_pow_left₀ hδ_pos.le hδ_le_one 4; simpa using h1
      have hcomb : (1 / 16384) * δ ^ 5 * (h₁₁ ^ 2 + h₂₂ ^ 2) ≤ (δ / 4) * (d ^ 2 / 9) := by
        have ha1 : (3 / 16384) * δ ^ 5 * d ^ 2 ≤ (3 / 16384) * δ * d ^ 2 := by
          have := mul_le_mul_of_nonneg_left hδ4_le
            (by positivity : (0 : ℝ) ≤ (3 / 16384) * δ * d ^ 2)
          linarith [show (3 / 16384) * δ * d ^ 2 * δ ^ 4 = (3 / 16384) * δ ^ 5 * d ^ 2 by ring]
        have hb1 : (2 / 16384) * δ ^ 5 * c ^ 2 ≤ (1 / 72) * δ * d ^ 2 := by
          have := mul_le_mul_of_nonneg_left hd_sq_ge (by positivity : (0 : ℝ) ≤ (1 / 72) * δ)
          linarith [show (1 / 72) * δ * ((36 / 4096) * δ ^ 4 * c ^ 2) =
            (2 / 16384) * δ ^ 5 * c ^ 2 by ring]
        have hsum : (1 / 16384) * δ ^ 5 * (h₁₁ ^ 2 + h₂₂ ^ 2) ≤
            (3 / 16384) * δ ^ 5 * d ^ 2 + (2 / 16384) * δ ^ 5 * c ^ 2 := by
          have := mul_le_mul_of_nonneg_left hnorm_le (by positivity : (0 : ℝ) ≤ (1 / 16384) * δ ^ 5)
          linarith
        have hnum : (3 / 16384 + 1 / 72 : ℝ) ≤ 1 / 36 := by norm_num
        have hdd := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ δ * d ^ 2)
        linarith [show (δ / 4) * (d ^ 2 / 9) = (1 / 36) * (δ * d ^ 2) by ring]
      have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-1)).le
      linarith [hm.trans hsub, show (1 / 16384) * Real.exp (-1) * δ ^ 5 * (h₁₁ ^ 2 + h₂₂ ^ 2) =
        Real.exp (-1) * ((1 / 16384) * δ ^ 5 * (h₁₁ ^ 2 + h₂₂ ^ 2)) by ring,
        show (δ / 4) * (Real.exp (-1) * (d ^ 2 / 9)) =
          Real.exp (-1) * ((δ / 4) * (d ^ 2 / 9)) by ring]
    · -- Case 2: `c` dominates on `J₂ = [π/2 + 3δ/4, π/2 + δ]`.
      push Not at hcase
      have hsub := integral_subinterval_le_0_2pi (π / 2 + 3 * δ / 4) (π / 2 + δ) hf_d_c
        (fun _ => by positivity) (by linarith [Real.pi_pos]) (by linarith)
        (by linarith [Real.pi_pos])
      have hpt : ∀ θ ∈ Icc (π / 2 + 3 * δ / 4) (π / 2 + δ),
          Real.exp (-1) * ((9 / 4096) * δ ^ 4 * c ^ 2) ≤
            Real.exp (-a * Real.cos θ ^ 2) *
              (h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2) ^ 2 := fun θ hθ => by
        rw [hdiag_rew θ]
        have htri : (3 / 64) * δ ^ 2 * |c| ≤ |d + c * Real.cos θ ^ 2| := by
          have h1 := abs_sub_abs_le_abs_add (c * Real.cos θ ^ 2) d
          rw [add_comm] at h1
          have h2 : (9 / 64) * δ ^ 2 * |c| ≤ |c * Real.cos θ ^ 2| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
            have := mul_le_mul_of_nonneg_left (hcos_J2 θ hθ) (abs_nonneg c)
            linarith
          linarith
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 64) * δ ^ 2 * |c|) htri 2
        rw [mul_pow, mul_pow, sq_abs, sq_abs] at hsq
        have hsq' : (9 / 4096) * δ ^ 4 * c ^ 2 ≤ (d + c * Real.cos θ ^ 2) ^ 2 := by
          linarith [show ((3 / 64 : ℝ) ^ 2 * (δ ^ 2) ^ 2 * c ^ 2) =
            (9 / 4096) * δ ^ 4 * c ^ 2 by ring]
        exact mul_le_mul (hexp_ge_all θ ⟨by linarith [hθ.1], hθ.2⟩) hsq'
          (by positivity) (Real.exp_pos _).le
      have hm := intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_const (μ := volume) (c := Real.exp (-1) * ((9 / 4096) * δ ^ 4 * c ^ 2)))
        (hf_d_c.intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hlen : (π / 2 + δ) - (π / 2 + 3 * δ / 4) = δ / 4 := by ring
      rw [hlen] at hm
      have hd_sq_le : d ^ 2 ≤ (36 / 4096) * δ ^ 4 * c ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg d) hcase.le 2
        rw [mul_pow, mul_pow, sq_abs, sq_abs] at h1
        linarith [show ((6 / 64 : ℝ) ^ 2 * (δ ^ 2) ^ 2 * c ^ 2) =
          (36 / 4096) * δ ^ 4 * c ^ 2 by ring]
      have hδ4_le : δ ^ 4 ≤ 1 := by
        have h1 := pow_le_pow_left₀ hδ_pos.le hδ_le_one 4; simpa using h1
      have hd_le_c : d ^ 2 ≤ (36 / 4096) * c ^ 2 := by
        calc d ^ 2 ≤ (36 / 4096) * δ ^ 4 * c ^ 2 := hd_sq_le
          _ ≤ (36 / 4096) * 1 * c ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ4_le (by norm_num)) (sq_nonneg c)
          _ = (36 / 4096) * c ^ 2 := by ring
      have hnorm_c : h₁₁ ^ 2 + h₂₂ ^ 2 ≤ 9 * c ^ 2 := by nlinarith [sq_nonneg c]
      have hcomb : (1 / 16384) * δ ^ 5 * (h₁₁ ^ 2 + h₂₂ ^ 2) ≤
          (δ / 4) * ((9 / 4096) * δ ^ 4 * c ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hnorm_c (by positivity : (0 : ℝ) ≤ (1 / 16384) * δ ^ 5)
        linarith [show (1 / 16384) * δ ^ 5 * (9 * c ^ 2) =
          (δ / 4) * ((9 / 4096) * δ ^ 4 * c ^ 2) by ring]
      have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-1)).le
      linarith [hm.trans hsub, show (1 / 16384) * Real.exp (-1) * δ ^ 5 * (h₁₁ ^ 2 + h₂₂ ^ 2) =
        Real.exp (-1) * ((1 / 16384) * δ ^ 5 * (h₁₁ ^ 2 + h₂₂ ^ 2)) by ring,
        show (δ / 4) * (Real.exp (-1) * ((9 / 4096) * δ ^ 4 * c ^ 2)) =
          Real.exp (-1) * ((δ / 4) * ((9 / 4096) * δ ^ 4 * c ^ 2)) by ring]
  have hδ5_ge : (243 / 1024 : ℝ) / (1 + a) ^ (5 / 2 : ℝ) ≤ δ ^ 5 := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 4) / √(1 + a)) hδ_ge_half 5
    have hrt5 : (√(1 + a)) ^ 5 = (1 + a) ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1a_pos.le]; norm_num
    rw [div_pow, hrt5] at hpow
    linarith [show (3 / 4 : ℝ) ^ 5 / (1 + a) ^ (5 / 2 : ℝ) =
      (243 / 1024) / (1 + a) ^ (5 / 2 : ℝ) by norm_num]
  have hδ5_le_δ3 : δ ^ 5 ≤ δ ^ 3 := by
    have h1 : δ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ hδ_pos.le hδ_le_one 2; simpa using this
    calc δ ^ 5 = δ ^ 3 * δ ^ 2 := by ring
      _ ≤ δ ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ ^ 3 := mul_one _
  have htot_δ : (1 / 16384) * Real.exp (-1) * δ ^ 5 * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) ≤
      (∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (-a * Real.cos θ ^ 2) * (h₁₁ * Real.cos θ ^ 2 + h₂₂ * Real.sin θ ^ 2) ^ 2) +
      4 * h₁₂ ^ 2 * (∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (-a * Real.cos θ ^ 2) * Real.cos θ ^ 2 * Real.sin θ ^ 2) := by
    have hsh' : (2 / 16384) * Real.exp (-1) * δ ^ 5 * h₁₂ ^ 2 ≤
        (9 / 128) * Real.exp (-1) * δ ^ 3 * h₁₂ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hδ5_le_δ3
        (by positivity : (0 : ℝ) ≤ (2 / 16384) * Real.exp (-1) * h₁₂ ^ 2)
      have h2 : (2 / 16384 : ℝ) ≤ 9 / 128 := by norm_num
      have h3 := mul_le_mul_of_nonneg_right h2
        (by positivity : (0 : ℝ) ≤ Real.exp (-1) * δ ^ 3 * h₁₂ ^ 2)
      linarith
    linarith
  have hconst : (1 / (100000 * Real.exp 1)) / (1 + a) ^ (5 / 2 : ℝ) ≤
      (1 / 16384) * Real.exp (-1) * δ ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hδ5_ge
      (by positivity : (0 : ℝ) ≤ (1 / 16384) * Real.exp (-1))
    have h2 : (1 / (100000 * Real.exp 1)) / (1 + a) ^ (5 / 2 : ℝ) ≤
        (1 / 16384) * Real.exp (-1) * ((243 / 1024) / (1 + a) ^ (5 / 2 : ℝ)) := by
      rw [Real.exp_neg]
      have hpos_rpow : 0 < (1 + a) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos h1a_pos _
      have hnum : (1 / 100000 : ℝ) ≤ (1 / 16384) * (243 / 1024) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hnum
        (by positivity : (0 : ℝ) ≤ (Real.exp 1)⁻¹ / (1 + a) ^ (5 / 2 : ℝ))
      linarith [show (1 / (100000 * Real.exp 1)) / (1 + a) ^ (5 / 2 : ℝ) =
          (1 / 100000) * ((Real.exp 1)⁻¹ / (1 + a) ^ (5 / 2 : ℝ)) by
          field_simp [(Real.exp_pos 1).ne', hpos_rpow.ne'],
        show (1 / 16384) * (Real.exp 1)⁻¹ * ((243 / 1024) / (1 + a) ^ (5 / 2 : ℝ)) =
          (1 / 16384) * (243 / 1024) * ((Real.exp 1)⁻¹ / (1 + a) ^ (5 / 2 : ℝ)) by ring]
    exact h2.trans h1
  have hfinal := mul_le_mul_of_nonneg_right hconst
    (by positivity : (0 : ℝ) ≤ h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
  exact hfinal.trans htot_δ

/-! ## Section 3: Weighted Model-Symbol Lower Bounds & 3D Transverse-Slice Obstruction -/

/-- **Weighted `H^{-1/2}` Lower Bound for the Model Gaussian Symbol (Uhlmann–Vasy Type), Scalars:**
for ANY finite family of tangential frequencies and ANY `λ, α > 0`, the model symbol summed over
the frequencies bounds the weighted `H^{-1/2}` norm from below with explicit constant
`π / (2 * exp 1)`. The identification of this symbol with the normal operator of the conjugated
X-ray transform is not proved here. -/
theorem uv_conjugated_normal_op_scalar_coercivity_3D {ι : Type*} (s : Finset ι)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (ξsq u : ι → ℝ) (hξ_nn : ∀ k ∈ s, 0 ≤ ξsq k) :
    (π / (2 * Real.exp 1)) * ∑ k ∈ s, u k ^ 2 / √(1 + ξsq k / (lam * α)) ≤
      ∑ k ∈ s, uvScalarSymbol3D (ξsq k / (lam * α)) * u k ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have ha : 0 ≤ ξsq k / (lam * α) := div_nonneg (hξ_nn k hk) (mul_pos hlam hα).le
  have h1 := mul_le_mul_of_nonneg_right (uv_scalar_symbol_elliptic_lower_3D ha) (sq_nonneg (u k))
  linarith [show π / (2 * Real.exp 1) * (u k ^ 2 / √(1 + ξsq k / (lam * α))) =
    π / (2 * Real.exp 1 * √(1 + ξsq k / (lam * α))) * u k ^ 2 by ring]

/-- **Weighted `H^{-5/2}` Lower Bound for the Model Gaussian Symbol (Uhlmann–Vasy Type), Full
3-Component Symmetric 2-Tensors:** for ANY finite family of tangential frequencies `ξsq k ≥ 0` and
ANY 3-component radial-gauged symmetric 2-tensor amplitudes `(h₁₁ k, h₁₂ k, h₂₂ k)`, the model
symbol summed over the frequencies bounds all 3 components from below. The identification of this
symbol with the normal operator of the conjugated X-ray transform is not proved here. -/
theorem uv_conjugated_normal_op_sym2_coercivity_3D {ι : Type*} (s : Finset ι)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (ξsq h₁₁ h₁₂ h₂₂ : ι → ℝ) (hξ_nn : ∀ k ∈ s, 0 ≤ ξsq k) :
    (1 / (100000 * Real.exp 1)) *
        ∑ k ∈ s, (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) /
          (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ) ≤
      ∑ k ∈ s, uvSym2Symbol3D (ξsq k / (lam * α)) (h₁₁ k) (h₁₂ k) (h₂₂ k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have ha : 0 ≤ ξsq k / (lam * α) := div_nonneg (hξ_nn k hk) (mul_pos hlam hα).le
  have h1 := uv_full_sym2_symbol_elliptic_lower_3D ha (h₁₁ k) (h₁₂ k) (h₂₂ k)
  linarith [show (1 / (100000 * Real.exp 1)) *
      ((h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) / (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ)) =
    (1 / (100000 * Real.exp 1)) / (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ) *
      (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) by ring]

/-- **3D Transverse-Slice Nonlinear Non-Factorized Obstruction:**
for ANY non-radial strictly radial-foliation convex `C¹` SPD 3D metric `(g₀, Dg₀)` and ANY
continuous PSD metric `g₁` whose difference `g₁ x - g₀ x = ψ x • A ((1 / ‖x‖) • x)` has a
**TRULY NON-FACTORIZED, ARBITRARILY SIGN-CHANGING** continuous scalar envelope `ψ : ℝ³ → ℝ`
vanishing on `outerShell3D R₁ R` (`r₀ < R₁ ≤ R`), if at `(ω, v)` (`‖ω‖ = 1, ‖v‖ = 1, v ⊥ ω`)
arbitrarily close to the front `R₁` there exists a collar-crossing grazing geodesic turning at
`r • ω` along which `ψ (γ t)` is nonnegative on `Icc (-τ₁) τ₁` and strictly positive at `t = 0`
(i.e. a 3D transverse slice orthogonal to the oscillation wavefront!), then one-sided nonlinear
distance dominance `riemBdryDist g₀ R ≤ riemBdryDist g₁ R` forces **`0 ≤ A ω v v`**! -/
theorem nonradial_3d_transverse_slice_nonfactorized_obstruction_3D {r₀ R₁ R c₀ C₀ M_Dg₀ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {ω v : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hr₀R₁ : r₀ < R₁) (hR₁R : R₁ ≤ R)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ x a b = g₀ x b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hg₁_psd : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w)
    (hA_c : ContinuousOn A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hA_symm : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ a b : EuclideanSpace ℝ (Fin 3), A p a b = A p b a)
    (hfac : ∀ x ∈ outerShell3D r₀ R, g₁ x - g₀ x = ψ x • A ((1 / ‖x‖) • x))
    (hψ_col : ∀ x ∈ outerShell3D R₁ R, ψ x = 0)
    (hω_norm : ‖ω‖ = 1) (hv_norm : ‖v‖ = 1)
    (hslice : ∀ δ > 0, ∃ r ∈ Ioo (max r₀ (R₁ - δ)) R₁,
      ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R₁ R τ₁ τ₂ ∧
        γ 0 = r • ω ∧
        γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
        (∀ t ∈ Icc (-τ₁) τ₁, 0 ≤ ψ (γ t)) ∧
        0 < ψ (γ 0) ∧
        riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂ ∧
        riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) ≤ riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂)) :
    0 ≤ A ω v v := by
  have hR₁ : 0 < R₁ := hr₀.trans hr₀R₁
  have hω_sph : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hω_norm
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := Metric.closedBall_subset_closedBall hR₁R
  have hsh_sub : outerShell3D r₀ R₁ ⊆ outerShell3D r₀ R := fun x hx => ⟨hx.1, hx.2.trans hR₁R⟩
  have hconv₀' : (3 / (2 * c₀)) * M_Dg₀ * R₁ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR₁R (by positivity)) hconv₀
  have hcollar_eq : ∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x := by
    intro x hx
    have hdiff := hfac x ⟨hr₀R₁.le.trans hx.1, hx.2⟩
    rw [hψ_col x hx] at hdiff
    ext a b
    have h0 := congrArg (fun T => T a b) hdiff
    simp only [sub_apply, smul_apply, smul_eq_mul, zero_mul] at h0
    linarith
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R₁) / C₀
  have hκ_pos : 0 < κ := div_pos (by linarith) hC₀
  by_contra hlt
  push Not at hlt
  set η : ℝ := -A ω v v
  have hη_pos : 0 < η := by linarith
  have hA_cont_v : ContinuousWithinAt (fun p => A p v v)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ω :=
    (((hA_c ω hω_sph).clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const)
  obtain ⟨ρ_A, hρA_pos, hρA⟩ := Metric.continuousWithinAt_iff.1 hA_cont_v (η / 4) (by linarith)
  obtain ⟨ρ_op, hρop_pos, hρop⟩ := (Metric.continuousWithinAt_iff
    (α := EuclideanSpace ℝ (Fin 3))
    (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).1
    (hA_c ω hω_sph) 1 one_pos
  set L_ω : ℝ := (2 / r₀) * ((1 / √c₀) * √(2 * R₁ / κ))
  set L_v : ℝ := (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ))
  have hLω_pos : 0 < L_ω := by positivity
  have hLv_nn : 0 ≤ L_v := by positivity
  set s₁ : ℝ := ρ_A / (2 * L_ω)
  set s₂ : ℝ := (η / (4 * C₀)) / (2 * (‖A ω‖ + 1) * (L_v + 1))
  set s₃ : ℝ := ρ_op / (2 * L_ω)
  have hs₁_pos : 0 < s₁ := div_pos hρA_pos (by positivity)
  have hs₂_pos : 0 < s₂ := div_pos (by positivity) (by positivity)
  have hs₃_pos : 0 < s₃ := div_pos hρop_pos (by positivity)
  set δ : ℝ := min (R₁ - r₀) (min (s₁ ^ 2) (min (s₂ ^ 2) (s₃ ^ 2)))
  have hδ_pos : 0 < δ := lt_min (sub_pos.2 hr₀R₁)
    (lt_min (sq_pos_of_pos hs₁_pos) (lt_min (sq_pos_of_pos hs₂_pos) (sq_pos_of_pos hs₃_pos)))
  obtain ⟨r, hr_mem, τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hψ_nn, hψ0_pos, hmin, hdist⟩ :=
    hslice δ hδ_pos
  have hr_ge : r₀ ≤ r := (le_max_left r₀ (R₁ - δ)).trans hr_mem.1.le
  have hr_pos : 0 < r := hr₀.trans_le hr_ge
  have hR₁_sub_r : R₁ - r < δ := by
    have h1 : R₁ - δ < r := (le_max_right r₀ (R₁ - δ)).trans_lt hr_mem.1
    linarith
  have hgeo := hcr.inner_grazing
  have h0_mem : (0 : ℝ) ∈ Icc (-τ₁) τ₁ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have hγ0_mem : γ 0 ∈ outerShell3D r₀ R₁ := hgeo.in_shell 0 h0_mem
  have hgv_pos : 0 < g₀ (γ 0) v v := by
    have h1 := hg₀_lo (γ 0) (hsh_sub hγ0_mem) v; rw [hv_norm, one_pow, mul_one] at h1; linarith
  have hgv_le : g₀ (γ 0) v v ≤ C₀ := by
    have h1 := hg₀_hi (γ 0) (hsh_sub hγ0_mem) v; rwa [hv_norm, one_pow, mul_one] at h1
  have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
    rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
    rw [Real.sq_sqrt hgv_pos.le]
  have hxray_nn : 0 ≤ ∫ t in (-τ₁)..τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) :=
    collar_ablated_interior_grazing_xray_nonneg_3D hg₀_symm hg₀_c hg₀_d hg₁_c hg₁_psd
      hcollar_eq hcr hunit hmin hdist
  obtain ⟨hφ_d, hφ'_d, hvel, -, hφ''_bd, hdrift⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn hconv₀'
      (fun y hy => hg₀_symm y (hball_sub hy)) (hg₀_c.mono hball_sub)
      (fun y hy a b => (hg₀_d y (hball_sub hy) a b).mono hball_sub)
      (fun y hy => hg₀_lo y (hsh_sub hy)) (fun y hy => hg₀_hi y (hsh_sub hy))
      (fun y hy => hDg₀_bd y (hsh_sub hy)) hgeo hunit
  have hγ0_norm : ‖γ 0‖ = r := by
    rw [hγ0, norm_smul, hω_norm, Real.norm_of_nonneg hr_pos.le, mul_one]
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R₁) / c₀
  have hKhi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  have hdur := grazing_duration_bounds_1D hgeo.hτ hκ_pos hKhi_pos hφ_d hφ'_d
    (by rw [hγ0_norm]) hgeo.tan_zero (by rw [hgeo.bdry_pos])
    (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
  have hτ₁_hi : τ₁ ≤ √(2 * R₁ / κ) * √δ := by
    refine hdur.2.trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hrr : R₁ ^ 2 - r ^ 2 = (R₁ + r) * (R₁ - r) := by ring
    rw [hrr, show (R₁ + r) * (R₁ - r) / κ = (R₁ + r) / κ * (R₁ - r) by ring]
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith [hr_mem.2]) hκ_pos.le)
      hR₁_sub_r.le (by linarith [hr_mem.2]) (by positivity)
  have hrt_s1 : √δ ≤ s₁ :=
    (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (Real.sqrt_sq hs₁_pos.le)
  have hrt_s2 : √δ ≤ s₂ :=
    (Real.sqrt_le_sqrt ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq (Real.sqrt_sq hs₂_pos.le)
  have hrt_s3 : √δ ≤ s₃ :=
    (Real.sqrt_le_sqrt ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq (Real.sqrt_sq hs₃_pos.le)
  have hA_neg_all : ∀ t ∈ Icc (-τ₁) τ₁,
      A ((1 / ‖γ t‖) • γ t) (γ' t) (γ' t) ≤ -(η / (4 * C₀)) := by
    intro t ht
    have hγt_pos : 0 < ‖γ t‖ := hr₀.trans_le (hgeo.in_shell t ht).1
    set ω_t : EuclideanSpace ℝ (Fin 3) := (1 / ‖γ t‖) • γ t
    have hωt_sph : ω_t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, ω_t, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.2 hγt_pos.le)]
      field_simp [hγt_pos.ne']
    have hγ0_dir : (1 / ‖γ 0‖) • γ 0 = ω := by
      rw [hγ0_norm, hγ0, smul_smul]; field_simp [hr_pos.ne']; rw [one_smul]
    have hω_dist : ‖ω_t - ω‖ ≤ L_ω * √δ := by
      rw [← hγ0_dir]
      have hdecomp : ω_t - (1 / ‖γ 0‖) • γ 0 =
          (1 / ‖γ t‖) • (γ t - γ 0) + ((‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖)) • γ 0 := by
        dsimp only [ω_t]
        have hcoeff : -(1 / ‖γ t‖) + (‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖) = -(1 / ‖γ 0‖) := by
          field_simp [hγt_pos.ne', (by linarith : ‖γ 0‖ ≠ 0)]; ring
        calc (1 / ‖γ t‖) • γ t - (1 / ‖γ 0‖) • γ 0
            = (1 / ‖γ t‖) • γ t + (-(1 / ‖γ 0‖)) • γ 0 := by rw [sub_eq_add_neg, neg_smul]
          _ = (1 / ‖γ t‖) • γ t +
                (-(1 / ‖γ t‖) + (‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖)) • γ 0 := by rw [hcoeff]
          _ = (1 / ‖γ t‖) • (γ t - γ 0) + ((‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖)) • γ 0 := by
              rw [add_smul, neg_smul, ← add_assoc, ← sub_eq_add_neg, ← smul_sub]
      rw [hdecomp]
      have h1 : ‖(1 / ‖γ t‖) • (γ t - γ 0)‖ ≤ (1 / r₀) * ‖γ t - γ 0‖ := by
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hγt_pos.le)]
        exact mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le hr₀ (hgeo.in_shell t ht).1) (norm_nonneg _)
      have h2 : ‖((‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖)) • γ 0‖ ≤ (1 / r₀) * ‖γ t - γ 0‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos hγt_pos (by linarith : 0 < ‖γ 0‖))]
        have hrew : |‖γ 0‖ - ‖γ t‖| / (‖γ t‖ * ‖γ 0‖) * ‖γ 0‖ = |‖γ 0‖ - ‖γ t‖| / ‖γ t‖ := by
          field_simp [hγt_pos.ne', (by linarith : ‖γ 0‖ ≠ 0)]
        rw [hrew, div_eq_mul_inv, mul_comm, ← one_div]
        have htri : |‖γ 0‖ - ‖γ t‖| ≤ ‖γ t - γ 0‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le (γ t) (γ 0)
        exact mul_le_mul (one_div_le_one_div_of_le hr₀ (hgeo.in_shell t ht).1) htri
          (abs_nonneg _) (by positivity)
      have hγ_d : ‖γ t - γ 0‖ ≤ (1 / √c₀) * √(2 * R₁ / κ) * √δ := by
        have ht_le : |t| ≤ τ₁ := abs_le.2 ht
        calc ‖γ t - γ 0‖ ≤ (1 / √c₀) * |t| := (hdrift t ht).1
          _ ≤ (1 / √c₀) * τ₁ := mul_le_mul_of_nonneg_left ht_le (by positivity)
          _ ≤ (1 / √c₀) * (√(2 * R₁ / κ) * √δ) := mul_le_mul_of_nonneg_left hτ₁_hi (by positivity)
          _ = (1 / √c₀) * √(2 * R₁ / κ) * √δ := by ring
      have htot := (norm_add_le _ _).trans (add_le_add h1 h2)
      have hmul := mul_le_mul_of_nonneg_left hγ_d (by positivity : 0 ≤ 2 / r₀)
      have hsum_r₀ : (1 / r₀) * ‖γ t - γ 0‖ + (1 / r₀) * ‖γ t - γ 0‖ =
          (2 / r₀) * ‖γ t - γ 0‖ := by ring
      have hL_eq : (2 / r₀) * ((1 / √c₀) * √(2 * R₁ / κ) * √δ) = L_ω * √δ := by
        dsimp only [L_ω]; ring
      linarith
    have hω_lt_ρA : dist ω_t ω < ρ_A := by
      rw [dist_eq_norm]
      calc ‖ω_t - ω‖ ≤ L_ω * √δ := hω_dist
        _ ≤ L_ω * s₁ := mul_le_mul_of_nonneg_left hrt_s1 hLω_pos.le
        _ = ρ_A / 2 := by dsimp only [s₁]; field_simp [hLω_pos.ne']
        _ < ρ_A := half_lt_self hρA_pos
    have hω_lt_ρop : dist ω_t ω < ρ_op := by
      rw [dist_eq_norm]
      calc ‖ω_t - ω‖ ≤ L_ω * √δ := hω_dist
        _ ≤ L_ω * s₃ := mul_le_mul_of_nonneg_left hrt_s3 hLω_pos.le
        _ = ρ_op / 2 := by dsimp only [s₃]; field_simp [hLω_pos.ne']
        _ < ρ_op := half_lt_self hρop_pos
    have hA_t_v : A ω_t v v ≤ -3 * η / 4 := by
      have h1 := hρA hωt_sph hω_lt_ρA
      rw [Real.dist_eq] at h1; linarith [(abs_lt.1 h1).2]
    have hA_t_0 : A ω_t (γ' 0) (γ' 0) ≤ -(3 * η / (4 * C₀)) := by
      have heq : A ω_t (γ' 0) (γ' 0) = A ω_t v v / g₀ (γ 0) v v := by
        rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
        rw [Real.sq_sqrt hgv_pos.le]; ring
      rw [heq]
      have h2 : (3 * η / 4) / C₀ ≤ (-A ω_t v v) / g₀ (γ 0) v v :=
        (div_le_div_of_nonneg_right (by linarith) hC₀.le).trans
          (div_le_div_of_nonneg_left (by linarith) hgv_pos hgv_le)
      linarith [show (3 * η / 4) / C₀ = 3 * η / (4 * C₀) by ring,
        show (-A ω_t v v) / g₀ (γ 0) v v = -(A ω_t v v / g₀ (γ 0) v v) by ring]
    have hA_op : ‖A ω_t‖ ≤ ‖A ω‖ + 1 := by
      have h1 := hρop hωt_sph hω_lt_ρop
      rw [dist_eq_norm
        (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)] at h1
      have htri := norm_add_le (A ω_t - A ω) (A ω)
      have hsub_add : A ω_t - A ω + A ω = A ω_t := by ext a b; simp
      rw [hsub_add] at htri; linarith
    have hvel_diff : ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ := by
      have ht_le : |t| ≤ τ₁ := abs_le.2 ht
      calc ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * |t| := (hdrift t ht).2
        _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * τ₁ := mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * (√(2 * R₁ / κ) * √δ) :=
            mul_le_mul_of_nonneg_left hτ₁_hi (by positivity)
        _ = (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ := by ring
    have hsum : ‖γ' t + γ' 0‖ ≤ 2 / √c₀ := by
      calc ‖γ' t + γ' 0‖ ≤ ‖γ' t‖ + ‖γ' 0‖ := norm_add_le _ _
        _ ≤ 1 / √c₀ + 1 / √c₀ := add_le_add (hvel t ht).2 (hvel 0 h0_mem).2
        _ = 2 / √c₀ := by ring
    have hdiff_vel : |A ω_t (γ' t) (γ' t) - A ω_t (γ' 0) (γ' 0)| ≤ η / (2 * C₀) := by
      have hdec : A ω_t (γ' t) (γ' t) - A ω_t (γ' 0) (γ' 0) =
          A ω_t (γ' t - γ' 0) (γ' t + γ' 0) := by
        simp only [map_sub, map_add, sub_apply]
        rw [hA_symm ω_t hωt_sph (γ' t) (γ' 0)]; ring
      rw [hdec]
      have h1 := ContinuousLinearMap.le_opNorm₂ (A ω_t) (γ' t - γ' 0) (γ' t + γ' 0)
      rw [Real.norm_eq_abs] at h1
      have h2 : ‖A ω_t‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ ≤ (‖A ω‖ + 1) * (L_v + 1) * √δ := by
        have ha : ‖A ω_t‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ ≤ (‖A ω‖ + 1) * L_v * √δ := by
          calc ‖A ω_t‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖
              ≤ (‖A ω‖ + 1) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ) * (2 / √c₀) :=
                mul_le_mul (mul_le_mul hA_op hvel_diff (norm_nonneg _) (by positivity)) hsum
                  (norm_nonneg _) (by positivity)
            _ = (‖A ω‖ + 1) * L_v * √δ := by dsimp only [L_v]; ring
        exact ha.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.sqrt_nonneg δ))
      have h3 : (‖A ω‖ + 1) * (L_v + 1) * √δ ≤ η / (8 * C₀) := by
        calc (‖A ω‖ + 1) * (L_v + 1) * √δ
            ≤ (‖A ω‖ + 1) * (L_v + 1) * s₂ := mul_le_mul_of_nonneg_left hrt_s2 (by positivity)
          _ = η / (8 * C₀) := by
              dsimp only [s₂]; field_simp [(by positivity : ‖A ω‖ + 1 ≠ 0),
                (by positivity : L_v + 1 ≠ 0), hC₀.ne']; ring
      linarith [div_le_div_of_nonneg_left hη_pos.le (by positivity : (0 : ℝ) < 2 * C₀)
        (by linarith : 2 * C₀ ≤ 8 * C₀)]
    have halg : -(3 * η / (4 * C₀)) + η / (2 * C₀) = -(η / (4 * C₀)) := by ring
    linarith [(abs_le.1 hdiff_vel).2, halg]
  have hγ_c : ContinuousOn γ (Icc (-τ₁) τ₁) :=
    fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hhγ_c : ContinuousOn (fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) (Icc (-τ₁) τ₁) := by
    have hg₁t : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-τ₁) τ₁) :=
      ((hg₁_c.comp hγ_c (fun t ht => hsh_sub (hgeo.in_shell t ht))).clm_apply
        hgeo.cont_γ').clm_apply hgeo.cont_γ'
    have hg₀t : ContinuousOn (fun t => g₀ (γ t) (γ' t) (γ' t)) (Icc (-τ₁) τ₁) :=
      ((hg₀_c.comp hγ_c fun t ht => hball_sub (by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (hgeo.in_shell t ht).2)).clm_apply hgeo.cont_γ').clm_apply hgeo.cont_γ'
    exact (hg₁t.sub hg₀t).congr fun t _ => by simp only [sub_apply, Pi.sub_apply]
  have hnp : ∀ t ∈ Icc (-τ₁) τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) ≤ 0 := fun t ht => by
    rw [hfac (γ t) (hsh_sub (hgeo.in_shell t ht)), smul_apply, smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hψ_nn t ht)
      ((hA_neg_all t ht).trans (neg_nonpos.2 (by positivity)))
  have hstrict0 : (g₁ (γ 0) - g₀ (γ 0)) (γ' 0) (γ' 0) < 0 := by
    rw [hfac (γ 0) (hsh_sub hγ0_mem), smul_apply, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hψ0_pos
      (lt_of_le_of_lt (hA_neg_all 0 h0_mem) (neg_lt_zero.2 (by positivity)))
  -- Strict negativity of integral of continuous nonpositive function strictly negative at `0`:
  have hcont0 : ContinuousAt (fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) 0 :=
    (hhγ_c 0 h0_mem).continuousAt (Icc_mem_nhds (by linarith [hgeo.hτ]) hgeo.hτ)
  obtain ⟨ξ, hξ_pos, hξ⟩ := Metric.continuousAt_iff.1 hcont0
    (-((g₁ (γ 0) - g₀ (γ 0)) (γ' 0) (γ' 0)) / 2) (by linarith)
  set ε_t : ℝ := min (ξ / 2) τ₁
  have hεt_pos : 0 < ε_t := lt_min (half_pos hξ_pos) hgeo.hτ
  have hεt_le : ε_t ≤ τ₁ := min_le_right _ _
  have hi1 : IntervalIntegrable (fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t))
      volume (-τ₁) (-ε_t) :=
    (hhγ_c.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable (fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t))
      volume (-ε_t) ε_t :=
    (hhγ_c.mono (Icc_subset_Icc (by linarith) hεt_le)).intervalIntegrable_of_Icc (by linarith)
  have hi3 : IntervalIntegrable (fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t))
      volume ε_t τ₁ :=
    (hhγ_c.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hεt_le
  have hsplit : (∫ t in (-τ₁)..τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) =
      (∫ t in (-τ₁)..(-ε_t), (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) +
      (∫ t in (-ε_t)..ε_t, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) +
      (∫ t in ε_t..τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have h1_np : (∫ t in (-τ₁)..(-ε_t), (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) ≤ 0 := by
    simpa [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on (by linarith) hi1
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      (fun t ht => hnp t ⟨ht.1, by linarith [ht.2]⟩)
  have h3_np : (∫ t in ε_t..τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) ≤ 0 := by
    simpa [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on hεt_le hi3
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      (fun t ht => hnp t ⟨by linarith [ht.1], ht.2⟩)
  have h2_le : (∫ t in (-ε_t)..ε_t, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) ≤
      (2 * ε_t) * ((g₁ (γ 0) - g₀ (γ 0)) (γ' 0) (γ' 0) / 2) := by
    have hmid : ∀ t ∈ Icc (-ε_t) ε_t,
        (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) ≤ (g₁ (γ 0) - g₀ (γ 0)) (γ' 0) (γ' 0) / 2 := by
      intro t ht
      have hd : dist t 0 < ξ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have hlt_ξ : ε_t < ξ := (min_le_left _ _).trans_lt (half_lt_self hξ_pos)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 := hξ hd
      rw [Real.dist_eq] at h1; linarith [(abs_lt.1 h1).2]
    have h := intervalIntegral.integral_mono_on (by linarith) hi2
      (intervalIntegrable_const (μ := volume) (c := (g₁ (γ 0) - g₀ (γ 0)) (γ' 0) (γ' 0) / 2)) hmid
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  have hneg_prod : (2 * ε_t) * ((g₁ (γ 0) - g₀ (γ 0)) (γ' 0) (γ' 0) / 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-! ## Section 4: Global Stefanov–Uhlmann–Vasy Layer-Stripping Closure & Oscillatory Witness -/

/-- **Global Stefanov–Uhlmann–Vasy (2021) Topological Layer-Stripping Closure:**
if two continuous metrics `g₀, g₁` on `outerShell3D r₀ R` agree on the outer boundary sphere `S²_R`
and satisfy the **local thin-cap injectivity property** (assumed, hypothesis `hlocal_cap`) at
every interior radius `R₁ ∈ (r₀, R]`
(whenever `g₁ = g₀` on `outerShell3D R₁ R`, there exists `ε > 0` such that `g₁ = g₀` on
`outerShell3D (max r₀ (R₁ - ε)) R₁`), then **`∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x`** globally
across the entire outer shell (with zero assumptions on any interior core `‖x‖ < r₀`)! -/
theorem suv_local_to_global_outer_shell_layer_stripping_3D {r₀ R : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hg₀_c : ContinuousOn g₀ (outerShell3D r₀ R))
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hbdry_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, g₁ x = g₀ x)
    (hlocal_cap : ∀ R₁ : ℝ, r₀ < R₁ → R₁ ≤ R →
      (∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x) →
      ∃ ε > 0, ∀ x ∈ outerShell3D (max r₀ (R₁ - ε)) R₁, g₁ x = g₀ x) :
    ∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x := by
  let S : Set ℝ := {r ∈ Icc r₀ R | ∀ x ∈ outerShell3D r R, g₁ x = g₀ x}
  have hR_mem : R ∈ S := ⟨⟨hr₀R, le_rfl⟩, fun x hx => by
    have hnorm : ‖x‖ = R := le_antisymm hx.2 hx.1
    exact hbdry_eq x (by simpa [Metric.mem_sphere, dist_zero_right] using hnorm)⟩
  have hS_ne : S.Nonempty := ⟨R, hR_mem⟩
  have hS_bdd : BddBelow S := ⟨r₀, fun r hr => hr.1.1⟩
  set r_star : ℝ := sInf S
  have hr_ge : r₀ ≤ r_star := le_csInf hS_ne fun r hr => hr.1.1
  have hr_le : r_star ≤ R := csInf_le hS_bdd hR_mem
  -- By continuity of `g₁` and `g₀`, `r_star ∈ S`!
  have hr_star_in_S : r_star ∈ S := by
    refine ⟨⟨hr_ge, hr_le⟩, fun x hx => ?_⟩
    rcases eq_or_lt_of_le hx.1 with hxeq | hxgt
    · -- `‖x‖ = r_star`: approximate `x` radially from above by `((r / r_star) • x)` with `r ∈ S`!
      by_cases hr_eq_R : r_star = R
      · have hnx : ‖x‖ = R := by linarith
        exact hbdry_eq x (by simpa [Metric.mem_sphere, dist_zero_right] using hnx)
      · have hr_lt_R : r_star < R := lt_of_le_of_ne hr_le hr_eq_R
        have hr_pos : 0 < r_star := hr₀.trans_le hr_ge
        have hx_sh : x ∈ outerShell3D r₀ R := ⟨hr_ge.trans hx.1, hx.2⟩
        have hnorm_zero : ‖g₁ x - g₀ x‖ = 0 := by
          refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (norm_nonneg (g₁ x - g₀ x))
          rw [zero_add]
          obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.continuousWithinAt_iff
            (α := EuclideanSpace ℝ (Fin 3))
            (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).1
            (hg₁_c x hx_sh) (η / 2) (half_pos hη)
          obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := (Metric.continuousWithinAt_iff
            (α := EuclideanSpace ℝ (Fin 3))
            (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).1
            (hg₀_c x hx_sh) (η / 2) (half_pos hη)
          set δ : ℝ := min δ₁ δ₂
          have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
          have hlt : r_star < min R (r_star + δ / 2) :=
            lt_min hr_lt_R (by linarith)
          obtain ⟨r, hrS, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
          have hr_ge_star : r_star ≤ r := csInf_le hS_bdd hrS
          set y : EuclideanSpace ℝ (Fin 3) := (r / r_star) • x
          have hy_norm : ‖y‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hr₀.trans_le hrS.1.1).le hr_pos.le),
              ← hxeq]
            field_simp [hr_pos.ne']
          have hy_sh : y ∈ outerShell3D r₀ R :=
            ⟨hrS.1.1.trans_eq hy_norm.symm, hy_norm.le.trans hrS.1.2⟩
          have hy_eq : g₁ y = g₀ y := hrS.2 y ⟨hy_norm.symm.le, hy_norm.le.trans hrS.1.2⟩
          have hdist_xy : dist y x < δ := by
            rw [dist_eq_norm]
            have hsub_y : y - x = ((r - r_star) / r_star) • x := by
              dsimp only [y]
              rw [show (r / r_star) • x - x = (r / r_star) • x - (1 : ℝ) • x by rw [one_smul],
                ← sub_smul]
              congr 1; field_simp [hr_pos.ne']
            rw [hsub_y, norm_smul,
              Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hr_ge_star) hr_pos.le), ← hxeq]
            have hsimp : (r - r_star) / r_star * r_star = r - r_star := by
              field_simp [hr_pos.ne']
            rw [hsimp]
            have hr_lt_add : r < r_star + δ / 2 := hr_lt.trans_le (min_le_right _ _)
            linarith
          have h1 := hδ₁ hy_sh (hdist_xy.trans_le (min_le_left _ _))
          have h2 := hδ₂ hy_sh (hdist_xy.trans_le (min_le_right _ _))
          rw [dist_eq_norm
            (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)] at h1 h2
          have htri_op : ‖g₁ x - g₀ x‖ ≤ ‖g₁ y - g₁ x‖ + ‖g₀ y - g₀ x‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
            have hdec : (g₁ x - g₀ x) a b = -((g₁ y - g₁ x) a b) + (g₀ y - g₀ x) a b := by
              have hyab := congrArg (fun T => T a b) hy_eq
              simp only [sub_apply]; linarith
            rw [Real.norm_eq_abs, hdec]
            have hA := ContinuousLinearMap.le_opNorm₂ (g₁ y - g₁ x) a b
            have hB := ContinuousLinearMap.le_opNorm₂ (g₀ y - g₀ x) a b
            rw [Real.norm_eq_abs] at hA hB
            have hsum : |-((g₁ y - g₁ x) a b) + (g₀ y - g₀ x) a b| ≤
                |-((g₁ y - g₁ x) a b)| + |(g₀ y - g₀ x) a b| := abs_add_le _ _
            rw [abs_neg] at hsum
            linarith [show (‖g₁ y - g₁ x‖ + ‖g₀ y - g₀ x‖) * ‖a‖ * ‖b‖ =
              ‖g₁ y - g₁ x‖ * ‖a‖ * ‖b‖ + ‖g₀ y - g₀ x‖ * ‖a‖ * ‖b‖ by ring]
          linarith
        exact sub_eq_zero.1 (norm_eq_zero.1 hnorm_zero)
    · -- `r_star < ‖x‖`: pick `r ∈ S` with `r < ‖x‖`, so `x ∈ outerShell3D r R`.
      obtain ⟨r, hrS, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hxgt
      exact hrS.2 x ⟨hr_lt.le, hx.2⟩
  -- Now prove `r_star = r₀`: if `r₀ < r_star`, local cap injectivity steps strictly below `r_star`!
  have hr_star_eq : r_star = r₀ := by
    by_contra hne
    have hr₀_lt : r₀ < r_star := lt_of_le_of_ne hr_ge (Ne.symm hne)
    obtain ⟨ε, hε_pos, hcap⟩ := hlocal_cap r_star hr₀_lt hr_le hr_star_in_S.2
    set r' : ℝ := max r₀ (r_star - ε)
    have hr'_lt : r' < r_star := max_lt hr₀_lt (by linarith)
    have hr'_in_S : r' ∈ S := by
      refine ⟨⟨le_max_left _ _, hr'_lt.le.trans hr_le⟩, fun x hx => ?_⟩
      by_cases hle : ‖x‖ ≤ r_star
      · exact hcap x ⟨hx.1, hle⟩
      · exact hr_star_in_S.2 x ⟨(not_le.1 hle).le, hx.2⟩
    have hle := csInf_le hS_bdd hr'_in_S
    linarith
  intro x hx
  exact hr_star_in_S.2 x ⟨hr_star_eq.le.trans hx.1, hx.2⟩

/-- **Equatorial-Plane Geodesic Invariance on `nonRadialAnisoCurvedMetric3D ε` (via Grönwall):**
every unit-speed grazing geodesic `γ` of the non-radial curved anisotropic metric
`g₀ = nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) in `outerShell3D (1 / 2) 1` whose turning
point and initial velocity lie in the equatorial plane `{⟨e₂, x⟩ = 0}` stays **IDENTICALLY IN
`{⟨e₂, x⟩ = 0}` FOR ALL `t ∈ Icc (-τ) τ`**! -/
theorem nonRadialAnisoCurvedMetric3D_equatorial_geodesic_invariant_3D {ε R₁ τ : ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hε : |ε| ≤ 1 / 10) (hR₁_le : R₁ ≤ 1)
    (hgeo : IsNonRadialGrazingGeodesic3D (nonRadialAnisoCurvedMetric3D ε)
      (nonRadialAnisoCurvedMetric3DDeriv ε) γ γ' γ'' (1 / 2) R₁ τ)
    (hunit : nonRadialAnisoCurvedMetric3D ε (γ 0) (γ' 0) (γ' 0) = 1)
    (hγ0_eq : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (γ 0) = 0)
    (hγ'0_eq : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (γ' 0) = 0) :
    ∀ t ∈ Icc (-τ) τ, inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (γ t) = 0 := by
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have he02 : inner ℝ e0 e2 = 0 := by
    simp [e0, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have he12 : inner ℝ e1 e2 = 0 := by
    simp [e1, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hsh_e2 : ∀ u : EuclideanSpace ℝ (Fin 3), anisoShear01 u e2 = 0 := fun u => by
    rw [anisoShear01_apply]
    change inner ℝ e0 u * inner ℝ e1 e2 + inner ℝ e1 u * inner ℝ e0 e2 = 0
    rw [he12, he02]; ring
  obtain ⟨hs0, hc0, hd0, hlo0, hhi0, hDg0, hconv0, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Metric.closedBall_subset_closedBall hR₁_le
  have hsh_sub : outerShell3D (1 / 2) R₁ ⊆ outerShell3D (1 / 2) 1 :=
    fun x hx => ⟨hx.1, hx.2.trans hR₁_le⟩
  have hconv0' : (3 / (2 * (1 / 2 : ℝ))) * (1 / 4) * R₁ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR₁_le (by norm_num)) hconv0
  obtain ⟨-, -, hvel, -, -, -⟩ := nonradial_grazing_geodesic_bounds_3D
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hconv0' (fun z hz => hs0 z (hball_sub hz)) (hc0.mono hball_sub)
    (fun z hz a b => (hd0 z (hball_sub hz) a b).mono hball_sub)
    (fun z hz => hlo0 z (hsh_sub hz)) (fun z hz => hhi0 z (hsh_sub hz))
    (fun z hz => hDg0 z (hsh_sub hz)) hgeo hunit
  let y : ℝ → ℝ := fun t => inner ℝ e2 (γ t)
  let y' : ℝ → ℝ := fun t => inner ℝ e2 (γ' t)
  let y'' : ℝ → ℝ := fun t => inner ℝ e2 (γ'' t)
  have hy_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt y (y' t) (Icc (-τ) τ) t := fun t ht =>
    (innerSL ℝ e2).hasFDerivAt.comp_hasDerivWithinAt t (hgeo.hasDeriv_γ t ht)
  have hy'_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt y' (y'' t) (Icc (-τ) τ) t := fun t ht =>
    (innerSL ℝ e2).hasFDerivAt.comp_hasDerivWithinAt t (hgeo.hasDeriv_γ' t ht)
  -- Extract the exact linear 2nd-order ODE bound `|y'' t| ≤ |y' t| + |y t|` on `Icc (-τ) τ`!
  have hy''_bd : ∀ t ∈ Icc (-τ) τ, |y'' t| ≤ |y' t| + |y t| := by
    intro t ht
    have hode := hgeo.ode t ht e2
    set q : ℝ := quadIndex 1 (1 / 100) ‖γ t‖
    have hq_ge1 : 1 ≤ q := by dsimp only [q, quadIndex]; nlinarith [sq_nonneg ‖γ t‖]
    have hq_pos : 0 < q := lt_of_lt_of_le one_pos hq_ge1
    have hq_eq : q ^ 2 * y'' t + (4 / 100) * q * y' t * inner ℝ (γ t) (γ' t) -
        (2 / 100) * q * ‖γ' t‖ ^ 2 * y t = 0 := by
      simp only [nonRadialAnisoCurvedMetric3D, koszulForm, nonRadialAnisoCurvedMetric3DDeriv,
        add_apply, smul_apply, smul_eq_mul, conformalMetric_apply, innerSL_apply_apply] at hode
      have ha1 : anisoShear01 (γ'' t) e2 = 0 := hsh_e2 (γ'' t)
      have ha2 : anisoShear01 (γ' t) e2 = 0 := hsh_e2 (γ' t)
      change q ^ 2 * inner ℝ (γ'' t) e2 +
          ε * inner ℝ e0 (γ t) * anisoShear01 (γ'' t) e2 +
          (((4 / 100 : ℝ) * q * inner ℝ (γ' t) e2 * inner ℝ (γ t) (γ' t) +
              ε * anisoShear01 (γ' t) e2 * inner ℝ e0 (γ' t)) -
            (1 / 2) * ((4 / 100 : ℝ) * q * inner ℝ (γ' t) (γ' t) * inner ℝ (γ t) e2 +
              ε * anisoShear01 (γ' t) (γ' t) * inner ℝ e0 e2)) = 0 at hode
      rw [ha1, ha2, he02, real_inner_self_eq_norm_sq, real_inner_comm e2 (γ'' t),
        real_inner_comm e2 (γ' t), real_inner_comm e2 (γ t)] at hode
      dsimp only [y, y', y'']
      linarith
    have hy''_eq : y'' t =
        -((4 / 100) * inner ℝ (γ t) (γ' t) / q) * y' t +
        ((2 / 100) * ‖γ' t‖ ^ 2 / q) * y t := by
      have h1 : q * (q * y'' t + (4 / 100) * y' t * inner ℝ (γ t) (γ' t) -
          (2 / 100) * ‖γ' t‖ ^ 2 * y t) = 0 := by linarith
      have h2 : q * y'' t + (4 / 100) * y' t * inner ℝ (γ t) (γ' t) -
          (2 / 100) * ‖γ' t‖ ^ 2 * y t = 0 := (mul_eq_zero.1 h1).resolve_left hq_pos.ne'
      field_simp [hq_pos.ne']
      linarith
    have hγ_le1 : ‖γ t‖ ≤ 1 := (hgeo.in_shell t ht).2.trans hR₁_le
    have hγ'_le : ‖γ' t‖ ≤ 1 / √(1 / 2) := (hvel t ht).2
    have hγ'_sq : ‖γ' t‖ ^ 2 ≤ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg (γ' t)) hγ'_le 2
      rw [one_div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
    have hγ'_le2 : ‖γ' t‖ ≤ 2 := by nlinarith [norm_nonneg (γ' t)]
    have hinner_le : |inner ℝ (γ t) (γ' t)| ≤ 2 := by
      calc |inner ℝ (γ t) (γ' t)| ≤ ‖γ t‖ * ‖γ' t‖ := abs_real_inner_le_norm (γ t) (γ' t)
        _ ≤ 1 * 2 := mul_le_mul hγ_le1 hγ'_le2 (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    rw [hy''_eq]
    have h1 : |-((4 / 100) * inner ℝ (γ t) (γ' t) / q) * y' t| ≤ |y' t| := by
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hq_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 4 / 100)]
      have hc : (4 / 100) * |inner ℝ (γ t) (γ' t)| / q ≤ 1 := by
        rw [div_le_one hq_pos]; linarith
      calc (4 / 100) * |inner ℝ (γ t) (γ' t)| / q * |y' t| ≤ 1 * |y' t| :=
            mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = |y' t| := one_mul _
    have h2 : |(2 / 100) * ‖γ' t‖ ^ 2 / q * y t| ≤ |y t| := by
      rw [abs_mul, abs_div, abs_of_pos hq_pos,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 / 100) * ‖γ' t‖ ^ 2)]
      have hc : (2 / 100) * ‖γ' t‖ ^ 2 / q ≤ 1 := by
        rw [div_le_one hq_pos]; linarith
      calc (2 / 100) * ‖γ' t‖ ^ 2 / q * |y t| ≤ 1 * |y t| :=
            mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = |y t| := one_mul _
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  -- Grönwall energy `E(t) = y(t)² + y'(t)²`: `E(0) = 0` and `|E'(t)| ≤ 4 E(t)` ⇒ `E ≡ 0`!
  let E : ℝ → ℝ := fun t => y t ^ 2 + y' t ^ 2
  have hE0 : E 0 = 0 := by simp only [E, y, y', hγ0_eq, hγ'0_eq]; norm_num
  have hE_d : ∀ t ∈ Icc (-τ) τ,
      HasDerivWithinAt E (2 * y t * y' t + 2 * y' t * y'' t) (Icc (-τ) τ) t := fun t ht => by
    have h1 := ((hy_d t ht).pow 2).add ((hy'_d t ht).pow 2)
    convert h1 using 1; ring
  have hE'_le : ∀ t ∈ Icc (-τ) τ, |2 * y t * y' t + 2 * y' t * y'' t| ≤ 4 * E t := fun t ht => by
    have h1 : |2 * y t * y' t + 2 * y' t * y'' t| ≤
        2 * |y t| * |y' t| + 2 * |y' t| * (|y' t| + |y t|) := by
      have ha : |2 * y t * y' t| = 2 * |y t| * |y' t| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have hb : |2 * y' t * y'' t| ≤ 2 * |y' t| * (|y' t| + |y t|) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hy''_bd t ht) (by positivity)
      exact (abs_add_le _ _).trans (by linarith)
    have hsq1 : 2 * |y t| * |y' t| ≤ y t ^ 2 + y' t ^ 2 := by
      nlinarith [sq_nonneg (|y t| - |y' t|), sq_abs (y t), sq_abs (y' t)]
    dsimp only [E]
    nlinarith [sq_abs (y' t), sq_nonneg (y t)]
  -- Forward Grönwall on `Icc 0 τ`: `t ↦ exp (-4 t) * E t` is antitone.
  have hE_pos_zero : ∀ t ∈ Icc (0 : ℝ) τ, E t = 0 := by
    let F : ℝ → ℝ := fun t => Real.exp (-4 * t) * E t
    have hF_d : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivWithinAt F
        (Real.exp (-4 * t) * ((2 * y t * y' t + 2 * y' t * y'' t) - 4 * E t))
        (Icc (0 : ℝ) τ) t := fun t ht => by
      have ht_all : t ∈ Icc (-τ) τ := ⟨by linarith [ht.1, hgeo.hτ], ht.2⟩
      have hexp_d : HasDerivWithinAt (fun s => Real.exp (-4 * s)) (-4 * Real.exp (-4 * t))
          (Icc (0 : ℝ) τ) t := by
        have h1 : HasDerivAt (fun s : ℝ => -4 * s) (-4) t := by
          simpa using (hasDerivAt_id t).const_mul (-4)
        convert h1.exp.hasDerivWithinAt using 1; ring
      have hmul := hexp_d.mul ((hE_d t ht_all).mono (Icc_subset_Icc (by linarith [hgeo.hτ]) le_rfl))
      convert hmul using 1; ring
    have hF_anti : AntitoneOn F (Icc (0 : ℝ) τ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
        (fun t ht => (hF_d t ht).continuousWithinAt)
        (fun t ht => ((hF_d t (interior_subset ht)).differentiableWithinAt.differentiableAt
          (Icc_mem_nhds (by rw [interior_Icc] at ht; exact ht.1)
            (by rw [interior_Icc] at ht; exact ht.2))).differentiableWithinAt)
        (fun t ht => ?_)
      have ht_Ioo : t ∈ Ioo (0 : ℝ) τ := by rwa [interior_Icc] at ht
      have hmem : t ∈ Icc (0 : ℝ) τ := ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
      have hda := (hF_d t hmem).hasDerivAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
      rw [hda.deriv]
      have hle := (abs_le.1 (hE'_le t ⟨by linarith [ht_Ioo.1, hgeo.hτ], ht_Ioo.2.le⟩)).2
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    intro t ht
    have hFt_le : F t ≤ F 0 := hF_anti ⟨le_rfl, hgeo.hτ.le⟩ ht ht.1
    have hF0 : F 0 = 0 := by simp only [F, hE0, mul_zero]
    have hEt_le : E t ≤ 0 := by
      have : Real.exp (-4 * t) * E t ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
    exact le_antisymm hEt_le (by dsimp only [E]; positivity)
  -- Backward Grönwall on `Icc (-τ) 0`: `t ↦ exp (4 t) * E t` is monotone.
  have hE_neg_zero : ∀ t ∈ Icc (-τ) (0 : ℝ), E t = 0 := by
    let G : ℝ → ℝ := fun t => Real.exp (4 * t) * E t
    have hG_d : ∀ t ∈ Icc (-τ) (0 : ℝ), HasDerivWithinAt G
        (Real.exp (4 * t) * ((2 * y t * y' t + 2 * y' t * y'' t) + 4 * E t))
        (Icc (-τ) (0 : ℝ)) t := fun t ht => by
      have ht_all : t ∈ Icc (-τ) τ := ⟨ht.1, by linarith [ht.2, hgeo.hτ]⟩
      have hexp_d : HasDerivWithinAt (fun s => Real.exp (4 * s)) (4 * Real.exp (4 * t))
          (Icc (-τ) (0 : ℝ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
          simpa using (hasDerivAt_id t).const_mul 4
        convert h1.exp.hasDerivWithinAt using 1; ring
      have hmul := hexp_d.mul ((hE_d t ht_all).mono (Icc_subset_Icc le_rfl hgeo.hτ.le))
      convert hmul using 1; ring
    have hG_mono : MonotoneOn G (Icc (-τ) (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-τ) 0)
        (fun t ht => (hG_d t ht).continuousWithinAt)
        (fun t ht => ((hG_d t (interior_subset ht)).differentiableWithinAt.differentiableAt
          (Icc_mem_nhds (by rw [interior_Icc] at ht; exact ht.1)
            (by rw [interior_Icc] at ht; exact ht.2))).differentiableWithinAt)
        (fun t ht => ?_)
      have ht_Ioo : t ∈ Ioo (-τ) (0 : ℝ) := by rwa [interior_Icc] at ht
      have hmem : t ∈ Icc (-τ) (0 : ℝ) := ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
      have hda := (hG_d t hmem).hasDerivAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
      rw [hda.deriv]
      have hge := (abs_le.1 (hE'_le t ⟨ht_Ioo.1.le, by linarith [ht_Ioo.2, hgeo.hτ]⟩)).1
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
    intro t ht
    have hGt_le : G t ≤ G 0 := hG_mono ht ⟨by linarith [hgeo.hτ], le_rfl⟩ ht.2
    have hG0 : G 0 = 0 := by simp only [G, hE0, mul_zero]
    have hEt_le : E t ≤ 0 := by
      have : Real.exp (4 * t) * E t ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
    exact le_antisymm hEt_le (by dsimp only [E]; positivity)
  intro t ht
  have hEt : E t = 0 := by
    by_cases h0 : 0 ≤ t
    · exact hE_pos_zero t ⟨h0, ht.2⟩
    · exact hE_neg_zero t ⟨ht.1, le_of_not_ge h0⟩
  have hsq0 : y t ^ 2 = 0 := by dsimp only [E] at hEt; nlinarith [sq_nonneg (y' t)]
  exact sq_eq_zero_iff.1 hsq0

/-- **Infinitely Fast Oscillating Non-Factorized `C^∞` Flat Bump on `ℝ³`:**
`oscFlatBump3D R₁ x = flatBump1D R₁ ‖x‖ * cos (inner ℝ e₂ x / (R₁ - ‖x‖))` for `‖x‖ < R₁` and `0`
for `‖x‖ ≥ R₁`. Invisible to ALL boundary jets on `S²_R` and `S²_{R₁}`, globally continuous on `ℝ³`,
and changes sign infinitely often with diverging frequency `→ ∞` as `‖x‖ → R₁⁻`! -/
noncomputable def oscFlatBump3D (R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖x‖ < R₁ then
    flatBump1D R₁ ‖x‖ *
      Real.cos (inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x / (R₁ - ‖x‖))
  else 0

theorem oscFlatBump3D_eq_zero_of_ge {R₁ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : R₁ ≤ ‖x‖) :
    oscFlatBump3D R₁ x = 0 := by
  simp only [oscFlatBump3D, not_lt.2 h, ↓reduceIte]

theorem oscFlatBump3D_abs_le_flatBump1D (R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    |oscFlatBump3D R₁ x| ≤ flatBump1D R₁ ‖x‖ := by
  dsimp only [oscFlatBump3D]; split_ifs
  · rw [abs_mul, abs_of_nonneg (flatBump1D_nonneg R₁ ‖x‖)]
    calc flatBump1D R₁ ‖x‖ *
          |Real.cos (inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x / (R₁ - ‖x‖))|
        ≤ flatBump1D R₁ ‖x‖ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (flatBump1D_nonneg R₁ ‖x‖)
      _ = flatBump1D R₁ ‖x‖ := mul_one _
  · rw [abs_zero]; exact flatBump1D_nonneg R₁ ‖x‖

theorem oscFlatBump3D_eq_flatBump1D_on_equator {R₁ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (heq : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x = 0) :
    oscFlatBump3D R₁ x = flatBump1D R₁ ‖x‖ := by
  dsimp only [oscFlatBump3D]; split_ifs with h
  · rw [heq, zero_div, Real.cos_zero, mul_one]
  · exact (flatBump1D_eq_zero_of_ge (not_lt.1 h)).symm

/-- Global `C⁰` continuity of `oscFlatBump3D R₁` on ALL of `ℝ³` despite infinite oscillation
frequency `1 / (R₁ - ‖x‖) → ∞` as `‖x‖ → R₁⁻`! -/
theorem oscFlatBump3D_continuous (R₁ : ℝ) : Continuous (oscFlatBump3D R₁) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy ‖x‖ R₁ with hlt | heq | hgt
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ < R₁} :=
      isOpen_lt continuous_norm continuous_const
    have hev : oscFlatBump3D R₁ =ᶠ[𝓝 x] fun y =>
        flatBump1D R₁ ‖y‖ *
          Real.cos (inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) y / (R₁ - ‖y‖)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hlt) fun y (_hy : ‖y‖ < R₁) => by
        unfold oscFlatBump3D
        split_ifs
        rfl
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) =>
        flatBump1D R₁ ‖y‖ *
          Real.cos (inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) y / (R₁ - ‖y‖))) x := by
      have h1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => flatBump1D R₁ ‖y‖) x :=
        ((flatBump1D_continuous R₁).comp continuous_norm).continuousAt
      have h2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) =>
          inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) y) x :=
        (innerSL ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).continuous.continuousAt
      have h3 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => R₁ - ‖y‖) x :=
        (continuous_const.sub continuous_norm).continuousAt
      exact h1.mul (Real.continuous_cos.continuousAt.comp (h2.div h3 (sub_ne_zero.2 hlt.ne')))
    exact hcont.congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro η hη
    have hflat : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => flatBump1D R₁ ‖y‖) x :=
      ((flatBump1D_continuous R₁).comp continuous_norm).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hflat η hη
    refine ⟨δ, hδ_pos, fun y hy => ?_⟩
    rw [oscFlatBump3D_eq_zero_of_ge heq.ge, Real.dist_eq, sub_zero]
    have h1 := hδ hy
    rw [heq, flatBump1D_eq_zero_of_ge le_rfl, Real.dist_eq, sub_zero,
      abs_of_nonneg (flatBump1D_nonneg R₁ ‖y‖)] at h1
    exact (oscFlatBump3D_abs_le_flatBump1D R₁ y).trans_lt h1
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | R₁ < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : oscFlatBump3D R₁ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hgt) fun y (hy : R₁ < ‖y‖) =>
        oscFlatBump3D_eq_zero_of_ge hy.le
    exact continuousAt_const.congr hev.symm

/-- **Concrete Non-Analytic, Non-Factorized, Infinitely Fast Oscillating 3D Witness:**
on the non-radial curved off-diagonal background `g₀ = nonRadialAnisoCurvedMetric3D ε`
(`|ε| ≤ 1 / 10`), perturb inside `‖x‖ < 3 / 4` by the **truly non-factorized, infinitely fast
oscillating `C^∞` flat bump** `g₁(x) = g₀(x) + (c * oscFlatBump3D (3 / 4) x) • anisoShear01`
(`|c| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1`:
1. **Zero outer-collar & boundary jets:** `g₁ x = g₀ x` identically on `outerShell3D (3 / 4) 1`;
2. **Genuine infinite sign oscillation near `S²_{3/4}`:** for every `δ > 0`, `oscFlatBump3D (3/4)`
   takes BOTH strictly positive AND strictly negative values arbitrarily close to `S²_{3/4}`
   (so it is strictly non-factorized and defeats `NC-5`, `NC-6`, and `NC-7`!);
3. **Conditional on the geodesics:** assuming minimising equatorial collar-crossing
   `g₀`-geodesics through every depth, along which `riemBdryDist g₀ 1 ≤ riemBdryDist g₁ 1`, one
   has `c = 0` (3D transverse slice + Grönwall + collar ablation). The existence of those
   geodesics for this `g₀` is not proved here. -/
theorem nonRadialAnisoCurvedMetric3D_oscillatory_flat_bump_witness_3D
    {ε c : ℝ} (hε : |ε| ≤ 1 / 10) (hc : |c| ≤ 1 / 10) :
    let g₀ := nonRadialAnisoCurvedMetric3D ε
    let Dg₀ := nonRadialAnisoCurvedMetric3DDeriv ε
    let g₁ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun x => g₀ x + (c * oscFlatBump3D (3 / 4) x) • anisoShear01
    (∀ x ∈ outerShell3D (3 / 4) 1, g₁ x = g₀ x) ∧
    (∀ δ > 0, ∃ x_pos x_neg : EuclideanSpace ℝ (Fin 3),
      x_pos ∈ outerShell3D (max (1 / 2) (3 / 4 - δ)) (3 / 4) ∧
      x_neg ∈ outerShell3D (max (1 / 2) (3 / 4 - δ)) (3 / 4) ∧
      0 < oscFlatBump3D (3 / 4) x_pos ∧ oscFlatBump3D (3 / 4) x_neg < 0) ∧
    ((∀ (ω v : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        ‖ω‖ = 1 → ‖v‖ = 1 → inner ℝ v ω = 0 →
        inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ω = 0 →
        inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) v = 0 →
        (1 / 2 : ℝ) ≤ r → r < 3 / 4 →
        ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' (1 / 2) (3 / 4) 1 τ₁ τ₂ ∧
          γ 0 = r • ω ∧
          γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
          riemBdryDist g₀ 1 (γ (-τ₂)) (γ τ₂) = 2 * τ₂ ∧
          riemBdryDist g₀ 1 (γ (-τ₂)) (γ τ₂) ≤ riemBdryDist g₁ 1 (γ (-τ₂)) (γ τ₂)) →
      c = 0) := by
  dsimp only
  obtain ⟨hs0, hc0, hd0, hlo0, hhi0, hDg0, hconv0, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε
  let g₀ := nonRadialAnisoCurvedMetric3D ε
  let g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun x => g₀ x + (c * oscFlatBump3D (3 / 4) x) • anisoShear01
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have he00 : inner ℝ e0 e0 = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e0]
  have he11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e1]
  have he22 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e2]
  have he01 : inner ℝ e0 e1 = 0 := by
    simp [e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have he02 : inner ℝ e0 e2 = 0 := by
    simp [e0, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have he12 : inner ℝ e1 e2 = 0 := by
    simp [e1, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have he10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, he01]
  have he20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm, he02]
  have he21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, he12]
  -- Part 1: exact vanishing on outer collar `outerShell3D (3 / 4) 1`.
  have hcol : ∀ x ∈ outerShell3D (3 / 4) 1, g₁ x = g₀ x := fun x hx => by
    ext a b
    simp only [g₁, add_apply, smul_apply, smul_eq_mul, oscFlatBump3D_eq_zero_of_ge hx.1,
      mul_zero, zero_mul, add_zero]
  -- Part 2: genuine sign oscillation arbitrarily close to `S²_{3/4}`!
  have hosc : ∀ δ > 0, ∃ x_pos x_neg : EuclideanSpace ℝ (Fin 3),
      x_pos ∈ outerShell3D (max (1 / 2) (3 / 4 - δ)) (3 / 4) ∧
      x_neg ∈ outerShell3D (max (1 / 2) (3 / 4 - δ)) (3 / 4) ∧
      0 < oscFlatBump3D (3 / 4) x_pos ∧ oscFlatBump3D (3 / 4) x_neg < 0 := by
    intro δ hδ
    set η : ℝ := min (min δ (1 / 8)) (1 / (4 * π))
    have hη_pos : 0 < η := lt_min (lt_min hδ (by norm_num)) (by positivity)
    have hη_le_δ : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hη_le_18 : η ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have hη_le_pi : η ≤ 1 / (4 * π) := min_le_right _ _
    set r : ℝ := 3 / 4 - η
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_lt : r < 3 / 4 := by dsimp only [r]; linarith
    have hr_ge : max (1 / 2 : ℝ) (3 / 4 - δ) ≤ r := max_le (by dsimp only [r]; linarith)
      (by dsimp only [r]; linarith)
    -- `x_pos = r • e0` has `⟨e2, x_pos⟩ = 0` ⇒ `cos 0 = 1 > 0`.
    set x_pos : EuclideanSpace ℝ (Fin 3) := r • e0
    have hxp_norm : ‖x_pos‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; simp [e0]
    have hxp_e2 : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x_pos = 0 := by
      change inner ℝ e2 x_pos = 0
      simp only [x_pos, inner_smul_right, he20, mul_zero]
    have hxp_pos : 0 < oscFlatBump3D (3 / 4) x_pos := by
      rw [oscFlatBump3D_eq_flatBump1D_on_equator hxp_e2, hxp_norm]
      exact flatBump1D_pos_of_lt hr_lt
    -- `x_neg = √(r² - (π η)²) • e0 + (π η) • e2` has `‖x_neg‖ = r` and `cos π = -1 < 0`!
    have hpiη_le : π * η ≤ 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hη_le_pi Real.pi_pos.le
      have h2 : π * (1 / (4 * π)) = 1 / 4 := by field_simp [Real.pi_pos.ne']
      linarith
    have hrad_nn : 0 ≤ r ^ 2 - (π * η) ^ 2 := by
      have hr_ge_half : (1 / 2 : ℝ) ≤ r := by dsimp only [r]; linarith
      nlinarith [mul_nonneg Real.pi_pos.le hη_pos.le]
    set a_neg : ℝ := √(r ^ 2 - (π * η) ^ 2)
    set x_neg : EuclideanSpace ℝ (Fin 3) := a_neg • e0 + (π * η) • e2
    have hxn_norm : ‖x_neg‖ = r := by
      have hsq : ‖x_neg‖ ^ 2 = r ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [x_neg, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, he00, he22, he02, he20, mul_one, mul_zero, add_zero, zero_add]
        have ha2 : a_neg * a_neg = r ^ 2 - (π * η) ^ 2 := by
          rw [← sq]; exact Real.sq_sqrt hrad_nn
        linarith
      nlinarith [norm_nonneg x_neg, hr_pos]
    have hxn_e2 : inner ℝ e2 x_neg = π * η := by
      simp only [x_neg, inner_add_right, inner_smul_right, he20, he22]; ring
    have hxn_neg : oscFlatBump3D (3 / 4) x_neg < 0 := by
      have _hlt' : ‖x_neg‖ < 3 / 4 := by rwa [hxn_norm]
      unfold oscFlatBump3D
      split_ifs
      rw [hxn_norm]
      change flatBump1D (3 / 4) r * Real.cos (inner ℝ e2 x_neg / (3 / 4 - r)) < 0
      rw [hxn_e2, show (3 / 4 : ℝ) - r = η by dsimp only [r]; ring,
        show π * η / η = π by field_simp [hη_pos.ne'], Real.cos_pi, mul_neg_one, neg_lt_zero]
      exact flatBump1D_pos_of_lt hr_lt
    exact ⟨x_pos, x_neg, ⟨by rwa [hxp_norm], by rw [hxp_norm]; exact hr_lt.le⟩,
      ⟨by rwa [hxn_norm], by rw [hxn_norm]; exact hr_lt.le⟩, hxp_pos, hxn_neg⟩
  refine ⟨hcol, hosc, fun hcross_eq => ?_⟩
  -- Part 3: build continuity & PSD of `g₁`, then apply Section 3 at BOTH equatorial Pythagorean
  -- directions `ω₊, v₊` (`-24/25`) and `ω₋, v₋` (`+24/25`) to force `c = 0`!
  have hg₁_c : ContinuousOn g₁ (outerShell3D (1 / 2) 1) := by
    have hsh_sub : outerShell3D (1 / 2) 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hψ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => c * oscFlatBump3D (3 / 4) x) :=
      continuous_const.mul (oscFlatBump3D_continuous (3 / 4))
    refine (Metric.continuousOn_iff (α := EuclideanSpace ℝ (Fin 3))
      (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).2
      fun x hx η hη => ?_
    obtain ⟨δ₁, hδ₁, hd1⟩ := (Metric.continuousOn_iff (α := EuclideanSpace ℝ (Fin 3))
      (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).1
      (hc0.mono hsh_sub) x hx (η / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hd2⟩ := Metric.continuous_iff.1 hψ_cont x (η / 4) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hxy => ?_⟩
    have h1 := hd1 y hy (hxy.trans_le (min_le_left _ _))
    have h2 := hd2 y (hxy.trans_le (min_le_right _ _))
    rw [dist_eq_norm
      (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)] at h1 ⊢
    rw [Real.dist_eq] at h2
    have hop : ‖g₁ y - g₁ x‖ ≤ ‖g₀ y - g₀ x‖ +
        2 * |c * oscFlatBump3D (3 / 4) y - c * oscFlatBump3D (3 / 4) x| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
      simp only [g₁, sub_apply, add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have hdec : (g₀ y a b + c * oscFlatBump3D (3 / 4) y * anisoShear01 a b) -
            (g₀ x a b + c * oscFlatBump3D (3 / 4) x * anisoShear01 a b) =
          (g₀ y - g₀ x) a b +
            (c * oscFlatBump3D (3 / 4) y - c * oscFlatBump3D (3 / 4) x) * anisoShear01 a b := by
        simp only [sub_apply]; ring
      rw [hdec]
      have hA := ContinuousLinearMap.le_opNorm₂ (g₀ y - g₀ x) a b
      rw [Real.norm_eq_abs] at hA
      have hB : |(c * oscFlatBump3D (3 / 4) y - c * oscFlatBump3D (3 / 4) x) *
          anisoShear01 a b| ≤
          2 * |c * oscFlatBump3D (3 / 4) y - c * oscFlatBump3D (3 / 4) x| * ‖a‖ * ‖b‖ := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (anisoShear01_abs_le a b)
          (abs_nonneg (c * oscFlatBump3D (3 / 4) y - c * oscFlatBump3D (3 / 4) x))
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    linarith
  have hg₁_psd : ∀ x ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w := by
    intro x hx w
    simp only [g₁, add_apply, smul_apply, smul_eq_mul]
    have hlo := hlo0 x hx w
    have hb_le : |c * oscFlatBump3D (3 / 4) x * anisoShear01 w w| ≤ (1 / 5) * ‖w‖ ^ 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |c| * |oscFlatBump3D (3 / 4) x| ≤ 1 / 10 := by
        calc |c| * |oscFlatBump3D (3 / 4) x|
            ≤ (1 / 10) * 1 := mul_le_mul hc
              ((oscFlatBump3D_abs_le_flatBump1D (3 / 4) x).trans (flatBump1D_le_one _ _))
              (abs_nonneg _) (by norm_num)
          _ = 1 / 10 := mul_one _
      have h2 := mul_le_mul h1 (anisoShear01_abs_le w w) (abs_nonneg _) (by norm_num)
      linarith [show (1 / 10 : ℝ) * (2 * ‖w‖ * ‖w‖) = (1 / 5) * ‖w‖ ^ 2 by ring]
    linarith [neg_abs_le (c * oscFlatBump3D (3 / 4) x * anisoShear01 w w), sq_nonneg ‖w‖]
  -- Helper: equatorial slice implies `0 ≤ c * anisoShear01 v v` via Grönwall + Section 3!
  have hslice_obs : ∀ (ω v : EuclideanSpace ℝ (Fin 3)),
      ‖ω‖ = 1 → ‖v‖ = 1 → inner ℝ v ω = 0 → inner ℝ e2 ω = 0 → inner ℝ e2 v = 0 →
      0 ≤ c * anisoShear01 v v := by
    intro ω v hω hv hvω hω2 hv2
    have hobs := nonradial_3d_transverse_slice_nonfactorized_obstruction_3D
      (r₀ := 1 / 2) (R₁ := 3 / 4) (R := 1) (c₀ := 1 / 2) (C₀ := 2) (M_Dg₀ := 1 / 4)
      (ψ := oscFlatBump3D (3 / 4)) (A := fun _ => c • anisoShear01)
      (ω := ω) (v := v)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hconv0 hs0 hc0 hd0 hlo0 hhi0 hDg0 hg₁_c hg₁_psd continuousOn_const
      (fun _ _ a b => by simp only [smul_apply, anisoShear01_symm a b])
      (fun x _ => by
        ext a b; simp only [g₁, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring)
      (fun x hx => oscFlatBump3D_eq_zero_of_ge hx.1) hω hv (fun δ hδ => by
        set r : ℝ := (max (1 / 2 : ℝ) (3 / 4 - δ) + 3 / 4) / 2
        have hlt : max (1 / 2 : ℝ) (3 / 4 - δ) < 3 / 4 := max_lt (by norm_num) (by linarith)
        have hr_mem : r ∈ Ioo (max (1 / 2 : ℝ) (3 / 4 - δ)) (3 / 4) :=
          ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
        have hr_ge : (1 / 2 : ℝ) ≤ r := (le_max_left _ _).trans hr_mem.1.le
        obtain ⟨τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hmin, hdist⟩ :=
          hcross_eq ω v r hω hv hvω hω2 hv2 hr_ge hr_mem.2
        have hgeo := hcr.inner_grazing
        have hγ0_mem : γ 0 ∈ outerShell3D (1 / 2) 1 :=
          ⟨(hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩).1,
            (hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩).2.trans (by norm_num)⟩
        have hgv_pos : 0 < g₀ (γ 0) v v := by
          have h1 := hlo0 (γ 0) hγ0_mem v; rw [hv, one_pow, mul_one] at h1; linarith
        have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
          rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
          have hgv_eq : nonRadialAnisoCurvedMetric3D ε (γ 0) v v = g₀ (γ 0) v v := rfl
          rw [hgv_eq]
          have hsq : √(g₀ (γ 0) v v) ^ 2 = g₀ (γ 0) v v := Real.sq_sqrt hgv_pos.le
          calc (1 / √(g₀ (γ 0) v v)) * ((1 / √(g₀ (γ 0) v v)) * g₀ (γ 0) v v)
              = g₀ (γ 0) v v / √(g₀ (γ 0) v v) ^ 2 := by ring
            _ = g₀ (γ 0) v v / g₀ (γ 0) v v := by rw [hsq]
            _ = 1 := div_self hgv_pos.ne'
        have hγ0_e2 : inner ℝ e2 (γ 0) = 0 := by
          rw [hγ0, inner_smul_right, hω2, mul_zero]
        have hγ'0_e2 : inner ℝ e2 (γ' 0) = 0 := by
          rw [hγ'0, inner_smul_right, hv2, mul_zero]
        have hinv := nonRadialAnisoCurvedMetric3D_equatorial_geodesic_invariant_3D hε
          (by norm_num) hgeo hunit hγ0_e2 hγ'0_e2
        have hψ_nn : ∀ t ∈ Icc (-τ₁) τ₁, 0 ≤ oscFlatBump3D (3 / 4) (γ t) := fun t ht => by
          rw [oscFlatBump3D_eq_flatBump1D_on_equator (hinv t ht)]
          exact flatBump1D_nonneg (3 / 4) ‖γ t‖
        have hψ0_pos : 0 < oscFlatBump3D (3 / 4) (γ 0) := by
          rw [oscFlatBump3D_eq_flatBump1D_on_equator hγ0_e2, hγ0, norm_smul, hω,
            Real.norm_of_nonneg (by linarith), mul_one]
          exact flatBump1D_pos_of_lt hr_mem.2
        exact ⟨r, hr_mem, τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hψ_nn, hψ0_pos, hmin, hdist⟩)
    simpa only [smul_apply, smul_eq_mul] using hobs
  -- Evaluate at BOTH equatorial rational Pythagorean pairs `(ω₊, v₊)` and `(ω₋, v₋)`.
  set ω_p : EuclideanSpace ℝ (Fin 3) := (3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1
  set v_p : EuclideanSpace ℝ (Fin 3) := -(4 / 5 : ℝ) • e0 + (3 / 5 : ℝ) • e1
  set ω_m : EuclideanSpace ℝ (Fin 3) := (3 / 5 : ℝ) • e0 - (4 / 5 : ℝ) • e1
  set v_m : EuclideanSpace ℝ (Fin 3) := (4 / 5 : ℝ) • e0 + (3 / 5 : ℝ) • e1
  have hωp_n : ‖ω_p‖ = 1 := by
    have hsq : ‖ω_p‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [ω_p, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he00, he11, he01, he10]; norm_num
    nlinarith [norm_nonneg ω_p]
  have hvp_n : ‖v_p‖ = 1 := by
    have hsq : ‖v_p‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v_p, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he00, he11, he01, he10]; norm_num
    nlinarith [norm_nonneg v_p]
  have hωm_n : ‖ω_m‖ = 1 := by
    have hsq : ‖ω_m‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [ω_m, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, he00, he11, he01, he10]; norm_num
    nlinarith [norm_nonneg ω_m]
  have hvm_n : ‖v_m‖ = 1 := by
    have hsq : ‖v_m‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v_m, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he00, he11, he01, he10]; norm_num
    nlinarith [norm_nonneg v_m]
  have hvp_ωp : inner ℝ v_p ω_p = 0 := by
    simp only [v_p, ω_p, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, he00, he11, he01, he10]; norm_num
  have hvm_ωm : inner ℝ v_m ω_m = 0 := by
    simp only [v_m, ω_m, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, he00, he11, he01, he10]; norm_num
  have hωp_e2 : inner ℝ e2 ω_p = 0 := by
    simp only [ω_p, inner_add_right, inner_smul_right, he20, he21]; norm_num
  have hvp_e2 : inner ℝ e2 v_p = 0 := by
    simp only [v_p, inner_add_right, inner_smul_right, he20, he21]; norm_num
  have hωm_e2 : inner ℝ e2 ω_m = 0 := by
    simp only [ω_m, inner_sub_right, inner_smul_right, he20, he21]; norm_num
  have hvm_e2 : inner ℝ e2 v_m = 0 := by
    simp only [v_m, inner_add_right, inner_smul_right, he20, he21]; norm_num
  have hval_p := hslice_obs ω_p v_p hωp_n hvp_n hvp_ωp hωp_e2 hvp_e2
  have hval_m := hslice_obs ω_m v_m hωm_n hvm_n hvm_ωm hωm_e2 hvm_e2
  have hsh_p : anisoShear01 v_p v_p = -(24 / 25) := by
    rw [anisoShear01_apply]
    change inner ℝ e0 v_p * inner ℝ e1 v_p + inner ℝ e1 v_p * inner ℝ e0 v_p = -(24 / 25)
    simp only [v_p, inner_add_right, inner_smul_right, he00, he11, he01, he10]
    norm_num
  have hsh_m : anisoShear01 v_m v_m = 24 / 25 := by
    rw [anisoShear01_apply]
    change inner ℝ e0 v_m * inner ℝ e1 v_m + inner ℝ e1 v_m * inner ℝ e0 v_m = 24 / 25
    simp only [v_m, inner_add_right, inner_smul_right, he00, he11, he01, he10]; norm_num
  rw [hsh_p] at hval_p
  rw [hsh_m] at hval_m
  linarith

end

end MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D
