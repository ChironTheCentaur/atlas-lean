/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D

/-!
# Multi-Mode Curved-Metric 2-Tensor Normal-Operator Quantization on 3D Spherical Caps (`NC-11`)

Lifts `NC-10` (`NonRadialNormalKernelQuantization3D`, single-axis tangential frequency `k ≥ 0`)
to **arbitrary finite 2D multi-frequency superpositions of full 3-component radial-gauged
symmetric 2-tensors on an actual curved 3D spherical cap**, proving strictly positive multi-mode
weighted `H^{-5/2}` coercivity and zero-kernel injectivity directly from the non-radial curved
geodesic ODE, with no assumed operator remainder bound, no radial symmetry and no
real-analyticity. Scope: for each finite mode set `s`, with cap width `L₀ = L₀(s)` and threshold
`λ₀ = λ₀(s, L)` independent of the amplitudes (any finite mode set; the constants depend on `s`,
so this is not a bound uniform over all frequencies), along a given family of grazing geodesics
(a hypothesis), for metrics with the small-gradient condition:

1. **Section 1 — Exact 2D Tangential Rotation Invariance & Arbitrary 2D Wavevector Quantization:**
   - Given ANY 2D tangential wavevector `(ξ₁, ξ₂) ∈ ℝ²` in an orthonormal tangent frame `(e₁, e₂)`,
     constructs the rotated orthonormal frame `(e₁', e₂')` aligning `e₁'` with `ξ`, proves exact
     tensor representation identity (`tangentialSym2Mode3D_rotate_eq`) and exact Frobenius-norm
     isometry (`h₁₁'² + 2 h₁₂'² + h₂₂'² = h₁₁² + 2 h₁₂² + h₂₂²`).
   - Proves exact angular-shift invariance of `uvSym2Symbol3D`
     (`uv_sym2_rotated_symbol_elliptic_3D`)
     via `Function.Periodic.intervalIntegral_add_eq` and lifts `NC-10` to arbitrary 2D tangential
     wavevectors (`curved_normal_op_sym2_wavevector_quantization_3D`).

2. **Section 2 — Exact 1D & 2D Periodic Trigonometric Orthogonality and Parseval Identity:**
   - Proves exact 1D and 2D periodic trig integrals on `[0, 2π]` and `[0, 2π]²` via FTC.
   - Proves **exact 2D `Finset` Parseval identity** (`trig_2D_parseval_finset`): for ANY finite
     half-lattice mode set `s : Finset (ℤ × ℤ)` (`∀ m ∈ s, ∀ n ∈ s, m + n ≠ (0, 0)`) and ANY
     real amplitudes `A B : ℤ × ℤ → ℝ`,
     `∫ y₁ in 0..2π, ∫ y₂ in 0..2π, (∑ m ∈ s, (A m * cos(m₁ y₁ + m₂ y₂) + B m * sin(...)))² =
       2 * π² * ∑ m ∈ s, (A m² + B m²)`.

3. **Section 3 — Curved Spherical Cap Geometry, Cap-Freezing Estimates & Multi-Mode Quantization:**
   - Constructs an explicit curved spherical cap `sphericalCapPoint3D` and Gram–Schmidt orthonormal
     tangent frame `(sphericalCapFrameE1_3D, sphericalCapFrameE2_3D)` on `S_r ⊂ outerShell3D r₀ R`
     where `⟨e₁, x(y)⟩ = (L / (2π)) y₁` and `⟨e₂, x(y)⟩ = (L / (2π)) y₂` are **EXACT**, while
     `‖x(y) - x₀‖ ≤ 2 L` and `‖eᵢ(y) - eᵢ‖ ≤ (8 / r₀) L`!
   - Derives from the curved non-radial geodesic ODE (ZERO extra assumptions on `γ''`!) explicit
     `O(L)` cap-freezing Lipschitz bounds on the initial unit-speed velocity `‖w(y, θ) - w₀(θ)‖`
     and the normal curvature `|κ₀(y, θ) - κ₀(0, θ)|` (`curved_cap_velocity_curvature_freeze_3D`).
   - Proves **`curved_cap_multimode_sym2_normal_op_quantization_3D`**: for ANY strictly convexly
     foliated non-radial Lipschitz-`C¹` 3D SPD metric `(g₀, Dg₀)` and ANY finite half-lattice mode
     set `s : Finset (ℤ × ℤ)`, there exist an explicit cap width `L₀ > 0` and for each `0 < L ≤ L₀`
     an explicit Carleman threshold `λ₀ > 0` (BOTH completely independent of all mode amplitudes!)
     such that for EVERY `lam ≥ λ₀`, the **TRUE CURVED-METRIC MULTI-MODE 2-TENSOR NORMAL OPERATOR**
     integrated over `(y₁, y₂, θ) ∈ [0, 2π]³` obeys the strictly positive weighted `H^{-5/2}` lower
     bound across ALL modes `m ∈ s` and forces **`∀ m ∈ s, a₁₁ m = 0 ∧ ... ∧ b₂₂ m = 0`**!

4. **Section 4 — Concrete Non-Radial Curved Multi-Mode Quantization Witness:**
   - Instantiates `curved_cap_multimode_sym2_normal_op_quantization_3D` directly on
     `g₀ = nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1` for EVERY
     finite half-lattice mode set `s : Finset (ℤ × ℤ)`!
-/

namespace MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D

@[expose] public section

open MeasureTheory Set Real Filter Topology
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D
open MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D
open MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D
open MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D

/-! ## Section 1: 2D Tangential Rotation Invariance & Arbitrary 2D Wavevector Quantization -/

/-- Exact shift invariance of the `0..2π` integral of any `2π`-periodic function. -/
theorem periodic_two_pi_integral_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), f (θ + φ)) = ∫ θ in (0 : ℝ)..(2 * π), f θ := by
  rw [intervalIntegral.integral_comp_add_right f φ, zero_add, add_comm (2 * π) φ]
  simpa only [zero_add] using hf.intervalIntegral_add_eq φ 0

/-- Every unit pair `(c, s)` (`c² + s² = 1`) is realized as `(cos φ, sin φ)` for an explicit
angle `φ = Complex.arg ⟨c, s⟩`. -/
theorem exists_angle_of_sq_add_sq_eq_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
  let z : ℂ := ⟨c, s⟩
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, ← sq]; exact hcs
  have hnorm : ‖z‖ = 1 := by
    have h1 : ‖z‖ = √1 := by rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg z)]
    rwa [Real.sqrt_one] at h1
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨z.arg, ?_, ?_⟩
  · rw [Complex.cos_arg hz_ne, hnorm, div_one]
  · rw [Complex.sin_arg, hnorm, div_one]

/-- Exact orthonormal frame preservation under a 2D rotation `(c, s)` (`c² + s² = 1`). -/
theorem orthonormal_frame_rotate_3D {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he12 : inner ℝ e₁ e₂ = 0)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    let e₁' : EuclideanSpace ℝ (Fin 3) := c • e₁ + s • e₂
    let e₂' : EuclideanSpace ℝ (Fin 3) := (-s) • e₁ + c • e₂
    ‖e₁'‖ = 1 ∧ ‖e₂'‖ = 1 ∧ inner ℝ e₁' e₂' = 0 := by
  dsimp only
  have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖c • e₁ + s • e₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he11, he22, he12, he21]
      linarith only [hcs]
    have h1 : ‖c • e₁ + s • e₂‖ = √1 := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rwa [Real.sqrt_one] at h1
  · have hsq : ‖(-s) • e₁ + c • e₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he11, he22, he12, he21]
      linarith only [hcs]
    have h1 : ‖(-s) • e₁ + c • e₂‖ = √1 := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rwa [Real.sqrt_one] at h1
  · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, he11, he22, he12, he21]
    ring

/-- **Exact 2D Rotation Identity & Frobenius Isometry for Tangential Symmetric 2-Tensors:**
rotating `(e₁, e₂) ↦ (c • e₁ + s • e₂, (-s) • e₁ + c • e₂)` with `c² + s² = 1` preserves the
symmetric 2-tensor `tangentialSym2Mode3D` identically and preserves its Frobenius norm
`h₁₁'² + 2 h₁₂'² + h₂₂'² = h₁₁² + 2 h₁₂² + h₂₂²`! -/
theorem tangentialSym2Mode3D_rotate_eq (e₁ e₂ : EuclideanSpace ℝ (Fin 3))
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (h₁₁ h₁₂ h₂₂ : ℝ) :
    let e₁' : EuclideanSpace ℝ (Fin 3) := c • e₁ + s • e₂
    let e₂' : EuclideanSpace ℝ (Fin 3) := (-s) • e₁ + c • e₂
    let h₁₁' : ℝ := c ^ 2 * h₁₁ + 2 * c * s * h₁₂ + s ^ 2 * h₂₂
    let h₁₂' : ℝ := -c * s * h₁₁ + (c ^ 2 - s ^ 2) * h₁₂ + c * s * h₂₂
    let h₂₂' : ℝ := s ^ 2 * h₁₁ - 2 * c * s * h₁₂ + c ^ 2 * h₂₂
    tangentialSym2Mode3D e₁' e₂' h₁₁' h₁₂' h₂₂' = tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ ∧
      h₁₁' ^ 2 + 2 * h₁₂' ^ 2 + h₂₂' ^ 2 = h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext u w
    rw [tangentialSym2Mode3D_apply, tangentialSym2Mode3D_apply]
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
    linear_combination
      (h₁₁ * (inner ℝ e₁ u * inner ℝ e₁ w) +
        h₁₂ * (inner ℝ e₁ u * inner ℝ e₂ w + inner ℝ e₂ u * inner ℝ e₁ w) +
        h₂₂ * (inner ℝ e₂ u * inner ℝ e₂ w)) * hcs2
  · have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
    linear_combination (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) * hcs2

/-- **Rotated 2D Wavevector Symbol Ellipticity:** for ANY `a ≥ 0`, ANY unit direction
`(c, s)` (`c² + s² = 1`), and ANY 3-component symmetric 2-tensor `(h₁₁, h₁₂, h₂₂)`, the rotated
Gaussian angular integral equals `uvSym2Symbol3D a h₁₁' h₁₂' h₂₂'` and satisfies the exact same
`NC-8` elliptic lower bound `(1 / (100000 e)) / (1 + a)^(5/2) * (h₁₁² + 2 h₁₂² + h₂₂²)`! -/
theorem uv_sym2_rotated_symbol_elliptic_3D {a c s : ℝ} (ha : 0 ≤ a) (hcs : c ^ 2 + s ^ 2 = 1)
    (h₁₁ h₁₂ h₂₂ : ℝ) :
    (1 / (100000 * Real.exp 1)) / (1 + a) ^ (5 / 2 : ℝ) * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * π),
        Real.exp (-a * (c * Real.cos θ + s * Real.sin θ) ^ 2) *
          (h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ +
            h₂₂ * Real.sin θ ^ 2) ^ 2 := by
  obtain ⟨φ, hcφ, hsφ⟩ := exists_angle_of_sq_add_sq_eq_one hcs
  set h₁₁' : ℝ := c ^ 2 * h₁₁ + 2 * c * s * h₁₂ + s ^ 2 * h₂₂
  set h₁₂' : ℝ := -c * s * h₁₁ + (c ^ 2 - s ^ 2) * h₁₂ + c * s * h₂₂
  set h₂₂' : ℝ := s ^ 2 * h₁₁ - 2 * c * s * h₁₂ + c ^ 2 * h₂₂
  have hfrob : h₁₁' ^ 2 + 2 * h₁₂' ^ 2 + h₂₂' ^ 2 = h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2 := by
    have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
    dsimp only [h₁₁', h₁₂', h₂₂']
    linear_combination (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) * hcs2
  let f : ℝ → ℝ := fun θ =>
    Real.exp (-a * (c * Real.cos θ + s * Real.sin θ) ^ 2) *
      (h₁₁ * Real.cos θ ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ + h₂₂ * Real.sin θ ^ 2) ^ 2
  have hf_per : Function.Periodic f (2 * π) := fun θ => by
    dsimp only [f]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := (periodic_two_pi_integral_shift hf_per φ).symm
  have hcongr : (∫ θ in (0 : ℝ)..(2 * π), f (θ + φ)) = uvSym2Symbol3D a h₁₁' h₁₂' h₂₂' := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [f, h₁₁', h₁₂', h₂₂']
    have hcos_add : Real.cos (θ + φ) = c * Real.cos θ - s * Real.sin θ := by
      rw [Real.cos_add, hcφ, hsφ]; ring
    have hsin_add : Real.sin (θ + φ) = s * Real.cos θ + c * Real.sin θ := by
      rw [Real.sin_add, hcφ, hsφ]; ring
    have hproj : c * Real.cos (θ + φ) + s * Real.sin (θ + φ) = Real.cos θ := by
      rw [hcos_add, hsin_add]
      linear_combination Real.cos θ * hcs
    have hquad : h₁₁ * Real.cos (θ + φ) ^ 2 +
          2 * h₁₂ * Real.cos (θ + φ) * Real.sin (θ + φ) + h₂₂ * Real.sin (θ + φ) ^ 2 =
        (c ^ 2 * h₁₁ + 2 * c * s * h₁₂ + s ^ 2 * h₂₂) * Real.cos θ ^ 2 +
        2 * (-c * s * h₁₁ + (c ^ 2 - s ^ 2) * h₁₂ + c * s * h₂₂) * Real.cos θ * Real.sin θ +
        (s ^ 2 * h₁₁ - 2 * c * s * h₁₂ + c ^ 2 * h₂₂) * Real.sin θ ^ 2 := by
      rw [hcos_add, hsin_add]; ring
    rw [hproj, hquad]
  have hsym := uv_full_sym2_symbol_elliptic_lower_3D ha h₁₁' h₁₂' h₂₂'
  rw [hfrob] at hsym
  change _ ≤ ∫ θ in (0 : ℝ)..(2 * π), f θ
  rw [hshift, hcongr]
  exact hsym

/-- **True Curved-Metric Arbitrary 2D Tangential Wavevector 2-Tensor Normal-Operator Quantization:**
lifts `NC-10`'s `curved_normal_op_sym2_quantization_3D` to ANY 2D tangential wavevector
`ξ = ξ₁ • e₁ + ξ₂ • e₂` (arbitrary direction in `T_x S_r`, ZERO bandlimit, ZERO constant loss!). -/
theorem curved_normal_op_sym2_wavevector_quantization_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min ξ₁ ξ₂ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min)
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
    (hg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ x a b - g₀ y a b| ≤ L_g * ‖x - y‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ x a b w - Dg₀ y a b w| ≤ L_Dg * ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
    ∃ lam₀ > 0, ∀ (lam h₁₁ h₁₂ h₂₂ : ℝ) (x e₁ e₂ : EuclideanSpace ℝ (Fin 3))
      (τ : ℝ → ℝ) (γ γ' γ'' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      lam₀ ≤ lam →
      x ∈ outerShell3D r₀ R → ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      let k : ℝ := √(ξ₁ ^ 2 + ξ₂ ^ 2)
      let c : ℝ := if k = 0 then 1 else ξ₁ / k
      let s : ℝ := if k = 0 then 0 else ξ₂ / k
      let e₁' : EuclideanSpace ℝ (Fin 3) := c • e₁ + s • e₂
      let e₂' : EuclideanSpace ℝ (Fin 3) := (-s) • e₁ + c • e₂
      (∀ θ ∈ Icc (0 : ℝ) (2 * π),
        τ_min ≤ τ θ ∧
        IsNonRadialGrazingGeodesic3D g₀ Dg₀ (γ θ) (γ' θ) (γ'' θ) r₀ R (τ θ) ∧
        γ θ 0 = x ∧
        let v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁' + Real.sin θ • e₂'
        γ' θ 0 = (1 / √(g₀ x v v)) • v) →
      let H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
      let ph : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z
      let N : ℝ := ∫ θ in (0 : ℝ)..(2 * π),
        (conjugatedGrazingTensorXRay3D lam (fun z => Real.cos (ph z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 +
         conjugatedGrazingTensorXRay3D lam (fun z => Real.sin (ph z) • H) (γ θ) (γ' θ) (τ θ) ^ 2)
      IntervalIntegrable (fun θ =>
        conjugatedGrazingTensorXRay3D lam (fun z => Real.cos (ph z) • H) (γ θ) (γ' θ) (τ θ) ^ 2 +
        conjugatedGrazingTensorXRay3D lam (fun z => Real.sin (ph z) • H) (γ θ) (γ' θ) (τ θ) ^ 2)
        volume 0 (2 * π) →
      ((π / (200000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) /
          (1 + (ξ₁ ^ 2 + ξ₂ ^ 2) / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) *
          (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2) ≤ N) ∧
      (N ≤ 0 → h₁₁ = 0 ∧ h₁₂ = 0 ∧ h₂₂ = 0) := by
  dsimp only
  set k : ℝ := √(ξ₁ ^ 2 + ξ₂ ^ 2)
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hk_sq : k ^ 2 = ξ₁ ^ 2 + ξ₂ ^ 2 := Real.sq_sqrt (by positivity)
  set c : ℝ := if k = 0 then 1 else ξ₁ / k
  set s : ℝ := if k = 0 then 0 else ξ₂ / k
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    split_ifs with hk0
    · norm_num
    · rw [div_pow, div_pow, ← add_div, ← hk_sq, div_self (pow_ne_zero 2 hk0)]
  have hck : k * c = ξ₁ := by
    dsimp only [c]
    split_ifs with hk0
    · have h0 : ξ₁ ^ 2 + ξ₂ ^ 2 = 0 := by rw [← hk_sq, hk0, zero_pow two_ne_zero]
      have hξ1 : ξ₁ = 0 := sq_eq_zero_iff.1 (by linarith only [h0, sq_nonneg ξ₁, sq_nonneg ξ₂])
      rw [hk0, hξ1, zero_mul]
    · exact mul_div_cancel₀ ξ₁ hk0
  have hsk : k * s = ξ₂ := by
    dsimp only [s]
    split_ifs with hk0
    · have h0 : ξ₁ ^ 2 + ξ₂ ^ 2 = 0 := by rw [← hk_sq, hk0, zero_pow two_ne_zero]
      have hξ2 : ξ₂ = 0 := sq_eq_zero_iff.1 (by linarith only [h0, sq_nonneg ξ₁, sq_nonneg ξ₂])
      rw [hk0, hξ2, zero_mul]
    · exact mul_div_cancel₀ ξ₂ hk0
  obtain ⟨lam₀, hlam₀_pos, hq⟩ := curved_normal_op_sym2_quantization_3D hr₀ hr₀R hc₀ hC₀ hMDg₀_nn
    hLg_nn hLDg_nn hτ_min hk_nn hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip
  refine ⟨lam₀, hlam₀_pos, fun lam h₁₁ h₁₂ h₂₂ x e₁ e₂ τ γ γ' γ'' hlam hx he₁ he₂ he12
    hfam hint => ?_⟩
  set e₁' : EuclideanSpace ℝ (Fin 3) := c • e₁ + s • e₂
  set e₂' : EuclideanSpace ℝ (Fin 3) := (-s) • e₁ + c • e₂
  obtain ⟨he₁', he₂', he12'⟩ := orthonormal_frame_rotate_3D he₁ he₂ he12 hcs
  set h₁₁' : ℝ := c ^ 2 * h₁₁ + 2 * c * s * h₁₂ + s ^ 2 * h₂₂
  set h₁₂' : ℝ := -c * s * h₁₁ + (c ^ 2 - s ^ 2) * h₁₂ + c * s * h₂₂
  set h₂₂' : ℝ := s ^ 2 * h₁₁ - 2 * c * s * h₁₂ + c ^ 2 * h₂₂
  obtain ⟨hH_eq, hfrob⟩ := tangentialSym2Mode3D_rotate_eq e₁ e₂ hcs h₁₁ h₁₂ h₂₂
  have hph_eq : ∀ z : EuclideanSpace ℝ (Fin 3),
      k * inner ℝ e₁' z = ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z := fun z => by
    simp only [e₁', inner_add_left, inner_smul_left, conj_trivial]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hck, hsk]
  have hcos_eq : (fun z => Real.cos (k * inner ℝ e₁' z) •
        tangentialSym2Mode3D e₁' e₂' h₁₁' h₁₂' h₂₂') =
      (fun z => Real.cos (ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z) •
        tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂) := by
    ext z u w; rw [hph_eq z, hH_eq]
  have hsin_eq : (fun z => Real.sin (k * inner ℝ e₁' z) •
        tangentialSym2Mode3D e₁' e₂' h₁₁' h₁₂' h₂₂') =
      (fun z => Real.sin (ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z) •
        tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂) := by
    ext z u w; rw [hph_eq z, hH_eq]
  have hint' : IntervalIntegrable (fun θ =>
      conjugatedGrazingTensorXRay3D lam
          (fun z => Real.cos (k * inner ℝ e₁' z) •
            tangentialSym2Mode3D e₁' e₂' h₁₁' h₁₂' h₂₂') (γ θ) (γ' θ) (τ θ) ^ 2 +
      conjugatedGrazingTensorXRay3D lam
          (fun z => Real.sin (k * inner ℝ e₁' z) •
            tangentialSym2Mode3D e₁' e₂' h₁₁' h₁₂' h₂₂') (γ θ) (γ' θ) (τ θ) ^ 2)
      volume 0 (2 * π) := by
    rw [hcos_eq, hsin_eq]; exact hint
  obtain ⟨hcoer, hzero⟩ := hq lam h₁₁' h₁₂' h₂₂' x e₁' e₂' τ γ γ' γ'' hlam hx he₁' he₂' he12'
    hfam hint'
  rw [hcos_eq, hsin_eq, hk_sq, hfrob] at hcoer
  refine ⟨hcoer, fun hnp => ?_⟩
  rw [hcos_eq, hsin_eq] at hzero
  obtain ⟨ha, hb, hc'⟩ := hzero hnp
  have hsum0 : h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2 = 0 := by
    rw [← hfrob]
    change h₁₁' ^ 2 + 2 * h₁₂' ^ 2 + h₂₂' ^ 2 = 0
    rw [ha, hb, hc']; norm_num
  refine ⟨sq_eq_zero_iff.1 (by linarith only [hsum0, sq_nonneg h₁₁, sq_nonneg h₁₂, sq_nonneg h₂₂]),
    sq_eq_zero_iff.1 (by linarith only [hsum0, sq_nonneg h₁₁, sq_nonneg h₁₂, sq_nonneg h₂₂]),
    sq_eq_zero_iff.1 (by linarith only [hsum0, sq_nonneg h₁₁, sq_nonneg h₁₂, sq_nonneg h₂₂])⟩

/-! ## Section 2: Exact 1D & 2D Periodic Trigonometric Orthogonality and Parseval Identity -/

/-- Elementary quadratic absorption `(1/2) b² - (a - b)² ≤ a²`. -/
private theorem half_sq_sub_err_sq_le (a b : ℝ) : (1 / 2) * b ^ 2 - (a - b) ^ 2 ≤ a ^ 2 := by
  nlinarith only [sq_nonneg (a - (1 / 2) * b - (1 / 2) * (a - b)), sq_nonneg (2 * a - b)]

/-- Self-contained `Finset.sum` continuity helper. -/
private theorem continuous_finset_sum_aux {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Self-contained `Finset.sum` interval-integrability helper. -/
private theorem intervalIntegrable_finset_sum_aux {ι : Type*} {a b : ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Self-contained `Finset.sum` interval-integral linearity helper. -/
private theorem intervalIntegral_finset_sum_aux {ι : Type*} {a b : ℝ} {s : Finset ι}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum_aux s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Exact 1D integral `∫ t in 0..2π, cos(n t) = 0` for every nonzero integer `n : ℤ`. -/
theorem integral_cos_int_mul_zero_two_pi {n : ℤ} (hn : n ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * π), Real.cos ((n : ℝ) * t)) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x => Real.sin ((n : ℝ) * x) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
    intro t _
    have hm : HasDerivAt (fun x : ℝ => (n : ℝ) * x) (n : ℝ) t := by
      have h0 := (hasDerivAt_id t).const_mul (n : ℝ)
      change HasDerivAt (fun x : ℝ => (n : ℝ) * x) ((n : ℝ) * 1) t at h0
      rwa [mul_one] at h0
    have h1 : HasDerivAt (fun x : ℝ => Real.sin ((n : ℝ) * x))
        (Real.cos ((n : ℝ) * t) * (n : ℝ)) t :=
      (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t hm
    simpa only [mul_div_cancel_right₀ _ hnR] using h1.div_const (n : ℝ)
  have hint : IntervalIntegrable (fun t : ℝ => Real.cos ((n : ℝ) * t)) volume 0 (2 * π) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h2pi : Real.sin ((n : ℝ) * (2 * π)) = 0 := by
    have h := Real.sin_int_mul_pi (2 * n)
    push_cast at h
    simpa [mul_comm, mul_assoc, mul_left_comm] using h
  rw [h2pi, mul_zero, Real.sin_zero, zero_div, sub_self]

/-- Exact 1D integral `∫ t in 0..2π, sin(n t) = 0` for every integer `n : ℤ`. -/
theorem integral_sin_int_mul_zero_two_pi (n : ℤ) :
    (∫ t in (0 : ℝ)..(2 * π), Real.sin ((n : ℝ) * t)) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun x => -Real.cos ((n : ℝ) * x) / (n : ℝ)) (Real.sin ((n : ℝ) * t)) t := by
      intro t _
      have hm : HasDerivAt (fun x : ℝ => (n : ℝ) * x) (n : ℝ) t := by
        have h0 := (hasDerivAt_id t).const_mul (n : ℝ)
        change HasDerivAt (fun x : ℝ => (n : ℝ) * x) ((n : ℝ) * 1) t at h0
        rwa [mul_one] at h0
      have h1 : HasDerivAt (fun x : ℝ => Real.cos ((n : ℝ) * x))
          (-Real.sin ((n : ℝ) * t) * (n : ℝ)) t :=
        (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t hm
      have h2 : HasDerivAt (fun x : ℝ => -Real.cos ((n : ℝ) * x))
          (Real.sin ((n : ℝ) * t) * (n : ℝ)) t := by
        have h2' := h1.neg
        change HasDerivAt (fun x : ℝ => -Real.cos ((n : ℝ) * x))
          (-(-Real.sin ((n : ℝ) * t) * (n : ℝ))) t at h2'
        rwa [neg_mul, neg_neg] at h2'
      simpa only [mul_div_cancel_right₀ _ hnR] using h2.div_const (n : ℝ)
    have hint : IntervalIntegrable (fun t : ℝ => Real.sin ((n : ℝ) * t)) volume 0 (2 * π) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    rw [Real.cos_int_mul_two_pi n, mul_zero, Real.cos_zero, sub_self]

/-- Exact 1D shifted cosine integral on `[0, 2π]`. -/
private theorem integral_cos_linear_two_pi (a : ℝ) (n : ℤ) :
    (∫ y in (0 : ℝ)..(2 * π), Real.cos (a + (n : ℝ) * y)) =
      Real.cos a * (∫ y in (0 : ℝ)..(2 * π), Real.cos ((n : ℝ) * y)) := by
  have hcongr : (∫ y in (0 : ℝ)..(2 * π), Real.cos (a + (n : ℝ) * y)) =
      ∫ y in (0 : ℝ)..(2 * π),
        (Real.cos a * Real.cos ((n : ℝ) * y) - Real.sin a * Real.sin ((n : ℝ) * y)) :=
    intervalIntegral.integral_congr fun y _ => Real.cos_add _ _
  rw [hcongr]
  have hc1 : Continuous (fun y : ℝ => Real.cos a * Real.cos ((n : ℝ) * y)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hc2 : Continuous (fun y : ℝ => Real.sin a * Real.sin ((n : ℝ) * y)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) 0 (2 * π))
        (hc2.intervalIntegrable (μ := volume) 0 (2 * π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_int_mul_zero_two_pi n, mul_zero, sub_zero]

/-- Exact 1D shifted sine integral on `[0, 2π]`. -/
private theorem integral_sin_linear_two_pi (a : ℝ) (n : ℤ) :
    (∫ y in (0 : ℝ)..(2 * π), Real.sin (a + (n : ℝ) * y)) =
      Real.sin a * (∫ y in (0 : ℝ)..(2 * π), Real.cos ((n : ℝ) * y)) := by
  have hcongr : (∫ y in (0 : ℝ)..(2 * π), Real.sin (a + (n : ℝ) * y)) =
      ∫ y in (0 : ℝ)..(2 * π),
        (Real.sin a * Real.cos ((n : ℝ) * y) + Real.cos a * Real.sin ((n : ℝ) * y)) :=
    intervalIntegral.integral_congr fun y _ => Real.sin_add _ _
  rw [hcongr]
  have hc1 : Continuous (fun y : ℝ => Real.sin a * Real.cos ((n : ℝ) * y)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hc2 : Continuous (fun y : ℝ => Real.cos a * Real.sin ((n : ℝ) * y)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 (2 * π))
        (hc2.intervalIntegrable (μ := volume) 0 (2 * π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_int_mul_zero_two_pi n, mul_zero, add_zero]

/-- Exact 2D periodic cosine integral on `[0, 2π]²`: vanishes for every nonzero `m : ℤ × ℤ`. -/
theorem integral_2D_cos_zero_two_pi {m : ℤ × ℤ} (hm : m ≠ (0, 0)) :
    (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
      Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) = 0 := by
  simp_rw [integral_cos_linear_two_pi]
  rw [intervalIntegral.integral_mul_const]
  by_cases hm1 : m.1 ≠ 0
  · rw [integral_cos_int_mul_zero_two_pi hm1, zero_mul]
  · push Not at hm1
    have hm2 : m.2 ≠ 0 := by
      intro h0; exact hm (Prod.ext hm1 h0)
    rw [integral_cos_int_mul_zero_two_pi hm2, mul_zero]

/-- Exact 2D periodic sine integral on `[0, 2π]²`: vanishes for EVERY `m : ℤ × ℤ`. -/
theorem integral_2D_sin_zero_two_pi (m : ℤ × ℤ) :
    (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
      Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) = 0 := by
  simp_rw [integral_sin_linear_two_pi]
  rw [intervalIntegral.integral_mul_const, integral_sin_int_mul_zero_two_pi m.1, zero_mul]

/-- Exact 2D mode-pair orthogonality helper on `[0, 2π]²` for any two half-lattice modes
`m, n : ℤ × ℤ` with `m + n ≠ (0, 0)`. -/
private theorem trig_2D_pair_integral (m n : ℤ × ℤ) (hsum : m + n ≠ (0, 0))
    (Am Bm An Bn : ℝ) :
    (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
      (Am * Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
        Bm * Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
      (An * Real.cos ((n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂) +
        Bn * Real.sin ((n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂))) =
      if m = n then 2 * π ^ 2 * (Am * An + Bm * Bn) else 0 := by
  let p : ℤ × ℤ := m + n
  let d : ℤ × ℤ := m - n
  have hpt : ∀ y₁ y₂ : ℝ,
      (Am * Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
        Bm * Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
      (An * Real.cos ((n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂) +
        Bn * Real.sin ((n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂)) =
      ((Am * An + Bm * Bn) / 2) * Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂) +
      ((Am * An - Bm * Bn) / 2) * Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂) +
      ((Am * Bn + Bm * An) / 2) * Real.sin ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂) +
      ((Bm * An - Am * Bn) / 2) * Real.sin ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂) := by
    intro y₁ y₂
    set α : ℝ := (m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂
    set β : ℝ := (n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂
    have hαpβ : (p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂ = α + β := by
      simp only [p, Prod.fst_add, Prod.snd_add, Int.cast_add, α, β]; ring
    have hαmβ : (d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂ = α - β := by
      simp only [d, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, α, β]; ring
    change (Am * Real.cos α + Bm * Real.sin α) * (An * Real.cos β + Bn * Real.sin β) = _
    rw [hαpβ, hαmβ, Real.cos_add α β, Real.cos_sub α β, Real.sin_add α β, Real.sin_sub α β]
    ring
  have hcongr : (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
        (Am * Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
          Bm * Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
        (An * Real.cos ((n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂) +
          Bn * Real.sin ((n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂))) =
      ((Am * An + Bm * Bn) / 2) *
        (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
          Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂)) +
      ((Am * An - Bm * Bn) / 2) *
        (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
          Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) +
      ((Am * Bn + Bm * An) / 2) *
        (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
          Real.sin ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) +
      ((Bm * An - Am * Bn) / 2) *
        (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
          Real.sin ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂)) := by
    have h1 : ∀ y₁ : ℝ, (∫ y₂ in (0 : ℝ)..(2 * π),
          (Am * Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
            Bm * Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
          (An * Real.cos ((n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂) +
            Bn * Real.sin ((n.1 : ℝ) * y₁ + (n.2 : ℝ) * y₂))) =
        ((Am * An + Bm * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂)) +
        ((Am * An - Bm * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) +
        ((Am * Bn + Bm * An) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.sin ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) +
        ((Bm * An - Am * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.sin ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂)) := by
      intro y₁
      rw [intervalIntegral.integral_congr fun y₂ _ => hpt y₁ y₂]
      have hcd : Continuous (fun y₂ : ℝ =>
          ((Am * An + Bm * Bn) / 2) * Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂)) :=
        continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.add (continuous_const.mul continuous_id)))
      have hcp : Continuous (fun y₂ : ℝ =>
          ((Am * An - Bm * Bn) / 2) * Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) :=
        continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.add (continuous_const.mul continuous_id)))
      have hsp : Continuous (fun y₂ : ℝ =>
          ((Am * Bn + Bm * An) / 2) * Real.sin ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) :=
        continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.add (continuous_const.mul continuous_id)))
      have hsd : Continuous (fun y₂ : ℝ =>
          ((Bm * An - Am * Bn) / 2) * Real.sin ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂)) :=
        continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.add (continuous_const.mul continuous_id)))
      have h12 : Continuous (fun y₂ : ℝ =>
          ((Am * An + Bm * Bn) / 2) * Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂) +
          ((Am * An - Bm * Bn) / 2) * Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) := hcd.add hcp
      have h123 : Continuous (fun y₂ : ℝ =>
          ((Am * An + Bm * Bn) / 2) * Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂) +
          ((Am * An - Bm * Bn) / 2) * Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂) +
          ((Am * Bn + Bm * An) / 2) * Real.sin ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) := h12.add hsp
      rw [intervalIntegral.integral_add (h123.intervalIntegrable (μ := volume) 0 (2 * π))
            (hsd.intervalIntegrable (μ := volume) 0 (2 * π)),
        intervalIntegral.integral_add (h12.intervalIntegrable (μ := volume) 0 (2 * π))
            (hsp.intervalIntegrable (μ := volume) 0 (2 * π)),
        intervalIntegral.integral_add (hcd.intervalIntegrable (μ := volume) 0 (2 * π))
            (hcp.intervalIntegrable (μ := volume) 0 (2 * π)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [h1]
    have hcd1 : Continuous (fun y₁ : ℝ =>
        ((Am * An + Bm * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂))) := by
      simp_rw [integral_cos_linear_two_pi]
      exact continuous_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have hcp1 : Continuous (fun y₁ : ℝ =>
        ((Am * An - Bm * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂))) := by
      simp_rw [integral_cos_linear_two_pi]
      exact continuous_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have hsp1 : Continuous (fun y₁ : ℝ =>
        ((Am * Bn + Bm * An) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.sin ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂))) := by
      simp_rw [integral_sin_linear_two_pi]
      exact continuous_const.mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have hsd1 : Continuous (fun y₁ : ℝ =>
        ((Bm * An - Am * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.sin ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂))) := by
      simp_rw [integral_sin_linear_two_pi]
      exact continuous_const.mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have h12 : Continuous (fun y₁ : ℝ =>
        ((Am * An + Bm * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂)) +
        ((Am * An - Bm * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂))) := hcd1.add hcp1
    have h123 : Continuous (fun y₁ : ℝ =>
        ((Am * An + Bm * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.cos ((d.1 : ℝ) * y₁ + (d.2 : ℝ) * y₂)) +
        ((Am * An - Bm * Bn) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.cos ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂)) +
        ((Am * Bn + Bm * An) / 2) *
          (∫ y₂ in (0 : ℝ)..(2 * π), Real.sin ((p.1 : ℝ) * y₁ + (p.2 : ℝ) * y₂))) := h12.add hsp1
    rw [intervalIntegral.integral_add (h123.intervalIntegrable (μ := volume) 0 (2 * π))
          (hsd1.intervalIntegrable (μ := volume) 0 (2 * π)),
      intervalIntegral.integral_add (h12.intervalIntegrable (μ := volume) 0 (2 * π))
          (hsp1.intervalIntegrable (μ := volume) 0 (2 * π)),
      intervalIntegral.integral_add (hcd1.intervalIntegrable (μ := volume) 0 (2 * π))
          (hcp1.intervalIntegrable (μ := volume) 0 (2 * π)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcongr, integral_2D_cos_zero_two_pi hsum, integral_2D_sin_zero_two_pi p,
    integral_2D_sin_zero_two_pi d]
  split_ifs with hmn
  · have hd0 : d = (0, 0) := sub_eq_zero.2 hmn
    have hd1 : d.1 = 0 := congrArg Prod.fst hd0
    have hd2 : d.2 = 0 := congrArg Prod.snd hd0
    rw [hd1, hd2]
    simp only [Int.cast_zero, zero_mul, add_zero, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    ring
  · have hd_ne : d ≠ (0, 0) := sub_ne_zero.2 hmn
    rw [integral_2D_cos_zero_two_pi hd_ne]
    ring

/-- **Exact 2D Periodic Trigonometric `Finset` Parseval Identity:** for ANY finite half-lattice
mode set `s : Finset (ℤ × ℤ)` (`∀ m ∈ s, ∀ n ∈ s, m + n ≠ (0, 0)`) and ANY real mode amplitudes
`A B : ℤ × ℤ → ℝ`,
`∫ y₁ in 0..2π, ∫ y₂ in 0..2π, (∑ m ∈ s, (A m * cos(m₁ y₁ + m₂ y₂) + B m * sin(m₁ y₁ + m₂ y₂)))² =
  2 * π² * ∑ m ∈ s, (A m² + B m²)`. -/
theorem trig_2D_parseval_finset (s : Finset (ℤ × ℤ))
    (hs : ∀ m ∈ s, ∀ n ∈ s, m + n ≠ (0, 0)) (A B : ℤ × ℤ → ℝ) :
    (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
      (∑ m ∈ s, (A m * Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
        B m * Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂))) ^ 2) =
      2 * π ^ 2 * ∑ m ∈ s, (A m ^ 2 + B m ^ 2) := by
  let term : ℤ × ℤ → ℝ → ℝ → ℝ := fun m y₁ y₂ =>
    A m * Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
    B m * Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)
  have hterm_c : ∀ m : ℤ × ℤ, Continuous (fun p : ℝ × ℝ => term m p.1 p.2) := fun m =>
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).add
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))
  have hsq : ∀ y₁ y₂ : ℝ, (∑ m ∈ s, term m y₁ y₂) ^ 2 =
      ∑ m ∈ s, ∑ n ∈ s, term m y₁ y₂ * term n y₁ y₂ := fun y₁ y₂ => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
  have hinner : ∀ y₁ : ℝ, (∫ y₂ in (0 : ℝ)..(2 * π), (∑ m ∈ s, term m y₁ y₂) ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s, ∫ y₂ in (0 : ℝ)..(2 * π), term m y₁ y₂ * term n y₁ y₂ := by
    intro y₁
    simp_rw [hsq y₁]
    rw [intervalIntegral_finset_sum_aux]
    · refine Finset.sum_congr rfl fun m _ => intervalIntegral_finset_sum_aux fun n _ => ?_
      exact (((hterm_c m).comp (continuous_const.prodMk continuous_id)).mul
        ((hterm_c n).comp (continuous_const.prodMk continuous_id))).intervalIntegrable
        (μ := volume) 0 (2 * π)
    · intro m _
      refine Continuous.intervalIntegrable (μ := volume) ?_ 0 (2 * π)
      exact continuous_finset_sum_aux s fun n _ =>
        ((hterm_c m).comp (continuous_const.prodMk continuous_id)).mul
          ((hterm_c n).comp (continuous_const.prodMk continuous_id))
  change (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π), (∑ m ∈ s, term m y₁ y₂) ^ 2) = _
  simp_rw [hinner]
  have hint_mn : ∀ m n : ℤ × ℤ, Continuous (fun y₁ : ℝ =>
      ∫ y₂ in (0 : ℝ)..(2 * π), term m y₁ y₂ * term n y₁ y₂) := by
    intro m n
    have hprod_c : Continuous (fun p : ℝ × ℝ => term m p.1 p.2 * term n p.1 p.2) :=
      (hterm_c m).mul (hterm_c n)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y₁ y₂ => term m y₁ y₂ * term n y₁ y₂) hprod_c 0 (2 * π)
  rw [intervalIntegral_finset_sum_aux]
  · calc ∑ m ∈ s, ∫ y₁ in (0 : ℝ)..(2 * π), ∑ n ∈ s,
            ∫ y₂ in (0 : ℝ)..(2 * π), term m y₁ y₂ * term n y₁ y₂
        = ∑ m ∈ s, ∑ n ∈ s, ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
            term m y₁ y₂ * term n y₁ y₂ := by
          refine Finset.sum_congr rfl fun m _ => intervalIntegral_finset_sum_aux fun n _ =>
            (hint_mn m n).intervalIntegrable (μ := volume) 0 (2 * π)
      _ = ∑ m ∈ s, ∑ n ∈ s, if m = n then 2 * π ^ 2 * (A m * A n + B m * B n) else 0 := by
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn =>
            trig_2D_pair_integral m n (hs m hm n hn) (A m) (B m) (A n) (B n)
      _ = ∑ m ∈ s, 2 * π ^ 2 * (A m ^ 2 + B m ^ 2) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.sum_ite_eq, hm, ↓reduceIte]
          ring
      _ = 2 * π ^ 2 * ∑ m ∈ s, (A m ^ 2 + B m ^ 2) := (Finset.mul_sum _ _ _).symm
  · intro m _
    exact (continuous_finset_sum_aux s fun n _ => hint_mn m n).intervalIntegrable
      (μ := volume) 0 (2 * π)

/-! ## Section 3: Curved Spherical Cap Geometry, Cap Freezing & Multi-Mode Quantization -/

/-- **Explicit Curved Spherical Cap Basepoint** on `S_r` around `x₀ = r • e₃` parameterized by
dimensionless periodic coordinates `(y₁, y₂) ∈ [0, 2π]²` (`u_i = (L / (2π)) y_i ∈ [0, L]`):
`x_cap(y₁, y₂) = √(r² - u₁² - u₂²) • e₃ + u₁ • e₁ + u₂ • e₂`. -/
noncomputable def sphericalCapPoint3D (e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)) (r L y₁ y₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let u₁ : ℝ := (L / (2 * π)) * y₁
  let u₂ : ℝ := (L / (2 * π)) * y₂
  √(r ^ 2 - u₁ ^ 2 - u₂ ^ 2) • e₃ + u₁ • e₁ + u₂ • e₂

/-- **Explicit Gram–Schmidt Curved Tangent Frame** `(e₁_cap, e₂_cap)` orthogonal to
`sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂` on `S_r`! -/
noncomputable def sphericalCapFrameE1_3D (e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)) (r L y₁ y₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let n : EuclideanSpace ℝ (Fin 3) := (1 / r) • sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂
  let v₁ : EuclideanSpace ℝ (Fin 3) := e₁ - inner ℝ n e₁ • n
  (1 / ‖v₁‖) • v₁

noncomputable def sphericalCapFrameE2_3D (e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)) (r L y₁ y₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let n : EuclideanSpace ℝ (Fin 3) := (1 / r) • sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂
  let e₁c := sphericalCapFrameE1_3D e₁ e₂ e₃ r L y₁ y₂
  let v₂ : EuclideanSpace ℝ (Fin 3) := e₂ - inner ℝ n e₂ • n - inner ℝ e₁c e₂ • e₁c
  (1 / ‖v₂‖) • v₂

/-- Exact geometric properties of the curved spherical cap `sphericalCapPoint3D` and its
Gram–Schmidt orthonormal tangent frame for any `0 < L ≤ r / 4`:
- stays strictly on `S_r ⊂ outerShell3D r₀ R`;
- exact center normalization at `(0, 0)`: `x(0,0) = r • e₃`, `e₁(0,0) = e₁`, `e₂(0,0) = e₂`;
- **EXACT** tangential projections `⟨e₁, x(y)⟩ = (L / (2π)) y₁`, `⟨e₂, x(y)⟩ = (L / (2π)) y₂`;
- strict tangency `⟨x(y), e₁(y)⟩ = 0`, `⟨x(y), e₂(y)⟩ = 0`, orthonormality, and `O(L)` closeness
  `‖x(y) - r • e₃‖ ≤ 2 L`, `‖e₁(y) - e₁‖ ≤ (8 / r₀) L`, `‖e₂(y) - e₂‖ ≤ (8 / r₀) L`! -/
theorem sphericalCapFrame3D_properties {r₀ R r L : ℝ} {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hr_lo : r₀ ≤ r) (hr_hi : r ≤ R) (hL_pos : 0 < L) (hL_le : L ≤ r / 4)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (he12 : inner ℝ e₁ e₂ = 0) (he13 : inner ℝ e₁ e₃ = 0) (he23 : inner ℝ e₂ e₃ = 0) :
    (sphericalCapPoint3D e₁ e₂ e₃ r L 0 0 = r • e₃ ∧
      sphericalCapFrameE1_3D e₁ e₂ e₃ r L 0 0 = e₁ ∧
      sphericalCapFrameE2_3D e₁ e₂ e₃ r L 0 0 = e₂) ∧
    ∀ y₁ ∈ Icc (0 : ℝ) (2 * π), ∀ y₂ ∈ Icc (0 : ℝ) (2 * π),
      let x := sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂
      let e₁c := sphericalCapFrameE1_3D e₁ e₂ e₃ r L y₁ y₂
      let e₂c := sphericalCapFrameE2_3D e₁ e₂ e₃ r L y₁ y₂
      x ∈ outerShell3D r₀ R ∧
      ‖x - r • e₃‖ ≤ 2 * L ∧
      inner ℝ e₁ x = (L / (2 * π)) * y₁ ∧
      inner ℝ e₂ x = (L / (2 * π)) * y₂ ∧
      ‖e₁c‖ = 1 ∧ ‖e₂c‖ = 1 ∧ inner ℝ e₁c e₂c = 0 ∧
      inner ℝ x e₁c = 0 ∧ inner ℝ x e₂c = 0 ∧
      ‖e₁c - e₁‖ ≤ (8 / r₀) * L ∧ ‖e₂c - e₂‖ ≤ (8 / r₀) * L := by
  have hr_pos : 0 < r := hr₀.trans_le hr_lo
  have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he33 : inner ℝ e₃ e₃ = 1 := by rw [real_inner_self_eq_norm_sq, he₃, one_pow]
  have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
  have he31 : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm, he13]
  have he32 : inner ℝ e₃ e₂ = 0 := by rw [real_inner_comm, he23]
  -- Part 1: exact center normalization at (0, 0).
  have hcenter : sphericalCapPoint3D e₁ e₂ e₃ r L 0 0 = r • e₃ ∧
      sphericalCapFrameE1_3D e₁ e₂ e₃ r L 0 0 = e₁ ∧
      sphericalCapFrameE2_3D e₁ e₂ e₃ r L 0 0 = e₂ := by
    have hx0 : sphericalCapPoint3D e₁ e₂ e₃ r L 0 0 = r • e₃ := by
      simp [sphericalCapPoint3D, Real.sqrt_sq hr_pos.le]
    have hn0 : (1 / r) • sphericalCapPoint3D e₁ e₂ e₃ r L 0 0 = e₃ := by
      rw [hx0, smul_smul, one_div_mul_cancel hr_pos.ne', one_smul]
    have he10 : sphericalCapFrameE1_3D e₁ e₂ e₃ r L 0 0 = e₁ := by
      dsimp only [sphericalCapFrameE1_3D]
      rw [hn0, he31, zero_smul, sub_zero, he₁, div_one, one_smul]
    have he20 : sphericalCapFrameE2_3D e₁ e₂ e₃ r L 0 0 = e₂ := by
      dsimp only [sphericalCapFrameE2_3D]
      rw [hn0, he10, he32, he12]
      simp only [zero_smul, sub_zero, he₂, div_one, one_smul]
    exact ⟨hx0, he10, he20⟩
  refine ⟨hcenter, fun y₁ hy₁ y₂ hy₂ => ?_⟩
  set u₁ : ℝ := (L / (2 * π)) * y₁
  set u₂ : ℝ := (L / (2 * π)) * y₂
  have hu₁_nn : 0 ≤ u₁ := mul_nonneg (by positivity) hy₁.1
  have hu₂_nn : 0 ≤ u₂ := mul_nonneg (by positivity) hy₂.1
  have hu₁_le : u₁ ≤ L := by
    have h := mul_le_mul_of_nonneg_left hy₁.2 (by positivity : (0 : ℝ) ≤ L / (2 * π))
    rwa [div_mul_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)] at h
  have hu₂_le : u₂ ≤ L := by
    have h := mul_le_mul_of_nonneg_left hy₂.2 (by positivity : (0 : ℝ) ≤ L / (2 * π))
    rwa [div_mul_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)] at h
  have hrad_nn : 0 ≤ r ^ 2 - u₁ ^ 2 - u₂ ^ 2 := by
    have h1 : u₁ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hu₁_nn hu₁_le 2
    have h2 : u₂ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hu₂_nn hu₂_le 2
    have h3 : L ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le 2
    nlinarith only [h1, h2, h3, sq_nonneg r]
  set z₃ : ℝ := √(r ^ 2 - u₁ ^ 2 - u₂ ^ 2)
  have hz₃_nn : 0 ≤ z₃ := Real.sqrt_nonneg _
  have hz₃_sq : z₃ ^ 2 = r ^ 2 - u₁ ^ 2 - u₂ ^ 2 := Real.sq_sqrt hrad_nn
  have hz₃_le : z₃ ≤ r := by
    have h : z₃ ^ 2 ≤ r ^ 2 := by linarith only [hz₃_sq, sq_nonneg u₁, sq_nonneg u₂]
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hz₃_nn, Real.sqrt_sq hr_pos.le] at this
  set x := sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂
  have hx_def : x = z₃ • e₃ + u₁ • e₁ + u₂ • e₂ := rfl
  have hx_norm : ‖x‖ = r := by
    have hsq : ‖x‖ ^ 2 = r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hx_def]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he11, he22, he33, he12, he21, he13, he31, he23, he32]
      linarith only [hz₃_sq]
    have h := Real.sqrt_sq (norm_nonneg x)
    rw [hsq, Real.sqrt_sq hr_pos.le] at h
    exact h.symm
  have hx_shell : x ∈ outerShell3D r₀ R := ⟨by linarith only [hx_norm, hr_lo],
    by linarith only [hx_norm, hr_hi]⟩
  have hproj1 : inner ℝ e₁ x = u₁ := by
    rw [hx_def]; simp only [inner_add_right, inner_smul_right, he11, he12, he13]; ring
  have hproj2 : inner ℝ e₂ x = u₂ := by
    rw [hx_def]; simp only [inner_add_right, inner_smul_right, he21, he22, he23]; ring
  have hx_dist : ‖x - r • e₃‖ ≤ 2 * L := by
    have hdiff : x - r • e₃ = (z₃ - r) • e₃ + u₁ • e₁ + u₂ • e₂ := by
      rw [hx_def, sub_smul]; abel
    have hsq : ‖x - r • e₃‖ ^ 2 = 2 * r * (r - z₃) := by
      rw [← real_inner_self_eq_norm_sq, hdiff]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he11, he22, he33, he12, he21, he13, he31, he23, he32]
      linarith only [hz₃_sq]
    have hrz : r * (r - z₃) ≤ u₁ ^ 2 + u₂ ^ 2 := by
      have h1 : (r + z₃) * (r - z₃) = u₁ ^ 2 + u₂ ^ 2 := by linarith only [hz₃_sq]
      have h2 : r * (r - z₃) ≤ (r + z₃) * (r - z₃) :=
        mul_le_mul_of_nonneg_right (by linarith only [hz₃_nn]) (by linarith only [hz₃_le])
      linarith only [h1, h2]
    have hsq_le : ‖x - r • e₃‖ ^ 2 ≤ (2 * L) ^ 2 := by
      have h1 : u₁ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hu₁_nn hu₁_le 2
      have h2 : u₂ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hu₂_nn hu₂_le 2
      nlinarith only [hsq, hrz, h1, h2]
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
  -- Gram–Schmidt unit normal `n = (1 / r) • x` and tangent frame `(e₁c, e₂c)`.
  set n : EuclideanSpace ℝ (Fin 3) := (1 / r) • x
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / r), hx_norm,
      one_div_mul_cancel hr_pos.ne']
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]
  have hne1 : inner ℝ n e₁ = u₁ / r := by
    rw [real_inner_comm]; dsimp only [n]; rw [inner_smul_right, hproj1]; ring
  have hne2 : inner ℝ n e₂ = u₂ / r := by
    rw [real_inner_comm]; dsimp only [n]; rw [inner_smul_right, hproj2]; ring
  set v₁ : EuclideanSpace ℝ (Fin 3) := e₁ - inner ℝ n e₁ • n
  have hv₁_diff : ‖v₁ - e₁‖ ≤ L / r := by
    have hsub : v₁ - e₁ = -(inner ℝ n e₁ • n) := by dsimp only [v₁]; abel
    rw [hsub, norm_neg, norm_smul, hn_norm, mul_one, Real.norm_eq_abs, hne1,
      abs_of_nonneg (div_nonneg hu₁_nn hr_pos.le)]
    exact div_le_div_of_nonneg_right hu₁_le hr_pos.le
  have hv₁_pos : 0 < ‖v₁‖ := by
    have hrev : ‖e₁‖ - ‖v₁‖ ≤ ‖v₁ - e₁‖ := by
      have h := abs_norm_sub_norm_le e₁ v₁
      rw [norm_sub_rev e₁ v₁] at h
      exact (le_abs_self _).trans h
    have hLr : L / r ≤ 1 / 4 := (div_le_iff₀ hr_pos).2 (by linarith only [hL_le])
    linarith only [hrev, he₁, hv₁_diff, hLr]
  set e₁c := sphericalCapFrameE1_3D e₁ e₂ e₃ r L y₁ y₂
  have he₁c_def : e₁c = (1 / ‖v₁‖) • v₁ := rfl
  have he₁c_norm : ‖e₁c‖ = 1 := by
    rw [he₁c_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      one_div_mul_cancel hv₁_pos.ne']
  have he₁c_n : inner ℝ n e₁c = 0 := by
    rw [he₁c_def, inner_smul_right]
    have h1 : inner ℝ n v₁ = 0 := by
      dsimp only [v₁]; rw [inner_sub_right, inner_smul_right, hnn, mul_one, sub_self]
    rw [h1, mul_zero]
  have he₁c_x : inner ℝ x e₁c = 0 := by
    have hx_eq : x = r • n := by
      dsimp only [n]; rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
    rw [hx_eq, inner_smul_left, conj_trivial, he₁c_n, mul_zero]
  have he₁c_diff : ‖e₁c - e₁‖ ≤ (2 / r) * L := by
    have h1 : ‖e₁c - v₁‖ = |1 - ‖v₁‖| := by
      have hsub : e₁c - v₁ = (1 / ‖v₁‖ - 1) • v₁ := by rw [he₁c_def, sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      calc |1 / ‖v₁‖ - 1| * ‖v₁‖ = |1 / ‖v₁‖ - 1| * |‖v₁‖| := by rw [abs_of_pos hv₁_pos]
        _ = |(1 / ‖v₁‖ - 1) * ‖v₁‖| := (abs_mul _ _).symm
        _ = |1 - ‖v₁‖| := by rw [sub_mul, one_div_mul_cancel hv₁_pos.ne', one_mul]
    have h2 : |1 - ‖v₁‖| ≤ ‖v₁ - e₁‖ := by
      rw [← he₁, norm_sub_rev v₁ e₁]; exact abs_norm_sub_norm_le e₁ v₁
    have htr : ‖e₁c - e₁‖ ≤ ‖e₁c - v₁‖ + ‖v₁ - e₁‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (e₁c - v₁) (v₁ - e₁)
    linarith only [htr, h1, h2, hv₁_diff, show 2 * (L / r) = (2 / r) * L by ring]
  -- Second tangent vector `e₂c`.
  set v₂ : EuclideanSpace ℝ (Fin 3) := e₂ - inner ℝ n e₂ • n - inner ℝ e₁c e₂ • e₁c
  have hv₂_diff : ‖v₂ - e₂‖ ≤ (3 / r) * L := by
    have hsub : v₂ - e₂ = -(inner ℝ n e₂ • n) + -(inner ℝ e₁c e₂ • e₁c) := by
      dsimp only [v₂]; abel
    rw [hsub]
    have ht1 : ‖-(inner ℝ n e₂ • n)‖ ≤ L / r := by
      rw [norm_neg, norm_smul, hn_norm, mul_one, Real.norm_eq_abs, hne2,
        abs_of_nonneg (div_nonneg hu₂_nn hr_pos.le)]
      exact div_le_div_of_nonneg_right hu₂_le hr_pos.le
    have ht2 : ‖-(inner ℝ e₁c e₂ • e₁c)‖ ≤ (2 / r) * L := by
      rw [norm_neg, norm_smul, he₁c_norm, mul_one, Real.norm_eq_abs]
      have hsub_in : inner ℝ e₁c e₂ = inner ℝ (e₁c - e₁) e₂ := by
        rw [inner_sub_left, he12, sub_zero]
      rw [hsub_in]
      have hcs := abs_real_inner_le_norm (e₁c - e₁) e₂
      rw [he₂, mul_one] at hcs
      exact hcs.trans he₁c_diff
    have htr := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    linarith only [htr, show L / r + (2 / r) * L = (3 / r) * L by ring]
  have hv₂_pos : 0 < ‖v₂‖ := by
    have hrev : ‖e₂‖ - ‖v₂‖ ≤ ‖v₂ - e₂‖ := by
      have h := abs_norm_sub_norm_le e₂ v₂
      rw [norm_sub_rev e₂ v₂] at h
      exact (le_abs_self _).trans h
    have h3Lr : (3 / r) * L ≤ 3 / 4 := by
      have h := mul_le_mul_of_nonneg_left hL_le (by positivity : (0 : ℝ) ≤ 3 / r)
      have hrew : (3 / r) * (r / 4) = 3 / 4 := by field_simp [hr_pos.ne']
      linarith only [h, hrew]
    linarith only [hrev, he₂, hv₂_diff, h3Lr]
  set e₂c := sphericalCapFrameE2_3D e₁ e₂ e₃ r L y₁ y₂
  have he₂c_def : e₂c = (1 / ‖v₂‖) • v₂ := rfl
  have he₂c_norm : ‖e₂c‖ = 1 := by
    rw [he₂c_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      one_div_mul_cancel hv₂_pos.ne']
  have he₁c_in_self : inner ℝ e₁c e₁c = 1 := by rw [real_inner_self_eq_norm_sq, he₁c_norm, one_pow]
  have he₁c_e₂c : inner ℝ e₁c e₂c = 0 := by
    rw [he₂c_def, inner_smul_right]
    have h1 : inner ℝ e₁c v₂ = 0 := by
      have hs1 : inner ℝ e₁c (inner ℝ n e₂ • n) = inner ℝ n e₂ * inner ℝ e₁c n :=
        inner_smul_right _ _ _
      have hs2 : inner ℝ e₁c (inner ℝ e₁c e₂ • e₁c) = inner ℝ e₁c e₂ * inner ℝ e₁c e₁c :=
        inner_smul_right _ _ _
      have hsub1 : inner ℝ e₁c v₂ =
          inner ℝ e₁c e₂ - inner ℝ e₁c (inner ℝ n e₂ • n) -
            inner ℝ e₁c (inner ℝ e₁c e₂ • e₁c) := by
        dsimp only [v₂]; rw [inner_sub_right, inner_sub_right]
      rw [hsub1, hs1, hs2, real_inner_comm n e₁c, he₁c_n, he₁c_in_self]
      ring
    rw [h1, mul_zero]
  have he₂c_n : inner ℝ n e₂c = 0 := by
    rw [he₂c_def, inner_smul_right]
    have h1 : inner ℝ n v₂ = 0 := by
      have hs1 : inner ℝ n (inner ℝ n e₂ • n) = inner ℝ n e₂ * inner ℝ n n :=
        inner_smul_right _ _ _
      have hs2 : inner ℝ n (inner ℝ e₁c e₂ • e₁c) = inner ℝ e₁c e₂ * inner ℝ n e₁c :=
        inner_smul_right _ _ _
      have hsub1 : inner ℝ n v₂ =
          inner ℝ n e₂ - inner ℝ n (inner ℝ n e₂ • n) -
            inner ℝ n (inner ℝ e₁c e₂ • e₁c) := by
        dsimp only [v₂]; rw [inner_sub_right, inner_sub_right]
      rw [hsub1, hs1, hs2, hnn, he₁c_n]
      ring
    rw [h1, mul_zero]
  have he₂c_x : inner ℝ x e₂c = 0 := by
    have hx_eq : x = r • n := by
      dsimp only [n]; rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
    rw [hx_eq, inner_smul_left, conj_trivial, he₂c_n, mul_zero]
  have he₂c_diff : ‖e₂c - e₂‖ ≤ (6 / r) * L := by
    have h1 : ‖e₂c - v₂‖ = |1 - ‖v₂‖| := by
      have hsub : e₂c - v₂ = (1 / ‖v₂‖ - 1) • v₂ := by rw [he₂c_def, sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      calc |1 / ‖v₂‖ - 1| * ‖v₂‖ = |1 / ‖v₂‖ - 1| * |‖v₂‖| := by rw [abs_of_pos hv₂_pos]
        _ = |(1 / ‖v₂‖ - 1) * ‖v₂‖| := (abs_mul _ _).symm
        _ = |1 - ‖v₂‖| := by rw [sub_mul, one_div_mul_cancel hv₂_pos.ne', one_mul]
    have h2 : |1 - ‖v₂‖| ≤ ‖v₂ - e₂‖ := by
      rw [← he₂, norm_sub_rev v₂ e₂]; exact abs_norm_sub_norm_le e₂ v₂
    have htr : ‖e₂c - e₂‖ ≤ ‖e₂c - v₂‖ + ‖v₂ - e₂‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (e₂c - v₂) (v₂ - e₂)
    linarith only [htr, h1, h2, hv₂_diff, show 2 * ((3 / r) * L) = (6 / r) * L by ring]
  have h2r : (2 / r) * L ≤ (8 / r₀) * L :=
    mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left zero_le_two hr₀ hr_lo).trans
        (div_le_div_of_nonneg_right (by norm_num) hr₀.le)) hL_pos.le
  have h6r : (6 / r) * L ≤ (8 / r₀) * L :=
    mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left (by norm_num) hr₀ hr_lo).trans
        (div_le_div_of_nonneg_right (by norm_num) hr₀.le)) hL_pos.le
  exact ⟨hx_shell, hx_dist, hproj1, hproj2, he₁c_norm, he₂c_norm, he₁c_e₂c, he₁c_x, he₂c_x,
    he₁c_diff.trans h2r, he₂c_diff.trans h6r⟩

/-- Elementary Lipschitz bound on `1 / √a - 1 / √b` for `a, b ≥ m > 0`. -/
private theorem abs_inv_sqrt_sub_inv_sqrt_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |1 / √a - 1 / √b| ≤ |a - b| / (2 * m * √m) := by
  have ha_pos : 0 < a := hm.trans_le ha
  have hb_pos : 0 < b := hm.trans_le hb
  have hra : 0 < √a := Real.sqrt_pos.2 ha_pos
  have hrb : 0 < √b := Real.sqrt_pos.2 hb_pos
  have hrm : 0 < √m := Real.sqrt_pos.2 hm
  have hrat : 1 / √a - 1 / √b = (b - a) / (√a * √b * (√a + √b)) := by
    have hsum_pos : 0 < √a + √b := add_pos hra hrb
    have hsq : (√b - √a) * (√a + √b) = b - a := by
      calc (√b - √a) * (√a + √b) = √b ^ 2 - √a ^ 2 := by ring
        _ = b - a := by rw [Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
    field_simp [hra.ne', hrb.ne', hsum_pos.ne']
    linarith only [hsq]
  rw [hrat, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < √a * √b * (√a + √b))]
  have hden : 2 * m * √m ≤ √a * √b * (√a + √b) := by
    have h1 : √m ≤ √a := Real.sqrt_le_sqrt ha
    have h2 : √m ≤ √b := Real.sqrt_le_sqrt hb
    have h3 : m ≤ √a * √b := by
      have hm_prod := mul_le_mul h1 h2 hrm.le hra.le
      rwa [Real.mul_self_sqrt hm.le] at hm_prod
    have h4 : 2 * √m ≤ √a + √b := by linarith only [h1, h2]
    have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
    linarith only [h5, show m * (2 * √m) = 2 * m * √m by ring]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

/-- **First-Principles Curved-Geodesic Cap-Freezing Estimate (`O(L)`):**
derived directly from the non-radial curved geodesic ODE (`hgeo.ode 0`) and metric
Lipschitz constants `(L_g, L_Dg)` with ZERO extra assumptions on `γ''`! Bounds both the
unit-speed initial-velocity deviation `‖w - w₀‖ ≤ C_w * L` and the normal-curvature deviation
`|κ₀ - κ₀_ref| ≤ C_κ * L` across any `2L`-close basepoint and `(8/r₀)L`-close tangent frame. -/
theorem curved_cap_velocity_curvature_freeze_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg L θ τ τ₀ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x x₀ e₁ e₂ e₁c e₂c : EuclideanSpace ℝ (Fin 3)}
    {γ γ' γ'' γ₀ γ₀' γ₀'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hL_nn : 0 ≤ L)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ y a b = g₀ y b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun z => g₀ z a b) (Dg₀ y a b) (Metric.closedBall 0 R) y)
    (hg₀_lo : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ y w w)
    (hg₀_hi : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ y w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ y ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ y a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ y a b - g₀ z a b| ≤ L_g * ‖y - z‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ y a b w - Dg₀ z a b w| ≤ L_Dg * ‖y - z‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (hx : x ∈ outerShell3D r₀ R) (hx₀ : x₀ ∈ outerShell3D r₀ R)
    (hx_dist : ‖x - x₀‖ ≤ 2 * L)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he12 : inner ℝ e₁ e₂ = 0)
    (he₁c : ‖e₁c‖ = 1) (he₂c : ‖e₂c‖ = 1) (he12c : inner ℝ e₁c e₂c = 0)
    (he₁_dist : ‖e₁c - e₁‖ ≤ (8 / r₀) * L) (he₂_dist : ‖e₂c - e₂‖ ≤ (8 / r₀) * L)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hgeo₀ : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ₀ γ₀' γ₀'' r₀ R τ₀)
    (hγ0 : γ 0 = x) (hγ₀0 : γ₀ 0 = x₀)
    (hγ'0 : γ' 0 = (1 / √(g₀ x (Real.cos θ • e₁c + Real.sin θ • e₂c)
      (Real.cos θ • e₁c + Real.sin θ • e₂c))) • (Real.cos θ • e₁c + Real.sin θ • e₂c))
    (hγ₀'0 : γ₀' 0 = (1 / √(g₀ x₀ (Real.cos θ • e₁ + Real.sin θ • e₂)
      (Real.cos θ • e₁ + Real.sin θ • e₂))) • (Real.cos θ • e₁ + Real.sin θ • e₂)) :
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let C_w : ℝ := (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) + 16 / (r₀ * √c₀)
    let C_acc : ℝ := (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) / c₀
    let C_κ : ℝ := (2 / √c₀) * C_w + 2 * M₂ + R * C_acc
    ‖γ' 0 - γ₀' 0‖ ≤ C_w * L ∧
      |(‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) - (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0))| ≤
        C_κ * L := by
  dsimp only
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set C_w : ℝ := (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) + 16 / (r₀ * √c₀)
  set C_acc : ℝ := (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) / c₀
  set C_κ : ℝ := (2 / √c₀) * C_w + 2 * M₂ + R * C_acc
  have hrt_c₀ : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  set v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁c + Real.sin θ • e₂c
  set v₀ : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
  have hv_norm : ‖v‖ = 1 := by
    have h := (orthonormal_frame_rotate_3D he₁c he₂c he12c (Real.cos_sq_add_sin_sq θ)).1
    exact h
  have hv₀_norm : ‖v₀‖ = 1 := by
    have h := (orthonormal_frame_rotate_3D he₁ he₂ he12 (Real.cos_sq_add_sin_sq θ)).1
    exact h
  have hv_diff : ‖v - v₀‖ ≤ (16 / r₀) * L := by
    have hsub : v - v₀ = Real.cos θ • (e₁c - e₁) + Real.sin θ • (e₂c - e₂) := by
      dsimp only [v, v₀]; rw [smul_sub, smul_sub]; abel
    rw [hsub]
    have h1 : ‖Real.cos θ • (e₁c - e₁)‖ ≤ (8 / r₀) * L := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.cos θ| * ‖e₁c - e₁‖ ≤ 1 * ((8 / r₀) * L) :=
            mul_le_mul (Real.abs_cos_le_one θ) he₁_dist (norm_nonneg _) zero_le_one
        _ = (8 / r₀) * L := one_mul _
    have h2 : ‖Real.sin θ • (e₂c - e₂)‖ ≤ (8 / r₀) * L := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.sin θ| * ‖e₂c - e₂‖ ≤ 1 * ((8 / r₀) * L) :=
            mul_le_mul (Real.abs_sin_le_one θ) he₂_dist (norm_nonneg _) zero_le_one
        _ = (8 / r₀) * L := one_mul _
    have htr := (norm_add_le _ _).trans (add_le_add h1 h2)
    linarith only [htr, show (8 / r₀) * L + (8 / r₀) * L = (16 / r₀) * L by ring]
  have hgv_lo : c₀ ≤ g₀ x v v := by
    have h := hg₀_lo x hx v; rwa [hv_norm, one_pow, mul_one] at h
  have hgv₀_lo : c₀ ≤ g₀ x₀ v₀ v₀ := by
    have h := hg₀_lo x₀ hx₀ v₀; rwa [hv₀_norm, one_pow, mul_one] at h
  have hgv_pos : 0 < g₀ x v v := hc₀.trans_le hgv_lo
  have hgv₀_pos : 0 < g₀ x₀ v₀ v₀ := hc₀.trans_le hgv₀_lo
  -- Cauchy–Schwarz upper bound `|g₀ x₀ a b| ≤ C₀ * ‖a‖ * ‖b‖` via polarization!
  have hg₀_bilin : ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ x₀ a b| ≤ C₀ * ‖a‖ * ‖b‖ := fun a b => by
    have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
      mem_closedBall_zero_iff.2 hx₀.2
    have hpsd : ∀ u : EuclideanSpace ℝ (Fin 3), 0 ≤ g₀ x₀ u u := fun u =>
      (by positivity : (0 : ℝ) ≤ c₀ * ‖u‖ ^ 2).trans (hg₀_lo x₀ hx₀ u)
    have hcs : g₀ x₀ a b ^ 2 ≤ g₀ x₀ a a * g₀ x₀ b b := by
      by_cases hbb : g₀ x₀ b b = 0
      · have h0 : g₀ x₀ a b = 0 := by
          by_contra hab
          set t : ℝ := -g₀ x₀ a b
          have hq : 0 ≤ g₀ x₀ (a + (-(g₀ x₀ a a + 1) / g₀ x₀ a b) • b)
              (a + (-(g₀ x₀ a a + 1) / g₀ x₀ a b) • b) := hpsd _
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hq
          rw [hg₀_symm x₀ hx₀_ball b a, hbb] at hq
          have hsimp : -(g₀ x₀ a a + 1) / g₀ x₀ a b * g₀ x₀ a b = -(g₀ x₀ a a + 1) :=
            div_mul_cancel₀ _ hab
          linarith only [hq, hsimp, hpsd a]
        rw [h0, zero_pow two_ne_zero, hbb, mul_zero]
      · have hbb_pos : 0 < g₀ x₀ b b := lt_of_le_of_ne (hpsd b) (Ne.symm hbb)
        have hq := hpsd (a + (-g₀ x₀ a b / g₀ x₀ b b) • b)
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hq
        rw [hg₀_symm x₀ hx₀_ball b a] at hq
        have hmul := mul_le_mul_of_nonneg_left hq hbb_pos.le
        have hrew : g₀ x₀ b b * (g₀ x₀ a a + -g₀ x₀ a b / g₀ x₀ b b * g₀ x₀ a b +
              -g₀ x₀ a b / g₀ x₀ b b * (g₀ x₀ a b + -g₀ x₀ a b / g₀ x₀ b b * g₀ x₀ b b)) =
            g₀ x₀ a a * g₀ x₀ b b - g₀ x₀ a b ^ 2 := by
          field_simp [hbb_pos.ne']; ring
        linarith only [hmul, hrew]
    have hhi := mul_le_mul (hg₀_hi x₀ hx₀ a) (hg₀_hi x₀ hx₀ b) (hpsd b) (by positivity)
    have hsq : |g₀ x₀ a b| ^ 2 ≤ (C₀ * ‖a‖ * ‖b‖) ^ 2 := by
      rw [sq_abs]
      linarith only [hcs, hhi, show C₀ * ‖a‖ ^ 2 * (C₀ * ‖b‖ ^ 2) = (C₀ * ‖a‖ * ‖b‖) ^ 2 by ring]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity)] at this
  have hgv_diff : |g₀ x v v - g₀ x₀ v₀ v₀| ≤ (2 * L_g + 32 * C₀ / r₀) * L := by
    have hsplit : g₀ x v v - g₀ x₀ v₀ v₀ =
        (g₀ x v v - g₀ x₀ v v) + (g₀ x₀ (v - v₀) v + g₀ x₀ v₀ (v - v₀)) := by
      have h1 : g₀ x₀ (v - v₀) v = g₀ x₀ v v - g₀ x₀ v₀ v := by rw [map_sub, sub_apply]
      have h2 : g₀ x₀ v₀ (v - v₀) = g₀ x₀ v₀ v - g₀ x₀ v₀ v₀ := by rw [map_sub]
      linarith only [h1, h2]
    rw [hsplit]
    have ht1 : |g₀ x v v - g₀ x₀ v v| ≤ 2 * L_g * L := by
      have h := hg₀_lip x hx x₀ hx₀ v v
      rw [hv_norm, mul_one, mul_one] at h
      have h2 := mul_le_mul_of_nonneg_left hx_dist hLg_nn
      linarith only [h, h2, show L_g * (2 * L) = 2 * L_g * L by ring]
    have ht2 : |g₀ x₀ (v - v₀) v| ≤ (16 * C₀ / r₀) * L := by
      have h := hg₀_bilin (v - v₀) v
      rw [hv_norm, mul_one] at h
      have h2 := mul_le_mul_of_nonneg_left hv_diff hC₀.le
      linarith only [h, h2, show C₀ * ((16 / r₀) * L) = (16 * C₀ / r₀) * L by ring]
    have ht3 : |g₀ x₀ v₀ (v - v₀)| ≤ (16 * C₀ / r₀) * L := by
      have h := hg₀_bilin v₀ (v - v₀)
      rw [hv₀_norm, mul_one] at h
      have h2 := mul_le_mul_of_nonneg_left hv_diff hC₀.le
      linarith only [h, h2, show C₀ * ((16 / r₀) * L) = (16 * C₀ / r₀) * L by ring]
    have htr := (abs_add_le _ _).trans
      (add_le_add ht1 ((abs_add_le _ _).trans (add_le_add ht2 ht3)))
    linarith only [htr, show 2 * L_g * L + ((16 * C₀ / r₀) * L + (16 * C₀ / r₀) * L) =
      (2 * L_g + 32 * C₀ / r₀) * L by ring]
  -- Part A: velocity freeze `‖γ' 0 - γ₀' 0‖ ≤ C_w * L`.
  have hw_diff : ‖γ' 0 - γ₀' 0‖ ≤ C_w * L := by
    have hsplit : γ' 0 - γ₀' 0 =
        (1 / √(g₀ x v v) - 1 / √(g₀ x₀ v₀ v₀)) • v + (1 / √(g₀ x₀ v₀ v₀)) • (v - v₀) := by
      rw [hγ'0, hγ₀'0, sub_smul, smul_sub]; abel
    rw [hsplit]
    have ht1 : ‖(1 / √(g₀ x v v) - 1 / √(g₀ x₀ v₀ v₀)) • v‖ ≤
        (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) * L := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
      have hinv := abs_inv_sqrt_sub_inv_sqrt_le hc₀ hgv_lo hgv₀_lo
      have hdiv := div_le_div_of_nonneg_right hgv_diff (by positivity : (0 : ℝ) ≤ 2 * c₀ * √c₀)
      exact (hinv.trans hdiv).trans_eq (by ring)
    have ht2 : ‖(1 / √(g₀ x₀ v₀ v₀)) • (v - v₀)‖ ≤ 16 / (r₀ * √c₀) * L := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : 1 / √(g₀ x₀ v₀ v₀) ≤ 1 / √c₀ :=
        one_div_le_one_div_of_le hrt_c₀ (Real.sqrt_le_sqrt hgv₀_lo)
      have hm := mul_le_mul h1 hv_diff (norm_nonneg _) (by positivity)
      exact hm.trans_eq (by field_simp [hr₀.ne', hrt_c₀.ne'])
    have htr := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    dsimp only [C_w]; linarith only [htr,
      show (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) * L + 16 / (r₀ * √c₀) * L =
        ((2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) + 16 / (r₀ * √c₀)) * L by ring]
  -- Unit speed & geodesic bounds for both `γ` and `γ₀`.
  have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
    rw [hγ0, hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have hsq : √(g₀ x v v) ^ 2 = g₀ x v v := Real.sq_sqrt hgv_pos.le
    calc (1 / √(g₀ x v v)) * ((1 / √(g₀ x v v)) * g₀ x v v)
        = g₀ x v v / √(g₀ x v v) ^ 2 := by ring
      _ = g₀ x v v / g₀ x v v := by rw [hsq]
      _ = 1 := div_self hgv_pos.ne'
  have hunit₀ : g₀ (γ₀ 0) (γ₀' 0) (γ₀' 0) = 1 := by
    rw [hγ₀0, hγ₀'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have hsq : √(g₀ x₀ v₀ v₀) ^ 2 = g₀ x₀ v₀ v₀ := Real.sq_sqrt hgv₀_pos.le
    calc (1 / √(g₀ x₀ v₀ v₀)) * ((1 / √(g₀ x₀ v₀ v₀)) * g₀ x₀ v₀ v₀)
        = g₀ x₀ v₀ v₀ / √(g₀ x₀ v₀ v₀) ^ 2 := by ring
      _ = g₀ x₀ v₀ v₀ / g₀ x₀ v₀ v₀ := by rw [hsq]
      _ = 1 := div_self hgv₀_pos.ne'
  obtain ⟨-, -, hvel, hacc, -, -⟩ := nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn
    hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  obtain ⟨-, -, hvel₀, hacc₀, -, -⟩ := nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn
    hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo₀ hunit₀
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have h0_mem₀ : (0 : ℝ) ∈ Icc (-τ₀) τ₀ := ⟨by linarith [hgeo₀.hτ], hgeo₀.hτ.le⟩
  have hw_bd : ‖γ' 0‖ ≤ 1 / √c₀ := (hvel 0 h0_mem).2
  have hw₀_bd : ‖γ₀' 0‖ ≤ 1 / √c₀ := (hvel₀ 0 h0_mem₀).2
  have hacc₀_bd : ‖γ₀'' 0‖ ≤ M₂ := hacc₀ 0 h0_mem₀
  -- Part B: geodesic ODE acceleration freeze `‖γ'' 0 - γ₀'' 0‖ ≤ C_acc * L`!
  have hacc_diff : ‖γ'' 0 - γ₀'' 0‖ ≤ C_acc * L := by
    set d : EuclideanSpace ℝ (Fin 3) := γ'' 0 - γ₀'' 0
    have hlo_d : c₀ * ‖d‖ ^ 2 ≤ g₀ x d d := hg₀_lo x hx d
    have heq1 := hgeo.ode 0 h0_mem d
    have heq0 := hgeo₀.ode 0 h0_mem₀ d
    unfold koszulForm at heq1 heq0
    rw [hγ0] at heq1; rw [hγ₀0] at heq0
    have hgdd : g₀ x d d = (g₀ x₀ (γ₀'' 0) d - g₀ x (γ₀'' 0) d) +
        (1 / 2) * (Dg₀ x (γ' 0) (γ' 0) d - Dg₀ x₀ (γ₀' 0) (γ₀' 0) d) -
        (Dg₀ x (γ' 0) d (γ' 0) - Dg₀ x₀ (γ₀' 0) d (γ₀' 0)) := by
      have hs : g₀ x d d = g₀ x (γ'' 0) d - g₀ x (γ₀'' 0) d := by
        rw [show g₀ x d = g₀ x (γ'' 0) - g₀ x (γ₀'' 0) from map_sub (g₀ x) (γ'' 0) (γ₀'' 0),
          sub_apply]
      linarith only [hs, heq1, heq0]
    have hDg_gen : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : EuclideanSpace ℝ (Fin 3),
        |Dg₀ x a₁ b₁ c₁ - Dg₀ x₀ a₂ b₂ c₂| ≤
          L_Dg * ‖x - x₀‖ * ‖a₁‖ * ‖b₁‖ * ‖c₁‖ +
          M_Dg₀ * (‖a₁ - a₂‖ * ‖b₁‖ * ‖c₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ * ‖c₁‖ +
            ‖a₂‖ * ‖b₂‖ * ‖c₁ - c₂‖) := by
      intro a₁ b₁ c₁ a₂ b₂ c₂
      have hsp : Dg₀ x a₁ b₁ c₁ - Dg₀ x₀ a₂ b₂ c₂ =
          (Dg₀ x a₁ b₁ c₁ - Dg₀ x₀ a₁ b₁ c₁) +
          ((Dg₀ x₀ a₁ b₁ c₁ - Dg₀ x₀ a₂ b₁ c₁) +
           ((Dg₀ x₀ a₂ b₁ c₁ - Dg₀ x₀ a₂ b₂ c₁) +
            (Dg₀ x₀ a₂ b₂ c₁ - Dg₀ x₀ a₂ b₂ c₂))) := by ring
      rw [hsp]
      have hD_lin1 : Dg₀ x₀ a₁ b₁ c₁ - Dg₀ x₀ a₂ b₁ c₁ = Dg₀ x₀ (a₁ - a₂) b₁ c₁ := by
        have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
          mem_closedBall_zero_iff.2 hx₀.2
        have hR_pos : 0 < R := hr₀.trans_le (hx.1.trans hx.2)
        have hU : UniqueDiffWithinAt ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) x₀ :=
          uniqueDiffOn_convex (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
            ⟨0, interior_mono Metric.ball_subset_closedBall
              (by rw [Metric.isOpen_ball.interior_eq]
                  exact Metric.mem_ball_self hR_pos)⟩ x₀ hx₀_ball
        have h1 : HasFDerivWithinAt (fun y => g₀ y (a₁ - a₂) b₁)
            (Dg₀ x₀ (a₁ - a₂) b₁) (Metric.closedBall 0 R) x₀ := hg₀_d x₀ hx₀_ball (a₁ - a₂) b₁
        have h2 : HasFDerivWithinAt (fun y => g₀ y (a₁ - a₂) b₁)
            (Dg₀ x₀ a₁ b₁ - Dg₀ x₀ a₂ b₁) (Metric.closedBall 0 R) x₀ := by
          have := (hg₀_d x₀ hx₀_ball a₁ b₁).sub (hg₀_d x₀ hx₀_ball a₂ b₁)
          refine this.congr (fun y _ => ?_) (by rw [map_sub, sub_apply]; rfl)
          rw [map_sub, sub_apply]; rfl
        have heq := hU.eq h2 h1
        simpa only [sub_apply] using congrArg (fun L => L c₁) heq
      have hD_lin2 : Dg₀ x₀ a₂ b₁ c₁ - Dg₀ x₀ a₂ b₂ c₁ = Dg₀ x₀ a₂ (b₁ - b₂) c₁ := by
        have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
          mem_closedBall_zero_iff.2 hx₀.2
        have hR_pos : 0 < R := hr₀.trans_le (hx.1.trans hx.2)
        have hU : UniqueDiffWithinAt ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) x₀ :=
          uniqueDiffOn_convex (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
            ⟨0, interior_mono Metric.ball_subset_closedBall
              (by rw [Metric.isOpen_ball.interior_eq]
                  exact Metric.mem_ball_self hR_pos)⟩ x₀ hx₀_ball
        have h1 : HasFDerivWithinAt (fun y => g₀ y a₂ (b₁ - b₂))
            (Dg₀ x₀ a₂ (b₁ - b₂)) (Metric.closedBall 0 R) x₀ := hg₀_d x₀ hx₀_ball a₂ (b₁ - b₂)
        have h2 : HasFDerivWithinAt (fun y => g₀ y a₂ (b₁ - b₂))
            (Dg₀ x₀ a₂ b₁ - Dg₀ x₀ a₂ b₂) (Metric.closedBall 0 R) x₀ := by
          have := (hg₀_d x₀ hx₀_ball a₂ b₁).sub (hg₀_d x₀ hx₀_ball a₂ b₂)
          refine this.congr (fun y _ => ?_) (by rw [map_sub]; rfl)
          rw [map_sub]; rfl
        have heq := hU.eq h2 h1
        simpa only [sub_apply] using congrArg (fun L => L c₁) heq
      have hD_lin3 : Dg₀ x₀ a₂ b₂ c₁ - Dg₀ x₀ a₂ b₂ c₂ = Dg₀ x₀ a₂ b₂ (c₁ - c₂) :=
        (map_sub (Dg₀ x₀ a₂ b₂) c₁ c₂).symm
      rw [hD_lin1, hD_lin2, hD_lin3]
      have ht0 := hDg₀_lip x hx x₀ hx₀ a₁ b₁ c₁
      have ht1 := hDg₀_bd x₀ hx₀ (a₁ - a₂) b₁ c₁
      have ht2 := hDg₀_bd x₀ hx₀ a₂ (b₁ - b₂) c₁
      have ht3 := hDg₀_bd x₀ hx₀ a₂ b₂ (c₁ - c₂)
      have htr := (abs_add_le _ _).trans (add_le_add ht0
        ((abs_add_le _ _).trans (add_le_add ht1
          ((abs_add_le _ _).trans (add_le_add ht2 ht3)))))
      linarith only [htr,
        show M_Dg₀ * ‖a₁ - a₂‖ * ‖b₁‖ * ‖c₁‖ +
            (M_Dg₀ * ‖a₂‖ * ‖b₁ - b₂‖ * ‖c₁‖ + M_Dg₀ * ‖a₂‖ * ‖b₂‖ * ‖c₁ - c₂‖) =
          M_Dg₀ * (‖a₁ - a₂‖ * ‖b₁‖ * ‖c₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ * ‖c₁‖ +
            ‖a₂‖ * ‖b₂‖ * ‖c₁ - c₂‖) by ring]
    have ht1 : |g₀ x₀ (γ₀'' 0) d - g₀ x (γ₀'' 0) d| ≤ 2 * L_g * M₂ * L * ‖d‖ := by
      have h := hg₀_lip x₀ hx₀ x hx (γ₀'' 0) d
      rw [norm_sub_rev] at h
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hx_dist hLg_nn) hacc₀_bd
        (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg d)
      linarith only [h, h2, show L_g * (2 * L) * M₂ * ‖d‖ = 2 * L_g * M₂ * L * ‖d‖ by ring]
    have hDg_pair : ∀ (p : Bool),
        (if p then |Dg₀ x (γ' 0) (γ' 0) d - Dg₀ x₀ (γ₀' 0) (γ₀' 0) d|
         else |Dg₀ x (γ' 0) d (γ' 0) - Dg₀ x₀ (γ₀' 0) d (γ₀' 0)|) ≤
        (2 * L_Dg / c₀ + 4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ := by
      intro p
      have hw_sq : ‖γ' 0‖ * ‖γ' 0‖ ≤ 1 / c₀ := by
        have h := mul_le_mul hw_bd hw_bd (norm_nonneg _) (by positivity)
        rwa [one_div_mul_one_div, Real.mul_self_sqrt hc₀.le] at h
      have hCw_nn : 0 ≤ C_w := by positivity
      have hprod1 : L_Dg * ‖x - x₀‖ * ‖γ' 0‖ * ‖γ' 0‖ * ‖d‖ ≤ (2 * L_Dg / c₀) * L * ‖d‖ := by
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hx_dist hLDg_nn) hw_sq
          (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg d)
        linarith only [h2,
          show L_Dg * ‖x - x₀‖ * ‖γ' 0‖ * ‖γ' 0‖ * ‖d‖ =
            L_Dg * ‖x - x₀‖ * (‖γ' 0‖ * ‖γ' 0‖) * ‖d‖ by ring,
          show L_Dg * (2 * L) * (1 / c₀) * ‖d‖ = (2 * L_Dg / c₀) * L * ‖d‖ by ring]
      have hprod2 : M_Dg₀ * (‖γ' 0 - γ₀' 0‖ * ‖γ' 0‖ * ‖d‖ + ‖γ₀' 0‖ * ‖γ' 0 - γ₀' 0‖ * ‖d‖) ≤
          (2 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ := by
        have ha1 := mul_le_mul hw_diff hw_bd (norm_nonneg _) (by positivity)
        have ha2 := mul_le_mul hw₀_bd hw_diff (norm_nonneg _) (by positivity)
        have hs := mul_le_mul_of_nonneg_right (add_le_add ha1 ha2) (norm_nonneg d)
        have hm := mul_le_mul_of_nonneg_left hs hMDg₀_nn
        linarith only [hm,
          show M_Dg₀ * ((‖γ' 0 - γ₀' 0‖ * ‖γ' 0‖ + ‖γ₀' 0‖ * ‖γ' 0 - γ₀' 0‖) * ‖d‖) =
            M_Dg₀ * (‖γ' 0 - γ₀' 0‖ * ‖γ' 0‖ * ‖d‖ + ‖γ₀' 0‖ * ‖γ' 0 - γ₀' 0‖ * ‖d‖) by ring,
          show M_Dg₀ * ((C_w * L * (1 / √c₀) + 1 / √c₀ * (C_w * L)) * ‖d‖) =
            (2 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ by ring]
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h := hDg_gen (γ' 0) d (γ' 0) (γ₀' 0) d (γ₀' 0)
        rw [sub_self, norm_zero, mul_zero, zero_mul, add_zero] at h
        have h2 : M_Dg₀ * (‖γ' 0 - γ₀' 0‖ * ‖d‖ * ‖γ' 0‖ + ‖γ₀' 0‖ * ‖d‖ * ‖γ' 0 - γ₀' 0‖) ≤
            (4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ := by
          have hnn : 0 ≤ (2 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ := by positivity
          linarith only [hprod2, hnn,
            show M_Dg₀ * (‖γ' 0 - γ₀' 0‖ * ‖d‖ * ‖γ' 0‖ + ‖γ₀' 0‖ * ‖d‖ * ‖γ' 0 - γ₀' 0‖) =
              M_Dg₀ * (‖γ' 0 - γ₀' 0‖ * ‖γ' 0‖ * ‖d‖ + ‖γ₀' 0‖ * ‖γ' 0 - γ₀' 0‖ * ‖d‖) by ring,
            show (4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ =
              2 * ((2 * M_Dg₀ * C_w / √c₀) * L * ‖d‖) by ring]
        linarith only [h, hprod1, h2,
          show L_Dg * ‖x - x₀‖ * ‖γ' 0‖ * ‖d‖ * ‖γ' 0‖ =
            L_Dg * ‖x - x₀‖ * ‖γ' 0‖ * ‖γ' 0‖ * ‖d‖ by ring,
          show (2 * L_Dg / c₀) * L * ‖d‖ + (4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ =
            (2 * L_Dg / c₀ + 4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ by ring]
      · simp only [↓reduceIte]
        have h := hDg_gen (γ' 0) (γ' 0) d (γ₀' 0) (γ₀' 0) d
        rw [sub_self, norm_zero, mul_zero, add_zero] at h
        have h2 : M_Dg₀ * (‖γ' 0 - γ₀' 0‖ * ‖γ' 0‖ * ‖d‖ + ‖γ₀' 0‖ * ‖γ' 0 - γ₀' 0‖ * ‖d‖) ≤
            (4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ := by
          have hnn : 0 ≤ (2 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ := by positivity
          linarith only [hprod2, hnn,
            show (4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ =
              2 * ((2 * M_Dg₀ * C_w / √c₀) * L * ‖d‖) by ring]
        linarith only [h, hprod1, h2,
          show (2 * L_Dg / c₀) * L * ‖d‖ + (4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ =
            (2 * L_Dg / c₀ + 4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ by ring]
    have ht2 := hDg_pair true
    have ht3 := hDg_pair false
    simp only [Bool.false_eq_true, ↓reduceIte] at ht2 ht3
    have hg_ub : g₀ x d d ≤ (c₀ * C_acc) * L * ‖d‖ := by
      have habs : |g₀ x d d| ≤
          (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ := by
        rw [hgdd]
        have ha1 : |(1 / 2 : ℝ) * (Dg₀ x (γ' 0) (γ' 0) d - Dg₀ x₀ (γ₀' 0) (γ₀' 0) d)| ≤
            (1 / 2) * ((2 * L_Dg / c₀ + 4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left ht2 (by norm_num)
        have htr1 := (abs_sub _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ha1)) ht3)
        linarith only [htr1,
          show 2 * L_g * M₂ * L * ‖d‖ +
              (1 / 2) * ((2 * L_Dg / c₀ + 4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖) +
              (2 * L_Dg / c₀ + 4 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ =
            (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) * L * ‖d‖ by ring]
      have hrew : c₀ * C_acc = 2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀ := by
        dsimp only [C_acc]; field_simp [hc₀.ne']
      rw [hrew]; exact (le_abs_self _).trans habs
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; positivity
    · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      have h1 : c₀ * ‖d‖ * ‖d‖ ≤ (c₀ * (C_acc * L)) * ‖d‖ := by
        linarith only [hlo_d, hg_ub, show c₀ * ‖d‖ ^ 2 = c₀ * ‖d‖ * ‖d‖ by ring,
          show c₀ * C_acc * L * ‖d‖ = c₀ * (C_acc * L) * ‖d‖ by ring]
      have h2 := le_of_mul_le_mul_right h1 hd_pos
      exact le_of_mul_le_mul_left h2 hc₀
  -- Part C: combine velocity freeze + acceleration freeze into `|κ₀ - κ₀_ref| ≤ C_κ * L`!
  refine ⟨hw_diff, ?_⟩
  have hsplit : (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) -
        (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0)) =
      (‖γ' 0‖ ^ 2 - ‖γ₀' 0‖ ^ 2) +
      (inner ℝ (γ 0 - γ₀ 0) (γ₀'' 0) + inner ℝ (γ 0) (γ'' 0 - γ₀'' 0)) := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hsplit]
  have ht1 : |‖γ' 0‖ ^ 2 - ‖γ₀' 0‖ ^ 2| ≤ (2 / √c₀) * C_w * L := by
    have hfac : ‖γ' 0‖ ^ 2 - ‖γ₀' 0‖ ^ 2 = (‖γ' 0‖ + ‖γ₀' 0‖) * (‖γ' 0‖ - ‖γ₀' 0‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hs : ‖γ' 0‖ + ‖γ₀' 0‖ ≤ 2 / √c₀ := by
      linarith only [hw_bd, hw₀_bd, show 1 / √c₀ + 1 / √c₀ = 2 / √c₀ by ring]
    have hd : |‖γ' 0‖ - ‖γ₀' 0‖| ≤ C_w * L := (abs_norm_sub_norm_le _ _).trans hw_diff
    have hm := mul_le_mul hs hd (abs_nonneg _) (by positivity)
    exact hm.trans_eq (by ring)
  have ht2 : |inner ℝ (γ 0 - γ₀ 0) (γ₀'' 0)| ≤ 2 * M₂ * L := by
    rw [hγ0, hγ₀0]
    have h1 := (abs_real_inner_le_norm (x - x₀) (γ₀'' 0)).trans
      (mul_le_mul hx_dist hacc₀_bd (norm_nonneg _) (by positivity))
    exact h1.trans_eq (by ring)
  have ht3 : |inner ℝ (γ 0) (γ'' 0 - γ₀'' 0)| ≤ R * C_acc * L := by
    rw [hγ0]
    have hR_nn : 0 ≤ R := (hr₀.trans_le hx.1).le.trans hx.2
    have h1 := (abs_real_inner_le_norm x (γ'' 0 - γ₀'' 0)).trans
      (mul_le_mul hx.2 hacc_diff (norm_nonneg _) hR_nn)
    exact h1.trans_eq (by ring)
  have htr := (abs_add_le _ _).trans (add_le_add ht1 ((abs_add_le _ _).trans (add_le_add ht2 ht3)))
  dsimp only [C_κ]
  linarith only [htr,
    show 2 / √c₀ * C_w * L + (2 * M₂ * L + R * C_acc * L) =
      (2 / √c₀ * C_w + 2 * M₂ + R * C_acc) * L by ring]

/-- Step 1 of single-mode cap-freezing: curved-vs-osculating at `x` (`O(1 / λ) * F`). -/
private theorem curved_cap_mode_sp_err_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min lam ξ₁ ξ₂ h₁₁ h₁₂ h₂₂ τ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (trig : ℝ → ℝ)
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min) (hlam_ge1 : 1 ≤ lam)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ y a b = g₀ y b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun z => g₀ z a b) (Dg₀ y a b) (Metric.closedBall 0 R) y)
    (hg₀_lo : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ y w w)
    (hg₀_hi : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ y w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ y ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ y a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ y a b - g₀ z a b| ≤ L_g * ‖y - z‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ y a b w - Dg₀ z a b w| ≤ L_Dg * ‖y - z‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he12 : inner ℝ e₁ e₂ = 0)
    (hτ_ge : τ_min ≤ τ)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hγ0 : γ 0 = x) (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (htrig_c : Continuous trig) (htrig_bd : ∀ u, |trig u| ≤ 1)
    (htrig_lip : ∀ u v, |trig u - trig v| ≤ |u - v|)
    (htail : |(∫ t in (-τ)..τ,
        Real.exp (-(lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) / 2) * t ^ 2) *
          trig ((ξ₁ * inner ℝ e₁ x + ξ₂ * inner ℝ e₂ x) +
            (ξ₁ * inner ℝ e₁ (γ' 0) + ξ₂ * inner ℝ e₂ (γ' 0)) * t)) -
      trig (ξ₁ * inner ℝ e₁ x + ξ₂ * inner ℝ e₂ x) *
        (√(2 * π / (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)))) *
          Real.exp (-(ξ₁ * inner ℝ e₁ (γ' 0) + ξ₂ * inner ℝ e₂ (γ' 0)) ^ 2 /
            (2 * (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0))))))| ≤
      (2 / (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) * τ)) *
        Real.exp (-(lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) / 2) * τ ^ 2)) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
        3 * M_Dg₀ * M₂ / √c₀) / c₀
    let C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
    let k : ℝ := √(ξ₁ ^ 2 + ξ₂ ^ 2)
    let E_sp : ℝ := 16 * M₂ / (√c₀ * κ_min) +
        (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
          (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min))
    let H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
    let F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
    let κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
    let ph : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z
    |conjugatedGrazingTensorXRay3D lam (fun z => trig (ph z) • H) γ γ' τ -
      H (γ' 0) (γ' 0) * (trig (ph x) *
        (√(2 * π / (lam * κ₀)) * Real.exp (-(ph (γ' 0)) ^ 2 / (2 * (lam * κ₀)))))| ≤
      E_sp * F / lam := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  set k : ℝ := √(ξ₁ ^ 2 + ξ₂ ^ 2)
  set E_sp : ℝ := 16 * M₂ / (√c₀ * κ_min) +
      (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
        (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min))
  set H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
  set F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
  set κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
  set ph : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hrt_lam : 1 ≤ √lam := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam_ge1
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
  have hrt_c₀ : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  obtain ⟨-, -, hvel, -, hφ''_bd, -⟩ := nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn
    hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have hκ₀_ge : κ_min ≤ κ₀ := (hφ''_bd 0 h0_mem).1
  have hκ₀_pos : 0 < κ₀ := hκ_min_pos.trans_le hκ₀_ge
  have hw_bd : ‖γ' 0‖ ≤ 1 / √c₀ := (hvel 0 h0_mem).2
  have hph_abs : ∀ z : EuclideanSpace ℝ (Fin 3), |ph z| ≤ k * ‖z‖ := fun z => by
    have hrew : ph z = inner ℝ (ξ₁ • e₁ + ξ₂ • e₂) z := by
      simp only [ph, inner_add_left, inner_smul_left, conj_trivial]
    rw [hrew]
    have hnorm : ‖ξ₁ • e₁ + ξ₂ • e₂‖ = k := by
      have hsq : ‖ξ₁ • e₁ + ξ₂ • e₂‖ ^ 2 = ξ₁ ^ 2 + ξ₂ ^ 2 := by
        have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
        have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, he11, he22, he12, he21]; ring
      have h := Real.sqrt_sq (norm_nonneg (ξ₁ • e₁ + ξ₂ • e₂))
      rw [hsq] at h; exact h.symm
    have h := abs_real_inner_le_norm (ξ₁ • e₁ + ξ₂ • e₂) z
    rwa [hnorm] at h
  have hph_c : Continuous ph :=
    (continuous_const.mul (innerSL ℝ e₁).continuous).add
      (continuous_const.mul (innerSL ℝ e₂).continuous)
  have hf_c : Continuous (fun z => trig (ph z)) := htrig_c.comp hph_c
  have hsp := nonradial_curved_tensor_xray_stationary_phase_3D
    (f := fun z => trig (ph z)) (M_H := 4 * F) hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn hLDg_nn hlam_pos
    hk_nn zero_le_one (by positivity) hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip
    hDg₀_lip (tangentialSym2Mode3D_abs_le he₁ he₂ h₁₁ h₁₂ h₂₂) hgeo hunit
    (hf_c.comp_continuousOn (fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt))
    (hf_c.comp_continuousOn
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn))
    (fun t _ => htrig_bd _)
    (fun t _ => by
      have h1 := htrig_lip (ph (γ t)) (ph (γ 0 + t • γ' 0))
      have hsub : ph (γ t) - ph (γ 0 + t • γ' 0) = ph (γ t - (γ 0 + t • γ' 0)) := by
        dsimp only [ph]; rw [inner_sub_right, inner_sub_right]; ring
      rw [hsub] at h1
      exact h1.trans (hph_abs _))
  have hlin_eq : ∀ t : ℝ, ph (γ 0 + t • γ' 0) = ph x + ph (γ' 0) * t := fun t => by
    dsimp only [ph]
    rw [hγ0, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hcongr : (∫ t in (-τ)..τ,
        Real.exp (-(lam * κ₀ / 2) * t ^ 2) * trig (ph (γ 0 + t • γ' 0))) =
      ∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * trig (ph x + ph (γ' 0) * t) :=
    intervalIntegral.integral_congr fun t _ => by rw [hlin_eq t]
  dsimp only at hsp
  rw [hcongr] at hsp
  have hH0_le : |H (γ' 0) (γ' 0)| ≤ 4 * F / c₀ := by
    have h1 := tangentialSym2Mode3D_abs_le he₁ he₂ h₁₁ h₁₂ h₂₂ (γ' 0) (γ' 0)
    have hv0_sq : ‖γ' 0‖ ^ 2 ≤ 1 / c₀ := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hw_bd 2
      rwa [one_div_pow, Real.sq_sqrt hc₀.le] at h
    have hm := mul_le_mul_of_nonneg_left hv0_sq (by positivity : (0 : ℝ) ≤ 4 * F)
    change |H (γ' 0) (γ' 0)| ≤ 4 * F / c₀
    linarith only [h1, hm, show 4 * F * ‖γ' 0‖ * ‖γ' 0‖ = 4 * F * ‖γ' 0‖ ^ 2 by ring,
      show 4 * F * (1 / c₀) = 4 * F / c₀ by ring]
  have htailH : |H (γ' 0) (γ' 0) *
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * trig (ph x + ph (γ' 0) * t)) -
      H (γ' 0) (γ' 0) * (trig (ph x) *
        (√(2 * π / (lam * κ₀)) * Real.exp (-(ph (γ' 0)) ^ 2 / (2 * (lam * κ₀)))))| ≤
      (4 * F / c₀) * ((2 / (lam * κ₀ * τ)) * Real.exp (-(lam * κ₀ / 2) * τ ^ 2)) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hH0_le htail (abs_nonneg _) (by positivity)
  have htri := (abs_sub_le _ (H (γ' 0) (γ' 0) *
    (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * trig (ph x + ph (γ' 0) * t))) _).trans
    (add_le_add hsp htailH)
  have ht2 : (3 * k * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) ≤
      ((3 * k * M₂ / 2) / (κ_min * √κ_min)) / lam := by
    have hden : lam * (κ_min * √κ_min) ≤ (lam * κ₀) * √(lam * κ₀) := by
      rw [Real.sqrt_mul hlam_pos.le]
      have h1 := mul_le_mul hκ₀_ge (Real.sqrt_le_sqrt hκ₀_ge) (Real.sqrt_nonneg _) hκ₀_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
      have h3 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ lam * (κ₀ * √κ₀)) hrt_lam
      linarith only [h2, h3]
    exact (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * k * M₂ / 2)
      (by positivity) hden).trans_eq (by rw [mul_comm lam, ← div_div])
  have ht3 : (2 / (lam * κ₀ * τ)) * Real.exp (-(lam * κ₀ / 2) * τ ^ 2) ≤
      (2 / (κ_min * τ_min)) / lam := by
    have hexp_le1 : Real.exp (-(lam * κ₀ / 2) * τ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have hnn := mul_nonneg (mul_pos hlam_pos hκ₀_pos).le (sq_nonneg τ)
        linarith only [hnn])
    have hden : lam * (κ_min * τ_min) ≤ lam * κ₀ * τ := by
      have h1 := mul_le_mul hκ₀_ge hτ_ge hτ_min.le hκ₀_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
      linarith only [h2]
    have hm := mul_le_mul (div_le_div_of_nonneg_left zero_le_two (by positivity) hden)
      hexp_le1 (Real.exp_pos _).le (by positivity)
    exact hm.trans_eq (by rw [mul_one, mul_comm lam, ← div_div])
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add ht2 ht3)
    (by positivity : (0 : ℝ) ≤ 4 * F / c₀)
  have ht0 : 4 * 1 * (4 * F) * M₂ / (√c₀ * lam * κ_min) =
      16 * M₂ / (√c₀ * κ_min) * F / lam := by
    field_simp [hrt_c₀.ne', hlam_pos.ne', hκ_min_pos.ne']; ring
  have ht1 : 4 * 1 * (C₃ / 6) / (lam * κ_min ^ 2) = (4 * (C₃ / 6) / κ_min ^ 2) / lam := by
    rw [mul_one, mul_comm lam, ← div_div]
  have hdist : 4 * F / c₀ * (4 * 1 * (C₃ / 6) / (lam * κ_min ^ 2) +
        (3 * k * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀))) +
        4 * F / c₀ * (2 / (lam * κ₀ * τ) * Real.exp (-(lam * κ₀ / 2) * τ ^ 2)) =
      4 * F / c₀ * ((4 * (C₃ / 6) / κ_min ^ 2) / lam) +
      4 * F / c₀ * ((3 * k * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) +
        2 / (lam * κ₀ * τ) * Real.exp (-(lam * κ₀ / 2) * τ ^ 2)) := by
    rw [ht1]; ring
  have hsum : 16 * M₂ / (√c₀ * κ_min) * F / lam +
        4 * F / c₀ * ((4 * (C₃ / 6) / κ_min ^ 2) / lam) +
        4 * F / c₀ * (((3 * k * M₂ / 2) / (κ_min * √κ_min)) / lam +
          (2 / (κ_min * τ_min)) / lam) = E_sp * F / lam := by
    dsimp only [E_sp]; ring
  linarith only [htri, hcomb, ht0, hdist, hsum]

/-- Step 2 of single-mode cap-freezing: osculating-at-`x(y)` vs center-frozen-at-`x₀`
(`O(L / √λ) * F + O(1 / λ) * F`). -/
private theorem curved_cap_mode_osc_freeze_err_3D
    {c₀ κ_min C_w C_κ L lam ξ₁ ξ₂ h₁₁ h₁₂ h₂₂ κ₀ κ₀_ref : ℝ}
    {x e₁ e₂ w w₀ : EuclideanSpace ℝ (Fin 3)}
    (trig : ℝ → ℝ)
    (hc₀ : 0 < c₀) (hκ_min_pos : 0 < κ_min) (hCw_nn : 0 ≤ C_w) (hCκ_nn : 0 ≤ C_κ)
    (hL_nn : 0 ≤ L) (hlam_ge1 : 1 ≤ lam)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he12 : inner ℝ e₁ e₂ = 0)
    (hw_bd : ‖w‖ ≤ 1 / √c₀) (hw₀_bd : ‖w₀‖ ≤ 1 / √c₀)
    (hw_diff : ‖w - w₀‖ ≤ C_w * L)
    (hκ₀_ge : κ_min ≤ κ₀) (hκ₀_ref_ge : κ_min ≤ κ₀_ref)
    (hκ_diff : |κ₀ - κ₀_ref| ≤ C_κ * L)
    (htrig_bd : ∀ u, |trig u| ≤ 1) :
    let C_fr : ℝ := (8 * C_w / √c₀) * √(2 * π / κ_min) +
        (4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min))
    let k : ℝ := √(ξ₁ ^ 2 + ξ₂ ^ 2)
    let H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
    let F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
    let ph : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z
    |H w w * (trig (ph x) *
          (√(2 * π / (lam * κ₀)) * Real.exp (-(ph w) ^ 2 / (2 * (lam * κ₀))))) -
      H w₀ w₀ * (trig (ph x) *
          (√(2 * π / (lam * κ₀_ref)) * Real.exp (-(ph w₀) ^ 2 / (2 * (lam * κ₀_ref)))))| ≤
      (C_fr * L / √lam + (4 / c₀) * √(2 * π / κ_min) * (k ^ 2 / (c₀ * κ_min)) / lam) * F := by
  dsimp only
  set C_fr : ℝ := (8 * C_w / √c₀) * √(2 * π / κ_min) +
      (4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min))
  set k : ℝ := √(ξ₁ ^ 2 + ξ₂ ^ 2)
  set H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
  set F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
  set ph : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hrt_lam : 1 ≤ √lam := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam_ge1
  have hκ₀_pos : 0 < κ₀ := hκ_min_pos.trans_le hκ₀_ge
  have hκ₀_ref_pos : 0 < κ₀_ref := hκ_min_pos.trans_le hκ₀_ref_ge
  have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
  have hph_abs : ∀ z : EuclideanSpace ℝ (Fin 3), |ph z| ≤ k * ‖z‖ := fun z => by
    have hrew : ph z = inner ℝ (ξ₁ • e₁ + ξ₂ • e₂) z := by
      simp only [ph, inner_add_left, inner_smul_left, conj_trivial]
    rw [hrew]
    have hnorm : ‖ξ₁ • e₁ + ξ₂ • e₂‖ = k := by
      have hsq : ‖ξ₁ • e₁ + ξ₂ • e₂‖ ^ 2 = ξ₁ ^ 2 + ξ₂ ^ 2 := by
        have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
        have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, he11, he22, he12, he21]; ring
      have h := Real.sqrt_sq (norm_nonneg (ξ₁ • e₁ + ξ₂ • e₂))
      rw [hsq] at h; exact h.symm
    have h := abs_real_inner_le_norm (ξ₁ • e₁ + ξ₂ • e₂) z
    rwa [hnorm] at h
  set P₁ : ℝ := H w w
  set P₂ : ℝ := H w₀ w₀
  set Q₁ : ℝ := √(2 * π / (lam * κ₀))
  set Q₂ : ℝ := √(2 * π / (lam * κ₀_ref))
  set R₁ : ℝ := Real.exp (-(ph w) ^ 2 / (2 * (lam * κ₀)))
  set R₂ : ℝ := Real.exp (-(ph w₀) ^ 2 / (2 * (lam * κ₀_ref)))
  have hfac : P₁ * (trig (ph x) * (Q₁ * R₁)) - P₂ * (trig (ph x) * (Q₂ * R₂)) =
      trig (ph x) * ((P₁ - P₂) * (Q₁ * R₁) + (P₂ * (Q₁ - Q₂) * R₁ + P₂ * Q₂ * (R₁ - R₂))) := by
    ring
  rw [hfac, abs_mul]
  have htr_trig : |trig (ph x)| *
      |(P₁ - P₂) * (Q₁ * R₁) + (P₂ * (Q₁ - Q₂) * R₁ + P₂ * Q₂ * (R₁ - R₂))| ≤
      |(P₁ - P₂) * (Q₁ * R₁) + (P₂ * (Q₁ - Q₂) * R₁ + P₂ * Q₂ * (R₁ - R₂))| := by
    calc |trig (ph x)| * _ ≤ 1 * _ :=
          mul_le_mul_of_nonneg_right (htrig_bd _) (abs_nonneg _)
      _ = _ := one_mul _
  have hQ₁_le : Q₁ ≤ √(2 * π / κ_min) / √lam := by
    dsimp only [Q₁]
    have h1 : 2 * π / (lam * κ₀) ≤ (2 * π / κ_min) / lam := by
      have hden : lam * κ_min ≤ lam * κ₀ := mul_le_mul_of_nonneg_left hκ₀_ge hlam_pos.le
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
        (by rw [mul_comm lam, ← div_div])
    calc √(2 * π / (lam * κ₀)) ≤ √((2 * π / κ_min) / lam) := Real.sqrt_le_sqrt h1
      _ = √(2 * π / κ_min) / √lam := Real.sqrt_div (by positivity) lam
  have hQ₂_le : Q₂ ≤ √(2 * π / κ_min) / √lam := by
    dsimp only [Q₂]
    have h1 : 2 * π / (lam * κ₀_ref) ≤ (2 * π / κ_min) / lam := by
      have hden : lam * κ_min ≤ lam * κ₀_ref := mul_le_mul_of_nonneg_left hκ₀_ref_ge hlam_pos.le
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
        (by rw [mul_comm lam, ← div_div])
    calc √(2 * π / (lam * κ₀_ref)) ≤ √((2 * π / κ_min) / lam) := Real.sqrt_le_sqrt h1
      _ = √(2 * π / κ_min) / √lam := Real.sqrt_div (by positivity) lam
  have hR₁_le : R₁ ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_div]
    have hnn : 0 ≤ (ph w) ^ 2 / (2 * (lam * κ₀)) := by positivity
    linarith only [hnn])
  have hP₂_le : |P₂| ≤ 4 * F / c₀ := by
    have h1 := tangentialSym2Mode3D_abs_le he₁ he₂ h₁₁ h₁₂ h₂₂ w₀ w₀
    have hv0_sq : ‖w₀‖ ^ 2 ≤ 1 / c₀ := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hw₀_bd 2
      rwa [one_div_pow, Real.sq_sqrt hc₀.le] at h
    have hm := mul_le_mul_of_nonneg_left hv0_sq (by positivity : (0 : ℝ) ≤ 4 * F)
    change |P₂| ≤ 4 * F / c₀
    linarith only [h1, hm, show 4 * F * ‖w₀‖ * ‖w₀‖ = 4 * F * ‖w₀‖ ^ 2 by ring,
      show 4 * F * (1 / c₀) = 4 * F / c₀ by ring]
  have hP_diff : |P₁ - P₂| ≤ (8 * C_w / √c₀) * L * F := by
    have hsp : P₁ - P₂ = H (w - w₀) w + H w₀ (w - w₀) := by
      dsimp only [P₁, P₂]
      have h1 : H (w - w₀) w = H w w - H w₀ w := by rw [map_sub, sub_apply]
      have h2 : H w₀ (w - w₀) = H w₀ w - H w₀ w₀ := by rw [map_sub]
      linarith only [h1, h2]
    rw [hsp]
    have ha := tangentialSym2Mode3D_abs_le he₁ he₂ h₁₁ h₁₂ h₂₂ (w - w₀) w
    have hb := tangentialSym2Mode3D_abs_le he₁ he₂ h₁₁ h₁₂ h₂₂ w₀ (w - w₀)
    have hvs : ‖w‖ + ‖w₀‖ ≤ 2 / √c₀ := by
      linarith only [hw_bd, hw₀_bd, show 1 / √c₀ + 1 / √c₀ = 2 / √c₀ by ring]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hvs (by positivity : (0 : ℝ) ≤ 4 * F))
      hw_diff (norm_nonneg _) (by positivity)
    have htr := (abs_add_le _ _).trans (add_le_add ha hb)
    linarith only [htr, hm,
      show 4 * F * ‖w - w₀‖ * ‖w‖ + 4 * F * ‖w₀‖ * ‖w - w₀‖ =
        4 * F * (‖w‖ + ‖w₀‖) * ‖w - w₀‖ by ring,
      show 4 * F * (2 / √c₀) * (C_w * L) = (8 * C_w / √c₀) * L * F by ring]
  have hQ_diff : |Q₁ - Q₂| ≤ (√(2 * π) * C_κ / (2 * κ_min * √κ_min)) * L / √lam := by
    have hq1 : Q₁ = (√(2 * π) / √lam) * (1 / √κ₀) := by
      dsimp only [Q₁]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul hlam_pos.le]; ring
    have hq2 : Q₂ = (√(2 * π) / √lam) * (1 / √κ₀_ref) := by
      dsimp only [Q₂]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul hlam_pos.le]; ring
    rw [hq1, hq2, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < √(2 * π) / √lam)]
    have hinv := (abs_inv_sqrt_sub_inv_sqrt_le hκ_min_pos hκ₀_ge hκ₀_ref_ge).trans
      (div_le_div_of_nonneg_right hκ_diff (by positivity))
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
  have hR_diff : |R₁ - R₂| ≤ (k ^ 2 / (c₀ * κ_min)) / lam := by
    set u : ℝ := (ph w) ^ 2 / (2 * (lam * κ₀))
    set v : ℝ := (ph w₀) ^ 2 / (2 * (lam * κ₀_ref))
    have hu_nn : 0 ≤ u := by positivity
    have hv_nn : 0 ≤ v := by positivity
    have hexp : |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
      have h1 := abs_exp_neg_sub_exp_neg_le u v
      have h2 : Real.exp (-min u v) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (le_min hu_nn hv_nn))
      calc |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| * Real.exp (-min u v) := h1
        _ ≤ |u - v| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = |u - v| := mul_one _
    have hu_le : u ≤ (k ^ 2 / (2 * (c₀ * κ_min))) / lam := by
      have hp2 : (ph w) ^ 2 ≤ k ^ 2 / c₀ := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hph_abs w) 2
        rw [sq_abs, mul_pow] at h1
        have h2 : ‖w‖ ^ 2 ≤ 1 / c₀ := by
          have := pow_le_pow_left₀ (norm_nonneg _) hw_bd 2
          rwa [one_div_pow, Real.sq_sqrt hc₀.le] at this
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg k))).trans_eq (by ring)
      have hden : 2 * (lam * κ_min) ≤ 2 * (lam * κ₀) := by
        have h := mul_le_mul_of_nonneg_left hκ₀_ge hlam_pos.le; linarith only [h]
      have h1 := div_le_div₀ (by positivity) hp2 (by positivity) hden
      exact h1.trans_eq (by field_simp [hc₀.ne', hlam_pos.ne', hκ_min_pos.ne'])
    have hv_le : v ≤ (k ^ 2 / (2 * (c₀ * κ_min))) / lam := by
      have hp2 : (ph w₀) ^ 2 ≤ k ^ 2 / c₀ := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hph_abs w₀) 2
        rw [sq_abs, mul_pow] at h1
        have h2 : ‖w₀‖ ^ 2 ≤ 1 / c₀ := by
          have := pow_le_pow_left₀ (norm_nonneg _) hw₀_bd 2
          rwa [one_div_pow, Real.sq_sqrt hc₀.le] at this
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg k))).trans_eq (by ring)
      have hden : 2 * (lam * κ_min) ≤ 2 * (lam * κ₀_ref) := by
        have h := mul_le_mul_of_nonneg_left hκ₀_ref_ge hlam_pos.le; linarith only [h]
      have h1 := div_le_div₀ (by positivity) hp2 (by positivity) hden
      exact h1.trans_eq (by field_simp [hc₀.ne', hlam_pos.ne', hκ_min_pos.ne'])
    have habs_uv : |u - v| ≤ (k ^ 2 / (c₀ * κ_min)) / lam := by
      have h1 : |u - v| ≤ |u| + |v| := abs_sub u v
      rw [abs_of_nonneg hu_nn, abs_of_nonneg hv_nn] at h1
      linarith only [h1, hu_le, hv_le,
        show (k ^ 2 / (2 * (c₀ * κ_min))) / lam + (k ^ 2 / (2 * (c₀ * κ_min))) / lam =
          (k ^ 2 / (c₀ * κ_min)) / lam by ring]
    have hR1 : R₁ = Real.exp (-u) := by dsimp only [R₁, u]; rw [neg_div]
    have hR2 : R₂ = Real.exp (-v) := by dsimp only [R₂, v]; rw [neg_div]
    rw [hR1, hR2]
    exact hexp.trans habs_uv
  have hb1 : |(P₁ - P₂) * (Q₁ * R₁)| ≤
      ((8 * C_w / √c₀) * √(2 * π / κ_min) * L / √lam) * F := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hQR : Q₁ * R₁ ≤ √(2 * π / κ_min) / √lam :=
      (mul_le_mul hQ₁_le hR₁_le (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul hP_diff hQR (by positivity) (by positivity)).trans_eq (by ring)
  have hb2 : |P₂ * (Q₁ - Q₂) * R₁| ≤
      ((4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min)) * L / √lam) * F := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul hP₂_le hQ_diff (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hR₁_le (Real.exp_pos _).le (by positivity)
    exact h2.trans_eq (by ring)
  have hb3 : |P₂ * Q₂ * (R₁ - R₂)| ≤
      ((4 / c₀) * √(2 * π / κ_min) * (k ^ 2 / (c₀ * κ_min)) / lam) * F := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hQ₂_le1 : Q₂ ≤ √(2 * π / κ_min) :=
      hQ₂_le.trans (div_le_self (by positivity) hrt_lam)
    have h1 := mul_le_mul hP₂_le hQ₂_le1 (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hR_diff (abs_nonneg _) (by positivity)
    exact h2.trans_eq (by ring)
  have htr := (abs_add_le _ _).trans
    (add_le_add hb1 ((abs_add_le _ _).trans (add_le_add hb2 hb3)))
  have hrew : ((8 * C_w / √c₀) * √(2 * π / κ_min) * L / √lam) * F +
      (((4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min)) * L / √lam) * F +
       ((4 / c₀) * √(2 * π / κ_min) * (k ^ 2 / (c₀ * κ_min)) / lam) * F) =
      (C_fr * L / √lam + (4 / c₀) * √(2 * π / κ_min) * (k ^ 2 / (c₀ * κ_min)) / lam) * F := by
    dsimp only [C_fr]; ring
  linarith only [htr_trig, htr, hrew]

/-- Single-mode curved-vs-center-frozen difference helper: splits
`|I_λ(trig(ξ·z) • H; γ_{y,θ}) - H(w₀, w₀) trig(m·y) √(2π/(λ κ₀_ref)) exp(-ω₀²/(2 λ κ₀_ref))|`
into `O(L / √λ) * F` (cap-freezing) + `O(1 / λ) * F` (curved geodesic + tail + exponent). -/
private theorem curved_cap_single_mode_freeze_err_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min L lam ξ₁ ξ₂ h₁₁ h₁₂ h₂₂ θ τ τ₀ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x x₀ e₁ e₂ e₁c e₂c : EuclideanSpace ℝ (Fin 3)}
    {γ γ' γ'' γ₀ γ₀' γ₀'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (trig : ℝ → ℝ)
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min) (hL_nn : 0 ≤ L)
    (hlam_ge1 : 1 ≤ lam)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ y a b = g₀ y b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun z => g₀ z a b) (Dg₀ y a b) (Metric.closedBall 0 R) y)
    (hg₀_lo : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ y w w)
    (hg₀_hi : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ y w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ y ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ y a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ y a b - g₀ z a b| ≤ L_g * ‖y - z‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ y a b w - Dg₀ z a b w| ≤ L_Dg * ‖y - z‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (hx : x ∈ outerShell3D r₀ R) (hx₀ : x₀ ∈ outerShell3D r₀ R)
    (hx_dist : ‖x - x₀‖ ≤ 2 * L)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he12 : inner ℝ e₁ e₂ = 0)
    (he₁c : ‖e₁c‖ = 1) (he₂c : ‖e₂c‖ = 1) (he12c : inner ℝ e₁c e₂c = 0)
    (he₁_dist : ‖e₁c - e₁‖ ≤ (8 / r₀) * L) (he₂_dist : ‖e₂c - e₂‖ ≤ (8 / r₀) * L)
    (hτ_ge : τ_min ≤ τ)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hgeo₀ : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ₀ γ₀' γ₀'' r₀ R τ₀)
    (hγ0 : γ 0 = x) (hγ₀0 : γ₀ 0 = x₀)
    (hγ'0 : γ' 0 = (1 / √(g₀ x (Real.cos θ • e₁c + Real.sin θ • e₂c)
      (Real.cos θ • e₁c + Real.sin θ • e₂c))) • (Real.cos θ • e₁c + Real.sin θ • e₂c))
    (hγ₀'0 : γ₀' 0 = (1 / √(g₀ x₀ (Real.cos θ • e₁ + Real.sin θ • e₂)
      (Real.cos θ • e₁ + Real.sin θ • e₂))) • (Real.cos θ • e₁ + Real.sin θ • e₂))
    (htrig_c : Continuous trig) (htrig_bd : ∀ u, |trig u| ≤ 1)
    (htrig_lip : ∀ u v, |trig u - trig v| ≤ |u - v|)
    (htail : |(∫ t in (-τ)..τ,
        Real.exp (-(lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) / 2) * t ^ 2) *
          trig ((ξ₁ * inner ℝ e₁ x + ξ₂ * inner ℝ e₂ x) +
            (ξ₁ * inner ℝ e₁ (γ' 0) + ξ₂ * inner ℝ e₂ (γ' 0)) * t)) -
      trig (ξ₁ * inner ℝ e₁ x + ξ₂ * inner ℝ e₂ x) *
        (√(2 * π / (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)))) *
          Real.exp (-(ξ₁ * inner ℝ e₁ (γ' 0) + ξ₂ * inner ℝ e₂ (γ' 0)) ^ 2 /
            (2 * (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0))))))| ≤
      (2 / (lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) * τ)) *
        Real.exp (-(lam * (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) / 2) * τ ^ 2)) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
        3 * M_Dg₀ * M₂ / √c₀) / c₀
    let C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
    let C_w : ℝ := (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) + 16 / (r₀ * √c₀)
    let C_acc : ℝ := (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) / c₀
    let C_κ : ℝ := (2 / √c₀) * C_w + 2 * M₂ + R * C_acc
    let C_fr : ℝ := (8 * C_w / √c₀) * √(2 * π / κ_min) +
        (4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min))
    let k : ℝ := √(ξ₁ ^ 2 + ξ₂ ^ 2)
    let E_mode : ℝ := 16 * M₂ / (√c₀ * κ_min) +
        (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
          (3 * k * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min)) +
        (4 / c₀) * √(2 * π / κ_min) * (k ^ 2 / (c₀ * κ_min))
    let H := tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂
    let F : ℝ := √(h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2)
    let κ₀_ref : ℝ := ‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0)
    let ph : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z
    |conjugatedGrazingTensorXRay3D lam (fun z => trig (ph z) • H) γ γ' τ -
      H (γ₀' 0) (γ₀' 0) * (trig (ph x) *
        (√(2 * π / (lam * κ₀_ref)) *
          Real.exp (-(ph (γ₀' 0)) ^ 2 / (2 * (lam * κ₀_ref)))))| ≤
      (C_fr * L / √lam + E_mode / lam) * F := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set C_w : ℝ := (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) + 16 / (r₀ * √c₀)
  set C_acc : ℝ := (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) / c₀
  set C_κ : ℝ := (2 / √c₀) * C_w + 2 * M₂ + R * C_acc
  have hR_pos : 0 < R := hr₀.trans_le (hx.1.trans hx.2)
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hCw_nn : 0 ≤ C_w := by positivity
  have hCacc_nn : 0 ≤ C_acc := by positivity
  have hCκ_nn : 0 ≤ C_κ := by positivity
  obtain ⟨hw_diff, hκ_diff⟩ := curved_cap_velocity_curvature_freeze_3D hr₀ hc₀ hC₀ hMDg₀_nn
    hLg_nn hLDg_nn hL_nn hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip
    hx hx₀ hx_dist he₁ he₂ he12 he₁c he₂c he12c he₁_dist he₂_dist hgeo hgeo₀ hγ0 hγ₀0 hγ'0 hγ₀'0
  set v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁c + Real.sin θ • e₂c
  set v₀ : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
  have hv_norm : ‖v‖ = 1 :=
    (orthonormal_frame_rotate_3D he₁c he₂c he12c (Real.cos_sq_add_sin_sq θ)).1
  have hv₀_norm : ‖v₀‖ = 1 :=
    (orthonormal_frame_rotate_3D he₁ he₂ he12 (Real.cos_sq_add_sin_sq θ)).1
  have hgv_pos : 0 < g₀ x v v :=
    hc₀.trans_le (by have h := hg₀_lo x hx v; rwa [hv_norm, one_pow, mul_one] at h)
  have hgv₀_pos : 0 < g₀ x₀ v₀ v₀ :=
    hc₀.trans_le (by have h := hg₀_lo x₀ hx₀ v₀; rwa [hv₀_norm, one_pow, mul_one] at h)
  have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
    rw [hγ0, hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have hsq : √(g₀ x v v) ^ 2 = g₀ x v v := Real.sq_sqrt hgv_pos.le
    calc (1 / √(g₀ x v v)) * ((1 / √(g₀ x v v)) * g₀ x v v)
        = g₀ x v v / √(g₀ x v v) ^ 2 := by ring
      _ = g₀ x v v / g₀ x v v := by rw [hsq]
      _ = 1 := div_self hgv_pos.ne'
  have hunit₀ : g₀ (γ₀ 0) (γ₀' 0) (γ₀' 0) = 1 := by
    rw [hγ₀0, hγ₀'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have hsq : √(g₀ x₀ v₀ v₀) ^ 2 = g₀ x₀ v₀ v₀ := Real.sq_sqrt hgv₀_pos.le
    calc (1 / √(g₀ x₀ v₀ v₀)) * ((1 / √(g₀ x₀ v₀ v₀)) * g₀ x₀ v₀ v₀)
        = g₀ x₀ v₀ v₀ / √(g₀ x₀ v₀ v₀) ^ 2 := by ring
      _ = g₀ x₀ v₀ v₀ / g₀ x₀ v₀ v₀ := by rw [hsq]
      _ = 1 := div_self hgv₀_pos.ne'
  obtain ⟨-, -, hvel, -, hφ''_bd, -⟩ := nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn
    hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  obtain ⟨-, -, hvel₀, -, hφ₀''_bd, -⟩ := nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn
    hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo₀ hunit₀
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have h0_mem₀ : (0 : ℝ) ∈ Icc (-τ₀) τ₀ := ⟨by linarith [hgeo₀.hτ], hgeo₀.hτ.le⟩
  have herr_sp := curved_cap_mode_sp_err_3D (ξ₁ := ξ₁) (ξ₂ := ξ₂) (h₁₁ := h₁₁) (h₁₂ := h₁₂)
    (h₂₂ := h₂₂) trig hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn hLDg_nn hτ_min hlam_ge1 hconv₀ hg₀_symm hg₀_c
    hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip he₁ he₂ he12 hτ_ge hgeo hγ0 hunit htrig_c
    htrig_bd htrig_lip htail
  have herr_fr := curved_cap_mode_osc_freeze_err_3D (x := x) (ξ₁ := ξ₁) (ξ₂ := ξ₂) (h₁₁ := h₁₁)
    (h₁₂ := h₁₂) (h₂₂ := h₂₂) trig hc₀ hκ_min_pos hCw_nn hCκ_nn hL_nn hlam_ge1 he₁ he₂ he12
    (hvel 0 h0_mem).2 (hvel₀ 0 h0_mem₀).2 hw_diff (hφ''_bd 0 h0_mem).1 (hφ₀''_bd 0 h0_mem₀).1
    hκ_diff htrig_bd
  dsimp only at herr_sp herr_fr
  have htri := (abs_sub_le _ _ _).trans (add_le_add herr_sp herr_fr)
  refine htri.trans_eq ?_
  dsimp only [κ_min, M₂, C_w, C_acc, C_κ]
  ring

/-- **Multi-Mode Tangential Symmetric 2-Tensor Superposition** on a finite mode set
`s : Finset (ℤ × ℤ)` at cap scale `L > 0` (`ωL = 2π / L`):
`F(z) = ∑ m ∈ s, (cos(ωL (m₁ ⟨e₁, z⟩ + m₂ ⟨e₂, z⟩)) • H_c m + sin(...) • H_s m)`. -/
noncomputable def multiModeTangentialSym2_3D (s : Finset (ℤ × ℤ))
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (L : ℝ)
    (a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ : ℤ × ℤ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ∑ m ∈ s,
    (Real.cos ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ z + (m.2 : ℝ) * inner ℝ e₂ z)) •
        tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) +
     Real.sin ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ z + (m.2 : ℝ) * inner ℝ e₂ z)) •
        tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m))

/-- Linearity of `conjugatedGrazingTensorXRay3D` on `multiModeTangentialSym2_3D`. -/
theorem conjugatedGrazingTensorXRay3D_multiMode_eq (s : Finset (ℤ × ℤ))
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (L lam τ : ℝ)
    (a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ : ℤ × ℤ → ℝ)
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ_c : ContinuousOn γ (Icc (-τ) τ)) (hγ'_c : ContinuousOn γ' (Icc (-τ) τ))
    (hτ : 0 ≤ τ) :
    conjugatedGrazingTensorXRay3D lam
        (multiModeTangentialSym2_3D s e₁ e₂ L a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂) γ γ' τ =
      ∑ m ∈ s,
        (conjugatedGrazingTensorXRay3D lam
            (fun z => Real.cos ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ z +
                (m.2 : ℝ) * inner ℝ e₂ z)) •
              tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m)) γ γ' τ +
         conjugatedGrazingTensorXRay3D lam
            (fun z => Real.sin ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ z +
                (m.2 : ℝ) * inner ℝ e₂ z)) •
              tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m)) γ γ' τ) := by
  have hle : -τ ≤ τ := by linarith
  have hW_c : ContinuousOn
      (fun t => Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0)))) (Icc (-τ) τ) := by
    have hφ : ContinuousOn (fun t => carlemanPhi3D (γ t)) (Icc (-τ) τ) :=
      continuous_const.continuousOn.mul ((hγ_c.norm).pow 2)
    exact Real.continuous_exp.comp_continuousOn
      (continuous_const.continuousOn.mul (hφ.sub continuousOn_const))
  have hmode_c : ∀ (trig : ℝ → ℝ) (h₁₁ h₁₂ h₂₂ : ℝ) (m : ℤ × ℤ), Continuous trig →
      ContinuousOn (fun t =>
        Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
        ((trig ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ t) + (m.2 : ℝ) * inner ℝ e₂ (γ t))) •
          tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂) (γ' t) (γ' t))) (Icc (-τ) τ) := by
    intro trig h₁₁ h₁₂ h₂₂ m htrig
    have hph : ContinuousOn (fun t =>
        (2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ t) + (m.2 : ℝ) * inner ℝ e₂ (γ t)))
        (Icc (-τ) τ) :=
      continuous_const.continuousOn.mul
        ((continuous_const.continuousOn.mul ((innerSL ℝ e₁).continuous.comp_continuousOn hγ_c)).add
         (continuous_const.continuousOn.mul ((innerSL ℝ e₂).continuous.comp_continuousOn hγ_c)))
    have hH : ContinuousOn (fun t =>
        tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ (γ' t) (γ' t)) (Icc (-τ) τ) := by
      have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 3) =>
          tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ v v) :=
        ((tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂).continuous.comp continuous_id).clm_apply
          continuous_id
      exact hc.comp_continuousOn hγ'_c
    have hprod : ContinuousOn (fun t =>
        Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          (trig ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ t) + (m.2 : ℝ) * inner ℝ e₂ (γ t))) *
            tangentialSym2Mode3D e₁ e₂ h₁₁ h₁₂ h₂₂ (γ' t) (γ' t))) (Icc (-τ) τ) :=
      hW_c.mul ((htrig.comp_continuousOn hph).mul hH)
    refine hprod.congr fun t _ => ?_
    simp only [smul_apply, smul_eq_mul]
  unfold conjugatedGrazingTensorXRay3D conjugatedGrazingXRay3D
  have hcongr : (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
        multiModeTangentialSym2_3D s e₁ e₂ L a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ (γ t) (γ' t) (γ' t)) =
      ∫ t in (-τ)..τ, ∑ m ∈ s,
        (Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          ((Real.cos ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ t) +
              (m.2 : ℝ) * inner ℝ e₂ (γ t))) •
            tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m)) (γ' t) (γ' t)) +
         Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) *
          ((Real.sin ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ t) +
              (m.2 : ℝ) * inner ℝ e₂ (γ t))) •
            tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m)) (γ' t) (γ' t))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [multiModeTangentialSym2_3D]
    rw [sum_apply, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [add_apply, mul_add]
  rw [hcongr, intervalIntegral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_add
      ((hmode_c Real.cos (a₁₁ m) (a₁₂ m) (a₂₂ m) m
        Real.continuous_cos).intervalIntegrable_of_Icc hle)
      ((hmode_c Real.sin (b₁₁ m) (b₁₂ m) (b₂₂ m) m
        Real.continuous_sin).intervalIntegrable_of_Icc hle)
  · intro m _
    exact ((hmode_c Real.cos (a₁₁ m) (a₁₂ m) (a₂₂ m) m Real.continuous_cos).add
      (hmode_c Real.sin (b₁₁ m) (b₁₂ m) (b₂₂ m) m
        Real.continuous_sin)).intervalIntegrable_of_Icc hle

/-- Elementary Cauchy–Schwarz bound for a finite sum of paired reals `(∑ m ∈ s, (x m + y m))² ≤
2 * s.card * ∑ m ∈ s, (x m² + y m²)`. -/
private theorem sq_sum_add_le_two_card_mul_sum_sq {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ m ∈ s, (x m + y m)) ^ 2 ≤ 2 * (s.card : ℝ) * ∑ m ∈ s, (x m ^ 2 + y m ^ 2) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun m => x m + y m)
  have hpt : ∑ m ∈ s, (x m + y m) ^ 2 ≤ ∑ m ∈ s, (2 * (x m ^ 2 + y m ^ 2)) :=
    Finset.sum_le_sum fun m _ => by nlinarith only [sq_nonneg (x m - y m)]
  rw [← Finset.mul_sum] at hpt
  have hm := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg s.card)
  linarith only [hcs, hm,
    show (s.card : ℝ) * (2 * ∑ m ∈ s, (x m ^ 2 + y m ^ 2)) =
      2 * (s.card : ℝ) * ∑ m ∈ s, (x m ^ 2 + y m ^ 2) by ring]

/-- **Center-Frozen Osculating Multi-Mode Normal-Operator Lower Bound:**
integrates `M_frozen(y₁, y₂, θ)²` over `(y₁, y₂, θ) ∈ [0, 2π]³` via exact 2D Parseval
(`trig_2D_parseval_finset`) + 2D rotation-invariant symbol ellipticity
(`uv_sym2_rotated_symbol_elliptic_3D`)! -/
private theorem frozen_multimode_normal_op_lower_3D
    {r₀ R c₀ C₀ M_Dg₀ L lam : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    {τ₀ : ℝ → ℝ} {γ₀ γ₀' γ₀'' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (s : Finset (ℤ × ℤ)) (hs : ∀ m ∈ s, ∀ n ∈ s, m + n ≠ (0, 0))
    (a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ : ℤ × ℤ → ℝ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hL_pos : 0 < L) (hlam_pos : 0 < lam)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ y a b = g₀ y b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun z => g₀ z a b) (Dg₀ y a b) (Metric.closedBall 0 R) y)
    (hg₀_lo : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ y w w)
    (hg₀_hi : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ y w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ y ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ y a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hx₀ : x₀ ∈ outerShell3D r₀ R) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he12 : inner ℝ e₁ e₂ = 0)
    (hfam₀ : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      IsNonRadialGrazingGeodesic3D g₀ Dg₀ (γ₀ θ) (γ₀' θ) (γ₀'' θ) r₀ R (τ₀ θ) ∧
      γ₀ θ 0 = x₀ ∧
      let v₀ : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
      γ₀' θ 0 = (1 / √(g₀ x₀ v₀ v₀)) • v₀)
    (hint_M : IntervalIntegrable (fun θ =>
      ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
        (∑ m ∈ s,
          (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' θ 0) (γ₀' θ 0) *
            Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
           tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' θ 0) (γ₀' θ 0) *
            Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
          (√(2 * π / (lam * (‖γ₀' θ 0‖ ^ 2 + inner ℝ (γ₀ θ 0) (γ₀'' θ 0)))) *
            Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' θ 0) +
                (m.2 : ℝ) * inner ℝ e₂ (γ₀' θ 0))) ^ 2 /
              (2 * (lam * (‖γ₀' θ 0‖ ^ 2 + inner ℝ (γ₀ θ 0) (γ₀'' θ 0))))))) ^ 2)
      volume 0 (2 * π)) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
    let ξsq : ℤ × ℤ → ℝ := fun m => (2 * π / L) ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)
    (4 * π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) *
        ∑ m ∈ s,
          ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
            (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ)) ≤
      ∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
        (∑ m ∈ s,
          (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' θ 0) (γ₀' θ 0) *
            Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
           tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' θ 0) (γ₀' θ 0) *
            Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
          (√(2 * π / (lam * (‖γ₀' θ 0‖ ^ 2 + inner ℝ (γ₀ θ 0) (γ₀'' θ 0)))) *
            Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' θ 0) +
                (m.2 : ℝ) * inner ℝ e₂ (γ₀' θ 0))) ^ 2 /
              (2 * (lam * (‖γ₀' θ 0‖ ^ 2 + inner ℝ (γ₀ θ 0) (γ₀'' θ 0))))))) ^ 2 := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
  set ξsq : ℤ × ℤ → ℝ := fun m => (2 * π / L) ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)
  have hR_pos : 0 < R := hr₀.trans_le hr₀R
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hK_hi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
  -- Define continuous lower-envelope integrand over `θ ∈ 0..2π`.
  let q_a : ℤ × ℤ → ℝ → ℝ := fun m θ =>
    a₁₁ m * Real.cos θ ^ 2 + 2 * a₁₂ m * Real.cos θ * Real.sin θ + a₂₂ m * Real.sin θ ^ 2
  let q_b : ℤ × ℤ → ℝ → ℝ := fun m θ =>
    b₁₁ m * Real.cos θ ^ 2 + 2 * b₁₂ m * Real.cos θ * Real.sin θ + b₂₂ m * Real.sin θ ^ 2
  let env : ℤ × ℤ → ℝ → ℝ := fun m θ =>
    Real.exp (-(((2 * π / L) * ((m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ)) ^ 2) /
      (lam * (c₀ * κ_min))) * (q_a m θ ^ 2 + q_b m θ ^ 2)
  have henv_c : ∀ m : ℤ × ℤ, Continuous (env m) := fun m => by
    have hqa : Continuous (q_a m) :=
      ((continuous_const.mul (Real.continuous_cos.pow 2)).add
        ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))
    have hqb : Continuous (q_b m) :=
      ((continuous_const.mul (Real.continuous_cos.pow 2)).add
        ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))
    have hlin : Continuous (fun θ : ℝ =>
        (2 * π / L) * ((m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ)) :=
      continuous_const.mul ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin))
    exact (Real.continuous_exp.comp ((hlin.pow 2).neg.div_const _)).mul
      ((hqa.pow 2).add (hqb.pow 2))
  -- Pointwise Parseval lower bound at every `θ ∈ Icc 0 (2π)`!
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      (4 * π ^ 3 / (C₀ ^ 2 * lam * K_hi)) * ∑ m ∈ s, env m θ ≤
      ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
        (∑ m ∈ s,
          (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' θ 0) (γ₀' θ 0) *
            Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
           tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' θ 0) (γ₀' θ 0) *
            Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
          (√(2 * π / (lam * (‖γ₀' θ 0‖ ^ 2 + inner ℝ (γ₀ θ 0) (γ₀'' θ 0)))) *
            Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' θ 0) +
                (m.2 : ℝ) * inner ℝ e₂ (γ₀' θ 0))) ^ 2 /
              (2 * (lam * (‖γ₀' θ 0‖ ^ 2 + inner ℝ (γ₀ θ 0) (γ₀'' θ 0))))))) ^ 2 := by
    intro θ hθ
    obtain ⟨hgeo₀, hγ₀0, hγ₀'0⟩ := hfam₀ θ hθ
    set v₀ : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
    have hv₀_norm : ‖v₀‖ = 1 :=
      (orthonormal_frame_rotate_3D he₁ he₂ he12 (Real.cos_sq_add_sin_sq θ)).1
    have hgv₀_lo : c₀ ≤ g₀ x₀ v₀ v₀ := by
      have h := hg₀_lo x₀ hx₀ v₀; rwa [hv₀_norm, one_pow, mul_one] at h
    have hgv₀_hi : g₀ x₀ v₀ v₀ ≤ C₀ := by
      have h := hg₀_hi x₀ hx₀ v₀; rwa [hv₀_norm, one_pow, mul_one] at h
    have hgv₀_pos : 0 < g₀ x₀ v₀ v₀ := hc₀.trans_le hgv₀_lo
    have hunit₀ : g₀ (γ₀ θ 0) (γ₀' θ 0) (γ₀' θ 0) = 1 := by
      rw [hγ₀0, hγ₀'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : √(g₀ x₀ v₀ v₀) ^ 2 = g₀ x₀ v₀ v₀ := Real.sq_sqrt hgv₀_pos.le
      calc (1 / √(g₀ x₀ v₀ v₀)) * ((1 / √(g₀ x₀ v₀ v₀)) * g₀ x₀ v₀ v₀)
          = g₀ x₀ v₀ v₀ / √(g₀ x₀ v₀ v₀) ^ 2 := by ring
        _ = g₀ x₀ v₀ v₀ / g₀ x₀ v₀ v₀ := by rw [hsq]
        _ = 1 := div_self hgv₀_pos.ne'
    obtain ⟨-, -, -, -, hφ₀''_bd, -⟩ := nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn
      hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo₀ hunit₀
    have h0_mem₀ : (0 : ℝ) ∈ Icc (-τ₀ θ) (τ₀ θ) := ⟨by linarith [hgeo₀.hτ], hgeo₀.hτ.le⟩
    set κ₀ : ℝ := ‖γ₀' θ 0‖ ^ 2 + inner ℝ (γ₀ θ 0) (γ₀'' θ 0)
    have hκ₀_ge : κ_min ≤ κ₀ := (hφ₀''_bd 0 h0_mem₀).1
    have hκ₀_le : κ₀ ≤ K_hi := (hφ₀''_bd 0 h0_mem₀).2
    have hκ₀_pos : 0 < κ₀ := hκ_min_pos.trans_le hκ₀_ge
    let G : ℤ × ℤ → ℝ := fun m =>
      √(2 * π / (lam * κ₀)) *
        Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' θ 0) +
            (m.2 : ℝ) * inner ℝ e₂ (γ₀' θ 0))) ^ 2 / (2 * (lam * κ₀)))
    let A : ℤ × ℤ → ℝ := fun m =>
      tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' θ 0) (γ₀' θ 0) * G m
    let B : ℤ × ℤ → ℝ := fun m =>
      tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' θ 0) (γ₀' θ 0) * G m
    have hpars := trig_2D_parseval_finset s hs A B
    have hrew_int : (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
          (∑ m ∈ s,
            (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' θ 0) (γ₀' θ 0) *
              Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
             tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' θ 0) (γ₀' θ 0) *
              Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) * G m) ^ 2) =
        2 * π ^ 2 * ∑ m ∈ s, (A m ^ 2 + B m ^ 2) := by
      rw [← hpars]
      refine intervalIntegral.integral_congr fun y₁ _ =>
        intervalIntegral.integral_congr fun y₂ _ => ?_
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_; dsimp only [A, B]; ring
    rw [hrew_int]
    have hterm_ge : ∀ m ∈ s,
        (2 * π / (C₀ ^ 2 * lam * K_hi)) * env m θ ≤ A m ^ 2 + B m ^ 2 := by
      intro m _
      have hv1 : inner ℝ e₁ v₀ = Real.cos θ := by
        simp only [v₀, inner_add_right, inner_smul_right, he11, he12]; ring
      have hv2 : inner ℝ e₂ v₀ = Real.sin θ := by
        simp only [v₀, inner_add_right, inner_smul_right, he22, he21]; ring
      have hHa : tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' θ 0) (γ₀' θ 0) =
          q_a m θ / g₀ x₀ v₀ v₀ := by
        rw [hγ₀'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
          tangentialSym2Mode3D_apply, hv1, hv2]
        have hsq : √(g₀ x₀ v₀ v₀) ^ 2 = g₀ x₀ v₀ v₀ := Real.sq_sqrt hgv₀_pos.le
        dsimp only [q_a]
        calc 1 / √(g₀ x₀ v₀ v₀) * (1 / √(g₀ x₀ v₀ v₀) *
              (a₁₁ m * (Real.cos θ * Real.cos θ) +
                a₁₂ m * (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ) +
                a₂₂ m * (Real.sin θ * Real.sin θ)))
            = (a₁₁ m * Real.cos θ ^ 2 + 2 * a₁₂ m * Real.cos θ * Real.sin θ +
                a₂₂ m * Real.sin θ ^ 2) / √(g₀ x₀ v₀ v₀) ^ 2 := by ring
          _ = _ := by rw [hsq]
      have hHb : tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' θ 0) (γ₀' θ 0) =
          q_b m θ / g₀ x₀ v₀ v₀ := by
        rw [hγ₀'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
          tangentialSym2Mode3D_apply, hv1, hv2]
        have hsq : √(g₀ x₀ v₀ v₀) ^ 2 = g₀ x₀ v₀ v₀ := Real.sq_sqrt hgv₀_pos.le
        dsimp only [q_b]
        calc 1 / √(g₀ x₀ v₀ v₀) * (1 / √(g₀ x₀ v₀ v₀) *
              (b₁₁ m * (Real.cos θ * Real.cos θ) +
                b₁₂ m * (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ) +
                b₂₂ m * (Real.sin θ * Real.sin θ)))
            = (b₁₁ m * Real.cos θ ^ 2 + 2 * b₁₂ m * Real.cos θ * Real.sin θ +
                b₂₂ m * Real.sin θ ^ 2) / √(g₀ x₀ v₀ v₀) ^ 2 := by ring
          _ = _ := by rw [hsq]
      have hAB : A m ^ 2 + B m ^ 2 = G m ^ 2 * ((q_a m θ ^ 2 + q_b m θ ^ 2) / g₀ x₀ v₀ v₀ ^ 2) := by
        dsimp only [A, B]; rw [hHa, hHb]; ring
      have hGsq : G m ^ 2 = (2 * π / (lam * κ₀)) *
          Real.exp (-(((2 * π / L) * ((m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ)) ^ 2) /
            (g₀ x₀ v₀ v₀ * (lam * κ₀))) := by
        dsimp only [G]
        rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
        congr 1; congr 1
        have hph0 : (2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' θ 0) +
              (m.2 : ℝ) * inner ℝ e₂ (γ₀' θ 0)) =
            (2 * π / L) * ((m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ) / √(g₀ x₀ v₀ v₀) := by
          rw [hγ₀'0, inner_smul_right, inner_smul_right, hv1, hv2]; ring
        rw [hph0, div_pow, Real.sq_sqrt hgv₀_pos.le]
        field_simp [hgv₀_pos.ne', hlam_pos.ne', hκ₀_pos.ne']; ring
      have hfac1 : 2 * π / (lam * K_hi) ≤ 2 * π / (lam * κ₀) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hlam_pos hκ₀_pos)
          (mul_le_mul_of_nonneg_left hκ₀_le hlam_pos.le)
      have hfac2 : Real.exp (-(((2 * π / L) *
            ((m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ)) ^ 2) /
            (lam * (c₀ * κ_min))) ≤
          Real.exp (-(((2 * π / L) * ((m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ)) ^ 2) /
            (g₀ x₀ v₀ v₀ * (lam * κ₀))) := by
        refine Real.exp_le_exp.2 ?_
        set num : ℝ := (2 * π / L) * ((m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ)
        have hden : lam * (c₀ * κ_min) ≤ g₀ x₀ v₀ v₀ * (lam * κ₀) := by
          have h1 := mul_le_mul hgv₀_lo hκ₀_ge hκ_min_pos.le hgv₀_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
          linarith only [h2]
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg num) (by positivity) hden
        rw [neg_div, neg_div]
        linarith only [hdiv]
      have hfac3 : (q_a m θ ^ 2 + q_b m θ ^ 2) / C₀ ^ 2 ≤
          (q_a m θ ^ 2 + q_b m θ ^ 2) / g₀ x₀ v₀ v₀ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hgv₀_pos)
          (pow_le_pow_left₀ hgv₀_pos.le hgv₀_hi 2)
      rw [hAB, hGsq]
      have hm1 := mul_le_mul hfac1 hfac2 (Real.exp_pos _).le (by positivity)
      have hm2 := mul_le_mul hm1 hfac3 (by positivity) (by positivity)
      refine le_trans (le_of_eq ?_) hm2
      dsimp only [env]
      field_simp [hC₀.ne', hlam_pos.ne', hK_hi_pos.ne']
    have hsum := Finset.sum_le_sum hterm_ge
    rw [← Finset.mul_sum] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * π ^ 2)
    refine le_trans (le_of_eq ?_) hm
    field_simp [hC₀.ne', hlam_pos.ne', hK_hi_pos.ne']; ring
  -- Integrate `hpt` over `θ ∈ 0..2π` and apply `uv_sym2_rotated_symbol_elliptic_3D` to each mode!
  have hc_lhs : Continuous (fun θ : ℝ => (4 * π ^ 3 / (C₀ ^ 2 * lam * K_hi)) * ∑ m ∈ s, env m θ) :=
    continuous_const.mul (continuous_finset_sum_aux s fun m _ => henv_c m)
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hc_lhs.intervalIntegrable (μ := volume) 0 (2 * π)) hint_M hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum_aux (fun m _ => (henv_c m).intervalIntegrable
      (μ := volume) 0 (2 * π))] at hmono
  have hmode_lb : ∀ m ∈ s,
      (1 / (100000 * Real.exp 1)) / (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) *
        (a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) ≤
      ∫ θ in (0 : ℝ)..(2 * π), env m θ := by
    intro m hm
    have hm_ne : m ≠ (0, 0) := fun h0 => hs m hm m hm (by rw [h0]; rfl)
    set r_m : ℝ := √((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)
    have hrm_pos : 0 < r_m := by
      refine Real.sqrt_pos.2 ?_
      by_cases h1 : m.1 ≠ 0
      · have h1R : (m.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1
        have : 0 < (m.1 : ℝ) ^ 2 := sq_pos_of_ne_zero h1R
        linarith only [this, sq_nonneg (m.2 : ℝ)]
      · push Not at h1
        have h2 : m.2 ≠ 0 := fun h0 => hm_ne (Prod.ext h1 h0)
        have h2R : (m.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h2
        have : 0 < (m.2 : ℝ) ^ 2 := sq_pos_of_ne_zero h2R
        linarith only [this, sq_nonneg (m.1 : ℝ)]
    have hrm_sq : r_m ^ 2 = (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    set cm : ℝ := (m.1 : ℝ) / r_m
    set sm : ℝ := (m.2 : ℝ) / r_m
    have hcs : cm ^ 2 + sm ^ 2 = 1 := by
      dsimp only [cm, sm]
      rw [div_pow, div_pow, ← add_div, ← hrm_sq, div_self (sq_pos_of_pos hrm_pos).ne']
    have henv_split : (∫ θ in (0 : ℝ)..(2 * π), env m θ) =
        (∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (-(ξsq m / (lam * (c₀ * κ_min))) * (cm * Real.cos θ + sm * Real.sin θ) ^ 2) *
            q_a m θ ^ 2) +
        (∫ θ in (0 : ℝ)..(2 * π),
          Real.exp (-(ξsq m / (lam * (c₀ * κ_min))) * (cm * Real.cos θ + sm * Real.sin θ) ^ 2) *
            q_b m θ ^ 2) := by
      have harg : ∀ θ : ℝ, -(((2 * π / L) *
            ((m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ)) ^ 2) /
            (lam * (c₀ * κ_min)) =
          -(ξsq m / (lam * (c₀ * κ_min))) * (cm * Real.cos θ + sm * Real.sin θ) ^ 2 := fun θ => by
        have hlin : (m.1 : ℝ) * Real.cos θ + (m.2 : ℝ) * Real.sin θ =
            r_m * (cm * Real.cos θ + sm * Real.sin θ) := by
          dsimp only [cm, sm]; field_simp [hrm_pos.ne']
        rw [hlin, mul_pow, mul_pow, hrm_sq]; dsimp only [ξsq]; ring
      have hc1 : Continuous (fun θ : ℝ =>
          Real.exp (-(ξsq m / (lam * (c₀ * κ_min))) * (cm * Real.cos θ + sm * Real.sin θ) ^ 2) *
            q_a m θ ^ 2) :=
        (Real.continuous_exp.comp (continuous_const.mul
          (((continuous_const.mul Real.continuous_cos).add
            (continuous_const.mul Real.continuous_sin)).pow 2))).mul
          ((((continuous_const.mul (Real.continuous_cos.pow 2)).add
            ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)).add
            (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2)
      have hc2 : Continuous (fun θ : ℝ =>
          Real.exp (-(ξsq m / (lam * (c₀ * κ_min))) * (cm * Real.cos θ + sm * Real.sin θ) ^ 2) *
            q_b m θ ^ 2) :=
        (Real.continuous_exp.comp (continuous_const.mul
          (((continuous_const.mul Real.continuous_cos).add
            (continuous_const.mul Real.continuous_sin)).pow 2))).mul
          ((((continuous_const.mul (Real.continuous_cos.pow 2)).add
            ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)).add
            (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2)
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 (2 * π))
        (hc2.intervalIntegrable (μ := volume) 0 (2 * π))]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [env]; rw [harg θ, mul_add]
    rw [henv_split]
    have ha_lb := uv_sym2_rotated_symbol_elliptic_3D
      (by positivity : (0 : ℝ) ≤ ξsq m / (lam * (c₀ * κ_min))) hcs (a₁₁ m) (a₁₂ m) (a₂₂ m)
    have hb_lb := uv_sym2_rotated_symbol_elliptic_3D
      (by positivity : (0 : ℝ) ≤ ξsq m / (lam * (c₀ * κ_min))) hcs (b₁₁ m) (b₁₂ m) (b₂₂ m)
    have hadd := add_le_add ha_lb hb_lb
    exact (le_of_eq (by ring)).trans hadd
  have hsum_lb := Finset.sum_le_sum hmode_lb
  have hm := mul_le_mul_of_nonneg_left hsum_lb
    (by positivity : (0 : ℝ) ≤ 4 * π ^ 3 / (C₀ ^ 2 * lam * K_hi))
  refine le_trans ?_ (hm.trans hmono)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
  change (4 * π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) *
        ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
          (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ)) =
      (4 * π ^ 3 / (C₀ ^ 2 * lam * K_hi)) *
        ((1 / (100000 * Real.exp 1)) / (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) *
          (a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)))
  ring

/-- Abstract algebraic absorption helper: eliminates `let`-unfolding inside `positivity` when
bounding `32 * N * ((C_fr * L)² / lam + E_max² / lam²) ≤ (1 / (100000 e C₀² lam K_hi)) / 8`. -/
private theorem multimode_err_absorb_aux {C₀ K_hi C_fr E_max L lam Ncard : ℝ}
    (hC₀ : 0 < C₀) (hK_hi : 0 < K_hi) (hCfr : 0 < C_fr) (_hEmax : 0 ≤ E_max)
    (hL_pos : 0 < L) (hlam_pos : 0 < lam) (hN : 0 ≤ Ncard)
    (hL_le : L ≤ 1 / √(64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * (Ncard + 1) * C_fr ^ 2))
    (hlam_err : 64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * (Ncard + 1) * E_max ^ 2 ≤ lam) :
    32 * Ncard * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) ≤
      (1 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) / 8 := by
  have hcard_le : Ncard ≤ Ncard + 1 := by linarith
  have hL_sq : L ^ 2 ≤ 1 / (64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * (Ncard + 1) * C_fr ^ 2) := by
    have h := pow_le_pow_left₀ hL_pos.le hL_le 2
    rwa [one_div_pow, Real.sq_sqrt (by positivity)] at h
  have hpart1 : 32 * Ncard * (C_fr * L) ^ 2 / lam ≤
      1 / (1600000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi) := by
    have h1 : 32 * Ncard * (C_fr * L) ^ 2 ≤ 1 / (2000000 * Real.exp 1 * C₀ ^ 2 * K_hi) := by
      have hm1 : 32 * Ncard * C_fr ^ 2 * L ^ 2 ≤
          32 * (Ncard + 1) * C_fr ^ 2 *
            (1 / (64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * (Ncard + 1) * C_fr ^ 2)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le (by norm_num))
            (sq_nonneg C_fr)) hL_sq (sq_nonneg L) (by positivity)
      have hrew : 32 * (Ncard + 1) * C_fr ^ 2 *
            (1 / (64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * (Ncard + 1) * C_fr ^ 2)) =
          1 / (2000000 * Real.exp 1 * C₀ ^ 2 * K_hi) := by
        have hcp : (0 : ℝ) < Ncard + 1 := by positivity
        field_simp [Real.exp_ne_zero, hC₀.ne', hK_hi.ne', hcp.ne', hCfr.ne']; ring
      linarith only [hm1, hrew, show 32 * Ncard * (C_fr * L) ^ 2 = 32 * Ncard * C_fr ^ 2 * L ^ 2 by
        ring]
    have h1d : 32 * Ncard * (C_fr * L) ^ 2 / lam ≤
        1 / (2000000 * Real.exp 1 * C₀ ^ 2 * K_hi * lam) := by
      have := div_le_div_of_nonneg_right h1 hlam_pos.le
      rwa [div_div] at this
    exact h1d.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by have hpos : 0 < Real.exp 1 * C₀ ^ 2 * K_hi * lam := by positivity
          linarith only [hpos,
            show 1600000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi =
              1600000 * (Real.exp 1 * C₀ ^ 2 * K_hi * lam) by ring,
            show 2000000 * Real.exp 1 * C₀ ^ 2 * K_hi * lam =
              2000000 * (Real.exp 1 * C₀ ^ 2 * K_hi * lam) by ring]))
  have hpart2 : 32 * Ncard * E_max ^ 2 / lam ^ 2 ≤
      1 / (1600000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hlam_pos) (by positivity)]
    have h1 : 32 * Ncard * E_max ^ 2 * (1600000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi) ≤
        64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * (Ncard + 1) * E_max ^ 2 * lam := by
      have hpos : 0 ≤ Real.exp 1 * C₀ ^ 2 * K_hi * E_max ^ 2 * lam := by positivity
      nlinarith only [hcard_le, hpos, hN]
    have h2 := mul_le_mul_of_nonneg_right hlam_err hlam_pos.le
    linarith only [h1, h2, show 1 * lam ^ 2 = lam * lam by ring]
  have hadd := add_le_add hpart1 hpart2
  have hrew1 : 32 * Ncard * (C_fr * L) ^ 2 / lam + 32 * Ncard * E_max ^ 2 / lam ^ 2 =
      32 * Ncard * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) := by ring
  have hrew2 : 1 / (1600000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi) +
        1 / (1600000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi) =
      (1 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) / 8 := by
    field_simp [Real.exp_ne_zero, hC₀.ne', hlam_pos.ne', hK_hi.ne']; ring
  linarith only [hadd, hrew1, hrew2]

/-- Abstract triple-integral comparison helper on `[0, 2π]³` for `(1 / 2) f - E ≤ g`. -/
private theorem triple_integral_half_sub_const_le {f g : ℝ → ℝ → ℝ → ℝ} {E : ℝ}
    (hf2 : ∀ θ y₁ : ℝ, Continuous (fun y₂ : ℝ => f θ y₁ y₂))
    (hf1 : ∀ θ : ℝ, Continuous (fun y₁ : ℝ => ∫ y₂ in (0 : ℝ)..(2 * π), f θ y₁ y₂))
    (hf_int : IntervalIntegrable (fun θ => ∫ y₁ in (0 : ℝ)..(2 * π),
      ∫ y₂ in (0 : ℝ)..(2 * π), f θ y₁ y₂) volume 0 (2 * π))
    (hg2 : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ y₁ ∈ Icc (0 : ℝ) (2 * π),
      IntervalIntegrable (fun y₂ => g θ y₁ y₂) volume 0 (2 * π))
    (hg1 : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      IntervalIntegrable (fun y₁ => ∫ y₂ in (0 : ℝ)..(2 * π), g θ y₁ y₂) volume 0 (2 * π))
    (hg_int : IntervalIntegrable (fun θ => ∫ y₁ in (0 : ℝ)..(2 * π),
      ∫ y₂ in (0 : ℝ)..(2 * π), g θ y₁ y₂) volume 0 (2 * π))
    (hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ y₁ ∈ Icc (0 : ℝ) (2 * π),
      ∀ y₂ ∈ Icc (0 : ℝ) (2 * π), (1 / 2) * f θ y₁ y₂ - E ≤ g θ y₁ y₂) :
    (1 / 2) * (∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π),
      ∫ y₂ in (0 : ℝ)..(2 * π), f θ y₁ y₂) - 8 * π ^ 3 * E ≤
    ∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
      g θ y₁ y₂ := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * π := by positivity
  have hstep1 : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ y₁ ∈ Icc (0 : ℝ) (2 * π),
      (1 / 2) * (∫ y₂ in (0 : ℝ)..(2 * π), f θ y₁ y₂) - 2 * π * E ≤
      ∫ y₂ in (0 : ℝ)..(2 * π), g θ y₁ y₂ := by
    intro θ hθ y₁ hy₁
    have hc_m2 : Continuous (fun y₂ : ℝ => (1 / 2) * f θ y₁ y₂) :=
      continuous_const.mul (hf2 θ y₁)
    have hc_l : Continuous (fun y₂ : ℝ => (1 / 2) * f θ y₁ y₂ - E) :=
      hc_m2.sub continuous_const
    have hm := intervalIntegral.integral_mono_on h2pi_nn
      (hc_l.intervalIntegrable (μ := volume) 0 (2 * π)) (hg2 θ hθ y₁ hy₁) (hpt θ hθ y₁ hy₁)
    rw [intervalIntegral.integral_sub (hc_m2.intervalIntegrable (μ := volume) 0 (2 * π))
        (intervalIntegrable_const (μ := volume) (c := E)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hm
    exact hm
  have hstep2 : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      (1 / 2) * (∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π), f θ y₁ y₂) -
        4 * π ^ 2 * E ≤
      ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π), g θ y₁ y₂ := by
    intro θ hθ
    have hc_m1 : Continuous (fun y₁ : ℝ =>
        (1 / 2) * (∫ y₂ in (0 : ℝ)..(2 * π), f θ y₁ y₂)) :=
      continuous_const.mul (hf1 θ)
    have hc_l : Continuous (fun y₁ : ℝ =>
        (1 / 2) * (∫ y₂ in (0 : ℝ)..(2 * π), f θ y₁ y₂) - 2 * π * E) :=
      hc_m1.sub continuous_const
    have hm := intervalIntegral.integral_mono_on h2pi_nn
      (hc_l.intervalIntegrable (μ := volume) 0 (2 * π)) (hg1 θ hθ) (hstep1 θ hθ)
    rw [intervalIntegral.integral_sub (hc_m1.intervalIntegrable (μ := volume) 0 (2 * π))
        (intervalIntegrable_const (μ := volume) (c := 2 * π * E)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hm
    linarith only [hm, show 2 * π * (2 * π * E) = 4 * π ^ 2 * E by ring]
  have hm := intervalIntegral.integral_mono_on h2pi_nn
    ((hf_int.const_mul (1 / 2)).sub
      (intervalIntegrable_const (μ := volume) (c := 4 * π ^ 2 * E)))
    hg_int hstep2
  rw [intervalIntegral.integral_sub (hf_int.const_mul (1 / 2))
      (intervalIntegrable_const (μ := volume) (c := 4 * π ^ 2 * E)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hm
  linarith only [hm, show 2 * π * (4 * π ^ 2 * E) = 8 * π ^ 3 * E by ring]

/-- Abstract coercivity assembly helper: `4 c W ≤ M`, `E ≤ c W`, `(1/2) M - E ≤ N ⟹ c W ≤ N`. -/
private lemma half_main_sub_err_le {c W M E N : ℝ}
    (hmain : 4 * c * W ≤ M) (herr : E ≤ c * W) (htriple : (1 / 2) * M - E ≤ N) :
    c * W ≤ N := by linarith

/-- **Pointwise Multi-Mode Curved-vs-Frozen Lower Bound** on a curved spherical cap:
at every `(y₁, y₂, θ) ∈ [0, 2π]³`, bounds `(1 / 2) M_fr(θ, y₁, y₂)² - Err_const ≤ I_λ(F_ten)²`
via `conjugatedGrazingTensorXRay3D_multiMode_eq`, `curved_cap_single_mode_freeze_err_3D`, and
finite Cauchy–Schwarz! -/
private theorem curved_cap_multimode_pointwise_lower_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min L lam θ y₁ y₂ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x x₀ e₁ e₂ e₁c e₂c : EuclideanSpace ℝ (Fin 3)}
    {τ τ₀ : ℝ} {γ γ' γ'' γ₀ γ₀' γ₀'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (s : Finset (ℤ × ℤ)) (a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ : ℤ × ℤ → ℝ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min)
    (hL_pos : 0 < L) (hlam_ge1 : 1 ≤ lam)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ y a b = g₀ y b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun z => g₀ z a b) (Dg₀ y a b) (Metric.closedBall 0 R) y)
    (hg₀_lo : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ y w w)
    (hg₀_hi : ∀ y ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ y w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ y ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ y a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ y a b - g₀ z a b| ≤ L_g * ‖y - z‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ y ∈ outerShell3D r₀ R, ∀ z ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ y a b w - Dg₀ z a b w| ≤ L_Dg * ‖y - z‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (hx : x ∈ outerShell3D r₀ R) (hx₀ : x₀ ∈ outerShell3D r₀ R)
    (hx_dist : ‖x - x₀‖ ≤ 2 * L)
    (hpx1 : inner ℝ e₁ x = (L / (2 * π)) * y₁) (hpx2 : inner ℝ e₂ x = (L / (2 * π)) * y₂)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he12 : inner ℝ e₁ e₂ = 0)
    (he₁c : ‖e₁c‖ = 1) (he₂c : ‖e₂c‖ = 1) (he12c : inner ℝ e₁c e₂c = 0)
    (he₁_dist : ‖e₁c - e₁‖ ≤ (8 / r₀) * L) (he₂_dist : ‖e₂c - e₂‖ ≤ (8 / r₀) * L)
    (hτ_ge : τ_min ≤ τ)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hgeo₀ : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ₀ γ₀' γ₀'' r₀ R τ₀)
    (hγ0 : γ 0 = x) (hγ₀0 : γ₀ 0 = x₀)
    (hγ'0 : γ' 0 = (1 / √(g₀ x (Real.cos θ • e₁c + Real.sin θ • e₂c)
      (Real.cos θ • e₁c + Real.sin θ • e₂c))) • (Real.cos θ • e₁c + Real.sin θ • e₂c))
    (hγ₀'0 : γ₀' 0 = (1 / √(g₀ x₀ (Real.cos θ • e₁ + Real.sin θ • e₂)
      (Real.cos θ • e₁ + Real.sin θ • e₂))) • (Real.cos θ • e₁ + Real.sin θ • e₂)) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
        3 * M_Dg₀ * M₂ / √c₀) / c₀
    let C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
    let C_w : ℝ := (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) + 16 / (r₀ * √c₀)
    let C_acc : ℝ := (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) / c₀
    let C_κ : ℝ := (2 / √c₀) * C_w + 2 * M₂ + R * C_acc
    let C_fr : ℝ := (8 * C_w / √c₀) * √(2 * π / κ_min) +
        (4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min))
    let K_max : ℝ := ∑ m ∈ s, ((2 * π / L) * √((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))
    let E_max : ℝ := 16 * M₂ / (√c₀ * κ_min) +
        (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
          (3 * K_max * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min)) +
        (4 / c₀) * √(2 * π / κ_min) * (K_max ^ 2 / (c₀ * κ_min))
    let S_frob : ℝ := ∑ m ∈ s,
      ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2) + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2))
    let F_ten := multiModeTangentialSym2_3D s e₁ e₂ L a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂
    let M_val : ℝ :=
      ∑ m ∈ s,
        (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' 0) (γ₀' 0) *
          Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
         tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' 0) (γ₀' 0) *
          Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
        (√(2 * π / (lam * (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0)))) *
          Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' 0) +
              (m.2 : ℝ) * inner ℝ e₂ (γ₀' 0))) ^ 2 /
            (2 * (lam * (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0))))))
    (1 / 2) * M_val ^ 2 -
        4 * (s.card : ℝ) * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) * S_frob ≤
      conjugatedGrazingTensorXRay3D lam F_ten γ γ' τ ^ 2 := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  set C_w : ℝ := (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) + 16 / (r₀ * √c₀)
  set C_acc : ℝ := (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) / c₀
  set C_κ : ℝ := (2 / √c₀) * C_w + 2 * M₂ + R * C_acc
  set C_fr : ℝ := (8 * C_w / √c₀) * √(2 * π / κ_min) +
      (4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min))
  set K_max : ℝ := ∑ m ∈ s, ((2 * π / L) * √((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))
  set E_max : ℝ := 16 * M₂ / (√c₀ * κ_min) +
      (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
        (3 * K_max * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min)) +
      (4 / c₀) * √(2 * π / κ_min) * (K_max ^ 2 / (c₀ * κ_min))
  set S_frob : ℝ := ∑ m ∈ s,
    ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2) + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2))
  set F_ten := multiModeTangentialSym2_3D s e₁ e₂ L a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂
  set M_val : ℝ :=
    ∑ m ∈ s,
      (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' 0) (γ₀' 0) *
        Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
       tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' 0) (γ₀' 0) *
        Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
      (√(2 * π / (lam * (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0)))) *
        Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' 0) +
            (m.2 : ℝ) * inner ℝ e₂ (γ₀' 0))) ^ 2 /
          (2 * (lam * (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0))))))
  have hR_pos : 0 < R := hr₀.trans_le hr₀R
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hSfrob_nn : 0 ≤ S_frob := Finset.sum_nonneg fun m _ => by positivity
  have hlin := conjugatedGrazingTensorXRay3D_multiMode_eq s e₁ e₂ L lam τ
    a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ γ γ'
    (fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt)
    (fun t ht => (hgeo.hasDeriv_γ' t ht).continuousWithinAt) hgeo.hτ.le
  have hdiff_le : |conjugatedGrazingTensorXRay3D lam F_ten γ γ' τ - M_val| ≤
      ∑ m ∈ s, ((C_fr * L / √lam + E_max / lam) *
          √(a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2) +
        (C_fr * L / √lam + E_max / lam) *
          √(b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) := by
    rw [hlin]
    dsimp only [M_val]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    set ξ₁ : ℝ := (2 * π / L) * (m.1 : ℝ)
    set ξ₂ : ℝ := (2 * π / L) * (m.2 : ℝ)
    have hk_le : √(ξ₁ ^ 2 + ξ₂ ^ 2) ≤ K_max := by
      have hrew : √(ξ₁ ^ 2 + ξ₂ ^ 2) = (2 * π / L) * √((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) := by
        dsimp only [ξ₁, ξ₂]
        rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
      rw [hrew]
      exact Finset.single_le_sum
        (f := fun j : ℤ × ℤ => (2 * π / L) * √((j.1 : ℝ) ^ 2 + (j.2 : ℝ) ^ 2))
        (fun j _ => by positivity) hm
    have hph_x : ξ₁ * inner ℝ e₁ x + ξ₂ * inner ℝ e₂ x = (m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂ := by
      dsimp only [ξ₁, ξ₂]; rw [hpx1, hpx2]
      field_simp [hL_pos.ne', Real.pi_pos.ne']
    have hph_fun : ∀ z : EuclideanSpace ℝ (Fin 3),
        (2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ z + (m.2 : ℝ) * inner ℝ e₂ z) =
        ξ₁ * inner ℝ e₁ z + ξ₂ * inner ℝ e₂ z := fun z => by dsimp only [ξ₁, ξ₂]; ring
    set κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
    have hκ₀_pos : 0 < lam * κ₀ := by
      set v : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁c + Real.sin θ • e₂c
      have hv : ‖v‖ = 1 :=
        (orthonormal_frame_rotate_3D he₁c he₂c he12c (Real.cos_sq_add_sin_sq θ)).1
      have hgv_pos : 0 < g₀ x v v := hc₀.trans_le
        (by have h := hg₀_lo x hx v; rwa [hv, one_pow, mul_one] at h)
      have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
        rw [hγ0, hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        have hsq : √(g₀ x v v) ^ 2 = g₀ x v v := Real.sq_sqrt hgv_pos.le
        calc (1 / √(g₀ x v v)) * ((1 / √(g₀ x v v)) * g₀ x v v)
            = g₀ x v v / √(g₀ x v v) ^ 2 := by ring
          _ = g₀ x v v / g₀ x v v := by rw [hsq]
          _ = 1 := div_self hgv_pos.ne'
      obtain ⟨-, -, -, -, hφ''_bd, -⟩ := nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn
        hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
      have h0m : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
      exact mul_pos hlam_pos (hκ_min_pos.trans_le (hφ''_bd 0 h0m).1)
    have htail_both := truncated_vs_full_gaussian_trig_error hκ₀_pos hgeo.hτ
      (ξ₁ * inner ℝ e₁ x + ξ₂ * inner ℝ e₂ x)
      (ξ₁ * inner ℝ e₁ (γ' 0) + ξ₂ * inner ℝ e₂ (γ' 0))
    have he_cos := curved_cap_single_mode_freeze_err_3D (ξ₁ := ξ₁) (ξ₂ := ξ₂)
      (h₁₁ := a₁₁ m) (h₁₂ := a₁₂ m) (h₂₂ := a₂₂ m) Real.cos hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn hLDg_nn
      hτ_min hL_pos.le hlam_ge1 hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip
      hx hx₀ hx_dist he₁ he₂ he12 he₁c he₂c he12c he₁_dist he₂_dist hτ_ge hgeo hgeo₀ hγ0 hγ₀0 hγ'0
      hγ₀'0 Real.continuous_cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le htail_both.1
    have he_sin := curved_cap_single_mode_freeze_err_3D (ξ₁ := ξ₁) (ξ₂ := ξ₂)
      (h₁₁ := b₁₁ m) (h₁₂ := b₁₂ m) (h₂₂ := b₂₂ m) Real.sin hr₀ hc₀ hC₀ hMDg₀_nn hLg_nn hLDg_nn
      hτ_min hL_pos.le hlam_ge1 hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip
      hx hx₀ hx_dist he₁ he₂ he12 he₁c he₂c he12c he₁_dist he₂_dist hτ_ge hgeo hgeo₀ hγ0 hγ₀0 hγ'0
      hγ₀'0 Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le htail_both.2
    dsimp only at he_cos he_sin
    have hEm_le : 16 * M₂ / (√c₀ * κ_min) +
          (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
            (3 * √(ξ₁ ^ 2 + ξ₂ ^ 2) * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min)) +
          (4 / c₀) * √(2 * π / κ_min) * (√(ξ₁ ^ 2 + ξ₂ ^ 2) ^ 2 / (c₀ * κ_min)) ≤ E_max := by
      dsimp only [E_max]
      have h1 : (3 * √(ξ₁ ^ 2 + ξ₂ ^ 2) * M₂ / 2) / (κ_min * √κ_min) ≤
          (3 * K_max * M₂ / 2) / (κ_min * √κ_min) :=
        div_le_div_of_nonneg_right
          (by nlinarith only [hk_le, show 0 ≤ M₂ by positivity]) (by positivity)
      have h2 : √(ξ₁ ^ 2 + ξ₂ ^ 2) ^ 2 / (c₀ * κ_min) ≤ K_max ^ 2 / (c₀ * κ_min) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hk_le 2) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / c₀)
      have h4 := mul_le_mul_of_nonneg_left h2
        (by positivity : (0 : ℝ) ≤ (4 / c₀) * √(2 * π / κ_min))
      linarith only [h3, h4]
    have hEm_div : (16 * M₂ / (√c₀ * κ_min) +
          (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
            (3 * √(ξ₁ ^ 2 + ξ₂ ^ 2) * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min)) +
          (4 / c₀) * √(2 * π / κ_min) * (√(ξ₁ ^ 2 + ξ₂ ^ 2) ^ 2 / (c₀ * κ_min))) / lam ≤
        E_max / lam := div_le_div_of_nonneg_right hEm_le hlam_pos.le
    have he_cos' : |conjugatedGrazingTensorXRay3D lam
          (fun z => Real.cos ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ z +
              (m.2 : ℝ) * inner ℝ e₂ z)) •
            tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m)) γ γ' τ -
        tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ₀' 0) (γ₀' 0) *
          Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) *
          (√(2 * π / (lam * (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0)))) *
            Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' 0) +
                (m.2 : ℝ) * inner ℝ e₂ (γ₀' 0))) ^ 2 /
              (2 * (lam * (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0))))))| ≤
        (C_fr * L / √lam + E_max / lam) * √(a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2) := by
      simp_rw [hph_fun]
      rw [← hph_x, mul_assoc (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) _ _)]
      exact he_cos.trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl hEm_div) (Real.sqrt_nonneg _))
    have he_sin' : |conjugatedGrazingTensorXRay3D lam
          (fun z => Real.sin ((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ z +
              (m.2 : ℝ) * inner ℝ e₂ z)) •
            tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m)) γ γ' τ -
        tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ₀' 0) (γ₀' 0) *
          Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) *
          (√(2 * π / (lam * (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0)))) *
            Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ₀' 0) +
                (m.2 : ℝ) * inner ℝ e₂ (γ₀' 0))) ^ 2 /
              (2 * (lam * (‖γ₀' 0‖ ^ 2 + inner ℝ (γ₀ 0) (γ₀'' 0))))))| ≤
        (C_fr * L / √lam + E_max / lam) * √(b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2) := by
      simp_rw [hph_fun]
      rw [← hph_x, mul_assoc (tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) _ _)]
      exact he_sin.trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl hEm_div) (Real.sqrt_nonneg _))
    have hsub_add : ∀ A₁ A₂ B₁ B₂ G : ℝ,
        (A₁ + A₂) - (B₁ + B₂) * G = (A₁ - B₁ * G) + (A₂ - B₂ * G) := fun _ _ _ _ _ => by ring
    rw [hsub_add]
    exact (abs_add_le _ _).trans (add_le_add he_cos' he_sin')
  have hdiff_sq : (conjugatedGrazingTensorXRay3D lam F_ten γ γ' τ - M_val) ^ 2 ≤
      4 * (s.card : ℝ) * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) * S_frob := by
    rw [← sq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    have hcs := sq_sum_add_le_two_card_mul_sum_sq s
      (fun m => (C_fr * L / √lam + E_max / lam) * √(a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2))
      (fun m => (C_fr * L / √lam + E_max / lam) * √(b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2))
    have hsum_eq : (∑ m ∈ s,
          (((C_fr * L / √lam + E_max / lam) * √(a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2)) ^ 2 +
           ((C_fr * L / √lam + E_max / lam) * √(b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) ^ 2)) =
        (C_fr * L / √lam + E_max / lam) ^ 2 * S_frob := by
      dsimp only [S_frob]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hadd_sq : (C_fr * L / √lam + E_max / lam) ^ 2 ≤
        2 * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) := by
      have hsq_rt : (C_fr * L / √lam) ^ 2 = (C_fr * L) ^ 2 / lam := by
        rw [div_pow, Real.sq_sqrt hlam_pos.le]
      have hsq_l : (E_max / lam) ^ 2 = E_max ^ 2 / lam ^ 2 := div_pow _ _ 2
      nlinarith only [sq_nonneg (C_fr * L / √lam - E_max / lam), hsq_rt, hsq_l]
    have h2 := h1.trans hcs
    rw [hsum_eq] at h2
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hadd_sq hSfrob_nn) (by positivity : (0 : ℝ) ≤ 2 * (s.card : ℝ))
    linarith only [h2, h3,
      show 2 * (s.card : ℝ) * (2 * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) * S_frob) =
        4 * (s.card : ℝ) * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) * S_frob by ring]
  have hq := half_sq_sub_err_sq_le (conjugatedGrazingTensorXRay3D lam F_ten γ γ' τ) M_val
  linarith only [hq, hdiff_sq]

/-- **True Curved-Metric Multi-Mode 3-Component Symmetric-2-Tensor Normal-Operator Quantization
& Zero-Kernel Coercivity on Any Finite Mode Set (Constants Depend on `s`; No Assumed Remainder):**
for each finite mode set `s`, with `L₀ = L₀(s)` and `λ₀ = λ₀(s, L)` independent of the amplitudes,
along a given family of grazing geodesics (hypothesis on `γ`):
for ANY strictly radial-foliation convex non-radial Lipschitz-`C¹` 3D SPD metric `(g₀, Dg₀)` and
ANY finite half-lattice mode set `s : Finset (ℤ × ℤ)` (`∀ m ∈ s, ∀ n ∈ s, m + n ≠ (0, 0)`), there
exist an explicit cap width `L₀ > 0` and for every `0 < L ≤ L₀` an explicit Carleman threshold
`λ₀ > 0` (BOTH completely independent of ALL `6 |s|` tensor amplitudes!) such that for EVERY
`lam ≥ λ₀`, the **TRUE CURVED-METRIC MULTI-MODE 2-TENSOR NORMAL OPERATOR** integrated over the
curved cap `(y₁, y₂, θ) ∈ [0, 2π]³` satisfies the strictly positive weighted `H^{-5/2}` coercive
lower bound:
`(π³ / (100000 e C₀² λ K_hi)) * ∑ m ∈ s, (‖H_c m‖_F² + ‖H_s m‖_F²) / (1 + |ξ_m|²/(λ c₀ κ_min))^(5/2)
  ≤ ∫ θ, ∫ y₁, ∫ y₂, (I_λ^{(2)}(F; γ_{y₁, y₂, θ}, γ'_{y₁, y₂, θ}, τ_{y₁, y₂, θ}))²`
and hence vanishing of the curved multi-mode normal operator forces **EVERY mode amplitude to
vanish identically**:
`∀ m ∈ s, a₁₁ m = 0 ∧ a₁₂ m = 0 ∧ a₂₂ m = 0 ∧ b₁₁ m = 0 ∧ b₁₂ m = 0 ∧ b₂₂ m = 0`! -/
theorem curved_cap_multimode_sym2_normal_op_quantization_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ_min : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (s : Finset (ℤ × ℤ)) (hs : ∀ m ∈ s, ∀ n ∈ s, m + n ≠ (0, 0))
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hτ_min : 0 < τ_min)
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
    (hg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ x a b - g₀ y a b| ≤ L_g * ‖x - y‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ x a b w - Dg₀ y a b w| ≤ L_Dg * ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
    ∃ L₀ > 0, ∀ (L : ℝ), 0 < L → L ≤ L₀ →
      ∃ lam₀ > 0, ∀ (lam : ℝ) (a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ : ℤ × ℤ → ℝ)
        (x₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3))
        (x_cap e₁_cap e₂_cap : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
        (τ : ℝ → ℝ → ℝ → ℝ) (γ γ' γ'' : ℝ → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
        lam₀ ≤ lam →
        x₀ ∈ outerShell3D r₀ R → ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
        x_cap 0 0 = x₀ → e₁_cap 0 0 = e₁ → e₂_cap 0 0 = e₂ →
        (∀ y₁ ∈ Icc (0 : ℝ) (2 * π), ∀ y₂ ∈ Icc (0 : ℝ) (2 * π),
          x_cap y₁ y₂ ∈ outerShell3D r₀ R ∧
          ‖x_cap y₁ y₂ - x₀‖ ≤ 2 * L ∧
          inner ℝ e₁ (x_cap y₁ y₂) = (L / (2 * π)) * y₁ ∧
          inner ℝ e₂ (x_cap y₁ y₂) = (L / (2 * π)) * y₂ ∧
          ‖e₁_cap y₁ y₂‖ = 1 ∧ ‖e₂_cap y₁ y₂‖ = 1 ∧
          inner ℝ (e₁_cap y₁ y₂) (e₂_cap y₁ y₂) = 0 ∧
          ‖e₁_cap y₁ y₂ - e₁‖ ≤ (8 / r₀) * L ∧ ‖e₂_cap y₁ y₂ - e₂‖ ≤ (8 / r₀) * L) →
        (∀ y₁ ∈ Icc (0 : ℝ) (2 * π), ∀ y₂ ∈ Icc (0 : ℝ) (2 * π), ∀ θ ∈ Icc (0 : ℝ) (2 * π),
          τ_min ≤ τ y₁ y₂ θ ∧
          IsNonRadialGrazingGeodesic3D g₀ Dg₀ (γ y₁ y₂ θ) (γ' y₁ y₂ θ) (γ'' y₁ y₂ θ)
            r₀ R (τ y₁ y₂ θ) ∧
          γ y₁ y₂ θ 0 = x_cap y₁ y₂ ∧
          let v : EuclideanSpace ℝ (Fin 3) :=
            Real.cos θ • e₁_cap y₁ y₂ + Real.sin θ • e₂_cap y₁ y₂
          γ' y₁ y₂ θ 0 = (1 / √(g₀ (x_cap y₁ y₂) v v)) • v) →
        let F_ten := multiModeTangentialSym2_3D s e₁ e₂ L a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂
        let I_sq : ℝ → ℝ → ℝ → ℝ := fun θ y₁ y₂ =>
          conjugatedGrazingTensorXRay3D lam F_ten (γ y₁ y₂ θ) (γ' y₁ y₂ θ) (τ y₁ y₂ θ) ^ 2
        let M_fr : ℝ → ℝ → ℝ → ℝ := fun θ y₁ y₂ =>
          ∑ m ∈ s,
            (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ' 0 0 θ 0) (γ' 0 0 θ 0) *
              Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
             tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ' 0 0 θ 0) (γ' 0 0 θ 0) *
              Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
            (√(2 * π / (lam * (‖γ' 0 0 θ 0‖ ^ 2 + inner ℝ (γ 0 0 θ 0) (γ'' 0 0 θ 0)))) *
              Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ' 0 0 θ 0) +
                  (m.2 : ℝ) * inner ℝ e₂ (γ' 0 0 θ 0))) ^ 2 /
                (2 * (lam * (‖γ' 0 0 θ 0‖ ^ 2 + inner ℝ (γ 0 0 θ 0) (γ'' 0 0 θ 0))))))
        (∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ y₁ ∈ Icc (0 : ℝ) (2 * π),
          IntervalIntegrable (fun y₂ => I_sq θ y₁ y₂) volume 0 (2 * π)) →
        (∀ θ ∈ Icc (0 : ℝ) (2 * π),
          IntervalIntegrable (fun y₁ => ∫ y₂ in (0 : ℝ)..(2 * π), I_sq θ y₁ y₂)
            volume 0 (2 * π)) →
        IntervalIntegrable (fun θ => ∫ y₁ in (0 : ℝ)..(2 * π),
          ∫ y₂ in (0 : ℝ)..(2 * π), I_sq θ y₁ y₂) volume 0 (2 * π) →
        IntervalIntegrable (fun θ => ∫ y₁ in (0 : ℝ)..(2 * π),
          ∫ y₂ in (0 : ℝ)..(2 * π), M_fr θ y₁ y₂ ^ 2) volume 0 (2 * π) →
        let N : ℝ := ∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π),
          ∫ y₂ in (0 : ℝ)..(2 * π), I_sq θ y₁ y₂
        let ξsq : ℤ × ℤ → ℝ := fun m => (2 * π / L) ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)
        ((π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) *
            ∑ m ∈ s,
              ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 +
                (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
                (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ)) ≤ N) ∧
        (N ≤ 0 → ∀ m ∈ s,
          a₁₁ m = 0 ∧ a₁₂ m = 0 ∧ a₂₂ m = 0 ∧ b₁₁ m = 0 ∧ b₁₂ m = 0 ∧ b₂₂ m = 0) := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  set C_w : ℝ := (2 * L_g + 32 * C₀ / r₀) / (2 * c₀ * √c₀) + 16 / (r₀ * √c₀)
  set C_acc : ℝ := (2 * L_g * M₂ + 3 * L_Dg / c₀ + 6 * M_Dg₀ * C_w / √c₀) / c₀
  set C_κ : ℝ := (2 / √c₀) * C_w + 2 * M₂ + R * C_acc
  set C_fr : ℝ := (8 * C_w / √c₀) * √(2 * π / κ_min) +
      (4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min))
  have hR_pos : 0 < R := hr₀.trans_le hr₀R
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hK_hi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  have hCw_pos : 0 < C_w := by positivity
  have hCacc_nn : 0 ≤ C_acc := by positivity
  have hCκ_nn : 0 ≤ C_κ := by positivity
  have hCfr_pos : 0 < C_fr := by
    have h1 : 0 < (8 * C_w / √c₀) * √(2 * π / κ_min) := by positivity
    have h2 : 0 ≤ (4 / c₀) * (√(2 * π) * C_κ / (2 * κ_min * √κ_min)) := by positivity
    linarith only [h1, h2]
  -- Explicit cap width `L₀ > 0` killing the `O(L² / lam)` cap-freezing error!
  set L₀ : ℝ := 1 / √(64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * ((s.card : ℝ) + 1) * C_fr ^ 2)
  have hL₀_pos : 0 < L₀ := by positivity
  refine ⟨L₀, hL₀_pos, fun L hL_pos hL_le => ?_⟩
  set K_max : ℝ := ∑ m ∈ s, ((2 * π / L) * √((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))
  have hKmax_nn : 0 ≤ K_max := Finset.sum_nonneg fun m _ => by positivity
  set E_max : ℝ := 16 * M₂ / (√c₀ * κ_min) +
      (4 / c₀) * (4 * (C₃ / 6) / κ_min ^ 2 +
        (3 * K_max * M₂ / 2) / (κ_min * √κ_min) + 2 / (κ_min * τ_min)) +
      (4 / c₀) * √(2 * π / κ_min) * (K_max ^ 2 / (c₀ * κ_min))
  have hEmax_nn : 0 ≤ E_max := by positivity
  set lam₀ : ℝ := max 1 (max (K_max ^ 2 / (c₀ * κ_min))
      (64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * ((s.card : ℝ) + 1) * E_max ^ 2))
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨lam₀, hlam₀_pos, fun lam a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ x₀ e₁ e₂ x_cap e₁_cap e₂_cap τ γ γ' γ''
    hlam_ge hx₀ he₁ he₂ he12 hx_cap0 he1_cap0 he2_cap0 hcap hfam hint_y2 hint_y1 hint_th
    hint_M => ?_⟩
  have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam_ge
  have hlam_ge1 : 1 ≤ lam := (le_max_left _ _).trans hlam_ge
  have hlam_freq : K_max ^ 2 / (c₀ * κ_min) ≤ lam :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlam_ge)
  have hlam_err : 64000000 * Real.exp 1 * C₀ ^ 2 * K_hi * ((s.card : ℝ) + 1) * E_max ^ 2 ≤ lam :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlam_ge)
  set F_ten := multiModeTangentialSym2_3D s e₁ e₂ L a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂
  set S_frob : ℝ := ∑ m ∈ s,
    ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2) + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2))
  have hSfrob_nn : 0 ≤ S_frob := Finset.sum_nonneg fun m _ => by positivity
  set ξsq : ℤ × ℤ → ℝ := fun m => (2 * π / L) ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)
  set Err_const : ℝ :=
    4 * (s.card : ℝ) * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) * S_frob
  let M_fr : ℝ → ℝ → ℝ → ℝ := fun θ y₁ y₂ =>
    ∑ m ∈ s,
      (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ' 0 0 θ 0) (γ' 0 0 θ 0) *
        Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
       tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ' 0 0 θ 0) (γ' 0 0 θ 0) *
        Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
      (√(2 * π / (lam * (‖γ' 0 0 θ 0‖ ^ 2 + inner ℝ (γ 0 0 θ 0) (γ'' 0 0 θ 0)))) *
        Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ' 0 0 θ 0) +
            (m.2 : ℝ) * inner ℝ e₂ (γ' 0 0 θ 0))) ^ 2 /
          (2 * (lam * (‖γ' 0 0 θ 0‖ ^ 2 + inner ℝ (γ 0 0 θ 0) (γ'' 0 0 θ 0))))))
  -- Pointwise lower bound `(1/2) M_fr² - Err_const ≤ I_λ(F_ten)²` via extracted helper!
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ y₁ ∈ Icc (0 : ℝ) (2 * π), ∀ y₂ ∈ Icc (0 : ℝ) (2 * π),
      (1 / 2) * M_fr θ y₁ y₂ ^ 2 - Err_const ≤
        conjugatedGrazingTensorXRay3D lam F_ten (γ y₁ y₂ θ) (γ' y₁ y₂ θ) (τ y₁ y₂ θ) ^ 2 := by
    intro θ hθ y₁ hy₁ y₂ hy₂
    have h0_mem2pi : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * π) := ⟨le_rfl, by positivity⟩
    obtain ⟨hx_sh, hx_d, hpx1, hpx2, he1c, he2c, he12c, he1d, he2d⟩ := hcap y₁ hy₁ y₂ hy₂
    obtain ⟨hτ_ge, hgeo, hγ0, hγ'0⟩ := hfam y₁ hy₁ y₂ hy₂ θ hθ
    obtain ⟨-, hgeo₀, hγ₀0, hγ₀'0⟩ := hfam 0 h0_mem2pi 0 h0_mem2pi θ hθ
    rw [hx_cap0] at hγ₀0 hγ₀'0
    rw [he1_cap0, he2_cap0] at hγ₀'0
    exact curved_cap_multimode_pointwise_lower_3D s a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ hr₀ hr₀R hc₀ hC₀
      hMDg₀_nn hLg_nn hLDg_nn hτ_min hL_pos hlam_ge1 hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi
      hDg₀_bd hg₀_lip hDg₀_lip hx_sh hx₀ hx_d hpx1 hpx2 he₁ he₂ he12 he1c he2c he12c he1d he2d
      hτ_ge hgeo hgeo₀ hγ0 hγ₀0 hγ'0 hγ₀'0
  -- Triple-integrate `hpt` over `(y₂, y₁, θ) ∈ [0, 2π]³`!
  have hM_c2 : ∀ θ y₁ : ℝ, Continuous (fun y₂ : ℝ => M_fr θ y₁ y₂ ^ 2) := fun θ y₁ => by
    refine (continuous_finset_sum_aux s fun m _ => ?_).pow 2
    exact ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.add (continuous_const.mul continuous_id))))).mul continuous_const
  have hM_c1 : ∀ θ : ℝ, Continuous (fun y₁ : ℝ =>
      ∫ y₂ in (0 : ℝ)..(2 * π), M_fr θ y₁ y₂ ^ 2) := fun θ => by
    have hprod_c : Continuous (fun p : ℝ × ℝ => M_fr θ p.1 p.2 ^ 2) := by
      refine (continuous_finset_sum_aux s fun m _ => ?_).pow 2
      exact ((continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).add
        (continuous_const.mul (Real.continuous_sin.comp
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))).mul
        continuous_const
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y₁ y₂ => M_fr θ y₁ y₂ ^ 2) hprod_c 0 (2 * π)
  have hint_triple : (1 / 2) * (∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π),
        ∫ y₂ in (0 : ℝ)..(2 * π), M_fr θ y₁ y₂ ^ 2) - 8 * π ^ 3 * Err_const ≤
      ∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
        conjugatedGrazingTensorXRay3D lam F_ten (γ y₁ y₂ θ) (γ' y₁ y₂ θ) (τ y₁ y₂ θ) ^ 2 :=
    triple_integral_half_sub_const_le hM_c2 hM_c1 hint_M hint_y2 hint_y1 hint_th hpt
  -- Lower bound the center-frozen main term via `frozen_multimode_normal_op_lower_3D`!
  have hfam₀ : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      IsNonRadialGrazingGeodesic3D g₀ Dg₀ (γ 0 0 θ) (γ' 0 0 θ) (γ'' 0 0 θ) r₀ R (τ 0 0 θ) ∧
      γ 0 0 θ 0 = x₀ ∧
      let v₀ : EuclideanSpace ℝ (Fin 3) := Real.cos θ • e₁ + Real.sin θ • e₂
      γ' 0 0 θ 0 = (1 / √(g₀ x₀ v₀ v₀)) • v₀ := by
    intro θ hθ
    have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * π) := ⟨le_rfl, by positivity⟩
    obtain ⟨-, hgeo₀, hγ₀0, hγ₀'0⟩ := hfam 0 h0m 0 h0m θ hθ
    rw [hx_cap0] at hγ₀0 hγ₀'0
    rw [he1_cap0, he2_cap0] at hγ₀'0
    exact ⟨hgeo₀, hγ₀0, hγ₀'0⟩
  have hmain := frozen_multimode_normal_op_lower_3D s hs a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ hr₀ hr₀R hc₀ hC₀
    hMDg₀_nn hL_pos hlam_pos hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hx₀ he₁ he₂ he12
    hfam₀ hint_M
  have hden_pos : ∀ j : ℤ × ℤ, (0 : ℝ) < (1 + ξsq j / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) :=
    fun j => Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_pos hlam_pos (mul_pos hc₀ hκ_min_pos)).le)) _
  -- Show `8 * π³ * Err_const ≤ (π³ / (100000 e C₀² lam K_hi)) * ∑ m ∈ s, F_m² / (1 + ...)^(5/2)`!
  have hweight_lb : S_frob / 8 ≤ ∑ m ∈ s,
      ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
        (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ)) := by
    dsimp only [S_frob]; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    have hξ_le : ξsq m ≤ K_max ^ 2 := by
      have h1 : (2 * π / L) * √((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) ≤ K_max :=
        Finset.single_le_sum
          (f := fun j : ℤ × ℤ => (2 * π / L) * √((j.1 : ℝ) ^ 2 + (j.2 : ℝ) ^ 2))
          (fun j _ => by positivity) hm
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      exact h2
    have ha_le1 : ξsq m / (lam * (c₀ * κ_min)) ≤ 1 := by
      rw [div_le_one (mul_pos hlam_pos (mul_pos hc₀ hκ_min_pos))]
      have h1 := mul_le_mul_of_nonneg_right hlam_freq (mul_pos hc₀ hκ_min_pos).le
      rw [div_mul_cancel₀ _ (mul_pos hc₀ hκ_min_pos).ne'] at h1
      exact hξ_le.trans h1
    have hrp_le8 : (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) ≤ 8 := by
      have hbase_nn : (0 : ℝ) ≤ 1 + ξsq m / (lam * (c₀ * κ_min)) :=
        add_nonneg zero_le_one (div_nonneg
          (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_pos hlam_pos (mul_pos hc₀ hκ_min_pos)).le)
      have h1 : (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow hbase_nn (by linarith only [ha_le1]) (by norm_num)
      have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      linarith only [h1, h2, h3]
    exact div_le_div_of_nonneg_left (by positivity) (hden_pos m) hrp_le8
  have herr_small : 8 * π ^ 3 * Err_const ≤
      (π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) *
        ∑ m ∈ s,
          ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
            (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ)) := by
    have hsum_parts : 32 * (s.card : ℝ) * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2) ≤
        (1 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) / 8 :=
      multimode_err_absorb_aux hC₀ hK_hi_pos hCfr_pos hEmax_nn hL_pos hlam_pos
        (Nat.cast_nonneg s.card) hL_le hlam_err
    have hmul_S := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_parts (pow_nonneg Real.pi_pos.le 3)) hSfrob_nn
    have hcoef_nn : (0 : ℝ) ≤ π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi) :=
      div_nonneg (pow_nonneg Real.pi_pos.le 3)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le)
          (sq_nonneg C₀)) hlam_pos.le) hK_hi_pos.le)
    have hmul_W := mul_le_mul_of_nonneg_left hweight_lb hcoef_nn
    have hrew_l : 8 * π ^ 3 * Err_const =
        π ^ 3 * (32 * (s.card : ℝ) * ((C_fr * L) ^ 2 / lam + E_max ^ 2 / lam ^ 2)) * S_frob := by
      dsimp only [Err_const]; ring
    have hrew_r : π ^ 3 * ((1 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) / 8) * S_frob =
        (π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) * (S_frob / 8) := by ring
    linarith only [hmul_S, hmul_W, hrew_l, hrew_r]
  have hmain4 : 4 * (π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) *
        ∑ m ∈ s,
          ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
            (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ)) ≤
      ∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
        M_fr θ y₁ y₂ ^ 2 := by
    rw [← mul_div_assoc]
    exact hmain
  have hcoer_final : (π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi)) *
        ∑ m ∈ s,
          ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 + (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
            (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ)) ≤
      ∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π), ∫ y₂ in (0 : ℝ)..(2 * π),
        conjugatedGrazingTensorXRay3D lam F_ten (γ y₁ y₂ θ) (γ' y₁ y₂ θ) (τ y₁ y₂ θ) ^ 2 :=
    half_main_sub_err_le hmain4 herr_small hint_triple
  refine ⟨hcoer_final, fun hnp m hm => ?_⟩
  have hpos_c : 0 < π ^ 3 / (100000 * Real.exp 1 * C₀ ^ 2 * lam * K_hi) :=
    div_pos (pow_pos Real.pi_pos 3)
      (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 1))
        (sq_pos_of_pos hC₀)) hlam_pos) hK_hi_pos)
  have hsum_le0 : ∑ j ∈ s,
      ((a₁₁ j ^ 2 + 2 * a₁₂ j ^ 2 + a₂₂ j ^ 2 + (b₁₁ j ^ 2 + 2 * b₁₂ j ^ 2 + b₂₂ j ^ 2)) /
        (1 + ξsq j / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ)) ≤ 0 :=
    nonpos_of_mul_nonpos_right (hcoer_final.trans hnp) hpos_c
  have hm_le0 : (a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 +
        (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
      (1 + ξsq m / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ) ≤ 0 :=
    (Finset.single_le_sum
      (f := fun j => (a₁₁ j ^ 2 + 2 * a₁₂ j ^ 2 + a₂₂ j ^ 2 +
          (b₁₁ j ^ 2 + 2 * b₁₂ j ^ 2 + b₂₂ j ^ 2)) /
        (1 + ξsq j / (lam * (c₀ * κ_min))) ^ (5 / 2 : ℝ))
      (fun j _ => div_nonneg (by positivity) (hden_pos j).le) hm).trans hsum_le0
  have hnum_le0 : a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 +
      (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2) ≤ 0 :=
    ((div_nonpos_iff.1 hm_le0).resolve_left (fun h => not_le.2 (hden_pos m) h.2)).1
  have h1 : a₁₁ m ^ 2 = 0 := by
    linarith only [hnum_le0, sq_nonneg (a₁₁ m), sq_nonneg (a₁₂ m), sq_nonneg (a₂₂ m),
      sq_nonneg (b₁₁ m), sq_nonneg (b₁₂ m), sq_nonneg (b₂₂ m)]
  have h2 : a₁₂ m ^ 2 = 0 := by
    linarith only [hnum_le0, sq_nonneg (a₁₁ m), sq_nonneg (a₁₂ m), sq_nonneg (a₂₂ m),
      sq_nonneg (b₁₁ m), sq_nonneg (b₁₂ m), sq_nonneg (b₂₂ m)]
  have h3 : a₂₂ m ^ 2 = 0 := by
    linarith only [hnum_le0, sq_nonneg (a₁₁ m), sq_nonneg (a₁₂ m), sq_nonneg (a₂₂ m),
      sq_nonneg (b₁₁ m), sq_nonneg (b₁₂ m), sq_nonneg (b₂₂ m)]
  have h4 : b₁₁ m ^ 2 = 0 := by
    linarith only [hnum_le0, sq_nonneg (a₁₁ m), sq_nonneg (a₁₂ m), sq_nonneg (a₂₂ m),
      sq_nonneg (b₁₁ m), sq_nonneg (b₁₂ m), sq_nonneg (b₂₂ m)]
  have h5 : b₁₂ m ^ 2 = 0 := by
    linarith only [hnum_le0, sq_nonneg (a₁₁ m), sq_nonneg (a₁₂ m), sq_nonneg (a₂₂ m),
      sq_nonneg (b₁₁ m), sq_nonneg (b₁₂ m), sq_nonneg (b₂₂ m)]
  have h6 : b₂₂ m ^ 2 = 0 := by
    linarith only [hnum_le0, sq_nonneg (a₁₁ m), sq_nonneg (a₁₂ m), sq_nonneg (a₂₂ m),
      sq_nonneg (b₁₁ m), sq_nonneg (b₁₂ m), sq_nonneg (b₂₂ m)]
  exact ⟨sq_eq_zero_iff.1 h1, sq_eq_zero_iff.1 h2, sq_eq_zero_iff.1 h3,
    sq_eq_zero_iff.1 h4, sq_eq_zero_iff.1 h5, sq_eq_zero_iff.1 h6⟩

/-! ## Section 4: Concrete Non-Radial Multi-Mode Curved Spherical-Cap Witness -/

/-- **Concrete Non-Radial Off-Diagonal Curved 3D Multi-Mode Quantization Witness:**
instantiates `curved_cap_multimode_sym2_normal_op_quantization_3D` directly on
`g₀ = nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1` together with
the **EXPLICIT** curved spherical cap `sphericalCapPoint3D` and Gram–Schmidt orthonormal tangent
frame `(sphericalCapFrameE1_3D, sphericalCapFrameE2_3D)` on ANY sphere `S_r` (`r ∈ [1/2, 1]`)
and ANY finite half-lattice mode set `s : Finset (ℤ × ℤ)` (any finite mode set; constants
depend on `s`). -/
theorem nonRadialAnisoCurvedMetric3D_multimode_quantization_witness_3D
    {ε : ℝ} (hε : |ε| ≤ 1 / 10)
    (s : Finset (ℤ × ℤ)) (hs : ∀ m ∈ s, ∀ n ∈ s, m + n ≠ (0, 0)) :
    let g₀ := nonRadialAnisoCurvedMetric3D ε
    let Dg₀ := nonRadialAnisoCurvedMetric3DDeriv ε
    ∃ L₀ > 0, ∀ (L : ℝ), 0 < L → L ≤ min L₀ (1 / 8) →
      ∃ lam₀ > 0, ∀ (lam r : ℝ) (a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ : ℤ × ℤ → ℝ)
        (e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3))
        (τ : ℝ → ℝ → ℝ → ℝ) (γ γ' γ'' : ℝ → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
        lam₀ ≤ lam →
        (1 / 2 : ℝ) ≤ r → r ≤ 1 →
        ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖e₃‖ = 1 →
        inner ℝ e₁ e₂ = 0 → inner ℝ e₁ e₃ = 0 → inner ℝ e₂ e₃ = 0 →
        let x_cap := sphericalCapPoint3D e₁ e₂ e₃ r L
        let e₁_cap := sphericalCapFrameE1_3D e₁ e₂ e₃ r L
        let e₂_cap := sphericalCapFrameE2_3D e₁ e₂ e₃ r L
        (∀ y₁ ∈ Icc (0 : ℝ) (2 * π), ∀ y₂ ∈ Icc (0 : ℝ) (2 * π), ∀ θ ∈ Icc (0 : ℝ) (2 * π),
          (1 / 4 : ℝ) ≤ τ y₁ y₂ θ ∧
          IsNonRadialGrazingGeodesic3D g₀ Dg₀ (γ y₁ y₂ θ) (γ' y₁ y₂ θ) (γ'' y₁ y₂ θ)
            (1 / 2) 1 (τ y₁ y₂ θ) ∧
          γ y₁ y₂ θ 0 = x_cap y₁ y₂ ∧
          let v : EuclideanSpace ℝ (Fin 3) :=
            Real.cos θ • e₁_cap y₁ y₂ + Real.sin θ • e₂_cap y₁ y₂
          γ' y₁ y₂ θ 0 = (1 / √(g₀ (x_cap y₁ y₂) v v)) • v) →
        let F_ten := multiModeTangentialSym2_3D s e₁ e₂ L a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂
        let I_sq : ℝ → ℝ → ℝ → ℝ := fun θ y₁ y₂ =>
          conjugatedGrazingTensorXRay3D lam F_ten (γ y₁ y₂ θ) (γ' y₁ y₂ θ) (τ y₁ y₂ θ) ^ 2
        let M_fr : ℝ → ℝ → ℝ → ℝ := fun θ y₁ y₂ =>
          ∑ m ∈ s,
            (tangentialSym2Mode3D e₁ e₂ (a₁₁ m) (a₁₂ m) (a₂₂ m) (γ' 0 0 θ 0) (γ' 0 0 θ 0) *
              Real.cos ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂) +
             tangentialSym2Mode3D e₁ e₂ (b₁₁ m) (b₁₂ m) (b₂₂ m) (γ' 0 0 θ 0) (γ' 0 0 θ 0) *
              Real.sin ((m.1 : ℝ) * y₁ + (m.2 : ℝ) * y₂)) *
            (√(2 * π / (lam * (‖γ' 0 0 θ 0‖ ^ 2 + inner ℝ (γ 0 0 θ 0) (γ'' 0 0 θ 0)))) *
              Real.exp (-((2 * π / L) * ((m.1 : ℝ) * inner ℝ e₁ (γ' 0 0 θ 0) +
                  (m.2 : ℝ) * inner ℝ e₂ (γ' 0 0 θ 0))) ^ 2 /
                (2 * (lam * (‖γ' 0 0 θ 0‖ ^ 2 + inner ℝ (γ 0 0 θ 0) (γ'' 0 0 θ 0))))))
        (∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ y₁ ∈ Icc (0 : ℝ) (2 * π),
          IntervalIntegrable (fun y₂ => I_sq θ y₁ y₂) volume 0 (2 * π)) →
        (∀ θ ∈ Icc (0 : ℝ) (2 * π),
          IntervalIntegrable (fun y₁ => ∫ y₂ in (0 : ℝ)..(2 * π), I_sq θ y₁ y₂)
            volume 0 (2 * π)) →
        IntervalIntegrable (fun θ => ∫ y₁ in (0 : ℝ)..(2 * π),
          ∫ y₂ in (0 : ℝ)..(2 * π), I_sq θ y₁ y₂) volume 0 (2 * π) →
        IntervalIntegrable (fun θ => ∫ y₁ in (0 : ℝ)..(2 * π),
          ∫ y₂ in (0 : ℝ)..(2 * π), M_fr θ y₁ y₂ ^ 2) volume 0 (2 * π) →
        let N : ℝ := ∫ θ in (0 : ℝ)..(2 * π), ∫ y₁ in (0 : ℝ)..(2 * π),
          ∫ y₂ in (0 : ℝ)..(2 * π), I_sq θ y₁ y₂
        let ξsq : ℤ × ℤ → ℝ := fun m => (2 * π / L) ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)
        ((π ^ 3 / (1400000 * Real.exp 1 * lam)) *
            ∑ m ∈ s,
              ((a₁₁ m ^ 2 + 2 * a₁₂ m ^ 2 + a₂₂ m ^ 2 +
                (b₁₁ m ^ 2 + 2 * b₁₂ m ^ 2 + b₂₂ m ^ 2)) /
                (1 + 16 * ξsq m / lam) ^ (5 / 2 : ℝ)) ≤ N) ∧
        (N ≤ 0 → ∀ m ∈ s,
          a₁₁ m = 0 ∧ a₁₂ m = 0 ∧ a₂₂ m = 0 ∧ b₁₁ m = 0 ∧ b₁₂ m = 0 ∧ b₂₂ m = 0) := by
  dsimp only
  obtain ⟨hs0, hc0, hd0, hlo0, hhi0, hDg0, hconv0, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε
  obtain ⟨hLg0, hLDg0⟩ := nonRadialAnisoCurvedMetric3D_lipschitz_bounds_3D hε
  obtain ⟨L₀, hL₀_pos, hmain⟩ := curved_cap_multimode_sym2_normal_op_quantization_3D
    (r₀ := 1 / 2) (R := 1) (c₀ := 1 / 2) (C₀ := 2) (M_Dg₀ := 1 / 4)
    (L_g := 1 / 4) (L_Dg := 1 / 20) (τ_min := 1 / 4) s hs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hconv0 hs0 hc0 hd0 hlo0 hhi0 hDg0 hLg0 hLDg0
  refine ⟨L₀, hL₀_pos, fun L hL_pos hL_le => ?_⟩
  obtain ⟨lam₀, hlam₀_pos, hlam_main⟩ := hmain L hL_pos (hL_le.trans (min_le_left _ _))
  refine ⟨lam₀, hlam₀_pos, fun lam r a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ e₁ e₂ e₃ τ γ γ' γ''
    hlam hr_lo hr_hi he₁ he₂ he₃ he12 he13 he23 hfam hint_y2 hint_y1 hint_th hint_M => ?_⟩
  have hL_r4 : L ≤ r / 4 := (hL_le.trans (min_le_right _ _)).trans (by linarith only [hr_lo])
  obtain ⟨⟨hx0, he10, he20⟩, hcap_all⟩ := sphericalCapFrame3D_properties (r₀ := 1 / 2) (R := 1)
    (by norm_num) hr_lo hr_hi hL_pos hL_r4 he₁ he₂ he₃ he12 he13 he23
  have hx₀_sh : r • e₃ ∈ outerShell3D (1 / 2) 1 := by
    have hr_pos : 0 < r := by linarith only [hr_lo]
    have hnorm : ‖r • e₃‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, he₃, mul_one]
    exact ⟨by linarith only [hnorm, hr_lo], by linarith only [hnorm, hr_hi]⟩
  have hcap : ∀ y₁ ∈ Icc (0 : ℝ) (2 * π), ∀ y₂ ∈ Icc (0 : ℝ) (2 * π),
      sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂ ∈ outerShell3D (1 / 2) 1 ∧
      ‖sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂ - r • e₃‖ ≤ 2 * L ∧
      inner ℝ e₁ (sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂) = (L / (2 * π)) * y₁ ∧
      inner ℝ e₂ (sphericalCapPoint3D e₁ e₂ e₃ r L y₁ y₂) = (L / (2 * π)) * y₂ ∧
      ‖sphericalCapFrameE1_3D e₁ e₂ e₃ r L y₁ y₂‖ = 1 ∧
      ‖sphericalCapFrameE2_3D e₁ e₂ e₃ r L y₁ y₂‖ = 1 ∧
      inner ℝ (sphericalCapFrameE1_3D e₁ e₂ e₃ r L y₁ y₂)
        (sphericalCapFrameE2_3D e₁ e₂ e₃ r L y₁ y₂) = 0 ∧
      ‖sphericalCapFrameE1_3D e₁ e₂ e₃ r L y₁ y₂ - e₁‖ ≤ (8 / (1 / 2 : ℝ)) * L ∧
      ‖sphericalCapFrameE2_3D e₁ e₂ e₃ r L y₁ y₂ - e₂‖ ≤ (8 / (1 / 2 : ℝ)) * L := by
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, h8, h9⟩ := hcap_all y₁ hy₁ y₂ hy₂
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨hcoer, hzero⟩ := hlam_main lam a₁₁ a₁₂ a₂₂ b₁₁ b₁₂ b₂₂ (r • e₃) e₁ e₂
    (sphericalCapPoint3D e₁ e₂ e₃ r L) (sphericalCapFrameE1_3D e₁ e₂ e₃ r L)
    (sphericalCapFrameE2_3D e₁ e₂ e₃ r L) τ γ γ' γ'' hlam hx₀_sh he₁ he₂ he12 hx0 he10 he20
    hcap hfam hint_y2 hint_y1 hint_th hint_M
  have hnorm1 : π ^ 3 / (100000 * Real.exp 1 * (2 : ℝ) ^ 2 * lam *
        ((1 + 3 / (2 * (1 / 2 : ℝ)) * (1 / 4) * 1) / (1 / 2 : ℝ))) =
      π ^ 3 / (1400000 * Real.exp 1 * lam) := by ring
  have hnorm2 : ∀ m : ℤ × ℤ,
      1 + ((2 * π / L) ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)) /
        (lam * ((1 / 2 : ℝ) * ((1 - 3 / (2 * (1 / 2 : ℝ)) * (1 / 4) * 1) / 2))) =
      1 + 16 * ((2 * π / L) ^ 2 * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)) / lam := fun m => by ring
  rw [hnorm1] at hcoer
  simp_rw [hnorm2] at hcoer
  exact ⟨hcoer, hzero⟩

end

end MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D
