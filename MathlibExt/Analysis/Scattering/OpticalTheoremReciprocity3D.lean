/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-!
# 3D Far-Field Reciprocity, Passive Energy Sign & Optical-Theorem Energy Identity

Track C, rung C2. Works on the literal 3D outgoing Helmholtz Lippmann–Schwinger equation of
`HelmholtzVolumeScattering`,
`u = u₀ᵈ + V_{k,X}(η) u` with `u₀ᵈ(x) = exp (i k ⟨x, d⟩)`,
`(V_{k,X}(η) u)(x) = k² ∫_X G_k(x - y) η(y) u(y) dy`,
and the far-field pattern `farFieldAmplitude3D k η u θ̂ = (k² / 4π) ∫_X e^{-i k ⟨y, θ̂⟩} η u` of
`MultiAngleFarFieldTomography` (the limit of `r e^{-ikr} uˢ(r θ̂)`, `tendsto_farFieldAmplitude3D`).

## Main results

1. `helmholtzGreen3D_neg`, `integral_eta_mul_volumeOp_symm`: the Green kernel is even and
   `V_{k,X}(η)` is **symmetric (transpose, not adjoint)** for the bilinear pairing
   `⟪f, g⟫_η = ∫_X η f g` (`recipPairing`), for every complex `η ∈ L²_X` and real `k`.
2. `farField_reciprocity`: **far-field reciprocity** `u_∞(θ̂, d) = u_∞(-d, -θ̂)` for any two exact
   Lippmann–Schwinger solutions (no smallness, no uniqueness, lossy `η` allowed).
3. `farField_bornTerm_reciprocity`, `farField_bornIterate_reciprocity`: the same law term by term
   for every Born term `Vⁿ u₀` and for every Born iterate `u⁽ⁿ⁺¹⁾ = u₀ + V u⁽ⁿ⁾`.
4. `absorbedPower_nonneg`: passive energy sign, `Im η ≥ 0` a.e. on `X` gives
   `k² ∫_X Im η |u|² ≥ 0`.
5. `im_farField_forward_eq`: **3D optical theorem, energy-identity form**: for every solution
   with incidence `d`,
   `Im u_∞(d, d) = (k² / 4π) (∫_X Im η |u|² + k² ∫_X ∫_X ψ(x) conj ψ(y) Im G_k(x - y))`,
   `ψ = η u`; the radiation term is real (`radiationForm_im_eq_zero`).
6. `exists_ball_reciprocity_witness`: constructive ball witness on `closedBall 0 1`.

The angular form `(k / 4π) ∫_{S²} |u_∞|²` of the radiation term needs the Funk–Hecke identity
`∫_{S²} e^{i⟨z, ω⟩} dσ = 4π sin ‖z‖ / ‖z‖`, which is not proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open ContinuousLinearMap

/-! ### Section 1: Kernel symmetry and product integrability -/

section KernelSymmetry

/-- The 3D outgoing Green kernel is even: `G_k(-z) = G_k(z)`. -/
theorem helmholtzGreen3D_neg (k : ℝ) (z : R3) : helmholtzGreen3D k (-z) = helmholtzGreen3D k z := by
  simp only [helmholtzGreen3D, norm_neg]

theorem helmholtzGreen3D_sub_comm (k : ℝ) (x y : R3) :
    helmholtzGreen3D k (x - y) = helmholtzGreen3D k (y - x) := by
  rw [← neg_sub, helmholtzGreen3D_neg]

theorem volume_lt_top_of_subset_closedBall {X : Set R3} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) : volume X ≠ ⊤ :=
  (measure_mono hXsub).trans_lt measure_closedBall_lt_top |>.ne

/-- Hölder bound for a kernel dominated by `G_k`: for `x ∈ X`,
`∫⁻_X ‖K(x - y)‖ ‖q(y)‖ ≤ √(R / 2π) ‖q‖_{L²(X)}`. -/
theorem lintegral_kernel_mul_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {K : R3 → ℂ} (hK : Measurable K) (hKle : ∀ z, ‖K z‖ ≤ ‖helmholtzGreen3D k z‖)
    {q : R3 → ℂ} (hq : AEStronglyMeasurable q ((volume : Measure R3).restrict X))
    {x : R3} (hx : x ∈ X) :
    ∫⁻ y in X, ‖K (x - y)‖ₑ * ‖q y‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
        eLpNorm q 2 ((volume : Measure R3).restrict X) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hKm : Measurable fun y : R3 => K (x - y) := hK.comp (measurable_const.sub measurable_id)
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
    hKm.eNorm.aemeasurable hq.eNorm
  have hK_sq : (∫⁻ y, ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
    have hmono : ∫⁻ y, ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂μX ≤
        ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2 := by
      refine lintegral_mono fun y => ?_
      rw [ENNReal.rpow_two]
      gcongr
      exact eNorm_le_iff_norm_le.mpr (hKle _)
    calc (∫⁻ y, ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow
            (hmono.trans (lintegral_eNorm_sq_helmholtzGreen3D_sub_le k hX hR hXsub hx))
            (by norm_num)
      _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by rw [Real.sqrt_eq_rpow]
  have hq_eq : (∫⁻ y, ‖q y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) = eLpNorm q 2 μX := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hq]
    norm_num
  calc ∫⁻ y in X, ‖K (x - y)‖ₑ * ‖q y‖ₑ
      = ∫⁻ y, ((fun y => ‖K (x - y)‖ₑ) * fun y => ‖q y‖ₑ) y ∂μX := rfl
    _ ≤ _ := h1
    _ ≤ _ := by rw [hq_eq]; gcongr

/-- Integrability on `X × X` of `p(x) K(x - y) q(y)` for `p ∈ L¹(X)`, `q ∈ L²(X)` and a measurable
kernel `K` dominated by the 3D Green kernel. -/
theorem integrable_kernel_prod (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {K : R3 → ℂ} (hK : Measurable K) (hKle : ∀ z, ‖K z‖ ≤ ‖helmholtzGreen3D k z‖)
    {p q : R3 → ℂ} (hp : Integrable p ((volume : Measure R3).restrict X))
    (hq : MemLp q 2 ((volume : Measure R3).restrict X)) :
    Integrable (fun z : R3 × R3 => p z.1 * (K (z.1 - z.2) * q z.2))
      (((volume : Measure R3).restrict X).prod ((volume : Measure R3).restrict X)) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hmeas : AEStronglyMeasurable (fun z : R3 × R3 => p z.1 * (K (z.1 - z.2) * q z.2))
      (μX.prod μX) :=
    hp.aestronglyMeasurable.comp_fst.mul
      ((hK.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
        hq.aestronglyMeasurable.comp_snd)
  refine ⟨hmeas, ?_⟩
  set B : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) * eLpNorm q 2 μX
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.eLpNorm_ne_top
  have hlin : ∫⁻ z, ‖p z.1 * (K (z.1 - z.2) * q z.2)‖ₑ ∂(μX.prod μX) ≤ (∫⁻ x, ‖p x‖ₑ ∂μX) * B := by
    rw [lintegral_prod _ hmeas.eNorm]
    calc ∫⁻ x, ∫⁻ y, ‖p (x, y).1 * (K ((x, y).1 - (x, y).2) * q (x, y).2)‖ₑ ∂μX ∂μX
        = ∫⁻ x, ‖p x‖ₑ * ∫⁻ y, ‖K (x - y)‖ₑ * ‖q y‖ₑ ∂μX ∂μX := by
          refine lintegral_congr fun x => ?_
          simp only [eNorm_mul]
          exact lintegral_const_mul'' _
            (((hK.comp (measurable_const.sub measurable_id)).eNorm.aemeasurable).mul
              hq.aestronglyMeasurable.eNorm)
      _ ≤ ∫⁻ x, ‖p x‖ₑ * B ∂μX := by
          refine setLIntegral_mono_ae' hX (Eventually.of_forall fun x hx => ?_)
          gcongr
          exact lintegral_kernel_mul_le k hX hR hXsub hK hKle hq.aestronglyMeasurable hx
      _ = (∫⁻ x, ‖p x‖ₑ ∂μX) * B := lintegral_mul_const' _ _ hB
  exact hlin.trans_lt (ENNReal.mul_lt_top hp.hasFiniteIntegral hB.lt_top)

end KernelSymmetry

/-! ### Section 2: The reciprocity pairing and symmetry of `V_{k,X}(η)` -/

section Pairing

theorem isFiniteMeasure_restrict_of_subset_closedBall {X : Set R3} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    IsFiniteMeasure ((volume : Measure R3).restrict X) :=
  isFiniteMeasure_restrict.mpr (volume_lt_top_of_subset_closedBall hXsub)

theorem integrable_eta {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    Integrable (η : L2R 3) ((volume : Measure R3).restrict X) := by
  have := isFiniteMeasure_restrict_of_subset_closedBall hXsub
  exact ((Lp.memLp (η : L2R 3)).restrict X).integrable one_le_two

/-- `η φ ∈ L¹(X)` for every essentially bounded `φ`. -/
theorem integrable_eta_mul {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {φ : R3 → ℂ} {C : ℝ}
    (hφ : AEStronglyMeasurable φ ((volume : Measure R3).restrict X))
    (hφC : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖φ x‖ ≤ C) :
    Integrable (fun x => (η : L2R 3) x * φ x) ((volume : Measure R3).restrict X) :=
  (integrable_eta hXsub η).mul_bdd hφ hφC

theorem norm_coeFn_le_ae {X : Set R3} (u : LInfR3 X) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖u x‖ ≤ ‖u‖ := by
  have hess : eLpNormEssSup (u : R3 → ℂ) ((volume : Measure R3).restrict X) =
      ENNReal.ofReal ‖u‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_ne_top]
  filter_upwards [ae_le_eLpNormEssSup (f := (u : R3 → ℂ))
    (μ := (volume : Measure R3).restrict X)] with x hx
  rw [hess, ← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)).mp hx

/-- `η u ∈ L²(X)` for `η ∈ L²_X`, `u ∈ L^∞(X)`. -/
theorem memLp_eta_mul {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX)
    (u : LInfR3 X) :
    MemLp (fun x => (η : L2R 3) x * u x) 2 ((volume : Measure R3).restrict X) := by
  have h := (Lp.memLp u).mul ((Lp.memLp (η : L2R 3)).restrict X) (r := 2)
  refine h.congr_norm ?_ (Eventually.of_forall fun x => ?_)
  · exact (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  · simp only [Pi.mul_apply, norm_mul, mul_comm]

theorem integrable_eta_mul_mul {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (f g : LInfR3 X) :
    Integrable (fun x => (η : L2R 3) x * (f x * g x)) ((volume : Measure R3).restrict X) := by
  refine integrable_eta_mul hXsub η (C := ‖f‖ * ‖g‖)
    ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [norm_coeFn_le_ae f, norm_coeFn_le_ae g] with x hf hg
  rw [norm_mul]
  exact mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _)

/-- **Reciprocity (transpose) pairing** `⟪f, g⟫_η = ∫_X η f g` (bilinear, no conjugation). -/
def recipPairing {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX)
    (f g : LInfR3 X) : ℂ :=
  ∫ x in X, (η : L2R 3) x * (f x * g x)

theorem recipPairing_comm {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX)
    (f g : LInfR3 X) : recipPairing η f g = recipPairing η g f := by
  unfold recipPairing
  congr 1
  ext x
  ring

theorem recipPairing_zero_right {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX)
    (f : LInfR3 X) : recipPairing η f 0 = 0 := by
  unfold recipPairing
  rw [← integral_zero R3 ℂ]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ ∞ ((volume : Measure R3).restrict X)] with x hx
  rw [hx, Pi.zero_apply, mul_zero, mul_zero]

theorem recipPairing_add_left {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (f₁ f₂ g : LInfR3 X) :
    recipPairing η (f₁ + f₂) g = recipPairing η f₁ g + recipPairing η f₂ g := by
  unfold recipPairing
  rw [← integral_add (integrable_eta_mul_mul hXsub η f₁ g) (integrable_eta_mul_mul hXsub η f₂ g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
  rw [hx, Pi.add_apply]; ring

theorem recipPairing_sub_left {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (f₁ f₂ g : LInfR3 X) :
    recipPairing η (f₁ - f₂) g = recipPairing η f₁ g - recipPairing η f₂ g := by
  unfold recipPairing
  rw [← integral_sub (integrable_eta_mul_mul hXsub η f₁ g) (integrable_eta_mul_mul hXsub η f₂ g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f₁ f₂] with x hx
  rw [hx, Pi.sub_apply]; ring

theorem recipPairing_add_right {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (f g₁ g₂ : LInfR3 X) :
    recipPairing η f (g₁ + g₂) = recipPairing η f g₁ + recipPairing η f g₂ := by
  rw [recipPairing_comm, recipPairing_add_left hXsub, recipPairing_comm η g₁,
    recipPairing_comm η g₂]

/-- **Bilinear symmetry of the pointwise 3D volume potential:**
`∫_X η f (V g) = ∫_X η (V f) g`, by Fubini on `X × X` and `G_k(x - y) = G_k(y - x)`. -/
theorem integral_eta_mul_volumeRaw_symm (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (f g : LInfR3 X) :
    ∫ x in X, (η : L2R 3) x * (f x * helmholtzVolumeRaw k η g x) =
      ∫ x in X, (η : L2R 3) x * (helmholtzVolumeRaw k η f x * g x) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set F : R3 → R3 → ℂ := fun x y =>
    ((η : L2R 3) x * f x) * (helmholtzGreen3D k (x - y) * ((η : L2R 3) y * g y))
  have hp : Integrable (fun x => (η : L2R 3) x * f x) μX :=
    integrable_eta_mul hXsub η (C := ‖f‖) (Lp.aestronglyMeasurable f) (norm_coeFn_le_ae f)
  have hF : Integrable (Function.uncurry F) (μX.prod μX) :=
    integrable_kernel_prod k hX hR hXsub (measurable_helmholtzGreen3D k) (fun _ => le_rfl) hp
      (memLp_eta_mul η g)
  have hL : ∀ x, (η : L2R 3) x * (f x * helmholtzVolumeRaw k η g x) =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, F x y := by
    intro x
    simp only [helmholtzVolumeRaw, F, integral_const_mul]
    ring
  have hRhs : ∀ x, (η : L2R 3) x * (helmholtzVolumeRaw k η f x * g x) =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, F y x := by
    intro x
    have hswap : ∫ y in X, F y x = ((η : L2R 3) x * g x) *
        ∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * f y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [F]
      rw [helmholtzGreen3D_sub_comm k y x]
      ring
    rw [hswap]
    simp only [helmholtzVolumeRaw]
    ring
  simp_rw [hL, hRhs]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact integral_integral_swap hF

/-- **Bilinear (transpose) symmetry of `helmholtzVolumeOp`:** for every complex `η ∈ L²_X`,
`⟪f, V_{k,X}(η) g⟫_η = ⟪V_{k,X}(η) f, g⟫_η`. -/
theorem recipPairing_volumeOp_symm (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (f g : LInfR3 X) :
    recipPairing η f (helmholtzVolumeOp k hX hR hXsub η g) =
      recipPairing η (helmholtzVolumeOp k hX hR hXsub η f) g := by
  unfold recipPairing
  rw [integral_congr_ae (g := fun x => (η : L2R 3) x * (f x * helmholtzVolumeRaw k η g x)),
    integral_congr_ae (f := fun x => (η : L2R 3) x * (helmholtzVolumeOp k hX hR hXsub η f x * g x))
      (g := fun x => (η : L2R 3) x * (helmholtzVolumeRaw k η f x * g x)),
    integral_eta_mul_volumeRaw_symm k hR hXsub η f g]
  · filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub η f] with x hx
    rw [hx]
  · filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub η g] with x hx
    rw [hx]

/-- An operator `T` on `L^∞(X)` is **reciprocity-symmetric** if `⟪f, T g⟫_η = ⟪T f, g⟫_η`. -/
def IsRecipSymm {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX)
    (T : LInfR3 X →L[ℂ] LInfR3 X) : Prop :=
  ∀ f g : LInfR3 X, recipPairing η f (T g) = recipPairing η (T f) g

theorem isRecipSymm_volumeOp (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    IsRecipSymm η (helmholtzVolumeOp k hX hR hXsub η) :=
  recipPairing_volumeOp_symm k hR hXsub η

theorem isRecipSymm_pow {X : Set R3} {hX : MeasurableSet X} {η : SupportedL2 X hX}
    {T : LInfR3 X →L[ℂ] LInfR3 X} (hT : IsRecipSymm η T) (n : ℕ) : IsRecipSymm η (T ^ n) := by
  induction n with
  | zero => intro f g; simp
  | succ n ih =>
    intro f g
    calc recipPairing η f ((T ^ (n + 1)) g) = recipPairing η f ((T ^ n) (T g)) := by
          rw [pow_succ]; rfl
      _ = recipPairing η ((T ^ n) f) (T g) := ih f (T g)
      _ = recipPairing η (T ((T ^ n) f)) g := hT _ g
      _ = recipPairing η ((T ^ (n + 1)) f) g := by
          rw [pow_succ']; rfl

theorem isRecipSymm_add {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    {T S : LInfR3 X →L[ℂ] LInfR3 X} (hT : IsRecipSymm η T) (hS : IsRecipSymm η S) :
    IsRecipSymm η (T + S) := by
  intro f g
  change recipPairing η f (T g + S g) = recipPairing η (T f + S f) g
  rw [recipPairing_add_right hXsub, recipPairing_add_left hXsub, hT, hS]

theorem isRecipSymm_sum {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    {T : ℕ → LInfR3 X →L[ℂ] LInfR3 X} (hT : ∀ j, IsRecipSymm η (T j)) (n : ℕ) :
    IsRecipSymm η (∑ j ∈ Finset.range n, T j) := by
  induction n with
  | zero =>
    intro f g
    rw [Finset.sum_range_zero, zero_apply, zero_apply, recipPairing_zero_right, recipPairing_comm, recipPairing_zero_right]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact isRecipSymm_add hXsub ih (hT n)

/-- **Abstract reciprocity:** if `uₐ = u₀ₐ + T uₐ` and `u_b = u₀_b + T u_b` for a
reciprocity-symmetric `T`, then `⟪u₀ₐ, u_b⟫_η = ⟪u₀_b, uₐ⟫_η`. -/
theorem recipPairing_incident_symm {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    {T : LInfR3 X →L[ℂ] LInfR3 X} (hT : IsRecipSymm η T) {u₀a u₀b ua ub : LInfR3 X}
    (ha : ua = u₀a + T ua) (hb : ub = u₀b + T ub) :
    recipPairing η u₀a ub = recipPairing η u₀b ua := by
  have ha' : u₀a = ua - T ua := eq_sub_of_add_eq ha.symm
  have hb' : u₀b = ub - T ub := eq_sub_of_add_eq hb.symm
  rw [ha', hb', recipPairing_sub_left hXsub, recipPairing_sub_left hXsub, ← hT ua ub,
    recipPairing_comm η ua ub, recipPairing_comm η ua (T ub)]

end Pairing

/-! ### Section 3: Far-field reciprocity for exact solutions and every Born term -/

section Reciprocity

theorem planeWaveFun_neg_dir (k : ℝ) (ω y : R3) :
    planeWaveFun k (-ω) y = Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) := by
  unfold planeWaveFun
  rw [inner_neg_right]
  push_cast
  ring_nf

/-- The far-field pattern is the reciprocity pairing against the reversed plane wave:
`u_∞(ω) = (k² / 4π) ⟪u₀^{-ω}, u⟫_η`. -/
theorem farFieldAmplitude3D_eq_recipPairing (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    farFieldAmplitude3D k η u ω =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * recipPairing η (incidentPlaneWave k (-ω) X) u := by
  unfold farFieldAmplitude3D recipPairing
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [incidentPlaneWave_coeFn k (-ω) X] with y hy
  rw [hy, planeWaveFun_neg_dir]
  ring

/-- **3D far-field reciprocity** `u_∞(θ̂, d) = u_∞(-d, -θ̂)`: if `u_d` solves the 3D outgoing
Lippmann–Schwinger equation with incidence `d` and `u_{-θ}` with incidence `-θ`, then the far
field of `u_d` in direction `θ` equals the far field of `u_{-θ}` in direction `-d`. Holds for
every complex (lossy or not) `η ∈ L²_X`, real `k`, and needs neither smallness nor uniqueness. -/
theorem farField_reciprocity (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {d θ : R3} {ud uθ : LInfR3 X}
    (hd : ud = incidentPlaneWave k d X + helmholtzVolumeOp k hX hR hXsub η ud)
    (hθ : uθ = incidentPlaneWave k (-θ) X + helmholtzVolumeOp k hX hR hXsub η uθ) :
    farFieldAmplitude3D k η ud θ = farFieldAmplitude3D k η uθ (-d) := by
  rw [farFieldAmplitude3D_eq_recipPairing, farFieldAmplitude3D_eq_recipPairing, neg_neg,
    recipPairing_incident_symm hXsub (isRecipSymm_volumeOp k hR hXsub η) hθ hd]

/-- The same law for solutions given in the pointwise a.e. form used on `main`
(`u = u₀ + k² ∫_X G_k(· - y) η(y) u(y) dy` a.e. on `X`). -/
theorem farField_reciprocity_ae (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {d θ : R3} {ud uθ : LInfR3 X}
    (hd : (ud : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun x => planeWaveFun k d x + helmholtzVolumeRaw k η ud x)
    (hθ : (uθ : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun x => planeWaveFun k (-θ) x + helmholtzVolumeRaw k η uθ x) :
    farFieldAmplitude3D k η ud θ = farFieldAmplitude3D k η uθ (-d) := by
  have hLp : ∀ (e : R3) (u : LInfR3 X),
      ((u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
        fun x => planeWaveFun k e x + helmholtzVolumeRaw k η u x) →
      u = incidentPlaneWave k e X + helmholtzVolumeOp k hX hR hXsub η u := by
    intro e u hu
    apply Lp.ext
    filter_upwards [hu, Lp.coeFn_add (incidentPlaneWave k e X)
        (helmholtzVolumeOp k hX hR hXsub η u), incidentPlaneWave_coeFn k e X,
      helmholtzVolumeOp_coeFn k hX hR hXsub η u] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
  exact farField_reciprocity k hR hXsub η (hLp d ud hd) (hLp (-θ) uθ hθ)

/-- The `n`-th Born term `Vⁿ u₀ᵈ` of the Neumann series for incidence `d`. -/
def bornTerm3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (d : R3) (n : ℕ) : LInfR3 X :=
  (helmholtzVolumeOp k hX hR hXsub η ^ n) (incidentPlaneWave k d X)

/-- The `n`-th Born iterate `u⁽ⁿ⁾ = ∑_{j ≤ n} Vʲ u₀ᵈ`. -/
def bornIterate3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (d : R3) (n : ℕ) : LInfR3 X :=
  (∑ j ∈ Finset.range (n + 1), helmholtzVolumeOp k hX hR hXsub η ^ j) (incidentPlaneWave k d X)

theorem bornIterate3D_zero (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (d : R3) :
    bornIterate3D k hX hR hXsub η d 0 = incidentPlaneWave k d X := by
  simp [bornIterate3D]

/-- The Born iterates obey the Picard recursion `u⁽ⁿ⁺¹⁾ = u₀ᵈ + V u⁽ⁿ⁾`. -/
theorem bornIterate3D_succ (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (d : R3) (n : ℕ) :
    bornIterate3D k hX hR hXsub η d (n + 1) =
      incidentPlaneWave k d X +
        helmholtzVolumeOp k hX hR hXsub η (bornIterate3D k hX hR hXsub η d n) := by
  unfold bornIterate3D
  set V := helmholtzVolumeOp k hX hR hXsub η
  have hsum : ∑ j ∈ Finset.range (n + 1 + 1), V ^ j =
      1 + V * ∑ j ∈ Finset.range (n + 1), V ^ j := by
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
    simp only [pow_succ']
  rw [hsum]
  rfl

/-- **Term-by-term reciprocity of the Born series:** for every `n`, the far field of the `n`-th
Born term obeys `u_∞⁽ⁿ⁾(θ̂, d) = u_∞⁽ⁿ⁾(-d, -θ̂)`. -/
theorem farField_bornTerm_reciprocity (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (d θ : R3) (n : ℕ) :
    farFieldAmplitude3D k η (bornTerm3D k hX hR hXsub η d n) θ =
      farFieldAmplitude3D k η (bornTerm3D k hX hR hXsub η (-θ) n) (-d) := by
  rw [farFieldAmplitude3D_eq_recipPairing, farFieldAmplitude3D_eq_recipPairing, neg_neg]
  unfold bornTerm3D
  rw [isRecipSymm_pow (isRecipSymm_volumeOp k hR hXsub η) n, recipPairing_comm]

/-- **Reciprocity of every Born iterate** `u⁽ⁿ⁾ = ∑_{j ≤ n} Vʲ u₀`. -/
theorem farField_bornIterate_reciprocity (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (d θ : R3) (n : ℕ) :
    farFieldAmplitude3D k η (bornIterate3D k hX hR hXsub η d n) θ =
      farFieldAmplitude3D k η (bornIterate3D k hX hR hXsub η (-θ) n) (-d) := by
  rw [farFieldAmplitude3D_eq_recipPairing, farFieldAmplitude3D_eq_recipPairing, neg_neg]
  unfold bornIterate3D
  rw [isRecipSymm_sum hXsub (fun j => isRecipSymm_pow (isRecipSymm_volumeOp k hR hXsub η) j),
    recipPairing_comm]

end Reciprocity

end MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D
