/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

/-!
# The torus CGO wave is a distributional Helmholtz solution on the box (3D)

Rung R1c of the k-explicit Helmholtz stability line (plan: `helmholtz-incr-stab-3d/PLAN.md` §5).

Hähner's periodic CGO wave
`w(x) = e^{iζ·x} (1 + e^{iπ⟨b₂,x⟩/L} r(Q_L⁻¹ x))` (`RungeDensityPropertyC3D.cgoWaveR`), with
`ζ · ζ = k²` and `r = cgoRemainderG` the Neumann remainder of `CGOProductsCompleteness3D`, is only
known to have `r ∈ L²(𝕋³)`. This file proves that `w` solves
`Δw + k² (1 + 1_X η) w = 0` **in the sense of distributions on the box** `Q_L(b)`:
for every `C²` test function `φ` with `tsupport φ ⊆ Q_L(b)`,

  `∫ w (Δφ + k²φ) = -k² ∫_X η w φ`,  equivalently  `∫ w (Δφ + (k² + q) φ) = 0`,  `q = k² 1_X η`.

No smoothness of `w` is used or claimed: `w` is only square integrable on the box. The proof
combines three results already on main: the CGO wave solves its periodic Faddeev equation
`w = e^{iζ·x} + G_ζ(η w)` (`NovikovVolumeEquation3D.cgoWaveR_eq_add_faddeevPot`), the Faddeev
potential solves the distributional equation with source `-k² η w`
(`NovikovKernelFreeHelmholtz3D.faddeevPot_distributional`, mode-by-mode integration by parts and
Parseval), and the complex plane wave is an exact free solution (`laplacian_cgoPlaneWave`).

The bounds on `r` are uniform in the wavenumber `k` (`norm_cgoRemainderG_le`); nothing here
depends on `k` beyond `ζ · ζ = k²` and the contraction condition `L k² ‖η‖ / 2π < c`.

## Main results

* `integral_cgoPlaneWave_mul_helmholtz_eq_zero`: `∫ e^{iζ·x} (Δφ + k²φ) = 0` for `ζ · ζ = k²`.
* `cgoWaveR_distributional`: the identity above for the CGO wave.
* `integrable_cgoWaveR_mul_potential_mul`, `cgoWaveR_distributional_potential`: the same identity
  with the potential moved inside the integral, `∫ w (Δφ + (k² + q) φ) = 0`.

## Not proved here

Weak derivatives of `w` (the gradient form of the equation needs them; the Fourier multiplier
bound of `HelmholtzCGOGradient3D` gives their size), and any trace of `w` on `∂Q_L(b)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

variable {X : Set R3}

/-- **The complex plane wave is a free distributional solution:** for `ζ · ζ = k²` and every
compactly supported `C²` test function, `∫ e^{iζ·x} (Δφ + k²φ) = 0`. -/
theorem integral_cgoPlaneWave_mul_helmholtz_eq_zero {ζ : ComplexVec3} {k : ℝ}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, cgoPlaneWave ζ x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = 0 := by
  have hE : ContDiff ℝ 2 (cgoPlaneWave ζ) := contDiff_two_of_top (contDiff_cgoPlaneWave ζ)
  have h := integral_mul_helmholtz_of_eig hE hφ hφc k 0 (fun x => by
    have hl := laplacian_cgoPlaneWave ζ x
    rw [hζ] at hl
    rw [hl]; ring)
  rw [h]; ring

/-- **The torus CGO wave is a distributional Helmholtz solution on the box.** For `ζ · ζ = k²`,
`ζ` admissible at a level `c` with `L k² ‖η‖ / 2π < c`, the scatterer `X ⊆ B(0, R)`, `2R < L`, and
every `C²` test function `φ` supported in the box `Q_L(b)`:
$$\int w\,(\Delta\varphi + k^2\varphi)\,dx = -k^2 \int_X \eta\, w\, \varphi\,dx,\qquad
  w = e^{i\zeta\cdot x}\bigl(1 + e^{i\pi\langle b_2,x\rangle/L}\, r(Q_L^{-1}x)\bigr).$$ -/
theorem cgoWaveR_distributional {k : ℝ} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφb : tsupport φ ⊆ boxSet b L) :
    ∫ x, cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -((k : ℂ) ^ 2) *
        ∫ y in X, η y * cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) y * φ y := by
  set w := cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) with hw
  have hwL2 : MemLp w 2 ((volume : Measure R3).restrict X) :=
    memLp_cgoWaveR hX hXsub ζ hL hRL _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R3 → ℂ, ψ = fun x => Δ φ x + (k : ℂ) ^ 2 * φ x := ⟨_, rfl⟩
  have hψc : Continuous ψ := by
    rw [hψ]; exact (continuous_laplacian hφ).add (continuous_const.mul hφ.continuous)
  have hψcs : HasCompactSupport ψ := by
    rw [hψ]
    exact (hasCompactSupport_laplacian hφc).add (hφc.mul_left (f := fun _ => (k : ℂ) ^ 2))
  have hψsub : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra h
    apply hx
    simp only [hψ]
    rw [laplacian_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h]
    ring
  have h1 : Integrable (fun x => cgoPlaneWave ζ x * ψ x) :=
    ((continuous_cgoPlaneWave ζ).mul hψc).integrable_of_hasCompactSupport hψcs.mul_left
  have h2 := integrable_faddeevPot_mul (k := k) η hadm hL (F := w) hψc hψcs (hψsub.trans hφb)
  have hsplit : ∫ x, w x * ψ x =
      (∫ x, cgoPlaneWave ζ x * ψ x) + ∫ x, faddeevPot k X η ζ b hadm hL w x * ψ x := by
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [hw, cgoWaveR_eq_add_faddeevPot k hX hXsub η hadm hL hRL hc x, ← hw]
    ring
  simp only [hψ] at hsplit
  rw [hsplit, integral_cgoPlaneWave_mul_helmholtz_eq_zero hζ hφ hφc,
    faddeevPot_distributional hX hXsub η hζ hadm hL hRL hwL2 hφ hφc hφb, zero_add]

/-- The total potential `q = k² 1_X η` of the CGO equation, on `ℝ³`. -/
def cgoPotential (k : ℝ) (X : Set R3) (η : LInfR3 X) (x : R3) : ℂ :=
  ((k : ℂ) ^ 2) * X.indicator (η : R3 → ℂ) x

/-- Integrability of `w q φ` for the CGO wave `w`, a bounded contrast and a bounded test. -/
theorem integrable_cgoWaveR_mul_potential_mul {k : ℝ} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (r : L2Torus3)
    {φ : R3 → ℂ} (hφc : Continuous φ) (hφcs : HasCompactSupport φ) :
    Integrable (fun x => cgoWaveR ζ b L r x * (cgoPotential k X η x * φ x)) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hw1 : Integrable (cgoWaveR ζ b L r) ((volume : Measure R3).restrict X) :=
    (memLp_cgoWaveR hX hXsub ζ hL hRL r).integrable (by norm_num)
  obtain ⟨Cφ, hCφ⟩ := hφc.bounded_above_of_compact_support hφcs
  have hηae : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : R3 → ℂ) y‖ ≤ ‖η‖ := by
    have hess : eLpNormEssSup (η : R3 → ℂ) ((volume : Measure R3).restrict X) =
        ENNReal.ofReal ‖η‖ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp η).eLpNorm_ne_top]
    filter_upwards [ae_le_eLpNormEssSup (f := (η : R3 → ℂ))
      (μ := (volume : Measure R3).restrict X)] with x hx
    rw [hess, ← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg η)).mp hx
  have hon : IntegrableOn (fun x => (k : ℂ) ^ 2 * ((η : R3 → ℂ) x * φ x) * cgoWaveR ζ b L r x)
      X := by
    refine hw1.bdd_mul (c := k ^ 2 * (‖η‖ * Cφ))
      (aestronglyMeasurable_const.mul
        ((Lp.aestronglyMeasurable η).mul hφc.aestronglyMeasurable.restrict)) ?_
    filter_upwards [hηae] with y hy
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hy (hCφ y) (norm_nonneg _) (norm_nonneg _)) (sq_nonneg k)
  refine (hon.integrable_indicator hX).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [Set.indicator_of_mem hx, cgoPotential]; ring
  · simp only [Set.indicator_of_notMem hx, cgoPotential, mul_zero, zero_mul]

/-- **Potential form of the distributional equation:** with `q = k² 1_X η`,
`∫ w (Δφ + (k² + q) φ) = 0` for every `C²` test function `φ` supported in the box. This is the
`hdist` shape of `PhysicalFieldRegularity3D.isWeakHelmholtzOn_of_distributional`, localized to
test functions supported in `Q_L(b)`. -/
theorem cgoWaveR_distributional_potential {k : ℝ} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφb : tsupport φ ⊆ boxSet b L) :
    ∫ x, cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) x *
        (Δ φ x + ((k : ℂ) ^ 2 + cgoPotential k X η x) * φ x) = 0 := by
  set w := cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) with hw
  have hmain := cgoWaveR_distributional hX hXsub η hζ hadm hL hRL hc hφ hφc hφb
  rw [← hw] at hmain
  have hint1 : Integrable (fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) := by
    have hψc : Continuous fun x => Δ φ x + (k : ℂ) ^ 2 * φ x :=
      (continuous_laplacian hφ).add (continuous_const.mul hφ.continuous)
    have hψcs : HasCompactSupport fun x => Δ φ x + (k : ℂ) ^ 2 * φ x :=
      (hasCompactSupport_laplacian hφc).add (hφc.mul_left (f := fun _ => (k : ℂ) ^ 2))
    have hψsub : tsupport (fun x => Δ φ x + (k : ℂ) ^ 2 * φ x) ⊆ tsupport φ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
      by_contra h
      apply hx
      simp only
      rw [laplacian_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h]
      ring
    have h1 : Integrable (fun x => cgoPlaneWave ζ x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) :=
      ((continuous_cgoPlaneWave ζ).mul hψc).integrable_of_hasCompactSupport hψcs.mul_left
    have h2 := integrable_faddeevPot_mul (k := k) η hadm hL (F := w) hψc hψcs (hψsub.trans hφb)
    refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [hw, cgoWaveR_eq_add_faddeevPot k hX hXsub η hadm hL hRL hc x, ← hw]
    ring
  have hint2 := integrable_cgoWaveR_mul_potential_mul (k := k) (b := b) hX hXsub η ζ hL hRL
    (cgoRemainderG ζ b k hX η hadm hL) hφ.continuous hφc
  rw [← hw] at hint2
  have hpot : ∫ x, w x * (cgoPotential k X η x * φ x) =
      ((k : ℂ) ^ 2) * ∫ y in X, η y * w y * φ y := by
    have hpt : (fun x => w x * (cgoPotential k X η x * φ x)) =
        X.indicator (fun y => (k : ℂ) ^ 2 * (η y * w y * φ y)) := by
      funext x
      by_cases hx : x ∈ X
      · simp only [Set.indicator_of_mem hx, cgoPotential]; ring
      · simp only [Set.indicator_of_notMem hx, cgoPotential, mul_zero, zero_mul]
    rw [hpt, integral_indicator hX, integral_const_mul]
  calc ∫ x, w x * (Δ φ x + ((k : ℂ) ^ 2 + cgoPotential k X η x) * φ x)
      = ∫ x, (w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) + w x * (cgoPotential k X η x * φ x)) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only; ring
    _ = (∫ x, w x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) +
          ∫ x, w x * (cgoPotential k X η x * φ x) := integral_add hint1 hint2
    _ = 0 := by rw [hmain, hpot]; ring

end MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
