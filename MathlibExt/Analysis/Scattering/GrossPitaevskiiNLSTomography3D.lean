/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# Gross–Pitaevskii (cubic NLS) Tomography in `ℝ³`: Plane Waves, Bogoliubov Sidebands, Born `(V, g)`

The stationary Gross–Pitaevskii equation on `ℝ³` with potential `V` and coupling `g`:
`-Δu + V u + g |u|² u = E u`.

## Main results

1. **Exact cubic expansion of the GP nonlinearity (`gpNonlin_add_smul`):** for every real `ε`,
   `g|u₀+εw|²(u₀+εw) = g|u₀|²u₀ + ε·g(2|u₀|²w + u₀² w̄) + ε²·g(2|w|²u₀ + ū₀ w²) + ε³·g|w|²w`.
   The linear part `bogLin` is `ℝ`-linear but NOT `ℂ`-linear (`bogLin_I_ne`): the
   phase-conjugate term `g u₀² w̄` is the Bogoliubov coupling.
2. **Exact homogeneous plane waves (`gp_planeWave`):** `u = a e^{i⟨κ,x⟩}` solves
   `-Δu + V₀u + g₀|u|²u = μ u` pointwise on `ℝ³` with the nonlinear chemical potential
   `μ = ‖κ‖² + V₀ + g₀|a|²`. One amplitude cannot separate `(V₀, g₀)`
   (`chemPot_ambiguous`); two amplitudes with `|a₁| ≠ |a₂|` recover both exactly
   (`chemPot_recover_g`, `chemPot_recover_V`) with an explicit Lipschitz bound.
3. **Exact stationary Bogoliubov sidebands (`linGP_sideband`, `linGP_sideband_eq_zero_iff`):**
   around the plane wave, `w = α e^{i⟨κ+p,x⟩} + β e^{i⟨κ-p,x⟩}` solves the linearised GP
   equation iff `D₊ α + g₀ a² β̄ = 0` and `D₋ β + g₀ a² ᾱ = 0`, `D± = ‖κ±p‖² - ‖κ‖² + g₀|a|²`;
   a nonzero sideband exists iff `D₊ D₋ = g₀²|a|⁴`. For transverse `p ⊥ κ`, `p ≠ 0`, this is
   `‖p‖² = -2 g₀ |a|²`: no stationary sideband for repulsive `g₀ > 0`, and an observed sideband
   wavenumber recovers an attractive coupling exactly, `g₀ = -‖p‖²/(2|a|²)`.
4. **First-order Born far-field data for compactly supported `(V, g)` (`gpBornFar_eq_fourier`):**
   with incident `a e^{ik⟨x,θ⟩}`, the Born datum is
   `-(a/4π)(𝓕(1_X V) + |a|² 𝓕(1_X g))` at `(k/2π)(ω - θ)`. Exact remainder bound for an
   assumed GP solution (`norm_gpFarExact_sub_born_le`), one-amplitude ambiguity
   `(V, g) ~ (V + |a|² g, 0)` (`gpBornFar_ambiguous`), exact two-amplitude separation
   (`twoAmp_fourier_g`, `twoAmp_fourier_V`), noisy stability (`norm_twoAmpG_sub_le`), and
   `L¹ ∩ L²` uniqueness of `(V, g)` on `X` from two-amplitude data at all `k`, `θ`, `ω`
   (`twoAmp_unique`), with a nonvacuity witness (`twoAmp_witness`).

Existence of GP solutions is a HYPOTHESIS (item 4 bounds the Born error for any given
solution field); linearisation is around plane waves only. The abstract Kerr Lippmann–Schwinger
contraction and Kerr amplitude separation are in `NonlinearKerrMediumTomography3D` (H3, PR #589)
and are cited, not re-proved; the far-field limit of a volume potential is `MultiAngleFarField`'s
`tendsto_farFieldAmplitude3D`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ENNReal RealInnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ### Section 1: The GP nonlinearity and its exact Bogoliubov expansion -/

section Nonlinearity

/-- The cubic Gross–Pitaevskii nonlinearity `g |u|² u`. -/
def gpNonlin (g : ℝ) (u : ℂ) : ℂ :=
  (g : ℂ) * (Complex.normSq u : ℂ) * u

/-- Bogoliubov linearisation at `u₀`: `g (2 |u₀|² w + u₀² w̄)`. -/
def bogLin (g : ℝ) (u₀ w : ℂ) : ℂ :=
  (g : ℂ) * (2 * (Complex.normSq u₀ : ℂ) * w + u₀ ^ 2 * conj w)

/-- Quadratic part of the expansion: `g (2 |w|² u₀ + ū₀ w²)`. -/
def gpQuad (g : ℝ) (u₀ w : ℂ) : ℂ :=
  (g : ℂ) * (2 * (Complex.normSq w : ℂ) * u₀ + conj u₀ * w ^ 2)

private theorem normSq_eq_mul_conj (u : ℂ) : (Complex.normSq u : ℂ) = u * conj u :=
  (Complex.mul_conj u).symm

/-- **Exact cubic expansion** of `g|u|²u` along `u₀ + ε w`, `ε ∈ ℝ`. -/
theorem gpNonlin_add_smul (g ε : ℝ) (u₀ w : ℂ) :
    gpNonlin g (u₀ + (ε : ℂ) * w) =
      gpNonlin g u₀ + (ε : ℂ) * bogLin g u₀ w + (ε : ℂ) ^ 2 * gpQuad g u₀ w +
        (ε : ℂ) ^ 3 * gpNonlin g w := by
  simp only [gpNonlin, bogLin, gpQuad, normSq_eq_mul_conj, map_add, map_mul, Complex.conj_ofReal]
  ring

/-- Global `U(1)` gauge covariance: `g|e^{iφ}u|² e^{iφ}u = e^{iφ} g|u|²u`. -/
theorem gpNonlin_phase (g φ : ℝ) (u : ℂ) :
    gpNonlin g (Complex.exp ((φ : ℂ) * Complex.I) * u) =
      Complex.exp ((φ : ℂ) * Complex.I) * gpNonlin g u := by
  simp only [gpNonlin, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul]
  ring

/-- `bogLin` is additive in `w`. -/
theorem bogLin_add (g : ℝ) (u₀ w₁ w₂ : ℂ) :
    bogLin g u₀ (w₁ + w₂) = bogLin g u₀ w₁ + bogLin g u₀ w₂ := by
  simp only [bogLin, map_add]
  ring

/-- `bogLin` is `ℝ`-homogeneous in `w`. -/
theorem bogLin_real_smul (g r : ℝ) (u₀ w : ℂ) :
    bogLin g u₀ ((r : ℂ) * w) = (r : ℂ) * bogLin g u₀ w := by
  simp only [bogLin, map_mul, Complex.conj_ofReal]
  ring

/-- **Phase sensitivity (not `ℂ`-linear):** `bogLin (i w) - i bogLin w = -2 i g u₀² w̄`. -/
theorem bogLin_I_sub (g : ℝ) (u₀ w : ℂ) :
    bogLin g u₀ (Complex.I * w) - Complex.I * bogLin g u₀ w =
      -2 * Complex.I * (g : ℂ) * u₀ ^ 2 * conj w := by
  simp only [bogLin, map_mul, Complex.conj_I]
  ring

/-- `bogLin g u₀` is not `ℂ`-linear whenever `g ≠ 0`, `u₀ ≠ 0`, `w ≠ 0`. -/
theorem bogLin_I_ne {g : ℝ} (hg : g ≠ 0) {u₀ w : ℂ} (hu : u₀ ≠ 0) (hw : w ≠ 0) :
    bogLin g u₀ (Complex.I * w) ≠ Complex.I * bogLin g u₀ w := by
  intro h
  have h0 := bogLin_I_sub g u₀ w
  rw [h, sub_self] at h0
  have hc : conj w ≠ 0 := by simpa using hw
  have : -2 * Complex.I * (g : ℂ) * u₀ ^ 2 * conj w ≠ 0 := by
    have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
    simp [hg', hu, hc, Complex.I_ne_zero]
  exact this h0.symm

/-- Norm bound on the Bogoliubov term: `‖bogLin g u₀ w‖ ≤ 3 |g| ‖u₀‖² ‖w‖`. -/
theorem norm_bogLin_le (g : ℝ) (u₀ w : ℂ) :
    ‖bogLin g u₀ w‖ ≤ 3 * |g| * ‖u₀‖ ^ 2 * ‖w‖ := by
  have h1 : ‖(2 * (Complex.normSq u₀ : ℂ) * w)‖ = 2 * ‖u₀‖ ^ 2 * ‖w‖ := by
    rw [norm_mul, norm_mul, Complex.normSq_eq_norm_sq]
    simp
  have h2 : ‖u₀ ^ 2 * conj w‖ = ‖u₀‖ ^ 2 * ‖w‖ := by
    rw [norm_mul, norm_pow, Complex.norm_conj]
  unfold bogLin
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |g| * ‖2 * (Complex.normSq u₀ : ℂ) * w + u₀ ^ 2 * conj w‖
      ≤ |g| * (2 * ‖u₀‖ ^ 2 * ‖w‖ + ‖u₀‖ ^ 2 * ‖w‖) := by
        gcongr; rw [← h1, ← h2]; exact norm_add_le _ _
    _ = 3 * |g| * ‖u₀‖ ^ 2 * ‖w‖ := by ring

/-- **Exact remainder bound** (`ε = 1`): `‖g|u₀+w|²(u₀+w) - g|u₀|²u₀‖`
`≤ |g| (3‖u₀‖² + 3‖u₀‖‖w‖ + ‖w‖²) ‖w‖`. -/
theorem norm_gpNonlin_add_sub_le (g : ℝ) (u₀ w : ℂ) :
    ‖gpNonlin g (u₀ + w) - gpNonlin g u₀‖ ≤
      |g| * (3 * ‖u₀‖ ^ 2 + 3 * ‖u₀‖ * ‖w‖ + ‖w‖ ^ 2) * ‖w‖ := by
  have hexp := gpNonlin_add_smul g 1 u₀ w
  simp only [Complex.ofReal_one, one_mul, one_pow] at hexp
  have hq : ‖gpQuad g u₀ w‖ ≤ 3 * |g| * ‖u₀‖ * ‖w‖ ^ 2 := by
    unfold gpQuad
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖2 * (Complex.normSq w : ℂ) * u₀ + conj u₀ * w ^ 2‖ ≤ 3 * ‖u₀‖ * ‖w‖ ^ 2 := by
      calc _ ≤ ‖2 * (Complex.normSq w : ℂ) * u₀‖ + ‖conj u₀ * w ^ 2‖ := norm_add_le _ _
        _ = 2 * ‖w‖ ^ 2 * ‖u₀‖ + ‖u₀‖ * ‖w‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_conj,
            Complex.normSq_eq_norm_sq]
          simp
        _ = 3 * ‖u₀‖ * ‖w‖ ^ 2 := by ring
    calc |g| * ‖2 * (Complex.normSq w : ℂ) * u₀ + conj u₀ * w ^ 2‖
        ≤ |g| * (3 * ‖u₀‖ * ‖w‖ ^ 2) := by gcongr
      _ = 3 * |g| * ‖u₀‖ * ‖w‖ ^ 2 := by ring
  have hc : ‖gpNonlin g w‖ = |g| * ‖w‖ ^ 3 := by
    unfold gpNonlin
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    ring
  rw [hexp]
  calc ‖gpNonlin g u₀ + bogLin g u₀ w + gpQuad g u₀ w + gpNonlin g w - gpNonlin g u₀‖
      = ‖bogLin g u₀ w + gpQuad g u₀ w + gpNonlin g w‖ := by congr 1; ring
    _ ≤ ‖bogLin g u₀ w‖ + ‖gpQuad g u₀ w‖ + ‖gpNonlin g w‖ := norm_add₃_le
    _ ≤ 3 * |g| * ‖u₀‖ ^ 2 * ‖w‖ + 3 * |g| * ‖u₀‖ * ‖w‖ ^ 2 + |g| * ‖w‖ ^ 3 := by
        gcongr
        · exact norm_bogLin_le g u₀ w
        · exact hc.le
    _ = |g| * (3 * ‖u₀‖ ^ 2 + 3 * ‖u₀‖ * ‖w‖ + ‖w‖ ^ 2) * ‖w‖ := by ring

end Nonlinearity

/-! ### Section 2: Exact homogeneous plane waves and the nonlinear chemical potential -/

section PlaneWaves

/-- Unit-amplitude plane wave `e^{i⟨κ, x⟩}` on `ℝ³`. -/
def pw (κ : R3) (x : R3) : ℂ :=
  Complex.exp (Complex.I * (⟪κ, x⟫ : ℂ))

theorem pw_eq_cgoPlaneWave (κ : R3) : pw κ = cgoPlaneWave ⟨κ, 0⟩ := by
  ext x
  simp [pw, cgoPlaneWave, evalR]

theorem norm_pw (κ x : R3) : ‖pw κ x‖ = 1 := by
  unfold pw
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem pw_ne_zero (κ x : R3) : pw κ x ≠ 0 := Complex.exp_ne_zero _

theorem conj_pw (κ x : R3) : conj (pw κ x) = pw (-κ) x := by
  unfold pw
  rw [← Complex.exp_conj]
  congr 1
  simp [inner_neg_left]

theorem pw_mul_pw (κ κ' x : R3) : pw κ x * pw κ' x = pw (κ + κ') x := by
  unfold pw
  rw [← Complex.exp_add, inner_add_left]
  push_cast
  ring_nf

theorem contDiff_pw (κ : R3) : ContDiff ℝ 2 (pw κ) := by
  have hL : pw κ = fun y : R3 =>
      Complex.exp ((Complex.I • Complex.ofRealCLM.comp (innerSL ℝ κ)) y) := by
    ext y; simp [pw, Complex.ofRealCLM_apply]
  rw [hL]
  exact Complex.contDiff_exp.comp (ContinuousLinearMap.contDiff _)

/-- **Exact Laplacian of a plane wave:** `Δ e^{i⟨κ,x⟩} = -‖κ‖² e^{i⟨κ,x⟩}`. -/
theorem laplacian_pw (κ x : R3) : Δ (pw κ) x = -((‖κ‖ ^ 2 : ℝ) : ℂ) * pw κ x := by
  have h := laplacian_cgoPlaneWave ⟨κ, 0⟩ x
  rw [← pw_eq_cgoPlaneWave, cdot_self] at h
  simp only [norm_zero, inner_zero_right] at h
  push_cast at h ⊢
  linear_combination h

/-- Plane-wave condensate `u(x) = a e^{i⟨κ, x⟩}`. -/
def gpPlaneWave (a : ℂ) (κ : R3) (x : R3) : ℂ :=
  a * pw κ x

theorem normSq_gpPlaneWave (a : ℂ) (κ x : R3) :
    Complex.normSq (gpPlaneWave a κ x) = Complex.normSq a := by
  rw [gpPlaneWave, Complex.normSq_mul, Complex.normSq_eq_norm_sq (pw κ x), norm_pw]
  ring

theorem laplacian_const_mul_pw (a : ℂ) (κ x : R3) :
    Δ (fun y => a * pw κ y) x = a * Δ (pw κ) x := by
  have h : (fun y => a * pw κ y) = a • pw κ := by ext y; simp
  rw [h, laplacian_smul a ((contDiff_pw κ).contDiffAt), smul_eq_mul]

/-- Nonlinear chemical potential `μ = ‖κ‖² + V₀ + g₀ |a|²` of the plane wave. -/
def chemPot (V₀ g₀ : ℝ) (a : ℂ) (κ : R3) : ℝ :=
  ‖κ‖ ^ 2 + V₀ + g₀ * Complex.normSq a

/-- **Exact homogeneous GP plane wave:** `-Δu + V₀ u + g₀|u|²u = μ u` pointwise on `ℝ³`. -/
theorem gp_planeWave (V₀ g₀ : ℝ) (a : ℂ) (κ x : R3) :
    -Δ (gpPlaneWave a κ) x + (V₀ : ℂ) * gpPlaneWave a κ x + gpNonlin g₀ (gpPlaneWave a κ x) =
      (chemPot V₀ g₀ a κ : ℂ) * gpPlaneWave a κ x := by
  have hΔ : Δ (gpPlaneWave a κ) x = a * Δ (pw κ) x := laplacian_const_mul_pw a κ x
  rw [hΔ, laplacian_pw, gpNonlin, normSq_gpPlaneWave, chemPot, gpPlaneWave]
  push_cast
  ring

/-- **One amplitude cannot separate `(V₀, g₀)`:** `(V₀, g₀)` and `(V₀ + g₀|a|², 0)` have the
same chemical potential at amplitude `a`. -/
theorem chemPot_ambiguous (V₀ g₀ : ℝ) (a : ℂ) (κ : R3) :
    chemPot V₀ g₀ a κ = chemPot (V₀ + g₀ * Complex.normSq a) 0 a κ := by
  unfold chemPot; ring

/-- The ambiguity is genuine: at a second amplitude with `|b| ≠ |a|` the two media differ. -/
theorem chemPot_ambiguous_ne {g₀ : ℝ} (hg : g₀ ≠ 0) (V₀ : ℝ) {a b : ℂ}
    (hab : Complex.normSq a ≠ Complex.normSq b) (κ : R3) :
    chemPot V₀ g₀ b κ ≠ chemPot (V₀ + g₀ * Complex.normSq a) 0 b κ := by
  unfold chemPot
  intro h
  apply hab
  have : g₀ * (Complex.normSq b - Complex.normSq a) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hg
  · linarith

/-- **Two amplitudes recover `g₀` exactly.** -/
theorem chemPot_recover_g (V₀ g₀ : ℝ) {a₁ a₂ : ℂ} (h : Complex.normSq a₁ ≠ Complex.normSq a₂)
    (κ : R3) :
    g₀ = (chemPot V₀ g₀ a₂ κ - chemPot V₀ g₀ a₁ κ) /
      (Complex.normSq a₂ - Complex.normSq a₁) := by
  have hne : Complex.normSq a₂ - Complex.normSq a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold chemPot
  field_simp
  ring

/-- **Two amplitudes recover `V₀` exactly.** -/
theorem chemPot_recover_V (V₀ g₀ : ℝ) {a₁ a₂ : ℂ} (h : Complex.normSq a₁ ≠ Complex.normSq a₂)
    (κ : R3) :
    V₀ = (Complex.normSq a₂ * chemPot V₀ g₀ a₁ κ - Complex.normSq a₁ * chemPot V₀ g₀ a₂ κ) /
      (Complex.normSq a₂ - Complex.normSq a₁) - ‖κ‖ ^ 2 := by
  have hne : Complex.normSq a₂ - Complex.normSq a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold chemPot
  field_simp
  ring

/-- **Lipschitz stability of the two-amplitude coupling recovery.** -/
theorem abs_g_sub_le (V₀ g₀ V₀' g₀' : ℝ) {a₁ a₂ : ℂ}
    (h : Complex.normSq a₁ ≠ Complex.normSq a₂) (κ : R3) :
    |g₀ - g₀'| ≤ (|chemPot V₀ g₀ a₁ κ - chemPot V₀' g₀' a₁ κ| +
      |chemPot V₀ g₀ a₂ κ - chemPot V₀' g₀' a₂ κ|) /
        |Complex.normSq a₂ - Complex.normSq a₁| := by
  have hne : Complex.normSq a₂ - Complex.normSq a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hpos : 0 < |Complex.normSq a₂ - Complex.normSq a₁| := abs_pos.mpr hne
  have key : g₀ - g₀' = ((chemPot V₀ g₀ a₂ κ - chemPot V₀' g₀' a₂ κ) -
      (chemPot V₀ g₀ a₁ κ - chemPot V₀' g₀' a₁ κ)) /
        (Complex.normSq a₂ - Complex.normSq a₁) := by
    unfold chemPot; field_simp; ring
  rw [key, abs_div]
  gcongr
  calc _ ≤ |chemPot V₀ g₀ a₂ κ - chemPot V₀' g₀' a₂ κ| +
        |chemPot V₀ g₀ a₁ κ - chemPot V₀' g₀' a₁ κ| := abs_sub _ _
    _ = _ := add_comm _ _

end PlaneWaves

/-! ### Section 3: Exact stationary Bogoliubov sidebands of the plane wave -/

section Bogoliubov

/-- Linearised GP operator around the plane wave `a e^{i⟨κ,x⟩}` at energy `μ`:
`w ↦ -Δw + V₀ w + g₀(2|u₀|² w + u₀² w̄) - μ w`. -/
def linGP (V₀ g₀ : ℝ) (a : ℂ) (κ : R3) (μ : ℝ) (w : R3 → ℂ) (x : R3) : ℂ :=
  -Δ w x + (V₀ : ℂ) * w x + bogLin g₀ (gpPlaneWave a κ x) (w x) - (μ : ℂ) * w x

/-- Sideband pair `w = α e^{i⟨κ+p,x⟩} + β e^{i⟨κ-p,x⟩}`. -/
def sideband (α β : ℂ) (κ p : R3) (x : R3) : ℂ :=
  α * pw (κ + p) x + β * pw (κ - p) x

/-- Sideband detuning `D = ‖q‖² - ‖κ‖² + g₀|a|²` for the sideband wavevector `q`. -/
def detuning (g₀ : ℝ) (a : ℂ) (κ q : R3) : ℝ :=
  ‖q‖ ^ 2 - ‖κ‖ ^ 2 + g₀ * Complex.normSq a

theorem laplacian_sideband (α β : ℂ) (κ p x : R3) :
    Δ (sideband α β κ p) x =
      α * Δ (pw (κ + p)) x + β * Δ (pw (κ - p)) x := by
  have h : sideband α β κ p = (fun y => α * pw (κ + p) y) + (fun y => β * pw (κ - p) y) := by
    ext y; simp [sideband]
  have h1 : ContDiffAt ℝ 2 (fun y => α * pw (κ + p) y) x :=
    (contDiff_const.mul (contDiff_pw _)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun y => β * pw (κ - p) y) x :=
    (contDiff_const.mul (contDiff_pw _)).contDiffAt
  rw [h, h1.laplacian_add h2, laplacian_const_mul_pw, laplacian_const_mul_pw]

/-- **Exact action of the linearised GP operator on a sideband pair** (four-wave mixing):
the phase-conjugate term couples `α` to `β̄`. -/
theorem linGP_sideband (V₀ g₀ : ℝ) (a α β : ℂ) (κ p x : R3) :
    linGP V₀ g₀ a κ (chemPot V₀ g₀ a κ) (sideband α β κ p) x =
      ((detuning g₀ a κ (κ + p) : ℂ) * α + (g₀ : ℂ) * a ^ 2 * conj β) * pw (κ + p) x +
        ((detuning g₀ a κ (κ - p) : ℂ) * β + (g₀ : ℂ) * a ^ 2 * conj α) * pw (κ - p) x := by
  have hc1 : pw κ x ^ 2 * conj (pw (κ + p) x) = pw (κ - p) x := by
    rw [conj_pw, sq, pw_mul_pw, pw_mul_pw]; congr 1; abel
  have hc2 : pw κ x ^ 2 * conj (pw (κ - p) x) = pw (κ + p) x := by
    rw [conj_pw, sq, pw_mul_pw, pw_mul_pw]; congr 1; abel
  have hn : (Complex.normSq (gpPlaneWave a κ x) : ℂ) = (Complex.normSq a : ℂ) := by
    rw [normSq_gpPlaneWave]
  have e1 : (a * pw κ x) ^ 2 * (conj α * conj (pw (κ + p) x) + conj β * conj (pw (κ - p) x)) =
      a ^ 2 * conj α * pw (κ - p) x + a ^ 2 * conj β * pw (κ + p) x := by
    linear_combination (a ^ 2 * conj α) * hc1 + (a ^ 2 * conj β) * hc2
  unfold linGP
  rw [laplacian_sideband, laplacian_pw, laplacian_pw]
  simp only [bogLin]
  rw [hn]
  simp only [gpPlaneWave, sideband, map_add, map_mul, chemPot, detuning]
  rw [e1]
  push_cast
  ring

/-- Two plane waves with wavevectors differing by `2p ≠ 0` are linearly independent
as functions on `ℝ³`. -/
theorem pw_indep {κ p : R3} (hp : p ≠ 0) {A B : ℂ}
    (h : ∀ x, A * pw (κ + p) x + B * pw (κ - p) x = 0) : A = 0 ∧ B = 0 := by
  have h0 := h 0
  simp only [pw, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at h0
  have hp2 : (0 : ℝ) < ‖p‖ ^ 2 := by positivity
  set t : ℝ := Real.pi / (2 * ‖p‖ ^ 2) with ht
  have h1 := h (t • p)
  have hsplit : pw (κ + p) (t • p) = pw (κ - p) (t • p) * Complex.exp (Real.pi * Complex.I) := by
    unfold pw
    rw [← Complex.exp_add]
    congr 1
    have : ⟪κ + p, t • p⟫ = ⟪κ - p, t • p⟫ + Real.pi := by
      rw [inner_add_left, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ht]
      field_simp
      ring
    rw [this]; push_cast; ring
  rw [hsplit, Complex.exp_pi_mul_I] at h1
  have hne := pw_ne_zero (κ - p) (t • p)
  have h2 : (B - A) * pw (κ - p) (t • p) = 0 := by linear_combination h1
  have hBA : B - A = 0 := (mul_eq_zero.mp h2).resolve_right hne
  constructor
  · linear_combination h0 / 2 - hBA / 2
  · linear_combination h0 / 2 + hBA / 2

/-- **Bogoliubov sideband equations:** a sideband pair solves the linearised GP equation on all
of `ℝ³` iff `D₊ α + g₀ a² β̄ = 0` and `D₋ β + g₀ a² ᾱ = 0`. -/
theorem linGP_sideband_eq_zero_iff (V₀ g₀ : ℝ) (a α β : ℂ) {κ p : R3} (hp : p ≠ 0) :
    (∀ x, linGP V₀ g₀ a κ (chemPot V₀ g₀ a κ) (sideband α β κ p) x = 0) ↔
      ((detuning g₀ a κ (κ + p) : ℂ) * α + (g₀ : ℂ) * a ^ 2 * conj β = 0 ∧
        (detuning g₀ a κ (κ - p) : ℂ) * β + (g₀ : ℂ) * a ^ 2 * conj α = 0) := by
  constructor
  · intro h
    exact pw_indep hp fun x => by rw [← linGP_sideband]; exact h x
  · rintro ⟨h1, h2⟩ x
    rw [linGP_sideband, h1, h2]; ring

/-- **Existence of a nonzero stationary sideband ⇔ Bogoliubov determinant condition**
`D₊ D₋ = g₀² |a|⁴` (for `g₀ ≠ 0`, `a ≠ 0`, `p ≠ 0`). -/
theorem exists_sideband_iff (V₀ : ℝ) {g₀ : ℝ} (hg : g₀ ≠ 0) {a : ℂ} (ha : a ≠ 0) {κ p : R3}
    (hp : p ≠ 0) :
    (∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ x, linGP V₀ g₀ a κ (chemPot V₀ g₀ a κ) (sideband α β κ p) x = 0) ↔
      detuning g₀ a κ (κ + p) * detuning g₀ a κ (κ - p) = g₀ ^ 2 * Complex.normSq a ^ 2 := by
  set Dp := detuning g₀ a κ (κ + p)
  set Dm := detuning g₀ a κ (κ - p)
  have hga : (g₀ : ℂ) * a ^ 2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hg) (pow_ne_zero 2 ha)
  have hnorm : (a ^ 2) * conj (a ^ 2) = ((Complex.normSq a ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, map_pow]
  constructor
  · rintro ⟨α, β, hne, h⟩
    obtain ⟨h1, h2⟩ := (linGP_sideband_eq_zero_iff V₀ g₀ a α β hp).mp h
    have h2c : (Dm : ℂ) * conj β + (g₀ : ℂ) * conj (a ^ 2) * α = 0 := by
      have := congrArg conj h2
      simpa [map_add, map_mul, Complex.conj_ofReal] using this
    have hα : α ≠ 0 := by
      rintro rfl
      have hβ : conj β = 0 := by
        have : (g₀ : ℂ) * a ^ 2 * conj β = 0 := by simpa using h1
        exact (mul_eq_zero.mp this).resolve_left hga
      rcases hne with hne | hne
      · exact hne rfl
      · exact hne (by simpa using hβ)
    have key : α * (((Dp * Dm : ℝ) : ℂ) - ((g₀ ^ 2 * Complex.normSq a ^ 2 : ℝ) : ℂ)) = 0 := by
      have e : ((g₀ ^ 2 * Complex.normSq a ^ 2 : ℝ) : ℂ) =
          (g₀ : ℂ) ^ 2 * (a ^ 2 * conj (a ^ 2)) := by rw [hnorm]; push_cast; ring
      rw [e]; push_cast
      linear_combination (Dm : ℂ) * h1 - (g₀ : ℂ) * a ^ 2 * h2c
    have := (mul_eq_zero.mp key).resolve_left hα
    exact_mod_cast sub_eq_zero.mp this
  · intro hdet
    refine ⟨(g₀ : ℂ) * a ^ 2, -(Dp : ℂ), Or.inl hga, ?_⟩
    rw [linGP_sideband_eq_zero_iff V₀ g₀ a _ _ hp]
    refine ⟨by simp [Complex.conj_ofReal]; ring, ?_⟩
    have hdetC : (Dp : ℂ) * Dm = (g₀ : ℂ) ^ 2 * (a ^ 2 * conj (a ^ 2)) := by
      rw [hnorm]; exact_mod_cast hdet
    simp only [map_mul, Complex.conj_ofReal]
    linear_combination -hdetC

/-- Transverse sidebands (`⟪κ, p⟫ = 0`) have equal detunings `‖p‖² + g₀ |a|²`. -/
theorem detuning_transverse (g₀ : ℝ) (a : ℂ) {κ p : R3} (h : ⟪κ, p⟫ = 0) :
    detuning g₀ a κ (κ + p) = ‖p‖ ^ 2 + g₀ * Complex.normSq a ∧
      detuning g₀ a κ (κ - p) = ‖p‖ ^ 2 + g₀ * Complex.normSq a := by
  unfold detuning
  constructor
  · rw [norm_add_sq_real, h]; ring
  · rw [norm_sub_sq_real, h]; ring

/-- **Transverse stationary sidebands ⇔ modulational wavenumber** `‖p‖² = -2 g₀ |a|²`. -/
theorem exists_transverse_sideband_iff (V₀ : ℝ) {g₀ : ℝ} (hg : g₀ ≠ 0) {a : ℂ} (ha : a ≠ 0)
    {κ p : R3} (hp : p ≠ 0) (hκp : ⟪κ, p⟫ = 0) :
    (∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ x, linGP V₀ g₀ a κ (chemPot V₀ g₀ a κ) (sideband α β κ p) x = 0) ↔
      ‖p‖ ^ 2 = -2 * g₀ * Complex.normSq a := by
  rw [exists_sideband_iff V₀ hg ha hp, (detuning_transverse g₀ a hκp).1,
    (detuning_transverse g₀ a hκp).2]
  have hp2 : 0 < ‖p‖ ^ 2 := by positivity
  constructor
  · intro h
    have : ‖p‖ ^ 2 * (‖p‖ ^ 2 + 2 * g₀ * Complex.normSq a) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hp2.ne'
    · linarith
  · intro h; rw [h]; ring

/-- **Repulsive condensates have no transverse stationary sideband** (`g₀ > 0`). -/
theorem no_transverse_sideband_of_repulsive (V₀ : ℝ) {g₀ : ℝ} (hg : 0 < g₀) {a : ℂ}
    (ha : a ≠ 0) {κ p : R3} (hp : p ≠ 0) (hκp : ⟪κ, p⟫ = 0) :
    ¬ ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ x, linGP V₀ g₀ a κ (chemPot V₀ g₀ a κ) (sideband α β κ p) x = 0 := by
  rw [exists_transverse_sideband_iff V₀ hg.ne' ha hp hκp]
  have hp2 : 0 < ‖p‖ ^ 2 := by positivity
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  nlinarith

/-- **Coupling recovery from an observed transverse sideband:** `g₀ = -‖p‖² / (2|a|²)`. -/
theorem recover_g_of_sideband (V₀ : ℝ) {g₀ : ℝ} (hg : g₀ ≠ 0) {a : ℂ} (ha : a ≠ 0)
    {κ p : R3} (hp : p ≠ 0) (hκp : ⟪κ, p⟫ = 0)
    (hex : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ x, linGP V₀ g₀ a κ (chemPot V₀ g₀ a κ) (sideband α β κ p) x = 0) :
    g₀ = -‖p‖ ^ 2 / (2 * Complex.normSq a) := by
  have h := (exists_transverse_sideband_iff V₀ hg ha hp hκp).mp hex
  have hn : Complex.normSq a ≠ 0 := (Complex.normSq_pos.mpr ha).ne'
  rw [h]; field_simp

end Bogoliubov

/-! ### Section 4: First-order Born far-field data for compactly supported `(V, g)` -/

section BornData

/-- **Exact GP far-field datum** of a field `u` on the support `X`, i.e. the far-field functional
of the Lippmann–Schwinger source `(V + g|u|²) u` in direction `ω`:
`-(1/4π) ∫_X e^{-ik⟨y,ω⟩} (V(y) u(y) + g(y)|u(y)|² u(y)) dy`. -/
def gpFar (X : Set R3) (k : ℝ) (ω : R3) (V g : R3 → ℝ) (u : R3 → ℂ) : ℂ :=
  -((1 / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      ((V y : ℂ) * u y + gpNonlin (g y) (u y))

/-- Incident condensate `a e^{ik⟨x,θ⟩}`. -/
def incident (a : ℂ) (k : ℝ) (θ : R3) (y : R3) : ℂ :=
  a * planeWaveFun k θ y

/-- **First-order Born datum at amplitude `a`:** the exact datum evaluated at the incident field. -/
def gpBorn (X : Set R3) (k : ℝ) (θ ω : R3) (a : ℂ) (V g : R3 → ℝ) : ℂ :=
  gpFar X k ω V g (incident a k θ)

/-- Complexified restriction `1_X f`. -/
def fX (X : Set R3) (f : R3 → ℝ) : R3 → ℂ :=
  X.indicator fun x => (f x : ℂ)

/-- Momentum transfer `(k / 2π) (ω - θ)`. -/
def transfer (k : ℝ) (θ ω : R3) : R3 :=
  (k / (2 * Real.pi)) • (ω - θ)

/-- Demodulation phase `e^{-ik⟨y,ω⟩} e^{ik⟨y,θ⟩}`. -/
def phase (k : ℝ) (θ ω : R3) (y : R3) : ℂ :=
  Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * planeWaveFun k θ y

theorem norm_phase (k : ℝ) (θ ω y : R3) : ‖phase k θ ω y‖ = 1 := by
  unfold phase
  rw [norm_mul, norm_planeWaveFun, mul_one]
  have harg : -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase (k : ℝ) (θ ω : R3) : Continuous (phase k θ ω) := by
  unfold phase
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).neg).mul
    (continuous_planeWaveFun k θ)

theorem integrableOn_phase_mul {X : Set R3} {f : R3 → ℝ} (hf : IntegrableOn f X) (k : ℝ)
    (θ ω : R3) : IntegrableOn (fun y => phase k θ ω y * (f y : ℂ)) X :=
  Integrable.bdd_mul (c := 1) hf.ofReal (continuous_phase k θ ω).aestronglyMeasurable
    (Eventually.of_forall fun y => (norm_phase k θ ω y).le)

/-- **Fourier diffraction identity on `X`:**
`∫_X e^{-ik⟨y,ω⟩} e^{ik⟨y,θ⟩} f(y) dy = 𝓕(1_X f)((k/2π)(ω - θ))`. -/
theorem integral_phase_eq_fourier {X : Set R3} (hX : MeasurableSet X) (f : R3 → ℝ) (k : ℝ)
    (θ ω : R3) :
    ∫ y in X, phase k θ ω y * (f y : ℂ) = 𝓕 (fX X f) (transfer k θ ω) := by
  rw [Real.fourier_eq, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [fX, Set.indicator_of_mem hx, phase, planeWaveFun, transfer, Circle.smul_def,
      smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← Complex.exp_add]
    congr 2
    rw [inner_sub_right]
    push_cast
    field_simp
    ring
  · simp [fX, Set.indicator_of_notMem hx]

/-- Pointwise Born source at amplitude `a`: `|a e^{ik⟨y,θ⟩}|² = |a|²`. -/
theorem born_integrand (k : ℝ) (θ ω : R3) (a : ℂ) (V g : R3 → ℝ) (y : R3) :
    Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        ((V y : ℂ) * incident a k θ y + gpNonlin (g y) (incident a k θ y)) =
      a * (phase k θ ω y * (V y : ℂ)) +
        a * (Complex.normSq a : ℂ) * (phase k θ ω y * (g y : ℂ)) := by
  have hn : Complex.normSq (a * planeWaveFun k θ y) = Complex.normSq a := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (planeWaveFun k θ y),
      norm_planeWaveFun]
    ring
  simp only [gpNonlin, incident, phase, hn]
  ring

/-- **Born far-field data = Fourier data of `(V, g)`:**
`gpBorn = -(a/4π) (𝓕(1_X V) + |a|² 𝓕(1_X g))((k/2π)(ω - θ))`. -/
theorem gpBorn_eq_fourier {X : Set R3} (hX : MeasurableSet X) {V g : R3 → ℝ}
    (hV : IntegrableOn V X) (hg : IntegrableOn g X) (k : ℝ) (θ ω : R3) (a : ℂ) :
    gpBorn X k θ ω a V g = -((1 / (4 * Real.pi) : ℝ) : ℂ) * a *
      (𝓕 (fX X V) (transfer k θ ω) + (Complex.normSq a : ℂ) * 𝓕 (fX X g) (transfer k θ ω)) := by
  unfold gpBorn gpFar
  simp_rw [born_integrand]
  rw [integral_add ((integrableOn_phase_mul hV k θ ω).const_mul a)
      ((integrableOn_phase_mul hg k θ ω).const_mul _),
    integral_const_mul, integral_const_mul, integral_phase_eq_fourier hX,
    integral_phase_eq_fourier hX]
  ring

/-- **One-amplitude Born ambiguity:** at amplitude `a`, `(V, g)` and `(V + |a|² g, 0)` give
identical Born data for every `k`, `θ`, `ω` (no integrability needed). -/
theorem gpBorn_ambiguous (X : Set R3) (k : ℝ) (θ ω : R3) (a : ℂ) (V g : R3 → ℝ) :
    gpBorn X k θ ω a V g =
      gpBorn X k θ ω a (fun y => V y + g y * Complex.normSq a) (fun _ => 0) := by
  unfold gpBorn gpFar
  congr 2
  funext y
  rw [born_integrand, born_integrand k θ ω a (fun y => V y + g y * Complex.normSq a)
    (fun _ => 0) y]
  push_cast
  ring

/-- Normalised Born datum `-(4π / a) d`. -/
def normData (a d : ℂ) : ℂ :=
  -((4 * Real.pi : ℝ) : ℂ) / a * d

theorem normData_gpBorn {X : Set R3} (hX : MeasurableSet X) {V g : R3 → ℝ}
    (hV : IntegrableOn V X) (hg : IntegrableOn g X) (k : ℝ) (θ ω : R3) {a : ℂ} (ha : a ≠ 0) :
    normData a (gpBorn X k θ ω a V g) =
      𝓕 (fX X V) (transfer k θ ω) + (Complex.normSq a : ℂ) * 𝓕 (fX X g) (transfer k θ ω) := by
  rw [normData, gpBorn_eq_fourier hX hV hg]
  have hpi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
  push_cast at hpi ⊢
  field_simp

/-- Two-amplitude estimator of `𝓕(1_X g)` from data `d₁`, `d₂` at `a₁`, `a₂`. -/
def twoAmpG (a₁ a₂ d₁ d₂ : ℂ) : ℂ :=
  (normData a₂ d₂ - normData a₁ d₁) / ((Complex.normSq a₂ : ℂ) - Complex.normSq a₁)

/-- Two-amplitude estimator of `𝓕(1_X V)`. -/
def twoAmpV (a₁ a₂ d₁ d₂ : ℂ) : ℂ :=
  ((Complex.normSq a₂ : ℂ) * normData a₁ d₁ - (Complex.normSq a₁ : ℂ) * normData a₂ d₂) /
    ((Complex.normSq a₂ : ℂ) - Complex.normSq a₁)

private theorem normSq_sub_ne {a₁ a₂ : ℂ} (h : Complex.normSq a₁ ≠ Complex.normSq a₂) :
    (Complex.normSq a₂ : ℂ) - Complex.normSq a₁ ≠ 0 := by
  rw [sub_ne_zero]; exact_mod_cast (Ne.symm h)

/-- **Exact two-amplitude separation of `g`.** -/
theorem twoAmp_fourier_g {X : Set R3} (hX : MeasurableSet X) {V g : R3 → ℝ}
    (hV : IntegrableOn V X) (hg : IntegrableOn g X) (k : ℝ) (θ ω : R3) {a₁ a₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (h : Complex.normSq a₁ ≠ Complex.normSq a₂) :
    twoAmpG a₁ a₂ (gpBorn X k θ ω a₁ V g) (gpBorn X k θ ω a₂ V g) =
      𝓕 (fX X g) (transfer k θ ω) := by
  rw [twoAmpG, normData_gpBorn hX hV hg k θ ω ha₁, normData_gpBorn hX hV hg k θ ω ha₂]
  field_simp [normSq_sub_ne h]
  ring

/-- **Exact two-amplitude separation of `V`.** -/
theorem twoAmp_fourier_V {X : Set R3} (hX : MeasurableSet X) {V g : R3 → ℝ}
    (hV : IntegrableOn V X) (hg : IntegrableOn g X) (k : ℝ) (θ ω : R3) {a₁ a₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (h : Complex.normSq a₁ ≠ Complex.normSq a₂) :
    twoAmpV a₁ a₂ (gpBorn X k θ ω a₁ V g) (gpBorn X k θ ω a₂ V g) =
      𝓕 (fX X V) (transfer k θ ω) := by
  rw [twoAmpV, normData_gpBorn hX hV hg k θ ω ha₁, normData_gpBorn hX hV hg k θ ω ha₂]
  field_simp [normSq_sub_ne h]
  ring

/-- **Noisy two-amplitude stability for `g`:** with `‖dᵢ - gpBorn(aᵢ)‖ ≤ δᵢ`,
`‖twoAmpG - 𝓕(1_X g)‖ ≤ 4π (δ₁/‖a₁‖ + δ₂/‖a₂‖) / ||a₂|² - |a₁|²|`. -/
theorem norm_twoAmpG_sub_le {X : Set R3} (hX : MeasurableSet X) {V g : R3 → ℝ}
    (hV : IntegrableOn V X) (hg : IntegrableOn g X) (k : ℝ) (θ ω : R3) {a₁ a₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (h : Complex.normSq a₁ ≠ Complex.normSq a₂)
    {d₁ d₂ : ℂ} {δ₁ δ₂ : ℝ} (hd₁ : ‖d₁ - gpBorn X k θ ω a₁ V g‖ ≤ δ₁)
    (hd₂ : ‖d₂ - gpBorn X k θ ω a₂ V g‖ ≤ δ₂) :
    ‖twoAmpG a₁ a₂ d₁ d₂ - 𝓕 (fX X g) (transfer k θ ω)‖ ≤
      4 * Real.pi * (δ₁ / ‖a₁‖ + δ₂ / ‖a₂‖) /
        |Complex.normSq a₂ - Complex.normSq a₁| := by
  rw [← twoAmp_fourier_g hX hV hg k θ ω ha₁ ha₂ h]
  have hD := normSq_sub_ne h
  have hdiff : twoAmpG a₁ a₂ d₁ d₂ -
      twoAmpG a₁ a₂ (gpBorn X k θ ω a₁ V g) (gpBorn X k θ ω a₂ V g) =
        (normData a₂ (d₂ - gpBorn X k θ ω a₂ V g) - normData a₁ (d₁ - gpBorn X k θ ω a₁ V g)) /
          ((Complex.normSq a₂ : ℂ) - Complex.normSq a₁) := by
    simp only [twoAmpG, normData]
    field_simp
    ring
  have hnd : ∀ (a e : ℂ), a ≠ 0 → ‖normData a e‖ = 4 * Real.pi * ‖e‖ / ‖a‖ := by
    intro a e ha
    rw [normData, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    ring
  have hden : ‖(Complex.normSq a₂ : ℂ) - Complex.normSq a₁‖ =
      |Complex.normSq a₂ - Complex.normSq a₁| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < |Complex.normSq a₂ - Complex.normSq a₁| := by
    rw [← hden]; exact norm_pos_iff.mpr hD
  have ha₁' : 0 < ‖a₁‖ := norm_pos_iff.mpr ha₁
  have ha₂' : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂
  rw [hdiff, norm_div, hden]
  gcongr
  calc ‖normData a₂ (d₂ - gpBorn X k θ ω a₂ V g) - normData a₁ (d₁ - gpBorn X k θ ω a₁ V g)‖
      ≤ ‖normData a₂ (d₂ - gpBorn X k θ ω a₂ V g)‖ +
          ‖normData a₁ (d₁ - gpBorn X k θ ω a₁ V g)‖ := norm_sub_le _ _
    _ = 4 * Real.pi * ‖d₂ - gpBorn X k θ ω a₂ V g‖ / ‖a₂‖ +
          4 * Real.pi * ‖d₁ - gpBorn X k θ ω a₁ V g‖ / ‖a₁‖ := by
        rw [hnd _ _ ha₂, hnd _ _ ha₁]
    _ ≤ 4 * Real.pi * δ₂ / ‖a₂‖ + 4 * Real.pi * δ₁ / ‖a₁‖ := by gcongr
    _ = 4 * Real.pi * (δ₁ / ‖a₁‖ + δ₂ / ‖a₂‖) := by ring

/-- **Exact Born remainder for an assumed GP field:** if `u` is any field with
`‖u - a e^{ik⟨·,θ⟩}‖ ≤ s` on `X` (e.g. a GP solution, whose existence is assumed), then
`‖gpFar(u) - gpBorn‖ ≤ (1/4π) ∫_X (|V| + |g| (3|a|² + 3|a|s + s²)) s`. -/
theorem norm_gpFar_sub_born_le {X : Set R3} {V g : R3 → ℝ} (hV : IntegrableOn V X)
    (hg : IntegrableOn g X) (k : ℝ) (θ ω : R3) (a : ℂ) {u : R3 → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hu : ∀ y ∈ X, ‖u y - incident a k θ y‖ ≤ s)
    (hint : IntegrableOn (fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      ((V y : ℂ) * u y + gpNonlin (g y) (u y))) X) (hX : MeasurableSet X) :
    ‖gpFar X k ω V g u - gpBorn X k θ ω a V g‖ ≤
      (1 / (4 * Real.pi)) *
        ∫ y in X, (|V y| + |g y| * (3 * ‖a‖ ^ 2 + 3 * ‖a‖ * s + s ^ 2)) * s := by
  have hB : IntegrableOn (fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      ((V y : ℂ) * incident a k θ y + gpNonlin (g y) (incident a k θ y))) X := by
    simp_rw [born_integrand]
    exact ((integrableOn_phase_mul hV k θ ω).const_mul a).add
      ((integrableOn_phase_mul hg k θ ω).const_mul _)
  have hbound : IntegrableOn
      (fun y => (|V y| + |g y| * (3 * ‖a‖ ^ 2 + 3 * ‖a‖ * s + s ^ 2)) * s) X :=
    ((hV.abs.add (hg.abs.mul_const _)).mul_const s)
  unfold gpBorn gpFar
  rw [← mul_sub, ← integral_sub hint hB, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi))]
  gcongr
  refine norm_integral_le_of_norm_le hbound ?_
  refine (ae_restrict_iff' hX).mpr (Eventually.of_forall fun y hy => ?_)
  have hw := hu y hy
  have hin : ‖incident a k θ y‖ = ‖a‖ := by rw [incident, norm_mul, norm_planeWaveFun, mul_one]
  have hexp : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
    have harg : -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) =
        ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  set w := u y - incident a k θ y with hwdef
  have hu' : u y = incident a k θ y + w := by rw [hwdef]; ring
  rw [← mul_sub, norm_mul, hexp, one_mul, hu']
  have hN := norm_gpNonlin_add_sub_le (g y) (incident a k θ y) w
  rw [hin] at hN
  have hsplit : (V y : ℂ) * (incident a k θ y + w) + gpNonlin (g y) (incident a k θ y + w) -
      ((V y : ℂ) * incident a k θ y + gpNonlin (g y) (incident a k θ y)) =
        (V y : ℂ) * w + (gpNonlin (g y) (incident a k θ y + w) -
          gpNonlin (g y) (incident a k θ y)) := by ring
  rw [hsplit]
  have hVw : ‖(V y : ℂ) * w‖ ≤ |V y| * s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have hN' : |g y| * (3 * ‖a‖ ^ 2 + 3 * ‖a‖ * ‖w‖ + ‖w‖ ^ 2) * ‖w‖ ≤
      |g y| * (3 * ‖a‖ ^ 2 + 3 * ‖a‖ * s + s ^ 2) * s := by gcongr
  calc _ ≤ ‖(V y : ℂ) * w‖ + ‖gpNonlin (g y) (incident a k θ y + w) -
        gpNonlin (g y) (incident a k θ y)‖ := norm_add_le _ _
    _ ≤ |V y| * s + |g y| * (3 * ‖a‖ ^ 2 + 3 * ‖a‖ * s + s ^ 2) * s := by
        gcongr; exact hN.trans hN'
    _ = _ := by ring

end BornData

/-! ### Section 5: Two-amplitude uniqueness and a nonvacuity witness -/

section Uniqueness

/-- Every momentum transfer is reached by unit directions `θ`, `ω` and some `k > 0`. -/
theorem exists_transfer (q : R3) :
    ∃ k : ℝ, 0 < k ∧ ∃ θ ω : R3, ‖θ‖ = 1 ∧ ‖ω‖ = 1 ∧ transfer k θ ω = q := by
  by_cases hq : q = 0
  · refine ⟨1, one_pos, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, by simp, by simp, ?_⟩
    simp [transfer, hq]
  · have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    refine ⟨Real.pi * ‖q‖, by positivity, -(‖q‖⁻¹ • q), ‖q‖⁻¹ • q, ?_, ?_, ?_⟩
    · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · unfold transfer
      rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul]
      have : Real.pi * ‖q‖ / (2 * Real.pi) * 2 * ‖q‖⁻¹ = 1 := by
        field_simp
      rw [this, one_smul]

/-- `L¹ ∩ L²` Fourier injectivity on `ℝ³`. -/
theorem ae_eq_of_fourier_eq {f f' : R3 → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf'₁ : Integrable f' volume) (hf'₂ : MemLp f' 2 volume) (h : 𝓕 f = 𝓕 f') :
    f =ᵐ[volume] f' := by
  have e1 := fourier_ae_eq_L2_R3 hf₁ hf₂
  have e2 := fourier_ae_eq_L2_R3 hf'₁ hf'₂
  have hL : 𝓕 (hf₂.toLp f) = 𝓕 (hf'₂.toLp f') := by
    apply Lp.ext
    rw [h] at e1
    exact e1.symm.trans e2
  have hinj : hf₂.toLp f = hf'₂.toLp f' :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective hL
  have h1 := hf₂.coeFn_toLp
  have h2 := hf'₂.coeFn_toLp
  rw [hinj] at h1
  exact h1.symm.trans h2

/-- **Two-amplitude Born uniqueness of `(V, g)`:** if Born data at two amplitudes with
`|a₁| ≠ |a₂|` agree for all `k > 0` and all unit `θ`, `ω`, then `1_X V = 1_X V'` and
`1_X g = 1_X g'` almost everywhere (for `L¹ ∩ L²` restrictions). -/
theorem twoAmp_unique {X : Set R3} (hX : MeasurableSet X) {V g V' g' : R3 → ℝ}
    (hV : IntegrableOn V X) (hg : IntegrableOn g X) (hV' : IntegrableOn V' X)
    (hg' : IntegrableOn g' X) (hV₂ : MemLp (fX X V) 2 volume) (hg₂ : MemLp (fX X g) 2 volume)
    (hV'₂ : MemLp (fX X V') 2 volume) (hg'₂ : MemLp (fX X g') 2 volume) {a₁ a₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (h : Complex.normSq a₁ ≠ Complex.normSq a₂)
    (hdata : ∀ k : ℝ, 0 < k → ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      gpBorn X k θ ω a₁ V g = gpBorn X k θ ω a₁ V' g' ∧
        gpBorn X k θ ω a₂ V g = gpBorn X k θ ω a₂ V' g') :
    fX X V =ᵐ[volume] fX X V' ∧ fX X g =ᵐ[volume] fX X g' := by
  have hFg : 𝓕 (fX X g) = 𝓕 (fX X g') := by
    funext q
    obtain ⟨k, hk, θ, ω, hθ, hω, rfl⟩ := exists_transfer q
    obtain ⟨d1, d2⟩ := hdata k hk θ ω hθ hω
    rw [← twoAmp_fourier_g hX hV hg k θ ω ha₁ ha₂ h, ← twoAmp_fourier_g hX hV' hg' k θ ω ha₁ ha₂ h,
      d1, d2]
  have hFV : 𝓕 (fX X V) = 𝓕 (fX X V') := by
    funext q
    obtain ⟨k, hk, θ, ω, hθ, hω, rfl⟩ := exists_transfer q
    obtain ⟨d1, d2⟩ := hdata k hk θ ω hθ hω
    rw [← twoAmp_fourier_V hX hV hg k θ ω ha₁ ha₂ h, ← twoAmp_fourier_V hX hV' hg' k θ ω ha₁ ha₂ h,
      d1, d2]
  have hi : ∀ {f : R3 → ℝ}, IntegrableOn f X → Integrable (fX X f) volume := fun hf =>
    (integrable_indicator_iff hX).mpr hf.ofReal
  exact ⟨ae_eq_of_fourier_eq (hi hV) hV₂ (hi hV') hV'₂ hFV,
    ae_eq_of_fourier_eq (hi hg) hg₂ (hi hg') hg'₂ hFg⟩

/-- Forward-direction (`ω = θ`) Born datum: `-(a/4π) ∫_X (V + |a|² g)`. -/
theorem gpBorn_forward {X : Set R3} (hX : MeasurableSet X) {V g : R3 → ℝ}
    (hV : IntegrableOn V X) (hg : IntegrableOn g X) (k : ℝ) (θ : R3) (a : ℂ) :
    gpBorn X k θ θ a V g = -((1 / (4 * Real.pi) : ℝ) : ℂ) * a *
      ((∫ y in X, (V y : ℂ)) + (Complex.normSq a : ℂ) * ∫ y in X, (g y : ℂ)) := by
  have h0 : transfer k θ θ = 0 := by simp [transfer]
  have hF : ∀ f : R3 → ℝ, 𝓕 (fX X f) 0 = ∫ y in X, (f y : ℂ) := by
    intro f
    rw [Real.fourier_eq]
    simp only [inner_zero_right, neg_zero, Real.fourierChar_apply, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, Circle.smul_def]
    rw [← integral_indicator hX]
    simp [fX]
  rw [gpBorn_eq_fourier hX hV hg, h0, hF, hF]

/-- **Nonvacuity witness (two amplitudes are necessary):** on the unit ball, the pure coupling
`(V, g) = (0, 1)` and the pure potential `(|a|², 0)` have identical Born data at amplitude `a`
for every `k`, `θ`, `ω`, yet their forward data differ at any amplitude `b` with `|b| ≠ |a|`,
`b ≠ 0`. -/
theorem twoAmp_witness {a b : ℂ} (hb : b ≠ 0) (hab : Complex.normSq a ≠ Complex.normSq b) :
    (∀ (k : ℝ) (θ ω : R3), gpBorn (closedBall 0 1) k θ ω a (fun _ => 0) (fun _ => 1) =
        gpBorn (closedBall 0 1) k θ ω a (fun _ => Complex.normSq a) (fun _ => 0)) ∧
      ∀ (k : ℝ) (θ : R3), gpBorn (closedBall 0 1) k θ θ b (fun _ => 0) (fun _ => 1) ≠
        gpBorn (closedBall 0 1) k θ θ b (fun _ => Complex.normSq a) (fun _ => 0) := by
  constructor
  · intro k θ ω
    rw [gpBorn_ambiguous]
    simp
  · intro k θ
    have hX : MeasurableSet (closedBall (0 : R3) 1) := measurableSet_closedBall
    have hfin : volume (closedBall (0 : R3) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hc : ∀ c : ℝ, IntegrableOn (fun _ : R3 => c) (closedBall 0 1) := fun c =>
      integrableOn_const hfin
    rw [gpBorn_forward hX (hc 0) (hc 1), gpBorn_forward hX (hc _) (hc 0)]
    simp only [Complex.ofReal_zero, integral_zero, Complex.ofReal_one, integral_const,
      zero_add, mul_zero, add_zero]
    have hvol : 0 < (volume.restrict (closedBall (0 : R3) 1)).real Set.univ := by
      rw [measureReal_restrict_apply_univ]
      exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' hfin
    intro heq
    have hpi : ((1 / (4 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (1 / (4 * Real.pi) : ℝ) ≠ 0)
    have h1 : (Complex.normSq b : ℂ) * ((volume.restrict (closedBall (0 : R3) 1)).real Set.univ) =
        (volume.restrict (closedBall (0 : R3) 1)).real Set.univ • (Complex.normSq a : ℂ) := by
      have := mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hpi) hb) heq
      simpa [Complex.real_smul, mul_comm] using this
    rw [Complex.real_smul] at h1
    have h2 : (Complex.normSq b : ℂ) = Complex.normSq a := by
      have hv : ((volume.restrict (closedBall (0 : R3) 1)).real Set.univ : ℂ) ≠ 0 := by
        exact_mod_cast hvol.ne'
      rw [mul_comm] at h1
      exact mul_left_cancel₀ hv h1
    exact hab (by exact_mod_cast h2.symm)

end Uniqueness

end MathlibExt.Analysis.Scattering.GrossPitaevskiiNLSTomography3D
