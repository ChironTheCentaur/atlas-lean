/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.WesterveltHelmholtzIncreasingStability3D
public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D

/-!
# Track I Rung 2: Unweighted Disjoint Opposite-Face (`F_+ × F_-`) 3D Time-Harmonic
# Westervelt Increasing Stability, Uniform Hybrid Stability, and Zero-`C¹` Uniqueness

This file establishes **100% unweighted** global `H⁻¹(Q_L)` wavenumber-increasing stability,
low-frequency evanescent `O((log log(1/δ))^{-1/5})` stability, uniform low-to-high frequency
hybrid increasing stability, **zero-`C¹` uniqueness** (requiring only `Continuous a, b` at any
single spectral-gap wavenumber `k > 0`), and a concrete non-vacuous 3D ultrasound witness for
the quasilinear time-harmonic Westervelt equation
$$-(1 - a(x)\, u)\, \Delta u - k^2 u = 0 \quad \text{on } Q_L = (-L/2, L/2)^3$$
from **disjoint opposite single-face (`F_+ × F_-`)** weak-`H¹` Dirichlet-to-Neumann data:
- Dirichlet excitation supported strictly on the single top face `F_+ = {x_0 = +L/2}`
  (`VanishesOffTopFace L g`),
- Weak conormal Neumann readout paired strictly against tests supported on the **disjoint
  opposite single bottom face** `F_- = {x_0 = -L/2}` (`VanishesOffBotFace L h`).

Compared with `WesterveltHelmholtzIncreasingStability3D` (same-side `Γ × Γ` on 5 faces, requiring
an interior cutoff `η > 0` for unweighted stability and `ContDiff ℝ 1` + `k ≥ π / L` for
uniqueness), this module removes BOTH the same-side overlap AND the interior cutoff `η > 0`
(and removes `ContDiff ℝ 1` and `k ≥ π / L` completely from uniqueness!).

## Main Results

1. `disjointFace_westervelt_propagating_increasing_stability_3D`:
   Unweighted `O((1 + k)¹⁰ δ^{1/3} + k^{-1/5})` high-frequency increasing stability on `F_+ × F_-`
   for all `k ≥ π / L` and `0 < δ ≤ 1`.
2. `disjointFace_westervelt_evanescent_stability_3D`:
   Unweighted `O((1 + k)^{1/5} / (log log(1/δ))^{1/5})` stability on `F_+ × F_-` uniformly for
   all `k ≥ k_min > 0` and `0 < δ ≤ 1/27` (valid even below the first waveguide cutoff `k < π / L`).
3. `disjointFace_westervelt_hybrid_increasing_stability_3D`:
   Unweighted uniform hybrid increasing stability
   `C₁ (1 + k)¹⁰ δ^{1/3} + C₃ / (k^{1/5} + (log log(1/δ))^{1/5})` across all `k ≥ π / L` and
   `0 < δ ≤ 1/27`.
4. `disjointFace_westervelt_uniqueness_3D`:
   Zero-`C¹` uniqueness (`Continuous a`, `Continuous b` only) from identical `F_+ × F_-`
   weak-`H¹` Westervelt DtN maps at ANY single spectral-gap wavenumber `k > 0`.
5. `concrete_disjointFace_westervelt_ultrasound_witness_3D`:
   Non-vacuous 3D ultrasound witness (`a = slBump3D` vs `b = 0` on `Q_1`) for EVERY `M : ℕ`
   (`k_M = halfIntWavenumber 1 M ≥ π √M`), certifying exact PDE equivalence, realizable `F_+`
   weak-`H¹` solution with uniform ellipticity `1 - a u ≥ 1/2`, and nonzero `F_+ × F_-` DtN
   separation.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology Polynomial
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.PartialDataNonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.WesterveltHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering.DisjointFaceWesterveltHelmholtzIncreasingStability3D

private abbrev R3 := Rd 3

private lemma westerveltRadius_le_one {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) :
    westerveltRadius L M_a k ≤ 1 := by
  unfold westerveltRadius
  have hG := helmGreenSupConst_nonneg L hk
  have hden : (1 : ℝ) ≤ 40 * (helmGreenSupConst L k * k ^ 2 * M_a + M_a + 1) := by
    nlinarith [mul_nonneg (mul_nonneg hG (sq_nonneg k)) hMa]
  rw [div_le_one (by linarith)]
  exact hden

private lemma dfWest_helmOpR_smul {k : ℝ} (c : ℝ) {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) (x : R3) :
    helmOpR k (fun y => c * u y) x = c * helmOpR k u x := by
  have hdir : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun z => c * u z)) x =
      c * dirDerivR b3 j (dirDerivR b3 j u) x := fun j => by
    have hd1 : dirDerivR b3 j (fun z => c * u z) = fun z => c * dirDerivR b3 j u z := by
      ext z; unfold dirDerivR
      have hfd := (hu.differentiable (by norm_num) z).hasFDerivAt.const_mul c
      rw [hfd.fderiv]; simp
    rw [hd1]
    have hcd1 : ContDiff ℝ 1 (dirDerivR b3 j u) := by
      unfold dirDerivR
      exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp (hu.fderiv_right (by norm_num))
    have hfd2 := (hcd1.differentiable (by norm_num) x).hasFDerivAt.const_mul c
    change (fderiv ℝ (fun z => c * dirDerivR b3 j u z) x) (b3 j) = _
    rw [hfd2.fderiv]; simp [dirDerivR]
  unfold helmOpR laplacianR
  simp_rw [hdir, ← Finset.mul_sum]; ring

/-! ### Section 1: Disjoint-Face `F_+ × F_-` Westervelt 2nd-Order Linearization Bounds -/

/-- General disjoint-face (`F_+ × F_-`) bilinear Westervelt bound from `δ`-close weak-`H¹` DtN maps
with optimal scaling `ε = (westerveltRadius / (2 B)) * δ^{1/3}`. -/
lemma dfWest_bilinear_bound_of_DtN
    {L M_a k δ B H₀ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hB_pos : 0 < B) (hH₀_nn : 0 ≤ H₀)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {f₀ : R3 → ℝ} (hf₀_cd : ContDiff ℝ 2 f₀)
    (hf₀_bot : VanishesOffBotFace L f₀)
    (hf₀_helm : ∀ x ∈ closedBox3 L, helmOpR k f₀ x = 0)
    (hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B)
    (hf₀_H1 : ‖embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))‖ ≤ H₀)
    {f : Fin 2 → R3 → ℝ} (hf_cd : ∀ i : Fin 2, ContDiff ℝ 2 (f i))
    (hf_top : ∀ i : Fin 2, VanishesOffTopFace L (f i))
    (hf_helm : ∀ i : Fin 2, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0)
    (hf_b : ∀ i : Fin 2, ∀ x ∈ closedBox3 L, |f i x| ≤ B) :
    |∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x| ≤
      ((8 * B ^ 2 / k ^ 2) * (westerveltRadius L M_a k)⁻¹ ^ 2 * H₀ +
        L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3) * δ ^ ((1 : ℝ) / 3) := by
  set r_w : ℝ := westerveltRadius L M_a k
  have hrw_pos : 0 < r_w := westerveltRadius_pos hMa hk.1.le
  have hrw_le1 : r_w ≤ 1 := westerveltRadius_le_one hMa hk.1.le
  have hδ13_pos : 0 < δ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hδ_pos _
  have hδ13_le1 : δ ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le1 (by norm_num)
  set ε : ℝ := (r_w / (2 * B)) * δ ^ ((1 : ℝ) / 3)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hsmall_eps : ε * 2 * B ≤ r_w := by
    have heq : ε * 2 * B = r_w * δ ^ ((1 : ℝ) / 3) := by
      dsimp only [ε]; field_simp [hB_pos.ne']
    rw [heq]; exact mul_le_of_le_one_right hrw_pos.le hδ13_le1
  have hlin := westervelt_second_order_linearization_bound hL hk hMa hB_pos.le hε_pos
    (mul_nonneg hδ_pos.le hH₀_nn) ha_c hb_c ha_b hb_b hf₀_cd hf₀_helm hf₀_b hf_cd hf_helm hf_b
    hsmall_eps (fun S => by
      intro gS hgS hS_sm
      have hgS_top : VanishesOffTopFace L gS := fun x hx => by
        dsimp only [gS]
        have hsum0 : ∑ i ∈ S, f i x = 0 := Finset.sum_eq_zero fun i _ => hf_top i x hx
        rw [hsum0, mul_zero]
      exact (hDtN gS f₀ hgS hf₀_cd hgS_top hf₀_bot hS_sm).trans
        (mul_le_mul_of_nonneg_left hf₀_H1 hδ_pos.le))
  have hδ_pow : δ / (δ ^ ((1 : ℝ) / 3)) ^ 2 = δ ^ ((1 : ℝ) / 3) := by
    have h1 : (δ ^ ((1 : ℝ) / 3)) ^ 2 = δ ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; norm_num
    calc δ / (δ ^ ((1 : ℝ) / 3)) ^ 2
        = δ ^ (1 : ℝ) / δ ^ ((2 : ℝ) / 3) := by rw [h1, Real.rpow_one]
      _ = δ ^ ((1 : ℝ) - (2 : ℝ) / 3) := (Real.rpow_sub hδ_pos _ _).symm
      _ = δ ^ ((1 : ℝ) / 3) := by norm_num
  have hterm1 : (2 / (k ^ 2 * ε ^ 2)) * (δ * H₀) =
      ((8 * B ^ 2 / k ^ 2) * r_w⁻¹ ^ 2 * H₀) * δ ^ ((1 : ℝ) / 3) := by
    have hk_ne : k ≠ 0 := hk.1.ne'
    have h1 : (2 / (k ^ 2 * ε ^ 2)) * (δ * H₀) =
        (8 * B ^ 2 / k ^ 2) * r_w⁻¹ ^ 2 * H₀ * (δ / (δ ^ ((1 : ℝ) / 3)) ^ 2) := by
      dsimp only [ε]
      field_simp [hk_ne, hB_pos.ne', hrw_pos.ne', hδ13_pos.ne']; ring
    rw [h1, hδ_pow]
  have hterm2 : 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε ≤
      (L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3) * δ ^ ((1 : ℝ) / 3) := by
    have heq : 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε =
        (L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3) * r_w * δ ^ ((1 : ℝ) / 3) := by
      dsimp only [ε]; field_simp [hB_pos.ne']
    rw [heq]
    have hnn : 0 ≤ L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3 := by
      have := westErrConst_nonneg (L := L) (M_a := M_a) hk.1.le; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnn hrw_le1) hδ13_pos.le
  refine hlin.trans ?_
  rw [hterm1]
  linarith only [hterm2,
    show ((8 * B ^ 2 / k ^ 2) * r_w⁻¹ ^ 2 * H₀ + L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3) *
      δ ^ ((1 : ℝ) / 3) =
      (8 * B ^ 2 / k ^ 2) * r_w⁻¹ ^ 2 * H₀ * δ ^ ((1 : ℝ) / 3) +
      L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3 * δ ^ ((1 : ℝ) / 3) by ring]

/-- Zero-noise (`δ = 0`) disjoint-face Westervelt bilinear orthogonality at ANY single
spectral-gap wavenumber `k > 0` (`a, b` only continuous!). -/
lemma dfWest_bilinear_zero_of_equal_DtN
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))))
    {f₀ : R3 → ℝ} (hf₀_cd : ContDiff ℝ 2 f₀) (hf₀_bot : VanishesOffBotFace L f₀)
    (hf₀_helm : ∀ x ∈ closedBox3 L, helmOpR k f₀ x = 0)
    {f : Fin 2 → R3 → ℝ} (hf_cd : ∀ i : Fin 2, ContDiff ℝ 2 (f i))
    (hf_top : ∀ i : Fin 2, VanishesOffTopFace L (f i))
    (hf_helm : ∀ i : Fin 2, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0) :
    ∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x = 0 := by
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_closedBox3 L).exists_bound_of_continuousOn hf₀_cd.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ :=
    (isCompact_closedBox3 L).exists_bound_of_continuousOn (hf_cd 0).continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ :=
    (isCompact_closedBox3 L).exists_bound_of_continuousOn (hf_cd 1).continuous.continuousOn
  set B : ℝ := max 1 (max B₀ (max B₁ B₂))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B := fun x hx => by
    have h1 : |f₀ x| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ x hx
    exact h1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hf_b : ∀ i : Fin 2, ∀ x ∈ closedBox3 L, |f i x| ≤ B := fun i x hx => by
    fin_cases i
    · have h1 : |f 0 x| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ x hx
      exact h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · have h1 : |f 1 x| ≤ B₂ := by simpa [Real.norm_eq_abs] using hB₂ x hx
      exact h1.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  set I : ℝ := ∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x
  by_contra hne
  have hI_pos : 0 < |I| := abs_pos.mpr hne
  set C_err : ℝ := 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) + 1
  have hCerr_pos : 0 < C_err := by
    have := westErrConst_nonneg (L := L) (M_a := M_a) hk.1.le; dsimp only [C_err]; positivity
  set ε : ℝ := min (westerveltRadius L M_a k / (2 * B)) (|I| / (2 * C_err))
  have hε_pos : 0 < ε := lt_min (div_pos (westerveltRadius_pos hMa hk.1.le) (by positivity))
    (div_pos hI_pos (by positivity))
  have hsmall_eps : ε * 2 * B ≤ westerveltRadius L M_a k := by
    have h1 : ε ≤ westerveltRadius L M_a k / (2 * B) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * B)
    rw [div_mul_cancel₀ _ (by positivity : (2 * B) ≠ 0)] at h2
    linarith only [h2, show ε * 2 * B = ε * (2 * B) by ring]
  have hlin := westervelt_second_order_linearization_bound hL hk hMa hB_pos.le hε_pos le_rfl
    ha_c hb_c ha_b hb_b hf₀_cd hf₀_helm hf₀_b hf_cd hf_helm hf_b hsmall_eps (fun S => by
      intro gS hgS hS_sm
      have hgS_top : VanishesOffTopFace L gS := fun x hx => by
        dsimp only [gS]
        have hsum0 : ∑ i ∈ S, f i x = 0 := Finset.sum_eq_zero fun i _ => hf_top i x hx
        rw [hsum0, mul_zero]
      rw [hDtN gS f₀ hgS hf₀_cd hgS_top hf₀_bot hS_sm, sub_self, abs_zero])
  simp only [mul_zero, zero_add] at hlin
  have hε_le : ε ≤ |I| / (2 * C_err) := min_le_right _ _
  have hlt : 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε < |I| := by
    calc 2 * (L ^ 3 * B * westErrConst L M_a k * (4 * B) ^ 3) * ε
        ≤ C_err * ε := mul_le_mul_of_nonneg_right (by dsimp only [C_err]; linarith) hε_pos.le
      _ ≤ C_err * (|I| / (2 * C_err)) := mul_le_mul_of_nonneg_left hε_le hCerr_pos.le
      _ = |I| / 2 := by field_simp [hCerr_pos.ne']
      _ < |I| := half_lt_self hI_pos
  exact not_lt_of_ge hlin hlt

/-- Explicit `k`-independent prefactor for propagating disjoint-face Westervelt bilinear bounds. -/
noncomputable def dfWestPropLinConst (L M_a : ℝ) : ℝ :=
  8 * (2 / L) ^ 2 * (L / Real.pi) ^ 2 *
      (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 * (4 * Real.sqrt L) +
    L ^ 3 * westErrPolyCoeff L M_a * (4 * (2 / L)) ^ 3

lemma dfWestPropLinConst_nonneg {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) :
    0 ≤ dfWestPropLinConst L M_a := by
  unfold dfWestPropLinConst
  have := helmGreenPolyCoeff_nonneg L
  have := westErrPolyCoeff_nonneg L M_a
  positivity

/-- Propagating disjoint-face (`F_+ × F_-`) Westervelt bilinear bound (`k ≥ π / L`):
`O((1 + k)⁹ δ^{1/3})` uniformly for all propagating waveguide triples! -/
lemma dfWest_bilinear_prop_bound
    {L M_a k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hk_lo : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {n₁ n₂ : Fin 2 → ℕ} {m₁ m₂ : ℕ}
    (hprop_f : ∀ i : Fin 2, wgTransFreq L (n₁ i) (n₂ i) ^ 2 ≤ k ^ 2)
    (hprop_0 : wgTransFreq L m₁ m₂ ^ 2 ≤ k ^ 2) :
    |∫ x in boxSetND b3 L, (a x - b x) * botFaceHelmProp L k m₁ m₂ x *
        ∏ i : Fin 2, topFaceHelmProp L k (n₁ i) (n₂ i) x| ≤
      dfWestPropLinConst L M_a * (1 + k) ^ 9 * δ ^ ((1 : ℝ) / 3) := by
  have hk_nn : 0 ≤ k := hk.1.le
  have h1k : (1 : ℝ) ≤ 1 + k := by linarith
  have hbase := dfWest_bilinear_bound_of_DtN hL hk hMa hδ_pos hδ_le1
    (by positivity : 0 < 2 / L) (by positivity : 0 ≤ (4 * Real.sqrt L) * (1 + k))
    ha_c hb_c ha_b hb_b hDtN
    (contDiff_botFaceHelmProp L k m₁ m₂)
    (botFaceHelmProp_vanishesOffBotFace hL m₁ m₂)
    (fun x _ => helmOpR_botFaceHelmProp_eq_zero hprop_0 x)
    (fun x _ => abs_botFaceHelmProp_le hL m₁ m₂ x)
    ((norm_embH1_botFaceHelmProp_le hL hk_nn hprop_0).trans
      (by nlinarith [Real.sqrt_nonneg L]))
    (fun i => contDiff_topFaceHelmProp L k (n₁ i) (n₂ i))
    (fun i => topFaceHelmProp_vanishesOffTopFace hL (n₁ i) (n₂ i))
    (fun i x _ => helmOpR_topFaceHelmProp_eq_zero (hprop_f i) x)
    (fun i x _ => abs_topFaceHelmProp_le hL (n₁ i) (n₂ i) x)
  have hrw_inv := westerveltRadius_inv_le_poly hL hMa hk_nn
  have herr_le := westErrConst_le_poly (M_a := M_a) hL hk_nn
  have hinv_k2 : 1 / k ^ 2 ≤ (L / Real.pi) ^ 2 := by
    have hk2_ge : (Real.pi / L) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hk_lo 2
    have h1 : 1 / k ^ 2 ≤ 1 / (Real.pi / L) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hk2_ge
    refine h1.trans_eq ?_; field_simp [hL.ne', Real.pi_ne_zero]
  have hrw_sq : (westerveltRadius L M_a k)⁻¹ ^ 2 ≤
      (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 * (1 + k) ^ 8 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr (westerveltRadius_pos hMa hk_nn).le) hrw_inv 2
    calc (westerveltRadius L M_a k)⁻¹ ^ 2
        ≤ (40 * (helmGreenPolyCoeff L * M_a + M_a + 1) * (1 + k) ^ 4) ^ 2 := h1
      _ = (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 * (1 + k) ^ 8 := by ring
  have hterm1 : (8 * (2 / L) ^ 2 / k ^ 2) * (westerveltRadius L M_a k)⁻¹ ^ 2 *
        ((4 * Real.sqrt L) * (1 + k)) ≤
      (8 * (2 / L) ^ 2 * (L / Real.pi) ^ 2 *
        (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 * (4 * Real.sqrt L)) * (1 + k) ^ 9 := by
    have hG := helmGreenPolyCoeff_nonneg L
    have hA : 8 * (2 / L) ^ 2 / k ^ 2 ≤ 8 * (2 / L) ^ 2 * (L / Real.pi) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hinv_k2 (by positivity : 0 ≤ 8 * (2 / L) ^ 2)
      linarith only [this,
        show 8 * (2 / L) ^ 2 * (1 / k ^ 2) = 8 * (2 / L) ^ 2 / k ^ 2 by ring]
    have hAB := mul_le_mul hA hrw_sq (sq_nonneg _) (by positivity)
    have hABC := mul_le_mul_of_nonneg_right hAB (by positivity : 0 ≤ (4 * Real.sqrt L) * (1 + k))
    exact hABC.trans_eq (by ring)
  have h1k4_le9 : (1 + k) ^ 4 ≤ (1 + k) ^ 9 := pow_le_pow_right₀ h1k (by norm_num)
  have hterm2 : L ^ 3 * westErrConst L M_a k * (4 * (2 / L)) ^ 3 ≤
      (L ^ 3 * westErrPolyCoeff L M_a * (4 * (2 / L)) ^ 3) * (1 + k) ^ 9 := by
    have hE : westErrConst L M_a k ≤ westErrPolyCoeff L M_a * (1 + k) ^ 9 :=
      herr_le.trans (mul_le_mul_of_nonneg_left h1k4_le9 (westErrPolyCoeff_nonneg L M_a))
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ L ^ 3))
      (by positivity : 0 ≤ (4 * (2 / L)) ^ 3)
    exact this.trans_eq (by ring)
  refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ_pos.le _))
  unfold dfWestPropLinConst
  linarith only [hterm1, hterm2,
    show (8 * (2 / L) ^ 2 * (L / Real.pi) ^ 2 *
        (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 * (4 * Real.sqrt L) +
      L ^ 3 * westErrPolyCoeff L M_a * (4 * (2 / L)) ^ 3) * (1 + k) ^ 9 =
      8 * (2 / L) ^ 2 * (L / Real.pi) ^ 2 *
        (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 * (4 * Real.sqrt L) * (1 + k) ^ 9 +
      L ^ 3 * westErrPolyCoeff L M_a * (4 * (2 / L)) ^ 3 * (1 + k) ^ 9 by ring]

/-- Explicit `k`-independent prefactor for evanescent disjoint-face Westervelt bilinear bounds
(with uniform lower wavenumber bound `k_min > 0`). -/
noncomputable def dfWestEvanLinConst (L M_a k_min : ℝ) : ℝ :=
  8 * (8 * (2 / L) ^ 2 / k_min ^ 2 *
      (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 *
      ((4 * Real.sqrt L) * (1 + 4 * (Real.pi / L))) +
    L ^ 3 * westErrPolyCoeff L M_a * (4 * (2 / L)) ^ 3)

lemma dfWestEvanLinConst_nonneg {L M_a k_min : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a)
    (_hkmin : 0 < k_min) : 0 ≤ dfWestEvanLinConst L M_a k_min := by
  unfold dfWestEvanLinConst
  have := helmGreenPolyCoeff_nonneg L
  have := westErrPolyCoeff_nonneg L M_a
  positivity

/-- Evanescent disjoint-face (`F_+ × F_-`) Westervelt bilinear bound for `m = 2` (`k_min ≤ k`):
pre-scales modes by `exp(-γ₁ L)` and `exp(-γs L)` so the sup bound stays `2 / L` and the total
exponential factor is only `exp((4 π + 1) N_idx)`! -/
lemma dfWest_bilinear_evan_bound
    {L M_a k_min k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hkmin_pos : 0 < k_min) (hk_ge : k_min ≤ k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {n₁ n₂ : Fin 2 → ℕ} {m₁ m₂ : ℕ} {γ₁ : ℝ}
    (hγ1_eq : ∀ i : Fin 2, wgEvanFreq L k (n₁ i) (n₂ i) = γ₁)
    (hγ1_hi : γ₁ ≤ 2 * (N_idx : ℝ) * (Real.pi / L))
    (hevan_f : ∀ i : Fin 2, k ^ 2 ≤ wgTransFreq L (n₁ i) (n₂ i) ^ 2)
    (hevan_0 : k ^ 2 ≤ wgTransFreq L m₁ m₂ ^ 2)
    (hμs_hi : wgTransFreq L m₁ m₂ ≤ 4 * (N_idx : ℝ) * (Real.pi / L)) :
    (2 : ℝ) ^ 3 * Real.exp (-wgEvanFreq L k m₁ m₂ * L) *
      |∫ x in boxSetND b3 L, (a x - b x) * botFaceHelmEvan L k m₁ m₂ x *
        ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x| ≤
      dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 *
        Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3) := by
  have hk_nn : 0 ≤ k := hk.1.le
  have h1k : (1 : ℝ) ≤ 1 + k := by linarith
  set γs : ℝ := wgEvanFreq L k m₁ m₂
  set B : ℝ := 2 / L
  set H₀ : ℝ := (4 * Real.sqrt L) * (1 + 4 * (Real.pi / L)) * (N_idx : ℝ)
  let f : Fin 2 → R3 → ℝ := fun i x => Real.exp (-γ₁ * L) * topFaceHelmEvan L k (n₁ i) (n₂ i) x
  let f₀ : R3 → ℝ := fun x => Real.exp (-γs * L) * botFaceHelmEvan L k m₁ m₂ x
  have hf_cd : ∀ i, ContDiff ℝ 2 (f i) := fun i =>
    contDiff_const.mul (contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i))
  have hf0_cd : ContDiff ℝ 2 f₀ := contDiff_const.mul (contDiff_botFaceHelmEvan L k m₁ m₂)
  have hf_top : ∀ i, VanishesOffTopFace L (f i) := fun i x hx => by
    dsimp only [f]
    rw [topFaceHelmEvan_vanishesOffTopFace (k := k) hL (n₁ i) (n₂ i) x hx, mul_zero]
  have hf0_bot : VanishesOffBotFace L f₀ := fun x hx => by
    dsimp only [f₀]; rw [botFaceHelmEvan_vanishesOffBotFace (k := k) hL m₁ m₂ x hx, mul_zero]
  have hf_helm : ∀ i, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0 := fun i x _ => by
    dsimp only [f]
    rw [dfWest_helmOpR_smul _ (contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i)),
      helmOpR_topFaceHelmEvan_eq_zero (hevan_f i) x, mul_zero]
  have hf0_helm : ∀ x ∈ closedBox3 L, helmOpR k f₀ x = 0 := fun x _ => by
    dsimp only [f₀]
    rw [dfWest_helmOpR_smul _ (contDiff_botFaceHelmEvan L k m₁ m₂),
      helmOpR_botFaceHelmEvan_eq_zero hevan_0 x, mul_zero]
  have hf_b : ∀ i, ∀ x ∈ closedBox3 L, |f i x| ≤ B := fun i x hx => by
    dsimp only [f, B]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_topFaceHelmEvan_le (k := k) hL (n₁ i) (n₂ i) hx
    rw [hγ1_eq i] at h1
    calc Real.exp (-γ₁ * L) * |topFaceHelmEvan L k (n₁ i) (n₂ i) x|
        ≤ Real.exp (-γ₁ * L) * ((2 / L) * Real.exp (γ₁ * L)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (2 / L) * (Real.exp (-γ₁ * L) * Real.exp (γ₁ * L)) := by ring
      _ = 2 / L := by rw [← Real.exp_add, show -γ₁ * L + γ₁ * L = 0 by ring, Real.exp_zero, mul_one]
  have hf0_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B := fun x hx => by
    dsimp only [f₀, B]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_botFaceHelmEvan_le (k := k) hL m₁ m₂ hx
    calc Real.exp (-γs * L) * |botFaceHelmEvan L k m₁ m₂ x|
        ≤ Real.exp (-γs * L) * ((2 / L) * Real.exp (γs * L)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (2 / L) * (Real.exp (-γs * L) * Real.exp (γs * L)) := by ring
      _ = 2 / L := by rw [← Real.exp_add, show -γs * L + γs * L = 0 by ring, Real.exp_zero, mul_one]
  have hf0_H1 : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ ≤ H₀ := by
    have hsc : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ =
        Real.exp (-γs * L) * ‖embH1 L hL (botFaceHelmEvan L k m₁ m₂)
          ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖ := by
      have hsq1 := norm_embH1_sq_eq hL (hf0_cd.of_le (by norm_num))
      have hsq2 := norm_embH1_sq_eq hL ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))
      have hd : ∀ j : Fin 3, ∀ x : R3, dirDerivR b3 j f₀ x =
          Real.exp (-γs * L) * dirDerivR b3 j (botFaceHelmEvan L k m₁ m₂) x := fun j x => by
        unfold dirDerivR; dsimp only [f₀]
        have hfd := ((contDiff_botFaceHelmEvan L k m₁ m₂).differentiable
          (by norm_num) x).hasFDerivAt.const_mul (Real.exp (-γs * L))
        rw [hfd.fderiv]; simp
      have hsq_eq : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ ^ 2 =
          (Real.exp (-γs * L) * ‖embH1 L hL (botFaceHelmEvan L k m₁ m₂)
            ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖) ^ 2 := by
        rw [hsq1, mul_pow, hsq2, mul_add]
        have ht1 : (∫ x in boxSetND b3 L, f₀ x ^ 2) =
            Real.exp (-γs * L) ^ 2 * ∫ x in boxSetND b3 L, botFaceHelmEvan L k m₁ m₂ x ^ 2 := by
          rw [← integral_const_mul]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
            dsimp only [f₀]; rw [mul_pow])
        have ht2 : (∑ j : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 j f₀ x ^ 2) =
            Real.exp (-γs * L) ^ 2 *
              ∑ j : Fin 3, ∫ x in boxSetND b3 L,
                dirDerivR b3 j (botFaceHelmEvan L k m₁ m₂) x ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_const_mul]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
            dsimp only; rw [hd j x, mul_pow])
        rw [ht1, ht2]
      have hsqrt := congrArg Real.sqrt hsq_eq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
    rw [hsc]
    have hnb := norm_embH1_botFaceHelmEvan_le hL hevan_0
    have hN_ge1 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
    have hμ_bd : 1 + wgTransFreq L m₁ m₂ ≤ (1 + 4 * (Real.pi / L)) * (N_idx : ℝ) := by
      have : 1 + wgTransFreq L m₁ m₂ ≤ 1 + 4 * (N_idx : ℝ) * (Real.pi / L) := by linarith
      nlinarith only [this, hN_ge1,
        show 4 * (N_idx : ℝ) * (Real.pi / L) = (4 * (Real.pi / L)) * (N_idx : ℝ) by ring]
    calc Real.exp (-γs * L) * ‖embH1 L hL (botFaceHelmEvan L k m₁ m₂)
            ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖
        ≤ Real.exp (-γs * L) * ((4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) *
            Real.exp (γs * L)) := mul_le_mul_of_nonneg_left hnb (Real.exp_pos _).le
      _ = (4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) *
            (Real.exp (-γs * L) * Real.exp (γs * L)) := by ring
      _ = (4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) := by
            rw [← Real.exp_add, show -γs * L + γs * L = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (4 * Real.sqrt L) * ((1 + 4 * (Real.pi / L)) * (N_idx : ℝ)) :=
            mul_le_mul_of_nonneg_left hμ_bd (by positivity)
      _ = H₀ := by dsimp only [H₀]; ring
  have hbase := dfWest_bilinear_bound_of_DtN hL hk hMa hδ_pos hδ_le1
    (by dsimp only [B]; positivity) (by dsimp only [H₀]; positivity)
    ha_c hb_c ha_b hb_b hDtN hf0_cd hf0_bot hf0_helm hf0_b hf0_H1 hf_cd hf_top hf_helm hf_b
  have hpull : (∫ x in boxSetND b3 L, (a x - b x) * f₀ x * ∏ i : Fin 2, f i x) =
      Real.exp (-γs * L) * Real.exp (-γ₁ * L) ^ 2 *
        ∫ x in boxSetND b3 L, (a x - b x) * botFaceHelmEvan L k m₁ m₂ x *
          ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [f, f₀]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hpull, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos (Real.exp_pos _) 2)]
    at hbase
  have hcancel : Real.exp (2 * γ₁ * L) * Real.exp (-γ₁ * L) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : 2 * γ₁ * L + ((2 : ℕ) : ℝ) * (-γ₁ * L) = 0 := by push_cast; ring
    rw [this, Real.exp_zero]
  have hstep := mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ (2 : ℝ) ^ 3 * Real.exp (2 * γ₁ * L) by positivity)
  have hlhs_eq : (2 : ℝ) ^ 3 * Real.exp (2 * γ₁ * L) *
      (Real.exp (-γs * L) * Real.exp (-γ₁ * L) ^ 2 *
        |∫ x in boxSetND b3 L, (a x - b x) * botFaceHelmEvan L k m₁ m₂ x *
          ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x|) =
      (2 : ℝ) ^ 3 * Real.exp (-γs * L) *
        |∫ x in boxSetND b3 L, (a x - b x) * botFaceHelmEvan L k m₁ m₂ x *
          ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x| := by
    calc _ = (2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          (Real.exp (2 * γ₁ * L) * Real.exp (-γ₁ * L) ^ 2) *
          |∫ x in boxSetND b3 L, (a x - b x) * botFaceHelmEvan L k m₁ m₂ x *
            ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x| := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [hlhs_eq] at hstep
  have hrw_inv := westerveltRadius_inv_le_poly hL hMa hk_nn
  have herr_le := westErrConst_le_poly (M_a := M_a) hL hk_nn
  have hrw_sq : (westerveltRadius L M_a k)⁻¹ ^ 2 ≤
      (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 * (1 + k) ^ 8 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr (westerveltRadius_pos hMa hk_nn).le) hrw_inv 2
    calc (westerveltRadius L M_a k)⁻¹ ^ 2
        ≤ (40 * (helmGreenPolyCoeff L * M_a + M_a + 1) * (1 + k) ^ 4) ^ 2 := h1
      _ = (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 * (1 + k) ^ 8 := by ring
  have hinv_k2 : 1 / k ^ 2 ≤ 1 / k_min ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hkmin_pos)
      (pow_le_pow_left₀ hkmin_pos.le hk_ge 2)
  have hN_ge1 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
  have hN_le_exp : (N_idx : ℝ) ≤ Real.exp (N_idx : ℝ) := by
    have := Real.add_one_le_exp (N_idx : ℝ); linarith only [this]
  have h2γ1_le : 2 * γ₁ * L ≤ 4 * Real.pi * (N_idx : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hγ1_hi hL.le
    have h2 : 2 * (N_idx : ℝ) * (Real.pi / L) * L = 2 * Real.pi * (N_idx : ℝ) := by
      field_simp [hL.ne']
    linarith only [h1, h2]
  have hexp_N : Real.exp (2 * γ₁ * L) * (N_idx : ℝ) ≤
      Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) := by
    calc Real.exp (2 * γ₁ * L) * (N_idx : ℝ)
        ≤ Real.exp (4 * Real.pi * (N_idx : ℝ)) * Real.exp (N_idx : ℝ) :=
          mul_le_mul (Real.exp_le_exp.mpr h2γ1_le) hN_le_exp (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hexp_1 : Real.exp (2 * γ₁ * L) ≤ Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) := by
    calc Real.exp (2 * γ₁ * L) = Real.exp (2 * γ₁ * L) * 1 := (mul_one _).symm
      _ ≤ Real.exp (2 * γ₁ * L) * (N_idx : ℝ) :=
          mul_le_mul_of_nonneg_left hN_ge1 (Real.exp_pos _).le
      _ ≤ Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) := hexp_N
  have h1k4_le8 : (1 + k) ^ 4 ≤ (1 + k) ^ 8 := pow_le_pow_right₀ h1k (by norm_num)
  have hG_nn := helmGreenPolyCoeff_nonneg L
  have hterm1 : (8 * B ^ 2 / k ^ 2) * (westerveltRadius L M_a k)⁻¹ ^ 2 * H₀ *
        Real.exp (2 * γ₁ * L) ≤
      (8 * (2 / L) ^ 2 / k_min ^ 2 *
        (40 * (helmGreenPolyCoeff L * M_a + M_a + 1)) ^ 2 *
        ((4 * Real.sqrt L) * (1 + 4 * (Real.pi / L)))) *
        (1 + k) ^ 8 * Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) := by
    have hA : 8 * B ^ 2 / k ^ 2 ≤ 8 * (2 / L) ^ 2 / k_min ^ 2 := by
      dsimp only [B]
      have := mul_le_mul_of_nonneg_left hinv_k2 (by positivity : 0 ≤ 8 * (2 / L) ^ 2)
      linarith only [this,
        show 8 * (2 / L) ^ 2 * (1 / k ^ 2) = 8 * (2 / L) ^ 2 / k ^ 2 by ring,
        show 8 * (2 / L) ^ 2 * (1 / k_min ^ 2) = 8 * (2 / L) ^ 2 / k_min ^ 2 by ring]
    have hAB := mul_le_mul hA hrw_sq (sq_nonneg _) (by positivity)
    have hC := mul_le_mul_of_nonneg_left hexp_N
      (by positivity : 0 ≤ (4 * Real.sqrt L) * (1 + 4 * (Real.pi / L)))
    have hD := mul_le_mul hAB hC (by positivity) (by positivity)
    calc (8 * B ^ 2 / k ^ 2) * (westerveltRadius L M_a k)⁻¹ ^ 2 * H₀ *
            Real.exp (2 * γ₁ * L)
        = (8 * B ^ 2 / k ^ 2 * (westerveltRadius L M_a k)⁻¹ ^ 2) *
            ((4 * Real.sqrt L) * (1 + 4 * (Real.pi / L)) *
              (Real.exp (2 * γ₁ * L) * (N_idx : ℝ))) := by dsimp only [H₀]; ring
      _ ≤ _ := hD
      _ = _ := by ring
  have hterm2 : L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3 * Real.exp (2 * γ₁ * L) ≤
      (L ^ 3 * westErrPolyCoeff L M_a * (4 * (2 / L)) ^ 3) *
        (1 + k) ^ 8 * Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) := by
    have hE : westErrConst L M_a k ≤ westErrPolyCoeff L M_a * (1 + k) ^ 8 :=
      herr_le.trans (mul_le_mul_of_nonneg_left h1k4_le8 (westErrPolyCoeff_nonneg L M_a))
    have hw_nn := westErrPolyCoeff_nonneg L M_a
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ L ^ 3))
      (by positivity : 0 ≤ (4 * (2 / L)) ^ 3)) hexp_1 (Real.exp_pos _).le (by positivity)
    calc L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3 * Real.exp (2 * γ₁ * L)
        = L ^ 3 * westErrConst L M_a k * (4 * (2 / L)) ^ 3 * Real.exp (2 * γ₁ * L) := by
          dsimp only [B]
      _ ≤ _ := h1
      _ = _ := by ring
  refine hstep.trans ?_
  have hrhs : (2 : ℝ) ^ 3 * Real.exp (2 * γ₁ * L) *
      (((8 * B ^ 2 / k ^ 2) * (westerveltRadius L M_a k)⁻¹ ^ 2 * H₀ +
        L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3) * δ ^ ((1 : ℝ) / 3)) =
      (8 * ((8 * B ^ 2 / k ^ 2) * (westerveltRadius L M_a k)⁻¹ ^ 2 * H₀ * Real.exp (2 * γ₁ * L) +
        L ^ 3 * westErrConst L M_a k * (4 * B) ^ 3 * Real.exp (2 * γ₁ * L))) *
        δ ^ ((1 : ℝ) / 3) := by ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ_pos.le _)
  unfold dfWestEvanLinConst
  have hadd := add_le_add hterm1 hterm2
  have h8 := mul_le_mul_of_nonneg_left hadd (by norm_num : (0 : ℝ) ≤ 8)
  exact h8.trans_eq (by ring)

/-! ### Section 2: Unweighted Propagating Increasing Stability (`m = 2`, Zero Filler) -/



/-- Step 1 (axial isolation) for even-`m` propagating resonance (pure `ℕ` mode indices). -/
private lemma west_prop_axial_step {L k M_G M_dG E_lin : ℝ} (hL : 0 < L)
    (hMG_nn : 0 ≤ M_G) (hMdG_nn : 0 ≤ M_dG)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi) {r : ℕ}
    {G : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_0 : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 G x| ≤ M_dG)
    {A₁ A₂ A₃ B₁ B₂ B₃ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃)
    (hω₀_ge : (99 / 100 : ℝ) * (Real.pi * (k * L / Real.pi) / L) ≤ wgPropFreq L k 0 0)
    (hw1_lo : (12 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2))
    (hw2_lo : (74 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2))
    (hw3_lo : (93 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hwsum_le :
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) ≤
      (192 / 100 : ℝ) * (k * L / Real.pi))
    (hax2 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hax3 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hI_raw :
      let H_A : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
      let H_B : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)
      |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
        Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
         Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
         Real.sin (wgPropFreq L k (A₃ - 1) (B₃ - 1) * (L / 2 - x 0)))| ≤
      (L / 2) ^ 3 * E_lin) :
    let R_k := k * L / Real.pi
    let ω₁ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
    let ω₂ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
    let ω₃ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
    let H_A : R3 → ℝ := fun x =>
      Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
    let H_B : R3 → ℝ := fun x =>
      Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)
    let E_ibp := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
    |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
      Real.sin ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + ω₃ * L)| ≤
      (4 : ℝ) ^ r * (4 * (L / 2) ^ 3 * E_lin + 95 * E_ibp) := by
  intro R_k ω₁ ω₂ ω₃ H_A H_B E_ibp
  have ⟨_, hsq_le, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := Real.sqrt_pos.mpr hRk_pos
  set ω₀ : ℝ := wgPropFreq L k 0 0
  set w1 : ℝ := Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2)
  set w2 : ℝ := Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2)
  set w3 : ℝ := Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)
  have hω1_eq : ω₁ = (Real.pi / L) * w1 := wgPropFreq_eq_scaled hL hA1 hB1
  have hω2_eq : ω₂ = (Real.pi / L) * w2 := wgPropFreq_eq_scaled hL hA2 hB2
  have hω3_eq : ω₃ = (Real.pi / L) * w3 := wgPropFreq_eq_scaled hL hA3 hB3
  set H_AB : R3 → ℝ := fun x => H_A x * H_B x
  have hHA_c : Continuous H_A := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 1 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact ((hc _).mul (hc _)).mul (hc _)
  have hHB_c : Continuous H_B := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 2 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact ((hc _).mul (hc _)).mul (hc _)
  have hHAB_c : Continuous H_AB := hHA_c.mul hHB_c
  have hHAB_b : ∀ x : R3, |H_AB x| ≤ 1 := fun x => by
    dsimp only [H_AB, H_A, H_B]
    have h3 : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |a * b * c| ≤ 1 := fun a b c ha hb hc => by
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_one)
            hc (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    rw [abs_mul]
    exact (mul_le_mul (h3 _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _)) (h3 _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hHAB_indep0 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      H_AB (boxPoint b3 0 t y) = H_AB (boxPoint b3 0 0 y) := fun y t => by
    have h1 : ∀ s : ℝ, (boxPoint b3 0 s y) (1 : Fin 3) = y 0 := fun s => by
      have h01 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
      rw [← sl_inner_b3, ← h01, boxPoint_inner_succAbove]
    have h2 : ∀ s : ℝ, (boxPoint b3 0 s y) (2 : Fin 3) = y 1 := fun s => by
      have h02 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
      rw [← sl_inner_b3, ← h02, boxPoint_inner_succAbove]
    dsimp only [H_AB, H_A, H_B]; rw [h1 t, h1 0, h2 t, h2 0]
  set Ω_res : ℝ := ω₁ + ω₂ - ω₃
  set Ω_1 : ℝ := ω₁ + ω₂ + ω₃
  set Ω_2 : ℝ := ω₁ - ω₂ - ω₃
  set Ω_3 : ℝ := ω₁ - ω₂ + ω₃
  have hfill_bd : ∀ (Ω φ₀ : ℝ), |Ω| ≤ (192 / 100 : ℝ) * (Real.pi * R_k / L) →
      |∫ x in boxSetND b3 L, G x * H_AB x *
        (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ₀)| ≤ 20 * E_ibp := fun Ω φ₀ hΩ => by
    have h1 := abs_boxIntegral_mul_filler_osc_sin_le hL hRk_pos hMG_nn hMdG_nn zero_le_one
      hω₀_ge hΩ r hG_cd1 hHAB_c hHAB_indep0 (fun x _ => hHAB_b x) hG_b hdG_0 (φ := φ₀)
    refine h1.trans ?_
    have hle : (1 / 20 : ℝ) * (Real.pi * Real.sqrt R_k / L) ≤
        (6 / 100 : ℝ) * (Real.pi * R_k / L) := by
      have hsq_R : Real.sqrt R_k ≤ R_k := by linarith only [hsq_le, hRk]
      have hmul : Real.pi * Real.sqrt R_k / L ≤ Real.pi * R_k / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_R Real.pi_pos.le) hL.le
      have hpos_r : 0 ≤ Real.pi * R_k / L := by positivity
      linarith only [hmul, hpos_r]
    calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((6 / 100 : ℝ) * (Real.pi * R_k / L))
        ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((1 / 20 : ℝ) * (Real.pi * Real.sqrt R_k / L)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hle
      _ = 20 * E_ibp := by
          dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
  have hspur_ax : ∀ (Ω φ₀ : ℝ), (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω| →
      |∫ x in boxSetND b3 L, G x * H_AB x * Real.sin (Ω * (x 0 + L / 2) + φ₀)| ≤ 5 * E_ibp := by
    intro Ω φ₀ hgap
    have hΩne : Ω ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hgap
      have : (0 : ℝ) < (20 / 100 : ℝ) * (Real.pi * R_k / L) := by positivity
      linarith only [this, hgap]
    have h1 := abs_boxIntegral_mul_sin_coord_le hL hMG_nn hMdG_nn zero_le_one hΩne 0
      hG_cd1 hHAB_c hHAB_indep0 (fun x _ => hHAB_b x) hG_b hdG_0 (φ := φ₀)
    refine h1.trans ?_
    have hgap2 : (1 / 5 : ℝ) * (Real.pi * Real.sqrt R_k / L) ≤ |Ω| := by
      have hsq_R : Real.sqrt R_k ≤ R_k := by linarith only [hsq_le, hRk]
      have hmul : Real.pi * Real.sqrt R_k / L ≤ Real.pi * R_k / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_R Real.pi_pos.le) hL.le
      linarith only [hmul, hgap]
    calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Ω|
        ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((1 / 5 : ℝ) * (Real.pi * Real.sqrt R_k / L)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hgap2
      _ = 5 * E_ibp := by
          dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
  have hΩ1_gap : (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω_1| := by
    rw [show Ω_1 = (Real.pi / L) * (w1 + w2 + w3) by
      dsimp only [Ω_1]; rw [hω1_eq, hω2_eq, hω3_eq]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L),
      abs_of_pos (by linarith only [hw1_lo, hw2_lo, hw3_lo, hRk])]
    calc (20 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((20 / 100 : ℝ) * R_k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [hw1_lo, hw2_lo, hw3_lo, hRk]) (by positivity)
  have hΩ2_gap : (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω_2| := by
    rw [show Ω_2 = (Real.pi / L) * (w1 - w2 - w3) by
      dsimp only [Ω_2]; rw [hω1_eq, hω2_eq, hω3_eq]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
    calc (20 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((20 / 100 : ℝ) * R_k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hax2 (by positivity)
  have hΩ3_gap : (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω_3| := by
    rw [show Ω_3 = (Real.pi / L) * (w1 - w2 + w3) by
      dsimp only [Ω_3]; rw [hω1_eq, hω2_eq, hω3_eq]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
    calc (20 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((20 / 100 : ℝ) * R_k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hax3 (by positivity)
  have hfillDC_le1 : fillerDC r ≤ 1 := by
    unfold fillerDC; rw [div_le_one (by positivity)]
    have h1 : (Finset.univ.filter (fun σ : Fin (2 * r) → Bool =>
        (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = 0)).card ≤
        Fintype.card (Fin (2 * r) → Bool) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin (2 * r) → Bool) = 4 ^ r := by simp [pow_mul]
    rw [h2] at h1; exact_mod_cast h1
  let Jf : ℝ → ℝ → ℝ := fun Ω φ₀ => ∫ x in boxSetND b3 L, G x * H_AB x *
    (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) * Real.sin (Ω * (x 0 + L / 2) + φ₀)
  let Jc : ℝ → ℝ → ℝ := fun Ω φ₀ => ∫ x in boxSetND b3 L, G x * H_AB x *
    Real.sin (Ω * (x 0 + L / 2) + φ₀)
  have hsplit : (∫ x in boxSetND b3 L, G x * H_AB x *
      Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
      (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
        Real.sin (ω₃ * (L / 2 - x 0)))) =
      (1 / 4 : ℝ) *
        ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
         (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
         (Jf Ω_res (ω₃ * L) + fillerDC r * Jc Ω_res (ω₃ * L)) -
         (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L))) := by
    have hc_f : ∀ Ω φ₀ : ℝ, Continuous (fun x : R3 => G x * H_AB x *
        (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ₀)) := fun Ω φ₀ =>
      (((hG_cd1.continuous.mul hHAB_c).mul
        (((Real.continuous_sin.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).pow
          (2 * r)).sub continuous_const)).mul
        (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)).add
          continuous_const)))
    have hc_c : ∀ Ω φ₀ : ℝ, Continuous (fun x : R3 => G x * H_AB x *
        Real.sin (Ω * (x 0 + L / 2) + φ₀)) := fun Ω φ₀ =>
      (hG_cd1.continuous.mul hHAB_c).mul
        (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)).add
          continuous_const))
    let T : ℝ → ℝ → R3 → ℝ := fun Ω φ₀ x =>
      G x * H_AB x * (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ₀) +
      fillerDC r * (G x * H_AB x * Real.sin (Ω * (x 0 + L / 2) + φ₀))
    have hiT : ∀ Ω φ₀, IntegrableOn (T Ω φ₀) (boxSetND b3 L) volume := fun Ω φ₀ =>
      (integrableOn_boxSetND_of_continuousR b3 L (hc_f Ω φ₀)).add
        ((integrableOn_boxSetND_of_continuousR b3 L (hc_c Ω φ₀)).const_mul _)
    have hpt : ∀ x : R3, G x * H_AB x * Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
          Real.sin (ω₃ * (L / 2 - x 0))) =
        (1 / 4 : ℝ) * (((T Ω_1 (-ω₃ * L) x + T Ω_2 (ω₃ * L) x) - T Ω_res (ω₃ * L) x) -
          T Ω_3 (-ω₃ * L) x) := fun x => by
      dsimp only [T]
      rw [sin_mul_three_eq]
      have ha : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) - ω₃ * (L / 2 - x 0) =
          Ω_1 * (x 0 + L / 2) + (-ω₃ * L) := by dsimp only [Ω_1]; ring
      have hb : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) + ω₃ * (L / 2 - x 0) =
          Ω_2 * (x 0 + L / 2) + ω₃ * L := by dsimp only [Ω_2]; ring
      have hc : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) + ω₃ * (L / 2 - x 0) =
          Ω_res * (x 0 + L / 2) + ω₃ * L := by dsimp only [Ω_res]; ring
      have hd : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) - ω₃ * (L / 2 - x 0) =
          Ω_3 * (x 0 + L / 2) + (-ω₃ * L) := by dsimp only [Ω_3]; ring
      rw [ha, hb, hc, hd]; ring
    have hi12 : IntegrableOn (fun x => T Ω_1 (-ω₃ * L) x + T Ω_2 (ω₃ * L) x)
        (boxSetND b3 L) volume := (hiT _ _).add (hiT _ _)
    have hi123 : IntegrableOn (fun x => T Ω_1 (-ω₃ * L) x + T Ω_2 (ω₃ * L) x -
        T Ω_res (ω₃ * L) x) (boxSetND b3 L) volume := hi12.sub (hiT _ _)
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      integral_sub hi123 (hiT _ _), integral_sub hi12 (hiT _ _),
      integral_add (hiT _ _) (hiT _ _)]
    have hT_int : ∀ Ω φ₀, (∫ x in boxSetND b3 L, T Ω φ₀ x) = Jf Ω φ₀ + fillerDC r * Jc Ω φ₀ :=
      fun Ω φ₀ => by
        dsimp only [T, Jf, Jc]
        rw [integral_add (integrableOn_boxSetND_of_continuousR b3 L (hc_f Ω φ₀))
          ((integrableOn_boxSetND_of_continuousR b3 L (hc_c Ω φ₀)).const_mul _),
          integral_const_mul]
    rw [hT_int, hT_int, hT_int, hT_int]
  have hω_le_aux : ∀ (s₁ s₂ : ℝ), |s₁| = 1 → |s₂| = 1 →
      |ω₁ + s₁ * ω₂ + s₂ * ω₃| ≤ (192 / 100 : ℝ) * (Real.pi * R_k / L) := by
    intro s₁ s₂ hs₁ hs₂
    have hpiL : 0 < Real.pi / L := by positivity
    have heq : ω₁ + s₁ * ω₂ + s₂ * ω₃ = (Real.pi / L) * (w1 + s₁ * w2 + s₂ * w3) := by
      rw [hω1_eq, hω2_eq, hω3_eq]; ring
    rw [heq, abs_mul, abs_of_pos hpiL]
    have htri : |w1 + s₁ * w2 + s₂ * w3| ≤ w1 + w2 + w3 := by
      have h1 := abs_add_le (w1 + s₁ * w2) (s₂ * w3)
      have h2 := abs_add_le w1 (s₁ * w2)
      rw [abs_mul, hs₁, one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)] at h2
      rw [abs_mul, hs₂, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      linarith only [h1, h2]
    calc (Real.pi / L) * |w1 + s₁ * w2 + s₂ * w3|
        ≤ (Real.pi / L) * ((192 / 100 : ℝ) * R_k) :=
          mul_le_mul_of_nonneg_left (htri.trans hwsum_le) hpiL.le
      _ = _ := by ring
  have hf1 := hfill_bd Ω_1 (-ω₃ * L) (by
    simpa [Ω_1] using hω_le_aux 1 1 (by norm_num) (by norm_num))
  have hf2 := hfill_bd Ω_2 (ω₃ * L) (by
    have h := hω_le_aux (-1) (-1) (by norm_num) (by norm_num)
    convert h using 2; dsimp only [Ω_2]; ring)
  have hfr := hfill_bd Ω_res (ω₃ * L) (by
    have h := hω_le_aux 1 (-1) (by norm_num) (by norm_num)
    convert h using 2; dsimp only [Ω_res]; ring)
  have hf3 := hfill_bd Ω_3 (-ω₃ * L) (by
    have h := hω_le_aux (-1) 1 (by norm_num) (by norm_num)
    convert h using 2; dsimp only [Ω_3]; ring)
  have hJc1 : |fillerDC r * Jc Ω_1 (-ω₃ * L)| ≤ 5 * E_ibp := by
    rw [abs_mul, abs_of_pos (fillerDC_pos r)]
    exact (mul_le_mul hfillDC_le1 (hspur_ax Ω_1 (-ω₃ * L) hΩ1_gap)
      (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hJc2 : |fillerDC r * Jc Ω_2 (ω₃ * L)| ≤ 5 * E_ibp := by
    rw [abs_mul, abs_of_pos (fillerDC_pos r)]
    exact (mul_le_mul hfillDC_le1 (hspur_ax Ω_2 (ω₃ * L) hΩ2_gap)
      (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hJc3 : |fillerDC r * Jc Ω_3 (-ω₃ * L)| ≤ 5 * E_ibp := by
    rw [abs_mul, abs_of_pos (fillerDC_pos r)]
    exact (mul_le_mul hfillDC_le1 (hspur_ax Ω_3 (-ω₃ * L) hΩ3_gap)
      (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hI_raw' : |∫ x in boxSetND b3 L, G x * H_AB x *
      Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
          Real.sin (ω₃ * (L / 2 - x 0)))| ≤ (L / 2) ^ 3 * E_lin := by
    simpa only [H_AB] using hI_raw
  rw [hsplit] at hI_raw'
  have h4 : |((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
      (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
      (Jf Ω_res (ω₃ * L) + fillerDC r * Jc Ω_res (ω₃ * L)) -
      (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L)))| ≤ 4 * (L / 2) ^ 3 * E_lin := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hI_raw'; linarith only [hI_raw']
  set I_res_AB : ℝ := Jc Ω_res (ω₃ * L)
  have hI_res_AB_bd : |fillerDC r * I_res_AB| ≤ 4 * (L / 2) ^ 3 * E_lin + 95 * E_ibp := by
    have hrew_r : fillerDC r * I_res_AB =
        ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
         (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
         Jf Ω_res (ω₃ * L) -
         (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L))) -
        ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
         (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
         (Jf Ω_res (ω₃ * L) + fillerDC r * Jc Ω_res (ω₃ * L)) -
         (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L))) := by
      dsimp only [I_res_AB]; ring
    rw [hrew_r]
    have htri := abs_sub
      ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
       (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
       Jf Ω_res (ω₃ * L) -
       (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L)))
      ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
       (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
       (Jf Ω_res (ω₃ * L) + fillerDC r * Jc Ω_res (ω₃ * L)) -
       (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L)))
    have htri2 := abs_sub ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
      (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) - Jf Ω_res (ω₃ * L))
      (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L))
    have htri3 := abs_sub ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
      (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L))) (Jf Ω_res (ω₃ * L))
    have htri4 := abs_add_le (Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L))
      (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L))
    have htri5 := abs_add_le (Jf Ω_1 (-ω₃ * L)) (fillerDC r * Jc Ω_1 (-ω₃ * L))
    have htri6 := abs_add_le (Jf Ω_2 (ω₃ * L)) (fillerDC r * Jc Ω_2 (ω₃ * L))
    have htri7 := abs_add_le (Jf Ω_3 (-ω₃ * L)) (fillerDC r * Jc Ω_3 (-ω₃ * L))
    linarith only [htri, htri2, htri3, htri4, htri5, htri6, htri7,
      hf1, hf2, hfr, hf3, hJc1, hJc2, hJc3, h4]
  rw [abs_mul, abs_of_pos (fillerDC_pos r)] at hI_res_AB_bd
  have h1 : (1 / (4 : ℝ) ^ r) * |I_res_AB| ≤ fillerDC r * |I_res_AB| :=
    mul_le_mul_of_nonneg_right (fillerDC_ge r) (abs_nonneg _)
  have h4r : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
  calc |I_res_AB| = (4 : ℝ) ^ r * ((1 / (4 : ℝ) ^ r) * |I_res_AB|) := by field_simp [h4r.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans hI_res_AB_bd) h4r.le

/-- Steps 2–4 (transverse `j = 2, 1` isolation + axial frequency shift) for even-`m` resonance. -/
private lemma west_prop_transverse_shift_step {L k M_G M_dG E_lin : ℝ} (hL : 0 < L)
    (hMG_nn : 0 ≤ M_G) (hMdG_nn : 0 ≤ M_dG)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi) {r N₀ P Q A₁ A₂ A₃ B₁ B₂ B₃ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃)
    (hAP : (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) = (P : ℝ))
    (hBQ : (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ))
    (hres :
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)| ≤
      80 / Real.sqrt (k * L / Real.pi))
    (hA_g1 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)|)
    (hA_g2 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)|)
    (hA_g3 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)|)
    (hB_g1 : (50 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)|)
    (hB_g2 : (50 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)|)
    (hB_g3 : (50 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)|)
    {G : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG)
    (hI_res_bd :
      let R_k := k * L / Real.pi
      let ω₁ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
      let ω₂ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
      let ω₃ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
      let H_A : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
      let H_B : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)
      let E_ibp := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
      |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
        Real.sin ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + ω₃ * L)| ≤
        (4 : ℝ) ^ r * (4 * (L / 2) ^ 3 * E_lin + 95 * E_ibp)) :
    let R_k := k * L / Real.pi
    let w3 := Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)
    let S_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
      Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)
    let C_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
      Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) *
      Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)
    let E_freq : ℝ := (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
      80 * Real.pi * L ^ 3 * M_G) / Real.sqrt R_k
    |S_tgt * Real.cos (Real.pi * w3) + C_tgt * Real.sin (Real.pi * w3)| ≤
      (64 * (4 : ℝ) ^ r * (L / 2) ^ 3) * E_lin + (64 * (4 : ℝ) ^ r) * E_freq := by
  intro R_k w3 S_tgt C_tgt E_freq
  have ⟨_, hsq_le, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := Real.sqrt_pos.mpr hRk_pos
  set ω₁ : ℝ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
  set ω₂ : ℝ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
  set ω₃ : ℝ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
  set Ω_res : ℝ := ω₁ + ω₂ - ω₃
  have hω1_eq := wgPropFreq_eq_scaled hL (k := k) hA1 hB1
  have hω2_eq := wgPropFreq_eq_scaled hL (k := k) hA2 hB2
  have hω3_eq := wgPropFreq_eq_scaled hL (k := k) hA3 hB3
  have hω3L : ω₃ * L = Real.pi * w3 := by
    dsimp only [ω₃, w3]; rw [hω3_eq]; field_simp [hL.ne']; congr 1
    dsimp only [R_k]; field_simp [Real.pi_ne_zero]
  set H_A : R3 → ℝ := fun x =>
    Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
  set H_B : R3 → ℝ := fun x =>
    Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)
  set H_ax : R3 → ℝ := fun x => Real.sin (Ω_res * (x 0 + L / 2) + ω₃ * L)
  have hHA_c : Continuous H_A := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 1 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact ((hc _).mul (hc _)).mul (hc _)
  have hHA_b : ∀ x : R3, |H_A x| ≤ 1 := fun x => by
    dsimp only [H_A]; rw [abs_mul, abs_mul]
    calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (Real.abs_sin_le_one _)
            (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
            (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hHax_c : Continuous H_ax := Real.continuous_sin.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
      continuous_const)).add continuous_const)
  have hHax_b : ∀ x : R3, |H_ax x| ≤ 1 := fun x => Real.abs_sin_le_one _
  set E_ibp : ℝ := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
  have hEibp_nn : 0 ≤ E_ibp := by positivity
  set I_res_AB : ℝ := ∫ x in boxSetND b3 L, G x * (H_A x * H_B x) * H_ax x
  -- Step 2: Expand H_B (j = 2)
  set I_res_AQ : ℝ := ∫ x in boxSetND b3 L, G x * H_A x * H_ax x *
    Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have hI_AQ : |I_res_AQ| ≤ 4 * |I_res_AB| + 6 * E_ibp := by
    have hB_exp : ∀ x : R3,
        H_B x = (1 / 4 : ℝ) * (Real.sin (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) *
            (x 2 + L / 2) / L) +
          Real.sin (Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) * (x 2 + L / 2) / L) -
          Real.sin (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) * (x 2 + L / 2) / L) +
          Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) := fun x => by
      dsimp only [H_B]; rw [sin_mul_three_eq]
      have h1 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L -
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h2 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L +
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h3 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L +
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h4 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L -
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L = -(Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
        linear_combination (Real.pi * (x 2 + L / 2) / L) * hBQ
      rw [h1, h2, h3, h4, Real.sin_neg]; ring
    have hH2_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (H_A (boxPoint b3 2 t y) * H_ax (boxPoint b3 2 t y)) =
        (H_A (boxPoint b3 2 0 y) * H_ax (boxPoint b3 2 0 y)) := fun y t => by
      have h0 : ∀ s : ℝ, (boxPoint b3 2 s y) (0 : Fin 3) = y 0 := fun s => by
        have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
        rw [← sl_inner_b3, ← h20, boxPoint_inner_succAbove]
      have h1 : ∀ s : ℝ, (boxPoint b3 2 s y) (1 : Fin 3) = y 1 := fun s => by
        have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
        rw [← sl_inner_b3, ← h21, boxPoint_inner_succAbove]
      dsimp only [H_A, H_ax]; rw [h0 t, h0 0, h1 t, h1 0]
    let JB : ℝ → ℝ := fun c => ∫ x in boxSetND b3 L, G x * (H_A x * H_ax x) *
      Real.sin (Real.pi * c * (x 2 + L / 2) / L)
    have hspur_B : ∀ c : ℝ, (50 / 100 : ℝ) * R_k ≤ |c| → |JB c| ≤ 2 * E_ibp := fun c hc => by
      dsimp only [JB]
      have hΩ_eq : ∀ x : R3, Real.pi * c * (x 2 + L / 2) / L =
          (Real.pi * c / L) * (x 2 + L / 2) + 0 := fun x => by ring
      simp_rw [hΩ_eq]
      have hgap : (1 / 2 : ℝ) * (Real.pi * Real.sqrt R_k / L) ≤ |Real.pi * c / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
        have : (50 / 100 : ℝ) * Real.sqrt R_k ≤ |c| := by linarith only [hc, hsq_le, hRk]
        calc (1 / 2 : ℝ) * (Real.pi * Real.sqrt R_k / L)
            = Real.pi * ((50 / 100 : ℝ) * Real.sqrt R_k) / L := by ring
          _ ≤ Real.pi * |c| / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this Real.pi_pos.le) hL.le
      have hne : Real.pi * c / L ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hgap
        have : (0 : ℝ) < (1 / 2 : ℝ) * (Real.pi * Real.sqrt R_k / L) := by positivity
        linarith only [this, hgap]
      have h1 := abs_boxIntegral_mul_sin_coord_le hL hMG_nn hMdG_nn zero_le_one hne 2
        hG_cd1 (hHA_c.mul hHax_c) hH2_indep
        (fun x _ => by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact (mul_le_mul (hHA_b x) (hHax_b x) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1))
        hG_b (hdG_b 2) (φ := 0)
      refine h1.trans ?_
      calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Real.pi * c / L|
          ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((1 / 2 : ℝ) * (Real.pi * Real.sqrt R_k / L)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hgap
        _ = 2 * E_ibp := by
            dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hB_split : I_res_AB = (1 / 4 : ℝ) *
        (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) + JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) -
         JB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) + I_res_AQ) := by
      let fB : ℝ → R3 → ℝ := fun c x => G x * (H_A x * H_ax x) *
        Real.sin (Real.pi * c * (x 2 + L / 2) / L)
      have hi : ∀ c : ℝ, IntegrableOn (fB c) (boxSetND b3 L) volume := fun c =>
        integrableOn_boxSetND_of_continuousR b3 L ((hG_cd1.continuous.mul (hHA_c.mul hHax_c)).mul
          (Real.continuous_sin.comp ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
              continuous_const)).div_const L)))
      have hpt : ∀ x : R3, G x * (H_A x * H_B x) * H_ax x =
          (1 / 4 : ℝ) * (((fB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) x +
            fB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) x) - fB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) x) +
            fB (Q : ℝ) x) := fun x => by
        dsimp only [fB]; rw [hB_exp x]; ring
      have hi12 : IntegrableOn (fun x => fB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) x +
          fB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) x) (boxSetND b3 L) volume := (hi _).add (hi _)
      have hi123 : IntegrableOn (fun x => fB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) x +
          fB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) x - fB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) x)
          (boxSetND b3 L) volume := hi12.sub (hi _)
      dsimp only [I_res_AB]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_add hi123 (hi _), integral_sub hi12 (hi _), integral_add (hi _) (hi _)]
      have hQeq : (∫ x in boxSetND b3 L, fB (Q : ℝ) x) = I_res_AQ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [fB]; ring)
      rw [hQeq]
    have hb1 := hspur_B _ hB_g2; have hb2 := hspur_B _ hB_g3; have hb3 := hspur_B _ hB_g1
    have hrew : I_res_AQ = 4 * I_res_AB -
        (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) + JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) -
         JB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ))) := by linarith only [hB_split]
    rw [hrew]
    have h1 := abs_sub (4 * I_res_AB)
      (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) + JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) -
       JB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have h2 := abs_sub (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) + JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)))
      (JB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)))
    have h3 := abs_add_le (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)))
      (JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)))
    linarith only [h1, h2, h3, hb1, hb2, hb3]
  -- Step 3: Expand H_A (j = 1)
  set H_Q : R3 → ℝ := fun x => Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have hHQ_c : Continuous H_Q := Real.continuous_sin.comp ((continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)
  have hHQ_b : ∀ x : R3, |H_Q x| ≤ 1 := fun x => Real.abs_sin_le_one _
  set I_res_PQ : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) * H_Q x * H_ax x
  have hI_PQ : |I_res_PQ| ≤ 4 * |I_res_AQ| + E_ibp := by
    have hA_exp : ∀ x : R3,
        H_A x = (1 / 4 : ℝ) * (Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) +
          Real.sin (Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) * (x 1 + L / 2) / L) -
          Real.sin (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) * (x 1 + L / 2) / L) -
          Real.sin (Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)) * (x 1 + L / 2) / L)) := fun x => by
      dsimp only [H_A]; rw [sin_mul_three_eq]
      have h1 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L -
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L = Real.pi * (P : ℝ) * (x 1 + L / 2) / L := by
        linear_combination (Real.pi * (x 1 + L / 2) / L) * hAP
      have h2 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L +
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h3 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L +
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h4 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L -
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)) * (x 1 + L / 2) / L := by ring
      rw [h1, h2, h3, h4]
    have hH1_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (H_Q (boxPoint b3 1 t y) * H_ax (boxPoint b3 1 t y)) =
        (H_Q (boxPoint b3 1 0 y) * H_ax (boxPoint b3 1 0 y)) := fun y t => by
      have h0 : ∀ s : ℝ, (boxPoint b3 1 s y) (0 : Fin 3) = y 0 := fun s => by
        have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
        rw [← sl_inner_b3, ← h10, boxPoint_inner_succAbove]
      have h2 : ∀ s : ℝ, (boxPoint b3 1 s y) (2 : Fin 3) = y 1 := fun s => by
        have h12 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
        rw [← sl_inner_b3, ← h12, boxPoint_inner_succAbove]
      dsimp only [H_Q, H_ax]; rw [h0 t, h0 0, h2 t, h2 0]
    let JA : ℝ → ℝ := fun c => ∫ x in boxSetND b3 L, G x * (H_Q x * H_ax x) *
      Real.sin (Real.pi * c * (x 1 + L / 2) / L)
    have hspur_A : ∀ c : ℝ, 4 * Real.sqrt R_k ≤ |c| → |JA c| ≤ (1 / 4 : ℝ) * E_ibp :=
      fun c hc => by
        dsimp only [JA]
        have hΩ_eq : ∀ x : R3, Real.pi * c * (x 1 + L / 2) / L =
            (Real.pi * c / L) * (x 1 + L / 2) + 0 := fun x => by ring
        simp_rw [hΩ_eq]
        have hgap : 4 * (Real.pi * Real.sqrt R_k / L) ≤ |Real.pi * c / L| := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
          calc 4 * (Real.pi * Real.sqrt R_k / L) = Real.pi * (4 * Real.sqrt R_k) / L := by ring
            _ ≤ Real.pi * |c| / L :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc Real.pi_pos.le) hL.le
        have hne : Real.pi * c / L ≠ 0 := by
          intro hz; rw [hz, abs_zero] at hgap
          have : (0 : ℝ) < 4 * (Real.pi * Real.sqrt R_k / L) := by positivity
          linarith only [this, hgap]
        have h1 := abs_boxIntegral_mul_sin_coord_le hL hMG_nn hMdG_nn zero_le_one hne 1
          hG_cd1 (hHQ_c.mul hHax_c) hH1_indep
          (fun x _ => by
            dsimp only [Pi.mul_apply]; rw [abs_mul]
            exact (mul_le_mul (hHQ_b x) (hHax_b x) (abs_nonneg _)
              zero_le_one).trans_eq (one_mul 1))
          hG_b (hdG_b 1) (φ := 0)
        refine h1.trans ?_
        calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Real.pi * c / L|
            ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / (4 * (Real.pi * Real.sqrt R_k / L)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hgap
          _ = (1 / 4 : ℝ) * E_ibp := by
              dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hA_split : I_res_AQ = (1 / 4 : ℝ) *
        (I_res_PQ + JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) -
         JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) - JA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ))) := by
      let fA : ℝ → R3 → ℝ := fun c x => G x * (H_Q x * H_ax x) *
        Real.sin (Real.pi * c * (x 1 + L / 2) / L)
      have hi : ∀ c : ℝ, IntegrableOn (fA c) (boxSetND b3 L) volume := fun c =>
        integrableOn_boxSetND_of_continuousR b3 L ((hG_cd1.continuous.mul (hHQ_c.mul hHax_c)).mul
          (Real.continuous_sin.comp ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
              continuous_const)).div_const L)))
      have hpt : ∀ x : R3, G x * H_A x * H_ax x * H_Q x =
          (1 / 4 : ℝ) * (((fA (P : ℝ) x + fA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) x) -
            fA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) x) - fA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)) x) :=
        fun x => by dsimp only [fA]; rw [hA_exp x]; ring
      have hi12 : IntegrableOn (fun x => fA (P : ℝ) x + fA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) x)
          (boxSetND b3 L) volume := (hi _).add (hi _)
      have hi123 : IntegrableOn (fun x => fA (P : ℝ) x + fA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) x -
          fA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) x) (boxSetND b3 L) volume := hi12.sub (hi _)
      dsimp only [I_res_AQ]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_sub hi123 (hi _), integral_sub hi12 (hi _), integral_add (hi _) (hi _)]
      have hPeq : (∫ x in boxSetND b3 L, fA (P : ℝ) x) = I_res_PQ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [fA]; ring)
      rw [hPeq]
    have ha1 := hspur_A _ hA_g2; have ha2 := hspur_A _ hA_g1; have ha3 := hspur_A _ hA_g3
    have hrew : I_res_PQ = 4 * I_res_AQ -
        (JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) - JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) -
         JA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ))) := by linarith only [hA_split]
    rw [hrew]
    have h1 := abs_sub (4 * I_res_AQ)
      (JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) - JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) -
       JA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have h2 := abs_sub (JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) - JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)))
      (JA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)))
    have h3 := abs_sub (JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)))
      (JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)))
    linarith only [h1, h2, h3, ha1, ha2, ha3, hEibp_nn]
  -- Step 4: Frequency perturbation Ω_res -> π N₀ / L
  set H_PQ : R3 → ℝ := fun x =>
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) * H_Q x
  have hHPQ_c : Continuous H_PQ :=
    (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      hHQ_c
  have hHPQ_b : ∀ x : R3, |H_PQ x| ≤ 1 := fun x => by
    dsimp only [H_PQ]; rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (hHQ_b x) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hshift := abs_boxIntegral_trig_freq_shift_sin_le hL hMG_nn zero_le_one
    hG_cd1.continuous hHPQ_c hG_b (fun x _ => hHPQ_b x)
    (Ω := Ω_res) (Ω₀ := Real.pi * (N₀ : ℝ) / L) (φ := ω₃ * L)
  have hΩ_diff : |Ω_res - Real.pi * (N₀ : ℝ) / L| ≤ 80 * Real.pi / (L * Real.sqrt R_k) := by
    have heq : Ω_res - Real.pi * (N₀ : ℝ) / L =
        (Real.pi / L) * (Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
          Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
          Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)) := by
      dsimp only [Ω_res, ω₁, ω₂, ω₃]; rw [hω1_eq, hω2_eq, hω3_eq]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
    calc (Real.pi / L) * _ ≤ (Real.pi / L) * (80 / Real.sqrt R_k) :=
          mul_le_mul_of_nonneg_left hres (by positivity)
      _ = 80 * Real.pi / (L * Real.sqrt R_k) := by ring
  have hshift_bd : |I_res_PQ - (S_tgt * Real.cos (Real.pi * w3) +
      C_tgt * Real.sin (Real.pi * w3))| ≤ 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by
    have hI_eq : (∫ x in boxSetND b3 L, G x * H_PQ x *
        Real.sin (Ω_res * (x 0 + L / 2) + ω₃ * L)) = I_res_PQ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [H_PQ, H_ax]; ring)
    have hT_eq : (∫ x in boxSetND b3 L, G x * H_PQ x *
        Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + ω₃ * L)) =
        S_tgt * Real.cos (Real.pi * w3) + C_tgt * Real.sin (Real.pi * w3) := by
      have hcS : Continuous (fun x : R3 => G x * H_PQ x *
          Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) :=
        (hG_cd1.continuous.mul hHPQ_c).mul (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
            continuous_const)).div_const L))
      have hcC : Continuous (fun x : R3 => G x * H_PQ x *
          Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) :=
        (hG_cd1.continuous.mul hHPQ_c).mul (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
            continuous_const)).div_const L))
      have hpt : ∀ x : R3, G x * H_PQ x *
          Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + ω₃ * L) =
          (G x * H_PQ x * Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
            Real.cos (Real.pi * w3) +
          (G x * H_PQ x * Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
            Real.sin (Real.pi * w3) := fun x => by
        rw [hω3L, Real.sin_add]
        have harg : (Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) =
            Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L := by ring
        rw [harg]; ring
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
        integral_add ((integrableOn_boxSetND_of_continuousR b3 L hcS).mul_const _)
          ((integrableOn_boxSetND_of_continuousR b3 L hcC).mul_const _),
        integral_mul_const, integral_mul_const]
      have hSe : (∫ x in boxSetND b3 L, G x * H_PQ x *
          Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) = S_tgt :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [H_PQ, H_Q]; ring)
      have hCe : (∫ x in boxSetND b3 L, G x * H_PQ x *
          Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) = C_tgt :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [H_PQ, H_Q]; ring)
      rw [hSe, hCe]
    rw [hI_eq, hT_eq] at hshift
    refine hshift.trans ?_
    calc L ^ 4 * M_G * 1 * |Ω_res - Real.pi * (N₀ : ℝ) / L|
        ≤ L ^ 4 * M_G * 1 * (80 * Real.pi / (L * Real.sqrt R_k)) :=
          mul_le_mul_of_nonneg_left hΩ_diff (by positivity)
      _ = 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by field_simp [hL.ne']
  have h4r_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have htri := abs_sub I_res_PQ (I_res_PQ - (S_tgt * Real.cos (Real.pi * w3) +
    C_tgt * Real.sin (Real.pi * w3)))
  rw [sub_sub_cancel] at htri
  have hEfreq_eq : E_freq = 200 * E_ibp + 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by
    dsimp only [E_freq, E_ibp]; field_simp [Real.pi_ne_zero, hsq_pos.ne']
  rw [hEfreq_eq]
  have hE_ibp_comb : 16 * ((4 : ℝ) ^ r * (95 * E_ibp)) + 25 * E_ibp ≤
      64 * (4 : ℝ) ^ r * (200 * E_ibp) := by nlinarith only [h4r_ge1, hEibp_nn]
  have hshift_comb : 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k ≤
      64 * (4 : ℝ) ^ r * (80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k) := by
    have : 0 ≤ 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by positivity
    nlinarith only [h4r_ge1, this]
  linarith only [htri, hI_PQ, hI_AQ, hI_res_bd, hshift_bd, hE_ibp_comb, hshift_comb]

/-- Unweighted `dirSineCoeff` bound for 3D disjoint-face (`F_+ × F_-`) Westervelt in the
propagating regime `R_k = k L / π ≥ 200000` (zero filler, `m = 2`)! -/
lemma west_dirSineCoeff_prop_bound
    {L M_a M_d k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {a b : R3 → ℝ} (ha_cd1 : ContDiff ℝ 1 a) (hb_cd1 : ContDiff ℝ 1 b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j a x| ≤ M_d)
    (hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j b x| ≤ M_d)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_cd1.continuous ha_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_cd1.continuous hb_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {n₀ p q : ℕ}
    (hn₀ : ((n₀ : ℝ) + 1) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hp : ((p : ℝ) + 1) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hq : ((q : ℝ) + 1) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5)) :
    let R_k := k * L / Real.pi
    let G : R3 → ℝ := fun x => a x - b x
    |dirSineCoeff L G ![n₀, p, q]| ≤
      (256 * (L / 2) ^ (3 / 2 : ℝ)) * dfWestPropLinConst L M_a * (1 + k) ^ 9 *
        δ ^ ((1 : ℝ) / 3) +
      (256 * (2 / L) ^ (3 / 2 : ℝ)) *
        (200 * L ^ 3 * (2 * (2 * M_a) + L * (2 * M_d)) / Real.pi +
          80 * Real.pi * L ^ 3 * (2 * M_a)) / Real.sqrt R_k := by
  intro R_k G
  have hk_lo : Real.pi / L ≤ k := by
    have h1 : (1 : ℝ) ≤ k * L / Real.pi := by linarith only [hRk]
    have h2 := (le_div_iff₀ Real.pi_pos).mp h1
    rw [div_le_iff₀ hL]; linarith only [h2]
  have hG_cd1 : ContDiff ℝ 1 G := ha_cd1.sub hb_cd1
  have hMG_nn : 0 ≤ 2 * M_a := by positivity
  have hMdG_nn : 0 ≤ 2 * M_d := by positivity
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b x hx, hb_b x hx])
  have hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ 2 * M_d := fun j x hx => by
    have hsub : dirDerivR b3 j G x = dirDerivR b3 j a x - dirDerivR b3 j b x := by
      unfold dirDerivR; dsimp only [G]
      have hfd := (ha_cd1.differentiable (by norm_num) x).hasFDerivAt.fun_sub
        (hb_cd1.differentiable (by norm_num) x).hasFDerivAt
      rw [hfd.fderiv]; rfl
    rw [hsub]; exact (abs_sub _ _).trans (by linarith only [ha_db j x hx, hb_db j x hx])
  have hω₀_ge : (99 / 100 : ℝ) * (Real.pi * R_k / L) ≤ wgPropFreq L k 0 0 := by
    have heq := wgPropFreq_eq_scaled hL (k := k) (A := 1) (B := 1) le_rfl le_rfl
    simp only [Nat.sub_self, Nat.cast_one, one_pow] at heq
    rw [heq]
    have h1 : (99 / 100 : ℝ) * R_k ≤ Real.sqrt (R_k ^ 2 - 1 - 1) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (99 / 100 : ℝ) * R_k)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hRk])
    calc (99 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((99 / 100 : ℝ) * R_k) := by ring
      _ ≤ (Real.pi / L) * Real.sqrt (R_k ^ 2 - 1 - 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  set N₀ : ℕ := n₀ + 1
  set P : ℕ := p + 1
  set Q : ℕ := q + 1
  set S_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)
  set C_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) *
    Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)
  set M_f : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
  set A₃ : ℕ := 18 * M_f - P
  let B₃ : Fin 2 → ℕ := fun ph => Nat.floor ((34 / 100 : ℝ) * R_k) + ph.1
  let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
  set E_lin : ℝ := dfWestPropLinConst L M_a * (1 + k) ^ 9 * δ ^ ((1 : ℝ) / 3)
  set E_freq : ℝ := (200 * L ^ 3 * (2 * (2 * M_a) + L * (2 * M_d)) / Real.pi +
    80 * Real.pi * L ^ 3 * (2 * M_a)) / Real.sqrt R_k
  have hphase : ∀ ph : Fin 2,
      |S_tgt * Real.cos (Real.pi * w A₃ (B₃ ph)) +
       C_tgt * Real.sin (Real.pi * w A₃ (B₃ ph))| ≤
      (64 * (L / 2) ^ 3) * E_lin + 64 * E_freq := fun ph => by
    obtain ⟨A₁, A₂, B₁, B₂, hA1, hA2, hA3, hB1, hB2, hB3,
      hAP, hBQ, hsq1, hsq2, hsq3, hw1_lo, hw2_lo, hw3_lo, _,
      hres, hwsum_le, hax2, hax3, hA_g1, hA_g2, hA_g3, hB_g1, hB_g2, hB_g3⟩ :=
      even_prop_exists_triple hRk (N₀ := N₀) (P := P) (Q := Q)
        (by omega) (by omega) (by omega)
        (by exact_mod_cast hn₀) (by exact_mod_cast hp) (by exact_mod_cast hq) ph
    let n₁ : Fin 2 → ℕ := fun i => if i.1 = 0 then A₁ - 1 else A₂ - 1
    let n₂ : Fin 2 → ℕ := fun i => if i.1 = 0 then B₁ - 1 else B₂ - 1
    have hprop_f : ∀ i : Fin 2, wgTransFreq L (n₁ i) (n₂ i) ^ 2 ≤ k ^ 2 := fun i => by
      fin_cases i
      · exact wgTransFreq_sq_le_of_scaled hL hA1 hB1 hsq1
      · exact wgTransFreq_sq_le_of_scaled hL hA2 hB2 hsq2
    have hDtN_bd := dfWest_bilinear_prop_bound hL hk hk_lo hMa hδ_pos hδ_le1
      ha_cd1.continuous hb_cd1.continuous ha_b hb_b hDtN hprop_f
      (wgTransFreq_sq_le_of_scaled hL hA3 hB3 hsq3)
    have hI_raw :
        let H_A : R3 → ℝ := fun x =>
          Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
        let H_B : R3 → ℝ := fun x =>
          Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₃ ph : ℝ) * (x 2 + L / 2) / L)
        |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
          Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * 0) *
          (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
           Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
           Real.sin (wgPropFreq L k (A₃ - 1) (B₃ ph - 1) * (L / 2 - x 0)))| ≤
        (L / 2) ^ 3 * E_lin := by
      intro H_A H_B
      have hprod_eq : ∀ x : R3,
          (a x - b x) * botFaceHelmProp L k (A₃ - 1) (B₃ ph - 1) x *
            ∏ i : Fin 2, topFaceHelmProp L k (n₁ i) (n₂ i) x =
          (2 / L) ^ 3 * (G x * (H_A x * H_B x) *
            Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * 0) *
            (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₃ - 1) (B₃ ph - 1) * (L / 2 - x 0)))) := fun x => by
        rw [Fin.prod_univ_two]
        dsimp only [n₁, n₂]
        simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
        unfold topFaceHelmProp botFaceHelmProp
        have hds : ∀ (A : ℕ), 1 ≤ A → ∀ t : ℝ, dirSine1D L (A - 1) t =
            Real.sqrt (2 / L) * Real.sin (Real.pi * (A : ℝ) * (t + L / 2) / L) := fun A hA t => by
          unfold dirSine1D
          have : ((A - 1 : ℕ) : ℝ) + 1 = (A : ℝ) := by exact_mod_cast (by omega : A - 1 + 1 = A)
          rw [this]
        rw [hds A₁ hA1, hds A₂ hA2, hds A₃ hA3, hds B₁ hB1, hds B₂ hB2, hds (B₃ ph) hB3]
        have hsq6 : Real.sqrt (2 / L) ^ 6 = (2 / L) ^ 3 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
        dsimp only [G, H_A, H_B]
        simp only [mul_zero, pow_zero, mul_one]
        calc _ = Real.sqrt (2 / L) ^ 6 * ((a x - b x) *
                ((Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
                  Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
                  Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)) *
                 (Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
                  Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
                  Real.sin (Real.pi * (B₃ ph : ℝ) * (x 2 + L / 2) / L))) *
                (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
                 Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
                 Real.sin (wgPropFreq L k (A₃ - 1) (B₃ ph - 1) * (L / 2 - x 0)))) := by ring
          _ = _ := by rw [hsq6]
      have hrew : (∫ x in boxSetND b3 L, (a x - b x) *
            botFaceHelmProp L k (A₃ - 1) (B₃ ph - 1) x *
            ∏ i : Fin 2, topFaceHelmProp L k (n₁ i) (n₂ i) x) =
          (2 / L) ^ 3 * ∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
            Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * 0) *
            (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₃ - 1) (B₃ ph - 1) * (L / 2 - x 0))) := by
        rw [← integral_const_mul]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hprod_eq)
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / L) ^ 3)] at hDtN_bd
      have hinv : (L / 2) ^ 3 * (2 / L) ^ 3 = 1 := by field_simp [hL.ne']
      calc _ = (L / 2) ^ 3 * ((2 / L) ^ 3 * _) := by rw [← mul_assoc, hinv, one_mul]
        _ ≤ (L / 2) ^ 3 * E_lin := mul_le_mul_of_nonneg_left hDtN_bd (by positivity)
    have hax := west_prop_axial_step (r := 0) hL hMG_nn hMdG_nn hRk hG_cd1 hG_b (hdG_b 0)
      hA1 hA2 hA3 hB1 hB2 hB3 hω₀_ge hw1_lo hw2_lo hw3_lo hwsum_le hax2 hax3 hI_raw
    have htr := west_prop_transverse_shift_step (r := 0) hL hMG_nn hMdG_nn hRk
      hA1 hA2 hA3 hB1 hB2 hB3 hAP hBQ hres hA_g1 hA_g2 hA_g3 hB_g1 hB_g2 hB_g3
      hG_cd1 hG_b hdG_b hax
    simpa only [pow_zero, mul_one] using htr
  have hdet := even_prop_phase_det hRk (P := P) (by exact_mod_cast hp)
  have hdet' : (1 : ℝ) / 2 ≤
      |Real.sin (Real.pi * w A₃ (B₃ 1) - Real.pi * w A₃ (B₃ 0))| := by
    have hB1 : B₃ 1 = B₃ 0 + 1 := by simp [B₃]
    have hneg : Real.pi * w A₃ (B₃ 1) - Real.pi * w A₃ (B₃ 0) =
        -(Real.pi * (w A₃ (B₃ 0) - w A₃ (B₃ 0 + 1))) := by rw [hB1]; ring
    rw [hneg, Real.sin_neg, abs_neg]; exact hdet
  have hS_bd := abs_le_of_phase_sin_pair
    (by have := dfWestPropLinConst_nonneg hL hMa
        have := hk.1.le
        have := Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / 3)
        positivity)
    hdet' (hphase 0) (hphase 1)
  have hcoeff_eq : dirSineCoeff L G ![n₀, p, q] = (2 / L) ^ (3 / 2 : ℝ) * S_tgt := by
    unfold dirSineCoeff dirSine3D dirSine1D; dsimp only [S_tgt]
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hsq3 : Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) =
        (2 / L) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 / L),
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2 / L)]; norm_num
    have hN0c : (N₀ : ℝ) = (n₀ : ℝ) + 1 := by dsimp only [N₀]; push_cast; ring
    have hPc : (P : ℝ) = (p : ℝ) + 1 := by dsimp only [P]; push_cast; ring
    have hQc : (Q : ℝ) = (q : ℝ) + 1 := by dsimp only [Q]; push_cast; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hN0c, hPc, hQc, ← hsq3]; ring
  rw [hcoeff_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 / L) _)]
  have hpow_cancel : (2 / L) ^ (3 / 2 : ℝ) * (L / 2) ^ 3 = (L / 2) ^ (3 / 2 : ℝ) := by
    have hinv : (2 / L) = (L / 2)⁻¹ := by field_simp [hL.ne']
    rw [hinv, Real.inv_rpow (by positivity : (0 : ℝ) ≤ L / 2),
      ← Real.rpow_natCast (L / 2) 3, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ L / 2),
      ← Real.rpow_add (by positivity : (0 : ℝ) < L / 2)]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hS_bd
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / L) (3 / 2 : ℝ))
  refine hmul.trans_eq ?_
  calc (2 / L) ^ (3 / 2 : ℝ) * (4 * ((64 * (L / 2) ^ 3) * E_lin + 64 * E_freq))
      = 256 * ((2 / L) ^ (3 / 2 : ℝ) * (L / 2) ^ 3) * E_lin +
        256 * (2 / L) ^ (3 / 2 : ℝ) * E_freq := by ring
    _ = _ := by rw [hpow_cancel]; dsimp only [E_lin, E_freq]; ring

/-- **HEADLINE THEOREM 1 (Unweighted Disjoint-Face `F_+ × F_-` 3D Westervelt Propagating
Increasing Stability):**
For all spectral-gap wavenumbers `k ≥ π / L`, all `0 < δ ≤ 1`, any `C¹` Westervelt nonlinearity
coefficients `a, b` bounded in `C¹(closedBox3 L)` by `(M_a, M_d)`, and any `C¹` test `φ` vanishing
on `∂Q_L`, with **100% unweighted** `H⁻¹(Q_L)` pairing (no interior cutoff `η > 0`, no weight):
$$\left|\int_{Q_L} (a(x) - b(x))\, \varphi(x)\, dx\right| \le
  \left(C_1 (1 + k)^{10} \delta^{1/3} + \frac{C_3}{k^{1/5}}\right) \|\varphi\|_{H^1(Q_L)}.$$ -/
theorem disjointFace_westervelt_propagating_increasing_stability_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (_hk_lo : Real.pi / L ≤ k)
        (_hδ_pos : 0 < δ) (_hδ_le1 : δ ≤ 1)
        {a b : R3 → ℝ} (ha_cd1 : ContDiff ℝ 1 a) (hb_cd1 : ContDiff ℝ 1 b)
        (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
        (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j a x| ≤ M_d)
        (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j b x| ≤ M_d)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
          |weakWesterveltDtN hL hk hMa ha_cd1.continuous ha_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakWesterveltDtN hL hk hMa hb_cd1.continuous hb_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (a x - b x) * φ x| ≤
          (C₁ * (1 + k) ^ 10 * δ ^ ((1 : ℝ) / 3) + C₃ / k ^ ((1 : ℝ) / 5)) *
            ‖embH1 L hL φ hφ‖ := by
  set M_G : ℝ := 2 * M_a
  set M_dG : ℝ := 2 * M_d
  set K_lin : ℝ := (256 * (L / 2) ^ (3 / 2 : ℝ)) * dfWestPropLinConst L M_a * (1 + L / Real.pi)
  set C₁ : ℝ := K_lin + 1
  set K_hi : ℝ := (256 * (2 / L) ^ (3 / 2 : ℝ)) *
      (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) +
    (2 * L / Real.pi) * M_G * Real.sqrt (L ^ 3)
  set C₃ : ℝ := K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) +
    M_G * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) + 1
  have hMG_nn : 0 ≤ M_G := by positivity
  have hMdG_nn : 0 ≤ M_dG := by positivity
  have hKlin_nn : 0 ≤ K_lin := by
    have := dfWestPropLinConst_nonneg hL hMa; dsimp only [K_lin]; positivity
  have hKhi_nn : 0 ≤ K_hi := by dsimp only [K_hi]; positivity
  have hC1_pos : 0 < C₁ := by dsimp only [C₁]; linarith
  have hC3_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  refine ⟨C₁, C₃, hC1_pos, hC3_pos, ?_⟩
  intro k δ hk hk_lo hδ_pos hδ_le1 a b ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db hDtN φ hφ hφ_bdry
  have hk_pos : 0 < k := hk.1
  set R_k : ℝ := k * L / Real.pi
  have hRk_pos : 0 < R_k := by dsimp only [R_k]; positivity
  set G : R3 → ℝ := fun x => a x - b x
  have hG_c : Continuous G := (ha_cd1.sub hb_cd1).continuous
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b x hx, hb_b x hx])
  by_cases hRk : (200000 : ℝ) ≤ R_k
  · set u : ℝ := R_k ^ ((1 : ℝ) / 5)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hRk_pos _
    have hu_ge2 : (2 : ℝ) ≤ u := by
      have h32 : (32 : ℝ) ≤ R_k := by linarith only [hRk]
      have h1 : (32 : ℝ) ^ ((1 : ℝ) / 5) ≤ u := Real.rpow_le_rpow (by norm_num) h32 (by norm_num)
      have h2 : (2 : ℝ) = (32 : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      linarith only [h1, h2]
    set M_cut : ℕ := Nat.floor u
    have hM_le_u : (M_cut : ℝ) ≤ u := Nat.floor_le hu_pos.le
    have hM_ge_half : u / 2 ≤ (M_cut : ℝ) := by
      have hlt : u < (M_cut : ℝ) + 1 := Nat.lt_floor_add_one u
      linarith only [hlt, hu_ge2]
    have hM_ge2 : 2 ≤ M_cut := Nat.le_floor hu_ge2
    have hM_pos : (0 : ℝ) < (M_cut : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hM_ge2
    have hM_sq3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ R_k ^ ((3 : ℝ) / 10) := by
      have h1 : (M_cut : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_u 3
      calc Real.sqrt ((M_cut : ℝ) ^ 3) ≤ Real.sqrt (u ^ 3) := Real.sqrt_le_sqrt h1
        _ = (u ^ 3) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ = R_k ^ ((3 : ℝ) / 10) := by
            dsimp only [u]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hRk_pos.le, ← Real.rpow_mul hRk_pos.le]
            norm_num
    have hRk310_le : R_k ^ ((3 : ℝ) / 10) ≤ (1 + L / Real.pi) * (1 + k) := by
      have hRk_ge1 : (1 : ℝ) ≤ R_k := by linarith only [hRk]
      have h1 : R_k ^ ((3 : ℝ) / 10) ≤ R_k ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hRk_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      have h2 : R_k ≤ (1 + L / Real.pi) * (1 + k) := by
        dsimp only [R_k]
        have hLp : 0 < L / Real.pi := by positivity
        nlinarith only [hLp, hk_pos, show k * L / Real.pi = (L / Real.pi) * k by ring]
      exact h1.trans h2
    have hRk310_div_sq : R_k ^ ((3 : ℝ) / 10) / Real.sqrt R_k = 1 / u := by
      dsimp only [u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hRk_pos,
        show (3 : ℝ) / 10 - 1 / 2 = -((1 : ℝ) / 5) by norm_num,
        Real.rpow_neg hRk_pos.le]
      exact (one_div _).symm
    have hinv_u : 1 / u = (Real.pi / L) ^ ((1 : ℝ) / 5) / k ^ ((1 : ℝ) / 5) := by
      dsimp only [u, R_k]
      rw [show k * L / Real.pi = k * (L / Real.pi) by ring,
        Real.mul_rpow hk_pos.le (by positivity : 0 ≤ L / Real.pi),
        show (L / Real.pi) = (Real.pi / L)⁻¹ by field_simp [hL.ne', Real.pi_ne_zero],
        Real.inv_rpow (by positivity : 0 ≤ Real.pi / L)]
      field_simp [Real.rpow_pos_of_pos hk_pos ((1 : ℝ) / 5) |>.ne',
        Real.rpow_pos_of_pos (by positivity : 0 < Real.pi / L) ((1 : ℝ) / 5) |>.ne']
    set E_low : ℝ := (256 * (L / 2) ^ (3 / 2 : ℝ)) * dfWestPropLinConst L M_a * (1 + k) ^ 9 *
        δ ^ ((1 : ℝ) / 3) +
      (256 * (2 / L) ^ (3 / 2 : ℝ)) *
        (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) /
        Real.sqrt R_k
    have hElow_nn : 0 ≤ E_low := by
      have := dfWestPropLinConst_nonneg hL hMa
      have := hk_pos.le
      have := Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / 3)
      dsimp only [E_low]; positivity
    have hlow : ∀ idx : Fin 3 → ℕ, (∀ j : Fin 3, idx j < M_cut) →
        |dirSineCoeff L G idx| ≤ E_low := fun idx hidx => by
      have hidx_eq : idx = ![idx 0, idx 1, idx 2] := by ext j; fin_cases j <;> rfl
      rw [hidx_eq]
      have hle : ∀ j : Fin 3, ((idx j : ℝ) + 1) ≤ R_k ^ ((1 : ℝ) / 5) := fun j => by
        have h1 : ((idx j + 1 : ℕ) : ℝ) ≤ (M_cut : ℝ) := Nat.cast_le.mpr (hidx j)
        push_cast at h1; exact h1.trans hM_le_u
      exact west_dirSineCoeff_prop_bound hL hk hMa hMd hδ_pos hδ_le1 hRk
        ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db hDtN (hle 0) (hle 1) (hle 2)
    have hmain := abs_boxIntegral_le_of_dirSineCoeff_bound hL hMG_nn hElow_nn hG_c hG_b
      M_cut (le_trans (by norm_num) hM_ge2) hlow hφ hφ_bdry
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hpart1 : ((256 * (L / 2) ^ (3 / 2 : ℝ)) * dfWestPropLinConst L M_a * (1 + k) ^ 9 *
          δ ^ ((1 : ℝ) / 3)) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
        C₁ * (1 + k) ^ 10 * δ ^ ((1 : ℝ) / 3) := by
      have hA_nn : 0 ≤ (256 * (L / 2) ^ (3 / 2 : ℝ)) * dfWestPropLinConst L M_a * (1 + k) ^ 9 *
          δ ^ ((1 : ℝ) / 3) := by
        have := dfWestPropLinConst_nonneg hL hMa; have := hk_pos.le
        have := Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / 3); positivity
      calc _ ≤ ((256 * (L / 2) ^ (3 / 2 : ℝ)) * dfWestPropLinConst L M_a * (1 + k) ^ 9 *
              δ ^ ((1 : ℝ) / 3)) * ((1 + L / Real.pi) * (1 + k)) :=
            mul_le_mul_of_nonneg_left (hM_sq3.trans hRk310_le) hA_nn
        _ = K_lin * (1 + k) ^ 10 * δ ^ ((1 : ℝ) / 3) := by dsimp only [K_lin]; ring
        _ ≤ C₁ * (1 + k) ^ 10 * δ ^ ((1 : ℝ) / 3) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.rpow_nonneg hδ_pos.le _)
            dsimp only [C₁]; linarith
    have hpart2 : ((256 * (2 / L) ^ (3 / 2 : ℝ)) *
          (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) /
          Real.sqrt R_k) * Real.sqrt ((M_cut : ℝ) ^ 3) +
        (L / (Real.pi * (M_cut : ℝ))) * M_G * Real.sqrt (L ^ 3) ≤
        C₃ / k ^ ((1 : ℝ) / 5) := by
      have h1 : ((256 * (2 / L) ^ (3 / 2 : ℝ)) *
            (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) /
            Real.sqrt R_k) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
          ((256 * (2 / L) ^ (3 / 2 : ℝ)) *
            (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G)) *
            (1 / u) := by
        calc _ ≤ ((256 * (2 / L) ^ (3 / 2 : ℝ)) *
                (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) /
                Real.sqrt R_k) * R_k ^ ((3 : ℝ) / 10) :=
              mul_le_mul_of_nonneg_left hM_sq3 (by positivity)
          _ = ((256 * (2 / L) ^ (3 / 2 : ℝ)) *
                (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G)) *
                (R_k ^ ((3 : ℝ) / 10) / Real.sqrt R_k) := by ring
          _ = _ := by rw [hRk310_div_sq]
      have h2 : (L / (Real.pi * (M_cut : ℝ))) * M_G * Real.sqrt (L ^ 3) ≤
          ((2 * L / Real.pi) * M_G * Real.sqrt (L ^ 3)) * (1 / u) := by
        have hinvM : 1 / (M_cut : ℝ) ≤ 2 / u := by
          rw [div_le_div_iff₀ hM_pos hu_pos]; linarith only [hM_ge_half]
        calc _ = (L / Real.pi * M_G * Real.sqrt (L ^ 3)) * (1 / (M_cut : ℝ)) := by ring
          _ ≤ (L / Real.pi * M_G * Real.sqrt (L ^ 3)) * (2 / u) :=
              mul_le_mul_of_nonneg_left hinvM (by positivity)
          _ = _ := by ring
      have h3 : K_hi * (1 / u) = (K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5)) / k ^ ((1 : ℝ) / 5) := by
        rw [hinv_u]; ring
      have hK_le_C3 : K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) ≤ C₃ := by
        dsimp only [C₃]; have : 0 ≤ M_G * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5)
            := by positivity
        linarith only [this]
      calc _ ≤ ((256 * (2 / L) ^ (3 / 2 : ℝ)) *
              (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G)) *
              (1 / u) + ((2 * L / Real.pi) * M_G * Real.sqrt (L ^ 3)) * (1 / u) :=
            add_le_add h1 h2
        _ = K_hi * (1 / u) := by dsimp only [K_hi]; ring
        _ = (K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5)) / k ^ ((1 : ℝ) / 5) := h3
        _ ≤ C₃ / k ^ ((1 : ℝ) / 5) :=
            div_le_div_of_nonneg_right hK_le_C3 (Real.rpow_pos_of_pos hk_pos _).le
    have hsplit : E_low * Real.sqrt ((M_cut : ℝ) ^ 3) =
        ((256 * (L / 2) ^ (3 / 2 : ℝ)) * dfWestPropLinConst L M_a * (1 + k) ^ 9 *
          δ ^ ((1 : ℝ) / 3)) * Real.sqrt ((M_cut : ℝ) ^ 3) +
        ((256 * (2 / L) ^ (3 / 2 : ℝ)) *
          (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) /
          Real.sqrt R_k) * Real.sqrt ((M_cut : ℝ) ^ 3) := by dsimp only [E_low]; ring
    linarith only [hsplit, hpart1, hpart2]
  · -- Low-to-moderate wavenumber (`R_k < 200000`): absorbed into `C₃ / k^{1/5}` via `L²` bound!
    push Not at hRk
    have hk_hi : k ≤ 200000 * Real.pi / L := by
      have h1 : k * L / Real.pi ≤ 200000 := hRk.le
      have h2 := (div_le_iff₀ Real.pi_pos).mp h1
      rw [le_div_iff₀ hL]; linarith only [h2]
    have hL2 := abs_boxIntegral_le_L2_embH1 hL hMG_nn hG_c hG_b hφ hφ_bdry
    refine hL2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hk5_le : k ^ ((1 : ℝ) / 5) ≤ (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hk_pos.le hk_hi (by norm_num)
    have hC3_ge : M_G * Real.sqrt (L ^ 3) * k ^ ((1 : ℝ) / 5) ≤ C₃ := by
      have h1 := mul_le_mul_of_nonneg_left hk5_le (by positivity : 0 ≤ M_G * Real.sqrt (L ^ 3))
      have h2 : 0 ≤ K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) := by positivity
      dsimp only [C₃]; linarith only [h1, h2]
    have hdiv : M_G * Real.sqrt (L ^ 3) ≤ C₃ / k ^ ((1 : ℝ) / 5) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)]; exact hC3_ge
    have hdtn_nn : 0 ≤ C₁ * (1 + k) ^ 10 * δ ^ ((1 : ℝ) / 3) := by
      have := hk_pos.le; positivity
    linarith only [hdiv, hdtn_nn]

/-! ### Section 3: Unweighted Evanescent Stability & Uniform Hybrid Increasing Stability -/



/-- 3D box integral bound for replacing the axial `sinh` kernel by `exp(r * (x 0 + L / 2))`,
for any continuous `G` with `|G| ≤ M_G` and continuous `H` with `|H| ≤ 1` (ZERO `C¹` needed!). -/
private lemma west_abs_boxIntegral_evan_axial_replace_le {L γ₁ γs r R M_G : ℝ} {m : ℕ}
    (hL : 0 < L) (hγ1 : 0 < γ₁) (hγs : 0 < γs) (hm : 1 ≤ m)
    (hr : r ≤ R) (hR : 0 ≤ R) (hMG : 0 ≤ M_G)
    {G H : R3 → ℝ} (hG_c : Continuous G) (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hH_c : Continuous H) (hH_b : ∀ x : R3, |H x| ≤ 1) :
    |(∫ x in boxSetND b3 L, G x *
        ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * H x) -
      (∫ x in boxSetND b3 L, G x * Real.exp (r * (x 0 + L / 2)) * H x)| ≤
      M_G * L ^ 2 *
        (L ^ 2 * |(m : ℝ) * γ₁ - γs - r| + (m : ℝ) / (2 * γ₁) + 1 / (2 * γs)) *
        Real.exp ((R + |(m : ℝ) * γ₁ - γs - r|) * L) := by
  let ker : ℝ → ℝ := fun t =>
    (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
      Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t)) -
    Real.exp (r * (t + L / 2))
  have hker_c : Continuous ker := by dsimp only [ker]; fun_prop
  have h1c : Continuous (fun x : R3 => G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
      Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * H x) := by
    have h0 : Continuous (fun x : R3 => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    fun_prop
  have h2c : Continuous (fun x : R3 => G x * Real.exp (r * (x 0 + L / 2)) * H x) :=
    (hG_c.mul (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))).mul hH_c
  have hsub : (∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * H x) -
      (∫ x in boxSetND b3 L, G x * Real.exp (r * (x 0 + L / 2)) * H x) =
      ∫ x in boxSetND b3 L, G x * ker (x 0) * H x := by
    rw [← integral_sub (integrableOn_boxSetND_of_continuousR b3 L h1c)
      (integrableOn_boxSetND_of_continuousR b3 L h2c)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only [ker]; ring)
  rw [hsub]
  have hcont : Continuous (fun x : R3 => G x * ker (x 0) * H x) :=
    (hG_c.mul (hker_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul hH_c
  have h1 : |∫ x in boxSetND b3 L, G x * ker (x 0) * H x| ≤
      ∫ x in boxSetND b3 L, M_G * |ker (x 0)| := by
    have hnorm : |∫ x in boxSetND b3 L, G x * ker (x 0) * H x| ≤
        ∫ x in boxSetND b3 L, |G x * ker (x 0) * H x| := by
      simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (f := fun x : R3 => G x * ker (x 0) * H x) (μ := volume.restrict (boxSetND b3 L))
    refine hnorm.trans (MeasureTheory.setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L hcont.abs)
      (integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul (hker_c.abs.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)))
      (measurableSet_boxSetND b3 L) fun x hx => ?_)
    have hxcl := dfh_boxSetND_subset_closedBox3 hx
    rw [abs_mul, abs_mul]
    calc |G x| * |ker (x 0)| * |H x|
        ≤ M_G * |ker (x 0)| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hG_b x hxcl) (abs_nonneg _))
            (hH_b x) (abs_nonneg _) (by positivity)
      _ = M_G * |ker (x 0)| := mul_one _
  have h2 : ∫ x in boxSetND b3 L, M_G * |ker (x 0)| =
      M_G * L ^ 2 * ∫ t in (-L / 2)..(L / 2), |ker t| := by
    rw [integral_const_mul]
    have hprod := boxIntegral_sep3 hL (f0 := fun t => |ker t|) (f1 := fun _ => (1 : ℝ))
      (f2 := fun _ => (1 : ℝ))
    have hrew : (∫ x in boxSetND b3 L, |ker (x 0)|) =
        ∫ x in boxSetND b3 L, |ker (x 0)| * 1 * 1 := by simp
    rw [hrew, hprod]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show L / 2 - -L / 2 = L by ring]
    ring
  refine h1.trans ?_
  rw [h2]
  exact (mul_le_mul_of_nonneg_left
    (integral_abs_evan_sinh_kernel_sub_exp_le hL hγ1 hγs hm hr hR) (by positivity)).trans_eq
    (by ring)

/-- **Shared Transverse Peeling Step (Even `m = 2 * d`, Sine Product):**
Peels `∏_{i : Fin (2 * d + 1)} sin(π freq_i (x j + L/2) / L)` along coordinate `j ∈ {1, 2}`
into the single resonant `sin(π P (x j + L/2) / L)` mode plus `O(2^(2d) * E_ibp)` IBP error! -/
private lemma west_evan_transverse_peel_sin {L M_G M_dG M_H : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hMH : 0 ≤ M_H)
    {d N_idx K P : ℕ} (h3N : 3 * N_idx ≤ 4 * K) (hN1 : 1 ≤ N_idx)
    (j : Fin 3) (g : Fin (2 * d) → ℕ) (hg_ge : ∀ i : Fin (2 * d), K ≤ g i)
    {G H : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG)
    (hH_c : Continuous H)
    (hH_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 j t y) = H (boxPoint b3 j 0 y))
    (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H) :
    let As : ℕ := (∑ i : Fin (2 * d), g i) + P
    |∫ x in boxSetND b3 L, G x * H x * Real.sin (Real.pi * (P : ℝ) * (x j + L / 2) / L)| ≤
      (2 : ℝ) ^ (2 * d) *
        (|∫ x in boxSetND b3 L, G x * H x *
          (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
            ∏ i : Fin (2 * d), Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))| +
          L ^ 3 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ))) := by
  intro As
  let m : ℕ := 2 * d
  set E_ibp : ℝ := L ^ 3 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ))
  have hEibp_nn : 0 ≤ E_ibp := by dsimp only [E_ibp]; positivity
  set freq : Fin (m + 1) → ℝ := fun i =>
    if h : i.1 < m then (g ⟨i.1, h⟩ : ℝ) else (As : ℝ)
  have hgap := evan_transverse_sign_gap (m := 2 * d) g hg_ge h3N hN1 (P := P)
  obtain ⟨hsum_res, hsum_neg, hprod_res, hprod_neg, hne_rn, hspur⟩ := hgap
  set σ_res : Fin (m + 1) → Bool := fun i => decide (i.1 < m)
  set σ_neg : Fin (m + 1) → Bool := fun i => decide (¬ (i.1 < m))
  set Ω : (Fin (m + 1) → Bool) → ℝ := fun σ => ∑ i : Fin (m + 1), boolSign (σ i) * freq i
  let T : (Fin (m + 1) → Bool) → R3 → ℝ := fun σ x =>
    (∏ i : Fin (m + 1), boolSign (σ i)) *
      (G x * H x * Real.sin (Real.pi * Ω σ * (x j + L / 2) / L))
  have hprod_eq : ∀ x : R3,
      Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
        ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L) =
      ((-1 : ℝ) ^ d / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool,
        (∏ i : Fin (m + 1), boolSign (σ i)) * Real.sin (Real.pi * Ω σ * (x j + L / 2) / L) := by
    intro x
    have h1 := prod_sin_odd_eq d (fun i : Fin (2 * d + 1) =>
      Real.pi * freq i * (x j + L / 2) / L)
    have hprod_f : ∏ i : Fin (2 * d + 1), Real.sin (Real.pi * freq i * (x j + L / 2) / L) =
        Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin (2 * d), Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L) := by
      rw [Fin.prod_univ_castSucc]
      have hlast : freq (Fin.last (2 * d)) = (As : ℝ) := by dsimp only [freq, m]; simp
      have hcast : ∀ i : Fin (2 * d), freq (Fin.castSucc i) = (g i : ℝ) := fun i => by
        dsimp only [freq, m]; simp [i.2]
      rw [hlast, Finset.prod_congr rfl fun i _ => by rw [hcast i], mul_comm]
    have harg : ∀ σ : Fin (2 * d + 1) → Bool,
        (∑ i : Fin (2 * d + 1), boolSign (σ i) * (Real.pi * freq i * (x j + L / 2) / L)) =
        Real.pi * Ω σ * (x j + L / 2) / L := fun σ => by
      dsimp only [Ω]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [harg] at h1
    rw [← hprod_f, h1]
  have hiT : ∀ σ ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)),
      IntegrableOn (T σ) (boxSetND b3 L) volume := fun σ _ =>
    integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const.mul ((hG_cd1.continuous.mul hH_c).mul
        (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const)).div_const L))))
  have hsplit : (∫ x in boxSetND b3 L, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))) =
      ((-1 : ℝ) ^ d / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool,
        ∫ x in boxSetND b3 L, T σ x := by
    have hpt : ∀ x : R3, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L)) =
        ((-1 : ℝ) ^ d / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool, T σ x := fun x => by
      rw [hprod_eq x, mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun σ _ => by dsimp only [T]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      sl_integral_finset_sum Finset.univ (f := T) hiT]
  set I_tgt : ℝ := ∫ x in boxSetND b3 L, G x * H x *
    Real.sin (Real.pi * (P : ℝ) * (x j + L / 2) / L)
  have hTres : (∫ x in boxSetND b3 L, T σ_res x) = I_tgt := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [T]; rw [hprod_res]
    have hΩ : Ω σ_res = -(P : ℝ) := hsum_res
    rw [hΩ, show Real.pi * -(P : ℝ) * (x j + L / 2) / L =
      -(Real.pi * (P : ℝ) * (x j + L / 2) / L) by ring, Real.sin_neg]; ring
  have hTneg : (∫ x in boxSetND b3 L, T σ_neg x) = I_tgt := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [T]; rw [hprod_neg]
    have hpow : (-1 : ℝ) ^ m = 1 := by dsimp only [m]; rw [pow_mul]; norm_num
    have hΩ : Ω σ_neg = (P : ℝ) := hsum_neg
    rw [hpow, hΩ, one_mul]
  set S_sp : Finset (Fin (m + 1) → Bool) := (Finset.univ.erase σ_res).erase σ_neg
  have hneg_mem : σ_neg ∈ Finset.univ.erase σ_res :=
    Finset.mem_erase.mpr ⟨hne_rn.symm, Finset.mem_univ _⟩
  have hsum_sp : ∑ σ : Fin (m + 1) → Bool, (∫ x in boxSetND b3 L, T σ x) =
      2 * I_tgt + ∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ_res),
      ← Finset.add_sum_erase _ _ hneg_mem, hTres, hTneg]
    ring
  have hsp_bd : ∀ σ ∈ S_sp, |∫ x in boxSetND b3 L, T σ x| ≤ E_ibp := fun σ hσ => by
    have hne_n : σ ≠ σ_neg := (Finset.mem_erase.mp hσ).1
    have hne_r : σ ≠ σ_res := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ).2).1
    have hprod_abs : |∏ i : Fin (m + 1), boolSign (σ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign _
    dsimp only [T]; rw [integral_const_mul, abs_mul, hprod_abs, one_mul]
    have hΩ_ge : (N_idx : ℝ) ≤ |Ω σ| := hspur σ hne_r hne_n
    have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by exact_mod_cast (by omega : 0 < N_idx)
    have hω_ge : Real.pi * (N_idx : ℝ) / L ≤ |Real.pi * Ω σ / L| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_ge Real.pi_pos.le) hL.le
    have hω_ne : Real.pi * Ω σ / L ≠ 0 := by
      have : (0 : ℝ) < |Real.pi * Ω σ / L| := lt_of_lt_of_le (by positivity) hω_ge
      exact abs_pos.mp this
    have hrew : (∫ x in boxSetND b3 L, G x * H x * Real.sin (Real.pi * Ω σ * (x j + L / 2) / L)) =
        ∫ x in boxSetND b3 L, G x * H x *
          Real.sin ((Real.pi * Ω σ / L) * (x j + L / 2) + 0) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [add_zero]; congr 2; ring)
    rw [hrew]
    have hibp := abs_boxIntegral_mul_sin_coord_le hL hMG hMdG hMH hω_ne j hG_cd1 hH_c hH_indep
      hH_b hG_b hdG_b (φ := 0)
    refine hibp.trans ?_
    calc L ^ 2 * M_H * (2 * M_G + L * M_dG) / |Real.pi * Ω σ / L|
        ≤ L ^ 2 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ) / L) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hω_ge
      _ = E_ibp := by dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hN_pos.ne']
  have hsp_sum : |∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x| ≤ (2 : ℝ) ^ (m + 1) * E_ibp := by
    have hcard : (S_sp.card : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have h1 : S_sp.card ≤ Fintype.card (Fin (m + 1) → Bool) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin (m + 1) → Bool) = 2 ^ (m + 1) := by simp
      rw [h2] at h1; exact_mod_cast h1
    calc _ ≤ ∑ σ ∈ S_sp, |∫ x in boxSetND b3 L, T σ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ S_sp, E_ibp := Finset.sum_le_sum hsp_bd
      _ = (S_sp.card : ℝ) * E_ibp := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (m + 1) * E_ibp := mul_le_mul_of_nonneg_right hcard hEibp_nn
  have htot : |2 * I_tgt + ∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x| =
      (2 : ℝ) ^ (m + 1) * |∫ x in boxSetND b3 L, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))| := by
    rw [hsplit, hsum_sp, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
    field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
  have htri := abs_sub_abs_le_abs_add (2 * I_tgt) (∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), htot] at htri
  have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
  rw [h2m1] at htri hsp_sum
  linarith only [htri, hsp_sum]


/-- Unweighted `m = 2` zero-filler Laplace moment bound for 3D disjoint-face (`F_+ × F_-`)
Westervelt (`k_min ≤ k`, `0 < δ ≤ 1`, NO filler weight!). -/
lemma west_evan_laplace_moment_bound
    {L M_a M_d k_min k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hkmin_pos : 0 < k_min) (hk_ge : k_min ≤ k)
    (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {n p q N_idx : ℕ} (hN16 : 16 ≤ N_idx)
    (hc_le : evanRateC L 2 (p + 1) (q + 1) n ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hPQ_le : ((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hRk_le : k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hE_le1 : (Real.pi / L) * (32 * (evanRateC L 2 (p + 1) (q + 1) n + 1) ^ 3 +
        16 * (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      (Real.pi / L) * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤ 1)
    {a b : R3 → ℝ} (ha_cd1 : ContDiff ℝ 1 a) (hb_cd1 : ContDiff ℝ 1 b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j a x| ≤ M_d)
    (hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j b x| ≤ M_d)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      |weakWesterveltDtN hL hk hMa ha_cd1.continuous ha_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakWesterveltDtN hL hk hMa hb_cd1.continuous hb_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let c : ℝ := evanRateC L 2 (p + 1) (q + 1) n
    let E_rate : ℝ := (Real.pi / L) *
      (32 * (c + 1) ^ 3 + 16 * (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + 1) ^ 2) /
        Real.sqrt (N_idx : ℝ) +
      (Real.pi / L) * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ)
    |∫ x in boxSetND b3 L, (a x - b x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤
      (2 / L) * 16 *
        ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 *
            Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3) +
          (2 * M_a * L ^ 2 * (L ^ 2 * E_rate + 3 * L / (2 * Real.pi * (N_idx : ℝ))) +
            2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
            Real.exp (((n : ℝ) + 2) * L)) := by
  intro c E_rate
  have hN1 : 1 ≤ N_idx := by omega
  set P : ℕ := p + 1
  set Q : ℕ := q + 1
  obtain ⟨hK1, hKN, h3N, hAs1, hBs1, hevan1, hevanS, hγ1_lo, hγs_lo, _, hγ1_hi, _, hμs_hi, hgap⟩ :=
    evan_zeroFiller_rate_bounds hL hk.1.le (m := 2) (P := P) (Q := Q) (n := n)
      (by norm_num) hN16 hc_le hPQ_le hRk_le
  set D : ℕ := Nat.floor (c * Real.sqrt (N_idx : ℝ))
  set K : ℕ := N_idx - D
  set As : ℕ := N_idx + K + P
  set Bs : ℕ := N_idx + K + Q
  set γ₁ : ℝ := wgEvanFreq L k (N_idx - 1) (K - 1)
  set γs : ℝ := wgEvanFreq L k (As - 1) (Bs - 1)
  let g₁ : Fin 2 → ℕ := fun i => if i.1 = 0 then N_idx else K
  let g₂ : Fin 2 → ℕ := fun i => if i.1 = 0 then K else N_idx
  let n₁ : Fin 2 → ℕ := fun i => if i.1 = 0 then N_idx - 1 else K - 1
  let n₂ : Fin 2 → ℕ := fun i => if i.1 = 0 then K - 1 else N_idx - 1
  have hAs_sum : (∑ i : Fin 2, g₁ i) + P = As := by
    rw [Fin.sum_univ_two]; simp [g₁, As]
  have hBs_sum : (∑ i : Fin 2, g₂ i) + Q = Bs := by
    rw [Fin.sum_univ_two]; dsimp only [g₂, Bs]; simp; omega
  have hAs_def : (2 + 1) / 2 * N_idx + 2 / 2 * K + P = As := by simp [As]
  have hBs_def : 2 / 2 * N_idx + (2 + 1) / 2 * K + Q = Bs := by simp [Bs]
  have hevanS' : k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 := by
    simpa [hAs_def, hBs_def] using hevanS
  have hγs_lo' : 2 * (N_idx : ℝ) * (Real.pi / L) ≤ γs := by
    simpa [hAs_def, hBs_def, γs] using hγs_lo
  have hγ_i : ∀ i : Fin 2, wgEvanFreq L k (n₁ i) (n₂ i) = γ₁ := fun i => by
    fin_cases i
    · rfl
    · exact wgEvanFreq_comm L k (K - 1) (N_idx - 1)
  have hevan_f : ∀ i : Fin 2, k ^ 2 ≤ wgTransFreq L (n₁ i) (n₂ i) ^ 2 := fun i => by
    fin_cases i
    · exact hevan1
    · rw [wgTransFreq_comm]; exact hevan1
  have hμs_hi' : wgTransFreq L (As - 1) (Bs - 1) ≤ 4 * (N_idx : ℝ) * (Real.pi / L) := by
    simpa [hAs_def, hBs_def, show (2 : ℝ) * 2 = 4 by norm_num] using hμs_hi
  have hDtN_bd := dfWest_bilinear_evan_bound hL hk hkmin_pos hk_ge hMa hδ_pos hδ_le1 hN1
    ha_cd1.continuous hb_cd1.continuous ha_b hb_b hDtN hγ_i hγ1_hi hevan_f hevanS' hμs_hi'
  set G : R3 → ℝ := fun x => a x - b x
  have hG_cd1 : ContDiff ℝ 1 G := ha_cd1.sub hb_cd1
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b x hx, hb_b x hx])
  have hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ 2 * M_d := fun j x hx => by
    have hsub : dirDerivR b3 j G x = dirDerivR b3 j a x - dirDerivR b3 j b x := by
      unfold dirDerivR; dsimp only [G]
      have hfd := (ha_cd1.differentiable (by norm_num) x).hasFDerivAt.fun_sub
        (hb_cd1.differentiable (by norm_num) x).hasFDerivAt
      rw [hfd.fderiv]; rfl
    rw [hsub]; exact (abs_sub _ _).trans (by linarith only [ha_db j x hx, hb_db j x hx])
  let H₁ : R3 → ℝ := fun x => Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
    ∏ i : Fin 2, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)
  let H₂ : R3 → ℝ := fun x => Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
    ∏ i : Fin 2, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)
  have hH1_c : Continuous H₁ := by
    dsimp only [H₁]
    exact (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hH2_c : Continuous H₂ := by
    dsimp only [H₂]
    exact (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hH1_b : ∀ x : R3, |H₁ x| ≤ 1 := fun x => by
    dsimp only [H₁]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Real.abs_sin_le_one _)
      (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one _))
      (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hH2_b : ∀ x : R3, |H₂ x| ≤ 1 := fun x => by
    dsimp only [H₂]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Real.abs_sin_le_one _)
      (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one _))
      (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hH12_b : ∀ x : R3, |H₁ x * H₂ x| ≤ 1 := fun x => by
    rw [abs_mul]; exact (mul_le_mul (hH1_b x) (hH2_b x) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  set E_lin : ℝ := (L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 *
    Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3)
  set I_exp : ℝ := ∫ x in boxSetND b3 L,
    G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * (H₁ x * H₂ x)
  have hI_exp_bd : |I_exp| ≤ E_lin +
      2 * M_a * L ^ 2 * (L ^ 2 * E_rate + 3 * L / (2 * Real.pi * (N_idx : ℝ))) *
        Real.exp (((n : ℝ) + 2) * L) := by
    have hpt : ∀ x : R3,
        (2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          (G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
            ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x) =
        (2 / L) ^ 3 * (G x * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) *
          (H₁ x * H₂ x)) := fun x => by
      have hid := evan_zeroFiller_integrand_eq (k := k) (m := 2) (N_idx := N_idx) (K := K)
        (P := P) (Q := Q) hL hK1 (by simpa [As] using hAs1) (by simpa [Bs] using hBs1) hN1 x
      have hn1_eq : ∀ i : Fin 2, (if i.1 < (2 + 1) / 2 then N_idx - 1 else K - 1) = n₁ i :=
        fun i => by fin_cases i <;> rfl
      have hn2_eq : ∀ i : Fin 2, (if i.1 < (2 + 1) / 2 then K - 1 else N_idx - 1) = n₂ i :=
        fun i => by fin_cases i <;> rfl
      have hg1_eq : ∀ i : Fin 2, n₁ i + 1 = g₁ i :=
        fun i => by fin_cases i <;> simp [n₁, g₁] <;> omega
      have hg2_eq : ∀ i : Fin 2, n₂ i + 1 = g₂ i :=
        fun i => by fin_cases i <;> simp [n₂, g₂] <;> omega
      dsimp only at hid
      simp_rw [hAs_def, hBs_def, hn1_eq, hn2_eq] at hid
      have hmul := congrArg (fun z => G x * z) hid
      have hpr1 : (∏ i : Fin 2, Real.sin (Real.pi * ((n₁ i + 1 : ℕ) : ℝ) * (x 1 + L / 2) / L)) =
          ∏ i : Fin 2, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L) :=
        Finset.prod_congr rfl fun i _ => by rw [hg1_eq i]
      have hpr2 : (∏ i : Fin 2, Real.sin (Real.pi * ((n₂ i + 1 : ℕ) : ℝ) * (x 2 + L / 2) / L)) =
          ∏ i : Fin 2, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L) :=
        Finset.prod_congr rfl fun i _ => by rw [hg2_eq i]
      rw [hpr1, hpr2] at hmul
      calc (2 : ℝ) ^ 3 * Real.exp (-γs * L) *
            (G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
              ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x)
          = G x * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
              (botFaceHelmEvan L k (As - 1) (Bs - 1) x *
                ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x)) := by ring
        _ = _ := by rw [hmul]; dsimp only [H₁, H₂, γ₁, γs]; ring
    have hI_sinh_le : |∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) *
          (H₁ x * H₂ x)| ≤ E_lin := by
      have hrew : (2 : ℝ) ^ 3 * Real.exp (-γs * L) *
            (∫ x in boxSetND b3 L, G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
              ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x) =
          (2 / L) ^ 3 * ∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
            Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) *
            (H₁ x * H₂ x) := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
      have h1 : (2 / L) ^ 3 * |∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
            Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) *
            (H₁ x * H₂ x)| ≤
          dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 *
            Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3) := by
        have habs := congrArg abs hrew
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 3),
          abs_of_pos (Real.exp_pos _), abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 / L) ^ 3)] at habs
        rw [← habs]; exact hDtN_bd
      have hinv : (L / 2) ^ 3 * (2 / L) ^ 3 = 1 := by field_simp [hL.ne']
      calc _ = (L / 2) ^ 3 * ((2 / L) ^ 3 * _) := by rw [← mul_assoc, hinv, one_mul]
        _ ≤ (L / 2) ^ 3 * (dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 *
            Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = E_lin := by dsimp only [E_lin]; ring
    have hγ1_pos : 0 < γ₁ :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (N_idx : ℝ) * (Real.pi / L)) hγ1_lo
    have hγs_pos : 0 < γs :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * (N_idx : ℝ) * (Real.pi / L)) hγs_lo'
    have hgap' : |2 * γ₁ - γs - (1 + (n : ℝ))| ≤ E_rate := by
      simpa [E_rate, c, P, Q, γ₁, γs, K, D, As, Bs,
        show ((2 : ℕ) : ℝ) = 2 by norm_num,
        show (16 : ℝ) * 2 = 32 by norm_num] using hgap
    have hrep := west_abs_boxIntegral_evan_axial_replace_le
      (r := 1 + (n : ℝ)) (R := 1 + (n : ℝ)) (m := 2)
      (G := G) (H := fun x : R3 => H₁ x * H₂ x)
      hL hγ1_pos hγs_pos (by norm_num : 1 ≤ 2) le_rfl (by positivity)
      (by positivity : 0 ≤ 2 * M_a) hG_cd1.continuous hG_b (hH1_c.mul hH2_c) hH12_b
    rw [show ((2 : ℕ) + 1) = 3 by rfl, show ((2 : ℕ) : ℝ) = 2 by norm_num] at hrep
    have hinv_γ : 1 / (2 * γs) + 2 / (2 * γ₁) ≤ 3 * L / (2 * Real.pi * (N_idx : ℝ)) := by
      have h1 : 1 / (2 * γs) ≤ L / (4 * Real.pi * (N_idx : ℝ)) := by
        have hlo : 2 * (N_idx : ℝ) * (Real.pi / L) ≤ γs := hγs_lo'
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hLmul := mul_le_mul_of_nonneg_right hlo hL.le
        have heq : 2 * (N_idx : ℝ) * (Real.pi / L) * L = 2 * Real.pi * (N_idx : ℝ) := by
          field_simp [hL.ne']
        linarith only [hLmul, heq]
      have h2 : 2 / (2 * γ₁) ≤ L / (Real.pi * (N_idx : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hLmul := mul_le_mul_of_nonneg_right hγ1_lo hL.le
        have heq : (N_idx : ℝ) * (Real.pi / L) * L = Real.pi * (N_idx : ℝ) := by
          field_simp [hL.ne']
        linarith only [hLmul, heq]
      have hsum : L / (4 * Real.pi * (N_idx : ℝ)) + L / (Real.pi * (N_idx : ℝ)) =
          5 * L / (4 * Real.pi * (N_idx : ℝ)) := by field_simp [Real.pi_ne_zero]; ring
      have h5le6 : 5 * L / (4 * Real.pi * (N_idx : ℝ)) ≤ 3 * L / (2 * Real.pi * (N_idx : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : 0 < L * Real.pi * (N_idx : ℝ) := by positivity
        linarith only [hpos]
      linarith only [h1, h2, hsum, h5le6]
    have hrep2 : |(∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) *
          (H₁ x * H₂ x)) - I_exp| ≤
        2 * M_a * L ^ 2 * (L ^ 2 * E_rate + 3 * L / (2 * Real.pi * (N_idx : ℝ))) *
          Real.exp (((n : ℝ) + 2) * L) := by
      have hbr_le : L ^ 2 * |2 * γ₁ - γs - (1 + (n : ℝ))| + 2 / (2 * γ₁) + 1 / (2 * γs) ≤
          L ^ 2 * E_rate + 3 * L / (2 * Real.pi * (N_idx : ℝ)) := by
        have ha : L ^ 2 * |2 * γ₁ - γs - (1 + (n : ℝ))| ≤ L ^ 2 * E_rate :=
          mul_le_mul_of_nonneg_left hgap' (sq_nonneg L)
        linarith only [ha, hinv_γ]
      have hexp_le : Real.exp ((1 + (n : ℝ) + |2 * γ₁ - γs - (1 + (n : ℝ))|) * L) ≤
          Real.exp (((n : ℝ) + 2) * L) :=
        Real.exp_le_exp.mpr (by nlinarith only [hgap', hE_le1, hL])
      have hErate_nn : 0 ≤ E_rate := le_trans (abs_nonneg _) hgap'
      have h2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hbr_le (by positivity : 0 ≤ 2 * M_a * L ^ 2))
        hexp_le (Real.exp_pos _).le (by positivity)
      exact hrep.trans h2
    have htri2 := abs_sub_abs_le_abs_sub I_exp
      (∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
        Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) * (H₁ x * H₂ x))
    rw [abs_sub_comm] at htri2
    linarith only [htri2, hI_sinh_le, hrep2]
  have hex0_b : ∀ x ∈ closedBox3 L, |Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))| ≤
      Real.exp (((n : ℝ) + 2) * L) := fun x hx => by
    rw [abs_of_pos (Real.exp_pos _)]
    have hx0 := dfh_mem_closedBox3_coord hx 0
    exact Real.exp_le_exp.mpr
      (by nlinarith only [hx0.2, hL, show (0 : ℝ) ≤ (n : ℝ) by positivity])
  have hex0_c : Continuous (fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
  have hpeel2 := west_evan_transverse_peel_sin (d := 1) (P := Q)
    (H := fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x)
    hL (by positivity : 0 ≤ 2 * M_a)
    (by positivity : 0 ≤ 2 * M_d) (Real.exp_pos (((n : ℝ) + 2) * L)).le h3N hN1 2 g₂
    (fun i => by fin_cases i <;> simp [g₂, hKN]) hG_cd1 hG_b (hdG_b 2)
    (hex0_c.mul hH1_c)
    (fun y t => by
      dsimp only [H₁]
      have h0 : boxPoint b3 2 t y 0 = boxPoint b3 2 0 y 0 := by
        change boxPoint b3 2 t y ((2 : Fin 3).succAbove 0) =
          boxPoint b3 2 0 y ((2 : Fin 3).succAbove 0)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 2 t y 0,
          boxPoint_inner_succAbove b3 2 0 y 0]
      have h1 : boxPoint b3 2 t y 1 = boxPoint b3 2 0 y 1 := by
        change boxPoint b3 2 t y ((2 : Fin 3).succAbove 1) =
          boxPoint b3 2 0 y ((2 : Fin 3).succAbove 1)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 2 t y 1,
          boxPoint_inner_succAbove b3 2 0 y 1]
      rw [h0, h1])
    (fun x hx => by
      rw [abs_mul]
      exact (mul_le_mul (hex0_b x hx) (hH1_b x) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_one _))
  dsimp only at hpeel2; rw [hBs_sum] at hpeel2
  have hIQ_eq : (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
      H₂ x) = I_exp :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hpeel1 := west_evan_transverse_peel_sin (d := 1) (P := P)
    (H := fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L))
    hL (by positivity : 0 ≤ 2 * M_a)
    (by positivity : 0 ≤ 2 * M_d) (Real.exp_pos (((n : ℝ) + 2) * L)).le h3N hN1 1 g₁
    (fun i => by fin_cases i <;> simp [g₁, hKN]) hG_cd1 hG_b (hdG_b 1)
    (hex0_c.mul (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)))
    (fun y t => by
      have h0 : boxPoint b3 1 t y 0 = boxPoint b3 1 0 y 0 := by
        change boxPoint b3 1 t y ((1 : Fin 3).succAbove 0) =
          boxPoint b3 1 0 y ((1 : Fin 3).succAbove 0)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 1 t y 0,
          boxPoint_inner_succAbove b3 1 0 y 0]
      have h2 : boxPoint b3 1 t y 2 = boxPoint b3 1 0 y 2 := by
        change boxPoint b3 1 t y ((1 : Fin 3).succAbove 1) =
          boxPoint b3 1 0 y ((1 : Fin 3).succAbove 1)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 1 t y 1,
          boxPoint_inner_succAbove b3 1 0 y 1]
      rw [h0, h2])
    (fun x hx => by
      rw [abs_mul]
      exact (mul_le_mul (hex0_b x hx) (Real.abs_sin_le_one _) (abs_nonneg _)
        (Real.exp_pos _).le).trans_eq (mul_one _))
  dsimp only at hpeel1; rw [hAs_sum] at hpeel1
  have hmid_eq : (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) * H₁ x) =
      ∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
        Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  set E_ibp : ℝ := L ^ 3 * Real.exp (((n : ℝ) + 2) * L) * (2 * (2 * M_a) + L * (2 * M_d)) /
    (Real.pi * (N_idx : ℝ))
  have hEibp_nn : 0 ≤ E_ibp := by dsimp only [E_ibp]; positivity
  have hIPQ_bd : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) *
      Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)| ≤
      16 * (|I_exp| + 2 * E_ibp) := by
    have hp1 : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)| ≤
        4 * (|∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          H₁ x) * Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)| + E_ibp) := by
      rw [← hmid_eq]
      rw [show (2 : ℝ) ^ (2 * 1) = 4 by norm_num] at hpeel1
      exact hpeel1
    have hp2 : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
        Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)| ≤ 4 * (|I_exp| + E_ibp) := by
      rw [← hIQ_eq]
      rw [show (2 : ℝ) ^ (2 * 1) = 4 by norm_num] at hpeel2
      exact hpeel2
    linarith only [hp1, hp2, hEibp_nn]
  have hgoal_eq : (∫ x in boxSetND b3 L, G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)) =
      (2 / L) * (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)) := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold dirSine1D; dsimp only [P, Q]; push_cast
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    calc G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((p : ℝ) + 1) * (x 1 + L / 2) / L)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((q : ℝ) + 1) * (x 2 + L / 2) / L))
        = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            Real.sin (Real.pi * ((q : ℝ) + 1) * (x 2 + L / 2) / L)) *
            Real.sin (Real.pi * ((p : ℝ) + 1) * (x 1 + L / 2) / L)) := by ring
      _ = _ := by rw [hsq]
  rw [show (∫ x in boxSetND b3 L, (a x - b x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)) =
      (∫ x in boxSetND b3 L, G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)) from rfl,
    hgoal_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / L)]
  have htot : |I_exp| + 2 * E_ibp ≤ E_lin +
      (2 * M_a * L ^ 2 * (L ^ 2 * E_rate + 3 * L / (2 * Real.pi * (N_idx : ℝ))) +
        2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
      Real.exp (((n : ℝ) + 2) * L) := by
    have hE_eq : 2 * E_ibp = (2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
        Real.exp (((n : ℝ) + 2) * L) := by dsimp only [E_ibp]; ring
    linarith only [hI_exp_bd, hE_eq]
  exact (mul_le_mul_of_nonneg_left
    (hIPQ_bd.trans (mul_le_mul_of_nonneg_left htot (by positivity)))
    (by positivity : (0 : ℝ) ≤ 2 / L)).trans_eq (by dsimp only [E_lin]; ring)


private lemma west_exp_three_lt_27 : Real.exp 3 < 27 := by
  have he : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he3]
  have h1 : Real.exp 1 ^ 3 < (2.8 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  linarith [h1, show (2.8 : ℝ) ^ 3 = 21.952 by norm_num]

private lemma west_log_log_gt_one {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) :
    3 < Real.log (1 / δ) ∧ 1 < Real.log (Real.log (1 / δ)) := by
  have h1 : (27 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ_pos]; linarith
  have h2 : Real.exp 3 < 1 / δ := lt_of_lt_of_le west_exp_three_lt_27 h1
  have hS : 3 < Real.log (1 / δ) := by
    have := Real.log_lt_log (Real.exp_pos 3) h2
    rwa [Real.log_exp] at this
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hT : 1 < Real.log (Real.log (1 / δ)) := by
    have := Real.log_lt_log (Real.exp_pos 1) (lt_trans he1 hS)
    rwa [Real.log_exp] at this
  exact ⟨hS, hT⟩

private lemma west_bernstein_base_gt_three {L : ℝ} (hL : 0 < L) :
    3 < (3 * Real.exp L + 1) / (Real.exp L - 1) ∧
    1 < Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1)) := by
  have heL : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hden : 0 < Real.exp L - 1 := by linarith
  have hB3 : 3 < (3 * Real.exp L + 1) / (Real.exp L - 1) := by
    rw [lt_div_iff₀ hden]; linarith
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : 1 < Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1)) := by
    have := Real.log_lt_log (Real.exp_pos 1) (lt_trans he1 hB3)
    rwa [Real.log_exp] at this
  exact ⟨hB3, hlog⟩


private noncomputable def dfWestEvanB (L : ℝ) : ℝ :=
  (3 * Real.exp L + 1) / (Real.exp L - 1)

private noncomputable def dfWestEvanC0 : ℝ :=
  4 * Real.pi + 1

private noncomputable def dfWestEvanDN : ℝ :=
  6 * dfWestEvanC0

private noncomputable def dfWestEvanCc (L : ℝ) : ℝ :=
  8 * (L / Real.pi) + 12

private noncomputable def dfWestEvanCE (L : ℝ) : ℝ :=
  (Real.pi / L) *
    (32 * (dfWestEvanCc L + 1) ^ 3 + 16 * 9 + 2 * (L / Real.pi) ^ 2)

private noncomputable def dfWestEvanT0 (L : ℝ) : ℝ :=
  max 100 (max (8 * Real.log (dfWestEvanB L)) (max (4 * dfWestEvanCc L)
    (max (4 * (L / Real.pi)) (max (2 * dfWestEvanDN)
      (max (1000 * Real.sqrt (2 * dfWestEvanDN) * dfWestEvanCE L)
        (1000 * Real.sqrt (2 * dfWestEvanDN)))))))

private lemma dfWestEvan_pos_props {L : ℝ} (hL : 0 < L) :
    3 < dfWestEvanB L ∧ 1 < Real.log (dfWestEvanB L) ∧ 1 < dfWestEvanC0 ∧ 1 < dfWestEvanDN ∧
      0 < dfWestEvanCc L ∧ 0 < dfWestEvanCE L ∧ 1 < dfWestEvanT0 L := by
  have ⟨hB3, hlogB1⟩ := west_bernstein_base_gt_three hL
  change 3 < dfWestEvanB L at hB3
  change 1 < Real.log (dfWestEvanB L) at hlogB1
  have hC0 : 1 < dfWestEvanC0 := by unfold dfWestEvanC0; linarith only [Real.pi_pos]
  have hDN : 1 < dfWestEvanDN := by unfold dfWestEvanDN; linarith only [hC0]
  have hCc : 0 < dfWestEvanCc L := by unfold dfWestEvanCc; positivity
  have hCE : 0 < dfWestEvanCE L := by unfold dfWestEvanCE; positivity
  have hT0 : 1 < dfWestEvanT0 L := by
    unfold dfWestEvanT0; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact ⟨hB3, hlogB1, hC0, hDN, hCc, hCE, hT0⟩

private lemma west_evan_param_bounds_core {L δ : ℝ}
    (hL : 0 < L) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27)
    (hT0 : dfWestEvanT0 L ≤ Real.log (Real.log (1 / δ))) :
    let B : ℝ := dfWestEvanB L
    let D_N : ℝ := dfWestEvanDN
    let C_c : ℝ := dfWestEvanCc L
    let C_E : ℝ := dfWestEvanCE L
    let S : ℝ := Real.log (1 / δ)
    let T : ℝ := Real.log S
    let u : ℝ := T ^ ((1 : ℝ) / 5)
    let N_idx : ℕ := Nat.floor (S / D_N)
    let K : ℕ := Nat.floor (T / (4 * Real.log B))
    let M_cut : ℕ := Nat.floor u
    (16 ≤ N_idx ∧ 2 ≤ K ∧ 2 ≤ M_cut) ∧
    (u ^ 5 = T ∧ 2 ≤ u ∧ u / 2 ≤ (M_cut : ℝ) ∧ (M_cut : ℝ) ≤ u ∧ (M_cut : ℝ) ≤ T ∧
      Real.sqrt ((M_cut : ℝ) ^ 3) ≤ u ^ 2) ∧
    (T / (8 * Real.log B) ≤ (K : ℝ) ∧ (K : ℝ) ≤ T / (4 * Real.log B) ∧ (K : ℝ) ≤ T ∧
      B ^ K ≤ Real.exp (T / 4)) ∧
    (100 ≤ T ∧ S / (2 * D_N) ≤ (N_idx : ℝ) ∧ (N_idx : ℝ) ≤ S / D_N ∧
      Real.exp (T / 2) / Real.sqrt (2 * D_N) ≤ Real.sqrt (N_idx : ℝ) ∧
      (4 * C_c) * T ≤ Real.sqrt (N_idx : ℝ) ∧
      8 * T ≤ Real.sqrt (N_idx : ℝ) ∧
      4 * (L / Real.pi) * T ≤ Real.sqrt (N_idx : ℝ) ∧
      C_E * T ^ 3 / Real.sqrt (N_idx : ℝ) ≤ 1) := by
  intro B D_N C_c C_E S T u N_idx K M_cut
  have ⟨hS3, _⟩ := west_log_log_gt_one hδ_pos hδ_le
  have ⟨hB3, hlogB1, _, hDN_gt1, _, hCE_pos, _⟩ := dfWestEvan_pos_props hL
  have hB_pos : 0 < B := by linarith only [hB3]
  have hlogB_pos : 0 < Real.log B := by linarith only [hlogB1]
  have hDN_pos : 0 < D_N := by linarith only [hDN_gt1]
  have hT_100 : 100 ≤ T := by
    have : dfWestEvanT0 L ≤ T := hT0
    unfold dfWestEvanT0 at this; exact le_trans (le_max_left _ _) this
  have hT_pos : 0 < T := by linarith only [hT_100]
  have hS_pos : 0 < S := by linarith only [hS3]
  have hT_8logB : 8 * Real.log B ≤ T := by
    have : dfWestEvanT0 L ≤ T := hT0
    unfold dfWestEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) this
  have hT_4Cc : 4 * C_c ≤ T := by
    have : dfWestEvanT0 L ≤ T := hT0
    unfold dfWestEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      this
  have hT_4Lp : 4 * (L / Real.pi) ≤ T := by
    have : dfWestEvanT0 L ≤ T := hT0
    unfold dfWestEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) this
  have hT_2DN : 2 * D_N ≤ T := by
    have : dfWestEvanT0 L ≤ T := hT0
    unfold dfWestEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) this
  have hT_CE : 1000 * Real.sqrt (2 * D_N) * C_E ≤ T := by
    have : dfWestEvanT0 L ≤ T := hT0
    unfold dfWestEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) this
  have hT_sqDN : 1000 * Real.sqrt (2 * D_N) ≤ T := by
    have : dfWestEvanT0 L ≤ T := hT0
    unfold dfWestEvanT0 at this
    exact le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) this
  have hexpT : Real.exp T = S := Real.exp_log hS_pos
  have hexp_half : Real.exp (T / 2) ^ 2 = S := by
    rw [← Real.exp_nat_mul]; push_cast; rw [show (2 : ℝ) * (T / 2) = T by ring, hexpT]
  have hexpT2_ge_T4 : T ^ 4 / 384 ≤ Real.exp (T / 2) := by
    have hp := Real.pow_div_factorial_le_exp (T / 2) (by linarith only [hT_pos]) 4
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [hf4] at hp; linarith only [hp, show (T / 2) ^ 4 / 24 = T ^ 4 / 384 by ring]
  have hS_ge_T3 : T ^ 3 / 6 ≤ S := by
    have hp := Real.pow_div_factorial_le_exp T hT_pos.le 3
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hexpT, hf3] at hp; exact hp
  have hS_div_DN_ge32 : 32 ≤ S / D_N := by
    rw [le_div_iff₀ hDN_pos]
    have h1 : 32 * D_N ≤ 16 * T := by linarith only [hT_2DN]
    have hT2 : 10000 ≤ T ^ 2 := by nlinarith only [hT_100]
    have h2 : 16 * T ≤ T ^ 3 / 6 := by nlinarith only [hT2, hT_100]
    linarith only [h1, h2, hS_ge_T3]
  have hN_ge_half : S / (2 * D_N) ≤ (N_idx : ℝ) := by
    have hlt : S / D_N < (N_idx : ℝ) + 1 := Nat.lt_floor_add_one (S / D_N)
    have h1 : S / (2 * D_N) = (S / D_N) / 2 := by ring
    linarith only [hlt, h1, hS_div_DN_ge32]
  have hN_le : (N_idx : ℝ) ≤ S / D_N := Nat.floor_le (by positivity)
  have hN16 : 16 ≤ N_idx := by
    have h1 : S / (2 * D_N) = (S / D_N) / 2 := by ring
    have h16 : (16 : ℝ) ≤ (N_idx : ℝ) := by linarith only [hN_ge_half, h1, hS_div_DN_ge32]
    exact_mod_cast h16
  have hsqN_ge : Real.exp (T / 2) / Real.sqrt (2 * D_N) ≤ Real.sqrt (N_idx : ℝ) := by
    have hsq := Real.sqrt_le_sqrt hN_ge_half
    rw [Real.sqrt_div hS_pos.le, ← hexp_half, Real.sqrt_sq (Real.exp_pos _).le] at hsq
    exact hsq
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hT_pos _
  have hu5 : u ^ 5 = T := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
  have hu_ge2 : 2 ≤ u := by
    by_contra hlt; push Not at hlt
    have h5 : u ^ 5 < 2 ^ 5 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
    rw [hu5] at h5; linarith only [h5, hT_100]
  have hu_le_T : u ≤ T := by
    have h1 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith only [hu_ge2])
    have h2 : u ≤ u ^ 5 := by nlinarith only [h1, hu_pos]
    rwa [hu5] at h2
  have hM_le_u : (M_cut : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hM_ge_half : u / 2 ≤ (M_cut : ℝ) := by
    have hlt : u < (M_cut : ℝ) + 1 := Nat.lt_floor_add_one u
    linarith only [hlt, hu_ge2]
  have hM_ge2 : 2 ≤ M_cut := Nat.le_floor hu_ge2
  have hM_sq3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ u ^ 2 := by
    have h1 : (M_cut : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_u 3
    have h2 : u ^ 3 ≤ (u ^ 2) ^ 2 := by
      have : (1 : ℝ) ≤ u := by linarith only [hu_ge2]
      calc u ^ 3 = u ^ 3 * 1 := (mul_one _).symm
        _ ≤ u ^ 3 * u := mul_le_mul_of_nonneg_left this (by positivity)
        _ = (u ^ 2) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq (sq_nonneg u))
  have hK_le : (K : ℝ) ≤ T / (4 * Real.log B) := Nat.floor_le (by positivity)
  have hK_ge_half : T / (8 * Real.log B) ≤ (K : ℝ) := by
    have hlt : T / (4 * Real.log B) < (K : ℝ) + 1 := Nat.lt_floor_add_one (T / (4 * Real.log B))
    have hge1 : 1 ≤ T / (8 * Real.log B) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT_8logB]
    have heq : T / (4 * Real.log B) = 2 * (T / (8 * Real.log B)) := by ring
    linarith only [hlt, hge1, heq]
  have hK_ge2 : 2 ≤ K := by
    have h2 : (2 : ℝ) ≤ T / (4 * Real.log B) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT_8logB]
    exact Nat.le_floor h2
  have hK_le_T : (K : ℝ) ≤ T := by
    have h1 : T / (4 * Real.log B) ≤ T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hlogB1, hT_100]
    exact hK_le.trans h1
  have hBK_le : B ^ K ≤ Real.exp (T / 4) := by
    have h1 : B ^ K = Real.exp ((K : ℝ) * Real.log B) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos]; ring_nf
    rw [h1]; apply Real.exp_le_exp.mpr
    calc (K : ℝ) * Real.log B ≤ (T / (4 * Real.log B)) * Real.log B :=
          mul_le_mul_of_nonneg_right hK_le hlogB_pos.le
      _ = T / 4 := by field_simp [hlogB_pos.ne']
  have hsq2DN_pos : 0 < Real.sqrt (2 * D_N) := Real.sqrt_pos.mpr (by positivity)
  have hT3_div_sqDN : T ^ 3 ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : 384 * Real.sqrt (2 * D_N) ≤ T := by linarith only [hT_sqDN, hsq2DN_pos]
    have h2 : T ^ 3 * Real.sqrt (2 * D_N) ≤ T ^ 4 / 384 := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T ^ 3)
      linarith only [hm, show T ^ 3 * T = T ^ 4 by ring]
    have h3 : T ^ 3 ≤ Real.exp (T / 2) / Real.sqrt (2 * D_N) := by
      rw [le_div_iff₀ hsq2DN_pos]; linarith only [h2, hexpT2_ge_T4]
    exact h3.trans hsqN_ge
  have hT23 : T ^ 2 ≤ T ^ 3 := by nlinarith only [hT_100, sq_nonneg T]
  have h4CcT : 4 * C_c * T ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : 4 * C_c * T ≤ T ^ 2 :=
      (mul_le_mul_of_nonneg_right hT_4Cc hT_pos.le).trans_eq (by ring)
    exact (h1.trans hT23).trans hT3_div_sqDN
  have h8T : 8 * T ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : 8 * T ≤ T ^ 2 := by nlinarith only [hT_100]
    exact (h1.trans hT23).trans hT3_div_sqDN
  have h4LpT : 4 * (L / Real.pi) * T ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : 4 * (L / Real.pi) * T ≤ T ^ 2 :=
      (mul_le_mul_of_nonneg_right hT_4Lp hT_pos.le).trans_eq (by ring)
    exact (h1.trans hT23).trans hT3_div_sqDN
  have hCE_le1 : C_E * T ^ 3 / Real.sqrt (N_idx : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N_idx)))]
    have h1 : 384 * Real.sqrt (2 * D_N) * C_E ≤ T := by
      have hnn : 0 ≤ Real.sqrt (2 * D_N) * C_E := mul_nonneg hsq2DN_pos.le hCE_pos.le
      linarith only [hT_CE, hnn]
    have h2 : C_E * T ^ 3 * Real.sqrt (2 * D_N) ≤ T ^ 4 / 384 := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T ^ 3)
      linarith only [hm,
        show T ^ 3 * (384 * Real.sqrt (2 * D_N) * C_E) =
          384 * (C_E * T ^ 3 * Real.sqrt (2 * D_N)) by ring,
        show T ^ 3 * T = T ^ 4 by ring]
    have h3 : C_E * T ^ 3 ≤ Real.exp (T / 2) / Real.sqrt (2 * D_N) := by
      rw [le_div_iff₀ hsq2DN_pos]; linarith only [h2, hexpT2_ge_T4]
    exact h3.trans hsqN_ge
  exact ⟨⟨hN16, hK_ge2, hM_ge2⟩,
    ⟨hu5, hu_ge2, hM_ge_half, hM_le_u, hM_le_u.trans hu_le_T, hM_sq3⟩,
    ⟨hK_ge_half, hK_le, hK_le_T, hBK_le⟩,
    ⟨hT_100, hN_ge_half, hN_le, hsqN_ge, h4CcT, h8T, h4LpT, hCE_le1⟩⟩

private lemma west_evan_param_bounds_decay
    {k δ B C₀ D_N S T u : ℝ} {N_idx K M_cut : ℕ}
    (hk_nn : 0 ≤ k) (hδ_pos : 0 < δ) (hB_pos : 0 < B)
    (hS_eq : S = Real.log (1 / δ)) (hT_eq : T = Real.log S)
    (hS3 : 3 < S) (hT100 : 100 ≤ T) (hkT : k ≤ T)
    (hC0_pos : 0 < C₀) (hDN_eq : D_N = 6 * C₀) (hDN_pos : 0 < D_N)
    (hN16 : 16 ≤ N_idx) (hN_ge : S / (2 * D_N) ≤ (N_idx : ℝ)) (hN_le : (N_idx : ℝ) ≤ S / D_N)
    (hsqN_ge : Real.exp (T / 2) / Real.sqrt (2 * D_N) ≤ Real.sqrt (N_idx : ℝ))
    (hBK_le : B ^ K ≤ Real.exp (T / 4)) (hu5 : u ^ 5 = T) (hu_ge2 : 2 ≤ u)
    (hM_sq3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ u ^ 2) :
    (Real.exp (C₀ * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3) ≤ Real.exp (-S / 6)) ∧
    (B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ)) ≤
      4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T) ∧
    (B ^ K * (1 / (N_idx : ℝ)) ≤ 2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T) ∧
    (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 * Real.exp (-S / 6) ≤
      2 ^ 8 * 6 ^ 11 * (Nat.factorial 11 : ℝ) / T) := by
  have hS_pos : 0 < S := by linarith only [hS3]
  have hT_pos : 0 < T := by linarith only [hT100]
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by exact_mod_cast (by omega : 0 < N_idx)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsq2DN_pos : 0 < Real.sqrt (2 * D_N) := Real.sqrt_pos.mpr (by positivity)
  have hexpT : Real.exp T = S := by rw [hT_eq, Real.exp_log hS_pos]
  have hT_le_S : T ≤ S := by have := Real.add_one_le_exp T; linarith only [this, hexpT]
  have hdtn_exp : Real.exp (C₀ * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3) ≤ Real.exp (-S / 6) := by
    have hδ_eq : δ = Real.exp (-S) := by
      rw [hS_eq, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    have hδ_pow : δ ^ ((1 : ℝ) / 3) = Real.exp (-S / 3) := by
      rw [hδ_eq, ← Real.exp_mul]; congr 1; ring
    rw [hδ_pow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hCN : C₀ * (N_idx : ℝ) ≤ S / 6 := by
      calc C₀ * (N_idx : ℝ) ≤ C₀ * (S / D_N) := mul_le_mul_of_nonneg_left hN_le hC0_pos.le
        _ = S / 6 := by rw [hDN_eq]; field_simp [hC0_pos.ne']
    linarith only [hCN]
  have hmod1 : B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ)) ≤
      4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T := by
    have hinvN : 1 / Real.sqrt (N_idx : ℝ) ≤ Real.sqrt (2 * D_N) / Real.exp (T / 2) := by
      rw [div_le_div_iff₀ hsqN_pos (Real.exp_pos _)]
      have hmul := (div_le_iff₀ hsq2DN_pos).mp hsqN_ge; linarith only [hmul]
    have hexp_q : Real.exp (T / 4) / Real.exp (T / 2) = (Real.exp (T / 4))⁻¹ := by
      rw [← Real.exp_sub, show T / 4 - T / 2 = -(T / 4) by ring, Real.exp_neg]
    have hp4 := Real.pow_div_factorial_le_exp (T / 4) (by linarith only [hT_pos]) 4
    have hT4_inv : T ^ 4 * (Real.exp (T / 4))⁻¹ ≤ 4 ^ 4 * (Nat.factorial 4 : ℝ) := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have hf4_ne : (Nat.factorial 4 : ℝ) ≠ 0 := by positivity
      calc T ^ 4 = 4 ^ 4 * (Nat.factorial 4 : ℝ) * ((T / 4) ^ 4 / (Nat.factorial 4 : ℝ)) := by
            field_simp [hf4_ne]
        _ ≤ 4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.exp (T / 4) :=
            mul_le_mul_of_nonneg_left hp4 (by positivity)
    calc B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ))
        = B ^ K * T ^ 3 * (1 / Real.sqrt (N_idx : ℝ)) := by ring
      _ ≤ Real.exp (T / 4) * T ^ 3 * (Real.sqrt (2 * D_N) / Real.exp (T / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hBK_le (by positivity)) hinvN
            (by positivity) (by positivity)
      _ = Real.sqrt (2 * D_N) * (T ^ 3 * (Real.exp (T / 4) / Real.exp (T / 2))) := by ring
      _ = Real.sqrt (2 * D_N) * (T ^ 4 * (Real.exp (T / 4))⁻¹) / T := by
          rw [hexp_q]; field_simp [hT_pos.ne']
      _ ≤ Real.sqrt (2 * D_N) * (4 ^ 4 * (Nat.factorial 4 : ℝ)) / T :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT4_inv hsq2DN_pos.le) hT_pos.le
      _ = 4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T := by ring
  have hmod2 : B ^ K * (1 / (N_idx : ℝ)) ≤ 2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T := by
    have hinvN : 1 / (N_idx : ℝ) ≤ 2 * D_N / S := by
      rw [div_le_div_iff₀ hN_pos hS_pos]
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * D_N)).mp hN_ge
      linarith only [hmul, show (N_idx : ℝ) * (2 * D_N) = 2 * D_N * (N_idx : ℝ) by ring]
    have hexp_q : Real.exp (T / 4) / S ≤ (Real.exp (T / 4))⁻¹ := by
      rw [← hexpT, ← Real.exp_sub, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr; linarith only [hT_pos]
    have hp2 := Real.pow_div_factorial_le_exp (T / 4) (by linarith only [hT_pos]) 2
    have hT2_inv : T * (Real.exp (T / 4))⁻¹ ≤ 4 ^ 2 * (Nat.factorial 2 : ℝ) := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have h1 : T ≤ T ^ 2 := by nlinarith only [hT100]
      have hf2_ne : (Nat.factorial 2 : ℝ) ≠ 0 := by positivity
      calc T ≤ T ^ 2 := h1
        _ = 4 ^ 2 * (Nat.factorial 2 : ℝ) * ((T / 4) ^ 2 / (Nat.factorial 2 : ℝ)) := by
            field_simp [hf2_ne]
        _ ≤ 4 ^ 2 * (Nat.factorial 2 : ℝ) * Real.exp (T / 4) :=
            mul_le_mul_of_nonneg_left hp2 (by positivity)
    calc B ^ K * (1 / (N_idx : ℝ))
        ≤ Real.exp (T / 4) * (2 * D_N / S) :=
          mul_le_mul hBK_le hinvN (by positivity) (Real.exp_pos _).le
      _ = 2 * D_N * (Real.exp (T / 4) / S) := by ring
      _ ≤ 2 * D_N * (Real.exp (T / 4))⁻¹ := mul_le_mul_of_nonneg_left hexp_q (by positivity)
      _ = 2 * D_N * (T * (Real.exp (T / 4))⁻¹) / T := by field_simp [hT_pos.ne']
      _ ≤ 2 * D_N * (4 ^ 2 * (Nat.factorial 2 : ℝ)) / T :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT2_inv (by positivity)) hT_pos.le
      _ = 2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T := by ring
  have hnoise : Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 * Real.exp (-S / 6) ≤
      2 ^ 8 * 6 ^ 11 * (Nat.factorial 11 : ℝ) / T := by
    have hM_le_S : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ S := by
      have hu2_le_T : u ^ 2 ≤ T := by
        have h1 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ (by linarith only [hu_ge2])
        have h2 : u ^ 2 ≤ u ^ 5 := by nlinarith only [h1, sq_nonneg u]
        rwa [hu5] at h2
      exact hM_sq3.trans (hu2_le_T.trans hT_le_S)
    have hBK_le_S : B ^ K ≤ S :=
      hBK_le.trans ((Real.exp_le_exp.mpr (by linarith only [hT_pos])).trans_eq hexpT)
    have h1k_le : (1 + k) ^ 8 ≤ (2 * S) ^ 8 :=
      pow_le_pow_left₀ (by linarith only [hk_nn]) (by linarith only [hkT, hT_le_S, hS3]) 8
    have hpre : Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 ≤ 2 ^ 8 * S ^ 10 := by
      calc Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8
          ≤ S * S * (2 * S) ^ 8 :=
            mul_le_mul (mul_le_mul hM_le_S hBK_le_S (by positivity) hS_pos.le) h1k_le
              (by positivity) (by positivity)
        _ = 2 ^ 8 * S ^ 10 := by rw [mul_pow]; ring
    have hp := Real.pow_div_factorial_le_exp (S / 6) (by positivity) 11
    have hS_exp : S ^ 11 * Real.exp (-S / 6) ≤ 6 ^ 11 * (Nat.factorial 11 : ℝ) := by
      rw [show -S / 6 = -(S / 6) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      have hfac_ne : (Nat.factorial 11 : ℝ) ≠ 0 := by positivity
      calc S ^ 11 = 6 ^ 11 * (Nat.factorial 11 : ℝ) * ((S / 6) ^ 11 / (Nat.factorial 11 : ℝ)) := by
            field_simp [hfac_ne]
        _ ≤ 6 ^ 11 * (Nat.factorial 11 : ℝ) * Real.exp (S / 6) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
    have hS10 : S ^ 10 * Real.exp (-S / 6) ≤ 6 ^ 11 * (Nat.factorial 11 : ℝ) / T := by
      have h1 : S ^ 10 * Real.exp (-S / 6) = (S ^ 11 * Real.exp (-S / 6)) / S := by
        have : S ^ 11 = S ^ 10 * S := by ring
        rw [this]; field_simp [hS_pos.ne']
      rw [h1]
      exact (div_le_div_of_nonneg_right hS_exp hS_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hT_pos hT_le_S)
    calc Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 * Real.exp (-S / 6)
        ≤ (2 ^ 8 * S ^ 10) * Real.exp (-S / 6) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ = 2 ^ 8 * (S ^ 10 * Real.exp (-S / 6)) := by ring
      _ ≤ 2 ^ 8 * (6 ^ 11 * (Nat.factorial 11 : ℝ) / T) :=
          mul_le_mul_of_nonneg_left hS10 (by positivity)
      _ = _ := by ring
  exact ⟨hdtn_exp, hmod1, hmod2, hnoise⟩

private lemma west_evan_core_mode_bounds {L k T : ℝ} {P Q n N_idx : ℕ}
    (hL : 0 < L) (hk_nn : 0 ≤ k) (hN16 : 16 ≤ N_idx)
    (hT1 : 1 < T) (hkT : k ≤ T)
    (hP : (P : ℝ) ≤ T) (hQ : (Q : ℝ) ≤ T) (hn : (n : ℝ) ≤ T)
    (h4CcT : 4 * dfWestEvanCc L * T ≤ Real.sqrt (N_idx : ℝ))
    (h8T : 8 * T ≤ Real.sqrt (N_idx : ℝ))
    (h4LpT : 4 * (L / Real.pi) * T ≤ Real.sqrt (N_idx : ℝ)) :
    evanRateC L 2 P Q n ≤ Real.sqrt (N_idx : ℝ) / 4 ∧
    (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4 ∧
    k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4 ∧
    (Real.pi / L * (32 * (evanRateC L 2 P Q n + 1) ^ 3 +
        16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      Real.pi / L * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
      dfWestEvanCE L * T ^ 3 / Real.sqrt (N_idx : ℝ)) := by
  have hc_le_CcT : evanRateC L 2 P Q n ≤ dfWestEvanCc L * T := by
    refine (evanRateC_le hL (by norm_num : 2 ≤ 2)).trans ?_
    unfold dfWestEvanCc
    have h2 : (L / Real.pi) * (1 + (n : ℝ)) ≤ 2 * (L / Real.pi) * T := by
      have h1 : 1 + (n : ℝ) ≤ 2 * T := by linarith only [hn, hT1]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L / Real.pi)
      linarith only [hm]
    linarith only [h2, hP, hQ, hT1]
  have hc_le_sq : evanRateC L 2 P Q n ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    linarith only [hc_le_CcT, h4CcT]
  have hPQ_le_sq : (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    linarith only [hP, hQ, h8T]
  have hRk_le_T : k * L / Real.pi ≤ (L / Real.pi) * T := by
    have hm := mul_le_mul_of_nonneg_left hkT (by positivity : 0 ≤ L / Real.pi)
    linarith only [hm, show (L / Real.pi) * k = k * L / Real.pi by ring]
  have hRk_le_sq : k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    linarith only [hRk_le_T, h4LpT]
  have hE_le_CE : Real.pi / L * (32 * (evanRateC L 2 P Q n + 1) ^ 3 +
        16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      Real.pi / L * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
      dfWestEvanCE L * T ^ 3 / Real.sqrt (N_idx : ℝ) := by
    have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by exact_mod_cast (by omega : 0 < N_idx)
    have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hc1_3 : (evanRateC L 2 P Q n + 1) ^ 3 ≤ (dfWestEvanCc L + 1) ^ 3 * T ^ 3 := by
      have h1 : evanRateC L 2 P Q n + 1 ≤ (dfWestEvanCc L + 1) * T := by
        linarith only [hc_le_CcT, hT1]
      have hnn : 0 ≤ evanRateC L 2 P Q n + 1 := by
        have := evanRateC_nonneg L 2 P Q n; linarith only [this]
      calc (evanRateC L 2 P Q n + 1) ^ 3
          ≤ ((dfWestEvanCc L + 1) * T) ^ 3 := pow_le_pow_left₀ hnn h1 3
        _ = (dfWestEvanCc L + 1) ^ 3 * T ^ 3 := mul_pow _ _ _
    have hPQ1_2 : ((P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤ 9 * T ^ 3 := by
      have h1 : (P : ℝ) + (Q : ℝ) + 1 ≤ 3 * T := by linarith only [hP, hQ, hT1]
      have h2 : ((P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤ (3 * T) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith only [h2, hT1, sq_nonneg T]
    have hRk2_div : (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
        (L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ) := by
      have h1 : (k * L / Real.pi) ^ 2 ≤ (L / Real.pi) ^ 2 * T ^ 2 := by
        calc (k * L / Real.pi) ^ 2 ≤ ((L / Real.pi) * T) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hRk_le_T 2
          _ = (L / Real.pi) ^ 2 * T ^ 2 := mul_pow _ _ _
      have hsq_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
        have h16 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_idx)
        calc Real.sqrt (N_idx : ℝ) ≤ Real.sqrt ((N_idx : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith only [h16])
          _ = (N_idx : ℝ) := Real.sqrt_sq hN_pos.le
      have hT23 : T ^ 2 ≤ T ^ 3 := by nlinarith only [hT1, sq_nonneg T]
      calc (k * L / Real.pi) ^ 2 / (N_idx : ℝ)
          ≤ ((L / Real.pi) ^ 2 * T ^ 3) / (N_idx : ℝ) :=
            div_le_div_of_nonneg_right
              (h1.trans (mul_le_mul_of_nonneg_left hT23 (by positivity))) hN_pos.le
        _ ≤ ((L / Real.pi) ^ 2 * T ^ 3) / Real.sqrt (N_idx : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hsqN_pos hsq_le_N
    have htermA : Real.pi / L * (32 * (evanRateC L 2 P Q n + 1) ^ 3 +
          16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) ≤
        Real.pi / L * (32 * (dfWestEvanCc L + 1) ^ 3 + 16 * 9) * T ^ 3 /
          Real.sqrt (N_idx : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
      have hcomb : 32 * (evanRateC L 2 P Q n + 1) ^ 3 + 16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
          (32 * (dfWestEvanCc L + 1) ^ 3 + 16 * 9) * T ^ 3 := by
        linarith only [hc1_3, hPQ1_2]
      exact (mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ Real.pi / L)).trans_eq
        (by ring)
    have htermB : Real.pi / L * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
        Real.pi / L * 2 * (L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hRk2_div (by positivity : 0 ≤ Real.pi / L * 2)
      linarith only [hm,
        show Real.pi / L * 2 * ((k * L / Real.pi) ^ 2 / (N_idx : ℝ)) =
          Real.pi / L * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) by ring,
        show Real.pi / L * 2 * ((L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ)) =
          Real.pi / L * 2 * (L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ) by ring]
    calc _ ≤ Real.pi / L * (32 * (dfWestEvanCc L + 1) ^ 3 + 16 * 9) * T ^ 3 /
          Real.sqrt (N_idx : ℝ) +
          Real.pi / L * 2 * (L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ) :=
        add_le_add htermA htermB
      _ = dfWestEvanCE L * T ^ 3 / Real.sqrt (N_idx : ℝ) := by unfold dfWestEvanCE; ring
  exact ⟨hc_le_sq, hPQ_le_sq, hRk_le_sq, hE_le_CE⟩

private noncomputable def dfWestEvanCoreConst (L M_a M_d k_min : ℝ) : ℝ :=
  let B : ℝ := dfWestEvanB L
  let D_N : ℝ := dfWestEvanDN
  let C_E : ℝ := dfWestEvanCE L
  let K_bern : ℝ := 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
    Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log B
  let K_pref : ℝ := Real.exp (2 * L) * Real.sqrt (2 / L) * (2 / L) * 16
  let K_noise : ℝ := K_pref * (L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min *
    (2 ^ 8 * 6 ^ 11 * (Nat.factorial 11 : ℝ))
  let K_mod1 : ℝ := K_pref * (2 * M_a * L ^ 4 * C_E) *
    (4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N))
  let K_mod2 : ℝ := K_pref *
    (2 * M_a * L ^ 2 * (3 * L / (2 * Real.pi)) +
      2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
    (2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ))
  let K_tail : ℝ := (2 * L / Real.pi) * (2 * M_a) * Real.sqrt (L ^ 3)
  K_bern + K_noise + K_mod1 + K_mod2 + K_tail + 1

private lemma dfWestEvanCoreConst_pos {L M_a M_d k_min : ℝ}
    (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hkmin : 0 < k_min) :
    0 < dfWestEvanCoreConst L M_a M_d k_min := by
  have ⟨_, hlogB1, _, hDN_gt1, _, hCE_pos, _⟩ := dfWestEvan_pos_props hL
  have hlin := dfWestEvanLinConst_nonneg hL hMa hkmin
  have hexp1 : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
  have hlogB_nn : 0 ≤ Real.log (dfWestEvanB L) := by linarith only [hlogB1]
  have hDN_nn : 0 ≤ dfWestEvanDN := by linarith only [hDN_gt1]
  have hCE_nn : 0 ≤ dfWestEvanCE L := hCE_pos.le
  unfold dfWestEvanCoreConst
  positivity

private lemma west_evan_core_final_combine
    {L M_a M_d k_min k B D_N C_E S T u : ℝ} {N_idx K M_cut : ℕ}
    (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hkmin : 0 < k_min)
    (hB3 : 3 < B) (hlogB1 : 1 < Real.log B) (hT1 : 1 < T)
    (hK_ge : T / (8 * Real.log B) ≤ (K : ℝ)) (hK_pos : 0 < (K : ℝ))
    (hM_ge : u / 2 ≤ (M_cut : ℝ)) (hM_pos : 0 < (M_cut : ℝ))
    (hM_sq3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ u ^ 2)
    (hu_pos : 0 < u) (hu5 : u ^ 5 = T) (hu_ge1 : 1 ≤ u)
    (hDN_pos : 0 < D_N) (hCE_nn : 0 ≤ C_E)
    (hnoise : Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 * Real.exp (-S / 6) ≤
      2 ^ 8 * 6 ^ 11 * (Nat.factorial 11 : ℝ) / T)
    (hmod1 : B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ)) ≤
      4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T)
    (hmod2 : B ^ K * (1 / (N_idx : ℝ)) ≤ 2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T) :
    let K_bern : ℝ := 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
      Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log B
    let K_pref : ℝ := Real.exp (2 * L) * Real.sqrt (2 / L) * (2 / L) * 16
    let K_noise : ℝ := K_pref * (L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min *
      (2 ^ 8 * 6 ^ 11 * (Nat.factorial 11 : ℝ))
    let K_mod1 : ℝ := K_pref * (2 * M_a * L ^ 4 * C_E) *
      (4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N))
    let K_mod2 : ℝ := K_pref *
      (2 * M_a * L ^ 2 * (3 * L / (2 * Real.pi)) +
        2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
      (2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ))
    let K_tail : ℝ := (2 * L / Real.pi) * (2 * M_a) * Real.sqrt (L ^ 3)
    let C_core : ℝ := K_bern + K_noise + K_mod1 + K_mod2 + K_tail + 1
    let η : ℝ := 2 / L * 16 *
      ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 * Real.exp (-S / 6) +
        (2 * M_a * L ^ 2 * (L ^ 2 * (C_E * T ^ 3 / Real.sqrt (N_idx : ℝ)) +
            3 * L / (2 * Real.pi * (N_idx : ℝ))) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))))
    let E_low : ℝ := (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
        Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
        (8 * (K : ℝ)) +
      η * Real.exp (2 * L) * Real.sqrt (2 / L) * B ^ K
    E_low * Real.sqrt ((M_cut : ℝ) ^ 3) +
      (L / (Real.pi * (M_cut : ℝ))) * (2 * M_a) * Real.sqrt (L ^ 3) ≤ C_core / u := by
  intro K_bern K_pref K_noise K_mod1 K_mod2 K_tail C_core η E_low
  have hT_pos : 0 < T := by linarith only [hT1]
  have hlogB_pos : 0 < Real.log B := by linarith only [hlogB1]
  have hB_pos : 0 < B := by linarith only [hB3]
  have hexpL_sub : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
  have hinvT_le : 1 / T ≤ 1 / u := by
    refine div_le_div_of_nonneg_left zero_le_one hu_pos ?_
    have h1 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ hu_ge1
    have h2 : u ≤ u ^ 5 := by nlinarith only [h1, hu_pos]
    rwa [hu5] at h2
  have hu2T : u ^ 2 / T ≤ 1 / u := by
    have h1 : u ^ 2 / T = 1 / u ^ 3 := by rw [← hu5]; field_simp [hu_pos.ne']
    rw [h1]
    have h2 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ hu_ge1
    refine div_le_div_of_nonneg_left zero_le_one hu_pos ?_
    calc u = u * 1 := (mul_one u).symm
      _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left h2 hu_pos.le
      _ = u ^ 3 := by ring
  have hbern_bd : ((2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
        Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
        (8 * (K : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤ K_bern / u := by
    have hK_inv : 1 / (8 * (K : ℝ)) ≤ Real.log B / T := by
      rw [div_le_div_iff₀ (by positivity) hT_pos]
      have hmul := (div_le_iff₀ (by positivity : 0 < 8 * Real.log B)).mp hK_ge
      linarith only [hmul,
        show (K : ℝ) * (8 * Real.log B) = Real.log B * (8 * (K : ℝ)) by ring,
        show 1 * T = T by ring]
    have hpre_nn : 0 ≤ 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
        Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) := by positivity
    have hu4T : u ^ 2 * u ^ 2 / T = 1 / u := by
      rw [← hu5]; field_simp [hu_pos.ne']
    calc _ = (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
            Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2)) *
            (u ^ 2 * Real.sqrt ((M_cut : ℝ) ^ 3)) * (1 / (8 * (K : ℝ))) := by ring
      _ ≤ (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
            Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2)) *
            (u ^ 2 * u ^ 2) * (Real.log B / T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM_sq3 (sq_nonneg u)) hpre_nn) hK_inv
            (by positivity) (by positivity)
      _ = K_bern * (u ^ 2 * u ^ 2 / T) := by dsimp only [K_bern]; ring
      _ = K_bern / u := by rw [hu4T]; ring
  have hη_bd : (η * Real.exp (2 * L) * Real.sqrt (2 / L) * B ^ K) *
        Real.sqrt ((M_cut : ℝ) ^ 3) ≤ (K_noise + K_mod1 + K_mod2) / u := by
    have hKpref_nn : 0 ≤ K_pref := by dsimp only [K_pref]; positivity
    have hlin_nn := dfWestEvanLinConst_nonneg hL hMa hkmin
    have h1 : K_pref * ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min *
          (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 * Real.exp (-S / 6))) ≤
        K_noise / u := by
      have hnn : 0 ≤ K_pref * ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min) := by positivity
      calc _ ≤ K_pref * ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min) *
            (2 ^ 8 * 6 ^ 11 * (Nat.factorial 11 : ℝ) / T) := by
            have hm := mul_le_mul_of_nonneg_left hnoise hnn
            linarith only [hm,
              show K_pref * ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min *
                (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 * Real.exp (-S / 6))) =
                K_pref * ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min) *
                (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 * Real.exp (-S / 6)) by ring]
        _ = K_noise * (1 / T) := by dsimp only [K_noise]; ring
        _ ≤ K_noise * (1 / u) :=
            mul_le_mul_of_nonneg_left hinvT_le (by dsimp only [K_noise]; positivity)
        _ = K_noise / u := by ring
    have h2 : K_pref * (2 * M_a * L ^ 4 * C_E) *
          (B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
          K_mod1 / u := by
      have hnn : 0 ≤ K_pref * (2 * M_a * L ^ 4 * C_E) := by positivity
      calc _ ≤ K_pref * (2 * M_a * L ^ 4 * C_E) *
            (4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T) * u ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmod1 hnn) hM_sq3
              (Real.sqrt_nonneg _) (by positivity)
        _ = K_mod1 * (u ^ 2 / T) := by dsimp only [K_mod1]; ring
        _ ≤ K_mod1 * (1 / u) :=
            mul_le_mul_of_nonneg_left hu2T (by dsimp only [K_mod1]; positivity)
        _ = K_mod1 / u := by ring
    have h3 : K_pref * (2 * M_a * L ^ 2 * (3 * L / (2 * Real.pi)) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
          (B ^ K * (1 / (N_idx : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤ K_mod2 / u := by
      have hnn : 0 ≤ K_pref * (2 * M_a * L ^ 2 * (3 * L / (2 * Real.pi)) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) := by positivity
      calc _ ≤ K_pref * (2 * M_a * L ^ 2 * (3 * L / (2 * Real.pi)) +
            2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
            (2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T) * u ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmod2 hnn) hM_sq3
              (Real.sqrt_nonneg _) (by positivity)
        _ = K_mod2 * (u ^ 2 / T) := by dsimp only [K_mod2]; ring
        _ ≤ K_mod2 * (1 / u) :=
            mul_le_mul_of_nonneg_left hu2T (by dsimp only [K_mod2]; positivity)
        _ = K_mod2 / u := by ring
    have hdecomp : (η * Real.exp (2 * L) * Real.sqrt (2 / L) * B ^ K) *
          Real.sqrt ((M_cut : ℝ) ^ 3) =
        K_pref * ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min *
          (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ 8 * Real.exp (-S / 6))) +
        K_pref * (2 * M_a * L ^ 4 * C_E) *
          (B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) +
        K_pref * (2 * M_a * L ^ 2 * (3 * L / (2 * Real.pi)) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
          (B ^ K * (1 / (N_idx : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) := by
      dsimp only [η, K_pref]; ring
    rw [hdecomp]
    linarith only [h1, h2, h3,
      show (K_noise + K_mod1 + K_mod2) / u = K_noise / u + K_mod1 / u + K_mod2 / u by ring]
  have htail_bd : (L / (Real.pi * (M_cut : ℝ))) * (2 * M_a) * Real.sqrt (L ^ 3) ≤ K_tail / u := by
    have h1 : 1 / (M_cut : ℝ) ≤ 2 / u := by
      rw [div_le_div_iff₀ hM_pos hu_pos]; linarith only [hM_ge]
    calc (L / (Real.pi * (M_cut : ℝ))) * (2 * M_a) * Real.sqrt (L ^ 3)
        = (L / Real.pi * (2 * M_a) * Real.sqrt (L ^ 3)) * (1 / (M_cut : ℝ)) := by ring
      _ ≤ (L / Real.pi * (2 * M_a) * Real.sqrt (L ^ 3)) * (2 / u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K_tail / u := by dsimp only [K_tail]; ring
  have h1u : (0 : ℝ) ≤ 1 / u := by positivity
  have hsplit_E : E_low * Real.sqrt ((M_cut : ℝ) ^ 3) =
      ((2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
        Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
        (8 * (K : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) +
      (η * Real.exp (2 * L) * Real.sqrt (2 / L) * B ^ K) * Real.sqrt ((M_cut : ℝ) ^ 3) := by
    dsimp only [E_low]; ring
  have hCsplit : C_core / u =
      K_bern / u + (K_noise + K_mod1 + K_mod2) / u + K_tail / u + 1 / u := by
    dsimp only [C_core]; ring
  linarith only [hsplit_E, hbern_bd, hη_bd, htail_bd, h1u, hCsplit]

private lemma disjointFace_westervelt_evanescent_core_3D
    {L M_a M_d k_min : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hkmin : 0 < k_min) :
    ∃ T₀ C_core : ℝ, 1 < T₀ ∧ 0 < C_core ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k),
        k_min ≤ k → 0 < δ → δ ≤ 1 / 27 →
        T₀ ≤ Real.log (Real.log (1 / δ)) →
        k ≤ Real.log (Real.log (1 / δ)) →
        ∀ {a b : R3 → ℝ} (ha_cd1 : ContDiff ℝ 1 a) (hb_cd1 : ContDiff ℝ 1 b)
          (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
          (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j a x| ≤ M_d)
          (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j b x| ≤ M_d)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
            (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
            (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
            |weakWesterveltDtN hL hk hMa ha_cd1.continuous ha_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakWesterveltDtN hL hk hMa hb_cd1.continuous hb_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (a x - b x) * φ x| ≤
            (C_core / (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
  have ⟨hB3, hlogB1, hC0_gt1, hDN_gt1, _, hCE_pos, hT0_gt1⟩ := dfWestEvan_pos_props hL
  refine ⟨dfWestEvanT0 L, dfWestEvanCoreConst L M_a M_d k_min, hT0_gt1,
    dfWestEvanCoreConst_pos hL hMa hMd hkmin, ?_⟩
  intro k δ hk hk_ge hδ_pos hδ_le hT0 hkT a b ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db hDtN
    φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := by linarith only [hδ_le]
  have ⟨hS3, hT1⟩ := west_log_log_gt_one hδ_pos hδ_le
  set S : ℝ := Real.log (1 / δ)
  set T : ℝ := Real.log S
  set u : ℝ := T ^ ((1 : ℝ) / 5)
  set N_idx : ℕ := Nat.floor (S / dfWestEvanDN)
  set K : ℕ := Nat.floor (T / (4 * Real.log (dfWestEvanB L)))
  set M_cut : ℕ := Nat.floor u
  have ⟨⟨hN16, hK2, hM2⟩, ⟨hu5, hu_ge2, hM_ge, hM_le_u, hM_le_T, hM_sq3⟩,
    ⟨hK_ge, _, hK_le_T, hBK_le⟩,
    ⟨hT100, hN_ge, hN_le, hsqN_ge, h4CcT, h8T, h4LpT, hCE_le1⟩⟩ :=
    west_evan_param_bounds_core hL hδ_pos hδ_le hT0
  have ⟨hdtn_exp, hmod1, hmod2, hnoise⟩ :=
    west_evan_param_bounds_decay (C₀ := dfWestEvanC0)
      hk.1.le hδ_pos (by linarith only [hB3]) rfl rfl hS3 hT100 hkT
      (by linarith only [hC0_gt1]) (by unfold dfWestEvanDN; rfl) (by linarith only [hDN_gt1])
      hN16 hN_ge hN_le hsqN_ge hBK_le hu5 hu_ge2 hM_sq3
  have hu_pos : 0 < u := by linarith only [hu_ge2]
  have hu_ge1 : 1 ≤ u := by linarith only [hu_ge2]
  set W : R3 → ℝ := fun x => a x - b x
  have hW_c : Continuous W := (ha_cd1.sub hb_cd1).continuous
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b x hx, hb_b x hx])
  set η : ℝ := 2 / L * 16 *
    ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 * Real.exp (-S / 6) +
      (2 * M_a * L ^ 2 * (L ^ 2 * (dfWestEvanCE L * T ^ 3 / Real.sqrt (N_idx : ℝ)) +
          3 * L / (2 * Real.pi * (N_idx : ℝ))) +
        2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))))
  have hη_nn : 0 ≤ η := by
    have := dfWestEvanLinConst_nonneg hL hMa hkmin; have := hk.1.le; have := hCE_pos.le
    dsimp only [η]; positivity
  set E_low : ℝ := (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
      Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
      (8 * (K : ℝ)) +
    η * Real.exp (2 * L) * Real.sqrt (2 / L) * dfWestEvanB L ^ K
  have hElow_nn : 0 ≤ E_low := by
    have : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
    have : 0 < dfWestEvanB L := by linarith only [hB3]
    dsimp only [E_low]; positivity
  have hlow : ∀ idx : Fin 3 → ℕ, (∀ j : Fin 3, idx j < M_cut) →
      |dirSineCoeff L W idx| ≤ E_low := by
    intro idx hidx
    set m₀ := idx 0; set p := idx 1; set q := idx 2
    have hidx_eq : idx = ![m₀, p, q] := by ext j; fin_cases j <;> rfl
    rw [hidx_eq]
    have hm0_le : ((m₀ : ℝ) + 1) ≤ u := by
      have h1 : ((m₀ + 1 : ℕ) : ℝ) ≤ (M_cut : ℝ) := Nat.cast_le.mpr (hidx 0)
      push_cast at h1; exact h1.trans hM_le_u
    have hp_le : ((p + 1 : ℕ) : ℝ) ≤ T := (Nat.cast_le.mpr (hidx 1)).trans hM_le_T
    have hq_le : ((q + 1 : ℕ) : ℝ) ≤ T := (Nat.cast_le.mpr (hidx 2)).trans hM_le_T
    have hmom : ∀ n : ℕ, n ≤ K →
        |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤
          η * Real.exp (((n : ℝ) + 2) * L) := by
      intro n hnK
      have hn_le_T : (n : ℝ) ≤ T := (Nat.cast_le.mpr hnK).trans hK_le_T
      have ⟨hc_le_sq, hPQ_le_sq, hRk_le_sq, hE_le_CE⟩ :=
        west_evan_core_mode_bounds hL hk.1.le hN16 hT1 hkT hp_le hq_le hn_le_T h4CcT h8T h4LpT
      have hraw := west_evan_laplace_moment_bound hL hk hkmin hk_ge hMa hMd hδ_pos hδ_le1 hN16
        hc_le_sq hPQ_le_sq hRk_le_sq (hE_le_CE.trans hCE_le1)
        ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db hDtN
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * L) := Real.one_le_exp (by positivity)
      have hpart1 : (L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 *
            Real.exp ((4 * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3) ≤
          (L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 *
            Real.exp (-S / 6) * Real.exp (((n : ℝ) + 2) * L) := by
        have hnn : 0 ≤ (L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 := by
          have := dfWestEvanLinConst_nonneg hL hMa hkmin; have := hk.1.le; positivity
        calc _ = ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8) *
              (Real.exp (dfWestEvanC0 * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / 3)) := by
              unfold dfWestEvanC0; ring
          _ ≤ ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8) *
              Real.exp (-S / 6) := mul_le_mul_of_nonneg_left hdtn_exp hnn
          _ ≤ ((L / 2) ^ 3 * dfWestEvanLinConst L M_a k_min * (1 + k) ^ 8 *
              Real.exp (-S / 6)) * Real.exp (((n : ℝ) + 2) * L) :=
              le_mul_of_one_le_right (by positivity) hexp_ge1
      have hpart2 : (2 * M_a * L ^ 2 * (L ^ 2 *
            (Real.pi / L * (32 * (evanRateC L 2 (p + 1) (q + 1) n + 1) ^ 3 +
              16 * (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
              Real.pi / L * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ)) +
            3 * L / (2 * Real.pi * (N_idx : ℝ))) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
          Real.exp (((n : ℝ) + 2) * L) ≤
          (2 * M_a * L ^ 2 * (L ^ 2 * (dfWestEvanCE L * T ^ 3 / Real.sqrt (N_idx : ℝ)) +
            3 * L / (2 * Real.pi * (N_idx : ℝ))) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
          Real.exp (((n : ℝ) + 2) * L) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hm := mul_le_mul_of_nonneg_left hE_le_CE (by positivity : 0 ≤ 2 * M_a * L ^ 2 * L ^ 2)
        linarith only [hm]
      refine hraw.trans
        ((mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)).trans_eq ?_)
      dsimp only [η]; ring
    have hcoeff := abs_dirSineCoeff_le_of_laplace_moments hL (by positivity : 0 ≤ 2 * M_a) hη_nn
      hW_c hW_b m₀ p q K hK2 hmom
    refine hcoeff.trans (add_le_add ?_ le_rfl)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hω_le : (Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2 ≤
        ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2 := by
      have h1 : (Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 = (Real.pi / L) ^ 2 * ((m₀ : ℝ) + 1) ^ 2 := by
        ring
      have h2 : ((m₀ : ℝ) + 1) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hm0_le 2
      have h3 : (m₀ : ℝ) + 1 ≤ u ^ 2 := hm0_le.trans (by nlinarith only [hu_ge1])
      have h4 : (1 : ℝ) ≤ u ^ 2 := by nlinarith only [hu_ge1]
      rw [h1]
      have ha := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (Real.pi / L) ^ 2)
      have hb := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 * (Real.pi / L))
      linarith only [ha, hb, h4,
        show 3 * (Real.pi / L) * ((m₀ : ℝ) + 1) = 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) by ring]
    have hexp1 : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
    exact mul_le_mul_of_nonneg_left hω_le (by positivity)
  have hmain := abs_boxIntegral_le_of_dirSineCoeff_bound hL (by positivity : 0 ≤ 2 * M_a) hElow_nn
    hW_c hW_b M_cut (le_trans (by norm_num) hM2) hlow hφ hφ_bdry
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact west_evan_core_final_combine hL hMa hMd hkmin hB3 hlogB1 hT1 hK_ge
    (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hK2) hM_ge
    (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hM2)
    hM_sq3 hu_pos hu5 hu_ge1 (by linarith only [hDN_gt1]) hCE_pos.le hnoise hmod1 hmod2

/-- **HEADLINE THEOREM 2 (Unweighted Disjoint-Face `F_+ × F_-` 3D Westervelt Evanescent
Stability, ALL Wavenumbers `k ≥ k_min > 0`, Including Below Cutoff `k < π / L`):**
For ANY `k_min > 0`, there exists `C_ev > 0` independent of `k, δ, a, b, φ` such that for ALL
spectral-gap wavenumbers `k ≥ k_min`, ALL `0 < δ ≤ 1 / 27`, ALL `C¹` Westervelt nonlinearity
coefficients `a, b`, and ALL `C¹` tests `φ` vanishing on `∂Q_L`:
$$\left|\int_{Q_L} (a(x) - b(x))\, \varphi(x)\, dx\right| \le
  \frac{C_{\mathrm{ev}}\, (1 + k)^{1/5}}{(\log\log(1/\delta))^{1/5}}\, \|\varphi\|_{H^1(Q_L)}.$$ -/
theorem disjointFace_westervelt_evanescent_stability_3D
    {L M_a M_d k_min : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hkmin : 0 < k_min) :
    ∃ C_ev : ℝ, 0 < C_ev ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k),
        k_min ≤ k → 0 < δ → δ ≤ 1 / 27 →
        ∀ {a b : R3 → ℝ} (ha_cd1 : ContDiff ℝ 1 a) (hb_cd1 : ContDiff ℝ 1 b)
          (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
          (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j a x| ≤ M_d)
          (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j b x| ≤ M_d)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
            (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
            (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
            |weakWesterveltDtN hL hk hMa ha_cd1.continuous ha_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakWesterveltDtN hL hk hMa hb_cd1.continuous hb_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (a x - b x) * φ x| ≤
            (C_ev * (1 + k) ^ ((1 : ℝ) / 5) / (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5)) *
              ‖embH1 L hL φ hφ‖ := by
  obtain ⟨T₀, C_core, hT0_gt1, hC_core, hcore⟩ :=
    disjointFace_westervelt_evanescent_core_3D hL hMa hMd hkmin
  set C_ev : ℝ := max C_core (2 * M_a * Real.sqrt (L ^ 3) * (T₀ + 1) ^ ((1 : ℝ) / 5) + 1)
  have hCev_pos : 0 < C_ev := lt_of_lt_of_le hC_core (le_max_left _ _)
  refine ⟨C_ev, hCev_pos, ?_⟩
  intro k δ hk hk_ge hδ_pos hδ_le a b ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db hDtN φ hφ hφ_bdry
  have ⟨_, hT1⟩ := west_log_log_gt_one hδ_pos hδ_le
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hT_pos : 0 < T := by linarith
  have hT5_pos : 0 < T ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hT_pos _
  have h1k_ge1 : (1 : ℝ) ≤ 1 + k := by linarith [hk.1]
  have h1k5_ge1 : (1 : ℝ) ≤ (1 + k) ^ ((1 : ℝ) / 5) := Real.one_le_rpow h1k_ge1 (by norm_num)
  by_cases hreg : T₀ ≤ T ∧ k ≤ T
  · have hc := hcore hk hk_ge hδ_pos hδ_le hreg.1 hreg.2 ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db
      hDtN hφ hφ_bdry
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine div_le_div_of_nonneg_right ?_ hT5_pos.le
    calc C_core ≤ C_ev := le_max_left _ _
      _ ≤ C_ev * (1 + k) ^ ((1 : ℝ) / 5) := le_mul_of_one_le_right hCev_pos.le h1k5_ge1
  · set W : R3 → ℝ := fun x => a x - b x
    have hW_c : Continuous W := (ha_cd1.sub hb_cd1).continuous
    have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx =>
      (abs_sub _ _).trans (by linarith only [ha_b x hx, hb_b x hx])
    have hL2 := abs_boxIntegral_le_L2_embH1 hL (by positivity : 0 ≤ 2 * M_a) hW_c hW_b hφ hφ_bdry
    refine hL2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [le_div_iff₀ hT5_pos]
    have hT_le_prod : T ≤ (T₀ + 1) * (1 + k) := by
      by_cases h1 : T < T₀
      · calc T ≤ T₀ + 1 := by linarith
          _ ≤ (T₀ + 1) * (1 + k) := le_mul_of_one_le_right (by linarith) h1k_ge1
      · push Not at h1
        have h2 : T < k := by
          by_contra hle; push Not at hle; exact hreg ⟨h1, hle⟩
        calc T ≤ 1 + k := by linarith
          _ ≤ (T₀ + 1) * (1 + k) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
    have hT5_le : T ^ ((1 : ℝ) / 5) ≤ (T₀ + 1) ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) := by
      calc T ^ ((1 : ℝ) / 5) ≤ ((T₀ + 1) * (1 + k)) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow hT_pos.le hT_le_prod (by norm_num)
        _ = (T₀ + 1) ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) :=
            Real.mul_rpow (by linarith) (by positivity)
    have hCev_ge : 2 * M_a * Real.sqrt (L ^ 3) * (T₀ + 1) ^ ((1 : ℝ) / 5) ≤ C_ev :=
      le_trans (by linarith) (le_max_right _ _)
    calc 2 * M_a * Real.sqrt (L ^ 3) * T ^ ((1 : ℝ) / 5)
        ≤ 2 * M_a * Real.sqrt (L ^ 3) *
            ((T₀ + 1) ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hT5_le (by positivity)
      _ = (2 * M_a * Real.sqrt (L ^ 3) * (T₀ + 1) ^ ((1 : ℝ) / 5)) * (1 + k) ^ ((1 : ℝ) / 5) := by
          ring
      _ ≤ C_ev * (1 + k) ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hCev_ge (by positivity)

/-- **HEADLINE THEOREM 3 (Unweighted Disjoint-Face `F_+ × F_-` 3D Westervelt Uniform Hybrid
Increasing Stability):**
Uniformly across ALL spectral-gap wavenumbers `k ≥ π / L` and ALL noise levels `0 < δ ≤ 1 / 27`,
with **100% unweighted** global `H⁻¹(Q_L)` pairing (no interior cutoff `η > 0`, no weight):
$$\left|\int_{Q_L} (a(x) - b(x))\, \varphi(x)\, dx\right| \le
  \left(C_1 (1 + k)^{10} \delta^{1/3} +
    \frac{C_3}{k^{1/5} + (\log\log(1/\delta))^{1/5}}\right) \|\varphi\|_{H^1(Q_L)}.$$
At fixed `k`, the error decays to `0` as `δ → 0⁺`; as `k` increases, stability transitions
smoothly from double-logarithmic to Hölder (`δ^{1/3}`)! -/
theorem disjointFace_westervelt_hybrid_increasing_stability_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (_hk_lo : Real.pi / L ≤ k)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 27)
        {a b : R3 → ℝ} (ha_cd1 : ContDiff ℝ 1 a) (hb_cd1 : ContDiff ℝ 1 b)
        (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
        (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j a x| ≤ M_d)
        (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j b x| ≤ M_d)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
          |weakWesterveltDtN hL hk hMa ha_cd1.continuous ha_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakWesterveltDtN hL hk hMa hb_cd1.continuous hb_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (a x - b x) * φ x| ≤
          (C₁ * (1 + k) ^ 10 * δ ^ ((1 : ℝ) / 3) +
            C₃ / (k ^ ((1 : ℝ) / 5) + (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5))) *
            ‖embH1 L hL φ hφ‖ := by
  obtain ⟨C₁, C₃_p, hC1, hC3p, hprop⟩ :=
    disjointFace_westervelt_propagating_increasing_stability_3D hL hMa hMd
  obtain ⟨T₀, C_core, hT0_gt1, hC_core, hcore⟩ :=
    disjointFace_westervelt_evanescent_core_3D hL hMa hMd (by positivity : 0 < Real.pi / L)
  set C₃ : ℝ := max (2 * C₃_p) (max (2 * C_core)
    (4 * M_a * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5) + 1))
  have hC3_pos : 0 < C₃ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁, C₃, hC1, hC3_pos, ?_⟩
  intro k δ hk hk_lo hδ_pos hδ_le a b ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db hDtN φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := by linarith only [hδ_le]
  have ⟨_, hT1⟩ := west_log_log_gt_one hδ_pos hδ_le
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hk_pos : 0 < k := hk.1
  have hT_pos : 0 < T := by linarith
  have hk5_pos : 0 < k ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hk_pos _
  have hT5_pos : 0 < T ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hT_pos _
  have hsum_pos : 0 < k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5) := by linarith
  have hdtn_nn : 0 ≤ C₁ * (1 + k) ^ 10 * δ ^ ((1 : ℝ) / 3) := by
    have := hk_pos.le; positivity
  by_cases hTk : T ≤ k
  · have hp := hprop hk hk_lo hδ_pos hδ_le1 ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db hDtN hφ hφ_bdry
    refine hp.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (norm_nonneg _))
    have hT5_le : T ^ ((1 : ℝ) / 5) ≤ k ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hT_pos.le hTk (by norm_num)
    have h2C : 2 * C₃_p ≤ C₃ := le_max_left _ _
    rw [div_le_div_iff₀ hk5_pos hsum_pos]
    nlinarith only [hT5_le, h2C, hk5_pos, hC3p]
  · push Not at hTk
    have hk5_le : k ^ ((1 : ℝ) / 5) ≤ T ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hk_pos.le hTk.le (by norm_num)
    by_cases hT0 : T₀ ≤ T
    · have hc := hcore hk hk_lo hδ_pos hδ_le hT0 hTk.le ha_cd1 hb_cd1 ha_b hb_b ha_db hb_db
        hDtN hφ hφ_bdry
      refine hc.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h2C : 2 * C_core ≤ C₃ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hdiv : C_core / T ^ ((1 : ℝ) / 5) ≤ C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
        rw [div_le_div_iff₀ hT5_pos hsum_pos]
        nlinarith only [hk5_le, h2C, hT5_pos, hC_core]
      linarith only [hdiv, hdtn_nn]
    · push Not at hT0
      set W : R3 → ℝ := fun x => a x - b x
      have hW_c : Continuous W := (ha_cd1.sub hb_cd1).continuous
      have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx =>
        (abs_sub _ _).trans (by linarith only [ha_b x hx, hb_b x hx])
      have hL2 := abs_boxIntegral_le_L2_embH1 hL (by positivity : 0 ≤ 2 * M_a) hW_c hW_b hφ hφ_bdry
      refine hL2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hT5_le : T ^ ((1 : ℝ) / 5) ≤ T₀ ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow hT_pos.le hT0.le (by norm_num)
      have hsum_le : k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5) ≤ 2 * T₀ ^ ((1 : ℝ) / 5) := by
        linarith only [hk5_le, hT5_le]
      have hC3_ge : 4 * M_a * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5) ≤ C₃ :=
        le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hdiv : 2 * M_a * Real.sqrt (L ^ 3) ≤ C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
        rw [le_div_iff₀ hsum_pos]
        calc 2 * M_a * Real.sqrt (L ^ 3) * (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5))
            ≤ 2 * M_a * Real.sqrt (L ^ 3) * (2 * T₀ ^ ((1 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 4 * M_a * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5) := by ring
          _ ≤ C₃ := hC3_ge
      linarith only [hdiv, hdtn_nn]

/-! ### Section 4: Zero-`C¹` Disjoint-Face Westervelt Uniqueness & Concrete 3D Ultrasound Witness -/


/-- 2D Riemann–Lebesgue decay via Bessel's inequality for `dirSine1D` (zero `C¹` hypothesis!). -/
private lemma west_exists_bound_2d_sin_small {L : ℝ} (hL : 0 < L) {F : R3 → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ a b : ℕ, R ≤ max a b →
      |∫ x in boxSetND b3 L, F x *
          Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)| ≤ ε := by
  let φ : ℕ × ℕ → R3 → ℝ := fun p x =>
    (1 / Real.sqrt L) * dirSine1D L p.1 (x 1) * dirSine1D L p.2 (x 2)
  have hφ_c : ∀ p : ℕ × ℕ, Continuous (φ p) := fun p =>
    (continuous_const.mul ((dirSine1D_contDiff L p.1).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((dirSine1D_contDiff L p.2).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have horth : ∀ p q : ℕ × ℕ,
      (∫ x in boxSetND b3 L, φ p x * φ q x) = if p = q then 1 else 0 := fun p q => by
    have hpt : ∀ x : R3, φ p x * φ q x =
        (1 / L) * (dirSine1D L p.1 (x 1) * dirSine1D L q.1 (x 1)) *
        (dirSine1D L p.2 (x 2) * dirSine1D L q.2 (x 2)) := fun x => by
      dsimp only [φ]
      have hsq : (1 / Real.sqrt L) * (1 / Real.sqrt L) = 1 / L := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hL.le]
      calc (1 / Real.sqrt L * dirSine1D L p.1 (x 1) * dirSine1D L p.2 (x 2)) *
            (1 / Real.sqrt L * dirSine1D L q.1 (x 1) * dirSine1D L q.2 (x 2))
          = ((1 / Real.sqrt L) * (1 / Real.sqrt L)) *
            (dirSine1D L p.1 (x 1) * dirSine1D L q.1 (x 1)) *
            (dirSine1D L p.2 (x 2) * dirSine1D L q.2 (x 2)) := by ring
        _ = _ := by rw [hsq]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      boxIntegral_sep3 hL (f0 := fun _ => 1 / L)
        (f1 := fun t => dirSine1D L p.1 t * dirSine1D L q.1 t)
        (f2 := fun t => dirSine1D L p.2 t * dirSine1D L q.2 t),
      intervalIntegral.integral_const, smul_eq_mul, show L / 2 - -L / 2 = L by ring,
      mul_one_div_cancel hL.ne', one_mul,
      integral_dirSine1D_mul hL p.1 q.1, integral_dirSine1D_mul hL p.2 q.2]
    rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
  have hsum : Summable (fun p : ℕ × ℕ => (∫ x in boxSetND b3 L, F x * φ p x) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) fun s =>
      bessel_finite_box hL s φ (fun p _ => hφ_c p) (fun p _ q _ => horth p q) hF
  have htend := hsum.tendsto_cofinite_zero
  set δ₀ : ℝ := (ε * 2 / (L * Real.sqrt L)) ^ 2
  have hδ0_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hfin : {p : ℕ × ℕ | δ₀ ≤ (∫ x in boxSetND b3 L, F x * φ p x) ^ 2}.Finite := by
    have hev := htend.eventually (gt_mem_nhds hδ0_pos)
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hp ⊢; exact hp
  refine ⟨hfin.toFinset.sup (fun p => max p.1 p.2) + 1, fun a b hab => ?_⟩
  have hnot : (a, b) ∉ hfin.toFinset := fun hmem => by
    have hle : max a b ≤ hfin.toFinset.sup (fun p => max p.1 p.2) :=
      Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hmem
    omega
  have hlt : (∫ x in boxSetND b3 L, F x * φ (a, b) x) ^ 2 < δ₀ := by
    by_contra hge; push Not at hge
    exact hnot (hfin.mem_toFinset.mpr hge)
  have habs_lt : |∫ x in boxSetND b3 L, F x * φ (a, b) x| ≤ ε * 2 / (L * Real.sqrt L) := by
    have h1 := Real.sqrt_le_sqrt hlt.le
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hrel : (∫ x in boxSetND b3 L, F x * φ (a, b) x) =
      (2 / (L * Real.sqrt L)) * (∫ x in boxSetND b3 L, F x *
        Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)) := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [φ]; unfold dirSine1D
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    calc F x * (1 / Real.sqrt L *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)))
        = (1 / Real.sqrt L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (F x * Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)) := by ring
      _ = _ := by rw [hsq]; ring
  rw [hrel, abs_mul, abs_of_pos (by positivity : 0 < 2 / (L * Real.sqrt L))] at habs_lt
  have hpos : (0 : ℝ) < 2 / (L * Real.sqrt L) := by positivity
  have : 2 / (L * Real.sqrt L) * |∫ x in boxSetND b3 L, F x *
        Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)| ≤
      2 / (L * Real.sqrt L) * ε := by
    linarith [show ε * 2 / (L * Real.sqrt L) = 2 / (L * Real.sqrt L) * ε by ring]
  exact le_of_mul_le_mul_left this hpos

private lemma west_zero_evan_exp_integral_small
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {n P Q : ℕ} {ε : ℝ} (hε_pos : 0 < ε) {R_min : ℕ}
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∃ N_idx K : ℕ, R_min ≤ N_idx ∧ 1 ≤ N_idx ∧ 1 ≤ K ∧ K ≤ N_idx ∧ 3 * N_idx ≤ 4 * K ∧
      let As : ℕ := N_idx + K + P
      let Bs : ℕ := N_idx + K + Q
      let g₁ : Fin 2 → ℕ := fun i => if i.1 = 0 then N_idx else K
      let g₂ : Fin 2 → ℕ := fun i => if i.1 = 0 then K else N_idx
      |∫ x in boxSetND b3 L, (a x - b x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
            ∏ i : Fin 2, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)) *
          (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
            ∏ i : Fin 2, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)))| ≤ ε := by
  set c : ℝ := evanRateC L 2 P Q n
  have hc_nn : 0 ≤ c := evanRateC_nonneg L 2 P Q n
  set A_rate : ℝ := (Real.pi / L) *
    (32 * (c + 1) ^ 3 + 16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2 + 2 * (k * L / Real.pi) ^ 2)
  have hAr_nn : 0 ≤ A_rate := by dsimp only [A_rate]; positivity
  set C_big : ℝ := 2 * M_a * L ^ 2 * (L ^ 2 * A_rate + 3 * L / (2 * Real.pi)) *
    Real.exp (((n : ℝ) + 2) * L)
  have hCb_nn : 0 ≤ C_big := by dsimp only [C_big]; positivity
  set S_req : ℝ := max 4 (max (4 * c) (max (4 * ((P : ℝ) + (Q : ℝ)))
    (max (4 * (k * L / Real.pi)) (max A_rate (C_big / ε)))))
  have hSr_ge4 : 4 ≤ S_req := le_max_left _ _
  have hSr_4c : 4 * c ≤ S_req := le_trans (le_max_left _ _) (le_max_right _ _)
  have hSr_4PQ : 4 * ((P : ℝ) + (Q : ℝ)) ≤ S_req :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hSr_4Rk : 4 * (k * L / Real.pi) ≤ S_req :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hSr_Ar : A_rate ≤ S_req :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hSr_Cb : C_big / ε ≤ S_req :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
  set N_idx : ℕ := max R_min (Nat.ceil (S_req ^ 2) + 16)
  have hN_R : R_min ≤ N_idx := le_max_left _ _
  have hN16 : 16 ≤ N_idx := by omega
  have hN1 : 1 ≤ N_idx := by omega
  have hN_ge_S2 : S_req ^ 2 ≤ (N_idx : ℝ) := by
    have h1 : S_req ^ 2 ≤ (Nat.ceil (S_req ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (S_req ^ 2) : ℝ) ≤ (N_idx : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (S_req ^ 2) ≤ N_idx)
    linarith only [h1, h2]
  have hsqN_ge : S_req ≤ Real.sqrt (N_idx : ℝ) := by
    rw [← Real.sqrt_sq (by linarith only [hSr_ge4] : 0 ≤ S_req)]
    exact Real.sqrt_le_sqrt hN_ge_S2
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := by linarith only [hSr_ge4, hsqN_ge]
  have hN_ge_sqN : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (N_idx : ℝ) := by linarith only [hSr_ge4, hsqN_ge]
    have h2 : Real.sqrt (N_idx : ℝ) ^ 2 = (N_idx : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    nlinarith only [h1, h2]
  have hc_le : c ≤ Real.sqrt (N_idx : ℝ) / 4 := by linarith only [hSr_4c, hsqN_ge]
  have hPQ_le : (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    linarith only [hSr_4PQ, hsqN_ge]
  have hRk_le : k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    linarith only [hSr_4Rk, hsqN_ge]
  obtain ⟨hK1, hKN, h3N, hAs1, hBs1, hevan1, hevanS, hγ1_lo, hγs_lo, _, _, _, _, hgap⟩ :=
    evan_zeroFiller_rate_bounds hL hk.1.le (m := 2) (P := P) (Q := Q) (n := n)
      (by norm_num) hN16 hc_le hPQ_le hRk_le
  set D : ℕ := Nat.floor (c * Real.sqrt (N_idx : ℝ))
  set K : ℕ := N_idx - D
  set As : ℕ := N_idx + K + P
  set Bs : ℕ := N_idx + K + Q
  set γ₁ : ℝ := wgEvanFreq L k (N_idx - 1) (K - 1)
  set γs : ℝ := wgEvanFreq L k (As - 1) (Bs - 1)
  refine ⟨N_idx, K, hN_R, hN1, hK1, hKN, h3N, ?_⟩
  intro As' Bs' g₁ g₂
  let n₁ : Fin 2 → ℕ := fun i => if i.1 = 0 then N_idx - 1 else K - 1
  let n₂ : Fin 2 → ℕ := fun i => if i.1 = 0 then K - 1 else N_idx - 1
  have hevan_f : ∀ i : Fin 2, k ^ 2 ≤ wgTransFreq L (n₁ i) (n₂ i) ^ 2 := fun i => by
    fin_cases i
    · exact hevan1
    · rw [wgTransFreq_comm]; exact hevan1
  have hAs_def : (2 + 1) / 2 * N_idx + 2 / 2 * K + P = As := by simp [As]
  have hBs_def : 2 / 2 * N_idx + (2 + 1) / 2 * K + Q = Bs := by simp [Bs]
  have hevanS' : k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 := by
    simpa [hAs_def, hBs_def] using hevanS
  have hγs_lo' : 2 * (N_idx : ℝ) * (Real.pi / L) ≤ γs := by
    simpa [hAs_def, hBs_def, γs] using hγs_lo
  have hI0 : (∫ x in boxSetND b3 L, (a x - b x) * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
        ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x) = 0 :=
    dfWest_bilinear_zero_of_equal_DtN hL hk hMa ha_c hb_c ha_b hb_b hDtN
      (contDiff_botFaceHelmEvan L k (As - 1) (Bs - 1))
      (botFaceHelmEvan_vanishesOffBotFace hL (As - 1) (Bs - 1))
      (fun x _ => helmOpR_botFaceHelmEvan_eq_zero hevanS' x)
      (fun i => contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i))
      (fun i => topFaceHelmEvan_vanishesOffTopFace hL (n₁ i) (n₂ i))
      (fun i x _ => helmOpR_topFaceHelmEvan_eq_zero (hevan_f i) x)
  let H₁ : R3 → ℝ := fun x => Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
    ∏ i : Fin 2, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)
  let H₂ : R3 → ℝ := fun x => Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
    ∏ i : Fin 2, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)
  have hH1_c : Continuous H₁ := by
    dsimp only [H₁]
    exact (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hH2_c : Continuous H₂ := by
    dsimp only [H₂]
    exact (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hH12_b : ∀ x : R3, |H₁ x * H₂ x| ≤ 1 := fun x => by
    have h1 : |H₁ x| ≤ 1 := by
      dsimp only [H₁]; rw [abs_mul, Finset.abs_prod]
      exact (mul_le_mul (Real.abs_sin_le_one _)
        (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one _))
        (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h2 : |H₂ x| ≤ 1 := by
      dsimp only [H₂]; rw [abs_mul, Finset.abs_prod]
      exact (mul_le_mul (Real.abs_sin_le_one _)
        (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one _))
        (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hI_sinh_zero : (∫ x in boxSetND b3 L, (a x - b x) *
        ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) *
        (H₁ x * H₂ x)) = 0 := by
    have hpt : ∀ x : R3,
        (2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          ((a x - b x) * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
            ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x) =
        (2 / L) ^ 3 * ((a x - b x) * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) *
          (H₁ x * H₂ x)) := fun x => by
      have hid := evan_zeroFiller_integrand_eq (k := k) (m := 2) (N_idx := N_idx) (K := K)
        (P := P) (Q := Q) hL hK1 (by simpa [As] using hAs1) (by simpa [Bs] using hBs1) hN1 x
      have hn1_eq : ∀ i : Fin 2, (if i.1 < (2 + 1) / 2 then N_idx - 1 else K - 1) = n₁ i :=
        fun i => by fin_cases i <;> rfl
      have hn2_eq : ∀ i : Fin 2, (if i.1 < (2 + 1) / 2 then K - 1 else N_idx - 1) = n₂ i :=
        fun i => by fin_cases i <;> rfl
      have hg1_eq : ∀ i : Fin 2, n₁ i + 1 = g₁ i :=
        fun i => by fin_cases i <;> simp [n₁, g₁] <;> omega
      have hg2_eq : ∀ i : Fin 2, n₂ i + 1 = g₂ i :=
        fun i => by fin_cases i <;> simp [n₂, g₂] <;> omega
      dsimp only at hid
      simp_rw [hAs_def, hBs_def, hn1_eq, hn2_eq] at hid
      have hmul := congrArg (fun z => (a x - b x) * z) hid
      have hpr1 : (∏ i : Fin 2, Real.sin (Real.pi * ((n₁ i + 1 : ℕ) : ℝ) * (x 1 + L / 2) / L)) =
          ∏ i : Fin 2, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L) :=
        Finset.prod_congr rfl fun i _ => by rw [hg1_eq i]
      have hpr2 : (∏ i : Fin 2, Real.sin (Real.pi * ((n₂ i + 1 : ℕ) : ℝ) * (x 2 + L / 2) / L)) =
          ∏ i : Fin 2, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L) :=
        Finset.prod_congr rfl fun i _ => by rw [hg2_eq i]
      rw [hpr1, hpr2] at hmul
      calc _ = (a x - b x) * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
              (botFaceHelmEvan L k (As - 1) (Bs - 1) x *
                ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x)) := by ring
        _ = _ := by rw [hmul]; dsimp only [H₁, H₂, γ₁, γs]; ring
    have hrew : (2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          (∫ x in boxSetND b3 L, (a x - b x) * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
            ∏ i : Fin 2, topFaceHelmEvan L k (n₁ i) (n₂ i) x) =
        (2 / L) ^ 3 * ∫ x in boxSetND b3 L, (a x - b x) * ((2 : ℝ) ^ 3 * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ 2) *
          (H₁ x * H₂ x) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [hI0, mul_zero] at hrew
    exact (mul_eq_zero.mp hrew.symm).resolve_left (by positivity)
  have hγ1_pos : 0 < γ₁ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (N_idx : ℝ) * (Real.pi / L)) hγ1_lo
  have hγs_pos : 0 < γs :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * (N_idx : ℝ) * (Real.pi / L)) hγs_lo'
  set R_gap : ℝ := A_rate / Real.sqrt (N_idx : ℝ)
  have hRgap_le1 : R_gap ≤ 1 := by
    dsimp only [R_gap]; rw [div_le_one hsqN_pos]; exact hSr_Ar.trans hsqN_ge
  have hgap_le : |2 * γ₁ - γs - (1 + (n : ℝ))| ≤ R_gap := by
    have h1 : |2 * γ₁ - γs - (1 + (n : ℝ))| ≤
        (Real.pi / L) * (32 * (c + 1) ^ 3 + 16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) /
          Real.sqrt (N_idx : ℝ) +
        (Real.pi / L) * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) := by
      simpa [c, γ₁, γs, K, D, As, Bs, show ((2 : ℕ) : ℝ) = 2 by norm_num,
        show (16 : ℝ) * 2 = 32 by norm_num] using hgap
    have h2 : (Real.pi / L) * 2 * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
        (Real.pi / L) * 2 * (k * L / Real.pi) ^ 2 / Real.sqrt (N_idx : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqN_pos hN_ge_sqN
    have hsum : (Real.pi / L) * (32 * (c + 1) ^ 3 + 16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) /
          Real.sqrt (N_idx : ℝ) +
        (Real.pi / L) * 2 * (k * L / Real.pi) ^ 2 / Real.sqrt (N_idx : ℝ) = R_gap := by
      dsimp only [R_gap, A_rate]; ring
    linarith only [h1, h2, hsum]
  have hG_b : ∀ x ∈ closedBox3 L, |a x - b x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b x hx, hb_b x hx])
  have hrep := west_abs_boxIntegral_evan_axial_replace_le
    (r := 1 + (n : ℝ)) (R := 1 + (n : ℝ)) (m := 2)
    (G := fun x : R3 => a x - b x) (H := fun x : R3 => H₁ x * H₂ x)
    hL hγ1_pos hγs_pos (by norm_num : 1 ≤ 2) le_rfl (by positivity)
    (by positivity : 0 ≤ 2 * M_a) (ha_c.sub hb_c) hG_b (hH1_c.mul hH2_c) hH12_b
  rw [show ((2 : ℕ) + 1) = 3 by rfl, show ((2 : ℕ) : ℝ) = 2 by norm_num] at hrep
  rw [hI_sinh_zero, zero_sub, abs_neg] at hrep
  have hinv_γ : 1 / (2 * γs) + 2 / (2 * γ₁) ≤ 3 * L / (2 * Real.pi * Real.sqrt (N_idx : ℝ)) := by
    have h1 : 1 / (2 * γs) ≤ L / (4 * Real.pi * (N_idx : ℝ)) := by
      have hlo : 2 * (N_idx : ℝ) * (Real.pi / L) ≤ γs := hγs_lo'
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hLmul := mul_le_mul_of_nonneg_right hlo hL.le
      have heq : 2 * (N_idx : ℝ) * (Real.pi / L) * L = 2 * Real.pi * (N_idx : ℝ) := by
        field_simp [hL.ne']
      linarith only [hLmul, heq]
    have h2 : 2 / (2 * γ₁) ≤ L / (Real.pi * (N_idx : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hLmul := mul_le_mul_of_nonneg_right hγ1_lo hL.le
      have heq : (N_idx : ℝ) * (Real.pi / L) * L = Real.pi * (N_idx : ℝ) := by
        field_simp [hL.ne']
      linarith only [hLmul, heq]
    have h3 : L / (4 * Real.pi * (N_idx : ℝ)) + L / (Real.pi * (N_idx : ℝ)) ≤
        3 * L / (2 * Real.pi * (N_idx : ℝ)) := by
      have hsum : L / (4 * Real.pi * (N_idx : ℝ)) + L / (Real.pi * (N_idx : ℝ)) =
          5 * L / (4 * Real.pi * (N_idx : ℝ)) := by field_simp [Real.pi_ne_zero]; ring
      rw [hsum, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < L * Real.pi * (N_idx : ℝ) := by positivity
      linarith only [hpos]
    have h4 : 3 * L / (2 * Real.pi * (N_idx : ℝ)) ≤
        3 * L / (2 * Real.pi * Real.sqrt (N_idx : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hN_ge_sqN (by positivity))
    linarith only [h1, h2, h3, h4]
  have hCb_le : C_big / Real.sqrt (N_idx : ℝ) ≤ ε := by
    rw [div_le_iff₀ hsqN_pos]
    have h1 := (div_le_iff₀ hε_pos).mp (hSr_Cb.trans hsqN_ge)
    linarith only [h1, show Real.sqrt (N_idx : ℝ) * ε = ε * Real.sqrt (N_idx : ℝ) by ring]
  have hbr_le : L ^ 2 * |2 * γ₁ - γs - (1 + (n : ℝ))| + 2 / (2 * γ₁) + 1 / (2 * γs) ≤
      (L ^ 2 * A_rate + 3 * L / (2 * Real.pi)) / Real.sqrt (N_idx : ℝ) := by
    have ha : L ^ 2 * |2 * γ₁ - γs - (1 + (n : ℝ))| ≤ L ^ 2 * R_gap :=
      mul_le_mul_of_nonneg_left hgap_le (sq_nonneg L)
    have hrew : L ^ 2 * R_gap + 3 * L / (2 * Real.pi * Real.sqrt (N_idx : ℝ)) =
        (L ^ 2 * A_rate + 3 * L / (2 * Real.pi)) / Real.sqrt (N_idx : ℝ) := by
      dsimp only [R_gap]; ring
    linarith only [ha, hinv_γ, hrew]
  have hexp_le : Real.exp ((1 + (n : ℝ) + |2 * γ₁ - γs - (1 + (n : ℝ))|) * L) ≤
      Real.exp (((n : ℝ) + 2) * L) :=
    Real.exp_le_exp.mpr (by nlinarith only [hgap_le, hRgap_le1, hL])
  have hfin_bd : 2 * M_a * L ^ 2 *
        (L ^ 2 * |2 * γ₁ - γs - (1 + (n : ℝ))| + 2 / (2 * γ₁) + 1 / (2 * γs)) *
        Real.exp ((1 + (n : ℝ) + |2 * γ₁ - γs - (1 + (n : ℝ))|) * L) ≤
      C_big / Real.sqrt (N_idx : ℝ) := by
    have hA_nn : 0 ≤ A_rate := by dsimp only [A_rate]; positivity
    have h1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hbr_le (by positivity : 0 ≤ 2 * M_a * L ^ 2))
      hexp_le (Real.exp_pos _).le (by positivity)
    exact h1.trans_eq (by dsimp only [C_big]; ring)
  exact (hrep.trans hfin_bd).trans hCb_le

private lemma west_zero_laplace_moment_of_equal_DtN
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {n p q : ℕ}
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∫ x in boxSetND b3 L, (a x - b x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2) = 0 := by
  set P : ℕ := p + 1
  set Q : ℕ := q + 1
  set F : R3 → ℝ := fun x => (a x - b x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))
  have hF_c : Continuous F := (ha_c.sub hb_c).mul
    (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))
  suffices hsin : ∫ x in boxSetND b3 L, F x *
      Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) = 0 by
    have hrew : (∫ x in boxSetND b3 L, (a x - b x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)) =
        (2 / L) * ∫ x in boxSetND b3 L, F x *
          Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      unfold dirSine1D; dsimp only [F, P, Q]; push_cast
      have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
      calc (a x - b x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            (Real.sqrt (2 / L) * Real.sin (Real.pi * ((p : ℝ) + 1) * (x 1 + L / 2) / L)) *
            (Real.sqrt (2 / L) * Real.sin (Real.pi * ((q : ℝ) + 1) * (x 2 + L / 2) / L))
          = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
            ((a x - b x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
              Real.sin (Real.pi * ((p : ℝ) + 1) * (x 1 + L / 2) / L) *
              Real.sin (Real.pi * ((q : ℝ) + 1) * (x 2 + L / 2) / L)) := by ring
        _ = _ := by rw [hsq]
    rw [hrew, hsin, mul_zero]
  set I_tgt : ℝ := ∫ x in boxSetND b3 L, F x *
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  by_contra hne
  have hI_pos : 0 < |I_tgt| := abs_pos.mpr hne
  set ε : ℝ := |I_tgt| / (8 * 16)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨R_rl, hRL⟩ := west_exists_bound_2d_sin_small hL hF_c hε_pos
  obtain ⟨N_idx, K, hN_ge_Rrl, hN1, hK1, hKN, h3N, hI_exp_le⟩ :=
    west_zero_evan_exp_integral_small (n := n) (P := P) (Q := Q) (R_min := R_rl + 1)
      hL hk hMa hε_pos ha_c hb_c ha_b hb_b hDtN
  set As : ℕ := N_idx + K + P
  set Bs : ℕ := N_idx + K + Q
  let g₁ : Fin 2 → ℕ := fun i => if i.1 = 0 then N_idx else K
  let g₂ : Fin 2 → ℕ := fun i => if i.1 = 0 then K else N_idx
  have hsum_g1 : (∑ i : Fin 2, g₁ i) = N_idx + K := by rw [Fin.sum_univ_two]; simp [g₁]
  have hsum_g2 : (∑ i : Fin 2, g₂ i) = N_idx + K := by rw [Fin.sum_univ_two]; simp [g₂]; omega
  let freq₁ : Fin 3 → ℕ := fun i => if h : i.1 < 2 then g₁ ⟨i.1, h⟩ else As
  let freq₂ : Fin 3 → ℕ := fun i => if h : i.1 < 2 then g₂ ⟨i.1, h⟩ else Bs
  set σ_res : Fin 3 → Bool := fun i => decide (i.1 < 2)
  set σ_neg : Fin 3 → Bool := fun i => decide (¬ (i.1 < 2))
  have ⟨hres_sum1, hneg_sum1, hres_prod1, hneg_prod1, hres_ne_neg, hspur1⟩ :=
    evan_transverse_sign_gap (m := 2) g₁
      (fun i => by fin_cases i <;> simp [g₁, hKN]) h3N hN1 (P := P)
  have ⟨hres_sum2, hneg_sum2, _, _, _, hspur2⟩ :=
    evan_transverse_sign_gap (m := 2) g₂
      (fun i => by fin_cases i <;> simp [g₂, hKN]) h3N hN1 (P := Q)
  let Ω₁ : (Fin 3 → Bool) → ℤ := fun σ =>
    ∑ i : Fin 3, (if σ i = true then (1 : ℤ) else -1) * (freq₁ i : ℤ)
  let Ω₂ : (Fin 3 → Bool) → ℤ := fun σ =>
    ∑ i : Fin 3, (if σ i = true then (1 : ℤ) else -1) * (freq₂ i : ℤ)
  have hΩ1_cast : ∀ σ, ((Ω₁ σ : ℤ) : ℝ) =
      ∑ i : Fin 3, boolSign (σ i) *
        (if h : i.1 < 2 then (g₁ ⟨i.1, h⟩ : ℝ) else (((∑ j : Fin 2, g₁ j) + P : ℕ) : ℝ)) :=
    fun σ => by
      dsimp only [Ω₁]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb : (if σ i = true then (1 : ℝ) else -1) = boolSign (σ i) := by
        cases σ i <;> simp [boolSign]
      rw [hb]; dsimp only [freq₁]
      by_cases hlt : i.1 < 2
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]; congr 2; dsimp only [As]
        rw [← Nat.cast_sum, ← Nat.cast_add, hsum_g1]
  have hΩ2_cast : ∀ σ, ((Ω₂ σ : ℤ) : ℝ) =
      ∑ i : Fin 3, boolSign (σ i) *
        (if h : i.1 < 2 then (g₂ ⟨i.1, h⟩ : ℝ) else (((∑ j : Fin 2, g₂ j) + Q : ℕ) : ℝ)) :=
    fun σ => by
      dsimp only [Ω₂]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb : (if σ i = true then (1 : ℝ) else -1) = boolSign (σ i) := by
        cases σ i <;> simp [boolSign]
      rw [hb]; dsimp only [freq₂]
      by_cases hlt : i.1 < 2
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]; congr 2; dsimp only [Bs]
        rw [← Nat.cast_sum, ← Nat.cast_add, hsum_g2]
  let Tpair : (Fin 3 → Bool) × (Fin 3 → Bool) → R3 → ℝ := fun ⟨σ₁, σ₂⟩ x =>
    (∏ i : Fin 3, boolSign (σ₁ i)) * (∏ i : Fin 3, boolSign (σ₂ i)) *
    (F x * Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L))
  have hH_prod : ∀ x : R3, F x *
      ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          ∏ i : Fin 2, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)) *
        (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
          ∏ i : Fin 2, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L))) =
      (1 / (64 : ℝ)) * ∑ p : (Fin 3 → Bool) × (Fin 3 → Bool), Tpair p x := by
    intro x
    have h1 := prod_sin_odd_eq 1 (fun i : Fin 3 => Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L)
    have h2 := prod_sin_odd_eq 1 (fun i : Fin 3 => Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L)
    have hH1_eq : Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
        ∏ i : Fin 2, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L) =
        ∏ i : Fin 3, Real.sin (Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L) := by
      rw [Fin.prod_univ_three, Fin.prod_univ_two]; simp [freq₁, g₁]; ring
    have hH2_eq : Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
        ∏ i : Fin 2, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L) =
        ∏ i : Fin 3, Real.sin (Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L) := by
      rw [Fin.prod_univ_three, Fin.prod_univ_two]; simp [freq₂, g₂]; ring
    have hsum1 : ∀ σ : Fin 3 → Bool,
        (∑ i : Fin 3, boolSign (σ i) * (Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L)) =
        Real.pi * (Ω₁ σ : ℝ) * (x 1 + L / 2) / L := fun σ => by
      have hΩ : (Ω₁ σ : ℝ) = ∑ i : Fin 3, boolSign (σ i) * (freq₁ i : ℝ) := by
        dsimp only [Ω₁]; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases σ i <;> simp [boolSign]
      rw [hΩ, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : ∀ σ : Fin 3 → Bool,
        (∑ i : Fin 3, boolSign (σ i) * (Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L)) =
        Real.pi * (Ω₂ σ : ℝ) * (x 2 + L / 2) / L := fun σ => by
      have hΩ : (Ω₂ σ : ℝ) = ∑ i : Fin 3, boolSign (σ i) * (freq₂ i : ℝ) := by
        dsimp only [Ω₂]; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases σ i <;> simp [boolSign]
      rw [hΩ, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hsum1] at h1; simp_rw [hsum2] at h2
    rw [hH1_eq, hH2_eq, h1, h2]
    have hconst : ((-1 : ℝ) ^ 1 / (2 : ℝ) ^ (2 * 1 + 1)) *
        ((-1 : ℝ) ^ 1 / (2 : ℝ) ^ (2 * 1 + 1)) = 1 / 64 := by norm_num
    rw [Fintype.sum_prod_type]
    have hmul_sum :
        (∑ σ₁ : Fin 3 → Bool, (∏ i, boolSign (σ₁ i)) *
          Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L)) *
        (∑ σ₂ : Fin 3 → Bool, (∏ i, boolSign (σ₂ i)) *
          Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) =
        ∑ σ₁ : Fin 3 → Bool, ∑ σ₂ : Fin 3 → Bool,
          ((∏ i, boolSign (σ₁ i)) * (∏ i, boolSign (σ₂ i))) *
          (Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ₂ _ => by ring
    calc F x * (((-1 : ℝ) ^ 1 / (2 : ℝ) ^ (2 * 1 + 1) * _) *
          ((-1 : ℝ) ^ 1 / (2 : ℝ) ^ (2 * 1 + 1) * _))
        = (((-1 : ℝ) ^ 1 / (2 : ℝ) ^ (2 * 1 + 1)) * ((-1 : ℝ) ^ 1 / (2 : ℝ) ^ (2 * 1 + 1))) *
          (F x * ((∑ σ₁, (∏ i, boolSign (σ₁ i)) *
            Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L)) *
          (∑ σ₂, (∏ i, boolSign (σ₂ i)) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)))) := by ring
      _ = (1 / 64) * ∑ σ₁, ∑ σ₂, Tpair (σ₁, σ₂) x := by
          rw [hconst, hmul_sum, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun σ₁ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ₂ _ => by dsimp only [Tpair]; ring
  have hiT : ∀ r ∈ (Finset.univ : Finset ((Fin 3 → Bool) × (Fin 3 → Bool))),
      IntegrableOn (Tpair r) (boxSetND b3 L) volume := fun ⟨σ₁, σ₂⟩ _ =>
    integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const.mul ((hF_c.mul
        (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
            continuous_const)).div_const L))).mul
        (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
            continuous_const)).div_const L))))
  let Rset : Finset ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
    {(σ_res, σ_res), (σ_res, σ_neg), (σ_neg, σ_res), (σ_neg, σ_neg)}
  have hR_val : ∀ r ∈ Rset, (∫ x in boxSetND b3 L, Tpair r x) = I_tgt := fun r hr => by
    have h1_res : (Ω₁ σ_res : ℝ) = -(P : ℝ) := (hΩ1_cast σ_res).trans hres_sum1
    have h1_neg : (Ω₁ σ_neg : ℝ) = (P : ℝ) := (hΩ1_cast σ_neg).trans hneg_sum1
    have h2_res : (Ω₂ σ_res : ℝ) = -(Q : ℝ) := (hΩ2_cast σ_res).trans hres_sum2
    have h2_neg : (Ω₂ σ_neg : ℝ) = (Q : ℝ) := (hΩ2_cast σ_neg).trans hneg_sum2
    have hprod_neg1 : (∏ i : Fin 3, boolSign (σ_neg i)) = 1 := by
      rw [hneg_prod1]; norm_num
    simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hres_prod1, h1_res, h2_res]
      have hs1 : Real.sin (Real.pi * -(P : ℝ) * (x 1 + L / 2) / L) =
          -Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) := by
        rw [show Real.pi * -(P : ℝ) * (x 1 + L / 2) / L =
          -(Real.pi * (P : ℝ) * (x 1 + L / 2) / L) by ring, Real.sin_neg]
      have hs2 : Real.sin (Real.pi * -(Q : ℝ) * (x 2 + L / 2) / L) =
          -Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
        rw [show Real.pi * -(Q : ℝ) * (x 2 + L / 2) / L =
          -(Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) by ring, Real.sin_neg]
      rw [hs1, hs2]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hres_prod1, hprod_neg1, h1_res, h2_neg]
      have hs1 : Real.sin (Real.pi * -(P : ℝ) * (x 1 + L / 2) / L) =
          -Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) := by
        rw [show Real.pi * -(P : ℝ) * (x 1 + L / 2) / L =
          -(Real.pi * (P : ℝ) * (x 1 + L / 2) / L) by ring, Real.sin_neg]
      rw [hs1]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hres_prod1, hprod_neg1, h1_neg, h2_res]
      have hs2 : Real.sin (Real.pi * -(Q : ℝ) * (x 2 + L / 2) / L) =
          -Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
        rw [show Real.pi * -(Q : ℝ) * (x 2 + L / 2) / L =
          -(Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) by ring, Real.sin_neg]
      rw [hs2]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hprod_neg1, h1_neg, h2_neg]; ring
  have hR_card : Rset.card = 4 := by
    have h12 : (σ_res, σ_res) ≠ (σ_res, σ_neg) := fun h => hres_ne_neg (Prod.mk.inj h).2
    have h13 : (σ_res, σ_res) ≠ (σ_neg, σ_res) := fun h => hres_ne_neg (Prod.mk.inj h).1
    have h14 : (σ_res, σ_res) ≠ (σ_neg, σ_neg) := fun h => hres_ne_neg (Prod.mk.inj h).1
    have h23 : (σ_res, σ_neg) ≠ (σ_neg, σ_res) := fun h => hres_ne_neg (Prod.mk.inj h).1
    have h24 : (σ_res, σ_neg) ≠ (σ_neg, σ_neg) := fun h => hres_ne_neg (Prod.mk.inj h).1
    have h34 : (σ_neg, σ_res) ≠ (σ_neg, σ_neg) := fun h => hres_ne_neg (Prod.mk.inj h).2
    dsimp only [Rset]; simp [h12, h13, h14, h23, h24, h34]
  have hnonR_bd : ∀ r ∈ Finset.univ \ Rset, |∫ x in boxSetND b3 L, Tpair r x| ≤ ε := by
    rintro ⟨σ₁, σ₂⟩ hr
    have hnot : (σ₁, σ₂) ∉ Rset := (Finset.mem_sdiff.mp hr).2
    have hprod1_abs : |∏ i : Fin 3, boolSign (σ₁ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign (σ₁ i)
    have hprod2_abs : |∏ i : Fin 3, boolSign (σ₂ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign (σ₂ i)
    have hstrip : |∫ x in boxSetND b3 L, Tpair (σ₁, σ₂) x| =
        |∫ x in boxSetND b3 L, F x *
          Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)| := by
      dsimp only [Tpair]
      rw [integral_const_mul, abs_mul, abs_mul, hprod1_abs, hprod2_abs, one_mul, one_mul]
    rw [hstrip]
    by_cases h0 : Ω₁ σ₁ = 0 ∨ Ω₂ σ₂ = 0
    · rcases h0 with h0 | h0
      · simp [h0, hε_pos.le]
      · simp [h0, hε_pos.le]
    · push Not at h0
      set a₀ : ℕ := (Ω₁ σ₁).natAbs - 1
      set b₀ : ℕ := (Ω₂ σ₂).natAbs - 1
      have hmax : R_rl ≤ max a₀ b₀ := by
        have hbad : (σ₁ ≠ σ_res ∧ σ₁ ≠ σ_neg) ∨ (σ₂ ≠ σ_res ∧ σ₂ ≠ σ_neg) := by
          by_cases h1r : σ₁ = σ_res
          · subst h1r
            have h2r : σ₂ ≠ σ_res := fun h => hnot (by subst h; simp [Rset])
            have h2n : σ₂ ≠ σ_neg := fun h => hnot (by subst h; simp [Rset])
            exact Or.inr ⟨h2r, h2n⟩
          · by_cases h1n : σ₁ = σ_neg
            · subst h1n
              have h2r : σ₂ ≠ σ_res := fun h => hnot (by subst h; simp [Rset])
              have h2n : σ₂ ≠ σ_neg := fun h => hnot (by subst h; simp [Rset])
              exact Or.inr ⟨h2r, h2n⟩
            · exact Or.inl ⟨h1r, h1n⟩
        rcases hbad with ⟨h1r, h1n⟩ | ⟨h2r, h2n⟩
        · have hg := hspur1 σ₁ h1r h1n
          rw [← hΩ1_cast σ₁] at hg
          have hna : N_idx ≤ (Ω₁ σ₁).natAbs := by
            have : (N_idx : ℝ) ≤ ((Ω₁ σ₁).natAbs : ℝ) := by
              have hcast : ((Ω₁ σ₁).natAbs : ℝ) = |(Ω₁ σ₁ : ℝ)| := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rwa [hcast]
            exact_mod_cast this
          have : R_rl ≤ a₀ := by omega
          exact this.trans (le_max_left _ _)
        · have hg := hspur2 σ₂ h2r h2n
          rw [← hΩ2_cast σ₂] at hg
          have hnb : N_idx ≤ (Ω₂ σ₂).natAbs := by
            have : (N_idx : ℝ) ≤ ((Ω₂ σ₂).natAbs : ℝ) := by
              have hcast : ((Ω₂ σ₂).natAbs : ℝ) = |(Ω₂ σ₂ : ℝ)| := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rwa [hcast]
            exact_mod_cast this
          have : R_rl ≤ b₀ := by omega
          exact this.trans (le_max_right _ _)
      have habs_sin : |∫ x in boxSetND b3 L, F x *
            Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)| =
          |∫ x in boxSetND b3 L, F x *
            Real.sin (Real.pi * ((a₀ : ℝ) + 1) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * ((b₀ : ℝ) + 1) * (x 2 + L / 2) / L)| := by
        have h1 : ∀ z : ℤ, z ≠ 0 → ∃ s : ℝ, |s| = 1 ∧
            ∀ θ : ℝ, Real.sin (Real.pi * (z : ℝ) * θ / L) =
              s * Real.sin (Real.pi * (((z.natAbs - 1 : ℕ) : ℝ) + 1) * θ / L) := fun z hz => by
          have hna : (((z.natAbs - 1 : ℕ) : ℝ) + 1) = (z.natAbs : ℝ) := by
            have : 1 ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)
            exact_mod_cast (by omega : z.natAbs - 1 + 1 = z.natAbs)
          rw [hna]
          rcases Int.natAbs_eq z with hpos | hneg
          · refine ⟨1, by norm_num, fun θ => by
              have hzr : (z : ℝ) = (z.natAbs : ℝ) :=
                (congrArg (Int.cast : ℤ → ℝ) hpos).trans (Int.cast_natCast _)
              rw [one_mul, hzr]⟩
          · refine ⟨-1, by norm_num, fun θ => ?_⟩
            have hzr : (z : ℝ) = -(z.natAbs : ℝ) :=
              (congrArg (Int.cast : ℤ → ℝ) hneg).trans (by rw [Int.cast_neg, Int.cast_natCast])
            rw [hzr, show Real.pi * -(z.natAbs : ℝ) * θ / L =
              -(Real.pi * (z.natAbs : ℝ) * θ / L) by ring, Real.sin_neg]; ring
        obtain ⟨s₁, hs1, hsin1⟩ := h1 (Ω₁ σ₁) h0.1
        obtain ⟨s₂, hs2, hsin2⟩ := h1 (Ω₂ σ₂) h0.2
        have hrew : (∫ x in boxSetND b3 L, F x *
            Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) =
            (s₁ * s₂) * (∫ x in boxSetND b3 L, F x *
              Real.sin (Real.pi * ((a₀ : ℝ) + 1) * (x 1 + L / 2) / L) *
              Real.sin (Real.pi * ((b₀ : ℝ) + 1) * (x 2 + L / 2) / L)) := by
          rw [← integral_const_mul]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [hsin1, hsin2]; ring
        rw [hrew, abs_mul, abs_mul, hs1, hs2, one_mul, one_mul]
      rw [habs_sin]
      exact hRL a₀ b₀ hmax
  have hsum_eq : (∫ x in boxSetND b3 L, F x *
      ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          ∏ i : Fin 2, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)) *
        (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
          ∏ i : Fin 2, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)))) =
      (1 / (64 : ℝ)) * (4 * I_tgt +
        ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x) := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hH_prod), integral_const_mul,
      sl_integral_finset_sum Finset.univ (f := Tpair) hiT]
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ Rset), add_comm]
    congr 1
    rw [Finset.sum_congr rfl hR_val, Finset.sum_const, hR_card, nsmul_eq_mul]; norm_num
  have hcard_sdiff : ((Finset.univ \ Rset).card : ℝ) ≤ 64 := by
    have hle : (Finset.univ \ Rset).card ≤
        Fintype.card ((Fin 3 → Bool) × (Fin 3 → Bool)) := Finset.card_le_univ _
    have hcard_eq : Fintype.card ((Fin 3 → Bool) × (Fin 3 → Bool)) = 64 := by
      simp [Fintype.card_prod, Fintype.card_bool]
    rw [hcard_eq] at hle; exact_mod_cast hle
  have hrem_bd : |∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| ≤ 64 * ε := by
    calc _ ≤ ∑ r ∈ Finset.univ \ Rset, |∫ x in boxSetND b3 L, Tpair r x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.univ \ Rset, ε := Finset.sum_le_sum hnonR_bd
      _ = ((Finset.univ \ Rset).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 * ε := mul_le_mul_of_nonneg_right hcard_sdiff hε_pos.le
  dsimp only [F] at hsum_eq
  dsimp only at hI_exp_le
  rw [hsum_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 64)] at hI_exp_le
  have h1 : |4 * I_tgt + ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| ≤ 64 * ε := by
    linarith only [hI_exp_le]
  have htri : |4 * I_tgt| ≤
      |4 * I_tgt + ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| +
      |∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| := by
    set S := ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x
    calc |4 * I_tgt| = |(4 * I_tgt + S) + (-S)| := by congr 1; ring
      _ ≤ |4 * I_tgt + S| + |-S| := abs_add_le _ _
      _ = |4 * I_tgt + S| + |S| := by rw [abs_neg]
  have h4I : 4 * |I_tgt| ≤ 128 * ε := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    linarith only [h1, hrem_bd, htri]
  have h4I_gt : 128 * ε < 4 * |I_tgt| := by dsimp only [ε]; linarith only [hI_pos]
  linarith only [h4I, h4I_gt]

private lemma west_eq_zero_on_closedBox3_of_boxIntegral_sq_eq_zero {L : ℝ} (hL : 0 < L)
    {f : R3 → ℝ} (hf : Continuous f)
    (hsq : (∫ x in boxSetND b3 L, f x ^ 2) = 0) :
    ∀ x ∈ closedBox3 L, f x = 0 := by
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrableOn_boxSetND_of_continuousR b3 L (hf.pow 2))).mp hsq
  have hae0 : ∀ᵐ x ∂volume.restrict (boxSetND b3 L), f x = 0 :=
    hae.mono fun x hx => sq_eq_zero_iff.mp hx
  refine eq_zero_on_closedBox3_of_boxFourier_eq_zero hL hf fun ξ => ?_
  exact MeasureTheory.integral_eq_zero_of_ae (hae0.mono fun x hx => by simp [hx])

/-- **HEADLINE THEOREM 4 (Zero-`C¹` Disjoint-Face `F_+ × F_-` 3D Westervelt Uniqueness, ANY
Single Spectral-Gap Wavenumber `k > 0`):**
Assuming ONLY `Continuous a` and `Continuous b` (**zero `C¹` regularity!**) and ANY single
spectral-gap wavenumber `k > 0` (even below the first waveguide cutoff `k < π / L`!), if two
Westervelt ultrasound media `a, b` have identical weak-`H¹` DtN maps restricted to the **disjoint
opposite faces `F_+ × F_-`**, then `a x = b x` for EVERY `x ∈ closedBox3 L`! -/
theorem disjointFace_westervelt_uniqueness_3D
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {a b : R3 → ℝ} (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_b : ∀ x ∈ closedBox3 L, |a x| ≤ M_a) (hb_b : ∀ x ∈ closedBox3 L, |b x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius L M_a k),
      weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, a x = b x := by
  set W : R3 → ℝ := fun x => a x - b x
  have hW_c : Continuous W := ha_c.sub hb_c
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b x hx, hb_b x hx])
  have hcoeff_zero : ∀ idx : Fin 3 → ℕ, dirSineCoeff L W idx = 0 := fun idx => by
    set m₀ := idx 0; set p := idx 1; set q := idx 2
    have hidx : idx = ![m₀, p, q] := by ext j; fin_cases j <;> rfl
    rw [hidx]
    have hmom0 : ∀ n : ℕ, (∫ x in boxSetND b3 L, W x *
        Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)) = 0 := fun n =>
      west_zero_laplace_moment_of_equal_DtN hL hk hMa ha_c hb_c ha_b hb_b hDtN
    by_contra hne
    set C_b : ℝ := 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
      Real.sqrt (2 / L) *
      ((Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2)
    have hCb_nn : 0 ≤ C_b := by
      have : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
      dsimp only [C_b]; positivity
    set K : ℕ := Nat.ceil (C_b / |dirSineCoeff L W ![m₀, p, q]|) + 2
    have hK2 : 2 ≤ K := by omega
    have hbd := abs_dirSineCoeff_le_of_laplace_moments hL (by positivity : 0 ≤ 2 * M_a)
      le_rfl hW_c hW_b m₀ p q K hK2 (fun n _ => by rw [hmom0 n, abs_zero]; simp)
    simp only [zero_mul, add_zero] at hbd
    have hK_gt : C_b / |dirSineCoeff L W ![m₀, p, q]| < 8 * (K : ℝ) := by
      have hc := Nat.le_ceil (C_b / |dirSineCoeff L W ![m₀, p, q]|)
      have hK_ge : (Nat.ceil (C_b / |dirSineCoeff L W ![m₀, p, q]|) : ℝ) + 2 ≤ (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (C_b / |dirSineCoeff L W ![m₀, p, q]|) + 2 ≤ K)
      have hnn : 0 ≤ C_b / |dirSineCoeff L W ![m₀, p, q]| := div_nonneg hCb_nn (abs_nonneg _)
      linarith
    have hlt : C_b / (8 * (K : ℝ)) < |dirSineCoeff L W ![m₀, p, q]| := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (K : ℝ))]
      have := (div_lt_iff₀ (abs_pos.mpr hne)).mp hK_gt
      linarith
    exact not_lt_of_ge hbd hlt
  have hpars := dirSine3D_bessel hL hW_c
  have hzero : (fun n : Fin 3 → ℕ => dirSineCoeff L W n ^ 2) = fun _ => 0 :=
    funext fun n => by rw [hcoeff_zero n]; ring
  rw [hzero] at hpars
  have hsq_zero : ∫ x in boxSetND b3 L, W x ^ 2 = 0 := hpars.unique hasSum_zero
  intro x hx
  have h0 := west_eq_zero_on_closedBox3_of_boxIntegral_sq_eq_zero hL hW_c hsq_zero x hx
  dsimp only [W] at h0; linarith

/-- **HEADLINE THEOREM 5 (Concrete Non-Vacuous 3D Disjoint-Face Westervelt Ultrasound Witness,
ALL `M : ℕ`):**
For EVERY `M : ℕ`, at the unbounded spectral-gap wavenumber `k_M = halfIntWavenumber 1 M ≥ π √M`
on `Q_1`, comparing `a = slBump3D` against `b = 0`:
1. `π √M ≤ k_M`, `a 0 = 1`, `b 0 = 0`, and exact physical Westervelt PDE equivalence
   `-(1 - a u) Δu - k² u = 0 ↔ -helmOpR k u + westerveltNonlin k a u = 0` whenever `|a u| < 1`;
2. There exists a nonzero `C²` top-face-supported boundary datum `g` (`VanishesOffTopFace 1 g`)
   admitting a realizable weak `H¹(Q_1) ∩ C(closedBox3 1)` Westervelt solution with uniform
   ellipticity `1 - a u ≥ 1 / 2` and full weak-`H¹` uniqueness;
3. The two ultrasound media produce **DISTINCT** weak `H¹` Westervelt DtN maps restricted to the
   **disjoint opposite faces `F_+ × F_-`** at EVERY `k_M`! -/
theorem concrete_disjointFace_westervelt_ultrasound_witness_3D (M : ℕ) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let k : ℝ := halfIntWavenumber 1 M
    let hk : IsHelmholtzSpectralGap 1 k := isHelmholtzSpectralGap_halfIntWavenumber hL M
    let hMa : (0 : ℝ) ≤ 1 := by norm_num
    let a : R3 → ℝ := slBump3D
    let b : R3 → ℝ := fun _ => 0
    let ha_c : Continuous a := slBump3D_contDiff.continuous
    let hb_c : Continuous b := continuous_const
    let ha_b : ∀ x ∈ closedBox3 1, |a x| ≤ 1 := fun x _ => by
      dsimp only [a]; unfold slBump3D
      have h0 : 0 ≤ slBump1D (x 0) := slBump1D.nonneg
      have h1 : 0 ≤ slBump1D (x 1) := slBump1D.nonneg
      have h2 : 0 ≤ slBump1D (x 2) := slBump1D.nonneg
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul slBump1D.le_one slBump1D.le_one h1 zero_le_one)
        slBump1D.le_one h2 (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
    let hb_b : ∀ x ∈ closedBox3 1, |b x| ≤ 1 := fun _ _ => by simp [b]
    ((Real.pi * Real.sqrt (M : ℝ) ≤ k ∧ a 0 = 1 ∧ b 0 = 0) ∧
      (∀ (u : R3 → ℝ) (x : R3), |a x * u x| < 1 →
        (-(1 - a x * u x) * laplacianR u x - k ^ 2 * u x = 0 ↔
          -helmOpR k u x + westerveltNonlin k a u x = 0))) ∧
    (∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      VanishesOffTopFace 1 g ∧
      ∃ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius 1 1 k),
        weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm -
          embH1 1 hL g (hg.of_le (by norm_num)) ∈ H10Box3 1 hL ∧
        (∀ x : closedBox3 1,
          1 / 2 ≤ 1 - a x.1 * weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm x) ∧
        ∀ (w : H1Box3 1) (v : C(closedBox3 1, ℝ)),
          ‖v‖ ≤ 2 * westerveltRadius 1 1 k →
          w - embH1 1 hL g (hg.of_le (by norm_num)) ∈ H10Box3 1 hL →
          h1ValLp 1 w =
            (memLp_two_μBox3_of_continuous 1 (continuous_extBox3 hL v)).toLp (extBox3 hL v) →
          (∀ (hv_bd : ‖v‖ ≤ 2 * westerveltRadius 1 1 k) (φ : H10Box3 1 hL),
            ⟪h1GradLp 1 w, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 w, h1ValLp 1 φ.1⟫_ℝ +
              ⟪(memLp_two_μBox3_of_continuous 1
                (continuous_westerveltNonlinExt hL hMa (westerveltRadius_pos hMa hk.1.le).le
                  (westerveltRadius_two_mul_Ma_le_half hMa hk.1.le) ha_c ha_b hv_bd)).toLp
                (westerveltNonlinExt hL k ha_c v), h1ValLp 1 φ.1⟫_ℝ = 0) →
          v = weakWesterveltSolC hL hk hMa ha_c ha_b hg hsm ∧
          w = weakWesterveltSolH1 hL hk hMa ha_c ha_b hg hsm) ∧
    (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace 1 g ∧ VanishesOffBotFace 1 h ∧
      ∃ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ westerveltRadius 1 1 k),
        weakWesterveltDtN hL hk hMa ha_c ha_b hg hsm
            (embH1 1 hL h (hh.of_le (by norm_num))) ≠
          weakWesterveltDtN hL hk hMa hb_c hb_b hg hsm
            (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL k hk hMa a b ha_c hb_c ha_b hb_b
  have hb0 : slBump1D 0 = 1 := slBump1D.one_of_mem_closedBall (by simp [slBump1D])
  have hw0 : slBump3D 0 = 1 := by
    unfold slBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
  have hk_ge : Real.pi * Real.sqrt (M : ℝ) ≤ k := by
    simpa [k] using halfIntWavenumber_ge_sqrt hL M
  refine ⟨⟨⟨hk_ge, hw0, rfl⟩, fun u x hlt =>
    westervelt_pde_iff_rational_helmholtz (by linarith [(abs_lt.mp hlt).2])⟩, ?_, ?_⟩
  · set n_f : ℕ := 2 * M + 2
    set g₀ : R3 → ℝ := topFaceHelmEvan 1 k n_f n_f
    have hg0_cd : ContDiff ℝ 2 g₀ := contDiff_topFaceHelmEvan 1 k n_f n_f
    have hg0_top : VanishesOffTopFace 1 g₀ := topFaceHelmEvan_vanishesOffTopFace hL n_f n_f
    set M₀ : ℝ := ‖weakHelmLiftCB hL hk g₀ hg0_cd‖
    set R₀ : ℝ := westerveltRadius 1 1 k
    have hR₀_pos : 0 < R₀ := westerveltRadius_pos hMa hk.1.le
    set c : ℝ := R₀ / (M₀ + 1)
    have hc_pos : 0 < c :=
      div_pos hR₀_pos (by linarith [norm_nonneg (weakHelmLiftCB hL hk g₀ hg0_cd)])
    have hgc : ContDiff ℝ 2 (fun x : R3 => c * g₀ x) := contDiff_const.mul hg0_cd
    have hgc_top : VanishesOffTopFace 1 (fun x : R3 => c * g₀ x) := fun y hy => by
      dsimp only; rw [hg0_top y hy, mul_zero]
    have hsm : ‖weakHelmLiftCB hL hk (fun x : R3 => c * g₀ x) hgc‖ ≤ R₀ := by
      have hscale : weakHelmLiftCB hL hk (fun x : R3 => c * g₀ x) hgc =
          c • weakHelmLiftCB hL hk g₀ hg0_cd := by
        ext x
        simp only [weakHelmLiftCB, ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, weakHelmLiftC]
        have hop : helmOpR k (fun y : R3 => c * g₀ y) = fun y => c * helmOpR k g₀ y :=
          funext fun y => dfWest_helmOpR_smul c hg0_cd y
        rw [hop, helmGreenC_smul]; ring
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c, M₀]
      have hM_nn : 0 ≤ ‖weakHelmLiftCB hL hk g₀ hg0_cd‖ := norm_nonneg _
      have hle : R₀ / (‖weakHelmLiftCB hL hk g₀ hg0_cd‖ + 1) *
            ‖weakHelmLiftCB hL hk g₀ hg0_cd‖ ≤
          R₀ / (‖weakHelmLiftCB hL hk g₀ hg0_cd‖ + 1) *
            (‖weakHelmLiftCB hL hk g₀ hg0_cd‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hR₀_pos.le (by linarith))
      rwa [div_mul_cancel₀ _
        (by linarith : ‖weakHelmLiftCB hL hk g₀ hg0_cd‖ + 1 ≠ 0)] at hle
    exact ⟨fun x => c * g₀ x, hgc, hgc_top, hsm,
      weakWesterveltSolH1_sub_mem hL hk hMa ha_c ha_b hgc hsm,
      fun x => weakWesterveltSolC_denom_ge_half hL hk hMa ha_c ha_b hgc hsm x,
      fun w v hv hw_tr hw_val hw_pde =>
        weakWesterveltSolH1_unique_of_weak_pde hL hk hMa ha_c ha_b hgc hsm hv hw_tr hw_val
          (hw_pde hv)⟩
  · by_contra hall
    push Not at hall
    have huniq := disjointFace_westervelt_uniqueness_3D hL hk hMa ha_c hb_c ha_b hb_b hall
    have h0_mem : (0 : R3) ∈ closedBox3 1 :=
      boxSetND_subset_closedBox3 1 (fun j => by simp [b3]; norm_num)
    have h0_eq := huniq 0 h0_mem
    simp [a, b, hw0] at h0_eq

end MathlibExt.Analysis.Scattering.DisjointFaceWesterveltHelmholtzIncreasingStability3D
