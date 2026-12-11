/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.NearTangencyShells
public import MathlibExt.Geometry.PeriodicApproximation
public import WantedExt.Geometry.SpherePackingDensityFourBridge

/-!
# The de Laat–Oliveira–Vallentin bound in dimension four, from a certificate and the caps

Source: D. de Laat, F. M. de Oliveira Filho and F. Vallentin, *Upper bounds for packings of
spheres of several radii*, Forum of Mathematics, Sigma 2 (2014), DOI 10.1017/fms.2014.24,
arXiv:1206.2608, Section 1.4, Theorem 1.4 and Table 1.

`NearTangencyShells.upperDensity_le_of_dlov` is dLOV Theorem 1.4 for periodic packings of any
radius. This file rescales it to unit minimal distance and joins it to periodic approximation and
to the statement `upperBound_dLOV2014` of `SpherePackingDensityFourWanted`:

* `DLOVCert4 ε y U δ`: an auxiliary function at unit minimal distance with shell weights `y` at
  radii `1 + εᵢ`, whose value `Re f(0) + ∑ᵢ yᵢ Uᵢ` is at most `16δ · Re 𝓕 f(0)`. A named
  statement (the exact certificate is a later rung), not proved here.
* `spherePackingDensity4_le_of_dlovCert`: caps `NearTangencyCap4 εᵢ Uᵢ` and `DLOVCert4 ε y U δ`
  give `Δ₄ ≤ (π²/2) · δ`.
* `upperBound_dLOV2014_of`, `upperBound_dLOV2014_of_sphericalCode`: the Table 1 bound
  `δ₄ ≤ 0.130587` from a certificate at `δ = 0.130587` and the caps, or from spherical-code bounds
  on `S³` in place of the caps.
* `dlovCert4_of_cohnElkiesCert`: with no shells the certificate is `CohnElkiesCert4`, so the named
  statement is not vacuous; `upperBound_CE2003_new_via_dlov` re-derives the CE2003 bound this way.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Filter
open MathlibExt.Analysis.Fourier.CohnElkiesLP MathlibExt.Geometry.NearTangencyShells
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open WantedExt.Geometry.SpherePackingDensityFourBridge
open scoped FourierTransform SchwartzMap

noncomputable section

namespace WantedExt.Geometry.SpherePackingDensityFourDLOV

/-- **dLOV certificate in dimension four at unit distance.** For shell parameters `εᵢ`, weights
`yᵢ`, caps `Uᵢ` and a real `δ`, there is a Schwartz function `f : ℝ⁴ → ℂ` with
`Re f(w) ≤ ∑_{i : ‖w‖ < 1+εᵢ} yᵢ` whenever `‖w‖ ≥ 1` (so `Re f ≤ 0` beyond the last shell),
`Re 𝓕 f ≥ 0`, `Re 𝓕 f(0) > 0`, and `Re f(0) + ∑ᵢ yᵢ Uᵢ ≤ 16δ · Re 𝓕 f(0)`.

Source: dLOV2014 Theorem 1.4, with the LP over the shell counts replaced by its dual
(`NearTangencyShells.sum_eta_mul_le`), and Table 1 (centre-density column). -/
def DLOVCert4 {m : ℕ} (ε y : Fin m → ℝ) (U : Fin m → ℕ) (δ : ℝ) : Prop :=
  ∃ f : 𝓢(Space, ℂ),
    (∀ w : Space, 1 ≤ ‖w‖ →
      (f w).re ≤ ∑ i ∈ Finset.univ.filter (fun i => ‖w‖ < 1 + ε i), y i) ∧
    (∀ ξ : Space, 0 ≤ (𝓕 (⇑f) ξ).re) ∧ 0 < (𝓕 (⇑f) 0).re ∧
      (f 0).re + ∑ i, y i * (U i : ℝ) ≤ 16 * δ * (𝓕 (⇑f) 0).re

/-- **A unit-distance dLOV certificate bounds every periodic packing.** Under the caps
`NearTangencyCap4 εᵢ Uᵢ` and weights `yᵢ ≥ 0`, a witness of `DLOVCert4 ε y U δ` bounds the upper
density of every periodic packing in `ℝ⁴` by `(π²/2) · δ`. The certificate is rescaled to minimal
distance `2ρ`. -/
theorem upperDensity_le_of_dlovCert {m : ℕ} {ε y : Fin m → ℝ} {U : Fin m → ℕ} {δ : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hcap : ∀ i, NearTangencyCap4 (ε i) (U i))
    (hcert : DLOVCert4 ε y U δ) {P : Packing} (hP : P.IsPeriodic) :
    upperDensity P ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) := by
  rcases P.centers.eq_empty_or_nonempty with hemp | hne
  · rw [upperDensity_eq_zero_of_centers_eq_empty hemp]; exact zero_le
  obtain ⟨f, hf, hFf, hF0, hratio⟩ := hcert
  set ρ := P.radius with hρdef
  have hρ : 0 < ρ := P.radius_pos
  have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
  have hs : (2 * ρ)⁻¹ ≠ 0 := inv_ne_zero h2ρ.ne'
  set A := scaleEquiv (2 * ρ)⁻¹ hs
  set g : 𝓢(Space, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hg : ∀ x, g x = f ((2 * ρ)⁻¹ • x) := fun x => rfl
  have hdet : latticeDet A = ((2 * ρ) ^ 4)⁻¹ := by
    rw [latticeDet_scaleEquiv, abs_inv, abs_of_pos (by positivity), inv_pow]
  have hFg : ∀ ξ, 𝓕 (⇑g) ξ = ((2 * ρ) ^ 4 : ℝ) • 𝓕 (⇑f) (dualMap A ξ) := fun ξ => by
    have h := fourier_comp_continuousLinearEquiv A (⇑f) ξ
    rw [hdet, inv_inv] at h
    exact h
  have hFg_re : ∀ ξ, (𝓕 (⇑g) ξ).re = (2 * ρ) ^ 4 * (𝓕 (⇑f) (dualMap A ξ)).re := fun ξ => by
    rw [hFg, Complex.real_smul, Complex.re_ofReal_mul]
  have hdual0 : dualMap A 0 = 0 := map_zero _
  have hnorm : ∀ z : Space, ‖(2 * ρ)⁻¹ • z‖ = ‖z‖ / (2 * ρ) := fun z => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2ρ, inv_mul_eq_div]
  -- the shell conditions for `g` at minimal distance `2ρ`
  have hg_shell : ∀ z, 2 * P.radius ≤ ‖z‖ →
      (g z).re ≤ ∑ i ∈ Finset.univ.filter (fun i => ‖z‖ < 2 * P.radius * (1 + ε i)), y i := by
    intro z hz
    rw [hg]
    have h1 : 1 ≤ ‖(2 * ρ)⁻¹ • z‖ := by rw [hnorm, le_div_iff₀ h2ρ, one_mul]; exact hz
    refine (hf _ h1).trans (le_of_eq ?_)
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [hnorm, div_lt_iff₀ h2ρ, mul_comm]
  have hg_F : ∀ ξ, 0 ≤ (𝓕 (⇑g) ξ).re := fun ξ => by
    rw [hFg_re]; exact mul_nonneg (by positivity) (hFf _)
  have hg_F0 : 0 < (𝓕 (⇑g) 0).re := by
    rw [hFg_re, hdual0]; exact mul_pos (by positivity) hF0
  refine (upperDensity_le_of_dlov hP hne ε y U hcap hy g hg_shell hg_F hg_F0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  -- arithmetic: `vol(B_ρ) · M / ((2ρ)⁴ 𝓕 f(0)) ≤ (π²/2) δ`
  have hvol : (volume (ball (0 : Space) ρ)).toReal = ρ ^ 4 * (Real.pi ^ 2 / 2) := by
    rw [Measure.addHaar_ball _ _ hρ.le, finrank_euclideanSpace, Fintype.card_fin]
    have h1 := unitBallVolume4_eq
    rw [unitBallVolume4] at h1
    rw [h1, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [hFg_re, hdual0, hg 0, smul_zero, hvol, div_le_iff₀ (mul_pos (by positivity) hF0)]
  have key : ρ ^ 4 * (Real.pi ^ 2 / 2) * ((f 0).re + ∑ i, y i * (U i : ℝ)) ≤
      ρ ^ 4 * (Real.pi ^ 2 / 2) * (16 * δ * (𝓕 (⇑f) 0).re) :=
    mul_le_mul_of_nonneg_left hratio (by positivity)
  calc ρ ^ 4 * (Real.pi ^ 2 / 2) * ((f 0).re + ∑ i, y i * (U i : ℝ))
      ≤ ρ ^ 4 * (Real.pi ^ 2 / 2) * (16 * δ * (𝓕 (⇑f) 0).re) := key
    _ = Real.pi ^ 2 / 2 * δ * ((2 * ρ) ^ 4 * (𝓕 (⇑f) 0).re) := by ring

/-- **The density of `ℝ⁴` from a dLOV certificate and the caps.** If `yᵢ ≥ 0`, the caps
`NearTangencyCap4 εᵢ Uᵢ` hold and `DLOVCert4 ε y U δ` holds, then `Δ₄ ≤ (π²/2) · δ`. Periodic
approximation (`periodicApproximation_wanted`) carries the periodic bound to `Δ₄`. -/
theorem spherePackingDensity4_le_of_dlovCert {m : ℕ} {ε y : Fin m → ℝ} {U : Fin m → ℕ}
    {δ : ℝ} (hy : ∀ i, 0 ≤ y i) (hcap : ∀ i, NearTangencyCap4 (ε i) (U i))
    (hcert : DLOVCert4 ε y U δ) :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) := by
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  obtain ⟨P, hP, hle⟩ := periodicApproximation_wanted e he
  calc spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal e := hle
    _ ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) + ENNReal.ofReal e := by
        gcongr; exact upperDensity_le_of_dlovCert hy hcap hcert hP
    _ = ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) + e := by rw [ENNReal.ofReal_coe_nnreal]

/-- **dLOV bound `δ₄ ≤ 0.130587`, from a certificate and the caps.** The statement
`upperBound_dLOV2014` of the Wanted file, from `DLOVCert4 ε y U (130587 / 1000000)` with weights
`yᵢ ≥ 0` and the near-tangency caps `NearTangencyCap4 εᵢ Uᵢ`. -/
theorem upperBound_dLOV2014_of {m : ℕ} (ε y : Fin m → ℝ) (U : Fin m → ℕ)
    (hy : ∀ i, 0 ≤ y i) (hcap : ∀ i, NearTangencyCap4 (ε i) (U i))
    (hcert : DLOVCert4 ε y U (130587 / 1000000)) : upperBound_dLOV2014 :=
  spherePackingDensity4_le_of_dlovCert hy hcap hcert

/-- **dLOV bound `δ₄ ≤ 0.130587`, from a certificate and spherical codes on `S³`.** As
`upperBound_dLOV2014_of`, with each cap replaced by the spherical-code bound
`SphericalCodeBound4 (1 − 1/(2(1+εᵢ)²)) Uᵢ` (`nearTangencyCap4_of_sphericalCode`), for shells with
`0 ≤ εᵢ` and `(1+εᵢ)² ≤ 2 + εᵢ`. -/
theorem upperBound_dLOV2014_of_sphericalCode {m : ℕ} (ε y : Fin m → ℝ) (U : Fin m → ℕ)
    (hε : ∀ i, 0 ≤ ε i) (hφ : ∀ i, (1 + ε i) ^ 2 ≤ 2 + ε i) (hy : ∀ i, 0 ≤ y i)
    (hsc : ∀ i, SphericalCodeBound4 (1 - 1 / (2 * (1 + ε i) ^ 2)) (U i))
    (hcert : DLOVCert4 ε y U (130587 / 1000000)) : upperBound_dLOV2014 :=
  upperBound_dLOV2014_of ε y U hy
    (fun i => nearTangencyCap4_of_sphericalCode (hε i) (hφ i) (hsc i)) hcert

/-- **With no shells the dLOV certificate is the Cohn–Elkies certificate.** -/
theorem dlovCert4_of_cohnElkiesCert {δ : ℝ} (h : CohnElkiesCert4 δ) :
    DLOVCert4 (m := 0) Fin.elim0 Fin.elim0 Fin.elim0 δ := by
  obtain ⟨f, hf, hFf, hF0, hratio⟩ := h
  exact ⟨f, fun w hw => by simpa using hf w hw, hFf, hF0, by simpa using hratio⟩

/-- **The CE2003 bound through the dLOV route.** With no shells, `upperBound_CE2003_new` follows
from `CohnElkiesCert4 (13126 / 100000)` by `spherePackingDensity4_le_of_dlovCert`. -/
theorem upperBound_CE2003_new_via_dlov (hcert : CohnElkiesCert4 (13126 / 100000)) :
    upperBound_CE2003_new :=
  spherePackingDensity4_le_of_dlovCert (m := 0) (ε := Fin.elim0) (y := Fin.elim0)
    (U := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0) (dlovCert4_of_cohnElkiesCert hcert)

end WantedExt.Geometry.SpherePackingDensityFourDLOV
