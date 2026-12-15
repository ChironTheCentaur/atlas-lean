/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Analysis.Calculus.VanishingMomentsImpliesZero

/-!
# Steklov eigenvalue inverse tomography on the ball `B_R ⊂ ℝⁿ` (radial potentials)

Steklov problem for `-Δ + q` on `B_R ⊂ ℝⁿ` (`n ≥ 2`): `(-Δ + q) u = 0` in `B_R`, `∂_ν u = σ u` on
`∂B_R`. Its eigenvalues are the spectrum of the Dirichlet-to-Neumann map `Λ_q`. For a radial
potential `q = q(|x|)` the problem separates in spherical harmonics: with `u = r^l h(r) Y_l(θ)`,
`Y_l` a degree-`l` spherical harmonic (`∫_S |∇_S Y_l|² = l(l+n-2) ∫_S Y_l²`), the Steklov Rayleigh
quotient `(∫_{B_R} |∇u|² + q u²) / ∫_{∂B_R} u²` becomes the one-dimensional sector quotient
`rayleighQuotient n l R q h`, and the `l`-th sector Steklov eigenvalue is its infimum
`steklovEig n l R q` over `C¹` profiles with `h(R) ≠ 0` (Rayleigh–Ritz). Write `p = 2l + n - 1` and
`M_l(q) = ∫_0^R q(r) r^p dr` (`radialMoment`).

## Main results

* `fderiv_apply_self_of_homogeneous`, `normalDeriv_of_homogeneous` (DtN spectral decomposition,
  free case): every degree-`l` homogeneous `u` (e.g. a solid harmonic `r^l Y_l`) satisfies
  `∂_ν u = (l/R) u` on `∂B_R`.
* `sectorEnergy_eq` (sector Green identity):
  `E_q(h) = l R^{p-1} h(R)² + ∫_0^R r^p h'² + ∫_0^R q r^p h²`.
* `steklovEig_zero`: `σ_l(0) = l / R`, attained by `h ≡ 1` (`rayleighQuotient_one`).
* `steklovEig_mono` (Rayleigh–Ritz monotonicity): `0 ≤ q ≤ q'` on `[0,R]` ⇒ `σ_l(q) ≤ σ_l(q')`.
* `sectorEnergy_lower`, `steklovEig_shift_bounds` (two-sided first-order shift): if `|q| ≤ B` on
  `[0,R]` and `4 ε² B² R⁴ ≤ 1` then
  `l/R + ε M_l(q)/R^p - 2 B² R³ ε² ≤ σ_l(ε q) ≤ l/R + ε M_l(q)/R^p`.
* `hasDerivAt_steklovEig`: `d/dε σ_l(ε q)|_{ε=0} = M_l(q) / R^p` (eigenvalue shift = moment).
* `eqOn_of_radialMoment_eq`: the moments `M_l(q)`, `l = 0, 1, 2, …`, determine a continuous radial
  `q` on `[0, R]` (substitution `s = r²` + Weierstrass via `VanishingMomentsImpliesZero`).
* `eqOn_of_steklovEig_eventuallyEq` (inverse problem, linearised data): if the eigenvalue curves
  `ε ↦ σ_l(ε q)`, `ε ↦ σ_l(ε q')` agree for small `ε ≥ 0` in every sector, then `q = q'` on
  `[0, R]`.
* `hasDerivAt_steklovEig_const` (witness): `q ≡ c` moves `σ_l` at rate `c R / (2l + n)`.

## Scope (honest)

* The separation of variables `u = r^l h(r) Y_l` is the modelling step, stated here in the
  docstrings and NOT formalized: Mathlib has no spherical harmonics / Laplace–Beltrami spectrum, so
  the sector quotient is taken as the definition of the `l`-th sector Steklov eigenvalue. The free
  `l/R` law is also proved directly in `ℝⁿ` (`normalDeriv_of_homogeneous`).
* `steklovEig` is the variational (inf) eigenvalue over `C¹` profiles; existence of a minimiser and
  equivalence with the radial ODE are not proved. Bounded below needs `q ≥ 0` (`steklovEig_mono`)
  or a small coupling `4 ε² B² R⁴ ≤ 1` (`steklovEig_shift_bounds`); for large negative `q` the
  Steklov form is unbounded below (Dirichlet eigenvalue crossing) and the inf is junk.
* Recovery is from the eigenvalue curves near `ε = 0` (only their first derivative there is
  used). Recovery of `q` from the single nonlinear values `σ_l(q)`, non-radial `q`, and
  quantitative stability are NOT ATTACKED.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND

open MeasureTheory Set Filter Topology intervalIntegral
open MathlibExt.Analysis.Calculus.VanishingMomentsImpliesZeroWanted
  (eqOn_zero_of_integral_mul_pow_eq_zero)

/-- Angular eigenvalue `l (l + n - 2)` of the Laplace–Beltrami operator on `S^{n-1}`. -/
def angularEig (n l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ) + n - 2)

/-- Radial energy density of `u = r^l h(r) Y_l(θ)` for `-Δ + q` (per unit `‖Y_l‖²`). -/
def energyDensity (n l : ℕ) (q h : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (n - 1) * ((deriv (fun s => s ^ l * h s) r) ^ 2 + angularEig n l / r ^ 2 * (r ^ l * h r) ^ 2
    + q r * (r ^ l * h r) ^ 2)

/-- Sector energy `∫_{B_R} |∇u|² + q u²` per unit `‖Y_l‖²_{L²(S^{n-1})}`. -/
def sectorEnergy (n l : ℕ) (R : ℝ) (q h : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, energyDensity n l q h r

/-- Boundary mass `∫_{∂B_R} u²` per unit `‖Y_l‖²_{L²(S^{n-1})}`. -/
def sectorTrace (n l : ℕ) (R : ℝ) (h : ℝ → ℝ) : ℝ := R ^ (n - 1) * (R ^ l * h R) ^ 2

theorem hasDerivAt_rpowMul (l : ℕ) {h : ℝ → ℝ} {r : ℝ} (hh : DifferentiableAt ℝ h r) :
    HasDerivAt (fun s => s ^ l * h s) ((l : ℝ) * r ^ (l - 1) * h r + r ^ l * deriv h r) r := by
  exact (hasDerivAt_pow l r).mul hh.hasDerivAt

/-- Pointwise Green identity in the sector. -/
theorem energyDensity_eq {n l : ℕ} (hn : 2 ≤ n) {q h : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableAt ℝ h r) :
    energyDensity n l q h r =
      (l : ℝ) * (((2 * l + n - 2 : ℕ) : ℝ) * r ^ (2 * l + n - 2 - 1) * h r ^ 2
        + r ^ (2 * l + n - 2) * (2 * h r * deriv h r))
      + r ^ (2 * l + n - 1) * deriv h r ^ 2 + q r * r ^ (2 * l + n - 1) * h r ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [energyDensity, (hasDerivAt_rpowMul l hh).deriv, angularEig]
  have hr0 : r ≠ 0 := hr.ne'
  rcases l with _ | k
  · simp
    ring
  · have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : 2 * (k + 1) + (m + 2) - 2 = 2 * k + m + 2 := by omega
    have e3 : 2 * k + m + 2 - 1 = 2 * k + m + 1 := by omega
    have e4 : 2 * (k + 1) + (m + 2) - 1 = 2 * k + m + 3 := by omega
    rw [e1, e2, e3, e4]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- Antiderivative of the cross term in the sector Green identity. -/
def crossPrimitive (n l : ℕ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  (l : ℝ) * r ^ (2 * l + n - 2) * h r ^ 2

theorem hasDerivAt_crossPrimitive (n l : ℕ) {h : ℝ → ℝ} {r : ℝ}
    (hh : DifferentiableAt ℝ h r) :
    HasDerivAt (crossPrimitive n l h)
      ((l : ℝ) * (((2 * l + n - 2 : ℕ) : ℝ) * r ^ (2 * l + n - 2 - 1) * h r ^ 2
        + r ^ (2 * l + n - 2) * (2 * h r * deriv h r))) r := by
  have h1 := ((hasDerivAt_pow (2 * l + n - 2) r).mul (hh.hasDerivAt.pow 2)).const_mul (l : ℝ)
  convert h1 using 1
  · ext s; simp [crossPrimitive]; ring
  · simp

theorem crossPrimitive_zero {n l : ℕ} (hn : 2 ≤ n) (h : ℝ → ℝ) :
    crossPrimitive n l h 0 = 0 := by
  rcases l with _ | k
  · simp [crossPrimitive]
  · simp [crossPrimitive, zero_pow (show 2 * (k + 1) + n - 2 ≠ 0 by omega)]

/-- **Sector Green identity.** For `u = r^l h(r) Y_l` on `B_R ⊂ ℝⁿ`, the energy
`∫ |∇u|² + q u²` equals `l R^{2l+n-2} h(R)² + ∫ r^{2l+n-1} h'² + ∫ q r^{2l+n-1} h²`. -/
theorem sectorEnergy_eq {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R) {q h : ℝ → ℝ}
    (hq : Continuous q)
    (hh : ContDiff ℝ 1 h) :
    sectorEnergy n l R q h = (l : ℝ) * R ^ (2 * l + n - 2) * h R ^ 2
      + (∫ r in (0 : ℝ)..R, r ^ (2 * l + n - 1) * deriv h r ^ 2)
      + ∫ r in (0 : ℝ)..R, q r * r ^ (2 * l + n - 1) * h r ^ 2 := by
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hc : Continuous h := hd.continuous
  have hc' : Continuous (deriv h) := hh.continuous_deriv le_rfl
  set G : ℝ → ℝ := fun r => (l : ℝ) * (((2 * l + n - 2 : ℕ) : ℝ)
    * r ^ (2 * l + n - 2 - 1)
    * h r ^ 2 + r ^ (2 * l + n - 2) * (2 * h r * deriv h r)) with hG
  have hGc : Continuous G := by rw [hG]; fun_prop
  have hcongr : sectorEnergy n l R q h = ∫ r in (0 : ℝ)..R, (G r
      + r ^ (2 * l + n - 1) * deriv h r ^ 2 + q r * r ^ (2 * l + n - 1) * h r ^ 2) := by
    rw [sectorEnergy]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := by rw [uIoc_of_le hR] at hr; exact hr.1
    exact energyDensity_eq hn hr0 (hd r)
  have i1 : IntervalIntegrable G volume 0 R := hGc.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => r ^ (2 * l + n - 1) * deriv h r ^ 2) volume 0 R :=
    (by fun_prop : Continuous fun r => r ^ (2 * l + n - 1) * deriv h r ^ 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun r => q r * r ^ (2 * l + n - 1) * h r ^ 2) volume 0 R :=
    (by fun_prop : Continuous fun r => q r * r ^ (2 * l + n - 1) * h r ^ 2).intervalIntegrable _ _
  have hFTC : ∫ r in (0 : ℝ)..R, G r = (l : ℝ) * R ^ (2 * l + n - 2) * h R ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_crossPrimitive n l (hd r)) i1, crossPrimitive_zero hn, sub_zero]
    rfl
  rw [hcongr, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    hFTC]

theorem sectorTrace_eq {n l : ℕ} (hn : 1 ≤ n) (R : ℝ) (h : ℝ → ℝ) :
    sectorTrace n l R h = R ^ (2 * l + n - 1) * h R ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sectorTrace, show 2 * l + (m + 1) - 1 = m + 2 * l by omega, Nat.add_sub_cancel]
  ring

/-- Radial moment `∫_0^R q(r) r^{2l+n-1} dr` seen by the `l`-th Steklov sector. -/
def radialMoment (n l : ℕ) (R : ℝ) (q : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, q r * r ^ (2 * l + n - 1)

/-- Second-order lower bound on the perturbed sector energy (`IBP` + weighted Hardy). -/
theorem sectorEnergy_lower {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) {q : ℝ → ℝ}
    (hq : Continuous q) {B : ℝ} (hB : ∀ r ∈ Icc 0 R, |q r| ≤ B) {ε : ℝ}
    (hsmall : 4 * ε ^ 2 * B ^ 2 * R ^ 4 ≤ 1) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    ((l : ℝ) * R ^ (2 * l + n - 2) + ε * radialMoment n l R q
        - 2 * ε ^ 2 * B ^ 2 * R ^ (2 * l + n + 2)) * h R ^ 2
      ≤ sectorEnergy n l R (fun r => ε * q r) h := by
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hc : Continuous h := hd.continuous
  have hc' : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hR.le⟩)
  set p := 2 * l + n - 1 with hp
  rw [show 2 * l + n + 2 = p + 3 by omega, sectorEnergy_eq hn hR.le (by fun_prop) hh]
  set A := ∫ r in (0 : ℝ)..R, r ^ p * deriv h r ^ 2 with hA
  set J := ∫ r in (0 : ℝ)..R, r ^ (p + 2) * h r ^ 2 with hJ
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hR.le fun r hr => by
    have : 0 ≤ r ^ p := pow_nonneg hr.1 _
    positivity
  -- primitive of the weighted potential
  set T : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, q s * s ^ p with hT
  have hTd : ∀ r, HasDerivAt T (q r * r ^ p) r := fun r =>
    ((by fun_prop : Continuous fun s => q s * s ^ p).integral_hasStrictDerivAt 0 r).hasDerivAt
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun r => (hTd r).continuousAt
  have hT0 : T 0 = 0 := intervalIntegral.integral_same
  have hTB : ∀ r ∈ Icc 0 R, |T r| ≤ B * r ^ (p + 1) := by
    intro r hr
    calc |T r| ≤ ∫ s in (0 : ℝ)..r, |q s * s ^ p| :=
          intervalIntegral.abs_integral_le_integral_abs hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, B * s ^ p := by
          refine intervalIntegral.integral_mono_on hr.1 ?_ ?_ fun s hs => ?_
          · exact (by fun_prop : Continuous fun s => |q s * s ^ p|).intervalIntegrable _ _
          · exact (by fun_prop : Continuous fun s => B * s ^ p).intervalIntegrable _ _
          · rw [abs_mul, abs_of_nonneg (pow_nonneg hs.1 _)]
            exact mul_le_mul_of_nonneg_right (hB s ⟨hs.1, hs.2.trans hr.2⟩) (pow_nonneg hs.1 _)
      _ = B * (r ^ (p + 1) / (p + 1)) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; simp
      _ ≤ B * r ^ (p + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          exact div_le_self (pow_nonneg hr.1 _)
            (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])
  -- integration by parts: ∫ q r^p h² = M h(R)² - ∫ T (h²)'
  have hIBP : ∫ r in (0 : ℝ)..R, q r * r ^ p * h r ^ 2 =
      radialMoment n l R q * h R ^ 2 - ∫ r in (0 : ℝ)..R, T r * (2 * h r * deriv h r) := by
    have hD : ∀ r, HasDerivAt (fun r => T r * h r ^ 2)
        (q r * r ^ p * h r ^ 2 + T r * (2 * h r * deriv h r)) r := fun r => by
      convert (hTd r).mul ((hd r).hasDerivAt.pow 2) using 1; simp
    have i1 : IntervalIntegrable (fun r => q r * r ^ p * h r ^ 2) volume 0 R :=
      (by fun_prop : Continuous fun r => q r * r ^ p * h r ^ 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r => T r * (2 * h r * deriv h r)) volume 0 R :=
      (by fun_prop : Continuous fun r => T r * (2 * h r * deriv h r)).intervalIntegrable _ _
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r) (i1.add i2)
    rw [intervalIntegral.integral_add i1 i2, hT0, zero_mul, sub_zero] at this
    rw [eq_sub_iff_add_eq, this]
    rfl
  -- pointwise AM-GM for the cross term
  have hcross : ∫ r in (0 : ℝ)..R, (-(1 / 2 * (r ^ p * deriv h r ^ 2))
      - 2 * ε ^ 2 * B ^ 2 * (r ^ (p + 2) * h r ^ 2)) ≤
      ∫ r in (0 : ℝ)..R, -(ε * (T r * (2 * h r * deriv h r))) := by
    refine intervalIntegral.integral_mono_on hR.le ?_ ?_ fun r hr => ?_
    · exact (by fun_prop : Continuous fun r => (-(1 / 2 * (r ^ p * deriv h r ^ 2))
        - 2 * ε ^ 2 * B ^ 2 * (r ^ (p + 2) * h r ^ 2))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun r =>
        -(ε * (T r * (2 * h r * deriv h r)))).intervalIntegrable _ _
    rcases hr.1.eq_or_lt with h0 | h0
    · subst h0
      rw [hT0]
      have : (0 : ℝ) ^ p = 0 := zero_pow (by omega)
      simp [this]
    · have ha : 0 < r ^ p := pow_pos h0 _
      have hT2 : T r ^ 2 ≤ (B * r ^ p * r) ^ 2 := by
        rw [← sq_abs, mul_assoc, ← pow_succ]
        exact pow_le_pow_left₀ (abs_nonneg _) (hTB r hr) 2
      have key : r ^ p * (-(ε * (T r * (2 * h r * deriv h r))) + 1 / 2 * (r ^ p * deriv h r ^ 2)
          + 2 * ε ^ 2 * B ^ 2 * (r ^ p * r ^ 2 * h r ^ 2)) =
          1 / 2 * (r ^ p * deriv h r - 2 * ε * T r * h r) ^ 2
            + 2 * ε ^ 2 * h r ^ 2 * ((B * r ^ p * r) ^ 2 - T r ^ 2) := by ring
      have hk : 0 ≤ r ^ p * (-(ε * (T r * (2 * h r * deriv h r)))
          + 1 / 2 * (r ^ p * deriv h r ^ 2)
          + 2 * ε ^ 2 * B ^ 2 * (r ^ p * r ^ 2 * h r ^ 2)) := by
        rw [key]
        have := sub_nonneg.2 hT2
        positivity
      have := (mul_nonneg_iff_of_pos_left ha).1 hk
      rw [pow_add]
      linarith
  -- weighted Hardy inequality: J ≤ R^{p+3} h(R)² + R⁴ A
  have hHardy : J ≤ R ^ (p + 3) * h R ^ 2 + R ^ 4 * A := by
    have hD : ∀ r, HasDerivAt (fun r => r ^ (p + 3) * h r ^ 2)
        (((p + 3 : ℕ) : ℝ) * r ^ (p + 2) * h r ^ 2 + r ^ (p + 3) * (2 * h r * deriv h r)) r :=
      fun r => by
        convert (hasDerivAt_pow (p + 3) r).mul ((hd r).hasDerivAt.pow 2) using 1; simp
    have i0 : IntervalIntegrable (fun r => ((p + 3 : ℕ) : ℝ) * r ^ (p + 2) * h r ^ 2
        + r ^ (p + 3) * (2 * h r * deriv h r)) volume 0 R :=
      (by fun_prop : Continuous fun r => ((p + 3 : ℕ) : ℝ) * r ^ (p + 2) * h r ^ 2
        + r ^ (p + 3) * (2 * h r * deriv h r)).intervalIntegrable _ _
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r) i0
    have hmono : ∫ r in (0 : ℝ)..R,
        (r ^ (p + 2) * h r ^ 2 - R ^ 4 * (r ^ p * deriv h r ^ 2)) ≤
        ∫ r in (0 : ℝ)..R, (((p + 3 : ℕ) : ℝ) * r ^ (p + 2) * h r ^ 2
          + r ^ (p + 3) * (2 * h r * deriv h r)) := by
      refine intervalIntegral.integral_mono_on hR.le ?_ i0 fun r hr => ?_
      · exact (by fun_prop : Continuous fun r => (r ^ (p + 2) * h r ^ 2
          - R ^ 4 * (r ^ p * deriv h r ^ 2))).intervalIntegrable _ _
      have ha : 0 ≤ r ^ p := pow_nonneg hr.1 _
      have h4 : r ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hr.1 hr.2 4
      have hp3 : (2 : ℝ) ≤ ((p + 3 : ℕ) : ℝ) := by
        push_cast; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
      have e1 : r ^ (p + 2) = r ^ p * r ^ 2 := pow_add _ _ _
      have e2 : r ^ (p + 3) = r ^ p * r ^ 3 := pow_add _ _ _
      rw [e1, e2]
      have s1 : 0 ≤ r ^ p * r ^ 2 * (h r + r * deriv h r) ^ 2 := by positivity
      have s2 : r ^ p * r ^ 4 * deriv h r ^ 2 ≤ R ^ 4 * (r ^ p * deriv h r ^ 2) := by
        have := mul_le_mul_of_nonneg_left h4 (mul_nonneg ha (sq_nonneg (deriv h r)))
        nlinarith
      have s3 : 0 ≤ r ^ p * r ^ 2 * h r ^ 2 := by positivity
      nlinarith
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r => r ^ (p + 2) * h r ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => R ^ 4 * (r ^ p * deriv h r ^ 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hF] at hmono
    have : (0 : ℝ) ^ (p + 3) = 0 := zero_pow (by omega)
    simp only [this, zero_mul, sub_zero] at hmono
    linarith
  -- assemble
  have hsplit : ∫ r in (0 : ℝ)..R, (-(1 / 2 * (r ^ p * deriv h r ^ 2))
      - 2 * ε ^ 2 * B ^ 2 * (r ^ (p + 2) * h r ^ 2)) = -(1 / 2 * A) - 2 * ε ^ 2 * B ^ 2 * J := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · exact (by fun_prop : Continuous fun r =>
        -(1 / 2 * (r ^ p * deriv h r ^ 2))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun r =>
        2 * ε ^ 2 * B ^ 2 * (r ^ (p + 2) * h r ^ 2)).intervalIntegrable _ _
  have hεq : ∫ r in (0 : ℝ)..R, ε * q r * r ^ p * h r ^ 2 =
      ε * radialMoment n l R q * h R ^ 2
        + ∫ r in (0 : ℝ)..R, -(ε * (T r * (2 * h r * deriv h r))) := by
    have e : (fun r => ε * q r * r ^ p * h r ^ 2) = fun r => ε * (q r * r ^ p * h r ^ 2) := by
      ext r; ring
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, e,
      intervalIntegral.integral_const_mul, hIBP]
    ring
  rw [hεq]
  have hcoef : 0 ≤ A * (1 / 2 - 2 * ε ^ 2 * B ^ 2 * R ^ 4) := mul_nonneg hA0 (by nlinarith)
  have hJ2 := mul_le_mul_of_nonneg_left hHardy (by positivity : (0 : ℝ) ≤ 2 * ε ^ 2 * B ^ 2)
  nlinarith

theorem powSucc_aux {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} :
    R ^ (2 * l + n - 1) = R ^ (2 * l + n - 2) * R := by
  rw [← pow_succ]; congr 1; omega

/-- Admissible radial profiles `h` (trial functions `u = r^l h(r) Y_l`), nonzero on `∂B_R`. -/
structure Trial (R : ℝ) where
  /-- the radial profile -/
  h : ℝ → ℝ
  contDiff : ContDiff ℝ 1 h
  ne_zero : h R ≠ 0

/-- The constant profile `h ≡ 1`, i.e. the solid harmonic `u = r^l Y_l`. -/
def Trial.one (R : ℝ) : Trial R := ⟨fun _ => 1, contDiff_const, one_ne_zero⟩

instance (R : ℝ) : Nonempty (Trial R) := ⟨Trial.one R⟩

/-- Steklov Rayleigh quotient `(∫_{B_R} |∇u|² + q u²) / ∫_{∂B_R} u²`, `l`-th sector. -/
def rayleighQuotient (n l : ℕ) (R : ℝ) (q h : ℝ → ℝ) : ℝ :=
  sectorEnergy n l R q h / sectorTrace n l R h

/-- The lowest Steklov eigenvalue of `-Δ + q` on `B_R` in the `l`-th spherical-harmonic sector,
by the Rayleigh–Ritz (min) principle. -/
def steklovEig (n l : ℕ) (R : ℝ) (q : ℝ → ℝ) : ℝ :=
  ⨅ h : Trial R, rayleighQuotient n l R q h.h

theorem sectorTrace_pos {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) (h : Trial R) :
    0 < sectorTrace n l R h.h := by
  rw [sectorTrace_eq (by omega)]
  have := h.ne_zero
  positivity

/-- **Rayleigh–Ritz test with `u = r^l Y_l`**: the quotient of `h ≡ 1` is `l/R + M_l(q)/R^p`. -/
theorem rayleighQuotient_one {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) {q : ℝ → ℝ}
    (hq : Continuous q) :
    rayleighQuotient n l R q (fun _ => 1) =
      l / R + radialMoment n l R q / R ^ (2 * l + n - 1) := by
  rw [rayleighQuotient, sectorEnergy_eq hn hR.le hq contDiff_const, sectorTrace_eq (by omega)]
  simp only [deriv_const', one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, intervalIntegral.integral_zero, add_zero]
  rw [powSucc_aux hn]
  have : R ^ (2 * l + n - 2) ≠ 0 := by positivity
  field_simp
  rfl

/-- Sector quotient lower bound for nonnegative potentials: `σ ≥ l/R`. -/
theorem div_le_rayleighQuotient {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) {q : ℝ → ℝ}
    (hq : Continuous q) (hq0 : ∀ r ∈ Icc 0 R, 0 ≤ q r) (h : Trial R) :
    l / R ≤ rayleighQuotient n l R q h.h := by
  have hd := h.contDiff
  have hc : Continuous h.h := (hd.differentiable one_ne_zero).continuous
  have hc' : Continuous (deriv h.h) := hd.continuous_deriv le_rfl
  rw [rayleighQuotient, le_div_iff₀ (sectorTrace_pos hn hR h), sectorEnergy_eq hn hR.le hq hd,
    sectorTrace_eq (by omega)]
  have hA : 0 ≤ ∫ r in (0 : ℝ)..R, r ^ (2 * l + n - 1) * deriv h.h r ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun r hr => by
      have : 0 ≤ r ^ (2 * l + n - 1) := pow_nonneg hr.1 _
      positivity
  have hQ : 0 ≤ ∫ r in (0 : ℝ)..R, q r * r ^ (2 * l + n - 1) * h.h r ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun r hr => by
      have : 0 ≤ r ^ (2 * l + n - 1) := pow_nonneg hr.1 _
      have := hq0 r hr
      positivity
  rw [powSucc_aux hn]
  have : l / R * (R ^ (2 * l + n - 2) * R * h.h R ^ 2) = l * R ^ (2 * l + n - 2) * h.h R ^ 2 := by
    field_simp
  rw [this]
  linarith

theorem bddBelow_rayleighQuotient {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {q : ℝ → ℝ}
    (hq : Continuous q) (hq0 : ∀ r ∈ Icc 0 R, 0 ≤ q r) :
    BddBelow (Set.range fun h : Trial R => rayleighQuotient n l R q h.h) :=
  ⟨l / R, by rintro _ ⟨h, rfl⟩; exact div_le_rayleighQuotient hn hR hq hq0 h⟩

/-- **Free DtN spectrum.** Without potential, the `l`-th sector Steklov eigenvalue is `l/R`,
attained by the solid harmonic `r^l Y_l`. -/
theorem steklovEig_zero {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    steklovEig n l R (fun _ => 0) = l / R := by
  have h0 : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  refine le_antisymm ?_ (le_ciInf fun h => div_le_rayleighQuotient hn hR h0 (fun _ _ => le_rfl) h)
  refine (ciInf_le (bddBelow_rayleighQuotient hn hR h0 fun _ _ => le_rfl) (Trial.one R)).trans ?_
  rw [Trial.one, rayleighQuotient_one hn hR h0, radialMoment]
  simp

/-- **Rayleigh–Ritz monotonicity.** `0 ≤ q ≤ q'` on `[0,R]` gives `σ_l(q) ≤ σ_l(q')`. -/
theorem steklovEig_mono {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) {q q' : ℝ → ℝ}
    (hq : Continuous q) (hq' : Continuous q') (hq0 : ∀ r ∈ Icc 0 R, 0 ≤ q r)
    (hle : ∀ r ∈ Icc 0 R, q r ≤ q' r) :
    steklovEig n l R q ≤ steklovEig n l R q' := by
  refine ciInf_mono (bddBelow_rayleighQuotient hn hR hq hq0) fun h => ?_
  have hd := h.contDiff
  have hc : Continuous h.h := (hd.differentiable one_ne_zero).continuous
  refine div_le_div_of_nonneg_right ?_ (sectorTrace_pos hn hR h).le
  rw [sectorEnergy_eq hn hR.le hq hd, sectorEnergy_eq hn hR.le hq' hd]
  gcongr
  refine intervalIntegral.integral_mono_on hR.le ?_ ?_ fun r hr => ?_
  · exact (by fun_prop : Continuous fun r =>
      q r * r ^ (2 * l + n - 1) * h.h r ^ 2).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun r =>
      q' r * r ^ (2 * l + n - 1) * h.h r ^ 2).intervalIntegrable _ _
  have : 0 ≤ r ^ (2 * l + n - 1) * h.h r ^ 2 := by
    have := pow_nonneg hr.1 (2 * l + n - 1)
    positivity
  nlinarith [hle r hr]

theorem radialMoment_const_mul (n l : ℕ) (R ε : ℝ) (q : ℝ → ℝ) :
    radialMoment n l R (fun r => ε * q r) = ε * radialMoment n l R q := by
  unfold radialMoment
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

/-- **Two-sided first-order Steklov shift (Hellmann–Feynman with explicit remainder).** For a
radial potential with `|q| ≤ B` on `[0,R]` and `4 ε² B² R⁴ ≤ 1`, with `p = 2l+n-1`:
`l/R + ε M_l(q)/R^p - 2 B² R³ ε² ≤ σ_l(ε q) ≤ l/R + ε M_l(q)/R^p`. -/
theorem steklovEig_shift_bounds {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) {q : ℝ → ℝ}
    (hq : Continuous q) {B : ℝ} (hB : ∀ r ∈ Icc 0 R, |q r| ≤ B) {ε : ℝ}
    (hsmall : 4 * ε ^ 2 * B ^ 2 * R ^ 4 ≤ 1) :
    l / R + ε * radialMoment n l R q / R ^ (2 * l + n - 1) - 2 * B ^ 2 * R ^ 3 * ε ^ 2 ≤
        steklovEig n l R (fun r => ε * q r) ∧
      steklovEig n l R (fun r => ε * q r) ≤
        l / R + ε * radialMoment n l R q / R ^ (2 * l + n - 1) := by
  have hRk : R ^ (2 * l + n - 2) ≠ 0 := by positivity
  have hR4 : R ^ (2 * l + n + 2) = R ^ (2 * l + n - 2) * R ^ 4 := by
    rw [← pow_add]; congr 1; omega
  have hlow : ∀ h : Trial R, l / R + ε * radialMoment n l R q / R ^ (2 * l + n - 1)
      - 2 * B ^ 2 * R ^ 3 * ε ^ 2 ≤ rayleighQuotient n l R (fun r => ε * q r) h.h := by
    intro h
    rw [rayleighQuotient, le_div_iff₀ (sectorTrace_pos hn hR h), sectorTrace_eq (by omega)]
    refine le_trans (le_of_eq ?_) (sectorEnergy_lower hn hR hq hB hsmall h.contDiff)
    rw [powSucc_aux hn, hR4]
    field_simp
  refine ⟨le_ciInf hlow, ?_⟩
  refine (ciInf_le ⟨_, by rintro _ ⟨h, rfl⟩; exact hlow h⟩ (Trial.one R)).trans
    (le_of_eq ?_)
  rw [Trial.one, rayleighQuotient_one hn hR (by fun_prop), radialMoment_const_mul]

/-- `σ_l(0 · q) = l/R`. -/
theorem steklovEig_zero_mul {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) (q : ℝ → ℝ) :
    steklovEig n l R (fun r => 0 * q r) = l / R := by
  simpa using steklovEig_zero (l := l) hn hR

/-- **Eigenvalue shift = radial moment.** The Steklov eigenvalue curve `ε ↦ σ_l(ε q)` is
differentiable at `ε = 0` with derivative `M_l(q) / R^{2l+n-1}`,
`M_l(q) = ∫_0^R q(r) r^{2l+n-1} dr`. -/
theorem hasDerivAt_steklovEig {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) {q : ℝ → ℝ}
    (hq : Continuous q) :
    HasDerivAt (fun ε => steklovEig n l R (fun r => ε * q r))
      (radialMoment n l R q / R ^ (2 * l + n - 1)) 0 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq.continuousOn (s := Icc 0 R))
  simp only [Real.norm_eq_abs] at hB
  set D := radialMoment n l R q / R ^ (2 * l + n - 1)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), 4 * ε ^ 2 * B ^ 2 * R ^ 4 < 1 := by
    have : Tendsto (fun ε : ℝ => 4 * ε ^ 2 * B ^ 2 * R ^ 4) (𝓝 0)
        (𝓝 (4 * 0 ^ 2 * B ^ 2 * R ^ 4)) :=
      (by fun_prop : Continuous fun ε : ℝ => 4 * ε ^ 2 * B ^ 2 * R ^ 4).tendsto 0
    exact this.eventually_lt_const (by simp)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun ε : ℝ => ε ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (2 * B ^ 2 * R ^ 3) (hev.mono fun ε hε => ?_)
  obtain ⟨h1, h2⟩ := steklovEig_shift_bounds (l := l) hn hR hq hB hε.le
  rw [zero_add, steklovEig_zero_mul hn hR, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
    abs_of_nonneg (sq_nonneg ε)]
  have hD : ε * D = ε * radialMoment n l R q / R ^ (2 * l + n - 1) := by rw [mul_div_assoc]
  rw [abs_le, hD]
  constructor <;> linarith

/-- **Moment uniqueness.** Continuous radial profiles with the same Steklov moments
`M_l = ∫_0^R q r^{2l+n-1}` for every `l` coincide on `[0, R]`. -/
theorem eqOn_of_radialMoment_eq {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) {q q' : ℝ → ℝ}
    (hq : Continuous q) (hq' : Continuous q')
    (hM : ∀ l, radialMoment n l R q = radialMoment n l R q') : EqOn q q' (Icc 0 R) := by
  set f : ℝ → ℝ := fun r => q r - q' r with hf
  have hfc : Continuous f := by fun_prop
  have hfM : ∀ l : ℕ, ∫ r in (0 : ℝ)..R, f r * r ^ (2 * l + n - 1) = 0 := by
    intro l
    have := hM l
    unfold radialMoment at this
    simp only [hf, sub_mul]
    rw [intervalIntegral.integral_sub, this, sub_self]
    · exact (by fun_prop : Continuous fun r => q r * r ^ (2 * l + n - 1)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun r => q' r * r ^ (2 * l + n - 1)).intervalIntegrable _ _
  -- rescale to `[0,1]`
  have hf1 : ∀ l : ℕ, ∫ t in (0 : ℝ)..1, f (R * t) * t ^ (2 * l + n - 1) = 0 := by
    intro l
    have e : (fun t => f (R * t) * t ^ (2 * l + n - 1)) =
        fun t => (R ^ (2 * l + n - 1))⁻¹ * (fun r => f r * r ^ (2 * l + n - 1)) (R * t) := by
      ext t; simp only [mul_pow]; field_simp
    rw [e, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f := fun r => f r * r ^ (2 * l + n - 1)) hR.ne',
      mul_zero, mul_one, hfM, smul_zero, mul_zero]
  -- substitute `t = √s`
  set ψ : ℝ → ℝ := fun s => f (R * Real.sqrt s) * Real.sqrt s ^ (n - 2) with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψM : ∀ l : ℕ, ∫ s in (0 : ℝ)..1, ψ s * s ^ l = 0 := by
    intro l
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (f := fun t : ℝ => t ^ 2) (f' := fun t => 2 * t) (g := fun s => ψ s * s ^ l)
      (fun t _ => by simpa using hasDerivAt_pow 2 t) (by fun_prop) (by fun_prop)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow] at hsub
    calc ∫ s in (0 : ℝ)..1, ψ s * s ^ l
        = ∫ t in (0 : ℝ)..1, ((fun s => ψ s * s ^ l) ∘ fun t => t ^ 2) t * (2 * t) :=
          hsub.symm
      _ = ∫ t in (0 : ℝ)..1, 2 * (f (R * t) * t ^ (2 * l + n - 1)) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le zero_le_one] at ht
          simp only [Function.comp_apply, hψ, Real.sqrt_sq ht.1]
          rw [show 2 * l + n - 1 = (n - 2) + 2 * l + 1 by omega]
          ring
      _ = 0 := by rw [intervalIntegral.integral_const_mul, hf1, mul_zero]
  have hψ0 := eqOn_zero_of_integral_mul_pow_eq_zero ψ hψc.continuousOn hψM
  -- conclude on `(0, R]`
  have hpos : ∀ r ∈ Ioc 0 R, f r = 0 := by
    intro r hr
    have hs : (r / R) ^ 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by
        rw [div_pow]
        exact div_le_one_of_le₀ (pow_le_pow_left₀ hr.1.le hr.2 2) (by positivity)⟩
    have := hψ0 hs
    simp only [hψ, Pi.zero_apply, Real.sqrt_sq (div_nonneg hr.1.le hR.le)] at this
    rw [mul_div_cancel₀ _ hR.ne'] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ (div_pos hr.1 hR).ne')
  have h0 : f 0 = 0 := by
    have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : f =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hpos r ⟨hr.1, hr.2.le⟩
    exact tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · subst h; exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 (hpos r ⟨h, hr.2⟩)

/-- **Radial Steklov inverse problem (linearised data).** If the sector Steklov eigenvalue curves
`ε ↦ σ_l(ε q)` and `ε ↦ σ_l(ε q')` agree for all small `ε ≥ 0`, in every sector `l`,
then the continuous radial potentials agree on `[0, R]`. -/
theorem eqOn_of_steklovEig_eventuallyEq {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {q q' : ℝ → ℝ} (hq : Continuous q) (hq' : Continuous q')
    (hdata : ∀ l, (fun ε => steklovEig n l R (fun r => ε * q r)) =ᶠ[𝓝[≥] 0]
      fun ε => steklovEig n l R (fun r => ε * q' r)) : EqOn q q' (Icc 0 R) := by
  refine eqOn_of_radialMoment_eq hn hR hq hq' fun l => ?_
  have d1 := (hasDerivAt_steklovEig (l := l) hn hR hq).hasDerivWithinAt (s := Ici 0)
  have d2 := (hasDerivAt_steklovEig (l := l) hn hR hq').hasDerivWithinAt (s := Ici 0)
  have d2' := d2.congr_of_eventuallyEq (hdata l)
    ((hdata l).self_of_nhdsWithin (Set.mem_Ici.2 le_rfl))
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d1 d2'
  have hRp : R ^ (2 * l + n - 1) ≠ 0 := by positivity
  exact (div_left_inj₀ hRp).1 this

/-- Moments of a constant potential: `M_l(c) = c R^{2l+n} / (2l+n)`. -/
theorem radialMoment_const {n : ℕ} (hn : 2 ≤ n) (l : ℕ) (R c : ℝ) :
    radialMoment n l R (fun _ => c) = c * R ^ (2 * l + n) / (2 * l + n) := by
  rw [radialMoment, intervalIntegral.integral_const_mul, integral_pow,
    show 2 * l + n - 1 + 1 = 2 * l + n by omega]
  have : ((2 * l + n - 1 : ℕ) : ℝ) + 1 = 2 * l + n := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this, zero_pow (by omega)]; ring

/-- **Witness.** For a constant potential `q ≡ c` on `B_R`, the `l`-th Steklov eigenvalue moves
at rate `d/dε σ_l(ε c)|₀ = c R / (2l + n)`. -/
theorem hasDerivAt_steklovEig_const {n l : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    HasDerivAt (fun ε => steklovEig n l R (fun _ => ε * c)) (c * R / (2 * l + n)) 0 := by
  convert hasDerivAt_steklovEig (l := l) hn hR (continuous_const (y := c)) using 1
  rw [radialMoment_const hn, show 2 * l + n = (2 * l + n - 1) + 1 by omega, pow_succ]
  have h1 : R ^ (2 * l + n - 1) ≠ 0 := by positivity
  have h2 : (2 * l + n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Euler / DtN on spheres.** A function homogeneous of degree `l` satisfies
`Du(x) x = l u(x)`; on `‖x‖ = R` its outward normal derivative is `(l/R) u(x)`. In particular
every solid harmonic `r^l Y_l` is a Steklov eigenfunction of `-Δ` on `B_R`, eigenvalue `l/R`. -/
theorem fderiv_apply_self_of_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {l : ℕ} (hu : ∀ t : ℝ, 0 < t → ∀ x, u (t • x) = t ^ l * u x) {x : E}
    (hx : DifferentiableAt ℝ u x) : fderiv ℝ u x x = l * u x := by
  have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => u (t • x)) (fderiv ℝ u x x) 1 := by
    have hx1 : DifferentiableAt ℝ u ((1 : ℝ) • x) := by simpa using hx
    have := hx1.hasFDerivAt.comp_hasDerivAt
      (1 : ℝ) hline
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => t ^ l * u x) (l * u x) 1 := by
    simpa using (hasDerivAt_pow l (1 : ℝ)).mul_const (u x)
  have hev : (fun t : ℝ => u (t • x)) =ᶠ[𝓝 1] fun t => t ^ l * u x := by
    filter_upwards [lt_mem_nhds one_pos] with t ht using hu t ht x
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- Normal-derivative form on the sphere `‖x‖ = R`: with `ν = x / ‖x‖`,
`∂_ν u(x) = (l / ‖x‖) u(x)`, i.e. `(l / R) u` on `∂B_R`. -/
theorem normalDeriv_of_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {l : ℕ} (hu : ∀ t : ℝ, 0 < t → ∀ x, u (t • x) = t ^ l * u x) {x : E}
    (hx : DifferentiableAt ℝ u x) :
    fderiv ℝ u x (‖x‖⁻¹ • x) = l / ‖x‖ * u x := by
  rw [map_smul, fderiv_apply_self_of_homogeneous hu hx, smul_eq_mul]
  field_simp

end MathlibExt.Analysis.Scattering.SteklovEigenvalueInverseTomographyND
