/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Stratified Internal-Wave Tomography in 3D (linear Boussinesq)

Model (pinned): inviscid linear Boussinesq equations with constant buoyancy (Brunt–Väisälä)
frequency `N`, vertical index `2`, sign convention `e^{i (k · x - ω t)}`:
`∂ₜu = -∇p + b e₃`, `∇ · u = 0`, `∂ₜb = -N² u₃` (`Boussinesq`).

## Main results (constant `N`, exact)

* `boussinesq_wave_iff`: a plane wave `(U, B, P) e^{i (k · x - ω t)}` solves the PDE everywhere
  iff its amplitudes solve the polarisation system `PolarSystem`.
* `buoyancy_mul_dispersion`, `exists_nontrivial_iff`: for `k ≠ 0`, `ω ≠ 0` a nontrivial
  amplitude exists iff `ω² |k|² = N² |k_h|²`, i.e. `ω² = N² sin² θ` (`omega_sq_eq`).
* Band: `omega_sq_le` (`ω² ≤ N²`), `omega_sq_eq_N_sq_iff` (top of band iff `k₃ = 0`),
  `no_wave_above` (no wave for `ω² > N²`), `khsq_ne_zero` (vertical `k` carries no wave).
* Recovery: `recover_N_sq`, `recover_N` (`N = |ω| √(|k|²/|k_h|²)`), `N_unique`;
  cone form `dispersion_iff_cone`, `recover_N_sq_of_cone`.
* Limits of identifiability: `polarSystem_neg` (only `N²` is seen), `vortical_mode` (at `ω = 0`
  a nontrivial steady mode exists for every `N`, so it carries no information).
* Group velocity: `hasDerivAt_omegaFn` (the closed form `groupVel` is `∇ₖ ω`),
  `groupVel_orthogonal` (`c_g · k = 0`), `groupVel_norm_sq` (`|c_g| = N |k₃| / |k|²`),
  `omegaFn_smul` (degree-0 homogeneity), `omegaFn_dispersion`.
* Capstone `stratified_internal_wave_tomography`.

## Depth-dependent `N(z)`: MODEL-LEVEL only

`vertWavenumberSq`, `dispersion_iff_vert`, `vert_pos_iff`, `exists_turning_depth`,
`turning_depth_unique`, `profile_eq_of_turning_depth`, `profile_eq_of_turning_sets` are statements
about the local (WKB) vertical wavenumber and about turning depths taken as data.

## NOT ATTACKED

The WKB approximation for `N(z)` (error bounds, Airy matching at turning points), the exact
vertical-structure ODE `W'' + |k_h|² (N(z)²/ω² - 1) W = 0` for variable `N`, rotation (Coriolis),
viscosity/diffusion, energy flux and wave packets, and stability of the recovery.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D

open Complex

/-- Phase `k · x - ω t` of a plane wave in `ℝ³ × ℝ`. -/
noncomputable def phase (k : Fin 3 → ℝ) (ω : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∑ i, k i * x i - ω * t

/-- The complex plane wave `A e^{i (k · x - ω t)}`. -/
noncomputable def wave (A : ℂ) (k : Fin 3 → ℝ) (ω : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  A * cexp (I * (phase k ω x t : ℂ))

/-- Spatial partial derivative `∂ f / ∂ x_j`. -/
noncomputable def dx (j : Fin 3) (f : (Fin 3 → ℝ) → ℝ → ℂ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  deriv (fun s => f (Function.update x j s) t) (x j)

/-- Time derivative `∂ f / ∂ t`. -/
noncomputable def dt (f : (Fin 3 → ℝ) → ℝ → ℂ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  deriv (fun s => f x s) t

theorem hasDerivAt_affine_wave (A : ℂ) (a c s : ℝ) :
    HasDerivAt (fun s : ℝ => A * cexp (I * ((a * s + c : ℝ) : ℂ)))
      (A * cexp (I * ((a * s + c : ℝ) : ℂ)) * (I * a)) s := by
  have h :=
    ((((hasDerivAt_id' s).const_mul a).add_const c).ofReal_comp.const_mul I).cexp.const_mul A
  convert h using 1
  push_cast
  ring

theorem phase_update (k : Fin 3 → ℝ) (ω : ℝ) (x : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) (s : ℝ) :
    phase k ω (Function.update x j s) t = k j * s + (phase k ω x t - k j * x j) := by
  unfold phase
  fin_cases j <;> simp [Fin.sum_univ_three, Function.update] <;> ring

theorem phase_time (k : Fin 3 → ℝ) (ω : ℝ) (x : Fin 3 → ℝ) (s : ℝ) :
    phase k ω x s = (-ω) * s + ∑ i, k i * x i := by
  unfold phase; ring

theorem dx_wave (A : ℂ) (k : Fin 3 → ℝ) (ω : ℝ) (j : Fin 3) (x : Fin 3 → ℝ) (t : ℝ) :
    dx j (wave A k ω) x t = I * k j * wave A k ω x t := by
  unfold dx wave
  simp_rw [phase_update]
  rw [(hasDerivAt_affine_wave A (k j) _ (x j)).deriv]
  push_cast
  ring_nf

theorem dt_wave (A : ℂ) (k : Fin 3 → ℝ) (ω : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    dt (wave A k ω) x t = -I * ω * wave A k ω x t := by
  unfold dt wave
  simp_rw [phase_time]
  rw [(hasDerivAt_affine_wave A (-ω) _ t).deriv]
  push_cast
  ring_nf

theorem wave_zero (A : ℂ) (k : Fin 3 → ℝ) (ω : ℝ) : wave A k ω 0 0 = A := by
  simp [wave, phase]

/-- Linear inviscid Boussinesq equations with constant buoyancy frequency `N` (index `2` is
vertical): `∂ₜu = -∇p + b e₃`, `∇ · u = 0`, `∂ₜb = -N² u₃`. -/
def Boussinesq (N : ℝ) (u : Fin 3 → (Fin 3 → ℝ) → ℝ → ℂ) (b p : (Fin 3 → ℝ) → ℝ → ℂ) : Prop :=
  ∀ x t, (∀ i, dt (u i) x t = -dx i p x t + (if i = 2 then b x t else 0)) ∧
    ∑ i, dx i (u i) x t = 0 ∧ dt b x t = -(N : ℂ) ^ 2 * u 2 x t

/-- Algebraic (polarisation) system for plane-wave amplitudes `(U, B, P)`. -/
def PolarSystem (N : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (U : Fin 3 → ℂ) (B P : ℂ) : Prop :=
  (∀ i, -I * ω * U i = -(I * k i * P) + (if i = 2 then B else 0)) ∧
    ∑ i, (k i : ℂ) * U i = 0 ∧ -I * ω * B = -(N : ℂ) ^ 2 * U 2

theorem boussinesq_wave_iff (N : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (U : Fin 3 → ℂ) (B P : ℂ) :
    Boussinesq N (fun i => wave (U i) k ω) (wave B k ω) (wave P k ω) ↔
      PolarSystem N k ω U B P := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h 0 0
    simp only [dx_wave, dt_wave, wave_zero] at h1 h2 h3
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := h1 i
      split_ifs at this ⊢ <;> linear_combination this
    · have h2' : I * ∑ i, (k i : ℂ) * U i = 0 := by
        rw [Finset.mul_sum]; rw [← h2]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      simpa [I_ne_zero] using h2'
    · linear_combination h3
  · rintro ⟨h1, h2, h3⟩ x t
    simp only [dx_wave, dt_wave]
    unfold wave
    set e := cexp (I * (phase k ω x t : ℂ))
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := h1 i
      split_ifs at this ⊢ <;> linear_combination e * this
    · have : ∑ i, I * (k i : ℂ) * (U i * e) = I * e * ∑ i, (k i : ℂ) * U i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [this, h2, mul_zero]
    · linear_combination e * h3

/-- `|k|²`. -/
def ksq (k : Fin 3 → ℝ) : ℝ := ∑ i, k i ^ 2

/-- Horizontal part `k₁² + k₂²` (indices `0, 1`). -/
def khsq (k : Fin 3 → ℝ) : ℝ := k 0 ^ 2 + k 1 ^ 2

/-- The internal-wave dispersion relation `ω² |k|² = N² |k_h|²`. -/
def Dispersion (N : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) : Prop := ω ^ 2 * ksq k = N ^ 2 * khsq k

theorem ksq_eq (k : Fin 3 → ℝ) : ksq k = khsq k + k 2 ^ 2 := by
  simp [ksq, khsq, Fin.sum_univ_three]

theorem ksq_pos {k : Fin 3 → ℝ} (hk : k ≠ 0) : 0 < ksq k := by
  rw [ksq_eq, khsq]
  by_contra hle
  apply hk
  have h0 : k 0 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  funext i; fin_cases i <;> simp [h0, h1, h2]

/-- The key identity: every solution of the polarisation system satisfies
`B (ω²|k|² - N²|k_h|²) = 0`. -/
theorem buoyancy_mul_dispersion {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} {U : Fin 3 → ℂ} {B P : ℂ}
    (h : PolarSystem N k ω U B P) :
    B * ((ω : ℂ) ^ 2 * ksq k - (N : ℂ) ^ 2 * khsq k) = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 := h1 0
  have e1 := h1 1
  have e2 := h1 2
  simp only [Fin.reduceEq, ↓reduceIte, add_zero] at e0 e1 e2
  simp only [Fin.sum_univ_three] at h2
  simp only [ksq, khsq, Fin.sum_univ_three]
  push_cast
  linear_combination (I * ω * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2)) * h3
    - (N : ℂ) ^ 2 * (k 2 : ℂ) * I * ω * h2
    - (N : ℂ) ^ 2 * (k 2 : ℂ) * ((k 0 : ℂ) * e0 + (k 1 : ℂ) * e1 + (k 2 : ℂ) * e2)
    + ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * (N : ℂ) ^ 2 * e2
    + B * ω ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * I_sq

/-- A nontrivial amplitude triple. -/
def Nontrivial (U : Fin 3 → ℂ) (B P : ℂ) : Prop := U ≠ 0 ∨ B ≠ 0 ∨ P ≠ 0

theorem exists_nontrivial_iff {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0) :
    (∃ U B P, PolarSystem N k ω U B P ∧ Nontrivial U B P) ↔ Dispersion N k ω := by
  have hK : (ksq k : ℂ) ≠ 0 := by exact_mod_cast (ksq_pos hk).ne'
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  constructor
  · rintro ⟨U, B, P, h, hnt⟩
    by_cases hB : B = 0
    · exfalso
      obtain ⟨h1, h2, h3⟩ := h
      have e0 := h1 0
      have e1 := h1 1
      have e2 := h1 2
      simp only [Fin.reduceEq, ↓reduceIte, add_zero] at e0 e1 e2
      simp only [Fin.sum_univ_three] at h2
      have hP : (ksq k : ℂ) * P = 0 := by
        simp only [ksq, Fin.sum_univ_three]
        push_cast
        linear_combination (-I) * ((k 0 : ℂ) * e0 + (k 1 : ℂ) * e1 + (k 2 : ℂ) * e2
          + I * ω * h2 + (k 2 : ℂ) * hB)
          + ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * P * I_sq
      have hP0 : P = 0 := (mul_eq_zero.mp hP).resolve_left hK
      have hU : U = 0 := by
        funext i
        have := h1 i
        rw [hP0, hB] at this
        have h' : (-I * ω) * U i = 0 := by split_ifs at this <;> simpa using this
        exact (mul_eq_zero.mp h').resolve_left (by simp [I_ne_zero, hωc])
      rcases hnt with h | h | h
      · exact h hU
      · exact h hB
      · exact h hP0
    · have := buoyancy_mul_dispersion h
      have h0 := (mul_eq_zero.mp this).resolve_left hB
      unfold Dispersion
      exact_mod_cast sub_eq_zero.mp h0
  · intro hd
    have hdc : (ω : ℂ) ^ 2 * ksq k = (N : ℂ) ^ 2 * khsq k := by exact_mod_cast hd
    rw [ksq_eq] at hdc hK
    simp only [khsq] at hdc hK
    push_cast at hdc hK
    refine ⟨fun i => k i * (-I * k 2 / ksq k) / ω + (if i = 2 then I / ω else 0), 1,
      -I * k 2 / ksq k, ⟨fun i => ?_, ?_, ?_⟩, Or.inr (Or.inl one_ne_zero)⟩
    · rw [ksq_eq, khsq]; push_cast
      split_ifs
      · field_simp
        linear_combination (-((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2)) * I_sq
      · field_simp
        ring
    · simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte, add_zero, ksq_eq, khsq]
      push_cast
      field_simp
      ring
    · simp only [↓reduceIte, ksq_eq, khsq]
      push_cast
      field_simp
      linear_combination (-1 : ℂ) * hdc

/-- `ω² = N² sin² θ`, with `θ` the angle between `k` and the vertical. -/
theorem omega_sq_eq {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hk : k ≠ 0) (hd : Dispersion N k ω) :
    ω ^ 2 = N ^ 2 * (khsq k / ksq k) := by
  have := (ksq_pos hk).ne'
  unfold Dispersion at hd
  field_simp
  linarith

theorem khsq_le_ksq (k : Fin 3 → ℝ) : khsq k ≤ ksq k := by
  rw [ksq_eq]; nlinarith [sq_nonneg (k 2)]

/-- Internal waves only exist in the band `ω² ≤ N²`. -/
theorem omega_sq_le {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hk : k ≠ 0) (hd : Dispersion N k ω) :
    ω ^ 2 ≤ N ^ 2 := by
  have hK := ksq_pos hk
  unfold Dispersion at hd
  have : ω ^ 2 * ksq k ≤ N ^ 2 * ksq k := by
    rw [hd]; exact mul_le_mul_of_nonneg_left (khsq_le_ksq k) (sq_nonneg N)
  exact le_of_mul_le_mul_right this hK

/-- The top of the band `ω² = N²` is reached exactly by horizontal wavevectors. -/
theorem omega_sq_eq_N_sq_iff {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hk : k ≠ 0) (hN : N ≠ 0)
    (hd : Dispersion N k ω) : ω ^ 2 = N ^ 2 ↔ k 2 = 0 := by
  have hK := ksq_pos hk
  have hN2 : 0 < N ^ 2 := by positivity
  unfold Dispersion at hd
  rw [ksq_eq] at hd hK
  constructor
  · intro h
    rw [h] at hd
    have : N ^ 2 * k 2 ^ 2 = 0 := by linarith
    simpa [hN2.ne'] using this
  · intro h
    rw [h] at hd
    have hkh : khsq k ≠ 0 := by simpa [h] using hK.ne'
    simp at hd
    exact hd.resolve_right hkh

/-- No internal plane wave (nontrivial amplitude) exists above the buoyancy frequency. -/
theorem no_wave_above {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hk : k ≠ 0) (hω : N ^ 2 < ω ^ 2) :
    ¬ ∃ U B P, PolarSystem N k ω U B P ∧ Nontrivial U B P := by
  have hω0 : ω ≠ 0 := by
    rintro rfl; nlinarith [sq_nonneg N]
  rw [exists_nontrivial_iff hk hω0]
  intro hd
  exact absurd (omega_sq_le hk hd) (not_le.mpr hω)

/-- A purely vertical wavevector carries no oscillating internal wave. -/
theorem khsq_ne_zero {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    (hd : Dispersion N k ω) : khsq k ≠ 0 := by
  intro h
  unfold Dispersion at hd
  rw [h, mul_zero] at hd
  rcases mul_eq_zero.mp hd with h1 | h1
  · exact hω (pow_eq_zero_iff two_ne_zero |>.mp h1)
  · exact (ksq_pos hk).ne' h1

/-- Recovery of `N²` from one propagating plane wave `(k, ω)`. -/
theorem recover_N_sq {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    (hd : Dispersion N k ω) : N ^ 2 = ω ^ 2 * ksq k / khsq k := by
  have := khsq_ne_zero hk hω hd
  unfold Dispersion at hd
  field_simp
  linarith

/-- Recovery of `N ≥ 0`: `N = |ω| √(|k|² / |k_h|²) = |ω| / sin θ`. -/
theorem recover_N {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hN : 0 ≤ N) (hk : k ≠ 0) (hω : ω ≠ 0)
    (hd : Dispersion N k ω) : N = |ω| * Real.sqrt (ksq k / khsq k) := by
  have h := recover_N_sq hk hω hd
  rw [← Real.sqrt_sq hN, h, mul_div_assoc, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq_eq_abs]

/-- Uniqueness: two nonnegative buoyancy frequencies supporting a nontrivial plane wave with the
same `(k, ω)`, `ω ≠ 0`, coincide. -/
theorem N_unique {N₁ N₂ : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂) (hk : k ≠ 0)
    (hω : ω ≠ 0) (w₁ : ∃ U B P, PolarSystem N₁ k ω U B P ∧ Nontrivial U B P)
    (w₂ : ∃ U B P, PolarSystem N₂ k ω U B P ∧ Nontrivial U B P) : N₁ = N₂ := by
  rw [recover_N h₁ hk hω ((exists_nontrivial_iff hk hω).mp w₁),
    recover_N h₂ hk hω ((exists_nontrivial_iff hk hω).mp w₂)]

/-- Only `N²` is seen: the sign of `N` is invisible. -/
theorem polarSystem_neg (N : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (U : Fin 3 → ℂ) (B P : ℂ) :
    PolarSystem (-N) k ω U B P ↔ PolarSystem N k ω U B P := by
  simp [PolarSystem]

/-- The steady vortical mode: at `ω = 0` a nontrivial solution exists for every `N` and every
`k`, so zero-frequency data carry no information on `N`. -/
theorem vortical_mode (N : ℝ) (k : Fin 3 → ℝ) :
    ∃ U B P, PolarSystem N k 0 U B P ∧ Nontrivial U B P := by
  by_cases h : k 0 = 0 ∧ k 1 = 0
  · refine ⟨fun i => if i = 0 then 1 else 0, 0, 0, ⟨fun i => ?_, ?_, ?_⟩, Or.inl ?_⟩
    · fin_cases i <;> simp
    · simp [h.1]
    · simp
    · intro h0; simpa using congrFun h0 0
  · refine ⟨fun i => if i = 0 then -(k 1 : ℂ) else if i = 1 then (k 0 : ℂ) else 0, 0, 0,
      ⟨fun i => ?_, ?_, ?_⟩, Or.inl ?_⟩
    · fin_cases i <;> simp
    · simp [Fin.sum_univ_three]; ring
    · simp
    · intro h0
      apply h
      have a := congrFun h0 0
      have b := congrFun h0 1
      simp only [Fin.isValue, ↓reduceIte, Pi.zero_apply, neg_eq_zero, ofReal_eq_zero,
        one_ne_zero] at a b
      exact ⟨b, a⟩

/-- St Andrew's cross: at fixed `ω`, the dispersion relation is the double cone
`ω² k₃² = |k_h|² (N² - ω²)` about the vertical. -/
theorem dispersion_iff_cone (N : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) :
    Dispersion N k ω ↔ ω ^ 2 * k 2 ^ 2 = khsq k * (N ^ 2 - ω ^ 2) := by
  unfold Dispersion; rw [ksq_eq]
  constructor <;> intro h <;> linarith

/-- Recovery of `N²` from the cone slope `k₃² / |k_h|²` at one frequency. -/
theorem recover_N_sq_of_cone {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hkh : khsq k ≠ 0)
    (hd : Dispersion N k ω) : N ^ 2 = ω ^ 2 * (1 + k 2 ^ 2 / khsq k) := by
  rw [dispersion_iff_cone] at hd
  field_simp
  linarith

/-- Positive dispersion branch `ω(k) = N |k_h| / |k|`. -/
noncomputable def omegaFn (N : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  N * Real.sqrt (khsq k) / Real.sqrt (ksq k)

theorem omegaFn_dispersion (N : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    Dispersion N k (omegaFn N k) := by
  have hK := ksq_pos hk
  have hr : Real.sqrt (ksq k) ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  have h1 := Real.sq_sqrt hK.le
  have h2 := Real.sq_sqrt (show 0 ≤ khsq k by unfold khsq; positivity)
  unfold Dispersion omegaFn
  rw [div_pow, mul_pow, h1, h2]
  field_simp

/-- `ω` is homogeneous of degree `0` in `k`: only the propagation angle matters. -/
theorem omegaFn_smul (N : ℝ) (k : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    omegaFn N (c • k) = omegaFn N k := by
  have e1 : khsq (c • k) = c ^ 2 * khsq k := by simp [khsq]; ring
  have e2 : ksq (c • k) = c ^ 2 * ksq k := by simp [ksq, Fin.sum_univ_three]; ring
  have hc2 : Real.sqrt (c ^ 2) ≠ 0 := by positivity
  unfold omegaFn
  rw [e1, e2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c)]
  field_simp

/-- Group velocity `∇ₖ ω` (closed form), with `h = |k_h|`, `r = |k|`. -/
noncomputable def groupVel (N : ℝ) (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![N * k 0 * k 2 ^ 2 / (Real.sqrt (khsq k) * Real.sqrt (ksq k) ^ 3),
    N * k 1 * k 2 ^ 2 / (Real.sqrt (khsq k) * Real.sqrt (ksq k) ^ 3),
    -(N * Real.sqrt (khsq k) * k 2) / Real.sqrt (ksq k) ^ 3]

theorem hasDerivAt_ratio_sqrt (N : ℝ) {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (hf0 : 0 < f 0) (hg0 : 0 < g 0) :
    HasDerivAt (fun s => N * Real.sqrt (f s) / Real.sqrt (g s))
      (N * (f' / (2 * Real.sqrt (f 0)) * Real.sqrt (g 0)
        - Real.sqrt (f 0) * (g' / (2 * Real.sqrt (g 0)))) / Real.sqrt (g 0) ^ 2) 0 := by
  have h := HasDerivAt.div (HasDerivAt.const_mul N (hf.sqrt hf0.ne')) (hg.sqrt hg0.ne')
    (Real.sqrt_pos.mpr hg0).ne'
  convert h using 1
  ring

theorem update_khsq_ksq (k : Fin 3 → ℝ) (j : Fin 3) (s : ℝ) :
    khsq (Function.update k j (k j + s)) =
        khsq k + (if j = 2 then 0 else 2 * k j * s + s ^ 2) ∧
      ksq (Function.update k j (k j + s)) = ksq k + 2 * k j * s + s ^ 2 := by
  fin_cases j <;> refine ⟨?_, ?_⟩ <;> simp [khsq, ksq, Fin.sum_univ_three, Function.update] <;> ring

/-- The group velocity is the gradient of `ω`: coordinatewise derivatives at `k` (`k_h ≠ 0`). -/
theorem hasDerivAt_omegaFn (N : ℝ) {k : Fin 3 → ℝ} (hkh : khsq k ≠ 0) (j : Fin 3) :
    HasDerivAt (fun s => omegaFn N (Function.update k j (k j + s))) (groupVel N k j) 0 := by
  have hh : 0 < khsq k := lt_of_le_of_ne (by unfold khsq; positivity) (Ne.symm hkh)
  have hK : 0 < ksq k := lt_of_lt_of_le hh (khsq_le_ksq k)
  have sh := Real.sq_sqrt hh.le
  have sk := Real.sq_sqrt hK.le
  have ph : 0 < Real.sqrt (khsq k) := Real.sqrt_pos.mpr hh
  have pk : 0 < Real.sqrt (ksq k) := Real.sqrt_pos.mpr hK
  have ek : ksq k = khsq k + k 2 ^ 2 := ksq_eq k
  unfold omegaFn
  simp_rw [(update_khsq_ksq k j _).1, (update_khsq_ksq k j _).2]
  have dlin : ∀ a : ℝ, HasDerivAt (fun s : ℝ => a + 2 * k j * s + s ^ 2) (2 * k j) 0 := by
    intro a
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * k j)).const_add a).add
      ((hasDerivAt_id' (0 : ℝ)).pow 2)
    convert this using 1
    simp
  by_cases hj : j = 2
  · subst hj
    have hf : HasDerivAt (fun s : ℝ => khsq k + (if (2 : Fin 3) = 2 then 0 else
        2 * k 2 * s + s ^ 2)) 0 0 := by simpa using hasDerivAt_const (0 : ℝ) (khsq k)
    have := hasDerivAt_ratio_sqrt N hf (dlin (ksq k)) (by simpa using hh) (by simpa using hK)
    convert this using 1
    simp only [groupVel, Matrix.cons_val, ↓reduceIte, add_zero, mul_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul]
    field_simp
    ring
  · have hf : HasDerivAt (fun s : ℝ => khsq k + (if j = 2 then 0 else 2 * k j * s + s ^ 2))
        (2 * k j) 0 := by
      simp only [hj, ↓reduceIte]
      convert dlin (khsq k) using 1
      funext s; ring
    have := hasDerivAt_ratio_sqrt N hf (dlin (ksq k)) (by simpa using hh) (by simpa using hK)
    convert this using 1
    simp only [hj, ↓reduceIte, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    fin_cases j
    · simp only [groupVel, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      rw [sh, sk, ek]
      ring
    · simp only [groupVel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      rw [sh, sk, ek]
      ring
    · exact absurd rfl hj

/-- Energy propagates perpendicular to the phase: `c_g · k = 0`. -/
theorem groupVel_orthogonal (N : ℝ) {k : Fin 3 → ℝ} (hkh : khsq k ≠ 0) :
    ∑ i, groupVel N k i * k i = 0 := by
  have hh : 0 < khsq k := lt_of_le_of_ne (by unfold khsq; positivity) (Ne.symm hkh)
  have hK : 0 < ksq k := lt_of_lt_of_le hh (khsq_le_ksq k)
  have sh := Real.sq_sqrt hh.le
  have ph : 0 < Real.sqrt (khsq k) := Real.sqrt_pos.mpr hh
  have pk : 0 < Real.sqrt (ksq k) := Real.sqrt_pos.mpr hK
  simp only [Fin.sum_univ_three, groupVel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  set h := Real.sqrt (khsq k)
  set r := Real.sqrt (ksq k)
  have e : k 0 ^ 2 + k 1 ^ 2 = h ^ 2 := by rw [sh]; rfl
  field_simp
  linear_combination (N * k 2 ^ 2) * e

/-- Group speed `|c_g| = N |k₃| / |k|²`. -/
theorem groupVel_norm_sq (N : ℝ) {k : Fin 3 → ℝ} (hkh : khsq k ≠ 0) :
    ∑ i, groupVel N k i ^ 2 = N ^ 2 * k 2 ^ 2 / ksq k ^ 2 := by
  have hh : 0 < khsq k := lt_of_le_of_ne (by unfold khsq; positivity) (Ne.symm hkh)
  have hK : 0 < ksq k := lt_of_lt_of_le hh (khsq_le_ksq k)
  have sh := Real.sq_sqrt hh.le
  have sk := Real.sq_sqrt hK.le
  have ph : 0 < Real.sqrt (khsq k) := Real.sqrt_pos.mpr hh
  have pk : 0 < Real.sqrt (ksq k) := Real.sqrt_pos.mpr hK
  have ek : ksq k = khsq k + k 2 ^ 2 := ksq_eq k
  simp only [Fin.sum_univ_three, groupVel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  set h := Real.sqrt (khsq k)
  set r := Real.sqrt (ksq k)
  rw [← sk]
  have e : k 0 ^ 2 + k 1 ^ 2 = h ^ 2 := by rw [sh]; rfl
  have e2 : r ^ 2 = h ^ 2 + k 2 ^ 2 := by rw [sk, sh, ek]
  field_simp
  linear_combination (N ^ 2 * k 2 ^ 4) * e - (N ^ 2 * k 2 ^ 2 * h ^ 2) * e2

/-! ### Depth-dependent `N(z)`: MODEL-LEVEL statements (local / WKB reading)

For `N = N(z)` the statements below are about the local vertical wavenumber of the WKB ansatz and
about turning depths read off ray data; the WKB approximation itself is NOT proved here. -/

/-- Local vertical wavenumber squared `m² = |k_h|² (N² - ω²) / ω²`. -/
noncomputable def vertWavenumberSq (N ω kh2 : ℝ) : ℝ := kh2 * (N ^ 2 - ω ^ 2) / ω ^ 2

/-- With constant `N` the dispersion relation is exactly `k₃² = m²`. -/
theorem dispersion_iff_vert {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hω : ω ≠ 0) :
    Dispersion N k ω ↔ k 2 ^ 2 = vertWavenumberSq N ω (khsq k) := by
  rw [dispersion_iff_cone, vertWavenumberSq, eq_div_iff (pow_ne_zero 2 hω)]
  constructor <;> intro h <;> linarith

/-- MODEL: the wave is vertically oscillatory exactly where `ω² < N(z)²`, evanescent beyond. -/
theorem vert_pos_iff {N ω kh2 : ℝ} (hkh : 0 < kh2) (hω : ω ≠ 0) :
    0 < vertWavenumberSq N ω kh2 ↔ ω ^ 2 < N ^ 2 := by
  unfold vertWavenumberSq
  have hω2 : 0 < ω ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right hω2]
  constructor
  · intro h; by_contra h'; nlinarith [not_lt.mp h']
  · intro h; exact mul_pos hkh (by linarith)

/-- MODEL: a turning depth `N(z) = ω` exists for every frequency between the end values of a
continuous profile on `[a, b]`. -/
theorem exists_turning_depth {Nf : ℝ → ℝ} {a b ω : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn Nf (Set.Icc a b)) (h : ω ∈ Set.Icc (Nf a) (Nf b)) :
    ∃ z ∈ Set.Icc a b, Nf z = ω :=
  intermediate_value_Icc hab hc h

/-- MODEL: for a strictly monotone profile the turning depth is unique. -/
theorem turning_depth_unique {Nf : ℝ → ℝ} {S : Set ℝ} (hm : StrictMonoOn Nf S) {z₁ z₂ ω : ℝ}
    (h₁ : z₁ ∈ S) (h₂ : z₂ ∈ S) (e₁ : Nf z₁ = ω) (e₂ : Nf z₂ = ω) : z₁ = z₂ :=
  hm.injOn h₁ h₂ (e₁.trans e₂.symm)

/-- MODEL: turning-depth tomography. If every depth in `S` is the common turning depth of two
profiles at some frequency, the profiles agree on `S`. -/
theorem profile_eq_of_turning_depth {N₁ N₂ : ℝ → ℝ} {S : Set ℝ} (zt : ℝ → ℝ)
    (h₁ : ∀ ω, N₁ (zt ω) = ω) (h₂ : ∀ ω, N₂ (zt ω) = ω) (hs : ∀ z ∈ S, ∃ ω, zt ω = z) :
    Set.EqOn N₁ N₂ S := by
  intro z hz
  obtain ⟨ω, rfl⟩ := hs z hz
  rw [h₁, h₂]

/-- MODEL: equal turning sets at every frequency force equal profiles. -/
theorem profile_eq_of_turning_sets {N₁ N₂ : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ ω, {z | z ∈ S ∧ N₁ z = ω} = {z | z ∈ S ∧ N₂ z = ω}) : Set.EqOn N₁ N₂ S := by
  intro z hz
  exact ((Set.ext_iff.mp (h (N₁ z)) z).mp ⟨hz, rfl⟩).2.symm

/-- Capstone (constant `N ≥ 0`, exact linear Boussinesq): a nontrivial plane-wave solution with
`k ≠ 0`, `ω ≠ 0` exists iff `ω²|k|² = N²|k_h|²`; then `ω² ≤ N²` and
`N = |ω| √(|k|² / |k_h|²)` is recovered from the single pair `(k, ω)`. -/
theorem stratified_internal_wave_tomography {N : ℝ} {k : Fin 3 → ℝ} {ω : ℝ} (hN : 0 ≤ N)
    (hk : k ≠ 0) (hω : ω ≠ 0) :
    ((∃ U B P, Boussinesq N (fun i => wave (U i) k ω) (wave B k ω) (wave P k ω) ∧
        Nontrivial U B P) ↔ Dispersion N k ω) ∧
      (Dispersion N k ω → ω ^ 2 ≤ N ^ 2 ∧ N = |ω| * Real.sqrt (ksq k / khsq k)) := by
  refine ⟨?_, fun hd => ⟨omega_sq_le hk hd, recover_N hN hk hω hd⟩⟩
  rw [← exists_nontrivial_iff hk hω]
  simp only [boussinesq_wave_iff]

end MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D
