/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Chiral bi-isotropic (Drude–Born–Fedorov) Maxwell tomography in ℝ³

Track N3. A homogeneous, lossless, reciprocal chiral medium in the Drude–Born–Fedorov form
(Bohren 1974): time dependence `e^{-iωt}`, `∇×E = iωB`, `∇×H = -iωD`, with

  `D = ε (E + β ∇×E)`,  `B = μ (H + β ∇×H)`,   `ε, μ > 0`, `β ∈ ℝ`, `k |β| < 1`,

where `k = ω √(εμ)` and `η = √(μ/ε)`. Fields are maps `ℝ³ → ℂ³`
(`EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ`); `curl` is built from `fderiv`.

**Sign convention (pinned).** `k_L = k / (1 - kβ)`, `k_R = k / (1 + kβ)`, i.e. the dispatch's
`k_{L,R} = ω√(εμ) / (1 ∓ ωκ√(εμ))` with `κ = β`. The left Beltrami field `Q_L = E + iηH`
satisfies `∇×Q_L = k_L Q_L` and the right field `Q_R = E - iηH` satisfies `∇×Q_R = -k_R Q_R`.
Positive helicity (`ŝ × p = -ip`, e.g. `p = (1, i, 0)` along `ẑ`) travels with `k_L`.

## Main results

* `ChiralMedium.isDBFMaxwell_iff_beltrami`: for differentiable fields, Maxwell ⇔ the two
  decoupled Beltrami equations (Bohren split), via `ChiralMedium.beltrami_algebra`.
* `ChiralMedium.planeWave_dispersion`: a nonzero plane wave `e^{iq ŝ·x}` solves Maxwell only if
  `q = k_L` or `q = k_R`; `isDBFMaxwell_beltramiPlaneWave` gives the solutions.
* `ChiralMedium.activityE_eq`: optical activity. The `x̂`-launched solution is
  `e^{i k̄ z} (cos ρz, -sin ρz, 0)` with `k̄ = (k_L+k_R)/2` and rotatory power `ρ = (k_L-k_R)/2`.
* `ChiralMedium.halfSpace_traces`, `ChiralMedium.halfSpace_unique`: normal incidence from an
  achiral medium (`β₀ = 0`): `r = (η-η₀)/(η+η₀)`, `t = 2η/(η+η₀)`, independent of `β`.
* Recovery (`recoverε_eq`, `recoverμ_eq`, `recoverβ_eq`, `etaOfRefl_reflCoeff`) and
  uniqueness (`eq_of_data`); stability `abs_recoverβ_sub_le`, `abs_slowness_sub_le`.
* `ChiralMedium.rescale_spec`: `(ω, k_L, k_R)` alone do NOT determine `(ε, μ, β)`; the impedance
  datum is necessary (`ε ↦ ε/t`, `μ ↦ tμ` keeps `k_L, k_R`).
* `chiralBiIsotropicMaxwellTomography3D`: the collected statement.

## Scope

Homogeneous media only. Plane waves and normal incidence on one planar interface; no finite slab
(multiple reflections), no oblique incidence, no inhomogeneous `β(x)`. "Stability" is Lipschitz
stability of `β` and of the slowness `1/k` in `(k_L, k_R)` on `{k ≥ c > 0}`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D

open Complex Matrix


/-- A homogeneous lossless Drude–Born–Fedorov chiral medium. -/
structure ChiralMedium where
  ω : ℝ
  ε : ℝ
  μ : ℝ
  β : ℝ
  ω_pos : 0 < ω
  ε_pos : 0 < ε
  μ_pos : 0 < μ
  chiral_lt : ω * Real.sqrt (ε * μ) * |β| < 1

namespace ChiralMedium
variable (m : ChiralMedium)

def k : ℝ := m.ω * Real.sqrt (m.ε * m.μ)
def η : ℝ := Real.sqrt (m.μ / m.ε)
def kL : ℝ := m.k / (1 - m.k * m.β)
def kR : ℝ := m.k / (1 + m.k * m.β)

theorem k_pos : 0 < m.k := mul_pos m.ω_pos (Real.sqrt_pos.2 (mul_pos m.ε_pos m.μ_pos))
theorem η_pos : 0 < m.η := Real.sqrt_pos.2 (div_pos m.μ_pos m.ε_pos)

theorem abs_kβ_lt : |m.k * m.β| < 1 := by
  rw [abs_mul, abs_of_pos m.k_pos]; exact m.chiral_lt

theorem one_sub_kβ_pos : 0 < 1 - m.k * m.β := by
  have := (abs_lt.1 m.abs_kβ_lt).2; linarith
theorem one_add_kβ_pos : 0 < 1 + m.k * m.β := by
  have := (abs_lt.1 m.abs_kβ_lt).1; linarith

theorem kL_pos : 0 < m.kL := div_pos m.k_pos m.one_sub_kβ_pos
theorem kR_pos : 0 < m.kR := div_pos m.k_pos m.one_add_kβ_pos

theorem η_mul_k : m.η * m.k = m.ω * m.μ := by
  have hε := m.ε_pos; have hμ := m.μ_pos
  rw [η, k, mul_left_comm, ← Real.sqrt_mul (div_nonneg hμ.le hε.le)]
  have : m.μ / m.ε * (m.ε * m.μ) = m.μ ^ 2 := by field_simp
  rw [this, Real.sqrt_sq hμ.le]

theorem η_mul_ε : m.η * m.ε = Real.sqrt (m.ε * m.μ) := by
  have hε := m.ε_pos; have hμ := m.μ_pos
  calc m.η * m.ε = Real.sqrt (m.μ / m.ε) * Real.sqrt (m.ε ^ 2) := by
        rw [Real.sqrt_sq hε.le]; rfl
    _ = Real.sqrt (m.μ / m.ε * m.ε ^ 2) := (Real.sqrt_mul (div_nonneg hμ.le hε.le) _).symm
    _ = Real.sqrt (m.ε * m.μ) := by congr 1; field_simp

theorem ω_ε_η : m.ω * m.ε * m.η = m.k := by
  rw [k, ← η_mul_ε]; ring

end ChiralMedium

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev C3 := Fin 3 → ℂ

def pd (F : R3 → C3) (j : Fin 3) (x : R3) : C3 :=
  fderiv ℝ F x (EuclideanSpace.single j 1)

def curl (F : R3 → C3) (x : R3) : C3 :=
  ![pd F 1 x 2 - pd F 2 x 1, pd F 2 x 0 - pd F 0 x 2, pd F 0 x 1 - pd F 1 x 0]

theorem curl_add_smul {E H : R3 → C3} {x : R3} (hE : DifferentiableAt ℝ E x)
    (hH : DifferentiableAt ℝ H x) (c : ℂ) :
    curl (fun y => E y + c • H y) x = curl E x + c • curl H x := by
  have h : ∀ j, pd (fun y => E y + c • H y) j x = pd E j x + c • pd H j x := by
    intro j
    have : (fun y => E y + c • H y) = E + c • H := rfl
    rw [pd, this, fderiv_add hE (hH.const_smul c), fderiv_const_smul hH]
    rfl
  ext i; fin_cases i <;> simp [curl, h] <;> ring

open ChiralMedium in
/-- Time-harmonic (`e^{-iωt}`) Maxwell equations in the Drude–Born–Fedorov chiral medium
`D = ε (E + β ∇×E)`, `B = μ (H + β ∇×H)`: `∇×E = iωB`, `∇×H = -iωD`. -/
def IsDBFMaxwell (m : ChiralMedium) (E H : R3 → C3) : Prop :=
  ∀ x, curl E x = (I * m.ω * m.μ) • (H x + (m.β : ℂ) • curl H x) ∧
    curl H x = (-(I * m.ω * m.ε)) • (E x + (m.β : ℂ) • curl E x)

namespace ChiralMedium
variable (m : ChiralMedium)

/-- Left Beltrami field `Q_L = E + iηH`. -/
def QL (E H : R3 → C3) (x : R3) : C3 := E x + (I * m.η) • H x
/-- Right Beltrami field `Q_R = E - iηH`. -/
def QR (E H : R3 → C3) (x : R3) : C3 := E x - (I * m.η) • H x

theorem cI_mul_k : (I * m.ω * m.μ : ℂ) = (I * m.η) * m.k := by
  rw [mul_assoc, mul_assoc]; congr 1; exact_mod_cast m.η_mul_k.symm

theorem cI_ε : (I * m.η) * (-(I * m.ω * m.ε)) = m.k := by
  have h : (m.ω * m.ε * m.η : ℂ) = m.k := by exact_mod_cast m.ω_ε_η
  rw [← h]; ring_nf; rw [I_sq]; ring

theorem one_sub_ne : (1 - (m.k : ℂ) * m.β) ≠ 0 := by
  exact_mod_cast m.one_sub_kβ_pos.ne'
theorem one_add_ne : (1 + (m.k : ℂ) * m.β) ≠ 0 := by
  exact_mod_cast m.one_add_kβ_pos.ne'
theorem η_ne : (I * m.η : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast m.η_pos.ne')

/-- Pointwise algebra of the Beltrami split, in any complex vector space. -/
theorem beltrami_algebra {V : Type*} [AddCommGroup V] [Module ℂ V] (e h ce ch : V) :
    (ce = (I * m.ω * m.μ) • (h + (m.β : ℂ) • ch) ∧
      ch = (-(I * m.ω * m.ε)) • (e + (m.β : ℂ) • ce)) ↔
    (ce + (I * m.η) • ch = (m.kL : ℂ) • (e + (I * m.η) • h) ∧
      ce - (I * m.η) • ch = (-(m.kR : ℂ)) • (e - (I * m.η) • h)) := by
  have hL : (m.kL : ℂ) = m.k / (1 - m.k * m.β) := by simp [kL]
  have hR : (m.kR : ℂ) = m.k / (1 + m.k * m.β) := by simp [kR]
  have h1 := m.one_sub_ne; have h2 := m.one_add_ne; have h3 := m.η_ne
  rw [m.cI_mul_k, hL, hR]
  have hb : (-(I * m.ω * m.ε) : ℂ) = m.k / (I * m.η) := by
    rw [eq_div_iff h3, mul_comm, m.cI_ε]
  rw [hb]
  set c : ℂ := I * m.η
  set K : ℂ := (m.k : ℂ)
  set B : ℂ := (m.β : ℂ)
  constructor
  · rintro ⟨e1, e2⟩
    constructor
    · linear_combination (norm := skip) (1 - K * B)⁻¹ • (e1 + c • e2)
      match_scalars <;> field_simp <;> ring
    · linear_combination (norm := skip) (1 + K * B)⁻¹ • (e1 - c • e2)
      match_scalars <;> field_simp <;> ring
  · rintro ⟨e1, e2⟩
    constructor
    · linear_combination (norm := skip) ((1 - K * B) / 2) • e1 + ((1 + K * B) / 2) • e2
      match_scalars <;> field_simp <;> ring
    · linear_combination (norm := skip) ((1 - K * B) / (2 * c)) • e1 - ((1 + K * B) / (2 * c)) • e2
      match_scalars <;> field_simp <;> ring

end ChiralMedium
def toC3 (s : R3) : C3 := fun i => (s i : ℂ)

def planeWave (q : ℝ) (s : R3) (p : C3) (x : R3) : C3 :=
  Complex.exp (I * q * (inner ℝ s x : ℝ)) • p

theorem hasFDerivAt_planeWave (q : ℝ) (s : R3) (p : C3) (x : R3) :
    HasFDerivAt (planeWave q s p)
      ((Complex.exp (I * q * (inner ℝ s x : ℝ)) • (I * (q : ℂ)) •
        (Complex.ofRealCLM.comp (innerSL ℝ s))).smulRight p) x := by
  have h1 : HasFDerivAt (fun x : R3 => ((inner ℝ s x : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ s)) x :=
    (Complex.ofRealCLM.comp (innerSL ℝ s)).hasFDerivAt
  exact ((h1.const_mul (I * q)).cexp).smul_const p

theorem pd_planeWave (q : ℝ) (s : R3) (p : C3) (j : Fin 3) (x : R3) :
    pd (planeWave q s p) j x = (I * q * s j) • planeWave q s p x := by
  rw [pd, (hasFDerivAt_planeWave q s p x).fderiv]
  ext i
  simp [planeWave, ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_right]
  ring

theorem curl_planeWave (q : ℝ) (s : R3) (p : C3) (x : R3) :
    curl (planeWave q s p) x = Complex.exp (I * q * (inner ℝ s x : ℝ)) •
      ((I * q) • crossProduct (toC3 s) p) := by
  ext i
  fin_cases i <;>
  simp [curl, pd_planeWave, planeWave, crossProduct, toC3] <;> ring

namespace ChiralMedium
variable (m : ChiralMedium)

/-- **Beltrami split.** For differentiable fields, the DBF Maxwell system is equivalent to the
two decoupled Beltrami equations `∇×Q_L = k_L Q_L`, `∇×Q_R = -k_R Q_R`. -/
theorem isDBFMaxwell_iff_beltrami {E H : R3 → C3} (hE : Differentiable ℝ E)
    (hH : Differentiable ℝ H) :
    IsDBFMaxwell m E H ↔ ∀ x, curl (m.QL E H) x = (m.kL : ℂ) • m.QL E H x ∧
      curl (m.QR E H) x = (-(m.kR : ℂ)) • m.QR E H x := by
  have hL : ∀ x, curl (m.QL E H) x = curl E x + (I * m.η) • curl H x :=
    fun x => curl_add_smul (hE x) (hH x) _
  have hR : ∀ x, curl (m.QR E H) x = curl E x - (I * m.η) • curl H x := by
    intro x
    have : m.QR E H = fun y => E y + (-(I * m.η)) • H y := by
      funext y; simp [QR, sub_eq_add_neg, neg_smul]
    rw [this, curl_add_smul (hE x) (hH x)]; simp [sub_eq_add_neg, neg_smul]
  refine forall_congr' fun x => ?_
  rw [hL, hR, m.beltrami_algebra]; rfl

theorem differentiable_planeWave (q : ℝ) (s : R3) (p : C3) :
    Differentiable ℝ (planeWave q s p) :=
  fun x => (hasFDerivAt_planeWave q s p x).differentiableAt

theorem planeWave_add_smul (q : ℝ) (s : R3) (a b : C3) (c : ℂ) (x : R3) :
    planeWave q s a x + c • planeWave q s b x = planeWave q s (a + c • b) x := by
  simp only [planeWave, smul_add, smul_comm c]

end ChiralMedium

/-- `u ⨯₃ (u ⨯₃ v) = -v` for a real unit vector `u` and `v ⟂ u`. -/
theorem cross_cross_unit {s : R3} (hs : ‖s‖ = 1) {v : C3} (hv : toC3 s ⬝ᵥ v = 0) :
    toC3 s ⨯₃ (toC3 s ⨯₃ v) = -v := by
  have h1 : toC3 s ⬝ᵥ toC3 s = 1 := by
    have h := EuclideanSpace.norm_sq_eq s
    rw [hs] at h
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at h
    simp only [toC3, dotProduct, Fin.sum_univ_three]
    exact_mod_cast (by linarith : s 0 * s 0 + s 1 * s 1 + s 2 * s 2 = 1)
  rw [cross_cross_eq_smul_sub_smul', hv, h1]; simp

/-- Helicity eigen-equation: `i q (s ⨯ v) = κ v` with `v ≠ 0`, `κ ≠ 0` forces `q² = κ²`. -/
theorem sq_eq_of_helical {s : R3} (hs : ‖s‖ = 1) {q κ : ℝ} (hκ : κ ≠ 0) {v : C3} (hv : v ≠ 0)
    (h : (I * q) • (toC3 s ⨯₃ v) = (κ : ℂ) • v) : q ^ 2 = κ ^ 2 := by
  have hdot : toC3 s ⬝ᵥ v = 0 := by
    have := congrArg (fun w => toC3 s ⬝ᵥ w) h
    simp only [dotProduct_smul, dot_self_cross, smul_eq_mul, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast hκ)
  have h2 : (I * q) • (toC3 s ⨯₃ ((I * q) • (toC3 s ⨯₃ v))) =
      (I * q) • (toC3 s ⨯₃ ((κ : ℂ) • v)) := by rw [h]
  rw [map_smul, map_smul, cross_cross_unit hs hdot, smul_comm (I * (q : ℂ)) (κ : ℂ),
    h, smul_smul, smul_smul] at h2
  have hI : I * q * (I * q) = -(q : ℂ) ^ 2 := by ring_nf; rw [I_sq]; ring
  rw [hI] at h2
  have h3 : ((q : ℂ) ^ 2 - (κ : ℂ) ^ 2) • v = 0 := by linear_combination (norm := module) h2
  have := (smul_eq_zero.1 h3).resolve_right hv
  exact_mod_cast sub_eq_zero.1 this

theorem planeWave_apply_zero (q : ℝ) (s : R3) (p : C3) : planeWave q s p 0 = p := by
  simp [planeWave]

theorem planeWave_zero_amp (q : ℝ) (s : R3) : planeWave q s 0 = 0 := by
  funext x; simp [planeWave]

/-- Curl of a positive-helicity plane wave (`s ⨯ p = -i p`): `∇× = q`. -/
theorem curl_planeWave_of_helical_pos {q : ℝ} {s : R3} {p : C3} (hp : toC3 s ⨯₃ p = (-I) • p)
    (x : R3) : curl (planeWave q s p) x = (q : ℂ) • planeWave q s p x := by
  rw [curl_planeWave]
  change _ • ((I * q) • toC3 s ⨯₃ p) = (q : ℂ) • (_ • p)
  rw [hp, smul_smul, smul_smul, smul_smul]
  congr 1; ring_nf; rw [I_sq]; ring

/-- Curl of a negative-helicity plane wave (`s ⨯ p = i p`): `∇× = -q`. -/
theorem curl_planeWave_of_helical_neg {q : ℝ} {s : R3} {p : C3} (hp : toC3 s ⨯₃ p = I • p)
    (x : R3) : curl (planeWave q s p) x = (-(q : ℂ)) • planeWave q s p x := by
  rw [curl_planeWave]
  change _ • ((I * q) • toC3 s ⨯₃ p) = (-(q : ℂ)) • (_ • p)
  rw [hp, smul_smul, smul_smul, smul_smul]
  congr 1; ring_nf; rw [I_sq]; ring

namespace ChiralMedium
variable (m : ChiralMedium)

/-- **Dispersion relation.** A nonzero DBF plane-wave pair with wavevector `q s` (`q > 0`,
`‖s‖ = 1`) has `q = k_L` or `q = k_R`. -/
theorem planeWave_dispersion {q : ℝ} (hq : 0 < q) {s : R3} (hs : ‖s‖ = 1) {a b : C3}
    (hab : a ≠ 0 ∨ b ≠ 0) (h : IsDBFMaxwell m (planeWave q s a) (planeWave q s b)) :
    q = m.kL ∨ q = m.kR := by
  have hB := ((m.isDBFMaxwell_iff_beltrami (differentiable_planeWave _ _ _)
    (differentiable_planeWave _ _ _)).1 h) 0
  have hQL : m.QL (planeWave q s a) (planeWave q s b) = planeWave q s (a + (I * m.η) • b) :=
    funext fun x => planeWave_add_smul q s a b _ x
  have hQR : m.QR (planeWave q s a) (planeWave q s b) =
      planeWave q s (a + (-(I * m.η)) • b) := by
    funext x; rw [← planeWave_add_smul]; simp [QR, sub_eq_add_neg, neg_smul]
  rw [hQL, hQR, curl_planeWave, curl_planeWave] at hB
  simp only [planeWave, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_smul] at hB
  by_cases hv : a + (I * m.η) • b = 0
  · have hw : a + (-(I * m.η)) • b ≠ 0 := by
      intro hw
      have hb : b = 0 := by
        have h2 : ((2 : ℂ) * (I * m.η)) • b = 0 := by
          linear_combination (norm := module) hv - hw
        exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero m.η_ne)
      subst hb
      rw [smul_zero, add_zero] at hv; subst hv; simp at hab
    have h2 : (I * q) • (toC3 s ⨯₃ (a + (-(I * m.η)) • b)) =
        ((-m.kR : ℝ) : ℂ) • (a + (-(I * m.η)) • b) := by rw [Complex.ofReal_neg]; exact hB.2
    have := sq_eq_of_helical hs (neg_ne_zero.2 m.kR_pos.ne') hw h2
    rw [neg_sq] at this
    exact Or.inr ((sq_eq_sq₀ hq.le m.kR_pos.le).1 this)
  · have := sq_eq_of_helical hs m.kL_pos.ne' hv hB.1
    exact Or.inl ((sq_eq_sq₀ hq.le m.kL_pos.le).1 this)

/-- **Beltrami plane waves solve DBF Maxwell.** Positive helicity travels with `k_L`, negative
helicity with `k_R`; `H = η⁻¹ s ⨯ E` in each helicity channel. -/
theorem isDBFMaxwell_beltramiPlaneWave {s : R3} {pp pm : C3} (hp : toC3 s ⨯₃ pp = (-I) • pp)
    (hm : toC3 s ⨯₃ pm = I • pm) :
    IsDBFMaxwell m (fun x => planeWave m.kL s pp x + planeWave m.kR s pm x)
      (fun x => planeWave m.kL s ((-I / m.η) • pp) x + planeWave m.kR s ((I / m.η) • pm) x) := by
  have hη : (m.η : ℂ) ≠ 0 := by exact_mod_cast m.η_pos.ne'
  have hd : ∀ (q : ℝ) (p : C3), Differentiable ℝ (planeWave q s p) :=
    fun q p => differentiable_planeWave q s p
  have hE : Differentiable ℝ (fun x => planeWave m.kL s pp x + planeWave m.kR s pm x) :=
    fun x => (hd _ _ x).add (hd _ _ x)
  have hH : Differentiable ℝ (fun x => planeWave m.kL s ((-I / m.η) • pp) x +
      planeWave m.kR s ((I / m.η) • pm) x) := fun x => (hd _ _ x).add (hd _ _ x)
  rw [m.isDBFMaxwell_iff_beltrami hE hH]
  have hQL : m.QL (fun x => planeWave m.kL s pp x + planeWave m.kR s pm x)
      (fun x => planeWave m.kL s ((-I / m.η) • pp) x + planeWave m.kR s ((I / m.η) • pm) x) =
      planeWave m.kL s ((2 : ℂ) • pp) := by
    funext x
    simp only [QL, planeWave]
    match_scalars <;> field_simp <;> ring_nf <;> simp [I_sq]
    norm_num
  have hQR : m.QR (fun x => planeWave m.kL s pp x + planeWave m.kR s pm x)
      (fun x => planeWave m.kL s ((-I / m.η) • pp) x + planeWave m.kR s ((I / m.η) • pm) x) =
      planeWave m.kR s ((2 : ℂ) • pm) := by
    funext x
    simp only [QR, planeWave]
    match_scalars <;> field_simp <;> ring_nf <;> simp [I_sq]
    norm_num
  intro x
  rw [hQL, hQR]
  refine ⟨curl_planeWave_of_helical_pos ?_ x, curl_planeWave_of_helical_neg ?_ x⟩
  · rw [map_smul, hp, smul_comm]
  · rw [map_smul, hm, smul_comm]

end ChiralMedium

/-- The unit vector `ẑ`. -/
def zhat : R3 := EuclideanSpace.single 2 1
/-- Positive-helicity (left-circular in this convention) Jones vector `(1, i, 0)`. -/
def pPlus : C3 := ![1, I, 0]
/-- Negative-helicity Jones vector `(1, -i, 0)`. -/
def pMinus : C3 := ![1, -I, 0]

theorem inner_zhat (x : R3) : inner ℝ zhat x = x 2 := by
  simp [zhat, EuclideanSpace.inner_single_left]

theorem toC3_zhat : toC3 zhat = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [toC3, zhat]

theorem zhat_cross (v : C3) : toC3 zhat ⨯₃ v = ![-v 1, v 0, 0] := by
  rw [toC3_zhat, cross_apply]; ext i; fin_cases i <;> simp

theorem zhat_cross_pPlus : toC3 zhat ⨯₃ pPlus = (-I) • pPlus := by
  rw [zhat_cross]; ext i; fin_cases i <;> simp [pPlus]

theorem zhat_cross_pMinus : toC3 zhat ⨯₃ pMinus = I • pMinus := by
  rw [zhat_cross]; ext i; fin_cases i <;> simp [pMinus]

theorem norm_zhat : ‖zhat‖ = 1 := by simp [zhat]

namespace ChiralMedium
variable (m : ChiralMedium)

/-- The left-circular wave along `ẑ` with wavenumber `k_L`. -/
theorem isDBFMaxwell_leftCircular :
    IsDBFMaxwell m (planeWave m.kL zhat pPlus) (planeWave m.kL zhat ((-I / m.η) • pPlus)) := by
  have h := m.isDBFMaxwell_beltramiPlaneWave zhat_cross_pPlus (pm := 0) (by simp)
  simpa [planeWave_zero_amp] using h

/-- The right-circular wave along `ẑ` with wavenumber `k_R`. -/
theorem isDBFMaxwell_rightCircular :
    IsDBFMaxwell m (planeWave m.kR zhat pMinus) (planeWave m.kR zhat ((I / m.η) • pMinus)) := by
  have h := m.isDBFMaxwell_beltramiPlaneWave (pp := 0) (by simp) zhat_cross_pMinus
  simpa [planeWave_zero_amp] using h

/-- Mean phase rate `(k_L + k_R) / 2`. -/
def meanPhase : ℝ := (m.kL + m.kR) / 2
/-- Optical rotatory power `(k_L - k_R) / 2` (rotation angle per unit length). -/
def rotatoryPower : ℝ := (m.kL - m.kR) / 2

/-- Electric field of the optical-activity solution: `x̂`-polarized at `z = 0`. -/
def activityE (x : R3) : C3 :=
  planeWave m.kL zhat ((1 / 2 : ℂ) • pPlus) x + planeWave m.kR zhat ((1 / 2 : ℂ) • pMinus) x
/-- Magnetic field of the optical-activity solution. -/
def activityH (x : R3) : C3 :=
  planeWave m.kL zhat ((-I / m.η) • (1 / 2 : ℂ) • pPlus) x +
    planeWave m.kR zhat ((I / m.η) • (1 / 2 : ℂ) • pMinus) x

theorem isDBFMaxwell_activity : IsDBFMaxwell m m.activityE m.activityH := by
  refine m.isDBFMaxwell_beltramiPlaneWave ?_ ?_
  · rw [map_smul, zhat_cross_pPlus, smul_comm]
  · rw [map_smul, zhat_cross_pMinus, smul_comm]

/-- **Optical activity.** A linearly polarized wave in the chiral medium keeps linear
polarization, with phase `e^{i k̄ z}` and plane of polarization rotated by `-ρ z`,
`k̄ = (k_L+k_R)/2`, `ρ = (k_L-k_R)/2`. -/
theorem activityE_eq (x : R3) :
    m.activityE x = Complex.exp (I * m.meanPhase * x 2) •
      ![Complex.cos (m.rotatoryPower * x 2), -Complex.sin (m.rotatoryPower * x 2), 0] := by
  have e1 : Complex.exp (I * m.kL * x 2) =
      Complex.exp (I * m.meanPhase * x 2) * Complex.exp (m.rotatoryPower * x 2 * I) := by
    rw [← Complex.exp_add]; congr 1; simp only [meanPhase, rotatoryPower]; push_cast; ring
  have e2 : Complex.exp (I * m.kR * x 2) =
      Complex.exp (I * m.meanPhase * x 2) * Complex.exp (-(m.rotatoryPower * x 2) * I) := by
    rw [← Complex.exp_add]; congr 1; simp only [meanPhase, rotatoryPower]; push_cast; ring
  simp only [activityE, planeWave, inner_zhat]
  ext i; fin_cases i
  · simp [pPlus, pMinus, e1, e2, Complex.cos]; ring
  · simp [pPlus, pMinus, e1, e2, Complex.sin]; ring
  · simp [pPlus, pMinus]

theorem activityE_zero_plane (x : R3) (hx : x 2 = 0) : m.activityE x = ![1, 0, 0] := by
  rw [activityE_eq, hx]; simp

end ChiralMedium

theorem curl_add {E G : R3 → C3} {x : R3} (hE : DifferentiableAt ℝ E x)
    (hG : DifferentiableAt ℝ G x) : curl (fun y => E y + G y) x = curl E x + curl G x := by
  simpa using curl_add_smul hE hG 1

theorem toC3_neg (s : R3) : toC3 (-s) = -toC3 s := by ext i; simp [toC3]

namespace ChiralMedium
variable (m : ChiralMedium)

/-- Superposition: DBF solutions add. -/
theorem isDBFMaxwell_add {E₁ H₁ E₂ H₂ : R3 → C3} (hE₁ : Differentiable ℝ E₁)
    (hH₁ : Differentiable ℝ H₁) (hE₂ : Differentiable ℝ E₂) (hH₂ : Differentiable ℝ H₂)
    (h₁ : IsDBFMaxwell m E₁ H₁) (h₂ : IsDBFMaxwell m E₂ H₂) :
    IsDBFMaxwell m (fun x => E₁ x + E₂ x) (fun x => H₁ x + H₂ x) := by
  intro x
  rw [curl_add (hE₁ x) (hE₂ x), curl_add (hH₁ x) (hH₂ x)]
  obtain ⟨a₁, b₁⟩ := h₁ x
  obtain ⟨a₂, b₂⟩ := h₂ x
  exact ⟨by linear_combination (norm := module) a₁ + a₂,
    by linear_combination (norm := module) b₁ + b₂⟩

/-- In an achiral medium (`β = 0`) every transverse plane wave, with `H = η⁻¹ s ⨯ E`, solves
Maxwell. -/
theorem isDBFMaxwell_achiral_planeWave (hβ : m.β = 0) {s : R3} (hs : ‖s‖ = 1) {a : C3}
    (ha : toC3 s ⬝ᵥ a = 0) :
    IsDBFMaxwell m (planeWave m.k s a) (planeWave m.k s ((1 / m.η : ℂ) • (toC3 s ⨯₃ a))) := by
  have hη : (m.η : ℂ) ≠ 0 := by exact_mod_cast m.η_pos.ne'
  have h1 : (m.ω * m.μ : ℂ) = m.η * m.k := by exact_mod_cast m.η_mul_k.symm
  have h2 : (m.ω * m.ε : ℂ) = m.k / m.η := by
    rw [eq_div_iff hη]; exact_mod_cast m.ω_ε_η
  intro x
  rw [hβ, curl_planeWave, curl_planeWave]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, planeWave, map_smul,
    cross_cross_unit hs ha]
  constructor
  · rw [show (I * m.ω * m.μ : ℂ) = I * (m.η * m.k) by rw [mul_assoc, h1]]
    match_scalars; field_simp
  · rw [show (I * m.ω * m.ε : ℂ) = I * (m.k / m.η) by rw [mul_assoc, h2]]
    match_scalars; field_simp

end ChiralMedium

/-- Normal-incidence reflection coefficient `r = (η - η₀) / (η + η₀)`. -/
def reflCoeff (η₀ η : ℝ) : ℝ := (η - η₀) / (η + η₀)
/-- Normal-incidence transmission coefficient `t = 2η / (η + η₀)`. -/
def transCoeff (η₀ η : ℝ) : ℝ := 2 * η / (η + η₀)
/-- Impedance from reflection: `η = η₀ (1 + r) / (1 - r)`. -/
def etaOfRefl (η₀ r : ℝ) : ℝ := η₀ * (1 + r) / (1 - r)

/-- Positive-helicity coordinate of a transverse vector: `c = c₊ (1,i,0) + c₋ (1,-i,0)`. -/
def cPlus (c : C3) : ℂ := (c 0 - I * c 1) / 2
/-- Negative-helicity coordinate of a transverse vector. -/
def cMinus (c : C3) : ℂ := (c 0 + I * c 1) / 2

theorem helical_decomp {c : C3} (hc : c 2 = 0) : cPlus c • pPlus + cMinus c • pMinus = c := by
  ext i; fin_cases i <;> simp [cPlus, cMinus, pPlus, pMinus, hc] <;> ring_nf
  simp [I_sq]

namespace ChiralMedium
variable (m : ChiralMedium)

/-- Vacuum-side electric field: incident `a e^{ik₀z}` plus reflected `b e^{-ik₀z}`. -/
def vacE (a b : C3) (x : R3) : C3 :=
  planeWave m.k zhat a x + planeWave m.k (-zhat) b x
/-- Vacuum-side magnetic field, `H = η₀⁻¹ s ⨯ E` for each wave. -/
def vacH (a b : C3) (x : R3) : C3 :=
  planeWave m.k zhat ((1 / m.η : ℂ) • (toC3 zhat ⨯₃ a)) x +
    planeWave m.k (-zhat) ((1 / m.η : ℂ) • (toC3 (-zhat) ⨯₃ b)) x
/-- Transmitted electric field in the chiral medium: helicity `±` parts travel with `k_L, k_R`. -/
def trE (c : C3) (x : R3) : C3 :=
  planeWave m.kL zhat (cPlus c • pPlus) x + planeWave m.kR zhat (cMinus c • pMinus) x
/-- Transmitted magnetic field in the chiral medium. -/
def trH (c : C3) (x : R3) : C3 :=
  planeWave m.kL zhat ((-I / m.η) • cPlus c • pPlus) x +
    planeWave m.kR zhat ((I / m.η) • cMinus c • pMinus) x

theorem isDBFMaxwell_vac (hβ : m.β = 0) {a b : C3} (ha : a 2 = 0) (hb : b 2 = 0) :
    IsDBFMaxwell m (m.vacE a b) (m.vacH a b) := by
  have hd : ∀ (s : R3) (p : C3), Differentiable ℝ (planeWave m.k s p) :=
    fun s p => differentiable_planeWave _ s p
  refine m.isDBFMaxwell_add (hd _ _) (hd _ _) (hd _ _) (hd _ _)
    (m.isDBFMaxwell_achiral_planeWave hβ norm_zhat ?_)
    (m.isDBFMaxwell_achiral_planeWave hβ (by rw [norm_neg, norm_zhat]) ?_)
  · rw [toC3_zhat]; simp [dotProduct, Fin.sum_univ_three, ha]
  · rw [toC3_neg, toC3_zhat]; simp [dotProduct, Fin.sum_univ_three, hb]

theorem isDBFMaxwell_tr (c : C3) : IsDBFMaxwell m (m.trE c) (m.trH c) := by
  refine m.isDBFMaxwell_beltramiPlaneWave ?_ ?_
  · rw [map_smul, zhat_cross_pPlus, smul_comm]
  · rw [map_smul, zhat_cross_pMinus, smul_comm]

theorem planeWave_zhat_plane {q : ℝ} {p : C3} {x : R3} (hx : x 2 = 0) :
    planeWave q zhat p x = p := by simp [planeWave, inner_zhat, hx]

theorem planeWave_neg_zhat_plane {q : ℝ} {p : C3} {x : R3} (hx : x 2 = 0) :
    planeWave q (-zhat) p x = p := by simp [planeWave, inner_neg_left, inner_zhat, hx]

theorem trE_plane {c : C3} (hc : c 2 = 0) {x : R3} (hx : x 2 = 0) : m.trE c x = c := by
  rw [trE, planeWave_zhat_plane hx, planeWave_zhat_plane hx, helical_decomp hc]

theorem trH_plane (c : C3) {x : R3} (hx : x 2 = 0) :
    m.trH c x = (1 / m.η : ℂ) • (toC3 zhat ⨯₃ c) := by
  have hη : (m.η : ℂ) ≠ 0 := by exact_mod_cast m.η_pos.ne'
  rw [trH, planeWave_zhat_plane hx, planeWave_zhat_plane hx, zhat_cross]
  ext i; fin_cases i <;> simp [cPlus, cMinus, pPlus, pMinus] <;> field_simp <;> ring_nf
    <;> simp [I_sq]

end ChiralMedium

namespace ChiralMedium

theorem vacE_plane (m₀ : ChiralMedium) (a b : C3) {x : R3} (hx : x 2 = 0) :
    m₀.vacE a b x = a + b := by
  rw [vacE, planeWave_zhat_plane hx, planeWave_neg_zhat_plane hx]

theorem vacH_plane (m₀ : ChiralMedium) (a b : C3) {x : R3} (hx : x 2 = 0) :
    m₀.vacH a b x = (1 / m₀.η : ℂ) • (toC3 zhat ⨯₃ a - toC3 zhat ⨯₃ b) := by
  rw [vacH, planeWave_zhat_plane hx, planeWave_neg_zhat_plane hx, toC3_neg, map_neg,
    LinearMap.neg_apply, smul_sub, sub_eq_add_neg, smul_neg]

/-- **Half-space reflection, existence.** With `b = r a`, `c = t a`, the vacuum fields
(incident + reflected) and the chiral transmitted fields have equal (full, hence tangential)
traces on the interface `z = 0`. Neither coefficient depends on the chirality `β`. -/
theorem halfSpace_traces (m₀ m : ChiralMedium) {a : C3} (ha : a 2 = 0) {x : R3} (hx : x 2 = 0) :
    m₀.vacE a ((reflCoeff m₀.η m.η : ℂ) • a) x = m.trE ((transCoeff m₀.η m.η : ℂ) • a) x ∧
      m₀.vacH a ((reflCoeff m₀.η m.η : ℂ) • a) x =
        m.trH ((transCoeff m₀.η m.η : ℂ) • a) x := by
  have h0 : (m₀.η : ℂ) ≠ 0 := by exact_mod_cast m₀.η_pos.ne'
  have h1 : (m.η : ℂ) ≠ 0 := by exact_mod_cast m.η_pos.ne'
  have h2 : (m.η + m₀.η : ℂ) ≠ 0 := by exact_mod_cast (add_pos m.η_pos m₀.η_pos).ne'
  rw [vacE_plane _ _ _ hx, vacH_plane _ _ _ hx, m.trE_plane (by simp [ha]) hx, m.trH_plane _ hx]
  simp only [zhat_cross, reflCoeff, transCoeff]
  constructor <;> ext i <;> fin_cases i <;> simp [ha] <;> field_simp <;> ring

/-- **Half-space reflection, uniqueness.** Any transverse reflected amplitude `b` and transmitted
amplitude `c` that match the traces at the origin are `b = r a`, `c = t a`. -/
theorem halfSpace_unique (m₀ m : ChiralMedium) {a b c : C3} (hb : b 2 = 0) (hc : c 2 = 0)
    (hE : m₀.vacE a b 0 = m.trE c 0) (hH : m₀.vacH a b 0 = m.trH c 0) :
    b = (reflCoeff m₀.η m.η : ℂ) • a ∧ c = (transCoeff m₀.η m.η : ℂ) • a := by
  have hx : (0 : R3) 2 = 0 := rfl
  have h0 : (m₀.η : ℂ) ≠ 0 := by exact_mod_cast m₀.η_pos.ne'
  have h1 : (m.η : ℂ) ≠ 0 := by exact_mod_cast m.η_pos.ne'
  have h2 : (m.η + m₀.η : ℂ) ≠ 0 := by exact_mod_cast (add_pos m.η_pos m₀.η_pos).ne'
  rw [vacE_plane _ _ _ hx, m.trE_plane hc hx] at hE
  rw [vacH_plane _ _ _ hx, m.trH_plane _ hx] at hH
  simp only [zhat_cross] at hH
  have e0 : a 0 + b 0 = c 0 := by simpa using congrFun hE 0
  have e1 : a 1 + b 1 = c 1 := by simpa using congrFun hE 1
  have e2 : a 2 = 0 := by simpa [hb, hc] using congrFun hE 2
  have f0 : (m₀.η : ℂ)⁻¹ * (-a 1 + b 1) = -((m.η : ℂ)⁻¹ * c 1) := by
    simpa using congrFun hH 0
  have f1 : (m₀.η : ℂ)⁻¹ * (a 0 - b 0) = (m.η : ℂ)⁻¹ * c 0 := by simpa using congrFun hH 1
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i
  · change b 0 = (reflCoeff m₀.η m.η : ℂ) * a 0
    rw [reflCoeff]; push_cast; rw [div_mul_eq_mul_div, eq_div_iff h2]
    linear_combination (norm := skip) (-((m.η : ℂ) * m₀.η)) * f1 + (m₀.η : ℂ) * e0
    field_simp; ring
  · change b 1 = (reflCoeff m₀.η m.η : ℂ) * a 1
    rw [reflCoeff]; push_cast; rw [div_mul_eq_mul_div, eq_div_iff h2]
    linear_combination (norm := skip) ((m.η : ℂ) * m₀.η) * f0 + (m₀.η : ℂ) * e1
    field_simp; ring
  · change b 2 = (reflCoeff m₀.η m.η : ℂ) * a 2
    rw [hb, e2, mul_zero]
  · change c 0 = (transCoeff m₀.η m.η : ℂ) * a 0
    rw [transCoeff]; push_cast; rw [div_mul_eq_mul_div, eq_div_iff h2]
    linear_combination (norm := skip) (-((m.η : ℂ) * m₀.η)) * f1 - (m.η : ℂ) * e0
    field_simp; ring
  · change c 1 = (transCoeff m₀.η m.η : ℂ) * a 1
    rw [transCoeff]; push_cast; rw [div_mul_eq_mul_div, eq_div_iff h2]
    linear_combination (norm := skip) ((m.η : ℂ) * m₀.η) * f0 - (m.η : ℂ) * e1
    field_simp; ring
  · change c 2 = (transCoeff m₀.η m.η : ℂ) * a 2
    rw [hc, e2, mul_zero]

end ChiralMedium

/-- Achiral wavenumber recovered from `k_L, k_R`: the harmonic mean `2 k_L k_R / (k_L + k_R)`. -/
def recoverK (kL kR : ℝ) : ℝ := 2 * kL * kR / (kL + kR)
/-- Chirality recovered from `k_L, k_R`: `β = (k_L - k_R) / (2 k_L k_R) = (1/k_R - 1/k_L)/2`. -/
def recoverβ (kL kR : ℝ) : ℝ := (kL - kR) / (2 * kL * kR)
/-- Permittivity from `(ω, k_L, k_R, η)`: `ε = k / (ω η)`. -/
def recoverε (ω kL kR η : ℝ) : ℝ := recoverK kL kR / (ω * η)
/-- Permeability from `(ω, k_L, k_R, η)`: `μ = k η / ω`. -/
def recoverμ (ω kL kR η : ℝ) : ℝ := recoverK kL kR * η / ω

namespace ChiralMedium
variable (m : ChiralMedium)

theorem recoverK_eq : recoverK m.kL m.kR = m.k := by
  have h1 := m.one_sub_kβ_pos.ne'; have h2 := m.one_add_kβ_pos.ne'; have hk := m.k_pos.ne'
  simp only [recoverK, kL, kR]
  field_simp; ring

theorem recoverβ_eq : recoverβ m.kL m.kR = m.β := by
  have h1 := m.one_sub_kβ_pos.ne'; have h2 := m.one_add_kβ_pos.ne'; have hk := m.k_pos.ne'
  simp only [recoverβ, kL, kR]
  field_simp; ring

theorem recoverε_eq : recoverε m.ω m.kL m.kR m.η = m.ε := by
  rw [recoverε, recoverK_eq, ← m.ω_ε_η]
  have := m.ω_pos.ne'; have := m.η_pos.ne'
  field_simp

theorem recoverμ_eq : recoverμ m.ω m.kL m.kR m.η = m.μ := by
  rw [recoverμ, recoverK_eq, mul_comm, m.η_mul_k]
  have := m.ω_pos.ne'
  field_simp

end ChiralMedium

theorem etaOfRefl_reflCoeff {η₀ η : ℝ} (h₀ : 0 < η₀) (h : 0 < η) :
    etaOfRefl η₀ (reflCoeff η₀ η) = η := by
  have h2 : η + η₀ ≠ 0 := (add_pos h h₀).ne'
  have h3 : 1 - reflCoeff η₀ η ≠ 0 := by
    rw [reflCoeff, one_sub_div h2]; exact div_ne_zero (by linarith) h2
  rw [etaOfRefl, div_eq_iff h3, reflCoeff]
  field_simp; ring

theorem reflCoeff_injective {η₀ η η' : ℝ} (h₀ : 0 < η₀) (h : 0 < η) (h' : 0 < η')
    (hr : reflCoeff η₀ η = reflCoeff η₀ η') : η = η' := by
  rw [← etaOfRefl_reflCoeff h₀ h, hr, etaOfRefl_reflCoeff h₀ h']

namespace ChiralMedium

theorem ext' {m m' : ChiralMedium} (hω : m.ω = m'.ω) (hε : m.ε = m'.ε) (hμ : m.μ = m'.μ)
    (hβ : m.β = m'.β) : m = m' := by
  cases m; cases m'; simp_all

/-- **Identifiability with impedance.** `(ω, k_L, k_R, η)` determine the medium. -/
theorem eq_of_data {m m' : ChiralMedium} (hω : m.ω = m'.ω) (hL : m.kL = m'.kL)
    (hR : m.kR = m'.kR) (hη : m.η = m'.η) : m = m' := by
  refine ext' hω ?_ ?_ ?_
  · rw [← m.recoverε_eq, ← m'.recoverε_eq, hω, hL, hR, hη]
  · rw [← m.recoverμ_eq, ← m'.recoverμ_eq, hω, hL, hR, hη]
  · rw [← m.recoverβ_eq, ← m'.recoverβ_eq, hL, hR]

/-- Rescaling `ε ↦ ε / t`, `μ ↦ t μ` keeps `εμ`, `k_L`, `k_R`. -/
def rescale (m : ChiralMedium) (t : ℝ) (ht : 0 < t) : ChiralMedium where
  ω := m.ω
  ε := m.ε / t
  μ := m.μ * t
  β := m.β
  ω_pos := m.ω_pos
  ε_pos := div_pos m.ε_pos ht
  μ_pos := mul_pos m.μ_pos ht
  chiral_lt := by
    have : m.ε / t * (m.μ * t) = m.ε * m.μ := by field_simp
    rw [this]; exact m.chiral_lt

/-- **Non-identifiability without impedance.** For every `t > 0`, `t ≠ 1`, the rescaled medium
has the same `ω, k_L, k_R` (hence the same plane-wave dispersion and optical activity) but is a
different medium, with impedance `t η`. -/
theorem rescale_spec (m : ChiralMedium) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    (m.rescale t ht).ω = m.ω ∧ (m.rescale t ht).kL = m.kL ∧ (m.rescale t ht).kR = m.kR ∧
      (m.rescale t ht).η = t * m.η ∧ m.rescale t ht ≠ m := by
  have hεμ : m.ε / t * (m.μ * t) = m.ε * m.μ := by field_simp
  have hk : (m.rescale t ht).k = m.k := by simp only [k, rescale, hεμ]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [kL, hk]; rfl
  · simp only [kR, hk]; rfl
  · simp only [η, rescale]
    rw [show m.μ * t / (m.ε / t) = t ^ 2 * (m.μ / m.ε) by field_simp,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  · intro h
    have := congrArg ChiralMedium.ε h
    simp only [rescale] at this
    rw [div_eq_iff ht.ne'] at this
    exact ht1 (mul_left_cancel₀ m.ε_pos.ne' (by linarith))

end ChiralMedium

theorem abs_inv_sub_inv_le {c u v : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v) :
    |1 / u - 1 / v| ≤ |u - v| / c ^ 2 := by
  have hu0 : 0 < u := hc.trans_le hu; have hv0 : 0 < v := hc.trans_le hv
  rw [div_sub_div _ _ hu0.ne' hv0.ne', abs_div, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm]
  simp only [one_mul, mul_one]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by nlinarith [mul_le_mul hu hv hc.le hu0.le])

/-- **Lipschitz stability of the chirality.** On wavenumbers `≥ c > 0`,
`|β - β'| ≤ (|k_L - k_L'| + |k_R - k_R'|) / (2 c²)`. -/
theorem abs_recoverβ_sub_le {c kL kR kL' kR' : ℝ} (hc : 0 < c) (hL : c ≤ kL) (hR : c ≤ kR)
    (hL' : c ≤ kL') (hR' : c ≤ kR') :
    |recoverβ kL kR - recoverβ kL' kR'| ≤ (|kL - kL'| + |kR - kR'|) / (2 * c ^ 2) := by
  have e : ∀ u v : ℝ, 0 < u → 0 < v → recoverβ u v = (1 / v - 1 / u) / 2 := by
    intro u v hu hv; rw [recoverβ]; field_simp
  rw [e _ _ (hc.trans_le hL) (hc.trans_le hR), e _ _ (hc.trans_le hL') (hc.trans_le hR')]
  have h1 := abs_inv_sub_inv_le hc hL hL'
  have h2 := abs_inv_sub_inv_le hc hR hR'
  have : (1 / kR - 1 / kL) / 2 - (1 / kR' - 1 / kL') / 2 =
      ((1 / kR - 1 / kR') - (1 / kL - 1 / kL')) / 2 := by ring
  rw [this, abs_div, abs_two]
  have := abs_sub (1 / kR - 1 / kR') (1 / kL - 1 / kL')
  rw [div_le_div_iff₀ two_pos (by positivity)]
  have hc2 : 0 < c ^ 2 := by positivity
  rw [le_div_iff₀ hc2] at h1 h2
  nlinarith

/-- **Lipschitz stability of the slowness `1/k = (1/k_L + 1/k_R)/2`.** -/
theorem abs_slowness_sub_le {c kL kR kL' kR' : ℝ} (hc : 0 < c) (hL : c ≤ kL) (hR : c ≤ kR)
    (hL' : c ≤ kL') (hR' : c ≤ kR') :
    |(1 / kL + 1 / kR) / 2 - (1 / kL' + 1 / kR') / 2| ≤
      (|kL - kL'| + |kR - kR'|) / (2 * c ^ 2) := by
  have h1 := abs_inv_sub_inv_le hc hL hL'
  have h2 := abs_inv_sub_inv_le hc hR hR'
  have : (1 / kL + 1 / kR) / 2 - (1 / kL' + 1 / kR') / 2 =
      ((1 / kL - 1 / kL') + (1 / kR - 1 / kR')) / 2 := by ring
  rw [this, abs_div, abs_two]
  have := abs_add_le (1 / kL - 1 / kL') (1 / kR - 1 / kR')
  rw [div_le_div_iff₀ two_pos (by positivity)]
  have hc2 : 0 < c ^ 2 := by positivity
  rw [le_div_iff₀ hc2] at h1 h2
  nlinarith

theorem slowness_eq (m : ChiralMedium) : (1 / m.kL + 1 / m.kR) / 2 = 1 / m.k := by
  have h1 := m.one_sub_kβ_pos.ne'; have h2 := m.one_add_kβ_pos.ne'; have hk := m.k_pos.ne'
  simp only [ChiralMedium.kL, ChiralMedium.kR]
  field_simp; ring

theorem hasDerivAt_phase_cos (a d : ℝ) :
    HasDerivAt (fun z : ℝ => Complex.exp (I * a * z) * Complex.cos (d * z)) (I * a) 0 := by
  have hz : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hw := (((hasDerivAt_id (((0 : ℝ) : ℂ))).const_mul (d : ℂ)).ccos).comp_ofReal
  convert ((hz.const_mul (I * a)).cexp).mul hw using 1
  · rfl
  · simp

theorem hasDerivAt_phase_sin (a d : ℝ) :
    HasDerivAt (fun z : ℝ => Complex.exp (I * a * z) * Complex.sin (d * z)) d 0 := by
  have hz : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hw := (((hasDerivAt_id (((0 : ℝ) : ℂ))).const_mul (d : ℂ)).csin).comp_ofReal
  convert ((hz.const_mul (I * a)).cexp).mul hw using 1
  · rfl
  · simp

/-- A phase rate and a rotation rate are determined by the rotating field along the axis. -/
theorem phase_rotation_unique {a d a' d' : ℝ}
    (hc : ∀ z : ℝ, Complex.exp (I * a * z) * Complex.cos (d * z) =
      Complex.exp (I * a' * z) * Complex.cos (d' * z))
    (hs : ∀ z : ℝ, Complex.exp (I * a * z) * Complex.sin (d * z) =
      Complex.exp (I * a' * z) * Complex.sin (d' * z)) : a = a' ∧ d = d' := by
  have h1 := (hasDerivAt_phase_cos a d).unique (by rw [funext hc]; exact hasDerivAt_phase_cos a' d')
  have h2 := (hasDerivAt_phase_sin a d).unique (by rw [funext hs]; exact hasDerivAt_phase_sin a' d')
  exact ⟨by exact_mod_cast mul_left_cancel₀ I_ne_zero h1, by exact_mod_cast h2⟩

namespace ChiralMedium

theorem single_two (z : ℝ) : (EuclideanSpace.single 2 z : R3) 2 = z := by simp

/-- **`k_L, k_R` from the optical-activity field.** The `x̂`-launched field along the `z`-axis
determines both helicity wavenumbers. -/
theorem kL_kR_of_activityE {m m' : ChiralMedium}
    (h : ∀ z : ℝ, m.activityE (EuclideanSpace.single 2 z) =
      m'.activityE (EuclideanSpace.single 2 z)) : m.kL = m'.kL ∧ m.kR = m'.kR := by
  have hc : ∀ z : ℝ, Complex.exp (I * m.meanPhase * z) * Complex.cos (m.rotatoryPower * z) =
      Complex.exp (I * m'.meanPhase * z) * Complex.cos (m'.rotatoryPower * z) := by
    intro z; have := congrFun (h z) 0
    simpa [activityE_eq, single_two] using this
  have hs : ∀ z : ℝ, Complex.exp (I * m.meanPhase * z) * Complex.sin (m.rotatoryPower * z) =
      Complex.exp (I * m'.meanPhase * z) * Complex.sin (m'.rotatoryPower * z) := by
    intro z; have := congrFun (h z) 1
    simpa [activityE_eq, single_two] using this
  obtain ⟨h1, h2⟩ := phase_rotation_unique hc hs
  simp only [meanPhase, rotatoryPower] at h1 h2
  constructor <;> linarith

theorem meanPhase_add_rotatoryPower (m : ChiralMedium) : m.meanPhase + m.rotatoryPower = m.kL := by
  simp only [meanPhase, rotatoryPower]; ring

theorem meanPhase_sub_rotatoryPower (m : ChiralMedium) : m.meanPhase - m.rotatoryPower = m.kR := by
  simp only [meanPhase, rotatoryPower]; ring

end ChiralMedium

open ChiralMedium in
/-- **Chiral bi-isotropic (Drude–Born–Fedorov) Maxwell tomography in ℝ³.**
For a lossless chiral medium `m` (`ε, μ > 0`, `k |β| < 1`) bordered by an achiral reference
medium `m₀` (`β₀ = 0`):
1. Beltrami split: for differentiable `(E, H)`, Maxwell ⇔ `∇×Q_L = k_L Q_L`, `∇×Q_R = -k_R Q_R`,
   `k_{L,R} = k / (1 ∓ k β)`, `k = ω √(εμ)`.
2. Dispersion: nonzero plane waves have wavenumber `k_L` or `k_R`.
3. Optical activity: an `x̂`-polarized launch is the Maxwell solution
   `E = e^{i k̄ z} (cos ρz, -sin ρz, 0)`, `k̄ = (k_L+k_R)/2`, `ρ = (k_L-k_R)/2`.
4. Normal-incidence half-space: vacuum and transmitted fields with `b = r a`, `c = t a`,
   `r = (η-η₀)/(η+η₀)`, solve Maxwell on each side with equal traces on `z = 0`.
5. Closed-form recovery of `(ε, μ, β)` from `(k̄, ρ, r)` (and `ω`, `η₀`).
6. Uniqueness: `ω`, the axial optical-activity field and `r` determine the medium.
7. Without the impedance datum `r`, `(ω, k_L, k_R)` do not determine the medium. -/
theorem chiralBiIsotropicMaxwellTomography3D (m₀ m : ChiralMedium) (hβ₀ : m₀.β = 0) :
    (∀ E H : R3 → C3, Differentiable ℝ E → Differentiable ℝ H →
      (IsDBFMaxwell m E H ↔ ∀ x, curl (m.QL E H) x = (m.kL : ℂ) • m.QL E H x ∧
        curl (m.QR E H) x = (-(m.kR : ℂ)) • m.QR E H x)) ∧
    (∀ (q : ℝ) (s : R3) (a b : C3), 0 < q → ‖s‖ = 1 → (a ≠ 0 ∨ b ≠ 0) →
      IsDBFMaxwell m (planeWave q s a) (planeWave q s b) → q = m.kL ∨ q = m.kR) ∧
    (IsDBFMaxwell m m.activityE m.activityH ∧ ∀ x, m.activityE x =
      Complex.exp (I * m.meanPhase * x 2) •
        ![Complex.cos (m.rotatoryPower * x 2), -Complex.sin (m.rotatoryPower * x 2), 0]) ∧
    (∀ a : C3, a 2 = 0 →
      IsDBFMaxwell m₀ (m₀.vacE a ((reflCoeff m₀.η m.η : ℂ) • a))
        (m₀.vacH a ((reflCoeff m₀.η m.η : ℂ) • a)) ∧
      IsDBFMaxwell m (m.trE ((transCoeff m₀.η m.η : ℂ) • a))
        (m.trH ((transCoeff m₀.η m.η : ℂ) • a)) ∧
      ∀ x : R3, x 2 = 0 →
        m₀.vacE a ((reflCoeff m₀.η m.η : ℂ) • a) x = m.trE ((transCoeff m₀.η m.η : ℂ) • a) x ∧
        m₀.vacH a ((reflCoeff m₀.η m.η : ℂ) • a) x = m.trH ((transCoeff m₀.η m.η : ℂ) • a) x) ∧
    (recoverε m.ω (m.meanPhase + m.rotatoryPower) (m.meanPhase - m.rotatoryPower)
        (etaOfRefl m₀.η (reflCoeff m₀.η m.η)) = m.ε ∧
      recoverμ m.ω (m.meanPhase + m.rotatoryPower) (m.meanPhase - m.rotatoryPower)
        (etaOfRefl m₀.η (reflCoeff m₀.η m.η)) = m.μ ∧
      recoverβ (m.meanPhase + m.rotatoryPower) (m.meanPhase - m.rotatoryPower) = m.β) ∧
    (∀ m' : ChiralMedium, m'.ω = m.ω →
      (∀ z : ℝ, m'.activityE (EuclideanSpace.single 2 z) =
        m.activityE (EuclideanSpace.single 2 z)) →
      reflCoeff m₀.η m'.η = reflCoeff m₀.η m.η → m' = m) ∧
    (∀ t : ℝ, ∀ ht : 0 < t, t ≠ 1 → (m.rescale t ht).ω = m.ω ∧ (m.rescale t ht).kL = m.kL ∧
      (m.rescale t ht).kR = m.kR ∧ m.rescale t ht ≠ m) := by
  refine ⟨fun E H hE hH => m.isDBFMaxwell_iff_beltrami hE hH,
    fun q s a b hq hs hab h => m.planeWave_dispersion hq hs hab h,
    ⟨m.isDBFMaxwell_activity, m.activityE_eq⟩, fun a ha => ⟨?_, m.isDBFMaxwell_tr _,
      fun x hx => halfSpace_traces m₀ m ha hx⟩, ?_, ?_, ?_⟩
  · exact m₀.isDBFMaxwell_vac hβ₀ ha (by simp [ha])
  · rw [meanPhase_add_rotatoryPower, meanPhase_sub_rotatoryPower,
      etaOfRefl_reflCoeff m₀.η_pos m.η_pos]
    exact ⟨m.recoverε_eq, m.recoverμ_eq, m.recoverβ_eq⟩
  · intro m' hω hE hr
    obtain ⟨hL, hR⟩ := kL_kR_of_activityE hE
    exact eq_of_data hω hL hR (reflCoeff_injective m₀.η_pos m'.η_pos m.η_pos hr)
  · intro t ht ht1
    obtain ⟨h1, h2, h3, -, h5⟩ := m.rescale_spec ht ht1
    exact ⟨h1, h2, h3, h5⟩

end MathlibExt.Analysis.Scattering.ChiralBiIsotropicMaxwellTomography3D
