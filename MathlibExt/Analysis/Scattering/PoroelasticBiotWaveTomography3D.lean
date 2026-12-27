/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv


/-!
# Poroelastic Biot Wave Tomography in 3D

Track O, rung O5. A fluid-saturated porous solid in Biot's theory (1956/1962) carries a solid
displacement `u` and a fluid displacement `U`. At angular frequency `ω > 0` the medium is described
by real elastic constants `P = A + 2N`, `Q`, `R`, the frame shear modulus `N`, the real density
matrix `ρ = [[ρ₁₁, ρ₁₂], [ρ₁₂, ρ₂₂]]` and the viscous coupling `b ≥ 0`.

## Model and sign convention (pinned)

Time factor `e^{-iωt}`; a plane wave is `a e^{i k ⟨θ, x⟩}`. The viscous drag `b (u̇ − U̇)` enters
the frequency-domain equations through the *effective complex densities*
`ρ̃₁₁ = ρ₁₁ + i b/ω`, `ρ̃₁₂ = ρ₁₂ − i b/ω`, `ρ̃₂₂ = ρ₂₂ + i b/ω` (`d11`, `d12`, `d22`):

* solid: `N Δu + (P − N) ∇(∇·u) + Q ∇(∇·U) + ω² (ρ̃₁₁ u + ρ̃₁₂ U) = 0` (`biotSolid`),
* fluid: `Q ∇(∇·u) + R ∇(∇·U) + ω² (ρ̃₁₂ u + ρ̃₂₂ U) = 0` (`biotFluid`),

with derivatives taken along coordinate lines. A medium is *admissible* (`IsAdmissible`) when the
stiffness matrix `S = [[P, Q], [Q, R]]` and `ρ` are positive definite, `N > 0` and `b ≥ 0`.
With this convention passivity is `Im z ≥ 0` for the squared slowness `z = k²/ω²`, so every mode
decays along its direction of propagation.

## Main results

* `biotSolid_planeWave`, `biotFluid_planeWave`: the Biot operators act on plane waves by symbols.
* `biot_longitudinal_iff`, `exists_longitudinal_iff`: a longitudinal plane wave solves Biot's
  equations iff its amplitudes solve the 2×2 problem `(k² S − ω² ρ̃) (α, γ) = 0`, and a nonzero
  amplitude exists iff the **dispersion relation** `dispPoly (k²/ω²) = 0`, where
  `dispPoly z = det (z S − ρ̃) = (PR − Q²) z² − B z + C` (`dispPoly_eq`).
* `biot_shear`: shear waves `u ⊥ θ`, `U = −(ρ̃₁₂/ρ̃₂₂) u`, `N k² = ω² ρ_S`,
  `ρ_S = ρ̃₁₁ − ρ̃₁₂²/ρ̃₂₂`.
* Lossless (`b = 0`) **mode splitting**: `sq_mul_disc0` (`ρ₁₁² Δ = X² + 4 det ρ · Y²`),
  `disc0_nonneg`, `disc0_eq_zero_iff` (`Δ = 0` iff `S` is proportional to `ρ`), and the two real
  roots `0 < zFast ≤ zSlow` (`zFast_pos`, `zFast_le_zSlow`, `zFast_lt_zSlow_iff`,
  `eq_zFast_or_zSlow`): the fast (`P₁`) and slow (`P₂`) compressional waves, `vSlow ≤ vFast`.
* Dissipative **passivity**: `re_pos_of_dispPoly`, `im_nonneg_of_dispPoly` for every root;
  `im_pos_of_dispPoly`: with `b > 0` every root is strictly attenuating unless Biot's dynamic
  compatibility `(P+Q)(ρ₁₂+ρ₂₂) = (Q+R)(ρ₁₁+ρ₁₂)` holds; `wavenumber_mode`: `k = ω z^{1/2}` has
  `Re k > 0`, `Im k > 0`; `shearDensity_im_pos`: the shear wave is attenuated too.
* **Low-frequency regime** `tendsto_lowFrequency` (`b > 0`, `ω → 0⁺`, any root pair ordered by
  modulus, which exists by `exists_ordered_roots`): the slow wave is **diffusive**,
  `k₂²/(iω) → bH/(PR − Q²) = 1/D`, and the fast wave has **Gassmann's velocity**,
  `k₁²/ω² → ρ_t/H`, with `H = P + 2Q + R`, `ρ_t = ρ₁₁ + 2ρ₁₂ + ρ₂₂`;
  `tendsto_shearDensity_zero` (`ρ_S → ρ_t`), `tendsto_shearDensity_atTop` (`ρ_S → det ρ/ρ₂₂`).
* **Biot–Gassmann parametrization** (`GassmannRock`, `toMedium`, `toMedium_admissible`,
  `toMedium_H`: `H = K_sat + 4μ/3`) and **inversion** `invert_eq`, `biot_gassmann_tomography`:
  from the four data `N/ρ_t`, `N/ρ_S(∞)`, `H/ρ_t` and `D`, with known grain and fluid constants
  `(K_s, K_f, ρ_s, ρ_f, α, η)` and `K_f ≠ K_s`, the porosity `φ` (`phiOf_eq`), frame moduli `μ`,
  `K_b` (`KbOf_eq`, Gassmann inversion) and permeability `κ` are recovered exactly.
* `scale_dispPoly`, `scale_shear`: without a density datum a common rescaling of moduli,
  densities and `b` leaves every slowness unchanged, so only ratios modulus/density are seen.

## Scope (honest)

Homogeneous medium, plane waves and the exact dispersion relation; the inversion uses the limits
`ω → 0⁺`, `ω → ∞` of the exact dispersion as data. Not attacked: heterogeneous (ray, Born or
full-waveform) Biot tomography, Green tensors, interfaces and Biot's frequency-dependent viscous
correction `F(κ)` (here `b` is constant: the low-frequency Biot model).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D

open Complex Filter Topology

/-! ## The model -/

/-- A homogeneous Biot medium: stiffnesses `P = A + 2N`, `Q`, `R`, frame shear modulus `N`,
density matrix entries `r11 = ρ₁₁`, `r12 = ρ₁₂`, `r22 = ρ₂₂` and viscous coupling `b`. -/
structure BiotMedium where
  /-- `P = A + 2N`. -/
  P : ℝ
  /-- Solid–fluid coupling modulus. -/
  Q : ℝ
  /-- Fluid modulus. -/
  R : ℝ
  /-- Frame shear modulus. -/
  N : ℝ
  /-- `ρ₁₁`. -/
  r11 : ℝ
  /-- `ρ₁₂`. -/
  r12 : ℝ
  /-- `ρ₂₂`. -/
  r22 : ℝ
  /-- Viscous coupling `b = η φ² / κ`. -/
  b : ℝ

namespace BiotMedium

variable (m : BiotMedium)

/-- Admissibility: `S` and `ρ` positive definite, `N > 0`, `b ≥ 0`. -/
def IsAdmissible : Prop :=
  0 < m.P ∧ m.Q ^ 2 < m.P * m.R ∧ 0 < m.N ∧ 0 < m.r11 ∧ m.r12 ^ 2 < m.r11 * m.r22 ∧ 0 ≤ m.b

/-- Effective complex density `ρ̃₁₁ = ρ₁₁ + i b/ω`. -/
def d11 (ω : ℝ) : ℂ := m.r11 + I * ((m.b / ω : ℝ) : ℂ)

/-- Effective complex density `ρ̃₁₂ = ρ₁₂ − i b/ω`. -/
def d12 (ω : ℝ) : ℂ := m.r12 - I * ((m.b / ω : ℝ) : ℂ)

/-- Effective complex density `ρ̃₂₂ = ρ₂₂ + i b/ω`. -/
def d22 (ω : ℝ) : ℂ := m.r22 + I * ((m.b / ω : ℝ) : ℂ)

/-- `det S = PR − Q²`. -/
def qA : ℝ := m.P * m.R - m.Q ^ 2

/-- Gassmann (undrained) modulus `H = P + 2Q + R`. -/
def H : ℝ := m.P + 2 * m.Q + m.R

/-- Total density `ρ_t = ρ₁₁ + 2ρ₁₂ + ρ₂₂`. -/
def rhoT : ℝ := m.r11 + 2 * m.r12 + m.r22

/-- Lossless middle coefficient `B₀ = Pρ₂₂ + Rρ₁₁ − 2Qρ₁₂`. -/
def B0 : ℝ := m.P * m.r22 + m.R * m.r11 - 2 * m.Q * m.r12

/-- `det ρ = ρ₁₁ρ₂₂ − ρ₁₂²`. -/
def C0 : ℝ := m.r11 * m.r22 - m.r12 ^ 2

/-- Middle coefficient `B(ω) = P ρ̃₂₂ + R ρ̃₁₁ − 2Q ρ̃₁₂`. -/
def qB (ω : ℝ) : ℂ := m.P * m.d22 ω + m.R * m.d11 ω - 2 * m.Q * m.d12 ω

/-- Constant coefficient `C(ω) = det ρ̃`. -/
def qC (ω : ℝ) : ℂ := m.d11 ω * m.d22 ω - m.d12 ω ^ 2

/-- **Biot dispersion function** `det (z S − ρ̃)` in the squared slowness `z = k²/ω²`. -/
def dispPoly (ω : ℝ) (z : ℂ) : ℂ :=
  (z * m.P - m.d11 ω) * (z * m.R - m.d22 ω) - (z * m.Q - m.d12 ω) ^ 2

/-- The dispersion function is the quadratic `(PR − Q²) z² − B z + C`. -/
theorem dispPoly_eq (ω : ℝ) (z : ℂ) :
    m.dispPoly ω z = (m.qA : ℂ) * z ^ 2 - m.qB ω * z + m.qC ω := by
  simp only [dispPoly, qA, qB, qC]; push_cast; ring

/-- `B(ω) = B₀ + i (b/ω) H`. -/
theorem qB_eq (ω : ℝ) : m.qB ω = m.B0 + I * ((m.b / ω : ℝ) : ℂ) * m.H := by
  simp only [qB, d11, d12, d22, B0, H]; push_cast; ring

/-- `C(ω) = det ρ + i (b/ω) ρ_t`. -/
theorem qC_eq (ω : ℝ) : m.qC ω = m.C0 + I * ((m.b / ω : ℝ) : ℂ) * m.rhoT := by
  simp only [qC, d11, d12, d22, C0, rhoT]; push_cast; ring_nf

theorem qA_pos (h : m.IsAdmissible) : 0 < m.qA := by
  obtain ⟨-, hQ, -⟩ := h; unfold qA; linarith

theorem C0_pos (h : m.IsAdmissible) : 0 < m.C0 := by
  obtain ⟨-, -, -, -, hr, -⟩ := h; unfold C0; linarith

theorem R_pos (h : m.IsAdmissible) : 0 < m.R := by
  obtain ⟨hP, hQ, -⟩ := h; nlinarith [sq_nonneg m.Q]

theorem r22_pos (h : m.IsAdmissible) : 0 < m.r22 := by
  obtain ⟨-, -, -, h1, hr, -⟩ := h; nlinarith [sq_nonneg m.r12]

/-- `H = (1,1) S (1,1)ᵀ > 0`. -/
theorem H_pos (h : m.IsAdmissible) : 0 < m.H := by
  have hR := m.R_pos h
  obtain ⟨hP, hQ, -⟩ := h; unfold H; nlinarith [sq_nonneg (m.P - m.R), sq_nonneg (m.Q + m.P)]

/-- `ρ_t = (1,1) ρ (1,1)ᵀ > 0`. -/
theorem rhoT_pos (h : m.IsAdmissible) : 0 < m.rhoT := by
  have hr := m.r22_pos h
  obtain ⟨-, -, -, h1, hd, -⟩ := h; unfold rhoT
  nlinarith [sq_nonneg (m.r11 - m.r22), sq_nonneg (m.r12 + m.r11)]

end BiotMedium

/-! ## Biot's equations on plane waves -/

/-- Physical space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate partial derivative `∂_l f(x)`, defined along the coordinate line. -/
def pd (l : Fin 3) (f : E3 → ℂ) (x : E3) : ℂ :=
  deriv (fun t : ℝ => f (x + t • EuclideanSpace.single l (1 : ℝ))) 0

/-- Phase factor `e^{i k ⟨θ, x⟩}`. -/
def phase (k : ℂ) (θ x : E3) : ℂ := exp (I * k * (inner ℝ θ x : ℝ))

/-- Plane wave with complex amplitude `a`: `x ↦ a e^{i k ⟨θ, x⟩}`. -/
def planeWave (k : ℂ) (θ : E3) (a : Fin 3 → ℂ) (x : E3) : Fin 3 → ℂ :=
  fun j => a j * phase k θ x

/-- `∑_l ∂_l∂_l f_j` (Laplacian of the `j`-th component). -/
def lap (f : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  ∑ l, pd l (fun y => pd l (fun z => f z j) y) x

/-- `∂_j (∇·f)`. -/
def gradDiv (f : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  ∑ l, pd j (fun y => pd l (fun z => f z l) y) x

/-- Frequency-domain Biot **solid** equation:
`N Δu + (P − N) ∇(∇·u) + Q ∇(∇·U) + ω² (ρ̃₁₁ u + ρ̃₁₂ U)`. -/
def biotSolid (m : BiotMedium) (ω : ℝ) (u U : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  m.N * lap u x j + (m.P - m.N) * gradDiv u x j + m.Q * gradDiv U x j +
    (ω : ℂ) ^ 2 * (m.d11 ω * u x j + m.d12 ω * U x j)

/-- Frequency-domain Biot **fluid** equation:
`Q ∇(∇·u) + R ∇(∇·U) + ω² (ρ̃₁₂ u + ρ̃₂₂ U)`. -/
def biotFluid (m : BiotMedium) (ω : ℝ) (u U : E3 → Fin 3 → ℂ) (x : E3) (j : Fin 3) : ℂ :=
  m.Q * gradDiv u x j + m.R * gradDiv U x j + (ω : ℂ) ^ 2 * (m.d12 ω * u x j + m.d22 ω * U x j)

/-- `∂_l (c e^{ik⟨θ,x⟩}) = i k θ_l c e^{ik⟨θ,x⟩}`. -/
theorem pd_phase (l : Fin 3) (c k : ℂ) (θ x : E3) :
    pd l (fun y => c * phase k θ y) x = I * k * (θ l : ℂ) * (c * phase k θ x) := by
  have hfun : (fun t : ℝ => c * phase k θ (x + t • EuclideanSpace.single l (1 : ℝ))) =
      fun t : ℝ => c * exp (I * k * (inner ℝ θ x : ℝ) + I * k * (θ l : ℂ) * (t : ℂ)) := by
    funext t
    simp only [phase, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial]
    push_cast; ring_nf
  have hd : HasDerivAt
      (fun t : ℝ => c * exp (I * k * (inner ℝ θ x : ℝ) + I * k * (θ l : ℂ) * (t : ℂ)))
      (c * (exp (I * k * (inner ℝ θ x : ℝ) + I * k * (θ l : ℂ) * ((0 : ℝ) : ℂ)) *
        (I * k * (θ l : ℂ) * ((1 : ℝ) : ℂ)))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (I * k * (θ l : ℂ))).const_add
      (I * k * (inner ℝ θ x : ℝ))).cexp.const_mul c
  unfold pd
  rw [hfun, hd.deriv, phase]
  push_cast; ring_nf

/-- `∂_m ∂_l (c e^{ik⟨θ,x⟩}) = -k² θ_m θ_l c e^{ik⟨θ,x⟩}`. -/
theorem pd_pd_phase (l m : Fin 3) (c k : ℂ) (θ x : E3) :
    pd m (fun y => pd l (fun z => c * phase k θ z) y) x =
      -(k ^ 2 * (θ m : ℂ) * (θ l : ℂ)) * (c * phase k θ x) := by
  have : (fun y => pd l (fun z => c * phase k θ z) y) =
      fun y => (I * k * (θ l : ℂ) * c) * phase k θ y := by
    funext y; rw [pd_phase]; ring
  rw [this, pd_phase]
  ring_nf; rw [I_sq]; ring

/-- Dot product with the (real) propagation direction. -/
def dotDir (θ : E3) (a : Fin 3 → ℂ) : ℂ := ∑ l, (θ l : ℂ) * a l

/-- A unit direction has `Σ θ_l² = 1`. -/
theorem sum_sq_eq_one {θ : E3} (hθ : ‖θ‖ = 1) : (∑ l, (θ l : ℂ) ^ 2) = 1 := by
  have h : ∑ l, θ l ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq θ
    rw [hθ] at this
    have h2 : (1 : ℝ) = Real.sqrt (∑ l, ‖θ l‖ ^ 2) := this
    have h3 := congrArg (· ^ 2) h2
    simp only [one_pow, Real.norm_eq_abs, sq_abs] at h3
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h3
    exact h3.symm
  exact_mod_cast h

/-- `Δ` on a plane wave (unit `θ`): `-k² a e^{ik⟨θ,x⟩}`. -/
theorem lap_planeWave {θ : E3} (hθ : ‖θ‖ = 1) (k : ℂ) (a : Fin 3 → ℂ) (x : E3) (j : Fin 3) :
    lap (planeWave k θ a) x j = -(k ^ 2) * a j * phase k θ x := by
  have h := sum_sq_eq_one hθ
  simp only [Fin.sum_univ_three] at h
  unfold lap planeWave
  simp only [pd_pd_phase, Fin.sum_univ_three]
  linear_combination (-(k ^ 2) * a j * phase k θ x) * h

/-- `∇(∇·)` on a plane wave: `-k² (θ·a) θ_j e^{ik⟨θ,x⟩}`. -/
theorem gradDiv_planeWave (k : ℂ) (θ : E3) (a : Fin 3 → ℂ) (x : E3) (j : Fin 3) :
    gradDiv (planeWave k θ a) x j = -(k ^ 2) * dotDir θ a * (θ j : ℂ) * phase k θ x := by
  unfold gradDiv planeWave dotDir
  simp only [pd_pd_phase, Fin.sum_univ_three]
  ring

/-- Biot solid symbol on the plane-wave pair `(a, c) e^{ik⟨θ,x⟩}`. -/
def solidSymbol (m : BiotMedium) (ω : ℝ) (k : ℂ) (θ : E3) (a c : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  -(k ^ 2) * (m.N * a j + ((m.P - m.N) * dotDir θ a + m.Q * dotDir θ c) * (θ j : ℂ)) +
    (ω : ℂ) ^ 2 * (m.d11 ω * a j + m.d12 ω * c j)

/-- Biot fluid symbol on the plane-wave pair `(a, c) e^{ik⟨θ,x⟩}`. -/
def fluidSymbol (m : BiotMedium) (ω : ℝ) (k : ℂ) (θ : E3) (a c : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  -(k ^ 2) * ((m.Q * dotDir θ a + m.R * dotDir θ c) * (θ j : ℂ)) +
    (ω : ℂ) ^ 2 * (m.d12 ω * a j + m.d22 ω * c j)

/-- **Plane-wave reduction** of the solid equation. -/
theorem biotSolid_planeWave (m : BiotMedium) (ω : ℝ) {θ : E3} (hθ : ‖θ‖ = 1) (k : ℂ)
    (a c : Fin 3 → ℂ) (x : E3) (j : Fin 3) :
    biotSolid m ω (planeWave k θ a) (planeWave k θ c) x j =
      solidSymbol m ω k θ a c j * phase k θ x := by
  unfold biotSolid solidSymbol
  rw [lap_planeWave hθ, gradDiv_planeWave, gradDiv_planeWave]
  simp only [planeWave]; ring

/-- **Plane-wave reduction** of the fluid equation. -/
theorem biotFluid_planeWave (m : BiotMedium) (ω : ℝ) (k : ℂ) (θ : E3) (a c : Fin 3 → ℂ)
    (x : E3) (j : Fin 3) :
    biotFluid m ω (planeWave k θ a) (planeWave k θ c) x j =
      fluidSymbol m ω k θ a c j * phase k θ x := by
  unfold biotFluid fluidSymbol
  rw [gradDiv_planeWave, gradDiv_planeWave]
  simp only [planeWave]; ring

/-- The phase factor never vanishes. -/
theorem phase_ne_zero (k : ℂ) (θ x : E3) : phase k θ x ≠ 0 := exp_ne_zero _

/-- Longitudinal amplitude `α θ`. -/
def dirAmp (θ : E3) (α : ℂ) : Fin 3 → ℂ := fun j => α * (θ j : ℂ)

theorem dotDir_dirAmp {θ : E3} (hθ : ‖θ‖ = 1) (α : ℂ) : dotDir θ (dirAmp θ α) = α := by
  have h := sum_sq_eq_one hθ
  simp only [Fin.sum_univ_three] at h
  simp only [dotDir, dirAmp, Fin.sum_univ_three]
  linear_combination α * h

/-- The longitudinal 2×2 system `(k² S − ω² ρ̃)(α, γ) = 0`. -/
def LongSystem (m : BiotMedium) (ω : ℝ) (k α γ : ℂ) : Prop :=
  (k ^ 2 * m.P - (ω : ℂ) ^ 2 * m.d11 ω) * α + (k ^ 2 * m.Q - (ω : ℂ) ^ 2 * m.d12 ω) * γ = 0 ∧
    (k ^ 2 * m.Q - (ω : ℂ) ^ 2 * m.d12 ω) * α + (k ^ 2 * m.R - (ω : ℂ) ^ 2 * m.d22 ω) * γ = 0

/-- **Longitudinal (P) waves**: `(αθ, γθ) e^{ik⟨θ,x⟩}` solves both Biot equations iff
`(k² S − ω² ρ̃)(α, γ) = 0`. -/
theorem biot_longitudinal_iff (m : BiotMedium) (ω : ℝ) {θ : E3} (hθ : ‖θ‖ = 1) (k α γ : ℂ) :
    (∀ x j, biotSolid m ω (planeWave k θ (dirAmp θ α)) (planeWave k θ (dirAmp θ γ)) x j = 0 ∧
      biotFluid m ω (planeWave k θ (dirAmp θ α)) (planeWave k θ (dirAmp θ γ)) x j = 0) ↔
      LongSystem m ω k α γ := by
  simp only [biotSolid_planeWave m ω hθ, biotFluid_planeWave, mul_eq_zero, phase_ne_zero,
    or_false]
  have hs : ∀ j, solidSymbol m ω k θ (dirAmp θ α) (dirAmp θ γ) j =
      -((k ^ 2 * m.P - (ω : ℂ) ^ 2 * m.d11 ω) * α +
        (k ^ 2 * m.Q - (ω : ℂ) ^ 2 * m.d12 ω) * γ) * (θ j : ℂ) := by
    intro j; unfold solidSymbol; rw [dotDir_dirAmp hθ, dotDir_dirAmp hθ]; simp only [dirAmp]; ring
  have hf : ∀ j, fluidSymbol m ω k θ (dirAmp θ α) (dirAmp θ γ) j =
      -((k ^ 2 * m.Q - (ω : ℂ) ^ 2 * m.d12 ω) * α +
        (k ^ 2 * m.R - (ω : ℂ) ^ 2 * m.d22 ω) * γ) * (θ j : ℂ) := by
    intro j; unfold fluidSymbol; rw [dotDir_dirAmp hθ, dotDir_dirAmp hθ]; simp only [dirAmp]; ring
  simp only [hs, hf]
  have hθ' : ∃ j, (θ j : ℂ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    have h := sum_sq_eq_one hθ
    simp [hc] at h
  obtain ⟨j₀, hj₀⟩ := hθ'
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h 0 j₀
    refine ⟨?_, ?_⟩
    · have := (mul_eq_zero.1 h1).resolve_right hj₀; exact neg_eq_zero.1 this
    · have := (mul_eq_zero.1 h2).resolve_right hj₀; exact neg_eq_zero.1 this
  · rintro ⟨h1, h2⟩ x j
    rw [h1, h2]; simp

/-- Determinant of the longitudinal system: `ω⁴ · dispPoly (k²/ω²)`. -/
theorem longDet_eq (m : BiotMedium) {ω : ℝ} (hω : ω ≠ 0) (k : ℂ) :
    (k ^ 2 * m.P - (ω : ℂ) ^ 2 * m.d11 ω) * (k ^ 2 * m.R - (ω : ℂ) ^ 2 * m.d22 ω) -
        (k ^ 2 * m.Q - (ω : ℂ) ^ 2 * m.d12 ω) ^ 2 =
      (ω : ℂ) ^ 4 * m.dispPoly ω (k ^ 2 / (ω : ℂ) ^ 2) := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  unfold BiotMedium.dispPoly
  field_simp

/-- A symmetric 2×2 complex system has a nonzero kernel vector iff its determinant vanishes. -/
theorem exists_ne_zero_iff_det {p q r : ℂ} :
    (∃ α γ : ℂ, (α ≠ 0 ∨ γ ≠ 0) ∧ p * α + q * γ = 0 ∧ q * α + r * γ = 0) ↔ p * r - q ^ 2 = 0 := by
  constructor
  · rintro ⟨α, γ, hne, h1, h2⟩
    rcases hne with hα | hγ
    · have : (p * r - q ^ 2) * α = 0 := by linear_combination r * h1 - q * h2
      exact (mul_eq_zero.1 this).resolve_right hα
    · have : (p * r - q ^ 2) * γ = 0 := by linear_combination p * h2 - q * h1
      exact (mul_eq_zero.1 this).resolve_right hγ
  · intro hd
    by_cases hq : q = 0
    · subst hq
      by_cases hp : p = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hp], by simp⟩
      · have hr : r = 0 := by
          have : p * r = 0 := by linear_combination hd
          exact (mul_eq_zero.1 this).resolve_left hp
        exact ⟨0, 1, Or.inr one_ne_zero, by simp, by simp [hr]⟩
    · exact ⟨q, -p, Or.inl hq, by ring, by linear_combination -hd⟩

/-- **Dispersion relation**: a nonzero longitudinal Biot plane wave with wavenumber `k` exists iff
`dispPoly (k²/ω²) = 0`. -/
theorem exists_longitudinal_iff (m : BiotMedium) {ω : ℝ} (hω : ω ≠ 0) (k : ℂ) :
    (∃ α γ : ℂ, (α ≠ 0 ∨ γ ≠ 0) ∧ LongSystem m ω k α γ) ↔
      m.dispPoly ω (k ^ 2 / (ω : ℂ) ^ 2) = 0 := by
  have hω4 : (ω : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hω)
  simp only [LongSystem]
  have := exists_ne_zero_iff_det (p := k ^ 2 * m.P - (ω : ℂ) ^ 2 * m.d11 ω)
    (q := k ^ 2 * m.Q - (ω : ℂ) ^ 2 * m.d12 ω) (r := k ^ 2 * m.R - (ω : ℂ) ^ 2 * m.d22 ω)
  rw [this, longDet_eq m hω, mul_eq_zero, or_iff_right hω4]

/-- Effective shear density `ρ_S = ρ̃₁₁ − ρ̃₁₂²/ρ̃₂₂ = det ρ̃ / ρ̃₂₂`. -/
def BiotMedium.shearDensity (m : BiotMedium) (ω : ℝ) : ℂ := m.qC ω / m.d22 ω

theorem BiotMedium.d22_ne_zero (m : BiotMedium) (h : m.IsAdmissible) (ω : ℝ) : m.d22 ω ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp [BiotMedium.d22] at this
  linarith [m.r22_pos h]

/-- Transverse amplitude `a − (θ·a) θ`. -/
def transversePart (θ : E3) (a : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => a j - dotDir θ a * (θ j : ℂ)

theorem dotDir_transversePart {θ : E3} (hθ : ‖θ‖ = 1) (a : Fin 3 → ℂ) :
    dotDir θ (transversePart θ a) = 0 := by
  have h := sum_sq_eq_one hθ
  simp only [Fin.sum_univ_three] at h
  simp only [dotDir, transversePart, Fin.sum_univ_three]
  linear_combination (-((θ 0 : ℂ) * a 0 + (θ 1 : ℂ) * a 1 + (θ 2 : ℂ) * a 2)) * h

/-- **Shear (S) waves**: for a transverse amplitude `a ⊥ θ`, the pair
`u = a e^{ik⟨θ,x⟩}`, `U = −(ρ̃₁₂/ρ̃₂₂) a e^{ik⟨θ,x⟩}` solves both Biot equations as soon as
`N k² = ω² ρ_S`. -/
theorem biot_shear (m : BiotMedium) (h : m.IsAdmissible) (ω : ℝ) {θ : E3} (hθ : ‖θ‖ = 1)
    {k : ℂ} (a : Fin 3 → ℂ) (ha : dotDir θ a = 0)
    (hk : (m.N : ℂ) * k ^ 2 = (ω : ℂ) ^ 2 * m.shearDensity ω) (x : E3) (j : Fin 3) :
    biotSolid m ω (planeWave k θ a) (planeWave k θ (fun i => -(m.d12 ω / m.d22 ω) * a i)) x j = 0 ∧
      biotFluid m ω (planeWave k θ a)
        (planeWave k θ (fun i => -(m.d12 ω / m.d22 ω) * a i)) x j = 0 := by
  have hd := m.d22_ne_zero h ω
  have hc : dotDir θ (fun i => -(m.d12 ω / m.d22 ω) * a i) = 0 := by
    simp only [dotDir] at ha ⊢
    simp only [Fin.sum_univ_three] at ha ⊢
    linear_combination (-(m.d12 ω / m.d22 ω)) * ha
  rw [biotSolid_planeWave m ω hθ, biotFluid_planeWave]
  unfold solidSymbol fluidSymbol
  rw [ha, hc]
  unfold BiotMedium.shearDensity BiotMedium.qC at hk
  constructor
  · have hk' : (m.N : ℂ) * k ^ 2 = (ω : ℂ) ^ 2 * (m.d11 ω - m.d12 ω ^ 2 / m.d22 ω) := by
      rw [hk]; congr 1; field_simp
    linear_combination (-(a j) * phase k θ x) * hk'
  · field_simp; ring

/-- Plane waves are exactly `e^{-Im k · s}` along their direction. -/
theorem norm_phase_smul {k : ℂ} {θ : E3} (hθ : ‖θ‖ = 1) (s : ℝ) :
    ‖phase k θ (s • θ)‖ = Real.exp (-(k.im * s)) := by
  rw [phase, norm_exp, inner_smul_right, real_inner_self_eq_norm_sq, hθ]
  simp

/-! ## Lossless mode splitting: the fast and slow compressional waves -/

namespace BiotMedium

variable (m : BiotMedium)

/-- Lossless discriminant `Δ = B₀² − 4 (PR − Q²) det ρ`. -/
def disc0 : ℝ := m.B0 ^ 2 - 4 * m.qA * m.C0

/-- **Sum-of-squares form** of the discriminant:
`ρ₁₁² Δ = (Rρ₁₁² − Pρ₁₁ρ₂₂ + 2Pρ₁₂² − 2Qρ₁₁ρ₁₂)² + 4 det ρ (Pρ₁₂ − Qρ₁₁)²`. -/
theorem sq_mul_disc0 :
    m.r11 ^ 2 * m.disc0 =
      (m.R * m.r11 ^ 2 - m.P * m.r11 * m.r22 + 2 * m.P * m.r12 ^ 2 - 2 * m.Q * m.r11 * m.r12) ^ 2 +
        4 * m.C0 * (m.P * m.r12 - m.Q * m.r11) ^ 2 := by
  unfold disc0 B0 qA C0; ring

theorem disc0_nonneg (h : m.IsAdmissible) : 0 ≤ m.disc0 := by
  have hC := m.C0_pos h
  have h11 : 0 < m.r11 := h.2.2.2.1
  have key := m.sq_mul_disc0
  have : 0 ≤ m.r11 ^ 2 * m.disc0 := by rw [key]; positivity
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this

/-- **Mode splitting**: `Δ = 0` iff the stiffness matrix is proportional to the density matrix
(the only case in which the two compressional waves travel at the same speed). -/
theorem disc0_eq_zero_iff (h : m.IsAdmissible) :
    m.disc0 = 0 ↔ ∃ c : ℝ, m.P = c * m.r11 ∧ m.Q = c * m.r12 ∧ m.R = c * m.r22 := by
  have hC := m.C0_pos h
  have h11 : 0 < m.r11 := h.2.2.2.1
  constructor
  · intro h0
    have key := m.sq_mul_disc0
    rw [h0, mul_zero] at key
    set X := m.R * m.r11 ^ 2 - m.P * m.r11 * m.r22 + 2 * m.P * m.r12 ^ 2 -
      2 * m.Q * m.r11 * m.r12 with hXdef
    set Y := m.P * m.r12 - m.Q * m.r11 with hYdef
    have hX : X = 0 := by
      have : X ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hY : Y = 0 := by
      have : Y ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    refine ⟨m.P / m.r11, by field_simp, ?_, ?_⟩
    · field_simp; linarith
    · field_simp
      have : m.r11 * (m.R * m.r11 - m.P * m.r22) = 0 := by
        have hQ : m.Q * m.r11 = m.P * m.r12 := by linarith
        linear_combination hX + 2 * m.r12 * hQ
      have := (mul_eq_zero.1 this).resolve_left h11.ne'
      linarith
  · rintro ⟨c, hP, hQ, hR⟩
    unfold disc0 B0 qA C0; rw [hP, hQ, hR]; ring

/-- `B₀ > 0` for an admissible medium. -/
theorem B0_pos (h : m.IsAdmissible) : 0 < m.B0 := by
  have hR := m.R_pos h
  have h22 := m.r22_pos h
  obtain ⟨hP, hQ, -, h11, hr, -⟩ := h
  unfold B0
  have h1 : (m.Q * m.r12) ^ 2 < (m.P * m.r22) * (m.R * m.r11) := by
    have := mul_lt_mul'' hQ hr (sq_nonneg _) (sq_nonneg _)
    nlinarith
  nlinarith [sq_nonneg (m.P * m.r22 - m.R * m.r11), sq_nonneg (m.P * m.r22 + m.R * m.r11 -
    2 * m.Q * m.r12), mul_pos hP h22, mul_pos hR h11]

/-- Squared slowness of the **fast** compressional wave `P₁`: `(B₀ − √Δ)/(2(PR − Q²))`. -/
def zFast : ℝ := (m.B0 - Real.sqrt m.disc0) / (2 * m.qA)

/-- Squared slowness of the **slow** compressional wave `P₂`: `(B₀ + √Δ)/(2(PR − Q²))`. -/
def zSlow : ℝ := (m.B0 + Real.sqrt m.disc0) / (2 * m.qA)

/-- Real lossless dispersion polynomial `(PR − Q²) z² − B₀ z + det ρ`. -/
def realDisp (z : ℝ) : ℝ := m.qA * z ^ 2 - m.B0 * z + m.C0

/-- At `b = 0` the complex dispersion function is the real one. -/
theorem dispPoly_ofReal (hb : m.b = 0) (ω z : ℝ) : m.dispPoly ω z = (m.realDisp z : ℂ) := by
  rw [dispPoly_eq, qB_eq, qC_eq, hb]; simp [realDisp]

theorem realDisp_zFast (h : m.IsAdmissible) : m.realDisp m.zFast = 0 := by
  have hA := m.qA_pos h
  have hs := Real.sq_sqrt (m.disc0_nonneg h)
  have hd : m.disc0 = m.B0 ^ 2 - 4 * m.qA * m.C0 := by unfold disc0; ring
  unfold realDisp zFast
  generalize Real.sqrt m.disc0 = s at hs ⊢
  field_simp; linear_combination hs + hd

theorem realDisp_zSlow (h : m.IsAdmissible) : m.realDisp m.zSlow = 0 := by
  have hA := m.qA_pos h
  have hs := Real.sq_sqrt (m.disc0_nonneg h)
  have hd : m.disc0 = m.B0 ^ 2 - 4 * m.qA * m.C0 := by unfold disc0; ring
  unfold realDisp zSlow
  generalize Real.sqrt m.disc0 = s at hs ⊢
  field_simp; linear_combination hs + hd

/-- These are the only two lossless squared slownesses. -/
theorem eq_zFast_or_zSlow (h : m.IsAdmissible) {z : ℝ} (hz : m.realDisp z = 0) :
    z = m.zFast ∨ z = m.zSlow := by
  have hA := m.qA_pos h
  have hs := Real.sq_sqrt (m.disc0_nonneg h)
  have hfac : m.realDisp z = m.qA * (z - m.zFast) * (z - m.zSlow) := by
    have hd : m.disc0 = m.B0 ^ 2 - 4 * m.qA * m.C0 := by unfold disc0; ring
    unfold realDisp zFast zSlow
    generalize Real.sqrt m.disc0 = s at hs ⊢
    field_simp; linear_combination hs + hd
  rw [hfac] at hz
  rcases mul_eq_zero.1 hz with h1 | h1
  · exact Or.inl (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hA.ne'))
  · exact Or.inr (sub_eq_zero.1 h1)

/-- Both slownesses are positive: `0 < zFast`. -/
theorem zFast_pos (h : m.IsAdmissible) : 0 < m.zFast := by
  have hA := m.qA_pos h
  have hB := m.B0_pos h
  have hC := m.C0_pos h
  have hd := m.disc0_nonneg h
  have hlt : Real.sqrt m.disc0 < m.B0 := by
    rw [Real.sqrt_lt' hB]; unfold disc0; nlinarith
  unfold zFast; exact div_pos (by linarith) (by positivity)

theorem zFast_le_zSlow (h : m.IsAdmissible) : m.zFast ≤ m.zSlow := by
  have hA := m.qA_pos h
  unfold zFast zSlow
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg m.disc0]) (by positivity)

/-- The slow wave is strictly slower iff `S` is not proportional to `ρ`. -/
theorem zFast_lt_zSlow_iff (h : m.IsAdmissible) :
    m.zFast < m.zSlow ↔ ¬ ∃ c : ℝ, m.P = c * m.r11 ∧ m.Q = c * m.r12 ∧ m.R = c * m.r22 := by
  have hA := m.qA_pos h
  rw [← m.disc0_eq_zero_iff h]
  unfold zFast zSlow
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  constructor
  · intro hl h0; rw [h0, Real.sqrt_zero] at hl; linarith
  · intro h0
    have := Real.sqrt_pos.2 (lt_of_le_of_ne (m.disc0_nonneg h) (Ne.symm h0))
    linarith

/-- Phase velocity of the fast wave `v₁ = zFast^{-1/2}`. -/
def vFast : ℝ := 1 / Real.sqrt m.zFast

/-- Phase velocity of the slow wave `v₂ = zSlow^{-1/2}`. -/
def vSlow : ℝ := 1 / Real.sqrt m.zSlow

theorem vSlow_le_vFast (h : m.IsAdmissible) : m.vSlow ≤ m.vFast := by
  have h1 := m.zFast_pos h
  unfold vSlow vFast
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 h1) (Real.sqrt_le_sqrt (m.zFast_le_zSlow h))

end BiotMedium

/-! ## Passivity of the dissipative Biot medium -/

/-- Positive definiteness of a real 2×2 quadratic form. -/
theorem quadForm_pos {p q r x y : ℝ} (hp : 0 < p) (hq : q ^ 2 < p * r) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  have key : p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) =
      (p * x + q * y) ^ 2 + (p * r - q ^ 2) * y ^ 2 := by ring
  refine pos_of_mul_pos_right ?_ hp.le
  rw [key]
  rcases hxy with hx | hy
  · by_cases hy : y = 0
    · rw [hy]
      have := pow_pos (abs_pos.2 hx) 2; rw [sq_abs] at this
      have : 0 < (p * x) ^ 2 := by rw [mul_pow]; positivity
      nlinarith
    · have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this
      nlinarith [sq_nonneg (p * x + q * y)]
  · have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this
    nlinarith [sq_nonneg (p * x + q * y)]

/-- **Energy identity** for an eigenvector `(α, γ)` of `z S − ρ̃` (with `ρ̃ = ρ + i t J`): with
`s_S = ⟨(α,γ), S (α,γ)⟩` and `s_ρ = ⟨(α,γ), ρ (α,γ)⟩`, `Re z · s_S = s_ρ` and
`Im z · s_S = t |α − γ|²`. -/
theorem energy_identity (P Q R r11 r12 r22 t : ℝ) {z α γ : ℂ}
    (h1 : (z * P - (r11 + I * t)) * α + (z * Q - (r12 - I * t)) * γ = 0)
    (h2 : (z * Q - (r12 - I * t)) * α + (z * R - (r22 + I * t)) * γ = 0) :
    z.re * ((P * α.re ^ 2 + 2 * Q * α.re * γ.re + R * γ.re ^ 2) +
        (P * α.im ^ 2 + 2 * Q * α.im * γ.im + R * γ.im ^ 2)) =
      (r11 * α.re ^ 2 + 2 * r12 * α.re * γ.re + r22 * γ.re ^ 2) +
        (r11 * α.im ^ 2 + 2 * r12 * α.im * γ.im + r22 * γ.im ^ 2) ∧
    z.im * ((P * α.re ^ 2 + 2 * Q * α.re * γ.re + R * γ.re ^ 2) +
        (P * α.im ^ 2 + 2 * Q * α.im * γ.im + R * γ.im ^ 2)) =
      t * ((α.re - γ.re) ^ 2 + (α.im - γ.im) ^ 2) := by
  have e1r := congrArg Complex.re h1
  have e1i := congrArg Complex.im h1
  have e2r := congrArg Complex.re h2
  have e2i := congrArg Complex.im h2
  simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    zero_re, zero_im] at e1r e1i e2r e2i
  constructor
  · linear_combination α.re * e1r + α.im * e1i + γ.re * e2r + γ.im * e2i
  · linear_combination α.re * e1i - α.im * e1r + γ.re * e2i - γ.im * e2r

namespace BiotMedium

variable (m : BiotMedium)

/-- Every root of the dispersion relation carries a nonzero amplitude pair. -/
theorem exists_eigvec {ω : ℝ} {z : ℂ} (hz : m.dispPoly ω z = 0) :
    ∃ α γ : ℂ, (α ≠ 0 ∨ γ ≠ 0) ∧ (z * m.P - m.d11 ω) * α + (z * m.Q - m.d12 ω) * γ = 0 ∧
      (z * m.Q - m.d12 ω) * α + (z * m.R - m.d22 ω) * γ = 0 :=
  exists_ne_zero_iff_det.2 hz

theorem sS_pos (h : m.IsAdmissible) {α γ : ℂ} (hne : α ≠ 0 ∨ γ ≠ 0) :
    0 < (m.P * α.re ^ 2 + 2 * m.Q * α.re * γ.re + m.R * γ.re ^ 2) +
      (m.P * α.im ^ 2 + 2 * m.Q * α.im * γ.im + m.R * γ.im ^ 2) := by
  obtain ⟨hP, hQ, -⟩ := h
  have h0 : ∀ x y : ℝ, 0 ≤ m.P * x ^ 2 + 2 * m.Q * x * y + m.R * y ^ 2 := by
    intro x y
    by_cases hxy : x ≠ 0 ∨ y ≠ 0
    · exact (quadForm_pos hP hQ hxy).le
    · push Not at hxy; simp [hxy.1, hxy.2]
  have : (α.re ≠ 0 ∨ γ.re ≠ 0) ∨ (α.im ≠ 0 ∨ γ.im ≠ 0) := by
    by_contra hc
    push Not at hc
    rcases hne with hα | hγ
    · exact hα (Complex.ext hc.1.1 hc.2.1)
    · exact hγ (Complex.ext hc.1.2 hc.2.2)
  rcases this with h1 | h1
  · linarith [quadForm_pos hP hQ h1, h0 α.im γ.im]
  · linarith [quadForm_pos hP hQ h1, h0 α.re γ.re]

theorem sRho_pos (h : m.IsAdmissible) {α γ : ℂ} (hne : α ≠ 0 ∨ γ ≠ 0) :
    0 < (m.r11 * α.re ^ 2 + 2 * m.r12 * α.re * γ.re + m.r22 * γ.re ^ 2) +
      (m.r11 * α.im ^ 2 + 2 * m.r12 * α.im * γ.im + m.r22 * γ.im ^ 2) := by
  obtain ⟨hP, hQ, hN, h11, hr, hb⟩ := h
  have hm : (⟨m.r11, m.r12, m.r22, m.N, m.r11, m.r12, m.r22, m.b⟩ : BiotMedium).IsAdmissible :=
    ⟨h11, hr, hN, h11, hr, hb⟩
  exact BiotMedium.sS_pos _ hm hne

/-- **Passivity, real part**: every squared slowness has `Re z > 0`. -/
theorem re_pos_of_dispPoly (h : m.IsAdmissible) {ω : ℝ} {z : ℂ} (hz : m.dispPoly ω z = 0) :
    0 < z.re := by
  obtain ⟨α, γ, hne, h1, h2⟩ := m.exists_eigvec hz
  have := (energy_identity m.P m.Q m.R m.r11 m.r12 m.r22 (m.b / ω) h1 h2).1
  exact pos_of_mul_pos_left (this ▸ m.sRho_pos h hne) (m.sS_pos h hne).le

/-- **Passivity**: with `b ≥ 0`, `ω > 0` every squared slowness has `Im z ≥ 0`. -/
theorem im_nonneg_of_dispPoly (h : m.IsAdmissible) {ω : ℝ} (hω : 0 < ω) {z : ℂ}
    (hz : m.dispPoly ω z = 0) : 0 ≤ z.im := by
  obtain ⟨α, γ, hne, h1, h2⟩ := m.exists_eigvec hz
  have := (energy_identity m.P m.Q m.R m.r11 m.r12 m.r22 (m.b / ω) h1 h2).2
  have ht : 0 ≤ m.b / ω := div_nonneg h.2.2.2.2.2 hω.le
  have hs := m.sS_pos h hne
  by_contra hc
  push Not at hc
  have : z.im * ((m.P * α.re ^ 2 + 2 * m.Q * α.re * γ.re + m.R * γ.re ^ 2) +
      (m.P * α.im ^ 2 + 2 * m.Q * α.im * γ.im + m.R * γ.im ^ 2)) < 0 := mul_neg_of_neg_of_pos hc hs
  nlinarith [sq_nonneg (α.re - γ.re), sq_nonneg (α.im - γ.im)]

/-- Biot's **dynamic compatibility** condition `(P+Q)(ρ₁₂+ρ₂₂) = (Q+R)(ρ₁₁+ρ₁₂)`: the only case
in which a compressional wave with solid and fluid in lock-step feels no viscous drag. -/
def DynCompatible : Prop := (m.P + m.Q) * (m.r12 + m.r22) = (m.Q + m.R) * (m.r11 + m.r12)

/-- **Strict attenuation of both compressional waves**: with `b > 0` and `ω > 0` every root of
the dispersion relation has `Im z > 0`, unless the medium is dynamically compatible. -/
theorem im_pos_of_dispPoly (h : m.IsAdmissible) (hb : 0 < m.b) (hc : ¬ m.DynCompatible)
    {ω : ℝ} (hω : 0 < ω) {z : ℂ} (hz : m.dispPoly ω z = 0) : 0 < z.im := by
  rcases (m.im_nonneg_of_dispPoly h hω hz).lt_or_eq with h0 | h0
  · exact h0
  exfalso
  obtain ⟨α, γ, hne, h1, h2⟩ := m.exists_eigvec hz
  have := (energy_identity m.P m.Q m.R m.r11 m.r12 m.r22 (m.b / ω) h1 h2).2
  rw [← h0, zero_mul] at this
  have ht : 0 < m.b / ω := div_pos hb hω
  have hsum : (α.re - γ.re) ^ 2 + (α.im - γ.im) ^ 2 = 0 :=
    (mul_eq_zero.1 this.symm).resolve_left ht.ne'
  have hre : α.re = γ.re := by nlinarith [sq_nonneg (α.re - γ.re), sq_nonneg (α.im - γ.im)]
  have him : α.im = γ.im := by nlinarith [sq_nonneg (α.re - γ.re), sq_nonneg (α.im - γ.im)]
  have hαγ : γ = α := Complex.ext hre.symm him.symm
  subst hαγ
  have hα : γ ≠ 0 := hne.elim id id
  simp only [d11, d12, d22] at h1 h2
  have e1 : (z * (m.P + m.Q) - (m.r11 + m.r12 : ℝ)) * γ = 0 := by
    push_cast; linear_combination h1
  have e2 : (z * (m.Q + m.R) - (m.r12 + m.r22 : ℝ)) * γ = 0 := by
    push_cast; linear_combination h2
  have f1 := (mul_eq_zero.1 e1).resolve_right hα
  have f2 := (mul_eq_zero.1 e2).resolve_right hα
  push_cast at f1 f2
  apply hc
  have : (((m.P + m.Q) * (m.r12 + m.r22) : ℝ) : ℂ) = (((m.Q + m.R) * (m.r11 + m.r12) : ℝ) : ℂ) := by
    push_cast; linear_combination (m.Q + m.R : ℂ) * f1 - (m.P + m.Q : ℂ) * f2
  exact_mod_cast this

end BiotMedium

/-- Principal square root squares back: `(z^{1/2})² = z`. -/
theorem sq_cpow_half {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [sq, ← cpow_add _ _ hz]; norm_num

/-- Imaginary part of the principal square root in polar form. -/
theorem im_cpow_half {z : ℂ} (hz : z ≠ 0) :
    (z ^ (1 / 2 : ℂ)).im = Real.exp ((log z).re / 2) * Real.sin (arg z / 2) := by
  rw [cpow_def_of_ne_zero hz, exp_im]
  congr 2 <;> simp [log_im] <;> ring

/-- Real part of the principal square root in polar form. -/
theorem re_cpow_half {z : ℂ} (hz : z ≠ 0) :
    (z ^ (1 / 2 : ℂ)).re = Real.exp ((log z).re / 2) * Real.cos (arg z / 2) := by
  rw [cpow_def_of_ne_zero hz, exp_re]
  congr 2 <;> simp [log_im] <;> ring

/-- For `Re z > 0` the principal root has positive real part. -/
theorem re_cpow_half_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [re_cpow_half hz0]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith [neg_pi_lt_arg z]
  · have : arg z < Real.pi := arg_lt_pi_iff.2 (Or.inl hz.le)
    linarith

/-- For `Re z > 0`, `Im z^{1/2} > 0 ↔ Im z > 0`. -/
theorem im_cpow_half_pos_iff {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).im ↔ 0 < z.im := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hlt : arg z < Real.pi := arg_lt_pi_iff.2 (Or.inl hz.le)
  have hgt := neg_pi_lt_arg z
  rw [im_cpow_half hz0, mul_pos_iff_of_pos_left (Real.exp_pos _)]
  constructor
  · intro h
    by_contra hc
    have harg : arg z ≤ 0 := by
      rcases (not_lt.1 hc).lt_or_eq with him | him
      · exact (arg_neg_iff.2 him).le
      · exact (arg_eq_zero_iff.2 ⟨hz.le, him⟩).le
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : arg z / 2 ≤ 0)
      (by linarith : -Real.pi ≤ arg z / 2)]
  · intro h
    have h1 : 0 < arg z := by
      rcases (arg_nonneg_iff.2 h.le).lt_or_eq with h2 | h2
      · exact h2
      · exact absurd (arg_eq_zero_iff.1 h2.symm).2 h.ne'
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Wavenumber of a mode with squared slowness `z`: `k = ω z^{1/2}` (principal branch). -/
def wavenumberOf (ω : ℝ) (z : ℂ) : ℂ := (ω : ℂ) * z ^ (1 / 2 : ℂ)

/-- **Every Biot compressional mode is a genuine attenuating wave**: for a root `z` the wavenumber
`k = ω z^{1/2}` solves the dispersion relation, `Re k > 0`, and (for `b > 0`, not dynamically
compatible) `Im k > 0`, so `‖e^{ik⟨θ, sθ⟩}‖ = e^{-Im k · s} → 0`. -/
theorem wavenumber_mode (m : BiotMedium) (h : m.IsAdmissible) (hb : 0 < m.b)
    (hc : ¬ m.DynCompatible) {ω : ℝ} (hω : 0 < ω) {z : ℂ} (hz : m.dispPoly ω z = 0) :
    m.dispPoly ω (wavenumberOf ω z ^ 2 / (ω : ℂ) ^ 2) = 0 ∧ 0 < (wavenumberOf ω z).re ∧
      0 < (wavenumberOf ω z).im := by
  have hre := m.re_pos_of_dispPoly h hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hre
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [wavenumberOf, mul_pow, sq_cpow_half hz0, mul_div_cancel_left₀ _ (pow_ne_zero 2 hω')]
    exact hz
  · rw [wavenumberOf, re_ofReal_mul]; exact mul_pos hω (re_cpow_half_pos hre)
  · rw [wavenumberOf, im_ofReal_mul]
    exact mul_pos hω ((im_cpow_half_pos_iff hre).2 (m.im_pos_of_dispPoly h hb hc hω hz))

/-! ## Shear wave: attenuation and its two frequency limits -/

namespace BiotMedium

variable (m : BiotMedium)

/-- `ρ_S = (det ρ + i t ρ_t)/(ρ₂₂ + i t)` with `t = b/ω`. -/
theorem shearDensity_eq (ω : ℝ) :
    m.shearDensity ω =
      (m.C0 + I * ((m.b / ω : ℝ) : ℂ) * m.rhoT) / (m.r22 + I * ((m.b / ω : ℝ) : ℂ)) := by
  rw [shearDensity, qC_eq]; rfl

/-- Exact imaginary part: `Im ρ_S = t (ρ₁₂ + ρ₂₂)² / (ρ₂₂² + t²)`, `t = b/ω`. -/
theorem shearDensity_im (ω : ℝ) :
    (m.shearDensity ω).im = m.b / ω * (m.r12 + m.r22) ^ 2 / (m.r22 ^ 2 + (m.b / ω) ^ 2) := by
  rw [shearDensity_eq]
  simp only [div_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, normSq_apply]
  unfold C0 rhoT
  ring_nf

/-- Exact real part: `Re ρ_S = (ρ₂₂ det ρ + t² ρ_t) / (ρ₂₂² + t²)`. -/
theorem shearDensity_re (ω : ℝ) :
    (m.shearDensity ω).re =
      (m.r22 * m.C0 + (m.b / ω) ^ 2 * m.rhoT) / (m.r22 ^ 2 + (m.b / ω) ^ 2) := by
  rw [shearDensity_eq]
  simp only [div_re, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, normSq_apply]
  ring_nf

/-- The shear squared slowness `ρ_S/N` has positive real part. -/
theorem shearDensity_re_pos (h : m.IsAdmissible) (ω : ℝ) : 0 < (m.shearDensity ω).re := by
  rw [shearDensity_re]
  have := m.r22_pos h; have := m.C0_pos h; have := m.rhoT_pos h
  positivity

/-- **The shear wave is attenuated** (`b > 0`, `ω > 0`) unless `ρ₁₂ = −ρ₂₂`
(fluid with no inertial or viscous coupling to the shear motion). -/
theorem shearDensity_im_pos (h : m.IsAdmissible) (hb : 0 < m.b) {ω : ℝ} (hω : 0 < ω)
    (h12 : m.r12 + m.r22 ≠ 0) : 0 < (m.shearDensity ω).im := by
  rw [shearDensity_im]
  have := m.r22_pos h
  have : 0 < m.b / ω := div_pos hb hω
  positivity

/-- **Low-frequency shear limit**: as `ω → 0⁺` (`b > 0`) the fluid is dragged along and
`ρ_S → ρ_t`, the total density. -/
theorem tendsto_shearDensity_zero (h : m.IsAdmissible) (hb : 0 < m.b) :
    Tendsto m.shearDensity (𝓝[>] 0) (𝓝 (m.rhoT : ℂ)) := by
  set F : ℝ → ℂ := fun ω => (m.C0 * ((ω / m.b : ℝ) : ℂ) + I * m.rhoT) /
    (m.r22 * ((ω / m.b : ℝ) : ℂ) + I) with hF
  have hcont : ContinuousAt F 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp
  have hF0 : F 0 = m.rhoT := by
    simp only [hF, zero_div, ofReal_zero, mul_zero, zero_add]
    field_simp
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (m.rhoT : ℂ)) :=
    hF0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [shearDensity_eq, hF]
  have hb' : (m.b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω.ne'
  have hden : (m.r22 : ℂ) * ((ω / m.b : ℝ) : ℂ) + I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  push_cast
  push_cast at hden
  rw [div_eq_div_iff hden ?_]
  · field_simp
  · intro h0; have := congrArg Complex.re h0; simp at this; linarith [m.r22_pos h]

/-- **High-frequency shear limit**: as `ω → ∞` the viscous coupling disappears and
`ρ_S → ρ₁₁ − ρ₁₂²/ρ₂₂ = det ρ / ρ₂₂` (Biot's inertial shear density). -/
theorem tendsto_shearDensity_atTop (h : m.IsAdmissible) :
    Tendsto m.shearDensity atTop (𝓝 ((m.C0 / m.r22 : ℝ) : ℂ)) := by
  set G : ℝ → ℂ := fun t => (m.C0 + I * (t : ℂ) * m.rhoT) / (m.r22 + I * (t : ℂ)) with hG
  have h22 : (m.r22 : ℂ) ≠ 0 := ofReal_ne_zero.2 (m.r22_pos h).ne'
  have hcont : ContinuousAt G 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using h22
  have hG0 : G 0 = ((m.C0 / m.r22 : ℝ) : ℂ) := by simp [hG]
  have ht : Tendsto (fun ω : ℝ => m.b / ω) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have := (hG0 ▸ hcont.tendsto).comp ht
  refine this.congr' (Eventually.of_forall fun ω => ?_)
  simp only [Function.comp, hG, shearDensity_eq]

/-! ## Low-frequency compressional waves: diffusive slow wave and Gassmann fast wave -/

/-- Vieta form: the dispersion function factors through any root pair with the right sum and
product. -/
theorem dispPoly_eq_of_vieta (h : m.IsAdmissible) {ω : ℝ} {z₁ z₂ : ℂ}
    (hs : z₁ + z₂ = m.qB ω / m.qA) (hp : z₁ * z₂ = m.qC ω / m.qA) (z : ℂ) :
    m.dispPoly ω z = m.qA * (z - z₁) * (z - z₂) := by
  have hA : (m.qA : ℂ) ≠ 0 := ofReal_ne_zero.2 (m.qA_pos h).ne'
  rw [dispPoly_eq]
  have e1 : m.qB ω = m.qA * (z₁ + z₂) := by rw [hs]; field_simp
  have e2 : m.qC ω = m.qA * (z₁ * z₂) := by rw [hp]; field_simp
  rw [e1, e2]; ring

/-- Root pairs exist at every frequency and can be ordered by modulus
(`‖z₁‖ ≤ ‖z₂‖`: `z₁` is the fast wave, `z₂` the slow wave). -/
theorem exists_ordered_roots (h : m.IsAdmissible) (ω : ℝ) :
    ∃ z₁ z₂ : ℂ, z₁ + z₂ = m.qB ω / m.qA ∧ z₁ * z₂ = m.qC ω / m.qA ∧ ‖z₁‖ ≤ ‖z₂‖ := by
  have hA : (m.qA : ℂ) ≠ 0 := ofReal_ne_zero.2 (m.qA_pos h).ne'
  set D := m.qB ω ^ 2 - 4 * m.qA * m.qC ω
  obtain ⟨s, hsq⟩ : ∃ s : ℂ, s ^ 2 = D := by
    by_cases hD : D = 0
    · exact ⟨0, by simp [hD]⟩
    · exact ⟨D ^ (1 / 2 : ℂ), sq_cpow_half hD⟩
  set u := (m.qB ω - s) / (2 * m.qA)
  set v := (m.qB ω + s) / (2 * m.qA)
  have hsum : u + v = m.qB ω / m.qA := by simp only [u, v]; field_simp; ring
  have hprod : u * v = m.qC ω / m.qA := by
    simp only [u, v]; field_simp; linear_combination (-1 : ℂ) * hsq
  rcases le_total ‖u‖ ‖v‖ with huv | huv
  · exact ⟨u, v, hsum, hprod, huv⟩
  · exact ⟨v, u, by rw [add_comm]; exact hsum, by rw [mul_comm]; exact hprod, huv⟩

/-- `ω B(ω) = ω B₀ + i b H` for `ω ≠ 0`. -/
theorem mul_qB {ω : ℝ} (hω : ω ≠ 0) : (ω : ℂ) * m.qB ω = ω * m.B0 + I * m.b * m.H := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  rw [qB_eq]; push_cast; field_simp

/-- `ω C(ω) = ω det ρ + i b ρ_t` for `ω ≠ 0`. -/
theorem mul_qC {ω : ℝ} (hω : ω ≠ 0) : (ω : ℂ) * m.qC ω = ω * m.C0 + I * m.b * m.rhoT := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  rw [qC_eq]; push_cast; field_simp

/-- **Low-frequency limits of the compressional waves** (`b > 0`, `ω → 0⁺`). For any root pair
ordered by modulus:

* the **slow wave is diffusive**: `k₂²/(iω) = ω z₂ / i → b H / (PR − Q²) = 1/D`, i.e.
  `k₂² ≈ iω/D` with the real diffusivity `D = (PR − Q²)/(bH)` (so `arg k₂ → π/4`);
* the **fast wave has Gassmann's velocity**: `k₁²/ω² = z₁ → ρ_t / H`. -/
theorem tendsto_lowFrequency (h : m.IsAdmissible) (hb : 0 < m.b) (z₁ z₂ : ℝ → ℂ)
    (hs : ∀ ω, 0 < ω → z₁ ω + z₂ ω = m.qB ω / m.qA)
    (hp : ∀ ω, 0 < ω → z₁ ω * z₂ ω = m.qC ω / m.qA)
    (hord : ∀ ω, 0 < ω → ‖z₁ ω‖ ≤ ‖z₂ ω‖) :
    Tendsto (fun ω : ℝ => (ω : ℂ) ^ 2 * z₂ ω / (I * ω)) (𝓝[>] 0)
        (𝓝 ((m.b * m.H / m.qA : ℝ) : ℂ)) ∧
      Tendsto z₁ (𝓝[>] 0) (𝓝 ((m.rhoT / m.H : ℝ) : ℂ)) := by
  have hA : (m.qA : ℂ) ≠ 0 := ofReal_ne_zero.2 (m.qA_pos h).ne'
  have hH : (m.H : ℂ) ≠ 0 := ofReal_ne_zero.2 (m.H_pos h).ne'
  have hbC : (m.b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  -- β = ω(z₁+z₂), γ = ω²z₁z₂, δ = ω z₁ z₂
  set β : ℝ → ℂ := fun ω => ((ω : ℂ) * m.B0 + I * m.b * m.H) / m.qA with hβ
  set γ : ℝ → ℂ := fun ω => (ω : ℂ) * (((ω : ℂ) * m.C0 + I * m.b * m.rhoT) / m.qA) with hγ
  set δ : ℝ → ℂ := fun ω => ((ω : ℂ) * m.C0 + I * m.b * m.rhoT) / m.qA with hδ
  set β₀ : ℂ := I * m.b * m.H / m.qA with hβ₀
  have hβ₀ne : β₀ ≠ 0 := by simp only [β₀]; exact div_ne_zero (by simp [hbC, hH]) hA
  have hβlim : Tendsto β (𝓝[>] 0) (𝓝 β₀) := by
    have : ContinuousAt β 0 := by fun_prop
    have h0 : β 0 = β₀ := by simp [β, β₀]
    exact h0 ▸ this.tendsto.mono_left nhdsWithin_le_nhds
  have hγlim : Tendsto γ (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt γ 0 := by fun_prop
    have h0 : γ 0 = 0 := by simp [γ]
    exact h0 ▸ this.tendsto.mono_left nhdsWithin_le_nhds
  have hδlim : Tendsto δ (𝓝[>] 0) (𝓝 (I * m.b * m.rhoT / m.qA)) := by
    have : ContinuousAt δ 0 := by fun_prop
    have h0 : δ 0 = I * m.b * m.rhoT / m.qA := by simp [δ]
    exact h0 ▸ this.tendsto.mono_left nhdsWithin_le_nhds
  have hw : ∀ ω : ℝ, 0 < ω → (ω : ℂ) * z₁ ω + (ω : ℂ) * z₂ ω = β ω := by
    intro ω hω
    have hω' : ω ≠ 0 := hω.ne'
    rw [← mul_add, hs ω hω, mul_div_assoc', mul_qB m hω']
  have hww : ∀ ω : ℝ, 0 < ω → ((ω : ℂ) * z₁ ω) * ((ω : ℂ) * z₂ ω) = γ ω := by
    intro ω hω
    have hω' : ω ≠ 0 := hω.ne'
    have : ((ω : ℂ) * z₁ ω) * ((ω : ℂ) * z₂ ω) = (ω : ℂ) * ((ω : ℂ) * (z₁ ω * z₂ ω)) := by ring
    rw [this, hp ω hω, mul_div_assoc', mul_qC m hω']
  -- w₁ → 0
  have hβev : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ‖β₀‖ / 2 < ‖β ω‖ :=
    (hβlim.norm).eventually (lt_mem_nhds (by have := norm_pos_iff.2 hβ₀ne; linarith))
  have hw1 : Tendsto (fun ω : ℝ => (ω : ℂ) * z₁ ω) (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ᶠ ω : ℝ in 𝓝[>] (0 : ℝ), ‖(ω : ℂ) * z₁ ω‖ ≤ 4 / ‖β₀‖ * ‖γ ω‖ := by
      filter_upwards [hβev, self_mem_nhdsWithin] with ω h1 (hω : 0 < ω)
      have hb0 : 0 < ‖β₀‖ := norm_pos_iff.2 hβ₀ne
      have hle : ‖(ω : ℂ) * z₁ ω‖ ≤ ‖(ω : ℂ) * z₂ ω‖ := by
        rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hord ω hω) (norm_nonneg _)
      have htri : ‖β ω‖ ≤ 2 * ‖(ω : ℂ) * z₂ ω‖ := by
        rw [← hw ω hω]; linarith [norm_add_le ((ω : ℂ) * z₁ ω) ((ω : ℂ) * z₂ ω)]
      have hprod : ‖(ω : ℂ) * z₁ ω‖ * ‖(ω : ℂ) * z₂ ω‖ = ‖γ ω‖ := by
        rw [← norm_mul, hww ω hω]
      rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
      nlinarith [norm_nonneg ((ω : ℂ) * z₁ ω), norm_nonneg ((ω : ℂ) * z₂ ω)]
    have hlim0 : Tendsto (fun ω => 4 / ‖β₀‖ * ‖γ ω‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hγlim.norm).const_mul (4 / ‖β₀‖)
    exact squeeze_zero_norm' hbound hlim0
  -- w₂ → β₀
  have hw2 : Tendsto (fun ω : ℝ => (ω : ℂ) * z₂ ω) (𝓝[>] 0) (𝓝 β₀) := by
    have := hβlim.sub hw1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [← hw ω hω]; ring
  constructor
  · have hlim := hw2.div_const I
    have hval : β₀ / I = ((m.b * m.H / m.qA : ℝ) : ℂ) := by
      simp only [β₀]; push_cast; field_simp
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω.ne'
    field_simp
  · have hlim := hδlim.div hw2 hβ₀ne
    have hval : I * m.b * m.rhoT / m.qA / β₀ = ((m.rhoT / m.H : ℝ) : ℂ) := by
      simp only [β₀]; push_cast; field_simp
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hw2.eventually_ne hβ₀ne] with ω (hω : 0 < ω) hne
    have hω' : ω ≠ 0 := hω.ne'
    have hz2 : z₂ ω ≠ 0 := by rintro h0; apply hne; rw [h0, mul_zero]
    have : δ ω = (ω : ℂ) * (z₁ ω * z₂ ω) := by rw [hp ω hω, mul_div_assoc', mul_qC m hω']
    simp only [Pi.div_apply]
    have hωC : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω'
    rw [this]; field_simp

end BiotMedium

/-! ## Density scaling: what velocities cannot see -/

/-- Rescaling all moduli, densities and the viscous coupling by `c`. -/
def BiotMedium.scale (m : BiotMedium) (c : ℝ) : BiotMedium :=
  ⟨c * m.P, c * m.Q, c * m.R, c * m.N, c * m.r11, c * m.r12, c * m.r22, c * m.b⟩

/-- **Non-identifiability without a density datum**: `dispPoly` of the rescaled medium is
`c² · dispPoly`, so every compressional slowness is unchanged; the shear slowness `ρ_S/N` is
unchanged too. -/
theorem BiotMedium.scale_dispPoly (m : BiotMedium) (c ω : ℝ) (z : ℂ) :
    (m.scale c).dispPoly ω z = (c : ℂ) ^ 2 * m.dispPoly ω z := by
  simp only [BiotMedium.dispPoly, BiotMedium.scale, BiotMedium.d11, BiotMedium.d12,
    BiotMedium.d22]
  push_cast; ring

theorem BiotMedium.scale_shear (m : BiotMedium) {c : ℝ} (hc : c ≠ 0) (ω : ℝ) :
    (m.scale c).shearDensity ω / ((m.scale c).N : ℂ) = m.shearDensity ω / (m.N : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  simp only [BiotMedium.shearDensity, BiotMedium.qC, BiotMedium.scale, BiotMedium.d11,
    BiotMedium.d12, BiotMedium.d22]
  push_cast
  by_cases hN : (m.N : ℂ) = 0
  · simp [hN]
  by_cases hd : (m.r22 : ℂ) + I * (m.b / ω) = 0
  · have : (c : ℂ) * m.r22 + I * (c * m.b / ω) = c * ((m.r22 : ℂ) + I * (m.b / ω)) := by ring
    rw [this, hd]; simp
  · have : (c : ℂ) * m.r22 + I * (c * m.b / ω) = c * ((m.r22 : ℂ) + I * (m.b / ω)) := by ring
    rw [this]
    field_simp

/-! ## Biot–Gassmann rocks and the inversion for porosity, frame moduli and permeability -/

/-- A Biot–Gassmann rock: porosity `φ`, grain / fluid / drained-frame bulk moduli `K_s`, `K_f`,
`K_b`, frame shear modulus `μ`, grain / fluid densities `ρ_s`, `ρ_f`, tortuosity `α`, fluid
viscosity `η`, permeability `κ`. -/
structure GassmannRock where
  /-- Porosity `φ`. -/
  phi : ℝ
  /-- Grain bulk modulus `K_s`. -/
  Ks : ℝ
  /-- Fluid bulk modulus `K_f`. -/
  Kf : ℝ
  /-- Drained frame bulk modulus `K_b`. -/
  Kb : ℝ
  /-- Frame shear modulus `μ`. -/
  mu : ℝ
  /-- Grain density `ρ_s`. -/
  rhoS : ℝ
  /-- Fluid density `ρ_f`. -/
  rhoF : ℝ
  /-- Tortuosity `α ≥ 1`. -/
  alpha : ℝ
  /-- Fluid viscosity `η`. -/
  eta : ℝ
  /-- Permeability `κ`. -/
  kappa : ℝ

namespace GassmannRock

variable (g : GassmannRock)

/-- Physical constraints: `0 < φ < 1`, positive moduli and densities, `α ≥ 1`, `η, κ > 0`, and
`K_b ≤ (1 − φ) K_s` (Biot coefficient `β ≥ φ`). -/
def IsPhysical : Prop :=
  0 < g.phi ∧ g.phi < 1 ∧ 0 < g.Ks ∧ 0 < g.Kf ∧ 0 < g.Kb ∧ g.Kb ≤ (1 - g.phi) * g.Ks ∧
    0 < g.mu ∧ 0 < g.rhoS ∧ 0 < g.rhoF ∧ 1 ≤ g.alpha ∧ 0 < g.eta ∧ 0 < g.kappa

/-- Biot–Willis coefficient `β = 1 − K_b/K_s`. -/
def beta : ℝ := 1 - g.Kb / g.Ks

/-- `1/M = φ/K_f + (β − φ)/K_s`. -/
def mInv : ℝ := g.phi / g.Kf + (g.beta - g.phi) / g.Ks

/-- Biot modulus `M`. -/
def bigM : ℝ := 1 / g.mInv

/-- Gassmann's saturated (undrained) bulk modulus `K_sat = K_b + β² M`. -/
def Ksat : ℝ := g.Kb + g.beta ^ 2 * g.bigM

/-- Bulk density `ρ_t = (1 − φ) ρ_s + φ ρ_f`. -/
def bulkDensity : ℝ := (1 - g.phi) * g.rhoS + g.phi * g.rhoF

/-- The Biot medium of the rock (Biot–Willis 1957 constants, Biot's tortuosity densities,
`b = η φ² / κ`). -/
def toMedium : BiotMedium where
  P := g.Kb + 4 / 3 * g.mu + (g.beta - g.phi) ^ 2 * g.bigM
  Q := g.phi * (g.beta - g.phi) * g.bigM
  R := g.phi ^ 2 * g.bigM
  N := g.mu
  r11 := (1 - g.phi) * g.rhoS + (g.alpha - 1) * g.phi * g.rhoF
  r12 := -((g.alpha - 1) * g.phi * g.rhoF)
  r22 := g.alpha * g.phi * g.rhoF
  b := g.eta * g.phi ^ 2 / g.kappa

theorem mInv_pos (h : g.IsPhysical) : 0 < g.mInv := by
  obtain ⟨hφ, -, hs, hf, -, hβ, -⟩ := h
  have : 0 ≤ g.beta - g.phi := by
    unfold beta; rw [sub_sub, sub_nonneg, div_add' _ _ _ hs.ne', div_le_one hs]; linarith
  unfold mInv; positivity

theorem bigM_pos (h : g.IsPhysical) : 0 < g.bigM := by
  unfold bigM; exact one_div_pos.2 (g.mInv_pos h)

/-- `H = P + 2Q + R = K_sat + 4μ/3` (Gassmann). -/
theorem toMedium_H : g.toMedium.H = g.Ksat + 4 / 3 * g.mu := by
  simp only [BiotMedium.H, toMedium, Ksat]; ring

/-- `PR − Q² = φ² M (K_b + 4μ/3)`. -/
theorem toMedium_qA : g.toMedium.qA = g.phi ^ 2 * g.bigM * (g.Kb + 4 / 3 * g.mu) := by
  simp only [BiotMedium.qA, toMedium]; ring

/-- `ρ₁₁ + 2ρ₁₂ + ρ₂₂ = (1 − φ) ρ_s + φ ρ_f`. -/
theorem toMedium_rhoT : g.toMedium.rhoT = g.bulkDensity := by
  simp only [BiotMedium.rhoT, toMedium, bulkDensity]; ring

/-- Biot's inertial shear density `det ρ / ρ₂₂ = ρ_t − φ ρ_f / α`. -/
theorem toMedium_C0_div (h : g.IsPhysical) :
    g.toMedium.C0 / g.toMedium.r22 = g.bulkDensity - g.phi * g.rhoF / g.alpha := by
  obtain ⟨hφ, -, -, -, -, -, -, -, hf, hα, -⟩ := h
  have : g.alpha * g.phi * g.rhoF ≠ 0 := by positivity
  simp only [BiotMedium.C0, toMedium, bulkDensity]
  field_simp
  ring

/-- The Biot medium of a physical rock is admissible. -/
theorem toMedium_admissible (h : g.IsPhysical) : g.toMedium.IsAdmissible := by
  have hM := g.bigM_pos h
  obtain ⟨hφ, hφ1, hs, hf, hb, hβ, hμ, hρs, hρf, hα, hη, hκ⟩ := h
  have hβφ : 0 ≤ g.beta - g.phi := by
    unfold beta; rw [sub_sub, sub_nonneg, div_add' _ _ _ hs.ne', div_le_one hs]; linarith
  refine ⟨by simp only [toMedium]; positivity, ?_, by simpa [toMedium] using hμ, ?_, ?_, ?_⟩
  · simp only [toMedium]
    have : 0 < g.phi ^ 2 * g.bigM * (g.Kb + 4 / 3 * g.mu) := by positivity
    nlinarith
  · simp only [toMedium]
    have : 0 < (1 - g.phi) * g.rhoS := mul_pos (by linarith) hρs
    have : 0 ≤ (g.alpha - 1) * g.phi * g.rhoF := by
      have := sub_nonneg.2 hα; positivity
    linarith
  · simp only [toMedium]
    have h1 : 0 < g.alpha * g.phi * g.rhoF * ((1 - g.phi) * g.rhoS) := by
      have : 0 < 1 - g.phi := by linarith
      have : 0 < g.alpha := by linarith
      positivity
    have h2 : 0 ≤ (g.alpha - 1) * g.phi ^ 2 * g.rhoF ^ 2 := by
      have := sub_nonneg.2 hα; positivity
    nlinarith
  · simp only [toMedium]; positivity

/-! ### The four data and the recovery formulas -/

/-- Low-frequency shear datum `v_{S,0}² = N/ρ_t`. -/
def shearLow : ℝ := g.toMedium.N / g.toMedium.rhoT

/-- High-frequency shear datum `v_{S,∞}² = N / (det ρ/ρ₂₂)`. -/
def shearHigh : ℝ := g.toMedium.N / (g.toMedium.C0 / g.toMedium.r22)

/-- Low-frequency fast-compressional datum (Gassmann) `v_{P,0}² = H/ρ_t`. -/
def fastLow : ℝ := g.toMedium.H / g.toMedium.rhoT

/-- Slow-wave diffusivity datum `D = (PR − Q²)/(bH)`. -/
def diffusivity : ℝ := g.toMedium.qA / (g.toMedium.b * g.toMedium.H)

/-- Porosity from the shear dispersion ratio `r = v_{S,∞}²/v_{S,0}²` (known `ρ_s`, `ρ_f`, `α`). -/
def phiOf (rhoS rhoF alpha r : ℝ) : ℝ :=
  (r - 1) * rhoS / ((r - 1) * (rhoS - rhoF) + r * rhoF / alpha)

/-- Gassmann inversion `K_sat ↦ K_b` (known `φ`, `K_s`, `K_f`). -/
def KbOf (phi Ks Kf K : ℝ) : ℝ :=
  Ks * (K * (phi * Ks + (1 - phi) * Kf) - Kf * Ks) / (K * Kf + phi * Ks * (Ks - Kf) - Kf * Ks)

/-- **Porosity recovery** from the two shear limits. -/
theorem phiOf_eq (h : g.IsPhysical) :
    phiOf g.rhoS g.rhoF g.alpha (g.shearHigh / g.shearLow) = g.phi := by
  have hadm := g.toMedium_admissible h
  have hrt := g.toMedium.rhoT_pos hadm
  have hC := g.toMedium_C0_div h
  obtain ⟨hφ, hφ1, -, -, -, -, hμ, hρs, hρf, hα, -⟩ := h
  have hα0 : 0 < g.alpha := by linarith
  have hx : 0 < g.bulkDensity - g.phi * g.rhoF / g.alpha := by
    unfold bulkDensity
    have : g.phi * g.rhoF / g.alpha ≤ g.phi * g.rhoF := div_le_self (by positivity) hα
    nlinarith
  rw [toMedium_rhoT] at hrt
  have hr : g.shearHigh / g.shearLow =
      g.bulkDensity / (g.bulkDensity - g.phi * g.rhoF / g.alpha) := by
    unfold shearHigh shearLow
    rw [hC, toMedium_rhoT]
    have : g.toMedium.N = g.mu := rfl
    rw [this]; field_simp
  set r := g.shearHigh / g.shearLow
  unfold bulkDensity at hx hr
  have hr' : r * ((1 - g.phi) * g.rhoS + g.phi * g.rhoF - g.phi * g.rhoF / g.alpha) =
      (1 - g.phi) * g.rhoS + g.phi * g.rhoF := by
    rw [hr, div_mul_cancel₀ _ hx.ne']
  have hden : ((r - 1) * (g.rhoS - g.rhoF) + r * g.rhoF / g.alpha) *
      ((1 - g.phi) * g.rhoS + g.phi * g.rhoF - g.phi * g.rhoF / g.alpha) =
      g.rhoF * g.rhoS / g.alpha := by
    field_simp
    field_simp at hr'
    linear_combination (g.alpha * (g.rhoS - g.rhoF) + g.rhoF) * hr'
  have hne : (r - 1) * (g.rhoS - g.rhoF) + r * g.rhoF / g.alpha ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hden
    have : 0 < g.rhoF * g.rhoS / g.alpha := by positivity
    linarith
  unfold phiOf
  rw [div_eq_iff hne]
  field_simp
  field_simp at hr'
  linear_combination hr'

/-- `K_f K_s² / M = φK_s² + K_fK_s − K_fK_b − φK_fK_s`. -/
def gE : ℝ := g.phi * g.Ks ^ 2 + g.Kf * g.Ks - g.Kf * g.Kb - g.phi * g.Kf * g.Ks

theorem gE_eq (h : g.IsPhysical) : g.gE = g.Kf * g.Ks ^ 2 * g.mInv := by
  obtain ⟨-, -, hs, hf, -⟩ := h
  unfold gE mInv beta; field_simp; ring

theorem gE_pos (h : g.IsPhysical) : 0 < g.gE := by
  rw [g.gE_eq h]; have := g.mInv_pos h; have := h.2.2.1; have := h.2.2.2.1; positivity

/-- Gassmann's equation in closed form: `K_sat = K_b + K_f (K_s − K_b)² / E`. -/
theorem Ksat_eq (h : g.IsPhysical) : g.Ksat = g.Kb + g.Kf * (g.Ks - g.Kb) ^ 2 / g.gE := by
  have hE := g.gE_pos h
  have hm := g.mInv_pos h
  have hs := h.2.2.1
  have hf := h.2.2.2.1
  have e : g.mInv = g.gE / (g.Kf * g.Ks ^ 2) := by rw [g.gE_eq h]; field_simp
  unfold Ksat bigM
  rw [e]
  unfold beta
  field_simp

/-- **Gassmann inversion**: the drained frame modulus is recovered from `K_sat` when the
fluid and grain moduli differ (for `K_f = K_s` the fluid is invisible in `K_sat`). -/
theorem KbOf_eq (h : g.IsPhysical) (hfs : g.Kf ≠ g.Ks) : KbOf g.phi g.Ks g.Kf g.Ksat = g.Kb := by
  have hE := g.gE_pos h
  have hs := h.2.2.1
  have hφ := h.1
  have hd : (g.Ksat * g.Kf + g.phi * g.Ks * (g.Ks - g.Kf) - g.Kf * g.Ks) * g.gE =
      g.phi ^ 2 * g.Ks ^ 2 * (g.Kf - g.Ks) ^ 2 := by
    rw [g.Ksat_eq h]; field_simp; unfold gE; ring
  have hne : g.Ksat * g.Kf + g.phi * g.Ks * (g.Ks - g.Kf) - g.Kf * g.Ks ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hd
    have : 0 < g.phi ^ 2 * g.Ks ^ 2 * (g.Kf - g.Ks) ^ 2 := by
      have := sub_ne_zero.2 hfs; positivity
    linarith
  unfold KbOf
  rw [div_eq_iff hne, g.Ksat_eq h]
  field_simp
  unfold gE
  ring

/-- Biot modulus as a function of `(φ, K_s, K_f, K_b)`. -/
def bigMOf (phi Ks Kf Kb : ℝ) : ℝ := 1 / (phi / Kf + ((1 - Kb / Ks) - phi) / Ks)

/-- **The inversion map**: known `(K_s, K_f, ρ_s, ρ_f, α, η)` and the four data
`(v_{S,0}², v_{S,∞}², v_{P,0}², D)` ↦ `(φ, μ, K_b, κ)`. -/
def invert (Ks Kf rhoS rhoF alpha eta sL sH fL D : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let phi := phiOf rhoS rhoF alpha (sH / sL)
  let rt := (1 - phi) * rhoS + phi * rhoF
  let mu := rt * sL
  let Kb := KbOf phi Ks Kf (rt * fL - 4 / 3 * mu)
  (phi, mu, Kb, eta * D * (rt * fL) / (bigMOf phi Ks Kf Kb * (Kb + 4 / 3 * mu)))

/-- **Biot–Gassmann inversion** (exact): with the grain and fluid constants
`(K_s, K_f, ρ_s, ρ_f, α, η)` known and `K_f ≠ K_s`, the low/high-frequency shear speeds, the
low-frequency (Gassmann) fast speed and the slow-wave diffusivity determine porosity, frame
shear and bulk moduli and permeability. -/
theorem invert_eq (h : g.IsPhysical) (hfs : g.Kf ≠ g.Ks) :
    invert g.Ks g.Kf g.rhoS g.rhoF g.alpha g.eta g.shearLow g.shearHigh g.fastLow g.diffusivity =
      (g.phi, g.mu, g.Kb, g.kappa) := by
  have hadm := g.toMedium_admissible h
  have hrt := g.toMedium.rhoT_pos hadm
  have hH := g.toMedium.H_pos hadm
  have hM := g.bigM_pos h
  rw [toMedium_rhoT] at hrt
  have hphi := g.phiOf_eq h
  have hmu : g.bulkDensity * g.shearLow = g.mu := by
    unfold shearLow; rw [toMedium_rhoT]; have : g.toMedium.N = g.mu := rfl
    rw [this]; field_simp
  have hfl : g.bulkDensity * g.fastLow = g.toMedium.H := by
    unfold fastLow; rw [toMedium_rhoT]; field_simp
  have hK : g.bulkDensity * g.fastLow - 4 / 3 * g.mu = g.Ksat := by
    rw [hfl, toMedium_H]; ring
  have hKb := g.KbOf_eq h hfs
  have hMof : bigMOf g.phi g.Ks g.Kf g.Kb = g.bigM := rfl
  obtain ⟨hφ, -, -, -, hb, -, hμ, -, -, -, hη, hκ⟩ := h
  have hbd : g.bulkDensity = (1 - g.phi) * g.rhoS + g.phi * g.rhoF := rfl
  rw [hbd] at hmu hfl hK
  simp only [invert, hphi]
  rw [hmu, hK, hKb, hfl, hMof]
  congr 3
  unfold diffusivity
  rw [toMedium_qA]
  have : g.toMedium.b = g.eta * g.phi ^ 2 / g.kappa := rfl
  rw [this]
  field_simp

/-- **Capstone: poroelastic Biot wave tomography of a Biot–Gassmann rock.** For a physical rock
with `K_f ≠ K_s`:
1. its Biot medium is admissible and dissipative (`b > 0`);
2. the four data are read off the exact dispersion relation: `N/ρ_S(ω) → v_{S,0}²` as `ω → 0⁺`,
   `N/ρ_S(ω) → v_{S,∞}²` as `ω → ∞`, and for every modulus-ordered root pair the fast slowness
   tends to `1/v_{P,0}²` and the slow wave is diffusive, `k₂²/(iω) → 1/D`;
3. `invert` recovers `(φ, μ, K_b, κ)` exactly from these data. -/
theorem biot_gassmann_tomography (h : g.IsPhysical) (hfs : g.Kf ≠ g.Ks) :
    g.toMedium.IsAdmissible ∧ 0 < g.toMedium.b ∧
      Tendsto (fun ω => (g.toMedium.N : ℂ) / g.toMedium.shearDensity ω) (𝓝[>] 0)
        (𝓝 (g.shearLow : ℂ)) ∧
      Tendsto (fun ω => (g.toMedium.N : ℂ) / g.toMedium.shearDensity ω) atTop
        (𝓝 (g.shearHigh : ℂ)) ∧
      (∀ z₁ z₂ : ℝ → ℂ, (∀ ω, 0 < ω → z₁ ω + z₂ ω = g.toMedium.qB ω / g.toMedium.qA) →
        (∀ ω, 0 < ω → z₁ ω * z₂ ω = g.toMedium.qC ω / g.toMedium.qA) →
        (∀ ω, 0 < ω → ‖z₁ ω‖ ≤ ‖z₂ ω‖) →
        Tendsto z₁ (𝓝[>] 0) (𝓝 ((g.fastLow)⁻¹ : ℂ)) ∧
          Tendsto (fun ω : ℝ => (ω : ℂ) ^ 2 * z₂ ω / (I * ω)) (𝓝[>] 0)
            (𝓝 ((g.diffusivity)⁻¹ : ℂ))) ∧
      invert g.Ks g.Kf g.rhoS g.rhoF g.alpha g.eta g.shearLow g.shearHigh g.fastLow
        g.diffusivity = (g.phi, g.mu, g.Kb, g.kappa) := by
  have hadm := g.toMedium_admissible h
  have hb : 0 < g.toMedium.b := by
    have := h.1; have := h.2.2.2.2.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2.2.2.2.2
    simp only [toMedium]; positivity
  have hrt := g.toMedium.rhoT_pos hadm
  have hC : 0 < g.toMedium.C0 / g.toMedium.r22 :=
    div_pos (g.toMedium.C0_pos hadm) (g.toMedium.r22_pos hadm)
  refine ⟨hadm, hb, ?_, ?_, ?_, g.invert_eq h hfs⟩
  · have := (tendsto_const_nhds (x := (g.toMedium.N : ℂ))).div
      (g.toMedium.tendsto_shearDensity_zero hadm hb) (ofReal_ne_zero.2 hrt.ne')
    unfold shearLow; push_cast; exact this
  · have := (tendsto_const_nhds (x := (g.toMedium.N : ℂ))).div
      (g.toMedium.tendsto_shearDensity_atTop hadm) (ofReal_ne_zero.2 hC.ne')
    unfold shearHigh; push_cast; push_cast at this; exact this
  · intro z₁ z₂ hs hp hord
    obtain ⟨hslow, hfast⟩ := g.toMedium.tendsto_lowFrequency hadm hb z₁ z₂ hs hp hord
    refine ⟨?_, ?_⟩
    · unfold fastLow; push_cast; push_cast at hfast; rwa [inv_div]
    · unfold diffusivity; push_cast; push_cast at hslow; rwa [inv_div]

end GassmannRock

end MathlibExt.Analysis.Scattering.PoroelasticBiotWaveTomography3D
