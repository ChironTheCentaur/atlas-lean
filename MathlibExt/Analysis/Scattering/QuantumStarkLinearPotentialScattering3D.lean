/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Quantum Stark scattering by a linear potential in `ℝ³`

The Stark Hamiltonian is `H = -Δ + ⟪E, x⟫ + V` on `ℝ³` with a constant field `E`. This file proves
the closed-form core of its scattering theory: the free Stark dynamics, the Avron–Herbst formula,
the high-velocity limit of the first-order (Dyson) phase as an X-ray transform, and recovery of `V`.

## Main results

* Fourier-side free Stark propagator `starkProp E t f p = e^{-iφ(t,p)} f(p + tE)` with action
  `φ(t, p) = t‖p‖² + t²⟪p, E⟫ + t³‖E‖²/3` (`starkPhase`): cocycle `starkPhase_add`, group law
  `starkProp_add`, `L²` mass `integral_norm_sq_starkProp`, `memLp_two_starkProp`, and the
  momentum-space Schrödinger equation `starkProp_schrodinger` (`i∂ₜû = ‖p‖²û + i∂_E û`).
* Position space: the accelerated plane wave `starkWave` (momentum `k - tE`) solves
  `i ∂ₜ u = -Δu + ⟪E, x⟫ u` (`starkWave_schrodinger`, Laplacian along coordinate lines
  `coordLap`), and the **Avron–Herbst formula** `starkWave_eq_gauge`:
  `u(t, x) = e^{-i(t⟪E, x⟫ + t³‖E‖²/3)} v(t, x + t²E)` with `v` the free plane wave `freeWave`.
* Classical Stark trajectory `starkTraj E x v t = x + 2t v - t²E` (`hasDerivAt_starkTraj`), Dyson
  phase `starkDyson V E x v = ∫ V(x(t)) dt`, X-ray transform `xray V ω x = ∫ V(x + sω) ds`.
  **High-velocity limit** `tendsto_starkDyson`: `2r · starkDyson V E x (rω) → xray V ω x` as
  `r → ∞` for `V` continuous with compact support and `ω` not parallel to `E` (uniform window
  `exists_abs_le_of_norm_le`; arc-length rescaling `smul_starkDyson_eq`).
* **Fourier slice** `fourier_eq_slab_xray`: for `ξ ⊥ ω`,
  `𝓕 V ξ = ∫_{0 ≤ ⟪x, ω⟫ ≤ 1} e^{-2πi⟪x, ξ⟫} X V(ω, x) dx` (Mathlib's `e^{-2πi⟨x, ξ⟩}`).
* Uniqueness: `exists_unit_perp` (every `ξ` is orthogonal to a unit `ω ⊥ E`), `eq_of_xray_eq`
  (X-ray data along directions `⊥ E` determine `V`), `eq_of_starkDyson_eq` (high-velocity Dyson
  data along directions `⊥ E` determine `V`).
* `quantumStarkLinearPotentialScattering3D` collects these.

## Scope

The Avron–Herbst identity is proved for the Fourier-side propagator on every differentiable `f` and
for plane waves in position space, not as an identity of unitary groups on `L²(ℝ³)`; the Stark wave
operators and S-matrix of `H` are not constructed. The high-velocity statement is about the
first-order Dyson phase along the classical trajectory (the leading term of the Enss–Weder /
Nicoleau high-velocity expansion), not about the exact S-matrix. For `ω` parallel to `E` the
parabola turns back along the same line and can cross the support a second time; those directions
are excluded (`E = 0 ∨ ∀ c, E ≠ c • ω`) and their limit is not treated here.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D

open MeasureTheory Complex Real FourierTransform Filter Topology
open scoped RealInnerProductSpace

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Propagator

/-- Stark action `φ(t, p) = ∫₀ᵗ ‖p + sE‖² ds = t‖p‖² + t²⟪p, E⟫ + t³‖E‖²/3`. -/
def starkPhase (E : E3) (t : ℝ) (p : E3) : ℝ :=
  t * ‖p‖ ^ 2 + t ^ 2 * ⟪p, E⟫ + t ^ 3 * ‖E‖ ^ 2 / 3

/-- Free Stark propagator on the Fourier side: `(U(t) f)(p) = e^{-iφ(t,p)} f(p + tE)`. -/
def starkProp (E : E3) (t : ℝ) (f : E3 → ℂ) (p : E3) : ℂ :=
  Complex.exp (-(↑(starkPhase E t p) * I)) * f (p + t • E)

theorem norm_add_smul_sq (p E : E3) (s : ℝ) :
    ‖p + s • E‖ ^ 2 = ‖p‖ ^ 2 + 2 * s * ⟪p, E⟫ + s ^ 2 * ‖E‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

/-- Cocycle identity of the Stark action: `φ(s, p) + φ(t, p + sE) = φ(s + t, p)`. -/
theorem starkPhase_add (E : E3) (s t : ℝ) (p : E3) :
    starkPhase E s p + starkPhase E t (p + s • E) = starkPhase E (s + t) p := by
  simp only [starkPhase, norm_add_smul_sq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  ring

theorem starkProp_zero (E : E3) (f : E3 → ℂ) : starkProp E 0 f = f := by
  funext p; simp [starkProp, starkPhase]

/-- Group law of the free Stark propagator: `U(s + t) = U(s) U(t)`. -/
theorem starkProp_add (E : E3) (s t : ℝ) (f : E3 → ℂ) :
    starkProp E (s + t) f = starkProp E s (starkProp E t f) := by
  funext p
  simp only [starkProp, ← starkPhase_add E s t p, add_assoc, ← add_smul, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem norm_starkProp (E : E3) (t : ℝ) (f : E3 → ℂ) (p : E3) :
    ‖starkProp E t f p‖ = ‖f (p + t • E)‖ := by
  rw [starkProp, norm_mul, Complex.norm_exp]; simp

/-- The free Stark propagator preserves the `L²` mass. -/
theorem integral_norm_sq_starkProp (E : E3) (t : ℝ) (f : E3 → ℂ) :
    ∫ p, ‖starkProp E t f p‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  simp_rw [norm_starkProp]
  exact integral_add_right_eq_self (fun p => ‖f p‖ ^ 2) (t • E)

theorem memLp_two_starkProp {E : E3} {f : E3 → ℂ} (hf : MemLp f 2) (t : ℝ) :
    MemLp (starkProp E t f) 2 := by
  have hs : MemLp (fun p => f (p + t • E)) 2 :=
    hf.comp_measurePreserving (measurePreserving_add_right volume (t • E))
  have hc : Continuous fun p : E3 => Complex.exp (-(↑(starkPhase E t p) * I)) := by
    unfold starkPhase; fun_prop
  refine hs.of_le_mul (c := 1) ?_ (Eventually.of_forall fun p => ?_)
  · exact hc.aestronglyMeasurable.mul hs.aestronglyMeasurable
  · rw [norm_starkProp, one_mul]

theorem hasDerivAt_starkPhase_time (E : E3) (t : ℝ) (p : E3) :
    HasDerivAt (fun t => starkPhase E t p) (‖p + t • E‖ ^ 2) t := by
  have h : HasDerivAt (fun t => starkPhase E t p)
      (1 * ‖p‖ ^ 2 + (2 * t) * ⟪p, E⟫ + (3 * t ^ 2) * ‖E‖ ^ 2 / 3) t := by
    unfold starkPhase
    have h2 := (hasDerivAt_pow 2 t).mul_const ⟪p, E⟫
    have h3 := ((hasDerivAt_pow 3 t).mul_const (‖E‖ ^ 2)).div_const 3
    have h1 := (hasDerivAt_id t).mul_const (‖p‖ ^ 2)
    exact ((h1.add h2).add h3).congr_deriv (by simp)
  convert h using 1; rw [norm_add_smul_sq]; ring

theorem hasDerivAt_starkPhase_shift (E : E3) (t : ℝ) (p : E3) :
    HasDerivAt (fun s : ℝ => starkPhase E t (p + s • E)) (2 * t * ⟪p, E⟫ + t ^ 2 * ‖E‖ ^ 2) 0 := by
  have he : (fun s : ℝ => starkPhase E t (p + s • E)) = fun s =>
      starkPhase E t p + s * (2 * t * ⟪p, E⟫ + t ^ 2 * ‖E‖ ^ 2) + s ^ 2 * (t * ‖E‖ ^ 2) := by
    funext s
    simp only [starkPhase, norm_add_smul_sq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    ring
  rw [he]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * t * ⟪p, E⟫ + t ^ 2 * ‖E‖ ^ 2)).const_add
    (starkPhase E t p)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (t * ‖E‖ ^ 2))
  exact h.congr_deriv (by simp)

/-- The free Stark propagator solves the momentum-space Schrödinger equation of
`H₀ = -Δ + ⟪E, x⟫`: `i ∂ₜ û = ‖p‖² û + i ∂_E û` (the position operator `x` is `i∇ₚ` for
`û(p) = ∫ e^{-i⟪p, x⟫} u(x) dx`). -/
theorem starkProp_schrodinger (E : E3) {f : E3 → ℂ} (hf : Differentiable ℝ f) (t : ℝ) (p : E3) :
    I * deriv (fun t => starkProp E t f p) t =
      ↑(‖p‖ ^ 2) * starkProp E t f p + I * deriv (fun s : ℝ => starkProp E t f (p + s • E)) 0 := by
  set D := fderiv ℝ f (p + t • E) E
  have hft : HasDerivAt (fun t : ℝ => f (p + t • E)) D t := by
    have hl : HasDerivAt (fun t : ℝ => p + t • E) E t := by
      simpa using ((hasDerivAt_id t).smul_const E).const_add p
    exact (hf (p + t • E)).hasFDerivAt.comp_hasDerivAt t hl
  have hfs : HasDerivAt (fun s : ℝ => f (p + s • E + t • E)) D 0 := by
    have hl : HasDerivAt (fun s : ℝ => p + s • E + t • E) E 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const E).const_add p).add_const (t • E)
    exact (hf (p + t • E)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hexp : ∀ {g : ℝ → ℝ} {g' x : ℝ}, HasDerivAt g g' x →
      HasDerivAt (fun x => Complex.exp (-(↑(g x) * I))) (-(↑g' * I) *
        Complex.exp (-(↑(g x) * I))) x := by
    intro g g' x hg
    have h0 : HasDerivAt (fun x => -(↑(g x) * I)) (-(↑g' * I)) x :=
      (hg.ofReal_comp.mul_const I).neg
    exact h0.cexp.congr_deriv (mul_comm _ _)
  have h1 := (hexp (hasDerivAt_starkPhase_time E t p)).mul hft
  have h2 := (hexp (hasDerivAt_starkPhase_shift E t p)).mul hfs
  rw [show deriv (fun t => starkProp E t f p) t = _ from h1.deriv,
    show deriv (fun s : ℝ => starkProp E t f (p + s • E)) 0 = _ from h2.deriv]
  simp only [starkProp, zero_smul, add_zero, norm_add_smul_sq]
  push_cast
  ring_nf
  rw [I_sq]
  ring

end Propagator

section AvronHerbst

/-- Free Schrödinger plane wave `e^{i(⟪k, x⟫ - t‖k‖²)}`, a solution of `i ∂ₜ v = -Δ v`. -/
def freeWave (k : E3) (t : ℝ) (x : E3) : ℂ := Complex.exp (↑(⟪k, x⟫ - t * ‖k‖ ^ 2) * I)

/-- Accelerated Stark plane wave: momentum `k - tE` and phase `⟪k - tE, x⟫ - φ(t, k - tE)`; it is
the position-space image of the Fourier-side propagator applied to a plane wave of momentum `k`. -/
def starkWave (E k : E3) (t : ℝ) (x : E3) : ℂ :=
  Complex.exp (↑(⟪k - t • E, x⟫ - starkPhase E t (k - t • E)) * I)

/-- Laplacian along the coordinate lines of `ℝ³`. -/
def coordLap (u : E3 → ℂ) (x : E3) : ℂ :=
  ∑ l : Fin 3, deriv (deriv fun s : ℝ => u (x + s • EuclideanSpace.single l 1)) 0

theorem starkPhase_sub_smul (E k : E3) (t : ℝ) :
    starkPhase E t (k - t • E) = t * ‖k‖ ^ 2 - t ^ 2 * ⟪k, E⟫ + t ^ 3 * ‖E‖ ^ 2 / 3 := by
  rw [sub_eq_add_neg, ← neg_smul]
  simp only [starkPhase, norm_add_smul_sq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  ring

theorem starkWave_eq (E k : E3) (t : ℝ) (x : E3) :
    starkWave E k t x = Complex.exp (((⟪k, x⟫ - t * ⟪E, x⟫ -
      (t * ‖k‖ ^ 2 - t ^ 2 * ⟪k, E⟫ + t ^ 3 * ‖E‖ ^ 2 / 3) : ℝ) : ℂ) * I) := by
  rw [starkWave, starkPhase_sub_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real]

/-- **Avron–Herbst formula** on plane waves: the Stark evolution is the free evolution, translated
by `t²E` and multiplied by the gauge factor `e^{-i(t⟪E, x⟫ + t³‖E‖²/3)}`. -/
theorem starkWave_eq_gauge (E k : E3) (t : ℝ) (x : E3) :
    starkWave E k t x = Complex.exp (-(((t * ⟪E, x⟫ + t ^ 3 * ‖E‖ ^ 2 / 3 : ℝ) : ℂ) * I)) *
      freeWave k t (x + t ^ 2 • E) := by
  rw [starkWave_eq, freeWave, ← Complex.exp_add, inner_add_right, inner_smul_right]
  congr 1; push_cast; ring

/-- Derivative of the phase `s ↦ e^{i(c + s b)}`. -/
theorem hasDerivAt_expPhase (c b s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (↑(c + s * b) * I))
      (↑b * I * Complex.exp (↑(c + s * b) * I)) s := by
  have h : HasDerivAt (fun s : ℝ => (↑(c + s * b) : ℂ) * I) (↑b * I) s := by
    have := (((hasDerivAt_id s).mul_const b).const_add c).ofReal_comp.mul_const I
    simpa using this
  convert h.cexp using 1; ring

theorem deriv2_expPhase (c b : ℝ) :
    deriv (deriv fun s : ℝ => Complex.exp (↑(c + s * b) * I)) 0 =
      -(↑b ^ 2) * Complex.exp (↑c * I) := by
  have hd : deriv (fun s : ℝ => Complex.exp (↑(c + s * b) * I)) =
      fun s => ↑b * I * Complex.exp (↑(c + s * b) * I) :=
    funext fun s => (hasDerivAt_expPhase c b s).deriv
  rw [hd, ((hasDerivAt_expPhase c b 0).const_mul (↑b * I)).deriv]
  simp only [zero_mul, add_zero]
  ring_nf; rw [I_sq]; ring

/-- Kinetic part: `-Δ` acts on the Stark plane wave as multiplication by `‖k - tE‖²`. -/
theorem coordLap_starkWave (E k : E3) (t : ℝ) (x : E3) :
    coordLap (starkWave E k t) x = -(↑(‖k - t • E‖ ^ 2)) * starkWave E k t x := by
  set q := k - t • E
  set c := starkPhase E t q
  have hl : ∀ l : Fin 3, (fun s : ℝ => starkWave E k t (x + s • EuclideanSpace.single l 1)) =
      fun s => Complex.exp (↑((⟪q, x⟫ - c) + s * q l) * I) := by
    intro l; funext s
    simp only [starkWave, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [q, c]; ring_nf
  simp only [coordLap, hl, deriv2_expPhase]
  rw [← Finset.sum_mul]
  simp only [starkWave]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_neg_distrib]
  push_cast
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [Real.norm_eq_abs, ← Complex.ofReal_pow (|_|), sq_abs]; push_cast; ring

/-- **The Stark plane wave solves the Stark Schrödinger equation**
`i ∂ₜ u = -Δ u + ⟪E, x⟫ u` pointwise. -/
theorem starkWave_schrodinger (E k : E3) (t : ℝ) (x : E3) :
    I * deriv (fun t => starkWave E k t x) t =
      -coordLap (starkWave E k t) x + ↑⟪E, x⟫ * starkWave E k t x := by
  have hΨ : HasDerivAt (fun t : ℝ => ⟪k, x⟫ - t * ⟪E, x⟫ -
      (t * ‖k‖ ^ 2 - t ^ 2 * ⟪k, E⟫ + t ^ 3 * ‖E‖ ^ 2 / 3))
      (-⟪E, x⟫ - ‖k - t • E‖ ^ 2) t := by
    have h := ((hasDerivAt_id t).mul_const ⟪E, x⟫).const_sub ⟪k, x⟫ |>.sub
      ((((hasDerivAt_id t).mul_const (‖k‖ ^ 2)).sub ((hasDerivAt_pow 2 t).mul_const ⟪k, E⟫)).add
        (((hasDerivAt_pow 3 t).mul_const (‖E‖ ^ 2)).div_const 3))
    refine h.congr_deriv ?_
    rw [sub_eq_add_neg k, ← neg_smul, norm_add_smul_sq]
    simp; ring
  have hd : HasDerivAt (fun t => starkWave E k t x)
      (↑(-⟪E, x⟫ - ‖k - t • E‖ ^ 2) * I * starkWave E k t x) t := by
    simp_rw [starkWave_eq]
    have := (hΨ.ofReal_comp.mul_const I).cexp
    exact this.congr_deriv (by ring)
  rw [hd.deriv, coordLap_starkWave]
  push_cast
  ring_nf; rw [I_sq]; ring

end AvronHerbst

section HighVelocity

/-- Classical Stark trajectory of `H₀ = ‖p‖² + ⟪E, x⟫` through `x` with momentum `v` at time `0`:
`x(t) = x + 2t v - t²E` (so `ẋ = 2p`, `ṗ = -E`). -/
def starkTraj (E x v : E3) (t : ℝ) : E3 := x + (2 * t) • v - t ^ 2 • E

theorem hasDerivAt_starkTraj (E x v : E3) (t : ℝ) :
    HasDerivAt (starkTraj E x v) ((2 : ℝ) • (v - t • E)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (2 * t) • v) ((2 : ℝ) • v) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).smul_const v
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 • E) ((2 * t) • E) t := by
    simpa using (hasDerivAt_pow 2 t).smul_const E
  refine ((h1.const_add x).sub h2).congr_deriv ?_
  rw [smul_sub, smul_smul]

/-- First-order (Dyson / eikonal) phase of `V` along the classical Stark trajectory. -/
def starkDyson (V : E3 → ℂ) (E x v : E3) : ℂ := ∫ t, V (starkTraj E x v t)

/-- X-ray transform of `V` along the line `x + ℝω`. -/
def xray (V : E3 → ℂ) (ω x : E3) : ℂ := ∫ s : ℝ, V (x + s • ω)

/-- Rescaling to arc length: `2r · D(rω) = ∫ V(x + sω - (s²/4r²)E) ds`. -/
theorem smul_starkDyson_eq (V : E3 → ℂ) (E x ω : E3) {r : ℝ} (hr : 0 < r) :
    (2 * r) • starkDyson V E x (r • ω) =
      ∫ s, V (x + s • ω - (s ^ 2 / (4 * r ^ 2)) • E) := by
  set g : ℝ → ℂ := fun s => V (x + s • ω - (s ^ 2 / (4 * r ^ 2)) • E)
  have h : starkDyson V E x (r • ω) = ∫ t, g (2 * r * t) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [starkTraj, g, smul_smul]
    congr 3
    · ring_nf
    · field_simp; norm_num
  rw [h, Measure.integral_comp_mul_left g (2 * r), smul_smul,
    abs_of_pos (inv_pos.2 (by positivity)), mul_inv_cancel₀ (by positivity), one_smul]

/-- Uniform window: when `E` is not parallel to `ω`, the parabola `x + sω - a s² E` (`a ≥ 0`) can
meet the ball of radius `R` only for `|s| ≤ K`, with `K` independent of `a`. -/
theorem exists_abs_le_of_norm_le {E ω : E3} (hω : ‖ω‖ = 1) (hE : E = 0 ∨ ∀ c : ℝ, E ≠ c • ω)
    (x : E3) (R : ℝ) : ∃ K, ∀ a : ℝ, 0 ≤ a → ∀ s : ℝ,
      ‖x + s • ω - (a * s ^ 2) • E‖ ≤ R → |s| ≤ K := by
  set P := E - ⟪E, ω⟫ • ω
  set β := ‖P‖
  refine ⟨R + ‖x‖ + (‖x‖ + R) / β * ‖E‖, fun a ha s hs => ?_⟩
  set y := x + s • ω - (a * s ^ 2) • E
  have hωω : ⟪ω, ω⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hω]; norm_num
  have hyω : ⟪y, ω⟫ = ⟪x, ω⟫ + s - a * s ^ 2 * ⟪E, ω⟫ := by
    simp only [y, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real, hωω]
    ring
  have hR : 0 ≤ R := le_trans (norm_nonneg _) hs
  have hkey : a * s ^ 2 * |⟪E, ω⟫| ≤ (‖x‖ + R) / β * ‖E‖ := by
    rcases hE with h0 | hne
    · simp [h0]
    have hP0 : P ≠ 0 := fun h => hne ⟪E, ω⟫ (sub_eq_zero.1 h)
    have hβ : 0 < β := norm_pos_iff.2 hP0
    have hωP : ⟪ω, P⟫ = 0 := by
      simp only [P, inner_sub_right, inner_smul_right, hωω, real_inner_comm ω E]; ring
    have hEP : ⟪E, P⟫ = β ^ 2 := by
      rw [show β ^ 2 = ⟪P, P⟫ by rw [real_inner_self_eq_norm_sq]]
      simp only [P, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hωω, real_inner_comm ω E]
      ring
    have hyP : ⟪y, P⟫ = ⟪x, P⟫ - a * s ^ 2 * β ^ 2 := by
      simp only [y, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real, hωP,
        hEP]
      ring
    have h1 : |⟪x, P⟫| ≤ ‖x‖ * β := abs_real_inner_le_norm x P
    have h2 : |⟪y, P⟫| ≤ R * β :=
      (abs_real_inner_le_norm y P).trans (mul_le_mul_of_nonneg_right hs hβ.le)
    have h3 : a * s ^ 2 * β ^ 2 ≤ (‖x‖ + R) * β := by
      rw [abs_le] at h1 h2; nlinarith
    have h4 : a * s ^ 2 ≤ (‖x‖ + R) / β := by
      rw [le_div_iff₀ hβ]; nlinarith
    have h5 : |⟪E, ω⟫| ≤ ‖E‖ := by
      simpa [hω] using abs_real_inner_le_norm E ω
    have h6 : 0 ≤ a * s ^ 2 := by positivity
    exact mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
  have hyb : |⟪y, ω⟫| ≤ R := by simpa [hω] using (abs_real_inner_le_norm y ω).trans (by simpa [hω])
  have hxb : |⟪x, ω⟫| ≤ ‖x‖ := by simpa [hω] using abs_real_inner_le_norm x ω
  have hs' : s = ⟪y, ω⟫ - ⟪x, ω⟫ + a * s ^ 2 * ⟪E, ω⟫ := by rw [hyω]; ring
  have h7 : |a * s ^ 2 * ⟪E, ω⟫| ≤ a * s ^ 2 * |⟪E, ω⟫| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a * s ^ 2)]
  rw [hs']
  calc |⟪y, ω⟫ - ⟪x, ω⟫ + a * s ^ 2 * ⟪E, ω⟫|
      ≤ |⟪y, ω⟫| + |⟪x, ω⟫| + |a * s ^ 2 * ⟪E, ω⟫| := by
        refine (abs_add_le _ _).trans ?_
        gcongr; exact abs_sub _ _
    _ ≤ R + ‖x‖ + (‖x‖ + R) / β * ‖E‖ := by linarith

/-- **High-velocity limit**: for a continuous compactly supported potential and a direction `ω` not
parallel to the field `E` (or `E = 0`), `2r · D(rω) → X V(ω, x)` as `r → ∞`: the high-velocity
Dyson phase along the Stark parabola recovers the X-ray transform of `V`. -/
theorem tendsto_starkDyson {V : E3 → ℂ} (hV : Continuous V) (hVc : HasCompactSupport V)
    {E ω : E3} (hω : ‖ω‖ = 1) (hE : E = 0 ∨ ∀ c : ℝ, E ≠ c • ω) (x : E3) :
    Tendsto (fun r : ℝ => (2 * r) • starkDyson V E x (r • ω)) atTop (𝓝 (xray V ω x)) := by
  obtain ⟨R, hR⟩ := hVc.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ y, V y ≠ 0 → ‖y‖ ≤ R := fun y hy => by
    simpa using hR (subset_tsupport V hy)
  obtain ⟨M, hM⟩ := hV.bounded_above_of_compact_support hVc
  obtain ⟨K, hK⟩ := exists_abs_le_of_norm_le hω hE x R
  set F : ℝ → ℝ → ℂ := fun r s => V (x + s • ω - (s ^ 2 / (4 * r ^ 2)) • E)
  have hF : ∀ᶠ r in atTop, (2 * r) • starkDyson V E x (r • ω) = ∫ s, F r s :=
    (eventually_gt_atTop 0).mono fun r hr => smul_starkDyson_eq V E x ω hr
  refine Tendsto.congr' (EventuallyEq.symm hF) ?_
  refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
    (Set.indicator (Set.Icc (-K) K)
    fun _ => M) (Eventually.of_forall fun r => ?_) ?_ ?_ ?_
  · exact (hV.comp (by fun_prop)).aestronglyMeasurable
  · refine (eventually_gt_atTop 0).mono fun r hr => Eventually.of_forall fun s => ?_
    by_cases h0 : F r s = 0
    · rw [h0, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => (norm_nonneg _).trans (hM 0)) _
    have hy := hsupp _ h0
    have ha : (0 : ℝ) ≤ 1 / (4 * r ^ 2) := by positivity
    have hs : |s| ≤ K := hK _ ha s (by
      convert hy using 3; field_simp)
    rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hs))]
    exact hM _
  · exact (integrableOn_const (by simp) ).integrable_indicator measurableSet_Icc
  · refine Eventually.of_forall fun s => ?_
    have h0 : Tendsto (fun r : ℝ => s ^ 2 / (4 * r ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    have h1 : Tendsto (fun r : ℝ => x + s • ω - (s ^ 2 / (4 * r ^ 2)) • E) atTop
        (𝓝 (x + s • ω)) := by
      simpa using tendsto_const_nhds.sub (h0.smul_const E)
    exact (hV.tendsto _).comp h1

end HighVelocity

section Slice

/-- A bounded, a.e.-strongly measurable function vanishing off a compact set is integrable. -/
theorem integrable_of_bounded_of_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {F : X → ℂ} (hF : AEStronglyMeasurable F μ)
    {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M) {K : Set X} (hK : IsCompact K) (h0 : ∀ p ∉ K, F p = 0) :
    Integrable F μ :=
  (Measure.integrableOn_of_bounded hK.measure_lt_top.ne hF (ae_of_all _ hM))
    |>.integrable_of_forall_notMem_eq_zero h0

theorem continuous_fourierChar_smul {X : Type*} [TopologicalSpace X] {a : X → ℝ} {g : X → ℂ}
    (ha : Continuous a) (hg : Continuous g) : Continuous fun p => 𝐞 (a p) • g p :=
  (continuous_fourierChar.comp ha).smul hg

/-- **Fourier slice theorem** for the X-ray transform: for `ξ ⊥ ω`, the Fourier transform of `V`
at `ξ` is the integral of `e^{-2πi⟪x, ξ⟫} X V(ω, x)` over the unit slab `0 ≤ ⟪x, ω⟫ ≤ 1`. -/
theorem fourier_eq_slab_xray {V : E3 → ℂ} (hV : Continuous V) (hVc : HasCompactSupport V)
    {ω ξ : E3} (hω : ‖ω‖ = 1) (hξ : ⟪ω, ξ⟫ = 0) :
    𝓕 V ξ = ∫ x, Set.indicator {x : E3 | ⟪x, ω⟫ ∈ Set.Icc (0 : ℝ) 1}
      (fun x => 𝐞 (-⟪x, ξ⟫) • xray V ω x) x := by
  obtain ⟨R, hR⟩ := hVc.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ y, V y ≠ 0 → ‖y‖ ≤ R := fun y hy => by
    simpa using hR (subset_tsupport V hy)
  obtain ⟨M, hM⟩ := hV.bounded_above_of_compact_support hVc
  set S := {x : E3 | ⟪x, ω⟫ ∈ Set.Icc (0 : ℝ) 1}
  set G : E3 → ℝ → ℂ := fun x s => S.indicator (fun x => 𝐞 (-⟪x, ξ⟫) • V (x + s • ω)) x
  set H : ℝ → E3 → ℂ := fun s y =>
    (Set.Icc (⟪y, ω⟫ - 1) ⟪y, ω⟫).indicator (fun _ => 𝐞 (-⟪y, ξ⟫) • V y) s
  have hS : IsClosed S := isClosed_Icc.preimage (continuous_id.inner continuous_const)
  -- integrability of `G` on `E3 × ℝ`
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
      have he : Function.uncurry G = {p : E3 × ℝ | ⟪p.1, ω⟫ ∈ Set.Icc (0 : ℝ) 1}.indicator
          (fun p => 𝐞 (-⟪p.1, ξ⟫) • V (p.1 + p.2 • ω)) := by
        funext p; simp only [Function.uncurry, G, Set.indicator, S, Set.mem_ofPred_eq]
      rw [he]
      refine (continuous_fourierChar_smul (by fun_prop) (hV.comp (by fun_prop)))
        |>.aestronglyMeasurable.indicator ?_
      exact (isClosed_Icc.preimage (continuous_fst.inner continuous_const)).measurableSet
    refine integrable_of_bounded_of_compact hm (M := M) (fun p => ?_)
      ((isCompact_closedBall 0 (2 * R + 1)).prod (isCompact_Icc (a := -(R + 1)) (b := R + 1)))
      fun p hp => ?_
    · simp only [Function.uncurry, G, Set.indicator]
      split_ifs
      · rw [Circle.norm_smul]; exact hM _
      · rw [norm_zero]; exact (norm_nonneg _).trans (hM 0)
    · by_contra hne
      simp only [Function.uncurry, G, Set.indicator] at hne
      split_ifs at hne with hpS
      · have hV0 : V (p.1 + p.2 • ω) ≠ 0 := fun h => hne (by rw [h, smul_zero])
        have hy := hsupp _ hV0
        have h1 : |⟪p.1 + p.2 • ω, ω⟫| ≤ R := by
          simpa [hω] using (abs_real_inner_le_norm (p.1 + p.2 • ω) ω).trans (by simpa [hω])
        have h2 : ⟪p.1 + p.2 • ω, ω⟫ = ⟪p.1, ω⟫ + p.2 := by
          simp [inner_add_left, inner_smul_left, hω]
        obtain ⟨hp0, hp1⟩ := hpS
        rw [h2, abs_le] at h1
        have hs : |p.2| ≤ R + 1 := abs_le.2 ⟨by linarith, by linarith⟩
        apply hp; refine ⟨?_, abs_le.1 hs⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖p.1‖ = ‖(p.1 + p.2 • ω) - p.2 • ω‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖p.1 + p.2 • ω‖ + ‖p.2 • ω‖ := norm_sub_le _ _
          _ ≤ R + (R + 1) := by
            rw [norm_smul, hω, mul_one, Real.norm_eq_abs]; exact add_le_add hy hs
          _ = 2 * R + 1 := by ring
      · exact hne rfl
  -- integrability of `H` on `ℝ × E3`
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) := by
      have he : Function.uncurry H = {p : ℝ × E3 | p.1 ∈ Set.Icc (⟪p.2, ω⟫ - 1) ⟪p.2, ω⟫}.indicator
          (fun p => 𝐞 (-⟪p.2, ξ⟫) • V p.2) := by
        funext p; simp only [Function.uncurry, H, Set.indicator, Set.mem_ofPred_eq]
      rw [he]
      refine (continuous_fourierChar_smul (by fun_prop) (hV.comp (by fun_prop)))
        |>.aestronglyMeasurable.indicator ?_
      refine IsClosed.measurableSet ?_
      exact (isClosed_le (by fun_prop) continuous_fst).inter (isClosed_le continuous_fst
        (by fun_prop))
    refine integrable_of_bounded_of_compact hm (M := M) (fun p => ?_)
      ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod (isCompact_closedBall (0 : E3) R))
      fun p hp => ?_
    · simp only [Function.uncurry, H, Set.indicator]
      split_ifs
      · rw [Circle.norm_smul]; exact hM _
      · rw [norm_zero]; exact (norm_nonneg _).trans (hM 0)
    · by_contra hne
      simp only [Function.uncurry, H, Set.indicator] at hne
      split_ifs at hne with hpS
      · have hV0 : V p.2 ≠ 0 := fun h => hne (by rw [h, smul_zero])
        have hy := hsupp _ hV0
        have h1 : |⟪p.2, ω⟫| ≤ R := by
          simpa [hω] using (abs_real_inner_le_norm p.2 ω).trans (by simpa [hω])
        obtain ⟨hp0, hp1⟩ := hpS
        rw [abs_le] at h1
        apply hp
        exact ⟨⟨by linarith, by linarith⟩, by simpa using hy⟩
      · exact hne rfl
  -- the computation
  have step1 : (fun x => S.indicator (fun x => 𝐞 (-⟪x, ξ⟫) • xray V ω x) x) =
      fun x => ∫ s, G x s := by
    funext x
    simp only [G, xray, Set.indicator]
    split_ifs
    · simp only [Circle.smul_def]; exact (integral_const_mul _ _).symm
    · simp
  have step3 : ∀ s, ∫ x, G x s = ∫ y, H s y := by
    intro s
    rw [← integral_add_right_eq_self (fun y => H s y) (s • ω)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : ⟪x + s • ω, ω⟫ = ⟪x, ω⟫ + s := by simp [inner_add_left, inner_smul_left, hω]
    have h2 : ⟪x + s • ω, ξ⟫ = ⟪x, ξ⟫ := by simp [inner_add_left, inner_smul_left, hξ]
    simp only [G, H, S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc, h1, h2]
    congr 1
    apply propext; constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  have step5 : ∀ y, ∫ s, H s y = 𝐞 (-⟪y, ξ⟫) • V y := by
    intro y
    simp only [H]
    rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc]
    simp
  rw [step1, integral_integral_swap hGi]
  simp_rw [step3]
  rw [integral_integral_swap hHi]
  simp_rw [step5]
  rfl

/-- Every `ξ` is orthogonal to some unit vector that is also orthogonal to `E` (dimension 3). -/
theorem exists_unit_perp (ξ E : E3) : ∃ ω : E3, ‖ω‖ = 1 ∧ ⟪ω, ξ⟫ = 0 ∧ ⟪ω, E⟫ = 0 := by
  set K := Submodule.span ℝ ((({ξ, E} : Finset E3)) : Set E3)
  have hK : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card _).trans (Finset.card_le_two)
  have hsum := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hξ : ξ ∈ K := Submodule.subset_span (by simp)
  have hE : E ∈ K := Submodule.subset_span (by simp)
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [inner_smul_left, real_inner_comm, Submodule.inner_right_of_mem_orthogonal hξ hw]; simp
  · rw [inner_smul_left, real_inner_comm, Submodule.inner_right_of_mem_orthogonal hE hw]; simp

theorem fourier_sub_eq {f g : E3 → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E3) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

/-- Fourier uniqueness for continuous integrable functions. -/
theorem eq_of_fourier_eq {f g : E3 → ℂ} (hfc : Continuous f) (hgc : Continuous g)
    (hf : Integrable f) (hg : Integrable g) (h : ∀ ξ, 𝓕 f ξ = 𝓕 g ξ) : f = g := by
  have hw0 : 𝓕 (f - g) = 0 := by
    funext ξ
    have := fourier_sub_eq hf hg ξ
    rw [h ξ, sub_self] at this
    exact this
  have hwi : Integrable (𝓕 (f - g)) := by rw [hw0]; exact integrable_zero E3 ℂ volume
  funext x
  have hx := (hf.sub hg).fourierInv_fourier_eq hwi (hfc.sub hgc).continuousAt (v := x)
  rw [hw0] at hx
  simp [Real.fourierInv_eq] at hx
  exact sub_eq_zero.1 hx.symm

/-- **X-ray uniqueness**: X-ray data along all unit directions orthogonal to `E` determine a
continuous compactly supported potential. -/
theorem eq_of_xray_eq {V W : E3 → ℂ} (hV : Continuous V) (hVc : HasCompactSupport V)
    (hW : Continuous W) (hWc : HasCompactSupport W) (E : E3)
    (h : ∀ ω : E3, ‖ω‖ = 1 → ⟪ω, E⟫ = 0 → xray V ω = xray W ω) : V = W := by
  refine eq_of_fourier_eq hV hW (hV.integrable_of_hasCompactSupport hVc)
    (hW.integrable_of_hasCompactSupport hWc) fun ξ => ?_
  obtain ⟨ω, hω, hωξ, hωE⟩ := exists_unit_perp ξ E
  rw [fourier_eq_slab_xray hV hVc hω hωξ, fourier_eq_slab_xray hW hWc hω hωξ, h ω hω hωE]

theorem not_parallel_of_inner_eq_zero {E ω : E3} (hω : ‖ω‖ = 1) (h : ⟪ω, E⟫ = 0) :
    E = 0 ∨ ∀ c : ℝ, E ≠ c • ω := by
  by_cases hE : E = 0
  · exact Or.inl hE
  refine Or.inr fun c hc => hE ?_
  have : c = 0 := by
    rw [hc, inner_smul_right, real_inner_self_eq_norm_sq, hω] at h; simpa using h
  rw [hc, this, zero_smul]

/-- **Uniqueness from high-velocity Stark data**: if the Dyson phases of two continuous compactly
supported potentials agree for all large velocities in every direction orthogonal to the field,
the potentials coincide. -/
theorem eq_of_starkDyson_eq {V W : E3 → ℂ} (hV : Continuous V) (hVc : HasCompactSupport V)
    (hW : Continuous W) (hWc : HasCompactSupport W) (E : E3)
    (h : ∀ ω : E3, ‖ω‖ = 1 → ⟪ω, E⟫ = 0 → ∀ x : E3,
      ∀ᶠ r : ℝ in atTop, starkDyson V E x (r • ω) = starkDyson W E x (r • ω)) : V = W := by
  refine eq_of_xray_eq hV hVc hW hWc E fun ω hω hωE => funext fun x => ?_
  have hE := not_parallel_of_inner_eq_zero hω hωE
  refine tendsto_nhds_unique (tendsto_starkDyson hV hVc hω hE x) ?_
  refine (tendsto_starkDyson hW hWc hω hE x).congr' ?_
  filter_upwards [h ω hω hωE x] with r hr
  rw [hr]

end Slice

/-- **Quantum Stark scattering by a linear potential in `ℝ³`** (honest core). For the field `E`
and continuous compactly supported potentials `V`, `W`:
1. the Fourier-side free Stark propagator is a one-parameter group,
2. it preserves the `L²` mass,
3. it solves the momentum-space Schrödinger equation of `-Δ + ⟪E, x⟫`,
4. the accelerated plane waves solve the position-space Stark equation,
5. they satisfy the Avron–Herbst gauge/translation formula,
6. in every direction `ω ⊥ E` the high-velocity Dyson phase tends to the X-ray transform of `V`,
7. the Fourier slice identity recovers `𝓕 V` from the X-ray transform, and
8. high-velocity Dyson data in the directions `ω ⊥ E` determine `V`. -/
theorem quantumStarkLinearPotentialScattering3D {V W : E3 → ℂ} (hV : Continuous V)
    (hVc : HasCompactSupport V) (hW : Continuous W) (hWc : HasCompactSupport W) (E : E3) :
    (∀ (s t : ℝ) (f : E3 → ℂ), starkProp E (s + t) f = starkProp E s (starkProp E t f)) ∧
    (∀ (t : ℝ) (f : E3 → ℂ), ∫ p, ‖starkProp E t f p‖ ^ 2 = ∫ p, ‖f p‖ ^ 2) ∧
    (∀ f : E3 → ℂ, Differentiable ℝ f → ∀ (t : ℝ) (p : E3),
      I * deriv (fun t => starkProp E t f p) t = ↑(‖p‖ ^ 2) * starkProp E t f p +
        I * deriv (fun s : ℝ => starkProp E t f (p + s • E)) 0) ∧
    (∀ (k : E3) (t : ℝ) (x : E3), I * deriv (fun t => starkWave E k t x) t =
      -coordLap (starkWave E k t) x + ↑⟪E, x⟫ * starkWave E k t x) ∧
    (∀ (k : E3) (t : ℝ) (x : E3), starkWave E k t x =
      Complex.exp (-(((t * ⟪E, x⟫ + t ^ 3 * ‖E‖ ^ 2 / 3 : ℝ) : ℂ) * I)) *
        freeWave k t (x + t ^ 2 • E)) ∧
    (∀ ω : E3, ‖ω‖ = 1 → ⟪ω, E⟫ = 0 → ∀ x : E3,
      Tendsto (fun r : ℝ => (2 * r) • starkDyson V E x (r • ω)) atTop (𝓝 (xray V ω x))) ∧
    (∀ ω ξ : E3, ‖ω‖ = 1 → ⟪ω, ξ⟫ = 0 →
      𝓕 V ξ = ∫ x, Set.indicator {x : E3 | ⟪x, ω⟫ ∈ Set.Icc (0 : ℝ) 1}
        (fun x => 𝐞 (-⟪x, ξ⟫) • xray V ω x) x) ∧
    ((∀ ω : E3, ‖ω‖ = 1 → ⟪ω, E⟫ = 0 → ∀ x : E3,
      ∀ᶠ r : ℝ in atTop, starkDyson V E x (r • ω) = starkDyson W E x (r • ω)) → V = W) :=
  ⟨starkProp_add E, integral_norm_sq_starkProp E, fun _ hf => starkProp_schrodinger E hf,
    starkWave_schrodinger E, starkWave_eq_gauge E,
    fun _ hω hωE x => tendsto_starkDyson hV hVc hω (not_parallel_of_inner_eq_zero hω hωE) x,
    fun _ _ hω hξ => fourier_eq_slab_xray hV hVc hω hξ, eq_of_starkDyson_eq hV hVc hW hWc E⟩

end MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D
