/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Rough-surface Bragg scattering tomography (first-order Rayleigh–Rice model)

A plane wave `exp(i(⟪α, x⟫ - β₀ z))`, `x ∈ V` (`V = ℝ²` for the physical `ℝ³ = ℝ² × ℝ`),
`β₀ = √(k² - ‖α‖²)`, hits the rough surface `z = h f(x)` with trigonometric profile
`f(x) = ∑_{g ∈ s} f̂(g) exp(i⟪g, x⟫)` (a periodic surface when `s` lies in a reciprocal lattice).
To first order in the height `h` (small-slope perturbation / Rayleigh–Rice) the scattered field is
a finite sum of Bragg orders `exp(i(⟪α + g, x⟫ + β(α + g) z))`.

**Fidelity.** The first-order model is a MODEL: we do not prove that it approximates the exact
scattered field of the curved boundary. What is proved is that, within the model, the Bragg-order
field is FORCED: it solves the Helmholtz equation and the first-order Taylor expansion of the
boundary condition at `z = 0`, and those amplitudes are the only ones that do.

## Main results

* `vertWave` (branch `Im β ≥ 0`): `vertWave_sq`, `vertWave_eq_zero_iff` (grazing iff
  `‖ξ‖ = k`), `vertWave_of_lt` / `vertWave_of_gt` (propagating / evanescent);
  `tendsto_mode_of_gt` (evanescent orders vanish as `z → ∞`), `norm_mode_of_le`.
* `linearIndependent_charHom`, `coeff_eq_of_sum_eq`, `profile_eq_iff`: the Fourier coefficients
  `f̂(g)` of a trigonometric surface are determined by the surface.
* `helmholtz_firstOrder`: every Bragg-order field solves `Δₓ u + ∂_z² u + k² u = 0`.
* Sound-soft: `dirichlet_bc_iff` (`A_g = 2 i β₀ h f̂(g)` iff the linearized boundary condition
  holds). Sound-hard: `neumann_bc_iff` (`i β(α + g) A_g = 2 h f̂(g) (β₀² - ⟪g, α⟫)`),
  `neumann_bc_braggN`, and the **Wood anomaly no-go** `neumann_wood_nogo`.
* Recovery and stability: `recoverD_braggD`, `norm_recoverD_sub` (exact Lipschitz constant
  `1 / (2 √(k² - ‖α‖²) |h|)`), `sum_norm_sq_recoverD_sub`; Neumann `recoverN_braggN` and its blind
  set `braggN_eq_zero_of_blind`.
* Observable set: `observableSet_eq_ball` (propagating orders over all non-grazing incidences see
  exactly `‖g‖ < 2k`), `eq_of_braggD_eq`, `eq_of_braggN_eq` (identifiability there),
  `tendsto_firstOrder_sub_of_eqOn` and `exists_invisible_surface` (nothing beyond `2k` reaches the
  far field).
* Periodic surfaces: `profile_add_period`, `firstOrder_add_period` (Floquet–Bloch),
  `finite_propagating_orders`, `woodSet` / `mem_woodSet_iff` (the Wood anomalies as a set).
* Capstone `roughSurfaceBraggScatteringTomography3D` for `V = EuclideanSpace ℝ (Fin 2)`.

## Not claimed

Convergence of the perturbation series or any error bound for the exact curved-boundary problem;
higher orders in `h`; non-trigonometric (e.g. random or `L²`) surfaces and continuous spectra;
the electromagnetic (vector) Rayleigh–Rice coefficients; the behaviour of the Neumann amplitude
near (not at) a Wood anomaly.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D

open Complex Filter Topology Metric Set
open scoped RealInnerProductSpace Real

variable {V : Type*} [NormedAddCommGroup V]

/-! ### Vertical wavenumbers: propagating, grazing (Wood) and evanescent orders -/

/-- The vertical wavenumber `β(ξ) = √(k² - ‖ξ‖²)` of a plane wave with horizontal wave vector
`ξ`, on the branch `Im β ≥ 0` (outgoing / decaying upward): real for `‖ξ‖ ≤ k`,
`i √(‖ξ‖² - k²)` for `‖ξ‖ > k`. -/
def vertWave (k : ℝ) (ξ : V) : ℂ :=
  if ‖ξ‖ ≤ k then ((√(k ^ 2 - ‖ξ‖ ^ 2) : ℝ) : ℂ) else I * ((√(‖ξ‖ ^ 2 - k ^ 2) : ℝ) : ℂ)

theorem vertWave_sq {k : ℝ} (hk : 0 ≤ k) (ξ : V) : vertWave k ξ ^ 2 = k ^ 2 - ‖ξ‖ ^ 2 := by
  unfold vertWave
  split_ifs with h
  · rw [← ofReal_pow, Real.sq_sqrt (by nlinarith [norm_nonneg ξ])]; push_cast; ring
  · push Not at h
    rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (by nlinarith [norm_nonneg ξ]), I_sq]
    push_cast; ring

theorem im_vertWave_nonneg (k : ℝ) (ξ : V) : 0 ≤ (vertWave k ξ).im := by
  unfold vertWave
  split_ifs
  · simp
  · simp [Real.sqrt_nonneg]

theorem vertWave_eq_zero_iff {k : ℝ} (hk : 0 ≤ k) (ξ : V) : vertWave k ξ = 0 ↔ ‖ξ‖ = k := by
  unfold vertWave
  split_ifs with h
  · rw [ofReal_eq_zero, Real.sqrt_eq_zero (by nlinarith [norm_nonneg ξ])]
    constructor
    · intro h0; nlinarith [norm_nonneg ξ]
    · intro h0; rw [h0]; ring
  · push Not at h
    simp only [mul_eq_zero, I_ne_zero, ofReal_eq_zero, false_or]
    rw [Real.sqrt_eq_zero (by nlinarith [norm_nonneg ξ])]
    constructor
    · intro h0; nlinarith [norm_nonneg ξ]
    · intro h0; linarith

theorem vertWave_of_lt {k : ℝ} {ξ : V} (h : ‖ξ‖ < k) :
    (vertWave k ξ).im = 0 ∧ 0 < (vertWave k ξ).re := by
  simp only [vertWave, h.le, ↓reduceIte, ofReal_im, ofReal_re, true_and]
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg ξ])

theorem vertWave_of_gt {k : ℝ} (hk : 0 ≤ k) {ξ : V} (h : k < ‖ξ‖) :
    (vertWave k ξ).re = 0 ∧ 0 < (vertWave k ξ).im := by
  simp only [vertWave, not_le.2 h, ↓reduceIte,
    mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, mul_im,
    one_mul, zero_add, true_and]
  exact Real.sqrt_pos.2 (by nlinarith)

/-! ### Plane-wave modes -/

variable [InnerProductSpace ℝ V]

/-- The horizontal character `x ↦ exp(i ⟪ξ, x⟫)`. -/
def charW (ξ x : V) : ℂ := cexp (I * (⟪ξ, x⟫ : ℂ))

/-- The plane-wave mode `exp(i(⟪ξ, x⟫ + β z))` in split coordinates `(x, z) ∈ V × ℝ`. -/
def mode (ξ : V) (β : ℂ) (x : V) (z : ℝ) : ℂ := charW ξ x * cexp (I * β * z)

theorem norm_charW (ξ x : V) : ‖charW ξ x‖ = 1 := by
  unfold charW; rw [norm_exp]; simp

theorem charW_add_left (ξ η x : V) : charW (ξ + η) x = charW ξ x * charW η x := by
  unfold charW; rw [← Complex.exp_add, inner_add_left]; push_cast; ring_nf

theorem charW_add_right (ξ x y : V) : charW ξ (x + y) = charW ξ x * charW ξ y := by
  unfold charW; rw [← Complex.exp_add, inner_add_right]; push_cast; ring_nf

theorem charW_ne_zero (ξ x : V) : charW ξ x ≠ 0 := Complex.exp_ne_zero _

theorem norm_mode (ξ : V) (β : ℂ) (x : V) (z : ℝ) :
    ‖mode ξ β x z‖ = Real.exp (-(β.im * z)) := by
  unfold mode; rw [norm_mul, norm_charW, one_mul, norm_exp]; simp


theorem tendsto_mode_of_gt {k : ℝ} (hk : 0 ≤ k) {ξ : V} (h : k < ‖ξ‖) (x : V) :
    Tendsto (fun z : ℝ => mode ξ (vertWave k ξ) x z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mode]
  have hb := (vertWave_of_gt hk h).2
  refine Real.tendsto_exp_atBot.comp ?_
  have h2 : Tendsto (fun z : ℝ => (vertWave k ξ).im * z) atTop atTop :=
    tendsto_id.const_mul_atTop hb
  exact tendsto_neg_atTop_atBot.comp h2

theorem norm_mode_of_le {k : ℝ} {ξ : V} (h : ‖ξ‖ ≤ k) (x : V) (z : ℝ) :
    ‖mode ξ (vertWave k ξ) x z‖ = 1 := by
  rw [norm_mode]
  simp [vertWave, h]

/-! ### Distinct horizontal characters are linearly independent -/

/-- `charW ξ` as a multiplicative character of `Multiplicative V`. -/
def charHom (ξ : V) : Multiplicative V →* ℂ where
  toFun x := charW ξ x.toAdd
  map_one' := by
    change charW ξ (0 : V) = 1
    simp [charW]
  map_mul' x y := by
    change charW ξ (x.toAdd + y.toAdd) = charW ξ x.toAdd * charW ξ y.toAdd
    exact charW_add_right ξ _ _

theorem charW_injective : Function.Injective (fun ξ : V => charW ξ) := by
  intro ξ η hξη
  simp only at hξη
  by_contra hne
  set d := ξ - η with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hn : 0 < ‖d‖ ^ 2 := by positivity
  set x : V := (π / ‖d‖ ^ 2) • d
  have h1 : charW d x = 1 := by
    have := congrFun hξη x
    rw [show ξ = d + η by simp [hd], charW_add_left] at this
    exact (mul_eq_right₀ (charW_ne_zero η x)).1 this
  have hin : ⟪d, x⟫ = π := by
    simp only [x, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  unfold charW at h1
  rw [hin, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : (π : ℂ) = n * (2 * π) := by
    refine mul_left_cancel₀ I_ne_zero ?_
    rw [hn]; ring
  have h3 : (π : ℝ) = n * (2 * π) := by exact_mod_cast h2
  have h4 : (1 : ℝ) = 2 * n := by nlinarith [Real.pi_pos]
  have h5 : (1 : ℤ) = 2 * n := by exact_mod_cast h4
  omega

theorem linearIndependent_charHom : LinearIndependent ℂ (fun ξ : V => ⇑(charHom ξ)) := by
  refine (linearIndependent_monoidHom (Multiplicative V) ℂ).comp charHom ?_
  intro ξ η h
  apply charW_injective
  funext x
  exact DFunLike.congr_fun h (Multiplicative.ofAdd x)

/-- Coefficient extraction: a finite trigonometric sum determines its coefficients. -/
theorem coeff_eq_of_sum_eq {s : Finset V} {a b : V → ℂ}
    (h : ∀ x, ∑ g ∈ s, a g * charW g x = ∑ g ∈ s, b g * charW g x) : ∀ g ∈ s, a g = b g := by
  have key := linearIndependent_iff'.1 (linearIndependent_charHom (V := V)) s (a - b)
  intro g hg
  have := key ?_ g hg
  · simpa [sub_eq_zero] using this
  funext x
  have hx := h x.toAdd
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  simp only [charHom, MonoidHom.coe_mk, OneHom.coe_mk, sub_mul, Finset.sum_sub_distrib]
  rw [hx, sub_self]

/-! ### Surface profiles and their Bragg spectrum -/

/-- A (complex) trigonometric surface profile `f(x) = ∑_{g ∈ s} c_g exp(i⟪g, x⟫)`; `s` is the
set of surface Bragg wave vectors and `c` the Fourier coefficients `f̂(g)`. A real profile has
`c (-g) = conj (c g)`; nothing below needs that. -/
def profile (s : Finset V) (c : V → ℂ) (x : V) : ℂ := ∑ g ∈ s, c g * charW g x

theorem profile_eq_iff {s : Finset V} {c c' : V → ℂ} :
    profile s c = profile s c' ↔ ∀ g ∈ s, c g = c' g := by
  constructor
  · intro h; exact coeff_eq_of_sum_eq fun x => congrFun h x
  · intro h; funext x; exact Finset.sum_congr rfl fun g hg => by rw [h g hg]
/-! ### Flat (zeroth-order) fields and the first-order Rayleigh–Rice field -/

theorem hasDerivAt_cexp_mul (b : ℂ) (z : ℝ) :
    HasDerivAt (fun z : ℝ => cexp (b * z)) (cexp (b * z) * b) z := by
  have := ((hasDerivAt_id z).ofReal_comp.const_mul b).cexp
  simpa using this

/-- Zeroth-order total field over the flat sound-soft (Dirichlet) plane `z = 0`: the downgoing
incident wave `exp(i(⟪α, x⟫ - β z))` plus its specular reflection with coefficient `-1`. -/
def flatD (α : V) (β : ℂ) (x : V) (z : ℝ) : ℂ :=
  charW α x * (cexp (-(I * β) * z) - cexp (I * β * z))

/-- Zeroth-order total field over the flat sound-hard (Neumann) plane: reflection coefficient
`+1`. -/
def flatN (α : V) (β : ℂ) (x : V) (z : ℝ) : ℂ :=
  charW α x * (cexp (-(I * β) * z) + cexp (I * β * z))

/-- The first-order scattered field built from the Bragg orders `α + g`, `g ∈ s`, with
amplitudes `A g`: `∑_g A_g exp(i(⟪α + g, x⟫ + β(α + g) z))`, every order on the outgoing branch
`Im β ≥ 0` (`vertWave`). -/
def firstOrder (k : ℝ) (α : V) (s : Finset V) (A : V → ℂ) (x : V) (z : ℝ) : ℂ :=
  ∑ g ∈ s, A g * mode (α + g) (vertWave k (α + g)) x z

theorem deriv_flatD (α : V) (β : ℂ) (x : V) :
    deriv (fun z => flatD α β x z) 0 = -(2 * I * β) * charW α x := by
  have h : HasDerivAt (fun z => flatD α β x z) (charW α x *
      (cexp (-(I * β) * ((0 : ℝ) : ℂ)) * -(I * β) - cexp (I * β * ((0 : ℝ) : ℂ)) * (I * β))) 0 :=
    ((hasDerivAt_cexp_mul (-(I * β)) 0).sub (hasDerivAt_cexp_mul (I * β) 0)).const_mul
      (charW α x)
  rw [h.deriv]; simp; ring

theorem deriv_deriv_flatN (α : V) (β : ℂ) (x : V) :
    deriv (deriv (fun z => flatN α β x z)) 0 = -(2 * β ^ 2) * charW α x := by
  have h1 : deriv (fun z => flatN α β x z) = fun z : ℝ => charW α x *
      (cexp (-(I * β) * (z : ℂ)) * (-(I * β)) + cexp (I * β * (z : ℂ)) * (I * β)) := by
    funext z
    exact HasDerivAt.deriv (f := fun z => flatN α β x z) (((hasDerivAt_cexp_mul (-(I * β)) z).add
      (hasDerivAt_cexp_mul (I * β) z)).const_mul (charW α x))
  rw [h1]
  have h2 : HasDerivAt (fun z : ℝ => charW α x *
      (cexp (-(I * β) * (z : ℂ)) * (-(I * β)) + cexp (I * β * (z : ℂ)) * (I * β)))
      (charW α x * (cexp (-(I * β) * ((0 : ℝ) : ℂ)) * -(I * β) * -(I * β) +
        cexp (I * β * ((0 : ℝ) : ℂ)) * (I * β) * (I * β))) 0 :=
    ((((hasDerivAt_cexp_mul (-(I * β)) 0).mul_const (-(I * β))).add
    ((hasDerivAt_cexp_mul (I * β) 0).mul_const (I * β))).const_mul (charW α x))
  rw [h2.deriv]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  ring_nf; rw [I_sq]; ring

theorem firstOrder_zero (k : ℝ) (α : V) (s : Finset V) (A : V → ℂ) (x : V) :
    firstOrder k α s A x 0 = charW α x * ∑ g ∈ s, A g * charW g x := by
  unfold firstOrder mode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [charW_add_left]; simp; ring

theorem deriv_firstOrder (k : ℝ) (α : V) (s : Finset V) (A : V → ℂ) (x : V) :
    deriv (fun z => firstOrder k α s A x z) 0 =
      charW α x * ∑ g ∈ s, (A g * (I * vertWave k (α + g))) * charW g x := by
  have h : HasDerivAt (fun z => firstOrder k α s A x z)
      (∑ g ∈ s, A g * (charW (α + g) x *
        (cexp (I * vertWave k (α + g) * (0 : ℝ)) * (I * vertWave k (α + g))))) 0 := by
    unfold firstOrder mode
    exact HasDerivAt.fun_sum fun g _ =>
      ((hasDerivAt_cexp_mul _ 0).const_mul (charW (α + g) x)).const_mul (A g)
  rw [h.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [charW_add_left]; simp; ring

theorem deriv_profile_dir (s : Finset V) (c : V → ℂ) (x α : V) :
    deriv (fun t : ℝ => profile s c (x + t • α)) 0 =
      ∑ g ∈ s, (c g * (I * ⟪g, α⟫)) * charW g x := by
  have hc : ∀ (g : V) (t : ℝ), charW g (x + t • α) = charW g x * cexp ((I * ⟪g, α⟫) * t) := by
    intro g t
    rw [charW_add_right]; unfold charW
    rw [inner_smul_right]; push_cast; ring_nf
  have h : HasDerivAt (fun t : ℝ => profile s c (x + t • α))
      (∑ g ∈ s, c g * (charW g x * (cexp ((I * ⟪g, α⟫) * (0 : ℝ)) * (I * ⟪g, α⟫)))) 0 := by
    unfold profile
    refine HasDerivAt.fun_sum fun g _ => ?_
    simp only [hc g]
    exact ((hasDerivAt_cexp_mul _ 0).const_mul (charW g x)).const_mul (c g)
  rw [h.deriv]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp; ring

/-- Bragg-order matching: a first-order field agrees with a (shifted) trigonometric datum at the
plane `z = 0` iff the coefficients agree order by order. -/
theorem shifted_coeff_iff (α : V) {s : Finset V} {a b : V → ℂ} :
    (∀ x, charW α x * ∑ g ∈ s, a g * charW g x = charW α x * ∑ g ∈ s, b g * charW g x) ↔
      ∀ g ∈ s, a g = b g := by
  constructor
  · intro h
    exact coeff_eq_of_sum_eq fun x => mul_left_cancel₀ (charW_ne_zero α x) (h x)
  · intro h x
    rw [Finset.sum_congr rfl fun g hg => by rw [h g hg]]

/-! ### Sound-soft (Dirichlet) surface: first-order Bragg amplitudes -/

/-- First-order (small-slope perturbation) Bragg amplitude of order `g` for the sound-soft surface
`z = h f(x)`: `A_g = 2 i β₀ h f̂(g)`, with `β₀ = β(α)` the incident vertical wavenumber. -/
def braggD (k : ℝ) (α : V) (h : ℂ) (c : V → ℂ) (g : V) : ℂ := 2 * I * vertWave k α * h * c g

/-- **Rayleigh–Rice, Dirichlet.** The linearized sound-soft boundary condition
`u₁(x, 0) = -h f(x) ∂_z u₀(x, 0)` (first-order Taylor expansion of `u(x, h f(x)) = 0`) holds for a
Bragg-order field iff its amplitudes are exactly `braggD`. -/
theorem dirichlet_bc_iff (k : ℝ) (α : V) (h : ℂ) (s : Finset V) (c A : V → ℂ) :
    (∀ x, firstOrder k α s A x 0 =
        -(h * profile s c x) * deriv (fun z => flatD α (vertWave k α) x z) 0) ↔
      ∀ g ∈ s, A g = braggD k α h c g := by
  rw [← shifted_coeff_iff α]
  refine forall_congr' fun x => ?_
  rw [firstOrder_zero, deriv_flatD]
  unfold profile braggD
  apply Iff.of_eq; congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/-! ### Sound-hard (Neumann) surface: first-order Bragg amplitudes and Wood anomalies -/

/-- First-order Bragg amplitude of order `g` for the sound-hard surface:
`A_g = -2 i h f̂(g) (β₀² - ⟪g, α⟫) / β(α + g)`. It is singular exactly on the Wood (grazing)
set `‖α + g‖ = k`; there the division returns `0` and `neumann_wood_nogo` applies instead. -/
def braggN (k : ℝ) (α : V) (h : ℂ) (c : V → ℂ) (g : V) : ℂ :=
  -(2 * I * h * c g * (vertWave k α ^ 2 - ⟪g, α⟫)) / vertWave k (α + g)

/-- **Rayleigh–Rice, Neumann.** The linearized sound-hard condition
`∂_z u₁ = -h f ∂_z² u₀ + h ∇f · ∇ₓu₀` at `z = 0` (first order in `h` of `∂_ν u = 0` on
`z = h f(x)`, with `∇ₓu₀(x, 0) = 2 i α exp(i⟪α, x⟫)`) holds for a Bragg-order field iff
`i β(α + g) A_g = 2 h f̂(g) (β₀² - ⟪g, α⟫)` for every order. -/
theorem neumann_bc_iff (k : ℝ) (α : V) (h : ℂ) (s : Finset V) (c A : V → ℂ) :
    (∀ x, deriv (fun z => firstOrder k α s A x z) 0 =
        -(h * profile s c x) * deriv (deriv (fun z => flatN α (vertWave k α) x z)) 0 +
          h * (2 * I * charW α x) * deriv (fun t : ℝ => profile s c (x + t • α)) 0) ↔
      ∀ g ∈ s, I * vertWave k (α + g) * A g = 2 * h * c g * (vertWave k α ^ 2 - ⟪g, α⟫) := by
  have e : (∀ g ∈ s, I * vertWave k (α + g) * A g = 2 * h * c g * (vertWave k α ^ 2 - ⟪g, α⟫))
      ↔ ∀ g ∈ s, A g * (I * vertWave k (α + g)) =
        2 * h * c g * (vertWave k α ^ 2 - ⟪g, α⟫) := by
    refine forall₂_congr fun g _ => ?_
    rw [mul_comm (A g)]
  rw [e, ← shifted_coeff_iff α]
  refine forall_congr' fun x => ?_
  rw [deriv_firstOrder, deriv_deriv_flatN, deriv_profile_dir]
  unfold profile
  apply Iff.of_eq; congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring_nf; rw [I_sq]; ring

/-- Away from Wood anomalies the Neumann first-order field with amplitudes `braggN` satisfies the
linearized sound-hard boundary condition. -/
theorem neumann_bc_braggN {k : ℝ} (hk : 0 ≤ k) (α : V) (h : ℂ) (s : Finset V) (c : V → ℂ)
    (hW : ∀ g ∈ s, ‖α + g‖ ≠ k) (x : V) :
    deriv (fun z => firstOrder k α s (braggN k α h c) x z) 0 =
      -(h * profile s c x) * deriv (deriv (fun z => flatN α (vertWave k α) x z)) 0 +
        h * (2 * I * charW α x) * deriv (fun t : ℝ => profile s c (x + t • α)) 0 := by
  refine (neumann_bc_iff k α h s c _).2 (fun g hg => ?_) x
  have hb : vertWave k (α + g) ≠ 0 := fun h0 => hW g hg ((vertWave_eq_zero_iff hk _).1 h0)
  unfold braggN
  field_simp
  ring_nf; rw [I_sq]; ring

/-- **Wood anomaly no-go (Neumann).** If some Bragg order `α + g` of the surface spectrum is
grazing (`‖α + g‖ = k`) while its first-order source `h f̂(g) (β₀² - ⟪g, α⟫)` is nonzero, then NO
choice of Bragg amplitudes satisfies the linearized sound-hard boundary condition: first-order
perturbation theory breaks down exactly on the Wood set. -/
theorem neumann_wood_nogo {k : ℝ} (hk : 0 ≤ k) (α : V) {h : ℂ} (hh : h ≠ 0) {s : Finset V}
    {c : V → ℂ} {g : V} (hg : g ∈ s) (hwood : ‖α + g‖ = k) (hc : c g ≠ 0)
    (hq : vertWave k α ^ 2 ≠ ⟪g, α⟫) (A : V → ℂ) :
    ¬ ∀ x, deriv (fun z => firstOrder k α s A x z) 0 =
        -(h * profile s c x) * deriv (deriv (fun z => flatN α (vertWave k α) x z)) 0 +
          h * (2 * I * charW α x) * deriv (fun t : ℝ => profile s c (x + t • α)) 0 := by
  intro hbc
  have := (neumann_bc_iff k α h s c A).1 hbc g hg
  rw [(vertWave_eq_zero_iff hk _).2 hwood, mul_zero, zero_mul] at this
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hh) hc) (sub_ne_zero.2 hq)) this.symm

/-! ### Recovery of `f̂` on the propagating set, with exact stability -/

omit [InnerProductSpace ℝ V] in
theorem vertWave_ne_zero_of_lt {k : ℝ} {ξ : V} (h : ‖ξ‖ < k) : vertWave k ξ ≠ 0 := fun h0 => by
  have := (vertWave_of_lt h).2; rw [h0, zero_re] at this; exact lt_irrefl _ this

omit [InnerProductSpace ℝ V] in
theorem norm_vertWave_of_le {k : ℝ} {ξ : V} (h : ‖ξ‖ ≤ k) :
    ‖vertWave k ξ‖ = √(k ^ 2 - ‖ξ‖ ^ 2) := by
  simp [vertWave, h, Real.sqrt_nonneg]

/-- Dirichlet inversion: `f̂(g) = A_g / (2 i β₀ h)`. -/
def recoverD (k : ℝ) (α : V) (h : ℂ) (A : V → ℂ) (g : V) : ℂ := A g / (2 * I * vertWave k α * h)

omit [InnerProductSpace ℝ V] in
theorem recoverD_braggD {k : ℝ} {α : V} (hα : ‖α‖ < k) {h : ℂ} (hh : h ≠ 0) (c : V → ℂ)
    (g : V) : recoverD k α h (braggD k α h c) g = c g := by
  have hb := vertWave_ne_zero_of_lt hα
  unfold recoverD braggD
  field_simp

omit [InnerProductSpace ℝ V] in
/-- **Exact Lipschitz stability (Dirichlet).** The inversion error in each Bragg coefficient is the
data error divided by `2 √(k² - ‖α‖²) |h|`; the constant degenerates only at grazing incidence. -/
theorem norm_recoverD_sub {k : ℝ} {α : V} (hα : ‖α‖ < k) (h : ℂ) (A A' : V → ℂ) (g : V) :
    ‖recoverD k α h A g - recoverD k α h A' g‖ =
      ‖A g - A' g‖ / (2 * √(k ^ 2 - ‖α‖ ^ 2) * ‖h‖) := by
  unfold recoverD
  rw [← sub_div, norm_div, norm_mul, norm_mul, norm_mul, norm_vertWave_of_le hα.le]
  simp

omit [InnerProductSpace ℝ V] in
/-- `ℓ²` form of the stability identity over any finite set of propagating orders. -/
theorem sum_norm_sq_recoverD_sub {k : ℝ} {α : V} (hα : ‖α‖ < k) (h : ℂ) (A A' : V → ℂ)
    (t : Finset V) :
    ∑ g ∈ t, ‖recoverD k α h A g - recoverD k α h A' g‖ ^ 2 =
      (∑ g ∈ t, ‖A g - A' g‖ ^ 2) / (4 * (k ^ 2 - ‖α‖ ^ 2) * ‖h‖ ^ 2) := by
  have hq : 0 ≤ k ^ 2 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  simp only [norm_recoverD_sub hα, div_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hq]; ring

/-! ### The observable set of surface wave vectors: the ball of radius `2k` -/

/-- Surface wave vectors `g` that appear in a propagating Bragg order `‖α + g‖ < k` for some
non-grazing incidence `‖α‖ < k`. -/
def observableSet (k : ℝ) : Set V := ⋃ α ∈ ball (0 : V) k, {g : V | ‖α + g‖ < k}

theorem observableSet_eq_ball (k : ℝ) : observableSet (V := V) k = ball (0 : V) (2 * k) := by
  ext g
  simp only [observableSet, mem_iUnion, mem_ofPred_eq, mem_ball, dist_zero_right, exists_prop]
  constructor
  · rintro ⟨α, hα, hg⟩
    have := norm_sub_le (α + g) α
    simp only [add_sub_cancel_left] at this
    linarith
  · intro hg
    refine ⟨-((1 / 2 : ℝ) • g), ?_, ?_⟩
    · rw [norm_neg, norm_smul]; norm_num; linarith
    · rw [show -((1 / 2 : ℝ) • g) + g = (1 / 2 : ℝ) • g by module, norm_smul]; norm_num; linarith

/-- The symmetric (Bragg back-scatter) incidence `α = -g/2` that sees `g` in a propagating order. -/
theorem symmetric_incidence {k : ℝ} {g : V} (hg : ‖g‖ < 2 * k) :
    ‖-((1 / 2 : ℝ) • g)‖ < k ∧ ‖-((1 / 2 : ℝ) • g) + g‖ < k := by
  refine ⟨?_, ?_⟩
  · rw [norm_neg, norm_smul]; norm_num; linarith
  · rw [show -((1 / 2 : ℝ) • g) + g = (1 / 2 : ℝ) • g by module, norm_smul]; norm_num; linarith

/-- **Identifiability on the ball.** If the propagating first-order Bragg data agree for every
non-grazing incidence, the surface spectra agree on every Bragg vector with `‖g‖ < 2k`. -/
theorem eq_of_braggD_eq {k : ℝ} {h : ℂ} (hh : h ≠ 0) {c c' : V → ℂ}
    (hdata : ∀ α : V, ‖α‖ < k → ∀ g : V, ‖α + g‖ < k → braggD k α h c g = braggD k α h c' g)
    {g : V} (hg : ‖g‖ < 2 * k) : c g = c' g := by
  obtain ⟨h1, h2⟩ := symmetric_incidence hg
  rw [← recoverD_braggD h1 hh c g, ← recoverD_braggD h1 hh c' g]
  unfold recoverD
  rw [hdata _ h1 g h2]

/-- **Non-identifiability off the ball.** Two surfaces whose spectra agree on `‖g‖ < 2k` produce
first-order Dirichlet fields whose difference vanishes as `z → ∞` at every point, for EVERY
non-grazing incidence: the coefficients with `‖g‖ ≥ 2k` only feed evanescent orders. -/
theorem tendsto_firstOrder_sub_of_eqOn {k : ℝ} (hk : 0 ≤ k) {α : V} (hα : ‖α‖ < k) (h : ℂ)
    (s : Finset V) {c c' : V → ℂ} (hcc : ∀ g ∈ s, ‖g‖ < 2 * k → c g = c' g) (x : V) :
    Tendsto (fun z : ℝ => firstOrder k α s (braggD k α h c) x z -
      firstOrder k α s (braggD k α h c') x z) atTop (𝓝 0) := by
  unfold firstOrder
  simp_rw [← Finset.sum_sub_distrib]
  rw [show (0 : ℂ) = ∑ g ∈ s, (0 : ℂ) by simp]
  refine tendsto_finsetSum s fun g hg => ?_
  by_cases hlt : ‖g‖ < 2 * k
  · simp [braggD, hcc g hg hlt]
  · have hev : k < ‖α + g‖ := by
      have := norm_sub_le (α + g) α
      simp only [add_sub_cancel_left] at this
      linarith
    simp_rw [← sub_mul]
    simpa using (tendsto_mode_of_gt hk hev x).const_mul (braggD k α h c g - braggD k α h c' g)

/-- A concrete pair of distinct surfaces (one Bragg vector with `‖g₀‖ ≥ 2k`) with identical
far-field first-order data for every non-grazing incidence. -/
theorem exists_invisible_surface {k : ℝ} (hk : 0 ≤ k) {g₀ : V} (hg₀ : 2 * k ≤ ‖g₀‖) :
    profile {g₀} (fun _ => 1) ≠ profile {g₀} (fun _ => 0) ∧
      ∀ α : V, ‖α‖ < k → ∀ (h : ℂ) (x : V),
        Tendsto (fun z : ℝ => firstOrder k α {g₀} (braggD k α h fun _ => 1) x z -
          firstOrder k α {g₀} (braggD k α h fun _ => 0) x z) atTop (𝓝 0) := by
  refine ⟨fun H => by simpa using profile_eq_iff.1 H g₀ (Finset.mem_singleton_self _), ?_⟩
  intro α hα h x
  refine tendsto_firstOrder_sub_of_eqOn hk hα h _ (fun g hg hlt => ?_) x
  rw [Finset.mem_singleton] at hg; subst hg; linarith

/-! ### Neumann inversion and its blind set -/

/-- Neumann inversion: `f̂(g) = i β(α + g) A_g / (2 h (β₀² - ⟪g, α⟫))`. -/
def recoverN (k : ℝ) (α : V) (h : ℂ) (A : V → ℂ) (g : V) : ℂ :=
  I * vertWave k (α + g) * A g / (2 * h * (vertWave k α ^ 2 - ⟪g, α⟫))

theorem recoverN_braggN {k : ℝ} (hk : 0 ≤ k) {α : V} {h : ℂ} (hh : h ≠ 0) (c : V → ℂ) {g : V}
    (hW : ‖α + g‖ ≠ k) (hq : vertWave k α ^ 2 ≠ ⟪g, α⟫) :
    recoverN k α h (braggN k α h c) g = c g := by
  have hb : vertWave k (α + g) ≠ 0 := fun h0 => hW ((vertWave_eq_zero_iff hk _).1 h0)
  have hq' : vertWave k α ^ 2 - ⟪g, α⟫ ≠ 0 := sub_ne_zero.2 hq
  unfold recoverN braggN
  field_simp
  ring_nf; rw [I_sq]; ring

/-- **Neumann blind set.** When `β₀² = ⟪g, α⟫` the first-order Neumann amplitude of order `g` is
`0` whatever `f̂(g)` is: that coefficient is invisible at this incidence. -/
theorem braggN_eq_zero_of_blind {k : ℝ} {α : V} (h : ℂ) (c : V → ℂ) {g : V}
    (hq : vertWave k α ^ 2 = ⟪g, α⟫) : braggN k α h c g = 0 := by
  simp [braggN, hq]

/-- For `‖g‖ < 2k` the symmetric incidence `α = -g/2` is neither Neumann-blind
(`β₀² - ⟪g, α⟫ = k² + ‖g‖²/4 > 0`) nor grazing for the order `g`. -/
theorem symmetric_incidence_neumann {k : ℝ} (hk : 0 < k) {g : V} (hg : ‖g‖ < 2 * k) :
    vertWave k (-((1 / 2 : ℝ) • g)) ^ 2 ≠ ⟪g, -((1 / 2 : ℝ) • g)⟫ ∧
      ‖-((1 / 2 : ℝ) • g) + g‖ ≠ k := by
  refine ⟨?_, (symmetric_incidence hg).2.ne⟩
  rw [vertWave_sq hk.le, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul]
  intro H
  have H' : (k ^ 2 - (‖(1 / 2 : ℝ)‖ * ‖g‖) ^ 2 : ℝ) = -((1 / 2 : ℝ) * ‖g‖ ^ 2) := by
    exact_mod_cast H
  norm_num at H'
  nlinarith [norm_nonneg g]

/-- **Identifiability on the ball (Neumann).** -/
theorem eq_of_braggN_eq {k : ℝ} (hk : 0 < k) {h : ℂ} (hh : h ≠ 0) {c c' : V → ℂ}
    (hdata : ∀ α : V, ‖α‖ < k → ∀ g : V, ‖α + g‖ < k → braggN k α h c g = braggN k α h c' g)
    {g : V} (hg : ‖g‖ < 2 * k) : c g = c' g := by
  obtain ⟨h1, h2⟩ := symmetric_incidence hg
  obtain ⟨hq, hW⟩ := symmetric_incidence_neumann hk hg
  rw [← recoverN_braggN hk.le hh c hW hq, ← recoverN_braggN hk.le hh c' hW hq]
  unfold recoverN
  rw [hdata _ h1 g h2]

/-! ### Periodic surfaces: Bragg orders, Floquet–Bloch quasi-periodicity, Wood anomalies -/

/-- If every surface Bragg vector `g ∈ s` is dual to the period `p` (`⟪g, p⟫ ∈ 2πℤ`), the profile
is `p`-periodic. -/
theorem profile_add_period {s : Finset V} (c : V → ℂ) {p : V}
    (hp : ∀ g ∈ s, ∃ n : ℤ, ⟪g, p⟫ = 2 * π * n) (x : V) : profile s c (x + p) = profile s c x := by
  unfold profile
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨n, hn⟩ := hp g hg
  rw [charW_add_right]
  have : charW g p = 1 := by
    unfold charW; rw [hn, Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
  rw [this, mul_one]

/-- **Floquet–Bloch.** The first-order field scattered by a `p`-periodic surface is
`α`-quasi-periodic: `u₁(x + p, z) = exp(i⟪α, p⟫) u₁(x, z)`. -/
theorem firstOrder_add_period (k : ℝ) (α : V) {s : Finset V} (A : V → ℂ) {p : V}
    (hp : ∀ g ∈ s, ∃ n : ℤ, ⟪g, p⟫ = 2 * π * n) (x : V) (z : ℝ) :
    firstOrder k α s A (x + p) z = charW α p * firstOrder k α s A x z := by
  unfold firstOrder mode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨n, hn⟩ := hp g hg
  have : charW g p = 1 := by
    unfold charW; rw [hn, Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
  rw [charW_add_right, charW_add_left α g p, this, mul_one]
  ring

omit [InnerProductSpace ℝ V] in
/-- For a discrete closed set `Λ` of reciprocal-lattice vectors (e.g. the dual lattice of a
periodic surface) only finitely many Bragg orders are propagating or grazing. -/
theorem finite_propagating_orders [ProperSpace V] {Λ : Set V} (hd : IsDiscrete Λ)
    (hc : IsClosed Λ) (k : ℝ) (α : V) : {g ∈ Λ | ‖α + g‖ ≤ k}.Finite := by
  refine (Metric.finite_isBounded_inter_isClosed hd isBounded_closedBall hc
    (K := closedBall (-α) k)).subset ?_
  · rintro g ⟨hg, hk⟩
    refine ⟨?_, hg⟩
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]; exact hk

/-- The **Wood-anomaly set** of a reciprocal lattice `Λ`: the (wavenumber, incidence) pairs at
which some Bragg order is exactly grazing. -/
def woodSet (Λ : Set V) : Set (ℝ × V) := {q | ∃ g ∈ Λ, ‖q.2 + g‖ = q.1}

omit [InnerProductSpace ℝ V] in
theorem mem_woodSet_iff {Λ : Set V} {k : ℝ} (hk : 0 ≤ k) (α : V) :
    (k, α) ∈ woodSet Λ ↔ ∃ g ∈ Λ, vertWave k (α + g) = 0 := by
  simp only [woodSet, mem_ofPred_eq]
  exact exists_congr fun g => and_congr_right fun _ => (vertWave_eq_zero_iff hk (α + g)).symm

/-! ### Every Bragg order solves the Helmholtz equation in `V × ℝ` -/

section Helmholtz

variable [FiniteDimensional ℝ V]

/-- The real-linear phase `x ↦ i ⟪ξ, x⟫`. -/
def phaseCLM (ξ : V) : V →L[ℝ] ℂ := I • (ofRealCLM.comp (innerSL ℝ ξ))

omit [FiniteDimensional ℝ V] in
theorem phaseCLM_apply (ξ x : V) : phaseCLM ξ x = I * ⟪ξ, x⟫ := by
  simp [phaseCLM]

omit [FiniteDimensional ℝ V] in
theorem hasFDerivAt_const_mul_charW (a : ℂ) (ξ x : V) :
    HasFDerivAt (fun y => a * charW ξ y) ((a * charW ξ x) • phaseCLM ξ) x := by
  have h : HasFDerivAt (fun y => cexp (phaseCLM ξ y)) (cexp (phaseCLM ξ x) • phaseCLM ξ) x :=
    (phaseCLM ξ).hasFDerivAt.cexp
  have e : (fun y => a * charW ξ y) = fun y => a * cexp (phaseCLM ξ y) := by
    funext y; rw [phaseCLM_apply]; rfl
  have e2 : charW ξ x = cexp (phaseCLM ξ x) := by rw [phaseCLM_apply]; rfl
  rw [e, e2, ← smul_smul]
  exact h.const_mul a

omit [FiniteDimensional ℝ V] in
theorem fderiv_fderiv_const_mul_charW_apply (a : ℂ) (ξ x v w : V) :
    fderiv ℝ (fderiv ℝ (fun y => a * charW ξ y)) x v w =
      a * charW ξ x * phaseCLM ξ v * phaseCLM ξ w := by
  have h1 : fderiv ℝ (fun y => a * charW ξ y) = fun y => (a * charW ξ y) • phaseCLM ξ := by
    funext y; exact (hasFDerivAt_const_mul_charW a ξ y).fderiv
  rw [h1]
  have h2 := (hasFDerivAt_const_mul_charW a ξ x).smul_const (phaseCLM ξ)
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

theorem laplacian_const_mul_charW (a : ℂ) (ξ x : V) :
    Laplacian.laplacian (fun y => a * charW ξ y) x = -((‖ξ‖ ^ 2 : ℝ) : ℂ) * (a * charW ξ x) := by
  set b := stdOrthonormalBasis ℝ V
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_fderiv_const_mul_charW_apply, phaseCLM_apply]
  have hs : ∑ i, (⟪ξ, b i⟫ : ℂ) * ⟪ξ, b i⟫ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    have := b.sum_inner_mul_inner ξ ξ
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b i) ξ]
  rw [← hs, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf; rw [I_sq]; ring

omit [FiniteDimensional ℝ V] in
theorem contDiff_const_mul_charW (a : ℂ) (ξ : V) : ContDiff ℝ 2 (fun y => a * charW ξ y) := by
  have : (fun y => a * charW ξ y) = fun y => a * cexp (phaseCLM ξ y) := by
    funext y; rw [phaseCLM_apply]; rfl
  rw [this]
  exact contDiff_const.mul (phaseCLM ξ).contDiff.cexp

/-- Laplacian of a finite trigonometric sum. -/
theorem laplacian_sum_charW (s : Finset V) (a : V → ℂ) (ξ : V → V) (x : V) :
    Laplacian.laplacian (fun y => ∑ g ∈ s, a g * charW (ξ g) y) x =
      ∑ g ∈ s, -((‖ξ g‖ ^ 2 : ℝ) : ℂ) * (a g * charW (ξ g) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert g s hg ih =>
    simp only [Finset.sum_insert hg]
    have hc : ContDiff ℝ 2 (fun y => ∑ g ∈ s, a g * charW (ξ g) y) :=
      ContDiff.sum fun i _ => contDiff_const_mul_charW (a i) (ξ i)
    have := ContDiffAt.laplacian_add (x := x)
      (contDiff_const_mul_charW (a g) (ξ g)).contDiffAt hc.contDiffAt
    rw [show (fun y => a g * charW (ξ g) y + ∑ g ∈ s, a g * charW (ξ g) y) =
      (fun y => a g * charW (ξ g) y) + fun y => ∑ g ∈ s, a g * charW (ξ g) y from rfl, this,
      laplacian_const_mul_charW, ih]

/-- **Helmholtz.** Each first-order field `u₁ = ∑ A_g exp(i(⟪α + g, x⟫ + β(α + g) z))` solves
`Δₓ u₁ + ∂_z² u₁ + k² u₁ = 0` in `V × ℝ` (`ℝ³` for `V = ℝ²`), since `β(ξ)² = k² - ‖ξ‖²`. -/
theorem helmholtz_firstOrder {k : ℝ} (hk : 0 ≤ k) (α : V) (s : Finset V) (A : V → ℂ) (x : V)
    (z : ℝ) :
    Laplacian.laplacian (fun y => firstOrder k α s A y z) x +
        deriv (deriv (fun w => firstOrder k α s A x w)) z + k ^ 2 * firstOrder k α s A x z = 0 := by
  have hx : (fun y => firstOrder k α s A y z) = fun y => ∑ g ∈ s,
      (A g * cexp (I * vertWave k (α + g) * z)) * charW (α + g) y := by
    funext y; unfold firstOrder mode
    exact Finset.sum_congr rfl fun g _ => by ring
  have hd1 : deriv (fun w => firstOrder k α s A x w) = fun w : ℝ => ∑ g ∈ s,
      A g * (charW (α + g) x * (cexp (I * vertWave k (α + g) * w) * (I * vertWave k (α + g)))) := by
    funext w
    unfold firstOrder mode
    exact (HasDerivAt.fun_sum fun g _ =>
      ((hasDerivAt_cexp_mul _ w).const_mul (charW (α + g) x)).const_mul (A g)).deriv
  have hd2 : HasDerivAt (fun w : ℝ => ∑ g ∈ s,
      A g * (charW (α + g) x * (cexp (I * vertWave k (α + g) * w) * (I * vertWave k (α + g)))))
      (∑ g ∈ s, A g * (charW (α + g) x * (cexp (I * vertWave k (α + g) * z) *
        (I * vertWave k (α + g)) * (I * vertWave k (α + g))))) z :=
    HasDerivAt.fun_sum fun g _ =>
      ((((hasDerivAt_cexp_mul _ z).mul_const (I * vertWave k (α + g))).const_mul
        (charW (α + g) x)).const_mul (A g))
  rw [hx, laplacian_sum_charW, hd1, hd2.deriv]
  unfold firstOrder mode
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun g _ => ?_
  have hβ := vertWave_sq hk (α + g)
  set E := A g * charW (α + g) x * cexp (I * vertWave k (α + g) * z)
  push_cast
  linear_combination (-E) * hβ + (E * vertWave k (α + g) ^ 2) * I_sq
end Helmholtz

/-! ### Capstone in `ℝ³ = ℝ² × ℝ` -/

/-- **Rough-surface Bragg scattering tomography (first-order Rayleigh–Rice model), `ℝ³`.**
For a trigonometric surface `z = h f(x)`, `f = ∑_{g ∈ s} f̂(g) exp(i⟪g, x⟫)`, `x ∈ ℝ²`, probed at
wavenumber `k > 0`:
1. the first-order Bragg-order field with the Dirichlet amplitudes solves the Helmholtz equation
   and the linearized sound-soft boundary condition, and these amplitudes are the only ones that do;
2. at every non-grazing incidence `f̂(g)` is recovered from the propagating amplitude by an exact
   formula with exact Lipschitz constant `1 / (2 √(k² - ‖α‖²) |h|)`;
3. the set of surface wave vectors seen in some propagating order is exactly `‖g‖ < 2k`, and the
   data determine `f̂` there (Dirichlet and Neumann);
4. spectra that agree on `‖g‖ < 2k` give the same far field (`z → ∞`) for every non-grazing
   incidence: nothing beyond `2k` is identifiable;
5. on the Wood set `‖α + g‖ = k` the sound-hard first-order problem has no Bragg-order solution. -/
theorem roughSurfaceBraggScatteringTomography3D {k : ℝ} (hk : 0 < k) {h : ℂ} (hh : h ≠ 0)
    (s : Finset (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2) → ℂ) :
    (∀ α x z, Laplacian.laplacian (fun y => firstOrder k α s (braggD k α h c) y z) x +
        deriv (deriv (fun w => firstOrder k α s (braggD k α h c) x w)) z +
          k ^ 2 * firstOrder k α s (braggD k α h c) x z = 0) ∧
    (∀ α (A : EuclideanSpace ℝ (Fin 2) → ℂ), (∀ x, firstOrder k α s A x 0 =
        -(h * profile s c x) * deriv (fun z => flatD α (vertWave k α) x z) 0) ↔
          ∀ g ∈ s, A g = braggD k α h c g) ∧
    (∀ α, ‖α‖ < k → ∀ g, recoverD k α h (braggD k α h c) g = c g ∧
      ∀ A A' : EuclideanSpace ℝ (Fin 2) → ℂ, ‖recoverD k α h A g - recoverD k α h A' g‖ =
        ‖A g - A' g‖ / (2 * √(k ^ 2 - ‖α‖ ^ 2) * ‖h‖)) ∧
    observableSet (V := EuclideanSpace ℝ (Fin 2)) k = ball 0 (2 * k) ∧
    (∀ c' : EuclideanSpace ℝ (Fin 2) → ℂ,
      (∀ α, ‖α‖ < k → ∀ g, ‖α + g‖ < k → braggD k α h c g = braggD k α h c' g) →
        ∀ g, ‖g‖ < 2 * k → c g = c' g) ∧
    (∀ c' : EuclideanSpace ℝ (Fin 2) → ℂ,
      (∀ α, ‖α‖ < k → ∀ g, ‖α + g‖ < k → braggN k α h c g = braggN k α h c' g) →
        ∀ g, ‖g‖ < 2 * k → c g = c' g) ∧
    (∀ c' : EuclideanSpace ℝ (Fin 2) → ℂ, (∀ g ∈ s, ‖g‖ < 2 * k → c g = c' g) →
      ∀ α, ‖α‖ < k → ∀ x, Tendsto (fun z : ℝ => firstOrder k α s (braggD k α h c) x z -
        firstOrder k α s (braggD k α h c') x z) atTop (𝓝 0)) ∧
    (∀ α, ∀ g ∈ s, ‖α + g‖ = k → c g ≠ 0 → vertWave k α ^ 2 ≠ ⟪g, α⟫ →
      ∀ A : EuclideanSpace ℝ (Fin 2) → ℂ, ¬ ∀ x, deriv (fun z => firstOrder k α s A x z) 0 =
        -(h * profile s c x) * deriv (deriv (fun z => flatN α (vertWave k α) x z)) 0 +
          h * (2 * I * charW α x) * deriv (fun t : ℝ => profile s c (x + t • α)) 0) :=
  ⟨fun α x z => helmholtz_firstOrder hk.le α s _ x z,
    fun α A => dirichlet_bc_iff k α h s c A,
    fun _ hα g => ⟨recoverD_braggD hα hh c g, fun A A' => norm_recoverD_sub hα h A A' g⟩,
    observableSet_eq_ball k,
    fun _ hd _ hg => eq_of_braggD_eq hh hd hg,
    fun _ hd _ hg => eq_of_braggN_eq hk hh hd hg,
    fun _ hcc _ hα x => tendsto_firstOrder_sub_of_eqOn hk.le hα h s hcc x,
    fun α _ hg hw hc hq A => neumann_wood_nogo hk.le α hh hg hw hc hq A⟩

end MathlibExt.Analysis.Scattering.RoughSurfaceBraggScatteringTomography3D
