/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Fractional Calderón problem: exterior DtN, nonlocal Alessandrini identity, Runge, recovery

The fractional Calderón problem (Ghosh–Salo–Uhlmann, *Anal. PDE* 13 (2020)) asks to recover a
potential `q ∈ L^∞(Ω)` from the exterior Dirichlet-to-Neumann map of `(-Δ)^s + q`, `0 < s < 1`,
on a bounded open `Ω ⊂ ℝ^d`. Unlike the local problem, no complex geometrical optics (CGO)
solutions are needed: Runge approximation (from unique continuation of `(-Δ)^s`) makes
solutions restricted to `Ω` dense in `L²(Ω)`, so every Fourier mode `q̂(ξ)` is a limit of
exterior measurements.

## Scope (honest)

Mathlib has no fractional Laplacian, no fractional Sobolev space `H^s(ℝ^d)`, and no unique
continuation for `(-Δ)^s`. This file therefore proves the problem at the level of an abstract
exterior value problem `NonlocalModel` (a real Hilbert space `H` for `H^s(ℝ^d)`, a continuous
symmetric form `B0` for the fractional energy, restriction `r : H → L²(Ω)`, the closed subspace
`V` for `H̃^s(Ω)` and the exterior data space `W`), with the potential term concrete:
`q ∈ L^∞(μ)` acting on `L²(μ)`, `μ = volume.restrict Ω` in the application.

* **Not formalized:** the construction of `H^s(ℝ^d)` and the identification of `B0` with the
  form of `(-Δ)^s`; the fractional unique continuation property, which enters as the named
  hypothesis `NonlocalModel.UCP` (GSU 2020, Thm 1.2); the quantitative cost of Runge
  approximants (Rüland–Salo); `B0`-coercivity on `V` (fractional Poincaré) is a hypothesis.
* **Proved:** everything downstream of those inputs, listed below, with standard axioms.
* The dimension restriction `d ≥ 3` of the brief is not needed: all results hold for every `d`.

## Main results

1. `fracSymbol`: the symbol `(2π‖ξ‖)^{2s}`; homogeneity, positivity, `≤ 1 + (2π‖ξ‖)²` for
   `0 ≤ s ≤ 1` (so `H¹ ⊂ H^s`), `≤ (2π)^{2s}(1+‖ξ‖²)^s`, and the local limit `s = 1`.
   `fracEnergy` is symmetric and nonnegative.
2. `mulOp`: `L^∞` potentials as self-adjoint bounded operators on `L²`, `‖mulOp q‖ ≤ ‖q‖`,
   and `q` is determined by `mulOp q 1` on a finite measure space.
3. Exterior problem: `NonlocalModel.sol` (Lax–Milgram), `sol_sub_mem`, `sol_weak`,
   `sol_unique`, `sol_congr` (depends only on the exterior datum), linearity;
   `isCoercive_formV` (coercive `B0` and `q ≥ 0`).
4. Exterior DtN `NonlocalModel.dtn`: symmetry, dependence on exterior data only, and
   `dtn_of_mem_W` (on exterior data the potential drops out: `⟨Λ_q f, g⟩ = B0(u_f, g)`).
5. `NonlocalModel.alessandrini`: `⟨(Λ_{q₁} - Λ_{q₂}) f, g⟩ = ∫_Ω (q₁ - q₂) u₁ u₂`.
6. `NonlocalModel.runge`: under `UCP`, `{r u_f : f ∈ W}` is dense in `L²(Ω)` (duality proof).
7. `NonlocalModel.uniqueness`: equal exterior DtN data on `W × W` force `q₁ = q₂`.
8. `tendsto_cosCoeff`, `tendsto_sinCoeff`, `fourierCoeff_eq`: Fourier-mode recovery without
   CGO: exterior data along Runge sequences converge to the cosine/sine coefficients of
   `q₁ - q₂`, which give `∫_Ω (q₁ - q₂) e^{-2πi⟪x,ξ⟫} dx`.
9. `stability`, `stability_eps`: explicit Lipschitz bound of any mode by the data discrepancy
   plus Runge approximation errors; for every `ε > 0` some exterior data pair controls the mode
   up to `ε`.
10. `toy_witness`: a nonvacuous instance (coupled two-component model) satisfying every
    hypothesis, in which the potentials `0` and `1` are separated by exterior data.
11. `fractional_calderon_capstone`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND

open MeasureTheory Filter Topology FourierTransform
open scoped ENNReal RealInnerProductSpace ComplexConjugate

section Symbol
variable {d : ℕ}

/-- Symbol `(2π‖ξ‖)^{2s}` of `(-Δ)^s` for the convention `𝓕 f ξ = ∫ e^{-2πi⟪x,ξ⟫} f x dx`. -/
noncomputable def fracSymbol (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * ‖ξ‖) ^ (2 * s)

lemma fracSymbol_nonneg (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ fracSymbol s ξ :=
  Real.rpow_nonneg (by positivity) _

lemma fracSymbol_zero {s : ℝ} (hs : 0 < s) : fracSymbol s (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [fracSymbol, Real.zero_rpow (by positivity : (2 * s) ≠ 0)]

lemma fracSymbol_pos (s : ℝ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    0 < fracSymbol s ξ :=
  Real.rpow_pos_of_pos (by have := norm_pos_iff.mpr hξ; positivity) _

lemma fracSymbol_smul (s t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fracSymbol s (t • ξ) = |t| ^ (2 * s) * fracSymbol s ξ := by
  unfold fracSymbol
  rw [norm_smul, Real.norm_eq_abs,
    show 2 * Real.pi * (|t| * ‖ξ‖) = |t| * (2 * Real.pi * ‖ξ‖) by ring,
    Real.mul_rpow (abs_nonneg _) (by positivity)]

lemma fracSymbol_one (ξ : EuclideanSpace ℝ (Fin d)) :
    fracSymbol 1 ξ = (2 * Real.pi * ‖ξ‖) ^ 2 := by
  simp [fracSymbol, mul_one]

lemma fracSymbol_le_one_add_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin d)) : fracSymbol s ξ ≤ 1 + (2 * Real.pi * ‖ξ‖) ^ 2 := by
  unfold fracSymbol
  set t := 2 * Real.pi * ‖ξ‖ with ht
  have t0 : 0 ≤ t := by positivity
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_one t0 h (by linarith : 0 ≤ 2 * s)
    nlinarith [sq_nonneg t]
  · have h2 : t ^ (2 * s) ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    rw [Real.rpow_two] at h2
    linarith

lemma fracSymbol_le_weight {s : ℝ} (hs0 : 0 ≤ s) (ξ : EuclideanSpace ℝ (Fin d)) :
    fracSymbol s ξ ≤ (2 * Real.pi) ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by
  unfold fracSymbol
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.rpow_mul (norm_nonneg _),
    Real.rpow_two]
  gcongr
  linarith [sq_nonneg ‖ξ‖]

/-- Fourier-side fractional energy `∫ (2π‖ξ‖)^{2s} Re(𝓕f · conj 𝓕g)` of real functions. -/
noncomputable def fracEnergy (s : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ξ, fracSymbol s ξ *
    (𝓕 (fun x => (f x : ℂ)) ξ * conj (𝓕 (fun x => (g x : ℂ)) ξ)).re

lemma fracEnergy_symm (s : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    fracEnergy s f g = fracEnergy s g f := by
  unfold fracEnergy
  congr 1; ext ξ; congr 1
  rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]

lemma fracEnergy_self_nonneg (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ fracEnergy s f f := by
  unfold fracEnergy
  refine integral_nonneg fun ξ => mul_nonneg (fracSymbol_nonneg s ξ) ?_
  rw [Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end Symbol

section Potential
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Multiplication by an `L^∞(μ)` potential, as a bounded operator on `L²(μ)`. -/
noncomputable def mulOp (q : Lp ℝ ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun φ => q • φ
      map_add' := fun φ ψ => Lp.add_smul q φ ψ
      map_smul' := fun c φ => (Lp.smul_comm c q φ).symm }
    ‖q‖ (fun φ => Lp.norm_smul_le q φ)

variable {μ}

lemma mulOp_apply (q : Lp ℝ ∞ μ) (φ : Lp ℝ 2 μ) : mulOp μ q φ = q • φ := rfl

lemma mulOp_ae (q : Lp ℝ ∞ μ) (φ : Lp ℝ 2 μ) : mulOp μ q φ =ᵐ[μ] fun x => q x * φ x :=
  Lp.coeFn_lpSMul q φ

lemma norm_mulOp_le (q : Lp ℝ ∞ μ) : ‖mulOp μ q‖ ≤ ‖q‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

lemma mulOp_sub (q₁ q₂ : Lp ℝ ∞ μ) : mulOp μ (q₁ - q₂) = mulOp μ q₁ - mulOp μ q₂ := by
  ext1 φ
  change (q₁ - q₂) • φ = q₁ • φ - q₂ • φ
  rw [sub_eq_add_neg, Lp.smul_add, Lp.neg_smul, ← sub_eq_add_neg]

lemma inner_mulOp_comm (q : Lp ℝ ∞ μ) (φ ψ : Lp ℝ 2 μ) :
    ⟪mulOp μ q φ, ψ⟫ = ⟪φ, mulOp μ q ψ⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae q φ, mulOp_ae q ψ] with x h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]
  ring

lemma inner_mulOp_self_nonneg {q : Lp ℝ ∞ μ} (hq : 0 ≤ᵐ[μ] q) (φ : Lp ℝ 2 μ) :
    0 ≤ ⟪mulOp μ q φ, φ⟫ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mulOp_ae q φ, hq] with x h1 h2
  simp only [h1, Pi.zero_apply, RCLike.inner_apply, conj_trivial] at h2 ⊢
  nlinarith [mul_nonneg h2 (mul_self_nonneg (φ x))]

lemma eq_zero_of_mulOp_const [IsFiniteMeasure μ] {q : Lp ℝ ∞ μ}
    (h : mulOp μ q (Lp.const 2 μ (1 : ℝ)) = 0) : q = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have h0 := Lp.coeFn_zero ℝ 2 μ
  rw [← h] at h0
  filter_upwards [mulOp_ae q (Lp.const 2 μ (1 : ℝ)), Lp.coeFn_const 2 μ (1 : ℝ), h0]
    with x h1 h2 h3
  rw [h1, h2] at h3
  simpa using h3

end Potential

section Exterior
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Abstract exterior value problem for `(-Δ)^s + q` on `Ω`. `H` stands for `H^s(ℝ^d)`, `B0` for
the fractional energy form, `r` for restriction to `Ω`, `V` for `H̃^s(Ω)` (the functions supported
in `Ω`), and `W` for exterior test data supported in an open `W ⊂ Ω_e`. -/
structure NonlocalModel (μ : Measure X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  B0 : H →L[ℝ] H →L[ℝ] ℝ
  B0_symm : ∀ u v, B0 u v = B0 v u
  r : H →L[ℝ] Lp ℝ 2 μ
  V : Submodule ℝ H
  V_closed : IsClosed (V : Set H)
  W : Submodule ℝ H
  r_W : ∀ f ∈ W, r f = 0
  r_V_dense : (V.map (r : H →ₗ[ℝ] Lp ℝ 2 μ)).topologicalClosure = ⊤

/-- The real inner product of a real inner product space as a continuous bilinear map. -/
noncomputable def realInnerL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (innerₗ E) 1 fun x y => by
    simpa using abs_real_inner_le_norm x y

@[simp] lemma realInnerL_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : realInnerL E x y = ⟪x, y⟫ := rfl

namespace NonlocalModel
variable (M : NonlocalModel μ H)

/-- The full form `B_q(u,v) = B0(u,v) + ∫_Ω q (r u) (r v)`. -/
noncomputable def form (q : Lp ℝ ∞ μ) : H →L[ℝ] H →L[ℝ] ℝ :=
  M.B0 + (realInnerL (Lp ℝ 2 μ)).bilinearComp (mulOp μ q ∘L M.r) M.r

omit [CompleteSpace H] in
lemma form_apply (q : Lp ℝ ∞ μ) (u v : H) :
    M.form q u v = M.B0 u v + ⟪mulOp μ q (M.r u), M.r v⟫ := rfl

omit [CompleteSpace H] in
lemma form_symm (q : Lp ℝ ∞ μ) (u v : H) : M.form q u v = M.form q v u := by
  rw [form_apply, form_apply, M.B0_symm, inner_mulOp_comm, real_inner_comm]

instance : CompleteSpace M.V := M.V_closed.completeSpace_coe

/-- The form `B_q` restricted to `V × V` (interior Dirichlet form). -/
noncomputable def formV (q : Lp ℝ ∞ μ) : M.V →L[ℝ] M.V →L[ℝ] ℝ :=
  (M.form q).bilinearComp M.V.subtypeL M.V.subtypeL

omit [CompleteSpace H] in
lemma formV_apply (q : Lp ℝ ∞ μ) (v w : M.V) : M.formV q v w = M.form q v w := rfl

/-- The form `B0` restricted to `V × V`. -/
noncomputable def formV0 : M.V →L[ℝ] M.V →L[ℝ] ℝ :=
  M.B0.bilinearComp M.V.subtypeL M.V.subtypeL

omit [CompleteSpace H] in
lemma isCoercive_formV {q : Lp ℝ ∞ μ} (h0 : IsCoercive M.formV0) (hq : 0 ≤ᵐ[μ] q) :
    IsCoercive (M.formV q) := by
  obtain ⟨C, C0, hC⟩ := h0
  refine ⟨C, C0, fun u => (hC u).trans ?_⟩
  rw [formV_apply, form_apply]
  have := inner_mulOp_self_nonneg hq (M.r u)
  simp only [formV0, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply]
  linarith

variable {M}
variable {q : Lp ℝ ∞ μ}

lemma exists_solve (hc : IsCoercive (M.formV q)) (ℓ : StrongDual ℝ M.V) :
    ∃ w : M.V, ∀ v : M.V, M.formV q w v = ℓ v := by
  refine ⟨hc.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ M.V).symm ℓ),
    fun v => ?_⟩
  rw [← IsCoercive.continuousLinearEquivOfBilin_apply hc,
    ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]

omit [CompleteSpace H] in
lemma eq_zero_of_formV (hc : IsCoercive (M.formV q)) {w : M.V}
    (h : ∀ v : M.V, M.formV q w v = 0) : w = 0 := by
  obtain ⟨C, C0, hC⟩ := hc
  have h1 := hC w
  rw [h w] at h1
  by_contra hw
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have : 0 < C * ‖w‖ * ‖w‖ := by positivity
  linarith

/-- Lax–Milgram corrector `w ∈ V` with `B_q(f + w, v) = 0` for all `v ∈ V`. -/
noncomputable def corrector (hc : IsCoercive (M.formV q)) (f : H) : M.V :=
  Classical.choose (exists_solve hc (-((M.form q f).comp M.V.subtypeL)))

lemma corrector_spec (hc : IsCoercive (M.formV q)) (f : H) (v : M.V) :
    M.formV q (corrector hc f) v = -M.form q f v :=
  Classical.choose_spec (exists_solve hc (-((M.form q f).comp M.V.subtypeL))) v

/-- The solution `u_f = f + w` of the exterior value problem with exterior datum `f`. -/
noncomputable def sol (hc : IsCoercive (M.formV q)) (f : H) : H := f + corrector hc f

lemma sol_sub_mem (hc : IsCoercive (M.formV q)) (f : H) : sol hc f - f ∈ M.V := by
  simp [sol]

lemma sol_weak (hc : IsCoercive (M.formV q)) (f : H) {v : H} (hv : v ∈ M.V) :
    M.form q (sol hc f) v = 0 := by
  have := corrector_spec hc f ⟨v, hv⟩
  rw [formV_apply] at this
  simp only [sol, map_add, add_apply, this]
  ring

lemma sol_unique (hc : IsCoercive (M.formV q)) {f u : H} (hu : u - f ∈ M.V)
    (hw : ∀ v ∈ M.V, M.form q u v = 0) : u = sol hc f := by
  have hmem : u - sol hc f ∈ M.V := by
    have := M.V.sub_mem hu (sol_sub_mem hc f)
    simpa using this
  have h0 := eq_zero_of_formV hc (w := ⟨_, hmem⟩) (fun v => by
    rw [formV_apply]
    simp [map_sub, hw v v.2, sol_weak hc f v.2])
  have := congrArg Subtype.val h0
  simpa [sub_eq_zero] using this

lemma sol_congr (hc : IsCoercive (M.formV q)) {f f' : H} (h : f - f' ∈ M.V) :
    sol hc f = sol hc f' := by
  refine sol_unique hc ?_ (fun v hv => sol_weak hc f hv)
  have := M.V.add_mem (sol_sub_mem hc f) h
  simpa using this

lemma sol_add (hc : IsCoercive (M.formV q)) (f g : H) :
    sol hc (f + g) = sol hc f + sol hc g := by
  refine (sol_unique hc ?_ (fun v hv => ?_)).symm
  · have := M.V.add_mem (sol_sub_mem hc f) (sol_sub_mem hc g)
    convert this using 1; abel
  · simp [sol_weak hc f hv, sol_weak hc g hv]

lemma sol_smul (hc : IsCoercive (M.formV q)) (c : ℝ) (f : H) :
    sol hc (c • f) = c • sol hc f := by
  refine (sol_unique hc ?_ (fun v hv => ?_)).symm
  · have := M.V.smul_mem c (sol_sub_mem hc f)
    simpa [smul_sub] using this
  · simp [sol_weak hc f hv]

/-- The solution map `f ↦ u_f` as a linear map. -/
noncomputable def solL (hc : IsCoercive (M.formV q)) : H →ₗ[ℝ] H where
  toFun := sol hc
  map_add' := sol_add hc
  map_smul' := sol_smul hc

/-- Weak exterior Dirichlet-to-Neumann pairing `⟨Λ_q f, g⟩ = B_q(u_f, g)`. -/
noncomputable def dtn (hc : IsCoercive (M.formV q)) (f g : H) : ℝ := M.form q (sol hc f) g

lemma dtn_eq_form_sol (hc : IsCoercive (M.formV q)) (f g : H) :
    dtn hc f g = M.form q (sol hc f) (sol hc g) := by
  have := sol_weak hc f (sol_sub_mem hc g)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

lemma dtn_symm (hc : IsCoercive (M.formV q)) (f g : H) : dtn hc f g = dtn hc g f := by
  rw [dtn_eq_form_sol, dtn_eq_form_sol, form_symm]

lemma dtn_congr_left (hc : IsCoercive (M.formV q)) {f f' : H} (h : f - f' ∈ M.V) (g : H) :
    dtn hc f g = dtn hc f' g := by
  simp only [dtn, sol_congr hc h]

lemma dtn_congr_right (hc : IsCoercive (M.formV q)) (f : H) {g g' : H} (h : g - g' ∈ M.V) :
    dtn hc f g = dtn hc f g' := by
  rw [dtn_symm, dtn_congr_left hc h, dtn_symm]

lemma dtn_of_mem_W (hc : IsCoercive (M.formV q)) (f : H) {g : H} (hg : g ∈ M.W) :
    dtn hc f g = M.B0 (sol hc f) g := by
  simp [dtn, form_apply, M.r_W g hg]

theorem alessandrini {q₁ q₂ : Lp ℝ ∞ μ} (hc₁ : IsCoercive (M.formV q₁))
    (hc₂ : IsCoercive (M.formV q₂)) (f g : H) :
    dtn hc₁ f g - dtn hc₂ f g =
      ⟪mulOp μ (q₁ - q₂) (M.r (sol hc₁ f)), M.r (sol hc₂ g)⟫ := by
  have e1 : dtn hc₁ f g = M.form q₁ (sol hc₁ f) (sol hc₂ g) := by
    have := sol_weak hc₁ f (sol_sub_mem hc₂ g)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have e2 : dtn hc₂ f g = M.form q₂ (sol hc₁ f) (sol hc₂ g) := by
    rw [dtn_symm, form_symm]
    have := sol_weak hc₂ g (sol_sub_mem hc₁ f)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  rw [e1, e2, form_apply, form_apply, mulOp_sub, sub_apply, inner_sub_left]
  ring

/-- Fractional unique continuation hypothesis (Ghosh–Salo–Uhlmann 2020, Thm 1.2, in weak form). -/
def UCP : Prop := ∀ w ∈ M.V, (∀ f ∈ M.W, M.B0 w f = 0) → w = 0

/-- Restrictions to `Ω` of solutions with exterior data in `W`. -/
noncomputable def rungeSpace (hc : IsCoercive (M.formV q)) : Submodule ℝ (Lp ℝ 2 μ) :=
  M.W.map ((M.r : H →ₗ[ℝ] Lp ℝ 2 μ) ∘ₗ solL hc)

lemma mem_rungeSpace (hc : IsCoercive (M.formV q)) {f : H} (hf : f ∈ M.W) :
    M.r (sol hc f) ∈ rungeSpace hc :=
  ⟨f, hf, rfl⟩

theorem runge (hc : IsCoercive (M.formV q)) (hU : M.UCP) :
    (rungeSpace hc).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_orthogonal] at hφ
  obtain ⟨w, hw⟩ := exists_solve hc ((realInnerL (Lp ℝ 2 μ) φ).comp (M.r.comp M.V.subtypeL))
  have key : ∀ f ∈ M.W, M.B0 w f = 0 := by
    intro f hf
    have h1 := hφ _ (mem_rungeSpace hc hf)
    have h2 := hw ⟨sol hc f - f, sol_sub_mem hc f⟩
    have h3 := sol_weak hc f w.2
    rw [formV_apply] at h2
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, realInnerL_apply,
      map_sub, M.r_W f hf, sub_zero] at h2
    rw [real_inner_comm, h1, form_symm, h3, zero_sub, neg_eq_zero, form_apply,
      M.r_W f hf, inner_zero_right, add_zero] at h2
    exact h2
  have w0 : w = 0 := Subtype.ext (hU w w.2 key)
  have hperp := Submodule.topologicalClosure_eq_top_iff.mp M.r_V_dense
  rw [Submodule.eq_bot_iff] at hperp
  refine hperp φ ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, hv, rfl⟩
  have := hw ⟨v, hv⟩
  rw [w0, map_zero, zero_apply] at this
  simpa [real_inner_comm] using this.symm

/-- A continuous operator whose form vanishes on two dense subspaces is zero. -/
lemma eq_zero_of_inner_dense {S T : Submodule ℝ (Lp ℝ 2 μ)} (hS : S.topologicalClosure = ⊤)
    (hT : T.topologicalClosure = ⊤) (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (h : ∀ a ∈ S, ∀ b ∈ T, ⟪A a, b⟫ = 0) : A = 0 := by
  have hT' := Submodule.topologicalClosure_eq_top_iff.mp hT
  have hSker : S ≤ LinearMap.ker (A : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) := by
    intro a ha
    have : A a ∈ Tᗮ := (Submodule.mem_orthogonal' _ _).mpr (h a ha)
    rw [hT'] at this
    simpa using this
  have hcl : S.topologicalClosure ≤ LinearMap.ker (A : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) :=
    Submodule.topologicalClosure_minimal _ hSker (A.isClosed_ker)
  rw [hS] at hcl
  ext1 x
  simpa using hcl (Submodule.mem_top (x := x))

theorem uniqueness [IsFiniteMeasure μ] {q₁ q₂ : Lp ℝ ∞ μ} (hc₁ : IsCoercive (M.formV q₁))
    (hc₂ : IsCoercive (M.formV q₂)) (hU : M.UCP)
    (h : ∀ f ∈ M.W, ∀ g ∈ M.W, dtn hc₁ f g = dtn hc₂ f g) : q₁ = q₂ := by
  have hA : mulOp μ (q₁ - q₂) = 0 := by
    refine eq_zero_of_inner_dense (runge hc₁ hU) (runge hc₂ hU) _ ?_
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    have := alessandrini hc₁ hc₂ f g
    rw [h f hf g hg, sub_self] at this
    exact this.symm
  have := eq_zero_of_mulOp_const (q := q₁ - q₂) (by rw [hA, zero_apply])
  exact sub_eq_zero.mp this

theorem tendsto_dtn_sub {q₁ q₂ : Lp ℝ ∞ μ} (hc₁ : IsCoercive (M.formV q₁))
    (hc₂ : IsCoercive (M.formV q₂)) {f g : ℕ → H} {φ ψ : Lp ℝ 2 μ}
    (hf : Tendsto (fun n => M.r (sol hc₁ (f n))) atTop (𝓝 φ))
    (hg : Tendsto (fun n => M.r (sol hc₂ (g n))) atTop (𝓝 ψ)) :
    Tendsto (fun n => dtn hc₁ (f n) (g n) - dtn hc₂ (f n) (g n)) atTop
      (𝓝 ⟪mulOp μ (q₁ - q₂) φ, ψ⟫) := by
  simp_rw [alessandrini hc₁ hc₂]
  exact (((mulOp μ (q₁ - q₂)).continuous.tendsto φ).comp hf).inner hg

theorem exists_runge_seq (hc : IsCoercive (M.formV q)) (hU : M.UCP) (φ : Lp ℝ 2 μ) :
    ∃ f : ℕ → H, (∀ n, f n ∈ M.W) ∧ Tendsto (fun n => M.r (sol hc (f n))) atTop (𝓝 φ) := by
  have hφ : φ ∈ closure (rungeSpace hc : Set (Lp ℝ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, runge hc hU]
    trivial
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp hφ
  choose f hf hfa using ha
  have hfa' : (fun n => M.r (sol hc (f n))) = a := funext fun n => hfa n
  exact ⟨f, hf, hfa' ▸ hlim⟩

theorem stability {q₁ q₂ : Lp ℝ ∞ μ} (hc₁ : IsCoercive (M.formV q₁))
    (hc₂ : IsCoercive (M.formV q₂)) (f g : H) (φ ψ : Lp ℝ 2 μ) :
    |⟪mulOp μ (q₁ - q₂) φ, ψ⟫| ≤ |dtn hc₁ f g - dtn hc₂ f g| + ‖q₁ - q₂‖ *
      (‖M.r (sol hc₁ f) - φ‖ * ‖M.r (sol hc₂ g)‖ + ‖φ‖ * ‖M.r (sol hc₂ g) - ψ‖) := by
  set A := mulOp μ (q₁ - q₂)
  set a := M.r (sol hc₁ f)
  set b := M.r (sol hc₂ g)
  have hP : ∀ x y : Lp ℝ 2 μ, |⟪A x, y⟫| ≤ ‖q₁ - q₂‖ * (‖x‖ * ‖y‖) := fun x y =>
    (abs_real_inner_le_norm _ _).trans <| by
      calc ‖A x‖ * ‖y‖ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by gcongr; exact A.le_opNorm x
        _ ≤ ‖q₁ - q₂‖ * ‖x‖ * ‖y‖ := by gcongr; exact norm_mulOp_le _
        _ = _ := by ring
  have hsplit : ⟪A φ, ψ⟫ = ⟪A a, b⟫ - ⟪A (a - φ), b⟫ - ⟪A φ, b - ψ⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; ring
  rw [hsplit, ← alessandrini hc₁ hc₂ f g]
  have e1 := hP (a - φ) b
  have e2 := hP φ (b - ψ)
  calc _ ≤ |dtn hc₁ f g - dtn hc₂ f g| + |⟪A (a - φ), b⟫| + |⟪A φ, b - ψ⟫| := by
        have := abs_sub (dtn hc₁ f g - dtn hc₂ f g - ⟪A (a - φ), b⟫) ⟪A φ, b - ψ⟫
        have := abs_sub (dtn hc₁ f g - dtn hc₂ f g) ⟪A (a - φ), b⟫
        linarith
    _ ≤ _ := by nlinarith

theorem stability_eps {q₁ q₂ : Lp ℝ ∞ μ} (hc₁ : IsCoercive (M.formV q₁))
    (hc₂ : IsCoercive (M.formV q₂)) (hU : M.UCP) (φ ψ : Lp ℝ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ M.W, ∃ g ∈ M.W,
      |⟪mulOp μ (q₁ - q₂) φ, ψ⟫| ≤ |dtn hc₁ f g - dtn hc₂ f g| + ε := by
  obtain ⟨f, hf, hfl⟩ := exists_runge_seq hc₁ hU φ
  obtain ⟨g, hg, hgl⟩ := exists_runge_seq hc₂ hU ψ
  have ht := tendsto_dtn_sub hc₁ hc₂ hfl hgl
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp ht ε hε)
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  refine ⟨f n, hf n, g n, hg n, ?_⟩
  have h1 := abs_sub_abs_le_abs_sub ⟪mulOp μ (q₁ - q₂) φ, ψ⟫
    (dtn hc₁ (f n) (g n) - dtn hc₂ (f n) (g n))
  have h2 := abs_sub_comm ⟪mulOp μ (q₁ - q₂) φ, ψ⟫ (dtn hc₁ (f n) (g n) - dtn hc₂ (f n) (g n))
  linarith

end NonlocalModel
end Exterior

section Modes
variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]

lemma memLp_of_continuous_abs_le_one {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : Continuous θ)
    (hb : ∀ x, |θ x| ≤ 1) : MemLp θ 2 μ :=
  MemLp.of_bound hθ.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hb x)

/-- The phase `x ↦ 2π⟪x, ξ⟫`. -/
noncomputable def phase (ξ x : EuclideanSpace ℝ (Fin d)) : ℝ := 2 * Real.pi * ⟪x, ξ⟫

lemma continuous_phase (ξ : EuclideanSpace ℝ (Fin d)) : Continuous (phase ξ) := by
  unfold phase; fun_prop

lemma memLp_cos_phase (ξ : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x => Real.cos (phase ξ x)) 2 μ :=
  memLp_of_continuous_abs_le_one (Real.continuous_cos.comp (continuous_phase ξ))
    fun _ => Real.abs_cos_le_one _

lemma memLp_sin_phase (ξ : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x => Real.sin (phase ξ x)) 2 μ :=
  memLp_of_continuous_abs_le_one (Real.continuous_sin.comp (continuous_phase ξ))
    fun _ => Real.abs_sin_le_one _

/-- The cosine Fourier mode `cos(2π⟪x,ξ⟫)` as an element of `L²(μ)`. -/
noncomputable def cosMode (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ξ : EuclideanSpace ℝ (Fin d)) : Lp ℝ 2 μ :=
  (memLp_cos_phase (μ := μ) ξ).toLp _

/-- The sine Fourier mode `sin(2π⟪x,ξ⟫)` as an element of `L²(μ)`. -/
noncomputable def sinMode (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ξ : EuclideanSpace ℝ (Fin d)) : Lp ℝ 2 μ :=
  (memLp_sin_phase (μ := μ) ξ).toLp _

lemma inner_mulOp_toLp_one (q : Lp ℝ ∞ μ) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : MemLp θ 2 μ) :
    ⟪mulOp μ q (hθ.toLp θ), Lp.const 2 μ (1 : ℝ)⟫ = ∫ x, q x * θ x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae q (hθ.toLp θ), hθ.coeFn_toLp, Lp.coeFn_const 2 μ (1 : ℝ)]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp

lemma integrable_mul_trig (q : Lp ℝ ∞ μ) {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : Continuous θ)
    (hb : ∀ x, |θ x| ≤ 1) : Integrable (fun x => q x * θ x) μ :=
  ((Lp.memLp q).integrable le_top).mul_bdd hθ.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

/-- The (cosine, sine) Fourier coefficients of a potential against `μ`. For
`μ = volume.restrict Ω` they are `Re` and `-Im` of `𝓕(1_Ω q)(ξ)`. -/
noncomputable def cosCoeff (μ : Measure (EuclideanSpace ℝ (Fin d))) (q : Lp ℝ ∞ μ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, q x * Real.cos (phase ξ x) ∂μ

/-- The sine Fourier coefficient `∫ q(x) sin(2π⟪x,ξ⟫) dμ(x)`. -/
noncomputable def sinCoeff (μ : Measure (EuclideanSpace ℝ (Fin d))) (q : Lp ℝ ∞ μ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, q x * Real.sin (phase ξ x) ∂μ

/-- The complex Fourier coefficient `∫ q(x) e^{-2πi⟪x,ξ⟫} dμ(x)`. -/
noncomputable def fourierCoeff (μ : Measure (EuclideanSpace ℝ (Fin d))) (q : Lp ℝ ∞ μ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, (q x : ℂ) * Complex.exp (-(phase ξ x : ℂ) * Complex.I) ∂μ

lemma fourierCoeff_eq (q : Lp ℝ ∞ μ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierCoeff μ q ξ = (cosCoeff μ q ξ : ℂ) - (sinCoeff μ q ξ : ℂ) * Complex.I := by
  have hc := integrable_mul_trig q (θ := fun x => Real.cos (phase ξ x))
    (Real.continuous_cos.comp (continuous_phase ξ)) (fun x => Real.abs_cos_le_one (phase ξ x))
  have hs := integrable_mul_trig q (θ := fun x => Real.sin (phase ξ x))
    (Real.continuous_sin.comp (continuous_phase ξ)) (fun x => Real.abs_sin_le_one (phase ξ x))
  have hpt : ∀ x, (q x : ℂ) * Complex.exp (-(phase ξ x : ℂ) * Complex.I) =
      ((q x * Real.cos (phase ξ x) : ℝ) : ℂ) -
        ((q x * Real.sin (phase ξ x) : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have e : fourierCoeff μ q ξ = ∫ x, (((q x * Real.cos (phase ξ x) : ℝ) : ℂ) -
      ((q x * Real.sin (phase ξ x) : ℝ) : ℂ) * Complex.I) ∂μ :=
    integral_congr_ae (Eventually.of_forall hpt)
  have i1 : Integrable (fun x => ((q x * Real.cos (phase ξ x) : ℝ) : ℂ)) μ := hc.ofReal
  have i2 : Integrable (fun x => ((q x * Real.sin (phase ξ x) : ℝ) : ℂ) * Complex.I) μ :=
    hs.ofReal.mul_const _
  rw [e, integral_sub i1 i2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  rfl

lemma cosCoeff_sub (q₁ q₂ : Lp ℝ ∞ μ) (ξ : EuclideanSpace ℝ (Fin d)) :
    cosCoeff μ (q₁ - q₂) ξ = cosCoeff μ q₁ ξ - cosCoeff μ q₂ ξ := by
  unfold cosCoeff
  rw [← integral_sub (integrable_mul_trig q₁ (θ := fun x => Real.cos (phase ξ x))
    (Real.continuous_cos.comp (continuous_phase ξ)) (fun _ => Real.abs_cos_le_one _))
    (integrable_mul_trig q₂ (θ := fun x => Real.cos (phase ξ x))
    (Real.continuous_cos.comp (continuous_phase ξ)) (fun _ => Real.abs_cos_le_one _))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub q₁ q₂] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

lemma sinCoeff_sub (q₁ q₂ : Lp ℝ ∞ μ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sinCoeff μ (q₁ - q₂) ξ = sinCoeff μ q₁ ξ - sinCoeff μ q₂ ξ := by
  unfold sinCoeff
  rw [← integral_sub (integrable_mul_trig q₁ (θ := fun x => Real.sin (phase ξ x))
    (Real.continuous_sin.comp (continuous_phase ξ)) (fun _ => Real.abs_sin_le_one _))
    (integrable_mul_trig q₂ (θ := fun x => Real.sin (phase ξ x))
    (Real.continuous_sin.comp (continuous_phase ξ)) (fun _ => Real.abs_sin_le_one _))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub q₁ q₂] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

lemma fourierCoeff_sub (q₁ q₂ : Lp ℝ ∞ μ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierCoeff μ (q₁ - q₂) ξ = fourierCoeff μ q₁ ξ - fourierCoeff μ q₂ ξ := by
  simp only [fourierCoeff_eq, cosCoeff_sub, sinCoeff_sub]
  push_cast; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace NonlocalModel

/-- Fourier-mode recovery without CGO: exterior data along Runge sequences converge to the
cosine coefficient of `q₁ - q₂`. -/
theorem tendsto_cosCoeff (M : NonlocalModel μ H) {q₁ q₂ : Lp ℝ ∞ μ}
    (hc₁ : IsCoercive (M.formV q₁)) (hc₂ : IsCoercive (M.formV q₂)) (hU : M.UCP)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ f g : ℕ → H, (∀ n, f n ∈ M.W) ∧ (∀ n, g n ∈ M.W) ∧
      Tendsto (fun n => dtn hc₁ (f n) (g n) - dtn hc₂ (f n) (g n)) atTop
        (𝓝 (cosCoeff μ q₁ ξ - cosCoeff μ q₂ ξ)) := by
  obtain ⟨f, hf, hfl⟩ := exists_runge_seq hc₁ hU (cosMode μ ξ)
  obtain ⟨g, hg, hgl⟩ := exists_runge_seq hc₂ hU (Lp.const 2 μ (1 : ℝ))
  refine ⟨f, g, hf, hg, ?_⟩
  have := tendsto_dtn_sub hc₁ hc₂ hfl hgl
  rwa [cosMode, inner_mulOp_toLp_one, ← cosCoeff, cosCoeff_sub] at this

theorem tendsto_sinCoeff (M : NonlocalModel μ H) {q₁ q₂ : Lp ℝ ∞ μ}
    (hc₁ : IsCoercive (M.formV q₁)) (hc₂ : IsCoercive (M.formV q₂)) (hU : M.UCP)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ f g : ℕ → H, (∀ n, f n ∈ M.W) ∧ (∀ n, g n ∈ M.W) ∧
      Tendsto (fun n => dtn hc₁ (f n) (g n) - dtn hc₂ (f n) (g n)) atTop
        (𝓝 (sinCoeff μ q₁ ξ - sinCoeff μ q₂ ξ)) := by
  obtain ⟨f, hf, hfl⟩ := exists_runge_seq hc₁ hU (sinMode μ ξ)
  obtain ⟨g, hg, hgl⟩ := exists_runge_seq hc₂ hU (Lp.const 2 μ (1 : ℝ))
  refine ⟨f, g, hf, hg, ?_⟩
  have := tendsto_dtn_sub hc₁ hc₂ hfl hgl
  rwa [sinMode, inner_mulOp_toLp_one, ← sinCoeff, sinCoeff_sub] at this

end NonlocalModel
end Modes

section Witness
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Two-copy toy Hilbert space: interior component `0`, exterior component `1`. -/
abbrev ToyH := PiLp 2 (fun _ : Fin 2 => Lp ℝ 2 μ)

/-- Coordinate projections of the toy space. -/
noncomputable abbrev toyP (i : Fin 2) : ToyH μ →L[ℝ] Lp ℝ 2 μ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => Lp ℝ 2 μ) i

/-- Toy nonlocal form: the interior and exterior components are coupled off-diagonally. -/
noncomputable def toyB0 : ToyH μ →L[ℝ] ToyH μ →L[ℝ] ℝ :=
  (realInnerL _).bilinearComp (toyP μ 0) (toyP μ 0) +
    (realInnerL _).bilinearComp (toyP μ 0) (toyP μ 1) +
    (realInnerL _).bilinearComp (toyP μ 1) (toyP μ 0) +
    (2 : ℝ) • (realInnerL _).bilinearComp (toyP μ 1) (toyP μ 1)

lemma toyB0_apply (u v : ToyH μ) :
    toyB0 μ u v = ⟪u 0, v 0⟫ + ⟪u 0, v 1⟫ + ⟪u 1, v 0⟫ + 2 * ⟪u 1, v 1⟫ := rfl

/-- Element with prescribed component `i`, zero elsewhere. -/
noncomputable def toySingle (i : Fin 2) (x : Lp ℝ 2 μ) : ToyH μ :=
  WithLp.toLp 2 (Pi.single i x)

@[simp] lemma toySingle_apply (i j : Fin 2) (x : Lp ℝ 2 μ) :
    toySingle μ i x j = Pi.single (M := fun _ : Fin 2 => Lp ℝ 2 μ) i x j := rfl

/-- The toy nonlocal model. -/
noncomputable def toyModel : NonlocalModel μ (ToyH μ) where
  B0 := toyB0 μ
  B0_symm u v := by
    rw [toyB0_apply, toyB0_apply, real_inner_comm (u 0), real_inner_comm (u 0) (v 1),
      real_inner_comm (u 1) (v 0), real_inner_comm (u 1) (v 1)]
    ring
  r := toyP μ 0
  V := LinearMap.ker (toyP μ 1 : ToyH μ →ₗ[ℝ] Lp ℝ 2 μ)
  V_closed := (toyP μ 1).isClosed_ker
  W := LinearMap.ker (toyP μ 0 : ToyH μ →ₗ[ℝ] Lp ℝ 2 μ)
  r_W f hf := hf
  r_V_dense := by
    rw [eq_top_iff]
    intro x _
    refine Submodule.le_topologicalClosure _ ⟨toySingle μ 0 x, ?_, ?_⟩
    · simp [toyP]
    · simp [toyP]

lemma toyModel_coercive : IsCoercive (toyModel μ).formV0 := by
  refine ⟨1, one_pos, fun v => ?_⟩
  have hv1 : (v : ToyH μ) 1 = 0 := v.2
  have hn : ‖v‖ ^ 2 = ‖(v : ToyH μ) 0‖ ^ 2 := by
    rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, hv1]
  simp only [NonlocalModel.formV0, ContinuousLinearMap.bilinearComp_apply,
    Submodule.subtypeL_apply]
  change _ ≤ toyB0 μ v v
  rw [toyB0_apply, hv1, real_inner_self_eq_norm_sq]
  simp only [inner_zero_left, inner_zero_right, add_zero, mul_zero]
  nlinarith [hn]

lemma toyModel_UCP : (toyModel μ).UCP := by
  intro w hw h
  have hw1 : w 1 = 0 := hw
  have key := h (toySingle μ 1 (w 0)) (by simp [toyModel, toyP])
  change toyB0 μ w (toySingle μ 1 (w 0)) = 0 at key
  rw [toyB0_apply, hw1] at key
  simp only [toySingle_apply, inner_zero_left, add_zero, mul_zero] at key
  simp at key
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simpa using key
  · simpa using hw1

lemma lp_const_one_ne_zero [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    Lp.const ∞ μ (1 : ℝ) ≠ 0 := by
  intro h
  have h1 := Lp.coeFn_const ∞ μ (1 : ℝ)
  rw [h] at h1
  have h2 : ∀ᵐ x ∂μ, False := by
    filter_upwards [h1, Lp.coeFn_zero ℝ ∞ μ] with x hx hz
    rw [hz] at hx
    simp at hx
  exact hμ (ae_eq_bot.mp (eventually_false_iff_eq_bot.mp h2))

/-- Witness: in the toy model on a nonzero finite measure space, the zero potential and the
constant potential `1` are told apart by exterior data. -/
theorem toy_witness [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    ∃ (hc₀ : IsCoercive ((toyModel μ).formV 0))
      (hc₁ : IsCoercive ((toyModel μ).formV (Lp.const ∞ μ (1 : ℝ)))),
      ∃ f ∈ (toyModel μ).W, ∃ g ∈ (toyModel μ).W,
        NonlocalModel.dtn hc₀ f g ≠ NonlocalModel.dtn hc₁ f g := by
  have hc₀ := (toyModel μ).isCoercive_formV (toyModel_coercive μ) (q := 0)
    (by filter_upwards [Lp.coeFn_zero ℝ ∞ μ] with x hx; exact le_of_eq hx.symm)
  have hc₁ := (toyModel μ).isCoercive_formV (toyModel_coercive μ) (q := Lp.const ∞ μ (1 : ℝ))
    
    (by filter_upwards [Lp.coeFn_const ∞ μ (1 : ℝ)] with x hx
        exact le_of_le_of_eq zero_le_one hx.symm)
  refine ⟨hc₀, hc₁, ?_⟩
  by_contra hne
  push Not at hne
  exact lp_const_one_ne_zero μ hμ
    (NonlocalModel.uniqueness hc₀ hc₁ (toyModel_UCP μ) hne).symm

end Witness

section Capstone
open NonlocalModel

/-- **Fractional Calderón capstone.** For a bounded `Ω ⊂ ℝ^d`, `0 < s < 1`, any exterior value
model on `L²(Ω)` with the fractional unique continuation property, and coercive potentials
`q₁, q₂ ∈ L^∞(Ω)`: well-posedness, the nonlocal Alessandrini identity, Runge density,
uniqueness from exterior data, and recovery of every cosine/sine Fourier mode of `q₁ - q₂`;
together with the symbol bound placing `H¹` inside the energy space of `(-Δ)^s`. -/
theorem fractional_calderon_capstone {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : NonlocalModel (volume.restrict Ω) H) (hU : M.UCP)
    {q₁ q₂ : Lp ℝ ∞ (volume.restrict Ω)} (hc₁ : IsCoercive (M.formV q₁))
    (hc₂ : IsCoercive (M.formV q₂)) :
    (∀ ξ : EuclideanSpace ℝ (Fin d), fracSymbol s ξ ≤ 1 + (2 * Real.pi * ‖ξ‖) ^ 2) ∧
    (∀ f, sol hc₁ f - f ∈ M.V ∧ ∀ v ∈ M.V, M.form q₁ (sol hc₁ f) v = 0) ∧
    (∀ f g, dtn hc₁ f g - dtn hc₂ f g =
      ⟪mulOp _ (q₁ - q₂) (M.r (sol hc₁ f)), M.r (sol hc₂ g)⟫) ∧
    (rungeSpace hc₁).topologicalClosure = ⊤ ∧
    ((∀ f ∈ M.W, ∀ g ∈ M.W, dtn hc₁ f g = dtn hc₂ f g) → q₁ = q₂) ∧
    (∀ ξ, ∃ f g : ℕ → H, (∀ n, f n ∈ M.W) ∧ (∀ n, g n ∈ M.W) ∧
      Tendsto (fun n => dtn hc₁ (f n) (g n) - dtn hc₂ (f n) (g n)) atTop
        (𝓝 (cosCoeff _ q₁ ξ - cosCoeff _ q₂ ξ))) ∧
    (∀ ξ, ∃ f g : ℕ → H, (∀ n, f n ∈ M.W) ∧ (∀ n, g n ∈ M.W) ∧
      Tendsto (fun n => dtn hc₁ (f n) (g n) - dtn hc₂ (f n) (g n)) atTop
        (𝓝 (sinCoeff _ q₁ ξ - sinCoeff _ q₂ ξ))) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact ⟨fracSymbol_le_one_add_sq hs.1.le hs.2.le,
    fun f => ⟨sol_sub_mem hc₁ f, fun v hv => sol_weak hc₁ f hv⟩,
    alessandrini hc₁ hc₂, runge hc₁ hU, uniqueness hc₁ hc₂ hU,
    tendsto_cosCoeff M hc₁ hc₂ hU, tendsto_sinCoeff M hc₁ hc₂ hU⟩

end Capstone

end MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND
