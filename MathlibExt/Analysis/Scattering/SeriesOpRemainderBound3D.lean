/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D
public import MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D

/-!
# #1575's series operators satisfy the remainder hypothesis

BR-12f-2. `PerturbedOperatorNormH12Stability3D` (#1577) proves `H^{-1/2} → H^{1/2}` stability under
`RemainderBound R R' ε` (`R`, its adjoint `R'` map `L²(ℝ³) → H¹(ℝ³)` with norm `≤ ε`).
`OffDiagRemainderBound3D` (#1587) proves it for #1550's off-diagonal operators. This file proves
it for the symmetric part of #1575's line operator `N_{Re b}` with a smooth angular amplitude.

#1575 works at form level: it bounds `⟨f, R_S f⟩` for the truncations `R_S` of the angular
Fourier series uniformly in `S` and passes to `S → ∞` inside the form. No operator was the limit.

* **W1, weak-operator limits** (abstract Hilbert space). A family `R_a` bounded by `C` whose
  form `⟨R_a x, x⟩` converges on a dense submodule converges weakly: polarization
  (`tendsto_inner_of_diag`), an `ε/4` density argument (`tendsto_inner_of_dense`), and Riesz
  representation of the bounded limit form (`limOp`, `norm_limOp_le`, `limOp_symm`). Strong
  convergence is not needed, and not proved.
* **W2.** Weak coordinate-derivative bounds uniform in `a` pass to the weak limit, so #1587's
  `halfW_bound_of_weak` gives `RemainderBound` for it (`remainderBound_limL2`).
* **W3.** #1575's `R_S` have `S`-uniform `L²` and weak constants (`norm_truncSymL2_le'`,
  `weak_truncSymL2_le`), and `⟨f, R_S f⟩ → ampForm (Re b) f` (`tendsto_inner_truncSymL2`).
  So `seriesOp`, their weak limit, is an operator on `L²` whose form on Schwartz `f` is
  `½(⟨f, N_{Re b} f⟩ + ⟨f, N_{Re b}* f⟩)` (`inner_seriesOp`), and **`series_remainderBound`**:
  `RemainderBound seriesOp seriesOp ε` with `ε = √(C₀² + 3 C₁²/4)`.

## Scope

* **`Re b` only.** For complex `b` the symmetric part of `N_{i a}` is `(i/2)(N_a - N_a^far)`,
  which is not zero and is not covered (#1575).
* **`ε = O(L) + O(λ^{-1/2})`, not small at fixed `λ`.** `C₁ = seriesC₁` contains #1575's
  gradient term `∝ G₁ / √(λ κ_min)`, which has no factor `L`, so #1577's `ε ≤ c₀/2` needs small
  `L` and large `λ`. The `λ`-dependence of `C₀ = seriesC₀` is through
  `‖w‖₁ = wNorm (anisoWeight λ κ χ)`, whose integrand `|χ(s)| e^{-λ κ(θ) t²}` decreases
  pointwise in `λ` (`κ > 0`), so raising `λ` does not enlarge `C₀`: the two knobs do not fight.
  In `√h`-scaled coordinates `G₁ = O(√h)` (#1575's amplitudes), so smallness can also come from
  `h` at fixed `λ`; that scaling is not done here.
* **Operator non-vacuity is not shown.** The twin's amplitude has `Re b ≠ 0`, but no Schwartz `f`
  with `ampForm (Re b) f ≠ 0` is exhibited, so `seriesOp ≠ 0` is not proved for it.
* All of #1575's hypotheses are kept: `h₀`, temperate coefficients `hcT`, support `hsupp`, the
  slope cut-off `hχ`, the pointwise expansion `hconv`.
* `seriesOp` is identified with `N_{Re b}`'s symmetric part through its form on Schwartz
  functions (#1575 does not define `N_{Re b}` on `L²`). A bounded operator is determined by its
  diagonal form on a dense `ℂ`-subspace (polarization), so `seriesOp` is the unique bounded
  operator with that form; that uniqueness lemma is not stated here.
* Not about caps: no operator is identified with a cap's curved-minus-frozen remainder.

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I*, Section VI.1 (weak operator
  topology) and Theorem II.4 (Riesz).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeriesOpRemainderBound3D

open MeasureTheory Real Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D
open MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D
open MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

/-- `L²(ℝ³; ℂ)`. -/
local notation "L2" => Lp (α := E3) ℂ 2

/-! ## W1: weak-operator limits -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {α : Type*} {l : Filter α} (R : α → H →ₗ[ℂ] H)

/-- Polarization: convergence of the diagonal form on a submodule gives convergence of the form
on pairs from it. -/
theorem tendsto_inner_of_diag {V : Submodule ℂ H}
    (hq : ∀ x ∈ V, ∃ q, Tendsto (fun a => ⟪R a x, x⟫) l (𝓝 q)) {x y : H} (hx : x ∈ V)
    (hy : y ∈ V) : ∃ q, Tendsto (fun a => ⟪R a y, x⟫) l (𝓝 q) := by
  obtain ⟨q1, h1⟩ := hq _ (V.add_mem hx hy)
  obtain ⟨q2, h2⟩ := hq _ (V.sub_mem hx hy)
  obtain ⟨q3, h3⟩ := hq _ (V.add_mem hx (V.smul_mem Complex.I hy))
  obtain ⟨q4, h4⟩ := hq _ (V.sub_mem hx (V.smul_mem Complex.I hy))
  refine ⟨(q1 - q2 + Complex.I * q3 - Complex.I * q4) / 4, ?_⟩
  have e : (fun a => ⟪R a y, x⟫) = fun a => (⟪R a (x + y), x + y⟫ - ⟪R a (x - y), x - y⟫ +
      Complex.I * ⟪R a (x + Complex.I • y), x + Complex.I • y⟫ -
      Complex.I * ⟪R a (x - Complex.I • y), x - Complex.I • y⟫) / 4 := by
    funext a; exact inner_map_polarization (R a) x y
  rw [e]
  exact ((((h1.sub h2).add (h3.const_mul _)).sub (h4.const_mul _)).div_const 4)

/-- **Density.** A uniformly bounded family whose form converges on a dense set of pairs converges
on all pairs. -/
theorem tendsto_inner_of_dense [NeBot l] {C : ℝ} (hC : 0 ≤ C) (hR : ∀ a u, ‖R a u‖ ≤ C * ‖u‖)
    {D : Set H} (hD : Dense D)
    (hq : ∀ x ∈ D, ∀ y ∈ D, ∃ q, Tendsto (fun a => ⟪R a y, x⟫) l (𝓝 q)) (u w : H) :
    ∃ q, Tendsto (fun a => ⟪R a u, w⟫) l (𝓝 q) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  -- choose `δ` so that the approximation error is below `ε / 4`
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C * δ * (‖w‖ + ‖u‖ + 1) < ε / 4 := by
    refine ⟨min 1 (ε / (4 * (C + 1) * (‖w‖ + ‖u‖ + 1) + 1)), by positivity, min_le_left _ _, ?_⟩
    have hK : 0 < ‖w‖ + ‖u‖ + 1 := by positivity
    have hm := min_le_right 1 (ε / (4 * (C + 1) * (‖w‖ + ‖u‖ + 1) + 1))
    calc C * min 1 (ε / (4 * (C + 1) * (‖w‖ + ‖u‖ + 1) + 1)) * (‖w‖ + ‖u‖ + 1)
        ≤ (C + 1) * (ε / (4 * (C + 1) * (‖w‖ + ‖u‖ + 1) + 1)) * (‖w‖ + ‖u‖ + 1) := by
          gcongr; linarith
      _ < ε / 4 := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_pos (mul_pos hε (by linarith : (0 : ℝ) < C + 1)) hK]
  obtain ⟨x, hx, hxD⟩ := Metric.dense_iff.1 hD u δ hδ0
  obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.1 hD w δ hδ0
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx hy
  obtain ⟨q, hqt⟩ := hq y hyD x hxD
  have hev : ∀ᶠ a in l, dist ⟪R a x, y⟫ q < ε / 4 :=
    (Metric.tendsto_nhds.1 hqt) (ε / 4) (by positivity)
  have happ : ∀ a, dist ⟪R a u, w⟫ ⟪R a x, y⟫ ≤ C * δ * (‖w‖ + ‖u‖ + 1) := fun a => by
    have e : ⟪R a u, w⟫ - ⟪R a x, y⟫ = ⟪R a (u - x), w⟫ + ⟪R a x, w - y⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    rw [dist_eq_norm, e]
    have hxn : ‖x‖ ≤ ‖u‖ + 1 := by
      have := norm_sub_norm_le x u; rw [norm_sub_rev] at hx; linarith
    have h1 : ‖⟪R a (u - x), w⟫‖ ≤ C * δ * ‖w‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((hR a _).trans (mul_le_mul_of_nonneg_left hx.le hC)) (norm_nonneg _))
    have h2 : ‖⟪R a x, w - y⟫‖ ≤ C * (‖u‖ + 1) * δ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul ((hR a x).trans
        (mul_le_mul_of_nonneg_left hxn hC)) hy.le (norm_nonneg _) (by positivity))
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * δ * ‖w‖ + C * (‖u‖ + 1) * δ := add_le_add h1 h2
      _ = C * δ * (‖w‖ + ‖u‖ + 1) := by ring
  obtain ⟨s, hs, hsq⟩ := hev.exists_mem
  refine ⟨(fun a => ⟪R a u, w⟫) '' s, image_mem_map hs, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  calc dist ⟪R a u, w⟫ ⟪R b u, w⟫
      ≤ dist ⟪R a u, w⟫ ⟪R a x, y⟫ + (dist ⟪R a x, y⟫ q + dist q ⟪R b x, y⟫) +
          dist ⟪R b x, y⟫ ⟪R b u, w⟫ := by
        have := dist_triangle4 ⟪R a u, w⟫ ⟪R a x, y⟫ ⟪R b x, y⟫ ⟪R b u, w⟫
        have := dist_triangle ⟪R a x, y⟫ q ⟪R b x, y⟫
        linarith
    _ < ε / 4 + (ε / 4 + ε / 4) + ε / 4 := by
        have h1 := hsq a ha; have h2 := hsq b hb; rw [dist_comm] at h2
        have h3 := happ a; have h4 := happ b; rw [dist_comm] at h4
        linarith
    _ = ε := by ring

/-- The limit form `lim ⟪R a u, w⟫`. -/
def limForm (u w : H) : ℂ := limUnder l fun a => ⟪R a u, w⟫

variable [NeBot l] {C : ℝ} (hC : 0 ≤ C) (hR : ∀ a u, ‖R a u‖ ≤ C * ‖u‖) {D : Set H}
  (hD : Dense D) (hq : ∀ x ∈ D, ∀ y ∈ D, ∃ q, Tendsto (fun a => ⟪R a y, x⟫) l (𝓝 q))

include hC hR hD hq in
theorem tendsto_limForm (u w : H) :
    Tendsto (fun a => ⟪R a u, w⟫) l (𝓝 (limForm (l := l) R u w)) := by
  obtain ⟨q, h⟩ := tendsto_inner_of_dense R hC hR hD hq u w
  exact tendsto_nhds_limUnder ⟨q, h⟩

include hC hR hD hq in
theorem norm_limForm_le (u w : H) : ‖limForm (l := l) R u w‖ ≤ C * ‖u‖ * ‖w‖ :=
  le_of_tendsto' (tendsto_limForm R hC hR hD hq u w).norm fun a =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hR a u) (norm_nonneg _))

/-- The limit form as a bounded sesquilinear map. -/
def limBilin : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (limForm (l := l) R)
      (fun u v w => tendsto_nhds_unique (tendsto_limForm R hC hR hD hq (u + v) w) (by
        simp only [map_add, inner_add_left]
        exact (tendsto_limForm R hC hR hD hq u w).add (tendsto_limForm R hC hR hD hq v w)))
      (fun c u w => tendsto_nhds_unique (tendsto_limForm R hC hR hD hq (c • u) w) (by
        simp only [map_smul, inner_smul_left]
        exact (tendsto_limForm R hC hR hD hq u w).const_mul _))
      (fun u v w => tendsto_nhds_unique (tendsto_limForm R hC hR hD hq u (v + w)) (by
        simp only [inner_add_right]
        exact (tendsto_limForm R hC hR hD hq u v).add (tendsto_limForm R hC hR hD hq u w)))
      (fun c u w => tendsto_nhds_unique (tendsto_limForm R hC hR hD hq u (c • w)) (by
        simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]
        exact (tendsto_limForm R hC hR hD hq u w).const_mul _)))
    C fun u w => norm_limForm_le R hC hR hD hq u w

variable [CompleteSpace H]

/-- **The weak-operator limit** `R = w-lim R_a`, by Riesz representation of the limit form. -/
def limOp : H →L[ℂ] H := InnerProductSpace.continuousLinearMapOfBilin (limBilin R hC hR hD hq)

theorem inner_limOp (u w : H) : ⟪limOp R hC hR hD hq u, w⟫ = limForm (l := l) R u w :=
  InnerProductSpace.continuousLinearMapOfBilin_apply _ u w

/-- `⟪R_a u, w⟫ → ⟪R u, w⟫` for all `u, w`. -/
theorem tendsto_inner_limOp (u w : H) :
    Tendsto (fun a => ⟪R a u, w⟫) l (𝓝 ⟪limOp R hC hR hD hq u, w⟫) := by
  rw [inner_limOp]; exact tendsto_limForm R hC hR hD hq u w

theorem tendsto_inner_limOp' (z u : H) :
    Tendsto (fun a => ⟪z, R a u⟫) l (𝓝 ⟪z, limOp R hC hR hD hq u⟫) := by
  have h := (Complex.continuous_conj.tendsto _).comp (tendsto_inner_limOp R hC hR hD hq u z)
  simp only [Function.comp_def, inner_conj_symm] at h
  exact h

theorem norm_limOp_le (u : H) : ‖limOp R hC hR hD hq u‖ ≤ C * ‖u‖ := by
  set T := limOp R hC hR hD hq u
  have h : ‖T‖ ^ 2 ≤ C * ‖u‖ * ‖T‖ := by
    have e : ‖⟪T, T⟫‖ = ‖T‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [← e, inner_limOp]; exact norm_limForm_le R hC hR hD hq u T
  rcases (norm_nonneg T).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- A bound on `⟪z, R_a u⟫` uniform in `a` passes to the limit. -/
theorem norm_inner_limOp_le {z u : H} {K : ℝ} (hK : ∀ a, ‖⟪z, R a u⟫‖ ≤ K) :
    ‖⟪z, limOp R hC hR hD hq u⟫‖ ≤ K :=
  le_of_tendsto' (tendsto_inner_limOp' R hC hR hD hq z u).norm hK

/-- Symmetry passes to the limit. -/
theorem limOp_symm (hs : ∀ a u w, ⟪R a u, w⟫ = ⟪u, R a w⟫) (u w : H) :
    ⟪limOp R hC hR hD hq u, w⟫ = ⟪u, limOp R hC hR hD hq w⟫ :=
  tendsto_nhds_unique (tendsto_inner_limOp R hC hR hD hq u w)
    ((tendsto_inner_limOp' R hC hR hD hq u w).congr fun a => (hs a u w).symm)

end Abstract

/-! ## W2: the remainder bound passes to the weak limit -/

section L2Limit

/-- Schwartz functions in `L²`. -/
def schwartzL2 : Set L2 := Set.range fun f : 𝓢(E3, ℂ) => f.toLp 2

theorem dense_schwartzL2 : Dense schwartzL2 :=
  SchwartzMap.denseRange_toLpCLM (E := E3) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top

theorem toLp_add' (f g : 𝓢(E3, ℂ)) :
    (f + g).toLp 2 (volume : Measure E3) = f.toLp 2 volume + g.toLp 2 volume := by
  have := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E3)).map_add f g
  simpa only [SchwartzMap.toLpCLM_apply] using this

theorem toLp_smul' (c : ℂ) (f : 𝓢(E3, ℂ)) :
    (c • f).toLp 2 (volume : Measure E3) = c • f.toLp 2 volume := by
  have := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E3)).map_smul c f
  simpa only [SchwartzMap.toLpCLM_apply] using this

/-- Schwartz functions in `L²`, as a `ℂ`-submodule. -/
def schwartzSub : Submodule ℂ L2 where
  carrier := schwartzL2
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, toLp_add' f g⟩
  zero_mem' := ⟨0, by simpa using toLp_smul' 0 0⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    exact ⟨c • f, toLp_smul' c f⟩

variable {α : Type*} {l : Filter α} (R : α → L2 →ₗ[ℂ] L2)

/-- The diagonal limit on Schwartz functions gives the limit on Schwartz pairs. -/
theorem pair_of_diag
    (hdiag : ∀ f : 𝓢(E3, ℂ), ∃ q, Tendsto (fun a => ⟪f.toLp 2, R a (f.toLp 2)⟫) l (𝓝 q)) :
    ∀ x ∈ schwartzL2, ∀ y ∈ schwartzL2, ∃ q, Tendsto (fun a => ⟪R a y, x⟫) l (𝓝 q) := by
  intro x hx y hy
  refine tendsto_inner_of_diag R (V := schwartzSub) (fun z hz => ?_) hx hy
  obtain ⟨f, rfl⟩ : z ∈ schwartzL2 := hz
  obtain ⟨q, hq⟩ := hdiag f
  refine ⟨conj q, ?_⟩
  have h := (Complex.continuous_conj.tendsto _).comp hq
  simp only [Function.comp_def, inner_conj_symm] at h
  simpa using h

variable [NeBot l] {C : ℝ} (hC : 0 ≤ C) (hR : ∀ a u, ‖R a u‖ ≤ C * ‖u‖)
  (hdiag : ∀ f : 𝓢(E3, ℂ), ∃ q, Tendsto (fun a => ⟪f.toLp 2, R a (f.toLp 2)⟫) l (𝓝 q))

/-- The weak-operator limit of `R_a` on `L²(ℝ³)`. -/
def limL2 : L2 →L[ℂ] L2 := limOp R hC hR dense_schwartzL2 (pair_of_diag R hdiag)

/-- **W2.** If the `R_a` are symmetric, bounded by `C` on `L²`, have weak coordinate derivatives
bounded by `C₁` (on Schwartz inputs) uniformly in `a`, and their form converges on Schwartz
functions, then the weak limit satisfies #1577's `RemainderBound` with `ε = √(C² + 3 C₁²/4)`. -/
theorem remainderBound_limL2 (hs : ∀ a u w, ⟪R a u, w⟫ = ⟪u, R a w⟫) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hW : ∀ a j (u ψ : 𝓢(E3, ℂ)), ‖⟪(LineDeriv.lineDerivOp (ej j) ψ).toLp 2, R a (u.toLp 2)⟫‖ ≤
      C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖) :
    RemainderBound (limL2 R hC hR hdiag).toLinearMap (limL2 R hC hR hdiag).toLinearMap
      √(C ^ 2 + 3 * C₁ ^ 2 / 4) := by
  have hT := norm_limOp_le R hC hR dense_schwartzL2 (pair_of_diag R hdiag)
  have hWT : ∀ j u (ψ : 𝓢(E3, ℂ)),
      ‖⟪(LineDeriv.lineDerivOp (ej j) ψ).toLp 2, (limL2 R hC hR hdiag).toLinearMap u⟫‖ ≤
        C₁ * ‖u‖ * ‖ψ.toLp 2‖ := fun j u ψ =>
    norm_inner_limOp_le R hC hR dense_schwartzL2 (pair_of_diag R hdiag) fun a =>
      weak_extend (R a) (hR a) (hW a j) u ψ
  have key := halfW_bound_of_weak (limL2 R hC hR hdiag).toLinearMap hC₁ hT hWT
  exact ⟨limOp_symm R hC hR dense_schwartzL2 (pair_of_diag R hdiag) hs, Real.sqrt_nonneg _,
    fun u => (key u).1, fun u => (key u).2, fun u => (key u).1, fun u => (key u).2⟩

/-- On Schwartz functions the form of the limit is the limit of the forms. -/
theorem tendsto_inner_limL2 (f : 𝓢(E3, ℂ)) :
    Tendsto (fun a => ⟪f.toLp 2, R a (f.toLp 2)⟫) l
      (𝓝 ⟪f.toLp 2, limL2 R hC hR hdiag (f.toLp 2)⟫) :=
  tendsto_inner_limOp' R hC hR dense_schwartzL2 (pair_of_diag R hdiag) _ _

end L2Limit

/-! ## W3: #1575's truncations -/

section Series

variable {P : ℝ} (hP : 0 < P) {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
  {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ} {G₁ L : ℝ}
  (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) {z₀ : E3} (h₀ : ∀ θ s, b z₀ θ s = 0)
  (hL : 0 ≤ L) (hsupp : ∀ z, L < ‖z - z₀‖ → ∀ θ s, b z θ s = 0)
  (hcT : ∀ q, (ampCoef hP b q).HasTemperateGrowth) (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- The `S`-uniform `L²` constant `2 M ‖w‖₁`, `M = 8(1 + (P/π)²) G₁ L Z²`. -/
def seriesC₀ (lam P G₁ L : ℝ) (κ χ : ℝ → ℝ) : ℝ :=
  2 * (ampConst P * G₁ * L * wtSum ^ 2) * wNorm (anisoWeight lam κ χ)

/-- The `S`-uniform weak constant. -/
def seriesC₁ (lam κm K a₀ P G₁ L : ℝ) : ℝ :=
  6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (2 * (ampConst P * G₁ * L * wtSum ^ 2)) +
    ampConst P * G₁ * wtSum ^ 2 * (3 * π ^ 2 / √(lam * κm)) / 2

include H hL in
theorem coefBound_nonneg (i : (ℤ × ℤ) × Bool) : 0 ≤ coefBound P G₁ L i.1 := by
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound 0 0 0)
  have := ampConst_nonneg P
  have := (mul_pos (wt_pos i.1.1) (wt_pos i.1.2)).le
  unfold coefBound; positivity

include H hL in
theorem seriesC₀_nonneg : 0 ≤ seriesC₀ lam P G₁ L κ χ := by
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound 0 0 0)
  have := ampConst_nonneg P
  have hw : 0 ≤ wNorm (anisoWeight lam κ χ) := integral_nonneg fun _ => norm_nonneg _
  unfold seriesC₀; positivity

include H hL in
theorem seriesC₁_nonneg (a₀ : ℝ) : 0 ≤ seriesC₁ lam κm K a₀ P G₁ L := by
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound 0 0 0)
  have := ampConst_nonneg P
  unfold seriesC₁; positivity

/-- **Uniform `L²` bound** of the truncations. -/
theorem norm_truncSymL2_le' (S : Finset (ℤ × ℤ)) (u : L2) :
    ‖truncSymL2 hP h H D h₀ hL hsupp hcT A S u‖ ≤ seriesC₀ lam P G₁ L κ χ * ‖u‖ := by
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound 0 0 0)
  have hM : 0 ≤ ampConst P * G₁ * L := by have := ampConst_nonneg P; positivity
  have hsum := sum_coefBound_le P G₁ L hM S
  have hwA : 0 ≤ wNorm (anisoWeight lam κ χ) := integral_nonneg fun _ => norm_nonneg _
  have hX : ∑ i ∈ realIdx S, coefBound P G₁ L i.1 * wNorm (phiWeight lam κ χ (realPhi P i)) ≤
      seriesC₀ lam P G₁ L κ χ := by
    calc _ ≤ ∑ i ∈ realIdx S, coefBound P G₁ L i.1 * wNorm (anisoWeight lam κ χ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (wNorm_phiWeight_le h (continuous_realPhi P i) (abs_realPhi_le P i))
            (coefBound_nonneg H hL i)
      _ = (∑ i ∈ realIdx S, coefBound P G₁ L i.1) * wNorm (anisoWeight lam κ χ) := by
          rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum hwA
  exact (norm_factSymL2_le (realIdx S) h (φ := realPhi P) (fun i => continuous_realPhi P i)
    (fun i => abs_realPhi_le P i) (c := realCoef (ampCoef hP b))
    (fun i => realCoef_temperate hcT i) (B := fun i => coefBound P G₁ L i.1)
    (fun i x => abs_realCoef_le (norm_ampCoef_le hP H D h₀ hL hsupp) i x) A u).trans
    (mul_le_mul_of_nonneg_right hX (norm_nonneg u))

/-- **Uniform weak bound** of the truncations. -/
theorem weak_truncSymL2_le {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    (S : Finset (ℤ × ℤ)) (j : Fin 3) (u ψ : 𝓢(E3, ℂ)) :
    ‖⟪(LineDeriv.lineDerivOp (ej j) ψ).toLp 2,
        truncSymL2 hP h H D h₀ hL hsupp hcT A S (u.toLp 2)⟫‖ ≤
      seriesC₁ lam κm K a₀ P G₁ L * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound 0 0 0)
  have hAc := ampConst_nonneg P
  have hM : 0 ≤ ampConst P * G₁ * L := by positivity
  have hC₁ : 0 ≤ ampConst P * G₁ * wtSum ^ 2 := by positivity
  have key := weak_factSymL2_ej (realIdx S) h (φ := realPhi P)
    (fun i => continuous_realPhi P i) (fun i => abs_realPhi_le P i)
    (c := realCoef (ampCoef hP b)) (fun i => realCoef_temperate hcT i)
    (B := fun i => coefBound P G₁ L i.1)
    (fun i x => abs_realCoef_le (norm_ampCoef_le hP H D h₀ hL hsupp) i x) A
    (B' := fun i => ampConst P * G₁ * (wt i.1.1 * wt i.1.2))
    (abs_fderiv_realCoef_le (differentiable_ampCoef hP H) (norm_fderiv_ampCoef_le hP H D))
    hC₁ (abs_gradAmp_realIdx_le (differentiable_ampCoef hP H) P S
      (norm_sum_fderiv_ampCoef_le hP H D S)) ha₀ hA j u ψ
  refine key.trans ?_
  have hsum := sum_coefBound_le P G₁ L hM S
  have hY : weakConst lam κm K a₀ (ampConst P * G₁ * wtSum ^ 2) (realIdx S)
      (fun i => coefBound P G₁ L i.1) ≤ seriesC₁ lam κm K a₀ P G₁ L := by
    unfold weakConst seriesC₁
    have : 0 ≤ 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) := by positivity
    have := mul_le_mul_of_nonneg_left hsum this
    linarith
  gcongr

include hcT in
/-- The truncations are symmetric. -/
theorem truncSymL2_symm (S : Finset (ℤ × ℤ)) (u w : L2) :
    ⟪truncSymL2 hP h H D h₀ hL hsupp hcT A S u, w⟫ =
      ⟪u, truncSymL2 hP h H D h₀ hL hsupp hcT A S w⟫ :=
  inner_factSymL2 _ _ _ _ _ _ _ u w

include hcT in
/-- **The diagonal limit** (from #1575's dominated convergence): on Schwartz `f`,
`⟨f, R_S f⟩ → ampForm(Re b) f`, the form of the symmetric part of `N_{Re b}`. -/
theorem tendsto_inner_truncSymL2 (hχ : ∀ s, P ≤ |s| → χ s = 0)
    (hconv : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s))
    (f : 𝓢(E3, ℂ)) :
    Tendsto (fun S => ⟪f.toLp 2, truncSymL2 hP h H D h₀ hL hsupp hcT A S (f.toLp 2)⟫) atTop
      (𝓝 (ampForm A lam κ χ (fun x θ s => (b x θ s).re) f)) := by
  have hc := continuous_realAmp hP hcT
  have hb := abs_realAmp_le hP H D h₀ hL hsupp
  have hl : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      Tendsto (fun S => realAmp hP b S x θ s) atTop (𝓝 (b x θ s).re) :=
    fun x θ s hθ hs => tendsto_realAmp hP (hconv x θ s hθ hs)
  have hT1 := tendsto_integral_conj_amp h A hχ hc hb hl
    (y := fun x _ => x) continuous_fst f
  have hT2 := tendsto_integral_conj_amp h A hχ hc hb hl
    (y := fun x p => x + p.2.2 • anisoDir A p.1 p.2.1) (continuous_shift2 A) f
  have hT : Tendsto (fun S => ampForm A lam κ χ (realAmp hP b S) f) atTop
      (𝓝 (ampForm A lam κ χ (fun x θ s => (b x θ s).re) f)) := by
    unfold ampForm ampOp adjAmpOp
    exact tendsto_const_nhds.mul (hT1.add hT2)
  refine hT.congr fun S => ?_
  rw [inner_truncSymL2_eq hP h H D h₀ hL hsupp hcT A S f]

variable (hχ : ∀ s, P ≤ |s| → χ s = 0)
  (hconv : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
    HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s))

/-- **The `L²` realization of the symmetric part of `N_{Re b}`**: the weak-operator limit of
#1575's truncations `R_S`. -/
def seriesOp : L2 →L[ℂ] L2 :=
  limL2 (l := atTop) (fun S => truncSymL2 hP h H D h₀ hL hsupp hcT A S)
    (seriesC₀_nonneg H hL) (norm_truncSymL2_le' hP h H D h₀ hL hsupp hcT A)
    fun f => ⟨_, tendsto_inner_truncSymL2 hP h H D h₀ hL hsupp hcT A hχ hconv f⟩

/-- **Identification.** On Schwartz `f`, the form of `seriesOp` is #1575's
`ampForm (Re b) f = ½(⟨f, N_{Re b} f⟩ + ⟨f, N_{Re b}* f⟩)`. -/
theorem inner_seriesOp (f : 𝓢(E3, ℂ)) :
    ⟪f.toLp 2, seriesOp hP h H D h₀ hL hsupp hcT A hχ hconv (f.toLp 2)⟫ =
      ampForm A lam κ χ (fun x θ s => (b x θ s).re) f :=
  tendsto_nhds_unique (tendsto_inner_limL2 _ _ _ _ f)
    (tendsto_inner_truncSymL2 hP h H D h₀ hL hsupp hcT A hχ hconv f)

/-- **Headline (BR-12f-2).** The `L²` realization of the symmetric part of `N_{Re b}` satisfies
#1577's `RemainderBound` (it is its own adjoint), with `ε = √(C₀² + 3 C₁²/4)`, `C₀, C₁` the
`S`-uniform constants of #1575. -/
theorem series_remainderBound {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) :
    RemainderBound (seriesOp hP h H D h₀ hL hsupp hcT A hχ hconv).toLinearMap
      (seriesOp hP h H D h₀ hL hsupp hcT A hχ hconv).toLinearMap
      √(seriesC₀ lam P G₁ L κ χ ^ 2 + 3 * seriesC₁ lam κm K a₀ P G₁ L ^ 2 / 4) :=
  remainderBound_limL2 _ _ _ _ (truncSymL2_symm hP h H D h₀ hL hsupp hcT A)
    (seriesC₁_nonneg H hL a₀) fun S j u ψ =>
      weak_truncSymL2_le hP h H D h₀ hL hsupp hcT A ha₀ hA S j u ψ

end Series

end MathlibExt.Analysis.Scattering.SeriesOpRemainderBound3D
