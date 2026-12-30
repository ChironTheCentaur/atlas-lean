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
# #1575's series operators satisfy the remainder hypothesis (PARTIAL)

W1: weak-operator limits of uniformly bounded symmetric operators.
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

end MathlibExt.Analysis.Scattering.SeriesOpRemainderBound3D
