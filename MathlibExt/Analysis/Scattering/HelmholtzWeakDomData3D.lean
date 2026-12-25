/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D

/-!
# Weak boundary data at wavenumber `k` on a fixed domain `Ω` (3D)

Rung R5a of the `k`-explicit Helmholtz/Schrödinger stability line. This is R2's
(`HelmholtzWeakBoxData3D`) variational framework with the box `Q_L(b)` replaced by an arbitrary
set `Ω ⊆ ℝ³`; weak derivatives are taken along a fixed orthonormal frame `b` (any frame: the
`H¹` norm and the form do not depend on it, see `HelmholtzFixedDomainStability3D`). The
definitions and proofs are R2's, generalized; nothing about the box geometry is used.

* `DomH1`, `domH1Norm`, `domFormRaw`, `domForm`, `IsDomTest`, `IsDomWeakSol`, `IsDomH10`,
  `HasDomDataDistLe`: weak `H¹(Ω)`, the bilinear Helmholtz form, weak solutions, `H¹₀(Ω)`, and the
  weak Cauchy-data distance at wavenumber `k` on `Ω` (no resonance assumption).
* `alessandrini_dom_of_dataDist`: `‖∫_Ω (q₁ − q₂) u₁ u₂‖ ≤ δ ‖u₁‖_{H¹(Ω)} ‖u₂‖_{H¹(Ω)}`.
* `hasDomDataDistLe_self`: equal potentials have distance `0` (the hypothesis is consistent).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D

/-! ### Section 1: weak `H¹` on the domain, the form, weak solutions, `H¹₀` -/

section Defs

variable (b : OrthonormalBasis (Fin 3) ℝ R3) (Ω : Set R3)

/-- Lebesgue measure restricted to the domain `Ω`. -/
abbrev domMeasure : Measure R3 := (volume : Measure R3).restrict (Ω)

/-- A **weak `H¹(Ω)` representative** (derivatives along the frame `b`): a function `u` with
weak frame derivatives
`D j = ∂_{b j} u` (tested on `C¹` functions with compact support in the domain), all in `L²(Q)`. -/
structure DomH1 where
  /-- the function -/
  u : R3 → ℂ
  /-- its weak derivative along `b j` -/
  D : Fin 3 → R3 → ℂ
  memLp_u : MemLp u 2 (domMeasure Ω)
  memLp_D : ∀ j, MemLp (D j) 2 (domMeasure Ω)
  weakDeriv : ∀ j, ∀ {φ : R3 → ℂ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → ∫ x, u x * fderiv ℝ φ x (b j) = -∫ x, D j x * φ x

/-- The `H¹(Q)` norm of a representative, `(‖u‖₂² + ∑ⱼ ‖∂_{b j} u‖₂²)^{1/2}`. -/
def domH1Norm {b : OrthonormalBasis (Fin 3) ℝ R3} {Ω : Set R3} (v : DomH1 b Ω) : ℝ :=
  Real.sqrt ((eLpNorm v.u 2 (domMeasure Ω)).toReal ^ 2 +
    ∑ j : Fin 3, (eLpNorm (v.D j) 2 (domMeasure Ω)).toReal ^ 2)

/-- The bilinear Helmholtz form on raw pairs (function, frame gradient):
`∑ⱼ ∫_Q Dv j Dw j − ∫_Q (k² + q) v w`. No complex conjugate. -/
def domFormRaw (k : ℝ) (q : R3 → ℂ) (v : R3 → ℂ) (Dv : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Dw : Fin 3 → R3 → ℂ) : ℂ :=
  (∑ j : Fin 3, ∫ x in Ω, Dv j x * Dw j x) -
    ∫ x in Ω, ((k : ℂ) ^ 2 + q x) * v x * w x

/-- The form `B_{k,q}(v, w)` on weak `H¹` representatives. -/
def domForm (k : ℝ) (q : R3 → ℂ) (v w : DomH1 b Ω) : ℂ :=
  domFormRaw Ω k q v.u v.D w.u w.D

/-- `C²` test functions with compact support in the domain. -/
def IsDomTest (φ : R3 → ℂ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `v` is a **weak solution** of `Δu + (k² + q) u = 0` in `Q`: `B_{k,q}(v, φ) = 0` for all
tests. -/
def IsDomWeakSol (k : ℝ) (q : R3 → ℂ) (v : DomH1 b Ω) : Prop :=
  ∀ {φ : R3 → ℂ}, IsDomTest Ω φ →
    domFormRaw Ω k q v.u v.D φ (fun j x => fderiv ℝ φ x (b j)) = 0

/-- `(w, Dw)` lies in `H¹₀(Q)`: it is the `H¹(Q)` limit of domain tests. -/
def IsDomH10 (w : R3 → ℂ) (Dw : Fin 3 → R3 → ℂ) : Prop :=
  ∃ φ : ℕ → R3 → ℂ, (∀ n, IsDomTest Ω (φ n)) ∧
    Tendsto (fun n => eLpNorm (φ n - w) 2 (domMeasure Ω)) atTop (𝓝 0) ∧
    ∀ j, Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (φ n) x (b j)) - Dw j) 2
      (domMeasure Ω)) atTop (𝓝 0)

/-- **Weak Cauchy-data distance at most `δ` at wavenumber `k`.** Every weak solution `u₁` for `q₁`
has a weak solution `v₂` for `q₂` with the same Dirichlet data (`u₁ − v₂ ∈ H¹₀`), whose Neumann
data `B_{k,q₂}(v₂, ·)` is within `δ ‖u₁‖ ‖g‖` of `B_{k,q₁}(u₁, ·)` on every weak solution `g` for
`q₂`. No non-resonance assumption: `k²` may be a Dirichlet eigenvalue. -/
def HasDomDataDistLe (k : ℝ) (q₁ q₂ : R3 → ℂ) (δ : ℝ) : Prop :=
  ∀ u₁ : DomH1 b Ω, IsDomWeakSol b Ω k q₁ u₁ →
    ∃ v₂ : DomH1 b Ω, IsDomWeakSol b Ω k q₂ v₂ ∧ IsDomH10 b Ω (u₁.u - v₂.u) (u₁.D - v₂.D) ∧
      ∀ g : DomH1 b Ω, IsDomWeakSol b Ω k q₂ g →
        ‖domForm b Ω k q₂ v₂ g - domForm b Ω k q₁ u₁ g‖ ≤ δ * domH1Norm u₁ * domH1Norm g


end Defs

/-! ### Section 2: analytic lemmas -/

section Analytic

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {Ω : Set R3}

/-- Products of two `L²(Q)` functions are integrable on `Q`. -/
theorem dom_integrableOn_mul_of_memLp {f g : R3 → ℂ} (hf : MemLp f 2 (domMeasure Ω))
    (hg : MemLp g 2 (domMeasure Ω)) : IntegrableOn (fun x => f x * g x) (Ω) :=
  hf.integrable_mul hg

/-- A bounded measurable multiplier keeps `L²(Q)`. -/
theorem dom_memLp_mul_bounded {a f : R3 → ℂ} {M : ℝ} (ha : AEStronglyMeasurable a (domMeasure Ω))
    (haM : ∀ᵐ x ∂(domMeasure Ω), ‖a x‖ ≤ M) (hf : MemLp f 2 (domMeasure Ω)) :
    MemLp (fun x => a x * f x) 2 (domMeasure Ω) :=
  memLp_mul_of_bound hf ha haM

/-- `C¹` functions with compact support, and their frame derivatives, are in `L²(Q)`. -/
theorem dom_memLp_of_contDiff_one {φ : R3 → ℂ} (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ) :
    MemLp φ 2 (domMeasure Ω) :=
  (h1.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure R3)) h2).restrict _

theorem dom_memLp_fderiv_of_contDiff_one {φ : R3 → ℂ} (h1 : ContDiff ℝ 1 φ)
    (h2 : HasCompactSupport φ) (j : Fin 3) :
    MemLp (fun x => fderiv ℝ φ x (b j)) 2 (domMeasure Ω) := by
  have hc : Continuous fun x => fderiv ℝ φ x (b j) :=
    (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ φ x (b j) :=
    (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun T : R3 →L[ℝ] ℂ => T (b j)) (by simp)
  exact (hc.memLp_of_hasCompactSupport (μ := (volume : Measure R3)) hcs).restrict _

theorem dom_eq_zero_of_tsupport_subset {φ : R3 → ℂ} (h3 : tsupport φ ⊆ Ω) {x : R3}
    (hx : x ∉ Ω) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (h3 h)

theorem dom_fderiv_eq_zero_of_tsupport_subset {φ : R3 → ℂ} (h3 : tsupport φ ⊆ Ω) {x : R3}
    (hx : x ∉ Ω) (v : R3) : fderiv ℝ φ x v = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (h3 (support_fderiv_subset ℝ h))
  simp [this]

theorem IsDomTest.memLp {φ : R3 → ℂ} (hφ : IsDomTest Ω φ) :
    MemLp φ 2 (domMeasure Ω) :=
  dom_memLp_of_contDiff_one (hφ.1.of_le (by norm_num)) hφ.2.1

theorem IsDomTest.memLp_fderiv {φ : R3 → ℂ} (hφ : IsDomTest Ω φ) (j : Fin 3) :
    MemLp (fun x => fderiv ℝ φ x (b j)) 2 (domMeasure Ω) :=
  dom_memLp_fderiv_of_contDiff_one (hφ.1.of_le (by norm_num)) hφ.2.1 j

/-- `L²` convergence of the second factor passes to the integral of the product. -/
theorem dom_tendsto_setIntegral_mul {f g : R3 → ℂ} {G : ℕ → R3 → ℂ}
    (hf : MemLp f 2 (domMeasure Ω)) (hG : ∀ n, MemLp (G n) 2 (domMeasure Ω))
    (hlim : Tendsto (fun n => eLpNorm (G n - g) 2 (domMeasure Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, f x * G n x) atTop
      (𝓝 (∫ x in Ω, f x * g x)) := by
  refine tendsto_integral_of_L1' (fun x => f x * g x)
    (Eventually.of_forall fun n => hf.integrable_mul (hG n)) ?_
  have hle : ∀ n, eLpNorm ((fun x => f x * G n x) - fun x => f x * g x) 1 (domMeasure Ω) ≤
      eLpNorm f 2 (domMeasure Ω) * eLpNorm (G n - g) 2 (domMeasure Ω) := fun n => by
    have heq : ((fun x => f x * G n x) - fun x => f x * g x) = f • (G n - g) := by
      funext x; simp [mul_sub]
    rw [heq]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (by norm_num)
  have h0 : Tendsto (fun n => eLpNorm f 2 (domMeasure Ω) * eLpNorm (G n - g) 2
      (domMeasure Ω)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hf.eLpNorm_lt_top.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => bot_le) hle

end Analytic

/-! ### Section 3: weak solutions annihilate `H¹₀`; Alessandrini with data error -/

section Alessandrini

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {Ω : Set R3}

/-- A potential that is bounded and measurable on the domain. -/
def DomBounded (Ω : Set R3) (q : R3 → ℂ) : Prop :=
  AEStronglyMeasurable q (domMeasure Ω) ∧ ∃ M : ℝ, ∀ᵐ x ∂(domMeasure Ω), ‖q x‖ ≤ M

theorem dom_memLp_potential_mul {k : ℝ} {q f : R3 → ℂ} (hq : DomBounded Ω q)
    (hf : MemLp f 2 (domMeasure Ω)) :
    MemLp (fun x => ((k : ℂ) ^ 2 + q x) * f x) 2 (domMeasure Ω) := by
  obtain ⟨hqm, M, hM⟩ := hq
  refine dom_memLp_mul_bounded (M := ‖(k : ℂ) ^ 2‖ + M) (aestronglyMeasurable_const.add hqm) ?_ hf
  filter_upwards [hM] with x hx
  exact (norm_add_le _ _).trans (by linarith)

/-- **A weak solution annihilates `H¹₀(Q)`.** If `v` solves `Δu + (k² + q)u = 0` weakly and
`(w, Dw) ∈ H¹₀(Q)`, then `B_{k,q}(v, (w, Dw)) = 0`. -/
theorem domFormRaw_eq_zero_of_isDomH10 {k : ℝ} {q : R3 → ℂ} (hq : DomBounded Ω q)
    {v : DomH1 b Ω} (hv : IsDomWeakSol b Ω k q v) {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (h0 : IsDomH10 b Ω w Dw) : domFormRaw Ω k q v.u v.D w Dw = 0 := by
  obtain ⟨φ, hφ, hlim, hDlim⟩ := h0
  have hpv := dom_memLp_potential_mul (k := k) hq v.memLp_u
  have hT : Tendsto (fun n => domFormRaw Ω k q v.u v.D (φ n) (fun j x => fderiv ℝ (φ n) x (b j)))
      atTop (𝓝 (domFormRaw Ω k q v.u v.D w Dw)) := by
    unfold domFormRaw
    refine Tendsto.sub (tendsto_finsetSum _ fun j _ => ?_) ?_
    · exact dom_tendsto_setIntegral_mul (v.memLp_D j) (fun n => (hφ n).memLp_fderiv j)
        (hDlim j)
    · have := dom_tendsto_setIntegral_mul hpv (fun n => (hφ n).memLp) hlim
      simpa only [mul_assoc] using this
  have hz : (fun n => domFormRaw Ω k q v.u v.D (φ n) (fun j x => fderiv ℝ (φ n) x (b j))) =
      fun _ => 0 := funext fun n => hv (hφ n)
  rw [hz] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

/-- `B_{k,q₂}(v, w) − B_{k,q₁}(v, w) = ∫_Q (q₁ − q₂) v w`. -/
theorem domForm_sub_domForm {k : ℝ} {q₁ q₂ : R3 → ℂ} (hq₁ : DomBounded Ω q₁)
    (hq₂ : DomBounded Ω q₂) (v w : DomH1 b Ω) :
    domForm b Ω k q₂ v w - domForm b Ω k q₁ v w =
      ∫ x in Ω, (q₁ x - q₂ x) * v.u x * w.u x := by
  have i1 := dom_integrableOn_mul_of_memLp (dom_memLp_potential_mul (k := k) hq₁ v.memLp_u)
    w.memLp_u
  have i2 := dom_integrableOn_mul_of_memLp (dom_memLp_potential_mul (k := k) hq₂ v.memLp_u)
    w.memLp_u
  unfold domForm domFormRaw
  rw [sub_sub_sub_cancel_left, ← integral_sub i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- Linearity of the raw form in the first pair, for a fixed `DomH1` second argument. -/
theorem domFormRaw_sub_left {k : ℝ} {q : R3 → ℂ} (hq : DomBounded Ω q) (v₁ v₂ g : DomH1 b Ω) :
    domForm b Ω k q v₁ g - domForm b Ω k q v₂ g =
      domFormRaw Ω k q (v₁.u - v₂.u) (v₁.D - v₂.D) g.u g.D := by
  have hD : ∀ (v : DomH1 b Ω) j, IntegrableOn (fun x => v.D j x * g.D j x) (Ω) :=
    fun v j => dom_integrableOn_mul_of_memLp (v.memLp_D j) (g.memLp_D j)
  have hP : ∀ v : DomH1 b Ω, IntegrableOn (fun x => ((k : ℂ) ^ 2 + q x) * v.u x * g.u x)
      (Ω) := fun v =>
    dom_integrableOn_mul_of_memLp (dom_memLp_potential_mul (k := k) hq v.memLp_u) g.memLp_u
  unfold domForm domFormRaw
  have hsum : (∑ j : Fin 3, ∫ x in Ω, v₁.D j x * g.D j x) -
      ∑ j : Fin 3, ∫ x in Ω, v₂.D j x * g.D j x =
      ∑ j : Fin 3, ∫ x in Ω, (v₁.D - v₂.D) j x * g.D j x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_sub (hD v₁ j) (hD v₂ j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hpot : (∫ x in Ω, ((k : ℂ) ^ 2 + q x) * v₁.u x * g.u x) -
      ∫ x in Ω, ((k : ℂ) ^ 2 + q x) * v₂.u x * g.u x =
      ∫ x in Ω, ((k : ℂ) ^ 2 + q x) * (v₁.u - v₂.u) x * g.u x := by
    rw [← integral_sub (hP v₁) (hP v₂)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  rw [← hsum, ← hpot]
  ring

/-- Symmetry of the raw form (the form is bilinear without conjugate). -/
theorem domFormRaw_comm (k : ℝ) (q : R3 → ℂ) (v : R3 → ℂ) (Dv : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Dw : Fin 3 → R3 → ℂ) :
    domFormRaw Ω k q v Dv w Dw = domFormRaw Ω k q w Dw v Dv := by
  unfold domFormRaw
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring

/-- **Alessandrini's identity with data error (R2 headline).** If the weak Cauchy data of `q₁`
and `q₂` at wavenumber `k` are `δ`-close (`HasDomDataDistLe`), then for every weak solution `u₁`
for `q₁` and every weak solution `u₂` for `q₂`,

  `‖∫_Q (q₁ − q₂) u₁ u₂‖ ≤ δ ‖u₁‖_{H¹(Q)} ‖u₂‖_{H¹(Q)}`.

No assumption on resonances: `k²` may be a Dirichlet eigenvalue for `q₁` or `q₂`. -/
theorem alessandrini_dom_of_dataDist {k δ : ℝ} {q₁ q₂ : R3 → ℂ} (hq₁ : DomBounded Ω q₁)
    (hq₂ : DomBounded Ω q₂) (hdata : HasDomDataDistLe b Ω k q₁ q₂ δ)
    {u₁ u₂ : DomH1 b Ω} (hu₁ : IsDomWeakSol b Ω k q₁ u₁) (hu₂ : IsDomWeakSol b Ω k q₂ u₂) :
    ‖∫ x in Ω, (q₁ x - q₂ x) * u₁.u x * u₂.u x‖ ≤
      δ * domH1Norm u₁ * domH1Norm u₂ := by
  obtain ⟨v₂, -, h0, hclose⟩ := hdata u₁ hu₁
  -- `B_{q₂}(u₁ − v₂, u₂) = B_{q₂}(u₂, u₁ − v₂) = 0`
  have hzero : domFormRaw Ω k q₂ (u₁.u - v₂.u) (u₁.D - v₂.D) u₂.u u₂.D = 0 := by
    rw [domFormRaw_comm]
    exact domFormRaw_eq_zero_of_isDomH10 hq₂ hu₂ h0
  have hsplit : domForm b Ω k q₂ u₁ u₂ = domForm b Ω k q₂ v₂ u₂ := by
    have := domFormRaw_sub_left (k := k) hq₂ u₁ v₂ u₂
    rw [hzero, sub_eq_zero] at this
    exact this
  rw [← domForm_sub_domForm hq₁ hq₂, hsplit]
  exact hclose u₂ hu₂

/-- `H¹₀` contains the zero pair. -/
theorem isDomH10_zero : IsDomH10 b Ω 0 0 :=
  ⟨fun _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
    by simp, fun j => by simp⟩

/-- **The data hypothesis is consistent, at every `k`:** equal potentials have weak Cauchy-data
distance `0`, whether or not `k²` is a Dirichlet eigenvalue. -/
theorem hasDomDataDistLe_self (k : ℝ) (q : R3 → ℂ) : HasDomDataDistLe b Ω k q q 0 := by
  intro u₁ hu₁
  refine ⟨u₁, hu₁, ?_, fun g _ => by simp⟩
  have h1 : u₁.u - u₁.u = 0 := sub_self _
  have h2 : u₁.D - u₁.D = 0 := sub_self _
  rw [h1, h2]
  exact isDomH10_zero

/-- Monotonicity of the data distance in `δ` (nonnegative norms). -/
theorem HasDomDataDistLe.mono {k δ δ' : ℝ} {q₁ q₂ : R3 → ℂ} (h : HasDomDataDistLe b Ω k q₁ q₂ δ)
    (hδ : δ ≤ δ') : HasDomDataDistLe b Ω k q₁ q₂ δ' := by
  intro u₁ hu₁
  obtain ⟨v₂, hv₂, h0, hc⟩ := h u₁ hu₁
  refine ⟨v₂, hv₂, h0, fun g hg => (hc g hg).trans ?_⟩
  have h1 : 0 ≤ domH1Norm u₁ := Real.sqrt_nonneg _
  have h2 : 0 ≤ domH1Norm g := Real.sqrt_nonneg _
  gcongr

/-- `H¹₀` is closed under subtraction. -/
theorem IsDomH10.sub {w w' : R3 → ℂ} {Dw Dw' : Fin 3 → R3 → ℂ}
    (h : IsDomH10 b Ω w Dw) (h' : IsDomH10 b Ω w' Dw') : IsDomH10 b Ω (w - w') (Dw - Dw') := by
  obtain ⟨φ, hφ, hl, hDl⟩ := h
  obtain ⟨φ', hφ', hl', hDl'⟩ := h'
  refine ⟨fun n => φ n - φ' n, fun n => ⟨(hφ n).1.sub (hφ' n).1, (hφ n).2.1.sub (hφ' n).2.1,
    (tsupport_sub _ _).trans (union_subset (hφ n).2.2 (hφ' n).2.2)⟩, ?_, fun j => ?_⟩
  · have hle : ∀ n, eLpNorm ((φ n - φ' n) - (w - w')) 2 (domMeasure Ω) ≤
        eLpNorm (φ n - w) 2 (domMeasure Ω) + eLpNorm (φ' n - w') 2 (domMeasure Ω) := by
      intro n
      have heq : (φ n - φ' n) - (w - w') = (φ n - w) - (φ' n - w') := by abel
      rw [heq]
      exact eLpNorm_sub_le (by norm_num)
    have h0 := hl.add hl'
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => bot_le) hle
  · have hle : ∀ n, eLpNorm ((fun x => fderiv ℝ (φ n - φ' n) x (b j)) - (Dw - Dw') j) 2
          (domMeasure Ω) ≤
        eLpNorm ((fun x => fderiv ℝ (φ n) x (b j)) - Dw j) 2 (domMeasure Ω) +
          eLpNorm ((fun x => fderiv ℝ (φ' n) x (b j)) - Dw' j) 2 (domMeasure Ω) := by
      intro n
      have hd : ∀ x, fderiv ℝ (φ n - φ' n) x = fderiv ℝ (φ n) x - fderiv ℝ (φ' n) x := fun x =>
        fderiv_sub (((hφ n).1.differentiable (by norm_num)) x)
          (((hφ' n).1.differentiable (by norm_num)) x)
      have heq : (fun x => fderiv ℝ (φ n - φ' n) x (b j)) - (Dw - Dw') j =
          ((fun x => fderiv ℝ (φ n) x (b j)) - Dw j) -
            ((fun x => fderiv ℝ (φ' n) x (b j)) - Dw' j) := by
        funext x; simp only [Pi.sub_apply, hd, FunLike.coe_sub]; ring
      rw [heq]
      exact eLpNorm_sub_le (by norm_num)
    have h0 := (hDl j).add (hDl' j)
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => bot_le) hle

/-- A function in `L²(Q)` times a domain test (or its frame derivative) is integrable on `ℝ³`. -/
theorem dom_integrable_mul_of_vanish {f g : R3 → ℂ} (hf : MemLp f 2 (domMeasure Ω))
    (hg : MemLp g 2 (domMeasure Ω)) (hg0 : ∀ x, x ∉ Ω → g x = 0) :
    Integrable fun x => f x * g x :=
  (dom_integrableOn_mul_of_memLp hf hg).integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [hg0 x hx]

theorem IsDomTest.eq_zero {φ : R3 → ℂ} (hφ : IsDomTest Ω φ) {x : R3} (hx : x ∉ Ω) :
    φ x = 0 :=
  dom_eq_zero_of_tsupport_subset hφ.2.2 hx

theorem IsDomTest.fderiv_eq_zero {φ : R3 → ℂ} (hφ : IsDomTest Ω φ) {x : R3}
    (hx : x ∉ Ω) (v : R3) : fderiv ℝ φ x v = 0 :=
  dom_fderiv_eq_zero_of_tsupport_subset hφ.2.2 hx v

/-- For a domain test, set integrals over the domain of `F φ` and `F ∂_{b j} φ` are whole-space
ones. -/
theorem IsDomTest.setIntegral_mul {φ : R3 → ℂ} (hφ : IsDomTest Ω φ) (F : R3 → ℂ) :
    ∫ x in Ω, F x * φ x = ∫ x, F x * φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hφ.eq_zero hx]

theorem IsDomTest.setIntegral_mul_fderiv {φ : R3 → ℂ} (hφ : IsDomTest Ω φ) (F : R3 → ℂ)
    (j : Fin 3) :
    ∫ x in Ω, F x * fderiv ℝ φ x (b j) = ∫ x, F x * fderiv ℝ φ x (b j) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [hφ.fderiv_eq_zero hx]


end Alessandrini

end MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D
