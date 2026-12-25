/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D

/-!
# Weak boundary data at wavenumber `k` on a box, and Alessandrini's identity with data error (3D)

Rung R2 of the `k`-explicit Helmholtz/Schrödinger stability line
(plan: `helmholtz-incr-stab-3d/PLAN.md` §3). Everything is variational: no traces are taken.

On the box `Q = Q_L(b)` we work with **weak `H¹` representatives** `v = (u, D)`
(`BoxH1`): `u` and its frame derivatives `D j = ∂_{b j} u` (in the weak sense) are in `L²(Q)`.
For a potential `q` and wavenumber `k ≥ 0` the bilinear (no conjugate) form is

  `B_{k,q}(v, w) = ∑ⱼ ∫_Q D_v j · D_w j − ∫_Q (k² + q) u_v u_w`,

and `v` is a **weak solution** of `Δu + (k² + q) u = 0` in `Q` (`IsBoxWeakSol`) when
`B_{k,q}(v, φ) = 0` for every `C²` test `φ` with compact support in `Q`. `IsBoxH10 w Dw` says
`(w, Dw)` is an `H¹`-limit of such tests (zero Dirichlet data, without traces).

## Boundary data and resonances

The data are the **weak Cauchy data** at wavenumber `k`: the Dirichlet data of `v` is its class
modulo `H¹₀`, and its Neumann data is the functional `g ↦ B_{k,q}(v, g)`. `HasBoxDataDistLe`
says that the Cauchy data of `q₁` and `q₂` are `δ`-close: every weak solution `u₁` for `q₁` has a
partner `v₂` for `q₂` with the same Dirichlet data (`u₁ − v₂ ∈ H¹₀`) whose Neumann data is within
`δ ‖u₁‖_{H¹} ‖g‖_{H¹}` of that of `u₁`, tested on every weak solution `g` for `q₂`.

**No assumption on resonances is made**: `k²` may be a Dirichlet eigenvalue of `−Δ − q`. This is the
Cauchy-data formulation (as in Isakov 2011 and INUW 2014, who also measure `dist(C_{q₁}, C_{q₂})`).
When `k²` is *not* a Dirichlet eigenvalue for `q₂` (`BoxNoDirichletEigenvalue`), the partner is
unique (`partner_unique`), so the Neumann data is a function of the Dirichlet data: this is the
weak DtN map `Λ_{q₂}`, and a DtN operator-norm distance `‖Λ₁ − Λ₂‖_{H^{1/2} → H^{-1/2}} ≤ δ'`
gives `HasBoxDataDistLe` with `δ = C_tr² δ'` (trace constant). That last implication, and the
existence half of Dirichlet well-posedness (Fredholm), are NOT proved here.

## Main results

* `boxFormRaw_eq_zero_of_isBoxH10`: a weak solution annihilates `H¹₀` (limit of tests).
* `alessandrini_box_of_dataDist`: **Alessandrini with data error**, for any weak solutions
  `u₁` (for `q₁`) and `u₂` (for `q₂`): `‖∫_Q (q₁ − q₂) u₁ u₂‖ ≤ δ ‖u₁‖_{H¹} ‖u₂‖_{H¹}`.
* `hasBoxDataDistLe_self`: the data hypothesis holds for `q₁ = q₂`, `δ = 0`, at every `k`
  (including resonant `k`), so it is not contradictory.
* `cgoBoxH1`, `isBoxWeakSol_cgoWaveR`: the torus CGO wave of R1 is a weak `H¹(Q)` solution for
  `q = k² 1_X η`.
* `cgo_alessandrini_box_of_dataDist`: the identity with error for two CGO waves (input to R3).
* `cgo_alessandrini_hyps_consistent`: all hypotheses of the CGO statement hold together.

Scope: a step toward log stability explicit in `k`; it says nothing about increasing stability.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D

/-! ### Section 1: weak `H¹` on the box, the form, weak solutions, `H¹₀` -/

section Defs

variable (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)

/-- Lebesgue measure restricted to the box `Q_L(b)`. -/
abbrev boxMeasure : Measure R3 := (volume : Measure R3).restrict (boxSet b L)

/-- A **weak `H¹(Q_L(b))` representative**: a function `u` with weak frame derivatives
`D j = ∂_{b j} u` (tested on `C¹` functions with compact support in the box), all in `L²(Q)`. -/
structure BoxH1 where
  /-- the function -/
  u : R3 → ℂ
  /-- its weak derivative along `b j` -/
  D : Fin 3 → R3 → ℂ
  memLp_u : MemLp u 2 (boxMeasure b L)
  memLp_D : ∀ j, MemLp (D j) 2 (boxMeasure b L)
  weakDeriv : ∀ j, ∀ {φ : R3 → ℂ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ boxSet b L → ∫ x, u x * fderiv ℝ φ x (b j) = -∫ x, D j x * φ x

/-- The `H¹(Q)` norm of a representative, `(‖u‖₂² + ∑ⱼ ‖∂_{b j} u‖₂²)^{1/2}`. -/
def boxH1Norm {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (v : BoxH1 b L) : ℝ :=
  Real.sqrt ((eLpNorm v.u 2 (boxMeasure b L)).toReal ^ 2 +
    ∑ j : Fin 3, (eLpNorm (v.D j) 2 (boxMeasure b L)).toReal ^ 2)

/-- The bilinear Helmholtz form on raw pairs (function, frame gradient):
`∑ⱼ ∫_Q Dv j Dw j − ∫_Q (k² + q) v w`. No complex conjugate. -/
def boxFormRaw (k : ℝ) (q : R3 → ℂ) (v : R3 → ℂ) (Dv : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Dw : Fin 3 → R3 → ℂ) : ℂ :=
  (∑ j : Fin 3, ∫ x in boxSet b L, Dv j x * Dw j x) -
    ∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * v x * w x

/-- The form `B_{k,q}(v, w)` on weak `H¹` representatives. -/
def boxForm (k : ℝ) (q : R3 → ℂ) (v w : BoxH1 b L) : ℂ :=
  boxFormRaw b L k q v.u v.D w.u w.D

/-- `C²` test functions with compact support in the box. -/
def IsBoxTest (φ : R3 → ℂ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ boxSet b L

/-- `v` is a **weak solution** of `Δu + (k² + q) u = 0` in `Q`: `B_{k,q}(v, φ) = 0` for all
tests. -/
def IsBoxWeakSol (k : ℝ) (q : R3 → ℂ) (v : BoxH1 b L) : Prop :=
  ∀ {φ : R3 → ℂ}, IsBoxTest b L φ →
    boxFormRaw b L k q v.u v.D φ (fun j x => fderiv ℝ φ x (b j)) = 0

/-- `(w, Dw)` lies in `H¹₀(Q)`: it is the `H¹(Q)` limit of box tests. -/
def IsBoxH10 (w : R3 → ℂ) (Dw : Fin 3 → R3 → ℂ) : Prop :=
  ∃ φ : ℕ → R3 → ℂ, (∀ n, IsBoxTest b L (φ n)) ∧
    Tendsto (fun n => eLpNorm (φ n - w) 2 (boxMeasure b L)) atTop (𝓝 0) ∧
    ∀ j, Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (φ n) x (b j)) - Dw j) 2
      (boxMeasure b L)) atTop (𝓝 0)

/-- **Weak Cauchy-data distance at most `δ` at wavenumber `k`.** Every weak solution `u₁` for `q₁`
has a weak solution `v₂` for `q₂` with the same Dirichlet data (`u₁ − v₂ ∈ H¹₀`), whose Neumann
data `B_{k,q₂}(v₂, ·)` is within `δ ‖u₁‖ ‖g‖` of `B_{k,q₁}(u₁, ·)` on every weak solution `g` for
`q₂`. No non-resonance assumption: `k²` may be a Dirichlet eigenvalue. -/
def HasBoxDataDistLe (k : ℝ) (q₁ q₂ : R3 → ℂ) (δ : ℝ) : Prop :=
  ∀ u₁ : BoxH1 b L, IsBoxWeakSol b L k q₁ u₁ →
    ∃ v₂ : BoxH1 b L, IsBoxWeakSol b L k q₂ v₂ ∧ IsBoxH10 b L (u₁.u - v₂.u) (u₁.D - v₂.D) ∧
      ∀ g : BoxH1 b L, IsBoxWeakSol b L k q₂ g →
        ‖boxForm b L k q₂ v₂ g - boxForm b L k q₁ u₁ g‖ ≤ δ * boxH1Norm u₁ * boxH1Norm g

/-- `k²` is **not a Dirichlet eigenvalue** of `−Δ − q` on `Q`: the only weak solution in `H¹₀`
is zero (a.e. on `Q`). -/
def BoxNoDirichletEigenvalue (k : ℝ) (q : R3 → ℂ) : Prop :=
  ∀ v : BoxH1 b L, IsBoxWeakSol b L k q v → IsBoxH10 b L v.u v.D →
    v.u =ᵐ[boxMeasure b L] 0

end Defs

/-! ### Section 2: analytic lemmas -/

section Analytic

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}

theorem isFiniteMeasure_boxMeasure (hL : 0 < L) : IsFiniteMeasure (boxMeasure b L) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (boxSet_subset_closedBall (b := b) hL)).trans_lt measure_closedBall_lt_top).ne

/-- Products of two `L²(Q)` functions are integrable on `Q`. -/
theorem integrableOn_mul_of_memLp {f g : R3 → ℂ} (hf : MemLp f 2 (boxMeasure b L))
    (hg : MemLp g 2 (boxMeasure b L)) : IntegrableOn (fun x => f x * g x) (boxSet b L) :=
  hf.integrable_mul hg

/-- A bounded measurable multiplier keeps `L²(Q)`. -/
theorem memLp_mul_bounded {a f : R3 → ℂ} {M : ℝ} (ha : AEStronglyMeasurable a (boxMeasure b L))
    (haM : ∀ᵐ x ∂(boxMeasure b L), ‖a x‖ ≤ M) (hf : MemLp f 2 (boxMeasure b L)) :
    MemLp (fun x => a x * f x) 2 (boxMeasure b L) :=
  memLp_mul_of_bound hf ha haM

/-- `C¹` functions with compact support, and their frame derivatives, are in `L²(Q)`. -/
theorem memLp_of_contDiff_one {φ : R3 → ℂ} (h1 : ContDiff ℝ 1 φ) (h2 : HasCompactSupport φ) :
    MemLp φ 2 (boxMeasure b L) :=
  (h1.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure R3)) h2).restrict _

theorem memLp_fderiv_of_contDiff_one {φ : R3 → ℂ} (h1 : ContDiff ℝ 1 φ)
    (h2 : HasCompactSupport φ) (j : Fin 3) :
    MemLp (fun x => fderiv ℝ φ x (b j)) 2 (boxMeasure b L) := by
  have hc : Continuous fun x => fderiv ℝ φ x (b j) :=
    (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ φ x (b j) :=
    (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun T : R3 →L[ℝ] ℂ => T (b j)) (by simp)
  exact (hc.memLp_of_hasCompactSupport (μ := (volume : Measure R3)) hcs).restrict _

theorem eq_zero_of_tsupport_subset {φ : R3 → ℂ} (h3 : tsupport φ ⊆ boxSet b L) {x : R3}
    (hx : x ∉ boxSet b L) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (h3 h)

theorem fderiv_eq_zero_of_tsupport_subset {φ : R3 → ℂ} (h3 : tsupport φ ⊆ boxSet b L) {x : R3}
    (hx : x ∉ boxSet b L) (v : R3) : fderiv ℝ φ x v = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (h3 (support_fderiv_subset ℝ h))
  simp [this]

theorem IsBoxTest.memLp {φ : R3 → ℂ} (hφ : IsBoxTest b L φ) :
    MemLp φ 2 (boxMeasure b L) :=
  memLp_of_contDiff_one (hφ.1.of_le (by norm_num)) hφ.2.1

theorem IsBoxTest.memLp_fderiv {φ : R3 → ℂ} (hφ : IsBoxTest b L φ) (j : Fin 3) :
    MemLp (fun x => fderiv ℝ φ x (b j)) 2 (boxMeasure b L) :=
  memLp_fderiv_of_contDiff_one (hφ.1.of_le (by norm_num)) hφ.2.1 j

/-- `L²` convergence of the second factor passes to the integral of the product. -/
theorem tendsto_setIntegral_mul {f g : R3 → ℂ} {G : ℕ → R3 → ℂ}
    (hf : MemLp f 2 (boxMeasure b L)) (hG : ∀ n, MemLp (G n) 2 (boxMeasure b L))
    (hlim : Tendsto (fun n => eLpNorm (G n - g) 2 (boxMeasure b L)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in boxSet b L, f x * G n x) atTop
      (𝓝 (∫ x in boxSet b L, f x * g x)) := by
  refine tendsto_integral_of_L1' (fun x => f x * g x)
    (Eventually.of_forall fun n => hf.integrable_mul (hG n)) ?_
  have hle : ∀ n, eLpNorm ((fun x => f x * G n x) - fun x => f x * g x) 1 (boxMeasure b L) ≤
      eLpNorm f 2 (boxMeasure b L) * eLpNorm (G n - g) 2 (boxMeasure b L) := fun n => by
    have heq : ((fun x => f x * G n x) - fun x => f x * g x) = f • (G n - g) := by
      funext x; simp [mul_sub]
    rw [heq]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (by norm_num)
  have h0 : Tendsto (fun n => eLpNorm f 2 (boxMeasure b L) * eLpNorm (G n - g) 2
      (boxMeasure b L)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hf.eLpNorm_lt_top.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => bot_le) hle

end Analytic

/-! ### Section 3: weak solutions annihilate `H¹₀`; Alessandrini with data error -/

section Alessandrini

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}

/-- A potential that is bounded and measurable on the box. -/
def BoxBounded (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (q : R3 → ℂ) : Prop :=
  AEStronglyMeasurable q (boxMeasure b L) ∧ ∃ M : ℝ, ∀ᵐ x ∂(boxMeasure b L), ‖q x‖ ≤ M

theorem memLp_potential_mul {k : ℝ} {q f : R3 → ℂ} (hq : BoxBounded b L q)
    (hf : MemLp f 2 (boxMeasure b L)) :
    MemLp (fun x => ((k : ℂ) ^ 2 + q x) * f x) 2 (boxMeasure b L) := by
  obtain ⟨hqm, M, hM⟩ := hq
  refine memLp_mul_bounded (M := ‖(k : ℂ) ^ 2‖ + M) (aestronglyMeasurable_const.add hqm) ?_ hf
  filter_upwards [hM] with x hx
  exact (norm_add_le _ _).trans (by linarith)

/-- **A weak solution annihilates `H¹₀(Q)`.** If `v` solves `Δu + (k² + q)u = 0` weakly and
`(w, Dw) ∈ H¹₀(Q)`, then `B_{k,q}(v, (w, Dw)) = 0`. -/
theorem boxFormRaw_eq_zero_of_isBoxH10 {k : ℝ} {q : R3 → ℂ} (hq : BoxBounded b L q)
    {v : BoxH1 b L} (hv : IsBoxWeakSol b L k q v) {w : R3 → ℂ} {Dw : Fin 3 → R3 → ℂ}
    (h0 : IsBoxH10 b L w Dw) : boxFormRaw b L k q v.u v.D w Dw = 0 := by
  obtain ⟨φ, hφ, hlim, hDlim⟩ := h0
  have hpv := memLp_potential_mul (k := k) hq v.memLp_u
  have hT : Tendsto (fun n => boxFormRaw b L k q v.u v.D (φ n) (fun j x => fderiv ℝ (φ n) x (b j)))
      atTop (𝓝 (boxFormRaw b L k q v.u v.D w Dw)) := by
    unfold boxFormRaw
    refine Tendsto.sub (tendsto_finsetSum _ fun j _ => ?_) ?_
    · exact tendsto_setIntegral_mul (v.memLp_D j) (fun n => (hφ n).memLp_fderiv j)
        (hDlim j)
    · have := tendsto_setIntegral_mul hpv (fun n => (hφ n).memLp) hlim
      simpa only [mul_assoc] using this
  have hz : (fun n => boxFormRaw b L k q v.u v.D (φ n) (fun j x => fderiv ℝ (φ n) x (b j))) =
      fun _ => 0 := funext fun n => hv (hφ n)
  rw [hz] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

/-- `B_{k,q₂}(v, w) − B_{k,q₁}(v, w) = ∫_Q (q₁ − q₂) v w`. -/
theorem boxForm_sub_boxForm {k : ℝ} {q₁ q₂ : R3 → ℂ} (hq₁ : BoxBounded b L q₁)
    (hq₂ : BoxBounded b L q₂) (v w : BoxH1 b L) :
    boxForm b L k q₂ v w - boxForm b L k q₁ v w =
      ∫ x in boxSet b L, (q₁ x - q₂ x) * v.u x * w.u x := by
  have i1 := integrableOn_mul_of_memLp (memLp_potential_mul (k := k) hq₁ v.memLp_u) w.memLp_u
  have i2 := integrableOn_mul_of_memLp (memLp_potential_mul (k := k) hq₂ v.memLp_u) w.memLp_u
  unfold boxForm boxFormRaw
  rw [sub_sub_sub_cancel_left, ← integral_sub i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- Linearity of the raw form in the first pair, for a fixed `BoxH1` second argument. -/
theorem boxFormRaw_sub_left {k : ℝ} {q : R3 → ℂ} (hq : BoxBounded b L q) (v₁ v₂ g : BoxH1 b L) :
    boxForm b L k q v₁ g - boxForm b L k q v₂ g =
      boxFormRaw b L k q (v₁.u - v₂.u) (v₁.D - v₂.D) g.u g.D := by
  have hD : ∀ (v : BoxH1 b L) j, IntegrableOn (fun x => v.D j x * g.D j x) (boxSet b L) :=
    fun v j => integrableOn_mul_of_memLp (v.memLp_D j) (g.memLp_D j)
  have hP : ∀ v : BoxH1 b L, IntegrableOn (fun x => ((k : ℂ) ^ 2 + q x) * v.u x * g.u x)
      (boxSet b L) := fun v =>
    integrableOn_mul_of_memLp (memLp_potential_mul (k := k) hq v.memLp_u) g.memLp_u
  unfold boxForm boxFormRaw
  have hsum : (∑ j : Fin 3, ∫ x in boxSet b L, v₁.D j x * g.D j x) -
      ∑ j : Fin 3, ∫ x in boxSet b L, v₂.D j x * g.D j x =
      ∑ j : Fin 3, ∫ x in boxSet b L, (v₁.D - v₂.D) j x * g.D j x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_sub (hD v₁ j) (hD v₂ j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hpot : (∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * v₁.u x * g.u x) -
      ∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * v₂.u x * g.u x =
      ∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * (v₁.u - v₂.u) x * g.u x := by
    rw [← integral_sub (hP v₁) (hP v₂)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  rw [← hsum, ← hpot]
  ring

/-- Symmetry of the raw form (the form is bilinear without conjugate). -/
theorem boxFormRaw_comm (k : ℝ) (q : R3 → ℂ) (v : R3 → ℂ) (Dv : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Dw : Fin 3 → R3 → ℂ) :
    boxFormRaw b L k q v Dv w Dw = boxFormRaw b L k q w Dw v Dv := by
  unfold boxFormRaw
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring

/-- **Alessandrini's identity with data error (R2 headline).** If the weak Cauchy data of `q₁`
and `q₂` at wavenumber `k` are `δ`-close (`HasBoxDataDistLe`), then for every weak solution `u₁`
for `q₁` and every weak solution `u₂` for `q₂`,

  `‖∫_Q (q₁ − q₂) u₁ u₂‖ ≤ δ ‖u₁‖_{H¹(Q)} ‖u₂‖_{H¹(Q)}`.

No assumption on resonances: `k²` may be a Dirichlet eigenvalue for `q₁` or `q₂`. -/
theorem alessandrini_box_of_dataDist {k δ : ℝ} {q₁ q₂ : R3 → ℂ} (hq₁ : BoxBounded b L q₁)
    (hq₂ : BoxBounded b L q₂) (hdata : HasBoxDataDistLe b L k q₁ q₂ δ)
    {u₁ u₂ : BoxH1 b L} (hu₁ : IsBoxWeakSol b L k q₁ u₁) (hu₂ : IsBoxWeakSol b L k q₂ u₂) :
    ‖∫ x in boxSet b L, (q₁ x - q₂ x) * u₁.u x * u₂.u x‖ ≤
      δ * boxH1Norm u₁ * boxH1Norm u₂ := by
  obtain ⟨v₂, -, h0, hclose⟩ := hdata u₁ hu₁
  -- `B_{q₂}(u₁ − v₂, u₂) = B_{q₂}(u₂, u₁ − v₂) = 0`
  have hzero : boxFormRaw b L k q₂ (u₁.u - v₂.u) (u₁.D - v₂.D) u₂.u u₂.D = 0 := by
    rw [boxFormRaw_comm]
    exact boxFormRaw_eq_zero_of_isBoxH10 hq₂ hu₂ h0
  have hsplit : boxForm b L k q₂ u₁ u₂ = boxForm b L k q₂ v₂ u₂ := by
    have := boxFormRaw_sub_left (k := k) hq₂ u₁ v₂ u₂
    rw [hzero, sub_eq_zero] at this
    exact this
  rw [← boxForm_sub_boxForm hq₁ hq₂, hsplit]
  exact hclose u₂ hu₂

/-- `H¹₀` contains the zero pair. -/
theorem isBoxH10_zero : IsBoxH10 b L 0 0 :=
  ⟨fun _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
    by simp, fun j => by simp⟩

/-- **The data hypothesis is consistent, at every `k`:** equal potentials have weak Cauchy-data
distance `0`, whether or not `k²` is a Dirichlet eigenvalue. -/
theorem hasBoxDataDistLe_self (k : ℝ) (q : R3 → ℂ) : HasBoxDataDistLe b L k q q 0 := by
  intro u₁ hu₁
  refine ⟨u₁, hu₁, ?_, fun g _ => by simp⟩
  have h1 : u₁.u - u₁.u = 0 := sub_self _
  have h2 : u₁.D - u₁.D = 0 := sub_self _
  rw [h1, h2]
  exact isBoxH10_zero

/-- Monotonicity of the data distance in `δ` (nonnegative norms). -/
theorem HasBoxDataDistLe.mono {k δ δ' : ℝ} {q₁ q₂ : R3 → ℂ} (h : HasBoxDataDistLe b L k q₁ q₂ δ)
    (hδ : δ ≤ δ') : HasBoxDataDistLe b L k q₁ q₂ δ' := by
  intro u₁ hu₁
  obtain ⟨v₂, hv₂, h0, hc⟩ := h u₁ hu₁
  refine ⟨v₂, hv₂, h0, fun g hg => (hc g hg).trans ?_⟩
  have h1 : 0 ≤ boxH1Norm u₁ := Real.sqrt_nonneg _
  have h2 : 0 ≤ boxH1Norm g := Real.sqrt_nonneg _
  gcongr

/-- `H¹₀` is closed under subtraction. -/
theorem IsBoxH10.sub {w w' : R3 → ℂ} {Dw Dw' : Fin 3 → R3 → ℂ}
    (h : IsBoxH10 b L w Dw) (h' : IsBoxH10 b L w' Dw') : IsBoxH10 b L (w - w') (Dw - Dw') := by
  obtain ⟨φ, hφ, hl, hDl⟩ := h
  obtain ⟨φ', hφ', hl', hDl'⟩ := h'
  refine ⟨fun n => φ n - φ' n, fun n => ⟨(hφ n).1.sub (hφ' n).1, (hφ n).2.1.sub (hφ' n).2.1,
    (tsupport_sub _ _).trans (union_subset (hφ n).2.2 (hφ' n).2.2)⟩, ?_, fun j => ?_⟩
  · have hle : ∀ n, eLpNorm ((φ n - φ' n) - (w - w')) 2 (boxMeasure b L) ≤
        eLpNorm (φ n - w) 2 (boxMeasure b L) + eLpNorm (φ' n - w') 2 (boxMeasure b L) := by
      intro n
      have heq : (φ n - φ' n) - (w - w') = (φ n - w) - (φ' n - w') := by abel
      rw [heq]
      exact eLpNorm_sub_le (by norm_num)
    have h0 := hl.add hl'
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => bot_le) hle
  · have hle : ∀ n, eLpNorm ((fun x => fderiv ℝ (φ n - φ' n) x (b j)) - (Dw - Dw') j) 2
          (boxMeasure b L) ≤
        eLpNorm ((fun x => fderiv ℝ (φ n) x (b j)) - Dw j) 2 (boxMeasure b L) +
          eLpNorm ((fun x => fderiv ℝ (φ' n) x (b j)) - Dw' j) 2 (boxMeasure b L) := by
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

/-- A function in `L²(Q)` times a box test (or its frame derivative) is integrable on `ℝ³`. -/
theorem integrable_mul_of_vanish {f g : R3 → ℂ} (hf : MemLp f 2 (boxMeasure b L))
    (hg : MemLp g 2 (boxMeasure b L)) (hg0 : ∀ x, x ∉ boxSet b L → g x = 0) :
    Integrable fun x => f x * g x :=
  (integrableOn_mul_of_memLp hf hg).integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [hg0 x hx]

theorem IsBoxTest.eq_zero {φ : R3 → ℂ} (hφ : IsBoxTest b L φ) {x : R3} (hx : x ∉ boxSet b L) :
    φ x = 0 :=
  eq_zero_of_tsupport_subset hφ.2.2 hx

theorem IsBoxTest.fderiv_eq_zero {φ : R3 → ℂ} (hφ : IsBoxTest b L φ) {x : R3}
    (hx : x ∉ boxSet b L) (v : R3) : fderiv ℝ φ x v = 0 :=
  fderiv_eq_zero_of_tsupport_subset hφ.2.2 hx v

/-- For a box test, set integrals over the box of `F φ` and `F ∂_{b j} φ` are whole-space ones. -/
theorem IsBoxTest.setIntegral_mul {φ : R3 → ℂ} (hφ : IsBoxTest b L φ) (F : R3 → ℂ) :
    ∫ x in boxSet b L, F x * φ x = ∫ x, F x * φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hφ.eq_zero hx]

theorem IsBoxTest.setIntegral_mul_fderiv {φ : R3 → ℂ} (hφ : IsBoxTest b L φ) (F : R3 → ℂ)
    (j : Fin 3) :
    ∫ x in boxSet b L, F x * fderiv ℝ φ x (b j) = ∫ x, F x * fderiv ℝ φ x (b j) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [hφ.fderiv_eq_zero hx]

/-- Linearity of the raw form in the first pair, for an `L²` second pair. -/
theorem boxFormRaw_sub_left' {k : ℝ} {q : R3 → ℂ} (hq : BoxBounded b L q) (v₁ v₂ : BoxH1 b L)
    {g : R3 → ℂ} {Dg : Fin 3 → R3 → ℂ} (hg : MemLp g 2 (boxMeasure b L))
    (hDg : ∀ j, MemLp (Dg j) 2 (boxMeasure b L)) :
    boxFormRaw b L k q v₁.u v₁.D g Dg - boxFormRaw b L k q v₂.u v₂.D g Dg =
      boxFormRaw b L k q (v₁.u - v₂.u) (v₁.D - v₂.D) g Dg := by
  have hD : ∀ (v : BoxH1 b L) j, IntegrableOn (fun x => v.D j x * Dg j x) (boxSet b L) :=
    fun v j => integrableOn_mul_of_memLp (v.memLp_D j) (hDg j)
  have hP : ∀ v : BoxH1 b L, IntegrableOn (fun x => ((k : ℂ) ^ 2 + q x) * v.u x * g x)
      (boxSet b L) := fun v =>
    integrableOn_mul_of_memLp (memLp_potential_mul (k := k) hq v.memLp_u) hg
  unfold boxFormRaw
  have hsum : (∑ j : Fin 3, ∫ x in boxSet b L, v₁.D j x * Dg j x) -
      ∑ j : Fin 3, ∫ x in boxSet b L, v₂.D j x * Dg j x =
      ∑ j : Fin 3, ∫ x in boxSet b L, (v₁.D - v₂.D) j x * Dg j x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_sub (hD v₁ j) (hD v₂ j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hpot : (∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * v₁.u x * g x) -
      ∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * v₂.u x * g x =
      ∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * (v₁.u - v₂.u) x * g x := by
    rw [← integral_sub (hP v₁) (hP v₂)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  rw [← hsum, ← hpot]
  ring

/-- The difference of two weak `H¹` representatives. -/
def BoxH1.sub (v v' : BoxH1 b L) : BoxH1 b L where
  u := v.u - v'.u
  D := v.D - v'.D
  memLp_u := v.memLp_u.sub v'.memLp_u
  memLp_D j := (v.memLp_D j).sub (v'.memLp_D j)
  weakDeriv j {φ} h1 h2 h3 := by
    have hf := memLp_fderiv_of_contDiff_one (b := b) (L := L) h1 h2 j
    have hφ := memLp_of_contDiff_one (b := b) (L := L) h1 h2
    have z1 : ∀ x, x ∉ boxSet b L → fderiv ℝ φ x (b j) = 0 := fun x hx =>
      fderiv_eq_zero_of_tsupport_subset h3 hx _
    have z0 : ∀ x, x ∉ boxSet b L → φ x = 0 := fun x hx => eq_zero_of_tsupport_subset h3 hx
    have a1 := integrable_mul_of_vanish v.memLp_u hf z1
    have a2 := integrable_mul_of_vanish v'.memLp_u hf z1
    have a3 := integrable_mul_of_vanish (v.memLp_D j) hφ z0
    have a4 := integrable_mul_of_vanish (v'.memLp_D j) hφ z0
    have e1 : ∫ x, (v.u - v'.u) x * fderiv ℝ φ x (b j) =
        (∫ x, v.u x * fderiv ℝ φ x (b j)) - ∫ x, v'.u x * fderiv ℝ φ x (b j) := by
      rw [← integral_sub a1 a2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    have e2 : ∫ x, (v.D - v'.D) j x * φ x =
        (∫ x, v.D j x * φ x) - ∫ x, v'.D j x * φ x := by
      rw [← integral_sub a3 a4]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    rw [e1, e2, v.weakDeriv j h1 h2 h3, v'.weakDeriv j h1 h2 h3]
    ring

/-- **Partner uniqueness (the DtN map is well defined off resonance).** If `k²` is not a
Dirichlet eigenvalue for `q`, two weak solutions with the same Dirichlet data as `u₁` agree a.e. -/
theorem partner_unique {k : ℝ} {q : R3 → ℂ} (hq : BoxBounded b L q)
    (hnd : BoxNoDirichletEigenvalue b L k q) {u₁ v v' : BoxH1 b L}
    (hv : IsBoxWeakSol b L k q v) (hv' : IsBoxWeakSol b L k q v')
    (h0 : IsBoxH10 b L (u₁.u - v.u) (u₁.D - v.D)) (h0' : IsBoxH10 b L (u₁.u - v'.u) (u₁.D - v'.D)) :
    v.u =ᵐ[boxMeasure b L] v'.u := by
  have hsol : IsBoxWeakSol b L k q (BoxH1.sub v v') := by
    intro φ hφ
    have := boxFormRaw_sub_left' (k := k) hq v v' hφ.memLp (hφ.memLp_fderiv)
    rw [hv hφ, hv' hφ, sub_zero] at this
    exact this.symm
  have hH : IsBoxH10 b L (BoxH1.sub v v').u (BoxH1.sub v v').D := by
    have h := IsBoxH10.sub h0' h0
    convert h using 2 <;> · funext; simp only [Pi.sub_apply, BoxH1.sub]; abel
  filter_upwards [hnd _ hsol hH] with x hx
  have : v.u x - v'.u x = 0 := by simpa [BoxH1.sub] using hx
  exact sub_eq_zero.mp this


end Alessandrini

/-! ### Section 4: the torus CGO wave of R1 as a weak `H¹(Q)` solution -/

section CGO

variable {X : Set R3} {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}

/-- The CGO wave is in `L²` of the whole box (not only of `X`). -/
theorem memLp_cgoWaveR_box (ζ : ComplexVec3) (hL : 0 < L) (r : L2Torus3) :
    MemLp (cgoWaveR ζ b L r) 2 (boxMeasure b L) := by
  have hsub := boxSet_subset_closedBall (b := b) hL
  have : IsFiniteMeasure (boxMeasure b L) := isFiniteMeasure_boxMeasure hL
  have hEb : ∀ᵐ y ∂(boxMeasure b L), ‖cgoPlaneWave ζ y‖ ≤ Real.exp (‖ζ.im‖ * L) := by
    filter_upwards [ae_restrict_mem (measurableSet_boxSet b L)] with y hy
    exact norm_cgoPlaneWave_le_of_mem hsub ζ hy
  have hpt : MemLp (fun x => halfPhase b L x * r (boxToTorus b L x)) 2 (boxMeasure b L) :=
    memLp_mul_of_bound (memLp_comp_boxToTorus hL (Lp.memLp r))
      (measurable_halfPhase b L).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_halfPhase b L x).le)
  exact memLp_mul_of_bound ((memLp_const 1).add hpt)
    (continuous_cgoPlaneWave ζ).aestronglyMeasurable hEb

/-- The CGO potential `q = k² 1_X η` is bounded and measurable on the box. -/
theorem boxBounded_cgoPotential (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L) (η : LInfR3 X) :
    BoxBounded b L (cgoPotential k X η) := by
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  refine ⟨aestronglyMeasurable_const.mul
    (aestronglyMeasurable_indicator_box hX hXbox (Lp.aestronglyMeasurable η)), k ^ 2 * ‖η‖, ?_⟩
  have hηae : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : R3 → ℂ) y‖ ≤ ‖η‖ := by
    have hess : eLpNormEssSup (η : R3 → ℂ) ((volume : Measure R3).restrict X) =
        ENNReal.ofReal ‖η‖ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp η).eLpNorm_ne_top]
    filter_upwards [ae_le_eLpNormEssSup (f := (η : R3 → ℂ))
      (μ := (volume : Measure R3).restrict X)] with x hx
    rw [hess, ← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg η)).mp hx
  have hvol : ∀ᵐ y ∂(volume : Measure R3), y ∈ X → ‖(η : R3 → ℂ) y‖ ≤ ‖η‖ :=
    (ae_restrict_iff' hX).mp hηae
  refine ae_restrict_of_ae ?_
  filter_upwards [hvol] with y hy
  unfold cgoPotential
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  by_cases hyX : y ∈ X
  · rw [indicator_of_mem hyX]
    exact mul_le_mul_of_nonneg_left (hy hyX) (sq_nonneg k)
  · rw [indicator_of_notMem hyX, norm_zero, mul_zero]
    exact mul_nonneg (sq_nonneg k) (norm_nonneg _)

/-- **The torus CGO wave as a weak `H¹(Q)` representative** (R1a's weak derivatives). -/
def cgoBoxH1 {ζ : ComplexVec3} {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (him : ζ.im = β • b 2) (h : FaddeevAdmissible ζ b c) (hL : 0 < L) (hX : MeasurableSet X)
    (η : LInfR3 X) (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) : BoxH1 b L where
  u := cgoWaveR ζ b L (cgoRemainderG ζ b k hX η h hL)
  D j := cgoWaveRDeriv ζ b L (cgoRemainderG ζ b k hX η h hL) (cgoGradField hζ him h hL hX η j) j
  memLp_u := memLp_cgoWaveR_box ζ hL _
  memLp_D j := memLp_cgoWaveRDeriv ζ hL _ _ j
  weakDeriv j {_} h1 h2 h3 := (cgoWaveR_hasWeakDeriv_box hζ him h hL hX η hc_big j).1 h1 h2 h3

/-- **The CGO wave is a weak solution in the box** of `Δu + (k² + q) u = 0`, `q = k² 1_X η`
(R1d's gradient form, rewritten as `B_{k,q}(w, φ) = 0`). -/
theorem isBoxWeakSol_cgoWaveR {ζ : ComplexVec3} {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (him : ζ.im = β • b 2) (h : FaddeevAdmissible ζ b c) (hL : 0 < L) (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L) (η : LInfR3 X)
    (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    IsBoxWeakSol b L k (cgoPotential k X η) (cgoBoxH1 hζ him h hL hX η hc_big) := by
  intro φ hφ
  have hg := cgoWaveR_gradientForm hζ him h hL hX hXsub hRL η hc_big hφ.1 hφ.2.1 hφ.2.2
  unfold boxFormRaw
  rw [sub_eq_zero, hφ.setIntegral_mul]
  simp only [cgoBoxH1]
  rw [Finset.sum_congr rfl fun j _ => hφ.setIntegral_mul_fderiv _ j, hg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- **Alessandrini with data error for two CGO waves (input to R3).** Let `w₁`, `w₂` be torus CGO
waves for the potentials `q_i = k² 1_X η_i` on a common box frame. If the weak Cauchy data of
`q₁` and `q₂` at wavenumber `k` are `δ`-close, then
`‖∫_Q (q₁ − q₂) w₁ w₂‖ ≤ δ ‖w₁‖_{H¹(Q)} ‖w₂‖_{H¹(Q)}`. No resonance assumption. -/
theorem cgo_alessandrini_box_of_dataDist {ζ₁ ζ₂ : ComplexVec3} {k β₁ β₂ c₁ c₂ δ : ℝ}
    (hζ₁ : cdot ζ₁ ζ₁ = (k : ℂ) ^ 2) (hζ₂ : cdot ζ₂ ζ₂ = (k : ℂ) ^ 2)
    (him₁ : ζ₁.im = β₁ • b 2) (him₂ : ζ₂.im = β₂ • b 2)
    (h₁ : FaddeevAdmissible ζ₁ b c₁) (h₂ : FaddeevAdmissible ζ₂ b c₂) (hL : 0 < L)
    (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L)
    (η₁ η₂ : LInfR3 X) (hc₁ : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < c₁)
    (hc₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) < c₂)
    (hdata : HasBoxDataDistLe b L k (cgoPotential k X η₁) (cgoPotential k X η₂) δ) :
    ‖∫ x in boxSet b L, (cgoPotential k X η₁ x - cgoPotential k X η₂ x) *
        cgoWaveR ζ₁ b L (cgoRemainderG ζ₁ b k hX η₁ h₁ hL) x *
        cgoWaveR ζ₂ b L (cgoRemainderG ζ₂ b k hX η₂ h₂ hL) x‖ ≤
      δ * boxH1Norm (cgoBoxH1 hζ₁ him₁ h₁ hL hX η₁ hc₁) *
        boxH1Norm (cgoBoxH1 hζ₂ him₂ h₂ hL hX η₂ hc₂) :=
  alessandrini_box_of_dataDist (boxBounded_cgoPotential k hX hXsub hRL η₁)
    (boxBounded_cgoPotential k hX hXsub hRL η₂) hdata
    (isBoxWeakSol_cgoWaveR hζ₁ him₁ h₁ hL hX hXsub hRL η₁ hc₁)
    (isBoxWeakSol_cgoWaveR hζ₂ him₂ h₂ hL hX hXsub hRL η₂ hc₂)

/-- **The hypotheses of `cgo_alessandrini_box_of_dataDist` can all hold together**, at every
`k ≥ 0` (resonant or not), every frequency `ξ` and every contrast `η`: take the Hähner pair
`ζ₂ = cgoVec2 ξ k s`, `ζ₁ = cgoVec1Neg ξ k s` on the frame `cgoFrame ξ`, any `s` above the
smallness level, `η₁ = η₂ = η`, and `δ = 0`. -/
theorem cgo_alessandrini_hyps_consistent (ξ : R3) (k : ℝ) {L : ℝ} (hL : 0 < L) (η : LInfR3 X) :
    ∃ s : ℝ, 0 < s ∧ L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s ∧
      cdot (cgoVec1Neg ξ k s) (cgoVec1Neg ξ k s) = (k : ℂ) ^ 2 ∧
      cdot (cgoVec2 ξ k s) (cgoVec2 ξ k s) = (k : ℂ) ^ 2 ∧
      FaddeevAdmissible (cgoVec1Neg ξ k s) (cgoFrame ξ) s ∧
      FaddeevAdmissible (cgoVec2 ξ k s) (cgoFrame ξ) s ∧
      HasBoxDataDistLe (cgoFrame ξ) L k (cgoPotential k X η) (cgoPotential k X η) 0 := by
  refine ⟨L * k ^ 2 * ‖η‖ / (2 * Real.pi) + 1, ?_, by linarith, cdot_cgoVec1Neg_self ξ k _,
    cdot_cgoVec2_self ξ k _, admissible_cgoVec1Neg ξ k ?_, admissible_cgoVec2 ξ k ?_,
    hasBoxDataDistLe_self k _⟩ <;>
  · have : 0 ≤ L * k ^ 2 * ‖η‖ / (2 * Real.pi) := by positivity
    linarith

end CGO

end MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D
