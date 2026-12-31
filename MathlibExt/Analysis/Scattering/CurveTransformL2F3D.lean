/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InvariantFlow3D
public import MathlibExt.Analysis.Scattering.TrueKernelFlow3D
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The weighted ray transform is bounded on `L2F` (tensor rigidity, rung 5c-I)

PARTIAL: work in progress.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Set
open scoped InnerProductSpace ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.CurveTransformL2F3D

open ScatTensorDefs3D ScatteringTensorFrozenOp3D ScatteringTensorSymbol3D TrueKernelFlow3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- `(∫ g)² ≤ ν(univ) ∫ g²` (Cauchy–Schwarz against `1`). -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g ν) : (∫⁻ a, g a ∂ν) ^ 2 ≤ ν univ * ∫⁻ a, g a ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 := pow_le_pow_left₀ bot_le h 2
  calc (∫⁻ a, g a ∂ν) ^ 2 ≤ ((ν univ) ^ (1 / (2 : ℝ)) * (∫⁻ a, g a ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ 2 := h2
    _ = ν univ * ∫⁻ a, g a ^ 2 ∂ν := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

theorem continuous_symPair : Continuous symPair := by
  unfold symPair toSym6
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun k => ?_
  fun_prop

/-! ## The shared flow structure and the curve-data measure -/

/-- The flow fields of a flow family, as the shared `InvariantFlow` (same field names). -/
def _root_.MathlibExt.Analysis.Scattering.TrueKernelFlow3D.FlowCurveFamily.toInvariantFlow
    {ch : ScatChart} (fam : FlowCurveFamily ch) : InvariantFlow (E3 × ℝ × ℝ) where
  Φ := fam.Φ
  Φ_zero := fam.Φ_zero
  Φ_add := fam.Φ_add
  measurable_Φ := fam.measurable_Φ
  ρ := fam.ρ
  measurable_ρ := fam.measurable_ρ
  ρ_pos := fam.ρ_pos
  ρ_lt_top := fam.ρ_lt_top
  liouville := fam.liouville

/-- The pair substitution for any `InvariantFlow`. -/
theorem _root_.MathlibExt.Analysis.Scattering.InvariantFlow.lintegral_pair {M : Type*}
    [MeasureSpace M] [SFinite (volume : Measure M)] (fl : InvariantFlow M)
    {Q : M → ℝ → ℝ → ENNReal} (hQ : Measurable (fun p : M × ℝ × ℝ => Q p.1 p.2.1 p.2.2)) :
    ∫⁻ m, ∫⁻ t, ∫⁻ t', Q (fl.Φ t m) (t' - t) t ∂volume ∂volume ∂fl.μ =
      ∫⁻ n, ∫⁻ τ, ∫⁻ t, Q n τ t ∂volume ∂volume ∂fl.μ :=
  lintegral_flow_pair fl.Φ fl.liouville fl.measurable_Φ hQ

/-- The weight of the curve-data measure: `χ(λ)² · 1_{(0, 2π]}(θ) · dens_r(z)`. -/
def curveWeight {ch : ScatChart} (fam : CurveFamily ch) (r : ℝ) (m : E3 × ℝ × ℝ) : ℝ≥0∞ :=
  ‖fam.χ m.2.1‖ₑ ^ 2 * (Ioc (0 : ℝ) (2 * Real.pi)).indicator 1 m.2.2 * (ch.dens r m.1 : ℝ≥0∞)

/-- The curve-data measure `χ(λ)² · 1_{(0, 2π]}(θ) · dens_r(z) dz dλ dθ` of the normal form. -/
def curveMeasure {ch : ScatChart} (fam : CurveFamily ch) (r : ℝ) : Measure (E3 × ℝ × ℝ) :=
  (volume : Measure (E3 × ℝ × ℝ)).withDensity (curveWeight fam r)

theorem measurable_curveWeight {ch : ScatChart} (fam : CurveFamily ch) (r : ℝ)
    (hχ : Measurable fam.χ) : Measurable (curveWeight fam r) := by
  have hI : Measurable (fun θ : ℝ => (Ioc (0 : ℝ) (2 * Real.pi)).indicator (1 : ℝ → ℝ≥0∞) θ) :=
    measurable_one.indicator measurableSet_Ioc
  exact (((hχ.comp (measurable_fst.comp measurable_snd)).eNorm.pow_const 2).mul
    (hI.comp (measurable_snd.comp measurable_snd))).mul
    ((ch.measurable_dens r).coe_nnreal_ennreal.comp measurable_fst)

/-- The normal form is the squared `L²(curveMeasure)` norm of `B_F u`. -/
theorem BFform_eq_curveMeasure {ch : ScatChart} (fam : CurveFamily ch) (F r : ℝ)
    (u : E3 → Sym6) (hχ : Measurable fam.χ)
    (hBF : Measurable (fun m : E3 × ℝ × ℝ => fam.BF F u m.1 m.2.1 m.2.2)) :
    fam.BFform F r u = ∫⁻ m, ‖fam.BF F u m.1 m.2.1 m.2.2‖ₑ ^ 2 ∂curveMeasure fam r := by
  rw [BFform_eq_lintegral fam F r u hχ hBF, curveMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_curveWeight fam r hχ)
      (hBF.eNorm.pow_const 2)]
  rfl

/-! ## The hypotheses of the bound -/

/-- **The comparison constants of rung 5c-I** for a flow family, all on the support of the
curve-data weight (`curveWeight ≠ 0`, i.e. `χ(λ) ≠ 0`, `θ ∈ (0, 2π]`, `z` in the region) and
only at times where the curve is in the region:
* `exit`: the curve is in the region only for `|t| ≤ T` (exit time);
* `ratio`: the conjugation weight `e^{F(1/x(γ_t) - 1/x(z))}` is at most `E` (without it the bound
  is false: nothing stops `e^{F/x(γ)}` from blowing up along curves running to `x = 0`);
* `vel_le`: `‖γ̇ ⊗ γ̇‖ ≤ V`;
* `dens_ratio`: `dens_r(z) ≤ D · dens_r(γ_t)` (the weight `x^{2r-4}` is comparable along curves);
and for `|t| ≤ T`:
* `box`: the `(λ, θ)` data of `Φ_t m` stay in a set `S` of finite measure;
* `ρ_ratio`: `ρ(Φ_t m) ≤ P · ρ(m)` (the invariant density is comparable along the flow).
Plus `|χ| ≤ X` and measurability of `x`, `χ` and the velocities. -/
structure TransformBounds {ch : ScatChart} (fam : FlowCurveFamily ch) (F r : ℝ) where
  T : ℝ≥0
  E : ℝ≥0
  V : ℝ≥0
  X : ℝ≥0
  D : ℝ≥0
  P : ℝ≥0
  S : Set (ℝ × ℝ)
  measurableSet_S : MeasurableSet S
  volume_S_lt_top : volume S < ⊤
  measurable_x : Measurable ch.x
  measurable_χ : Measurable fam.χ
  measurable_vel :
    Measurable fun p : (E3 × ℝ × ℝ) × ℝ => fam.vel p.1.1 p.1.2.1 p.1.2.2 p.2
  χ_le : ∀ lam, ‖fam.χ lam‖ ≤ X
  exit : ∀ m, curveWeight fam.toCurveFamily r m ≠ 0 → ∀ t,
    fam.γ m.1 m.2.1 m.2.2 t ∈ ch.region → |t| ≤ (T : ℝ)
  ratio : ∀ m, curveWeight fam.toCurveFamily r m ≠ 0 → ∀ t,
    fam.γ m.1 m.2.1 m.2.2 t ∈ ch.region →
      Real.exp (F / ch.x (fam.γ m.1 m.2.1 m.2.2 t) - F / ch.x m.1) ≤ E
  vel_le : ∀ m, curveWeight fam.toCurveFamily r m ≠ 0 → ∀ t,
    fam.γ m.1 m.2.1 m.2.2 t ∈ ch.region → ‖symPair (fam.vel m.1 m.2.1 m.2.2 t)‖ ≤ V
  dens_ratio : ∀ m, curveWeight fam.toCurveFamily r m ≠ 0 → ∀ t,
    fam.γ m.1 m.2.1 m.2.2 t ∈ ch.region →
      (ch.dens r m.1 : ℝ≥0∞) ≤ D * ch.dens r (fam.γ m.1 m.2.1 m.2.2 t)
  box : ∀ m, curveWeight fam.toCurveFamily r m ≠ 0 → ∀ t, |t| ≤ (T : ℝ) → (fam.Φ t m).2 ∈ S
  ρ_ratio : ∀ m, curveWeight fam.toCurveFamily r m ≠ 0 → ∀ t, |t| ≤ (T : ℝ) →
    fam.ρ (fam.Φ t m) ≤ P * fam.ρ m

/-! ## Measurability along the flow -/

section Meas

variable {ch : ScatChart} (fam : FlowCurveFamily ch)

theorem γ_eq_fst_Φ (m : E3 × ℝ × ℝ) (t : ℝ) : fam.γ m.1 m.2.1 m.2.2 t = (fam.Φ t m).1 :=
  (fam.fst_Φ t m).symm

theorem measurable_γ :
    Measurable fun p : (E3 × ℝ × ℝ) × ℝ => fam.γ p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  simp_rw [γ_eq_fst_Φ fam]
  exact measurable_fst.comp (fam.measurable_Φ.comp (measurable_snd.prodMk measurable_fst))

/-- The `B_F` integrand is jointly measurable. -/
theorem measurable_bfIntegrand (F : ℝ) {u : E3 → Sym6} (hu : Measurable u)
    (hx : Measurable ch.x)
    (hvel : Measurable fun p : (E3 × ℝ × ℝ) × ℝ => fam.vel p.1.1 p.1.2.1 p.1.2.2 p.2) :
    Measurable fun p : (E3 × ℝ × ℝ) × ℝ => fam.bfIntegrand F u p.1 p.2 := by
  have hγ := measurable_γ fam
  unfold FlowCurveFamily.bfIntegrand
  refine ((((measurable_const.indicator ch.isOpen_region.measurableSet).comp hγ).mul ?_).mul ?_)
  · refine Complex.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    exact ((measurable_const.div (hx.comp hγ))).sub
      (measurable_const.div (hx.comp (measurable_fst.comp measurable_fst)))
  · exact Measurable.inner (continuous_symPair.measurable.comp hvel) (hu.comp hγ)

end Meas


/-! ## Cauchy–Schwarz along one curve -/

section Pointwise

variable {ch : ScatChart} {fam : FlowCurveFamily ch} {F r : ℝ} (hb : TransformBounds fam F r)

/-- The squared field seen at a point of `(z, λ, θ)`-space: `1_Ω(z) ‖u z‖²`. -/
def fieldSq (ch : ScatChart) (u : E3 → Sym6) (n : E3 × ℝ × ℝ) : ℝ≥0∞ :=
  ch.region.indicator (fun z => ‖u z‖ₑ ^ 2) n.1

/-- The absolute ray transform `∫ |B_F integrand| dt`. -/
def babs (fam : FlowCurveFamily ch) (F : ℝ) (u : E3 → Sym6) (m : E3 × ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ‖fam.bfIntegrand F u m t‖ₑ

theorem volume_Icc_T (T : ℝ≥0) : volume (Icc (-(T : ℝ)) T) = 2 * (T : ℝ≥0∞) := by
  rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_coe_nnreal]
  norm_num

include hb in
/-- On the weight's support the integrand is at most `E V ‖u(γ_t)‖`, and vanishes for `|t| > T`. -/
theorem enorm_bfIntegrand_le (u : E3 → Sym6) {m : E3 × ℝ × ℝ}
    (hm : curveWeight fam.toCurveFamily r m ≠ 0) (t : ℝ) :
    ‖fam.bfIntegrand F u m t‖ₑ ≤ (Icc (-(hb.T : ℝ)) hb.T).indicator
      (fun t => ((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) *
        ch.region.indicator (fun z => ‖u z‖ₑ) (fam.γ m.1 m.2.1 m.2.2 t)) t := by
  by_cases hγ : fam.γ m.1 m.2.1 m.2.2 t ∈ ch.region
  · have hT := hb.exit m hm t hγ
    rw [indicator_of_mem (abs_le.1 hT : _), indicator_of_mem hγ]
    have hr : ‖fam.bfIntegrand F u m t‖ ≤ hb.E * hb.V * ‖u (fam.γ m.1 m.2.1 m.2.2 t)‖ := by
      unfold FlowCurveFamily.bfIntegrand
      rw [indicator_of_mem hγ, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_le_mul (hb.ratio m hm t hγ) ?_ (by positivity) (by positivity)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hb.vel_le m hm t hγ) (norm_nonneg _))
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa using hr
  · have h0 : fam.bfIntegrand F u m t = 0 := by
      simp [FlowCurveFamily.bfIntegrand, indicator_of_notMem hγ]
    simp [h0]

include hb in
/-- **Cauchy–Schwarz along one curve**: on the weight's support,
`(∫ |integrand| dt)² ≤ (E V)² · 2T · ∫_{-T}^{T} 1_Ω ‖u‖² (Φ_t m) dt`. -/
theorem babs_sq_le {u : E3 → Sym6} (hu : Measurable u) {m : E3 × ℝ × ℝ}
    (hm : curveWeight fam.toCurveFamily r m ≠ 0) :
    babs fam F u m ^ 2 ≤ ((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) ^ 2 * (2 * (hb.T : ℝ≥0∞)) *
      ∫⁻ t in Icc (-(hb.T : ℝ)) hb.T, fieldSq ch u (fam.Φ t m) := by
  set g : ℝ → ℝ≥0∞ := fun t => ch.region.indicator (fun z => ‖u z‖ₑ) (fam.γ m.1 m.2.1 m.2.2 t)
  have hγt : Measurable fun t => fam.γ m.1 m.2.1 m.2.2 t :=
    (measurable_γ fam).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g :=
    (hu.eNorm.indicator ch.isOpen_region.measurableSet).comp hγt
  have h1 : babs fam F u m ≤ ((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) * ∫⁻ t in Icc (-(hb.T : ℝ)) hb.T, g t := by
    rw [← lintegral_const_mul _ hg, ← lintegral_indicator measurableSet_Icc]
    exact lintegral_mono fun t => enorm_bfIntegrand_le hb u hm t
  have h2 := sq_lintegral_le (volume.restrict (Icc (-(hb.T : ℝ)) hb.T)) hg.aemeasurable
  rw [Measure.restrict_apply_univ, volume_Icc_T] at h2
  have hgG : ∀ t, g t ^ 2 = fieldSq ch u (fam.Φ t m) := fun t => by
    simp only [g, fieldSq, ← γ_eq_fst_Φ fam]
    by_cases h : fam.γ m.1 m.2.1 m.2.2 t ∈ ch.region
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  simp_rw [hgG] at h2
  calc babs fam F u m ^ 2 ≤ (((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) * ∫⁻ t in Icc (-(hb.T : ℝ)) hb.T, g t) ^ 2 :=
        pow_le_pow_left₀ bot_le h1 2
    _ = ((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) ^ 2 * (∫⁻ t in Icc (-(hb.T : ℝ)) hb.T, g t) ^ 2 := mul_pow _ _ _
    _ ≤ _ := by rw [mul_assoc]; gcongr

end Pointwise


/-! ## The change of variables and the `L2F` bound -/

section Bound

variable {ch : ScatChart} {fam : FlowCurveFamily ch} {F r : ℝ} (hb : TransformBounds fam F r)

/-- The constant of the bound: `(2T)² (E V)² · P X² D · |S|`. -/
def TransformBounds.C : ℝ≥0∞ :=
  ((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) ^ 2 * (2 * (hb.T : ℝ≥0∞)) * (2 * (hb.T : ℝ≥0∞)) *
    ((hb.P : ℝ≥0∞) * (hb.X : ℝ≥0∞) ^ 2 * hb.D) * volume hb.S

theorem TransformBounds.C_lt_top : hb.C < ⊤ := by
  unfold TransformBounds.C
  have := hb.volume_S_lt_top
  apply ENNReal.mul_lt_top _ this
  simp only [← ENNReal.coe_pow, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
  exact ENNReal.coe_lt_top

include hb in
theorem curveWeight_le (m : E3 × ℝ × ℝ) :
    curveWeight fam.toCurveFamily r m ≤ (hb.X : ℝ≥0∞) ^ 2 * ch.dens r m.1 := by
  unfold curveWeight
  have h1 : ‖fam.χ m.2.1‖ₑ ≤ hb.X := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; exact hb.χ_le _
  have h2 : (Ioc (0 : ℝ) (2 * Real.pi)).indicator (1 : ℝ → ℝ≥0∞) m.2.2 ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_refl _)
  calc ‖fam.χ m.2.1‖ₑ ^ 2 * (Ioc (0 : ℝ) (2 * Real.pi)).indicator 1 m.2.2 * (ch.dens r m.1 : ℝ≥0∞)
      ≤ (hb.X : ℝ≥0∞) ^ 2 * 1 * ch.dens r m.1 := by gcongr
    _ = _ := by rw [mul_one]

include hb in
/-- **The pointwise comparison after the flow substitution**: at time `|t| ≤ T`, with
`m = Φ_{-t} n`, `ρ(n) · (w/ρ)(m) · 1_Ω‖u‖²(n) ≤ P X² D · 1_S(λ_n, θ_n) · dens_r(z_n) ‖u(z_n)‖²`. -/
theorem flow_integrand_le (u : E3 → Sym6) {t : ℝ} (ht : |t| ≤ (hb.T : ℝ)) (n : E3 × ℝ × ℝ) :
    fam.ρ n * (curveWeight fam.toCurveFamily r (fam.Φ (-t) n) / fam.ρ (fam.Φ (-t) n) *
      fieldSq ch u n) ≤ ((hb.P : ℝ≥0∞) * (hb.X : ℝ≥0∞) ^ 2 * hb.D) *
        (hb.S.indicator 1 n.2 * ((ch.dens r n.1 : ℝ≥0∞) * ‖u n.1‖ₑ ^ 2)) := by
  set m := fam.Φ (-t) n with hmdef
  have hn : fam.Φ t m = n := fam.toInvariantFlow.Φ_Φ_neg t n
  by_cases hw : curveWeight fam.toCurveFamily r m = 0
  · simp [hw]
  by_cases hreg : n.1 ∈ ch.region
  swap
  · simp [fieldSq, indicator_of_notMem hreg]
  have hγ : fam.γ m.1 m.2.1 m.2.2 t ∈ ch.region := by rw [γ_eq_fst_Φ, hn]; exact hreg
  have hS : n.2 ∈ hb.S := by rw [← hn]; exact hb.box m hw t ht
  have hρ : fam.ρ n ≤ hb.P * fam.ρ m := by rw [← hn]; exact hb.ρ_ratio m hw t ht
  have hD : (ch.dens r m.1 : ℝ≥0∞) ≤ hb.D * ch.dens r n.1 := by
    have := hb.dens_ratio m hw t hγ; rwa [γ_eq_fst_Φ, hn] at this
  have hq : fam.ρ n / fam.ρ m ≤ hb.P := ENNReal.div_le_of_le_mul hρ
  rw [fieldSq, indicator_of_mem hreg, indicator_of_mem hS, Pi.one_apply, one_mul]
  calc fam.ρ n * (curveWeight fam.toCurveFamily r m / fam.ρ m * ‖u n.1‖ₑ ^ 2)
      = fam.ρ n / fam.ρ m * curveWeight fam.toCurveFamily r m * ‖u n.1‖ₑ ^ 2 := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ hb.P * ((hb.X : ℝ≥0∞) ^ 2 * (hb.D * ch.dens r n.1)) * ‖u n.1‖ₑ ^ 2 := by
        gcongr
        exact (curveWeight_le hb m).trans (by gcongr)
    _ = _ := by ring

end Bound


section Main

variable {ch : ScatChart} {fam : FlowCurveFamily ch} {F r : ℝ} (hb : TransformBounds fam F r)

include hb in
theorem measurable_babs {u : E3 → Sym6} (hu : Measurable u) : Measurable (babs fam F u) :=
  ((measurable_bfIntegrand fam F hu hb.measurable_x hb.measurable_vel).eNorm).lintegral_prod_right'

theorem measurable_fieldSq_Φ {u : E3 → Sym6} (hu : Measurable u) :
    Measurable fun p : (E3 × ℝ × ℝ) × ℝ => fieldSq ch u (fam.Φ p.2 p.1) :=
  ((hu.eNorm.pow_const 2).indicator ch.isOpen_region.measurableSet).comp
    (measurable_fst.comp (fam.measurable_Φ.comp (measurable_snd.prodMk measurable_fst)))

include hb in
/-- **The ray transform is bounded on `L2F` (lower-integral form).** For a measurable field `u`,
`∫ (∫ |B_F integrand| dt)² d(curve data) ≤ C ∫ ‖u‖² dμ_r`, with `C = hb.C < ∞`. The proof is
Cauchy–Schwarz along each curve (`babs_sq_le`) and the substitution `m = Φ_{-t} n` under the
invariant measure `ρ dz dλ dθ` (`InvariantFlow.lintegral_comp_div`, which uses `liouville`). -/
theorem lintegral_babs_sq_le {u : E3 → Sym6} (hu : Measurable u) :
    ∫⁻ m, babs fam F u m ^ 2 ∂curveMeasure fam.toCurveFamily r ≤
      hb.C * ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ch.measureF r := by
  set w := curveWeight fam.toCurveFamily r
  have hw : Measurable w := measurable_curveWeight _ r hb.measurable_χ
  set K : ℝ≥0∞ := ((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) ^ 2 * (2 * (hb.T : ℝ≥0∞))
  set I := Icc (-(hb.T : ℝ)) hb.T
  set L : ℝ≥0∞ := (hb.P : ℝ≥0∞) * (hb.X : ℝ≥0∞) ^ 2 * hb.D
  have hf := measurable_fieldSq_Φ (fam := fam) hu
  -- step 1: Cauchy–Schwarz along each curve
  have s1 : ∫⁻ m, babs fam F u m ^ 2 ∂curveMeasure fam.toCurveFamily r ≤
      ∫⁻ m, K * ∫⁻ t in I, w m * fieldSq ch u (fam.Φ t m) := by
    rw [curveMeasure, lintegral_withDensity_eq_lintegral_mul _ hw ((measurable_babs hb hu).pow_const 2)]
    refine lintegral_mono fun m => ?_
    simp only [Pi.mul_apply]
    rw [lintegral_const_mul _ (show Measurable fun t => fieldSq ch u (fam.Φ t m) from
      hf.comp (measurable_const.prodMk measurable_id))]
    by_cases hm : w m = 0
    · simp [hm]
    calc w m * babs fam F u m ^ 2 ≤ w m * (K * ∫⁻ t in I, fieldSq ch u (fam.Φ t m)) := by
          gcongr; exact babs_sq_le hb hu hm
      _ = K * (w m * ∫⁻ t in I, fieldSq ch u (fam.Φ t m)) := by ring
  -- step 2: swap, and substitute along the flow at each time
  have hJ : Measurable fun p : (E3 × ℝ × ℝ) × ℝ => w p.1 * fieldSq ch u (fam.Φ p.2 p.1) :=
    (hw.comp measurable_fst).mul hf
  have s2 : ∫⁻ m, K * ∫⁻ t in I, w m * fieldSq ch u (fam.Φ t m) =
      K * ∫⁻ t in I, ∫⁻ n, fam.ρ n * (w (fam.Φ (-t) n) / fam.ρ (fam.Φ (-t) n) *
        fieldSq ch u n) := by
    rw [lintegral_const_mul _ hJ.lintegral_prod_right',
      lintegral_lintegral_swap hJ.aemeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    exact fam.toInvariantFlow.lintegral_comp_div hw
      ((hu.eNorm.pow_const 2).indicator ch.isOpen_region.measurableSet |>.comp measurable_fst) t
  -- step 3: the pointwise comparison, and the product structure of `(z, (λ, θ))`
  have hG : Measurable fun n : E3 × ℝ × ℝ =>
      hb.S.indicator (1 : ℝ × ℝ → ℝ≥0∞) n.2 * ((ch.dens r n.1 : ℝ≥0∞) * ‖u n.1‖ₑ ^ 2) :=
    ((measurable_one.indicator hb.measurableSet_S).comp measurable_snd).mul
      (((ch.measurable_dens r).coe_nnreal_ennreal.comp measurable_fst).mul
        ((hu.eNorm.pow_const 2).comp measurable_fst))
  have hprod : ∫⁻ n : E3 × ℝ × ℝ,
      hb.S.indicator (1 : ℝ × ℝ → ℝ≥0∞) n.2 * ((ch.dens r n.1 : ℝ≥0∞) * ‖u n.1‖ₑ ^ 2) =
      volume hb.S * ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ch.measureF r := by
    rw [Measure.volume_eq_prod]
    have := lintegral_prod_mul (μ := (volume : Measure E3)) (ν := (volume : Measure (ℝ × ℝ)))
      (f := fun z => (ch.dens r z : ℝ≥0∞) * ‖u z‖ₑ ^ 2)
      (g := fun q => hb.S.indicator (1 : ℝ × ℝ → ℝ≥0∞) q)
      (((ch.measurable_dens r).coe_nnreal_ennreal).mul (hu.eNorm.pow_const 2)).aemeasurable
      ((measurable_one.indicator hb.measurableSet_S).aemeasurable)
    rw [show (fun n : E3 × ℝ × ℝ => hb.S.indicator (1 : ℝ × ℝ → ℝ≥0∞) n.2 *
        ((ch.dens r n.1 : ℝ≥0∞) * ‖u n.1‖ₑ ^ 2)) = fun n : E3 × ℝ × ℝ =>
        (ch.dens r n.1 : ℝ≥0∞) * ‖u n.1‖ₑ ^ 2 * hb.S.indicator (1 : ℝ × ℝ → ℝ≥0∞) n.2 from
        funext fun n => mul_comm _ _, this, lintegral_indicator_one hb.measurableSet_S, mul_comm,
      ScatChart.measureF, lintegral_withDensity_eq_lintegral_mul _
        (ch.measurable_dens r).coe_nnreal_ennreal (hu.eNorm.pow_const 2)]
    rfl
  have s3 : ∀ t ∈ I, ∫⁻ n, fam.ρ n * (w (fam.Φ (-t) n) / fam.ρ (fam.Φ (-t) n) *
      fieldSq ch u n) ≤ L * (volume hb.S * ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ch.measureF r) := fun t ht => by
    rw [← hprod, ← lintegral_const_mul _ hG]
    exact lintegral_mono fun n => flow_integrand_le hb u (abs_le.2 ht) n
  calc ∫⁻ m, babs fam F u m ^ 2 ∂curveMeasure fam.toCurveFamily r
      ≤ K * ∫⁻ t in I, ∫⁻ n, fam.ρ n * (w (fam.Φ (-t) n) / fam.ρ (fam.Φ (-t) n) *
        fieldSq ch u n) := s1.trans_eq s2
    _ ≤ K * ∫⁻ _ in I, L * (volume hb.S * ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ch.measureF r) := by
        gcongr K * ?_
        exact setLIntegral_mono' measurableSet_Icc s3
    _ = hb.C * ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ch.measureF r := by
        rw [setLIntegral_const, volume_Icc_T, TransformBounds.C]; ring

include hb in
/-- **The normal form is bounded by the `L2F` norm**: `BFform F r u ≤ C ∫ ‖u‖² dμ_r`. -/
theorem BFform_le {u : E3 → Sym6} (hu : Measurable u)
    (hBF : Measurable (fun m : E3 × ℝ × ℝ => fam.BF F u m.1 m.2.1 m.2.2)) :
    fam.BFform F r u ≤ hb.C * ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ch.measureF r := by
  rw [BFform_eq_curveMeasure fam.toCurveFamily F r u hb.measurable_χ hBF]
  refine le_trans (lintegral_mono fun m => ?_) (lintegral_babs_sq_le hb hu)
  gcongr
  exact eNorm_integral_le_lintegral_eNorm _

end Main


end MathlibExt.Analysis.Scattering.CurveTransformL2F3D
