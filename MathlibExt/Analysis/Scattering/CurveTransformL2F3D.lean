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

For a flow family (`TrueKernelFlow3D.FlowCurveFamily`, whose flow fields form the shared
`InvariantFlow`), the base-point-weighted ray transform
`B_F u (z, λ, θ) = ∫ 1_Ω(γ_t) e^{F(1/x(γ_t) - 1/x(z))} ⟪γ̇ ⊗ γ̇, u(γ_t)⟫ dt` is a continuous linear
map `L2F r → L²(curve data)`, the curve data carrying the normal-form measure
`χ(λ)² 1_{(0,2π]}(θ) dens_r(z) dz dλ dθ` (`curveMeasure`; `BFform_eq_curveMeasure`).

* `TransformBounds`: the comparison constants, as named hypotheses. On the support of the weight
  and while the curve is in the region: an exit time `T`, a bound `E` on the conjugation weight
  `e^{F(1/x(γ_t) - 1/x(z))}` (the statement is false without it), a velocity bound `V`, and
  `dens_r(z) ≤ D dens_r(γ_t)`; for `|t| ≤ T`: the `(λ, θ)` data stay in a set `S` of finite measure
  and `ρ(Φ_t m) ≤ P ρ(m)`. Plus `|χ| ≤ X` and measurability of `x`, `χ` and the velocities.
* `lintegral_babs_sq_le`: `∫ (∫ |integrand| dt)² d(curve data) ≤ C ∫ ‖u‖² dμ_r` for measurable `u`,
  `C = (2T)² (E V)² P X² D |S|`, by Cauchy–Schwarz along each curve (`babs_sq_le`) and the change
  of variables `m = Φ_{-t} n` under the invariant measure (`InvariantFlow.lintegral_comp_div`).
  `BFform_le` is the normal-form corollary.
* `bfCLM`: the continuous linear map, `norm_bfCLM_le : ‖bfCLM‖ ≤ √C`, and `bfCLM_ae_eq`:
  `bfCLM f` is the class of `B_F u` for every measurable representative `u` of `f`
  (so `I(dsF v) = [B_F(dsF v)]`).
* `bfCLM_hI`: the hypothesis `hI` of `PotentialsKilled3D.potSpace_killed` for `I = bfCLM`, so that
  theorem gives `bfCLM p = 0` on `potSpace F r` (with `measurable_dsF` for test one-forms).
* Non-vacuity: `nonempty_transformBounds_slab` and `slab_curveWeight_ne_zero` (the parabolic flow
  family on the slab `-2 < z₀ < -1` of the model chart, `r = 2`).

## Scope

The hypotheses of `TransformBounds` are discharged here only for the slab model. For the true
family on the polar chart they are owed by the rungs that build it (exit time and the
conjugation-ratio bound from convexity, the Liouville density and its comparability, the bounded
`(λ, θ)` range). `potSpace_killed` lives on another branch (#1679), so its application to `bfCLM`
is left to the consumer (5d): `potSpace_killed hg F r hesc (bfCLM hb) (bfCLM_hI hb) hp`.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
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
  calc (∫⁻ a, g a ∂ν) ^ 2
      ≤ ((ν univ) ^ (1 / (2 : ℝ)) * (∫⁻ a, g a ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ 2 := h2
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
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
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
  have h1 : babs fam F u m ≤
      ((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) * ∫⁻ t in Icc (-(hb.T : ℝ)) hb.T, g t := by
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
  calc babs fam F u m ^ 2
      ≤ (((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) * ∫⁻ t in Icc (-(hb.T : ℝ)) hb.T, g t) ^ 2 :=
        pow_le_pow_left₀ bot_le h1 2
    _ = ((hb.E * hb.V : ℝ≥0) : ℝ≥0∞) ^ 2 * (∫⁻ t in Icc (-(hb.T : ℝ)) hb.T, g t) ^ 2 :=
        mul_pow _ _ _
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
    rw [curveMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hw ((measurable_babs hb hu).pow_const 2)]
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


/-! ## The continuous linear map on `L2F` -/

section CLM

variable {ch : ScatChart} {fam : FlowCurveFamily ch} {F r : ℝ} (hb : TransformBounds fam F r)

theorem eLpNorm_two_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {ν : Measure α}
    {g : α → E} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g 2 ν = (∫⁻ a, ‖g a‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat]
  congr 2
  funext a
  exact ENNReal.rpow_two _

theorem bfIntegrand_add (u v : E3 → Sym6) (m : E3 × ℝ × ℝ) (t : ℝ) :
    fam.bfIntegrand F (u + v) m t = fam.bfIntegrand F u m t + fam.bfIntegrand F v m t := by
  simp only [FlowCurveFamily.bfIntegrand, Pi.add_apply, inner_add_right]; ring

theorem bfIntegrand_sub (u v : E3 → Sym6) (m : E3 × ℝ × ℝ) (t : ℝ) :
    fam.bfIntegrand F (u - v) m t = fam.bfIntegrand F u m t - fam.bfIntegrand F v m t := by
  simp only [FlowCurveFamily.bfIntegrand, Pi.sub_apply, inner_sub_right]; ring

theorem bfIntegrand_smul (c : ℂ) (u : E3 → Sym6) (m : E3 × ℝ × ℝ) (t : ℝ) :
    fam.bfIntegrand F (c • u) m t = c * fam.bfIntegrand F u m t := by
  simp only [FlowCurveFamily.bfIntegrand, Pi.smul_apply, inner_smul_right]; ring

include hb in
theorem measurable_BF {u : E3 → Sym6} (hu : Measurable u) :
    Measurable fun m : E3 × ℝ × ℝ => fam.BF F u m.1 m.2.1 m.2.2 :=
  ((measurable_bfIntegrand fam F hu hb.measurable_x hb.measurable_vel).stronglyMeasurable
    |>.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

include hb in
/-- Off a null set of curve data the integrand of a finite-norm field is integrable in `t`. -/
theorem ae_integrable_bfIntegrand {u : E3 → Sym6} (hu : Measurable u)
    (hfin : ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ch.measureF r < ⊤) :
    ∀ᵐ m ∂curveMeasure fam.toCurveFamily r, Integrable (fam.bfIntegrand F u m) := by
  have h := (lintegral_babs_sq_le hb hu).trans_lt (ENNReal.mul_lt_top hb.C_lt_top hfin)
  filter_upwards [ae_lt_top ((measurable_babs hb hu).pow_const 2) h.ne] with m hm
  refine ⟨((measurable_bfIntegrand fam F hu hb.measurable_x hb.measurable_vel).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  have : babs fam F u m < ⊤ := by
    by_contra h'; rw [not_lt, top_le_iff] at h'; simp [h'] at hm
  exact this

include hb in
/-- **Representatives do not matter**: measurable `u =ᵐ[μ_r] v` give `B_F u = B_F v` for almost
every curve datum. -/
theorem BF_ae_congr {u v : E3 → Sym6} (hu : Measurable u) (hv : Measurable v)
    (huv : u =ᵐ[ch.measureF r] v) :
    (fun m : E3 × ℝ × ℝ => fam.BF F u m.1 m.2.1 m.2.2) =ᵐ[curveMeasure fam.toCurveFamily r]
      fun m => fam.BF F v m.1 m.2.1 m.2.2 := by
  have h0 : ∫⁻ z, ‖(u - v) z‖ₑ ^ 2 ∂ch.measureF r = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [huv] with z hz; simp [hz]
  have h := lintegral_babs_sq_le hb (hu.sub hv)
  rw [h0, mul_zero, nonpos_iff_eq_zero,
    lintegral_eq_zero_iff ((measurable_babs hb (hu.sub hv)).pow_const 2)] at h
  filter_upwards [h] with m hm
  simp only [Pi.zero_apply, babs] at hm
  have hm' := (pow_eq_zero_iff two_ne_zero).1 hm
  rw [lintegral_eq_zero_iff (show Measurable fun t => ‖fam.bfIntegrand F (u - v) m t‖ₑ from
    ((measurable_bfIntegrand fam F (hu.sub hv) hb.measurable_x
    hb.measurable_vel).comp (measurable_const.prodMk measurable_id)).eNorm)] at hm'
  change ∫ t, fam.bfIntegrand F u m t = ∫ t, fam.bfIntegrand F v m t
  refine integral_congr_ae ?_
  filter_upwards [hm'] with t ht
  simp only [Pi.zero_apply, eNorm_eq_zero, bfIntegrand_sub] at ht
  exact sub_eq_zero.1 ht

/-- The measurable representative of a class in `L2F`. -/
def rep (f : ch.L2F r) : E3 → Sym6 := (Lp.aestronglyMeasurable f).mk f

theorem measurable_rep (f : ch.L2F r) : Measurable (rep f) :=
  (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable

theorem rep_ae_eq (f : ch.L2F r) : (rep f : E3 → Sym6) =ᵐ[ch.measureF r] f :=
  (Lp.aestronglyMeasurable f).ae_eq_mk.symm

theorem lintegral_rep_sq (f : ch.L2F r) :
    ∫⁻ z, ‖rep f z‖ₑ ^ 2 ∂ch.measureF r = eLpNorm f 2 (ch.measureF r) ^ (2 : ℝ) := by
  rw [eLpNorm_congr_ae (rep_ae_eq f).symm, eLpNorm_two_eq (measurable_rep f).aestronglyMeasurable,
    ← ENNReal.rpow_mul]
  norm_num

theorem lintegral_rep_sq_lt_top (f : ch.L2F r) : ∫⁻ z, ‖rep f z‖ₑ ^ 2 ∂ch.measureF r < ⊤ := by
  rw [lintegral_rep_sq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top f)

include hb in
theorem eLpNorm_BF_le {u : E3 → Sym6} (hu : Measurable u) :
    eLpNorm (fun m : E3 × ℝ × ℝ => fam.BF F u m.1 m.2.1 m.2.2) 2 (curveMeasure fam.toCurveFamily r)
      ≤ hb.C ^ (1 / 2 : ℝ) * (∫⁻ z, ‖u z‖ₑ ^ 2 ∂ch.measureF r) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_two_eq (measurable_BF hb hu).aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine le_trans (lintegral_mono fun m => ?_) (lintegral_babs_sq_le hb hu)
  gcongr
  exact eNorm_integral_le_lintegral_eNorm _

include hb in
theorem memLp_BF (f : ch.L2F r) :
    MemLp (fun m : E3 × ℝ × ℝ => fam.BF F (rep f) m.1 m.2.1 m.2.2) 2
      (curveMeasure fam.toCurveFamily r) := by
  exact (eLpNorm_BF_le hb (measurable_rep f)).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb.C_lt_top.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_rep_sq_lt_top f).ne))

/-- The weighted ray transform as a linear map `L2F → L²(curve data)`. -/
def bfLinear : ch.L2F r →ₗ[ℂ] Lp ℂ 2 (curveMeasure fam.toCurveFamily r) where
  toFun f := (memLp_BF hb f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have hsum : rep (f + g) =ᵐ[ch.measureF r] rep f + rep g := by
      filter_upwards [rep_ae_eq (f + g), rep_ae_eq f, rep_ae_eq g, Lp.coeFn_add f g]
        with z h1 h2 h3 h4
      rw [Pi.add_apply, h1, h4, Pi.add_apply, h2, h3]
    have hc := BF_ae_congr hb (measurable_rep (f + g))
      ((measurable_rep f).add (measurable_rep g)) hsum
    filter_upwards [hc, ae_integrable_bfIntegrand hb (measurable_rep f) (lintegral_rep_sq_lt_top f),
      ae_integrable_bfIntegrand hb (measurable_rep g) (lintegral_rep_sq_lt_top g)] with m h1 h2 h3
    rw [h1]
    change ∫ t, fam.bfIntegrand F (rep f + rep g) m t =
      (∫ t, fam.bfIntegrand F (rep f) m t) + ∫ t, fam.bfIntegrand F (rep g) m t
    simp_rw [bfIntegrand_add]
    exact integral_add h2 h3
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have hs : rep (c • f) =ᵐ[ch.measureF r] c • rep f := by
      filter_upwards [rep_ae_eq (c • f), rep_ae_eq f, Lp.coeFn_smul c f] with z h1 h2 h3
      rw [Pi.smul_apply, h1, h3, Pi.smul_apply, h2]
    have hc := BF_ae_congr hb (measurable_rep (c • f)) ((measurable_rep f).const_smul c) hs
    filter_upwards [hc] with m h1
    rw [h1]
    change ∫ t, fam.bfIntegrand F (c • rep f) m t = c * ∫ t, fam.bfIntegrand F (rep f) m t
    simp_rw [bfIntegrand_smul]
    exact integral_const_mul _ _

/-- **Rung 5c-I: the weighted ray transform `B_F` is a continuous linear map
`L2F r → L²(curve data, χ(λ)² 1_{(0,2π]}(θ) dens_r(z) dz dλ dθ)`**, with norm at most
`√C`, `C = (2T)² (E V)² · P X² D · |S|` (`TransformBounds.C`). -/
def bfCLM : ch.L2F r →L[ℂ] Lp ℂ 2 (curveMeasure fam.toCurveFamily r) :=
  (bfLinear hb).mkContinuous (hb.C ^ (1 / 2 : ℝ)).toReal fun f => by
    change ‖(memLp_BF hb f).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb.C_lt_top.ne).ne (Lp.eLpNorm_ne_top f)) ?_
    refine (eLpNorm_BF_le hb (measurable_rep f)).trans_eq ?_
    rw [lintegral_rep_sq, ← ENNReal.rpow_mul]
    norm_num

theorem norm_bfCLM_le : ‖bfCLM hb‖ ≤ (hb.C ^ (1 / 2 : ℝ)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- **`I f` is the class of `B_F u` for every measurable representative `u` of `f`** (the review's
optional restatement `I(dsF v) = J(B_F(dsF v))`, here with `J` the class map). -/
theorem bfCLM_ae_eq {f : ch.L2F r} {u : E3 → Sym6} (hu : Measurable u)
    (hfu : (f : E3 → Sym6) =ᵐ[ch.measureF r] u) :
    (bfCLM hb f : E3 × ℝ × ℝ → ℂ) =ᵐ[curveMeasure fam.toCurveFamily r]
      fun m => fam.BF F u m.1 m.2.1 m.2.2 :=
  (MemLp.coeFn_toLp (memLp_BF hb f)).trans
    (BF_ae_congr hb (measurable_rep f) hu ((rep_ae_eq f).trans hfu))

end CLM


/-! ## Discharging the hypothesis of `potSpace_killed` -/

section Killed

variable {ch : ScatChart}

theorem continuous_toSym6 : Continuous toSym6 := by
  unfold toSym6
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  exact continuous_const.mul ((continuous_apply _).comp (continuous_apply _))

/-- For a test one-form `v`, `dsF v` is measurable (it is continuous on the region and vanishes
off it). -/
theorem measurable_dsF (F : ℝ) {v : E3 → Vec3C} (hv : ch.IsTestField v) :
    Measurable (ch.dsF F v) := by
  classical
  have hw : ∀ k, ContDiff ℝ 1 fun z => (((Real.exp (F / ch.x z) : ℝ) : ℂ) • v z : Vec3C) k :=
    ch.contDiff_conjField F hv
  have hfd : ∀ i j : Fin 3, Continuous fun z =>
      ch.frameD (fun z => ((Real.exp (F / ch.x z) : ℝ) : ℂ) • v z) z i j := fun i j =>
    ((hw j).continuous_fderiv one_ne_zero).clm_apply ((ch.contDiff_frame i).continuous)
  have hΓ : ∀ k i j, Continuous fun z => (ch.Γs z k i j : ℂ) := fun k i j =>
    Complex.continuous_ofReal.comp
      ((((ch.contDiff_Γ k i j).continuous).add ((ch.contDiff_Γ k j i).continuous)).div_const 2)
  have hwc : ∀ k, Continuous fun z => (((Real.exp (F / ch.x z) : ℝ) : ℂ) • v z : Vec3C) k :=
    fun k => (hw k).continuous
  have hds : Continuous fun z =>
      toSym6 (ch.dsym (fun z => ((Real.exp (F / ch.x z) : ℝ) : ℂ) • v z) z) := by
    refine continuous_toSym6.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    unfold ScatChart.dsym
    exact (((hfd i j).add (hfd j i)).div_const 2).sub
      (continuous_finsetSum _ fun k _ => (hΓ k i j).mul (hwc k))
  have hon : ContinuousOn (ch.dsF F v) ch.region := by
    unfold ScatChart.dsF
    exact (ch.contDiffOn_expC (-F)).continuousOn.smul hds.continuousOn
  have heq : ch.dsF F v = ch.region.piecewise (ch.dsF F v) (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ ch.region
    · simp [piecewise_eq_of_mem _ _ _ hz]
    · simp [piecewise_eq_of_notMem _ _ _ hz, ch.dsF_eq_zero_of_notMem_region F hv hz]
  rw [heq]
  exact hon.measurable_piecewise continuousOn_const ch.isOpen_region.measurableSet

variable {fam : FlowCurveFamily ch} {F r : ℝ} (hb : TransformBounds fam F r)

/-- **The hypothesis `hI` of `PotentialsKilled3D.potSpace_killed`, for `I = bfCLM`**: if a class `f`
is that of `dsF v` (`v` a test one-form) and `B_F(dsF v)` vanishes everywhere, then `I f = 0`.
So `potSpace_killed` applies to `bfCLM` and gives `bfCLM p = 0` for every `p ∈ potSpace F r`. -/
theorem bfCLM_hI (v : E3 → Vec3C) (hv : ch.IsTestField v) (f : ch.L2F r)
    (hf : (f : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v)
    (h0 : ∀ z lam θ, fam.BF F (ch.dsF F v) z lam θ = 0) : bfCLM hb f = 0 := by
  have h := bfCLM_ae_eq hb (measurable_dsF F hv) hf
  simp_rw [h0] at h
  exact (Lp.eq_zero_iff_ae_eq_zero).2 h

end Killed


/-! ## Non-vacuity: a slab chart where every comparison constant is explicit -/

section Slab

/-- The model chart (`a₁ = a₂ = 1`, `b = 0`) cut to the slab `-2 < z₀ < -1`, where `x = -1/z₀`
lies in `(1/2, 1)`. -/
def slabChart : ScatChart :=
  { modelChart 1 1 0 with
    region := {z : E3 | -2 < z 0 ∧ z 0 < -1}
    isOpen_region := (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
    contDiffOn_x := (modelChart 1 1 0).contDiffOn_x.mono fun z hz =>
      show z 0 < 0 from hz.2.trans (by norm_num)
    x_pos := fun z hz => (modelChart 1 1 0).x_pos z (show z 0 < 0 from hz.2.trans (by norm_num))
    frame_bound := fun z _ i m _ => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [modelChart]
      · simp only [modelChart]; rw [iteratedFDeriv_const_of_ne hm.ne']; simp }

/-- The cutoff `1_{[-1, 1]}` in `λ`. -/
def slabχ : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator 1

/-- The model flow family (parabolic rays `z₀ + λt + t²`, `ρ = 1`) on the slab chart. -/
def slabFlowFamily : FlowCurveFamily slabChart :=
  let G := modelFlowFamily 1 1 0 slabχ
  { toCurveFamily :=
      { γ := G.γ, vel := G.vel, χ := G.χ, start := G.start, hasDerivAt_γ := G.hasDerivAt_γ }
    Φ := G.Φ, Φ_zero := G.Φ_zero, Φ_add := G.Φ_add, fst_Φ := G.fst_Φ, γ_Φ := G.γ_Φ,
    vel_Φ := G.vel_Φ, measurable_Φ := G.measurable_Φ, ρ := G.ρ, measurable_ρ := G.measurable_ρ,
    ρ_pos := G.ρ_pos, ρ_lt_top := G.ρ_lt_top, liouville := G.liouville }

theorem slab_γ0 (m : E3 × ℝ × ℝ) (t : ℝ) :
    (slabFlowFamily.γ m.1 m.2.1 m.2.2 t) 0 = m.1 0 + (m.2.1 * t + t ^ 2) := by
  simp [slabFlowFamily, modelFlowFamily, modelFamily, parabolicRay, parabolicShift, bendForm,
    Real.cos_sq_add_sin_sq]

theorem slab_Φ (t : ℝ) (m : E3 × ℝ × ℝ) :
    slabFlowFamily.Φ t m = (slabFlowFamily.γ m.1 m.2.1 m.2.2 t, (m.2.1 + 2 * t, m.2.2)) := by
  simp [slabFlowFamily, modelFlowFamily, modelFlow, modelFamily, bendForm, Real.cos_sq_add_sin_sq]

theorem slab_vel (m : E3 × ℝ × ℝ) (t : ℝ) :
    slabFlowFamily.vel m.1 m.2.1 m.2.2 t = parabolicVel 1 1 0 m.2.1 m.2.2 t := rfl

/-- On the support of the slab weight, `z` is in the slab and `|λ| ≤ 1`. -/
theorem slab_support {r : ℝ} {m : E3 × ℝ × ℝ}
    (hm : curveWeight slabFlowFamily.toCurveFamily r m ≠ 0) :
    m.1 ∈ slabChart.region ∧ m.2.1 ∈ Icc (-1 : ℝ) 1 ∧ m.2.2 ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
  unfold curveWeight at hm
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    apply hm
    simp [ScatChart.dens, indicator_of_notMem h]
  · by_contra h
    apply hm
    simp [slabFlowFamily, modelFlowFamily, modelFamily, slabχ, indicator_of_notMem h]
  · by_contra h
    apply hm
    simp [indicator_of_notMem h]


theorem slab_x (z : E3) : slabChart.x z = -(z 0)⁻¹ := rfl

theorem slab_dens_two {z : E3} (hz : z ∈ slabChart.region) : slabChart.dens 2 z = 1 := by
  simp [ScatChart.dens, ScatChart.weight, indicator_of_mem hz]
  norm_num

theorem norm_parabolicVel_le {lam θ t : ℝ} (hl : |lam| ≤ 1) (ht : |t| ≤ 2) :
    ‖parabolicVel 1 1 0 lam θ t‖ ≤ 7 := by
  unfold parabolicVel
  have hb : bendForm 1 1 0 (Real.cos θ) (Real.sin θ) = 1 := by
    simp [bendForm, Real.cos_sq_add_sin_sq]
  rw [hb]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have h1 : |lam + 2 * t| ≤ 5 := by
    rw [abs_le] at hl ht ⊢; constructor <;> linarith
  linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]

/-- **Non-vacuity of `TransformBounds`**: on the slab chart, the parabolic flow family with cutoff
`1_{[-1,1]}` meets every hypothesis (`r = 2`, any `F`), with `T = 2`, `E = e^{|F|}`, `X = D = P = 1`
and `S = [-5, 5] × [0, 2π]`, while its curve-data weight is not zero
(`slab_curveWeight_ne_zero`). -/
theorem nonempty_transformBounds_slab (F : ℝ) : Nonempty (TransformBounds slabFlowFamily F 2) := by
  obtain ⟨V, hV⟩ := (isCompact_closedBall (0 : E3) 7).exists_bound_of_continuousOn
    continuous_symPair.continuousOn
  have key : ∀ m : E3 × ℝ × ℝ, curveWeight slabFlowFamily.toCurveFamily 2 m ≠ 0 → ∀ t,
      slabFlowFamily.γ m.1 m.2.1 m.2.2 t ∈ slabChart.region → |t| ≤ 2 := by
    intro m hm t hγ
    obtain ⟨hz, hl, -⟩ := slab_support hm
    have h0 := slab_γ0 m t
    obtain ⟨h1, h2⟩ := hγ
    obtain ⟨h3, h4⟩ := hz
    obtain ⟨h5, h6⟩ := hl
    rw [h0] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨{
    T := 2
    E := (Real.exp |F|).toNNReal
    V := V.toNNReal
    X := 1
    D := 1
    P := 1
    S := Icc (-5 : ℝ) 5 ×ˢ Icc 0 (2 * Real.pi)
    measurableSet_S := measurableSet_Icc.prod measurableSet_Icc
    volume_S_lt_top := ?_
    measurable_x := ?_
    measurable_χ := measurable_one.indicator measurableSet_Icc
    measurable_vel := ?_
    χ_le := ?_
    exit := fun m hm t hγ => by simpa using key m hm t hγ
    ratio := ?_
    vel_le := ?_
    dens_ratio := ?_
    box := ?_
    ρ_ratio := ?_ }⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.inv).neg
  · apply Continuous.measurable
    simp only [slab_vel]
    unfold parabolicVel bendForm
    fun_prop
  · intro lam
    simp only [slabFlowFamily, modelFlowFamily, modelFamily, slabχ, NNReal.coe_one]
    by_cases h : lam ∈ Icc (-1 : ℝ) 1 <;> simp [h]
  · intro m hm t hγ
    obtain ⟨hz, -, -⟩ := slab_support hm
    have h0 := slab_γ0 m t
    obtain ⟨h1, h2⟩ := hγ
    obtain ⟨h3, h4⟩ := hz
    rw [h0] at h1 h2
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    rw [slab_x, slab_x, div_neg, div_neg, div_inv_eq_mul, div_inv_eq_mul, h0]
    have hd : |m.2.1 * t + t ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc -(F * (m.1 0 + (m.2.1 * t + t ^ 2))) - -(F * m.1 0) = -(F * (m.2.1 * t + t ^ 2)) := by
          ring
      _ ≤ |F * (m.2.1 * t + t ^ 2)| := neg_le_abs _
      _ = |F| * |m.2.1 * t + t ^ 2| := abs_mul _ _
      _ ≤ |F| * 1 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = |F| := mul_one _
  · intro m hm t hγ
    obtain ⟨-, hl, -⟩ := slab_support hm
    have ht := key m hm t hγ
    have hv := hV (slabFlowFamily.vel m.1 m.2.1 m.2.2 t) (by
      rw [Metric.mem_closedBall, dist_zero_right, slab_vel]
      exact norm_parabolicVel_le (abs_le.2 hl) ht)
    exact hv.trans (Real.le_coe_toNNReal V)
  · intro m hm t hγ
    obtain ⟨hz, -, -⟩ := slab_support hm
    rw [slab_dens_two hz, slab_dens_two hγ]
    simp
  · intro m hm t ht
    obtain ⟨-, hl, hθ⟩ := slab_support hm
    rw [slab_Φ]
    refine ⟨⟨?_, ?_⟩, ⟨hθ.1.le, hθ.2⟩⟩ <;>
      · have := abs_le.1 ht; have := hl.1; have := hl.2; push_cast at *; linarith
  · intro m _ t _
    simp [slabFlowFamily, modelFlowFamily]

/-- The slab weight is not zero (at `z = (-3/2, 0, 0)`, `λ = 0`, `θ = 1`), so the bound there is
not vacuous. -/
theorem slab_curveWeight_ne_zero :
    curveWeight slabFlowFamily.toCurveFamily 2
      (EuclideanSpace.single 0 (-3 / 2 : ℝ), 0, 1) ≠ 0 := by
  have hz : (EuclideanSpace.single 0 (-3 / 2 : ℝ) : E3) ∈ slabChart.region := by
    simp only [slabChart]
    constructor <;> simp <;> norm_num
  have hθ : (1 : ℝ) ∈ Ioc (0 : ℝ) (2 * Real.pi) := ⟨one_pos, by linarith [Real.two_le_pi]⟩
  unfold curveWeight
  rw [slab_dens_two hz, indicator_of_mem hθ]
  simp [slabFlowFamily, modelFlowFamily, modelFamily, slabχ]


/-- The slab model's curve-data measure is not zero: its weight is `1` on
`slab × [-1, 1] × (0, 2π]`, a set of positive measure. -/
theorem curveMeasure_slab_ne_zero : curveMeasure slabFlowFamily.toCurveFamily 2 ≠ 0 := by
  set S0 : Set (E3 × ℝ × ℝ) := slabChart.region ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Ioc 0 (2 * Real.pi))
  have hS0 : MeasurableSet S0 := slabChart.isOpen_region.measurableSet.prod
    (measurableSet_Icc.prod measurableSet_Ioc)
  have hreg : (volume : Measure E3) slabChart.region ≠ 0 :=
    (slabChart.isOpen_region.measure_pos volume
      ⟨EuclideanSpace.single 0 (-3 / 2 : ℝ), by
        simp only [slabChart]; constructor <;> simp <;> norm_num⟩).ne'
  have hvol : volume S0 ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Ioc]
    refine mul_ne_zero hreg (mul_ne_zero ?_ ?_) <;> simp [Real.pi_pos]
  have hle : S0.indicator 1 ≤ curveWeight slabFlowFamily.toCurveFamily 2 := fun m => by
    by_cases hm : m ∈ S0
    · rw [indicator_of_mem hm, Pi.one_apply]
      obtain ⟨hz, hl, hθ⟩ := hm
      unfold curveWeight
      rw [slab_dens_two hz, indicator_of_mem hθ]
      simp [slabFlowFamily, modelFlowFamily, modelFamily, slabχ, indicator_of_mem hl]
    · simp [indicator_of_notMem hm]
  intro h
  have h1 := congrArg (fun μ : Measure (E3 × ℝ × ℝ) => μ univ) h
  simp only [curveMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    FunLike.coe_zero, Pi.zero_apply] at h1
  apply hvol
  rw [← lintegral_indicator_one hS0]
  exact le_antisymm ((lintegral_mono hle).trans h1.le) bot_le


end Slab

end MathlibExt.Analysis.Scattering.CurveTransformL2F3D
