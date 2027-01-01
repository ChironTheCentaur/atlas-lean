/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D

/-!
# Step 3 of rung 5d: the cut-off solenoidal part

Let `u ∈ L²(μ_r)`, `g₂ = solProj u` its solenoidal part and `p₀ = u − g₂` its potential part, a
graph-norm limit (`w n → v`, `dsF (w n) → p₀`, `w n` test fields). For a smooth cutoff `ψ` with
`0 ≤ ψ ≤ 1` and `(1 − ψ) u = 0`, step 3 reads `P = ψ g₂` through `(★sol′)`:

* `P = g₂ + a + q` with `a = sym(dψ ⊗ v)` and `q = (1 − ψ) p₀ − a ∈ potSpace` (`pot_part`: the
  approximants are `(1 − ψ) w n`), so `N P = N a` when `N g₂ = 0` and `N` kills potentials;
* `δ_F P = ι(−b)` with `b = (dψ) ⌟ g₂` (`BoxData.div_cutoff`, `g₂ ⊥ potSpace`);
* `‖a‖, ‖b‖ ≤ 3 A Z`, `A = sup |V_i ψ|`, `Z² = ∫_S (‖v‖² + ‖p₀‖²)` over a set `S` that holds every
  point where `dψ ≠ 0` (there `0 < ψ < 1`, so `u = 0` and `g₂ = −p₀`).

With step 4's `Z ≤ C′ ‖P‖` and `A` small, `steps34_zero` gives `P = 0`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal InnerProductSpace ContDiff
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.ScatKorn3D (symD)
open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D

namespace MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D

/-! ## The commutator term and the extremes of a cutoff -/

/-- A cutoff with values in `[0, 1]` has `dψ = 0` where it is `1`. -/
theorem fderiv_eq_zero_of_eq_one {ψ : E3 → ℝ} (h01 : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) {z : E3}
    (hz : ψ z = 1) : fderiv ℝ ψ z = 0 :=
  IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => by rw [hz]; exact (h01 y).2)

/-- A cutoff with values in `[0, 1]` has `dψ = 0` where it is `0`. -/
theorem fderiv_eq_zero_of_eq_zero {ψ : E3 → ℝ} (h01 : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) {z : E3}
    (hz : ψ z = 0) : fderiv ℝ ψ z = 0 :=
  IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => by rw [hz]; exact (h01 y).1)

/-- The commutator term `sym(dψ ⊗ v)` (frame components). -/
def commT (ch : ScatChart) (ψ : E3 → ℝ) (v : E3 → Vec3C) (z : E3) : Sym6 :=
  toSym6 (symD fun i j => (fderiv ℝ ψ z (ch.frame z i) : ℂ) * v z j)

theorem continuous_commT_aux :
    Continuous fun q : (Fin 3 → ℝ) × Vec3C =>
      toSym6 (symD fun i j => ((q.1 i : ℝ) : ℂ) * q.2 j) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_const.mul ?_)
  have h : ∀ i j : Fin 3, Continuous fun q : (Fin 3 → ℝ) × Vec3C => ((q.1 i : ℝ) : ℂ) * q.2 j :=
    fun i j => (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
  exact ((h _ _).add (h _ _)).div_const _

theorem commT_sub (ch : ScatChart) (ψ : E3 → ℝ) (v v' : E3 → Vec3C) (z : E3) :
    commT ch ψ v z - commT ch ψ v' z = commT ch ψ (v - v') z := by
  unfold commT; rw [CollarAssembly3D.toSym6_symD_sub]; rfl

theorem norm_commT_le (ch : ScatChart) {ψ : E3 → ℝ} {v : E3 → Vec3C} {z : E3} {A : ℝ}
    (hA : ∀ i, |fderiv ℝ ψ z (ch.frame z i)| ≤ A) : ‖commT ch ψ v z‖ ≤ 3 * A * ‖v z‖ := by
  rw [mul_assoc]
  exact PotentialsCutoff3D.norm_toSym6_symD_le fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hA i

theorem continuous_dψ (ch : ScatChart) {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous fun z i => fderiv ℝ ψ z (ch.frame z i) :=
  continuous_pi fun i =>
    (hψ.continuous_fderiv (by simp)).clm_apply (ch.contDiff_frame i).continuous

theorem aesm_commT (ch : ScatChart) {μ : Measure E3} {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {v : E3 → Vec3C} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (commT ch ψ v) μ :=
  continuous_commT_aux.comp_aestronglyMeasurable
    ((continuous_dψ ch hψ).aestronglyMeasurable.prodMk hv)

/-- `dsF ((1 − ψ) w) = (1 − ψ) dsF w − sym(dψ ⊗ w)` on the region. -/
theorem dsF_one_sub_smul (ch : ScatChart) (F : ℝ) {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : E3 → Vec3C} (hw : ContDiff ℝ 1 w) {z : E3} (hz : z ∈ ch.region) :
    ch.dsF F (fun y => ((1 - ψ y : ℝ) : ℂ) • w y) z =
      ((1 - ψ z : ℝ) : ℂ) • ch.dsF F w z - commT ch ψ w z := by
  have hd : DifferentiableAt ℝ (fun y => 1 - ψ y) z :=
    (differentiableAt_const _).sub (hψ.differentiable (by simp) z)
  rw [PotentialsCutoff3D.dsF_smul ch F hz hd (hw.differentiable one_ne_zero z), fderiv_const_sub,
    sub_eq_add_neg]
  ext k
  simp [commT, toSym6, symD]
  ring

/-! ## Limits of potentials -/

/-- An `L²` limit of `dsF` of test fields lies in `potSpace`. -/
theorem limit_mem_potSpace (ch : ScatChart) (F r : ℝ) {w : ℕ → E3 → Vec3C} {q : E3 → Sym6}
    (hw : ∀ n, ch.IsTestField (w n)) (hq : MemLp q 2 (ch.measureF r))
    (ht : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - q) 2 (ch.measureF r)) atTop (𝓝 0)) :
    hq.toLp q ∈ ch.potSpace F r := by
  have hmem : ∀ n, MemLp (ch.dsF F (w n)) 2 (ch.measureF r) := fun n =>
    PotentialsDensity3D.memLp_dsF ch F r ((hw n).1.of_le (by exact_mod_cast le_top))
      (hw n).2.1 (hw n).2.2
  have hT := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => ch.dsF F (w n)) hmem _ hq).2 ht
  have hcl : IsClosed (ch.potSpace F r : Set (ch.L2F r)) := by
    rw [ScatChart.potSpace]; exact Submodule.isClosed_topologicalClosure _
  exact hcl.mem_of_tendsto hT (Eventually.of_forall fun n =>
    PotentialsDensity3D.dsF_mem_potSpace ch F r ((hw n).1.of_le (by exact_mod_cast le_top))
      (hw n).2.1 (hw n).2.2)

/-- **The potential part of the cut field.** For a graph-norm limit (`w n → v`,
`dsF (w n) → p`) and a smooth cutoff with `0 ≤ ψ ≤ 1` and `|V_i ψ| ≤ A` on the region,
`(1 − ψ) p − sym(dψ ⊗ v)` is in `L²` and in `potSpace` (approximants `(1 − ψ) w n`). -/
theorem pot_part (ch : ScatChart) (F r : ℝ) {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h01 : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) {A : ℝ}
    (hA : ∀ z ∈ ch.region, ∀ i, |fderiv ℝ ψ z (ch.frame z i)| ≤ A)
    {w : ℕ → E3 → Vec3C} {v : E3 → Vec3C} {p : E3 → Sym6} (hw : ∀ n, ch.IsTestField (w n))
    (hv : Tendsto (fun n => eLpNorm (w n - v) 2 (ch.measureF r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 (ch.measureF r)) atTop (𝓝 0)) :
    ∃ hq : MemLp (fun z => ((1 - ψ z : ℝ) : ℂ) • p z - commT ch ψ v z) 2 (ch.measureF r),
      hq.toLp _ ∈ ch.potSpace F r := by
  set μ := ch.measureF r
  have hwL : ∀ n, MemLp (w n) 2 μ := fun n => GraphLimitLocalZero3D.memLp_testField ch r (hw n)
  have hDL : ∀ n, MemLp (ch.dsF F (w n)) 2 μ := fun n =>
    PotentialsDensity3D.memLp_dsF ch F r ((hw n).1.of_le (by exact_mod_cast le_top))
      (hw n).2.1 (hw n).2.2
  have hvL : MemLp v 2 μ := GraphLimitLocalZero3D.memLp_of_tendsto ch hwL hv
  have hpL : MemLp p 2 μ := GraphLimitLocalZero3D.memLp_of_tendsto ch hDL hp
  have hcψ : Continuous fun z => ((1 - ψ z : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub hψ.continuous)
  have habs : ∀ z, |1 - ψ z| ≤ 1 := fun z => by
    rw [abs_le]; constructor <;> linarith [(h01 z).1, (h01 z).2]
  have hsm : ∀ {f : E3 → Sym6}, AEStronglyMeasurable f μ →
      AEStronglyMeasurable (fun z => ((1 - ψ z : ℝ) : ℂ) • f z) μ := fun hf =>
    hcψ.aestronglyMeasurable.smul hf
  have hsmle : ∀ (f : E3 → Sym6) z, ‖((1 - ψ z : ℝ) : ℂ) • f z‖ ≤ ‖f z‖ := fun f z => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (habs z)
  have hcomm : ∀ {g : E3 → Vec3C}, AEStronglyMeasurable g μ →
      ∀ᵐ z ∂μ, ‖commT ch ψ g z‖ ≤ 3 * A * ‖g z‖ := fun _ => by
    filter_upwards [PotentialsCutoff3D.ae_mem_region ch r] with z hz
    exact norm_commT_le ch (hA z hz)
  have hq : MemLp (fun z => ((1 - ψ z : ℝ) : ℂ) • p z - commT ch ψ v z) 2 μ :=
    (hpL.of_le (hsm hpL.aestronglyMeasurable) (Eventually.of_forall fun z => hsmle p z)).sub
      (hvL.of_le_mul (aesm_commT ch hψ hvL.aestronglyMeasurable) (hcomm hvL.aestronglyMeasurable))
  refine ⟨hq, ?_⟩
  have hψ' : ContDiff ℝ ∞ fun y => 1 - ψ y := contDiff_const.sub hψ
  refine limit_mem_potSpace ch F r (w := fun n y => ((1 - ψ y : ℝ) : ℂ) • w n y)
    (fun n => isTestField_smul ch hψ' (hw n)) hq ?_
  have hbound : ∀ n, eLpNorm (ch.dsF F (fun y => ((1 - ψ y : ℝ) : ℂ) • w n y) -
      fun z => ((1 - ψ z : ℝ) : ℂ) • p z - commT ch ψ v z) 2 μ ≤
      eLpNorm (ch.dsF F (w n) - p) 2 μ + ENNReal.ofReal (3 * A) * eLpNorm (w n - v) 2 μ := by
    intro n
    have hDp : AEStronglyMeasurable (ch.dsF F (w n) - p) μ :=
      (hDL n).aestronglyMeasurable.sub hpL.aestronglyMeasurable
    have hwv : AEStronglyMeasurable (w n - v) μ :=
      (hwL n).aestronglyMeasurable.sub hvL.aestronglyMeasurable
    have heq : (ch.dsF F (fun y => ((1 - ψ y : ℝ) : ℂ) • w n y) -
        fun z => ((1 - ψ z : ℝ) : ℂ) • p z - commT ch ψ v z) =ᵐ[μ]
        (fun z => ((1 - ψ z : ℝ) : ℂ) • (ch.dsF F (w n) - p) z) - commT ch ψ (w n - v) := by
      filter_upwards [PotentialsCutoff3D.ae_mem_region ch r] with z hz
      simp only [Pi.sub_apply]
      rw [dsF_one_sub_smul ch F hψ ((hw n).1.of_le (by exact_mod_cast le_top)) hz,
        ← commT_sub, smul_sub]
      abel
    rw [eLpNorm_congr_ae heq]
    refine (eLpNorm_sub_le (by norm_num)).trans
      (add_le_add ?_ ?_)
    · exact eLpNorm_mono (hsm hDp) fun z => hsmle _ z
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aesm_commT ch hψ hwv) (hcomm hwv) _
  have hlim : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 μ +
      ENNReal.ofReal (3 * A) * eLpNorm (w n - v) 2 μ) atTop (𝓝 0) := by
    have := hp.add (ENNReal.Tendsto.const_mul hv (Or.inr (ENNReal.ofReal_ne_top (r := 3 * A))))
    rwa [mul_zero, add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    hbound

/-! ## `L²` norms from lintegrals -/

theorem lintegral_sq_Lp {μ : Measure E3} {X : Type*} [NormedAddCommGroup X] (f : Lp X 2 μ) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [CollarKornClosure3D.lintegral_sq_eq (Lp.aestronglyMeasurable f), Lp.norm_def,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

theorem norm_le_of_lintegral_le {μ : Measure E3} {X : Type*} [NormedAddCommGroup X]
    (f : Lp X 2 μ) {k : ℝ} (hk : 0 ≤ k) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (k ^ 2) * M) :
    ‖f‖ ≤ k * Real.sqrt M.toReal := by
  rw [lintegral_sq_Lp, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [← Real.sqrt_sq hk, ← Real.sqrt_mul (sq_nonneg k)]
  exact Real.le_sqrt_of_sq_le h

theorem enorm_sq_le_of_norm_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {x : X} {y : Y} {k : ℝ} (h : ‖x‖ ≤ k * ‖y‖) :
    ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (k ^ 2) * ‖y‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem lintegral_sq_le_indicator {μ : Measure E3} {X : Type*} [NormedAddCommGroup X]
    {S : Set E3} (hSm : MeasurableSet S) {f : E3 → X} {G : E3 → ℝ≥0∞} {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hf : ∀ᵐ z ∂μ, ‖f z‖ₑ ^ 2 ≤ S.indicator (fun z => k * G z) z) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ ≤ k * ∫⁻ z in S, G z ∂μ := by
  refine (lintegral_mono_ae hf).trans (le_of_eq ?_)
  rw [lintegral_indicator hSm, lintegral_const_mul' _ _ hk]

/-! ## Step 3 on one chart -/

section Main

variable {K : ChartClass} (c : ChartAt K)

/-- The solenoidal part is weakly solenoidal: it reads `dsF` of every test field as `0`. -/
theorem divF_solProj_eq_zero (F : ℝ) (u : c.ch.L2F K.r) :
    ∀ w, c.ch.IsTestField w → divF c F (c.ch.solProj F K.r u) w = 0 := by
  intro w hw
  have hw1 : ContDiff ℝ 1 w := hw.1.of_le (by exact_mod_cast le_top)
  have hm := PotentialsDensity3D.memLp_dsF c.ch F K.r hw1 hw.2.1 hw.2.2
  have hpot := PotentialsDensity3D.dsF_mem_potSpace c.ch F K.r hw1 hw.2.1 hw.2.2
  have hg : c.ch.solProj F K.r u ∈ (c.ch.potSpace F K.r)ᗮ := by
    rw [ScatChart.solProj]; exact Submodule.starProjection_apply_mem _ u
  have h0 := Submodule.inner_left_of_mem_orthogonal hpot hg
  rw [MeasureTheory.L2.inner_def] at h0
  simp only [divF, hw, ite_true]
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [hz]

/-- **Step 3 on one chart.** Let `g₂ = solProj u` have `N g₂ = 0`, `N` kill the potentials, and
`p₀ = u − g₂` be the graph-norm limit (`w n → v`, `dsF (w n) → p₀`). Let `ψ` be smooth, `0 ≤ ψ ≤ 1`,
`ψ = 0` on `{x ≥ δ₀}` and on `region \ U` (`(★sol′)` is on `admSet c U`), `|V_i ψ| ≤ A` on the
region, and `u = 0` where `ψ ≠ 1`. If `S` holds every
point of the region where `dψ ≠ 0`, step 4 gives `∫_S (‖v‖² + ‖p₀‖²) ≤ C′ ‖ψ g₂‖²`, and
`C (C_U + √Λ/F) (3A) √C′ < 1`, then `ψ g₂ = 0`. -/
theorem step3_P_zero (F : ℝ) (hF : 0 < F) (D : BoxData c F)
    (N : c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r) {C δ₀ CU Λ : ℝ} (hC : 0 ≤ C) (hCU : 0 ≤ CU)
    {U : Set E3}
    (hstar : StarSolBoundOn D.B (fun u => ‖u‖) N D.div (admSet c U) C δ₀)
    (hNU : NormalUpperBoundOn D.B (fun u => ‖u‖) N CU)
    (hHZ : ∀ h, D.B.hm1Box (D.one h) ≤ ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal ‖h‖)
    (hkill : ∀ q ∈ c.ch.potSpace F K.r, N q = 0)
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h01 : ∀ z, ψ z ∈ Icc (0 : ℝ) 1)
    (hψδ : ∀ z, δ₀ ≤ c.ch.x z → ψ z = 0) (hψU : ∀ z ∈ c.ch.region, z ∉ U → ψ z = 0)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ z ∈ c.ch.region, ∀ i, |fderiv ℝ ψ z (c.ch.frame z i)| ≤ A)
    (u : c.ch.L2F K.r) (hNg : N (c.ch.solProj F K.r u) = 0)
    (hu1 : ∀ᵐ z ∂c.ch.measureF K.r, ψ z ≠ 1 → (u : E3 → Sym6) z = 0)
    {w : ℕ → E3 → Vec3C} {v : E3 → Vec3C} (hw : ∀ n, c.ch.IsTestField (w n))
    (hv : Tendsto (fun n => eLpNorm (w n - v) 2 (c.ch.measureF K.r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) -
      ((u - c.ch.solProj F K.r u : c.ch.L2F K.r) : E3 → Sym6)) 2 (c.ch.measureF K.r))
      atTop (𝓝 0))
    {S : Set E3} (hSm : MeasurableSet S)
    (hS : ∀ z ∈ c.ch.region, fderiv ℝ ψ z ≠ 0 → z ∈ S) {C' : ℝ} (hC' : 0 ≤ C')
    (h4 : ∫⁻ z in S, (‖v z‖ₑ ^ 2 +
        ‖((u - c.ch.solProj F K.r u : c.ch.L2F K.r) : E3 → Sym6) z‖ₑ ^ 2) ∂c.ch.measureF K.r ≤
      ENNReal.ofReal C' *
        ∫⁻ z, ‖((ψ z : ℝ) : ℂ) • (c.ch.solProj F K.r u : E3 → Sym6) z‖ₑ ^ 2 ∂c.ch.measureF K.r)
    (hsmall : C * (CU + Real.sqrt Λ / F) * (3 * A) * Real.sqrt C' < 1) :
    ∀ᵐ z ∂c.ch.measureF K.r, ((ψ z : ℝ) : ℂ) • (c.ch.solProj F K.r u : E3 → Sym6) z = 0 := by
  set μ := c.ch.measureF K.r with hμ
  set g := c.ch.solProj F K.r u with hg
  set p₀ : E3 → Sym6 := ((u - g : c.ch.L2F K.r) : E3 → Sym6) with hp₀
  have hwL : ∀ n, MemLp (w n) 2 μ := fun n =>
    GraphLimitLocalZero3D.memLp_testField c.ch K.r (hw n)
  have hvL : MemLp v 2 μ := GraphLimitLocalZero3D.memLp_of_tendsto c.ch hwL hv
  have hψc : Continuous fun z => ((ψ z : ℝ) : ℂ) := Complex.continuous_ofReal.comp hψ.continuous
  have hreg := PotentialsCutoff3D.ae_mem_region c.ch K.r
  -- the cut field `P = ψ g₂`
  have hPm : MemLp (fun z => ((ψ z : ℝ) : ℂ) • (g : E3 → Sym6) z) 2 μ :=
    (Lp.memLp g).of_le (hψc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
      (Eventually.of_forall fun z => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h01 z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (h01 z).2)
  set P := hPm.toLp _ with hP
  -- the commutator `a` and the potential `q`
  obtain ⟨hq, hqpot⟩ := pot_part c.ch F K.r hψ h01 hA hw hv hp
  have haL : MemLp (commT c.ch ψ v) 2 μ :=
    hvL.of_le_mul (aesm_commT c.ch hψ hvL.aestronglyMeasurable)
      (by filter_upwards [hreg] with z hz; exact norm_commT_le c.ch (hA z hz))
  set a := haL.toLp _ with ha
  set q := hq.toLp _ with hqdef
  have hPeq : P = g + a + q := by
    refine Lp.ext ?_
    filter_upwards [hPm.coeFn_toLp, Lp.coeFn_add (g + a) q, Lp.coeFn_add g a, haL.coeFn_toLp,
      hq.coeFn_toLp, Lp.coeFn_sub u g, hu1] with z h1 h2 h3 h4' h5 h6 h7
    rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4', h5, hp₀, h6, Pi.sub_apply]
    by_cases hz : ψ z = 1
    · simp only [hz, sub_self, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul]
      abel
    · rw [h7 hz]
      simp only [zero_sub, smul_neg, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
  have hNa : N P = N a := by
    rw [hPeq, map_add, map_add, hNg, hkill q hqpot, zero_add, add_zero]
  -- the divergence `b = (dψ) ⌟ g₂`
  have hbL : MemLp (fun z => contrV (fun i => fderiv ℝ ψ z (c.ch.frame z i))
      ((g : E3 → Sym6) z)) 2 μ :=
    (Lp.memLp g).of_le_mul (continuous_contrV.comp_aestronglyMeasurable
      ((continuous_dψ c.ch hψ).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable g)))
      (by filter_upwards [hreg] with z hz; exact norm_contrV_le (hA z hz) _)
  set b := hbL.toLp _ with hb
  have hδ : D.div P = D.one (-b) :=
    BoxData.div_cutoff D hψ (divF_solProj_eq_zero c F u) hPm.coeFn_toLp hbL.coeFn_toLp
  -- admissibility
  have hadm : P ∈ admSet c U δ₀ := by
    change ∀ᵐ z ∂μ, _
    filter_upwards [hPm.coeFn_toLp, hreg] with z h1 hz hnot
    rw [h1]
    by_cases hx : δ₀ ≤ c.ch.x z
    · simp [hψδ z hx]
    · have hzU : z ∉ U := fun hzU => hnot ⟨lt_of_not_ge hx, hzU⟩
      simp [hψU z hz hzU]
  -- the collar mass `M` and `Z = √M`
  set M := ∫⁻ z in S, (‖v z‖ₑ ^ 2 + ‖p₀ z‖ₑ ^ 2) ∂μ with hM
  have hPint : ∫⁻ z, ‖((ψ z : ℝ) : ℂ) • (g : E3 → Sym6) z‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (‖P‖ ^ 2) := by
    rw [← lintegral_sq_Lp]
    exact lintegral_congr_ae (by filter_upwards [hPm.coeFn_toLp] with z hz; rw [hz])
  have hMle : M ≤ ENNReal.ofReal (C' * ‖P‖ ^ 2) := by
    rw [ENNReal.ofReal_mul hC', ← hPint]; exact h4
  have hMtop : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMle
  have h3A : (0 : ℝ) ≤ 3 * A := by positivity
  have hzero : ∀ z, fderiv ℝ ψ z = 0 → ∀ i, |fderiv ℝ ψ z (c.ch.frame z i)| ≤ 0 := fun z hd i => by
    simp [hd]
  have ha_le : ‖a‖ ≤ 3 * A * Real.sqrt M.toReal := by
    refine norm_le_of_lintegral_le a h3A hMtop
      (lintegral_sq_le_indicator hSm ENNReal.ofReal_ne_top ?_)
    filter_upwards [haL.coeFn_toLp, hreg] with z h1 hz
    rw [h1]
    by_cases hd : fderiv ℝ ψ z = 0
    · have := norm_commT_le c.ch (v := v) (hzero z hd)
      have h0 : commT c.ch ψ v z = 0 := norm_le_zero_iff.1 (by simpa using this)
      simp [h0]
    · rw [indicator_of_mem (hS z hz hd)]
      exact (enorm_sq_le_of_norm_le (norm_commT_le c.ch (hA z hz))).trans
        (by gcongr; exact le_self_add)
  have hb_le : ‖b‖ ≤ 3 * A * Real.sqrt M.toReal := by
    refine norm_le_of_lintegral_le b h3A hMtop
      (lintegral_sq_le_indicator hSm ENNReal.ofReal_ne_top ?_)
    filter_upwards [hbL.coeFn_toLp, hreg, Lp.coeFn_sub u g, hu1]
      with z h1 hz h6 h7
    rw [h1]
    by_cases hd : fderiv ℝ ψ z = 0
    · have := norm_contrV_le (hzero z hd) ((g : E3 → Sym6) z)
      have h0 : contrV (fun i => fderiv ℝ ψ z (c.ch.frame z i)) ((g : E3 → Sym6) z) = 0 :=
        norm_le_zero_iff.1 (by simpa using this)
      simp [h0]
    · rw [indicator_of_mem (hS z hz hd)]
      have hψ1 : ψ z ≠ 1 := fun h1' => hd (fderiv_eq_zero_of_eq_one h01 h1')
      have hgp : ‖(g : E3 → Sym6) z‖ = ‖p₀ z‖ := by
        rw [hp₀, h6, Pi.sub_apply, h7 hψ1, zero_sub, norm_neg]
      have hle := norm_contrV_le (hA z hz) ((g : E3 → Sym6) z)
      rw [hgp] at hle
      exact (enorm_sq_le_of_norm_le hle).trans (by gcongr; exact le_add_self)
  have hZ : Real.sqrt M.toReal ≤ Real.sqrt C' * ‖P‖ := by
    have h1 : M.toReal ≤ C' * ‖P‖ ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hMle
    calc Real.sqrt M.toReal ≤ Real.sqrt (C' * ‖P‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt C' * ‖P‖ := by rw [Real.sqrt_mul hC', Real.sqrt_sq (norm_nonneg _)]
  have hP0 : ‖P‖ = 0 :=
    steps34_zero D.B (fun u => ‖u‖) N D.div (admSet c U) D.one (fun h => ‖h‖)
      (Cψ := 3 * A) (Wd := 1) hC hCU hF h3A one_pos hstar hNU hHZ hadm (congrArg _ hNa) hδ
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [div_one]; exact ha_le)
      (by rw [div_one, norm_neg]; exact hb_le) hZ hsmall
  have hP0' : P = 0 := norm_eq_zero.1 hP0
  filter_upwards [hPm.coeFn_toLp, Lp.coeFn_zero Sym6 2 μ] with z h1 h2
  rw [← h1, ← hP, hP0', h2]
  rfl

end Main

end MathlibExt.Analysis.Scattering.LocalInjectivityStep3_3D
