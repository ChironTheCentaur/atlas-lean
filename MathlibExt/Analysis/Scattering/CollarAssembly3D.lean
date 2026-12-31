/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.CollarKornClosure3D
public import MathlibExt.Analysis.Scattering.PotentialsDensity3D
public import MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D
public import MathlibExt.Analysis.Scattering.PotentialsCutoff3D
public import MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D

/-!
# The collar assembly for limits of test fields (tensor rigidity, rung 5c)

This file assembles the closure steps of rungs 5b-density and 5bd-korn with the Korn inequality
and the density step of rung 3e. A field `v₀` that is an `L²(μ_r|_S)` limit of test fields `v n`
(supported in a fixed set `S` on which Korn's inequality holds), with `dsF (v n)` converging in
`L²(μ_r|_S)` to `g`, has a weak gradient `Dv₀` on every open `U ⊆ S` with a continuous coframe, and
`wdsF v₀ Dv₀ = g` a.e. on `U`. When `g = 0` and the `v n` vanish beyond `Σ₂`, the collar Poincaré
estimate makes `v₀` vanish on the collar, and unique continuation makes it vanish on `U`.

## Main results

* `frameD_sub`, `dsF_sub`: linearity of the frame gradient and of `dsF`.
* `KornOn`: Korn's inequality on `S`, in the integral form of `ScatKornGlobal3D` (a named Prop).
  Instances: `kornOn_polar_box` (every box of the polar cap chart, from `polar_box_korn`) and
  `kornOn_witness` (the witness box of #1686, with a moving frame).
* `eLpNorm_frameD_sub_le`: `KornOn` gives the difference form of Korn that `korn_closure` takes.
* `korn_closure_li`: `korn_closure`, also exporting local integrability of `v₀` and `Dv₀`.
* `test_closure`: the assembly for test-field approximants.
* `killed_closure_zero`: with `g = 0`, unique continuation from an open set where `v₀ = 0`.
* `collar_killed_zero` (headline): with `g = 0` and the approximants vanishing beyond `Σ₂`,
  `∫_A ‖v₀‖² = 0` (collar Poincaré), and `v₀ = 0` a.e. on `U`.
* `collar_killed_zero_loc`: as `collar_killed_zero`, with `dsF (v n) → g` and `g = 0` only on
  `S₂` and on `U`.
* `collar_killed_zero_of_graph_limit` (step 4, H¹ version as graph-norm limits): if `v₂` is a
  limit of test fields `w n` of the whole region in the graph norm of `dsF` (`w n → v₂`,
  `dsF (w n) → p` in `L²(μ_r)`, as `potSpace` produces the potential part), the `w n` vanish on
  `S₂ \ A`, and `p = 0` on an open `O ⊇ S₂ ∪ U`, then `v₂ = 0` a.e. on the collar and on `U`. A
  smooth cutoff `χ = 1` on `O` with support in a compact Korn set `S` carries the approximants
  into `S` (product rule `PotentialsCutoff3D.dsF_smul`).
* `kornOn_of_partition`, `kornOn_polar_partition`, `kornOn_witness_partition`: `KornOn` from #1679's
  partition Korn inequality (`scat_korn_glob_loc`, `polar_korn_partition`) on any `S` in the
  region with `x ≤ ξ`, `136 R ξ ≤ 1`, not only on one box. `polar_collar_killed_zero_of_graph_limit`
  is step 4 on the polar cap chart with Korn supplied this way.
* `witness_step4_instance` (joint instance): on the witness chart, a small-`x` collar
  `smallCollarGeom` with `S₂` inside the region (`small_hbig`), the compact Korn set `smallS`, a
  smooth cutoff `= 1` on the preconnected open `smallO`, and a seed `smallW` meet every geometric
  hypothesis of step 4 at once; `witness_step4_zero_data` and `witness_step4_nonzero_data` (a
  bump field `w ≠ 0` away from `smallS`) meet the analytic ones. Control `witness_step4_needs_kill`:
  a bump inside the collar meets every hypothesis but `p = 0` on `smallO`, and the conclusion fails.
* `eventually_hsmall`, `witness_hsmall`: the smallness condition of `collar_poincare` holds for
  all large `F` (finite `Clin`, `J`), and for some `F > 0` on the witness collar.
* `exists_test_seq`: a `C¹` field with compact support in an open `O ⊆ region` is such a limit,
  with approximants supported in a compact subset of `O` (the non-vacuity instance).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016))
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real MeasureTheory Metric
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKorn3D
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
open MathlibExt.Analysis.Scattering.CollarPoincareDensity3D
open MathlibExt.Analysis.Scattering.CollarKornClosure3D

namespace MathlibExt.Analysis.Scattering.CollarAssembly3D

variable {ch : ScatChart}

/-! ### Linearity -/

theorem differentiable_coord {w : E3 → Vec3C} (hw : ContDiff ℝ 1 w) (j : Fin 3) :
    Differentiable ℝ fun y => w y j :=
  (((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hw
    |>.differentiable one_ne_zero)

theorem frameD_sub {w v : E3 → Vec3C} (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 1 v) (z : E3) :
    ch.frameD (fun y => w y - v y) z = ch.frameD w z - ch.frameD v z := by
  funext i j
  have e : (fun y => (w y - v y) j) = fun y => w y j - v y j := by
    funext y; simp
  simp only [ScatChart.frameD, Pi.sub_apply]
  rw [e, fderiv_fun_sub (differentiable_coord hw j z) (differentiable_coord hv j z)]
  rfl

theorem dsF_sub (F : ℝ) {w v : E3 → Vec3C} (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 1 v)
    (hwr : tsupport w ⊆ ch.region) (hvr : tsupport v ⊆ ch.region) :
    ch.dsF F (w - v) = ch.dsF F w - ch.dsF F v := by
  funext z
  by_cases hz : z ∈ ch.region
  · change ch.dsF F (fun y => w y - v y) z = ch.dsF F w z - ch.dsF F v z
    rw [dsF_eq ch F (hw.sub hv) hz, dsF_eq ch F hw hz, dsF_eq ch F hv hz,
      PotentialsDensity3D.toSym6_sub]
    congr 1
    funext i j
    rw [frameD_sub hw hv z, ← PotentialsDensity3D.lowerM_sub ch F w v z i j]
    simp only [symD, Pi.sub_apply]
    ring
  · have h1 : z ∉ tsupport w := fun h => hz (hwr h)
    have h2 : z ∉ tsupport v := fun h => hz (hvr h)
    have h3 : z ∉ tsupport (w - v) := fun h => (tsupport_sub w v h).elim h1 h2
    rw [Pi.sub_apply, ch.dsF_eq_zero_of_notMem F h1, ch.dsF_eq_zero_of_notMem F h2,
      ch.dsF_eq_zero_of_notMem F h3, sub_zero]

/-! ### Korn's inequality on a set -/

/-- **Korn's inequality on `S`** (the integral form of `ScatKornGlobal3D`): for every `C²` field
with compact support in `S`, `∫ ρ |∇_V w|² ≤ A ∫ ρ |dsF w|² + B ∫ ρ |w|²`. -/
def KornOn (ch : ScatChart) (F r : ℝ) (S : Set E3) (A B : ℝ) : Prop :=
  ∀ w : E3 → Vec3C, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ S →
    ∫ z, ch.weight r z * frob (ch.frameD w z) ≤
      A * (∫ z, ch.weight r z * ‖ch.dsF F w z‖ ^ 2) + B * ∫ z, ch.weight r z * ‖w z‖ ^ 2

/-- The weighted integral of a nonnegative function supported in `S ⊆ region` is the set
lintegral for `μ_r` on `S`. -/
theorem setLIntegral_measureF_eq {S : Set E3} (hSr : S ⊆ ch.region)
    {r : ℝ} {h : E3 → ℝ} (hm : Measurable h) (h0 : ∀ z, 0 ≤ h z) (hS : ∀ z ∉ S, h z = 0)
    (hi : Integrable fun z => ch.weight r z * h z) :
    ∫⁻ z in S, ENNReal.ofReal (h z) ∂ch.measureF r =
      ENNReal.ofReal (∫ z, ch.weight r z * h z) := by
  have hmo : Measurable fun z => ENNReal.ofReal (h z) := ENNReal.measurable_ofReal.comp hm
  have hsupp : (fun z => ENNReal.ofReal (h z)).support ⊆ S := fun z hz => by
    by_contra hzS; exact hz (by simp [hS z hzS])
  rw [setLIntegral_eq_of_support_subset hsupp, ScatChart.measureF,
    lintegral_withDensity_eq_lintegral_mul _ (ch.measurable_dens r).coe_nnreal_ennreal hmo]
  have hnn : ∀ z, 0 ≤ ch.weight r z * h z := fun z => by
    by_cases hz : z ∈ S
    · exact mul_nonneg (ch.weight_pos r (hSr hz)).le (h0 z)
    · simp [hS z hz]
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ S
  · simp only [Pi.mul_apply, ScatChart.dens, indicator_of_mem (hSr hz)]
    rw [ENNReal.ofReal_mul (ch.weight_pos r (hSr hz)).le]
    rfl
  · simp [hS z hz]

theorem sq_norm_le_frob (T : Fin 3 → Fin 3 → ℂ) : ‖T‖ ^ 2 ≤ frob T := by
  have hf := frob_nonneg T
  have hle : ‖T‖ ≤ Real.sqrt (frob T) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖T i j‖ ^ 2 ≤ ∑ j', ‖T i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖T i j'‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ j)
      _ ≤ frob T := Finset.single_le_sum (f := fun i' => ∑ j', ‖T i' j'‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖T‖ ^ 2 ≤ Real.sqrt (frob T) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = frob T := Real.sq_sqrt hf

theorem enorm_sq_eq {X : Type*} [NormedAddCommGroup X] (x : X) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `eLpNorm f 2 (μ_r|_S) ^ 2` is the weighted integral of `‖f‖²` when `f` is continuous and
vanishes off `S`. -/
theorem eLpNorm_sq_eq {S : Set E3} (hSr : S ⊆ ch.region) {r : ℝ}
    {X : Type*} [NormedAddCommGroup X] {f : E3 → X} (hf : Continuous f)
    (hS : ∀ z ∉ S, f z = 0) (hi : Integrable fun z => ch.weight r z * ‖f z‖ ^ 2) :
    eLpNorm f 2 ((ch.measureF r).restrict S) ^ 2 =
      ENNReal.ofReal (∫ z, ch.weight r z * ‖f z‖ ^ 2) := by
  rw [← lintegral_sq_eq hf.aestronglyMeasurable]
  refine (lintegral_congr fun z => enorm_sq_eq (f z)).trans ?_
  exact setLIntegral_measureF_eq hSr (hf.norm.pow 2).measurable (fun z => by positivity)
    (fun z hz => by simp [hS z hz]) hi

theorem continuous_frob : Continuous frob := by
  unfold frob; fun_prop

theorem eLpNorm_frameD_sq_le {S : Set E3} (hSr : S ⊆ ch.region) {r : ℝ}
    {w : E3 → Vec3C} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (hwS : tsupport w ⊆ S) :
    eLpNorm (ch.frameD w) 2 ((ch.measureF r).restrict S) ^ 2 ≤
      ENNReal.ofReal (∫ z, ch.weight r z * frob (ch.frameD w z)) := by
  have hc := CollarKornClosure3D.continuous_frameD (ch := ch) hw
  rw [← lintegral_sq_eq hc.aestronglyMeasurable,
    ← setLIntegral_measureF_eq hSr (h := fun z => frob (ch.frameD w z))
      (continuous_frob.comp hc).measurable
      (fun z => frob_nonneg _)
      (fun z hz => by simp [ScatKornGlobal3D.frameD_eq_zero ch (fun h => hz (hwS h)), frob])
      (ScatKornGlobal3D.integrable_frameD ch r hw hwc (hwS.trans hSr))]
  refine lintegral_mono fun z => ?_
  rw [enorm_sq_eq]
  exact ENNReal.ofReal_le_ofReal (sq_norm_le_frob _)

/-- A continuous field vanishing off a compact `S ⊆ region` is in `L²(μ_r|_S)`. -/
theorem memLp_restrict {S : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region) {r : ℝ}
    {X : Type*} [NormedAddCommGroup X] {f : E3 → X} (hf : Continuous f)
    (hS : ∀ z ∉ S, f z = 0) : MemLp f 2 ((ch.measureF r).restrict S) := by
  have : IsFiniteMeasure ((ch.measureF r).restrict S) :=
    isFiniteMeasure_restrict.2 (PotentialsDensity3D.measureF_lt_top ch r hSc hSr).ne
  have hfc : HasCompactSupport f := HasCompactSupport.intro hSc hS
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

/-- **Korn in the difference form of `korn_closure`.** If `KornOn ch F r S A B` holds, then for
`C²` fields `w, v` with compact support in `S ⊆ region`,
`‖∇_V w − ∇_V v‖ ≤ √(max A B 0) (‖dsF w − dsF v‖ + ‖w − v‖)` in `L²(μ_r|_S)`. -/
theorem eLpNorm_frameD_sub_le {S : Set E3} (hSr : S ⊆ ch.region)
    {F r A B : ℝ} (hK : KornOn ch F r S A B) {w v : E3 → Vec3C} (hw : ContDiff ℝ 2 w)
    (hv : ContDiff ℝ 2 v) (hwc : HasCompactSupport w) (hvc : HasCompactSupport v)
    (hwS : tsupport w ⊆ S) (hvS : tsupport v ⊆ S) :
    eLpNorm (ch.frameD w - ch.frameD v) 2 ((ch.measureF r).restrict S) ≤
      ENNReal.ofReal (Real.sqrt (max (max A B) 0)) *
        (eLpNorm (ch.dsF F w - ch.dsF F v) 2 ((ch.measureF r).restrict S) +
          eLpNorm (w - v) 2 ((ch.measureF r).restrict S)) := by
  set μ := (ch.measureF r).restrict S
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  set d := w - v
  have hd : ContDiff ℝ 2 d := hw.sub hv
  have hd1 : ContDiff ℝ 1 d := hw1.sub hv1
  have hdc : HasCompactSupport d := hwc.sub hvc
  have hdS : tsupport d ⊆ S := (tsupport_sub w v).trans (union_subset hwS hvS)
  have hdr : tsupport d ⊆ ch.region := hdS.trans hSr
  have eD : ch.frameD w - ch.frameD v = ch.frameD d := funext fun z => (frameD_sub hw1 hv1 z).symm
  have eS : ch.dsF F w - ch.dsF F v = ch.dsF F d :=
    (dsF_sub F hw1 hv1 (hwS.trans hSr) (hvS.trans hSr)).symm
  rw [eD, eS]
  set a := ∫ z, ch.weight r z * ‖ch.dsF F d z‖ ^ 2
  set b := ∫ z, ch.weight r z * ‖d z‖ ^ 2
  have ha : 0 ≤ a := integral_nonneg fun z => by
    by_cases hz : z ∈ ch.region
    · exact mul_nonneg (ch.weight_pos r hz).le (by positivity)
    · simp [ch.dsF_eq_zero_of_notMem F (fun h => hz (hdr h))]
  have hb : 0 ≤ b := integral_nonneg fun z => by
    by_cases hz : z ∈ ch.region
    · exact mul_nonneg (ch.weight_pos r hz).le (by positivity)
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hdr h))]
  have hY : eLpNorm (ch.dsF F d) 2 μ ^ 2 = ENNReal.ofReal a :=
    eLpNorm_sq_eq hSr (PotentialsDensity3D.continuous_dsF ch F hd1 hdc hdr)
      (fun z hz => ch.dsF_eq_zero_of_notMem F (fun h => hz (hdS h)))
      (ScatKornGlobal3D.integrable_dsF ch F r hd1 hdc hdr)
  have hZ : eLpNorm d 2 μ ^ 2 = ENNReal.ofReal b :=
    eLpNorm_sq_eq hSr hd.continuous
      (fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hdS h)))
      (ScatKornGlobal3D.integrable_norm ch r hd.continuous hdc hdr)
  set M := max (max A B) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hAM : A ≤ M := (le_max_left A B).trans (le_max_left _ _)
  have hBM : B ≤ M := (le_max_right A B).trans (le_max_left _ _)
  set X := eLpNorm (ch.frameD d) 2 μ
  set Y := eLpNorm (ch.dsF F d) 2 μ
  set Z := eLpNorm d 2 μ
  have hlin : A * a + B * b ≤ M * (a + b) := by
    nlinarith [mul_le_mul_of_nonneg_right hAM ha, mul_le_mul_of_nonneg_right hBM hb]
  have hsq : X ^ 2 ≤ (ENNReal.ofReal (Real.sqrt M) * (Y + Z)) ^ 2 := by
    calc X ^ 2 ≤ ENNReal.ofReal (∫ z, ch.weight r z * frob (ch.frameD d z)) :=
          eLpNorm_frameD_sq_le hSr hd1 hdc hdS
      _ ≤ ENNReal.ofReal (M * (a + b)) :=
          ENNReal.ofReal_le_ofReal ((hK d hd hdc hdS).trans hlin)
      _ = ENNReal.ofReal M * (Y ^ 2 + Z ^ 2) := by
          rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_add ha hb, hY, hZ]
      _ ≤ ENNReal.ofReal M * (Y + Z) ^ 2 := by
          gcongr
          rw [add_sq]
          exact add_le_add le_self_add le_rfl
      _ = (ENNReal.ofReal (Real.sqrt M) * (Y + Z)) ^ 2 := by
          rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hM]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq

/-! ### The closure for test-field approximants -/

section Closure

variable {r : ℝ}

/-- **`korn_closure`, exporting local integrability.** The conclusions of
`CollarKornClosure3D.korn_closure`, together with local integrability on `U` of the components
of `v₀` and of the weak gradients `Dv₀ j` (both are inputs of `wdsF_uniqueContinuation`). The
proof is `korn_closure`'s. -/
theorem korn_closure_li {S U : Set E3} (hU : IsOpen U) (hUS : U ⊆ S) (hUr : U ⊆ ch.region)
    (F : ℝ) {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) U)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ContDiff ℝ 1 (v n)) {v₀ : E3 → Vec3C}
    (hv₀m : AEStronglyMeasurable v₀ volume) {g : E3 → Sym6} (hgm : AEStronglyMeasurable g volume)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmD : ∀ n, MemLp (ch.frameD (v n)) 2 ((ch.measureF r).restrict S))
    (hK : ∀ n m, eLpNorm (ch.frameD (v n) - ch.frameD (v m)) 2 ((ch.measureF r).restrict S) ≤
      C * (eLpNorm (ch.dsF F (v n) - ch.dsF F (v m)) 2 ((ch.measureF r).restrict S) +
        eLpNorm (v n - v m) 2 ((ch.measureF r).restrict S)))
    (htv : Tendsto (fun n => eLpNorm (v n - v₀) 2 ((ch.measureF r).restrict S)) atTop (𝓝 0))
    (htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - g) 2 ((ch.measureF r).restrict S)) atTop
      (𝓝 0)) :
    ∃ Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ, (∀ j, HasWeakGradOn (fun z => v₀ z j) (Dv₀ j) U) ∧
      (∀ j, LocallyIntegrableOn (fun z => v₀ z j) U) ∧ (∀ j, LocallyIntegrableOn (Dv₀ j) U) ∧
      ∀ᵐ z ∂volume.restrict U, wdsF ch F v₀ Dv₀ z = g z := by
  set μ := (ch.measureF r).restrict S
  have hac : μ ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).restrict S).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hUm := hU.measurableSet
  have hacr : μ ≪ volume.restrict ch.region :=
    ((measureF_ac_region r).restrict S).trans Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨G₁, hG₁⟩ := exists_frameD_limit hC hmD hK htv htg
  have hG₁a : AEStronglyMeasurable G₁ μ := hG₁.1.aestronglyMeasurable
  have htG₁ := hG₁.2
  set G := hG₁a.mk G₁
  have hGs : StronglyMeasurable G := hG₁a.stronglyMeasurable_mk
  have htG : Tendsto (fun n => eLpNorm (ch.frameD (v n) - G) 2 μ) atTop (𝓝 0) := by
    refine htG₁.congr fun n => eLpNorm_congr_ae ?_
    exact (EventuallyEq.refl _ _).sub hG₁a.ae_eq_mk
  set Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ := fun j z => ∑ i, (θ z i).smulRight (G z i j)
  have hvc : ∀ n, AEStronglyMeasurable (v n) (volume.restrict U) := fun n =>
    (hv n).continuous.aestronglyMeasurable
  have hL1v : L1locTendsto v v₀ U :=
    L1locTendsto_of_measureF hUS hUr hvc hv₀m.restrict
      (tendsto_lintegral_sq (fun n => (hv n).continuous.aestronglyMeasurable.sub
        (hv₀m.mono_ac hac)) htv)
  have hL1D : L1locTendsto (fun n => ch.frameD (v n)) G U :=
    L1locTendsto_of_measureF hUS hUr
      (fun n => (CollarKornClosure3D.continuous_frameD (hv n)).aestronglyMeasurable)
      hGs.aestronglyMeasurable
      (tendsto_lintegral_sq (fun n =>
        (CollarKornClosure3D.continuous_frameD (hv n)).aestronglyMeasurable.sub
          hGs.aestronglyMeasurable) htG)
  have hL1g : L1locTendsto (fun n => ch.dsF F (v n)) g U :=
    L1locTendsto_of_measureF hUS hUr
      (fun n => ((continuousOn_dsF ch F (hv n)).mono hUr).aestronglyMeasurable hUm) hgm.restrict
      (tendsto_lintegral_sq (fun n => (((continuousOn_dsF ch F (hv n)).aestronglyMeasurable
        ch.isOpen_region.measurableSet).mono_ac hacr).sub (hgm.mono_ac hac)) htg)
  have htD : ∀ j, L1locTendsto (fun n z => fderiv ℝ (fun y => v n y j) z) (Dv₀ j) U :=
    L1locTendsto_fderiv hθ hθc hv hGs hL1D
  have hc : ∀ n j, ContDiff ℝ 1 fun y => v n y j := fun n j =>
    ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp (hv n)
  have hDm : ∀ j, AEStronglyMeasurable (Dv₀ j) (volume.restrict U) := fun j => by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ E3 ℂ).aestronglyMeasurable_comp₂
      ((hθc i).aestronglyMeasurable hUm)
      ((continuous_apply j).comp_stronglyMeasurable
        ((continuous_apply i).comp_stronglyMeasurable hGs)).aestronglyMeasurable
  have hv₀j : ∀ j, LocallyIntegrableOn (fun z => v₀ z j) U := fun j =>
    locallyIntegrableOn_of_L1locTendsto hU
      (fun n => (hc n j).continuous.locallyIntegrable.locallyIntegrableOn U)
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable hv₀m.restrict)
      (L1locTendsto_coord hL1v j)
  have hDv₀ : ∀ j, LocallyIntegrableOn (Dv₀ j) U := fun j =>
    locallyIntegrableOn_of_L1locTendsto hU
      (fun n => ((hc n j).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn U)
      (hDm j) (htD j)
  obtain ⟨h1, h2⟩ := closure_weak hU hUr F hv hv₀j hDv₀ hv₀m.restrict hDm hL1v htD
  exact ⟨Dv₀, h1, hv₀j, hDv₀, h2 g hgm hL1g⟩

/-- **The closure for test fields (rung 5c, steps 1-3).** Let `S` be a compact subset of the
region on which Korn's inequality holds (`KornOn`), and `U ⊆ S` open with a continuous coframe.
Let test fields `v n` supported in `S` converge to `v₀`, and `dsF (v n)` converge to `g`, in
`L²(μ_r|_S)`. Then `v₀` has a weak gradient `Dv₀` on `U` (components and `Dv₀` locally
integrable there), and `wdsF v₀ Dv₀ = g` a.e. on `U`. Korn for the differences, which
`korn_closure` takes as a hypothesis, is derived here from `KornOn` by linearity. -/
theorem test_closure {S U : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region) {F A B : ℝ}
    (hKo : KornOn ch F r S A B) (hU : IsOpen U) (hUS : U ⊆ S)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) U)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ch.IsTestField (v n)) (hvS : ∀ n, tsupport (v n) ⊆ S)
    {v₀ : E3 → Vec3C} (hv₀m : AEStronglyMeasurable v₀ volume)
    {g : E3 → Sym6} (hgm : AEStronglyMeasurable g volume)
    (htv : Tendsto (fun n => eLpNorm (v n - v₀) 2 ((ch.measureF r).restrict S)) atTop (𝓝 0))
    (htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - g) 2 ((ch.measureF r).restrict S)) atTop
      (𝓝 0)) :
    ∃ Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ, (∀ j, HasWeakGradOn (fun z => v₀ z j) (Dv₀ j) U) ∧
      (∀ j, LocallyIntegrableOn (fun z => v₀ z j) U) ∧ (∀ j, LocallyIntegrableOn (Dv₀ j) U) ∧
      ∀ᵐ z ∂volume.restrict U, wdsF ch F v₀ Dv₀ z = g z := by
  have h2 : ∀ n, ContDiff ℝ 2 (v n) := fun n => (hv n).1.of_le (by simp)
  have h1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (h2 n).of_le (by norm_num)
  refine korn_closure_li hU hUS (hUS.trans hSr) F hθ hθc h1 hv₀m hgm ENNReal.ofReal_ne_top
    (fun n => memLp_restrict hSc hSr (CollarKornClosure3D.continuous_frameD (h1 n))
      fun z hz => ScatKornGlobal3D.frameD_eq_zero ch fun h => hz (hvS n h))
    (fun n m => eLpNorm_frameD_sub_le hSr hKo (h2 n) (h2 m) (hv n).2.1
      (hv m).2.1 (hvS n) (hvS m)) htv htg

/-- **Killed limits vanish (unique continuation).** In the setting of `test_closure`, with
`dsF (v n) → 0` and a `C²` coframe on a preconnected `U`: if `v₀ = 0` a.e. on a nonempty open
`W ⊆ U`, then `v₀ = 0` a.e. on `U`. -/
theorem killed_closure_zero {S U : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region) {F A B : ℝ}
    (hKo : KornOn ch F r S A B) (hU : IsOpen U) (hUS : U ⊆ S) (hUc : IsPreconnected U)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ch.IsTestField (v n)) (hvS : ∀ n, tsupport (v n) ⊆ S)
    {v₀ : E3 → Vec3C} (hv₀m : AEStronglyMeasurable v₀ volume)
    (htv : Tendsto (fun n => eLpNorm (v n - v₀) 2 ((ch.measureF r).restrict S)) atTop (𝓝 0))
    (htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n)) 2 ((ch.measureF r).restrict S)) atTop
      (𝓝 0))
    {W : Set E3} (hWo : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    (hv₀W : ∀ᵐ z ∂volume.restrict W, v₀ z = 0) :
    ∀ᵐ z ∂volume.restrict U, v₀ z = 0 := by
  have htg' : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - 0) 2 ((ch.measureF r).restrict S))
      atTop (𝓝 0) := by simpa using htg
  obtain ⟨Dv₀, hw, hvj, hDj, hds⟩ := test_closure hSc hSr hKo hU hUS hθ
    (fun i => (hθc i).continuousOn) hv hvS hv₀m aestronglyMeasurable_const htv htg'
  exact wdsF_uniqueContinuation hU (hUS.trans hSr) hθc hvj hDj hw hθ hUc
    (hds.mono fun z hz => by simpa using hz) hWo hWU hWne hv₀W

/-- `volume|_W ≪ μ_r|_A` for a measurable `W ⊆ A ∩ region`: the density of `μ_r` is positive
on the region. -/
theorem volume_restrict_ac {W A : Set E3} (hWm : MeasurableSet W) (hWA : W ⊆ A)
    (hWr : W ⊆ ch.region) : volume.restrict W ≪ (ch.measureF r).restrict A := by
  have h1 : volume.restrict W ≪ (volume.restrict W).withDensity fun z => (ch.dens r z : ℝ≥0∞) :=
    withDensity_absolutelyContinuous' (ch.measurable_dens r).coe_nnreal_ennreal.aemeasurable
      ((ae_restrict_iff' hWm).2 (Eventually.of_forall fun z hz => by
        simp [ScatChart.dens, indicator_of_mem (hWr hz), ch.weight_pos r (hWr hz)]))
  rw [← restrict_withDensity hWm] at h1
  exact h1.trans (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hWA le_rfl))

/-- **The collar assembly (rung 5c, headline).** Let test fields `v n`, supported in a compact
`S ⊆ region` on which Korn holds and vanishing on `S₂ \ A` (beyond `Σ₂`, with `A ⊆ S` the collar
of a `CollarGeom`), converge to `v₀` in `L²(μ_r|_S)`, with `dsF (v n) → 0` there. Under the
smallness condition of `collar_poincare`: `∫_A ‖v₀‖² = 0`, and if `U ⊆ S` is open and
preconnected with a `C²` coframe and contains a nonempty open `W ⊆ A`, then `v₀ = 0` a.e. on
`U`. -/
theorem collar_killed_zero (G : CollarGeom ch r) {F : ℝ} (hF : 0 < F)
    (hsmall : G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * G.ΓB) ^ 2) ≤ 2⁻¹)
    {S U W : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region) {A B : ℝ}
    (hKo : KornOn ch F r S A B) (hAS : G.A ⊆ S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hUc : IsPreconnected U) {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    (hWo : IsOpen W) (hWA : W ⊆ G.A) (hWU : W ⊆ U) (hWne : W.Nonempty)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ch.IsTestField (v n)) (hvS : ∀ n, tsupport (v n) ⊆ S)
    (hv0 : ∀ n, ∀ p ∈ G.S₂ \ G.A, v n p = 0)
    {v₀ : E3 → Vec3C} (hv₀m : AEStronglyMeasurable v₀ volume)
    (htv : Tendsto (fun n => eLpNorm (v n - v₀) 2 ((ch.measureF r).restrict S)) atTop (𝓝 0))
    (htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n)) 2 ((ch.measureF r).restrict S)) atTop
      (𝓝 0)) :
    (∫⁻ p in G.A, ‖v₀ p‖ₑ ^ 2 ∂ch.measureF r) = 0 ∧ ∀ᵐ z ∂volume.restrict U, v₀ z = 0 := by
  set μ := ch.measureF r
  have h1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (hv n).1.of_le (by simp)
  have hacS : μ.restrict S ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).restrict S).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hacA : μ.restrict G.A ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).restrict G.A).trans
      Measure.restrict_le_self.absolutelyContinuous
  -- finiteness of `∫_A ‖v n‖²`
  have hfin : ∀ n, ∫⁻ p in G.A, ‖v n p‖ₑ ^ 2 ∂μ ≠ ⊤ := fun n => by
    have hm := memLp_restrict (r := r) hSc hSr (h1 n).continuous
      fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hvS n h)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_set hAS)
    rw [lintegral_sq_eq (h1 n).continuous.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hm.eLpNorm_lt_top.ne
  -- `L²(A)` convergence of the fields
  have htA : Tendsto (fun n => ∫⁻ p in G.A, ‖v n p - v₀ p‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_sq (fun n => (h1 n).continuous.aestronglyMeasurable.sub
      (hv₀m.mono_ac hacS)) htv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => bot_le)
      fun n => ?_
    exact lintegral_mono_set hAS
  -- `L²(S₂)` convergence of `dsF (v n)` to `0`
  have htS : Tendsto (fun n => ∫⁻ p in G.S₂, ‖ch.dsF F (v n) p - (fun _ => (0 : Sym6)) p‖ₑ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_sq (fun n =>
      (((continuousOn_dsF ch F (h1 n)).aestronglyMeasurable
        ch.isOpen_region.measurableSet).mono_ac
        (((measureF_ac_region r).restrict S).trans
          Measure.restrict_le_self.absolutelyContinuous))) htg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => bot_le)
      fun n => ?_
    have hsupp : (fun p => ‖ch.dsF F (v n) p‖ₑ ^ 2).support ⊆ S := fun p hp => by
      by_contra hpS
      exact hp (by simp [ch.dsF_eq_zero_of_notMem F fun h => hpS (hvS n h)])
    simp only [sub_zero]
    rw [setLIntegral_eq_of_support_subset hsupp]
    exact setLIntegral_le_lintegral _ _
  have hP := collar_poincare_closure G hF hsmall h1 hv0 hfin (hv₀m.mono_ac hacA)
    aestronglyMeasurable_const htA htS
  have hA0 : ∫⁻ p in G.A, ‖v₀ p‖ₑ ^ 2 ∂μ = 0 := le_antisymm (by simpa using hP) bot_le
  refine ⟨hA0, ?_⟩
  -- `v₀ = 0` a.e. on the collar, hence on `W`
  have hae : ∀ᵐ p ∂μ.restrict G.A, v₀ p = 0 := by
    have h := (lintegral_eq_zero_iff' ((hv₀m.mono_ac hacA).eNorm.pow_const 2)).1 hA0
    exact h.mono fun p hp => by simpa using hp
  have hWr : W ⊆ ch.region := hWU.trans (hUS.trans hSr)
  exact killed_closure_zero hSc hSr hKo hU hUS hUc hθ hθc hv hvS hv₀m htv htg hWo hWU hWne
    ((volume_restrict_ac (r := r) hWo.measurableSet hWA hWr).ae_le hae)

end Closure

/-! ### The `C¹` instance: test-field approximants -/

section Approx

open PotentialsDensity3D (exists_bound_fin bumpOf moll contDiff_moll tsupport_moll_subset
  dist_moll_le dist_fderiv_moll_le norm_dsF_sub_le)
open ScatKornGlobal3D (exists_Γs_bound)

/-- **Test fields approximate a `C¹` field inside a given open set.** As
`PotentialsDensity3D.exists_test_approx` (same proof), with the compact `K` inside a given open
`O ⊆ region`, so that the approximants stay inside a set where Korn holds (or inside the
collar). -/
theorem exists_test_approx_in (F : ℝ) {O : Set E3} (hO : IsOpen O) (hOr : O ⊆ ch.region)
    {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (hvO : tsupport v ⊆ O) :
    ∃ K, IsCompact K ∧ K ⊆ O ∧ tsupport v ⊆ K ∧ ∀ ε, 0 < ε → ∃ w : E3 → Vec3C,
      ch.IsTestField w ∧ tsupport w ⊆ K ∧ (∀ z, ‖ch.dsF F w z - ch.dsF F v z‖ ≤ ε) ∧
        ∀ z, ‖w z - v z‖ ≤ ε := by
  obtain ⟨δ0, hδ0, hsubO⟩ := hvc.exists_cthickening_subset_open hO hvO
  set K := cthickening δ0 (tsupport v) with hKdef
  have hK : IsCompact K := hvc.cthickening
  have hsub : K ⊆ ch.region := hsubO.trans hOr
  refine ⟨K, hK, hsubO, self_subset_cthickening _, fun ε hε => ?_⟩
  -- the constants on `K`
  obtain ⟨V, hV0, hV⟩ := exists_bound_fin ch hK hsub (f := fun i z => ‖ch.frame z i‖)
    fun i => (ch.contDiff_frame i).continuous.norm.continuousOn
  have hd : ContinuousOn (fun z => fderiv ℝ (fun y => F / ch.x y) z) ch.region :=
    (ch.contDiffOn_div_x F).continuousOn_fderiv_of_isOpen ch.isOpen_region (by norm_num)
  obtain ⟨Φ, hΦ0, hΦ⟩ := exists_bound_fin ch hK hsub
    (f := fun i z => fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i))
    fun i => hd.clm_apply (ch.contDiff_frame i).continuous.continuousOn
  obtain ⟨G, hG⟩ := exists_Γs_bound ch hK
  set G' := |G|
  have hG' : ∀ z ∈ K, ∀ k i j, |ch.Γs z k i j| ≤ G' := fun z hz k i j =>
    (hG z hz k i j).trans (le_abs_self _)
  set A := 3 * (V + (Φ + 3 * G')) + 1 with hA
  have hA0 : 0 < A := by positivity
  set η := ε / A with hη
  have hη0 : 0 < η := div_pos hε hA0
  -- uniform continuity of `v` and `Dv`
  obtain ⟨δ1, hδ1, h1⟩ := Metric.uniformContinuous_iff.1
    (hvc.uniformContinuous_of_continuous hv.continuous) η hη0
  obtain ⟨δ2, hδ2, h2⟩ := Metric.uniformContinuous_iff.1
    ((hvc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous (hv.continuous_fderiv one_ne_zero))
      η hη0
  set ρ := min δ0 (min δ1 δ2) with hρdef
  have hρ : 0 < ρ := lt_min hδ0 (lt_min hδ1 hδ2)
  set φ := bumpOf hρ
  set w := moll φ v
  have hws : ContDiff ℝ ∞ w := contDiff_moll φ hv.continuous
  have hw1 : ContDiff ℝ 1 w := hws.of_le (by exact_mod_cast le_top)
  have hwK : tsupport w ⊆ K := (tsupport_moll_subset φ v).trans
    (cthickening_mono (min_le_left _ _) _)
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport _) hwK
  have hηε : η ≤ ε := by
    rw [hη, div_le_iff₀ hA0]; nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (add_nonneg hV0 (add_nonneg hΦ0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (abs_nonneg G)))))
      hε.le]
  refine ⟨w, ⟨hws, hwc, hwK.trans hsub⟩, hwK, fun z => ?_, fun z => ?_⟩
  rotate_left
  · by_cases hz : z ∈ K
    · have e0 := dist_moll_le φ hv.continuous z fun y hy =>
        (h1 (lt_of_lt_of_le (mem_ball.1 hy) ((min_le_right _ _).trans (min_le_left _ _)))).le
      rw [dist_eq_norm] at e0
      exact e0.trans hηε
    · have h0w : z ∉ tsupport w := fun h => hz (hwK h)
      have h0v : z ∉ tsupport v := fun h => hz (self_subset_cthickening _ h)
      rw [image_eq_zero_of_notMem_tsupport h0w, image_eq_zero_of_notMem_tsupport h0v, sub_zero,
        norm_zero]
      exact hε.le
  by_cases hz : z ∈ K
  · have hball0 : ∀ y ∈ ball z φ.rOut, dist (v y) (v z) ≤ η := fun y hy =>
      (h1 (lt_of_lt_of_le (mem_ball.1 hy) ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hball1 : ∀ y ∈ ball z φ.rOut, dist (fderiv ℝ v y) (fderiv ℝ v z) ≤ η := fun y hy =>
      (h2 (lt_of_lt_of_le (mem_ball.1 hy) ((min_le_right _ _).trans (min_le_right _ _)))).le
    have e0 := dist_moll_le φ hv.continuous z hball0
    have e1 := dist_fderiv_moll_le φ hv hvc z hball1
    rw [dist_eq_norm] at e0 e1
    have hb := norm_dsF_sub_le ch F hw1 hv (hsub hz) (fun i => (le_abs_self _).trans (hV z hz i))
      (hΦ z hz) (hG' z hz)
    have hG0 : 0 ≤ G' := abs_nonneg _
    calc ‖ch.dsF F w z - ch.dsF F v z‖ ≤ 3 * (V * ‖fderiv ℝ w z - fderiv ℝ v z‖ +
          (Φ + 3 * G') * ‖w z - v z‖) := hb
      _ ≤ 3 * (V * η + (Φ + 3 * G') * η) := by gcongr
      _ ≤ A * η := by rw [hA]; nlinarith
      _ = ε := by rw [hη]; field_simp
  · have h0w : z ∉ tsupport w := fun h => hz (hwK h)
    have h0v : z ∉ tsupport v := fun h => hz (self_subset_cthickening _ h)
    rw [ch.dsF_eq_zero_of_notMem F h0w, ch.dsF_eq_zero_of_notMem F h0v, sub_zero, norm_zero]
    exact hε.le

/-- An `L²(μ_r)` bound for a function bounded by `C` and vanishing off `K` (any target). -/
theorem eLpNorm_le_of_bound' {r : ℝ} {X : Type*} [NormedAddCommGroup X] {K : Set E3}
    {g : E3 → X} (hg : AEStronglyMeasurable g (ch.measureF r)) (h0 : ∀ z ∉ K, g z = 0) {C : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) :
    eLpNorm g 2 (ch.measureF r) ≤ ch.measureF r K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C := by
  rw [← eLpNorm_restrict_eq_of_support_subset hg fun z hz => by
    by_contra h; exact hz (h0 z h)]
  have := eLpNorm_le_of_ae_bound (μ := (ch.measureF r).restrict K) (p := 2)
    hg.restrict (Eventually.of_forall hC)
  rwa [Measure.restrict_apply_univ] at this

/-- **A `C¹` field is an `L²(μ_r)` limit of test fields, with `dsF` (rung 5c, step 1).** For
`v₀` `C¹` with compact support in an open `O ⊆ region`, there are test fields `v n` supported in
one compact `K ⊆ O` with `v n → v₀` and `dsF (v n) → dsF v₀` in `L²(μ_r)` (`ε = 1/(n+1)` in
`exists_test_approx_in`). -/
theorem exists_test_seq (F r : ℝ) {O : Set E3} (hO : IsOpen O) (hOr : O ⊆ ch.region)
    {v₀ : E3 → Vec3C} (hv : ContDiff ℝ 1 v₀) (hvc : HasCompactSupport v₀) (hvO : tsupport v₀ ⊆ O) :
    ∃ K, IsCompact K ∧ K ⊆ O ∧ ∃ v : ℕ → E3 → Vec3C, (∀ n, ch.IsTestField (v n)) ∧
      (∀ n, tsupport (v n) ⊆ K) ∧
      Tendsto (fun n => eLpNorm (v n - v₀) 2 (ch.measureF r)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (ch.dsF F (v n) - ch.dsF F v₀) 2 (ch.measureF r)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hKO, hvK, happ⟩ := exists_test_approx_in F hO hOr hv hvc hvO
  have hKr : K ⊆ ch.region := hKO.trans hOr
  choose v hvt hvK' hbd hbv using fun n : ℕ => happ (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨K, hK, hKO, v, hvt, hvK', ?_, ?_⟩
  all_goals
    set m := ch.measureF r K ^ (2 : ℝ≥0∞).toReal⁻¹
    have hm : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (PotentialsDensity3D.measureF_lt_top ch r hK hKr).ne
    have hlim : Tendsto (fun n : ℕ => m * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hm)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => bot_le) fun n => ?_
  · have h1 : ContDiff ℝ 1 (v n) := (hvt n).1.of_le (by simp)
    exact eLpNorm_le_of_bound' (h1.continuous.sub hv.continuous).aestronglyMeasurable
      (fun z hz => by
        rw [Pi.sub_apply, image_eq_zero_of_notMem_tsupport (fun h => hz (hvK' n h)),
          image_eq_zero_of_notMem_tsupport (fun h => hz (hvK h)), sub_zero])
      (hbv n)
  · have h1 : ContDiff ℝ 1 (v n) := (hvt n).1.of_le (by simp)
    exact eLpNorm_le_of_bound'
      ((PotentialsDensity3D.continuous_dsF ch F h1 (hvt n).2.1 (hvt n).2.2).sub
        (PotentialsDensity3D.continuous_dsF ch F hv hvc (hvO.trans hOr))).aestronglyMeasurable
      (fun z hz => by
        rw [Pi.sub_apply, ch.dsF_eq_zero_of_notMem F (fun h => hz (hvK' n h)),
          ch.dsF_eq_zero_of_notMem F (fun h => hz (hvK h)), sub_zero])
      (hbd n)

/-- **The closure on a `C¹` instance (non-vacuity of `test_closure`).** If Korn holds on a
compact `S ⊆ region` and `v₀` is `C¹` with compact support in `interior S`, then `test_closure`'s
hypotheses are met with `g = dsF v₀`: for every open `U ⊆ S` with a continuous coframe, `v₀` has
a weak gradient `Dv₀` on `U` with `wdsF v₀ Dv₀ = dsF v₀` a.e. on `U`. -/
theorem c1_closure {S U : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region) {F r A B : ℝ}
    (hKo : KornOn ch F r S A B) (hU : IsOpen U) (hUS : U ⊆ S)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) U)
    {v₀ : E3 → Vec3C} (hv : ContDiff ℝ 1 v₀) (hvc : HasCompactSupport v₀)
    (hvS : tsupport v₀ ⊆ interior S) :
    ∃ Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ, (∀ j, HasWeakGradOn (fun z => v₀ z j) (Dv₀ j) U) ∧
      ∀ᵐ z ∂volume.restrict U, wdsF ch F v₀ Dv₀ z = ch.dsF F v₀ z := by
  obtain ⟨K, -, hKO, v, hvt, hvK, htv, htg⟩ :=
    exists_test_seq (ch := ch) F r isOpen_interior (interior_subset.trans hSr) hv hvc hvS
  obtain ⟨Dv₀, h1, -, -, h4⟩ := test_closure hSc hSr hKo hU hUS hθ hθc hvt
    (fun n => (hvK n).trans (hKO.trans interior_subset)) hv.continuous.aestronglyMeasurable
    (PotentialsDensity3D.continuous_dsF ch F hv hvc
      ((hvS.trans interior_subset).trans hSr)).aestronglyMeasurable
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv (fun n => bot_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htg (fun n => bot_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
  exact ⟨Dv₀, h1, h4⟩

end Approx

/-! ### Instances of `KornOn` -/

section Polar

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc s₀ polarCapChart Form3D witnessChart)

/-- **`KornOn` on every box of the polar cap chart** (from `polar_box_korn`): on a compact `S` in
the region with `|x − xⱼ| ≤ δ xⱼ`, `δ ≤ 1/34`. -/
theorem kornOn_polar_box {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D}
    {hs : 0 < s₀ rr d η} {hGm : ThinCapDefs3D.SmoothMetric Gm} {S : Set E3} (hSc : IsCompact S)
    (hSr : S ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region) {xj δ : ℝ} (hxj : 0 < xj)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 34) (hx : ∀ w ∈ S, |xc rr d η w - xj| ≤ δ * xj) (F q : ℝ) :
    ∃ A B : ℝ, KornOn (polarCapChart O rr d η η₂ Gm hs hGm) F q S A B := by
  obtain ⟨G, hG⟩ := ScatKornGlobal3D.polar_box_korn hSc hSr hxj hδ0 hδ hx F q
  set R := max (((1 + δ) * xj) ^ (2 * q - 4)) (((1 - δ) * xj) ^ (2 * q - 4)) /
    min (((1 - δ) * xj) ^ (2 * q - 4)) (((1 + δ) * xj) ^ (2 * q - 4))
  exact ⟨36 * R, 36 * R * (9 * (|F| + 3 * G) ^ 2), fun w hw hwc hwS =>
    (hG w hw hwc hwS).trans_eq (by ring)⟩

/-- **`KornOn` on the witness box** of the polar cap chart of #1686, which contains a
neighbourhood of `wStar` and on which the frame moves. -/
theorem kornOn_witness (F q : ℝ) : ∃ S : Set E3, IsCompact S ∧ S ⊆ witnessChart.region ∧
    (∃ U, IsOpen U ∧ ScatKornGlobal3D.wStar ∈ U ∧ U ⊆ S) ∧
    ∃ A B : ℝ, KornOn witnessChart F q S A B := by
  obtain ⟨S, hSc, hSr, hU, -, hx⟩ := ScatKornGlobal3D.witness_box
  obtain ⟨A, B, h⟩ := kornOn_polar_box hSc hSr (by norm_num) (by norm_num) le_rfl hx F q
  exact ⟨S, hSc, hSr, hU, A, B, h⟩

/-- **The closure on the witness chart (non-vacuity of `test_closure` on a real chart).** On the
polar cap chart of #1686 there are a compact box `S` and an open `U ∋ wStar`, `U ⊆ S`, such that
every `C¹` field `v₀` with compact support in `interior S` has a weak gradient `Dv₀` on `U` with
`wdsF v₀ Dv₀ = dsF v₀` a.e. on `U`: Korn is `kornOn_witness`, the coframe is `polarCoframe`. -/
theorem witness_c1_closure (F q : ℝ) : ∃ S U : Set E3, IsCompact S ∧ IsOpen U ∧
    ScatKornGlobal3D.wStar ∈ U ∧ U ⊆ S ∧ ∀ v₀ : E3 → Vec3C, ContDiff ℝ 1 v₀ →
      HasCompactSupport v₀ → tsupport v₀ ⊆ interior S →
      ∃ Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ, (∀ j, HasWeakGradOn (fun z => v₀ z j) (Dv₀ j) U) ∧
        ∀ᵐ z ∂volume.restrict U, wdsF witnessChart F v₀ Dv₀ z = witnessChart.dsF F v₀ z := by
  obtain ⟨S, hSc, hSr, ⟨U, hUo, hwU, hUS⟩, A, B, hK⟩ := kornOn_witness F q
  refine ⟨S, U, hSc, hUo, hwU, hUS, fun v₀ hv hvc hvS => ?_⟩
  exact c1_closure hSc hSr hK hUo hUS
    ((PolarChartFrameFacts3D.isCoframe_polarCapChart).mono (hUS.trans hSr))
    (fun i => ((PolarChartFrameFacts3D.contDiffOn_polarCoframe (n := 0) i).continuousOn).mono
      (hUS.trans hSr)) hv hvc hvS

end Polar

/-! ### Step 4: limits of test fields of the whole region (cutoff) -/

section GraphLimit

variable {r : ℝ}

/-- **The collar assembly with a local kill (rung 5c, step 4 core).** As `collar_killed_zero`,
but `dsF (v n)` converges in `L²(μ_r|_S)` to a field `g` that vanishes only on `S₂` and on `U`
(not on all of `S`). -/
theorem collar_killed_zero_loc (G : CollarGeom ch r) {F : ℝ} (hF : 0 < F)
    (hsmall : G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * G.ΓB) ^ 2) ≤ 2⁻¹)
    {S U W : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region) {A B : ℝ}
    (hKo : KornOn ch F r S A B) (hAS : G.A ⊆ S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hUc : IsPreconnected U) {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    (hWo : IsOpen W) (hWA : W ⊆ G.A) (hWU : W ⊆ U) (hWne : W.Nonempty)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ch.IsTestField (v n)) (hvS : ∀ n, tsupport (v n) ⊆ S)
    (hv0 : ∀ n, ∀ p ∈ G.S₂ \ G.A, v n p = 0)
    {v₀ : E3 → Vec3C} (hv₀m : AEStronglyMeasurable v₀ volume)
    {g : E3 → Sym6} (hgm : AEStronglyMeasurable g volume)
    (hgS₂ : ∀ᵐ p ∂(ch.measureF r).restrict G.S₂, g p = 0)
    (hgU : ∀ᵐ z ∂volume.restrict U, g z = 0)
    (htv : Tendsto (fun n => eLpNorm (v n - v₀) 2 ((ch.measureF r).restrict S)) atTop (𝓝 0))
    (htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - g) 2 ((ch.measureF r).restrict S)) atTop
      (𝓝 0)) :
    (∫⁻ p in G.A, ‖v₀ p‖ₑ ^ 2 ∂ch.measureF r) = 0 ∧ ∀ᵐ z ∂volume.restrict U, v₀ z = 0 := by
  set μ := ch.measureF r
  have h1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (hv n).1.of_le (by simp)
  have hacS : μ.restrict S ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).restrict S).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hacA : μ.restrict G.A ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).restrict G.A).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hacS₂ : μ.restrict G.S₂ ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).restrict G.S₂).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hfin : ∀ n, ∫⁻ p in G.A, ‖v n p‖ₑ ^ 2 ∂μ ≠ ⊤ := fun n => by
    have hm := memLp_restrict (r := r) hSc hSr (h1 n).continuous
      fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hvS n h)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_set hAS)
    rw [lintegral_sq_eq (h1 n).continuous.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hm.eLpNorm_lt_top.ne
  have htA : Tendsto (fun n => ∫⁻ p in G.A, ‖v n p - v₀ p‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_sq (fun n => (h1 n).continuous.aestronglyMeasurable.sub
      (hv₀m.mono_ac hacS)) htv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => bot_le)
      fun n => ?_
    exact lintegral_mono_set hAS
  have hdm : ∀ n, AEStronglyMeasurable (ch.dsF F (v n)) volume := fun n =>
    (PotentialsDensity3D.continuous_dsF ch F (h1 n) (hv n).2.1 (hv n).2.2).aestronglyMeasurable
  -- `L²(S₂)` convergence of `dsF (v n)` to `g`: off `S`, `dsF (v n) = 0` and `g = 0` a.e.
  have htS : Tendsto (fun n => ∫⁻ p in G.S₂, ‖ch.dsF F (v n) p - g p‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_sq (fun n => ((hdm n).sub hgm).mono_ac hacS) htg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => bot_le)
      fun n => ?_
    have hle : ∫⁻ p in G.S₂, ‖ch.dsF F (v n) p - g p‖ₑ ^ 2 ∂μ ≤
        ∫⁻ p in G.S₂, S.indicator (fun p => ‖ch.dsF F (v n) p - g p‖ₑ ^ 2) p ∂μ := by
      refine lintegral_mono_ae (hgS₂.mono fun p hp => ?_)
      by_cases hpS : p ∈ S
      · rw [indicator_of_mem hpS]
      · rw [ch.dsF_eq_zero_of_notMem F fun h => hpS (hvS n h), hp]; simp
    refine hle.trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_indicator hSc.measurableSet]
    exact le_rfl
  have hP := collar_poincare_closure G hF hsmall h1 hv0 hfin (hv₀m.mono_ac hacA)
    (hgm.mono_ac hacS₂) htA htS
  have hg0 : ∫⁻ p in G.S₂, (9 * ‖g p‖ₑ) ^ 2 ∂μ = 0 :=
    (lintegral_congr_ae (hgS₂.mono fun p hp => by simp [hp])).trans lintegral_zero
  rw [hg0, mul_zero] at hP
  have hA0 : ∫⁻ p in G.A, ‖v₀ p‖ₑ ^ 2 ∂μ = 0 := le_antisymm hP bot_le
  refine ⟨hA0, ?_⟩
  have hae : ∀ᵐ p ∂μ.restrict G.A, v₀ p = 0 := by
    have h := (lintegral_eq_zero_iff' ((hv₀m.mono_ac hacA).eNorm.pow_const 2)).1 hA0
    exact h.mono fun p hp => by simpa using hp
  have hWr : W ⊆ ch.region := hWU.trans (hUS.trans hSr)
  obtain ⟨Dv₀, hw, hvj, hDj, hds⟩ := test_closure hSc hSr hKo hU hUS hθ
    (fun i => (hθc i).continuousOn) hv hvS hv₀m hgm htv htg
  exact wdsF_uniqueContinuation hU (hUS.trans hSr) hθc hvj hDj hw hθ hUc
    (by filter_upwards [hds, hgU] with z hz hz' using hz.trans hz') hWo hWU hWne
    ((volume_restrict_ac (r := r) hWo.measurableSet hWA hWr).ae_le hae)

/-- `toSym6 ∘ symD` of `a ⊗ b` is additive in `b`. -/
theorem toSym6_symD_sub (a : Fin 3 → ℂ) (b b' : Vec3C) :
    toSym6 (symD fun i j => a i * b j) - toSym6 (symD fun i j => a i * b' j) =
      toSym6 (symD fun i j => a i * (b - b') j) := by
  rw [PotentialsDensity3D.toSym6_sub]
  congr 1; funext i j; simp only [symD, PiLp.sub_apply]; ring

/-- The commutator coefficients `Σᵢ |V_i χ|` of a smooth compactly supported cutoff are
bounded. -/
theorem exists_bound_commutator {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ D, ∀ z, ∑ i, |fderiv ℝ χ z (ch.frame z i)| ≤ D := by
  have hcont : Continuous fun z => ∑ i, |fderiv ℝ χ z (ch.frame z i)| :=
    continuous_finsetSum _ fun i _ =>
      ((hχ.continuous_fderiv (by simp)).clm_apply (ch.contDiff_frame i).continuous).abs
  have hcs : HasCompactSupport fun z => ∑ i, |fderiv ℝ χ z (ch.frame z i)| :=
    (hχc.fderiv (𝕜 := ℝ)).mono' fun z hz => subset_tsupport _ fun h => hz (by simp [h])
  obtain ⟨D, hD⟩ := hcont.bounded_above_of_compact_support hcs
  exact ⟨D, fun z => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hD z))⟩

/-- **Step 4 (H¹ version, as graph-norm limits).** Let `v₂` be a graph-norm limit of test fields
of the whole region: `w n → v₂` and `dsF (w n) → p` in `L²(μ_r)` (this is how `potSpace` produces
the potential part), the `w n` vanishing on `S₂ \ A`. Let `p = 0` a.e. on an open `O ⊇ S₂ ∪ U`,
and let `χ` be a smooth cutoff with `χ = 1` on `O` and support in a compact `S ⊆ region` on which
Korn holds. Under the smallness condition of `collar_poincare`, `v₂ = 0` a.e. on the collar `A`
and on `U` (`U` open, preconnected, with a `C²` coframe, containing a nonempty open `W ⊆ A`).
The approximants `χ w n` of `χ v₂` are supported in `S`; `dsF (χ w n) → χ p + sym(dχ ⊗ v₂)`,
which equals `p` on `O`. -/
theorem collar_killed_zero_of_graph_limit (G : CollarGeom ch r) {F : ℝ} (hF : 0 < F)
    (hsmall : G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * G.ΓB) ^ 2) ≤ 2⁻¹)
    {S O U W : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region) {A B : ℝ}
    (hKo : KornOn ch F r S A B) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχS : tsupport χ ⊆ S) (hO : IsOpen O) (hχO : ∀ z ∈ O, χ z = 1) (hS₂O : G.S₂ ⊆ O)
    (hU : IsOpen U) (hUO : U ⊆ O) (hUc : IsPreconnected U)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    (hWo : IsOpen W) (hWA : W ⊆ G.A) (hWU : W ⊆ U) (hWne : W.Nonempty)
    {w : ℕ → E3 → Vec3C} (hw : ∀ n, ch.IsTestField (w n)) (hw0 : ∀ n, ∀ p ∈ G.S₂ \ G.A, w n p = 0)
    {v₂ : E3 → Vec3C} (hv₂m : AEStronglyMeasurable v₂ volume)
    {p : E3 → Sym6} (hpm : AEStronglyMeasurable p volume)
    (hp0 : ∀ᵐ z ∂(ch.measureF r).restrict O, p z = 0)
    (htv : Tendsto (fun n => eLpNorm (w n - v₂) 2 (ch.measureF r)) atTop (𝓝 0))
    (htp : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 (ch.measureF r)) atTop (𝓝 0)) :
    (∫⁻ z in G.A, ‖v₂ z‖ₑ ^ 2 ∂ch.measureF r) = 0 ∧ ∀ᵐ z ∂volume.restrict U, v₂ z = 0 := by
  set μ := ch.measureF r
  have hOS : O ⊆ S := fun z hz =>
    hχS (subset_tsupport _ (by rw [Function.mem_support, hχO z hz]; norm_num))
  have hUS : U ⊆ S := hUO.trans hOS
  have hAS : G.A ⊆ S := G.A_subset.trans (hS₂O.trans hOS)
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n => (hw n).1.of_le (by simp)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨Cχ, hCχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨D, hD⟩ := exists_bound_commutator (ch := ch) hχ hχc
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hD0 : 0 ≤ D := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans (hD 0)
  set χc : E3 → ℂ := fun y => (χ y : ℂ)
  have hχcc : Continuous χc := Complex.continuous_ofReal.comp hχ.continuous
  set v : ℕ → E3 → Vec3C := fun n y => χc y • w n y
  set v₀ : E3 → Vec3C := fun y => χc y • v₂ y
  set a : E3 → Fin 3 → ℂ := fun z i => (fderiv ℝ χ z (ch.frame z i) : ℂ)
  set g : E3 → Sym6 := fun z => χc z • p z + toSym6 (symD fun i j => a z i * v₂ z j)
  -- the approximants are test fields supported in `S`
  have hvt : ∀ n, ch.IsTestField (v n) := fun n => by
    refine ⟨(Complex.ofRealCLM.contDiff.comp hχ).smul (hw n).1, ?_, ?_⟩
    · exact (hχc.comp_left Complex.ofReal_zero).smul_right
    · exact (tsupport_smul_subset_left _ _).trans
        ((tsupport_comp_subset Complex.ofReal_zero _).trans (hχS.trans hSr))
  have hvS : ∀ n, tsupport (v n) ⊆ S := fun n =>
    (tsupport_smul_subset_left _ _).trans ((tsupport_comp_subset Complex.ofReal_zero _).trans hχS)
  have hv0 : ∀ n, ∀ q ∈ G.S₂ \ G.A, v n q = 0 := fun n q hq => by simp [v, hw0 n q hq]
  -- measurability
  have hacont : Continuous fun z : E3 => a z := continuous_pi fun i =>
    Complex.continuous_ofReal.comp
      ((hχ.continuous_fderiv (by simp)).clm_apply (ch.contDiff_frame i).continuous)
  have hcomm : Continuous fun q : (Fin 3 → ℂ) × Vec3C =>
      toSym6 (symD fun i j => q.1 i * q.2 j) := by
    refine ScatCollarPoincare3D.continuous_toSym6.comp (continuous_pi fun i => continuous_pi
      fun j => ?_)
    simp only [symD]
    fun_prop
  have hgm : AEStronglyMeasurable g volume :=
    (hχcc.aestronglyMeasurable.smul hpm).add
      (hcomm.comp_aestronglyMeasurable (hacont.aestronglyMeasurable.prodMk hv₂m))
  have hv₀m : AEStronglyMeasurable v₀ volume := hχcc.aestronglyMeasurable.smul hv₂m
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hwm : ∀ n, AEStronglyMeasurable (w n - v₂) μ := fun n =>
    ((hw1 n).continuous.aestronglyMeasurable.sub hv₂m).mono_ac hac
  have hdm : ∀ n, AEStronglyMeasurable (ch.dsF F (w n) - p) μ := fun n =>
    ((PotentialsDensity3D.continuous_dsF ch F (hw1 n) (hw n).2.1
      (hw n).2.2).aestronglyMeasurable.sub
      hpm).mono_ac hac
  have hCt : ENNReal.ofReal Cχ ≠ ⊤ := ENNReal.ofReal_ne_top
  -- `χ w n → χ v₂`
  have htv' : Tendsto (fun n => eLpNorm (v n - v₀) 2 (μ.restrict S)) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul htv (Or.inr hCt)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le)
      fun n => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((((hvt n).1.continuous.aestronglyMeasurable).sub hv₀m).mono_ac hac)
      (Eventually.of_forall fun z => ?_) _
    simp only [v, v₀, Pi.sub_apply, ← smul_sub, norm_smul, χc, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hCχ z) (norm_nonneg _)
  -- `dsF (χ w n) → g`, by the product rule
  have hpt : ∀ n, ∀ᵐ z ∂μ, ‖ch.dsF F (v n) z - g z‖ ≤
      Cχ * ‖(ch.dsF F (w n) - p) z‖ + 3 * D * ‖(w n - v₂) z‖ := fun n => by
    filter_upwards [PotentialsCutoff3D.ae_mem_region ch r] with z hz
    have hχd : DifferentiableAt ℝ χ z := hχ1.differentiable one_ne_zero z
    rw [PotentialsCutoff3D.dsF_smul ch F hz hχd ((hw1 n).differentiable one_ne_zero z)]
    have he : (χc z • ch.dsF F (w n) z + toSym6 (symD fun i j => a z i * w n z j)) - g z =
        χc z • (ch.dsF F (w n) - p) z + toSym6 (symD fun i j => a z i * (w n - v₂) z j) := by
      simp only [g, Pi.sub_apply, smul_sub]
      rw [← toSym6_symD_sub]; abel
    change ‖(χc z • ch.dsF F (w n) z + toSym6 (symD fun i j => a z i * w n z j)) - g z‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hCχ z) (norm_nonneg _)
    · refine (PotentialsCutoff3D.norm_toSym6_symD_le (A := D) fun i => ?_).trans_eq (by ring)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun i => |fderiv ℝ χ z (ch.frame z i)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (hD z)
  have htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - g) 2 (μ.restrict S)) atTop (𝓝 0) := by
    have hlim := (ENNReal.Tendsto.const_mul htp (Or.inr hCt)).add
      (ENNReal.Tendsto.const_mul htv (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (3 * D) ≠ ⊤)))
    simp only [mul_zero, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le)
      fun n => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have hvd : ContDiff ℝ 1 (v n) := (hvt n).1.of_le (by simp)
    refine (eLpNorm_mono_ae_real (((PotentialsDensity3D.continuous_dsF ch F hvd (hvt n).2.1
      (hvt n).2.2).aestronglyMeasurable.sub hgm).mono_ac hac) (hpt n)).trans ((eLpNorm_add_le
      (f := fun z => Cχ * ‖(ch.dsF F (w n) - p) z‖) (g := fun z => 3 * D * ‖(w n - v₂) z‖)
      (by norm_num)).trans ?_)
    refine add_le_add ?_ ?_
    · rw [show (fun z => Cχ * ‖(ch.dsF F (w n) - p) z‖) = Cχ • fun z =>
          ‖(ch.dsF F (w n) - p) z‖ from rfl, eLpNorm_const_smul, eLpNorm_norm,
        Real.eNorm_eq_ofReal hCχ0]
      exact hdm n
    · rw [show (fun z => 3 * D * ‖(w n - v₂) z‖) = (3 * D) • fun z => ‖(w n - v₂) z‖ from rfl,
        eLpNorm_const_smul, eLpNorm_norm, Real.eNorm_eq_ofReal (by positivity)]
      exact hwm n
  -- `g = p` on `O`, so `g = 0` a.e. on `S₂` and on `U`
  have hgp : ∀ z ∈ O, g z = p z := fun z hz => by
    have hev : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hO.mem_nhds hz) fun y hy => hχO y hy
    have hfd : fderiv ℝ χ z = 0 := by rw [hev.fderiv_eq]; simp
    simp [g, a, χc, hχO z hz, hfd, symD, toSym6]
    rfl
  have hgO : ∀ᵐ z ∂μ.restrict O, g z = 0 := by
    filter_upwards [hp0, ae_restrict_mem hO.measurableSet] with z hz hzO
    rw [hgp z hzO, hz]
  have hgS₂ : ∀ᵐ z ∂μ.restrict G.S₂, g z = 0 :=
    ae_mono (Measure.restrict_mono hS₂O le_rfl) hgO
  have hgU : ∀ᵐ z ∂volume.restrict U, g z = 0 :=
    (volume_restrict_ac (r := r) hU.measurableSet hUO (hUS.trans hSr)).ae_le hgO
  obtain ⟨hA0, hU0⟩ := collar_killed_zero_loc G hF hsmall hSc hSr hKo hAS hU hUS hUc hθ hθc
    hWo hWA hWU hWne hvt hvS hv0 hv₀m hgm hgS₂ hgU htv' htg
  have hv₀O : ∀ z ∈ O, v₀ z = v₂ z := fun z hz => by simp [v₀, χc, hχO z hz]
  refine ⟨?_, ?_⟩
  · rw [← hA0]
    refine setLIntegral_congr_fun G.measurableSet_A fun z hz => ?_
    rw [hv₀O z (hS₂O (G.A_subset hz))]
  · filter_upwards [hU0, ae_restrict_mem hU.measurableSet] with z hz hzU
    rw [← hv₀O z (hUO hzU), hz]

end GraphLimit

/-! ### The smallness condition holds for large `F` -/

section Small

variable {r : ℝ}

/-- **`hsmall` for every large `F`.** For any `CollarGeom` with finite `Clin` and `J`, the
smallness condition of `collar_poincare` holds for all large `F`: its left side tends to `0` as
`F → ∞` (the terms carry `e^{-2 F cone L}` and `(F cone)⁻²`). -/
theorem eventually_hsmall (G : CollarGeom ch r) (hClin : G.Clin ≠ ⊤) (hJ : G.J ≠ ⊤) :
    ∀ᶠ F in atTop, 0 < F ∧ G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * G.ΓB) ^ 2) ≤
        2⁻¹ := by
  have hc := G.cone_pos
  have hL := G.L_pos
  have hlin : Tendsto (fun F : ℝ => F * G.cone) atTop atTop := tendsto_id.atTop_mul_const hc
  have h1 : Tendsto (fun F : ℝ => 2 * Real.exp (-(2 * (F * G.cone) * G.L))) atTop (𝓝 0) := by
    have hlin' : Tendsto (fun F : ℝ => 2 * (F * G.cone) * G.L) atTop atTop :=
      ((hlin.const_mul_atTop two_pos).atTop_mul_const hL)
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin')).const_mul 2
  have h2 : Tendsto (fun F : ℝ => 2 / (F * G.cone) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hlin)
  have e1 : Tendsto (fun F : ℝ => ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L))))
      atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal h1
  have e2 : Tendsto (fun F : ℝ => ENNReal.ofReal (2 / (F * G.cone) ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h2
  have hK : ENNReal.ofReal (27 * G.ΓB) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hE : Tendsto (fun F : ℝ => G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * G.ΓB) ^ 2))
      atTop (𝓝 0) := by
    have t1 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul e1 (Or.inr hJ))
      (Or.inr (by norm_num : (9 : ℝ≥0∞) ≠ ⊤))
    have t2 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul e2 (Or.inr hJ)) (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)))
      (Or.inr hK)
    have t := ENNReal.Tendsto.const_mul (t1.add t2)
      (a := G.Clin * Fintype.card G.ι)
      (Or.inr (ENNReal.mul_ne_top hClin (ENNReal.natCast_ne_top (Fintype.card G.ι))))
    simpa using t
  filter_upwards [eventually_gt_atTop 0,
    hE.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 2⁻¹))] with F hF hFs
  exact ⟨hF, hFs.le⟩

/-- **A concrete `hsmall` instance:** on the witness collar of the polar cap chart there is
`F > 0` satisfying the smallness condition of `collar_poincare` (and of `collar_killed_zero`). -/
theorem witness_hsmall (ν : ℝ) : ∃ F : ℝ, 0 < F ∧
    (PolarCapCollarGeom3D.witnessCollarGeom ν).Clin *
      Fintype.card (PolarCapCollarGeom3D.witnessCollarGeom ν).ι *
      (((PolarCapCollarGeom3D.witnessCollarGeom ν).J * ENNReal.ofReal (2 * Real.exp
        (-(2 * (F * (PolarCapCollarGeom3D.witnessCollarGeom ν).cone) *
          (PolarCapCollarGeom3D.witnessCollarGeom ν).L)))) * 9 +
        2 * ((PolarCapCollarGeom3D.witnessCollarGeom ν).J *
          ENNReal.ofReal (2 / (F * (PolarCapCollarGeom3D.witnessCollarGeom ν).cone) ^ 2)) *
          ENNReal.ofReal (27 * (PolarCapCollarGeom3D.witnessCollarGeom ν).ΓB) ^ 2) ≤ 2⁻¹ :=
  (eventually_hsmall _ (by simp [PolarCapCollarGeom3D.witnessCollarGeom,
    PolarCapCollarGeom3D.polarCollarGeom])
    (by simp [PolarCapCollarGeom3D.witnessCollarGeom,
      PolarCapCollarGeom3D.polarCollarGeom])).exists

end Small

/-! ### `KornOn` from the partition Korn inequality (#1679) -/

section Partition

open Classical in
/-- **`KornOn` from a partition of unity (`scat_korn_glob_loc`, #1679).** If the hypotheses of
`ScatKornGlobal3D.scat_korn_glob_loc` hold on all of `S` (the cutoffs `φⱼ` square-sum to `1` on
`S`, frame, weight and coefficient bounds on `S`), then Korn holds on `S` with that theorem's
constants. -/
theorem kornOn_of_partition {ι : Type*} (s : Finset ι) (φ : ι → E3 → ℝ) (a : ι → Fin 3 → E3)
    (θ : ι → Fin 3 → (E3 →L[ℝ] ℝ)) (ρlo : ι → ℝ) {κ Φ G Λ Bφ F r : ℝ} {N : ℕ} {S : Set E3}
    (hSr : S ⊆ ch.region) (hφ : ∀ j ∈ s, ContDiff ℝ 2 (φ j))
    (hsq : ∀ z ∈ S, ∑ j ∈ s, φ j z ^ 2 = 1)
    (hB : ∀ j ∈ s, ∀ z i, |fderiv ℝ (φ j) z (ch.frame z i)| ≤ Bφ)
    (hN : ∀ z, (s.filter fun j => z ∈ tsupport (φ j)).card ≤ N)
    (hspan : ∀ j ∈ s, ∀ b, b = ∑ i, θ j i b • a j i)
    (hfr : ∀ j ∈ s, ∀ z ∈ tsupport (φ j) ∩ S, ∀ i l, |θ j l (ch.frame z i - a j i)| ≤ κ)
    (hη : 9 * κ ^ 2 ≤ 1 / 8)
    (hΦ : ∀ z ∈ S, ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ z ∈ S, ∀ k i j, |ch.Γs z k i j| ≤ G)
    (hΛ : 0 ≤ Λ) (hρlo : ∀ j ∈ s, 0 < ρlo j)
    (hρ : ∀ j ∈ s, ∀ z ∈ tsupport (φ j) ∩ S, ρlo j ≤ ch.weight r z ∧ ch.weight r z ≤ Λ * ρlo j) :
    KornOn ch F r S (4 * (36 * Λ))
      (2 * (36 * Λ) * (9 * (Φ + 3 * G) ^ 2 + 6 * N * Bφ ^ 2) + 6 * N * Bφ ^ 2) :=
  fun _ hw hwc hwS => ScatKornGlobal3D.scat_korn_glob_loc ch s φ a θ ρlo hw hwc (hwS.trans hSr)
    hφ (fun z hz => hsq z (hwS hz)) hB hN hspan
    (fun j hj z hz => hfr j hj z ⟨hz.1, hwS hz.2⟩) hη (fun z hz => hΦ z (hwS hz))
    (fun z hz => hG z (hwS hz)) hΛ hρlo fun j hj z hz => hρ j hj z ⟨hz.1, hwS hz.2⟩

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc s₀ polarCapChart Form3D witnessChart)
open MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D (polarΛ)

/-- **`KornOn` on the polar collar from the partition (`polar_korn_partition`, #1679).** Fix
`R ≥ 1`. There are `Gb`, `Bc > 0` such that Korn holds, with explicit constants, on every
`S ⊆ region` of the polar cap chart on which `x ≤ ξ`, `136 R ξ ≤ 1`: no single box is needed. -/
theorem kornOn_polar_partition {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D}
    {hs : 0 < s₀ rr d η} {hGm : ThinCapDefs3D.SmoothMetric Gm} (hd : 0 < d) (hr : 0 < rr)
    (hη₂ : 0 ≤ η₂) (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (F q R : ℝ)
    (hR : 1 ≤ R) :
    ∃ Gb Bc : ℝ, 0 < Bc ∧ ∀ ξ : ℝ, 136 * R * ξ ≤ 1 → ∀ S : Set E3,
      S ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region → (∀ z ∈ S, xc rr d η z ≤ ξ) →
      KornOn (polarCapChart O rr d η η₂ Gm hs hGm) F q S (4 * (36 * polarΛ q))
        (2 * (36 * polarΛ q) * (9 * (|F| + 3 * Gb) ^ 2 + 6 * 63 * (Bc / R) ^ 2) +
          6 * 63 * (Bc / R) ^ 2) := by
  obtain ⟨Gb, Bc, hBc, h⟩ :=
    ScatKornPolarFeed3D.polar_korn_partition (O := O) (Gm := Gm) (hGm := hGm) hs hd hr hη₂ hc
      F q R hR
  exact ⟨Gb, Bc, hBc, fun ξ hξ S hSr hSx w hw hwc hwS =>
    h ξ hξ w hw hwc (hwS.trans hSr) fun z hz => hSx z (hwS hz)⟩

/-- **`KornOn` on the witness chart from the partition** (`witness_korn_partition`, `R = 1`):
on every `S ⊆ region` with `x ≤ ξ ≤ 1/136`. -/
theorem kornOn_witness_partition (F q : ℝ) : ∃ A B : ℝ, ∀ ξ : ℝ, 136 * ξ ≤ 1 → ∀ S : Set E3,
    S ⊆ witnessChart.region → (∀ z ∈ S, xc 1 1 (1 / 10) z ≤ ξ) → KornOn witnessChart F q S A B := by
  obtain ⟨Gb, Bc, -, h⟩ := ScatKornPolarFeed3D.witness_korn_partition F q
  exact ⟨_, _, fun ξ hξ S hSr hSx w hw hwc hwS =>
    h ξ (by linarith) w hw hwc (hwS.trans hSr) fun z hz => hSx z (hwS hz)⟩

/-- **Step 4 on the polar cap chart, Korn from the partition.** `collar_killed_zero_of_graph_limit`
on the polar cap chart of #1686 with `KornOn` supplied by `kornOn_polar_partition`: instead of a
Korn hypothesis, the compact `S` only needs `x ≤ ξ` on it, `136 R ξ ≤ 1` (any `R ≥ 1`). -/
theorem polar_collar_killed_zero_of_graph_limit {O' : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ}
    {Gm : Form3D} {hs : 0 < s₀ rr d η} {hGm : ThinCapDefs3D.SmoothMetric Gm} (hd : 0 < d)
    (hr : 0 < rr) (hη₂ : 0 ≤ η₂) (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) {R : ℝ}
    (hR : 1 ≤ R) {q : ℝ} (G : CollarGeom (polarCapChart O' rr d η η₂ Gm hs hGm) q) {F : ℝ}
    (hF : 0 < F)
    (hsmall : G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * G.ΓB) ^ 2) ≤ 2⁻¹)
    {S O U W : Set E3} (hSc : IsCompact S)
    (hSr : S ⊆ (polarCapChart O' rr d η η₂ Gm hs hGm).region) {ξ : ℝ} (hξ : 136 * R * ξ ≤ 1)
    (hSx : ∀ z ∈ S, xc rr d η z ≤ ξ) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχS : tsupport χ ⊆ S) (hO : IsOpen O) (hχO : ∀ z ∈ O, χ z = 1)
    (hS₂O : G.S₂ ⊆ O) (hU : IsOpen U) (hUO : U ⊆ O) (hUc : IsPreconnected U)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe (polarCapChart O' rr d η η₂ Gm hs hGm) θ U)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    (hWo : IsOpen W) (hWA : W ⊆ G.A) (hWU : W ⊆ U) (hWne : W.Nonempty)
    {w : ℕ → E3 → Vec3C} (hw : ∀ n, (polarCapChart O' rr d η η₂ Gm hs hGm).IsTestField (w n))
    (hw0 : ∀ n, ∀ p ∈ G.S₂ \ G.A, w n p = 0)
    {v₂ : E3 → Vec3C} (hv₂m : AEStronglyMeasurable v₂ volume)
    {p : E3 → Sym6} (hpm : AEStronglyMeasurable p volume)
    (hp0 : ∀ᵐ z ∂((polarCapChart O' rr d η η₂ Gm hs hGm).measureF q).restrict O, p z = 0)
    (htv : Tendsto (fun n => eLpNorm (w n - v₂) 2
      ((polarCapChart O' rr d η η₂ Gm hs hGm).measureF q)) atTop (𝓝 0))
    (htp : Tendsto (fun n => eLpNorm ((polarCapChart O' rr d η η₂ Gm hs hGm).dsF F (w n) - p) 2
      ((polarCapChart O' rr d η η₂ Gm hs hGm).measureF q)) atTop (𝓝 0)) :
    (∫⁻ z in G.A, ‖v₂ z‖ₑ ^ 2 ∂(polarCapChart O' rr d η η₂ Gm hs hGm).measureF q) = 0 ∧
      ∀ᵐ z ∂volume.restrict U, v₂ z = 0 := by
  obtain ⟨Gb, Bc, -, hK⟩ := kornOn_polar_partition (O := O') (Gm := Gm) (hs := hs) (hGm := hGm)
    hd hr hη₂ hc F q R hR
  exact collar_killed_zero_of_graph_limit G hF hsmall hSc hSr (hK ξ hξ S hSr hSx) hχ hχc hχS hO
    hχO hS₂O hU hUO hUc hθ hθc hWo hWA hWU hWne hw hw0 hv₂m hpm hp0 htv htp

end Partition

/-! ### One instance meeting every hypothesis of step 4 -/

section JointInstance

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
  (xc s₀ polarCapChart witnessChart s₀_witness smoothMetric_euclid Ψ)
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
  (ynorm box bigBox marg continuous_ynorm measurableSet_box hbig_of_sq polarCollarGeom)

/-- The chart coordinate `x` of the witness chart. -/
abbrev xw : E3 → ℝ := xc 1 1 (1 / 10)

theorem continuous_xw : Continuous xw := (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous

theorem xw_eq (w : E3) : xw w = 19 / 10 * (Real.exp (w 0) - 1) := by
  simp only [xw, xc, s₀]; norm_num

/-- The small-`x` witness collar: `1/400 < x ≤ 1/200`, `|y| ≤ 1/10`, flow parameter `1/8`; its
big box `S₂` lies in the region. -/
theorem small_hbig :
    ∀ w ∈ bigBox 1 1 (1 / 10) (1 / 8) (1 / 400) (1 / 200) (1 / 10),
      ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) w‖ < 1 + 1 / 10 := by
  refine hbig_of_sq s₀_witness zero_le_one zero_le_one (by norm_num) (by norm_num)
    fun ρ hρ => ?_
  have hs : s₀ 1 1 (1 / 10) = 19 / 10 := by norm_num [s₀]
  have hm : marg (1 / 8 : ℝ) = 1 / 14 := by norm_num [marg]
  rw [hs] at hρ
  rw [hm]
  obtain ⟨h1, h2⟩ := hρ
  have hsq : √(1 + ((1 : ℝ) / 10 + 1 / 14) ^ 2) ≤ 203 / 200 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hq : 0 < √(1 + ((1 : ℝ) / 10 + 1 / 14) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  have : 2 * 1 * 1 * ρ / (203 / 200) ≤ 2 * 1 * 1 * ρ / √(1 + ((1 : ℝ) / 10 + 1 / 14) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hq hsq
  norm_num at h2
  nlinarith

/-- The same bound on a larger box `1/6400 < x ≤ 1/160`, `|y| ≤ 1/4` (contains `smallS`). -/
theorem small_hbig' :
    ∀ w ∈ bigBox 1 1 (1 / 10) (1 / 8) (1 / 6400) (7 / 1280) (5 / 28),
      ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) w‖ < 1 + 1 / 10 := by
  refine hbig_of_sq s₀_witness zero_le_one zero_le_one (by norm_num) (by norm_num)
    fun ρ hρ => ?_
  have hs : s₀ 1 1 (1 / 10) = 19 / 10 := by norm_num [s₀]
  have hm : marg (1 / 8 : ℝ) = 1 / 14 := by norm_num [marg]
  rw [hs] at hρ
  rw [hm]
  obtain ⟨h1, h2⟩ := hρ
  have hsq : √(1 + ((5 : ℝ) / 28 + 1 / 14) ^ 2) ≤ 104 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hq : 0 < √(1 + ((5 : ℝ) / 28 + 1 / 14) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  have : 2 * 1 * 1 * ρ / (104 / 100) ≤ 2 * 1 * 1 * ρ / √(1 + ((5 : ℝ) / 28 + 1 / 14) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hq hsq
  norm_num at h2
  nlinarith

/-- The small-`x` witness collar (`A` = the box `1/400 < x ≤ 1/200`, `|y| ≤ 1/10`). -/
def smallCollarGeom (ν : ℝ) : CollarGeom witnessChart ν :=
  polarCollarGeom (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (1 / 10) (fun _ => innerSL ℝ)
    s₀_witness smoothMetric_euclid ν (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) small_hbig _ measurableSet_box subset_rfl

/-- The compact Korn set `1/3200 ≤ x ≤ 1/160`, `|y| ≤ 1/4`. -/
def smallS : Set E3 := {w | 1 / 3200 ≤ xw w ∧ xw w ≤ 1 / 160 ∧ ynorm w ≤ 1 / 4}

/-- The open set where the cutoff is `1`: `1/800 < x < 1/170`, `|y| < 1/5`. -/
def smallO : Set E3 := {w | 1 / 800 < xw w ∧ xw w < 1 / 170 ∧ ynorm w < 1 / 5}

/-- The open seed set inside the collar: `1/400 < x < 1/200`, `|y| < 1/10`. -/
def smallW : Set E3 := {w | 1 / 400 < xw w ∧ xw w < 1 / 200 ∧ ynorm w < 1 / 10}

theorem isOpen_smallO : IsOpen smallO :=
  (isOpen_lt continuous_const continuous_xw).inter ((isOpen_lt continuous_xw continuous_const).inter
    (isOpen_lt continuous_ynorm continuous_const))

theorem isOpen_smallW : IsOpen smallW :=
  (isOpen_lt continuous_const continuous_xw).inter ((isOpen_lt continuous_xw continuous_const).inter
    (isOpen_lt continuous_ynorm continuous_const))

theorem isClosed_smallS : IsClosed smallS :=
  (isClosed_le continuous_const continuous_xw).inter
    ((isClosed_le continuous_xw continuous_const).inter
    (isClosed_le continuous_ynorm continuous_const))

theorem sq_le_of_ynorm_le {w : E3} {c : ℝ} (hc : 0 ≤ c) (h : ynorm w ≤ c) :
    w 1 ^ 2 + w 2 ^ 2 ≤ c ^ 2 := by
  have h0 : 0 ≤ w 1 ^ 2 + w 2 ^ 2 := by positivity
  have := Real.sq_sqrt h0
  simp only [ynorm] at h
  nlinarith [Real.sqrt_nonneg (w 1 ^ 2 + w 2 ^ 2)]

theorem isCompact_smallS : IsCompact smallS := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_smallS ?_
  refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 2)).subset fun w hw => ?_
  obtain ⟨h1, h2, h3⟩ := hw
  rw [xw_eq] at h1 h2
  have hy := sq_le_of_ynorm_le (by norm_num) h3
  have hw0 : 0 ≤ w 0 := by
    by_contra h
    have := Real.exp_lt_exp.2 (not_le.1 h); rw [Real.exp_zero] at this; linarith
  have hw0' : w 0 ≤ 1 := by linarith [Real.add_one_le_exp (w 0)]
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_left
    (by norm_num)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith

theorem smallS_subset_region : smallS ⊆ witnessChart.region := by
  intro w ⟨h1, h2, h3⟩
  refine PolarCapCollarGeom3D.bigBox_subset_region (G := fun _ => innerSL ℝ) (hs := s₀_witness)
    (hG := smoothMetric_euclid) (by norm_num) small_hbig' ⟨by linarith, by linarith, ?_⟩
  have hm : marg (1 / 8 : ℝ) = 1 / 14 := by norm_num [marg]
  rw [hm]; linarith

/-- The centre point of `smallO` and `smallW`: `(log (571/570), 0, 0)`, where `x = 1/300`. -/
def smallP : E3 := !₂[Real.log (571 / 570), 0, 0]

theorem xw_smallP : xw smallP = 1 / 300 := by
  rw [xw_eq]
  have : Real.exp (smallP 0) = 571 / 570 := by
    simp [smallP, Real.exp_log (by norm_num : (0 : ℝ) < 571 / 570)]
  rw [this]; norm_num

theorem ynorm_smallP : ynorm smallP = 0 := by simp [ynorm, smallP]

theorem smallP_mem_smallW : smallP ∈ smallW :=
  ⟨by rw [xw_smallP]; norm_num, by rw [xw_smallP]; norm_num, by rw [ynorm_smallP]; norm_num⟩

theorem smallW_subset_box : smallW ⊆ box 1 1 (1 / 10) (1 / 400) (1 / 200) (1 / 10) :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2.le, h3.le⟩

theorem smallW_subset_smallO : smallW ⊆ smallO :=
  fun _ ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩

theorem bigBox_subset_smallO :
    bigBox 1 1 (1 / 10) (1 / 8) (1 / 400) (1 / 200) (1 / 10) ⊆ smallO := by
  intro w ⟨h1, h2, h3⟩
  have hm : marg (1 / 8 : ℝ) = 1 / 14 := by norm_num [marg]
  rw [hm] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem smallO_subset_smallS : smallO ⊆ smallS :=
  fun _ ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩

theorem ynorm_lt_iff {w : E3} {c : ℝ} (hc : 0 < c) : ynorm w < c ↔ w 1 ^ 2 + w 2 ^ 2 < c ^ 2 :=
  Real.sqrt_lt' hc

theorem smallP_mem_smallO : smallP ∈ smallO := smallW_subset_smallO smallP_mem_smallW

/-- `smallO` is star-convex about `smallP`, hence preconnected. -/
theorem isPreconnected_smallO : IsPreconnected smallO := by
  refine (StarConvex.isPathConnected (a := smallP) ?_ smallP_mem_smallO).isConnected.isPreconnected
  intro w ⟨h1, h2, h3⟩ a b ha hb hab
  have ha' : a = 1 - b := by linarith
  have hc0 : (a • smallP + b • w) 0 = a * Real.log (571 / 570) + b * w 0 := by
    simp [smallP]
  have hc1 : (a • smallP + b • w) 1 = b * w 1 := by simp [smallP]
  have hc2 : (a • smallP + b • w) 2 = b * w 2 := by simp [smallP]
  have hp0 : Real.exp (Real.log (571 / 570)) = 571 / 570 := Real.exp_log (by norm_num)
  rw [xw_eq] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [xw_eq, hc0]
    have hmin : min (Real.log (571 / 570)) (w 0) ≤ a * Real.log (571 / 570) + b * w 0 := by
      rcases le_total (Real.log (571 / 570)) (w 0) with h | h
      · rw [min_eq_left h]
        rw [ha']; nlinarith [mul_nonneg hb (sub_nonneg.2 h)]
      · rw [min_eq_right h]
        rw [ha']; nlinarith [mul_nonneg hb (sub_nonneg.2 h)]
    have he := Real.exp_le_exp.2 hmin
    rcases le_total (Real.log (571 / 570)) (w 0) with h | h
    · rw [min_eq_left h, hp0] at he; nlinarith
    · rw [min_eq_right h] at he; nlinarith
  · rw [xw_eq, hc0]
    have hcv := convexOn_exp.2 (Set.mem_univ (Real.log (571 / 570))) (Set.mem_univ (w 0)) ha hb
      hab
    simp only [smul_eq_mul, hp0] at hcv
    nlinarith
  · rw [ynorm_lt_iff (by norm_num), hc1, hc2]
    rw [ynorm_lt_iff (by norm_num)] at h3
    have hb1 : b ≤ 1 := by linarith
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]

/-- A smooth cutoff, `= 1` on `smallO`, supported in `smallS`. -/
theorem exists_small_cutoff : ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ smallS ∧ ∀ z ∈ smallO, χ z = 1 := by
  set M : Set E3 := {w | 1 / 1600 < xw w ∧ xw w < 1 / 165 ∧ ynorm w < 9 / 40}
  set T : Set E3 := {w | 1 / 800 ≤ xw w ∧ xw w ≤ 1 / 170 ∧ ynorm w ≤ 1 / 5}
  have hM : IsOpen M := (isOpen_lt continuous_const continuous_xw).inter
    ((isOpen_lt continuous_xw continuous_const).inter (isOpen_lt continuous_ynorm continuous_const))
  have hT : IsClosed T := (isClosed_le continuous_const continuous_xw).inter
    ((isClosed_le continuous_xw continuous_const).inter
      (isClosed_le continuous_ynorm continuous_const))
  have hTM : T ⊆ M := fun _ ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hM hT hTM
  have hMc : closure M ⊆ smallS := by
    refine closure_minimal ?_ isClosed_smallS
    exact fun _ ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩
  have hts : tsupport χ ⊆ smallS := by rw [tsupport, hsupp]; exact hMc
  refine ⟨χ, hχ, isCompact_smallS.of_isClosed_subset (isClosed_tsupport _) hts, hts,
    fun z hz => (hone z).1 ?_⟩
  obtain ⟨h1, h2, h3⟩ := hz
  exact ⟨h1.le, h2.le, h3.le⟩

/-- **Step 4 with every geometric hypothesis discharged (joint instance).** On the witness chart
of #1686, with the small-`x` collar `smallCollarGeom q` (`A`: `1/400 < x ≤ 1/200`, `|y| ≤ 1/10`),
there are `F > 0` and a smooth cutoff `χ = 1` on `smallO` with support in the compact Korn set
`smallS`, such that every graph-norm limit `v₂` of test fields `w n` (vanishing on `S₂ \ A`), whose
potential part `p` vanishes on `smallO`, vanishes on the collar and on `smallO`. Korn comes from
the partition (`polar_korn_partition`, `x ≤ 1/160` on `smallS`), the smallness condition from
`eventually_hsmall`, unique continuation runs on the preconnected `smallO` with the polar coframe,
seeded on `smallW`. -/
theorem witness_step4_instance (q : ℝ) : ∃ F : ℝ, 0 < F ∧ ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ tsupport χ ⊆ smallS ∧ (∀ z ∈ smallO, χ z = 1) ∧
    ∀ {w : ℕ → E3 → Vec3C} {v₂ : E3 → Vec3C} {p : E3 → Sym6},
      (∀ n, witnessChart.IsTestField (w n)) →
      (∀ n, ∀ y ∈ (smallCollarGeom q).S₂ \ (smallCollarGeom q).A, w n y = 0) →
      AEStronglyMeasurable v₂ volume → AEStronglyMeasurable p volume →
      (∀ᵐ z ∂(witnessChart.measureF q).restrict smallO, p z = 0) →
      Tendsto (fun n => eLpNorm (w n - v₂) 2 (witnessChart.measureF q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (witnessChart.dsF F (w n) - p) 2 (witnessChart.measureF q))
        atTop (𝓝 0) →
      (∫⁻ z in (smallCollarGeom q).A, ‖v₂ z‖ₑ ^ 2 ∂witnessChart.measureF q) = 0 ∧
        ∀ᵐ z ∂volume.restrict smallO, v₂ z = 0 := by
  obtain ⟨F, hF, hsmall⟩ := (eventually_hsmall (smallCollarGeom q)
    (by simp [smallCollarGeom, polarCollarGeom])
    (by simp [smallCollarGeom, polarCollarGeom])).exists
  obtain ⟨χ, hχ, hχc, hχS, hχO⟩ := exists_small_cutoff
  refine ⟨F, hF, χ, hχ, hχc, hχS, hχO, fun hw hw0 hv₂m hpm hp0 htv htp => ?_⟩
  have hOr : smallO ⊆ witnessChart.region := smallO_subset_smallS.trans smallS_subset_region
  exact polar_collar_killed_zero_of_graph_limit one_pos one_pos (by norm_num)
    ScatKornPolarFeed3D.witness_hc le_rfl (smallCollarGeom q) hF hsmall isCompact_smallS
    smallS_subset_region (ξ := 1 / 160) (by norm_num) (fun z hz => hz.2.1) hχ hχc hχS
    isOpen_smallO hχO bigBox_subset_smallO isOpen_smallO subset_rfl isPreconnected_smallO
    (PolarChartFrameFacts3D.isCoframe_polarCapChart.mono hOr)
    (fun i => (PolarChartFrameFacts3D.contDiffOn_polarCoframe i).mono hOr)
    isOpen_smallW smallW_subset_box smallW_subset_smallO ⟨smallP, smallP_mem_smallW⟩
    hw hw0 hv₂m hpm hp0 htv htp

/-- The analytic hypotheses of `witness_step4_instance` are met (by the zero sequence), so the
instance is not vacuous on that side either. -/
theorem witness_step4_zero_data (q F : ℝ) :
    (∀ n : ℕ, witnessChart.IsTestField ((fun _ _ => 0 : ℕ → E3 → Vec3C) n)) ∧
    (∀ᵐ z ∂(witnessChart.measureF q).restrict smallO, (0 : E3 → Sym6) z = 0) ∧
    Tendsto (fun n => eLpNorm ((fun _ _ => 0 : ℕ → E3 → Vec3C) n - 0) 2
      (witnessChart.measureF q)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (witnessChart.dsF F ((fun _ _ => 0 : ℕ → E3 → Vec3C) n) - 0) 2
      (witnessChart.measureF q)) atTop (𝓝 0) := by
  have hd : witnessChart.dsF F (fun _ => (0 : Vec3C)) = 0 := funext fun z =>
    witnessChart.dsF_eq_zero_of_notMem F (by simp)
  refine ⟨fun n => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
    Eventually.of_forall fun z => rfl, ?_, ?_⟩
  · simp
  · simp [hd]

/-- The field `f · e₀` of a real bump `f`. -/
def bumpField (f : E3 → ℝ) (z : E3) : Vec3C := (f z : ℂ) • EuclideanSpace.single 0 (1 : ℂ)

theorem bumpField_isTestField {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfr : tsupport f ⊆ witnessChart.region) : witnessChart.IsTestField (bumpField f) := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp hf).smul contDiff_const, ?_, ?_⟩
  · exact (hfc.comp_left Complex.ofReal_zero).smul_right
  · exact (tsupport_smul_subset_left _ _).trans
      ((tsupport_comp_subset Complex.ofReal_zero _).trans hfr)

theorem tsupport_bumpField (f : E3 → ℝ) : tsupport (bumpField f) ⊆ tsupport f :=
  (tsupport_smul_subset_left _ _).trans (tsupport_comp_subset Complex.ofReal_zero _)

theorem bumpField_apply_zero (f : E3 → ℝ) (z : E3) : bumpField f z 0 = f z := by
  simp [bumpField]

/-- **Nonzero data for the joint instance (consistency with `v₂ ≠ 0`).** A bump field `w ≠ 0`
supported in the region near `x = 1/10`, away from `smallS`: the constant sequence `w`, with
`v₂ = w` and `p = dsF w`, meets every analytic hypothesis of `witness_step4_instance`, with
`p = 0` on `smallO` because `dsF` is local. -/
theorem witness_step4_nonzero_data (q F : ℝ) : ∃ w : E3 → Vec3C, w ≠ 0 ∧
    witnessChart.IsTestField w ∧
    (∀ y ∈ (smallCollarGeom q).S₂ \ (smallCollarGeom q).A, w y = 0) ∧
    AEStronglyMeasurable w volume ∧ AEStronglyMeasurable (witnessChart.dsF F w) volume ∧
    (∀ᵐ z ∂(witnessChart.measureF q).restrict smallO, witnessChart.dsF F w z = 0) ∧
    Tendsto (fun _ : ℕ => eLpNorm (w - w) 2 (witnessChart.measureF q)) atTop (𝓝 0) ∧
    Tendsto (fun _ : ℕ => eLpNorm (witnessChart.dsF F w - witnessChart.dsF F w) 2
      (witnessChart.measureF q)) atTop (𝓝 0) := by
  set V : Set E3 := witnessChart.region ∩ {z | 1 / 100 < xw z}
  have hV : IsOpen V := witnessChart.isOpen_region.inter (isOpen_lt continuous_const continuous_xw)
  have hmem : ScatKornGlobal3D.wStar ∈ V := ⟨PolarCapScatChart3D.witness_mem_region, by
    change 1 / 100 < xc 1 1 (1 / 10) ScatKornGlobal3D.wStar
    rw [ScatKornGlobal3D.xc_wStar]; norm_num⟩
  obtain ⟨f, hfV, hfc, hf, -, hf1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hV.mem_nhds hmem)
  have hfr : tsupport f ⊆ witnessChart.region := hfV.trans inter_subset_left
  have ht := bumpField_isTestField hf hfc hfr
  have hoff : ∀ z, xw z ≤ 1 / 100 → z ∉ tsupport (bumpField f) := fun z hz h =>
    absurd (hfV (tsupport_bumpField f h)).2 (not_lt.2 hz)
  have h1 : ContDiff ℝ 1 (bumpField f) := ht.1.of_le (by simp)
  refine ⟨bumpField f, fun h => ?_, ht, fun y hy => ?_, h1.continuous.aestronglyMeasurable,
    (PotentialsDensity3D.continuous_dsF witnessChart F h1 ht.2.1 ht.2.2).aestronglyMeasurable,
    ?_, by simp, by simp⟩
  · have := congrArg (fun g => g ScatKornGlobal3D.wStar 0) h
    simp only [bumpField_apply_zero, hf1, Pi.zero_apply, PiLp.zero_apply] at this
    norm_num at this
  · have hyO := bigBox_subset_smallO hy.1
    exact image_eq_zero_of_notMem_tsupport (hoff y (by linarith [hyO.2.1]))
  · refine (ae_restrict_mem isOpen_smallO.measurableSet).mono fun z hz => ?_
    exact witnessChart.dsF_eq_zero_of_notMem F (hoff z (by linarith [hz.2.1]))

/-- **Necessity control: the kill `p = 0` on `smallO` is what does the work.** For a bump field
`w` with `w(smallP) ≠ 0`, supported in the seed `smallW` (inside the collar), the constant
sequence `w`, `v₂ = w`, `p = dsF w` meets every hypothesis of `witness_step4_instance` except
`p = 0` on `smallO`, and its conclusion fails: `w` is not `0` a.e. on `smallO`. -/
theorem witness_step4_needs_kill (q F : ℝ) : ∃ w : E3 → Vec3C, witnessChart.IsTestField w ∧
    (∀ y ∈ (smallCollarGeom q).S₂ \ (smallCollarGeom q).A, w y = 0) ∧
    AEStronglyMeasurable w volume ∧ AEStronglyMeasurable (witnessChart.dsF F w) volume ∧
    Tendsto (fun _ : ℕ => eLpNorm (w - w) 2 (witnessChart.measureF q)) atTop (𝓝 0) ∧
    Tendsto (fun _ : ℕ => eLpNorm (witnessChart.dsF F w - witnessChart.dsF F w) 2
      (witnessChart.measureF q)) atTop (𝓝 0) ∧
    ¬ ∀ᵐ z ∂volume.restrict smallO, w z = 0 := by
  obtain ⟨f, hfW, hfc, hf, -, hf1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_smallW.mem_nhds smallP_mem_smallW)
  have hWr : smallW ⊆ witnessChart.region :=
    smallW_subset_smallO.trans (smallO_subset_smallS.trans smallS_subset_region)
  have ht := bumpField_isTestField hf hfc (hfW.trans hWr)
  have h1 : ContDiff ℝ 1 (bumpField f) := ht.1.of_le (by simp)
  refine ⟨bumpField f, ht, fun y hy => ?_, h1.continuous.aestronglyMeasurable,
    (PotentialsDensity3D.continuous_dsF witnessChart F h1 ht.2.1 ht.2.2).aestronglyMeasurable,
    by simp, by simp, fun hae => ?_⟩
  · refine image_eq_zero_of_notMem_tsupport fun h => hy.2 ?_
    exact smallW_subset_box (hfW (tsupport_bumpField f h))
  · -- `f > 1/2` on an open neighbourhood of `smallP` inside `smallO`, of positive volume
    set N : Set E3 := smallO ∩ {z | 1 / 2 < f z}
    have hN : IsOpen N := isOpen_smallO.inter (isOpen_lt continuous_const hf.continuous)
    have hNne : N.Nonempty :=
      ⟨smallP, smallP_mem_smallO, by change 1 / 2 < f smallP; rw [hf1]; norm_num⟩
    have hpos : 0 < volume N := hN.measure_pos volume hNne
    have h0 : ∀ᵐ z ∂volume.restrict N, bumpField f z = 0 :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hae
    rw [ae_restrict_iff' hN.measurableSet] at h0
    have hnull : volume N = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (h0.mono fun z hz hzN => ?_)
      have := congrArg (fun v : Vec3C => v 0) (hz hzN)
      simp only [bumpField_apply_zero, PiLp.zero_apply] at this
      norm_num at this
      have h2 : 1 / 2 < f z := hzN.2
      linarith
    exact hpos.ne' hnull

end JointInstance

end MathlibExt.Analysis.Scattering.CollarAssembly3D
