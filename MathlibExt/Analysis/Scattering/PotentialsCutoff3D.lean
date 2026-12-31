/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.PotentialsDensity3D

/-!
# Cutoffs: potentials of fields that are not compactly supported (rung 3e-density)

`PotentialsDensity3D.dsF_mem_potSpace` handles `C¹` fields with compact support in the region.
This file removes the compact support by cutoffs `χₙ v`. The product rule
`dsF (χ v) = χ dsF v + sym(dχ ⊗ v)` (`dsF_smul`) and dominated convergence give
`dsF_mem_potSpace_of_cutoff`: if `dsF v ∈ L²_F`, `χₙ → 1` on the region with `|χₙ| ≤ 1`, each
`χₙ v` is `C¹` with compact support in the region, and the commutators `(V_i χₙ) |v|` tend to `0`
under one `L²_F` bound, then the class of `dsF v` lies in `potSpace F r`.

The cutoffs at `x → 0` and at `Σ₂` (parts (ii) and (iii) of the density step) instantiate it.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016))
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff ENNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKorn3D
open MathlibExt.Analysis.Scattering.PotentialsDensity3D

namespace MathlibExt.Analysis.Scattering.PotentialsCutoff3D

variable (ch : ScatChart)

/-! ### The product rule -/

theorem frameD_smul {χ : E3 → ℝ} {w : E3 → Vec3C} {z : E3} (hχ : DifferentiableAt ℝ χ z)
    (hw : DifferentiableAt ℝ w z) (i j : Fin 3) :
    ch.frameD (fun y => (χ y : ℂ) • w y) z i j =
      (χ z : ℂ) * ch.frameD w z i j + (fderiv ℝ χ z (ch.frame z i) : ℂ) * w z j := by
  have hc := (Complex.ofRealCLM.hasFDerivAt (x := χ z)).comp z hχ.hasFDerivAt
  have hwj : DifferentiableAt ℝ (fun y => w y j) z :=
    ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp
      z hw
  have hprod := hc.mul hwj.hasFDerivAt
  have hfun : (fun y => ((χ y : ℂ) • w y : Vec3C) j) =
      (Complex.ofRealCLM ∘ χ) * fun y => w y j := by
    funext y; simp
  simp only [ScatChart.frameD]
  rw [hfun, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

theorem dsym_smul {χ : E3 → ℝ} {w : E3 → Vec3C} {z : E3} (hχ : DifferentiableAt ℝ χ z)
    (hw : DifferentiableAt ℝ w z) (i j : Fin 3) :
    ch.dsym (fun y => (χ y : ℂ) • w y) z i j =
      (χ z : ℂ) * ch.dsym w z i j +
        symD (fun i j => (fderiv ℝ χ z (ch.frame z i) : ℂ) * w z j) i j := by
  have hs : ∑ k, (ch.Γs z k i j : ℂ) * ((χ z : ℂ) • w z) k =
      (χ z : ℂ) * ∑ k, (ch.Γs z k i j : ℂ) * w z k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  simp only [ScatChart.dsym, frameD_smul ch hχ hw, symD, hs]
  ring

/-- **The product rule for `dsF`.** At a point of the region,
`dsF (χ v) = χ dsF v + sym((V_i χ) v_j)`. -/
theorem dsF_smul (F : ℝ) {χ : E3 → ℝ} {v : E3 → Vec3C} {z : E3} (hz : z ∈ ch.region)
    (hχ : DifferentiableAt ℝ χ z) (hv : DifferentiableAt ℝ v z) :
    ch.dsF F (fun y => (χ y : ℂ) • v y) z = (χ z : ℂ) • ch.dsF F v z +
      toSym6 (symD fun i j => (fderiv ℝ χ z (ch.frame z i) : ℂ) * v z j) := by
  have hq : DifferentiableAt ℝ (fun y => F / ch.x y) z :=
    ((ch.contDiffOn_div_x F).differentiableOn (by norm_num)).differentiableAt
      (ch.isOpen_region.mem_nhds hz)
  have he : DifferentiableAt ℝ (fun y => (rexp (F / ch.x y) : ℂ)) z :=
    (Complex.ofRealCLM.differentiableAt).comp z hq.exp
  have hu : DifferentiableAt ℝ (fun y => (rexp (F / ch.x y) : ℂ) • v y) z := he.smul hv
  have hfun : (fun y => (rexp (F / ch.x y) : ℂ) • ((χ y : ℂ) • v y)) =
      fun y => (χ y : ℂ) • ((rexp (F / ch.x y) : ℂ) • v y) := by
    funext y; exact smul_comm _ _ _
  have hee : (rexp (-F / ch.x z) : ℂ) * (rexp (F / ch.x z) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  simp only [ScatChart.dsF]
  rw [hfun]
  ext k
  simp only [toSym6, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    dsym_smul ch hχ hu, symD]
  linear_combination ((symCoef k : ℂ) * ((fderiv ℝ χ z (ch.frame z (symIdx k).1) : ℂ) *
      v z (symIdx k).2 + (fderiv ℝ χ z (ch.frame z (symIdx k).2) : ℂ) * v z (symIdx k).1) / 2) *
    hee

/-- The norm of the commutator term. -/
theorem norm_toSym6_symD_le {a : Fin 3 → ℂ} {b : Vec3C} {A : ℝ} (ha : ∀ i, ‖a i‖ ≤ A) :
    ‖toSym6 (symD fun i j => a i * b j)‖ ≤ 3 * (A * ‖b‖) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  set M := A * ‖b‖
  have hX : ∀ i j, ‖symD (fun i j => a i * b j) i j‖ ≤ M := fun i j => by
    have h1 : ‖a i * b j‖ ≤ M := by
      rw [norm_mul]; exact mul_le_mul (ha i) (PiLp.norm_apply_le _ j) (norm_nonneg _) hA
    have h2 : ‖a j * b i‖ ≤ M := by
      rw [norm_mul]; exact mul_le_mul (ha j) (PiLp.norm_apply_le _ i) (norm_nonneg _) hA
    simp only [symD, norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (a i * b j) (a j * b i)]
  have hsym : ∀ i j, symD (fun i j => a i * b j) i j = symD (fun i j => a i * b j) j i :=
    fun i j => by simp only [symD]; ring
  have hM0 : 0 ≤ M := by positivity
  have hsq : ‖toSym6 (symD fun i j => a i * b j)‖ ^ 2 ≤ (3 * M) ^ 2 := by
    rw [norm_toSym6_sq hsym]
    calc frob _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, M ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hX i j) 2
      _ = (3 * M) ^ 2 := by simp; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-! ### Dominated convergence -/

theorem contDiff_of_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E3 → E} (hf : ContDiffOn ℝ 1 f ch.region) (hs : tsupport f ⊆ ch.region) :
    ContDiff ℝ 1 f :=
  contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ ch.region
    · exact hf.contDiffAt (ch.isOpen_region.mem_nhds hz)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h))

theorem ae_mem_region (r : ℝ) : ∀ᵐ z ∂ch.measureF r, z ∈ ch.region := by
  rw [ae_iff, ScatChart.measureF, withDensity_apply _
    (ch.isOpen_region.measurableSet.compl.congr (by ext; simp))]
  refine (setLIntegral_congr_fun (g := fun _ => (0 : ℝ≥0∞))
    (ch.isOpen_region.measurableSet.compl.congr (by ext; simp)) fun z hz => ?_).trans
    (setLIntegral_const _ _ |>.trans (zero_mul _))
  simp only [ScatChart.dens, indicator_of_notMem (show z ∉ ch.region from hz),
    Real.toNNReal_zero, ENNReal.coe_zero]

/-- A function continuous on the region is `μ_r`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_of_continuousOn (r : ℝ) {E : Type*} [NormedAddCommGroup E]
    {f : E3 → E} (hf : ContinuousOn f ch.region) : AEStronglyMeasurable f (ch.measureF r) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_region ch r)]
  exact hf.aestronglyMeasurable ch.isOpen_region.measurableSet

/-- The product-rule bound `‖dsF (χ v)‖ ≤ |χ| ‖dsF v‖ + 3 (Σᵢ |V_i χ|) ‖v‖` at a point of the
region. -/
theorem norm_dsF_smul_le (F : ℝ) {χ : E3 → ℝ} {v : E3 → Vec3C} {z : E3} (hz : z ∈ ch.region)
    (hχ : DifferentiableAt ℝ χ z) (hv : DifferentiableAt ℝ v z) :
    ‖ch.dsF F (fun y => (χ y : ℂ) • v y) z‖ ≤ |χ z| * ‖ch.dsF F v z‖ +
      3 * ((∑ i, |fderiv ℝ χ z (ch.frame z i)|) * ‖v z‖) := by
  rw [dsF_smul ch F hz hχ hv]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_toSym6_symD_le fun i => ?_))
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |fderiv ℝ χ z (ch.frame z i)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)

/-- **Cutoff closure (core).** Let `dsF v ∈ L²_F` and `χₙ` cutoffs with `χₙ → 1` and
`|χₙ| ≤ 1` on the region, such that each class of `dsF (χₙ v)` is in `potSpace F r` and the
commutators `(V_i χₙ) ‖v‖ ≤ D ∈ L²_F` tend to `0`. Then the class of `dsF v` is in
`potSpace F r`. The cutoffs may be applied one after the other: the hypothesis `hin` can come
from an earlier use of this theorem. -/
theorem mem_potSpace_of_cutoff (F r : ℝ) {v : E3 → Vec3C} (hv : ContDiffOn ℝ 1 v ch.region)
    (hvL : MemLp (ch.dsF F v) 2 (ch.measureF r))
    (χ : ℕ → E3 → ℝ) (hχ : ∀ n, ContDiffOn ℝ 1 (χ n) ch.region)
    (hmem : ∀ n, MemLp (ch.dsF F fun y => (χ n y : ℂ) • v y) 2 (ch.measureF r))
    (hin : ∀ n, (hmem n).toLp _ ∈ ch.potSpace F r)
    (hχ1 : ∀ n, ∀ z ∈ ch.region, |χ n z| ≤ 1)
    (hχlim : ∀ z ∈ ch.region, Tendsto (fun n => χ n z) atTop (𝓝 1))
    {D : E3 → ℝ} (hD : MemLp D 2 (ch.measureF r))
    (hcomm : ∀ n, ∀ z ∈ ch.region, ∀ i, |fderiv ℝ (χ n) z (ch.frame z i)| * ‖v z‖ ≤ D z)
    (hcomm0 : ∀ z ∈ ch.region, ∀ i,
      Tendsto (fun n => fderiv ℝ (χ n) z (ch.frame z i) * ‖v z‖) atTop (𝓝 0)) :
    hvL.toLp (ch.dsF F v) ∈ ch.potSpace F r := by
  set w : ℕ → E3 → Vec3C := fun n y => (χ n y : ℂ) • v y with hw
  -- the pointwise bound and limit on the region
  set A : ℕ → E3 → ℝ := fun n z => ∑ i, |fderiv ℝ (χ n) z (ch.frame z i)| with hA
  have hdiff : ∀ n, ∀ z ∈ ch.region, ‖ch.dsF F (w n) z - ch.dsF F v z‖ ≤
      |χ n z - 1| * ‖ch.dsF F v z‖ + 3 * (A n z * ‖v z‖) := fun n z hz => by
    have hd := ch.isOpen_region.mem_nhds hz
    rw [show w n = fun y => (χ n y : ℂ) • v y from rfl,
      dsF_smul ch F hz ((hχ n).differentiableOn one_ne_zero |>.differentiableAt hd)
        ((hv.differentiableOn one_ne_zero).differentiableAt hd),
      show ∀ a b : Sym6, (χ n z : ℂ) • a + b - a = ((χ n z : ℂ) - 1) • a + b from
        fun a b => by rw [sub_smul, one_smul]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_toSym6_symD_le fun i => ?_))
    · rw [norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i => |fderiv ℝ (χ n) z (ch.frame z i)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hAv : ∀ n, ∀ z ∈ ch.region, A n z * ‖v z‖ ≤ 3 * D z := fun n z hz => by
    simp only [hA, Fin.sum_univ_three]
    nlinarith [hcomm n z hz 0, hcomm n z hz 1, hcomm n z hz 2]
  have hbound : ∀ n, ∀ z ∈ ch.region, ‖ch.dsF F (w n) z - ch.dsF F v z‖ ≤
      2 * ‖ch.dsF F v z‖ + 9 * |D z| := fun n z hz => by
    have h1 : |χ n z - 1| ≤ 2 := by
      have := hχ1 n z hz; rw [abs_le] at this ⊢; constructor <;> linarith
    nlinarith [hdiff n z hz, hAv n z hz, le_abs_self (D z), norm_nonneg (ch.dsF F v z)]
  have hlim : ∀ z ∈ ch.region,
      Tendsto (fun n => ‖ch.dsF F (w n) z - ch.dsF F v z‖) atTop (𝓝 0) := fun z hz => by
    have h1 : Tendsto (fun n => |χ n z - 1| * ‖ch.dsF F v z‖ + 3 * (A n z * ‖v z‖)) atTop
        (𝓝 (|1 - 1| * ‖ch.dsF F v z‖ + 3 * (∑ _i : Fin 3, |(0 : ℝ)|))) := by
      refine ((((hχlim z hz).sub_const 1).abs).mul_const _).add (tendsto_const_nhds.mul ?_)
      simp only [hA, Finset.sum_mul]
      refine tendsto_finsetSum _ fun i _ => ?_
      have := (hcomm0 z hz i).abs
      simp only [abs_mul, abs_norm] at this
      exact this
    simp only [sub_self, abs_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at h1
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hdiff n z hz) h1
  -- `L²` convergence by dominated convergence
  set H : E3 → ℝ := fun z => 2 * ‖ch.dsF F v z‖ + 9 * |D z| with hH
  have hHL : MemLp H 2 (ch.measureF r) := (hvL.norm.const_mul 2).add (hD.abs.const_mul 9)
  have hHi : Integrable (fun z => H z ^ 2) (ch.measureF r) :=
    (memLp_two_iff_integrable_sq hHL.aestronglyMeasurable).1 hHL
  have hg : ∀ n, MemLp (ch.dsF F (w n) - ch.dsF F v) 2 (ch.measureF r) := fun n =>
    (hmem n).sub hvL
  have hI : Tendsto (fun n => ∫ z, ‖(ch.dsF F (w n) - ch.dsF F v) z‖ ^ (2 : ℝ≥0∞).toReal
      ∂ch.measureF r) atTop (𝓝 (∫ _z, (0 : ℝ) ∂ch.measureF r)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => H z ^ 2)
      (fun n => ((hg n).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable)
      hHi (fun n => ?_) ?_
    · filter_upwards [ae_mem_region ch r] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.sub_apply, ENNReal.toReal_ofNat,
        Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound n z hz) 2
    · filter_upwards [ae_mem_region ch r] with z hz
      have := (hlim z hz).pow 2
      rw [ENNReal.toReal_ofNat]
      simp only [Pi.sub_apply, Real.rpow_two]
      simpa using this
  rw [integral_zero] at hI
  have hE : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - ch.dsF F v) 2 (ch.measureF r)) atTop
      (𝓝 0) := by
    simp_rw [fun n => (hg n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    have hc : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ (2 : ℝ≥0∞).toReal⁻¹)) (𝓝 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 ((2 : ℝ≥0∞).toReal⁻¹)
        (Or.inr (by norm_num))).tendsto)
      rw [Real.zero_rpow (by norm_num)] at this
      exact (by simpa using (ENNReal.continuous_ofReal.tendsto 0).comp this :
        Tendsto (ENNReal.ofReal ∘ fun t : ℝ => t ^ (2 : ℝ≥0∞).toReal⁻¹) (𝓝 0) (𝓝 0))
    exact hc.comp hI
  have hT := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => ch.dsF F (w n)) hmem _ hvL).2 hE
  have hcl : IsClosed (ch.potSpace F r : Set (ch.L2F r)) := by
    rw [ScatChart.potSpace]; exact Submodule.isClosed_topologicalClosure _
  exact hcl.mem_of_tendsto hT (Eventually.of_forall hin)

/-- **Cutoff density.** As `mem_potSpace_of_cutoff`, with each `χₙ v` `C¹` with compact support
in the region (so part (i) supplies `hin`). -/
theorem dsF_mem_potSpace_of_cutoff (F r : ℝ) {v : E3 → Vec3C} (hv : ContDiffOn ℝ 1 v ch.region)
    (hvL : MemLp (ch.dsF F v) 2 (ch.measureF r))
    (χ : ℕ → E3 → ℝ) (hχ : ∀ n, ContDiffOn ℝ 1 (χ n) ch.region)
    (hχc : ∀ n, HasCompactSupport fun y => (χ n y : ℂ) • v y)
    (hχr : ∀ n, tsupport (fun y => (χ n y : ℂ) • v y) ⊆ ch.region)
    (hχ1 : ∀ n, ∀ z ∈ ch.region, |χ n z| ≤ 1)
    (hχlim : ∀ z ∈ ch.region, Tendsto (fun n => χ n z) atTop (𝓝 1))
    {D : E3 → ℝ} (hD : MemLp D 2 (ch.measureF r))
    (hcomm : ∀ n, ∀ z ∈ ch.region, ∀ i, |fderiv ℝ (χ n) z (ch.frame z i)| * ‖v z‖ ≤ D z)
    (hcomm0 : ∀ z ∈ ch.region, ∀ i,
      Tendsto (fun n => fderiv ℝ (χ n) z (ch.frame z i) * ‖v z‖) atTop (𝓝 0)) :
    hvL.toLp (ch.dsF F v) ∈ ch.potSpace F r := by
  have hwd : ∀ n, ContDiff ℝ 1 fun y => (χ n y : ℂ) • v y := fun n =>
    contDiff_of_tsupport ch
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hχ n)).smul hv) (hχr n)
  exact mem_potSpace_of_cutoff ch F r hv hvL χ hχ
    (fun n => memLp_dsF ch F r (hwd n) (hχc n) (hχr n))
    (fun n => dsF_mem_potSpace ch F r (hwd n) (hχc n) (hχr n)) hχ1 hχlim hD hcomm hcomm0

end MathlibExt.Analysis.Scattering.PotentialsCutoff3D
