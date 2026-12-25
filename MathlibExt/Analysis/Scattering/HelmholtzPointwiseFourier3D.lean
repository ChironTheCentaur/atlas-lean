/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D

/-!
# Pointwise Fourier bound from weak boundary data at wavenumber `k` (3D)

Rung R3 of the `k`-explicit Helmholtz/Schrödinger stability line
(plan: `helmholtz-incr-stab-3d/PLAN.md` §2b steps 2-3, §3). This is a formalization of a known
argument (Isakov 2011; Krupchyk–Uhlmann 2019, §4; the sound `L^∞` remainder form of
Isakov–Nagayasu–Uhlmann–Wang 2014, §3); nothing here is new mathematics.

Let `q_j = k² 1_X η_j` (`cgoPotential`), `X ⊆ B(0, R)`, `2R < L`, `‖η_j‖_∞ ≤ M`, and suppose the weak
Cauchy data of `q₁` and `q₂` at wavenumber `k` on the box `Q_L(b)`, `b = cgoFrame ξ`, are `δ`-close
(`HasBoxDataDistLe`, R2; no resonance assumption). For every `s > 0` with `L k² M / 2π < s`:

  `‖𝓕(1_X (q₁ − q₂)/…)(ξ/2π)‖ ≤ δ · S(L, k, ξ, s, M)² + 2 L³ k² M (2ε + ε²)`,

with `ε = L k² M / (2π s − L k² M)` and the explicit `H¹(Q)` size
`S = e^{β L} L^{3/2} ((1 + 3(‖ξ‖/2 + √(s² + k²) + β))(1 + ε) + 3 √(gradMult L k β s) (k² M ε + k² M))`,
`β = cgoBeta ξ s = √(s² + ‖ξ‖²/4)` (`norm_fourier_contrast_le_of_dataDist`). The data term grows like
`e^{2 β L}` times a polynomial in `k, s, ‖ξ‖`; the error term decays like `1/s` (for fixed `k, M`):
this is route A's `|q̂(ξ)| ≤ δ P e^{2aρ} + E/a`, with all constants explicit.

## Main results

* `eLpNorm_cgoWaveR_box_le`, `eLpNorm_cgoWaveRDeriv_box_le`: `L²(Q)` sizes of the torus CGO wave and
  its weak derivatives.
* `boxH1Norm_le_of_eLpNorm_le`: `‖v‖_{H¹} ≤ A + ∑ⱼ Bⱼ` from `L²` bounds of `v` and `∂_{b j} v`.
* `boxH1Norm_cgoBoxH1_le`: explicit `H¹(Q)` size of the CGO wave, any admissible `ζ`.
* `boxH1Norm_cgoBoxH1_cgoVec2_le`, `boxH1Norm_cgoBoxH1_cgoVec1Neg_le`: the size for the two
  Sylvester–Uhlmann directions, as the closed form `cgoFrameH1Bound L k ξ s M`.
* `integral_box_potential_sub_mul_eq_pairing`: the Alessandrini integral of R2 equals the torus CGO
  product pairing of main's `CGOProductsCompleteness3D` with `f = k² (η₁ − η₂)`.
* `norm_fourier_contrast_le_of_dataDist`: **the pointwise Fourier bound** (headline).
* `norm_fourier_contrast_le_of_dataDist_hyps_consistent`: its hypotheses hold together.

Scope: this is a pointwise bound at one frequency; the frequency split and the choice of `s` (R4)
are not done here. Nothing here is about increasing stability.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D

open MeasureTheory FourierTransform Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D
open MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D

/-! ### Section 1: `L²(Q)` sizes of the CGO wave and its weak derivatives -/

section Size

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}

/-- The box has volume `L³`. -/
theorem boxMeasure_univ (hL : 0 < L) : boxMeasure b L univ = ENNReal.ofReal (L ^ 3) := by
  have h : Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L)) univ =
      (ENNReal.ofReal (L ^ 3) • torusMeasure3) univ := by rw [map_boxToTorus_eq hL]
  rw [Measure.map_apply (measurable_boxToTorus b L) MeasurableSet.univ, preimage_univ] at h
  rw [h, smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- `‖1‖_{L²(Q)} = L^{3/2}`. -/
theorem eLpNorm_one_box_le (hL : 0 < L) :
    eLpNorm (fun _ : R3 => (1 : ℂ)) 2 (boxMeasure b L) ≤ ENNReal.ofReal (Real.sqrt (L ^ 3)) := by
  rw [eLpNorm_const' _ (by norm_num) (by norm_num), boxMeasure_univ hL, eNorm_one, one_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
  norm_num

/-- `‖r ∘ Q_L⁻¹‖_{L²(Q)} = L^{3/2} ‖r‖_{L²(𝕋³)}` (as an upper bound). -/
theorem eLpNorm_comp_box_le (hL : 0 < L) (r : L2Torus3) :
    eLpNorm (fun x => r (boxToTorus b L x)) 2 (boxMeasure b L) ≤
      ENNReal.ofReal (Real.sqrt (L ^ 3) * ‖r‖) := by
  have hg : AEStronglyMeasurable (r : UnitAddTorus (Fin 3) → ℂ)
      (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) := by
    rw [map_boxToTorus_eq hL]; exact (Lp.aestronglyMeasurable r).smul_measure _
  refine le_of_eq ?_
  calc eLpNorm (fun x => r (boxToTorus b L x)) 2 (boxMeasure b L)
      = eLpNorm (r ∘ boxToTorus b L) 2 ((volume : Measure R3).restrict (boxSet b L)) := rfl
    _ = eLpNorm r 2
          (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) :=
        (eLpNorm_map_measure hg (measurable_boxToTorus b L).aemeasurable).symm
    _ = ENNReal.ofReal (L ^ 3) ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm r 2 torusMeasure3 := by
        rw [map_boxToTorus_eq hL, eLpNorm_smul_measure_of_ne_top (by norm_num) _ _
          (Lp.aestronglyMeasurable r)]
    _ = ENNReal.ofReal (Real.sqrt (L ^ 3) * ‖r‖) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top r), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), smul_eq_mul]
        norm_num

theorem ae_norm_cgoPlaneWave_le_box (hL : 0 < L) (ζ : ComplexVec3) :
    ∀ᵐ y ∂(boxMeasure b L), ‖cgoPlaneWave ζ y‖ ≤ Real.exp (‖ζ.im‖ * L) := by
  have hsub := boxSet_subset_closedBall (b := b) hL
  filter_upwards [ae_restrict_mem (measurableSet_boxSet b L)] with y hy
  exact norm_cgoPlaneWave_le_of_mem hsub ζ hy

/-- **`L²(Q)` size of the CGO wave:** `‖w‖_{L²(Q)} ≤ e^{‖Im ζ‖ L} L^{3/2} (1 + ‖r‖)`. -/
theorem eLpNorm_cgoWaveR_box_le (ζ : ComplexVec3) (hL : 0 < L) (r : L2Torus3) :
    eLpNorm (cgoWaveR ζ b L r) 2 (boxMeasure b L) ≤
      ENNReal.ofReal (Real.exp (‖ζ.im‖ * L) * (Real.sqrt (L ^ 3) * (1 + ‖r‖))) := by
  have hEb := ae_norm_cgoPlaneWave_le_box (b := b) hL ζ
  set g : R3 → ℂ := fun x => halfPhase b L x * r (boxToTorus b L x) with hgdef
  have hgm : AEStronglyMeasurable g (boxMeasure b L) :=
    (measurable_halfPhase b L).aestronglyMeasurable.mul
      (memLp_comp_boxToTorus hL (Lp.memLp r)).aestronglyMeasurable
  have hg : eLpNorm g 2 (boxMeasure b L) =
      eLpNorm (fun x => r (boxToTorus b L x)) 2 (boxMeasure b L) :=
    eLpNorm_congr_norm_ae hgm (memLp_comp_boxToTorus hL (Lp.memLp r)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp only [hgdef, norm_mul, norm_halfPhase, one_mul])
  have hpt : ∀ᵐ x ∂(boxMeasure b L), ‖cgoWaveR ζ b L r x‖ ≤
      Real.exp (‖ζ.im‖ * L) * ‖(((fun _ => (1 : ℂ)) + g : R3 → ℂ) x)‖ := by
    filter_upwards [hEb] with x hx
    rw [cgoWaveR, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  calc eLpNorm (cgoWaveR ζ b L r) 2 (boxMeasure b L)
      ≤ ENNReal.ofReal (Real.exp (‖ζ.im‖ * L)) *
          eLpNorm ((fun _ => (1 : ℂ)) + g) 2 (boxMeasure b L) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (memLp_cgoWaveR_box ζ hL r).aestronglyMeasurable hpt 2
    _ ≤ ENNReal.ofReal (Real.exp (‖ζ.im‖ * L)) *
          (ENNReal.ofReal (Real.sqrt (L ^ 3)) + ENNReal.ofReal (Real.sqrt (L ^ 3) * ‖r‖)) := by
        gcongr
        refine (eLpNorm_add_le (by norm_num)).trans ?_
        rw [hg]
        exact add_le_add (eLpNorm_one_box_le hL) (eLpNorm_comp_box_le hL r)
    _ = ENNReal.ofReal (Real.exp (‖ζ.im‖ * L) * (Real.sqrt (L ^ 3) * (1 + ‖r‖))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        ring

/-- **`L²(Q)` size of the weak derivative of the CGO wave:**
`‖∂_{b j} w‖ ≤ |ζ · b j| e^{‖Im ζ‖ L} L^{3/2} (1 + ‖r‖) + e^{‖Im ζ‖ L} L^{3/2} ‖D‖`. -/
theorem eLpNorm_cgoWaveRDeriv_box_le (ζ : ComplexVec3) (hL : 0 < L) (r D : L2Torus3)
    (j : Fin 3) :
    eLpNorm (cgoWaveRDeriv ζ b L r D j) 2 (boxMeasure b L) ≤
      ENNReal.ofReal (‖evalR ζ (b j)‖ *
          (Real.exp (‖ζ.im‖ * L) * (Real.sqrt (L ^ 3) * (1 + ‖r‖))) +
        Real.exp (‖ζ.im‖ * L) * (Real.sqrt (L ^ 3) * ‖D‖)) := by
  have hEb := ae_norm_cgoPlaneWave_le_box (b := b) hL ζ
  have hwm : AEStronglyMeasurable (cgoWaveR ζ b L r) (boxMeasure b L) :=
    (memLp_cgoWaveR_box ζ hL r).aestronglyMeasurable
  set h2 : R3 → ℂ := fun x => cgoPlaneWave ζ x * (halfPhase b L x * D (boxToTorus b L x))
    with hh2
  have h2m : AEStronglyMeasurable h2 (boxMeasure b L) :=
    (continuous_cgoPlaneWave ζ).aestronglyMeasurable.mul
      ((measurable_halfPhase b L).aestronglyMeasurable.mul
        (memLp_comp_boxToTorus hL (Lp.memLp D)).aestronglyMeasurable)
  have hsplit : cgoWaveRDeriv ζ b L r D j =
      (fun x => Complex.I * evalR ζ (b j) * cgoWaveR ζ b L r x) + h2 := rfl
  have h1 : eLpNorm (fun x => Complex.I * evalR ζ (b j) * cgoWaveR ζ b L r x) 2
      (boxMeasure b L) ≤ ENNReal.ofReal ‖evalR ζ (b j)‖ *
        eLpNorm (cgoWaveR ζ b L r) 2 (boxMeasure b L) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hwm.const_mul _) (Eventually.of_forall fun x => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]) 2
  have h2b : eLpNorm h2 2 (boxMeasure b L) ≤ ENNReal.ofReal (Real.exp (‖ζ.im‖ * L)) *
      eLpNorm (fun x => D (boxToTorus b L x)) 2 (boxMeasure b L) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul h2m ?_ 2
    filter_upwards [hEb] with x hx
    simp only [hh2, norm_mul, norm_halfPhase, one_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  calc _ ≤ ENNReal.ofReal ‖evalR ζ (b j)‖ *
          ENNReal.ofReal (Real.exp (‖ζ.im‖ * L) * (Real.sqrt (L ^ 3) * (1 + ‖r‖))) +
        ENNReal.ofReal (Real.exp (‖ζ.im‖ * L)) * ENNReal.ofReal (Real.sqrt (L ^ 3) * ‖D‖) :=
        add_le_add (h1.trans (by gcongr; exact eLpNorm_cgoWaveR_box_le ζ hL r))
          (h2b.trans (by gcongr; exact eLpNorm_comp_box_le hL D))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **`H¹(Q)` norm from `L²` bounds:** `‖v‖_{H¹} ≤ A + ∑ⱼ Bⱼ`. -/
theorem boxH1Norm_le_of_eLpNorm_le {v : BoxH1 b L} {A : ℝ} {B : Fin 3 → ℝ} (hA0 : 0 ≤ A)
    (hB0 : ∀ j, 0 ≤ B j) (hA : eLpNorm v.u 2 (boxMeasure b L) ≤ ENNReal.ofReal A)
    (hB : ∀ j, eLpNorm (v.D j) 2 (boxMeasure b L) ≤ ENNReal.ofReal (B j)) :
    boxH1Norm v ≤ A + ∑ j, B j := by
  have ha := ENNReal.toReal_le_of_le_ofReal hA0 hA
  have hb := fun j => ENNReal.toReal_le_of_le_ofReal (hB0 j) (hB j)
  unfold boxH1Norm
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  set a := (eLpNorm v.u 2 (boxMeasure b L)).toReal
  set a0 := (eLpNorm (v.D 0) 2 (boxMeasure b L)).toReal
  set a1 := (eLpNorm (v.D 1) 2 (boxMeasure b L)).toReal
  set a2 := (eLpNorm (v.D 2) 2 (boxMeasure b L)).toReal
  have h0 : 0 ≤ a := ENNReal.toReal_nonneg
  have h00 : 0 ≤ a0 := ENNReal.toReal_nonneg
  have h01 : 0 ≤ a1 := ENNReal.toReal_nonneg
  have h02 : 0 ≤ a2 := ENNReal.toReal_nonneg
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hB0' := hB0 0
  have hB1' := hB0 1
  have hB2' := hB0 2
  have hsq : a ^ 2 + (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) ≤ (A + (B 0 + B 1 + B 2)) ^ 2 := by
    nlinarith [mul_le_mul ha ha h0 hA0, mul_le_mul hb0 hb0 h00 hB0',
      mul_le_mul hb1 hb1 h01 hB1', mul_le_mul hb2 hb2 h02 hB2',
      mul_nonneg hA0 hB0', mul_nonneg hA0 hB1', mul_nonneg hA0 hB2',
      mul_nonneg hB0' hB1', mul_nonneg hB0' hB2', mul_nonneg hB1' hB2']
  calc Real.sqrt (a ^ 2 + (a0 ^ 2 + a1 ^ 2 + a2 ^ 2))
      ≤ Real.sqrt ((A + (B 0 + B 1 + B 2)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = A + (B 0 + B 1 + B 2) := Real.sqrt_sq (by positivity)

theorem norm_evalR_le (ζ : ComplexVec3) (v : R3) (hv : ‖v‖ = 1) :
    ‖evalR ζ v‖ ≤ ‖ζ.re‖ + ‖ζ.im‖ := by
  unfold evalR
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm ζ.re v
  have h2 := abs_real_inner_le_norm ζ.im v
  rw [hv, mul_one] at h1 h2
  linarith

end Size

/-! ### Section 2: explicit `H¹(Q)` size of the CGO wave -/

section CGOSize

variable {X : Set R3} {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}

/-- The remainder size `ε = L k² M / (2π c − L k² M)` of `norm_cgoRemainderG_le`, at contrast
level `M`. -/
def remEps (L k M c : ℝ) : ℝ := L * k ^ 2 * M / (2 * Real.pi * c - L * k ^ 2 * M)

theorem remEps_nonneg {L k M c : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hc : L * k ^ 2 * M / (2 * Real.pi) < c) : 0 ≤ remEps L k M c := by
  have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hc
  unfold remEps
  exact div_nonneg (by positivity) (by nlinarith)

/-- `ε` is monotone in the contrast level. -/
theorem remEps_mono {L k t M c : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) (htM : t ≤ M)
    (hc : L * k ^ 2 * M / (2 * Real.pi) < c) : remEps L k t c ≤ remEps L k M c := by
  have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hc
  have hk : 0 ≤ L * k ^ 2 := by positivity
  have hd : 0 < 2 * Real.pi * c - L * k ^ 2 * M := by nlinarith
  have hdt : 2 * Real.pi * c - L * k ^ 2 * M ≤ 2 * Real.pi * c - L * k ^ 2 * t := by
    nlinarith [mul_le_mul_of_nonneg_left htM hk]
  unfold remEps
  exact div_le_div₀ (by nlinarith [mul_le_mul_of_nonneg_left htM hk])
    (mul_le_mul_of_nonneg_left htM hk) hd hdt

/-- **Explicit `H¹(Q)` size bound** of a torus CGO wave with `‖Re ζ‖ ≤ ρ`, `Im ζ = β b₂`,
contrast `‖η‖ ≤ M`, admissibility level `c > L k² M / 2π`:
`e^{|β| L} L^{3/2} ((1 + 3(ρ + |β|))(1 + ε) + 3 √(gradMult L k β c) (k² M ε + k² M))`. -/
def cgoH1Bound (L k ρ β c M : ℝ) : ℝ :=
  Real.exp (|β| * L) * Real.sqrt (L ^ 3) *
    ((1 + 3 * (ρ + |β|)) * (1 + remEps L k M c) +
      3 * (Real.sqrt (gradMult L k β c) * (k ^ 2 * M * remEps L k M c + k ^ 2 * M)))

/-- **The `H¹(Q)` size of the torus CGO wave** (`cgoBoxH1`), explicit in `k`, `β`, `c`, `L`, `M`. -/
theorem boxH1Norm_cgoBoxH1_le {ζ : ComplexVec3} {k β c ρ M : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (him : ζ.im = β • b 2) (h : FaddeevAdmissible ζ b c) (hL : 0 < L) (hX : MeasurableSet X)
    (η : LInfR3 X) (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) (hρ : ‖ζ.re‖ ≤ ρ)
    (hM : ‖η‖ ≤ M) (hcM : L * k ^ 2 * M / (2 * Real.pi) < c) :
    boxH1Norm (cgoBoxH1 hζ him h hL hX η hc_big) ≤ cgoH1Bound L k ρ β c M := by
  set r := cgoRemainderG ζ b k hX η h hL with hr
  set ε := remEps L k M c
  set E := Real.exp (|β| * L)
  set V := Real.sqrt (L ^ 3)
  set G := Real.sqrt (gradMult L k β c) * (k ^ 2 * M * ε + k ^ 2 * M)
  have hη0 := norm_nonneg η
  have hM0 : 0 ≤ M := hη0.trans hM
  have hε0 : 0 ≤ ε := remEps_nonneg hL.le hM0 hcM
  have hrε : ‖r‖ ≤ ε :=
    (norm_cgoRemainderG_le ζ b k hX η h hL hc_big).trans (remEps_mono hL.le hη0 hM hcM)
  have hnim : ‖ζ.im‖ = |β| := by
    rw [him, norm_smul, Real.norm_eq_abs, (b.orthonormal.1 2), mul_one]
  have hD : ∀ j, ‖cgoGradField hζ him h hL hX η j‖ ≤ G := by
    intro j
    refine (norm_cgoGradField_le hζ him h hL hX η j).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.sqrt_nonneg _)
    · rw [← hr]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hM (sq_nonneg k)) hrε (norm_nonneg _)
        (by positivity)
    · exact (norm_torusSource_le k hX η b hL).trans (mul_le_mul_of_nonneg_left hM (sq_nonneg k))
  have hev : ∀ j, ‖evalR ζ (b j)‖ ≤ ρ + |β| := fun j =>
    (norm_evalR_le ζ (b j) (b.orthonormal.1 j)).trans (by rw [hnim]; linarith)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  have hG0 : 0 ≤ G := by positivity
  have hu : eLpNorm (cgoBoxH1 hζ him h hL hX η hc_big).u 2 (boxMeasure b L) ≤
      ENNReal.ofReal (E * (V * (1 + ε))) := by
    refine (eLpNorm_cgoWaveR_box_le ζ hL r).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hnim]
    gcongr
  have hDj : ∀ j, eLpNorm ((cgoBoxH1 hζ him h hL hX η hc_big).D j) 2 (boxMeasure b L) ≤
      ENNReal.ofReal ((ρ + |β|) * (E * (V * (1 + ε))) + E * (V * G)) := by
    intro j
    refine (eLpNorm_cgoWaveRDeriv_box_le ζ hL r _ j).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hnim]
    have := hD j
    have := hev j
    gcongr
  refine (boxH1Norm_le_of_eLpNorm_le (by positivity) (fun _ => by positivity) hu hDj).trans
    (le_of_eq ?_)
  rw [Fin.sum_const, nsmul_eq_mul]
  unfold cgoH1Bound
  push_cast
  ring

/-- Real-part bound for the Sylvester–Uhlmann direction `ζ₂`: `‖Re ζ₂‖ ≤ ‖ξ‖/2 + √(s² + k²)`. -/
theorem norm_cgoVec2_re_le (ξ : R3) (k s : ℝ) :
    ‖(cgoVec2 ξ k s).re‖ ≤ ‖ξ‖ / 2 + cgoAlpha k s := by
  change ‖(-(1 / 2 : ℝ)) • ξ + cgoAlpha k s • cgoFrame ξ 1‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, (cgoFrame ξ).orthonormal.1 1,
    mul_one, abs_of_nonneg (show 0 ≤ cgoAlpha k s from Real.sqrt_nonneg _)]
  norm_num
  linarith

/-- Real-part bound for `-ζ₁`: `‖Re(-ζ₁)‖ ≤ ‖ξ‖/2 + √(s² + k²)`. -/
theorem norm_cgoVec1Neg_re_le (ξ : R3) (k s : ℝ) :
    ‖(cgoVec1Neg ξ k s).re‖ ≤ ‖ξ‖ / 2 + cgoAlpha k s := by
  change ‖-((1 / 2 : ℝ) • ξ + cgoAlpha k s • cgoFrame ξ 1)‖ ≤ _
  rw [norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, (cgoFrame ξ).orthonormal.1 1,
    mul_one, abs_of_nonneg (show 0 ≤ cgoAlpha k s from Real.sqrt_nonneg _)]
  norm_num
  linarith

theorem cgoVec2_im (ξ : R3) (k s : ℝ) : (cgoVec2 ξ k s).im = cgoBeta ξ s • cgoFrame ξ 2 := rfl

theorem cgoVec1Neg_im (ξ : R3) (k s : ℝ) :
    (cgoVec1Neg ξ k s).im = (-cgoBeta ξ s) • cgoFrame ξ 2 := by
  change -(cgoBeta ξ s • cgoFrame ξ 2) = _
  rw [neg_smul]

/-- The closed-form `H¹(Q)` size used for both Sylvester–Uhlmann CGO waves at frequency `ξ`,
parameter `s`, contrast level `M`:
`cgoH1Bound L k (‖ξ‖/2 + √(s² + k²)) (cgoBeta ξ s) s M`. -/
def cgoFrameH1Bound (L k : ℝ) (ξ : R3) (s M : ℝ) : ℝ :=
  cgoH1Bound L k (‖ξ‖ / 2 + cgoAlpha k s) (cgoBeta ξ s) s M

theorem cgoH1Bound_neg (L k ρ β c M : ℝ) : cgoH1Bound L k ρ (-β) c M = cgoH1Bound L k ρ β c M := by
  unfold cgoH1Bound gradMult
  rw [abs_neg, neg_sq]

theorem cgoH1Bound_nonneg {L k ρ β c M : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hcM : L * k ^ 2 * M / (2 * Real.pi) < c) : 0 ≤ cgoH1Bound L k ρ β c M := by
  have := remEps_nonneg hL hM hcM
  unfold cgoH1Bound
  positivity

theorem boxH1Norm_cgoBoxH1_cgoVec2_le (ξ : R3) (k : ℝ) {s M : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hX : MeasurableSet X) (η : LInfR3 X) (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s)
    (hM : ‖η‖ ≤ M) (hsM : L * k ^ 2 * M / (2 * Real.pi) < s) :
    boxH1Norm (cgoBoxH1 (cdot_cgoVec2_self ξ k s) (cgoVec2_im ξ k s) (admissible_cgoVec2 ξ k hs)
      hL hX η hc) ≤ cgoFrameH1Bound L k ξ s M :=
  boxH1Norm_cgoBoxH1_le _ _ _ hL hX η hc (norm_cgoVec2_re_le ξ k s) hM hsM

theorem boxH1Norm_cgoBoxH1_cgoVec1Neg_le (ξ : R3) (k : ℝ) {s M : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hX : MeasurableSet X) (η : LInfR3 X) (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s)
    (hM : ‖η‖ ≤ M) (hsM : L * k ^ 2 * M / (2 * Real.pi) < s) :
    boxH1Norm (cgoBoxH1 (cdot_cgoVec1Neg_self ξ k s) (cgoVec1Neg_im ξ k s)
      (admissible_cgoVec1Neg ξ k hs) hL hX η hc) ≤ cgoFrameH1Bound L k ξ s M := by
  have h := boxH1Norm_cgoBoxH1_le (cdot_cgoVec1Neg_self ξ k s) (cgoVec1Neg_im ξ k s)
    (admissible_cgoVec1Neg ξ k hs) hL hX η hc (norm_cgoVec1Neg_re_le ξ k s) hM hsM
  rwa [cgoH1Bound_neg] at h

end CGOSize

/-! ### Section 3: the Alessandrini integral is the CGO product pairing -/

section Pairing

variable {X : Set R3}

/-- Copy of `NoisyPlaneWaveStability3D.cgoProductPairing_eq_integral` (that file is not in this
module's import closure): the torus pairing is the product integral on `X`. -/
theorem cgoProductPairing_eq_integral' (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ f : LInfR3 X) (ξ : R3) {s L : ℝ}
    (hs : 0 < s) (hRL : 2 * R < L) :
    cgoProductPairing hX hR k η₁ η₂ f ξ s hRL =
      ∫ y in X, f y *
        cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L (cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ)
          k hX η₂ (admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L)) y *
        cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ)
          k hX η₁ (admissible_cgoVec2 ξ k hs) (by linarith : 0 < L)) y := by
  have hL : 0 < L := by linarith
  have hXbox : X ⊆ boxSet (cgoFrame ξ) L := hXsub.trans (closedBall_subset_boxSet hRL _)
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  set r₁ := cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs) hL
    with hr₁
  set r₂ := cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ) k hX η₂
    (admissible_cgoVec1Neg ξ k hs) hL with hr₂
  set w₁ := cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ with hw₁
  set w₂ := cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ with hw₂
  have hw₁L2 : MemLp w₁ 2 ((volume : Measure R3).restrict X) :=
    memLp_cgoWaveR hX hXsub _ hL hRL r₁
  have hw₂L2 : MemLp w₂ 2 ((volume : Measure R3).restrict X) :=
    memLp_cgoWaveR hX hXsub _ hL hRL r₂
  simp only [cgoProductPairing, hs, ↓reduceDIte]
  rw [← hr₁, ← hr₂]
  have hpt : ∀ τ, torusContrastFun 1 f (cgoFrame ξ) L τ *
      cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ τ *
        cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ τ =
      X.indicator (fun y => f y * w₂ y * w₁ y) (torusToBox (cgoFrame ξ) L τ) := by
    intro τ
    rw [← cgoWaveR_torusToBox _ hL, ← cgoWaveR_torusToBox _ hL]
    by_cases hx : torusToBox (cgoFrame ξ) L τ ∈ X
    · simp only [torusContrastFun, Set.indicator_of_mem hx, hw₁, hw₂]
      push_cast; ring
    · simp only [torusContrastFun, Set.indicator_of_notMem hx]
      ring
  simp_rw [hpt]
  rw [integral_torusToBox (cgoFrame ξ) hL (f := X.indicator (fun y => f y * w₂ y * w₁ y))
      (aestronglyMeasurable_indicator_box hX hXbox
      (((Lp.aestronglyMeasurable f).mul hw₂L2.aestronglyMeasurable).mul
        hw₁L2.aestronglyMeasurable)),
    setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hL 3).ne', Complex.ofReal_one,
    one_mul]

/-- **The Alessandrini integral of R2 is the CGO product pairing** of main with
`f = k² (η₁ − η₂)`: `∫_Q (q₁ − q₂) w₁ w₂ = P(k²(η₁ − η₂); ξ, s)`, `w₁` the `ζ₂`-wave of `η₁`,
`w₂` the `-ζ₁`-wave of `η₂`. -/
theorem integral_box_potential_sub_mul_eq_pairing (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) (ξ : R3) {s L : ℝ}
    (hs : 0 < s) (hRL : 2 * R < L) :
    ∫ x in boxSet (cgoFrame ξ) L, (cgoPotential k X η₁ x - cgoPotential k X η₂ x) *
        cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ)
          k hX η₁ (admissible_cgoVec2 ξ k hs) (by linarith : 0 < L)) x *
        cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L (cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ)
          k hX η₂ (admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L)) x =
      cgoProductPairing hX hR k η₁ η₂ (((k : ℂ) ^ 2) • (η₁ - η₂)) ξ s hRL := by
  have hXbox : X ⊆ boxSet (cgoFrame ξ) L := hXsub.trans (closedBall_subset_boxSet hRL _)
  rw [cgoProductPairing_eq_integral' hX hR hXsub k η₁ η₂ _ ξ hs hRL]
  set w₁ := cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ)
          k hX η₁ (admissible_cgoVec2 ξ k hs) (by linarith : 0 < L))
  set w₂ := cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L (cgoRemainderG (cgoVec1Neg ξ k s)
    (cgoFrame ξ) k hX η₂ (admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L))
  have hpt : ∀ x, (cgoPotential k X η₁ x - cgoPotential k X η₂ x) * w₁ x * w₂ x =
      X.indicator (fun y => (k : ℂ) ^ 2 * ((η₁ : R3 → ℂ) y - (η₂ : R3 → ℂ) y) * w₂ y * w₁ y) x := by
    intro x
    by_cases hx : x ∈ X
    · simp only [cgoPotential, Set.indicator_of_mem hx]; ring
    · simp only [cgoPotential, Set.indicator_of_notMem hx]; ring
  simp_rw [hpt]
  rw [setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul ((k : ℂ) ^ 2) (η₁ - η₂), Lp.coeFn_sub η₁ η₂] with y h1 h2
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, smul_eq_mul]

end Pairing

/-! ### Section 4: the pointwise Fourier bound (headline) -/

section Headline

variable {X : Set R3}

/-- **Pointwise Fourier bound from weak boundary data at wavenumber `k`.** Let `X ⊆ B(0,R)`,
`2R < L`, `q_j = k² 1_X η_j` with `‖η_j‖_∞ ≤ M`, and let the weak Cauchy data of `q₁`, `q₂` at
wavenumber `k` on `Q_L(cgoFrame ξ)` be `δ`-close (`HasBoxDataDistLe`, no resonance assumption).
Then for every `s > 0` with `L k² M / 2π < s`,
`‖𝓕(1_X k²(η₁ − η₂))(ξ/2π)‖ ≤ δ S² + 2 L³ k² M (2ε + ε²)`,
`S = cgoFrameH1Bound L k ξ s M`, `ε = remEps L k M s = L k² M / (2π s − L k² M)`. -/
theorem norm_fourier_contrast_le_of_dataDist (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X) (ξ : R3)
    {s L M δ : ℝ} (hs : 0 < s) (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hsM : L * k ^ 2 * M / (2 * Real.pi) < s) (hδ : 0 ≤ δ)
    (hdata : HasBoxDataDistLe (cgoFrame ξ) L k (cgoPotential k X η₁) (cgoPotential k X η₂) δ) :
    ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      δ * cgoFrameH1Bound L k ξ s M ^ 2 +
        L ^ 3 * (2 * k ^ 2 * M) * (2 * remEps L k M s + remEps L k M s ^ 2) := by
  have hL : 0 < L := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM₁
  have hkM : ∀ t : ℝ, 0 ≤ t → t ≤ M → L * k ^ 2 * t / (2 * Real.pi) < s := fun t ht htM =>
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left htM (by positivity)) (by positivity)) hsM
  have hc₁ := hkM _ (norm_nonneg _) hM₁
  have hc₂ := hkM _ (norm_nonneg _) hM₂
  set f : LInfR3 X := ((k : ℂ) ^ 2) • (η₁ - η₂)
  set S := cgoFrameH1Bound L k ξ s M
  set ε := remEps L k M s
  have hε0 : 0 ≤ ε := remEps_nonneg hL.le hM0 hsM
  have hα : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := cgoH1Bound_nonneg hL.le (by positivity) hM0 hsM
  -- data part: Alessandrini with error (R2) for the Sylvester–Uhlmann pair
  have hA := cgo_alessandrini_box_of_dataDist (cdot_cgoVec2_self ξ k s)
    (cdot_cgoVec1Neg_self ξ k s) (cgoVec2_im ξ k s) (cgoVec1Neg_im ξ k s)
    (admissible_cgoVec2 ξ k hs) (admissible_cgoVec1Neg ξ k hs) hL hX hXsub hRL η₁ η₂ hc₁ hc₂
    hdata
  rw [integral_box_potential_sub_mul_eq_pairing hX hR hXsub k η₁ η₂ ξ hs hRL] at hA
  have hN₁ := boxH1Norm_cgoBoxH1_cgoVec2_le ξ k hs hL hX η₁ hc₁ hM₁ hsM
  have hN₂ := boxH1Norm_cgoBoxH1_cgoVec1Neg_le ξ k hs hL hX η₂ hc₂ hM₂ hsM
  have hP : ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL‖ ≤ δ * S ^ 2 := by
    refine hA.trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hN₁ hδ) hN₂ (by unfold boxH1Norm; positivity)
      (by positivity)
  -- remainder part: main's product asymptotics
  have hE := norm_cgoProductPairing_sub_fourier_le hX hR hXsub k η₁ η₂ f ξ hs hRL hc₁ hc₂
  have hε₁ : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) ≤ ε :=
    remEps_mono hL.le (norm_nonneg _) hM₁ hsM
  have hε₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) ≤ ε :=
    remEps_mono hL.le (norm_nonneg _) hM₂ hsM
  have hε₁0 : 0 ≤ L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) :=
    remEps_nonneg hL.le (norm_nonneg _) hc₁
  have hε₂0 : 0 ≤ L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) :=
    remEps_nonneg hL.le (norm_nonneg _) hc₂
  have hf : ‖f‖ ≤ 2 * k ^ 2 * M := by
    simp only [f]
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have := (norm_sub_le η₁ η₂).trans (add_le_add hM₁ hM₂)
    nlinarith [sq_nonneg k]
  have hE' : ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL -
      𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ 3 * (2 * k ^ 2 * M) * (2 * ε + ε ^ 2) := by
    refine hE.trans ?_
    have hsum := add_le_add (add_le_add hε₁ hε₂) (mul_le_mul hε₁ hε₂ hε₂0 hε0)
    calc _ ≤ L ^ 3 * (2 * k ^ 2 * M) * (ε + ε + ε * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hsum (by positivity)
            (by positivity)
      _ = _ := by ring
  calc ‖𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖
      ≤ ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL‖ +
          ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL -
            𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖ := by
        have := norm_sub_le (cgoProductPairing hX hR k η₁ η₂ f ξ s hRL)
          (cgoProductPairing hX hR k η₁ η₂ f ξ s hRL - 𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ))
        rwa [sub_sub_cancel] at this
    _ ≤ _ := add_le_add hP hE'

/-- **The hypotheses of the headline hold together**, for every `k`, `ξ`, `η` (take `η₁ = η₂`,
`δ = 0`, `M = ‖η‖`, `s` above the smallness level). Its conclusion then reads `0 ≤ 0 + …`. -/
theorem norm_fourier_contrast_le_of_dataDist_hyps_consistent (ξ : R3) (k : ℝ) {L : ℝ}
    (η : LInfR3 X) :
    ∃ s M δ : ℝ, 0 < s ∧ ‖η‖ ≤ M ∧ L * k ^ 2 * M / (2 * Real.pi) < s ∧ 0 ≤ δ ∧
      HasBoxDataDistLe (cgoFrame ξ) L k (cgoPotential k X η) (cgoPotential k X η) δ := by
  have h0 : 0 ≤ |L| * k ^ 2 * ‖η‖ / (2 * Real.pi) := by positivity
  refine ⟨|L| * k ^ 2 * ‖η‖ / (2 * Real.pi) + 1, ‖η‖, 0, by linarith, le_rfl, ?_, le_rfl,
    hasBoxDataDistLe_self k _⟩
  have : L * k ^ 2 * ‖η‖ / (2 * Real.pi) ≤ |L| * k ^ 2 * ‖η‖ / (2 * Real.pi) := by
    gcongr
    exact le_abs_self L
  linarith

end Headline

end MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D
