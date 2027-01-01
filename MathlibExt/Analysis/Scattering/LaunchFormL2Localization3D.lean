/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D

/-!
# The launch form on `L²` and its localization to boxes (BR-11g-2)

`FrozenLaunchCoercivityH1Dual3D` (BR-11g) proves, for Schwartz `f, φ`,
`c |∫ φ̄ f|² ≤ (‖φ‖²_{L²} + ‖Dφ‖²_{L²}) Re ⟨f, N f⟩` for the frozen launch operator `N`. The
functions of `LensCapCoercivity` are bounded and measurable, not Schwartz, and a proof on a cap has
to cut them into boxes. This file does both steps for the frozen operator.

## Main results

* `lineForm`: the form `⟨a, N b⟩ = ∫ ā(z) ∫ w(p) b(z + c(p)) dμ(p) dz` of an operator made of
  translates, for any parameter measure `μ`, weight `w` and displacement `c`.
* `enorm_lineForm_le`, `norm_lineForm_le`: `|⟨a, N b⟩| ≤ (∫ |w|) ‖a‖₂ ‖b‖₂` (Tonelli and
  Cauchy-Schwarz against a translate). So the form is defined and continuous on `L²`.
* `le_of_forall_schwartz`: an inequality `K |⟨φ, f⟩|² ≤ H Re ⟨f, N f⟩` for all Schwartz `f`
  holds for all `f ∈ L²` (smooth compactly supported approximants).
* `exists_launch_cutoff_coercive_L2`: BR-11g's coercivity for every `u ∈ L²`, in particular for
  the bounded measurable compactly supported functions of `LensCapCoercivity`.
* `lineForm_eq_sum_add_boxComm`: for a partition `Σ_j χ_j² = 1`, the exact identity
  `⟨u, N u⟩ = Σ_j ⟨χ_j u, N (χ_j u)⟩ + Comm`, from
  `χ(z) χ(y) = (χ(z)² + χ(y)² − (χ(z) − χ(y))²) / 2`.
* `norm_boxComm_le`: if `Σ_j (χ_j x − χ_j y)² ≤ L² ‖x − y‖²`, then
  `|Comm| ≤ (L² / 2) (∫ ‖c‖² |w|) ‖u‖₂²`. For boxes of size `M`, `L ~ 1 / M`, so `O(1 / M²)`.
* `integrable_moment_launch`, `launch_box_localization`: the second moment of the launch weight is
  finite, and the localization for `launchOp`.

## What is not proved

* The commutator bound is in `L²`. The coercivity controls only the weaker norm `H^{-1/2}`, so an
  `L²` error cannot be absorbed at high frequency. The absorbable bound, in `H^{-1/2}`, needs an
  estimate for an operator whose coefficients depend on `z`. It is NOT proved here. Such a bound
  is expected because the commutator weight is about `(1/2) Σ_j (∇χ_j · c)² w`, which is quadratic
  in the displacement `c`, so the commutator should smooth two orders more than `N`.
* The partition is a hypothesis: no partition with `‖∇χ_j‖ ≤ C / M` is built here.
* The bridge from `capForm` of `LensCapCarlemanInjectivity3D` to `launchOp` on a flat cap is not
  done here, so `LensCapCoercivity` is NOT proved in this file (for the Euclidean metric it is
  proved later, in `FlatCapCoercivity3D`, `lensCapCoercivity_euclid`).

## References

No mathematical novelty is claimed: density in `L²`, Schur-type bounds, and the standard partition
identity (e.g. the IMS localization formula; H. L. Cycon, R. G. Froese, W. Kirsch, B. Simon,
*Schrödinger Operators*, Springer 1987, Theorem 3.2).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D

/-! ## A form made of translates, on `L²` -/

section Generic


variable {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]

/-- Cauchy-Schwarz against a translate. -/
theorem lintegral_enorm_mul_translate_le {a b : E3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (hb : AEStronglyMeasurable b volume) (v : E3) :
    ∫⁻ z, ‖a z‖ₑ * ‖b (z + v)‖ₑ ≤ eLpNorm a 2 volume * eLpNorm b 2 volume := by
  have hbv : AEStronglyMeasurable (fun z => b (z + v)) volume :=
    hb.comp_measurePreserving (measurePreserving_add_right volume v)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    ha.eNorm hbv.eNorm
  have e1 : eLpNorm a 2 volume = (∫⁻ z, ‖a z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ha]; simp
  have e2 : eLpNorm b 2 volume = (∫⁻ z, ‖b (z + v)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hb]
    simp only [ENNReal.toReal_ofNat]
    rw [← lintegral_add_right_eq_self (fun z => ‖b z‖ₑ ^ (2 : ℝ)) v]
  rw [e1, e2]
  exact h

/-- The translation skew map `(z, p) ↦ (z + c p, p)` preserves `volume × μ`. -/
theorem measurePreserving_skew {c : P → E3} (hc : Measurable c) :
    MeasurePreserving (fun q : E3 × P => (q.1 + c q.2, q.2)) (volume.prod μ) (volume.prod μ) := by
  have h := (MeasurePreserving.id μ).skew_product (μa := μ) (μc := (volume : Measure E3))
    (g := fun p z => z + c p) (by fun_prop)
    (Filter.Eventually.of_forall fun p => map_add_right_eq_self volume (c p))
  have := (Measure.measurePreserving_swap.comp h).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := μ))
  convert this using 1
  funext q; rfl

theorem aestronglyMeasurable_translate {c : P → E3} (hc : Measurable c) {b : E3 → ℂ}
    (hb : AEStronglyMeasurable b volume) :
    AEStronglyMeasurable (fun q : E3 × P => b (q.1 + c q.2)) (volume.prod μ) :=
  (hb.comp_fst (ν := μ)).comp_measurePreserving (measurePreserving_skew hc)

/-- The double integral of `|a(z)| |w(p)| |b(z + c(p))|` is at most `(∫ |w|) ‖a‖₂ ‖b‖₂`. -/
theorem lintegral_prod_translate_le {w : P → ℝ} {c : P → E3} (hw : AEStronglyMeasurable w μ)
    (hc : Measurable c) {a b : E3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (hb : AEStronglyMeasurable b volume) :
    ∫⁻ q, ‖a q.1‖ₑ * ‖w q.2‖ₑ * ‖b (q.1 + c q.2)‖ₑ ∂(volume.prod μ) ≤
      (∫⁻ p, ‖w p‖ₑ ∂μ) * (eLpNorm a 2 volume * eLpNorm b 2 volume) := by
  have hm : AEMeasurable (fun q : E3 × P => ‖a q.1‖ₑ * ‖w q.2‖ₑ * ‖b (q.1 + c q.2)‖ₑ)
      (volume.prod μ) :=
    ((ha.comp_fst.eNorm).mul (hw.comp_snd.eNorm)).mul
      (aestronglyMeasurable_translate hc hb).eNorm
  rw [lintegral_prod_symm _ hm]
  calc ∫⁻ p, ∫⁻ z, ‖a z‖ₑ * ‖w p‖ₑ * ‖b (z + c p)‖ₑ ∂volume ∂μ
      = ∫⁻ p, ‖w p‖ₑ * ∫⁻ z, ‖a z‖ₑ * ‖b (z + c p)‖ₑ ∂volume ∂μ := by
        refine lintegral_congr fun p => ?_
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        refine lintegral_congr fun z => ?_
        ring
    _ ≤ ∫⁻ p, ‖w p‖ₑ * (eLpNorm a 2 volume * eLpNorm b 2 volume) ∂μ :=
        lintegral_mono fun p => by gcongr; exact lintegral_enorm_mul_translate_le ha hb (c p)
    _ = _ := lintegral_mul_const'' _ hw.eNorm

/-- The integrand of the form on `ℝ³ × P`. -/
def formIntegrand (w : P → ℝ) (c : P → E3) (a b : E3 → ℂ) (q : E3 × P) : ℂ :=
  conj (a q.1) * ((w q.2 : ℂ) * b (q.1 + c q.2))

/-- The sesquilinear form `⟨a, N b⟩ = ∫ ā(z) ∫ w(p) b(z + c(p)) dμ(p) dz`. -/
def lineForm (μ : Measure P) (w : P → ℝ) (c : P → E3) (a b : E3 → ℂ) : ℂ :=
  ∫ z, conj (a z) * ∫ p, (w p : ℂ) * b (z + c p) ∂μ

section Form

variable {w : P → ℝ} {c : P → E3} {a b : E3 → ℂ}

omit [MeasurableSpace P] in
theorem enorm_formIntegrand (q : E3 × P) :
    ‖formIntegrand w c a b q‖ₑ = ‖a q.1‖ₑ * ‖w q.2‖ₑ * ‖b (q.1 + c q.2)‖ₑ := by
  simp only [formIntegrand, eNorm_mul, RCLike.eNorm_conj, mul_assoc]
  congr 2
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

theorem integrable_formIntegrand (hw : Integrable w μ) (hc : Measurable c) (ha : MemLp a 2)
    (hb : MemLp b 2) : Integrable (formIntegrand w c a b) (volume.prod μ) := by
  refine ⟨?_, ?_⟩
  · exact (ha.aestronglyMeasurable.comp_fst.star).mul
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw.1.comp_snd).mul
        (aestronglyMeasurable_translate hc hb.aestronglyMeasurable))
  · rw [HasFiniteIntegral]
    simp_rw [enorm_formIntegrand]
    refine (lintegral_prod_translate_le hw.1 hc ha.aestronglyMeasurable
      hb.aestronglyMeasurable).trans_lt ?_
    exact ENNReal.mul_lt_top hw.2 (ENNReal.mul_lt_top ha.eLpNorm_lt_top hb.eLpNorm_lt_top)

theorem lineForm_eq_integral (hw : Integrable w μ) (hc : Measurable c) (ha : MemLp a 2)
    (hb : MemLp b 2) :
    lineForm μ w c a b = ∫ q, formIntegrand w c a b q ∂(volume.prod μ) := by
  rw [integral_prod _ (integrable_formIntegrand hw hc ha hb), lineForm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [formIntegrand]
  rw [integral_const_mul]

theorem enorm_lineForm_le (hw : Integrable w μ) (hc : Measurable c) (ha : MemLp a 2)
    (hb : MemLp b 2) :
    ‖lineForm μ w c a b‖ₑ ≤ (∫⁻ p, ‖w p‖ₑ ∂μ) * (eLpNorm a 2 volume * eLpNorm b 2 volume) := by
  rw [lineForm_eq_integral hw hc ha hb]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp_rw [enorm_formIntegrand]
  exact lintegral_prod_translate_le hw.1 hc ha.aestronglyMeasurable hb.aestronglyMeasurable

/-- Polarization step: `⟨a, N a⟩ − ⟨b, N b⟩ = ⟨a − b, N a⟩ + ⟨b, N (a − b)⟩`. -/
theorem lineForm_sub (hw : Integrable w μ) (hc : Measurable c) (ha : MemLp a 2)
    (hb : MemLp b 2) :
    lineForm μ w c a a - lineForm μ w c b b =
      lineForm μ w c (a - b) a + lineForm μ w c b (a - b) := by
  have hab := ha.sub hb
  rw [lineForm_eq_integral hw hc ha ha, lineForm_eq_integral hw hc hb hb,
    lineForm_eq_integral hw hc hab ha, lineForm_eq_integral hw hc hb hab,
    ← integral_sub (integrable_formIntegrand hw hc ha ha) (integrable_formIntegrand hw hc hb hb),
    ← integral_add (integrable_formIntegrand hw hc hab ha)
      (integrable_formIntegrand hw hc hb hab)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [formIntegrand, Pi.sub_apply, map_sub]
  ring

end Form

section Real

variable {w : P → ℝ} {c : P → E3} {a b : E3 → ℂ}

theorem norm_lineForm_le (hw : Integrable w μ) (hc : Measurable c) (ha : MemLp a 2)
    (hb : MemLp b 2) :
    ‖lineForm μ w c a b‖ ≤
      (∫ p, ‖w p‖ ∂μ) * ((eLpNorm a 2 volume).toReal * (eLpNorm b 2 volume).toReal) := by
  have h := enorm_lineForm_le hw hc ha hb
  have hfin : (∫⁻ p, ‖w p‖ₑ ∂μ) * (eLpNorm a 2 volume * eLpNorm b 2 volume) ≠ ⊤ :=
    ENNReal.mul_ne_top hw.2.ne (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top)
  have := ENNReal.toReal_mono hfin h
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← integral_norm_eq_lintegral_eNorm hw.1] at this
  exact this

/-- Pairing of two `L²` functions. -/
theorem norm_integral_conj_mul_le (ha : MemLp a 2) (hb : MemLp b 2) :
    Integrable (fun z => conj (a z) * b z) ∧
      ‖∫ z, conj (a z) * b z‖ ≤ (eLpNorm a 2 volume).toReal * (eLpNorm b 2 volume).toReal := by
  have hl : ∫⁻ z, ‖conj (a z) * b z‖ₑ ≤ eLpNorm a 2 volume * eLpNorm b 2 volume := by
    simpa [eNorm_mul, RCLike.eNorm_conj] using
      lintegral_enorm_mul_translate_le ha.aestronglyMeasurable hb.aestronglyMeasurable 0
  have hfin : eLpNorm a 2 volume * eLpNorm b 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top
  refine ⟨⟨ha.aestronglyMeasurable.star.mul hb.aestronglyMeasurable, hl.trans_lt hfin.lt_top⟩, ?_⟩
  have := ENNReal.toReal_mono hfin ((eNorm_integral_le_lintegral_eNorm _).trans hl)
  rwa [toReal_eNorm, ENNReal.toReal_mul] at this

end Real

section Density

variable {w : P → ℝ} {c : P → E3}

/-- Smooth compactly supported, hence Schwartz, approximants at rate `1 / (n + 1)`. -/
theorem exists_schwartz_seq {u : E3 → ℂ} (hu : MemLp u 2) :
    ∃ f : ℕ → 𝓢(E3, ℂ), ∀ n,
      (eLpNorm (fun z => f n z - u z) 2 volume).toReal ≤ 1 / (n + 1) := by
  have := fun n : ℕ => hu.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top one_le_two
    (ε := 1 / (n + 1)) (by positivity)
  choose g hg1 hg2 hg3 using this
  refine ⟨fun n => (hg1 n).toSchwartzMap (hg2 n), fun n => ?_⟩
  have e : (fun z => (hg1 n).toSchwartzMap (hg2 n) z - u z) = -(u - g n) := by
    funext z; simp
  rw [e, eLpNorm_neg]
  have hfin : ENNReal.ofReal (1 / (n + 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono hfin (hg3 n)
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

theorem toReal_eLpNorm_le_add {f u : E3 → ℂ} (hf : MemLp f 2) (hu : MemLp u 2) :
    (eLpNorm f 2 volume).toReal ≤
      (eLpNorm u 2 volume).toReal + (eLpNorm (fun z => f z - u z) 2 volume).toReal := by
  have h := eLpNorm_add_le (f := u) (g := f - u) (μ := volume) (p := 2) one_le_two
  have e : u + (f - u) = f := by abel
  rw [e] at h
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu.eLpNorm_ne_top,
    (hf.sub hu).eLpNorm_ne_top⟩) h
  rw [ENNReal.toReal_add hu.eLpNorm_ne_top (hf.sub hu).eLpNorm_ne_top] at h2
  exact h2

/-- **Density.** An inequality `K |⟨φ, f⟩|² ≤ H Re ⟨f, N f⟩` proved for Schwartz `f` holds for
every `f ∈ L²`, because both sides are continuous in `L²`. -/
theorem le_of_forall_schwartz (hw : Integrable w μ) (hc : Measurable c) {K H : ℝ}
    {φ : E3 → ℂ} (hφ : MemLp φ 2)
    (h : ∀ f : 𝓢(E3, ℂ), K * ‖∫ z, conj (φ z) * f z‖ ^ 2 ≤ H * (lineForm μ w c f f).re)
    {u : E3 → ℂ} (hu : MemLp u 2) :
    K * ‖∫ z, conj (φ z) * u z‖ ^ 2 ≤ H * (lineForm μ w c u u).re := by
  obtain ⟨f, hf⟩ := exists_schwartz_seq hu
  set W := ∫ p, ‖w p‖ ∂μ
  set nu := (eLpNorm u 2 volume).toReal
  set nφ := (eLpNorm φ 2 volume).toReal
  have hW : 0 ≤ W := integral_nonneg fun _ => norm_nonneg _
  have hnu : 0 ≤ nu := ENNReal.toReal_nonneg
  have hfm : ∀ n, MemLp (f n : E3 → ℂ) 2 := fun n => (f n).memLp 2
  have hd : ∀ n, MemLp (fun z => f n z - u z) 2 := fun n => (hfm n).sub hu
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- the pairing converges
  have hX : Tendsto (fun n => ∫ z, conj (φ z) * f n z) atTop (𝓝 (∫ z, conj (φ z) * u z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => nφ * (1 / ((n : ℝ) + 1))) (fun n => norm_nonneg _)
      (fun n => ?_) (by simpa using hlim0.const_mul nφ)
    have e : (∫ z, conj (φ z) * f n z) - ∫ z, conj (φ z) * u z =
        ∫ z, conj (φ z) * (f n z - u z) := by
      rw [← integral_sub (norm_integral_conj_mul_le hφ (hfm n)).1
        (norm_integral_conj_mul_le hφ hu).1]
      congr 1; funext z; ring
    rw [e]
    refine (norm_integral_conj_mul_le hφ (hd n)).2.trans ?_
    exact mul_le_mul_of_nonneg_left (hf n) ENNReal.toReal_nonneg
  -- the form converges
  have hR : Tendsto (fun n => (lineForm μ w c (f n) (f n)).re) atTop
      (𝓝 (lineForm μ w c u u).re) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => W * (2 * nu + 1) * (1 / ((n : ℝ) + 1)))
      (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hlim0.const_mul (W * (2 * nu + 1)))
    have e := lineForm_sub (μ := μ) hw hc (hfm n) hu
    have hdn := hf n
    have hdn1 : (eLpNorm (fun z => f n z - u z) 2 volume).toReal ≤ 1 :=
      hdn.trans (by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have hfn := toReal_eLpNorm_le_add (hfm n) hu
    have h1 := norm_lineForm_le hw hc (hd n) (hfm n)
    have h2 := norm_lineForm_le hw hc hu (hd n)
    have hsub : (f n : E3 → ℂ) - u = fun z => f n z - u z := rfl
    rw [hsub] at e
    calc ‖(lineForm μ w c (f n) (f n)).re - (lineForm μ w c u u).re‖
        ≤ ‖lineForm μ w c (f n) (f n) - lineForm μ w c u u‖ := by
          rw [← Complex.sub_re, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      _ ≤ ‖lineForm μ w c (fun z => f n z - u z) (f n)‖ +
            ‖lineForm μ w c u (fun z => f n z - u z)‖ := by rw [e]; exact norm_add_le _ _
      _ ≤ W * ((eLpNorm (fun z => f n z - u z) 2 volume).toReal * (2 * nu + 1)) := by
          set d := (eLpNorm (fun z => f n z - u z) 2 volume).toReal
          have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
          have k1 := mul_le_mul_of_nonneg_left hfn (mul_nonneg hW hd0)
          have k2 : W * d * d ≤ W * d * 1 := mul_le_mul_of_nonneg_left hdn1 (mul_nonneg hW hd0)
          have k3 : W * (d * (eLpNorm (f n : E3 → ℂ) 2 volume).toReal) =
              W * d * (eLpNorm (f n : E3 → ℂ) 2 volume).toReal := by ring
          have k4 : W * (nu * d) = W * d * nu := by ring
          nlinarith
      _ ≤ W * (2 * nu + 1) * (1 / ((n : ℝ) + 1)) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdn
            (by positivity : (0 : ℝ) ≤ 2 * nu + 1)) hW
          linarith
  exact le_of_tendsto_of_tendsto' ((hX.norm.pow 2).const_mul K) (hR.const_mul H)
    fun n => h (f n)

end Density

end Generic

/-! ## Localization to boxes -/

section BoxGeneric

variable {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
variable {w : P → ℝ} {c : P → E3} {a b u : E3 → ℂ}


/-- A form with a bounded extra factor `k(z, p)` with `|k w| ≤ w'`. -/
theorem norm_integral_mul_formIntegrand_le {k : E3 × P → ℝ} {w' : P → ℝ}
    (hw' : Integrable w' μ) (hc : Measurable c) (ha : MemLp a 2) (hb : MemLp b 2)
    (hk : ∀ q, |k q| * |w q.2| ≤ w' q.2) :
    ‖∫ q, (k q : ℂ) * formIntegrand w c a b q ∂(volume.prod μ)‖ ≤
      (∫ p, ‖w' p‖ ∂μ) * ((eLpNorm a 2 volume).toReal * (eLpNorm b 2 volume).toReal) := by
  have hl : ∫⁻ q, ‖(k q : ℂ) * formIntegrand w c a b q‖ₑ ∂(volume.prod μ) ≤
      ∫⁻ q, ‖a q.1‖ₑ * ‖w' q.2‖ₑ * ‖b (q.1 + c q.2)‖ₑ ∂(volume.prod μ) := by
    refine lintegral_mono fun q => ?_
    rw [eNorm_mul, enorm_formIntegrand]
    have h1 : ‖(k q : ℂ)‖ₑ * ‖w q.2‖ₑ ≤ ‖w' q.2‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hk q).trans (le_abs_self _)
    calc ‖(k q : ℂ)‖ₑ * (‖a q.1‖ₑ * ‖w q.2‖ₑ * ‖b (q.1 + c q.2)‖ₑ)
        = ‖a q.1‖ₑ * (‖(k q : ℂ)‖ₑ * ‖w q.2‖ₑ) * ‖b (q.1 + c q.2)‖ₑ := by ring
      _ ≤ _ := by gcongr
  have h2 := hl.trans (lintegral_prod_translate_le hw'.1 hc ha.aestronglyMeasurable
    hb.aestronglyMeasurable)
  have hfin : (∫⁻ p, ‖w' p‖ₑ ∂μ) * (eLpNorm a 2 volume * eLpNorm b 2 volume) ≠ ⊤ :=
    ENNReal.mul_ne_top hw'.2.ne (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top)
  have := ENNReal.toReal_mono hfin ((eNorm_integral_le_lintegral_eNorm _).trans h2)
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← integral_norm_eq_lintegral_eNorm hw'.1] at this
  exact this

section Box

variable {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ}

/-- The defect `½ Σ_j (χ_j(x) − χ_j(y))²` of a partition `Σ χ_j² = 1`. -/
def boxDefect (χ : ι → E3 → ℝ) (x y : E3) : ℝ := (∑ j, (χ j x - χ j y) ^ 2) / 2

/-- The commutator term of the box localization. -/
def boxComm (μ : Measure P) (w : P → ℝ) (c : P → E3) (χ : ι → E3 → ℝ) (u : E3 → ℂ) : ℂ :=
  ∫ q, (boxDefect χ q.1 (q.1 + c q.2) : ℂ) * formIntegrand w c u u q ∂(volume.prod μ)

omit [Fintype ι] in
theorem abs_le_one_of_sum_sq [Fintype ι] (hχ : ∀ x, ∑ j, χ j x ^ 2 = 1) (j : ι) (x : E3) :
    |χ j x| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => χ j x ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)
  rw [hχ x] at h
  rw [← sq_le_one_iff_abs_le_one]
  exact h

theorem one_sub_sum_mul (hχ : ∀ x, ∑ j, χ j x ^ 2 = 1) (x y : E3) :
    1 - ∑ j, χ j x * χ j y = boxDefect χ x y := by
  unfold boxDefect
  have e : ∑ j, (χ j x - χ j y) ^ 2 =
      ∑ j, χ j x ^ 2 + ∑ j, χ j y ^ 2 - 2 * ∑ j, χ j x * χ j y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hχ x, hχ y]; ring

theorem boxDefect_nonneg (x y : E3) : 0 ≤ boxDefect χ x y := by
  unfold boxDefect; positivity

theorem boxDefect_le_two (hχ : ∀ x, ∑ j, χ j x ^ 2 = 1) (x y : E3) : boxDefect χ x y ≤ 2 := by
  have := one_sub_sum_mul hχ x y
  have h2 : -1 ≤ ∑ j, χ j x * χ j y := by
    have := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      (show -(χ j x * χ j y) ≤ (χ j x ^ 2 + χ j y ^ 2) / 2 by nlinarith [sq_nonneg (χ j x + χ j y)])
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hχ x, hχ y] at this
    linarith
  linarith

theorem memLp_mul_chi (hχm : ∀ j, Measurable (χ j)) (hχ : ∀ x, ∑ j, χ j x ^ 2 = 1)
    (hu : MemLp u 2) (j : ι) : MemLp (fun z => (χ j z : ℂ) * u z) 2 := by
  refine hu.of_le (((Complex.measurable_ofReal.comp (hχm j)).aestronglyMeasurable).mul
    hu.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le_one_of_sum_sq hχ j z)

/-- **Box localization, exact.** For a partition `Σ χ_j² = 1`,
`⟨u, N u⟩ = Σ_j ⟨χ_j u, N (χ_j u)⟩ + ∫∫ ½ Σ_j (χ_j(z) − χ_j(z + c))² ū(z) w u(z + c)`. -/
theorem lineForm_eq_sum_add_boxComm (hw : Integrable w μ) (hc : Measurable c) (hu : MemLp u 2)
    (hχm : ∀ j, Measurable (χ j)) (hχ : ∀ x, ∑ j, χ j x ^ 2 = 1) :
    lineForm μ w c u u = ∑ j, lineForm μ w c (fun z => (χ j z : ℂ) * u z)
      (fun z => (χ j z : ℂ) * u z) + boxComm μ w c χ u := by
  have hj := memLp_mul_chi hχm hχ hu
  have hI := fun j => integrable_formIntegrand hw hc (hj j) (hj j)
  have hIu := integrable_formIntegrand hw hc hu hu
  have hB : Integrable (fun q : E3 × P =>
      (boxDefect χ q.1 (q.1 + c q.2) : ℂ) * formIntegrand w c u u q) (volume.prod μ) := by
    refine hIu.bdd_mul (c := 2) ?_ (Filter.Eventually.of_forall fun q => ?_)
    · have hm : Measurable fun q : E3 × P => boxDefect χ q.1 (q.1 + c q.2) := by
        unfold boxDefect
        refine (Finset.measurable_sum _ fun j _ => ?_).div_const _
        exact (((hχm j).comp measurable_fst).sub
          ((hχm j).comp (measurable_fst.add (hc.comp measurable_snd)))).pow_const 2
      exact (Complex.measurable_ofReal.comp hm).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_of_nonneg (boxDefect_nonneg _ _)]
      exact boxDefect_le_two hχ _ _
  simp_rw [lineForm_eq_integral hw hc (hj _) (hj _)]
  rw [lineForm_eq_integral hw hc hu hu, boxComm, ← integral_finsetSum _ fun j _ => hI j,
    ← integral_add (integrable_finsetSum _ fun j _ => hI j) hB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hd := one_sub_sum_mul hχ q.1 (q.1 + c q.2)
  have e : ∀ j, formIntegrand w c (fun z => (χ j z : ℂ) * u z) (fun z => (χ j z : ℂ) * u z) q =
      ((χ j q.1 * χ j (q.1 + c q.2) : ℝ) : ℂ) * formIntegrand w c u u q := by
    intro j
    simp only [formIntegrand, map_mul, Complex.conj_ofReal]
    push_cast; ring
  simp only [e]
  rw [← Finset.sum_mul, ← add_mul, ← hd]
  push_cast
  ring

/-- **The commutator is `O(L²)`.** If `Σ_j (χ_j x − χ_j y)² ≤ L² ‖x − y‖²`, then
`|Comm| ≤ (L² / 2) (∫ ‖c‖² |w|) ‖u‖₂²`.

The hypothesis holds for boxes of size `M`: if each `‖∇χ_j‖ ≤ C / M` and at most `N₀` of the
`χ_j` are nonzero at any point, then for all `x, y` at most `2 N₀` terms are nonzero, and the mean
value theorem gives `Σ_j (χ_j x − χ_j y)² ≤ 2 N₀ C² / M² ‖x − y‖²`. That argument is not
formalized here. -/
theorem norm_boxComm_le (hc : Measurable c) (hu : MemLp u 2) {L : ℝ}
    (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hw2 : Integrable (fun p => ‖c p‖ ^ 2 * w p) μ) :
    ‖boxComm μ w c χ u‖ ≤
      L ^ 2 / 2 * (∫ p, ‖c p‖ ^ 2 * |w p| ∂μ) * (eLpNorm u 2 volume).toReal ^ 2 := by
  have hw' : Integrable (fun p => L ^ 2 / 2 * (‖c p‖ ^ 2 * |w p|)) μ := by
    refine (hw2.norm.const_mul (L ^ 2 / 2)).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_norm]
  have h := norm_integral_mul_formIntegrand_le hw' hc hu hu (k := fun q =>
    boxDefect χ q.1 (q.1 + c q.2)) fun q => by
      rw [abs_of_nonneg (boxDefect_nonneg _ _)]
      have h1 : boxDefect χ q.1 (q.1 + c q.2) ≤ L ^ 2 / 2 * ‖c q.2‖ ^ 2 := by
        have := hL q.1 (q.1 + c q.2)
        rw [show q.1 - (q.1 + c q.2) = -c q.2 by abel, norm_neg] at this
        unfold boxDefect; linarith
      calc boxDefect χ q.1 (q.1 + c q.2) * |w q.2| ≤ L ^ 2 / 2 * ‖c q.2‖ ^ 2 * |w q.2| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = _ := by ring
  have e : ∫ p, ‖L ^ 2 / 2 * (‖c p‖ ^ 2 * |w p|)‖ ∂μ =
      L ^ 2 / 2 * ∫ p, ‖c p‖ ^ 2 * |w p| ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  rw [e] at h
  unfold boxComm
  calc _ ≤ _ := h
    _ = _ := by ring

end Box


end BoxGeneric

/-! ## The launch form -/

section Launch


/-- The launch weight of `launchOp`. -/
def launchWeight (α ψ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.exp (-(p.2.1 ^ 2 / (2 * α p.1))) * ψ p.2.1 * Real.exp (-(p.2.1 * p.2.2 + α p.1 * p.2.2 ^ 2))

variable {α₀ α₁ : ℝ} {α ψ : ℝ → ℝ}

theorem launchWeight_eq (hα : BendBounds α₀ α₁ α) (p : ℝ × ℝ × ℝ) :
    launchWeight α ψ p = bpWeight α ψ (straighten α p) := by
  have h0 := hα.pos' p.1
  simp only [launchWeight, bpWeight, straighten]
  have e1 : p.2.1 + α p.1 * p.2.2 - α p.1 * p.2.2 = p.2.1 := by ring
  have e2 : Real.exp (-((p.2.1 + α p.1 * p.2.2) ^ 2 / (2 * α p.1)) - α p.1 / 2 * p.2.2 ^ 2) =
      Real.exp (-(p.2.1 ^ 2 / (2 * α p.1))) *
        Real.exp (-(p.2.1 * p.2.2 + α p.1 * p.2.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e1, e2]; ring

theorem integrable_launchWeight (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) : Integrable (launchWeight α ψ) paramMeasure := by
  have := (measurePreserving_straighten hα.cont).integrable_comp_of_integrable
    (hα.integrable_bpWeight hψ h0 h1)
  refine this.congr (Filter.Eventually.of_forall fun p => ?_)
  exact (launchWeight_eq hα p).symm

theorem continuous_bentCurve (hα : Continuous α) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (bentCurve α A) := by
  unfold bentCurve
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd] <;> fun_prop

theorem lineForm_launch (α ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (u : E3 → ℂ) :
    lineForm paramMeasure (launchWeight α ψ) (bentCurve α A) u u =
      ∫ z, conj (u z) * launchOp α ψ A u z := rfl

/-- **Frozen coercivity in the norm dual to `H¹`, for every `u ∈ L²`.** The extension of
`exists_launch_cutoff_coercive` from Schwartz functions to `L²`, by density. -/
theorem exists_launch_cutoff_coercive_L2 (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (φ : 𝓢(E3, ℂ))
        (u : E3 → ℂ), MemLp u 2 →
        gaussConst α₀ / 2 / √(1 + frobSq A) * ‖∫ x, conj (φ x) * u x‖ ^ 2 ≤
          ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
            (∫ z, conj (u z) * launchOp α ψ A u z).re := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_coercive hα₀ h01
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun α hα A φ u hu => ?_⟩
  rw [← lineForm_launch]
  exact le_of_forall_schwartz (integrable_launchWeight hα h1.continuous (fun l => (h2 l).1)
    (fun l => (h2 l).2)) (continuous_bentCurve hα.cont A).measurable (φ.memLp 2)
    (fun f => by rw [lineForm_launch]; exact h5 α hα A f φ) hu
open Real


theorem integrable_sq_mul_gauss {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2) := by
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)

theorem norm_anisoDir_sq_le (A : Matrix (Fin 2) (Fin 2) ℝ) (θ s : ℝ) :
    ‖anisoDir A θ s‖ ^ 2 ≤ 2 * frobSq A + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [anisoDir, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  have hc := Real.cos_sq_add_sin_sq θ
  unfold frobSq
  nlinarith [sq_nonneg (A 0 0 * Real.sin θ - A 0 1 * Real.cos θ),
    sq_nonneg (A 1 0 * Real.sin θ - A 1 1 * Real.cos θ), sq_nonneg (Real.cos θ),
    sq_nonneg (Real.sin θ)]

/-- **Second moment of the launch weight.** `∫ ‖bentCurve‖² |w| < ∞`. -/
theorem integrable_moment_launch (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Integrable (fun p => ‖bentCurve α A p‖ ^ 2 * launchWeight α ψ p) paramMeasure := by
  set g : ℝ × ℝ × ℝ → ℝ := fun q => ‖q.2.2 • anisoDir A q.1 q.2.1‖ ^ 2 * bpWeight α ψ q
  have hb : 0 < 1 / (2 * α₁) := by have := hα.pos₁; positivity
  have ha : 0 < α₀ / 2 := by have := hα.pos; positivity
  have hh : Integrable (fun q : ℝ × ℝ =>
      ((2 * frobSq A) * Real.exp (-(1 / (2 * α₁)) * q.1 ^ 2) +
        q.1 ^ 2 * Real.exp (-(1 / (2 * α₁)) * q.1 ^ 2)) *
      (q.2 ^ 2 * Real.exp (-(α₀ / 2) * q.2 ^ 2))) :=
    (((integrable_exp_neg_mul_sq hb).const_mul _).add (integrable_sq_mul_gauss hb)).mul_prod
      (integrable_sq_mul_gauss ha)
  have hD := (integrable_const (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) (1 : ℝ)).mul_prod
    hh
  have hg : Integrable g paramMeasure := by
    unfold paramMeasure
    refine hD.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · have hD' : Continuous fun q : ℝ × ℝ × ℝ => anisoDir A q.1 q.2.1 :=
        (continuous_anisoDir A).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop)
      have hs : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 • anisoDir A q.1 q.2.1 :=
        (continuous_snd.comp continuous_snd).smul hD'
      have hcg : Continuous g := (hs.norm.pow 2).mul (hα.continuous_bpWeight hψ)
      exact hcg.aestronglyMeasurable
    · have hw0 : 0 ≤ bpWeight α ψ q := mul_nonneg (Real.exp_pos _).le (h0 _)
      have hw1 : bpWeight α ψ q ≤
          Real.exp (-(1 / (2 * α₁)) * q.2.1 ^ 2) * Real.exp (-(α₀ / 2) * q.2.2 ^ 2) :=
        (mul_le_of_le_one_right (Real.exp_pos _).le (h1 _)).trans (hα.gauss_le _ _ _)
      have hn : ‖q.2.2 • anisoDir A q.1 q.2.1‖ ^ 2 ≤ q.2.2 ^ 2 * (2 * frobSq A + q.2.1 ^ 2) := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_left (norm_anisoDir_sq_le A _ _) (sq_nonneg _)
      rw [Real.norm_of_nonneg (by positivity), one_mul]
      calc ‖q.2.2 • anisoDir A q.1 q.2.1‖ ^ 2 * bpWeight α ψ q
          ≤ q.2.2 ^ 2 * (2 * frobSq A + q.2.1 ^ 2) *
            (Real.exp (-(1 / (2 * α₁)) * q.2.1 ^ 2) * Real.exp (-(α₀ / 2) * q.2.2 ^ 2)) :=
            mul_le_mul hn hw1 hw0 (by have : 0 ≤ frobSq A := by unfold frobSq; positivity
                                      positivity)
        _ = _ := by ring
  have := (measurePreserving_straighten hα.cont).integrable_comp_of_integrable hg
  refine this.congr (Filter.Eventually.of_forall fun p => ?_)
  have e3 : bentCurve α A p = p.2.2 • anisoDir A p.1 (p.2.1 + α p.1 * p.2.2) := by
    ext i; fin_cases i <;> simp [bentCurve, anisoDir]; ring
  simp only [Function.comp, g, straighten]
  rw [e3, launchWeight_eq hα p]
  rfl


/-- **Box localization of the launch form.** For a partition `Σ_j χ_j² = 1` with
`Σ_j (χ_j x − χ_j y)² ≤ L² ‖x − y‖²` (boxes of size `M` give `L ~ 1/M`) and `u ∈ L²`,
`⟨u, N u⟩ = Σ_j ⟨χ_j u, N (χ_j u)⟩ + Comm` with `|Comm| ≤ (L² / 2) (∫ ‖c‖² |w|) ‖u‖₂²`.
The bound is in `L²`, not in `H^{-1/2}`. -/
theorem launch_box_localization {ι : Type*} [Fintype ι] (hα : BendBounds α₀ α₁ α)
    (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {u : E3 → ℂ} (hu : MemLp u 2) {χ : ι → E3 → ℝ} (hχm : ∀ j, Measurable (χ j))
    (hχ : ∀ x, ∑ j, χ j x ^ 2 = 1) {L : ℝ}
    (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    ∃ C : ℂ, (∫ z, conj (u z) * launchOp α ψ A u z) =
        ∑ j, (∫ z, conj ((χ j z : ℂ) * u z) * launchOp α ψ A (fun y => (χ j y : ℂ) * u y) z) +
          C ∧
      ‖C‖ ≤ L ^ 2 / 2 * (∫ p, ‖bentCurve α A p‖ ^ 2 * |launchWeight α ψ p| ∂paramMeasure) *
        (eLpNorm u 2 volume).toReal ^ 2 := by
  have hw := integrable_launchWeight hα hψ h0 h1
  have hc := (continuous_bentCurve hα.cont A).measurable
  refine ⟨boxComm paramMeasure (launchWeight α ψ) (bentCurve α A) χ u, ?_,
    norm_boxComm_le hc hu hL (integrable_moment_launch hα hψ h0 h1 A)⟩
  have := lineForm_eq_sum_add_boxComm hw hc hu hχm hχ
  simp only [lineForm_launch] at this
  exact this

end Launch

end MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
