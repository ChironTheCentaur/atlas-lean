/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevCGOBall3D
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Calderón uniqueness for `L^{3/2}` potentials in 3D (AH97a)

Wires the `L^{3/2}` CGO solutions of `FaddeevCGOBall3D` (AH85 rung 5, atlas-lean #1071) to a
weak Alessandrini identity that needs no `H¹` regularity.

Solutions are **very weak** (`IsVWSol q u`): `u ∈ L⁶_loc(ℝ³)` and `∫ u (-Δφ + q φ) = 0` for every
smooth compactly supported `φ`. Boundary data are expressed in the exterior form
(`ExteriorDataSubset R q₁ q₂`): every very weak solution for `q₁` agrees outside
`B = closedBall 0 R` with a very weak solution for `q₂`. For potentials supported in `B` this is
the exterior form of Cauchy-data inclusion, as in the 2D `BukhgeimCauchyData2D`.

## Main results

* `tendsto_eLpNorm_mollify_sub`: mollifiers converge in `L^p(ℝ³)`, `1 ≤ p < ∞`
  (Young `eLpNorm_mollify_le` + smooth approximation `MemLp.exist_eLpNorm_sub_le`).
* **`integral_sub_mul_mul_eq_zero`** (weak Alessandrini identity): for `q₁, q₂ ∈ L^{3/2}` vanishing
  off `B`, very weak solutions `u₁` (for `q₁`), `u₂`, `v` (for `q₂`) with `u₂ = u₁` a.e. off `B`,
  `∫ (q₁ - q₂) u₁ v = 0`.

## Status

PARTIAL (rung 1 of 4). Not yet done: rung 2 (the CGO `e^{x·ζ}(1 + ψ)` is a very weak solution),
rung 3 (rotations), rung 4 (CGO product limit, Fourier injectivity, uniqueness).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Convolution Laplacian Pointwise
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
open MathlibExt.Analysis.Scattering.FaddeevResolventLp3D
open MathlibExt.Analysis.Scattering.FaddeevCGOBall3D

local notation "Lc" => ContinuousLinearMap.lsmul ℝ ℂ

namespace MathlibExt.Analysis.Scattering.LpPotentialCalderon3D


/-- The bump of outer radius `1/(n+1)`. -/
def bump3 (n : ℕ) : ContDiffBump (0 : R3) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩

/-- The mollifier of radius `1/(n+1)`, complex-valued. -/
def moll (n : ℕ) (x : R3) : ℂ := ((bump3 n).normed volume x : ℂ)

theorem contDiff_moll (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (moll n) :=
  Complex.ofRealCLM.contDiff.comp (bump3 n).contDiff_normed

theorem hasCompactSupport_moll (n : ℕ) : HasCompactSupport (moll n) :=
  (bump3 n).hasCompactSupport_normed.comp_left Complex.ofReal_zero

theorem moll_eq_zero (n : ℕ) {x : R3} (hx : 1 / ((n : ℝ) + 1) ≤ ‖x‖) : moll n x = 0 := by
  have : x ∉ Function.support ((bump3 n).normed volume) := by
    rw [(bump3 n).support_normed_eq]; simp [bump3]; rw [one_div] at hx; linarith
  simp [moll, Function.notMem_support.1 this]

/-- Mollification `f ⋆ ρₙ`. -/
def mollify (n : ℕ) (f : R3 → ℂ) : R3 → ℂ := f ⋆[Lc, volume] moll n

theorem mollify_eq_real (n : ℕ) (f : R3 → ℂ) (x : R3) :
    mollify n f x = ((bump3 n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [mollify, convolution_eq_swap, convolution_def]
  congr 1; funext t
  simp [moll, ContinuousLinearMap.lsmul_apply, Complex.real_smul, mul_comm]

theorem enorm_mollify_le (n : ℕ) (f : R3 → ℂ) (x : R3) :
    ‖mollify n f x‖ₑ ≤ ∫⁻ t, ‖(bump3 n).normed volume t‖ₑ * ‖f (x - t)‖ₑ := by
  rw [mollify_eq_real, convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [ContinuousLinearMap.lsmul_apply, eNorm_smul]

theorem lintegral_enorm_bump (n : ℕ) : ∫⁻ t, ‖(bump3 n).normed volume t‖ₑ = 1 := by
  have h := (bump3 n).integral_normed (μ := volume)
  have h2 := ofReal_integral_eq_lintegral_ofReal ((bump3 n).integrable_normed (μ := volume))
    (Eventually.of_forall (bump3 n).nonneg_normed)
  rw [h] at h2
  simp only [ENNReal.ofReal_one] at h2
  rw [h2]
  congr 1; funext t
  exact (Real.eNorm_of_nonneg ((bump3 n).nonneg_normed t))


theorem continuous_mollify (n : ℕ) {f : R3 → ℂ} (hf : LocallyIntegrable f volume) :
    Continuous (mollify n f) :=
  (hasCompactSupport_moll n).continuous_convolution_right Lc hf (contDiff_moll n).continuous

theorem eLpNorm_mollify_le (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : R3 → ℂ}
    (hf : MemLp f p volume) :
    eLpNorm (mollify n f) p volume ≤ eLpNorm f p volume := by
  have h := eLpNorm_lconv_le hp1 hp (k := fun t => ‖(bump3 n).normed volume t‖ₑ)
    ((bump3 n).continuous_normed.measurable.eNorm) hf.aestronglyMeasurable
  rw [lintegral_enorm_bump, one_mul] at h
  have hm : AEStronglyMeasurable (mollify n f) volume :=
    (continuous_mollify n (hf.locallyIntegrable hp1)).aestronglyMeasurable
  refine le_trans (eLpNorm_mono_eNorm hm fun x => ?_) h
  rw [eNorm_eq_self]
  exact enorm_mollify_le n f x

theorem support_moll_subset (n : ℕ) : Function.support (moll n) ⊆ Metric.closedBall 0 1 := by
  intro x hx
  by_contra h
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
  have h1 : 1 / ((n : ℝ) + 1) ≤ ‖x‖ := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  exact hx (moll_eq_zero n h1)

theorem mollify_eq_zero_of_notMem (n : ℕ) {c : R3 → ℂ} {x : R3}
    (hx : x ∉ tsupport c + Metric.closedBall (0 : R3) 1) : mollify n c x = 0 := by
  by_contra h
  have := support_convolution_subset Lc (μ := volume) (f := c) (g := moll n) h
  exact hx (Set.add_subset_add (subset_tsupport c) (support_moll_subset n) this)

theorem tendsto_mollify {c : R3 → ℂ} (hc : Continuous c) (x : R3) :
    Tendsto (fun n => mollify n c x) atTop (𝓝 (c x)) := by
  have hr : Tendsto (fun n => (bump3 n).rOut) atTop (𝓝 0) := by
    simpa [bump3] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have := ContDiffBump.convolution_tendsto_right_of_continuous (G := R3) (E' := ℂ)
    (μ := volume) hr hc x
  simpa only [← mollify_eq_real] using this

theorem tendsto_eLpNorm_mollify_sub_of_continuous {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    Tendsto (fun n => eLpNorm (mollify n c - c) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  set r := p.toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos hp0 hp
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  set K := tsupport c + Metric.closedBall (0 : R3) 1
  have hK : IsCompact K := hcs.isCompact.add (isCompact_closedBall (0 : R3) 1)
  have hloc : LocallyIntegrable c volume := hc.locallyIntegrable
  have hmeas : ∀ n, AEStronglyMeasurable (mollify n c - c) volume := fun n =>
    ((continuous_mollify n hloc).sub hc).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas _)]
  have hbd : ∀ n x, ‖(mollify n c - c) x‖ₑ ^ r ≤
      K.indicator (fun _ => ENNReal.ofReal (2 * C) ^ r) x := by
    intro n x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      gcongr
      rw [Pi.sub_apply, ← ofReal_norm, ← dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mollify_eq_real]
      refine ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable fun y _ => ?_
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hC y, hC x])
    · rw [indicator_of_notMem hx, Pi.sub_apply, mollify_eq_zero_of_notMem n hx]
      have : c x = 0 := by
        by_contra h
        exact hx ⟨x, subset_tsupport c h, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩
      simp [this, hr0]
  have hlim : Tendsto (fun n => ∫⁻ x, ‖(mollify n c - c) x‖ₑ ^ r) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := volume)
      (F := fun n x => ‖(mollify n c - c) x‖ₑ ^ r) (f := fun _ => 0)
      (K.indicator (fun _ => ENNReal.ofReal (2 * C) ^ r))
      (fun n => (((continuous_mollify n hloc).sub hc).measurable.eNorm.pow_const r))
      (fun n => Eventually.of_forall (hbd n)) ?_ ?_
    · simpa using this
    · rw [lintegral_indicator_const hK.measurableSet]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
        hK.measure_lt_top.ne
    · refine Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun n => (mollify n c - c) x) atTop (𝓝 0) := by
        have := (tendsto_mollify hc x).sub_const (c x)
        simpa using this
      have h2 := (ENNReal.continuous_rpow_const (y := r)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos hr0] at h2
      exact h2.comp (by simpa using h1.eNorm)
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  exact h3.comp hlim

theorem mollify_sub {f c : R3 → ℂ} (hf : LocallyIntegrable f volume)
    (hc : LocallyIntegrable c volume) (n : ℕ) :
    mollify n f - mollify n c = mollify n (f - c) := by
  funext x
  have h1 := (hasCompactSupport_moll n).convolutionExists_right Lc (hf.sub hc)
    (contDiff_moll n).continuous x
  have h2 := (hasCompactSupport_moll n).convolutionExists_right Lc hc (contDiff_moll n).continuous x
  have := h1.add_distrib h2
  simp only [sub_add_cancel] at this
  simp only [Pi.sub_apply, mollify, this, add_sub_cancel_right]

/-- **Mollifiers converge in `L^p`**, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollify_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : R3 → ℂ}
    (hf : MemLp f p volume) :
    Tendsto (fun n => eLpNorm (mollify n f - f) p volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη0, hηpos, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1
    (ENNReal.div_pos hε.ne' (by simp) : (0 : ℝ≥0∞) < ε / 3)
  have hη : 0 < η := ENNReal.ofReal_pos.1 hηpos
  obtain ⟨c, hcs, hcd, hfc⟩ := hf.exist_eLpNorm_sub_le hp hp1 hη
  have hcc : Continuous c := hcd.continuous
  have hcm : MemLp c p volume := hcc.memLp_of_hasCompactSupport hcs
  have hloc := hf.locallyIntegrable hp1
  have hcloc := hcm.locallyIntegrable hp1
  filter_upwards [(ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_mollify_sub_of_continuous hcc hcs hp1 hp)) _ hηpos] with n hn
  have hsplit : mollify n f - f = mollify n (f - c) + (mollify n c - c) + (c - f) := by
    rw [← mollify_sub hloc hcloc]; abel
  have hfcm : MemLp (f - c) p volume := hf.sub hcm
  rw [hsplit]
  have hm1 : AEStronglyMeasurable (mollify n (f - c)) volume :=
    (continuous_mollify n (hfcm.locallyIntegrable hp1)).aestronglyMeasurable
  calc eLpNorm (mollify n (f - c) + (mollify n c - c) + (c - f)) p volume
      ≤ eLpNorm (mollify n (f - c)) p volume + eLpNorm (mollify n c - c) p volume +
          eLpNorm (c - f) p volume := by
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
        gcongr
        · exact (eLpNorm_mollify_le n hp1 hp hfcm).trans hfc
        · rw [eLpNorm_sub_comm]; exact hfc
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

theorem memLp_mollify (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : R3 → ℂ}
    (hf : MemLp f p volume) : MemLp (mollify n f) p volume :=
  memLp_iff.2 ((eLpNorm_mollify_le n hp1 hp hf).trans_lt hf)

theorem norm_integral_mul_le {p p' : ℝ≥0∞} [ENNReal.HolderTriple p p' 1] {f a : R3 → ℂ}
    (hf : MemLp f p volume) (ha : MemLp a p' volume) :
    ‖∫ x, f x * a x‖ ≤ (eLpNorm f p volume * eLpNorm a p' volume).toReal := by
  have h1 : eLpNorm (f * a) 1 volume ≤ eLpNorm f p volume * eLpNorm a p' volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := p) (q := p') hf.aestronglyMeasurable
      ha.aestronglyMeasurable
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top ha.eLpNorm_ne_top) ?_
  refine le_trans (le_of_eq ?_) h1
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.mul ha.aestronglyMeasurable)]
  simp [ofReal_norm]

theorem integrable_mul_of_memLp {p p' : ℝ≥0∞} [ENNReal.HolderTriple p p' 1] {f a : R3 → ℂ}
    (hf : MemLp f p volume) (ha : MemLp a p' volume) :
    Integrable (fun x => f x * a x) volume :=
  memLp_one_iff_integrable.1 (hf.mul ha)

/-- `∫ (ρₙ ⋆ b) a → ∫ b a` for `b ∈ L^p`, `a ∈ L^{p'}`. -/
theorem tendsto_integral_mollify_mul {p p' : ℝ≥0∞} [ENNReal.HolderTriple p p' 1] (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {b a : R3 → ℂ} (hb : MemLp b p volume) (ha : MemLp a p' volume) :
    Tendsto (fun n => ∫ x, mollify n b x * a x) atTop (𝓝 (∫ x, b x * a x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => (eLpNorm (mollify n b - b) p volume * eLpNorm a p' volume).toReal)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (tendsto_eLpNorm_mollify_sub hp1 hp hb)
      (Or.inr ha.eLpNorm_ne_top)
    rw [zero_mul] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have hm := memLp_mollify n hp1 hp hb
  rw [← integral_sub (integrable_mul_of_memLp hm ha) (integrable_mul_of_memLp hb ha)]
  have := norm_integral_mul_le (hm.sub hb) ha
  simpa [sub_mul] using this

/-! ### Very weak solutions and exterior data -/

/-- Test functions: smooth, compactly supported, complex-valued. -/
def IsTest (φ : R3 → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- `u ∈ L⁶_loc(ℝ³)`. -/
def LocL6 (u : R3 → ℂ) : Prop := ∀ r : ℝ, MemLp u 6 (volume.restrict (Metric.closedBall 0 r))

/-- **Very weak solutions** of `(-Δ + q) u = 0` on `ℝ³`: `u ∈ L⁶_loc` and
`∫ u (-Δφ + q φ) = 0` for every test function `φ`. -/
def IsVWSol (q u : R3 → ℂ) : Prop :=
  LocL6 u ∧ ∀ φ, IsTest φ → ∫ x, u x * (-Δ φ x + q x * φ x) = 0

/-- **Exterior data inclusion.** Every very weak solution for `q₁` agrees, outside the ball
`B = closedBall 0 R`, with a very weak solution for `q₂`. For potentials supported in `B` this is
the exterior form of "the Cauchy data of `q₁` are contained in those of `q₂`". -/
def ExteriorDataSubset (R : ℝ) (q₁ q₂ : R3 → ℂ) : Prop :=
  ∀ u₁, IsVWSol q₁ u₁ → ∃ u₂, IsVWSol q₂ u₂ ∧
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → u₂ x = u₁ x

theorem exteriorDataSubset_self (R : ℝ) (q : R3 → ℂ) : ExteriorDataSubset R q q :=
  fun u hu => ⟨u, hu, Eventually.of_forall fun _ _ => rfl⟩

/-- Potentials: `q ∈ L^{3/2}(ℝ³)`, `q = 0` a.e. off `closedBall 0 R`. -/
def IsPot (R : ℝ) (q : R3 → ℂ) : Prop :=
  MemLp q (3 / 2) volume ∧ ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0

theorem IsTest.memLp {φ : R3 → ℂ} (h : IsTest φ) (p : ℝ≥0∞) : MemLp φ p volume :=
  h.1.continuous.memLp_of_hasCompactSupport h.2

theorem IsTest.laplacian {φ : R3 → ℂ} (h : IsTest φ) :
    Continuous (Δ φ) ∧ HasCompactSupport (Δ φ) :=
  ⟨continuous_laplacianC (h.1.of_le (WithTop.coe_le_coe.2 le_top)),
    hasCompactSupport_laplacianC h.2⟩

theorem LocL6.memLp_indicator {u : R3 → ℂ} (hu : LocL6 u) (r : ℝ) :
    MemLp ((Metric.closedBall (0 : R3) r).indicator u) 6 volume :=
  (memLp_indicator_iff_restrict
    (measurableSet_closedBall (x := (0 : R3)) (ε := r)).nullMeasurableSet).2
    (hu r)

theorem exists_closedBall_of_hasCompactSupport {g : R3 → ℂ} (hg : HasCompactSupport g) :
    ∃ r, ∀ x, x ∉ Metric.closedBall (0 : R3) r → g x = 0 := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.subset_closedBall 0
  exact ⟨r, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hr h)⟩

theorem LocL6.eq_indicator_mul {u g : R3 → ℂ} {r : ℝ}
    (hr : ∀ x, x ∉ Metric.closedBall (0 : R3) r → g x = 0) :
    (fun x => u x * g x) = fun x => (Metric.closedBall (0 : R3) r).indicator u x * g x := by
  funext x
  by_cases hx : x ∈ Metric.closedBall (0 : R3) r
  · rw [indicator_of_mem hx]
  · rw [hr x hx]; simp

/-- `u g ∈ L¹` for `u ∈ L⁶_loc`, `g` continuous with compact support. -/
theorem LocL6.integrable_mul {u g : R3 → ℂ} (hu : LocL6 u) (hgc : Continuous g)
    (hg : HasCompactSupport g) : Integrable (fun x => u x * g x) volume := by
  obtain ⟨r, hr⟩ := exists_closedBall_of_hasCompactSupport hg
  rw [LocL6.eq_indicator_mul hr]
  exact integrable_mul_of_memLp (p := 6) (p' := 6 / 5) (hu.memLp_indicator r)
    (hgc.memLp_of_hasCompactSupport hg)

/-- `u (q g) ∈ L¹` for `u ∈ L⁶_loc`, `q ∈ L^{3/2}`, `g` continuous with compact support. -/
theorem LocL6.integrable_mul_pot {u q g : R3 → ℂ} (hu : LocL6 u) (hq : MemLp q (3 / 2) volume)
    (hgc : Continuous g) (hg : HasCompactSupport g) :
    Integrable (fun x => u x * (q x * g x)) volume := by
  obtain ⟨r, hr⟩ := exists_closedBall_of_hasCompactSupport hg
  have hr' : ∀ x, x ∉ Metric.closedBall (0 : R3) r → q x * g x = 0 := fun x hx => by
    rw [hr x hx, mul_zero]
  rw [LocL6.eq_indicator_mul hr']
  have h1 : MemLp (fun x => q x * (Metric.closedBall (0 : R3) r).indicator u x) (6 / 5) volume :=
    hq.mul (hu.memLp_indicator r)
  have h2 := integrable_mul_of_memLp (p := 6 / 5) (p' := 6) h1
    (hgc.memLp_of_hasCompactSupport hg (p := 6))
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only; ring

theorem mollify_eq_zero_of_support {c : R3 → ℂ} {R : ℝ}
    (hc : ∀ x, x ∉ Metric.closedBall (0 : R3) R → c x = 0) (n : ℕ) {x : R3}
    (hx : x ∉ Metric.closedBall (0 : R3) (R + 1)) : mollify n c x = 0 := by
  refine mollify_eq_zero_of_notMem n fun ⟨y, hy, z, hz, hyz⟩ => hx ?_
  have hyB : y ∈ Metric.closedBall (0 : R3) R := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall hy
    by_contra h; exact hy (hc y h)
  rw [← hyz]
  simp only [Metric.mem_closedBall, dist_zero_right] at hyB hz ⊢
  exact (norm_add_le y z).trans (by linarith)

theorem hasCompactSupport_of_closedBall {c : R3 → ℂ} {R : ℝ}
    (hc : ∀ x, x ∉ Metric.closedBall (0 : R3) R → c x = 0) : HasCompactSupport c :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) hc

section Alessandrini

variable {R : ℝ} {q₁ q₂ u₁ u₂ v : R3 → ℂ}

/-- The difference `w = 1_B (u₂ - u₁)`. -/
def alessW (R : ℝ) (u₁ u₂ : R3 → ℂ) : R3 → ℂ :=
  (Metric.closedBall (0 : R3) R).indicator fun x => u₂ x - u₁ x

/-- The source `F = (q₁ - q₂) 1_B u₁ - q₂ w`, so that `-Δ w = F` weakly. -/
def alessF (R : ℝ) (q₁ q₂ u₁ u₂ : R3 → ℂ) (x : R3) : ℂ :=
  (q₁ x - q₂ x) * (Metric.closedBall (0 : R3) R).indicator u₁ x - q₂ x * alessW R u₁ u₂ x

theorem alessW_eq_zero {x : R3} (hx : x ∉ Metric.closedBall (0 : R3) R) :
    alessW R u₁ u₂ x = 0 := indicator_of_notMem hx _

theorem alessF_eq_zero {x : R3} (hx : x ∉ Metric.closedBall (0 : R3) R) :
    alessF R q₁ q₂ u₁ u₂ x = 0 := by
  simp [alessF, alessW_eq_zero hx, indicator_of_notMem hx]

theorem memLp_alessW (hu₁ : LocL6 u₁) (hu₂ : LocL6 u₂) : MemLp (alessW R u₁ u₂) 6 volume := by
  have h := (hu₂.memLp_indicator R).sub (hu₁.memLp_indicator R)
  have he : alessW R u₁ u₂ = (Metric.closedBall (0 : R3) R).indicator u₂ -
      (Metric.closedBall (0 : R3) R).indicator u₁ := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R <;> simp [alessW, hx]
  rwa [he]

theorem memLp_alessF (hq₁ : IsPot R q₁) (hq₂ : IsPot R q₂) (hu₁ : LocL6 u₁) (hu₂ : LocL6 u₂) :
    MemLp (alessF R q₁ q₂ u₁ u₂) (6 / 5) volume :=
  ((hq₁.1.sub hq₂.1).mul (hu₁.memLp_indicator R)).sub (hq₂.1.mul (memLp_alessW hu₁ hu₂))

theorem IsTest.integrable_sol {q u φ : R3 → ℂ} (hq : MemLp q (3 / 2) volume) (hu : LocL6 u)
    (hφ : IsTest φ) : Integrable (fun x => u x * (-Δ φ x + q x * φ x)) volume := by
  have h1 := (hu.integrable_mul hφ.laplacian.1 hφ.laplacian.2).neg
  have h2 := hu.integrable_mul_pot hq hφ.1.continuous hφ.2
  refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.neg_apply]; ring

/-- `-Δ w = F` weakly. -/
theorem integral_alessW_mul_laplacian (hq₁ : IsPot R q₁) (hq₂ : IsPot R q₂)
    (hu₁ : IsVWSol q₁ u₁) (hu₂ : IsVWSol q₂ u₂)
    (hext : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → u₂ x = u₁ x) {φ : R3 → ℂ}
    (hφ : IsTest φ) :
    ∫ x, alessW R u₁ u₂ x * (-Δ φ x) = ∫ x, alessF R q₁ q₂ u₁ u₂ x * φ x := by
  have hw := memLp_alessW (R := R) hu₁.1 hu₂.1
  have hF := memLp_alessF hq₁ hq₂ hu₁.1 hu₂.1
  have hLm : MemLp (fun x => -Δ φ x) (6 / 5) volume :=
    (hφ.laplacian.1.neg).memLp_of_hasCompactSupport hφ.laplacian.2.neg
  have I1 := integrable_mul_of_memLp (p := 6) (p' := 6 / 5) hw hLm
  have I2 := integrable_mul_of_memLp (p := 6 / 5) (p' := 6) hF (hφ.memLp 6)
  have J1 := hφ.integrable_sol hq₁.1 hu₁.1
  have J2 := hφ.integrable_sol hq₂.1 hu₂.1
  rw [← sub_eq_zero, ← integral_sub I1 I2]
  have key : (fun x => alessW R u₁ u₂ x * (-Δ φ x) - alessF R q₁ q₂ u₁ u₂ x * φ x) =ᵐ[volume]
      fun x => u₂ x * (-Δ φ x + q₂ x * φ x) - u₁ x * (-Δ φ x + q₁ x * φ x) := by
    filter_upwards [hext, hq₁.2, hq₂.2] with x hx h1 h2
    by_cases hB : x ∈ Metric.closedBall (0 : R3) R
    · simp only [alessF, alessW, indicator_of_mem hB]; ring
    · rw [alessW_eq_zero hB, alessF_eq_zero hB, hx hB, h1 hB, h2 hB]; ring
  rw [integral_congr_ae key, integral_sub J2 J1, hu₁.2 φ hφ, hu₂.2 φ hφ, sub_zero]

theorem mollify_apply (n : ℕ) (f : R3 → ℂ) (x : R3) :
    mollify n f x = ∫ t, f t * moll n (x - t) := by
  rw [mollify, convolution_def]
  simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem isTest_moll_sub (n : ℕ) (x : R3) : IsTest fun t => moll n (x - t) :=
  ⟨(contDiff_moll n).comp (contDiff_const.sub contDiff_id),
    (hasCompactSupport_moll n).comp_homeomorph (Homeomorph.subLeft x)⟩

theorem isTest_mollify (n : ℕ) {w : R3 → ℂ} (hw : LocallyIntegrable w volume)
    (hwc : HasCompactSupport w) : IsTest (mollify n w) :=
  ⟨(hasCompactSupport_moll n).contDiff_convolution_right Lc hw (contDiff_moll n),
    hwc.convolution Lc (hasCompactSupport_moll n)⟩

/-- The mollified difference solves `-Δ (ρₙ ⋆ w) = ρₙ ⋆ F` pointwise. -/
theorem neg_laplacian_mollify_alessW (hq₁ : IsPot R q₁) (hq₂ : IsPot R q₂)
    (hu₁ : IsVWSol q₁ u₁) (hu₂ : IsVWSol q₂ u₂)
    (hext : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → u₂ x = u₁ x) (n : ℕ) (x : R3) :
    -Δ (mollify n (alessW R u₁ u₂)) x = mollify n (alessF R q₁ q₂ u₁ u₂) x := by
  have hwl : LocallyIntegrable (alessW R u₁ u₂) volume :=
    (memLp_alessW hu₁.1 hu₂.1).locallyIntegrable (by norm_num)
  have h2 : ContDiff ℝ 2 (moll n) := (contDiff_moll n).of_le (WithTop.coe_le_coe.2 le_top)
  rw [mollify, laplacian_convC hwl (hasCompactSupport_moll n) h2, convolution_def,
    mollify_apply, ← integral_alessW_mul_laplacian hq₁ hq₂ hu₁ hu₂ hext (isTest_moll_sub n x),
    ← integral_neg]
  congr 1; funext t
  rw [laplacian_reflect h2 x t]
  simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- **The weak Alessandrini identity for `L^{3/2}` potentials.** Let `q₁, q₂ ∈ L^{3/2}(ℝ³)` vanish
off `B = closedBall 0 R`, `u₁, u₂, v ∈ L⁶_loc` very weak solutions of `(-Δ + q₁) u₁ = 0`,
`(-Δ + q₂) u₂ = 0`, `(-Δ + q₂) v = 0`, and `u₂ = u₁` a.e. outside `B`. Then
`∫ (q₁ - q₂) u₁ v = 0`. No regularity beyond `L⁶_loc` is used: the proof mollifies
`w = 1_B (u₂ - u₁)` and passes to the limit in `L⁶` and `L^{6/5}`. -/
theorem integral_sub_mul_mul_eq_zero (hq₁ : IsPot R q₁) (hq₂ : IsPot R q₂)
    (hu₁ : IsVWSol q₁ u₁) (hu₂ : IsVWSol q₂ u₂)
    (hext : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → u₂ x = u₁ x)
    (hv : IsVWSol q₂ v) :
    ∫ x, (q₁ x - q₂ x) * u₁ x * v x = 0 := by
  obtain ⟨w, hwdef⟩ : ∃ w, w = alessW R u₁ u₂ := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F, F = alessF R q₁ q₂ u₁ u₂ := ⟨_, rfl⟩
  have hw : MemLp w 6 volume := hwdef ▸ memLp_alessW (R := R) hu₁.1 hu₂.1
  have hF : MemLp F (6 / 5) volume := hFdef ▸ memLp_alessF hq₁ hq₂ hu₁.1 hu₂.1
  have hw0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → w x = 0 := fun x hx => by
    rw [hwdef]; exact alessW_eq_zero hx
  have hF0 : ∀ x, x ∉ Metric.closedBall (0 : R3) R → F x = 0 := fun x hx => by
    rw [hFdef]; exact alessF_eq_zero hx
  have hwl : LocallyIntegrable w volume := hw.locallyIntegrable (by norm_num)
  have hFl : LocallyIntegrable F volume := hF.locallyIntegrable fact_one_le_sixFifths.out
  obtain ⟨a₁, ha₁def⟩ : ∃ a, a = (Metric.closedBall (0 : R3) (R + 1)).indicator v := ⟨_, rfl⟩
  have ha₁ : MemLp a₁ 6 volume := ha₁def ▸ hv.1.memLp_indicator (R + 1)
  obtain ⟨a₂, ha₂def⟩ : ∃ a : R3 → ℂ,
      a = fun x => q₂ x * (Metric.closedBall (0 : R3) R).indicator v x :=
    ⟨_, rfl⟩
  have ha₂ : MemLp a₂ (6 / 5) volume := ha₂def ▸ hq₂.1.mul (hv.1.memLp_indicator R)
  -- the equation for `v`, tested against `ρₙ ⋆ w`
  have hn : ∀ n, (∫ x, mollify n F x * a₁ x) + ∫ x, mollify n w x * a₂ x = 0 := by
    intro n
    have hT := isTest_mollify n hwl (hasCompactSupport_of_closedBall hw0)
    have e := hv.2 _ hT
    have hmF : Continuous (mollify n F) := continuous_mollify n hFl
    have hmFc : HasCompactSupport (mollify n F) :=
      (hasCompactSupport_of_closedBall hF0).convolution Lc (hasCompactSupport_moll n)
    have I1 := hv.1.integrable_mul hmF hmFc
    have I2 := hv.1.integrable_mul_pot hq₂.1 hT.1.continuous hT.2
    have key : ∀ x, -Δ (mollify n w) x = mollify n F x := fun x => by
      rw [hwdef, hFdef]; exact neg_laplacian_mollify_alessW hq₁ hq₂ hu₁ hu₂ hext n x
    simp_rw [key, mul_add] at e
    rw [integral_add I1 I2] at e
    have e1 : ∫ x, mollify n F x * a₁ x = ∫ x, v x * mollify n F x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Metric.closedBall (0 : R3) (R + 1)
      · simp only [ha₁def, indicator_of_mem hx]; ring
      · simp [ha₁def, indicator_of_notMem hx, mollify_eq_zero_of_support hF0 n hx]
    have e2 : ∫ x, mollify n w x * a₂ x = ∫ x, v x * (q₂ x * mollify n w x) := by
      refine integral_congr_ae ?_
      filter_upwards [hq₂.2] with x hx
      by_cases hB : x ∈ Metric.closedBall (0 : R3) R
      · simp only [ha₂def, indicator_of_mem hB]; ring
      · simp [ha₂def, hx hB]
    linear_combination e1 + e2 + e
  have hlim := (tendsto_integral_mollify_mul (p := 6 / 5) (p' := 6) fact_one_le_sixFifths.out
    (ENNReal.div_ne_top (by simp) (by simp)) hF ha₁).add
      (tendsto_integral_mollify_mul (p := 6) (p' := 6 / 5)
      (by norm_num) (by norm_num) hw ha₂)
  have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hn n).symm) hlim
  have I1 := integrable_mul_of_memLp (p := 6 / 5) (p' := 6) hF ha₁
  have I2 := integrable_mul_of_memLp (p := 6) (p' := 6 / 5) hw ha₂
  rw [← integral_add I1 I2] at h0
  rw [h0]
  refine integral_congr_ae ?_
  filter_upwards [hq₁.2, hq₂.2] with x h1 h2
  by_cases hB : x ∈ Metric.closedBall (0 : R3) R
  · have hB' : x ∈ Metric.closedBall (0 : R3) (R + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hB
    simp only [ha₁def, ha₂def, hFdef, hwdef, alessF, alessW, indicator_of_mem hB,
      indicator_of_mem hB']; ring
  · simp [h1 hB, h2 hB, hF0 x hB, hw0 x hB, ha₂def]

end Alessandrini

end MathlibExt.Analysis.Scattering.LpPotentialCalderon3D

end
