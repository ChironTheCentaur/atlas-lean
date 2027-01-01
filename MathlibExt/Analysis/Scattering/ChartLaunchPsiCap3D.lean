/-
Copyright (c) 2027 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ChartLaunchPsiParam3D
public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-!
# The launch maps of the polar cap charts, with constants uniform over the chart parameters
(tensor rigidity, 1b, part 3)

The kernel box of the tensor line lives in each chart's own cap coordinates
(`l2div/RULING_C2_BOXCOORD.md`, option (b')), so each chart's launch map is `exp⁻¹` of
`pullMetric O r d η G`, the class metric `G` pulled back by the polar map `Ψ O r d η`. This file
makes the chart metrics ONE family over the parameter space `CapParam = (E3 →L[ℝ] E3) × ℝ³`:

* `capΨ (A, r, d, η) = A ∘ capBase r d η`, with `capBase = Ψ` at `O = id`, so
  `capΨ (O, r, d, η) = Ψ O r d η` (`capΨ_capParam`) and
  `slice (capMetric G) (capParam O r d η) = pullMetric O r d η G` (`slice_capMetric`).
* `contDiff_capMetric`: jointly `Cⁿ` in `(A, r, d, η, w)` when `G` is `Cⁿ` (the polar map is
  jointly `C^∞`).
* `capMetric_pos`: positive definite wherever `A` is invertible and `s₀ = (1 + d) r - η > 0`, an
  open set (`isOpen_capU`).
* `isCompact_capK`: the orthogonal maps times `[rlo, rhi] × [dlo, dhi] × [0, η₁]` are compact, and
  lie in that open set when `η₁ < (1 + dlo) rlo` (`capK_subset`).

`exists_capLaunchPsi` then applies `ChartLaunchPsiParam3D.exists_paramLaunchPsi`: ONE
`ε₁, ρψ, M₂, M₃` for every rotation `O`, level `r ∈ [rlo, rhi]`, `d ∈ [dlo, dhi]` and height `η ∈ [0, η₁]`.

No novelty is claimed.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal ContDiff
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.ChartLaunchPsi3D
open MathlibExt.Analysis.Scattering.ChartLaunchPsiParam3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D

namespace MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The chart parameters `(A, r, d, η)`; the charts of the class have `A` orthogonal. -/
abbrev CapParam := (E3 →L[ℝ] E3) × (ℝ × (ℝ × ℝ))

/-- The polar map at `O = id`: `capBase r d η w = -(d r) e₀ + ρ(w₀) û(y)`. -/
noncomputable def capBase (r d η : ℝ) (w : E3) : E3 := -(d * r) • e 0 + ρc r d η w • uhat w

/-- The polar map of the parameter `(A, r, d, η)`: `A ∘ capBase r d η`. -/
noncomputable def capΨ (l : CapParam) (w : E3) : E3 := l.1 (capBase l.2.1 l.2.2.1 l.2.2.2 w)

/-- The family of chart metrics `(l, w) ↦ (capΨ l)^* G` at `w`. -/
noncomputable def capMetric (G : Form3D) (q : CapParam × E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip (fderiv ℝ (capΨ q.1) q.2)).comp
    ((G (capΨ q.1 q.2)).comp (fderiv ℝ (capΨ q.1) q.2))

/-- The parameter of the chart `(O, r, d, η)`. -/
noncomputable def capParam (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) : CapParam :=
  ((O.toContinuousLinearEquiv : E3 →L[ℝ] E3), (r, (d, η)))

lemma capBase_eq (r d η : ℝ) : capBase r d η = Ψ (LinearIsometryEquiv.refl ℝ E3) r d η := by
  funext w
  simp [capBase, Ψ, x₀, smul_smul, mul_comm]

lemma capΨ_capParam (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) : capΨ (capParam O r d η) = Ψ O r d η := by
  funext w
  simp [capΨ, capParam, capBase, Ψ, x₀, smul_smul, mul_comm, map_add, map_smul, map_neg]

/-- **The family at the chart `(O, r, d, η)` is that chart's metric.** -/
theorem slice_capMetric (G : Form3D) (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) :
    slice (capMetric G) (capParam O r d η) = pullMetric O r d η G := by
  funext w
  simp only [slice, capMetric, pullMetric, capΨ_capParam]

/-! ## Joint smoothness -/

lemma contDiff_capBase {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : (ℝ × (ℝ × ℝ)) × E3 => capBase z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have hr : ContDiff ℝ n (fun z : (ℝ × (ℝ × ℝ)) × E3 => z.1.1) := contDiff_fst.fst
  have hd : ContDiff ℝ n (fun z : (ℝ × (ℝ × ℝ)) × E3 => z.1.2.1) := contDiff_fst.snd.fst
  have hη : ContDiff ℝ n (fun z : (ℝ × (ℝ × ℝ)) × E3 => z.1.2.2) := contDiff_fst.snd.snd
  have h1 : ContDiff ℝ n (fun z : (ℝ × (ℝ × ℝ)) × E3 => -(z.1.2.1 * z.1.1) • e 0) :=
    (hd.mul hr).neg.smul contDiff_const
  have h2 : ContDiff ℝ n (fun z : (ℝ × (ℝ × ℝ)) × E3 =>
      (((1 + z.1.2.1) * z.1.1 - z.1.2.2) * Real.exp (z.2 0)) • uhat z.2) :=
    (((contDiff_const.add hd).mul hr).sub hη |>.mul (contDiff_exp0.comp contDiff_snd)).smul
      (contDiff_uhat.comp contDiff_snd)
  have e : (fun z : (ℝ × (ℝ × ℝ)) × E3 => capBase z.1.1 z.1.2.1 z.1.2.2 z.2) =
      fun z => -(z.1.2.1 * z.1.1) • e 0 +
        (((1 + z.1.2.1) * z.1.1 - z.1.2.2) * Real.exp (z.2 0)) • uhat z.2 := by
    funext z; simp [capBase, ρc, s₀]
  rw [e]
  exact h1.add h2

lemma contDiff_capΨ {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : CapParam × E3 => capΨ q.1 q.2) :=
  contDiff_fst.fst.clm_apply
    (contDiff_capBase.comp (contDiff_fst.snd.prodMk contDiff_snd))

lemma contDiff_capD {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : CapParam × E3 => fderiv ℝ (capΨ q.1) q.2) := by
  have hf : ContDiff ℝ (n + 1) (Function.uncurry fun (q : CapParam × E3) (w : E3) => capΨ q.1 w) :=
    contDiff_capΨ.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ContDiff.fderiv (f := fun (q : CapParam × E3) (w : E3) => capΨ q.1 w) (g := fun q => q.2)
    hf contDiff_snd le_rfl

set_option maxSynthPendingDepth 2 in
/-- **The chart-metric family is jointly `Cⁿ`** in `(A, r, d, η, w)` when `G` is `Cⁿ`. -/
theorem contDiff_capMetric {n : WithTop ℕ∞} {G : Form3D} (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (capMetric G) :=
  ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip.contDiff.comp contDiff_capD).clm_comp
    ((hG.comp contDiff_capΨ).clm_comp contDiff_capD)

/-! ## Positivity on an open set of parameters -/

/-- The open set of parameters: `A` invertible and `s₀ > 0`. -/
def capU : Set CapParam := {l | IsUnit l.1 ∧ 0 < s₀ l.2.1 l.2.2.1 l.2.2.2}

set_option synthInstance.maxHeartbeats 200000 in
-- `Units.isOpen` needs `HasSummableGeomSeries (E3 →L[ℝ] E3)`, found only past the default limit.
lemma isOpen_capU : IsOpen capU := by
  have h1 : IsOpen (Prod.fst ⁻¹' {x : E3 →L[ℝ] E3 | IsUnit x} : Set CapParam) :=
    (Units.isOpen (R := E3 →L[ℝ] E3)).preimage
      (continuous_fst (X := E3 →L[ℝ] E3) (Y := ℝ × (ℝ × ℝ)))
  have h2 : IsOpen {l : CapParam | 0 < (1 + l.2.2.1) * l.2.1 - l.2.2.2} :=
    isOpen_lt continuous_const (by fun_prop)
  exact h1.inter h2

lemma fderiv_capΨ (l : CapParam) (w : E3) :
    fderiv ℝ (capΨ l) w = l.1.comp (fderiv ℝ (capBase l.2.1 l.2.2.1 l.2.2.2) w) := by
  have hb : DifferentiableAt ℝ (capBase l.2.1 l.2.2.1 l.2.2.2) w := by
    rw [capBase_eq]; exact (contDiff_Ψ (n := 1)).differentiable one_ne_zero w
  exact (l.1.hasFDerivAt.comp w hb.hasFDerivAt).fderiv

/-- **The chart-metric family is positive definite on `capU`.** -/
theorem capMetric_pos {G : Form3D} (hGc : ∀ z, IsCoercive (G z)) {l : CapParam} (hl : l ∈ capU)
    (w : E3) {a : E3} (ha : a ≠ 0) : 0 < capMetric G (l, w) a a := by
  have hb : fderiv ℝ (capBase l.2.1 l.2.2.1 l.2.2.2) w a ≠ 0 := by
    intro h
    rw [capBase_eq] at h
    exact ha (fderiv_Ψ_injective hl.2 w h)
  have hinj : Function.Injective l.1 := (ContinuousLinearMap.isUnit_iff_bijective.1 hl.1).1
  have hD : fderiv ℝ (capΨ l) w a ≠ 0 := by
    rw [fderiv_capΨ, ContinuousLinearMap.comp_apply]
    exact fun h => hb (hinj (h.trans (map_zero l.1).symm))
  obtain ⟨C, hC, hCG⟩ := hGc (capΨ l w)
  change 0 < G (capΨ l w) (fderiv ℝ (capΨ l) w a) (fderiv ℝ (capΨ l) w a)
  refine lt_of_lt_of_le ?_ (hCG _)
  have := norm_pos_iff.2 hD
  positivity

/-! ## The compact set of class parameters -/

/-- Orthogonal maps times `[rlo, rhi] × [dlo, dhi] × [0, η₁]`. -/
def capK (rlo rhi dlo dhi η₁ : ℝ) : Set CapParam :=
  {A : E3 →L[ℝ] E3 | ∀ v, ‖A v‖ = ‖v‖} ×ˢ (Icc rlo rhi ×ˢ (Icc dlo dhi ×ˢ Icc 0 η₁))

lemma isCompact_capK (rlo rhi dlo dhi η₁ : ℝ) : IsCompact (capK rlo rhi dlo dhi η₁) := by
  refine IsCompact.prod ?_ (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : {A : E3 →L[ℝ] E3 | ∀ v, ‖A v‖ = ‖v‖} = ⋂ v : E3, {A | ‖A v‖ = ‖v‖} := by
      ext A; simp
    rw [this]
    exact isClosed_iInter fun v =>
      isClosed_eq ((ContinuousLinearMap.apply ℝ E3 v).continuous.norm) continuous_const
  · refine (isBounded_closedBall (x := (0 : E3 →L[ℝ] E3)) (r := 1)).subset fun A hA => ?_
    rw [mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [hA v, one_mul]

lemma capK_subset {rlo rhi dlo dhi η₁ : ℝ} (hr : 0 < rlo) (hd : 0 ≤ dlo)
    (hη₁ : η₁ < (1 + dlo) * rlo) : capK rlo rhi dlo dhi η₁ ⊆ capU := by
  rintro ⟨A, r, d, η⟩ ⟨hA, ⟨hr1, -⟩, ⟨hd1, -⟩, ⟨-, hη⟩⟩
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective A := fun u v h => by
      have : ‖A (u - v)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
      rw [hA, norm_eq_zero, sub_eq_zero] at this
      exact this
    have hsurj : Function.Surjective A :=
      (LinearMap.injective_iff_surjective (f := (A : E3 →ₗ[ℝ] E3))).1 hinj
    exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, hsurj⟩
  · change 0 < (1 + d) * r - η
    have : (1 + dlo) * rlo ≤ (1 + d) * r :=
      mul_le_mul (by linarith) hr1 hr.le (by linarith)
    linarith

lemma capParam_mem {rlo rhi dlo dhi η₁ : ℝ} (O : E3 ≃ₗᵢ[ℝ] E3) {r d η : ℝ}
    (hr : r ∈ Icc rlo rhi) (hd : d ∈ Icc dlo dhi) (hη : η ∈ Icc 0 η₁) :
    capParam O r d η ∈ capK rlo rhi dlo dhi η₁ :=
  ⟨fun v => O.norm_map v, hr, hd, hη⟩

/-! ## The package for the charts -/

/-- **The launch maps of the polar cap charts, with constants uniform over the chart parameters.**
Let the class metric `G` be `C⁴` and coercive at every point, `0 < rlo`, `0 ≤ dlo` and
`η₁ < (1 + dlo) rlo`, and `ρ ≥ 0`. There are geodesic families `φ` and ONE set of constants
`ε, ε₁, ρψ, M₂, M₃` such that for every rotation `O` and every `r ∈ [rlo, rhi]`, `d ∈ [dlo, dhi]`,
`η ∈ [0, η₁]`, with `g = pullMetric O r d η G` (the chart metric in the chart's own coordinates)
and `ψ = launchPsi g (φ (capParam O r d η)) ε₁`, every conclusion of
`ChartLaunchPsi3D.exists_chartLaunchPsi` holds. -/
theorem exists_capLaunchPsi {G : Form3D} (hG4 : ContDiff ℝ 4 G) (hGc : ∀ z, IsCoercive (G z))
    {rlo rhi dlo dhi η₁ ρ : ℝ} (hr : 0 < rlo) (hd : 0 ≤ dlo) (hη₁ : η₁ < (1 + dlo) * rlo)
    (hρ : 0 ≤ ρ) :
    ∃ (φ : CapParam → E3 × E3 → ℝ → E3 × E3) (ε ε₁ ρψ M₂ M₃ : ℝ),
      0 < ε₁ ∧ ε₁ ≤ ε / 2 ∧ 0 < ρψ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ), r ∈ Icc rlo rhi → d ∈ Icc dlo dhi → η ∈ Icc 0 η₁ →
      (∃ C S, IsGeodesicFamily (pullMetric O r d η G) univ C S (1 / 2) 2
        (φ (capParam O r d η)) (launchP ρ ε)) ∧
      (∀ x : E3, ‖x‖ < ρ + 1 →
        launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁ (x, x) = 0 ∧
        (∀ v : E3, fderiv ℝ (launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁) (x, x)
          ((0 : E3), v) = v) ∧
        (∀ k : E3, fderiv ℝ (launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁) (x, x)
          (k, k) = 0) ∧
        (∀ k v : E3, fderiv ℝ (fderiv ℝ
          (launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁)) (x, x) (k, k)
          ((0 : E3), v) = 0)) ∧
      (∀ x y : E3, ‖x‖ ≤ ρ → ‖y - x‖ ≤ ρψ →
        ContDiffAt ℝ 3 (launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁) (x, y) ∧
        ‖iteratedFDeriv ℝ 2
          (launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁) (x, y)‖ ≤ M₂ ∧
        ‖iteratedFDeriv ℝ 3
          (launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁) (x, y)‖ ≤ M₃ ∧
        ‖launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁ (x, y)‖ < ε₁ ∧
        expMap (pullMetric O r d η G) (φ (capParam O r d η))
          (x, launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁ (x, y)) = y) ∧
      (∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ < ε₁ →
        (φ (capParam O r d η) (x, w) 1).1 =
          expMap (pullMetric O r d η G) (φ (capParam O r d η)) (x, w) ∧
        launchPsi (pullMetric O r d η G) (φ (capParam O r d η)) ε₁
          (x, expMap (pullMetric O r d η G) (φ (capParam O r d η)) (x, w)) = w) := by
  have hco : ∀ l ∈ capU, ∀ x, IsCoercive (capMetric G (l, x)) := fun l hl x =>
    isCoercive_of_pos fun a ha => capMetric_pos hGc hl x ha
  obtain ⟨φ, ε, ε₁, ρψ, M₂, M₃, h1, h2, h3, h4, h5, h⟩ :=
    exists_paramLaunchPsi isOpen_capU (contDiff_capMetric hG4).contDiffOn hco
      (isCompact_capK rlo rhi dlo dhi η₁) (capK_subset hr hd hη₁) hρ
  refine ⟨φ, ε, ε₁, ρψ, M₂, M₃, h1, h2, h3, h4, h5, fun O r d η hr' hd' hη' => ?_⟩
  have := h _ (capParam_mem O hr' hd' hη')
  rwa [slice_capMetric] at this

end MathlibExt.Analysis.Scattering.ChartLaunchPsiCap3D
