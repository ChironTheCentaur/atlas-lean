/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
public import MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D

/-!
# AH91-F rung 1: full-data uniqueness on the glued domain from CGO-product orthogonality

`TinyPatchWedgeSphereCalderon3D` (AH91) leaves `FullDataStep` (full-data uniqueness for the
Schrödinger operator `Δ - r` on the glued domain `G = D ∪ ∂B_ρ(c) ∪ K(D)`) as a named
hypothesis. This file reduces it to **orthogonality of products of CGO solutions on `G`**, the
output of the Alessandrini identity, and closes the reduction with the Sylvester–Uhlmann
completeness theorem `CGOProductsCompleteness3D.eq_zero_of_cgoProducts_orthogonal`.

## PDE convention

`CGOProductsCompleteness3D` is set up for the Helmholtz/Faddeev equation
`Δu + k² (1 + η) u = 0` on `X`, with `η ∈ L^∞(X)` arbitrary (no smallness). At `k = 1` and
`η = -1 - r` this is exactly `Δu = r u` on `X`; this file uses that choice (`schrEta`). The
completeness theorem is applied to `f = r₁ - r₂`, the Alessandrini integrand.

## Main results

* `gluedDomain_subset_closedBall`, `measurableSet_gluedDomain`: `G` is a bounded measurable set,
  so it is an admissible scatterer support `X ⊆ closedBall 0 R`.
* `isOpen_gluedOpen`, `mem_gluedOpen_of_mem`: `G` off the sphere is the open set
  `D ∪ K(D)`.
* `GluedRegular`, `toLInf`, `schrEta`: potentials that are measurable, bounded on `G` and
  continuous on `G` off the sphere, and their `L^∞(G)` classes.
* `AlessandriniOnGlued` (named hypothesis = rung 2): equal full data on `G` give orthogonality
  of `r₁ - r₂` to the CGO products of the two potentials.
* `fullDataStepReg_of_alessandrini`: **rung 1.** `AlessandriniOnGlued` implies full-data
  uniqueness on `G` off the sphere, for regular potentials (`FullDataStepReg`).
* `AlessandriniFourierOnGlued`, `fullDataStepReg_of_alessandriniFourier`: the same reduction from
  the Fourier form `𝓕(1_G (r₁ - r₂)) = 0` (the output of a quasimode route), via
  `eq_zero_of_fourier_contrastExt`.
* `alessandriniOnGlued_consistent`: the named hypothesis is satisfiable, so the reduction is not
  vacuous.
* `fullDataStep_of_alessandrini`: when the full-data map only sees regular potentials (both
  sides of a data equality are regular), the original `FullDataStep` of AH91 follows.
* `gluedRegular_kelvinGlue_wedgeExtend` (rung 1b): the Kelvin-glued even extension of a
  continuous, globally bounded potential is regular on `G`; hence
  `tiny_patch_wedge_sphere_calderon_3D_of_alessandrini_continuous`, the AH91 capstone from steps
  1-3 and `AlessandriniOnGlued` alone, for continuous bounded potentials.

## Honest scope

`AlessandriniOnGlued` is rung 2: the Alessandrini identity `∫_G (r₁ - r₂) u₁ u₂ = 0` for the
box-chart CGO waves of `CGOProductsCompleteness3D` needs the weak `H¹` layer on `G` and the
identification of those torus-chart waves with weak solutions of `Δu = r u` in `G`. Neither is
done here. Uniqueness is pointwise only off the sphere `∂B_ρ(c)` (the glued potential may jump
there) and uses continuity on `D ∪ K(D)`; for merely bounded potentials the conclusion is the
a.e. statement `toLInf h₁ = toLInf h₂` (`toLInf_eq_of_alessandrini`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.GluedDomainFullDataCalderon3D

open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
open MathlibExt.Analysis.Scattering.WedgeSphereNotchGeometry3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (LInfR3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D (contrastExt)

variable {L ρ : ℝ} {c : R3}

/-! ## Section 1 — Geometry of the glued domain -/

lemma abs_coord_lt_of_mem_doubled {x : R3} (hx : x ∈ doubledNotchedBox L ρ c) (i : Fin 3) :
    |x i| < 3 * L / 2 := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, -⟩ := hx
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    rw [abs_lt] <;> constructor <;> linarith

lemma pos_of_mem_doubled {x : R3} (hx : x ∈ doubledNotchedBox L ρ c) : 0 < L := by
  have := hx.1; linarith [this.1, this.2]

lemma norm_le_of_mem_doubled {x : R3} (hx : x ∈ doubledNotchedBox L ρ c) : ‖x‖ ≤ 3 * L := by
  have hL := pos_of_mem_doubled hx
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have h : ∀ i, ‖x i‖ ^ 2 ≤ (3 * L / 2) ^ 2 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    have := abs_coord_lt_of_mem_doubled hx i
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, (3 * L / 2) ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = 3 * (3 * L / 2) ^ 2 := by simp
    _ ≤ (3 * L) ^ 2 := by nlinarith

/-- An explicit radius with `G ⊆ closedBall 0 (gluedRadius L ρ c)`. -/
def gluedRadius (L ρ : ℝ) (c : R3) : ℝ := 2 * ‖c‖ + 3 * |L| + |ρ| + 1

lemma gluedRadius_pos (L ρ : ℝ) (c : R3) : 0 < gluedRadius L ρ c := by
  unfold gluedRadius; positivity

/-- The CGO box side used on `G`. -/
def gluedBox (L ρ : ℝ) (c : R3) : ℝ := 2 * gluedRadius L ρ c + 1

lemma two_mul_gluedRadius_lt (L ρ : ℝ) (c : R3) : 2 * gluedRadius L ρ c < gluedBox L ρ c := by
  unfold gluedBox; linarith

/-- Points of the Kelvin image `K(D)` lie strictly inside the ball. -/
lemma norm_sub_lt_of_kelvin_mem (hρ : 0 < ρ) {x : R3} (hxc : x ≠ c)
    (hK : kelvin c ρ x ∈ doubledNotchedBox L ρ c) : ‖x - c‖ < ρ := by
  have hr : ρ < ‖kelvin c ρ x - c‖ := hK.2.2.2
  rw [norm_kelvin_sub hxc] at hr
  have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  rw [lt_div_iff₀ hpos] at hr
  nlinarith

theorem gluedDomain_subset_closedBall (hρ : 0 < ρ) :
    gluedDomain L ρ c ⊆ Metric.closedBall (0 : R3) (gluedRadius L ρ c) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  have hxc : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by
    calc ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
  unfold gluedRadius
  rcases hx with hD | hS | ⟨hne, hK⟩
  · have := norm_le_of_mem_doubled hD
    have hL := pos_of_mem_doubled hD
    rw [abs_of_pos hL]; linarith [abs_nonneg ρ]
  · rw [hS] at hxc; rw [abs_of_pos hρ]; linarith [abs_nonneg L]
  · have := norm_sub_lt_of_kelvin_mem hρ hne hK
    rw [abs_of_pos hρ]; linarith [abs_nonneg L]

lemma isOpen_doubledNotchedBox (L ρ : ℝ) (c : R3) : IsOpen (doubledNotchedBox L ρ c) := by
  have hp : ∀ i : Fin 3, Continuous fun x : R3 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hn : Continuous fun x : R3 => ‖x - c‖ := by fun_prop
  have e : doubledNotchedBox L ρ c =
      ({x : R3 | -L / 2 < x 0} ∩ {x | x 0 < L / 2}) ∩
      (({x : R3 | -3 * L / 2 < x 1} ∩ {x | x 1 < L / 2}) ∩
      (({x : R3 | -3 * L / 2 < x 2} ∩ {x | x 2 < L / 2}) ∩ {x | ρ < ‖x - c‖})) := by
    ext x; simp only [doubledNotchedBox, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [e]
  exact ((isOpen_lt continuous_const (hp 0)).inter (isOpen_lt (hp 0) continuous_const)).inter
    (((isOpen_lt continuous_const (hp 1)).inter (isOpen_lt (hp 1) continuous_const)).inter
    (((isOpen_lt continuous_const (hp 2)).inter (isOpen_lt (hp 2) continuous_const)).inter
    (isOpen_lt continuous_const hn)))

lemma continuousOn_kelvin (ρ : ℝ) (c : R3) : ContinuousOn (kelvin c ρ) {c}ᶜ := by
  intro x hx
  have hne : ‖x - c‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
  unfold kelvin
  exact (continuousAt_const.add (((continuousAt_const.div
    ((continuous_id.sub continuous_const).norm.pow 2).continuousAt hne)).smul
    (continuous_id.sub continuous_const).continuousAt)).continuousWithinAt

lemma measurable_kelvin (ρ : ℝ) (c : R3) : Measurable (kelvin c ρ) := by
  unfold kelvin; fun_prop

/-- `G` off the sphere: `D ∪ K(D)`. -/
def gluedOpen (L ρ : ℝ) (c : R3) : Set R3 :=
  doubledNotchedBox L ρ c ∪ ({c}ᶜ ∩ kelvin c ρ ⁻¹' doubledNotchedBox L ρ c)

theorem isOpen_gluedOpen (L ρ : ℝ) (c : R3) : IsOpen (gluedOpen L ρ c) :=
  (isOpen_doubledNotchedBox L ρ c).union
    ((continuousOn_kelvin ρ c).isOpen_inter_preimage isOpen_compl_singleton
      (isOpen_doubledNotchedBox L ρ c))

lemma gluedOpen_subset : gluedOpen L ρ c ⊆ gluedDomain L ρ c := by
  rintro x (hx | ⟨hne, hK⟩)
  · exact Or.inl hx
  · exact Or.inr (Or.inr ⟨hne, hK⟩)

theorem mem_gluedOpen_of_mem {x : R3} (hx : x ∈ gluedDomain L ρ c) (hs : ‖x - c‖ ≠ ρ) :
    x ∈ gluedOpen L ρ c := by
  rcases hx with hD | hS | ⟨hne, hK⟩
  · exact Or.inl hD
  · exact absurd hS hs
  · exact Or.inr ⟨hne, hK⟩

theorem measurableSet_gluedDomain (L ρ : ℝ) (c : R3) : MeasurableSet (gluedDomain L ρ c) := by
  have hD := (isOpen_doubledNotchedBox L ρ c).measurableSet
  have hS : MeasurableSet {x : R3 | ‖x - c‖ = ρ} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hK : MeasurableSet ({c}ᶜ ∩ kelvin c ρ ⁻¹' doubledNotchedBox L ρ c) :=
    (measurableSet_singleton c).compl.inter (measurable_kelvin ρ c hD)
  refine (hD.union (hS.union hK)).congr ?_
  ext x; simp [gluedDomain]

/-! ## Section 2 — Regular potentials and their `L^∞(G)` classes -/

/-- A potential on the glued domain that is measurable, bounded on `G`, and continuous on `G`
off the sphere (it may jump across `∂B_ρ(c)`). -/
structure GluedRegular (L ρ : ℝ) (c : R3) (r : R3 → ℝ) : Prop where
  measurable : Measurable r
  bounded : ∃ M : ℝ, ∀ x ∈ gluedDomain L ρ c, |r x| ≤ M
  continuousOn : ContinuousOn r (gluedOpen L ρ c)

lemma GluedRegular.memLp {r : R3 → ℝ} (h : GluedRegular L ρ c r) (a b : ℂ) :
    MemLp (fun x => a * (r x : ℂ) + b) ⊤ ((volume : Measure R3).restrict (gluedDomain L ρ c)) := by
  obtain ⟨M, hM⟩ := h.bounded
  refine memLp_top_of_bound ?_ (‖a‖ * M + ‖b‖) ?_
  · exact (measurable_const.mul (Complex.measurable_ofReal.comp h.measurable)).add
      measurable_const |>.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_gluedDomain L ρ c)] with x hx
    calc ‖a * (r x : ℂ) + b‖ ≤ ‖a‖ * |r x| + ‖b‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖a‖ * M + ‖b‖ := by gcongr; exact hM x hx

/-- The `L^∞(G)` class of a regular potential. -/
def toLInf {r : R3 → ℝ} (h : GluedRegular L ρ c r) : LInfR3 (gluedDomain L ρ c) :=
  (h.memLp 1 0).toLp _

/-- The Faddeev contrast `η = -1 - r` (at `k = 1`, `Δu + (1 + η) u = 0` is `Δu = r u`). -/
def schrEta {r : R3 → ℝ} (h : GluedRegular L ρ c r) : LInfR3 (gluedDomain L ρ c) :=
  (h.memLp (-1) (-1)).toLp _

lemma schrEta_ae {r : R3 → ℝ} (h : GluedRegular L ρ c r) :
    (schrEta h : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict (gluedDomain L ρ c)]
      fun x => -(r x : ℂ) - 1 := by
  filter_upwards [(h.memLp (-1) (-1)).coeFn_toLp] with x hx
  rw [schrEta, hx]; ring

/-- **Convention check.** At `k = 1` the Faddeev zeroth-order coefficient `k² (1 + η)` of
`Δu + k² (1 + η) u = 0` equals `-r` a.e. on `G` for `η = schrEta`, so the CGO waves of
`schrEta h` solve the Schrödinger equation `Δu = r u` there. -/
theorem faddeev_coeff_schrEta {r : R3 → ℝ} (h : GluedRegular L ρ c r) :
    (fun x => ((1 : ℝ) ^ 2 : ℂ) * (1 + (schrEta h : R3 → ℂ) x)) =ᵐ[(volume : Measure R3).restrict
      (gluedDomain L ρ c)] fun x => -(r x : ℂ) := by
  filter_upwards [schrEta_ae h] with x hx
  rw [hx]; push_cast; ring

lemma toLInf_ae {r : R3 → ℝ} (h : GluedRegular L ρ c r) :
    (toLInf h : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict (gluedDomain L ρ c)]
      fun x => (r x : ℂ) := by
  filter_upwards [(h.memLp 1 0).coeFn_toLp] with x hx
  simpa [toLInf] using hx

/-! ## Section 3 — The named Alessandrini step and the reduction -/

/-- **Rung 2 (named hypothesis): Alessandrini identity on `G`.** Equal full data of two regular
potentials make `r₁ - r₂` orthogonal on `G` to the products `u₂ u₁` of the `-ζ₁`-CGO waves of
`Δ - r₂` and the `ζ₂`-CGO waves of `Δ - r₁` (Faddeev convention `k = 1`, `η = -1 - r`), for every
`ξ` and all large `s`. -/
def AlessandriniOnGlued (I : AH91DataInterface L ρ c) : Prop :=
  ∀ (r₁ r₂ : R3 → ℝ) (h₁ : GluedRegular L ρ c r₁) (h₂ : GluedRegular L ρ c r₂),
    I.fullWP r₁ → I.fullWP r₂ → I.fullData r₁ = I.fullData r₂ →
    ∀ ξ : R3, ∀ᶠ s in atTop,
      cgoProductPairing (measurableSet_gluedDomain L ρ c) (gluedRadius_pos L ρ c) 1
        (schrEta h₁) (schrEta h₂) (toLInf h₁ - toLInf h₂) ξ s (two_mul_gluedRadius_lt L ρ c) = 0

/-- Full-data uniqueness on `G` off the sphere, for regular potentials. -/
def FullDataStepReg (I : AH91DataInterface L ρ c) : Prop :=
  ∀ r₁ r₂ : R3 → ℝ, GluedRegular L ρ c r₁ → GluedRegular L ρ c r₂ →
    I.fullWP r₁ → I.fullWP r₂ → I.fullData r₁ = I.fullData r₂ →
    ∀ x ∈ gluedDomain L ρ c, ‖x - c‖ ≠ ρ → r₁ x = r₂ x

/-- The `L^∞(G)` classes agree under the Alessandrini step (a.e. uniqueness on `G`, no
continuity used). -/
theorem toLInf_eq_of_alessandrini (hρ : 0 < ρ) {I : AH91DataInterface L ρ c}
    (hA : AlessandriniOnGlued I) {r₁ r₂ : R3 → ℝ} (h₁ : GluedRegular L ρ c r₁)
    (h₂ : GluedRegular L ρ c r₂) (hw₁ : I.fullWP r₁) (hw₂ : I.fullWP r₂)
    (hd : I.fullData r₁ = I.fullData r₂) :
    toLInf h₁ = toLInf h₂ :=
  sub_eq_zero.mp <| eq_zero_of_cgoProducts_orthogonal (measurableSet_gluedDomain L ρ c)
    (gluedRadius_pos L ρ c) (gluedDomain_subset_closedBall hρ) 1 (schrEta h₁) (schrEta h₂) _
    (two_mul_gluedRadius_lt L ρ c) (hA r₁ r₂ h₁ h₂ hw₁ hw₂ hd)

/-- **AH91-F rung 1.** The Alessandrini step on `G` implies full-data uniqueness on `G` off the
sphere, via Sylvester–Uhlmann completeness of CGO products. -/
theorem fullDataStepReg_of_alessandrini (hρ : 0 < ρ) {I : AH91DataInterface L ρ c}
    (hA : AlessandriniOnGlued I) : FullDataStepReg I := by
  intro r₁ r₂ h₁ h₂ hw₁ hw₂ hd x hx hs
  have hEq := toLInf_eq_of_alessandrini hρ hA h₁ h₂ hw₁ hw₂ hd
  have hae : (fun y => (r₁ y : ℂ)) =ᵐ[(volume : Measure R3).restrict (gluedDomain L ρ c)]
      fun y => (r₂ y : ℂ) :=
    by have h := toLInf_ae h₁; rw [hEq] at h; exact h.symm.trans (toLInf_ae h₂)
  have hae' : r₁ =ᵐ[(volume : Measure R3).restrict (gluedOpen L ρ c)] r₂ := by
    have := ae_restrict_of_ae_restrict_of_subset gluedOpen_subset hae
    filter_upwards [this] with y hy
    exact_mod_cast hy
  exact Measure.eqOn_open_of_ae_eq hae' (isOpen_gluedOpen L ρ c) h₁.continuousOn
    h₂.continuousOn (mem_gluedOpen_of_mem hx hs)

/-- If every potential that is well-posed on `G` is regular (`fullWP` carries the regularity),
the original AH91 `FullDataStep` follows from the Alessandrini step. -/
theorem fullDataStep_of_alessandrini (hρ : 0 < ρ) {I : AH91DataInterface L ρ c}
    (hA : AlessandriniOnGlued I) (hreg : ∀ r : R3 → ℝ, I.fullWP r → GluedRegular L ρ c r) :
    FullDataStep I := fun r₁ r₂ hw₁ hw₂ hd =>
  fullDataStepReg_of_alessandrini hρ hA r₁ r₂ (hreg r₁ hw₁) (hreg r₂ hw₂) hw₁ hw₂ hd

/-- **Consistency.** `AlessandriniOnGlued` is satisfiable (by the interface whose full data set
is the potential itself), so the reduction is not vacuous. -/
theorem alessandriniOnGlued_consistent (L : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (c : R3) :
    ∃ I : AH91DataInterface L ρ c, AlessandriniOnGlued I := by
  refine ⟨⟨R3 → ℝ, fun q _ _ => {q}, R3 → ℝ, fun p => {p}, R3 → ℝ, fun r => {r},
    fun _ => True, fun _ => True, fun _ => True⟩, ?_⟩
  intro r₁ r₂ h₁ h₂ _ _ hd ξ
  have hr : r₁ = r₂ := Set.singleton_eq_singleton_iff.1 hd
  subst hr
  rw [sub_self]
  set X := gluedDomain L ρ c
  have hX := measurableSet_gluedDomain L ρ c
  have hF : FourierTransform.fourier (contrastExt X (0 : LInfR3 X))
      ((2 * Real.pi)⁻¹ • ξ) = 0 := by
    have h0 : contrastExt X (0 : LInfR3 X) =ᵐ[volume] 0 := by
      have := Lp.coeFn_zero ℂ ⊤ ((volume : Measure R3).restrict X)
      rw [EventuallyEq, ae_restrict_iff' hX] at this
      filter_upwards [this] with y hy
      by_cases hy' : y ∈ X
      · rw [contrastExt, Set.indicator_of_mem hy']; exact hy hy'
      · simp [contrastExt, Set.indicator_of_notMem hy']
    rw [Real.fourier_eq]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [h0] with y hy
    simp [hy]
  filter_upwards [eventually_gt_atTop 0,
    eventually_gt_atTop (gluedBox L ρ c * 1 ^ 2 * ‖schrEta h₁‖ / (2 * Real.pi))]
    with s hs hs₁
  have hb := norm_cgoProductPairing_sub_fourier_le hX (gluedRadius_pos L ρ c)
    (gluedDomain_subset_closedBall hρ) 1 (schrEta h₁) (schrEta h₁) 0 ξ hs
    (two_mul_gluedRadius_lt L ρ c) hs₁ hs₁
  rw [norm_zero, mul_zero, zero_mul, hF, sub_zero, norm_le_zero_iff] at hb
  exact hb

/-- **Rung 2, Fourier form (named hypothesis).** Equal full data of two regular potentials make
the Fourier transform of `1_G (r₁ - r₂)` vanish. This is what a quasimode route (as in
`CalderonEndToEndDtN3D.weak_dtn_to_fourier_3D_H1`) produces directly, without the torus
remainders of `cgoProductPairing`. -/
def AlessandriniFourierOnGlued (I : AH91DataInterface L ρ c) : Prop :=
  ∀ (r₁ r₂ : R3 → ℝ) (h₁ : GluedRegular L ρ c r₁) (h₂ : GluedRegular L ρ c r₂),
    I.fullWP r₁ → I.fullWP r₂ → I.fullData r₁ = I.fullData r₂ →
    ∀ ζ : R3, FourierTransform.fourier
      (contrastExt (gluedDomain L ρ c) (toLInf h₁ - toLInf h₂)) ζ = 0

/-- Fourier injectivity on `L^∞(G)`: a contrast on the bounded set `G` whose zero extension has
vanishing Fourier transform is `0`. -/
theorem eq_zero_of_fourier_contrastExt (hρ : 0 < ρ) (f : LInfR3 (gluedDomain L ρ c))
    (hF : ∀ ζ : R3, FourierTransform.fourier (contrastExt (gluedDomain L ρ c) f) ζ = 0) :
    f = 0 := by
  have hX := measurableSet_gluedDomain L ρ c
  have hR := gluedRadius_pos L ρ c
  have hXsub := gluedDomain_subset_closedBall (L := L) (c := c) hρ
  have h_int := FaddeevCGOInversion3D.integrable_contrastExt hX hR hXsub f
  have h_L2 := FaddeevCGOInversion3D.memLp_two_contrastExt hX hR hXsub f
  have hLp_fourier : (FourierTransform.fourier (h_L2.toLp (contrastExt (gluedDomain L ρ c) f)) :
      DiffractionTomographyConvergence.L2R 3) = 0 := by
    apply Lp.ext
    filter_upwards [NoisyFaddeevCGOInversion3D.fourier_ae_eq_L2_R3 h_int h_L2,
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with ζ h1 h2
    rw [h2, ← h1, hF ζ]
    rfl
  have hLp : h_L2.toLp (contrastExt (gluedDomain L ρ c) f) = 0 :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective (by rw [map_zero]; exact hLp_fourier)
  have hae : contrastExt (gluedDomain L ρ c) f =ᵐ[volume] 0 := by
    filter_upwards [h_L2.coeFn_toLp, Lp.ext_iff.mp hLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx1 hx2 hx3
    rw [← hx1, hx2, hx3]
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae (μ := (volume : Measure R3)) (s := gluedDomain L ρ c) hae,
    ae_restrict_mem hX,
    Lp.coeFn_zero ℂ ⊤ ((volume : Measure R3).restrict (gluedDomain L ρ c))] with x hx hxX h0
  rw [h0]
  simpa only [contrastExt, Set.indicator_of_mem hxX] using hx

/-- **Rung 1, Fourier form.** `AlessandriniFourierOnGlued` also implies full-data uniqueness on
`G` off the sphere, so rung 2 may target either named form. -/
theorem fullDataStepReg_of_alessandriniFourier (hρ : 0 < ρ) {I : AH91DataInterface L ρ c}
    (hA : AlessandriniFourierOnGlued I) : FullDataStepReg I := by
  intro r₁ r₂ h₁ h₂ hw₁ hw₂ hd x hx hs
  have hEq : toLInf h₁ = toLInf h₂ :=
    sub_eq_zero.mp (eq_zero_of_fourier_contrastExt hρ _ (hA r₁ r₂ h₁ h₂ hw₁ hw₂ hd))
  have hae : (fun y => (r₁ y : ℂ)) =ᵐ[(volume : Measure R3).restrict (gluedDomain L ρ c)]
      fun y => (r₂ y : ℂ) :=
    by have h := toLInf_ae h₁; rw [hEq] at h; exact h.symm.trans (toLInf_ae h₂)
  have hae' : r₁ =ᵐ[(volume : Measure R3).restrict (gluedOpen L ρ c)] r₂ := by
    have := ae_restrict_of_ae_restrict_of_subset gluedOpen_subset hae
    filter_upwards [this] with y hy
    exact_mod_cast hy
  exact Measure.eqOn_open_of_ae_eq hae' (isOpen_gluedOpen L ρ c) h₁.continuousOn
    h₂.continuousOn (mem_gluedOpen_of_mem hx hs)

/-! ## Section 4 — The AH91 capstone with step 4 replaced by the Alessandrini step -/

/-- **AH91 (CONDITIONAL on steps 1-3 and the Alessandrini step).** As
`tiny_patch_wedge_sphere_calderon_3D_conditional`, with `FullDataStep` discharged by rung 1:
only `AlessandriniOnGlued` remains of step 4, plus regularity (measurable, bounded on `G`,
continuous off the sphere) of the two glued potentials. -/
theorem tiny_patch_wedge_sphere_calderon_3D_of_alessandrini (hL : 0 < L) (hρ : 0 < ρ)
    (I : AH91DataInterface L ρ c) (hT : TinyPatchCollarStep I) (hW : WedgeLiftStep I)
    (hK : KelvinGlueStep I) (hA : AlessandriniOnGlued I) (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : I.localWP q₁) (hW₂ : I.localWP q₂)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hF₁ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₁)))
    (hF₂ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₂)))
    (hreg₁ : GluedRegular L ρ c (kelvinGlue ρ c (wedgeExtend L q₁)))
    (hreg₂ : GluedRegular L ρ c (kelvinGlue ρ c (wedgeExtend L q₂)))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : I.localData q₁ (accessibleBdry L ρ c ∩ VD) (accessibleBdry L ρ c ∩ VN) =
      I.localData q₂ (accessibleBdry L ρ c ∩ VD) (accessibleBdry L ρ c ∩ VN)) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x := by
  have h1 := hT hcl q₁ q₂ U VD VN hU hAU hcollar hW₁ hW₂ hVD hVN hDne hNne hdata
  have h2 := hW q₁ q₂ hW₁ hW₂ hO₁ hO₂ h1
  have h3 := hK _ _ hO₁ hO₂ hF₁ hF₂ h2
  have h4 := fullDataStepReg_of_alessandrini hρ hA _ _ hreg₁ hreg₂ hF₁ hF₂ h3
  refine eq_on_notchedCube_of_wedgeExtend_eq hL (fun x hx => ?_)
  have hx' := h4 x (mem_gluedDomain_of_mem_doubled hx) (ne_of_gt hx.2.2.2)
  rwa [kelvinGlue_of_mem_doubled _ hx, kelvinGlue_of_mem_doubled _ hx] at hx'

/-! ## Section 5 — Regularity of the glued potentials (rung 1b) -/

lemma continuous_wedgeFold (L : ℝ) : Continuous (wedgeFold L) := by
  have hp : ∀ i : Fin 3, Continuous fun x : R3 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : i = 0
  · simp only [h, ite_true]; exact hp 0
  · simp only [h, ite_false]; exact continuous_const.add ((hp i).add continuous_const).abs

lemma norm_sub_le_of_mem_doubled {x : R3} (hx : x ∈ doubledNotchedBox L ρ c) :
    ‖x - c‖ ≤ ‖c‖ + 3 * |L| := by
  have h1 := norm_le_of_mem_doubled hx
  rw [abs_of_pos (pos_of_mem_doubled hx)]
  linarith [norm_sub_le x c]

/-- **Rung 1b.** For a continuous, globally bounded potential `q`, the Kelvin-glued even
extension `kelvinGlue ρ c (wedgeExtend L q)` is regular on `G`: measurable, bounded by
`M (1 + ((‖c‖ + 3|L|)/ρ)⁴)`, and continuous on `D ∪ K(D)`. -/
theorem gluedRegular_kelvinGlue_wedgeExtend (hρ : 0 < ρ) {q : R3 → ℝ} (hq : Continuous q)
    {M : ℝ} (hM : ∀ x, |q x| ≤ M) :
    GluedRegular L ρ c (kelvinGlue ρ c (wedgeExtend L q)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hp : Continuous (wedgeExtend L q) := hq.comp (continuous_wedgeFold L)
  refine ⟨?_, ⟨M * (1 + ((‖c‖ + 3 * |L|) / ρ) ^ 4), fun x hx => ?_⟩, ?_⟩
  · unfold kelvinGlue
    refine Measurable.ite (measurableSet_le measurable_const (by fun_prop)) hp.measurable ?_
    exact ((measurable_const.div (by fun_prop)).pow_const 4).mul
      (hp.measurable.comp (measurable_kelvin ρ c))
  · have hb : 0 ≤ ((‖c‖ + 3 * |L|) / ρ) ^ 4 := by positivity
    by_cases hle : ρ ≤ ‖x - c‖
    · rw [kelvinGlue_of_le _ hle]
      have h := hM (wedgeFold L x)
      have h' : |wedgeExtend L q x| ≤ M := h
      nlinarith
    · have hlt := not_le.1 hle
      rw [kelvinGlue_of_lt _ hlt]
      rcases hx with hD | hS | ⟨hne, hK⟩
      · exact absurd hD.2.2.2 (not_lt.2 hlt.le)
      · exact absurd hS (ne_of_lt hlt)
      · have hR := norm_sub_le_of_mem_doubled hK
        rw [norm_kelvin_sub hne] at hR
        have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        have hfac : ρ / ‖x - c‖ = (ρ ^ 2 / ‖x - c‖) / ρ := by field_simp
        have h1 : 0 ≤ ρ / ‖x - c‖ := by positivity
        have h2 : ρ / ‖x - c‖ ≤ (‖c‖ + 3 * |L|) / ρ := by
          rw [hfac]; exact div_le_div_of_nonneg_right hR hρ.le
        have h3 : (ρ / ‖x - c‖) ^ 4 ≤ ((‖c‖ + 3 * |L|) / ρ) ^ 4 := pow_le_pow_left₀ h1 h2 4
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hq' := hM (wedgeFold L (kelvin c ρ x))
        calc (ρ / ‖x - c‖) ^ 4 * |wedgeExtend L q (kelvin c ρ x)|
            ≤ ((‖c‖ + 3 * |L|) / ρ) ^ 4 * M :=
              mul_le_mul h3 hq' (abs_nonneg _) hb
          _ ≤ M * (1 + ((‖c‖ + 3 * |L|) / ρ) ^ 4) := by nlinarith
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rcases hx with hD | ⟨hne, hK⟩
    · have hev : kelvinGlue ρ c (wedgeExtend L q) =ᶠ[𝓝 x] wedgeExtend L q := by
        filter_upwards [(isOpen_doubledNotchedBox L ρ c).mem_nhds hD] with y hy
        exact kelvinGlue_of_mem_doubled _ hy
      exact hp.continuousAt.congr hev.symm
    · have hlt : ‖x - c‖ < ρ := norm_sub_lt_of_kelvin_mem hρ hne hK
      have hev : kelvinGlue ρ c (wedgeExtend L q) =ᶠ[𝓝 x]
          fun y => (ρ / ‖y - c‖) ^ 4 * wedgeExtend L q (kelvin c ρ y) := by
        have hopen : IsOpen {y : R3 | ‖y - c‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with y hy
        exact kelvinGlue_of_lt _ hy
      have hxc : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
      have hK' : ContinuousAt (kelvin c ρ) x :=
        (continuousOn_kelvin ρ c).continuousAt (isOpen_compl_singleton.mem_nhds hne)
      refine ContinuousAt.congr ?_ hev.symm
      exact ((continuousAt_const.div (continuous_id.sub continuous_const).norm.continuousAt
        hxc).pow 4).mul (hp.continuousAt.comp hK')

/-- **AH91 (CONDITIONAL on steps 1-3 and the Alessandrini step), continuous potentials.** The
regularity hypotheses of `tiny_patch_wedge_sphere_calderon_3D_of_alessandrini` are discharged
for continuous, globally bounded `q₁`, `q₂`. -/
theorem tiny_patch_wedge_sphere_calderon_3D_of_alessandrini_continuous (hL : 0 < L)
    (hρ : 0 < ρ) (I : AH91DataInterface L ρ c) (hT : TinyPatchCollarStep I)
    (hW : WedgeLiftStep I) (hK : KelvinGlueStep I) (hA : AlessandriniOnGlued I)
    (hcl : NotchClear3D L ρ c)
    {q₁ q₂ : R3 → ℝ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂) {M : ℝ}
    (hM₁ : ∀ x, |q₁ x| ≤ M) (hM₂ : ∀ x, |q₂ x| ≤ M) {U VD VN : Set R3} (hU : IsOpen U)
    (hAU : accessibleBdry L ρ c ⊆ U)
    (hcollar : ∀ x ∈ notchedCube L ρ c ∩ U, q₁ x = 0 ∧ q₂ x = 0)
    (hW₁ : I.localWP q₁) (hW₂ : I.localWP q₂)
    (hO₁ : I.outerWP (wedgeExtend L q₁)) (hO₂ : I.outerWP (wedgeExtend L q₂))
    (hF₁ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₁)))
    (hF₂ : I.fullWP (kelvinGlue ρ c (wedgeExtend L q₂)))
    (hVD : IsOpen VD) (hVN : IsOpen VN)
    (hDne : (VD ∩ openFrontFace L).Nonempty) (hNne : (VN ∩ openFrontFace L).Nonempty)
    (hdata : I.localData q₁ (accessibleBdry L ρ c ∩ VD) (accessibleBdry L ρ c ∩ VN) =
      I.localData q₂ (accessibleBdry L ρ c ∩ VD) (accessibleBdry L ρ c ∩ VN)) :
    ∀ x ∈ notchedCube L ρ c, q₁ x = q₂ x :=
  tiny_patch_wedge_sphere_calderon_3D_of_alessandrini hL hρ I hT hW hK hA hcl hU hAU hcollar
    hW₁ hW₂ hO₁ hO₂ hF₁ hF₂ (gluedRegular_kelvinGlue_wedgeExtend hρ hq₁ hM₁)
    (gluedRegular_kelvinGlue_wedgeExtend hρ hq₂ hM₂) hVD hVN hDne hNne hdata

end MathlibExt.Analysis.Scattering.GluedDomainFullDataCalderon3D
