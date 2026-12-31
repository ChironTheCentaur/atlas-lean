/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatCapLineForm3D
public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D
public import MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D

/-!
# The flat cap form in scaled coordinates is `launchOp` up to `O(h)` in `L²` (BR-11g-5)

`FlatCapLineForm3D` (BR-11g-3) writes the Euclidean `capForm` as an exact conjugated line form, and
`FrozenLaunchCoercivityH1Dual3D`, `LaunchFormL2Localization3D` (BR-11g, BR-11g-2) bound the model
form `⟨u, launchOp α ψ A u⟩` from below. This file connects the two, for the launch weight
`e^{-l²} ψ(l)` at the slope `l = ⟪z + d x₀, w⟫ / √h`, on one box of size `M √h` along the level
sets.

Write `y = z + d x₀`, `p = O y` for a frame `O` with third axis at the box, and
`(ζ₀, ζ₁, ζ₂) = (p₀ / √h, p₁ / √h, D / h)`, where `D` is the depth. Let `û = e^{D/h} F / p₂` in
these coordinates (`scaled`); the factor `1 / p₂` is the Jacobian, split evenly between both
arguments.

## Main results

* `launchOp_eq_kernel`: `launchOp (1/2) ψ I` is convolution with the explicit kernel
  `wK ψ |v_tan| v₂`, `wK ψ r X = r⁻² e^{-(X/r)² - r²/4} (ψ(X/r - r/2) + ψ(-(X/r - r/2)))`.
* `capK_eq`, `framed_eq_scaled`: `capForm = h³ ∫ û(ζ) ∫ wK ψ (‖p' - p‖ / √h) (ζ'₂ - ζ₂) û(ζ')`,
  with no error term. It is the same function `wK`: the only difference with the model is that
  the cap has the full distance `‖p' - p‖ / √h` where the model has the tangential one.
* `abs_scaledK_sub_le`: on the box the two kernels differ by at most
  `(12 + 3L) κ² h · profE`, `κ = (S + 2M) / ρ₁`, where `|ψ'| ≤ L`, `ψ = 0` for `|l| ≥ S` and
  `p₂ ≥ ρ₁`. This needs `κ² h ≤ 1/2`. `profE` is integrable, with integral `massE`.
* `capForm_eq_launchOp_add`: `capForm = h³ (⟨û, launchOp (1/2) ψ I û⟩ + E)` with
  `|E| ≤ (12 + 3L) κ² h · massE · ‖û‖²`.
* `integral_scaled_sq_le`: `‖û‖² ≤ (h² ρ₁)⁻¹ ∫ e^{2D/h} F²`.
* `exists_capForm_box_coercive`: the lower bound that BR-11g-2 then gives for `capForm` on one box,
  with the remainder kept on the right-hand side.

## What is not proved

* The remainder is bounded by `‖û‖²` in `L²`, not in `H^{-1/2}` or in the norm dual to `H¹`. The
  main term controls only the weaker norm, so the remainder is NOT absorbed. Smallness in `h` alone
  does not help, because the `L²` norm is not bounded by the weaker one. `LensCapCoercivity`
  is not proved in this file (for the Euclidean metric it is proved later, in
  `FlatCapCoercivity3D`, `lensCapCoercivity_euclid`).
* `F` is supported in one box. Summing over boxes needs the commutator bound of BR-11g-4.
* Euclidean metric only, with this launch weight only.
* `massE` is a definition (an integral), not a number.

## References

No mathematical novelty is claimed. A. Vasy, *A semiclassical approach to geometric X-ray
transforms in the presence of convexity*, arXiv:2012.14307, Section 3; G. Uhlmann, A. Vasy,
*The inverse problem for the local geodesic ray transform*, Invent. Math. 205 (2016), 83–120.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D

open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D

/-! ## Two changes of variables, as identities of measures -/

/-- Squared length of the two tangential coordinates. -/
def tanSq (v : E3) : ℝ := v 0 ^ 2 + v 1 ^ 2

theorem tanSq_nonneg (v : E3) : 0 ≤ tanSq v := by unfold tanSq; positivity

theorem continuous_tanSq : Continuous tanSq := by unfold tanSq; fun_prop

/-- Cylinder coordinates `((a, b), c) ↦ (a, b, c)`. -/
def cyl (q : (ℝ × ℝ) × ℝ) : E3 := !₂[q.1.1, q.1.2, q.2]

theorem measurePreserving_cyl : MeasurePreserving cyl volume volume := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h2 := (volume_preserving_piFinTwo (fun _ => ℝ)).symm
  have h3 : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => (q.2, q.1)) volume volume :=
    Measure.measurePreserving_swap
  have h4 := ((MeasurePreserving.id (volume : Measure ℝ)).prod h2).comp h3
  have h5 := (PiLp.volume_preserving_toLp (Fin 3)).comp (h1.comp h4)
  convert h5 using 1
  funext q
  ext i
  fin_cases i <;> simp [cyl, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] <;> rfl

theorem lintegral_cyl {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ v, H v = ∫⁻ y : ℝ × ℝ, ∫⁻ c : ℝ, H (cyl (y, c)) := by
  rw [← measurePreserving_cyl.lintegral_comp hH]
  exact lintegral_prod _ (hH.comp measurePreserving_cyl.measurable).aemeasurable

/-- The curve of `launchOp` with bend `1/2` and frame `1`. -/
def bend (p : ℝ × ℝ × ℝ) : E3 :=
  !₂[p.2.2 * Real.cos p.1, p.2.2 * Real.sin p.1, p.2.1 * p.2.2 + p.2.2 ^ 2 / 2]

theorem bentCurve_half (p : ℝ × ℝ × ℝ) : bentCurve (fun _ => 1 / 2) 1 p = bend p := by
  ext i; fin_cases i <;> simp [bentCurve, bend]; ring

theorem continuous_bend : Continuous bend := by
  unfold bend
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd] <;> fun_prop

theorem lintegral_affine {t : ℝ} (ht : 0 < t) (b : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ l : ℝ, g (l * t + b) = ENNReal.ofReal t⁻¹ * ∫⁻ x, g x := by
  have h1 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) g b
  rw [← h1]
  have h2 := (Homeomorph.mulRight₀ t ht.ne').measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) (fun x => g (x + b))
  have h3 := Real.map_volume_mul_right ht.ne'
  have h4 : ⇑(Homeomorph.mulRight₀ t ht.ne') = fun x => x * t := rfl
  rw [h4, h3, lintegral_smul_measure, abs_of_pos (inv_pos.2 ht)] at h2
  exact h2.symm

/-- Launch coordinates with `t > 0`: `dθ dl dt = |Y|⁻² dv` at `v = bend (θ, l, t)`. -/
theorem lintegral_bend {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p in {p : ℝ × ℝ × ℝ | 0 < p.2.2}, H (bend p) ∂paramMeasure =
      ∫⁻ v, ENNReal.ofReal (tanSq v)⁻¹ * H v := by
  have hK : Measurable fun v => ENNReal.ofReal (tanSq v)⁻¹ * H v :=
    (continuous_tanSq.measurable.inv.ennreal_ofReal).mul hH
  have hs : {p : ℝ × ℝ × ℝ | 0 < p.2.2} = univ ×ˢ (univ ×ˢ Ioi (0 : ℝ)) := by ext p; simp
  -- left side
  have hL : ∫⁻ p in {p : ℝ × ℝ × ℝ | 0 < p.2.2}, H (bend p) ∂paramMeasure =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ l : ℝ, H (bend (θ, l, t)) := by
    have hm : Measurable fun p => H (bend p) := hH.comp continuous_bend.measurable
    rw [paramMeasure, hs, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hm.aemeasurable]
    have : ∀ θ : ℝ, ∫⁻ q : ℝ × ℝ, H (bend (θ, q))
        ∂((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ l : ℝ, H (bend (θ, l, t)) := fun θ =>
      lintegral_prod_symm _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp only [this]
    rw [lintegral_lintegral_swap]
    have hm3 : Measurable fun q : (ℝ × ℝ) × ℝ => H (bend (q.1.1, q.2, q.1.2)) :=
      hm.comp (by fun_prop)
    exact (hm3.lintegral_prod_right' (ν := volume)).aemeasurable
  have hin : ∀ t ∈ Ioi (0 : ℝ), ∀ θ : ℝ, ∫⁻ l : ℝ, H (bend (θ, l, t)) =
      ENNReal.ofReal t⁻¹ * ∫⁻ c, H (cyl ((t * Real.cos θ, t * Real.sin θ), c)) := fun t ht θ =>
    lintegral_affine ht (t ^ 2 / 2)
      (fun c => H (cyl ((t * Real.cos θ, t * Real.sin θ), c)))
  -- right side
  rw [hL, lintegral_cyl hK, ← lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hm4 : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (tanSq (cyl q))⁻¹ * H (cyl q) := hK.comp measurePreserving_cyl.measurable
  have hm5 := hm4.lintegral_prod_right' (ν := volume)
  have hm6 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • ∫⁻ c : ℝ,
      ENNReal.ofReal (tanSq (cyl (polarCoord.symm p, c)))⁻¹ * H (cyl (polarCoord.symm p, c)) :=
    measurable_fst.ennreal_ofReal.smul (hm5.comp continuous_polarCoord_symm.measurable)
  rw [lintegral_prod _ hm6.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have hq : ∀ θ c : ℝ, tanSq (cyl ((t * Real.cos θ, t * Real.sin θ), c)) = t ^ 2 := by
    intro θ c
    have := Real.cos_sq_add_sin_sq θ
    simp only [tanSq, cyl, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination t ^ 2 * this
  have hper : ∀ f : ℝ → ℝ≥0∞, Function.Periodic f (2 * Real.pi) →
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, f θ := by
    intro f hf
    have h1 := (isAddFundamentalDomain_Ioc Real.two_pi_pos 0).setLIntegral_eq
      (isAddFundamentalDomain_Ioc Real.two_pi_pos (-Real.pi)) f (fun g x => by
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 g.2
        change f ((g : ℝ) + x) = f x
        rw [← hn, add_comm]; exact hf.zsmul n x)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    rw [h1]; exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
  simp only [polarCoord_symm_apply, hin t ht]
  rw [hper _ fun θ => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]]
  refine lintegral_congr fun θ => ?_
  simp only [hq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul ht'.le]
  congr 2; field_simp

/-- The set of launches run forwards. -/
abbrev fwd : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.2}

theorem measurableSet_fwd : MeasurableSet fwd :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The density `|Y|⁻²`. -/
def tanDens (v : E3) : ℝ≥0∞ := ENNReal.ofReal (tanSq v)⁻¹

theorem measurable_tanDens : Measurable tanDens :=
  continuous_tanSq.measurable.inv.ennreal_ofReal

theorem measurePreserving_bend : MeasurePreserving bend (paramMeasure.restrict fwd)
    (volume.withDensity tanDens) := by
  refine ⟨continuous_bend.measurable, Measure.ext_of_lintegral _ fun H hH => ?_⟩
  rw [lintegral_map hH continuous_bend.measurable, lintegral_bend hH,
    lintegral_withDensity_eq_lintegral_mul _
      measurable_tanDens hH]
  rfl

/-- Reversed launch: `(θ, l, t) ↦ (θ, -l, -t)`. -/
def rev (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, -p.2.1, -p.2.2)

theorem measurePreserving_rev : MeasurePreserving rev paramMeasure paramMeasure := by
  have h1 : MeasurePreserving (fun q : ℝ × ℝ => (-q.1, -q.2)) volume volume :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  exact (MeasurePreserving.id _).prod h1

theorem ae_ne_zero_param : ∀ᵐ p ∂paramMeasure, p.2.2 ≠ 0 := by
  have h1 : ∀ᵐ q : ℝ × ℝ, q.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).ae
      (Measure.ae_ne volume 0)
  exact (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
    (ν := (volume : Measure (ℝ × ℝ)))).ae h1

theorem measurableEmbedding_rev : MeasurableEmbedding rev := by
  have hc : Continuous rev := by unfold rev; fun_prop
  exact (MeasurableEquiv.mk ⟨rev, rev, fun p => by simp [rev], fun p => by simp [rev]⟩
    hc.measurable hc.measurable).measurableEmbedding

/-- Splitting into forward and reversed launches. -/
theorem integral_eq_fwd_add_rev {f : ℝ × ℝ × ℝ → ℂ} (hfi : Integrable f paramMeasure) :
    ∫ p, f p ∂paramMeasure =
      (∫ p in fwd, f p ∂paramMeasure) + ∫ p in fwd, f (rev p) ∂paramMeasure := by
  have hae : (fwdᶜ : Set (ℝ × ℝ × ℝ)) =ᵐ[paramMeasure] rev ⁻¹' fwd := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_ne_zero_param] with p hp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : ¬ 0 < p.2.2 := h
      change 0 < -p.2.2
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 this) hp)
    · have : 0 < -p.2.2 := h
      change ¬ 0 < p.2.2
      linarith
  rw [← integral_add_compl measurableSet_fwd hfi, setIntegral_congr_set hae]
  congr 1
  have h := measurePreserving_rev.setIntegral_preimage_emb measurableEmbedding_rev
    (fun p => f (rev p)) fwd
  rw [← h]
  simp [rev]

/-- Rotation by `π` of the tangential coordinates. -/
def flipT (v : E3) : E3 := !₂[-v 0, -v 1, v 2]

theorem measurePreserving_flipT : MeasurePreserving flipT volume volume := by
  have h1 : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => ((-q.1.1, -q.1.2), q.2))
      volume volume :=
    ((Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)).prod
      (MeasurePreserving.id _)
  have hc : Continuous flipT := by
    unfold flipT
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;>
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd] <;> fun_prop
  refine ⟨hc.measurable, ?_⟩
  conv_lhs => rw [← measurePreserving_cyl.map_eq]
  rw [Measure.map_map hc.measurable measurePreserving_cyl.measurable]
  exact (measurePreserving_cyl.comp h1).map_eq

theorem flipT_flipT (v : E3) : flipT (flipT v) = v := by
  ext i; fin_cases i <;> simp [flipT]

theorem measurableEmbedding_flipT : MeasurableEmbedding flipT :=
  (MeasurableEquiv.mk ⟨flipT, flipT, flipT_flipT, flipT_flipT⟩ measurePreserving_flipT.measurable
    measurePreserving_flipT.measurable).measurableEmbedding

/-- The slope of the launch that reaches `v`, at tangential distance `r` and depth `X`. -/
def slopeAt (r X : ℝ) : ℝ := X / r - r / 2

/-- **The kernel of both operators**: two launches (forwards and backwards) reach each point, and
`e^{-l²} e^{-X} = e^{-X²/r² - r²/4}` for `X = l r + r²/2`. -/
def wK (ψ : ℝ → ℝ) (r X : ℝ) : ℝ :=
  Real.exp (-(X / r) ^ 2 - r ^ 2 / 4) * (ψ (slopeAt r X) + ψ (-slopeAt r X)) / r ^ 2

theorem exp_slopeAt {r : ℝ} (hr : r ≠ 0) (X : ℝ) :
    Real.exp (-slopeAt r X ^ 2) * Real.exp (-X) = Real.exp (-(X / r) ^ 2 - r ^ 2 / 4) := by
  rw [← Real.exp_add]; congr 1; unfold slopeAt; field_simp; ring

section Launch

variable {ψ : ℝ → ℝ} {g : E3 → ℂ} {m : ℝ}

/-- One of the two halves of the kernel. -/
def halfK (ψ : ℝ → ℝ) (v : E3) : ℝ :=
  Real.exp (-slopeAt √(tanSq v) (v 2) ^ 2) * Real.exp (-v 2) * ψ (slopeAt √(tanSq v) (v 2))

theorem measurable_slopeAt : Measurable fun v : E3 => slopeAt √(tanSq v) (v 2) := by
  have := continuous_tanSq.measurable
  unfold slopeAt; fun_prop

theorem measurable_halfK (hψ : Measurable ψ) : Measurable (halfK ψ) := by
  have := measurable_slopeAt
  unfold halfK; fun_prop

theorem halfK_bend {p : ℝ × ℝ × ℝ} (hp : p ∈ fwd) :
    halfK ψ (bend p) = Real.exp (-p.2.1 ^ 2) *
      Real.exp (-(p.2.1 * p.2.2 + p.2.2 ^ 2 / 2)) * ψ p.2.1 := by
  have hp' : 0 < p.2.2 := hp
  have h1 : tanSq (bend p) = p.2.2 ^ 2 := by
    have := Real.cos_sq_add_sin_sq p.1
    simp only [tanSq, bend, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination p.2.2 ^ 2 * this
  have h2 : bend p 2 = p.2.1 * p.2.2 + p.2.2 ^ 2 / 2 := by simp [bend]
  have h3 : slopeAt √(tanSq (bend p)) (bend p 2) = p.2.1 := by
    rw [h1, Real.sqrt_sq hp'.le, h2, slopeAt]; field_simp; ring
  rw [halfK, h3, h2]

theorem integral_fwd (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hg : Measurable g) :
    ∫ p in fwd, ((Real.exp (-p.2.1 ^ 2) *
      Real.exp (-(p.2.1 * p.2.2 + p.2.2 ^ 2 / 2)) * ψ p.2.1 : ℝ) : ℂ) * g (bend p)
        ∂paramMeasure =
      ∫ v, ((halfK ψ v / tanSq v : ℝ) : ℂ) * g v := by
  have hG : Measurable fun v => (halfK ψ v : ℂ) * g v :=
    (Complex.measurable_ofReal.comp (measurable_halfK hψ)).mul hg
  have h1 := integral_map (μ := paramMeasure.restrict fwd)
    continuous_bend.measurable.aemeasurable (f := fun v => (halfK ψ v : ℂ) * g v)
    hG.aestronglyMeasurable
  rw [measurePreserving_bend.map_eq, integral_withDensity_eq_integral_toReal_smul
    measurable_tanDens
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  rw [setIntegral_congr_fun measurableSet_fwd (g := fun p => (halfK ψ (bend p) : ℂ) * g (bend p))
    fun p hp => by simp only [halfK_bend hp], ← h1]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [tanDens, ENNReal.toReal_ofReal (inv_nonneg.2 (tanSq_nonneg v)), Complex.real_smul]
  push_cast; ring

theorem integrable_fwd (hψ : Measurable ψ) (hg : Measurable g)
    (hi : IntegrableOn (fun p : ℝ × ℝ × ℝ => ((Real.exp (-p.2.1 ^ 2) *
      Real.exp (-(p.2.1 * p.2.2 + p.2.2 ^ 2 / 2)) * ψ p.2.1 : ℝ) : ℂ) * g (bend p)) fwd
        paramMeasure) :
    Integrable fun v => ((halfK ψ v / tanSq v : ℝ) : ℂ) * g v := by
  have hG : Measurable fun v => (halfK ψ v : ℂ) * g v :=
    (Complex.measurable_ofReal.comp (measurable_halfK hψ)).mul hg
  have h2 : Integrable (fun p => (fun v => (halfK ψ v : ℂ) * g v) (bend p))
      (paramMeasure.restrict fwd) :=
    hi.congr ((ae_restrict_iff' measurableSet_fwd).2 (Eventually.of_forall fun p hp => by
      simp only [halfK_bend hp]))
  have h3 := (measurePreserving_bend.integrable_comp hG.aestronglyMeasurable).1 h2
  rw [integrable_withDensity_iff_integrable_smul'
    measurable_tanDens
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
  refine h3.congr (Eventually.of_forall fun v => ?_)
  simp only
  rw [tanDens, ENNReal.toReal_ofReal (inv_nonneg.2 (tanSq_nonneg v)), Complex.real_smul]
  push_cast; ring

theorem tanSq_flipT (v : E3) : tanSq (flipT v) = tanSq v := by simp [tanSq, flipT]

theorem flipT_two (v : E3) : flipT v 2 = v 2 := by simp [flipT]

theorem halfK_flipT (ψ : ℝ → ℝ) (v : E3) : halfK ψ (flipT v) = halfK ψ v := by
  simp only [halfK, tanSq_flipT, flipT_two]

theorem halfK_add_div (ψ : ℝ → ℝ) (v : E3) :
    halfK ψ v / tanSq v + halfK (fun l => ψ (-l)) v / tanSq v = wK ψ √(tanSq v) (v 2) := by
  rcases (tanSq_nonneg v).eq_or_lt with h | h
  · simp [wK, ← h]
  · have h1 : √(tanSq v) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    simp only [halfK, wK]
    rw [exp_slopeAt h1, Real.sq_sqrt h.le]; ring

/-- The launch weight for the bend `1/2`. -/
theorem launchWeight_half (p : ℝ × ℝ × ℝ) :
    LaunchFormL2Localization3D.launchWeight (fun _ => 1 / 2) ψ p =
      Real.exp (-p.2.1 ^ 2) * Real.exp (-(p.2.1 * p.2.2 + p.2.2 ^ 2 / 2)) * ψ p.2.1 := by
  simp only [LaunchFormL2Localization3D.launchWeight]
  rw [show -(p.2.1 ^ 2 / (2 * (1 / 2 : ℝ))) = -p.2.1 ^ 2 by ring,
    show p.2.1 * p.2.2 + 1 / 2 * p.2.2 ^ 2 = p.2.1 * p.2.2 + p.2.2 ^ 2 / 2 by ring]
  ring

theorem bendBounds_half : BendBounds (1 / 2) (1 / 2) fun _ => 1 / 2 :=
  ⟨by norm_num, continuous_const, fun _ => le_rfl, fun _ => le_rfl⟩

/-- The integrand of the launch integral. -/
def launchF (ψ : ℝ → ℝ) (g : E3 → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  ((Real.exp (-p.2.1 ^ 2) * Real.exp (-(p.2.1 * p.2.2 + p.2.2 ^ 2 / 2)) * ψ p.2.1 : ℝ) : ℂ) *
    g (bend p)

theorem integrable_launchF (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1)
    (hg : Measurable g) (hm : ∀ v, ‖g v‖ ≤ m) : Integrable (launchF ψ g) paramMeasure := by
  have hw := (LaunchFormL2Localization3D.integrable_launchWeight bendBounds_half hψ h0 h1).ofReal
    (𝕜 := ℂ)
  refine (hw.mul_bdd (c := m) (hg.comp continuous_bend.measurable).aestronglyMeasurable
    (Eventually.of_forall fun p => hm _)).congr (Eventually.of_forall fun p => ?_)
  simp only [launchWeight_half]
  rfl

theorem launchF_rev (p : ℝ × ℝ × ℝ) :
    launchF ψ g (rev p) = launchF (fun l => ψ (-l)) (fun v => g (flipT v)) p := by
  have e : bend (rev p) = flipT (bend p) := by
    ext i; fin_cases i <;> simp [bend, rev, flipT]
  simp only [launchF, e]
  simp only [rev, neg_mul_neg, neg_sq]

theorem integral_halfK_flipT (ψ : ℝ → ℝ) (g : E3 → ℂ) :
    ∫ v, ((halfK ψ v / tanSq v : ℝ) : ℂ) * g (flipT v) =
      ∫ v, ((halfK ψ v / tanSq v : ℝ) : ℂ) * g v := by
  rw [← measurePreserving_flipT.integral_comp measurableEmbedding_flipT
    (fun x => ((halfK ψ x / tanSq x : ℝ) : ℂ) * g x)]
  simp only [halfK_flipT, tanSq_flipT]

theorem integrable_halfK_flipT
    (h : Integrable fun v => ((halfK ψ v / tanSq v : ℝ) : ℂ) * g (flipT v)) :
    Integrable fun v => ((halfK ψ v / tanSq v : ℝ) : ℂ) * g v := by
  rw [← measurePreserving_flipT.integrable_comp_emb measurableEmbedding_flipT]
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [Function.comp, halfK_flipT, tanSq_flipT]

theorem integral_launchF (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1)
    (hg : Measurable g) (hm : ∀ v, ‖g v‖ ≤ m) :
    Integrable (fun v => ((wK ψ √(tanSq v) (v 2) : ℝ) : ℂ) * g v) ∧
    ∫ p, launchF ψ g p ∂paramMeasure = ∫ v, ((wK ψ √(tanSq v) (v 2) : ℝ) : ℂ) * g v := by
  have hψ' : Measurable fun l => ψ (-l) := hψ.measurable.comp measurable_neg
  have hgf : Measurable fun v => g (flipT v) := hg.comp measurePreserving_flipT.measurable
  have hfi := integrable_launchF hψ h0 h1 hg hm
  have hfr : Integrable (launchF (fun l => ψ (-l)) fun v => g (flipT v)) paramMeasure :=
    integrable_launchF (hψ.comp continuous_neg) (fun l => h0 _) (fun l => h1 _) hgf fun v => hm _
  have i1 := integrable_fwd hψ.measurable hg hfi.integrableOn
  have i3 := integrable_halfK_flipT (integrable_fwd hψ' hgf hfr.integrableOn)
  have e3 : ∀ v, ((wK ψ √(tanSq v) (v 2) : ℝ) : ℂ) * g v =
      ((halfK ψ v / tanSq v : ℝ) : ℂ) * g v +
        ((halfK (fun l => ψ (-l)) v / tanSq v : ℝ) : ℂ) * g v := by
    intro v; rw [← halfK_add_div]; push_cast; ring
  simp only [e3]
  refine ⟨i1.add i3, ?_⟩
  rw [integral_eq_fwd_add_rev hfi, integral_add i1 i3]
  congr 1
  · exact integral_fwd ψ hψ.measurable hg
  · simp only [launchF_rev]
    exact (integral_fwd (fun l => ψ (-l)) hψ' hgf).trans (integral_halfK_flipT _ _)

/-- **The model operator has the kernel `wK`.** For bounded measurable `g`,
`launchOp (1/2) ψ 1 g ζ = ∫ wK(|Y|, X) g(ζ + (Y, X)) dY dX`. -/
theorem launchOp_eq_kernel (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1)
    (hg : Measurable g) (hm : ∀ v, ‖g v‖ ≤ m) (ζ : E3) :
    Integrable (fun v => ((wK ψ √(tanSq v) (v 2) : ℝ) : ℂ) * g (ζ + v)) ∧
    launchOp (fun _ => 1 / 2) ψ 1 g ζ = ∫ v, ((wK ψ √(tanSq v) (v 2) : ℝ) : ℂ) * g (ζ + v) := by
  have h := integral_launchF hψ h0 h1 (hg.comp (measurable_const_add ζ)) (fun v => hm (ζ + v))
  refine ⟨h.1, Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) h.2⟩
  have := launchWeight_half (ψ := ψ) p
  simp only [LaunchFormL2Localization3D.launchWeight] at this
  simp only [bentCurve_half, launchF, Function.comp]
  rw [← this]

end Launch

/-! ## The cap side: launches through a point -/

section Sphere

/-- The surface measure on launch directions. -/
abbrev dirMeasure : Measure Dir := (volume : Measure E3).toSphere

/-- Directions and arclengths run forwards. -/
abbrev fwdS : Set (Dir × ℝ) := {q | 0 < q.2}

/-- The point reached. -/
def reach (q : Dir × ℝ) : E3 := q.2 • (q.1 : E3)

theorem continuous_reach : Continuous reach := by unfold reach; fun_prop

theorem norm_reach (q : Dir × ℝ) : ‖reach q‖ = |q.2| := by
  rw [reach, norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one, Real.norm_eq_abs]

/-- The density `|v|⁻²`. -/
def radDens (v : E3) : ℝ≥0∞ := ENNReal.ofReal (‖v‖ ^ 2)⁻¹

theorem measurable_radDens : Measurable radDens :=
  (measurable_norm.pow_const 2).inv.ennreal_ofReal

theorem measurePreserving_reach : MeasurePreserving reach
    ((dirMeasure.prod volume).restrict fwdS) (volume.withDensity radDens) := by
  refine ⟨continuous_reach.measurable, Measure.ext_of_lintegral _ fun H hH => ?_⟩
  have hs : fwdS = univ ×ˢ Ioi (0 : ℝ) := by ext p; simp
  rw [lintegral_map hH continuous_reach.measurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_radDens hH, hs, ← Measure.prod_restrict,
    Measure.restrict_univ,
    lintegral_prod (fun a => H (reach a)) (hH.comp continuous_reach.measurable).aemeasurable]
  refine Eq.trans ?_ (HabermanAveragedBourgain3D.lintegral_eq_sphere_radial _
    (measurable_radDens.mul hH)).symm
  refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have h1 : ‖t • (ω : E3)‖ = t := by
    have := norm_reach (ω, t); rwa [reach, abs_of_pos ht'] at this
  simp only [Pi.mul_apply, radDens, reach]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

variable {w₀ : ℝ → ℝ} {F : E3 → ℝ} {B m T : ℝ} {y : E3}

theorem inner_reach {q : Dir × ℝ} (hq : q ∈ fwdS) :
    inner ℝ y (reach q) / ‖reach q‖ = inner ℝ y (q.1 : E3) := by
  have h : 0 < q.2 := hq
  rw [norm_reach, abs_of_pos h, reach, inner_smul_right]
  field_simp

/-- The integrand on directions and arclengths. -/
def dirF (w₀ : ℝ → ℝ) (F : E3 → ℝ) (y : E3) (q : Dir × ℝ) : ℝ :=
  w₀ (inner ℝ y (q.1 : E3)) * F (reach q)

theorem integrable_dirF (hw : Measurable w₀) (hB : ∀ x, |w₀ x| ≤ B) (hF : Measurable F)
    (hm : ∀ v, |F v| ≤ m) (hT : ∀ v, T < ‖v‖ → F v = 0) :
    Integrable (dirF w₀ F y) (dirMeasure.prod volume) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hmeas : Measurable (dirF w₀ F y) :=
    (hw.comp (by fun_prop)).mul (hF.comp continuous_reach.measurable)
  have hs : MeasurableSet (univ ×ˢ Icc (-T) T : Set (Dir × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hfin : (dirMeasure.prod volume) (univ ×ˢ Icc (-T) T : Set (Dir × ℝ)) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)
  refine (integrableOn_iff_integrable_of_support_subset (s := univ ×ˢ Icc (-T) T) ?_).1 ?_
  · intro q hq
    refine ⟨mem_univ _, abs_le.1 ?_⟩
    by_contra h
    refine hq ?_
    rw [dirF, hT _ (by rw [norm_reach]; exact not_le.1 h), mul_zero]
  · refine Measure.integrableOn_of_bounded (M := B * m) hfin hmeas.aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [dirF, norm_mul]
    exact mul_le_mul (hB _) (hm _) (norm_nonneg _) hB0

/-- Half of the kernel of the cap form. -/
def halfC (w₀ : ℝ → ℝ) (y v : E3) : ℝ := w₀ (inner ℝ y v / ‖v‖)

theorem integral_fwdS (hw : Measurable w₀) (hF : Measurable F)
    (hi : Integrable (dirF w₀ F y) (dirMeasure.prod volume)) :
    Integrable (fun v => halfC w₀ y v / ‖v‖ ^ 2 * F v) ∧
      ∫ q in fwdS, dirF w₀ F y q ∂(dirMeasure.prod volume) =
        ∫ v, halfC w₀ y v / ‖v‖ ^ 2 * F v := by
  have hG : Measurable fun v => halfC w₀ y v * F v := by
    unfold halfC; exact (hw.comp (by fun_prop)).mul hF
  have hS : MeasurableSet fwdS := measurableSet_lt measurable_const measurable_snd
  have e : ∀ v, (radDens v).toReal • (halfC w₀ y v * F v) =
      halfC w₀ y v / ‖v‖ ^ 2 * F v := by
    intro v
    rw [radDens, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  have hcongr : ∀ q ∈ fwdS, dirF w₀ F y q =
      (fun v => halfC w₀ y v * F v) (reach q) := fun q hq => by
    simp only [halfC, dirF, inner_reach hq]
  constructor
  · have h2 : Integrable (fun q => (fun v => halfC w₀ y v * F v) (reach q))
        ((dirMeasure.prod volume).restrict fwdS) :=
      hi.integrableOn.congr ((ae_restrict_iff' hS).2 (Eventually.of_forall hcongr))
    have h3 := (measurePreserving_reach.integrable_comp hG.aestronglyMeasurable).1 h2
    rw [integrable_withDensity_iff_integrable_smul' measurable_radDens
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
    exact h3.congr (Eventually.of_forall e)
  · have h1 := integral_map (μ := (dirMeasure.prod volume).restrict fwdS)
      continuous_reach.measurable.aemeasurable (f := fun v => halfC w₀ y v * F v)
      hG.aestronglyMeasurable
    rw [measurePreserving_reach.map_eq, integral_withDensity_eq_integral_toReal_smul
      measurable_radDens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    rw [setIntegral_congr_fun hS hcongr, ← h1]
    exact integral_congr_ae (Eventually.of_forall e)

/-- **Launches through a point, as a kernel.** `dt dσ(w) = |v|⁻² dv` for `v = t w`, and each `v` is
reached twice, by `w` and by `-w`. -/
theorem integral_dir_eq_kernel (hw : Measurable w₀) (hB : ∀ x, |w₀ x| ≤ B) (hF : Measurable F)
    (hm : ∀ v, |F v| ≤ m) (hT : ∀ v, T < ‖v‖ → F v = 0) :
    ∫ w : Dir, w₀ (inner ℝ y (w : E3)) * (∫ t : ℝ, F (t • (w : E3))) ∂dirMeasure =
      ∫ v, (halfC w₀ y v + halfC (fun x => w₀ (-x)) y v) / ‖v‖ ^ 2 * F v := by
  have hi := integrable_dirF (y := y) hw hB hF hm hT
  have hw' : Measurable fun x => w₀ (-x) := hw.comp measurable_neg
  have hFn : Measurable fun v => F (-v) := hF.comp measurable_neg
  have hi' := integrable_dirF (y := y) hw hB hFn (fun v => hm _)
    (fun v hv => hT _ (by rwa [norm_neg]))
  have hS : MeasurableSet fwdS := measurableSet_lt measurable_const measurable_snd
  have hprod : ∫ w : Dir, w₀ (inner ℝ y (w : E3)) * (∫ t : ℝ, F (t • (w : E3))) ∂dirMeasure =
      ∫ q, dirF w₀ F y q ∂(dirMeasure.prod volume) := by
    rw [integral_prod _ hi]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [dirF, reach]
    rw [integral_const_mul]
  have hr : MeasurePreserving (fun q : Dir × ℝ => (q.1, -q.2)) (dirMeasure.prod volume)
      (dirMeasure.prod volume) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_neg volume)
  have hre : MeasurableEmbedding fun q : Dir × ℝ => (q.1, -q.2) :=
    (MeasurableEquiv.mk ⟨fun q : Dir × ℝ => (q.1, -q.2), fun q => (q.1, -q.2),
      fun q => by simp, fun q => by simp⟩ hr.measurable hr.measurable).measurableEmbedding
  have hrev : ∀ q : Dir × ℝ, dirF w₀ F y (q.1, -q.2) = dirF w₀ (fun v => F (-v)) y q := by
    intro q; simp only [dirF, reach, neg_smul]
  have hne : ∀ᵐ q ∂(dirMeasure.prod (volume : Measure ℝ)), q.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd).ae (Measure.ae_ne volume 0)
  have hae : (fwdSᶜ : Set (Dir × ℝ)) =ᵐ[dirMeasure.prod volume]
      (fun q : Dir × ℝ => (q.1, -q.2)) ⁻¹' fwdS := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hne] with p hp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : ¬ 0 < p.2 := h
      change 0 < -p.2
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 this) hp)
    · have : 0 < -p.2 := h
      change ¬ 0 < p.2
      linarith
  have hsplit : ∫ q in fwdSᶜ, dirF w₀ F y q ∂(dirMeasure.prod volume) =
      ∫ q in fwdS, dirF w₀ (fun v => F (-v)) y q ∂(dirMeasure.prod volume) := by
    rw [setIntegral_congr_set hae, ← hr.setIntegral_preimage_emb hre
      (fun q => dirF w₀ (fun v => F (-v)) y q) fwdS]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [← hrev, neg_neg]
  obtain ⟨i1, e1⟩ := integral_fwdS hw hF hi
  obtain ⟨i2, e2⟩ := integral_fwdS hw hFn hi'
  have hk : ∀ v, halfC w₀ y v / ‖v‖ ^ 2 * F (-v) =
      (fun x => halfC (fun x => w₀ (-x)) y x / ‖x‖ ^ 2 * F x) (-v) := by
    intro v
    simp only [halfC, inner_neg_right, norm_neg, neg_div, neg_neg]
  simp only [hk] at i2 e2
  have i3 : Integrable fun x => halfC (fun x => w₀ (-x)) y x / ‖x‖ ^ 2 * F x := by
    simpa only [neg_neg] using i2.comp_neg
  rw [hprod, ← integral_add_compl hS hi, hsplit, e1, e2, integral_neg_eq_self
    (fun x => halfC (fun x => w₀ (-x)) y x / ‖x‖ ^ 2 * F x), ← integral_add i1 i3]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only; ring

end Sphere

/-! ## The scaled chart -/

section Chart

variable {h c : ℝ}

/-- **Scaled coordinates**: tangential part over `√h`, depth over `h`. Here `p` is the position
relative to the centre of the spheres, in a frame whose third axis is the normal at the box. -/
def chart (h c : ℝ) (p : E3) : E3 :=
  !₂[p 0 / √h, p 1 / √h, (‖p‖ ^ 2 - c ^ 2) / (2 * h)]

/-- The inverse chart (third coordinate `0` off the image). -/
def unchart (h c : ℝ) (ζ : E3) : E3 :=
  !₂[√h * ζ 0, √h * ζ 1, √(2 * h * ζ 2 + c ^ 2 - h * tanSq ζ)]

/-- The half space on which the chart is injective. -/
abbrev upper : Set E3 := {p | 0 < p 2}

theorem measurableSet_upper : MeasurableSet upper :=
  measurableSet_lt measurable_const (by fun_prop)

theorem norm_sq_eq_tanSq (p : E3) : ‖p‖ ^ 2 = tanSq p + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, tanSq]

theorem measurable_unchart : Measurable (unchart h c) := by
  have := continuous_tanSq.measurable
  unfold unchart
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

@[simp] theorem chart_zero (p : E3) : chart h c p 0 = p 0 / √h := by simp [chart]
@[simp] theorem chart_one (p : E3) : chart h c p 1 = p 1 / √h := by simp [chart]
@[simp] theorem chart_two (p : E3) : chart h c p 2 = (‖p‖ ^ 2 - c ^ 2) / (2 * h) := by
  simp [chart]

theorem tanSq_chart (hh : 0 < h) (p : E3) : h * tanSq (chart h c p) = tanSq p := by
  simp only [tanSq, chart_zero, chart_one, div_pow, Real.sq_sqrt hh.le]
  field_simp

theorem unchart_chart (hh : 0 < h) {p : E3} (hp : p ∈ upper) :
    unchart h c (chart h c p) = p := by
  have hp' : 0 < p 2 := hp
  have hs : √h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  have h2 : 2 * h * chart h c p 2 + c ^ 2 - h * tanSq (chart h c p) = p 2 ^ 2 := by
    rw [tanSq_chart hh, chart_two, norm_sq_eq_tanSq]; field_simp; ring
  ext i
  fin_cases i
  · simp [unchart]; field_simp
  · simp [unchart]; field_simp
  · simp only [unchart, h2, Real.sqrt_sq hp'.le]; simp

theorem chart_unchart (hh : 0 < h) {ζ : E3} (hζ : unchart h c ζ ∈ upper) :
    chart h c (unchart h c ζ) = ζ := by
  have hs : √h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  have h0 : 0 < √(2 * h * ζ 2 + c ^ 2 - h * tanSq ζ) := by simpa [unchart] using hζ
  have h1 := Real.sq_sqrt (Real.sqrt_pos.1 h0).le
  have h2 : ‖unchart h c ζ‖ ^ 2 = 2 * h * ζ 2 + c ^ 2 := by
    rw [norm_sq_eq_tanSq]
    have e : tanSq (unchart h c ζ) = h * tanSq ζ := by
      simp [tanSq, unchart, mul_pow, Real.sq_sqrt hh.le]; ring
    have e2 : unchart h c ζ 2 = √(2 * h * ζ 2 + c ^ 2 - h * tanSq ζ) := by simp [unchart]
    rw [e, e2, h1]; ring
  ext i
  fin_cases i
  · simp [unchart]; field_simp
  · simp [unchart]; field_simp
  · change chart h c (unchart h c ζ) 2 = ζ 2
    rw [chart_two, h2]; field_simp; ring

theorem unchart_two_eq_zero (hh : 0 < h) {ζ : E3} (hζ : ζ ∉ chart h c '' upper) :
    unchart h c ζ 2 = 0 := by
  by_contra h0
  have h1 : 0 ≤ unchart h c ζ 2 := by simp [unchart]
  have h2 : unchart h c ζ ∈ upper := lt_of_le_of_ne h1 (Ne.symm h0)
  exact hζ ⟨_, h2, chart_unchart hh h2⟩

/-- The derivative of the chart. -/
def chartD (h : ℝ) (p : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0 / √h, v 1 / √h, inner ℝ p v / h]
      map_add' := fun v w => by
        ext i; fin_cases i <;> simp [inner_add_right, add_div]
      map_smul' := fun a v => by
        ext i; fin_cases i <;> simp [inner_smul_right, mul_div_assoc] }

theorem chartD_apply (p v : E3) : chartD h p v = !₂[v 0 / √h, v 1 / √h, inner ℝ p v / h] := rfl

theorem hasFDerivAt_chart (hh : 0 < h) (p : E3) : HasFDerivAt (chart h c) (chartD h p) p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  simp only [hasFDerivWithinAt_univ]
  intro i
  have hpr : ∀ j : Fin 3, HasFDerivAt (fun x : E3 => x j)
      (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) p := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt
  fin_cases i
  · refine ((hpr 0).const_mul (√h)⁻¹).congr_fderiv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [chart, div_eq_inv_mul])
    ext v; simp [chartD_apply, div_eq_inv_mul]
  · refine ((hpr 1).const_mul (√h)⁻¹).congr_fderiv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [chart, div_eq_inv_mul])
    ext v; simp [chartD_apply, div_eq_inv_mul]
  · have h1 := ((hasFDerivAt_id p).norm_sq.sub_const (c ^ 2)).const_mul (2 * h)⁻¹
    refine h1.congr_fderiv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [chart, div_eq_inv_mul])
    ext v
    simp [chartD_apply]
    field_simp

theorem det_chartD (hh : 0 < h) (p : E3) : (chartD h p).det = p 2 / h ^ 2 := by
  have hs := Real.sq_sqrt hh.le
  have hs0 : √h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  change LinearMap.det (chartD h p : E3 →ₗ[ℝ] E3) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, chartD_apply, EuclideanSpace.inner_single_right]
  field_simp
  rw [show √h ^ 2 = h from hs, mul_comm]

/-- **Change of variables.** -/
theorem integral_chart (hh : 0 < h) {G : E3 → ℝ} (hG : ∀ ζ ∉ chart h c '' upper, G ζ = 0) :
    ∫ ζ, G ζ = (h ^ 2)⁻¹ * ∫ p in upper, p 2 * G (chart h c p) := by
  have hinj : InjOn (chart h c) upper := fun p hp q hq hpq => by
    rw [← unchart_chart (c := c) hh hp, hpq, unchart_chart hh hq]
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_upper
    (fun p _ => (hasFDerivAt_chart (c := c) hh p).hasFDerivWithinAt) hinj G
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hG] at h1
  rw [h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_upper fun p hp => ?_
  have hp' : 0 < p 2 := hp
  simp only [det_chartD hh, smul_eq_mul]
  rw [abs_of_pos (by positivity)]; ring

end Chart

/-! ## The cap form in scaled coordinates -/

section CapScaled

variable {ψ : ℝ → ℝ} {h c d r η : ℝ} {x₀ : E3}

/-- The launch weight as a function of the slope: `e^{-l²} ψ(l)`. -/
def gaussCut (ψ : ℝ → ℝ) (l : ℝ) : ℝ := Real.exp (-l ^ 2) * ψ l

/-- **The launch weight on the cap**: `launchOp`'s weight at the slope `⟪z + d x₀, w⟫ / √h`. -/
def capWeight (ψ : ℝ → ℝ) (x₀ : E3) (d h : ℝ) (z : E3) (w : Dir) : ℝ :=
  gaussCut ψ (inner ℝ (z + d • x₀) (w : E3) / √h)

/-- Kernel of the cap form at `p`, displacement `v`. -/
def capK (ψ : ℝ → ℝ) (h : ℝ) (p v : E3) : ℝ :=
  (gaussCut ψ (inner ℝ p v / ‖v‖ / √h) + gaussCut ψ (-(inner ℝ p v / ‖v‖ / √h))) / ‖v‖ ^ 2

theorem abs_gaussCut_le (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) (l : ℝ) :
    |gaussCut ψ l| ≤ 1 := by
  have e1 : Real.exp (-l ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l])
  rw [gaussCut, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (h0 l))]
  exact (mul_le_mul e1 (h1 l) (h0 l) zero_le_one).trans_eq (one_mul 1)

theorem measurable_gaussCut (hψ : Continuous ψ) : Measurable (gaussCut ψ) := by
  unfold gaussCut; have := hψ.measurable; fun_prop

/-- **The two kernels are the same function.** In the scaled chart the cap kernel is `wK` at the
full scaled distance `‖p' - p‖ / √h`; the model has `wK` at the tangential distance. -/
theorem capK_eq (hh : 0 < h) (p p' : E3) :
    capK ψ h p (p' - p) = h⁻¹ * (Real.exp (chart h c p' 2 - chart h c p 2) *
      wK ψ (‖p' - p‖ / √h) (chart h c p' 2 - chart h c p 2)) := by
  rcases eq_or_ne p' p with rfl | hne
  · simp [capK, wK]
  have hn : 0 < ‖p' - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs2 : √h ^ 2 = h := Real.sq_sqrt hh.le
  set ρ := ‖p' - p‖ / √h with hρ
  have hρ0 : 0 < ρ := by positivity
  set X := chart h c p' 2 - chart h c p 2 with hX
  have e1 : inner ℝ p (p' - p) = h * X - ‖p' - p‖ ^ 2 / 2 := by
    have : ‖p'‖ ^ 2 = ‖p‖ ^ 2 + 2 * inner ℝ p (p' - p) + ‖p' - p‖ ^ 2 := by
      rw [← norm_add_sq_real]; congr 2; abel
    rw [hX, chart_two, chart_two, this]; field_simp; ring
  have e2 : ‖p' - p‖ = √h * ρ := by rw [hρ]; field_simp
  have e3 : inner ℝ p (p' - p) / ‖p' - p‖ / √h = slopeAt ρ X := by
    rw [e1, e2, mul_pow, hs2, slopeAt]
    field_simp
    rw [hs2]; ring
  have e4 := exp_slopeAt hρ0.ne' X
  rw [capK, e3, wK, ← e4, e2, mul_pow, hs2]
  simp only [gaussCut, neg_sq]
  have e5 : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination (-(ψ (slopeAt ρ X) + ψ (-slopeAt ρ X))) * e5

variable {F : E3 → ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {m T : ℝ}

/-- `F` in the frame `O`, relative to the centre `-d x₀`. -/
def framed (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ) (F : E3 → ℝ) (p : E3) : ℝ :=
  F (O.symm p - d • x₀)

/-- **The function in scaled coordinates**: `u / ⟪z + d x₀, n₀⟫` with `u = e^{D/h} F`. The division
by the normal component is the Jacobian of the chart, split evenly between the two factors. -/
def scaled (h c : ℝ) (f : E3 → ℝ) (ζ : E3) : ℝ :=
  Real.exp (ζ 2) * f (unchart h c ζ) / unchart h c ζ 2

theorem measurable_framed (hF : Measurable F) : Measurable (framed O x₀ d F) := by
  unfold framed; exact hF.comp (O.symm.continuous.measurable.sub_const _)

theorem measurable_scaled {f : E3 → ℝ} (hf : Measurable f) : Measurable (scaled h c f) := by
  have h1 := measurable_unchart (h := h) (c := c)
  have h2 : Measurable fun ζ : E3 => unchart h c ζ 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable.comp h1
  have h3 : Measurable fun ζ : E3 => Real.exp (ζ 2) :=
    Real.measurable_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable
  exact (h3.mul (hf.comp h1)).div h2

theorem scaled_chart (hh : 0 < h) {f : E3 → ℝ} {p : E3} (hp : p ∈ upper) :
    scaled h c f (chart h c p) = Real.exp (chart h c p 2) * f p / p 2 := by
  rw [scaled, unchart_chart hh hp]

/-- A double integral against `scaled f`, pulled back by the chart. -/
theorem integral_scaled (hh : 0 < h) {f : E3 → ℝ} (hf : ∀ p, f p ≠ 0 → p ∈ upper) (G : E3 → ℝ) :
    ∫ ζ, scaled h c f ζ * G ζ =
      (h ^ 2)⁻¹ * ∫ p, Real.exp (chart h c p 2) * f p * G (chart h c p) := by
  rw [integral_chart (c := c) hh fun ζ hζ => by
    rw [scaled, unchart_two_eq_zero hh hζ, div_zero, zero_mul]]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upper)
    (f := fun p => Real.exp (chart h c p 2) * f p * G (chart h c p)) fun p hp => by
      rw [not_imp_comm.1 (hf p) hp]; ring]
  refine setIntegral_congr_fun measurableSet_upper fun p hp => ?_
  have hp' : 0 < p 2 := hp
  simp only [scaled_chart hh hp]
  field_simp

/-- The kernel of the cap form in scaled coordinates. -/
def scaledK (ψ : ℝ → ℝ) (h c : ℝ) (ζ ζ' : E3) : ℝ :=
  wK ψ (‖unchart h c ζ' - unchart h c ζ‖ / √h) (ζ' 2 - ζ 2)

/-- `capWeight` is supported on small slopes. -/
theorem capWeight_support {S : ℝ} (hh : 0 < h) (hS : ∀ l, S ≤ |l| → ψ l = 0) {z : E3} {w : Dir}
    (hw : capWeight ψ x₀ d h z w ≠ 0) :
    inner ℝ (z + d • x₀) (launch euclidG z w) ^ 2 ≤ S ^ 2 * h := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  rw [launch_euclid z (mem_sphere_zero_iff_norm.1 w.2)]
  have h2 : |inner ℝ (z + d • x₀) (w : E3) / √h| < S := by
    by_contra hc
    exact hw (by rw [capWeight, gaussCut, hS _ (not_lt.1 hc), mul_zero])
  rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs] at h2
  calc inner ℝ (z + d • x₀) (w : E3) ^ 2 = |inner ℝ (z + d • x₀) (w : E3)| ^ 2 := (sq_abs _).symm
    _ ≤ (S * √h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2.le 2
    _ = S ^ 2 * h := by rw [mul_pow, Real.sq_sqrt hh.le]

/-- The integral over launches, as a kernel. -/
theorem capInner_eq (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1)
    (hF : ∀ z, r < ‖z‖ → F z = 0) (hFm : Measurable F) (hm : ∀ z, |F z| ≤ m) (z : E3) :
    ∫ w : Dir, capWeight ψ x₀ d h z w * (∫ t : ℝ, F (z + t • (w : E3)))
      ∂(volume : Measure E3).toSphere = ∫ v, capK ψ h (z + d • x₀) v * F (z + v) := by
  have hw0 : Measurable fun l => gaussCut ψ (l / √h) :=
    (measurable_gaussCut hψ).comp (measurable_id.div_const _)
  have hT : ∀ v, ‖z‖ + r < ‖v‖ → F (z + v) = 0 := fun v hv => hF _ (by
    have h3 := norm_sub_le (z + v) z
    rw [add_sub_cancel_left] at h3
    linarith)
  have := integral_dir_eq_kernel (w₀ := fun l => gaussCut ψ (l / √h)) (y := z + d • x₀)
    (F := fun v => F (z + v)) (B := 1) (m := m) hw0
    (fun l => abs_gaussCut_le h0 h1 _) (hFm.comp (measurable_const_add z)) (fun v => hm _) hT
  refine this.trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
  simp only [halfC, capK, neg_div]

/-- Change of frame in the inner integral. -/
theorem inner_framed (O : E3 ≃ₗᵢ[ℝ] E3) (p : E3) :
    ∫ v, capK ψ h (O.symm p) v * F (O.symm p - d • x₀ + v) =
      ∫ p', capK ψ h p (p' - p) * framed O x₀ d F p' := by
  have e3 : ∀ v, capK ψ h (O.symm p) v * F (O.symm p - d • x₀ + v) =
      (fun y => capK ψ h p y * framed O x₀ d F (p + y)) (O v) := by
    intro v
    have i1 : inner ℝ (O.symm p) v = inner ℝ p (O v) := by
      rw [← O.inner_map_map, O.apply_symm_apply]
    have i2 : O.symm p - d • x₀ + v = O.symm p + v - d • x₀ := by abel
    simp only [capK, i1, O.norm_map, framed, map_add, O.symm_apply_apply, i2]
  simp only [e3]
  rw [O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
    (fun y => capK ψ h p y * framed O x₀ d F (p + y)),
    ← integral_sub_right_eq_self _ p]
  simp only [add_sub_cancel]

/-- The cap form as a double integral in the frame `O`. -/
theorem capForm_eq_framed {r₀ R S : ℝ} (hR : 0 < R) (hrR : r < R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) (hh : 0 < h)
    (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) (hS : ∀ l, S ≤ |l| → ψ l = 0)
    (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) (hFm : Measurable F) (hm : ∀ z, |F z| ≤ m) :
    capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F =
      ∫ p, Real.exp ((‖p‖ ^ 2 - ((1 + d) * r - η) ^ 2) / h) * framed O x₀ d F p *
        ∫ p', capK ψ h p (p' - p) * framed O x₀ d F p' := by
  rw [capForm_euclid (W := fun h => capWeight ψ x₀ d h) hR hrR hx hd hr₀ hρ hcl
    (fun z _ w hw => capWeight_support hh hS hw) hF]
  simp only [capInner_eq hψ h0 h1 (fun z hz => hF z fun hc => absurd hc.1 (not_le.2 hz)) hFm hm]
  set A : E3 → ℝ := fun z => Real.exp (2 * capDepth x₀ d r η z / h) * F z *
    ∫ v, capK ψ h (z + d • x₀) v * F (z + v) with hA
  have e1 : ∫ z, A z = ∫ p, A (O.symm p - d • x₀) := by
    rw [O.symm.measurePreserving.integral_comp O.symm.toHomeomorph.measurableEmbedding
      (fun y => A (y - d • x₀)), integral_sub_right_eq_self]
  rw [e1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e2 : 2 * capDepth x₀ d r η (O.symm p - d • x₀) / h =
      (‖p‖ ^ 2 - ((1 + d) * r - η) ^ 2) / h := by
    rw [capDepth, sub_add_cancel, O.symm.norm_map]; ring
  simp only [hA, sub_add_cancel, e2, inner_framed]
  rfl

/-- **The cap form in scaled coordinates, exactly.**
`capForm = h³ ∫∫ û(ζ) K(ζ, ζ') û(ζ') dζ' dζ`. The Jacobians are inside `û`. -/
theorem framed_eq_scaled (hh : 0 < h) {f : E3 → ℝ} (hf : ∀ p, f p ≠ 0 → p ∈ upper) :
    (∫ p, Real.exp ((‖p‖ ^ 2 - c ^ 2) / h) * f p * ∫ p', capK ψ h p (p' - p) * f p') =
      h ^ 3 * ∫ ζ, scaled h c f ζ * ∫ ζ', scaledK ψ h c ζ ζ' * scaled h c f ζ' := by
  have e0 : ∀ ζ, ∫ ζ', scaledK ψ h c ζ ζ' * scaled h c f ζ' =
      (h ^ 2)⁻¹ * ∫ p', Real.exp (chart h c p' 2) * f p' * scaledK ψ h c ζ (chart h c p') := by
    intro ζ
    rw [← integral_scaled hh hf]
    exact integral_congr_ae (Eventually.of_forall fun ζ' => mul_comm _ _)
  simp only [e0]
  rw [integral_scaled hh hf, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : f p = 0
  · simp [hp]
  simp only
  have hu := hf p hp
  rw [show (‖p‖ ^ 2 - c ^ 2) / h = chart h c p 2 + chart h c p 2 by
    rw [chart_two]; field_simp; ring, Real.exp_add]
  have e1 : ∀ p', capK ψ h p (p' - p) * f p' = (h⁻¹ * Real.exp (-chart h c p 2)) *
      (Real.exp (chart h c p' 2) * f p' * scaledK ψ h c (chart h c p) (chart h c p')) := by
    intro p'
    by_cases hp' : f p' = 0
    · simp [hp']
    rw [capK_eq (c := c) hh, scaledK, unchart_chart hh hu, unchart_chart hh (hf p' hp'),
      sub_eq_add_neg (chart h c p' 2), Real.exp_add]
    ring
  simp only [e1]
  rw [integral_const_mul]
  have e5 : Real.exp (chart h c p 2) * Real.exp (-chart h c p 2) = 1 := by
    rw [← Real.exp_add]; simp
  set J := ∫ p', Real.exp (chart h c p' 2) * f p' * scaledK ψ h c (chart h c p) (chart h c p')
  have e6 : h ^ 3 * (h ^ 2)⁻¹ * (h ^ 2)⁻¹ = h⁻¹ := by field_simp
  calc _ = h⁻¹ * (Real.exp (chart h c p 2) * f p) * J *
        (Real.exp (chart h c p 2) * Real.exp (-chart h c p 2)) := by ring
    _ = _ := by rw [e5, ← e6]; ring

end CapScaled

/-! ## Comparison of the two kernels -/

section Compare

variable {ψ ψ' : ℝ → ℝ} {L : ℝ}

/-- Derivative of `wK` in the distance. -/
theorem hasDerivAt_wK (hd : ∀ l, HasDerivAt ψ (ψ' l) l) {ρ : ℝ} (hρ : 0 < ρ) (X : ℝ) :
    HasDerivAt (fun ρ => wK ψ ρ X)
      (Real.exp (-(X / ρ) ^ 2 - ρ ^ 2 / 4) / ρ ^ 3 *
        ((2 * (X / ρ) ^ 2 - ρ ^ 2 / 2 - 2) * (ψ (slopeAt ρ X) + ψ (-slopeAt ρ X)) -
          (X / ρ + ρ / 2) * (ψ' (slopeAt ρ X) - ψ' (-slopeAt ρ X)))) ρ := by
  have h1 : HasDerivAt (fun ρ : ℝ => X / ρ) (-X / ρ ^ 2) ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hρ.ne').const_mul X
  have h2 : HasDerivAt (fun ρ => slopeAt ρ X) (-X / ρ ^ 2 - 1 / 2) ρ :=
    h1.sub ((hasDerivAt_id ρ).div_const 2)
  have h3 : HasDerivAt (fun ρ : ℝ => Real.exp (-(X / ρ) ^ 2 - ρ ^ 2 / 4))
      (Real.exp (-(X / ρ) ^ 2 - ρ ^ 2 / 4) *
        (-(2 * (X / ρ) * (-X / ρ ^ 2)) - 2 * ρ / 4)) ρ := by
    have := ((h1.pow 2).neg.sub (((hasDerivAt_id ρ).pow 2).div_const 4)).exp
    simpa using this
  have h4 : HasDerivAt (fun ρ => ψ (slopeAt ρ X) + ψ (-slopeAt ρ X))
      (ψ' (slopeAt ρ X) * (-X / ρ ^ 2 - 1 / 2) +
        ψ' (-slopeAt ρ X) * -(-X / ρ ^ 2 - 1 / 2)) ρ :=
    ((hd _).comp ρ h2).add ((hd _).comp ρ h2.neg)
  have h5 := (h3.mul h4).div ((hasDerivAt_id ρ).pow 2) (by simpa using hρ.ne')
  refine h5.congr_deriv ?_
  simp only [Pi.pow_apply, id, Pi.mul_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- The profile that dominates the difference of the kernels. -/
def profE (s X : ℝ) : ℝ := Real.exp (-((X / s) ^ 2 / 4) - s ^ 2 / 8) / s ^ 2

theorem profE_nonneg (s X : ℝ) : 0 ≤ profE s X := by unfold profE; positivity

theorem abs_wK_sub_le (hd : ∀ l, HasDerivAt ψ (ψ' l) l) (hL : ∀ l, |ψ' l| ≤ L)
    (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hr : r ^ 2 ≤ 2 * s ^ 2) (X : ℝ) :
    |wK ψ r X - wK ψ s X| ≤ (8 + 2 * L) * ((r - s) / s) * profE s X := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have key : ∀ ρ ∈ Icc s r, ‖Real.exp (-(X / ρ) ^ 2 - ρ ^ 2 / 4) / ρ ^ 3 *
        ((2 * (X / ρ) ^ 2 - ρ ^ 2 / 2 - 2) * (ψ (slopeAt ρ X) + ψ (-slopeAt ρ X)) -
          (X / ρ + ρ / 2) * (ψ' (slopeAt ρ X) - ψ' (-slopeAt ρ X)))‖ ≤
      (8 + 2 * L) * profE s X / s := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hs.trans_le hρ.1
    set a := X / ρ with ha
    set y := a ^ 2 / 2 + ρ ^ 2 / 8 with hy
    have hy0 : 0 ≤ y := by positivity
    have b1 : |(2 * a ^ 2 - ρ ^ 2 / 2 - 2) * (ψ (slopeAt ρ X) + ψ (-slopeAt ρ X)) -
          (a + ρ / 2) * (ψ' (slopeAt ρ X) - ψ' (-slopeAt ρ X))| ≤ (8 + 2 * L) * (1 + y) := by
      have c1 : |2 * a ^ 2 - ρ ^ 2 / 2 - 2| ≤ 4 * y + 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg a, sq_nonneg ρ]
      have c2 : |ψ (slopeAt ρ X) + ψ (-slopeAt ρ X)| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg (h0 _) (h0 _))]
        linarith [h1 (slopeAt ρ X), h1 (-slopeAt ρ X)]
      have c3 : |a + ρ / 2| ≤ 1 + y := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1),
          sq_nonneg (ρ / 2 - 1), sq_nonneg (ρ / 2 + 1)]
      have c4 : |ψ' (slopeAt ρ X) - ψ' (-slopeAt ρ X)| ≤ 2 * L :=
        (abs_sub _ _).trans (by linarith [hL (slopeAt ρ X), hL (-slopeAt ρ X)])
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have d1 := mul_le_mul c1 c2 (abs_nonneg _) (by positivity)
      have d2 := mul_le_mul c3 c4 (abs_nonneg _) (by positivity)
      nlinarith
    have b2 : Real.exp (-a ^ 2 - ρ ^ 2 / 4) * (1 + y) ≤ Real.exp (-y) := by
      have e : -a ^ 2 - ρ ^ 2 / 4 = -y + -y := by rw [hy]; ring
      have e2 : (1 + y) ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have e3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      rw [e, Real.exp_add, mul_assoc]
      refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
      exact (mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le).trans_eq e3
    have b3 : Real.exp (-y) ≤ Real.exp (-((X / s) ^ 2 / 4) - s ^ 2 / 8) := by
      refine Real.exp_le_exp.2 ?_
      have f1 : (X / s) ^ 2 ≤ 2 * a ^ 2 := by
        rw [ha, div_pow, div_pow, div_le_iff₀ (by positivity)]
        have : ρ ^ 2 ≤ 2 * s ^ 2 := (pow_le_pow_left₀ hρ0.le hρ.2 2).trans hr
        calc X ^ 2 = X ^ 2 / ρ ^ 2 * ρ ^ 2 := by field_simp
          _ ≤ X ^ 2 / ρ ^ 2 * (2 * s ^ 2) := by gcongr
          _ = _ := by ring
      have f2 : s ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hs.le hρ.1 2
      rw [hy]; linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc Real.exp (-a ^ 2 - ρ ^ 2 / 4) / ρ ^ 3 * _
        ≤ Real.exp (-a ^ 2 - ρ ^ 2 / 4) / ρ ^ 3 * ((8 + 2 * L) * (1 + y)) := by gcongr
      _ = (8 + 2 * L) * (Real.exp (-a ^ 2 - ρ ^ 2 / 4) * (1 + y)) / ρ ^ 3 := by ring
      _ ≤ (8 + 2 * L) * Real.exp (-((X / s) ^ 2 / 4) - s ^ 2 / 8) / s ^ 3 := by
          gcongr
          · exact b2.trans b3
          · exact hρ.1
      _ = _ := by unfold profE; field_simp
  have h2 := (convex_Icc s r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun ρ => wK ψ ρ X)
    (fun ρ (hρ : ρ ∈ Icc s r) => (hasDerivAt_wK hd (hs.trans_le hρ.1) X).hasDerivWithinAt)
    key (left_mem_Icc.2 hsr) (right_mem_Icc.2 hsr)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hsr)] at h2
  exact h2.trans_eq (by ring)

variable {S : ℝ} {h c ρ₁ M : ℝ} {p p' : E3}

theorem wK_zero (ψ : ℝ → ℝ) (X : ℝ) : wK ψ 0 X = 0 := by simp [wK]

theorem abs_slope_lt (hS : ∀ l, S ≤ |l| → ψ l = 0) {r X : ℝ} (hr : wK ψ r X ≠ 0) :
    |slopeAt r X| < S := by
  by_contra hc
  exact hr (by rw [wK, hS _ (not_lt.1 hc), hS _ (by rw [abs_neg]; exact not_lt.1 hc)]; simp)

/-- Cauchy-Schwarz in the tangential plane. -/
theorem abs_tan_le (a b : E3) : |a 0 * b 0 + a 1 * b 1| ≤ √(tanSq a) * √(tanSq b) := by
  rw [← Real.sqrt_mul (tanSq_nonneg a), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold tanSq; nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0)]

theorem inner_eq_tan (a b : E3) : inner ℝ a b = (a 0 * b 0 + a 1 * b 1) + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- **The normal displacement is small where a kernel is not zero.** -/
theorem normal_le (hh : 0 < h) (hS : ∀ l, S ≤ |l| → ψ l = 0) (hM : 0 ≤ M)
    (hp : ρ₁ ≤ p 2) (hp' : ρ₁ ≤ p' 2) (ht : tanSq p ≤ M ^ 2 * h) (ht' : tanSq p' ≤ M ^ 2 * h)
    (hne : wK ψ (‖p' - p‖ / √h) (chart h c p' 2 - chart h c p 2) ≠ 0 ∨
      wK ψ (√(tanSq (p' - p)) / √h) (chart h c p' 2 - chart h c p 2) ≠ 0) :
    ρ₁ * |(p' - p) 2| ≤ (S + 2 * M) * √h * ‖p' - p‖ := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs2 : √h * √h = h := Real.mul_self_sqrt hh.le
  have hsq : ∀ q : E3, tanSq q ≤ M ^ 2 * h → √(tanSq q) ≤ M * √h := fun q hq => by
    rw [show M * √h = √(M ^ 2 * h) by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]]
    exact Real.sqrt_le_sqrt hq
  set v := p' - p with hv
  set X := chart h c p' 2 - chart h c p 2 with hX
  have hT : √(tanSq v) ≤ ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_tanSq]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 2)])
  have e1 : h * X = inner ℝ p v + ‖v‖ ^ 2 / 2 := by
    have : ‖p'‖ ^ 2 = ‖p‖ ^ 2 + 2 * inner ℝ p v + ‖v‖ ^ 2 := by
      rw [← norm_add_sq_real]; congr 2; rw [hv]; abel
    rw [hX, chart_two, chart_two, this]; field_simp; ring
  have hv0 := norm_nonneg v
  have hpt := hsq p ht
  have hpt' := hsq p' ht'
  have hM' : 0 ≤ M * √h := by positivity
  rcases eq_or_ne (wK ψ (‖v‖ / √h) X) 0 with h1 | h1
  · -- the model kernel is not zero
    have h2 := hne.resolve_left (not_not.2 h1)
    have hS1 := abs_slope_lt hS h2
    have hT0 : 0 < √(tanSq v) := by
      refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h3 => h2 ?_
      rw [← h3, zero_div, wK_zero]
    set T := √(tanSq v) with hTdef
    have k1 : |h * X - T ^ 2 / 2| ≤ S * √h * T := by
      have : h * X - T ^ 2 / 2 = slopeAt (T / √h) X * (√h * T) := by
        rw [slopeAt]; field_simp; rw [show √h ^ 2 = h by rw [sq, hs2]]; ring
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < √h * T), mul_assoc]
      exact mul_le_mul_of_nonneg_right hS1.le (by positivity)
    have k2 : T ≤ 2 * M * √h := by
      have t1 : T ≤ √(tanSq p') + √(tanSq p) := by
        rw [hTdef]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have c1 := abs_tan_le p' p
        have c2 := neg_abs_le (p' 0 * p 0 + p' 1 * p 1)
        have e : tanSq v = tanSq p' + tanSq p - 2 * (p' 0 * p 0 + p' 1 * p 1) := by
          simp only [hv, tanSq, PiLp.sub_apply]; ring
        rw [e, add_sq, Real.sq_sqrt (tanSq_nonneg _), Real.sq_sqrt (tanSq_nonneg _)]
        nlinarith
      linarith
    -- midpoint identity
    have k3 : h * X = ((p + p') 0 / 2 * v 0 + (p + p') 1 / 2 * v 1) +
        (p 2 + p' 2) / 2 * v 2 := by
      rw [e1, inner_eq_tan, norm_sq_eq_tanSq]
      simp only [hv, tanSq, PiLp.sub_apply, PiLp.add_apply]; ring
    have k4 : |(p + p') 0 / 2 * v 0 + (p + p') 1 / 2 * v 1| ≤ M * √h * T := by
      have c1 := abs_tan_le p v
      have c2 := abs_tan_le p' v
      have e : (p + p') 0 / 2 * v 0 + (p + p') 1 / 2 * v 1 =
          ((p 0 * v 0 + p 1 * v 1) + (p' 0 * v 0 + p' 1 * v 1)) / 2 := by
        simp only [PiLp.add_apply]; ring
      rw [e, abs_div, abs_two]
      have c3 := abs_add_le (p 0 * v 0 + p 1 * v 1) (p' 0 * v 0 + p' 1 * v 1)
      have c4 := mul_le_mul_of_nonneg_right hpt hT0.le
      have c5 := mul_le_mul_of_nonneg_right hpt' hT0.le
      linarith
    have k5 : ρ₁ * |v 2| ≤ |(p 2 + p' 2) / 2 * v 2| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((by linarith : ρ₁ ≤ (p 2 + p' 2) / 2).trans
        (le_abs_self _)) (abs_nonneg _)
    have k6 : (p 2 + p' 2) / 2 * v 2 = (h * X - T ^ 2 / 2) + T ^ 2 / 2 -
        ((p + p') 0 / 2 * v 0 + (p + p') 1 / 2 * v 1) := by linarith
    have k7 : |T ^ 2 / 2| ≤ M * √h * T := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have k8 : |(p 2 + p' 2) / 2 * v 2| ≤ S * √h * T + M * √h * T + M * √h * T := by
      rw [k6]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k7)) k4)
    have hS0 : 0 ≤ S := (abs_nonneg _).trans hS1.le
    calc ρ₁ * |v 2| ≤ (S + 2 * M) * √h * T := by linarith
      _ ≤ _ := by gcongr
  · -- the cap kernel is not zero
    have hS1 := abs_slope_lt hS h1
    have hS0 : 0 ≤ S := (abs_nonneg _).trans hS1.le
    have hv1 : 0 < ‖v‖ := by
      refine lt_of_le_of_ne hv0 fun h3 => h1 ?_
      rw [← h3, zero_div, wK_zero]
    have k1 : |inner ℝ p v| ≤ S * √h * ‖v‖ := by
      have : (inner ℝ p v : ℝ) = slopeAt (‖v‖ / √h) X * (√h * ‖v‖) := by
        rw [slopeAt, ← sub_eq_iff_eq_add.2 e1]; field_simp
        rw [show √h ^ 2 = h by rw [sq, hs2]]; ring
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < √h * ‖v‖), mul_assoc]
      exact mul_le_mul_of_nonneg_right hS1.le (by positivity)
    have k2 := abs_tan_le p v
    have k3 : p 2 * v 2 = inner ℝ p v - (p 0 * v 0 + p 1 * v 1) := by rw [inner_eq_tan]; ring
    have k4 : ρ₁ * |v 2| ≤ |p 2 * v 2| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hp.trans (le_abs_self _)) (abs_nonneg _)
    have k5 : |p 2 * v 2| ≤ S * √h * ‖v‖ + M * √h * ‖v‖ := by
      rw [k3]
      refine (abs_sub _ _).trans (add_le_add k1 (k2.trans ?_))
      exact mul_le_mul hpt hT (Real.sqrt_nonneg _) hM'
    have k6 : 0 ≤ M * √h * ‖v‖ := by positivity
    linarith

theorem sqrt_tanSq_chart_sub (hh : 0 < h) (p p' : E3) :
    √(tanSq (chart h c p' - chart h c p)) = √(tanSq (p' - p)) / √h := by
  rw [← Real.sqrt_div (tanSq_nonneg _)]
  congr 1
  simp only [tanSq, PiLp.sub_apply, chart_zero, chart_one, ← sub_div, div_pow, Real.sq_sqrt hh.le]
  ring

/-- **The remainder kernel is `O(h)`**, with `κ = (S + 2 M) / ρ₁`. -/
theorem abs_scaledK_sub_le (hh : 0 < h) (hd : ∀ l, HasDerivAt ψ (ψ' l) l)
    (hL : ∀ l, |ψ' l| ≤ L) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1)
    (hS : ∀ l, S ≤ |l| → ψ l = 0) (hM : 0 ≤ M)
    (hp : ρ₁ ≤ p 2) (hp' : ρ₁ ≤ p' 2) (hρ₁ : 0 < ρ₁) (ht : tanSq p ≤ M ^ 2 * h)
    (ht' : tanSq p' ≤ M ^ 2 * h) (hκ : ((S + 2 * M) / ρ₁) ^ 2 * h ≤ 1 / 2) :
    |scaledK ψ h c (chart h c p) (chart h c p') -
        wK ψ √(tanSq (chart h c p' - chart h c p)) ((chart h c p' - chart h c p) 2)| ≤
      (12 + 3 * L) * (((S + 2 * M) / ρ₁) ^ 2 * h) *
        profE √(tanSq (chart h c p' - chart h c p)) ((chart h c p' - chart h c p) 2) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs2 : √h ^ 2 = h := Real.sq_sqrt hh.le
  rw [scaledK, unchart_chart hh (hρ₁.trans_le hp), unchart_chart hh (hρ₁.trans_le hp'),
    sqrt_tanSq_chart_sub hh]
  have eX : (chart h c p' - chart h c p) 2 = chart h c p' 2 - chart h c p 2 := rfl
  rw [eX]
  set X := chart h c p' 2 - chart h c p 2 with hX
  set r := ‖p' - p‖ / √h with hr
  set s := √(tanSq (p' - p)) / √h with hsdef
  set κ := (S + 2 * M) / ρ₁ with hκdef
  have hrhs : 0 ≤ (12 + 3 * L) * (κ ^ 2 * h) * profE s X :=
    mul_nonneg (by positivity) (profE_nonneg _ _)
  by_cases hne : wK ψ r X ≠ 0 ∨ wK ψ s X ≠ 0
  swap
  · push Not at hne
    rw [hne.1, hne.2, sub_self, abs_zero]; exact hrhs
  have hN := normal_le hh hS hM hp hp' ht ht' hne
  have hr0 : 0 ≤ r := by positivity
  have hs0 : 0 ≤ s := by positivity
  have k1 : r ^ 2 = s ^ 2 + (p' - p) 2 ^ 2 / h := by
    rw [hr, hsdef, div_pow, div_pow, hs2, Real.sq_sqrt (tanSq_nonneg _), norm_sq_eq_tanSq]; ring
  have k2 : (p' - p) 2 ^ 2 / h ≤ κ ^ 2 * h * r ^ 2 := by
    have : |(p' - p) 2| ≤ κ * √h * ‖p' - p‖ := by
      rw [hκdef, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hρ₁]; linarith
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs, mul_pow, mul_pow, hs2] at this
    have er : r ^ 2 = ‖p' - p‖ ^ 2 / h := by rw [hr, div_pow, hs2]
    rw [div_le_iff₀ hh, er]
    refine this.trans_eq ?_
    field_simp
  have k3 : r ^ 2 ≤ 2 * s ^ 2 := by nlinarith [sq_nonneg r]
  have hsr : s ≤ r := by
    refine (pow_le_pow_iff_left₀ hs0 hr0 two_ne_zero).1 ?_
    rw [k1]; have : 0 ≤ (p' - p) 2 ^ 2 / h := by positivity
    linarith
  rcases hs0.eq_or_lt with hs1 | hs1
  · have : r = 0 := by
      have : r ^ 2 ≤ 0 := by rw [← hs1] at k3; simpa using k3
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg r))
    rw [this, ← hs1, sub_self, abs_zero]
    rw [← hs1] at hrhs; exact hrhs
  refine (abs_wK_sub_le hd hL h0 h1 hs1 hsr k3 X).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (profE_nonneg _ _)
  have k4 : (r - s) / s ≤ 3 / 2 * (κ ^ 2 * h) := by
    rw [div_le_iff₀ hs1]
    have hr1 : 0 < r := hs1.trans_le hsr
    have k5 : r - s ≤ κ ^ 2 * h * r := by
      have : (r - s) * r ≤ κ ^ 2 * h * r * r := by nlinarith
      exact le_of_mul_le_mul_right this hr1
    have k6 : r ≤ 3 / 2 * s := by nlinarith
    have : κ ^ 2 * h * r ≤ κ ^ 2 * h * (3 / 2 * s) :=
      mul_le_mul_of_nonneg_left k6 (by positivity)
    linarith
  calc (8 + 2 * L) * ((r - s) / s) ≤ (8 + 2 * L) * (3 / 2 * (κ ^ 2 * h)) := by gcongr
    _ = _ := by ring

/-- `profE` is integrable over `ℝ³`. -/
theorem integrable_profE : Integrable fun v : E3 => profE √(tanSq v) (v 2) := by
  set G : E3 → ℝ := fun v => Real.exp (-((v 2 / √(tanSq v)) ^ 2 / 4) - √(tanSq v) ^ 2 / 8) with hG
  have hGm : Measurable G := by
    have := continuous_tanSq.measurable
    have h2 : Measurable fun v : E3 => v 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable
    rw [hG]; fun_prop
  have h1 : Integrable (fun q : ℝ × ℝ => Real.exp (-(1 / 4) * q.1 ^ 2) *
      Real.exp (-(1 / 8) * q.2 ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).mul_prod (integrable_exp_neg_mul_sq (by norm_num))
  have h2 := (integrable_const (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
    (1 : ℝ)).mul_prod h1
  have h3 := (measurePreserving_straighten (α := fun _ => 1 / 2)
    continuous_const).integrable_comp_of_integrable h2
  have h4 : Integrable (fun p => G (bend p)) (paramMeasure.restrict fwd) := by
    refine h3.integrableOn.congr ((ae_restrict_iff' measurableSet_fwd).2
      (Eventually.of_forall fun p hp => ?_))
    have hp' : 0 < p.2.2 := hp
    have e1 : tanSq (bend p) = p.2.2 ^ 2 := by
      have := Real.cos_sq_add_sin_sq p.1
      simp only [tanSq, bend, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination p.2.2 ^ 2 * this
    have e2 : bend p 2 = p.2.1 * p.2.2 + p.2.2 ^ 2 / 2 := by simp [bend]
    simp only [hG, Function.comp, straighten, e1, e2, Real.sqrt_sq hp'.le, one_mul]
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h5 := (measurePreserving_bend.integrable_comp hGm.aestronglyMeasurable).1 h4
  rw [integrable_withDensity_iff_integrable_smul' measurable_tanDens
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h5
  refine h5.congr (Eventually.of_forall fun v => ?_)
  simp only [hG, profE]
  rw [tanDens, ENNReal.toReal_ofReal (inv_nonneg.2 (tanSq_nonneg v)), smul_eq_mul,
    Real.sq_sqrt (tanSq_nonneg v)]
  ring

/-- The mass of `profE`. -/
def massE : ℝ := ∫ v : E3, profE √(tanSq v) (v 2)

theorem massE_nonneg : 0 ≤ massE := integral_nonneg fun _ => profE_nonneg _ _

end Compare

/-! ## The cap form and the model form -/

section Main

open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D

theorem toReal_eLpNorm_sq {a : E3 → ℂ} (ha : MemLp a 2) :
    (eLpNorm a 2 volume).toReal ^ 2 = ∫ z, ‖a z‖ ^ 2 := by
  have hI : 0 ≤ ∫ z, ‖a z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [ha.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_two, ← Real.rpow_mul hI]; norm_num

variable {ψ ψ' : ℝ → ℝ} {û : E3 → ℝ} {K : E3 → E3 → ℝ} {b C L : ℝ}

/-- The model kernel as a function on `ℝ³`. -/
def modelK (ψ : ℝ → ℝ) (v : E3) : ℝ := wK ψ √(tanSq v) (v 2)

/-- The dominating kernel as a function on `ℝ³`. -/
def domK (v : E3) : ℝ := profE √(tanSq v) (v 2)

theorem measurable_two : Measurable fun v : E3 => v 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable

theorem measurable_wK (hψ : Continuous ψ) : Measurable fun q : ℝ × ℝ => wK ψ q.1 q.2 := by
  have := hψ.measurable
  unfold wK slopeAt; fun_prop

theorem measurable_comp_two {X : Type*} [MeasurableSpace X] {G : ℝ → ℝ → ℝ}
    (hG : Measurable fun q : ℝ × ℝ => G q.1 q.2) {a b : X → ℝ} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun v => G (a v) (b v) :=
  hG.comp (ha.prodMk hb)

theorem measurable_modelK (hψ : Continuous ψ) : Measurable (modelK ψ) := by
  have h1 : Measurable fun v : E3 => √(tanSq v) := by
    have := measurable_two
    unfold tanSq
    fun_prop
  exact measurable_comp_two (measurable_wK hψ) h1 measurable_two

/-- The model operator on a real function, as a real kernel integral. -/
theorem launchOp_ofReal (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1)
    (hu : Measurable û) (hb : ∀ v, |û v| ≤ b) (ζ : E3) :
    Integrable (fun ζ' => modelK ψ (ζ' - ζ) * û ζ') ∧
    launchOp (fun _ => 1 / 2) ψ 1 (fun v => (û v : ℂ)) ζ =
      ((∫ ζ', modelK ψ (ζ' - ζ) * û ζ' : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := launchOp_eq_kernel (g := fun v => (û v : ℂ)) (m := b) hψ h0 h1
    (Complex.measurable_ofReal.comp hu) (fun v => by rw [Complex.norm_real]; exact hb v) ζ
  have i' : Integrable fun v => modelK ψ v * û (ζ + v) := by
    refine i.re.congr (Eventually.of_forall fun v => ?_)
    simp only [modelK, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have i2 := i'.comp_sub_right ζ
  simp only [add_sub_cancel] at i2
  refine ⟨i2, ?_⟩
  rw [e, ← integral_sub_right_eq_self _ ζ, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [add_sub_cancel, modelK, Complex.ofReal_mul]

theorem integrable_launchForm (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1)
    {U : E3 → ℂ} (hU : MemLp U 2) :
    Integrable fun z => conj (U z) * launchOp (fun _ => 1 / 2) ψ 1 U z := by
  have h := (integrable_formIntegrand (integrable_launchWeight bendBounds_half hψ h0 h1)
    (continuous_bentCurve bendBounds_half.cont 1).measurable hU hU).integral_prod_left
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [formIntegrand]
  rw [integral_const_mul]
  rfl

/-- The dominating form. -/
theorem domForm (hu2 : MemLp (fun v => (û v : ℂ)) 2) :
    Integrable (fun ζ => |û ζ| * ∫ ζ', domK (ζ' - ζ) * |û ζ'|) ∧
      ∫ ζ, |û ζ| * ∫ ζ', domK (ζ' - ζ) * |û ζ'| ≤ massE * ∫ ζ, û ζ ^ 2 := by
  have hA : MemLp (fun v => ((|û v| : ℝ) : ℂ)) 2 := by
    have := hu2.norm.ofReal (K := ℂ)
    refine (memLp_congr_ae (Eventually.of_forall fun v => ?_)).1 this
    simp only [Complex.norm_real, Real.norm_eq_abs]; rfl
  have hI : Integrable domK := integrable_profE
  have hi := (integrable_formIntegrand hI measurable_id hA hA).integral_prod_left
  have e : ∀ ζ, ∫ v, formIntegrand domK id (fun v => ((|û v| : ℝ) : ℂ))
      (fun v => ((|û v| : ℝ) : ℂ)) (ζ, v) =
        ((|û ζ| * ∫ ζ', domK (ζ' - ζ) * |û ζ'| : ℝ) : ℂ) := by
    intro ζ
    simp only [formIntegrand, id, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, integral_const_mul, ← integral_sub_right_eq_self _ ζ]
    simp only [add_sub_cancel]
  simp only [e] at hi
  have hi' : Integrable fun ζ => |û ζ| * ∫ ζ', domK (ζ' - ζ) * |û ζ'| :=
    hi.re.congr (Eventually.of_forall fun ζ => Complex.ofReal_re _)
  refine ⟨hi', ?_⟩
  have hb := norm_lineForm_le hI measurable_id hA hA
  rw [lineForm_eq_integral hI measurable_id hA hA,
    integral_prod _ (integrable_formIntegrand hI measurable_id hA hA)] at hb
  simp only [e] at hb
  rw [integral_complex_ofReal, Complex.norm_real, ← sq, toReal_eLpNorm_sq hA] at hb
  refine (le_abs_self _).trans (hb.trans_eq ?_)
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun v =>
      Real.norm_of_nonneg (profE_nonneg _ _))
  · exact integral_congr_ae (Eventually.of_forall fun v => by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_abs, sq_abs])

/-- **A kernel close to the model kernel.** If `|K - modelK| ≤ C domK` where `û` lives, the form of
`K` is the form of `launchOp` up to `C · massE · ‖û‖²`. -/
theorem form_eq_launch_add (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1)
    (hu : Measurable û) (hb : ∀ v, |û v| ≤ b) (hu2 : MemLp (fun v => (û v : ℂ)) 2)
    (hKm : Measurable fun q : E3 × E3 => K q.1 q.2)
    (hC0 : 0 ≤ C)
    (hK : ∀ ζ ζ', û ζ ≠ 0 → û ζ' ≠ 0 → |K ζ ζ' - modelK ψ (ζ' - ζ)| ≤ C * domK (ζ' - ζ)) :
    ∃ E : ℝ, |E| ≤ C * massE * ∫ ζ, û ζ ^ 2 ∧ ∫ ζ, û ζ * ∫ ζ', K ζ ζ' * û ζ' =
      (∫ ζ, conj (û ζ : ℂ) *
        launchOp (fun _ => 1 / 2) ψ 1 (fun v => (û v : ℂ)) ζ).re + E := by
  set D : E3 → E3 → ℝ := fun ζ ζ' => (K ζ ζ' - modelK ψ (ζ' - ζ)) * û ζ' with hD
  have hsub : Measurable fun q : E3 × E3 => q.2 - q.1 := measurable_snd.sub measurable_fst
  have hDm : Measurable fun q : E3 × E3 => D q.1 q.2 :=
    (hKm.sub ((measurable_modelK hψ).comp hsub)).mul (hu.comp measurable_snd)
  have hdom : ∀ ζ, û ζ ≠ 0 → ∀ ζ', |D ζ ζ'| ≤ C * (domK (ζ' - ζ) * |û ζ'|) := by
    intro ζ hζ ζ'
    by_cases hz : û ζ' = 0
    · simp [hD, hz]
    · rw [hD, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hK ζ ζ' hζ hz) (abs_nonneg _)
  have hQ : ∀ ζ, Integrable fun ζ' => C * (domK (ζ' - ζ) * |û ζ'|) := fun ζ => by
    have hI : Integrable domK := integrable_profE
    exact ((hI.comp_sub_right ζ).mul_bdd (c := b) hu.norm.aestronglyMeasurable
      (Eventually.of_forall fun v => by
        simpa using hb v)).const_mul C
  have hDi : ∀ ζ, û ζ ≠ 0 → Integrable (D ζ) := fun ζ hζ =>
    (hQ ζ).mono' (hDm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hdom ζ hζ))
  have hsplit : ∀ ζ, û ζ * ∫ ζ', K ζ ζ' * û ζ' =
      û ζ * (∫ ζ', modelK ψ (ζ' - ζ) * û ζ') + û ζ * ∫ ζ', D ζ ζ' := by
    intro ζ
    by_cases hζ : û ζ = 0
    · simp [hζ]
    rw [← mul_add, ← integral_add (launchOp_ofReal hψ h0 h1 hu hb ζ).1 (hDi ζ hζ)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ' => ?_)
    simp only [hD]; ring
  have hL : ∀ ζ, conj (û ζ : ℂ) * launchOp (fun _ => 1 / 2) ψ 1 (fun v => (û v : ℂ)) ζ =
      ((û ζ * ∫ ζ', modelK ψ (ζ' - ζ) * û ζ' : ℝ) : ℂ) := by
    intro ζ
    rw [(launchOp_ofReal hψ h0 h1 hu hb ζ).2, Complex.conj_ofReal, Complex.ofReal_mul]
  have hLi : Integrable fun ζ => û ζ * ∫ ζ', modelK ψ (ζ' - ζ) * û ζ' := by
    have := integrable_launchForm hψ h0 h1 hu2
    simp only [hL] at this
    exact this.re.congr (Eventually.of_forall fun ζ => Complex.ofReal_re _)
  obtain ⟨hdi, hdb⟩ := domForm hu2
  have hRle : ∀ ζ, |û ζ * ∫ ζ', D ζ ζ'| ≤
      C * (|û ζ| * ∫ ζ', domK (ζ' - ζ) * |û ζ'|) := by
    intro ζ
    by_cases hζ : û ζ = 0
    · simp [hζ]
    rw [abs_mul, mul_left_comm, ← integral_const_mul]
    have h := norm_integral_le_of_norm_le (f := D ζ) (hQ ζ)
      (Eventually.of_forall fun ζ' => hdom ζ hζ ζ')
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hRm : AEStronglyMeasurable (fun ζ => û ζ * ∫ ζ', D ζ ζ') volume :=
    hu.aestronglyMeasurable.mul
      (hDm.stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable
  have hRi : Integrable fun ζ => û ζ * ∫ ζ', D ζ ζ' :=
    (hdi.const_mul C).mono' hRm (Eventually.of_forall hRle)
  refine ⟨∫ ζ, û ζ * ∫ ζ', D ζ ζ', ?_, ?_⟩
  · have hC : ∫ ζ, C * (|û ζ| * ∫ ζ', domK (ζ' - ζ) * |û ζ'|) ≤ C * massE * ∫ ζ, û ζ ^ 2 := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hdb hC0
    exact (norm_integral_le_of_norm_le (f := fun ζ => û ζ * ∫ ζ', D ζ ζ') (hdi.const_mul C)
      (Eventually.of_forall fun ζ => hRle ζ)).trans hC
  · simp only [hsplit, hL]
    rw [integral_add hLi hRi, integral_complex_ofReal, Complex.ofReal_re]

end Main

/-! ## The rescaling theorem -/

section Rescaling

open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open scoped SchwartzMap ContDiff

variable {ψ ψ' : ℝ → ℝ} {F : E3 → ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {x₀ z₀ : E3}
  {h c d r η m L S M ρ₁ r₀ R : ℝ}

/-- `F` lives in the box of tangential radius `M √h` in the frame `O`, where the normal component
of the position is at least `ρ₁`. -/
def InBox (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d h M ρ₁ : ℝ) (F : E3 → ℝ) : Prop :=
  ∀ z, F z ≠ 0 → tanSq (O (z + d • x₀)) ≤ M ^ 2 * h ∧ ρ₁ ≤ O (z + d • x₀) 2

theorem InBox.framed (hb : InBox O x₀ d h M ρ₁ F) {p : E3} (hp : framed O x₀ d F p ≠ 0) :
    tanSq p ≤ M ^ 2 * h ∧ ρ₁ ≤ p 2 := by
  simpa [InBox] using hb _ hp

theorem scaled_ne_zero {f : E3 → ℝ} {ζ : E3} (hζ : scaled h c f ζ ≠ 0) :
    f (unchart h c ζ) ≠ 0 := fun h0 => hζ (by simp [scaled, h0])

theorem framed_norm_le (hF : ∀ z, r < ‖z‖ → F z = 0) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) {p : E3}
    (hp : framed O x₀ d F p ≠ 0) : ‖p‖ ≤ (1 + d) * r := by
  have h1 : ‖O.symm p - d • x₀‖ ≤ r := not_lt.1 fun hc => hp (hF _ hc)
  have h2 := norm_add_le (O.symm p - d • x₀) (d • x₀)
  rw [sub_add_cancel, O.symm.norm_map, norm_smul, hx, Real.norm_of_nonneg hd] at h2
  linarith

/-- The scaled function is bounded with bounded support. -/
theorem scaled_bound (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hM : 0 ≤ M) (hb : InBox O x₀ d h M ρ₁ F)
    (hF : ∀ z, r < ‖z‖ → F z = 0) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hm : ∀ z, |F z| ≤ m) :
    ∃ b B : ℝ, (∀ ζ, |scaled h c (framed O x₀ d F) ζ| ≤ b) ∧
      ∀ ζ, ζ ∉ Metric.closedBall 0 B → scaled h c (framed O x₀ d F) ζ = 0 := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  set A := (((1 + d) * r) ^ 2 + c ^ 2) / (2 * h) with hA
  have hA0 : 0 ≤ A := by positivity
  have key : ∀ ζ, scaled h c (framed O x₀ d F) ζ ≠ 0 →
      ρ₁ ≤ unchart h c ζ 2 ∧ |ζ 2| ≤ A ∧ tanSq ζ ≤ M ^ 2 := by
    intro ζ hζ
    have h1 := scaled_ne_zero hζ
    obtain ⟨h2, h3⟩ := hb.framed h1
    have h4 := framed_norm_le hF hx hd h1
    have e := chart_unchart hh (hρ₁.trans_le h3 : unchart h c ζ ∈ upper)
    refine ⟨h3, ?_, ?_⟩
    · rw [← e, chart_two, abs_div, abs_of_pos (by positivity : 0 < 2 * h), hA]
      have h5 : ‖unchart h c ζ‖ ^ 2 ≤ ((1 + d) * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      gcongr
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg c, sq_nonneg ‖unchart h c ζ‖]
    · rw [← tanSq_chart (c := c) hh, e, mul_comm] at h2
      exact le_of_mul_le_mul_right h2 hh
  refine ⟨Real.exp A * m / ρ₁, M + A, fun ζ => ?_, fun ζ hζ => ?_⟩
  · by_cases hz : scaled h c (framed O x₀ d F) ζ = 0
    · rw [hz, abs_zero]; positivity
    obtain ⟨h1, h2, -⟩ := key ζ hz
    rw [scaled, abs_div, abs_mul, Real.abs_exp, abs_of_pos (hρ₁.trans_le h1)]
    have h3 := (le_abs_self _).trans h2
    have h4 : |framed O x₀ d F (unchart h c ζ)| ≤ m := hm _
    gcongr
  · by_contra hz
    obtain ⟨-, h2, h3⟩ := key ζ hz
    refine hζ (mem_closedBall_zero_iff.2 ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_))
    rw [norm_sq_eq_tanSq]
    have h4 : ζ 2 ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [mul_nonneg hM hA0]

theorem measurable_scaledK (hψ : Continuous ψ) :
    Measurable fun q : E3 × E3 => scaledK ψ h c q.1 q.2 := by
  have h1 := measurable_unchart (h := h) (c := c)
  have ha : Measurable fun q : E3 × E3 => ‖unchart h c q.2 - unchart h c q.1‖ / √h :=
    ((h1.comp measurable_snd).sub (h1.comp measurable_fst)).norm.div_const _
  have hb : Measurable fun q : E3 × E3 => q.2 2 - q.1 2 :=
    (measurable_two.comp measurable_snd).sub (measurable_two.comp measurable_fst)
  exact measurable_comp_two (measurable_wK hψ) ha hb

theorem memLp_scaled (hFm : Measurable F) (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hM : 0 ≤ M)
    (hb : InBox O x₀ d h M ρ₁ F) (hF : ∀ z, r < ‖z‖ → F z = 0) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hm : ∀ z, |F z| ≤ m) :
    MemLp (fun ζ => (scaled h c (framed O x₀ d F) ζ : ℂ)) 2 := by
  obtain ⟨b, B, h1, h2⟩ := scaled_bound (c := c) hh hρ₁ hM hb hF hx hd hm
  refine (HasCompactSupport.intro (isCompact_closedBall 0 B) fun ζ hζ => ?_).memLp_of_bound
    (Complex.measurable_ofReal.comp (measurable_scaled
      (measurable_framed hFm))).aestronglyMeasurable b (Eventually.of_forall fun ζ => ?_)
  · rw [h2 ζ hζ, Complex.ofReal_zero]
  · rw [Complex.norm_real]; exact h1 ζ

/-- **The cap form is `launchOp` in scaled coordinates, up to `O(h)`.** On a box of tangential
radius `M √h`, with `û` the function in the scaled coordinates `(p₀/√h, p₁/√h, D/h)`,
`capForm = h³ (⟨û, launchOp (1/2) ψ I û⟩ + E)` and `|E| ≤ (12 + 3L) κ² h · massE · ‖û‖²`,
`κ = (S + 2M) / ρ₁`. -/
theorem capForm_eq_launchOp_add (hR : 0 < R) (hrR : r < R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) (hh : 0 < h)
    (hψ' : ∀ l, HasDerivAt ψ (ψ' l) l) (hL : ∀ l, |ψ' l| ≤ L) (h0 : ∀ l, 0 ≤ ψ l)
    (h1 : ∀ l, ψ l ≤ 1) (hS : ∀ l, S ≤ |l| → ψ l = 0)
    (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) (hFm : Measurable F) (hm : ∀ z, |F z| ≤ m)
    (hρ₁ : 0 < ρ₁) (hM : 0 ≤ M) (hb : InBox O x₀ d h M ρ₁ F)
    (hκ : ((S + 2 * M) / ρ₁) ^ 2 * h ≤ 1 / 2) :
    ∃ E : ℝ, |E| ≤ (12 + 3 * L) * (((S + 2 * M) / ρ₁) ^ 2 * h) * massE *
        ∫ ζ, scaled h ((1 + d) * r - η) (framed O x₀ d F) ζ ^ 2 ∧
      capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F =
        h ^ 3 * ((∫ ζ, conj (scaled h ((1 + d) * r - η) (framed O x₀ d F) ζ : ℂ) *
          launchOp (fun _ => 1 / 2) ψ 1
            (fun v => (scaled h ((1 + d) * r - η) (framed O x₀ d F) v : ℂ)) ζ).re + E) := by
  have hψ : Continuous ψ := continuous_iff_continuousAt.2 fun l => (hψ' l).continuousAt
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hF' : ∀ z, r < ‖z‖ → F z = 0 := fun z hz => hF z fun hc => absurd hc.1 (not_le.2 hz)
  obtain ⟨b, B, hb1, -⟩ := scaled_bound (c := (1 + d) * r - η) hh hρ₁ hM hb hF' hx hd hm
  obtain ⟨E, hE, e⟩ := form_eq_launch_add (K := scaledK ψ h ((1 + d) * r - η))
    (C := (12 + 3 * L) * (((S + 2 * M) / ρ₁) ^ 2 * h)) hψ h0 h1
    (measurable_scaled (measurable_framed hFm)) hb1
    (memLp_scaled (c := (1 + d) * r - η) hFm hh hρ₁ hM hb hF' hx hd hm)
    (measurable_scaledK hψ) (by positivity) (fun ζ ζ' hζ hζ' => by
      obtain ⟨t1, n1⟩ := hb.framed (scaled_ne_zero hζ)
      obtain ⟨t2, n2⟩ := hb.framed (scaled_ne_zero hζ')
      have := abs_scaledK_sub_le (c := (1 + d) * r - η) hh hψ' hL h0 h1 hS hM n1 n2 hρ₁ t1 t2 hκ
      rwa [chart_unchart hh (hρ₁.trans_le n1), chart_unchart hh (hρ₁.trans_le n2)] at this)
  refine ⟨E, hE, ?_⟩
  rw [← e, capForm_eq_framed (O := O) hR hrR hx hd hr₀ hρ hcl hh hψ h0 h1 hS hF hFm hm]
  exact framed_eq_scaled hh fun p hp => hρ₁.trans_le (hb.framed hp).2

/-- The weighted norm on the cap, in the frame `O`. -/
theorem integral_weight_framed (hh : 0 < h) :
    ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) * F z ^ 2 =
      ∫ p, Real.exp (2 * chart h ((1 + d) * r - η) p 2) * framed O x₀ d F p ^ 2 := by
  set A : E3 → ℝ := fun z => Real.exp (2 * capDepth x₀ d r η z / h) * F z ^ 2 with hA
  have e : ∫ z, A z = ∫ p, A (O.symm p - d • x₀) := by
    rw [O.symm.measurePreserving.integral_comp O.symm.toHomeomorph.measurableEmbedding
      (fun y => A (y - d • x₀)), integral_sub_right_eq_self]
  rw [e]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e2 : 2 * capDepth x₀ d r η (O.symm p - d • x₀) / h =
      2 * chart h ((1 + d) * r - η) p 2 := by
    rw [capDepth, sub_add_cancel, O.symm.norm_map, chart_two]; field_simp
  simp only [hA, e2]; rfl

theorem weight_bound (hh : 0 < h) {f : E3 → ℝ} {T : ℝ} (hm : ∀ p, |f p| ≤ m)
    (hT : ∀ p, f p ≠ 0 → ‖p‖ ≤ T) (p : E3) :
    ‖Real.exp (2 * chart h c p 2) * f p ^ 2‖ ≤ Real.exp (T ^ 2 / h) * m ^ 2 := by
  by_cases h' : f p = 0
  · rw [h', zero_pow two_ne_zero, mul_zero, norm_zero]; positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have h3 := pow_le_pow_left₀ (norm_nonneg p) (hT p h') 2
  have h4 : f p ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm _) 2
  have h5 : 2 * chart h c p 2 ≤ T ^ 2 / h := by
    rw [chart_two, show 2 * ((‖p‖ ^ 2 - c ^ 2) / (2 * h)) = (‖p‖ ^ 2 - c ^ 2) / h by
      field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg c]) hh.le
  exact mul_le_mul (Real.exp_le_exp.2 h5) h4 (sq_nonneg _) (Real.exp_pos _).le

theorem measurable_chart_two : Measurable fun p : E3 => chart h c p 2 := by
  simp only [chart_two]
  exact ((measurable_norm.pow_const 2).sub_const _).div_const _

theorem integrable_weight (hh : 0 < h) {f : E3 → ℝ} {T : ℝ} (hf : Measurable f)
    (hm : ∀ p, |f p| ≤ m) (hT : ∀ p, f p ≠ 0 → ‖p‖ ≤ T) :
    Integrable fun p => Real.exp (2 * chart h c p 2) * f p ^ 2 := by
  have hz : ∀ p, p ∉ Metric.closedBall (0 : E3) T → f p = 0 := fun p hp =>
    not_not.1 fun h' => hp (mem_closedBall_zero_iff.2 (hT p h'))
  have hmeas : Measurable fun p => Real.exp (2 * chart h c p 2) * f p ^ 2 :=
    (Real.measurable_exp.comp (measurable_chart_two.const_mul 2)).mul (hf.pow_const 2)
  have hcs : HasCompactSupport fun p => Real.exp (2 * chart h c p 2) * f p ^ 2 :=
    HasCompactSupport.intro (isCompact_closedBall 0 T) fun p hp => by
      rw [hz p hp, zero_pow two_ne_zero, mul_zero]
  exact memLp_one_iff_integrable.1 (hcs.memLp_of_bound hmeas.aestronglyMeasurable _
    (Eventually.of_forall (weight_bound hh hm hT)))

/-- The `L²` norm in scaled coordinates, in the frame. -/
theorem integral_scaled_sq (hh : 0 < h) {f : E3 → ℝ} (hf : ∀ p, f p ≠ 0 → p ∈ upper) :
    ∫ ζ, scaled h c f ζ ^ 2 =
      (h ^ 2)⁻¹ * ∫ p, (p 2)⁻¹ * (Real.exp (2 * chart h c p 2) * f p ^ 2) := by
  simp only [sq (scaled h c f _)]
  rw [integral_scaled hh hf]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases h' : f p = 0
  · simp [h']
  simp only [scaled_chart hh (hf p h'), two_mul, Real.exp_add]
  ring

/-- The `L²` norm in scaled coordinates, against the weighted norm of `F` on the cap. -/
theorem integral_scaled_sq_le (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hb : InBox O x₀ d h M ρ₁ F)
    (hF : ∀ z, r < ‖z‖ → F z = 0) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hFm : Measurable F)
    (hm : ∀ z, |F z| ≤ m) :
    ∫ ζ, scaled h ((1 + d) * r - η) (framed O x₀ d F) ζ ^ 2 ≤
      (h ^ 2 * ρ₁)⁻¹ * ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) * F z ^ 2 := by
  have hI := integrable_weight (c := (1 + d) * r - η) hh (measurable_framed (O := O) (x₀ := x₀)
    (d := d) hFm) (fun p => hm _) (fun p => framed_norm_le hF hx hd)
  rw [integral_weight_framed (O := O) hh,
    integral_scaled_sq hh fun p hp => hρ₁.trans_le (hb.framed hp).2, mul_inv, mul_assoc,
    ← integral_const_mul ρ₁⁻¹]
  have key : ∀ p, 0 ≤ (p 2)⁻¹ * (Real.exp (2 * chart h ((1 + d) * r - η) p 2) *
      framed O x₀ d F p ^ 2) ∧ (p 2)⁻¹ * (Real.exp (2 * chart h ((1 + d) * r - η) p 2) *
      framed O x₀ d F p ^ 2) ≤ ρ₁⁻¹ * (Real.exp (2 * chart h ((1 + d) * r - η) p 2) *
      framed O x₀ d F p ^ 2) := by
    intro p
    by_cases h' : framed O x₀ d F p = 0
    · simp [h']
    have h3 := (hb.framed h').2
    have h4 : 0 < p 2 := hρ₁.trans_le h3
    exact ⟨by positivity, by gcongr⟩
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (Eventually.of_forall fun p => (key p).1) (hI.const_mul _)
    (Eventually.of_forall fun p => (key p).2)) (by positivity)

/-- A frame whose third axis is the given nonzero vector. -/
theorem exists_frame (y : E3) : ∃ O : E3 ≃ₗᵢ[ℝ] E3, O y = ‖y‖ • EuclideanSpace.single 2 1 := by
  refine ⟨(ℝ ∙ (y - ‖y‖ • EuclideanSpace.single 2 1))ᗮ.reflection, ?_⟩
  exact Submodule.reflection_sub (by simp [norm_smul])

/-- A ball of radius `M √h` around `z₀` is a box in the frame at `z₀`. -/
theorem inBox_of_ball (hh : 0 < h)
    (hO : O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1)
    (hρ₁ : ρ₁ + M * √h ≤ ‖z₀ + d • x₀‖)
    (hF : ∀ z, M * √h < ‖z - z₀‖ → F z = 0) : InBox O x₀ d h M ρ₁ F := by
  intro z hz
  have h1 : ‖z - z₀‖ ≤ M * √h := not_lt.1 fun hc => hz (hF z hc)
  have e : O (z + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1 + O (z - z₀) := by
    rw [← hO, ← map_add]; congr 1; abel
  set v := O (z - z₀) with hv
  have h2 : ‖v‖ ≤ M * √h := by rwa [hv, O.norm_map]
  have h3 : ‖v‖ ^ 2 ≤ M ^ 2 * h := by
    calc ‖v‖ ^ 2 ≤ (M * √h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = M ^ 2 * h := by rw [mul_pow, Real.sq_sqrt hh.le]
  constructor
  · have : tanSq (O (z + d • x₀)) = tanSq v := by rw [e]; simp [tanSq]
    rw [this]
    nlinarith [norm_sq_eq_tanSq v, sq_nonneg (v 2)]
  · have h4 : |v 2| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 2
    have : O (z + d • x₀) 2 = ‖z₀ + d • x₀‖ + v 2 := by rw [e]; simp
    rw [this]
    linarith [neg_abs_le (v 2)]

/-- **Coercivity of the flat cap form on one box, up to `O(h) ‖û‖²` in `L²`.** The cut-off and the
constant do not depend on the cap, the box or `h`. The remainder is an `L²` term, so this is not
`LensCapCoercivity`. -/
theorem exists_capForm_box_coercive :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r₀ R r d η h M ρ₁ m : ℝ) (x₀ z₀ : E3) (F : E3 → ℝ), 0 < R → r < R → ‖x₀‖ = r → 0 ≤ d →
        0 ≤ r₀ → 0 ≤ (1 + d) * r - η →
        (r₀ + d * r) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + d) * r - η) ^ 2 → 0 < h → 0 ≤ M → 0 < ρ₁ →
        ((2 * S + 2 * M) / ρ₁) ^ 2 * h ≤ 1 / 2 → ρ₁ + M * √h ≤ ‖z₀ + d • x₀‖ →
        (∀ z ∉ lensCap x₀ d r η, F z = 0) → (∀ z, M * √h < ‖z - z₀‖ → F z = 0) →
        Measurable F → (∀ z, |F z| ≤ m) →
        ∃ O : E3 ≃ₗᵢ[ℝ] E3, O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1 ∧
        ∀ φ : 𝓢(E3, ℂ),
          gaussConst (1 / 2) / 2 / √(1 + frobSq 1) *
              ‖∫ ζ, conj (φ ζ) * (scaled h ((1 + d) * r - η) (framed O x₀ d F) ζ : ℂ)‖ ^ 2 ≤
            ((∫ ζ, ‖φ ζ‖ ^ 2) + ∫ ζ, ‖fderiv ℝ φ ζ‖ ^ 2) *
              ((h ^ 3)⁻¹ * capForm euclidG euclidDg r₀ R x₀ d r η
                  (fun h => capWeight ψ x₀ d h) h F +
                C * (((2 * S + 2 * M) / ρ₁) ^ 2 * h) *
                  ∫ ζ, scaled h ((1 + d) * r - η) (framed O x₀ d F) ζ ^ 2) := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_coercive_L2 (α₀ := 1 / 2) (α₁ := 1 / 2)
    (by norm_num) le_rfl
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  have hcs : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * S)) fun l hl => h4 l (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hl; exact hl.le)
  obtain ⟨L, hL⟩ := hcs.deriv.exists_bound_of_continuous (h1.continuous_deriv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨ψ, h1, h2, h3, h4, (12 + 3 * L) * massE, mul_nonneg (by positivity) massE_nonneg, ?_⟩
  intro r₀ R r d η h M ρ₁ m x₀ z₀ F hR hrR hx hd hr₀ hρ hcl hh hM hρ₁ hκ hz₀ hF hFb hFm hm
  obtain ⟨O, hO⟩ := exists_frame (z₀ + d • x₀)
  refine ⟨O, hO, fun φ => ?_⟩
  have hb : InBox O x₀ d h M ρ₁ F := inBox_of_ball hh hO hz₀ hFb
  have hF' : ∀ z, r < ‖z‖ → F z = 0 := fun z hz => hF z fun hc => absurd hc.1 (not_le.2 hz)
  obtain ⟨E, hE, e⟩ := capForm_eq_launchOp_add hR hrR hx hd hr₀ hρ hcl hh
    (fun l => ((h1.differentiable (by simp)) l).hasDerivAt) hL (fun l => (h2 l).1)
    (fun l => (h2 l).2) h4 hF hFm hm hρ₁ hM hb hκ
  refine (h5 _ bendBounds_half 1 φ _ (memLp_scaled hFm hh hρ₁ hM hb hF' hx hd hm)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, inv_mul_cancel_left₀ (by positivity)]
  have := (abs_le.1 hE).1
  linarith

end Rescaling

end MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
