/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D

/-!
# The frozen `launchOp` as a kernel operator, for a general bend and frame (BR-11d-2 Q2)

For a bend `α(θ) = β(cos θ, sin θ)` (with `BendBounds α₀ α₁ α`), a slope cutoff `ψ` and an
invertible frame `A`, the frozen launch operator of #1549 is a kernel operator:

* `launchOp_eq_kernel_gen`: for bounded measurable `g`, the kernel integrand is integrable and
  `launchOp α ψ A g z = ∫ y, launchKer β ψ A (z, y) * g y`;
* `launchOp_eq_kernel_gen_schwartz`: the same for Schwartz `f`, in the handoff's shape;
* `launchKer β ψ A (z, y) = |det A|⁻¹ kerOne β ψ (A⁻¹ (y - z))`, where
  `kerOne β ψ v = (halfK β ψ v + halfK (β ∘ neg) (ψ ∘ neg) v) / |v_h|²` adds the forward and the
  backward launch, and `halfK β ψ v = e^{-l²/(2β(u))} ψ(l) e^{-v₂}` at the launch slope
  `l = (v₂ - β(u) |v_h|²) / |v_h|` in the direction `u = v_h / |v_h|`;
* `launchKer_inCone`: the slope-cone support. If `ψ l = 0` for `|l| ≥ S`, `|β| ≤ b` on the unit
  circle and `|A⁻¹ (y - z)_h| ≤ T`, then `y - z` is in `InCone s` (the cone of #1601) with
  `s = 1 + frobSq(A⁻¹) (S + b T)²`, `frobSq` the squared Frobenius norm. The bound needs `T`: the
  height `l t + α t²` of a launch grows like `t²`, so no cone holds without a range cut.
  `S` must be the support radius of `ψ` (the same `S` as in a hypothesis `ψ l = 0` for
  `|l| ≥ S` downstream). The kernel itself has a Gaussian tail in the launch distance and is not
  range-limited: a consumer needs either a box localisation giving `T` or a separate tail bound.

The class covers chords `z + (t A e_θ, l t + α(θ) t²)` exactly, with no vertical tilt: a tilt
`w(θ) t` in the height would shift `ψ(l)` to `ψ(l - w)` and is not covered here. In the global
cap chart the frozen chord has no tilt, and `β` is only used on the unit circle, so a quadratic
form `β(x, y) = q(A (x, y))` is fine.

The polar change of variables and the forward/backward split are copied from #1573
(`FlatCapRescalingToLaunchOp3D`), generalised from `α ≡ 1/2` to any continuous bend. #1573's
`launchOp_eq_kernel` is the case `α ≡ 1/2`, `A = 1` (its `bentCurve_half` uses the identity
matrix), not `A = 0`. The frame enters through the linear change of variables
`map_frame : map (frame A) volume = |det A⁻¹| • volume`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D (frobSq)

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchOpKernelGen3D

/-! ## Two changes of variables, as identities of measures (after #1573) -/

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

/-- The curve of `launchOp` with bend `α` and frame `1`. -/
def bend (α : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : E3 :=
  !₂[p.2.2 * Real.cos p.1, p.2.2 * Real.sin p.1, p.2.1 * p.2.2 + α p.1 * p.2.2 ^ 2]

variable {α : ℝ → ℝ}

theorem continuous_bend (hα : Continuous α) : Continuous (bend α) := by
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
theorem lintegral_bend (hα : Continuous α) {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p in {p : ℝ × ℝ × ℝ | 0 < p.2.2}, H (bend α p) ∂paramMeasure =
      ∫⁻ v, ENNReal.ofReal (tanSq v)⁻¹ * H v := by
  have hK : Measurable fun v => ENNReal.ofReal (tanSq v)⁻¹ * H v :=
    (continuous_tanSq.measurable.inv.ennreal_ofReal).mul hH
  have hs : {p : ℝ × ℝ × ℝ | 0 < p.2.2} = univ ×ˢ (univ ×ˢ Ioi (0 : ℝ)) := by ext p; simp
  -- left side
  have hL : ∫⁻ p in {p : ℝ × ℝ × ℝ | 0 < p.2.2}, H (bend α p) ∂paramMeasure =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ l : ℝ, H (bend α (θ, l, t)) := by
    have hm : Measurable fun p => H (bend α p) := hH.comp (continuous_bend hα).measurable
    rw [paramMeasure, hs, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hm.aemeasurable]
    have : ∀ θ : ℝ, ∫⁻ q : ℝ × ℝ, H (bend α (θ, q))
        ∂((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ l : ℝ, H (bend α (θ, l, t)) := fun θ =>
      lintegral_prod_symm _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp only [this]
    rw [lintegral_lintegral_swap]
    have hm3 : Measurable fun q : (ℝ × ℝ) × ℝ => H (bend α (q.1.1, q.2, q.1.2)) :=
      hm.comp (by fun_prop)
    exact (hm3.lintegral_prod_right' (ν := volume)).aemeasurable
  have hin : ∀ t ∈ Ioi (0 : ℝ), ∀ θ : ℝ, ∫⁻ l : ℝ, H (bend α (θ, l, t)) =
      ENNReal.ofReal t⁻¹ * ∫⁻ c, H (cyl ((t * Real.cos θ, t * Real.sin θ), c)) := fun t ht θ =>
    lintegral_affine ht (α θ * t ^ 2)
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

theorem measurePreserving_bend (hα : Continuous α) :
    MeasurePreserving (bend α) (paramMeasure.restrict fwd)
    (volume.withDensity tanDens) := by
  refine ⟨(continuous_bend hα).measurable, Measure.ext_of_lintegral _ fun H hH => ?_⟩
  rw [lintegral_map hH (continuous_bend hα).measurable, lintegral_bend hα hH,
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

/-! ## The frame `(Y, X) ↦ (A Y, X)` -/

section Frame

variable (A B : Matrix (Fin 2) (Fin 2) ℝ)

/-- The frame `(Y, X) ↦ (A Y, X)`. -/
def frame (v : E3) : E3 :=
  !₂[A 0 0 * v 0 + A 0 1 * v 1, A 1 0 * v 0 + A 1 1 * v 1, v 2]

theorem bentCurve_eq_frame_bend (p : ℝ × ℝ × ℝ) : bentCurve α A p = frame A (bend α p) := by
  ext i; fin_cases i <;> simp [bentCurve, frame, bend] <;> ring

theorem frame_frame (v : E3) : frame B (frame A v) = frame (B * A) v := by
  ext i; fin_cases i <;> simp [frame, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem frame_one (v : E3) : frame 1 v = v := by
  ext i; fin_cases i <;> simp [frame]

theorem continuous_frame : Continuous (frame A) := by
  unfold frame
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd] <;> fun_prop

/-- The matrix of `frame A` on `Fin 3 → ℝ`. -/
def frameMat : Matrix (Fin 3) (Fin 3) ℝ := !![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, 1]

theorem det_frameMat : (frameMat A).det = A.det := by
  simp [frameMat, Matrix.det_fin_three, Matrix.det_fin_two]

theorem frame_toLp (x : Fin 3 → ℝ) :
    frame A (WithLp.toLp 2 x) = WithLp.toLp 2 (Matrix.toLin' (frameMat A) x) := by
  ext i; fin_cases i <;> simp [frame, frameMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

variable {A}

theorem map_frame (hA : A.det ≠ 0) :
    Measure.map (frame A) volume = ENNReal.ofReal |A.det⁻¹| • (volume : Measure E3) := by
  have e := PiLp.volume_preserving_toLp (Fin 3)
  have hd : LinearMap.det (Matrix.toLin' (frameMat A)) ≠ 0 := by
    rw [LinearMap.det_toLin', det_frameMat]; exact hA
  have h1 := Real.map_linearMap_volume_pi_eq_smul_volume_pi hd
  rw [LinearMap.det_toLin', det_frameMat] at h1
  rw [← e.map_eq, Measure.map_map (continuous_frame A).measurable e.measurable]
  have hc' : frame A ∘ WithLp.toLp 2 = WithLp.toLp 2 ∘ Matrix.toLin' (frameMat A) := by
    funext x; simp only [Function.comp, frame_toLp]
  have hl : Measurable (Matrix.toLin' (frameMat A)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [hc', ← Measure.map_map e.measurable hl, h1, Measure.map_smul, e.map_eq]
  exact e.measurable.aemeasurable

theorem lintegral_comp_frame (hA : A.det ≠ 0) {G : E3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ v, G (frame A v) = ENNReal.ofReal |A.det⁻¹| * ∫⁻ w, G w := by
  rw [← lintegral_map hG (continuous_frame A).measurable, map_frame hA, lintegral_smul_measure,
    smul_eq_mul]

theorem frame_inv_frame (hA : A.det ≠ 0) (v : E3) : frame A⁻¹ (frame A v) = v := by
  rw [frame_frame, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), frame_one]

theorem frame_frame_inv (hA : A.det ≠ 0) (v : E3) : frame A (frame A⁻¹ v) = v := by
  rw [frame_frame, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), frame_one]

theorem measurableEmbedding_frame (hA : A.det ≠ 0) : MeasurableEmbedding (frame A) :=
  (MeasurableEquiv.mk ⟨frame A, frame A⁻¹, frame_inv_frame hA, frame_frame_inv hA⟩
    (continuous_frame A).measurable (continuous_frame A⁻¹).measurable).measurableEmbedding

theorem integral_comp_frame (hA : A.det ≠ 0) (G : E3 → ℂ) :
    ∫ v, G (frame A v) = (|A.det⁻¹| : ℝ) • ∫ w, G w := by
  rw [← (measurableEmbedding_frame hA).integral_map, map_frame hA,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

end Frame

/-! ## The kernel in frame `1` -/

section Kernel

variable {α : ℝ → ℝ} {β : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {g : E3 → ℂ} {m α₀ α₁ : ℝ}

/-- The horizontal direction `v_h / |v_h|` of `v`. -/
def hdir (v : E3) : ℝ × ℝ := (v 0 / √(tanSq v), v 1 / √(tanSq v))

/-- The launch slope `l` of the forward launch reaching `v`: `v₂ = l r + β(dir) r²`. -/
def slopeG (β : ℝ × ℝ → ℝ) (v : E3) : ℝ :=
  (v 2 - β (hdir v) * tanSq v) / √(tanSq v)

/-- The forward half of the kernel (times `|v_h|²`): the launch weight at the launch
reaching `v`. -/
def halfK (β : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (v : E3) : ℝ :=
  Real.exp (-(slopeG β v ^ 2 / (2 * β (hdir v)))) * ψ (slopeG β v) * Real.exp (-v 2)

theorem measurable_hdir : Measurable hdir := by
  have := continuous_tanSq.measurable
  unfold hdir; fun_prop

theorem measurable_slopeG (hβ : Measurable β) : Measurable (slopeG β) := by
  have h1 := continuous_tanSq.measurable
  have h2 : Measurable fun v => β (hdir v) := hβ.comp measurable_hdir
  have h3 : Measurable fun v : E3 => v 2 := by fun_prop
  exact (h3.sub (h2.mul h1)).div (Real.continuous_sqrt.measurable.comp h1)

theorem measurable_halfK (hβ : Measurable β) (hψ : Measurable ψ) : Measurable (halfK β ψ) := by
  have h1 := measurable_slopeG hβ
  have h2 : Measurable fun v => β (hdir v) := hβ.comp measurable_hdir
  have h3 : Measurable fun v => ψ (slopeG β v) := hψ.comp h1
  have h4 : Measurable fun v : E3 => v 2 := by fun_prop
  exact ((Real.measurable_exp.comp ((h1.pow_const 2).div (measurable_const.mul h2)).neg).mul
    h3).mul (Real.measurable_exp.comp h4.neg)

theorem halfK_bend (hαβ : ∀ θ, α θ = β (Real.cos θ, Real.sin θ)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ fwd) : halfK β ψ (bend α p) =
      LaunchFormL2Localization3D.launchWeight α ψ p := by
  have hp' : 0 < p.2.2 := hp
  have h1 : tanSq (bend α p) = p.2.2 ^ 2 := by
    have := Real.cos_sq_add_sin_sq p.1
    simp only [tanSq, bend, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination p.2.2 ^ 2 * this
  have hr : √(tanSq (bend α p)) = p.2.2 := by rw [h1, Real.sqrt_sq hp'.le]
  have hd : hdir (bend α p) = (Real.cos p.1, Real.sin p.1) := by
    simp only [hdir, hr]
    simp only [bend, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_cancel_left₀ _ hp'.ne', mul_div_cancel_left₀ _ hp'.ne']
  have h2 : bend α p 2 = p.2.1 * p.2.2 + α p.1 * p.2.2 ^ 2 := by simp [bend]
  have hs : slopeG β (bend α p) = p.2.1 := by
    rw [slopeG, hd, ← hαβ, h1, Real.sqrt_sq hp'.le, h2]; field_simp; ring
  rw [halfK, hs, hd, ← hαβ, h2, LaunchFormL2Localization3D.launchWeight]

/-- The integrand of the launch integral, in frame `1`. -/
def launchF (α ψ : ℝ → ℝ) (g : E3 → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  (LaunchFormL2Localization3D.launchWeight α ψ p : ℂ) * g (bend α p)

theorem integral_fwd (hα : Continuous α) (hαβ : ∀ θ, α θ = β (Real.cos θ, Real.sin θ))
    (hβ : Measurable β) (hψ : Measurable ψ) (hg : Measurable g) :
    ∫ p in fwd, launchF α ψ g p ∂paramMeasure = ∫ v, ((halfK β ψ v / tanSq v : ℝ) : ℂ) * g v := by
  have hG : Measurable fun v => (halfK β ψ v : ℂ) * g v :=
    (Complex.measurable_ofReal.comp (measurable_halfK hβ hψ)).mul hg
  have h1 := integral_map (μ := paramMeasure.restrict fwd)
    (continuous_bend hα).measurable.aemeasurable (f := fun v => (halfK β ψ v : ℂ) * g v)
    hG.aestronglyMeasurable
  rw [(measurePreserving_bend hα).map_eq, integral_withDensity_eq_integral_toReal_smul
    measurable_tanDens
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  rw [setIntegral_congr_fun measurableSet_fwd
    (g := fun p => (halfK β ψ (bend α p) : ℂ) * g (bend α p))
    fun p hp => by simp only [launchF, halfK_bend hαβ hp], ← h1]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [tanDens, ENNReal.toReal_ofReal (inv_nonneg.2 (tanSq_nonneg v)), Complex.real_smul]
  push_cast; ring

theorem integrable_fwd (hα : Continuous α) (hαβ : ∀ θ, α θ = β (Real.cos θ, Real.sin θ))
    (hβ : Measurable β) (hψ : Measurable ψ) (hg : Measurable g)
    (hi : IntegrableOn (launchF α ψ g) fwd paramMeasure) :
    Integrable fun v => ((halfK β ψ v / tanSq v : ℝ) : ℂ) * g v := by
  have hG : Measurable fun v => (halfK β ψ v : ℂ) * g v :=
    (Complex.measurable_ofReal.comp (measurable_halfK hβ hψ)).mul hg
  have h2 : Integrable (fun p => (fun v => (halfK β ψ v : ℂ) * g v) (bend α p))
      (paramMeasure.restrict fwd) :=
    hi.congr ((ae_restrict_iff' measurableSet_fwd).2 (Eventually.of_forall fun p hp => by
      simp only [launchF, halfK_bend hαβ hp]))
  have h3 := ((measurePreserving_bend hα).integrable_comp hG.aestronglyMeasurable).1 h2
  rw [integrable_withDensity_iff_integrable_smul'
    measurable_tanDens
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
  refine h3.congr (Eventually.of_forall fun v => ?_)
  simp only
  rw [tanDens, ENNReal.toReal_ofReal (inv_nonneg.2 (tanSq_nonneg v)), Complex.real_smul]
  push_cast; ring

theorem tanSq_flipT (v : E3) : tanSq (flipT v) = tanSq v := by simp [tanSq, flipT]

theorem flipT_two (v : E3) : flipT v 2 = v 2 := by simp [flipT]

/-- `β` at the opposite direction. -/
def negDir (β : ℝ × ℝ → ℝ) (d : ℝ × ℝ) : ℝ := β (-d.1, -d.2)

theorem hdir_flipT (v : E3) : hdir (flipT v) = (-(hdir v).1, -(hdir v).2) := by
  simp only [hdir, tanSq_flipT]; simp [flipT, neg_div]

theorem halfK_flipT (β : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (v : E3) :
    halfK β ψ (flipT v) = halfK (negDir β) ψ v := by
  have h : β (hdir (flipT v)) = negDir β (hdir v) := by rw [hdir_flipT]; rfl
  simp only [halfK, slopeG, tanSq_flipT, flipT_two, h]

theorem integrable_launchF (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) (hg : Measurable g) (hm : ∀ v, ‖g v‖ ≤ m) :
    Integrable (launchF α ψ g) paramMeasure := by
  have hw := (LaunchFormL2Localization3D.integrable_launchWeight hα hψ h0 h1).ofReal (𝕜 := ℂ)
  exact hw.mul_bdd (c := m) (hg.comp (continuous_bend hα.cont).measurable).aestronglyMeasurable
    (Eventually.of_forall fun p => hm _)

theorem launchF_rev (p : ℝ × ℝ × ℝ) :
    launchF α ψ g (rev p) = launchF α (fun l => ψ (-l)) (fun v => g (flipT v)) p := by
  have e : bend α (rev p) = flipT (bend α p) := by
    ext i; fin_cases i <;> simp [bend, rev, flipT]
  simp only [launchF, e, LaunchFormL2Localization3D.launchWeight]
  simp only [rev, neg_mul_neg, neg_sq]

theorem integral_flipT (G : E3 → ℂ) : ∫ v, G (flipT v) = ∫ v, G v :=
  measurePreserving_flipT.integral_comp measurableEmbedding_flipT G

theorem integrable_flipT_iff {G : E3 → ℂ} : Integrable (fun v => G (flipT v)) ↔ Integrable G :=
  measurePreserving_flipT.integrable_comp_emb measurableEmbedding_flipT

/-- **The kernel in frame `1`**: forward and backward launches. -/
def kerOne (β : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (v : E3) : ℝ :=
  (halfK β ψ v + halfK (negDir β) (fun l => ψ (-l)) v) / tanSq v

theorem integral_launchF (hα : BendBounds α₀ α₁ α)
    (hαβ : ∀ θ, α θ = β (Real.cos θ, Real.sin θ)) (hβ : Measurable β) (hψ : Continuous ψ)
    (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) (hg : Measurable g) (hm : ∀ v, ‖g v‖ ≤ m) :
    Integrable (fun v => ((kerOne β ψ v : ℝ) : ℂ) * g v) ∧
    ∫ p, launchF α ψ g p ∂paramMeasure = ∫ v, ((kerOne β ψ v : ℝ) : ℂ) * g v := by
  have hψ' : Measurable fun l => ψ (-l) := hψ.measurable.comp measurable_neg
  have hβ' : Measurable (negDir β) := hβ.comp (by fun_prop)
  have hgf : Measurable fun v => g (flipT v) := hg.comp measurePreserving_flipT.measurable
  have hfi := integrable_launchF hα hψ h0 h1 hg hm
  have hfr : Integrable (launchF α (fun l => ψ (-l)) fun v => g (flipT v)) paramMeasure :=
    integrable_launchF hα (hψ.comp continuous_neg) (fun l => h0 _) (fun l => h1 _) hgf
      fun v => hm _
  have i1 := integrable_fwd hα.cont hαβ hβ hψ.measurable hg hfi.integrableOn
  have i2 := integrable_fwd hα.cont hαβ hβ hψ' hgf hfr.integrableOn
  have e2 : ∀ v, ((halfK β (fun l => ψ (-l)) (flipT v) / tanSq (flipT v) : ℝ) : ℂ) *
      g (flipT (flipT v)) = ((halfK (negDir β) (fun l => ψ (-l)) v / tanSq v : ℝ) : ℂ) * g v := by
    intro v; rw [halfK_flipT, tanSq_flipT, flipT_flipT]
  have i3 : Integrable fun v =>
      ((halfK (negDir β) (fun l => ψ (-l)) v / tanSq v : ℝ) : ℂ) * g v := by
    have := integrable_flipT_iff.2 i2
    simpa only [e2] using this
  have e3 : ∀ v, ((kerOne β ψ v : ℝ) : ℂ) * g v =
      ((halfK β ψ v / tanSq v : ℝ) : ℂ) * g v +
        ((halfK (negDir β) (fun l => ψ (-l)) v / tanSq v : ℝ) : ℂ) * g v := by
    intro v; simp only [kerOne]; push_cast; ring
  simp only [e3]
  refine ⟨i1.add i3, ?_⟩
  rw [integral_eq_fwd_add_rev hfi, integral_add i1 i3]
  congr 1
  · exact integral_fwd hα.cont hαβ hβ hψ.measurable hg
  · simp only [launchF_rev]
    rw [integral_fwd hα.cont hαβ hβ hψ' hgf, ← integral_flipT]
    simp only [e2]

end Kernel

/-! ## The kernel for a general frame -/

section General

variable {α : ℝ → ℝ} {β : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {g : E3 → ℂ} {m α₀ α₁ : ℝ}
  {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- **The spatial kernel of `launchOp α ψ A`**: `|det A|⁻¹ kerOne(A⁻¹ (y - z))`, with `A⁻¹`
acting on the horizontal part. -/
def launchKer (β : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (q : E3 × E3) : ℝ :=
  |A.det⁻¹| * kerOne β ψ (frame A⁻¹ (q.2 - q.1))

theorem integrable_comp_frame_iff (hA : A.det ≠ 0) {G : E3 → ℂ} :
    Integrable (fun v => G (frame A v)) ↔ Integrable G := by
  change Integrable (G ∘ frame A) volume ↔ _
  rw [← (measurableEmbedding_frame hA).integrable_map_iff, map_frame hA,
    integrable_smul_measure]
  · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos, inv_eq_zero]; exact hA
  · exact ENNReal.ofReal_ne_top

theorem launchOp_eq_integral_launchF (z : E3) :
    launchOp α ψ A g z = ∫ p, launchF α ψ (fun v => g (z + frame A v)) p ∂paramMeasure := by
  simp only [launchOp, launchF, LaunchFormL2Localization3D.launchWeight, bentCurve_eq_frame_bend]

/-- **`launchOp` is the kernel operator of `launchKer`** (BR-11d-2 Q2), for a bend
`α(θ) = β(cos θ, sin θ)` and any invertible frame `A`, on bounded measurable `g`. -/
theorem launchOp_eq_kernel_gen (hα : BendBounds α₀ α₁ α)
    (hαβ : ∀ θ, α θ = β (Real.cos θ, Real.sin θ)) (hβ : Measurable β) (hψ : Continuous ψ)
    (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) (hA : A.det ≠ 0) (hg : Measurable g)
    (hm : ∀ v, ‖g v‖ ≤ m) (z : E3) :
    Integrable (fun y => ((launchKer β ψ A (z, y) : ℝ) : ℂ) * g y) ∧
    launchOp α ψ A g z = ∫ y, ((launchKer β ψ A (z, y) : ℝ) : ℂ) * g y := by
  have hgz : Measurable fun v => g (z + frame A v) :=
    hg.comp (measurable_const_add z |>.comp (continuous_frame A).measurable)
  obtain ⟨hi, he⟩ := integral_launchF hα hαβ hβ hψ h0 h1 hgz fun v => hm _
  set G : E3 → ℂ := fun w => ((kerOne β ψ (frame A⁻¹ w) : ℝ) : ℂ) * g (z + w) with hGdef
  have hG : ∀ v, G (frame A v) = ((kerOne β ψ v : ℝ) : ℂ) * g (z + frame A v) := fun v => by
    simp only [hGdef, frame_inv_frame hA]
  have hGi : Integrable G := by
    rw [← integrable_comp_frame_iff hA]; simpa only [hG] using hi
  have e1 : ∀ y, ((launchKer β ψ A (z, y) : ℝ) : ℂ) * g y =
      ((|A.det⁻¹| : ℝ) : ℂ) * G (y - z) := fun y => by
    simp only [launchKer, hGdef, add_sub_cancel]; push_cast; ring
  simp only [e1]
  refine ⟨(hGi.comp_sub_right z).const_mul _, ?_⟩
  rw [launchOp_eq_integral_launchF, he, integral_const_mul, integral_sub_right_eq_self G z]
  have := integral_comp_frame hA G
  simp only [hG] at this
  rw [this, Complex.real_smul]

/-- **BR-11d-2 Q2, in the handoff's shape**: for a slope cutoff `ψ` and a Schwartz `f`. -/
theorem launchOp_eq_kernel_gen_schwartz {S M : ℝ} (hα : BendBounds α₀ α₁ α)
    (hαβ : ∀ θ, α θ = β (Real.cos θ, Real.sin θ)) (hβ : Measurable β) (hψ : SlopeCutoff S M ψ)
    (hA : A.det ≠ 0) (f : SchwartzMap E3 ℂ) (z : E3) :
    launchOp α ψ A f z = ∫ y, ((launchKer β ψ A (z, y) : ℝ) : ℂ) * f y :=
  (launchOp_eq_kernel_gen hα hαβ hβ hψ.smooth.continuous hψ.nonneg hψ.le_one hA
    f.continuous.measurable (m := ‖f.toBoundedContinuousFunction‖)
    (fun v => f.toBoundedContinuousFunction.norm_coe_le_norm v) z).2

/-! ## Support in a slope cone -/

/-- The slope cone of #1601 (`ScaledConeSchur3D.InCone`), restated here: `‖w‖² ≤ s |w_h|²`. -/
def InCone (s : ℝ) (w : E3) : Prop := ‖w‖ ^ 2 ≤ s * (‖w‖ ^ 2 - w 2 ^ 2)

theorem norm_sq_E3 (w : E3) : ‖w‖ ^ 2 = tanSq w + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, tanSq]
  simp only [Real.norm_eq_abs, sq_abs]

theorem tanSq_frame_le (M : Matrix (Fin 2) (Fin 2) ℝ) (w : E3) :
    tanSq (frame M w) ≤ frobSq M * tanSq w := by
  simp only [tanSq, frame, frobSq, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  nlinarith [sq_nonneg (M 0 0 * w 1 - M 0 1 * w 0), sq_nonneg (M 1 0 * w 1 - M 1 1 * w 0)]

theorem frame_two (M : Matrix (Fin 2) (Fin 2) ℝ) (w : E3) : frame M w 2 = w 2 := by
  simp [frame]

theorem hdir_sq (v : E3) (h : 0 < tanSq v) : (hdir v).1 ^ 2 + (hdir v).2 ^ 2 = 1 := by
  simp only [hdir, div_pow, Real.sq_sqrt (tanSq_nonneg v)]
  rw [← add_div, ← tanSq, div_self h.ne']

theorem ineq_cone {l c r v₂ S b T : ℝ} (hl : |l| < S) (hc : |c| ≤ b) (hr : 0 < r) (hrT : r ≤ T)
    (hv : v₂ = l * r + c * r ^ 2) : v₂ ^ 2 ≤ r ^ 2 * (S + b * T) ^ 2 := by
  have hb : 0 ≤ b := (abs_nonneg c).trans hc
  have h1 : |v₂| ≤ r * (S + b * T) := by
    rw [hv]
    calc |l * r + c * r ^ 2| ≤ |l| * r + |c| * r ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (sq_nonneg r)]
      _ ≤ S * r + b * (r * T) := by
          gcongr
          · rw [sq]; exact mul_le_mul_of_nonneg_left hrT hr.le
      _ = r * (S + b * T) := by ring
  have h2 : 0 ≤ r * (S + b * T) := (abs_nonneg _).trans h1
  calc v₂ ^ 2 = |v₂| ^ 2 := (sq_abs _).symm
    _ ≤ (r * (S + b * T)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = r ^ 2 * (S + b * T) ^ 2 := by ring

theorem v2_eq_slopeG (β : ℝ × ℝ → ℝ) (v : E3) (h : 0 < tanSq v) :
    v 2 = slopeG β v * √(tanSq v) + β (hdir v) * √(tanSq v) ^ 2 := by
  have hr : 0 < √(tanSq v) := Real.sqrt_pos.2 h
  rw [slopeG, Real.sq_sqrt h.le]; field_simp; ring

/-- **The kernel is supported in a slope cone.** If `ψ` vanishes for `|l| ≥ S`, `|β| ≤ b` on
the unit circle and the horizontal launch distance is at most `T`, then `y - z` lies in the
slope cone with `s = 1 + frobSq(A⁻¹) (S + b T)²`, `frobSq` the squared Frobenius norm. -/
theorem launchKer_inCone {β : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {S b T : ℝ} (hS : ∀ l, S ≤ |l| → ψ l = 0)
    (hb : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → |β (x, y)| ≤ b) {z y : E3}
    (hT : tanSq (frame A⁻¹ (y - z)) ≤ T ^ 2) (hT0 : 0 ≤ T) (h : launchKer β ψ A (z, y) ≠ 0) :
    InCone (1 + frobSq A⁻¹ * (S + b * T) ^ 2) (y - z) := by
  set v := frame A⁻¹ (y - z) with hvdef
  have hk : kerOne β ψ v ≠ 0 := fun h0 => h (by simp only [launchKer, ← hvdef, h0, mul_zero])
  have hpos : 0 < tanSq v := by
    rcases (tanSq_nonneg v).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (by rw [kerOne, ← h1, div_zero]) hk
  have hr : 0 < √(tanSq v) := Real.sqrt_pos.2 hpos
  have hrT : √(tanSq v) ≤ T := by
    rw [show T = √(T ^ 2) from (Real.sqrt_sq hT0).symm]; exact Real.sqrt_le_sqrt hT
  have hd := hdir_sq v hpos
  have hv2 : v 2 ^ 2 ≤ tanSq v * (S + b * T) ^ 2 := by
    rw [← Real.sq_sqrt hpos.le]
    have hsum : halfK β ψ v ≠ 0 ∨ halfK (negDir β) (fun l => ψ (-l)) v ≠ 0 := by
      by_contra hc; push Not at hc; exact hk (by rw [kerOne, hc.1, hc.2, add_zero, zero_div])
    rcases hsum with h1 | h1
    · have hl : |slopeG β v| < S := by
        by_contra hl; push Not at hl; exact h1 (by rw [halfK, hS _ hl, mul_zero, zero_mul])
      exact ineq_cone hl (hb _ _ hd) hr hrT (v2_eq_slopeG β v hpos)
    · have hl : |slopeG (negDir β) v| < S := by
        by_contra hl; push Not at hl
        exact h1 (by rw [halfK, hS _ (by rwa [abs_neg]), mul_zero, zero_mul])
      exact ineq_cone hl (hb _ _ (by rw [neg_sq, neg_sq]; exact hd)) hr hrT
        (v2_eq_slopeG (negDir β) v hpos)
  have e2 : v 2 = (y - z) 2 := frame_two _ _
  have hf := tanSq_frame_le A⁻¹ (y - z)
  rw [← hvdef] at hf
  have hfr : 0 ≤ frobSq A⁻¹ := by unfold frobSq; positivity
  unfold InCone
  rw [norm_sq_E3, add_sub_cancel_right, ← e2]
  have : tanSq v * (S + b * T) ^ 2 ≤ frobSq A⁻¹ * tanSq (y - z) * (S + b * T) ^ 2 :=
    mul_le_mul_of_nonneg_right hf (sq_nonneg _)
  nlinarith

end General

end MathlibExt.Analysis.Scattering.LaunchOpKernelGen3D
