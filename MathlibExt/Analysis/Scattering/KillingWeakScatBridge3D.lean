/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
public import MathlibExt.Analysis.Scattering.KillingWeakRegularity3D

/-!
# The weak scattering-frame Killing bridge (rung 5e-reg, review gap R2)

`KillingScatFrameBridge3D` turns `dsF v = 0` into the coordinate Killing equation for `C²` fields
`v`. Here `v` only has locally integrable frame components `v j` with locally integrable weak
gradients `Dv j` on an open `U ⊆ region`, as an `H¹` field does.

* `conjGrad`, `wdsym`, `wdsF`: the weak `dsF`. The weak gradient of the conjugated component
  `e^{F/x} v j` is `e^{F/x} Dv j + (∂ e^{F/x}) v j` (weak product rule), and `wdsF` is `dsF` with
  frame derivatives replaced by it. `wdsF_eq_dsF`: for differentiable `v` with `Dv j = ∂(v j)`
  it is `dsF`.
* `hasWeakGradOn_covOf`: with a `C²` coframe `θ` on `U`, the covector field
  `ω = covOf θ (e^{F/x} v)` has the explicit weak gradient `weakGradCov`.
* `IsCoframe.weakKilling_of_wdsF`: where `wdsF v = 0`, `ω` solves the coordinate Killing equation
  for `coordΓ θ` with its weak gradient (the pointwise algebra of `killingAt_iff_dsym`).
* `wdsF_uniqueContinuation`: if `U` is open and preconnected, `wdsF v = 0` a.e. on `U`
  and `v = 0` a.e. on a nonempty open `W ⊆ U`, then `v = 0` a.e. on `U`
  (via `killing_weak_uniqueContinuation`, which needs `coordΓ θ` to be `C¹` only on `U`).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D

-- the norm on three-fold nested continuous linear maps needs one more pending level
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable (ch : ScatChart)

/-- The conjugation weight `e^{F/x}`. -/
def ex (F : ℝ) (z : E3) : ℝ := rexp (F / ch.x z)

/-- The weak gradient of the conjugated component `e^{F/x} v j`, from weak gradients `Dv` of the
components of `v`. -/
def conjGrad (F : ℝ) (v : E3 → Vec3C) (Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ) (j : Fin 3) (z : E3) :
    E3 →L[ℝ] ℂ :=
  ex ch F z • Dv j z + (fderiv ℝ (ex ch F) z).smulRight (v z j)

/-- The weak symmetric frame gradient of the conjugated field (`dsym` with weak derivatives). -/
def wdsym (F : ℝ) (v : E3 → Vec3C) (Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ) (z : E3) (i j : Fin 3) : ℂ :=
  (conjGrad ch F v Dv j z (ch.frame z i) + conjGrad ch F v Dv i z (ch.frame z j)) / 2 -
    ∑ k, (ch.Γs z k i j : ℂ) * (ex ch F z • v z k)

/-- The weak `dsF v = e^{-F/x} d^s(e^{F/x} v)`. -/
def wdsF (F : ℝ) (v : E3 → Vec3C) (Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ) (z : E3) : Sym6 :=
  (rexp (-F / ch.x z) : ℂ) • toSym6 (wdsym ch F v Dv z)

variable {ch}

theorem contDiffOn_ex (F : ℝ) : ContDiffOn ℝ 3 (ex ch F) ch.region :=
  Real.contDiff_exp.comp_contDiffOn (ch.contDiffOn_div_x F)

theorem conj_apply (F : ℝ) (v : E3 → Vec3C) (z : E3) (j : Fin 3) :
    ((rexp (F / ch.x z) : ℂ) • v z : Vec3C) j = ex ch F z • v z j := by
  simp [ex, Complex.real_smul]

/-- **Consistency.** For a field differentiable at `z` and `Dv j = ∂(v j)`, `wdsF = dsF`. -/
theorem wdsF_eq_dsF (F : ℝ) {v : E3 → Vec3C} {Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ} {z : E3}
    (hz : z ∈ ch.region) (hv : ∀ j, DifferentiableAt ℝ (fun y => v y j) z)
    (hD : ∀ j, Dv j z = fderiv ℝ (fun y => v y j) z) : wdsF ch F v Dv z = ch.dsF F v z := by
  have hex : DifferentiableAt ℝ (ex ch F) z :=
    ((contDiffOn_ex F).differentiableOn (by norm_num) z hz).differentiableAt
      (ch.isOpen_region.mem_nhds hz)
  have key : ∀ j, conjGrad ch F v Dv j z =
      fderiv ℝ (fun y => ((rexp (F / ch.x y) : ℂ) • v y : Vec3C) j) z := fun j => by
    simp only [conj_apply]
    rw [fderiv_fun_smul hex (hv j), conjGrad, hD j]
  simp only [wdsF, ScatChart.dsF]
  congr 2
  funext i j
  simp only [wdsym, ScatChart.dsym, ScatChart.frameD, key, conj_apply]

/-! ### The weak gradient of the covector field -/

variable {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {U : Set E3} {F : ℝ} {v : E3 → Vec3C}
  {Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ}

/-- The conjugated field `e^{F/x} v`. -/
abbrev cf (ch : ScatChart) (F : ℝ) (v : E3 → Vec3C) (z : E3) : Vec3C :=
  (rexp (F / ch.x z) : ℂ) • v z

/-- The weak gradient of `ω = covOf θ (e^{F/x} v)`:
`(u, b) ↦ Σⱼ θʲ(b) ∂ᵤ(e^{F/x} vⱼ) + (∂ᵤθʲ)(b) e^{F/x} vⱼ`. -/
def weakGradCov (ch : ScatChart) (θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)) (F : ℝ) (v : E3 → Vec3C)
    (Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ) (z : E3) : E3 →L[ℝ] E3 →L[ℝ] ℂ :=
  ∑ j, ((ContinuousLinearMap.smulRightL ℝ E3 ℂ (θ z j)).comp (conjGrad ch F v Dv j z) +
    ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).flip (ex ch F z • v z j)).comp
      (fderiv ℝ (fun y => θ y j) z))

theorem weakGradCov_apply (z u b : E3) :
    weakGradCov ch θ F v Dv z u b = ∑ j, (θ z j b • conjGrad ch F v Dv j z u +
      fderiv ℝ (fun y => θ y j) z u b • (ex ch F z • v z j)) := by
  simp [weakGradCov]

theorem covOf_cf_apply (z b : E3) :
    covOf θ (cf ch F v) z b = ∑ j, θ z j b • (ex ch F z • v z j) := by
  simp only [covOf, cf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [conj_apply]

variable (hU : IsOpen U) (hUr : U ⊆ ch.region) (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
  (hv : ∀ j, LocallyIntegrableOn (fun z => v z j) U) (hD : ∀ j, LocallyIntegrableOn (Dv j) U)
  (hvD : ∀ j, HasWeakGradOn (fun z => v z j) (Dv j) U)
include hU hUr hv

theorem locallyIntegrableOn_cf (j : Fin 3) :
    LocallyIntegrableOn (fun z => ex ch F z • v z j) U :=
  (hv j).continuousOn_smul hU.isLocallyClosed ((contDiffOn_ex F).continuousOn.mono hUr)

include hD in
theorem locallyIntegrableOn_conjGrad (j : Fin 3) :
    LocallyIntegrableOn (conjGrad ch F v Dv j) U := by
  have h1 : ContDiffOn ℝ 1 (ex ch F) U := ((contDiffOn_ex F).mono hUr).of_le (by norm_num)
  refine ((hD j).continuousOn_smul hU.isLocallyClosed h1.continuousOn).add ?_
  exact locallyIntegrableOn_clm_continuousOn hU
    (M := fun z => (ContinuousLinearMap.smulRightL ℝ E3 ℂ (fderiv ℝ (ex ch F) z)))
    ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).continuous.comp_continuousOn
      (h1.continuousOn_fderiv_of_isOpen hU le_rfl)) (hv j)

include hD hvD in
theorem hasWeakGradOn_cf (j : Fin 3) :
    HasWeakGradOn (fun z => ex ch F z • v z j) (conjGrad ch F v Dv j) U :=
  (hvD j).smul_contDiffOn hU (hv j) (hD j)
    (((contDiffOn_ex F).mono hUr).of_le (by norm_num))

omit hU hUr hv in
theorem locallyIntegrableOn_finsetSum {G : Type*} [NormedAddCommGroup G] {ι : Type*}
    (s : Finset ι) {f : ι → E3 → G} (h : ∀ i ∈ s, LocallyIntegrableOn (f i) U) :
    LocallyIntegrableOn (fun z => ∑ i ∈ s, f i z) U := by
  convert Finset.sum_induction f (fun g : E3 → G => LocallyIntegrableOn g U volume)
    (fun a b ha hb => ha.add hb)
    ((integrable_zero E3 G volume).locallyIntegrable.locallyIntegrableOn U) h using 1
  funext z
  simp [Finset.sum_apply]

omit hU hUr hv in
theorem covOf_cf_eq (z : E3) : covOf θ (cf ch F v) z =
    ∑ j, ContinuousLinearMap.smulRightL ℝ E3 ℂ (θ z j) (ex ch F z • v z j) := by
  ext b
  rw [covOf_cf_apply]
  simp

include hθc in
theorem locallyIntegrableOn_covOf : LocallyIntegrableOn (covOf θ (cf ch F v)) U := by
  rw [show covOf θ (cf ch F v) = _ from funext covOf_cf_eq]
  refine locallyIntegrableOn_finsetSum _ fun j _ => ?_
  exact locallyIntegrableOn_clm_continuousOn hU
    ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).continuous.comp_continuousOn (hθc j).continuousOn)
    (locallyIntegrableOn_cf hU hUr hv j)

include hθc hD in
theorem locallyIntegrableOn_weakGradCov : LocallyIntegrableOn (weakGradCov ch θ F v Dv) U := by
  have hDθ : ∀ j, ContinuousOn (fun z => fderiv ℝ (fun y => θ y j) z) U := fun j =>
    (hθc j).continuousOn_fderiv_of_isOpen hU (by norm_num)
  refine locallyIntegrableOn_finsetSum _ fun j _ => LocallyIntegrableOn.add ?_ ?_
  · exact locallyIntegrableOn_clm_continuousOn hU
      (M := fun z => ContinuousLinearMap.compL ℝ E3 ℂ (E3 →L[ℝ] ℂ)
        (ContinuousLinearMap.smulRightL ℝ E3 ℂ (θ z j)))
      ((ContinuousLinearMap.compL ℝ E3 ℂ (E3 →L[ℝ] ℂ)).continuous.comp_continuousOn
        ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).continuous.comp_continuousOn
          (hθc j).continuousOn)) (locallyIntegrableOn_conjGrad hU hUr hv hD j)
  · exact locallyIntegrableOn_clm_continuousOn hU
      (M := fun z => ((ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℝ) (E3 →L[ℝ] ℂ)).flip
        (fderiv ℝ (fun y => θ y j) z)).comp (ContinuousLinearMap.smulRightL ℝ E3 ℂ).flip)
      ((((ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℝ) (E3 →L[ℝ] ℂ)).flip).continuous
        |>.comp_continuousOn (hDθ j)).clm_comp continuousOn_const)
      (locallyIntegrableOn_cf hU hUr hv j)

include hθc hD hvD in
/-- **The weak gradient of `ω = covOf θ (e^{F/x} v)`** is `weakGradCov`. -/
theorem hasWeakGradOn_covOf : HasWeakGradOn (covOf θ (cf ch F v)) (weakGradCov ch θ F v Dv) U := by
  have ha : ∀ (b : E3) j, ContDiffOn ℝ 1 (fun z => θ z j b) U := fun b j =>
    (((hθc j).clm_apply contDiffOn_const).of_le (by norm_num))
  have hscal : ∀ b : E3, HasWeakGradOn (fun z => covOf θ (cf ch F v) z b)
      (fun z => (weakGradCov ch θ F v Dv z).flip b) U := fun b => by
    have hs := HasWeakGradOn.sum Finset.univ
      (f := fun j z => θ z j b • (ex ch F z • v z j))
      (g := fun j z => θ z j b • conjGrad ch F v Dv j z +
        (fderiv ℝ (fun y => θ y j b) z).smulRight (ex ch F z • v z j))
      (fun j _ => (hasWeakGradOn_cf hU hUr hv hD hvD j).smul_contDiffOn hU
        (locallyIntegrableOn_cf hU hUr hv j) (locallyIntegrableOn_conjGrad hU hUr hv hD j)
        (ha b j))
      (fun j _ => (locallyIntegrableOn_cf hU hUr hv j).continuousOn_smul hU.isLocallyClosed
        (ha b j).continuousOn)
      (fun j _ => ((locallyIntegrableOn_conjGrad hU hUr hv hD j).continuousOn_smul
        hU.isLocallyClosed (ha b j).continuousOn).add
        (locallyIntegrableOn_clm_continuousOn hU
          (M := fun z => ContinuousLinearMap.smulRightL ℝ E3 ℂ (fderiv ℝ (fun y => θ y j b) z))
          ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).continuous.comp_continuousOn
            ((ha b j).continuousOn_fderiv_of_isOpen hU le_rfl))
          (locallyIntegrableOn_cf hU hUr hv j)))
    simp only [← covOf_cf_apply] at hs
    refine hs.congr fun z hz => ContinuousLinearMap.ext fun u => ?_
    rw [ContinuousLinearMap.flip_apply, weakGradCov_apply]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hθd : DifferentiableAt ℝ (fun y => θ y j) z :=
      ((hθc j).differentiableOn (by norm_num) z hz).differentiableAt (hU.mem_nhds hz)
    have e : fderiv ℝ (fun y => θ y j b) z u = fderiv ℝ (fun y => θ y j) z u b := by
      rw [fderiv_clm_apply hθd (differentiableAt_const b)]
      simp
    rw [e]
  intro ψ hψ hψc hψs u
  have hω := locallyIntegrableOn_covOf hU hUr hθc hv (F := F)
  have hG := locallyIntegrableOn_weakGradCov hU hUr hθc hv hD (F := F)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have I1 : Integrable fun x => fderiv ℝ ψ x u • covOf θ (cf ch F v) x :=
    integrable_smul_of_tsupport hdψ (hψc.fderiv_apply (𝕜 := ℝ) u)
      ((tsupport_fderiv_apply_subset ℝ u).trans hψs) hω
  have I2 : Integrable fun x => ψ x • weakGradCov ch θ F v Dv x u :=
    integrable_smul_of_tsupport hψ1.continuous hψc hψs fun x hx => by
      obtain ⟨t, ht, hi⟩ := hG x hx
      exact ⟨t, ht, (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℂ) u).integrable_comp hi⟩
  refine ContinuousLinearMap.ext fun b => ?_
  rw [ContinuousLinearMap.integral_apply I1, neg_apply, ContinuousLinearMap.integral_apply I2]
  simpa using hscal b ψ hψ hψc hψs u

/-! ### The frame algebra and unique continuation -/

omit hU hUr hv in
theorem wdsym_symm (z : E3) (i j : Fin 3) : wdsym ch F v Dv z i j = wdsym ch F v Dv z j i := by
  simp only [wdsym, ScatChart.Γs]
  rw [add_comm (conjGrad ch F v Dv j z (ch.frame z i))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm (ch.Γ z k i j)]

omit hU hUr hv in
theorem wdsym_eq_zero_of_wdsF {z : E3} (h : wdsF ch F v Dv z = 0) (i j : Fin 3) :
    wdsym ch F v Dv z i j = 0 := by
  have hne : (rexp (-F / ch.x z) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [wdsF, smul_eq_zero, hne, false_or] at h
  rw [← unsym_toSym6 (fun a b => wdsym_symm z a b) i j, h]
  fin_cases i <;> fin_cases j <;> simp [unsym]

omit hUr hv in
include hθc in
/-- **Pointwise weak bridge.** Where the weak `d^s` of `e^{F/x} v` vanishes,
`ω = covOf θ (e^{F/x} v)` solves the coordinate Killing equation for `coordΓ θ` with the weak
gradient `weakGradCov`. -/
theorem weakKillingAt (hθ : IsCoframe ch θ U) {z : E3} (hz : z ∈ U)
    (h0 : ∀ i j, wdsym ch F v Dv z i j = 0) (a b : E3) :
    weakGradCov ch θ F v Dv z a b + weakGradCov ch θ F v Dv z b a =
      2 * covOf θ (cf ch F v) z (coordΓ ch θ z a b) := by
  set ω := covOf θ (cf ch F v)
  set Gw := weakGradCov ch θ F v Dv z
  have hθd : ∀ k, DifferentiableAt ℝ (fun y => θ y k) z := fun k =>
    ((hθc k).differentiableOn (by norm_num) z hz).differentiableAt (hU.mem_nhds hz)
  have hVd : ∀ j, DifferentiableAt ℝ (fun y => ch.frame y j) z := fun j =>
    ((ch.contDiff_frame j).differentiable (by norm_num)) z
  have hdual : ∀ i j k, fderiv ℝ (fun y => θ y k) z (ch.frame z i) (ch.frame z j) +
      θ z k (dV ch z i j) = 0 := by
    intro i j k
    have h := (hθd k).hasFDerivAt.clm_apply (hVd j).hasFDerivAt
    have hev : (fun y => θ y k (ch.frame y j)) =ᶠ[𝓝 z]
        fun _ => (if k = j then 1 else 0 : ℝ) :=
      Filter.mem_of_superset (hU.mem_nhds hz) fun y hy => hθ.dual y hy k j
    have h1 := (h.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const _ z)
    have h2 := congrArg (fun L : E3 →L[ℝ] ℝ => L (ch.frame z i)) h1
    simpa [dV, add_comm] using h2
  have hGf : ∀ i j, Gw (ch.frame z i) (ch.frame z j) + ω z (dV ch z i j) =
      conjGrad ch F v Dv j z (ch.frame z i) := by
    intro i j
    rw [weakGradCov_apply, covOf_cf_apply, Finset.sum_add_distrib, add_assoc,
      ← Finset.sum_add_distrib]
    have e : ∀ k, fderiv ℝ (fun y => θ y k) z (ch.frame z i) (ch.frame z j) •
        (ex ch F z • v z k) + θ z k (dV ch z i j) • (ex ch F z • v z k) = 0 := fun k => by
      rw [← add_smul, hdual i j k, zero_smul]
    simp only [e, Finset.sum_const_zero, add_zero, hθ.dual z hz]
    simp
  have hX : ∀ i j, ω z (christX ch z i j) = ∑ k, (ch.Γs z k i j : ℂ) * (ex ch F z • v z k) -
      (1 / 2 : ℂ) * (ω z (dV ch z i j) + ω z (dV ch z j i)) := by
    intro i j
    simp only [christX, map_sub, map_sum, map_smul, hθ.covOf_frame (cf ch F v) hz, map_add,
      Complex.real_smul, ω, conj_apply]
    push_cast; ring
  have hkey : ∀ i j, Gw (ch.frame z i) (ch.frame z j) + Gw (ch.frame z j) (ch.frame z i) -
      2 * ω z (coordΓ ch θ z (ch.frame z i) (ch.frame z j)) = 2 * wdsym ch F v Dv z i j := by
    intro i j
    rw [hθ.coordΓ_frame hz, hX, wdsym]
    linear_combination hGf i j + hGf j i
  set Kb : E3 →L[ℝ] E3 →L[ℝ] ℂ := Gw + Gw.flip -
    (2 : ℝ) • ((ContinuousLinearMap.compL ℝ E3 E3 ℂ (ω z)).comp (coordΓ ch θ z))
  have hK : ∀ p q, Kb p q = Gw p q + Gw q p - 2 * ω z (coordΓ ch θ z p q) := by
    intro p q
    simp only [Kb, sub_apply, add_apply, ContinuousLinearMap.flip_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, Complex.real_smul]
    push_cast; ring
  have h1 := hθ.bilin_expand hz Kb a b
  simp only [hK, hkey, h0, mul_zero, smul_zero, Finset.sum_const_zero] at h1
  linear_combination h1

include hθc hD hvD in
/-- **Unique continuation for the weak `dsF v = 0`.** On an open preconnected `U ⊆ region`
carrying a `C²` coframe, let `v` have locally integrable frame components with locally integrable
weak gradients `Dv`. If `wdsF v = 0` a.e. on `U` and `v = 0` a.e. on a nonempty open `W ⊆ U`,
then `v = 0` a.e. on `U`. -/
theorem wdsF_uniqueContinuation (hθ : IsCoframe ch θ U) (hUc : IsPreconnected U)
    (hdsF : ∀ᵐ z ∂volume.restrict U, wdsF ch F v Dv z = 0) {W : Set E3} (hWo : IsOpen W)
    (hWU : W ⊆ U) (hWne : W.Nonempty) (hv0 : ∀ᵐ z ∂volume.restrict W, v z = 0) :
    ∀ᵐ z ∂volume.restrict U, v z = 0 := by
  have hK : ∀ᵐ x ∂volume.restrict U, ∀ a b, weakGradCov ch θ F v Dv x a b +
      weakGradCov ch θ F v Dv x b a = 2 * covOf θ (cf ch F v) x (coordΓ ch θ x a b) := by
    have h := (ae_restrict_iff' hU.measurableSet).1 hdsF
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [h] with z hz hzU
    exact weakKillingAt (hU := hU) (hθc := hθc) hθ hzU (wdsym_eq_zero_of_wdsF (hz hzU))
  have hω0 : ∀ᵐ x ∂volume.restrict W, covOf θ (cf ch F v) x = 0 :=
    hv0.mono fun x hx => ContinuousLinearMap.ext fun b => by simp [covOf_cf_apply, hx]
  have h := killing_weak_uniqueContinuation (contDiffOn_coordΓ hθc) hU hUc
    (locallyIntegrableOn_covOf hU hUr hθc hv) (locallyIntegrableOn_weakGradCov hU hUr hθc hv hD)
    (hasWeakGradOn_covOf hU hUr hθc hv hD hvD) hK hWo hWU hWne hω0
  rw [ae_restrict_iff' hU.measurableSet] at h ⊢
  filter_upwards [h] with z hz hzU
  ext j
  have e := hθ.covOf_frame (cf ch F v) hzU j
  rw [hz hzU, conj_apply, zero_apply] at e
  have hne : ex ch F z ≠ 0 := (Real.exp_pos _).ne'
  simpa using (smul_eq_zero.1 e.symm).resolve_left hne

end MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
