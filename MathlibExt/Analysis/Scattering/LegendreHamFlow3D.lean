/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D

/-!
# The Legendre bridge: a cotangent flow package from the tangent one (W1c)

#1721 builds, from the metrics, a global forward flow `Φ₂` of a cut-off geodesic spray
`geoField a₂` on `E3 × E3`, with its derivative `DΦ₂` (`ConformalChordFlow`). SUV's identity is
stated on the cotangent side (`SUVHamiltonianIdentity3D`). This file moves the package across with
the Legendre map `L(x, v) = (x, g₂(x) v)`, inverse `M(x, ξ) = (x, g₂⁻¹(x) ξ)`.

## Main results

* `legendreFlow`: `Z̃ = L ∘ Φ₂ ∘ M`, `DZ̃ = DL · DΦ₂ · DM` is a `FieldFlow` of the push-forward
  field `legField = DL (W ∘ M)` (`W = geoField a₂`), for any `C¹` metric with a `C¹` inverse.
* `legField_geoField_eq_hamField`: where `a₂` is the true acceleration of `g₂` at speed
  `u = g₂⁻¹ ξ`, the push-forward field is the Hamiltonian field of `g₂⁻¹`. #1721's `a₂` is the true
  acceleration on the shell for speeds `‖u‖ ≤ V`, so this holds at a bicharacteristic point once
  `‖g₂⁻¹ g₁ v‖ ≤ V` there (`hspd` below); it does not hold everywhere, which is why the identity
  of #1740 is stated for a `FieldFlow` with a field that agrees along the curve only.
* `legendre_lens`: tangent lens data `Φ₂(γ(-T), γ'(-T)) 2T = (γ T, γ' T)` give cotangent lens data
  `Z̃(Z 0, 2T) = Z(2T)` for `Z(s) = (γ(s - T), g₁ γ'(s - T))`, when `g₁ = g₂` as tensors at the two
  end points.
* `suv_identity_u_of_tangent`: SUV's identity in `u₀..u₃` for a `g₁` unit shell chord with end
  points on `S_R`, from `ConformalChordFlow` and `SameShellLensData`.

## What is assumed

* `g₂` and its inverse `Gm₂` are `C¹` (as operator-valued maps), and inverse to each other
  everywhere; `Dg₂` is the derivative of `g₂` and `DGm₂` that of `Gm₂` (in the form
  `d(DGm x w c) = -∂_w g(Gm c, Gm d)`) at the chord's points.
* `hspd`: `‖g₂⁻¹ g₁ γ'‖ ≤ V` along the chord (the package's cut-off speed); #1721 cuts off at
  `chordV c₀ c₀'`, which bounds unit vectors of either metric, not this mixed vector.
* `g₁` is `C¹` with derivative `Dg₁`, symmetric and inverse to `Gm₁` on the shell, with `DGm₁`
  the derivative of `Gm₁` there; the chord is then a bicharacteristic (`isBichar_chordLift`).
* For W1b's `hD` (`contDiff_legendreFlow_DΦ`): `g₂`, `Gm₂` smooth, and #1721's `(Φ₂, DΦ₂)` jointly
  smooth in `(y, t)` (smooth dependence of an ODE flow on data; named, not proved here).

## References

No mathematical novelty is claimed; the Legendre transform of geodesic flow into Hamiltonian flow
is classical, used throughout P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary
rigidity and the geodesic X-ray transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (E3 SameShellLensData)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D

open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.LegendreHamFlow3D

/-- The Legendre map `L(x, v) = (x, g(x) v)`. -/
def legL (g : Form3D) (p : E3 × E3) : Phase3 := (p.1, g p.1 p.2)

/-- Its inverse `M(x, ξ) = (x, Gm(x) ξ)`. -/
def legM (Gm : CoMetric3D) (q : Phase3) : E3 × E3 := (q.1, Gm q.1 q.2)

/-- The push-forward `DL(M q) (W (M q))` of a tangent field `W`. -/
def legField (g : Form3D) (Gm : CoMetric3D) (W : E3 × E3 → E3 × E3) (q : Phase3) : Phase3 :=
  fderiv ℝ (legL g) (legM Gm q) (W (legM Gm q))

variable {g : Form3D} {Gm : CoMetric3D}

lemma contDiff_legL (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (legL g) :=
  contDiff_fst.prodMk ((hg.comp contDiff_fst).clm_apply contDiff_snd)

lemma contDiff_legM (hGm : ContDiff ℝ 1 Gm) : ContDiff ℝ 1 (legM Gm) :=
  contDiff_fst.prodMk ((hGm.comp contDiff_fst).clm_apply contDiff_snd)

lemma legM_legL (hML : ∀ x v, Gm x (g x v) = v) (p : E3 × E3) : legM Gm (legL g p) = p := by
  simp [legM, legL, hML]

lemma legL_legM (hLM : ∀ x ξ, g x (Gm x ξ) = ξ) (q : Phase3) : legL g (legM Gm q) = q := by
  simp [legM, legL, hLM]

/-- The derivative of the Legendre map: `DL(x, v)(h, k) = (h, g(x) k + (∂_h g)(x) v)`. -/
lemma hasFDerivAt_legL (hg : ContDiff ℝ 1 g) (p : E3 × E3) :
    HasFDerivAt (legL g) ((ContinuousLinearMap.fst ℝ E3 E3).prod
      ((g p.1).comp (ContinuousLinearMap.snd ℝ E3 E3) +
        ((fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ E3 E3)).flip p.2)) p := by
  have hd : HasFDerivAt g (fderiv ℝ g p.1) p.1 :=
    (hg.differentiable one_ne_zero p.1).hasFDerivAt
  exact (hasFDerivAt_fst).prodMk ((hd.comp p hasFDerivAt_fst).clm_apply hasFDerivAt_snd)

/-- `DM(L p) ∘ DL(p) = id`. -/
lemma fderiv_legM_comp_legL (hg : ContDiff ℝ 1 g) (hGm : ContDiff ℝ 1 Gm)
    (hML : ∀ x v, Gm x (g x v) = v) (p : E3 × E3) :
    (fderiv ℝ (legM Gm) (legL g p)).comp (fderiv ℝ (legL g) p) =
      ContinuousLinearMap.id ℝ (E3 × E3) := by
  have h1 := ((contDiff_legM hGm).differentiable one_ne_zero (legL g p)).hasFDerivAt.comp p
    ((contDiff_legL hg).differentiable one_ne_zero p).hasFDerivAt
  have hid : legM Gm ∘ legL g = id := funext (legM_legL hML)
  rw [hid] at h1
  exact h1.unique (hasFDerivAt_id p)

/-- `DL(M q) ∘ DM(q) = id`. -/
lemma fderiv_legL_comp_legM (hg : ContDiff ℝ 1 g) (hGm : ContDiff ℝ 1 Gm)
    (hLM : ∀ x ξ, g x (Gm x ξ) = ξ) (q : Phase3) :
    (fderiv ℝ (legL g) (legM Gm q)).comp (fderiv ℝ (legM Gm) q) =
      ContinuousLinearMap.id ℝ Phase3 := by
  have h1 := ((contDiff_legL hg).differentiable one_ne_zero (legM Gm q)).hasFDerivAt.comp q
    ((contDiff_legM hGm).differentiable one_ne_zero q).hasFDerivAt
  have hid : legL g ∘ legM Gm = id := funext (legL_legM hLM)
  rw [hid] at h1
  exact h1.unique (hasFDerivAt_id q)

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}

/-- **The Legendre conjugate of #1721's flow package** is a forward flow, with derivative, of the
push-forward of the cut-off spray. -/
def legendreFlow (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) {Gm₂ : CoMetric3D}
    (hg : ContDiff ℝ 1 g₂) (hGm : ContDiff ℝ 1 Gm₂) (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ)
    (hML : ∀ x v, Gm₂ x (g₂ x v) = v) : FieldFlow (legField g₂ Gm₂ (geoField F.a₂)) where
  Φ q τ := legL g₂ (F.Φ₂ (legM Gm₂ q) τ)
  DΦ q τ := (fderiv ℝ (legL g₂) (F.Φ₂ (legM Gm₂ q) τ)).comp
    ((F.DΦ₂ (legM Gm₂ q) τ).comp (fderiv ℝ (legM Gm₂) q))
  cont_V := by
    have hW : Continuous (geoField F.a₂) := continuous_snd.prodMk F.cont_a₂
    exact (((contDiff_legL hg).continuous_fderiv one_ne_zero).comp
      (contDiff_legM hGm).continuous).clm_apply (hW.comp (contDiff_legM hGm).continuous)
  cont_Φ := by
    have hm : ContinuousOn (fun q : Phase3 × ℝ => (legM Gm₂ q.1, q.2)) (univ ×ˢ Ici 0) :=
      (((contDiff_legM hGm).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    have hmaps : MapsTo (fun q : Phase3 × ℝ => (legM Gm₂ q.1, q.2)) (univ ×ˢ Ici 0)
        (univ ×ˢ Ici 0) := fun q hq => ⟨trivial, hq.2⟩
    exact (contDiff_legL hg).continuous.comp_continuousOn (F.cont_Φ.comp hm hmaps)
  cont_D := by
    have hm : ContinuousOn (fun q : Phase3 × ℝ => (legM Gm₂ q.1, q.2)) (univ ×ˢ Ici 0) :=
      (((contDiff_legM hGm).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    have hmaps : MapsTo (fun q : Phase3 × ℝ => (legM Gm₂ q.1, q.2)) (univ ×ˢ Ici 0)
        (univ ×ˢ Ici 0) := fun q hq => ⟨trivial, hq.2⟩
    have hΦ := F.cont_Φ.comp hm hmaps
    have hD := F.cont_D.comp hm hmaps
    have hL := ((contDiff_legL hg).continuous_fderiv one_ne_zero).comp_continuousOn hΦ
    have hM := (((contDiff_legM hGm).continuous_fderiv one_ne_zero).comp
      continuous_fst).continuousOn (s := univ ×ˢ Ici (0 : ℝ))
    exact hL.clm_comp (hD.clm_comp hM)
  hasFDeriv := by
    intro q τ hτ
    have hdM : HasFDerivAt (legM Gm₂) (fderiv ℝ (legM Gm₂) (q, τ).1) (q, τ).1 :=
      ((contDiff_legM hGm).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hdM.comp (q, τ) (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, τ)))
    have hm := h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (q, τ)))
    have hΦ := (F.hasFDeriv (legM Gm₂ q) τ hτ).comp (q, τ) hm
    have hL := (((contDiff_legL hg).differentiable one_ne_zero
      (F.Φ₂ (legM Gm₂ q) τ)).hasFDerivAt).comp (q, τ) hΦ
    refine hL.congr_fderiv ?_
    ext r <;> simp [legField, legM_legL hML]
  transport := by
    intro q τ hτ
    have h := congrArg (fun A => A (geoField F.a₂ (legM Gm₂ q)))
      (fderiv_legM_comp_legL hg hGm hML (legM Gm₂ q))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      legL_legM hLM] at h
    simp only [legField, ContinuousLinearMap.comp_apply, h, F.transport _ _ hτ, legM_legL hML]
  init := fun q => by simp [F.init, legL_legM hLM]
  D_zero := fun q => by
    simp only [F.init, F.D_zero, ContinuousLinearMap.id_comp]
    exact fderiv_legL_comp_legM hg hGm hLM q

/-- **The push-forward of the true spray is the Hamiltonian field.** At `q = (x, ξ)`, with
`u = Gm x ξ`, if `a x u` is the `g`-acceleration of speed `u` and `DGm` is the derivative of the
inverse, then `DL(M q)(u, a x u) = (Gm ξ, -½ ∂ₓ(ξ Gm ξ))`. -/
theorem legField_geoField_eq_hamField (hg : ContDiff ℝ 1 g) {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {DGm : CoDeriv3D} {a : E3 → E3 → E3} (q : Phase3)
    (hacc : ∀ w, g q.1 (a q.1 (Gm q.1 q.2)) w + koszulForm Dg q.1 (Gm q.1 q.2) w = 0)
    (hDg : ∀ u v w, Dg q.1 u v w = fderiv ℝ g q.1 w u v)
    (hDGm : ∀ w (c d : Cov3), d (DGm q.1 w c) = -Dg q.1 (Gm q.1 c) (Gm q.1 d) w) :
    legField g Gm (geoField a) q = hamField Gm DGm q := by
  rw [legField, (hasFDerivAt_legL hg (legM Gm q)).fderiv]
  refine Prod.ext rfl ?_
  ext w
  have h := hacc w
  simp only [koszulForm] at h
  simp only [legM, geoField, hamField, ContinuousLinearMap.prod_apply,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', smul_apply, quadDeriv_apply,
    hDGm, ← hDg, smul_eq_mul]
  linarith

/-- **Cotangent lens data from tangent lens data.** If the `g₂` flow carries the start of the
chord to its end, and `g₁ = g₂` as tensors at the two end points, then the Legendre conjugate
carries `Z 0` to `Z (2T)`, for `Z s = (γ(s - T), g₁ γ'(s - T))`. -/
theorem legendre_lens (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) {Gm₂ : CoMetric3D}
    (hg : ContDiff ℝ 1 g₂) (hGm : ContDiff ℝ 1 Gm₂) (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ)
    (hML : ∀ x v, Gm₂ x (g₂ x v) = v) {γ γ' : ℝ → E3} {T : ℝ}
    (hend : F.Φ₂ (γ (-T), γ' (-T)) (2 * T) = (γ T, γ' T))
    (hg0 : g₁ (γ (-T)) = g₂ (γ (-T))) (hgT : g₁ (γ T) = g₂ (γ T)) :
    (legendreFlow F hg hGm hLM hML).Φ (γ (0 - T), g₁ (γ (0 - T)) (γ' (0 - T))) (2 * T) =
      (γ (2 * T - T), g₁ (γ (2 * T - T)) (γ' (2 * T - T))) := by
  have e : 2 * T - T = T := by ring
  simp only [legendreFlow, legM, zero_sub, e, hg0, hML, hend, legL, hgT]

/-! ## Smoothness of the conjugated flow derivative (W1b's `hD`) -/

lemma contDiff_infty_legL (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (legL g) :=
  contDiff_fst.prodMk ((hg.comp contDiff_fst).clm_apply contDiff_snd)

lemma contDiff_infty_legM (hGm : ContDiff ℝ ∞ Gm) : ContDiff ℝ ∞ (legM Gm) :=
  contDiff_fst.prodMk ((hGm.comp contDiff_fst).clm_apply contDiff_snd)

/-- **W1b's `hD` from the tangent side.** If `g₂`, `Gm₂` are smooth and #1721's flow and its
derivative are jointly smooth in `(y, t)`, then for every smooth chart `κc` the map
`(p, t) ↦ DZ̃(κc p, t)` is smooth. The joint smoothness of `(Φ₂, DΦ₂)` (smooth dependence of an
ODE flow on data) stays a named input. -/
theorem contDiff_legendreFlow_DΦ (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) {Gm₂ : CoMetric3D}
    (hg : ContDiff ℝ 1 g₂) (hGm : ContDiff ℝ 1 Gm₂) (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ)
    (hML : ∀ x v, Gm₂ x (g₂ x v) = v) (hgs : ContDiff ℝ ∞ g₂) (hGms : ContDiff ℝ ∞ Gm₂)
    (hΦ₂ : ContDiff ℝ ∞ (fun y : (E3 × E3) × ℝ => F.Φ₂ y.1 y.2))
    (hDΦ₂ : ContDiff ℝ ∞ (fun y : (E3 × E3) × ℝ => F.DΦ₂ y.1 y.2))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {κc : P → Phase3}
    (hκ : ContDiff ℝ ∞ κc) :
    ContDiff ℝ ∞ (fun z : P × ℝ => (legendreFlow F hg hGm hLM hML).DΦ (κc z.1) z.2) := by
  have hm : ContDiff ℝ ∞ (fun z : P × ℝ => (legM Gm₂ (κc z.1), z.2)) :=
    ((contDiff_infty_legM hGms).comp (hκ.comp contDiff_fst)).prodMk contDiff_snd
  have hdL := (contDiff_infty_iff_fderiv.mp (contDiff_infty_legL hgs)).2
  have hdM := (contDiff_infty_iff_fderiv.mp (contDiff_infty_legM hGms)).2
  exact (hdL.comp (hΦ₂.comp hm)).clm_comp
    ((hDΦ₂.comp hm).clm_comp (hdM.comp (hκ.comp contDiff_fst)))

/-- The cotangent lift `Z(s) = (γ(s - T), g₁ γ'(s - T))` of a chord on `[-T, T]`, on `[0, 2T]`. -/
def chordLift (g₁ : Form3D) (γ γ' : ℝ → E3) (T s : ℝ) : Phase3 :=
  (γ (s - T), g₁ (γ (s - T)) (γ' (s - T)))

/-- The cotangent lift of a `g₁` unit shell chord is a bicharacteristic of `Gm₁`, from the
geodesic equation (`isBichar_of_geodesic`), when `g₁` is `C¹` with derivative `Dg₁` and `DGm₁` is
the derivative of its inverse on the shell. -/
theorem isBichar_chordLift {Gm₁ : CoMetric3D} {DGm₁ : CoDeriv3D} (hg₁ : ContDiff ℝ 1 g₁)
    (hDg₁ : ∀ x ∈ outerShell3D r₀ R, ∀ u v w, Dg₁ x u v w = fderiv ℝ g₁ x w u v)
    (hinv'₁ : ∀ x ∈ outerShell3D r₀ R, ∀ v : E3, Gm₁ x (g₁ x v) = v)
    (hDGm₁ : ∀ x ∈ outerShell3D r₀ R, ∀ w (c d : Cov3),
      d (DGm₁ x w c) = -Dg₁ x (Gm₁ x c) (Gm₁ x d) w)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T) :
    IsBichar Gm₁ DGm₁ (chordLift g₁ γ γ' T) (2 * T) := by
  have hT := hγ.hτ
  refine isBichar_of_geodesic (γ := fun s => γ (s - T)) (γ' := fun s => γ' (s - T))
    (γ'' := fun s => γ'' (s - T))
    (Dcur := fun s => fderiv ℝ g₁ (γ (s - T)) (γ' (s - T))) (Dg := Dg₁) (by linarith)
    (hasDerivWithinAt_shift hγ.hasDeriv_γ) (hasDerivWithinAt_shift hγ.hasDeriv_γ') ?_ ?_
    (fun s hs => hγ.ode _ (shift_mapsTo hs))
    (fun s hs => hinv'₁ _ (hγ.in_shell _ (shift_mapsTo hs)))
    (fun s hs => hDGm₁ _ (hγ.in_shell _ (shift_mapsTo hs)))
  · intro s hs
    exact ((hg₁.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivWithinAt s
      (hasDerivWithinAt_shift hγ.hasDeriv_γ s hs)
  · intro s hs a b
    exact (hDg₁ _ (hγ.in_shell _ (shift_mapsTo hs)) a b _).symm

/-- **SUV's identity in `u₀..u₃` from #1721's tangent package (W1c).** Along a `g₁` unit shell
chord with end points on `S_R`, with tangent lens data `SameShellLensData`, `g₁ = g₂` as tensors on
`S_R`, and the Legendre conjugate of #1721's flow as the `g₂` package:
`∫₀^{2T} e^{F/x}(Σⱼ Aʲ uⱼ(X', X') + Σ_r Bʳ u₀(e_r, X')) ds = 0`. -/
theorem suv_identity_u_of_tangent (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hlensT : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) {Gm₁ Gm₂ : CoMetric3D} {DGm₁ DGm₂ : CoDeriv3D}
    (hg : ContDiff ℝ 1 g₂) (hGm : ContDiff ℝ 1 Gm₂) (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ)
    (hML : ∀ x v, Gm₂ x (g₂ x v) = v)
    (hDg₂ : ∀ x ∈ outerShell3D r₀ R, ∀ u v w, Dg₂ x u v w = fderiv ℝ g₂ x w u v)
    (hDGm₂ : ∀ x ∈ outerShell3D r₀ R, ∀ w (c d : Cov3),
      d (DGm₂ x w c) = -Dg₂ x (Gm₂ x c) (Gm₂ x d) w)
    (hbdy : ∀ x : E3, ‖x‖ = R → g₁ x = g₂ x) (bdf : E3 → ℝ) (Fd : ℝ)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (h1 : ‖γ (-T)‖ = R) (h2 : ‖γ T‖ = R)
    (hspd : ∀ t ∈ Icc (-T) T, ‖Gm₂ (γ t) (g₁ (γ t) (γ' t))‖ ≤ F.V)
    (hg₁ : ContDiff ℝ 1 g₁)
    (hDg₁ : ∀ x ∈ outerShell3D r₀ R, ∀ u v w, Dg₁ x u v w = fderiv ℝ g₁ x w u v)
    (hDGm₁ : ∀ x ∈ outerShell3D r₀ R, ∀ w (c d : Cov3),
      d (DGm₁ x w c) = -Dg₁ x (Gm₁ x c) (Gm₁ x d) w)
    (hV₁ : Continuous (hamField Gm₁ DGm₁))
    (hinv : ∀ x ∈ outerShell3D r₀ R, ∀ ξ : Cov3, g₁ x (Gm₁ x ξ) = ξ)
    (hinv' : ∀ x ∈ outerShell3D r₀ R, ∀ v : E3, Gm₁ x (g₁ x v) = v)
    (hsymm : ∀ x ∈ outerShell3D r₀ R, ∀ v w : E3, g₁ x v w = g₁ x w v) :
    ∫ s in (0 : ℝ)..2 * T, suvUIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂
      (legendreFlow F hg hGm hLM hML) bdf Fd (chordLift g₁ γ γ' T) (2 * T) s = 0 := by
  obtain ⟨η, η', η'', hη, e1, e2, e3, e4⟩ := hlensT γ γ' γ'' T hγ h1 h2
  have hend : F.Φ₂ (γ (-T), γ' (-T)) (2 * T) = (γ T, γ' T) := by
    have := F.traj η η' η'' T hη (2 * T) ⟨by linarith [hγ.hτ], le_rfl⟩
    rw [show 2 * T - T = T by ring] at this
    rw [e1, e2, this, e3, e4]
  have hZ := isBichar_chordLift hg₁ hDg₁ hinv' hDGm₁ hγ
  have hin : ∀ s ∈ Icc (0 : ℝ) (2 * T), γ (s - T) ∈ outerShell3D r₀ R :=
    fun s hs => hγ.in_shell _ (shift_mapsTo hs)
  refine suv_identity_u g₁ _ bdf Fd hZ hV₁
    (legendre_lens F hg hGm hLM hML hend (hbdy _ h1) (hbdy _ h2)) ?_
    (fun s hs => hinv _ (hin s hs)) (fun s hs => hinv' _ (hin s hs))
    (fun s hs => hsymm _ (hin s hs))
  intro s hs
  have hx := hγ.in_shell _ (shift_mapsTo hs)
  exact legField_geoField_eq_hamField hg _
    (fun w => F.accel₂ _ hx _ (hspd _ (shift_mapsTo hs)) w) (hDg₂ _ hx) (hDGm₂ _ hx)

end MathlibExt.Analysis.Scattering.LegendreHamFlow3D
