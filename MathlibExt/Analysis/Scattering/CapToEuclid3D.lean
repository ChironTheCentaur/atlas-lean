/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeakGradDiffeo3D
public import MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D
public import MathlibExt.Analysis.Scattering.UCOnTau3D

/-!
# From a cap chart to Euclidean coordinates (tensor rigidity, UCOnTau cap step)

The layer step of #1718 produces, on one lens cap, a weak field in the cap's scattering frame
(`UCOnTau3D.AdmOn`, `wds`). The unique continuation on the annulus is Euclidean
(`UCOnTau3D.AdmE`, `edsE`). This file carries a cap field to Euclidean coordinates.

* `chrMap g w`: the Christoffel symbols of `g` as a bilinear map, `Γ(a, b) = Σ Γᵏᵢⱼ aⁱ bʲ eₖ`
  (the same map as `chrBil` of `ShellGlobalChart3D`).
* `inner_chrMap`: the Koszul formula, `g(Γ(a, b), c) = (∂ₐg(b, c) + ∂_b g(a, c) - ∂_c g(a, b))/2`.
* `chrMap_pullBy`: **the Christoffel law under a change of variables.** For the pulled back metric
  `Ψ^* G`, `DΨ (Γ_{Ψ^*G}(a, b)) = Γ_G(DΨ a, DΨ b) + D²Ψ(a, b)`.

No mathematical novelty is claimed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

-- as in `KillingWeakScatBridge3D`: bilinear-form-valued integrability needs a deeper search
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.CapToEuclid3D

open Set Filter Topology MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e e_apply gmat dg chrL chr sum_gmat_chr
  dg_symm isUnit_det_gmat)

/-! ## The Christoffel map and the Koszul formula -/

section Christoffel

variable (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ)

/-- The Christoffel symbols of `g` as a bilinear map: `Γ(a, b) = Σₖ Σᵢⱼ Γᵏᵢⱼ aⁱ bʲ eₖ`. -/
def chrMap (w : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  ∑ k, ∑ i, ∑ j, chr g w k i j •
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight
      ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).smulRight (e k))

lemma chrMap_apply (w a b : E3) :
    chrMap g w a b = ∑ k, ∑ i, ∑ j, (chr g w k i j * a i * b j) • e k := by
  simp only [chrMap]
  simp [smul_smul]

lemma chrMap_apply_coord (w a b : E3) (m : Fin 3) :
    chrMap g w a b m = ∑ i, ∑ j, chr g w m i j * a i * b j := by
  rw [chrMap_apply]
  simp [e_apply]

variable {g}

lemma sum_smul_e (x : E3) : ∑ i, x i • e i = x := by
  ext l
  simp [e_apply]

/-- A bilinear form in coordinates. -/
lemma bilin_coord (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (x y : E3) :
    B x y = ∑ m, ∑ l, x m * y l * B (e m) (e l) := by
  conv_lhs => rw [← sum_smul_e x, ← sum_smul_e y]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three]
  ring

/-- A trilinear form in coordinates. -/
lemma trilin_coord (T : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) (x y z : E3) :
    T x y z = ∑ k, ∑ i, ∑ j, x k * y i * z j * T (e k) (e i) (e j) := by
  conv_lhs => rw [← sum_smul_e x]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bilin_coord (T (e k)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma fderiv_symm (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a) (w a b c : E3) :
    fderiv ℝ g w a b c = fderiv ℝ g w a c b := by
  simp only [← PolarCapScatChart3D.fderiv_apply_apply (hg w)]
  congr 2
  funext z
  exact hsym z _ _

/-- A Gram matrix positive definite at `w` is invertible (pointwise form of `isUnit_det_gmat`). -/
lemma isUnit_det_gmat_at {w : E3} (hpos : ∀ a, a ≠ 0 → 0 < g w a a) : IsUnit (gmat g w).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let a : E3 := ∑ i, v i • e i
  have ha : a ≠ 0 := by
    intro ha; apply hv; funext i
    have := congrArg (fun a : E3 => a i) ha
    simpa [a, e_apply] using this
  have hga : g w a a = 0 := by
    have : g w a a = ∑ i, v i * Matrix.mulVec (gmat g w) v i := by
      rw [bilin_coord (g w)]
      simp only [a, Matrix.mulVec, dotProduct, gmat, Matrix.of_apply, Finset.mul_sum]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, e_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, hMv]; simp
  exact (hpos a ha).ne' hga

/-- **The Koszul formula** for the coordinate Christoffel symbols:
`g(Γ(a, b), c) = (∂ₐ g(b, c) + ∂_b g(a, c) - ∂_c g(a, b)) / 2`. -/
theorem inner_chrMap (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a) {w : E3}
    (hdet : IsUnit (gmat g w).det) (a b c : E3) :
    g w (chrMap g w a b) c =
      (fderiv ℝ g w a b c + fderiv ℝ g w b a c - fderiv ℝ g w c a b) / 2 := by
  have h1 : g w (chrMap g w a b) c =
      ∑ l, ∑ i, ∑ j, c l * a i * b j * ∑ m, gmat g w m l * chr g w m i j := by
    have hgm : ∀ m l, g w (e m) (e l) = gmat g w m l := fun _ _ => rfl
    rw [bilin_coord (g w)]
    simp only [chrMap_apply_coord, hgm, Fin.sum_univ_three]
    ring
  rw [h1, fderiv_symm hg hsym w a b c, fderiv_symm hg hsym w b a c,
    trilin_coord (fderiv ℝ g w) a c b, trilin_coord (fderiv ℝ g w) b c a,
    trilin_coord (fderiv ℝ g w) c a b]
  simp only [sum_gmat_chr hsym hdet, chrL, dg, Fin.sum_univ_three]
  ring

end Christoffel

/-! ## The Christoffel law under a change of variables -/

section Pull

variable (Ψ : E3 → E3) (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ)

/-- The pulled back metric `(Ψ^* G)_w(a, b) = G_{Ψ w}(DΨ a, DΨ b)`. -/
def pullBy (w : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip (fderiv ℝ Ψ w)).comp
    ((G (Ψ w)).comp (fderiv ℝ Ψ w))

variable {Ψ G}

@[simp] lemma pullBy_apply (w a b : E3) :
    pullBy Ψ G w a b = G (Ψ w) (fderiv ℝ Ψ w a) (fderiv ℝ Ψ w b) := rfl

lemma pullMetric_eq_pullBy (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (G : PolarCapScatChart3D.Form3D) :
    PolarCapScatChart3D.pullMetric O r d η G = pullBy (PolarCapScatChart3D.Ψ O r d η) G := rfl

lemma differentiable_pullBy (hΨ : ContDiff ℝ 2 Ψ) (hG : Differentiable ℝ G) :
    Differentiable ℝ (pullBy Ψ G) := by
  have hD : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  exact ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip.differentiable.comp hD).clm_comp
    ((hG.comp hΨd).clm_comp hD)

/-- The derivative of the pulled back metric:
`∂ₐ(Ψ^*G)(b, c) = (∂_{DΨ a} G)(DΨ b, DΨ c) + G(D²Ψ(a, b), DΨ c) + G(DΨ b, D²Ψ(a, c))`. -/
theorem fderiv_pullBy (hΨ : ContDiff ℝ 2 Ψ) (hG : Differentiable ℝ G) (w a b c : E3) :
    fderiv ℝ (pullBy Ψ G) w a b c =
      fderiv ℝ G (Ψ w) (fderiv ℝ Ψ w a) (fderiv ℝ Ψ w b) (fderiv ℝ Ψ w c) +
      G (Ψ w) (fderiv ℝ (fderiv ℝ Ψ) w a b) (fderiv ℝ Ψ w c) +
      G (Ψ w) (fderiv ℝ Ψ w b) (fderiv ℝ (fderiv ℝ Ψ) w a c) := by
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ w) w :=
    ((hΨ.differentiable (by norm_num)) w).hasFDerivAt
  have hDΨ : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) w) w :=
    (((hΨ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) w).hasFDerivAt
  have hGd : HasFDerivAt G (fderiv ℝ G (Ψ w)) (Ψ w) := (hG (Ψ w)).hasFDerivAt
  have h2 := ((hGd.comp w hΨd).clm_apply (hDΨ.clm_apply (hasFDerivAt_const b w))).clm_apply
    (hDΨ.clm_apply (hasFDerivAt_const c w))
  rw [← PolarCapScatChart3D.fderiv_apply_apply (differentiable_pullBy hΨ hG w)]
  change fderiv ℝ (fun z => (G ∘ Ψ) z (fderiv ℝ Ψ z b) (fderiv ℝ Ψ z c)) w a = _
  rw [h2.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
  ring

/-- **The Christoffel law under a change of variables.** If `DΨ w` is onto and `G` is positive
definite, `DΨ (Γ_{Ψ^*G}(a, b)) = Γ_G(DΨ a, DΨ b) + D²Ψ(a, b)`. -/
theorem chrMap_pullBy (hΨ : ContDiff ℝ 2 Ψ) (hG : Differentiable ℝ G)
    (hsym : ∀ z a b, G z a b = G z b a) (hpos : ∀ z a, a ≠ 0 → 0 < G z a a) {w : E3}
    (honto : Function.Surjective (fderiv ℝ Ψ w)) (a b : E3) :
    fderiv ℝ Ψ w (chrMap (pullBy Ψ G) w a b) =
      chrMap G (Ψ w) (fderiv ℝ Ψ w a) (fderiv ℝ Ψ w b) + fderiv ℝ (fderiv ℝ Ψ) w a b := by
  set P := fderiv ℝ Ψ w
  set H := fderiv ℝ (fderiv ℝ Ψ) w
  have hHs : ∀ x y, H x y = H y x := fun x y =>
    ((hΨ.contDiffAt (x := w)).isSymmSndFDerivAt (by simp)) x y
  have hsymg : ∀ z a b, pullBy Ψ G z a b = pullBy Ψ G z b a := fun z a b => by
    simp only [pullBy_apply]; exact hsym _ _ _
  have hinj : Function.Injective P := by
    have := (LinearMap.injective_iff_surjective (f := (P : E3 →ₗ[ℝ] E3))).2 honto
    exact this
  have hdetg : IsUnit (gmat (pullBy Ψ G) w).det := isUnit_det_gmat_at fun x hx => by
    rw [pullBy_apply]
    exact hpos _ _ fun h => hx (hinj (by rw [h, map_zero]))
  have hdetG : IsUnit (gmat G (Ψ w)).det := isUnit_det_gmat_at fun x hx => hpos _ _ hx
  have hgd := differentiable_pullBy hΨ hG
  set X := P (chrMap (pullBy Ψ G) w a b) - chrMap G (Ψ w) (P a) (P b) - H a b
  have hX : ∀ c, G (Ψ w) X (P c) = 0 := by
    intro c
    have k1 := inner_chrMap hgd hsymg hdetg a b c
    have k2 := inner_chrMap hG hsym hdetG (P a) (P b) (P c)
    rw [pullBy_apply] at k1
    simp only [fderiv_pullBy hΨ hG] at k1
    simp only [X, map_sub, sub_apply]
    rw [k1, k2, hHs b a, hHs c a, hHs c b, hsym (Ψ w) (P b) (H a c),
      hsym (Ψ w) (P a) (H b c)]
    ring
  have h0 : X = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ := honto X
    have h := hX c
    rw [hc] at h
    exact (hpos (Ψ w) X hne).ne' h
  have : X = 0 := h0
  simp only [X] at this
  rw [sub_sub, sub_eq_zero] at this
  exact this

end Pull


/-! ## A left inverse on an open set: first and second derivatives -/

section Inverse

variable {Ψ Φ : E3 → E3} {H : Set E3}

/-- `DΨ(Φ z) ∘ DΦ(z) = id` where `Ψ ∘ Φ = id` near `z`. -/
theorem fderiv_comp_fderiv_inv (hΨ : ContDiff ℝ 2 Ψ) (hH : IsOpen H) (hΦ : ContDiffOn ℝ 2 Φ H)
    (hΨΦ : ∀ z ∈ H, Ψ (Φ z) = z) {z : E3} (hz : z ∈ H) :
    (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ E3 := by
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    ((hΦ.contDiffAt (hH.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (Φ z)) (Φ z) :=
    ((hΨ.differentiable (by norm_num)) _).hasFDerivAt
  have hev : (Ψ ∘ Φ) =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (hH.mem_nhds hz) fun y hy => hΨΦ y hy
  exact ((hΨd.comp z hΦd).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id z)

/-- The second derivative of a left inverse: `DΨ(Φ z)(D²Φ z (u, b)) = -D²Ψ(Φ z)(DΦ u, DΦ b)`. -/
theorem fderiv_fderiv_inv (hΨ : ContDiff ℝ 2 Ψ) (hH : IsOpen H) (hΦ : ContDiffOn ℝ 2 Φ H)
    (hΨΦ : ∀ z ∈ H, Ψ (Φ z) = z) {z : E3} (hz : z ∈ H) (u b : E3) :
    fderiv ℝ Ψ (Φ z) (fderiv ℝ (fderiv ℝ Φ) z u b) =
      -fderiv ℝ (fderiv ℝ Ψ) (Φ z) (fderiv ℝ Φ z u) (fderiv ℝ Φ z b) := by
  have hΦa : ContDiffAt ℝ 2 Φ z := hΦ.contDiffAt (hH.mem_nhds hz)
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ z) z := (hΦa.differentiableAt (by norm_num)).hasFDerivAt
  have hDΦ : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) z) z :=
    ((hΦa.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hDΨ : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (Φ z)) (Φ z) :=
    (((hΨ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) _).hasFDerivAt
  have h := (hDΨ.comp z hΦd).clm_comp hDΦ
  have hev : (fun y => ((fderiv ℝ Ψ ∘ Φ) y).comp (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      fun _ => ContinuousLinearMap.id ℝ E3 :=
    Filter.mem_of_superset (hH.mem_nhds hz) fun y hy =>
      fderiv_comp_fderiv_inv hΨ hH hΦ hΨΦ hy
  have h0 := (h.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const _ z)
  have h1 := congrArg (fun L : E3 →L[ℝ] E3 →L[ℝ] E3 => L u b) h0
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply] at h1
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply] at h1
  exact eq_neg_of_add_eq_zero_left h1

end Inverse

/-! ## Weak gradients: a continuous linear image, a `C¹` right factor, a change of variables -/

section Weak

variable {U : Set E3}

/-- A continuous linear map commutes with weak gradients. -/
theorem HasWeakGradOn.clm_left {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : E3 → V} {Df : E3 → E3 →L[ℝ] V} (hf : HasWeakGradOn f Df U)
    (hfi : LocallyIntegrableOn f U) (hDi : LocallyIntegrableOn Df U) (L : V →L[ℝ] W) :
    HasWeakGradOn (fun z => L (f z)) (fun z => L.comp (Df z)) U := by
  intro ψ hψ hψc hψs u
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have I1 : Integrable fun x => fderiv ℝ ψ x u • f x :=
    integrable_smul_of_tsupport hdψ (hψc.fderiv_apply (𝕜 := ℝ) u)
      ((tsupport_fderiv_apply_subset ℝ u).trans hψs) hfi
  have I2 : Integrable fun x => ψ x • Df x u :=
    integrable_smul_of_tsupport hψ1.continuous hψc hψs fun x hx => by
      obtain ⟨t, ht, hi⟩ := hDi x hx
      exact ⟨t, ht, (ContinuousLinearMap.apply ℝ V u).integrable_comp hi⟩
  have e1 : (fun x => fderiv ℝ ψ x u • L (f x)) = fun x => L (fderiv ℝ ψ x u • f x) := by
    funext x; rw [map_smul]
  have e2 : (fun x => ψ x • (L.comp (Df x)) u) = fun x => L (ψ x • Df x u) := by
    funext x; rw [map_smul]; rfl
  rw [e1, e2, L.integral_comp_comm I1, L.integral_comp_comm I2, hf ψ hψ hψc hψs u, map_neg]

/-- The weak gradient of `f ∘ M`, `f` a covector field and `M` a `C¹` operator field. -/
def gradComp (f : E3 → E3 →L[ℝ] ℂ) (Df : E3 → E3 →L[ℝ] E3 →L[ℝ] ℂ) (M : E3 → E3 →L[ℝ] E3)
    (z : E3) : E3 →L[ℝ] E3 →L[ℝ] ℂ :=
  ((ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip (M z)).comp (Df z) +
    ((ContinuousLinearMap.compL ℝ E3 E3 ℂ) (f z)).comp (fderiv ℝ M z)

@[simp] lemma gradComp_apply (f : E3 → E3 →L[ℝ] ℂ) (Df : E3 → E3 →L[ℝ] E3 →L[ℝ] ℂ)
    (M : E3 → E3 →L[ℝ] E3) (z u b : E3) :
    gradComp f Df M z u b = Df z u (M z b) + f z (fderiv ℝ M z u b) := by
  simp [gradComp]

theorem locallyIntegrableOn_comp_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hU : IsOpen U) {f : E3 → E3 →L[ℝ] W}
    (hfi : LocallyIntegrableOn f U) {M : E3 → E3 →L[ℝ] E3} (hM : ContinuousOn M U) :
    LocallyIntegrableOn (fun z => (f z).comp (M z)) U := by
  have h := locallyIntegrableOn_clm_continuousOn hU
    (M := fun z => (ContinuousLinearMap.compL ℝ E3 E3 W).flip (M z))
    ((ContinuousLinearMap.compL ℝ E3 E3 W).flip.continuous.comp_continuousOn hM) hfi
  convert h using 1
  funext z; ext b; simp

theorem locallyIntegrableOn_gradComp (hU : IsOpen U) {f : E3 → E3 →L[ℝ] ℂ}
    {Df : E3 → E3 →L[ℝ] E3 →L[ℝ] ℂ} (hfi : LocallyIntegrableOn f U)
    (hDi : LocallyIntegrableOn Df U) {M : E3 → E3 →L[ℝ] E3} (hM : ContDiffOn ℝ 1 M U) :
    LocallyIntegrableOn (gradComp f Df M) U := by
  have hDMc : ContinuousOn (fderiv ℝ M) U := hM.continuousOn_fderiv_of_isOpen hU le_rfl
  have h1 := locallyIntegrableOn_clm_continuousOn hU
    (M := fun z => ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℂ) (E3 →L[ℝ] ℂ)
      ((ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip (M z)))
    ((ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℂ) (E3 →L[ℝ] ℂ)).continuous.comp_continuousOn
      ((ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip.continuous.comp_continuousOn
        hM.continuousOn)) hDi
  have h2 := locallyIntegrableOn_clm_continuousOn hU
    (M := fun z => ((ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] E3) (E3 →L[ℝ] ℂ)).flip
      (fderiv ℝ M z)).comp (ContinuousLinearMap.compL ℝ E3 E3 ℂ))
    (((ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] E3) (E3 →L[ℝ] ℂ)).flip.continuous
      |>.comp_continuousOn hDMc).clm_comp continuousOn_const) hfi
  convert h1.add h2 using 1
  funext z; ext u b; simp [gradComp]

/-- **Weak product rule with a `C¹` right factor:** `∂ (f ∘ M) = (∂f) ∘ M + f ∘ ∂M`. -/
theorem HasWeakGradOn.comp_clm (hU : IsOpen U) {f : E3 → E3 →L[ℝ] ℂ}
    {Df : E3 → E3 →L[ℝ] E3 →L[ℝ] ℂ} (hf : HasWeakGradOn f Df U) (hfi : LocallyIntegrableOn f U)
    (hDi : LocallyIntegrableOn Df U) {M : E3 → E3 →L[ℝ] E3} (hM : ContDiffOn ℝ 1 M U) :
    HasWeakGradOn (fun z => (f z).comp (M z)) (gradComp f Df M) U := by
  have hMc : ∀ b l, ContDiffOn ℝ 1 (fun z => M z b l) U := fun b l =>
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hM.clm_apply contDiffOn_const)
  have hDMc : ContinuousOn (fderiv ℝ M) U := hM.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcoord : ∀ l, HasWeakGradOn (fun z => f z (e l))
      (fun z => (ContinuousLinearMap.apply ℝ ℂ (e l)).comp (Df z)) U := fun l =>
    HasWeakGradOn.clm_left hf hfi hDi (ContinuousLinearMap.apply ℝ ℂ (e l))
  have hci : ∀ l, LocallyIntegrableOn (fun z => f z (e l)) U := fun l =>
    locallyIntegrableOn_clm_continuousOn hU (M := fun _ => ContinuousLinearMap.apply ℝ ℂ (e l))
      continuousOn_const hfi
  have hcDi : ∀ l, LocallyIntegrableOn
      (fun z => (ContinuousLinearMap.apply ℝ ℂ (e l)).comp (Df z)) U := fun l => by
    have h := locallyIntegrableOn_clm_continuousOn hU
      (M := fun _ => ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℂ) ℂ
        (ContinuousLinearMap.apply ℝ ℂ (e l))) continuousOn_const hDi
    convert h using 1
    funext z; simp
  have hscal : ∀ b, HasWeakGradOn (fun z => f z (M z b)) (fun z => (gradComp f Df M z).flip b)
      U := by
    intro b
    have hs := HasWeakGradOn.sum Finset.univ (f := fun l z => M z b l • f z (e l))
      (g := fun l z => M z b l • (ContinuousLinearMap.apply ℝ ℂ (e l)).comp (Df z) +
        (fderiv ℝ (fun y => M y b l) z).smulRight (f z (e l)))
      (fun l _ => (hcoord l).smul_contDiffOn hU (hci l) (hcDi l) (hMc b l))
      (fun l _ => (hci l).continuousOn_smul hU.isLocallyClosed (hMc b l).continuousOn)
      (fun l _ => ((hcDi l).continuousOn_smul hU.isLocallyClosed (hMc b l).continuousOn).add
        (locallyIntegrableOn_clm_continuousOn hU
          (M := fun z => ContinuousLinearMap.smulRightL ℝ E3 ℂ (fderiv ℝ (fun y => M y b l) z))
          ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).continuous.comp_continuousOn
            ((hMc b l).continuousOn_fderiv_of_isOpen hU le_rfl)) (hci l)))
    have hfun : (fun z => ∑ l, M z b l • f z (e l)) = fun z => f z (M z b) := by
      funext z
      conv_rhs => rw [← sum_smul_e (M z b)]
      simp [map_sum, map_smul]
    rw [hfun] at hs
    refine hs.congr fun z hz => ContinuousLinearMap.ext fun u => ?_
    have hMd : DifferentiableAt ℝ M z :=
      (hM.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
    have hd : ∀ l, fderiv ℝ (fun y => M y b l) z u = fderiv ℝ M z u b l := fun l => by
      have h := (((EuclideanSpace.proj l : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ E3 b)).hasFDerivAt.comp z hMd.hasFDerivAt)
      have e : (fun y => M y b l) = (⇑((EuclideanSpace.proj l : E3 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.apply ℝ E3 b))) ∘ M := by funext y; rfl
      rw [e, h.fderiv]
      rfl
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply, hd, ContinuousLinearMap.flip_apply, gradComp_apply,
      Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [← sum_smul_e (M z b)]
      simp [map_sum, map_smul]
    · conv_rhs => rw [← sum_smul_e (fderiv ℝ M z u b)]
      simp [map_sum, map_smul]
  have hω := locallyIntegrableOn_comp_clm hU hfi hM.continuousOn
  have hG := locallyIntegrableOn_gradComp hU hfi hDi hM
  intro ψ hψ hψc hψs u
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have I1 : Integrable fun x => fderiv ℝ ψ x u • (f x).comp (M x) :=
    integrable_smul_of_tsupport hdψ (hψc.fderiv_apply (𝕜 := ℝ) u)
      ((tsupport_fderiv_apply_subset ℝ u).trans hψs) hω
  have I2 : Integrable fun x => ψ x • gradComp f Df M x u :=
    integrable_smul_of_tsupport hψ1.continuous hψc hψs fun x hx => by
      obtain ⟨t, ht, hi⟩ := hG x hx
      exact ⟨t, ht, (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℂ) u).integrable_comp hi⟩
  refine ContinuousLinearMap.ext fun b => ?_
  rw [ContinuousLinearMap.integral_apply I1, neg_apply, ContinuousLinearMap.integral_apply I2]
  simpa using hscal b ψ hψ hψc hψs u

/-- **Local integrability under a change of variables.** -/
theorem locallyIntegrableOn_comp_inv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ Φ : E3 → E3} (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U) (hΦΨ : ∀ w ∈ U, Φ (Ψ w) = w)
    (hΦc : ContinuousOn Φ (Ψ '' U)) (hUo : IsOpen (Ψ '' U)) {f : E3 → V}
    (hf : LocallyIntegrableOn f U) : LocallyIntegrableOn (fun z => f (Φ z)) (Ψ '' U) := by
  rw [locallyIntegrableOn_iff hUo.isLocallyClosed]
  intro K hKU hK
  have hK' : ∀ z ∈ K, Ψ (Φ z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hKU hz
    rw [hΦΨ w hw]
  have hS : IsCompact (Φ '' K) := hK.image_of_continuousOn (hΦc.mono hKU)
  have hSU : Φ '' K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hKU hz
    rw [hΦΨ w hw]; exact hw
  have hKS : Ψ '' (Φ '' K) = K := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hK' y hy]; exact hy
    · intro hz
      exact ⟨Φ z, ⟨z, hz, rfl⟩, hK' z hz⟩
  have hder : ∀ x ∈ Φ '' K, HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) (Φ '' K) x := fun x hx =>
    ((hΨ.differentiableOn one_ne_zero x (hSU hx)).differentiableAt
      (hU.mem_nhds (hSU hx))).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn Ψ (Φ '' K) := fun x hx y hy hxy => by
    rw [← hΦΨ x (hSU hx), hxy, hΦΨ y (hSU hy)]
  rw [← hKS,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS.measurableSet hder hinj]
  have hdet : ContinuousOn (fun x => |(fderiv ℝ Ψ x).det|) (Φ '' K) :=
    (continuous_abs.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΨ.continuousOn_fderiv_of_isOpen hU le_rfl))).mono hSU
  refine ((hf.integrableOn_compact_subset hSU hS).continuousOn_smul hdet hS).congr_fun
    (fun x hx => ?_) hS.measurableSet
  simp only [hΦΨ x (hSU hx)]

end Weak

/-! ## The Euclidean field of a chart field -/

section Transfer

/-- `Ψ` is a `C²` map with a `C²` inverse `Φ` from the open set `H ⊇ range Ψ`. -/
structure IsInvPair (Ψ Φ : E3 → E3) (H : Set E3) : Prop where
  smooth : ContDiff ℝ 2 Ψ
  isOpen : IsOpen H
  smooth_inv : ContDiffOn ℝ 2 Φ H
  mapsTo : ∀ w, Ψ w ∈ H
  left : ∀ w, Φ (Ψ w) = w
  right : ∀ z ∈ H, Ψ (Φ z) = z

variable {Ψ Φ : E3 → E3} {H U : Set E3}

namespace IsInvPair

theorem image_eq (h : IsInvPair Ψ Φ H) (U : Set E3) : Ψ '' U = H ∩ Φ ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨h.mapsTo w, by simp [h.left w, hw]⟩
  · rintro ⟨hz, hzU⟩
    exact ⟨Φ z, hzU, h.right z hz⟩

theorem isOpen_image (h : IsInvPair Ψ Φ H) (hU : IsOpen U) : IsOpen (Ψ '' U) := by
  rw [h.image_eq]
  exact h.smooth_inv.continuousOn.isOpen_inter_preimage h.isOpen hU

theorem image_subset (h : IsInvPair Ψ Φ H) (U : Set E3) : Ψ '' U ⊆ H := by
  rintro _ ⟨w, -, rfl⟩
  exact h.mapsTo w

theorem fderiv_inv_comp (h : IsInvPair Ψ Φ H) (p a : E3) :
    fderiv ℝ Φ (Ψ p) (fderiv ℝ Ψ p a) = a := by
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (Ψ p)) (Ψ p) :=
    ((h.smooth_inv.contDiffAt (h.isOpen.mem_nhds (h.mapsTo p))).differentiableAt
      (by norm_num)).hasFDerivAt
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
    ((h.smooth.differentiable (by norm_num)) p).hasFDerivAt
  have hc := hΦd.comp p hΨd
  have heq : Φ ∘ Ψ = id := funext h.left
  rw [heq] at hc
  have := congrArg (fun L : E3 →L[ℝ] E3 => L a) (hc.unique (hasFDerivAt_id p))
  simpa using this

theorem fderiv_comp_inv (h : IsInvPair Ψ Φ H) {z : E3} (hz : z ∈ H) (u : E3) :
    fderiv ℝ Ψ (Φ z) (fderiv ℝ Φ z u) = u := by
  have := congrArg (fun L : E3 →L[ℝ] E3 => L u)
    (fderiv_comp_fderiv_inv h.smooth h.isOpen h.smooth_inv h.right hz)
  simpa using this

theorem surjective (h : IsInvPair Ψ Φ H) (p : E3) : Function.Surjective (fderiv ℝ Ψ p) :=
  fun u => ⟨fderiv ℝ Φ (Ψ p) u, by
    have := h.fderiv_comp_inv (h.mapsTo p) u
    rwa [h.left p] at this⟩

end IsInvPair

/-- **The Euclidean field of a chart covector field** `ω` (with weak gradient `Gw`):
the covector `ω(Φ z) ∘ DΦ z` and its weak gradient. -/
def eField (Φ : E3 → E3) (ω : E3 → E3 →L[ℝ] ℂ) (Gw : E3 → E3 →L[ℝ] E3 →L[ℝ] ℂ) (z : E3) :
    UCOnTau3D.EField :=
  ((ω (Φ z)).comp (fderiv ℝ Φ z),
    gradComp (fun y => ω (Φ y)) (fun y => (Gw (Φ y)).comp (fderiv ℝ Φ y)) (fderiv ℝ Φ) z)

variable {ω : E3 → E3 →L[ℝ] ℂ} {Gw : E3 → E3 →L[ℝ] E3 →L[ℝ] ℂ}

/-- **The Euclidean field is admissible** on the image of the chart domain. -/
theorem admE_eField (h : IsInvPair Ψ Φ H) (hU : IsOpen U) (hwg : HasWeakGradOn ω Gw U)
    (hωi : LocallyIntegrableOn ω U) (hGi : LocallyIntegrableOn Gw U) :
    UCOnTau3D.AdmE (Ψ '' U) (eField Φ ω Gw) := by
  have hUo := h.isOpen_image hU
  have hsub := h.image_subset U
  have hΦc : ContinuousOn Φ (Ψ '' U) := h.smooth_inv.continuousOn.mono hsub
  have hΨU : ContDiffOn ℝ 2 Ψ U := h.smooth.contDiffOn
  have hDΦ : ContDiffOn ℝ 1 (fderiv ℝ Φ) (Ψ '' U) :=
    (h.smooth_inv.fderiv_of_isOpen h.isOpen (by norm_num)).mono hsub
  have hω1 : LocallyIntegrableOn (fun z => ω (Φ z)) (Ψ '' U) :=
    locallyIntegrableOn_comp_inv hU (hΨU.of_le (by norm_num)) (fun w _ => h.left w) hΦc hUo hωi
  have hG1 : LocallyIntegrableOn (fun z => (Gw (Φ z)).comp (fderiv ℝ Φ z)) (Ψ '' U) :=
    locallyIntegrableOn_comp_clm (f := fun z => Gw (Φ z) ) hUo
      (locallyIntegrableOn_comp_inv hU (hΨU.of_le (by norm_num)) (fun w _ => h.left w) hΦc
        hUo hGi) hDΦ.continuousOn
  have hcomp : HasWeakGradOn (fun z => ω (Φ z)) (fun z => (Gw (Φ z)).comp (fderiv ℝ Φ z))
      (Ψ '' U) := by
    have h0 := WeakGradDiffeo3D.HasWeakGradOn.comp_diffeo hU hΨU (fun x _ y _ hxy => by
        rw [← h.left x, hxy, h.left y]) (fun w _ => h.left w) hΦc
      (A := fun w => fderiv ℝ Φ (Ψ w))
      (fun w _ u => by
        have := h.fderiv_comp_inv (h.mapsTo w) u
        rwa [h.left w] at this) hwg hωi hGi
    refine h0.congr fun z hz => ?_
    rw [h.right z (hsub hz)]
  refine ⟨?_, ?_, ?_⟩
  · exact locallyIntegrableOn_comp_clm hUo hω1 hDΦ.continuousOn
  · exact locallyIntegrableOn_gradComp hUo hω1 hG1 hDΦ
  · exact HasWeakGradOn.comp_clm hUo hcomp hω1 hG1 hDΦ

/-- **The pointwise identity.** In the directions `DΨ a`, `DΨ b`, twice the Euclidean `d^s` of the
Euclidean field is the chart's `Gw(a, b) + Gw(b, a) - 2 ω(Γ_{Ψ^*G}(a, b))`. -/
theorem edsE_eField (h : IsInvPair Ψ Φ H) {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hG : Differentiable ℝ G) (hsym : ∀ z a b, G z a b = G z b a)
    (hpos : ∀ z a, a ≠ 0 → 0 < G z a a) (p a b : E3) :
    UCOnTau3D.edsE (chrMap G) (eField Φ ω Gw) (Ψ p) (fderiv ℝ Ψ p a) (fderiv ℝ Ψ p b) =
      Gw p a b + Gw p b a - 2 * ω p (chrMap (pullBy Ψ G) p a b) := by
  set P := fderiv ℝ Ψ p
  set Q := fderiv ℝ Φ (Ψ p)
  set Hs := fderiv ℝ (fderiv ℝ Ψ) p
  have hQP : ∀ x, Q (P x) = x := h.fderiv_inv_comp p
  have hΦz : Φ (Ψ p) = p := h.left p
  have hHs : ∀ x y, Hs x y = Hs y x := fun x y =>
    ((h.smooth.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)) x y
  have h2 : ∀ x y, fderiv ℝ (fderiv ℝ Φ) (Ψ p) (P x) (P y) = -Q (Hs x y) := fun x y => by
    have k := fderiv_fderiv_inv h.smooth h.isOpen h.smooth_inv h.right (h.mapsTo p) (P x) (P y)
    rw [hΦz, hQP, hQP] at k
    rw [← hQP (fderiv ℝ (fderiv ℝ Φ) (Ψ p) (P x) (P y)), k, map_neg]
  have hΓ : Q (chrMap G (Ψ p) (P a) (P b)) = chrMap (pullBy Ψ G) p a b - Q (Hs a b) := by
    have k := chrMap_pullBy h.smooth hG hsym hpos (h.surjective p) a b
    rw [← hQP (chrMap (pullBy Ψ G) p a b), k, map_add]
    abel
  simp only [UCOnTau3D.edsE, eField, gradComp_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, hΦz, h2, map_neg, hHs b a]
  rw [show fderiv ℝ Φ (Ψ p) = Q from rfl, hQP, hQP, hΓ, map_sub]
  ring

end Transfer

/-! ## The cap side: the frame identity -/

section Frame

variable {ch : ScatTensorDefs3D.ScatChart} {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {U : Set E3}
  {F : ℝ} {v : E3 → ScatTensorDefs3D.Vec3C} {Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ}

/-- **The frame identity** (the algebra of `weakKillingAt`, without assuming `wdsym = 0`):
`Gw(Vᵢ, Vⱼ) + Gw(Vⱼ, Vᵢ) - 2 ω(christX i j) = 2 (wdsym)ᵢⱼ`, for `ω = covOf θ (e^{F/x} v)` and its
weak gradient `Gw = weakGradCov`. -/
theorem weakGradCov_frame (hU : IsOpen U) (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    (hθ : IsCoframe ch θ U) {z : E3} (hz : z ∈ U) (i j : Fin 3) :
    weakGradCov ch θ F v Dv z (ch.frame z i) (ch.frame z j) +
        weakGradCov ch θ F v Dv z (ch.frame z j) (ch.frame z i) -
      2 * covOf θ (cf ch F v) z (christX ch z i j) = 2 * wdsym ch F v Dv z i j := by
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
  have hX : ω z (christX ch z i j) = ∑ k, (ch.Γs z k i j : ℂ) * (ex ch F z • v z k) -
      (1 / 2 : ℂ) * (ω z (dV ch z i j) + ω z (dV ch z j i)) := by
    simp only [christX, map_sub, map_sum, map_smul, hθ.covOf_frame (cf ch F v) hz, map_add,
      Complex.real_smul, ω, conj_apply]
    push_cast; ring
  rw [hX, wdsym]
  linear_combination hGf i j + hGf j i

end Frame

/-! ## The cap's inverse map -/

section CapInv

open PolarCapScatChart3D (Ψ Φ x₀ s₀ ρc uhat lift)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-- The half-space `⟪z + d x₀, O e₀⟫ > 0` on which `Φ` inverts the cap map `Ψ`. -/
def capH (O : E3 ≃ₗᵢ[ℝ] E3) (r d : ℝ) : Set E3 := {z | 0 < (O.symm (z + d • x₀ O r)) 0}

lemma contDiff_capP {n : WithTop ℕ∞} : ContDiff ℝ n fun z : E3 => O.symm (z + d • x₀ O r) :=
  (O.symm.toContinuousLinearEquiv : E3 →L[ℝ] E3).contDiff.comp (contDiff_id.add contDiff_const)

lemma isOpen_capH : IsOpen (capH O r d) :=
  isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (contDiff_capP (n := 0)).continuous)

lemma Ψ_mem_capH (hs : 0 < s₀ r d η) (w : E3) : Ψ O r d η w ∈ capH O r d := by
  have hp : O.symm (Ψ O r d η w + d • x₀ O r) = ρc r d η w • uhat w := by
    rw [PolarCapScatChart3D.Ψ_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  change 0 < O.symm (Ψ O r d η w + d • x₀ O r) 0
  rw [hp]
  simp only [PiLp.smul_apply, smul_eq_mul, PolarCapScatChart3D.uhat_apply,
    PolarCapScatChart3D.lift_apply_zero, mul_one]
  exact mul_pos (PolarCapScatChart3D.ρc_pos hs w)
    (inv_pos.2 (PolarCapScatChart3D.sqrt_one_add_pos w))

lemma Ψ_Φ (hs : 0 < s₀ r d η) {z : E3} (hz : z ∈ capH O r d) :
    Ψ O r d η (Φ O r d η z) = z := by
  set p := O.symm (z + d • x₀ O r) with hp
  have hp0 : 0 < p 0 := hz
  have hpn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]
  have hnpos : 0 < ‖p‖ := norm_pos_iff.2 fun h => by simp [h] at hp0
  have hΦ0 : Φ O r d η z 0 = Real.log (‖p‖ / s₀ r d η) := rfl
  have hΦ1 : Φ O r d η z 1 = p 1 / p 0 := rfl
  have hΦ2 : Φ O r d η z 2 = p 2 / p 0 := rfl
  have hρ : ρc r d η (Φ O r d η z) = ‖p‖ := by
    rw [ρc, hΦ0, Real.exp_log (div_pos hnpos hs)]; field_simp
  have hsq : √(1 + Φ O r d η z 1 ^ 2 + Φ O r d η z 2 ^ 2) = ‖p‖ / p 0 := by
    have : 1 + (p 1 / p 0) ^ 2 + (p 2 / p 0) ^ 2 = (‖p‖ / p 0) ^ 2 := by
      field_simp
      rw [hpn]
    rw [hΦ1, hΦ2, this, Real.sqrt_sq (div_pos hnpos hp0).le]
  have hvec : ρc r d η (Φ O r d η z) • uhat (Φ O r d η z) = p := by
    have c : ∀ i : Fin 3, (ρc r d η (Φ O r d η z) • uhat (Φ O r d η z)) i =
        ‖p‖ * ((‖p‖ / p 0)⁻¹ * lift (Φ O r d η z) i) := fun i => by
      simp only [PiLp.smul_apply, smul_eq_mul, PolarCapScatChart3D.uhat_apply, hρ, hsq]
    have c0 : (ρc r d η (Φ O r d η z) • uhat (Φ O r d η z)) 0 = p 0 := by
      rw [c, PolarCapScatChart3D.lift_apply_zero]; field_simp
    have c1 : (ρc r d η (Φ O r d η z) • uhat (Φ O r d η z)) 1 = p 1 := by
      rw [c, PolarCapScatChart3D.lift_apply_one, hΦ1]; field_simp
    have c2 : (ρc r d η (Φ O r d η z) • uhat (Φ O r d η z)) 2 = p 2 := by
      rw [c, PolarCapScatChart3D.lift_apply_two, hΦ2]; field_simp
    ext i
    fin_cases i
    exacts [c0, c1, c2]
  have key := PolarCapScatChart3D.Ψ_add (O := O) (r := r) (d := d) (η := η) (Φ O r d η z)
  rw [← map_smul, hvec, hp, LinearIsometryEquiv.apply_symm_apply] at key
  exact add_right_cancel key

lemma contDiffOn_Φ {n : WithTop ℕ∞} (hs : 0 < s₀ r d η) :
    ContDiffOn ℝ n (Φ O r d η) (capH O r d) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ n fun z : E3 => O.symm (z + d • x₀ O r) k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_capP
  have h0 : ∀ z ∈ capH O r d, O.symm (z + d • x₀ O r) 0 ≠ 0 := fun z hz =>
    ne_of_gt (show 0 < O.symm (z + d • x₀ O r) 0 from hz)
  refine contDiffOn_piLp' 2 fun i => ?_
  fin_cases i
  · change ContDiffOn ℝ n (fun z => Real.log (‖O.symm (z + d • x₀ O r)‖ / s₀ r d η)) _
    have hn : ∀ z ∈ capH O r d, O.symm (z + d • x₀ O r) ≠ 0 := fun z hz h => by
      have := h0 z hz; rw [h] at this; exact this rfl
    refine ((contDiff_capP.contDiffOn.norm ℝ hn).div_const _).log fun z hz => ?_
    exact (div_pos (norm_pos_iff.2 (hn z hz)) hs).ne'
  · change ContDiffOn ℝ n
      (fun z => O.symm (z + d • x₀ O r) 1 / O.symm (z + d • x₀ O r) 0) _
    exact (hc 1).contDiffOn.div (hc 0).contDiffOn h0
  · change ContDiffOn ℝ n
      (fun z => O.symm (z + d • x₀ O r) 2 / O.symm (z + d • x₀ O r) 0) _
    exact (hc 2).contDiffOn.div (hc 0).contDiffOn h0

/-- **The cap map is an inverse pair** with `Φ` on the half-space `capH`. -/
theorem isInvPair_cap (hs : 0 < s₀ r d η) : IsInvPair (Ψ O r d η) (Φ O r d η) (capH O r d) where
  smooth := PolarCapScatChart3D.contDiff_Ψ
  isOpen := isOpen_capH
  smooth_inv := contDiffOn_Φ hs
  mapsTo := Ψ_mem_capH hs
  left := PolarCapScatChart3D.Φ_Ψ hs
  right _ hz := Ψ_Φ hs hz

end CapInv

/-! ## The cap chart: Christoffel map in the frame, the Euclidean cap field -/

section Cap

open PolarCapScatChart3D (Ψ Φ s₀ frame pullMetric polarCapChart)
open PolarChartFrameFacts3D (polarCoframe)
open UCOnTau3D (WField AdmOn wds AdmE EField edsE)

lemma chrMap_symm {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hg : Differentiable ℝ g)
    (hsym : ∀ z a b, g z a b = g z b a) (w a b : E3) : chrMap g w a b = chrMap g w b a := by
  rw [chrMap_apply, chrMap_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [PolarCapScatChart3D.chr_symm hg hsym w k j i]
  congr 1; ring

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ} {G : PolarCapScatChart3D.Form3D}
  {hs : 0 < s₀ r d η} {hG : ThinCapDefs3D.SmoothMetric G}

/-- In the cap frame, `christX` is the Christoffel map of `Ψ^* G`. -/
theorem christX_polarCap (p : E3) (i j : Fin 3) :
    christX (polarCapChart O r d η η₂ G hs hG) p i j =
      chrMap (pullMetric O r d η G) p (frame r d η p i) (frame r d η p j) := by
  set g := pullMetric O r d η G
  have hg : Differentiable ℝ g :=
    (PolarCapScatChart3D.contDiff_pullMetric (n := 1)
      (hG.smooth.of_le (by norm_num))).differentiable one_ne_zero
  have hsym : ∀ z a b, g z a b = g z b a := fun z a b => by
    simp only [g, PolarCapScatChart3D.pullMetric_apply]; exact hG.symm _ _ _
  have hcov : ∀ i j, ∑ k, PolarCapScatChart3D.Γp r d η g p k i j • frame r d η p k =
      dV (polarCapChart O r d η η₂ G hs hG) p i j +
        chrMap g p (frame r d η p i) (frame r d η p j) := by
    intro i j
    rw [← PolarCapScatChart3D.cov_frame hs p i j, PolarCapScatChart3D.cov, chrMap_apply]
    congr 1
    simp only [Finset.sum_smul]
  have hΓs : ∀ k, (polarCapChart O r d η η₂ G hs hG).Γs p k i j =
      (PolarCapScatChart3D.Γp r d η g p k i j + PolarCapScatChart3D.Γp r d η g p k j i) / 2 :=
    fun k => rfl
  have hsplit : ∑ k, (polarCapChart O r d η η₂ G hs hG).Γs p k i j •
      (polarCapChart O r d η η₂ G hs hG).frame p k =
      (1 / 2 : ℝ) • (∑ k, PolarCapScatChart3D.Γp r d η g p k i j • frame r d η p k +
        ∑ k, PolarCapScatChart3D.Γp r d η g p k j i • frame r d η p k) := by
    simp only [hΓs, ← Finset.sum_add_distrib, Finset.smul_sum, ← add_smul, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ring
  rw [christX, hsplit, hcov, hcov, chrMap_symm hg hsym p (frame r d η p j)]
  module

/-- **The Euclidean cap field** of a cap weak field `w` (frame components and their weak
gradients): the covector `ω = covOf θ (e^{F/x} v)` and its weak gradient, carried to Euclidean
coordinates by `Φ`. -/
def capField (O : E3 ≃ₗᵢ[ℝ] E3) (r d η η₂ : ℝ) (G : PolarCapScatChart3D.Form3D)
    (hs : 0 < s₀ r d η) (hG : ThinCapDefs3D.SmoothMetric G) (F : ℝ) (w : E3 → WField) :
    E3 → EField :=
  eField (Φ O r d η)
    (covOf (polarCoframe r d η) (cf (polarCapChart O r d η η₂ G hs hG) F fun y => (w y).1))
    (weakGradCov (polarCapChart O r d η η₂ G hs hG) (polarCoframe r d η) F (fun y => (w y).1)
      fun j y => (w y).2 j)

lemma smoothMetric_pos (hG : ThinCapDefs3D.SmoothMetric G) (z a : E3) (ha : a ≠ 0) :
    0 < G z a a := by
  obtain ⟨C, hC, hCG⟩ := hG.coercive z
  refine lt_of_lt_of_le ?_ (hCG a)
  have := norm_pos_iff.2 ha
  positivity

/-- `Γ = chrMap G` is `C¹` for a smooth metric (so `UCOnTau3D.euclid_uc` applies to it). -/
theorem contDiff_chrMap (hG : ThinCapDefs3D.SmoothMetric G) : ContDiff ℝ 1 (chrMap G) := by
  unfold chrMap
  refine ContDiff.sum fun k _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact (ContinuousLinearMap.toSpanSingleton ℝ _).contDiff.comp
    (PolarCapScatChart3D.contDiff_chr (n := 1) (hG.smooth.of_le (by norm_num))
      (fun z a ha => smoothMetric_pos hG z a ha) k i j)

/-- **The Euclidean cap field is admissible** on the image of an open `U ⊆ region` where the cap
field is admissible. -/
theorem admE_capField {U : Set E3} (hU : IsOpen U)
    (hUr : U ⊆ (polarCapChart O r d η η₂ G hs hG).region) {w : E3 → WField} (hw : AdmOn U w)
    (F : ℝ) : AdmE (Ψ O r d η '' U) (capField O r d η η₂ G hs hG F w) := by
  have hθc : ∀ i, ContDiffOn ℝ 2 (fun z => polarCoframe r d η z i) U := fun i =>
    (PolarChartFrameFacts3D.contDiffOn_polarCoframe (O := O) (η₂ := η₂) (G := G) (hs := hs)
      (hG := hG) i).mono hUr
  have hv : ∀ j, LocallyIntegrableOn (fun z => (w z).1 j) U := fun j => (hw j).1
  have hD : ∀ j, LocallyIntegrableOn (fun z => (w z).2 j) U := fun j => (hw j).2.1
  have hvD : ∀ j, HasWeakGradOn (fun z => (w z).1 j) (fun z => (w z).2 j) U := fun j =>
    (hw j).2.2
  exact admE_eField (isInvPair_cap hs) hU
    (hasWeakGradOn_covOf (F := F) (v := fun y => (w y).1) (Dv := fun j y => (w y).2 j) hU hUr
      hθc hv hD hvD)
    (locallyIntegrableOn_covOf (F := F) hU hUr hθc hv)
    (locallyIntegrableOn_weakGradCov (F := F) hU hUr hθc hv hD)

/-- **The pointwise identity on the cap**: in the pushed frame directions `DΨ Vᵢ`, twice the
Euclidean `d^s` of the Euclidean cap field is twice the cap's weak `d^s` (before the factor
`e^{-F/x}`). -/
theorem edsE_capField_frame (F : ℝ) (w : E3 → WField) {p : E3}
    (hp : p ∈ (polarCapChart O r d η η₂ G hs hG).region) (i j : Fin 3) :
    edsE (chrMap G) (capField O r d η η₂ G hs hG F w) (Ψ O r d η p)
        (fderiv ℝ (Ψ O r d η) p (frame r d η p i)) (fderiv ℝ (Ψ O r d η) p (frame r d η p j)) =
      2 * wdsym (polarCapChart O r d η η₂ G hs hG) F (fun y => (w y).1)
        (fun j y => (w y).2 j) p i j := by
  have hθc : ∀ i, ContDiffOn ℝ 2 (fun z => polarCoframe r d η z i)
      (polarCapChart O r d η η₂ G hs hG).region := fun i =>
    PolarChartFrameFacts3D.contDiffOn_polarCoframe i
  rw [capField, edsE_eField (isInvPair_cap hs) (hG.smooth.differentiable (by norm_num)) hG.symm
    (smoothMetric_pos hG), ← pullMetric_eq_pullBy, ← christX_polarCap (η₂ := η₂) (hs := hs)
    (hG := hG)]
  exact weakGradCov_frame (polarCapChart O r d η η₂ G hs hG).isOpen_region hθc
    PolarChartFrameFacts3D.isCoframe_polarCapChart hp i j

/-- The cap's weak `d^s` is the Euclidean one in the pushed frame:
`wds = e^{-F/x} · toSym6 (edsE (DΨ Vᵢ, DΨ Vⱼ) / 2)`. -/
theorem wds_eq_edsE (F : ℝ) (w : E3 → WField) {p : E3}
    (hp : p ∈ (polarCapChart O r d η η₂ G hs hG).region) :
    wds (polarCapChart O r d η η₂ G hs hG) F w p =
      (Real.exp (-F / (polarCapChart O r d η η₂ G hs hG).x p) : ℂ) •
        ScatTensorDefs3D.toSym6 fun i j =>
          edsE (chrMap G) (capField O r d η η₂ G hs hG F w) (Ψ O r d η p)
            (fderiv ℝ (Ψ O r d η) p (frame r d η p i))
            (fderiv ℝ (Ψ O r d η) p (frame r d η p j)) / 2 := by
  simp only [wds, wdsF, edsE_capField_frame F w hp]
  congr 2
  funext i j
  ring

/-- Where the cap's weak `d^s` vanishes, the Euclidean one vanishes in every direction. -/
theorem edsE_capField_eq_zero (F : ℝ) (w : E3 → WField) {p : E3}
    (hp : p ∈ (polarCapChart O r d η η₂ G hs hG).region)
    (h0 : wds (polarCapChart O r d η η₂ G hs hG) F w p = 0) :
    edsE (chrMap G) (capField O r d η η₂ G hs hG F w) (Ψ O r d η p) = 0 := by
  set ch := polarCapChart O r d η η₂ G hs hG
  set E := capField O r d η η₂ G hs hG F w
  have hz := wdsym_eq_zero_of_wdsF (ch := ch) h0
  have hinv := isInvPair_cap (O := O) (η := η) hs
  set P := fderiv ℝ (Ψ O r d η) p
  set Q := fderiv ℝ (Φ O r d η) (Ψ O r d η p)
  have hPQ : ∀ u, P (Q u) = u := fun u => by
    have := hinv.fderiv_comp_inv (hinv.mapsTo p) u
    rwa [hinv.left p] at this
  set Kb : E3 →L[ℝ] E3 →L[ℝ] ℂ := (E (Ψ O r d η p)).2 + (E (Ψ O r d η p)).2.flip -
    (2 : ℝ) • ((ContinuousLinearMap.compL ℝ E3 E3 ℂ (E (Ψ O r d η p)).1).comp
      (chrMap G (Ψ O r d η p)))
  have hK : ∀ a b, Kb a b = edsE (chrMap G) E (Ψ O r d η p) a b := fun a b => by
    simp only [Kb, edsE, sub_apply, add_apply, ContinuousLinearMap.flip_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, Complex.real_smul]
    push_cast; ring
  set B : E3 →L[ℝ] E3 →L[ℝ] ℂ := ((ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip P).comp (Kb.comp P)
  have hB : ∀ a b, B a b = Kb (P a) (P b) := fun a b => rfl
  funext u v
  have h := PolarChartFrameFacts3D.isCoframe_polarCapChart.bilin_expand hp B (Q u) (Q v)
  rw [hB, hPQ, hPQ, hK] at h
  rw [h]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [hB, hK]
  change _ • edsE (chrMap G) E (Ψ O r d η p) (P (frame r d η p i)) (P (frame r d η p j)) = _
  rw [edsE_capField_frame F w hp, hz i j, mul_zero, smul_zero]

/-- **Carry `d^s = 0` from the cap to Euclidean coordinates, almost everywhere.** If the cap's
weak `d^s` vanishes a.e. on an open `U ⊆ region`, the Euclidean `d^s` of the Euclidean cap field
vanishes a.e. on `Ψ '' U`. -/
theorem edsE_capField_ae {U : Set E3} (hUr : U ⊆ (polarCapChart O r d η η₂ G hs hG).region)
    (F : ℝ) (w : E3 → WField)
    (h : ∀ᵐ p, p ∈ U → wds (polarCapChart O r d η η₂ G hs hG) F w p = 0) :
    ∀ᵐ z, z ∈ Ψ O r d η '' U → edsE (chrMap G) (capField O r d η η₂ G hs hG F w) z = 0 := by
  rw [ae_iff] at h ⊢
  have hN := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((PolarCapScatChart3D.contDiff_Ψ (O := O) (r := r) (d := d) (η := η) (n := 1)).differentiable
      one_ne_zero).differentiableOn h
  refine measure_mono_null (fun z hz => ?_) hN
  simp only [Set.mem_ofPred_eq, not_imp] at hz
  obtain ⟨⟨p, hpU, rfl⟩, hne⟩ := hz
  refine ⟨p, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, not_imp]
  refine ⟨hpU, fun h0 => hne ?_⟩
  exact edsE_capField_eq_zero F w (hUr hpU) h0

/-- **Carry `v = 0` back to the cap, almost everywhere.** If the Euclidean cap field's covector
vanishes a.e. on `Ψ '' U`, the cap field's components vanish a.e. on `U`. -/
theorem cap_ae_zero_of_capField {U : Set E3}
    (hUr : U ⊆ (polarCapChart O r d η η₂ G hs hG).region) (F : ℝ) (w : E3 → WField)
    (h : ∀ᵐ z, z ∈ Ψ O r d η '' U → (capField O r d η η₂ G hs hG F w z).1 = 0) :
    ∀ᵐ p, p ∈ U → (w p).1 = 0 := by
  have hinv := isInvPair_cap (O := O) (η := η) hs
  rw [ae_iff] at h ⊢
  have hsub : {z | ¬(z ∈ Ψ O r d η '' U → (capField O r d η η₂ G hs hG F w z).1 = 0)} ⊆
      capH O r d := fun z hz => by
    simp only [Set.mem_ofPred_eq, not_imp] at hz
    exact hinv.image_subset U hz.1
  have hN := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (((contDiffOn_Φ (n := 1) hs).differentiableOn one_ne_zero).mono hsub) h
  refine measure_mono_null (fun p hp => ?_) hN
  simp only [Set.mem_ofPred_eq, not_imp] at hp
  obtain ⟨hpU, hne⟩ := hp
  refine ⟨Ψ O r d η p, ?_, hinv.left p⟩
  simp only [Set.mem_ofPred_eq, not_imp]
  refine ⟨⟨p, hpU, rfl⟩, fun h0 => hne ?_⟩
  ext j
  have hQP := hinv.fderiv_inv_comp p (frame r d η p j)
  have e := congrArg (fun L : E3 →L[ℝ] ℂ => L (fderiv ℝ (Ψ O r d η) p (frame r d η p j))) h0
  simp only [capField, eField, ContinuousLinearMap.coe_comp, Function.comp_apply, hinv.left p,
    hQP, zero_apply] at e
  have e2 := PolarChartFrameFacts3D.isCoframe_polarCapChart.covOf_frame
    (cf (polarCapChart O r d η η₂ G hs hG) F fun y => (w y).1) (hUr hpU) j
  rw [show frame r d η p j = (polarCapChart O r d η η₂ G hs hG).frame p j from rfl, e2] at e
  change (((Real.exp (F / (polarCapChart O r d η η₂ G hs hG).x p) : ℝ) : ℂ) • (w p).1) j = 0
    at e
  have hne' : ((Real.exp (F / (polarCapChart O r d η η₂ G hs hG).x p) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hne', false_or] at e
  simpa using e

end Cap

end MathlibExt.Analysis.Scattering.CapToEuclid3D
