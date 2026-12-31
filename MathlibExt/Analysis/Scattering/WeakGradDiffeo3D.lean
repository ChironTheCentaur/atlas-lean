/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# The weak chain rule under a `C²` change of variables (tensor rigidity, UCOnTau cap step)

A polar cap chart works in its own box coordinates `w`, and the cap's local step returns a weak
field there. The unique continuation on the annulus `Ω_τ` runs in Euclidean coordinates `z`. To
carry a cap's output across, a weak gradient must be moved through the chart map `Ψ`.

* `HasWeakGradOn.comp_diffeo`: if `f` has the weak gradient `Df` on an open `U`, `Ψ` is `C²` and
  injective on `U` with `DΨ(w) ∘ A(w) = id`, and `Φ` is a continuous left inverse of `Ψ` on
  `Ψ '' U`, then `f ∘ Φ` has the weak gradient `z ↦ Df(Φ z) ∘ A(Φ z)` on `Ψ '' U`.

The proof is the change of variables formula (`integral_image_eq_integral_abs_det_fderiv_smul`)
together with the **Piola identity**: the columns of the adjugate of `DΨ` are divergence free
(`div_cofV`), since second derivatives of `Ψ` are symmetric. With `c = adj(DΨ) u`, one has
`DΨ c = det(DΨ) u` (`fderiv_cofV`), so `|det DΨ| · DΨ⁻¹ u = ± c` with a locally constant sign, and
the test functions `± (ψ ∘ Ψ) cₖ` (`C¹`, compactly supported in `U`) turn the defining identity of
`Df` into the one for `f ∘ Φ`. No mollification is used.

No mathematical novelty is claimed; this is the classical chain rule for Sobolev functions under a
`C²` diffeomorphism (e.g. W. Ziemer, *Weakly Differentiable Functions*, Thm 2.2.2), with the
Piola identity of P. Ciarlet, *Mathematical Elasticity I*, Thm 1.7-1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeakGradDiffeo3D

open Set Filter Topology MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D

/-! ## The adjugate of a `3 × 3` matrix, entry by entry -/

/-- The standard basis vector `eᵢ` of `ℝ³`. -/
def eb (i : Fin 3) : E3 := EuclideanSpace.single i 1

lemma eb_apply (i j : Fin 3) : eb i j = if j = i then 1 else 0 := by
  simp [eb]

lemma sum_smul_eb (a : E3) : ∑ i, a i • eb i = a := by
  ext l; simp [eb, Pi.single_apply]

/-- A linear map, in coordinates: `(L v)ₐ = Σᵢ vᵢ (L eᵢ)ₐ`. -/
lemma clm_apply_coord (L : E3 →L[ℝ] E3) (v : E3) (a : Fin 3) :
    L v a = ∑ i, v i * L (eb i) a := by
  conv_lhs => rw [← sum_smul_eb v]
  simp [map_sum, map_smul]

/-- The adjugate entry `adj(M)ₖₐ`, written cyclically:
`M_{a+1,k+1} M_{a+2,k+2} - M_{a+1,k+2} M_{a+2,k+1}`. -/
def adjE (M : Fin 3 → Fin 3 → ℝ) (k a : Fin 3) : ℝ :=
  M (a + 1) (k + 1) * M (a + 2) (k + 2) - M (a + 1) (k + 2) * M (a + 2) (k + 1)

/-- `M · adj M = det M · I`. -/
theorem mul_adjE (M : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    ∑ i, M a i * adjE M i b = if a = b then (Matrix.of M).det else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [adjE, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

/-- The directional derivative of `adjE M k a` when `∂ M b i = H b · i`. -/
def dAdjE (M : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → Fin 3 → Fin 3 → ℝ) (l k a : Fin 3) : ℝ :=
  H (a + 1) l (k + 1) * M (a + 2) (k + 2) + M (a + 1) (k + 1) * H (a + 2) l (k + 2) -
    (H (a + 1) l (k + 2) * M (a + 2) (k + 1) + M (a + 1) (k + 2) * H (a + 2) l (k + 1))

/-- **Piola, algebraic form.** If `H b l i = H b i l` (symmetric second derivatives), the
divergence of each column of the adjugate vanishes. -/
theorem sum_dAdjE (M : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hH : ∀ b l i, H b l i = H b i l) (a : Fin 3) : ∑ k, dAdjE M H k k a = 0 := by
  have h10 := fun b => hH b 1 0
  have h20 := fun b => hH b 2 0
  have h21 := fun b => hH b 2 1
  fin_cases a <;> simp [dAdjE, Fin.sum_univ_three, h10, h20, h21] <;> ring

/-! ## The Jacobian matrix and the cofactor field -/

section Piola

variable (Ψ : E3 → E3)

/-- The Jacobian matrix `J a i = ∂ᵢ Ψᵃ`. -/
def Jm (w : E3) (a i : Fin 3) : ℝ := fderiv ℝ Ψ w (eb i) a

/-- The cofactor field `c = adj(DΨ) u`. -/
def cofV (u w : E3) : E3 := WithLp.toLp 2 fun k => ∑ a, u a * adjE (Jm Ψ w) k a

variable {Ψ}

/-- `det DΨ` is the determinant of the Jacobian matrix. -/
theorem det_fderiv_eq (w : E3) :
    (fderiv ℝ Ψ w).det = (Matrix.of (Jm Ψ w)).det := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- **`DΨ c = det(DΨ) u`.** -/
theorem fderiv_cofV (u w : E3) :
    fderiv ℝ Ψ w (cofV Ψ u w) = (fderiv ℝ Ψ w).det • u := by
  ext a
  rw [clm_apply_coord, det_fderiv_eq]
  simp only [cofV, PiLp.smul_apply, smul_eq_mul]
  have h : ∀ i, (∑ b, u b * adjE (Jm Ψ w) i b) * fderiv ℝ Ψ w (eb i) a =
      ∑ b, u b * (Jm Ψ w a i * adjE (Jm Ψ w) i b) := fun i => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_; simp only [Jm]; ring
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, mul_adjE]
  simp [mul_comm]

/-! ## Derivatives of the Jacobian entries, and the Piola identity -/

variable (Ψ) in
/-- Second derivative entries `H b l i = (D²Ψ(eₗ, eᵢ))_b`. -/
def Hm (w : E3) (b l i : Fin 3) : ℝ := fderiv ℝ (fderiv ℝ Ψ) w (eb l) (eb i) b

variable {w : E3}

theorem hasFDerivAt_Jm (hΨ : ContDiffAt ℝ 2 Ψ w) (b i : Fin 3) :
    HasFDerivAt (fun y => Jm Ψ y b i)
      ((((EuclideanSpace.proj b : E3 →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.apply ℝ E3 (eb i))).comp (fderiv ℝ (fderiv ℝ Ψ) w)) w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) w :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (((EuclideanSpace.proj b : E3 →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.apply ℝ E3 (eb i))).hasFDerivAt.comp w hd.hasFDerivAt

theorem Hm_symm (hΨ : ContDiffAt ℝ 2 Ψ w) (b l i : Fin 3) : Hm Ψ w b l i = Hm Ψ w b i l := by
  have h := hΨ.isSymmSndFDerivAt (by simp)
  simp only [Hm, h (eb l) (eb i)]

theorem contDiffAt_Jm (hΨ : ContDiffAt ℝ 2 Ψ w) (b i : Fin 3) :
    ContDiffAt ℝ 1 (fun y => Jm Ψ y b i) w :=
  (((EuclideanSpace.proj b : E3 →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.apply ℝ E3 (eb i))).contDiff.contDiffAt.comp w
    (hΨ.fderiv_right (m := 1) (by norm_num))

theorem hasFDerivAt_adjE (hΨ : ContDiffAt ℝ 2 Ψ w) (k a : Fin 3) :
    ∃ L : E3 →L[ℝ] ℝ, HasFDerivAt (fun y => adjE (Jm Ψ y) k a) L w ∧
      ∀ l, L (eb l) = dAdjE (Jm Ψ w) (Hm Ψ w) l k a := by
  have h := ((hasFDerivAt_Jm hΨ (a + 1) (k + 1)).mul (hasFDerivAt_Jm hΨ (a + 2) (k + 2))).sub
    ((hasFDerivAt_Jm hΨ (a + 1) (k + 2)).mul (hasFDerivAt_Jm hΨ (a + 2) (k + 1)))
  refine ⟨_, h, fun l => ?_⟩
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, dAdjE, Hm]
  simp only [EuclideanSpace.proj, PiLp.proj_apply]
  ring

theorem hasFDerivAt_cofV (hΨ : ContDiffAt ℝ 2 Ψ w) (u : E3) (k : Fin 3) :
    ∃ L : E3 →L[ℝ] ℝ, HasFDerivAt (fun y => cofV Ψ u y k) L w ∧
      ∀ l, L (eb l) = ∑ a, u a * dAdjE (Jm Ψ w) (Hm Ψ w) l k a := by
  choose L hL hLe using fun a => hasFDerivAt_adjE hΨ k a
  refine ⟨∑ a, u a • L a, ?_, fun l => ?_⟩
  · have h := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (hL a).const_mul (u a)
    exact h
  · simp [hLe]

/-- **The Piola identity**: `div (adj(DΨ) u) = 0`. -/
theorem div_cofV (hΨ : ContDiffAt ℝ 2 Ψ w) (u : E3) :
    ∑ k, fderiv ℝ (fun y => cofV Ψ u y k) w (eb k) = 0 := by
  have h : ∀ k, fderiv ℝ (fun y => cofV Ψ u y k) w (eb k) =
      ∑ a, u a * dAdjE (Jm Ψ w) (Hm Ψ w) k k a := fun k => by
    obtain ⟨L, hL, hLe⟩ := hasFDerivAt_cofV hΨ u k
    rw [hL.fderiv, hLe]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_dAdjE _ _ (Hm_symm hΨ)]
  simp

theorem contDiffAt_cofV (hΨ : ContDiffAt ℝ 2 Ψ w) (u : E3) (k : Fin 3) :
    ContDiffAt ℝ 1 (fun y => cofV Ψ u y k) w := by
  simp only [cofV, adjE]
  exact ContDiffAt.sum fun a _ => contDiffAt_const.mul
    (((contDiffAt_Jm hΨ _ _).mul (contDiffAt_Jm hΨ _ _)).sub
      ((contDiffAt_Jm hΨ _ _).mul (contDiffAt_Jm hΨ _ _)))

end Piola

/-! ## The weak chain rule -/

section ChainRule

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The weak chain rule under a `C²` change of variables.** If `f` has the weak gradient `Df`
on an open `U`, `Ψ` is `C²` and injective on `U` with `DΨ(w) ∘ A(w) = id` there, and `Φ` is a
continuous left inverse of `Ψ` on `Ψ '' U`, then `f ∘ Φ` has the weak gradient
`z ↦ Df(Φ z) ∘ A(Φ z)` on `Ψ '' U`. -/
theorem HasWeakGradOn.comp_diffeo {U : Set E3} (hU : IsOpen U) {Ψ Φ : E3 → E3}
    (hΨ : ContDiffOn ℝ 2 Ψ U) (hinj : InjOn Ψ U) (hΦ : ∀ w ∈ U, Φ (Ψ w) = w)
    (hΦc : ContinuousOn Φ (Ψ '' U)) {A : E3 → E3 →L[ℝ] E3}
    (hA : ∀ w ∈ U, ∀ u, fderiv ℝ Ψ w (A w u) = u) {f : E3 → V} {Df : E3 → E3 →L[ℝ] V}
    (hf : HasWeakGradOn f Df U) (hfi : LocallyIntegrableOn f U)
    (hDi : LocallyIntegrableOn Df U) :
    HasWeakGradOn (fun z => f (Φ z)) (fun z => (Df (Φ z)).comp (A (Φ z))) (Ψ '' U) := by
  classical
  intro ψ hψ hψc hψs u
  have hΨa : ∀ w ∈ U, ContDiffAt ℝ 2 Ψ w := fun w hw => hΨ.contDiffAt (hU.mem_nhds hw)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  set T : E3 → ℝ := fun w => (fderiv ℝ Ψ w).det with hTdef
  -- `det DΨ ≠ 0` and `adj(DΨ) u = det(DΨ) • A u`
  have hT0 : ∀ w ∈ U, T w ≠ 0 := fun w hw h0 => by
    have hcomp : (fderiv ℝ Ψ w).comp (A w) = ContinuousLinearMap.id ℝ E3 :=
      ContinuousLinearMap.ext (hA w hw)
    have h1 : ((fderiv ℝ Ψ w).comp (A w)).det = 1 := by
      rw [hcomp, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    simp only [ContinuousLinearMap.det] at h1
    rw [show ((fderiv ℝ Ψ w ∘SL A w : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
      (fderiv ℝ Ψ w : E3 →ₗ[ℝ] E3) ∘ₗ (A w : E3 →ₗ[ℝ] E3) from rfl, LinearMap.det_comp] at h1
    simp only [hTdef, ContinuousLinearMap.det] at h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hcofA : ∀ w ∈ U, cofV Ψ u w = T w • A w u := fun w hw => by
    have hsurj : Function.Surjective (fderiv ℝ Ψ w : E3 →ₗ[ℝ] E3) :=
      fun v => ⟨A w v, hA w hw v⟩
    have hinj' := LinearMap.injective_iff_surjective.2 hsurj
    apply hinj'
    change fderiv ℝ Ψ w (cofV Ψ u w) = fderiv ℝ Ψ w (T w • A w u)
    rw [fderiv_cofV, map_smul, hA w hw]
  have hTc : ∀ w ∈ U, ContinuousAt T w := fun w hw =>
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hΨa w hw).fderiv_right (m := 1) (by norm_num)).continuousAt
  -- the locally constant sign of `det DΨ`
  set sg : E3 → ℝ := fun w => if 0 < T w then 1 else -1 with hsg
  have hsabs : ∀ w ∈ U, |T w| = sg w * T w := fun w hw => by
    by_cases h : 0 < T w
    · simp [hsg, h, abs_of_pos h]
    · have h' : T w < 0 := lt_of_le_of_ne (not_lt.1 h) (hT0 w hw)
      simp [hsg, h, abs_of_neg h']
  have hsev : ∀ w ∈ U, sg =ᶠ[𝓝 w] fun _ => sg w := fun w hw => by
    by_cases h : 0 < T w
    · filter_upwards [(hTc w hw).eventually (lt_mem_nhds h)] with y hy
      simp [hsg, h, hy]
    · have h' : T w < 0 := lt_of_le_of_ne (not_lt.1 h) (hT0 w hw)
      filter_upwards [(hTc w hw).eventually (gt_mem_nhds h')] with y hy
      simp [hsg, h, not_lt.2 hy.le]
  -- the compact preimage of `tsupport ψ`
  set K := Φ '' tsupport ψ with hKdef
  have hK : IsCompact K := hψc.isCompact.image_of_continuousOn (hΦc.mono hψs)
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hψs hz
    rw [hΦ w hw]; exact hw
  have hzero : ∀ w ∈ U, w ∉ K → ψ (Ψ w) = 0 := fun w hw hwK =>
    image_eq_zero_of_notMem_tsupport fun h => hwK ⟨Ψ w, h, hΦ w hw⟩
  -- the test functions `θₖ = sg · (ψ ∘ Ψ) · cₖ`, extended by `0` off `U`
  set θ : Fin 3 → E3 → ℝ := fun k w =>
    if w ∈ U then sg w * (ψ (Ψ w) * cofV Ψ u w k) else 0 with hθdef
  have hθK : ∀ k w, w ∉ K → θ k w = 0 := fun k w hw => by
    by_cases hU' : w ∈ U
    · simp [hθdef, hU', hzero w hU' hw]
    · simp [hθdef, hU']
  have hθout : ∀ k w, w ∉ K → θ k =ᶠ[𝓝 w] fun _ => 0 := fun k w hw => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with y hy using hθK k y hy
  have hθin : ∀ k, ∀ w ∈ U,
      θ k =ᶠ[𝓝 w] fun y => sg w * (ψ (Ψ y) * cofV Ψ u y k) := fun k w hw => by
    filter_upwards [hU.mem_nhds hw, hsev w hw] with y hy hys
    simp [hθdef, hy, hys]
  have hθ1 : ∀ k, ContDiff ℝ 1 (θ k) := fun k => contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ U
    · have h := (contDiffAt_const (c := sg w)).mul ((hψ1.contDiffAt.comp w
        ((hΨa w hw).of_le (by norm_num))).mul (contDiffAt_cofV (hΨa w hw) u k))
      exact h.congr_of_eventuallyEq (hθin k w hw)
    · exact contDiffAt_const.congr_of_eventuallyEq (hθout k w fun h => hw (hKU h))
  have hθsupp : ∀ k, Function.support (θ k) ⊆ K := fun k w hw => by
    by_contra h; exact hw (hθK k w h)
  have hθc : ∀ k, HasCompactSupport (θ k) := fun k => HasCompactSupport.intro hK (hθK k)
  have hθs : ∀ k, tsupport (θ k) ⊆ U := fun k =>
    (closure_minimal (hθsupp k) hK.isClosed).trans hKU
  -- the defining identity of `Df`, tested with `θₖ` in the direction `eₖ`
  have hk := fun k => hf.contDiff_one hU hfi hDi (hθ1 k) (hθc k) (hθs k) (eb k)
  -- pointwise sums
  have hsum1 : ∀ w, ∑ k, fderiv ℝ (θ k) w (eb k) =
      U.indicator (fun w => |T w| * fderiv ℝ ψ (Ψ w) u) w := fun w => by
    by_cases hw : w ∈ U
    · rw [indicator_of_mem hw]
      have hd : ∀ k, fderiv ℝ (θ k) w (eb k) = sg w * (ψ (Ψ w) *
          fderiv ℝ (fun y => cofV Ψ u y k) w (eb k) +
          cofV Ψ u w k * fderiv ℝ ψ (Ψ w) (fderiv ℝ Ψ w (eb k))) := fun k => by
        have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ w) w :=
          ((hΨa w hw).differentiableAt (by norm_num)).hasFDerivAt
        have hc : HasFDerivAt (fun y => cofV Ψ u y k)
            (fderiv ℝ (fun y => cofV Ψ u y k) w) w :=
          ((contDiffAt_cofV (hΨa w hw) u k).differentiableAt one_ne_zero).hasFDerivAt
        have h := (((hψ1.differentiable one_ne_zero (Ψ w)).hasFDerivAt.comp w hΨd).mul
          hc).const_mul (sg w)
        rw [(h.congr_of_eventuallyEq (hθin k w hw)).fderiv]
        simp [smul_eq_mul]
        ring
      simp_rw [hd]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, div_cofV (hΨa w hw) u]
      have hs : ∑ k, cofV Ψ u w k * fderiv ℝ ψ (Ψ w) (fderiv ℝ Ψ w (eb k)) =
          fderiv ℝ ψ (Ψ w) (fderiv ℝ Ψ w (cofV Ψ u w)) := by
        conv_rhs => rw [← sum_smul_eb (cofV Ψ u w)]
        simp [map_sum, map_smul]
      rw [hs, fderiv_cofV, map_smul, hsabs w hw]
      simp [smul_eq_mul]
      ring
    · rw [indicator_of_notMem hw]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq
        (hθout k w fun h => hw (hKU h))).fderiv]
      simp
  have hsum2 : ∀ w, ∑ k, θ k w • Df w (eb k) =
      U.indicator (fun w => |T w| * ψ (Ψ w)) w • Df w (A w u) := fun w => by
    by_cases hw : w ∈ U
    · rw [indicator_of_mem hw]
      have hs : ∑ k, θ k w • Df w (eb k) = (sg w * ψ (Ψ w)) • Df w (cofV Ψ u w) := by
        conv_rhs => rw [← sum_smul_eb (cofV Ψ u w)]
        simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, hθdef, hw, ↓reduceIte]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring_nf
      rw [hs, hcofA w hw, map_smul, smul_smul, hsabs w hw]
      ring_nf
    · rw [indicator_of_notMem hw, zero_smul]
      exact Finset.sum_eq_zero fun k _ => by simp [hθdef, hw]
  -- integrability
  have hI1 : ∀ k, Integrable fun w => fderiv ℝ (θ k) w (eb k) • f w := fun k =>
    integrable_smul_of_tsupport (((hθ1 k).continuous_fderiv one_ne_zero).clm_apply
      continuous_const) ((hθc k).fderiv_apply (𝕜 := ℝ) (eb k))
      ((tsupport_fderiv_apply_subset ℝ (eb k)).trans (hθs k)) hfi
  have hI2 : ∀ k, Integrable fun w => θ k w • Df w (eb k) := fun k =>
    integrable_smul_of_tsupport (hθ1 k).continuous (hθc k) (hθs k) (fun x hx => by
      obtain ⟨t, ht, hi'⟩ := hDi x hx
      exact ⟨t, ht, (ContinuousLinearMap.apply ℝ V (eb k)).integrable_comp hi'⟩)
  have hderiv : ∀ w ∈ U, HasFDerivWithinAt Ψ (fderiv ℝ Ψ w) U w := fun w hw =>
    ((hΨa w hw).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  -- the chain of integrals
  calc ∫ z, fderiv ℝ ψ z u • f (Φ z)
      = ∫ z in Ψ '' U, fderiv ℝ ψ z u • f (Φ z) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
        rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hz (hψs h)]; simp
    _ = ∫ w in U, |T w| • (fderiv ℝ ψ (Ψ w) u • f (Φ (Ψ w))) :=
        integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hderiv hinj _
    _ = ∫ w, (∑ k, fderiv ℝ (θ k) w (eb k)) • f w := by
        rw [← integral_indicator hU.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        by_cases hw : w ∈ U
        · simp [hsum1, indicator_of_mem hw, hΦ w hw, smul_smul]
        · simp [hsum1, indicator_of_notMem hw]
    _ = ∑ k, ∫ w, fderiv ℝ (θ k) w (eb k) • f w := by
        simp_rw [Finset.sum_smul]
        exact integral_finsetSum _ fun k _ => hI1 k
    _ = ∑ k, -∫ w, θ k w • Df w (eb k) := Finset.sum_congr rfl fun k _ => hk k
    _ = -∫ w, ∑ k, θ k w • Df w (eb k) := by
        rw [integral_finsetSum _ fun k _ => hI2 k, Finset.sum_neg_distrib]
    _ = -∫ w in U, |T w| • (ψ (Ψ w) • Df (Φ (Ψ w)) (A (Φ (Ψ w)) u)) := by
        rw [← integral_indicator hU.measurableSet]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        by_cases hw : w ∈ U
        · simp [hsum2, indicator_of_mem hw, hΦ w hw, smul_smul]
        · simp [hsum2, indicator_of_notMem hw]
    _ = -∫ z in Ψ '' U, ψ z • Df (Φ z) (A (Φ z) u) := by
        rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hderiv hinj]
    _ = -∫ z, ψ z • ((Df (Φ z)).comp (A (Φ z))) u := by
        congr 1
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hψs h)]; simp

end ChainRule

end MathlibExt.Analysis.Scattering.WeakGradDiffeo3D
