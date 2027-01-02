/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D
public import MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D

/-!
# From the scattering frame to the coordinate Killing equation (rung 5e-bridge)

`ScatTensorDefs3D` defines `dsF v = e^{-F/x} d^s(e^{F/x} v)` in a frame `V₀, V₁, V₂` (the scattering
frame in the application), for a field `v` given by its frame components. That frame is not
holonomic, so the unique continuation of `KillingUniqueContinuation3D`, which is stated in
coordinates, does not apply to it directly. This file is the change of frame.

Hypothesis: the frame is a basis on `U`, in the form of a `C²` dual coframe `θ` (`IsCoframe`:
`θᵢ(Vⱼ) = δᵢⱼ` and `a = Σ θᵢ(a) Vᵢ`). Data built from it:
* `covOf θ w = Σⱼ wⱼ θʲ`, the covector field with frame components `w`;
* `coordΓ θ`, the coordinate Christoffel map,
  `coordΓ(Vᵢ, Vⱼ) = Σₖ Γsᵏᵢⱼ Vₖ − ½(∇ᵉ_{Vᵢ}Vⱼ + ∇ᵉ_{Vⱼ}Vᵢ)`,
  with `∇ᵉ` the flat derivative and `Γs` the chart's symmetrised coefficients.

Main results:
* `killingAt_iff_dsym` (pointwise): the coordinate Killing equation at `z` for `covOf θ w` with
  `coordΓ θ` holds iff `d^s w = 0` at `z`, because `Killing(Vᵢ, Vⱼ) = 2 (d^s w)ᵢⱼ`.
* `dsF_eq_zero_iff_killingOn`: `dsF v = 0` on `U` iff `covOf θ (e^{F/x} v)` solves the coordinate
  Killing equation with `coordΓ θ` on `U`.
* `dsF_uniqueContinuation`: if `U ⊆ region` is open and preconnected, carries a `C²` coframe, `v` is
  `C²` on `U`, `dsF v = 0` on `U` and `v = 0` on a nonempty open subset, then `v = 0` on `U`.
* Non-vacuity `isCoframe_modelChart`: the model chart of `ScatTensorDefs3D` carries the coordinate
  coframe on all of `ℝ³`. The polar-cap chart's coframe is rung 3a′'s job.

Deviation from the dispatch: no torsion condition `Γᵏᵢⱼ − Γᵏⱼᵢ = cᵏᵢⱼ` is used. `d^s` only sees the
symmetrised `Γs`, and the coordinate core does not need a symmetric `Γ`, so only the change of
frame enters. (With the torsion condition, `coordΓ` would be the coordinate Levi-Civita symbols.)

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D

-- the norm on three-fold nested continuous linear maps needs one more pending level
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D

/-- The frame of `ch` is a basis on `U`, with dual coframe `θ`. -/
structure IsCoframe (ch : ScatChart) (θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)) (U : Set E3) : Prop where
  dual : ∀ z ∈ U, ∀ i j, θ z i (ch.frame z j) = if i = j then 1 else 0
  span : ∀ z ∈ U, ∀ a, a = ∑ i, θ z i a • ch.frame z i

variable (ch : ScatChart)

/-- The covector field with frame components `w`: `Σⱼ wⱼ θʲ`. -/
def covOf (θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)) (w : E3 → Vec3C) (z : E3) : E3 →L[ℝ] ℂ :=
  ∑ j, (θ z j).smulRight (w z j)

/-- The flat derivative of the frame vector `Vⱼ` along `Vᵢ`. -/
def dV (z : E3) (i j : Fin 3) : E3 := fderiv ℝ (fun y => ch.frame y j) z (ch.frame z i)

/-- `Σₖ Γsᵏᵢⱼ Vₖ − ½ (∇ᵉ_{Vᵢ}Vⱼ + ∇ᵉ_{Vⱼ}Vᵢ)`. -/
def christX (z : E3) (i j : Fin 3) : E3 :=
  ∑ k, ch.Γs z k i j • ch.frame z k - (1 / 2 : ℝ) • (dV ch z i j + dV ch z j i)

/-- The coordinate Christoffel map, `coordΓ(Vᵢ, Vⱼ) = christX i j`. -/
def coordΓ (θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)) (z : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  ∑ i, ∑ j, (θ z i).smulRight ((θ z j).smulRight (christX ch z i j))

variable {ch} {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {U : Set E3}

theorem IsCoframe.mono (hθ : IsCoframe ch θ U) {V : Set E3} (hVU : V ⊆ U) : IsCoframe ch θ V :=
  ⟨fun z hz => hθ.dual z (hVU hz), fun z hz => hθ.span z (hVU hz)⟩

theorem IsCoframe.covOf_frame (hθ : IsCoframe ch θ U) (w : E3 → Vec3C) {z : E3} (hz : z ∈ U)
    (i : Fin 3) : covOf θ w z (ch.frame z i) = w z i := by
  simp only [covOf, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, hθ.dual z hz]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem IsCoframe.coordΓ_frame (hθ : IsCoframe ch θ U) {z : E3} (hz : z ∈ U) (i j : Fin 3) :
    coordΓ ch θ z (ch.frame z i) (ch.frame z j) = christX ch z i j := by
  simp only [coordΓ, ContinuousLinearMap.smulRight_apply, hθ.dual z hz, sum_apply]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hθ.dual z hz, hb]) (by simp)]
  simp [hθ.dual z hz]

/-- A bilinear map is determined by its values on frame pairs. -/
theorem IsCoframe.bilin_expand {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hθ : IsCoframe ch θ U) {z : E3} (hz : z ∈ U) (B : E3 →L[ℝ] E3 →L[ℝ] G) (u v : E3) :
    B u v = ∑ i, ∑ j, (θ z i u * θ z j v) • B (ch.frame z i) (ch.frame z j) := by
  have hu := hθ.span z hz u
  have hv := hθ.span z hz v
  calc B u v = B (∑ i, θ z i u • ch.frame z i) (∑ j, θ z j v • ch.frame z j) := by
        rw [← hu, ← hv]
    _ = _ := by
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- The frame derivative of a component, through the covector field. -/
theorem IsCoframe.frameD_eq (hθ : IsCoframe ch θ U) (hU : IsOpen U) {w : E3 → Vec3C} {z : E3}
    (hz : z ∈ U) (hω : DifferentiableAt ℝ (covOf θ w) z) (i j : Fin 3) :
    ch.frameD w z i j = fderiv ℝ (covOf θ w) z (ch.frame z i) (ch.frame z j) +
      covOf θ w z (dV ch z i j) := by
  have hV : DifferentiableAt ℝ (fun y => ch.frame y j) z :=
    ((ch.contDiff_frame j).differentiable (by norm_num)) z
  have h := hω.hasFDerivAt.clm_apply hV.hasFDerivAt
  have hev : (fun y => covOf θ w y (ch.frame y j)) =ᶠ[𝓝 z] fun y => w y j :=
    Filter.mem_of_superset (hU.mem_nhds hz) fun y hy => hθ.covOf_frame w hy j
  have h' := h.congr_of_eventuallyEq hev.symm
  simp only [ScatChart.frameD, h'.fderiv, dV, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

/-- **Pointwise bridge.** `Killing(Vᵢ, Vⱼ) = 2 (d^s w)ᵢⱼ`, so the coordinate Killing equation at
`z` is equivalent to `d^s w = 0` at `z`. -/
theorem IsCoframe.killingAt_iff_dsym (hθ : IsCoframe ch θ U) (hU : IsOpen U) {w : E3 → Vec3C}
    {z : E3} (hz : z ∈ U) (hω : DifferentiableAt ℝ (covOf θ w) z) :
    (∀ u v : E3, fderiv ℝ (covOf θ w) z u v + fderiv ℝ (covOf θ w) z v u =
        2 * covOf θ w z (coordΓ ch θ z u v)) ↔ ∀ i j, ch.dsym w z i j = 0 := by
  set ω := covOf θ w
  have hX : ∀ i j, ω z (christX ch z i j) =
      ∑ k, (ch.Γs z k i j : ℂ) * w z k - (1 / 2 : ℂ) * (ω z (dV ch z i j) + ω z (dV ch z j i)) := by
    intro i j
    simp only [christX, map_sub, map_sum, map_smul, hθ.covOf_frame w hz, map_add,
      Complex.real_smul, ω]
    push_cast; ring
  have hkey : ∀ i j, fderiv ℝ ω z (ch.frame z i) (ch.frame z j) +
      fderiv ℝ ω z (ch.frame z j) (ch.frame z i) -
      2 * ω z (coordΓ ch θ z (ch.frame z i) (ch.frame z j)) = 2 * ch.dsym w z i j := by
    intro i j
    rw [hθ.coordΓ_frame hz, hX, ScatChart.dsym, hθ.frameD_eq hU hz hω i j,
      hθ.frameD_eq hU hz hω j i]
    ring
  constructor
  · intro h i j
    have := hkey i j
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left two_ne_zero
  · intro h u v
    set Kb : E3 →L[ℝ] E3 →L[ℝ] ℂ := fderiv ℝ ω z + (fderiv ℝ ω z).flip -
      (2 : ℝ) • ((ContinuousLinearMap.compL ℝ E3 E3 ℂ (ω z)).comp (coordΓ ch θ z))
    have hK : ∀ a b, Kb a b = fderiv ℝ ω z a b + fderiv ℝ ω z b a -
        2 * ω z (coordΓ ch θ z a b) := by
      intro a b
      simp only [Kb, sub_apply, add_apply,
        ContinuousLinearMap.flip_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, Complex.real_smul]
      push_cast; ring
    have h0 := hθ.bilin_expand hz Kb u v
    simp only [hK, hkey, h, mul_zero, smul_zero, Finset.sum_const_zero] at h0
    linear_combination h0

/-! ### Smoothness of the coordinate data -/

theorem contDiffOn_covOf {w : E3 → Vec3C} (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    (hw : ∀ j, ContDiffOn ℝ 2 (fun z => w z j) U) : ContDiffOn ℝ 2 (covOf θ w) U :=
  ContDiffOn.sum fun j _ => (hθc j).smulRight (hw j)

variable (ch) in
theorem contDiff_christX (i j : Fin 3) : ContDiff ℝ 1 fun z => christX ch z i j := by
  have hΓs : ∀ k, ContDiff ℝ 1 fun z => ch.Γs z k i j := fun k => by
    change ContDiff ℝ 1 fun z => (ch.Γ z k i j + ch.Γ z k j i) / 2
    exact ((ch.contDiff_Γ k i j).add (ch.contDiff_Γ k j i)).div_const 2
  have hF : ∀ k, ContDiff ℝ 1 fun z => ch.frame z k := fun k =>
    (ch.contDiff_frame k).of_le (by norm_num)
  have hdV : ∀ a b, ContDiff ℝ 1 fun z => dV ch z a b := fun a b =>
    ((ch.contDiff_frame b).fderiv_right (m := 1) (by norm_num)).clm_apply (hF a)
  exact (ContDiff.sum fun k _ => (hΓs k).smul (hF k)).sub
    ((contDiff_const (c := (1 / 2 : ℝ))).smul ((hdV i j).add (hdV j i)))

theorem contDiffOn_coordΓ (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U) :
    ContDiffOn ℝ 1 (coordΓ ch θ) U := by
  have h1 : ∀ i, ContDiffOn ℝ 1 (fun z => θ z i) U := fun i => (hθc i).of_le (by norm_num)
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (h1 i).smulRight ((h1 j).smulRight (contDiff_christX ch i j).contDiffOn)

variable (ch) in
theorem contDiffOn_conj (F : ℝ) {v : E3 → Vec3C} (hv : ContDiffOn ℝ 2 v U)
    (hUr : U ⊆ ch.region) (j : Fin 3) :
    ContDiffOn ℝ 2 (fun z => ((rexp (F / ch.x z) : ℂ) • v z : Vec3C) j) U := by
  have hvj : ContDiffOn ℝ 2 (fun z => v z j) U :=
    ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
      hv
  have he : ContDiffOn ℝ 2 (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ)) U :=
    ((ch.contDiffOn_expC F).mono hUr).of_le (by norm_num)
  simpa using he.mul hvj

/-! ### `dsF v = 0` and the coordinate Killing equation -/

variable (ch) in
/-- `dsF v = 0` at `z` iff `d^s(e^{F/x} v) = 0` at `z`. -/
theorem dsF_eq_zero_iff (F : ℝ) (v : E3 → Vec3C) (z : E3) :
    ch.dsF F v z = 0 ↔ ∀ i j, ch.dsym (fun z => (rexp (F / ch.x z) : ℂ) • v z) z i j = 0 := by
  have hne : (rexp (-F / ch.x z) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [ScatChart.dsF, smul_eq_zero, hne, false_or]
  constructor
  · intro h i j
    rw [← unsym_toSym6 (ch.dsym_symm _ z) i j, h]
    fin_cases i <;> fin_cases j <;> simp [unsym]
  · intro h
    rw [show ch.dsym (fun z => (rexp (F / ch.x z) : ℂ) • v z) z = fun _ _ => 0 from
      funext fun i => funext fun j => h i j]
    ext k
    simp [toSym6]

/-- **Bridge.** On `U`, `dsF v = 0` iff the covector field with frame components `e^{F/x} v`
solves the coordinate Killing equation with `coordΓ θ`. -/
theorem IsCoframe.dsF_eq_zero_iff_killingOn (hθ : IsCoframe ch θ U) (hU : IsOpen U)
    (hUr : U ⊆ ch.region) (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U) (F : ℝ)
    {v : E3 → Vec3C} (hv : ContDiffOn ℝ 2 v U) :
    (∀ z ∈ U, ch.dsF F v z = 0) ↔
      KillingOn (coordΓ ch θ) (covOf θ fun z => (rexp (F / ch.x z) : ℂ) • v z) U := by
  have hω := contDiffOn_covOf hθc (contDiffOn_conj ch F hv hUr)
  have hωd : ∀ z ∈ U, DifferentiableAt ℝ (covOf θ fun z => (rexp (F / ch.x z) : ℂ) • v z) z :=
    fun z hz => (hω.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  constructor
  · intro h z hz
    exact (hθ.killingAt_iff_dsym hU hz (hωd z hz)).2 ((dsF_eq_zero_iff ch F v z).1 (h z hz))
  · intro h z hz
    exact (dsF_eq_zero_iff ch F v z).2 ((hθ.killingAt_iff_dsym hU hz (hωd z hz)).1 (h z hz))

/-- **Unique continuation for `dsF v = 0`** on a preconnected open set carrying a `C²` coframe. -/
theorem IsCoframe.dsF_uniqueContinuation (hθ : IsCoframe ch θ U) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUr : U ⊆ ch.region)
    (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U) (F : ℝ) {v : E3 → Vec3C}
    (hv : ContDiffOn ℝ 2 v U) (hdsF : ∀ z ∈ U, ch.dsF F v z = 0) {W : Set E3} (hW : IsOpen W)
    (hWU : W ⊆ U) (hWne : W.Nonempty) (hv0 : ∀ z ∈ W, v z = 0) : ∀ z ∈ U, v z = 0 := by
  have hK := (hθ.dsF_eq_zero_iff_killingOn hU hUr hθc F hv).1 hdsF
  have hω := contDiffOn_covOf hθc (contDiffOn_conj ch F hv hUr)
  have h0 := hK.uniqueContinuation hU hUc hω (contDiffOn_coordΓ hθc) hW hWU hWne
    (fun z hz => by ext a; simp [covOf, hv0 z hz])
  intro z hz
  ext j
  have h := hθ.covOf_frame (fun z => (rexp (F / ch.x z) : ℂ) • v z) hz j
  rw [h0 z hz] at h
  have hne : (rexp (F / ch.x z) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [zero_apply, PiLp.smul_apply, smul_eq_mul] at h
  simpa [hne] using h.symm

/-! ### Non-vacuity: the model chart carries a coframe -/

/-- The coordinate coframe of `ℝ³`. -/
def stdCoframe : E3 → Fin 3 → (E3 →L[ℝ] ℝ) := fun _ i => EuclideanSpace.proj i

/-- The model chart's frame (the standard basis) has the coordinate coframe on all of `ℝ³`. -/
theorem isCoframe_modelChart (a₁ a₂ b : ℝ) : IsCoframe (modelChart a₁ a₂ b) stdCoframe univ where
  dual z _ i j := by
    by_cases h : i = j
    · subst h; simp [stdCoframe, modelChart]
    · simp [stdCoframe, modelChart, h]
  span z _ a := by
    simp only [stdCoframe, modelChart]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a]
    simp [EuclideanSpace.basisFun_apply]

theorem contDiffOn_stdCoframe (i : Fin 3) (U : Set E3) :
    ContDiffOn ℝ 2 (fun z => stdCoframe z i) U := contDiffOn_const

end MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
