/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellGlobalChart3D
public import MathlibExt.Analysis.Scattering.ShellMetricExtension3D

/-!
# Strict convexity of spheres: the Christoffel bridge and the conformal identity

Part of the convex extension of a metric for the tensor rigidity end theorem
(NOTE_CONVEX_EXTENSION §0, §7, fixes 22:30Z).

* `sphereForm G z v = ‖v‖² - ⟪z, Γ_G(v, v)⟫`, with the standard Christoffel symbols
  (`γ'' = -Γ(γ', γ')`, `ShellGlobalChart3D.IsGGeodesicOn`). For `⟪z, v⟫ = 0` it is
  `‖z‖ · Hess_G r (v, v)`, and along a `G`-geodesic `(‖γ‖²)'' = 2 sphereForm G γ γ'` when
  `γ'` is tangent. `SpheresConvexOn G a b`: it is positive on every nonzero tangent vector of
  every sphere `S_τ`, `a ≤ τ ≤ b`.
* `metric_chrBil`: `G(u, Γ(v, v)) = ∂_v G(u, v) - ½ ∂_u G(v, v)` (the Koszul formula).
* `inner_chrBil_conf`: for a conformal change `G = a H` (`confMetric`),
  `⟪z, Γ_G(v,v)⟫ = ⟪z, Γ_H(v,v)⟫ + a⁻¹ (∂_v a) ⟪z, v⟫ - ½ a⁻¹ (∂_w a) H(v, v)` where
  `H(w, ·) = ⟪z, ·⟫`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellConvexExtension3D

open Set Filter Topology
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e chr chrL dg gmat Form3D gmat_symm
  sum_gmat_chr)
open MathlibExt.Analysis.Scattering.ShellGlobalChart3D (chrBil chrBil_apply sum_smul_e)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Definitions -/

/-- `‖z‖ · Hess_G r (v, v)` on vectors tangent to the sphere through `z` (standard `Γ`). -/
def sphereForm (G : Form3D) (z v : E3) : ℝ := ‖v‖ ^ 2 - inner ℝ z (chrBil G z v v)

/-- Every sphere `S_τ`, `a ≤ τ ≤ b`, is strictly `G`-convex. -/
def SpheresConvexOn (G : Form3D) (a b : ℝ) : Prop :=
  ∀ z : E3, a ≤ ‖z‖ → ‖z‖ ≤ b → ∀ v : E3, v ≠ 0 → inner ℝ z v = 0 → 0 < sphereForm G z v

/-- Every sphere `S_τ`, `a ≤ τ`, is strictly `G`-convex. -/
def SpheresConvexFrom (G : Form3D) (a : ℝ) : Prop :=
  ∀ z : E3, a ≤ ‖z‖ → ∀ v : E3, v ≠ 0 → inner ℝ z v = 0 → 0 < sphereForm G z v

/-! ## Coordinate expansions -/

lemma apply_e (x : E3) (i : Fin 3) : x i = x i := rfl

lemma form_expand (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (y w : E3) :
    B y w = ∑ i, ∑ j, y i * w j * B (e i) (e j) := by
  conv_lhs => rw [← sum_smul_e y, ← sum_smul_e w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Fin.sum_univ_three]
  ring

lemma dform_expand (D : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) (x y w : E3) :
    D x y w = ∑ k, ∑ i, ∑ j, x k * y i * w j * D (e k) (e i) (e j) := by
  conv_lhs => rw [← sum_smul_e x]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [form_expand (D (e k)) y w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma form_e_expand (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (y : E3) (k : Fin 3) :
    B y (e k) = ∑ p, y p * B (e p) (e k) := by
  conv_lhs => rw [← sum_smul_e y]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-! ## The Koszul formula for `chrBil` -/

/-- **Koszul formula.** `G(u, Γ(v, v)) = ∂_v G(u, v) - ½ ∂_u G(v, v)`. -/
theorem metric_chrBil {G : Form3D} (hsym : ∀ z a b, G z a b = G z b a) {z : E3}
    (hdet : IsUnit (gmat G z).det) (u v : E3) :
    G z u (chrBil G z v v) = fderiv ℝ G z v u v - fderiv ℝ G z u v v / 2 := by
  have h1 : ∀ p i j, ∑ k, gmat G z p k * chr G z k i j = chrL G z p i j := fun p i j => by
    rw [← sum_gmat_chr hsym hdet p i j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gmat_symm hsym z p k]
  have hL : G z u (chrBil G z v v) =
      ∑ p, ∑ i, ∑ j, u p * v i * v j * (∑ k, gmat G z p k * chr G z k i j) := by
    rw [chrBil_apply]
    simp only [map_sum, map_smul, smul_eq_mul, form_e_expand (G z) u]
    simp only [gmat, Matrix.of_apply, Fin.sum_univ_three]
    ring
  rw [hL]
  simp only [h1]
  rw [dform_expand (fderiv ℝ G z) v u v, dform_expand (fderiv ℝ G z) u v v]
  simp only [chrL, dg, Fin.sum_univ_three]
  ring

/-- A `G`-dual of `z` exists where the Gram matrix is invertible. -/
theorem exists_dual {H : Form3D} {z : E3} (hpos : ∀ a : E3, a ≠ 0 → 0 < H z a a) :
    ∃ w : E3, ∀ x, H z w x = inner ℝ z x := by
  let T := (InnerProductSpace.toDual ℝ E3).symm
  let L : E3 →ₗ[ℝ] E3 := (T.toLinearEquiv.toLinearMap).comp (H z : E3 →L[ℝ] E3 →L[ℝ] ℝ).toLinearMap
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra hne
    have := hpos a hne
    have h1 : H z a = 0 := by
      have : T (H z a) = 0 := ha
      simpa using this
    have h0 : H z a a = 0 := by rw [h1]; rfl
    linarith
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj z
  refine ⟨w, fun x => ?_⟩
  have h2 : H z w = InnerProductSpace.toDual ℝ E3 z := by
    have : T (H z w) = z := hw
    calc H z w = InnerProductSpace.toDual ℝ E3 (T (H z w)) := by simp [T]
      _ = _ := by rw [this]
  rw [h2]; simp

/-- `⟪z, Γ_G(v, v)⟫` through the dual of `z`. -/
theorem inner_chrBil {G : Form3D} (hsym : ∀ z a b, G z a b = G z b a) {z : E3}
    (hdet : IsUnit (gmat G z).det) {w : E3} (hw : ∀ x, G z w x = inner ℝ z x) (v : E3) :
    inner ℝ z (chrBil G z v v) = fderiv ℝ G z v w v - fderiv ℝ G z w v v / 2 := by
  rw [← hw, metric_chrBil hsym hdet]

/-! ## The conformal identity -/

/-- The conformal change `a • H`, written as `H(a u, v)` (a `comp` with `a • id`, which avoids
scalar actions on the space of bilinear forms). -/
def confMetric (a : E3 → ℝ) (H : Form3D) : Form3D :=
  fun y => (H y).comp (a y • ContinuousLinearMap.id ℝ E3)

@[simp] lemma confMetric_apply (a : E3 → ℝ) (H : Form3D) (y u v : E3) :
    confMetric a H y u v = a y * H y u v := by
  simp [confMetric]

lemma differentiableAt_confMetric {a : E3 → ℝ} {H : Form3D} {z : E3}
    (ha : DifferentiableAt ℝ a z) (hH : DifferentiableAt ℝ H z) :
    DifferentiableAt ℝ (confMetric a H) z :=
  hH.clm_comp (ha.smul_const _)

lemma contDiff_confMetric {n : WithTop ℕ∞} {a : E3 → ℝ} {H : Form3D} (ha : ContDiff ℝ n a)
    (hH : ContDiff ℝ n H) : ContDiff ℝ n (confMetric a H) :=
  hH.clm_comp (ha.smul contDiff_const)

/-- The derivative of a conformal change, evaluated: `∂_x (a H)(u, v) = a ∂_x H(u,v) + ∂_x a H(u,v)`. -/
theorem fderiv_conf_apply {a : E3 → ℝ} {H : Form3D} {z : E3} (ha : DifferentiableAt ℝ a z)
    (hH : DifferentiableAt ℝ H z) (x u v : E3) :
    fderiv ℝ (confMetric a H) z x u v =
      a z * fderiv ℝ H z x u v + fderiv ℝ a z x * H z u v := by
  rw [← PolarCapScatChart3D.fderiv_apply_apply (differentiableAt_confMetric ha hH),
    ← PolarCapScatChart3D.fderiv_apply_apply hH]
  have hfun : (fun y => confMetric a H y u v) = fun y => a y * H y u v := by
    funext y; exact confMetric_apply a H y u v
  have hHuv : DifferentiableAt ℝ (fun y => H y u v) z :=
    (hH.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  rw [hfun, fderiv_fun_mul ha hHuv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Conformal change.** For `G = a H` with `a z ≠ 0` and `H(w, ·) = ⟪z, ·⟫`:
`⟪z, Γ_G(v,v)⟫ = ⟪z, Γ_H(v,v)⟫ + a⁻¹ (∂_v a) ⟪z, v⟫ - ½ a⁻¹ (∂_w a) H(v, v)`. -/
theorem inner_chrBil_conf {a : E3 → ℝ} {H : Form3D} (hsym : ∀ z x y, H z x y = H z y x)
    {z : E3} (ha : DifferentiableAt ℝ a z) (hH : DifferentiableAt ℝ H z) (ha0 : a z ≠ 0)
    (hdetH : IsUnit (gmat H z).det) (hdetG : IsUnit (gmat (confMetric a H) z).det)
    {w : E3} (hw : ∀ x, H z w x = inner ℝ z x) (v : E3) :
    inner ℝ z (chrBil (confMetric a H) z v v) =
      inner ℝ z (chrBil H z v v) + (a z)⁻¹ * fderiv ℝ a z v * inner ℝ z v -
        (a z)⁻¹ * fderiv ℝ a z w * H z v v / 2 := by
  have hsymG : ∀ z x y, confMetric a H z x y = confMetric a H z y x := by
    intro z x y
    rw [confMetric_apply, confMetric_apply, hsym z x y]
  have hwG : ∀ x, confMetric a H z ((a z)⁻¹ • w) x = inner ℝ z x := by
    intro x
    rw [confMetric_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hw x]
    field_simp
  rw [inner_chrBil hsymG hdetG hwG, inner_chrBil hsym hdetH hw, fderiv_conf_apply ha hH,
    fderiv_conf_apply ha hH]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hw]
  field_simp
  ring

end MathlibExt.Analysis.Scattering.ShellConvexExtension3D
