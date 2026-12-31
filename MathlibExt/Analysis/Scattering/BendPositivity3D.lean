/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HessPullback3D
public import MathlibExt.Analysis.Scattering.PolarBoxClass3D

/-!
# Bend positivity under the d-ceiling: the comparison estimate (tensor rigidity, step 2)

The chart's own boundary function is `X(z) = ‖z + p‖ − s₀` (`p = d x₀`); the shell family's
foliation is `N(z) = ‖z‖`. For `v` tangent to the level set of `X` at `z`,

`Hess_G X(v, v) ≥ ‖v‖² (κ (1 − θ²) − (1/‖z‖ − 1/‖z + p‖) − 3 C_Γ θ)`

(`hess_compare`) whenever `Hess_G N(u, u) ≥ κ ‖u‖²` on the tangent plane of `N` at `z` (field 4 with
`G ≥ c_G`: `κ = κ_min c_G`) and `‖Γ^G(a, b)‖ ≤ C_Γ ‖a‖ ‖b‖`; `θ = ‖n_X − n_N‖` is the angle
between the
two unit normals. On the cap (`‖z + p‖ ≥ (1 + d) r − η`, `‖z‖ ≤ r + η₂`, `‖p‖ = d r`), `cap_bounds`:

* `θ² ≤ 2 d r (η + η₂) / ((r − η)((1 + d) r − η))` (so `θ = O(√η)`, REVIEW_POSITIVITY correction 2);
* `1/‖z‖ − 1/‖z + p‖ ≤ d r / ((r − η)((1 + d) r − η))` (`→ d / ((1 + d) r)`, the d-ceiling term).

All of it is exact (no `O(·)`): `θ² = (‖p‖² − (‖z + p‖ − ‖z‖)²) / (‖z‖ ‖z + p‖)` (`theta_sq_eq`).

`C_Γ` from the class: `norm_gammaV_le_class`, `C_Γ = (243/2) B / c_G` at every collar point (crude).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

/-- Instance search does not reach the norms on the iterated spaces of continuous linear maps on
its own; these local instances (the standard ones) let it. -/
noncomputable local instance instNACGBilBP :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSBilBP :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNACGTriBP :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSTriBP :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

namespace MathlibExt.Analysis.Scattering.BendPositivity3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D chr e)
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open MathlibExt.Analysis.Scattering.HessPullback3D (gammaV gammaV_apply sum_e_apply lin_expand)

/-! ## First and second derivatives of `‖· + p‖` -/

theorem hasFDerivAt_norm' {V : E3} (hV : V ≠ 0) :
    HasFDerivAt (fun v : E3 => ‖v‖) (‖V‖⁻¹ • innerSL ℝ V) V := by
  have hn : 0 < ‖V‖ := norm_pos_iff.2 hV
  have h1 := (hasStrictFDerivAt_norm_sq V).hasFDerivAt
  have h2 := (Real.hasDerivAt_sqrt (pow_pos hn 2).ne').comp_hasFDerivAt V h1
  have e : (fun v : E3 => ‖v‖) = fun v => √(‖v‖ ^ 2) :=
    funext fun v => (Real.sqrt_sq (norm_nonneg v)).symm
  rw [e]
  convert h2 using 1
  · rfl
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [smul_apply, Real.sqrt_sq hn.le, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul]
  field_simp
  norm_num

theorem hasFDerivAt_normShift (p : E3) {y : E3} (hy : y + p ≠ 0) :
    HasFDerivAt (fun x : E3 => ‖x + p‖) (‖y + p‖⁻¹ • innerSL ℝ (y + p)) y := by
  have h := (hasFDerivAt_norm' hy).comp y ((hasFDerivAt_id y).add_const p)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

theorem fderiv_X_apply (p : E3) (s : ℝ) {y : E3} (hy : y + p ≠ 0) (v : E3) :
    fderiv ℝ (fun x : E3 => ‖x + p‖ - s) y v = inner ℝ (y + p) v / ‖y + p‖ := by
  rw [fderiv_sub_const, (hasFDerivAt_normShift p hy).fderiv]
  simp [innerSL_apply_apply, inner_add_left]
  ring

theorem fderiv2_X_apply (p : E3) (s : ℝ) {z : E3} (hz : z + p ≠ 0) (v w : E3) :
    fderiv ℝ (fun y => fderiv ℝ (fun x : E3 => ‖x + p‖ - s) y v) z w =
      (inner ℝ v w - inner ℝ (z + p) v * inner ℝ (z + p) w / ‖z + p‖ ^ 2) / ‖z + p‖ := by
  have hev : (fun y => fderiv ℝ (fun x : E3 => ‖x + p‖ - s) y v) =ᶠ[nhds z]
      fun y => inner ℝ (y + p) v * ‖y + p‖⁻¹ := by
    have hopen : ∀ᶠ y in nhds z, y + p ≠ 0 :=
      ((continuous_id.add continuous_const).continuousAt (x := z)).eventually_ne hz
    filter_upwards [hopen] with y hy
    rw [fderiv_X_apply p s hy, div_eq_mul_inv]
  rw [hev.fderiv_eq]
  have hn : 0 < ‖z + p‖ := norm_pos_iff.2 hz
  have hA : HasFDerivAt (fun y : E3 => inner ℝ (y + p) v) ((innerSL ℝ v).comp
      (ContinuousLinearMap.id ℝ E3)) z := by
    have := ((innerSL ℝ v).hasFDerivAt (x := z + p)).comp z ((hasFDerivAt_id z).add_const p)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  have hB : HasFDerivAt (fun y : E3 => ‖y + p‖⁻¹)
      ((-(‖z + p‖ ^ 2)⁻¹) • (‖z + p‖⁻¹ • innerSL ℝ (z + p))) z :=
    (hasDerivAt_inv hn.ne').comp_hasFDerivAt (f := fun y : E3 => ‖y + p‖) z
      (hasFDerivAt_normShift p hz)
  rw [HasFDerivAt.fderiv (f := fun y => inner ℝ (y + p) v * ‖y + p‖⁻¹) (hA.mul hB)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
]
  field_simp
  ring

/-- `Σ_m Γ^m(a, b) ∂_m X = ⟪z + p, Γ^G(a, b)⟫ / ‖z + p‖`. -/
lemma sum_chr_dX (G : Form3D) (p : E3) (s : ℝ) {z : E3} (hz : z + p ≠ 0) (a b : E3) :
    ∑ m, (∑ i, ∑ j, chr G z m i j * a i * b j) * fderiv ℝ (fun x : E3 => ‖x + p‖ - s) z (e m) =
      inner ℝ (z + p) (gammaV G z a b) / ‖z + p‖ := by
  simp only [fderiv_X_apply p s hz, gammaV, inner_sum, inner_smul_right, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **The `G`-Hessian of `X = ‖· + p‖ − s`.** -/
theorem hessG_X (G : Form3D) (p : E3) (s : ℝ) {z : E3} (hz : z + p ≠ 0) (v w : E3) :
    hessG G (fun x : E3 => ‖x + p‖ - s) z v w =
      (inner ℝ v w - inner ℝ (z + p) v * inner ℝ (z + p) w / ‖z + p‖ ^ 2) / ‖z + p‖ -
        inner ℝ (z + p) (gammaV G z v w) / ‖z + p‖ := by
  rw [hessG, fderiv2_X_apply p s hz, sum_chr_dX G p s hz]

/-! ## The comparison estimate -/

/-- The unit-normal angle `θ = ‖n_X − n_N‖`, `n_X = (z + p)/‖z + p‖`, `n_N = z/‖z‖`. -/
def theta (z p : E3) : ℝ := ‖(‖z + p‖⁻¹) • (z + p) - (‖z‖⁻¹) • z‖

lemma norm_unit {z : E3} (hz : z ≠ 0) : ‖(‖z‖⁻¹) • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

/-- **The comparison estimate.** For `v` tangent to the level set of `X = ‖· + p‖ − s` at `z`, the
`G`-Hessian of `X` is bounded below by the convexity `κ` of the level sets of `N = ‖·‖`, minus the
curvature gap `1/‖z‖ − 1/‖z + p‖`, minus first-order terms in the normal angle `θ`. -/
theorem hess_compare (G : Form3D) (p : E3) (s : ℝ) {z v : E3} (hz : z ≠ 0) (hzp : z + p ≠ 0)
    (hv : inner ℝ (z + p) v = 0) {κ CΓ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ CΓ)
    (hconv : ∀ u, inner ℝ z u = 0 → κ * ‖u‖ ^ 2 ≤ hessG G (fun x : E3 => ‖x‖) z u u)
    (hΓ : ∀ a b, ‖gammaV G z a b‖ ≤ CΓ * ‖a‖ * ‖b‖) :
    ‖v‖ ^ 2 * (κ * (1 - theta z p ^ 2) - (1 / ‖z‖ - 1 / ‖z + p‖) - 3 * CΓ * theta z p) ≤
      hessG G (fun x : E3 => ‖x + p‖ - s) z v v := by
  set θ := theta z p
  set A := ‖z‖
  set B := ‖z + p‖
  have hA : 0 < A := norm_pos_iff.2 hz
  have hB : 0 < B := norm_pos_iff.2 hzp
  set nN : E3 := A⁻¹ • z
  set nX : E3 := B⁻¹ • (z + p)
  have hnN : ‖nN‖ = 1 := norm_unit hz
  have hθ : θ = ‖nN - nX‖ := by rw [norm_sub_rev]; rfl
  have hθ0 : 0 ≤ θ := norm_nonneg _
  have hnXv : inner ℝ nX v = 0 := by
    change inner ℝ (B⁻¹ • (z + p)) v = 0
    rw [inner_smul_left, hv]; simp
  set α := inner ℝ nN v
  have hα : |α| ≤ θ * ‖v‖ := by
    have : α = inner ℝ (nN - nX) v := by rw [inner_sub_left, hnXv, sub_zero]
    rw [this, hθ]
    exact abs_real_inner_le_norm _ _
  set v' : E3 := v - α • nN
  have hzv' : inner ℝ z v' = 0 := by
    have hzn : inner ℝ z nN = A := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp; rfl
    have hαz : α = A⁻¹ * inner ℝ z v := by
      simp only [α, nN, inner_smul_left]; simp
    rw [inner_sub_right, inner_smul_right, hzn, hαz]
    field_simp
    ring
  have hv'sq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 - α ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, hnN, real_inner_comm,
      Real.norm_eq_abs, sq_abs]
    ring
  have hα2 : α ^ 2 ≤ θ ^ 2 * ‖v‖ ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hα) (le_of_abs_le hα)
    nlinarith [this]
  have hv'le : ‖v'‖ ≤ ‖v‖ := by
    have : ‖v'‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [hv'sq]; nlinarith [sq_nonneg α]
    nlinarith [norm_nonneg v', norm_nonneg v]
  -- the two Hessians
  have hN : hessG G (fun x : E3 => ‖x‖) z v' v' = ‖v'‖ ^ 2 / A - inner ℝ nN (gammaV G z v' v') := by
    have hf : (fun x : E3 => ‖x‖) = fun x => ‖x + 0‖ - 0 := by funext x; simp
    rw [hf, hessG_X G 0 0 (by simpa using hz)]
    simp only [add_zero, hzv', real_inner_self_eq_norm_sq, nN, inner_smul_left]
    simp
    ring
  have hX : hessG G (fun x : E3 => ‖x + p‖ - s) z v v =
      ‖v‖ ^ 2 / B - inner ℝ nX (gammaV G z v v) := by
    rw [hessG_X G p s hzp, hv, real_inner_self_eq_norm_sq]
    simp only [nX, inner_smul_left]
    simp
    ring
  -- the split of `Γ(v, v)`
  have hdec : gammaV G z v v =
      gammaV G z v' v' + α • gammaV G z nN v + α • gammaV G z v' nN := by
    ext m
    simp only [gammaV_apply, v', WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hsplit : inner ℝ nX (gammaV G z v v) = inner ℝ nN (gammaV G z v' v') +
      α * inner ℝ nN (gammaV G z nN v) + α * inner ℝ nN (gammaV G z v' nN) +
      inner ℝ (nX - nN) (gammaV G z v v) := by
    have h1 : inner ℝ nN (gammaV G z v v) = inner ℝ nN (gammaV G z v' v') +
        α * inner ℝ nN (gammaV G z nN v) + α * inner ℝ nN (gammaV G z v' nN) := by
      rw [hdec, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    rw [inner_sub_left, h1]
    ring
  -- the bounds
  have hb1 : |α * inner ℝ nN (gammaV G z nN v)| ≤ θ * ‖v‖ * (CΓ * ‖v‖) := by
    rw [abs_mul]
    refine mul_le_mul hα ?_ (abs_nonneg _) (by positivity)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hnN, one_mul]
    simpa [hnN] using hΓ nN v
  have hb2 : |α * inner ℝ nN (gammaV G z v' nN)| ≤ θ * ‖v‖ * (CΓ * ‖v‖) := by
    rw [abs_mul]
    refine mul_le_mul hα ?_ (abs_nonneg _) (by positivity)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hnN, one_mul]
    refine (hΓ v' nN).trans ?_
    rw [hnN, mul_one]
    exact mul_le_mul_of_nonneg_left hv'le hC
  have hb3 : inner ℝ (nX - nN) (gammaV G z v v) ≤ θ * (CΓ * ‖v‖ * ‖v‖) := by
    calc inner ℝ (nX - nN) (gammaV G z v v) ≤ ‖nX - nN‖ * ‖gammaV G z v v‖ :=
          real_inner_le_norm _ _
      _ = θ * ‖gammaV G z v v‖ := rfl
      _ ≤ θ * (CΓ * ‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hΓ v v) hθ0
  have hc := hconv v' hzv'
  rw [hN] at hc
  have hF1 : ‖v'‖ ^ 2 / A ≤ ‖v‖ ^ 2 / A := by
    rw [hv'sq]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg α]) hA.le
  have hF2 : κ * (‖v‖ ^ 2 - θ ^ 2 * ‖v‖ ^ 2) ≤ κ * ‖v'‖ ^ 2 := by
    rw [hv'sq]; exact mul_le_mul_of_nonneg_left (by linarith) hκ
  have e1 := le_abs_self (α * inner ℝ nN (gammaV G z nN v))
  have e2 := le_abs_self (α * inner ℝ nN (gammaV G z v' nN))
  rw [hX, hsplit]
  have hAB : ‖v‖ ^ 2 * (1 / A - 1 / B) = ‖v‖ ^ 2 / A - ‖v‖ ^ 2 / B := by ring
  nlinarith [hAB, hb1, hb2, hb3, e1, e2, hc, hF1, hF2]

/-! ## Cap geometry: the angle and the curvature gap -/

/-- `θ² = (‖p‖² − (‖z + p‖ − ‖z‖)²) / (‖z‖ ‖z + p‖)`, exactly. -/
theorem theta_sq_eq {z p : E3} (hz : z ≠ 0) (hzp : z + p ≠ 0) :
    theta z p ^ 2 = (‖p‖ ^ 2 - (‖z + p‖ - ‖z‖) ^ 2) / (‖z‖ * ‖z + p‖) := by
  have hA : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hB : 0 < ‖z + p‖ := norm_pos_iff.2 hzp
  have hpol : ‖p‖ ^ 2 = ‖z + p‖ ^ 2 - 2 * inner ℝ (z + p) z + ‖z‖ ^ 2 := by
    have := norm_sub_sq_real (z + p) z
    rwa [add_sub_cancel_left] at this
  rw [theta, norm_sub_sq_real, norm_unit hzp, norm_unit hz, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  rw [hpol]
  field_simp
  ring

/-- **The cap bounds.** On the cap, `‖z‖ ≥ r − η`, `θ² ≤ 2 d r (η + η₂)/((r − η)((1 + d) r − η))`,
and the curvature gap is `≤ d r / ((r − η)((1 + d) r − η))`. -/
theorem cap_bounds {r d η η₂ : ℝ} {z p : E3} (hd : 0 < d) (hr : η < r) (hη : 0 ≤ η)
    (hη₂ : 0 ≤ η₂) (hp : ‖p‖ = d * r) (h1 : (1 + d) * r - η ≤ ‖z + p‖) (h2 : ‖z‖ ≤ r + η₂) :
    z ≠ 0 ∧ z + p ≠ 0 ∧ r - η ≤ ‖z‖ ∧
      theta z p ^ 2 ≤ 2 * d * r * (η + η₂) / ((r - η) * ((1 + d) * r - η)) ∧
      1 / ‖z‖ - 1 / ‖z + p‖ ≤ d * r / ((r - η) * ((1 + d) * r - η)) := by
  have hr0 : 0 < r := lt_of_le_of_lt hη hr
  have hrη : 0 < r - η := by linarith
  have hs : 0 < (1 + d) * r - η := by nlinarith
  have hzp1 : ‖z + p‖ ≤ ‖z‖ + ‖p‖ := norm_add_le _ _
  have hzp2 : ‖z‖ ≤ ‖z + p‖ + ‖p‖ := by
    have := norm_sub_le (z + p) p; rwa [add_sub_cancel_right] at this
  have hA : r - η ≤ ‖z‖ := by nlinarith
  have hA0 : 0 < ‖z‖ := by linarith
  have hB0 : 0 < ‖z + p‖ := by linarith
  have hz : z ≠ 0 := norm_pos_iff.1 hA0
  have hzp : z + p ≠ 0 := norm_pos_iff.1 hB0
  have hden : (r - η) * ((1 + d) * r - η) ≤ ‖z‖ * ‖z + p‖ := mul_le_mul hA h1 hs.le hA0.le
  have hden0 : 0 < (r - η) * ((1 + d) * r - η) := mul_pos hrη hs
  refine ⟨hz, hzp, hA, ?_, ?_⟩
  · rw [theta_sq_eq hz hzp]
    have hnum : ‖p‖ ^ 2 - (‖z + p‖ - ‖z‖) ^ 2 ≤ 2 * d * r * (η + η₂) := by
      have f1 : ‖p‖ - ‖z + p‖ + ‖z‖ ≤ η + η₂ := by rw [hp]; linarith
      have f2 : 0 ≤ ‖p‖ - ‖z + p‖ + ‖z‖ := by linarith
      have f3 : ‖p‖ + ‖z + p‖ - ‖z‖ ≤ 2 * (d * r) := by rw [hp] at hzp1 ⊢; linarith
      have f4 : 0 ≤ ‖p‖ + ‖z + p‖ - ‖z‖ := by linarith
      have : ‖p‖ ^ 2 - (‖z + p‖ - ‖z‖) ^ 2 =
          (‖p‖ - ‖z + p‖ + ‖z‖) * (‖p‖ + ‖z + p‖ - ‖z‖) := by ring
      rw [this]
      calc (‖p‖ - ‖z + p‖ + ‖z‖) * (‖p‖ + ‖z + p‖ - ‖z‖) ≤ (η + η₂) * (2 * (d * r)) :=
            mul_le_mul f1 f3 f4 (by linarith)
        _ = 2 * d * r * (η + η₂) := by ring
    have hnn : 0 ≤ 2 * d * r * (η + η₂) := by positivity
    calc (‖p‖ ^ 2 - (‖z + p‖ - ‖z‖) ^ 2) / (‖z‖ * ‖z + p‖)
        ≤ 2 * d * r * (η + η₂) / (‖z‖ * ‖z + p‖) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 2 * d * r * (η + η₂) / ((r - η) * ((1 + d) * r - η)) :=
          div_le_div_of_nonneg_left hnn hden0 hden
  · have : 1 / ‖z‖ - 1 / ‖z + p‖ = (‖z + p‖ - ‖z‖) / (‖z‖ * ‖z + p‖) := by
      field_simp
    rw [this]
    have hnum : ‖z + p‖ - ‖z‖ ≤ d * r := by rw [hp] at hzp1; linarith
    calc (‖z + p‖ - ‖z‖) / (‖z‖ * ‖z + p‖) ≤ d * r / (‖z‖ * ‖z + p‖) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ d * r / ((r - η) * ((1 + d) * r - η)) :=
          div_le_div_of_nonneg_left (by positivity) hden0 hden

/-! ## The Christoffel vector bound `C_Γ` from the class constants -/

section ChrBound

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chrL dg gmat)
open MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D (abs_inv_apply_le dotProduct_gmat
  norm_sq_sum_smul_e norm_e)

/-- **`|Γ^m_{ij}(z)| ≤ 3 c_G⁻¹ (3/2) B`** from `|DG(z)| ≤ B` and `G(z) ≥ c_G` (the metric itself,
not a pull-back). -/
theorem abs_chr_G_le {G : Form3D} {z : E3} {B cG : ℝ} (hcG : 0 < cG) (_hB : 0 ≤ B)
    (hG1 : ∀ v x y, |fderiv ℝ G z v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖)
    (hGc : ∀ x, cG * ‖x‖ ^ 2 ≤ G z x x) (m i j : Fin 3) :
    |chr G z m i j| ≤ 3 * (cG⁻¹ * (3 / 2 * B)) := by
  have hdg : ∀ k a b, |dg G z k a b| ≤ B := fun k a b => by
    simpa [dg, norm_e] using hG1 (e k) (e a) (e b)
  have hchrL : ∀ l, |chrL G z l i j| ≤ 3 / 2 * B := by
    intro l
    simp only [chrL]
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    have := abs_add_three (dg G z i l j) (dg G z j l i) (-dg G z l i j)
    rw [abs_neg] at this
    have h := hdg i l j; have h' := hdg j l i; have h'' := hdg l i j
    calc |dg G z i l j + dg G z j l i - dg G z l i j|
        = |dg G z i l j + dg G z j l i + -dg G z l i j| := by ring_nf
      _ ≤ _ := this
      _ ≤ 3 / 2 * B * 2 := by linarith
  have hinv : ∀ l, |(gmat G z)⁻¹ m l| ≤ cG⁻¹ := by
    refine abs_inv_apply_le hcG (fun v => ?_) m
    rw [dotProduct_gmat, ← norm_sq_sum_smul_e v]
    exact hGc _
  simp only [chr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l, |(gmat G z)⁻¹ m l * chrL G z l i j|
      ≤ ∑ _l : Fin 3, cG⁻¹ * (3 / 2 * B) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hinv l) (hchrL l) (abs_nonneg _) (by positivity)
    _ = 3 * (cG⁻¹ * (3 / 2 * B)) := by simp

/-- **`‖Γ^G(a, b)‖ ≤ 27 X ‖a‖ ‖b‖`** from `|Γ^m_{ij}| ≤ X` (crude: each coordinate `≤ ‖·‖`). -/
theorem norm_gammaV_le {G : Form3D} {z : E3} {X : ℝ} (hX : ∀ m i j, |chr G z m i j| ≤ X)
    (a b : E3) : ‖gammaV G z a b‖ ≤ 27 * X * ‖a‖ * ‖b‖ := by
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX 0 0 0)
  have hc : ∀ m, |∑ i, ∑ j, chr G z m i j * a i * b j| ≤ 9 * X * ‖a‖ * ‖b‖ := by
    intro m
    have hij : ∀ i j, |chr G z m i j * a i * b j| ≤ X * ‖a‖ * ‖b‖ := by
      intro i j
      rw [abs_mul, abs_mul]
      have ha : |a i| ≤ ‖a‖ := by simpa using PiLp.norm_apply_le a i
      have hb : |b j| ≤ ‖b‖ := by simpa using PiLp.norm_apply_le b j
      exact mul_le_mul (mul_le_mul (hX m i j) ha (abs_nonneg _) hX0) hb (abs_nonneg _)
        (by positivity)
    calc |∑ i, ∑ j, chr G z m i j * a i * b j|
        ≤ ∑ i, ∑ j, |chr G z m i j * a i * b j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, X * ‖a‖ * ‖b‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
      _ = 9 * X * ‖a‖ * ‖b‖ := by simp; ring
  calc ‖gammaV G z a b‖ ≤ ∑ m, ‖(∑ i, ∑ j, chr G z m i j * a i * b j) • e m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m : Fin 3, 9 * X * ‖a‖ * ‖b‖ := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
        exact hc m
    _ = 27 * X * ‖a‖ * ‖b‖ := by simp; ring

/-- **`C_Γ` from the class at a collar point**: `‖Γ^G(a, b)‖ ≤ (243/2)(B/c_G) ‖a‖ ‖b‖`, from the
`C⁴` field (`m = 1`) and coercivity of `Mem` at `z ∈ Ucol`. -/
theorem norm_gammaV_le_class {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    {O : E3 ≃ₗᵢ[ℝ] E3} {r d : ℝ} {G : Form3D} {Ucol : Set E3} {xt : E3 → ℝ}
    (hm : K.Mem O r d G Ucol xt) {z : E3} (hz : z ∈ Ucol) (a b : E3) :
    ‖gammaV G z a b‖ ≤ 243 / 2 * (K.B / K.cG) * ‖a‖ * ‖b‖ := by
  have hD : ‖fderiv ℝ G z‖ ≤ K.B := by
    have := hm.c4 z hz 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  have hG1 : ∀ v x y, |fderiv ℝ G z v x y| ≤ K.B * ‖v‖ * ‖x‖ * ‖y‖ := by
    intro v x y
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ G z v x y‖ ≤ ‖fderiv ℝ G z v x‖ * ‖y‖ := (fderiv ℝ G z v x).le_opNorm y
      _ ≤ ‖fderiv ℝ G z v‖ * ‖x‖ * ‖y‖ := by
          gcongr; exact (fderiv ℝ G z v).le_opNorm x
      _ ≤ ‖fderiv ℝ G z‖ * ‖v‖ * ‖x‖ * ‖y‖ := by
          gcongr; exact (fderiv ℝ G z).le_opNorm v
      _ ≤ K.B * ‖v‖ * ‖x‖ * ‖y‖ := by gcongr
  have h := norm_gammaV_le (abs_chr_G_le K.cG_pos K.B_nonneg hG1 (hm.coercive z hz)) a b
  have : 27 * (3 * (K.cG⁻¹ * (3 / 2 * K.B))) = 243 / 2 * (K.B / K.cG) := by
    field_simp; ring
  rwa [this] at h

end ChrBound

/-! ## At a chart point: the bend lower bound -/

section Chart

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc pullMetric Ψ s₀ x₀ region norm_Ψ_add
  xc_eq norm_x₀ fderiv_xc)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (tanVec tanVec_apply bendForm_centre_eq_hess
  a1C a2C bC)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.HessPullback3D (hessG_pullMetric)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ} {G : Form3D}

/-- The angle bound `T₂ ≥ θ²` and the curvature-gap bound on the cap. -/
def capT2 (r d η η₂ : ℝ) : ℝ := 2 * d * r * (η + η₂) / ((r - η) * ((1 + d) * r - η))

def capGap (r d η : ℝ) : ℝ := d * r / ((r - η) * ((1 + d) * r - η))

/-- The margin `κ (1 − T₂) − gap − 3 C_Γ √T₂` (its `η → 0` limit is `κ − d/((1 + d) r)`). -/
def margin (κ CΓ r d η η₂ : ℝ) : ℝ :=
  κ * (1 - capT2 r d η η₂) - capGap r d η - 3 * CΓ * √(capT2 r d η η₂)

/-- `xc = X ∘ Ψ` with `X z = ‖z + d x₀‖ − s₀`. -/
lemma xc_eq_comp (hs : 0 < s₀ r d η) :
    xc r d η = (fun z => ‖z + d • x₀ O r‖ - s₀ r d η) ∘ Ψ O r d η := by
  funext w
  simp only [Function.comp, xc_eq (O := O) hs w, s₀]
  ring

/-- **The bend lower bound at a chart point.** At a point `c` of the region, with `z = Ψ c`, if
the level sets of `N = ‖·‖` are `κ`-convex at `z` and `‖Γ^G(a, b)‖ ≤ C_Γ ‖a‖ ‖b‖` at `z`, then for
every tangential direction `u = w₁ e₁ + w₂ e₂`,
`bend(w₁, w₂) ≥ ½ ‖DΨ_c u‖² · margin(κ, C_Γ, r, d, η, η₂)`. -/
theorem bend_ge (hs : 0 < s₀ r d η)
    (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G)
    {c : E3} (hc : c ∈ region O r d η η₂) (hd : 0 < d) (hηr : η < r) (hη : 0 ≤ η) (hη₂ : 0 ≤ η₂)
    {κ CΓ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ CΓ)
    (hconv : ∀ u, inner ℝ (Ψ O r d η c) u = 0 →
      κ * ‖u‖ ^ 2 ≤ hessG G (fun x : E3 => ‖x‖) (Ψ O r d η c) u u)
    (hΓ : ∀ a b, ‖gammaV G (Ψ O r d η c) a b‖ ≤ CΓ * ‖a‖ * ‖b‖) (w₁ w₂ : ℝ) :
    ‖fderiv ℝ (Ψ O r d η) c (tanVec w₁ w₂)‖ ^ 2 * margin κ CΓ r d η η₂ / 2 ≤
      bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) w₁ w₂ := by
  set z := Ψ O r d η c
  set p : E3 := d • x₀ O r
  set u := tanVec w₁ w₂
  set v := fderiv ℝ (Ψ O r d η) c u
  have hr0 : 0 < r := lt_of_le_of_lt hη hηr
  have hp : ‖p‖ = d * r := by
    simp only [p, norm_smul, norm_x₀ (O := O) hr0.le, Real.norm_of_nonneg hd.le]
  have hxc := xc_eq (O := O) hs c
  have h1 : (1 + d) * r - η ≤ ‖z + p‖ := by linarith [hc.1]
  have h2 : ‖z‖ ≤ r + η₂ := hc.2.le
  obtain ⟨hz, hzp, -, hT, hgap⟩ := cap_bounds hd hηr hη hη₂ hp h1 h2
  -- the tie and the pull-back
  have hX : ContDiffAt ℝ 2 (fun x : E3 => ‖x + p‖ - s₀ r d η) z :=
    ((contDiffAt_norm ℝ hzp).comp z (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
  have htie := bendForm_centre_eq_hess (O := O) (r := r) (d := d) (η := η) hG c w₁ w₂
  rw [xc_eq_comp (O := O) hs, hessG_pullMetric hs hG hX] at htie
  rw [htie]
  -- tangency
  have htan : inner ℝ (z + p) v = 0 := by
    have hd0 : fderiv ℝ (xc r d η) c u = 0 := by
      rw [fderiv_xc]; simp [u, tanVec_apply]
    rw [xc_eq_comp (O := O) hs, fderiv_comp c (hX.differentiableAt (by norm_num))
      ((MathlibExt.Analysis.Scattering.PolarCapScatChart3D.contDiff_Ψ (n := 1)).differentiable
        one_ne_zero c)] at hd0
    have := fderiv_X_apply p (s₀ r d η) hzp v
    simp only [ContinuousLinearMap.comp_apply] at hd0
    rw [hd0] at this
    exact (div_eq_zero_iff.1 this.symm).resolve_right (norm_ne_zero_iff.2 hzp)
  have hcmp := hess_compare G p (s₀ r d η) hz hzp htan hκ hC hconv hΓ
  -- monotonicity of the margin in `θ`
  have hθ0 : 0 ≤ theta z p := norm_nonneg _
  have hθle : theta z p ≤ √(capT2 r d η η₂) := Real.le_sqrt_of_sq_le hT
  have hM : margin κ CΓ r d η η₂ ≤
      κ * (1 - theta z p ^ 2) - (1 / ‖z‖ - 1 / ‖z + p‖) - 3 * CΓ * theta z p := by
    have hT' : theta z p ^ 2 ≤ capT2 r d η η₂ := hT
    have hgap' : 1 / ‖z‖ - 1 / ‖z + p‖ ≤ capGap r d η := hgap
    have e1 := mul_le_mul_of_nonneg_left hT' hκ
    have e2 := mul_le_mul_of_nonneg_left hθle (by positivity : (0 : ℝ) ≤ 3 * CΓ)
    simp only [margin]
    nlinarith
  have := mul_le_mul_of_nonneg_left hM (sq_nonneg ‖v‖)
  linarith

/-- One coordinate of `DΨ`: for `i = 1, 2`, `ρ u_i = S (a_i − w_i a₀)` with `a = O⁻¹ DΨ u`,
`S = √(1 + w₁² + w₂²)` (differentiate `q_i(Ψ w) = w_i q₀(Ψ w)`, `q = O⁻¹(· + d x₀)`). -/
lemma fderiv_Ψ_coord (w u : E3) {i : Fin 3} (hi : i ≠ 0) :
    u i * ρc r d η w = √(1 + w 1 ^ 2 + w 2 ^ 2) *
      ((O.symm (fderiv ℝ (Ψ O r d η) w u)) i -
        w i * (O.symm (fderiv ℝ (Ψ O r d η) w u)) 0) := by
  set S := √(1 + w 1 ^ 2 + w 2 ^ 2)
  have hS : 0 < S := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.sqrt_one_add_pos w
  set F : E3 → E3 := fun w' => O.symm (Ψ O r d η w' + d • x₀ O r)
  have hF : ∀ w', F w' = ρc r d η w' •
      MathlibExt.Analysis.Scattering.PolarCapScatChart3D.uhat w' := fun w' => by
    simp only [F]
    rw [MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ_add, map_smul,
      LinearIsometryEquiv.symm_apply_apply]
  have hid : (fun w' => F w' i) = fun w' => w' i * F w' 0 := by
    funext w'
    rw [hF]
    fin_cases i
    · exact absurd rfl hi
    all_goals simp [MathlibExt.Analysis.Scattering.PolarCapScatChart3D.uhat_apply]; ring
  set Lq : E3 →L[ℝ] E3 := (O.symm.toContinuousLinearEquiv : E3 →L[ℝ] E3)
  have hΨ : HasFDerivAt (Ψ O r d η) (fderiv ℝ (Ψ O r d η) w) w :=
    ((MathlibExt.Analysis.Scattering.PolarCapScatChart3D.contDiff_Ψ (n := 1)).differentiable
      one_ne_zero w).hasFDerivAt
  have hFd : HasFDerivAt F (Lq.comp (fderiv ℝ (Ψ O r d η) w)) w := by
    have := Lq.hasFDerivAt.comp w (hΨ.add_const (d • x₀ O r))
    exact this
  have hFk : ∀ k : Fin 3, HasFDerivAt (fun w' => F w' k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (Lq.comp (fderiv ℝ (Ψ O r d η) w))) w :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp w hFd
  have hR := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := w)).mul (hFk 0)
  have hR' : HasFDerivAt (fun w' => F w' i) ((EuclideanSpace.proj (𝕜 := ℝ) i w) •
      (EuclideanSpace.proj (𝕜 := ℝ) 0).comp (Lq.comp (fderiv ℝ (Ψ O r d η) w)) +
      F w 0 • EuclideanSpace.proj (𝕜 := ℝ) i) w := by
    rw [hid]; exact hR
  have hu := (hFk i).unique hR'
  have hval := congrArg (fun L : E3 →L[ℝ] ℝ => L u) hu
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, smul_eq_mul, Lq,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hval
  have hF0 : F w 0 = ρc r d η w * S⁻¹ := by
    rw [hF]; simp [MathlibExt.Analysis.Scattering.PolarCapScatChart3D.uhat_apply, S]
  have hval' : (O.symm (fderiv ℝ (Ψ O r d η) w u)) i =
      w i * (O.symm (fderiv ℝ (Ψ O r d η) w u)) 0 + F w 0 * u i := by
    simpa using hval
  rw [hF0] at hval'
  rw [hval']
  field_simp
  ring

/-- **`DΨ` on tangential vectors**: `ρ² |u|² ≤ (1 + |y|²)² ‖DΨ_w u‖²` for `u = u₁ e₁ + u₂ e₂`. At
`y = 0` this is `‖DΨ u‖ ≥ ρ |u|`; on the cap `|y|² = O(η)` (REVIEW_POSITIVITY addition). -/
theorem norm_fderiv_Ψ_tan_ge (w u : E3) :
    ρc r d η w ^ 2 * (u 1 ^ 2 + u 2 ^ 2) ≤
      (1 + w 1 ^ 2 + w 2 ^ 2) ^ 2 * ‖fderiv ℝ (Ψ O r d η) w u‖ ^ 2 := by
  set S := √(1 + w 1 ^ 2 + w 2 ^ 2)
  set a := O.symm (fderiv ℝ (Ψ O r d η) w u)
  have hS2 : S ^ 2 = 1 + w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
  have h1 := fderiv_Ψ_coord (O := O) (r := r) (d := d) (η := η) w u (i := 1) (by decide)
  have h2 := fderiv_Ψ_coord (O := O) (r := r) (d := d) (η := η) w u (i := 2) (by decide)
  have ha : ‖fderiv ℝ (Ψ O r d η) w u‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
    rw [← O.symm.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [a]
  rw [ha]
  have e1 : (u 1 * ρc r d η w) ^ 2 + (u 2 * ρc r d η w) ^ 2 =
      S ^ 2 * ((a 1 - w 1 * a 0) ^ 2 + (a 2 - w 2 * a 0) ^ 2) := by
    rw [h1, h2]; ring
  have hCS : (a 1 - w 1 * a 0) ^ 2 + (a 2 - w 2 * a 0) ^ 2 ≤
      (1 + w 1 ^ 2 + w 2 ^ 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by
    nlinarith [sq_nonneg (a 0 + w 1 * a 1 + w 2 * a 2), sq_nonneg (w 1 * a 2 - w 2 * a 1)]
  have : ρc r d η w ^ 2 * (u 1 ^ 2 + u 2 ^ 2) =
      S ^ 2 * ((a 1 - w 1 * a 0) ^ 2 + (a 2 - w 2 * a 0) ^ 2) := by rw [← e1]; ring
  rw [this, hS2]
  have hY : 0 ≤ 1 + w 1 ^ 2 + w 2 ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hCS hY]

/-- The box-uniform value of the lower bend bound: `ρ(c)² / (1 + |y_c|²)² · margin / 2`. At
`y_c = 0`, `η → 0` and under the d-ceiling `d/((1 + d) r) ≤ κ/2` it tends to `≥ ρ² κ / 4`. -/
def kappaBend (κ CΓ r d η η₂ : ℝ) (c : E3) : ℝ :=
  ρc r d η c ^ 2 / (1 + c 1 ^ 2 + c 2 ^ 2) ^ 2 * margin κ CΓ r d η η₂ / 2

/-- **The lower bend bound on the unit circle** (the positivity lemma, pointwise at `c`). -/
theorem bend_lower (hs : 0 < s₀ r d η)
    (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G)
    {c : E3} (hc : c ∈ region O r d η η₂) (hd : 0 < d) (hηr : η < r) (hη : 0 ≤ η) (hη₂ : 0 ≤ η₂)
    {κ CΓ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ CΓ)
    (hconv : ∀ u, inner ℝ (Ψ O r d η c) u = 0 →
      κ * ‖u‖ ^ 2 ≤ hessG G (fun x : E3 => ‖x‖) (Ψ O r d η c) u u)
    (hΓ : ∀ a b, ‖gammaV G (Ψ O r d η c) a b‖ ≤ CΓ * ‖a‖ * ‖b‖)
    (hM : 0 ≤ margin κ CΓ r d η η₂) (θ : ℝ) :
    kappaBend κ CΓ r d η η₂ c ≤
      bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) (Real.cos θ) (Real.sin θ) := by
  refine le_trans ?_ (bend_ge hs hG hc hd hηr hη hη₂ hκ hC hconv hΓ _ _)
  have hD := norm_fderiv_Ψ_tan_ge (O := O) (r := r) (d := d) (η := η) c (tanVec (Real.cos θ)
    (Real.sin θ))
  simp only [tanVec_apply] at hD
  norm_num at hD
  have hS : 0 < (1 + c 1 ^ 2 + c 2 ^ 2) ^ 2 := by positivity
  have hq : ρc r d η c ^ 2 / (1 + c 1 ^ 2 + c 2 ^ 2) ^ 2 ≤
      ‖fderiv ℝ (Ψ O r d η) c (tanVec (Real.cos θ) (Real.sin θ))‖ ^ 2 := by
    rw [div_le_iff₀ hS]; linarith
  have := mul_le_mul_of_nonneg_right hq hM
  simp only [kappaBend]
  linarith

/-- **Field 4 at a cap point, for the shell foliation `x̃ = ‖·‖`**: the level sets of `‖·‖` are
`κ_min c_G`-convex in the Euclidean form `hess_compare` takes. -/
theorem hconv_of_mem {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    {Ucol : Set E3} (hm : K.Mem O r d G Ucol (fun z : E3 => ‖z‖)) {z : E3} (hz : z ∈ Ucol)
    (hz0 : z ≠ 0) (u : E3) (hu : inner ℝ z u = 0) :
    K.κmin * K.cG * ‖u‖ ^ 2 ≤ hessG G (fun x : E3 => ‖x‖) z u u := by
  have hfd := (hasFDerivAt_norm' hz0).fderiv
  have h0 : fderiv ℝ (fun x : E3 => ‖x‖) z u = 0 := by
    rw [hfd]; simp [innerSL_apply_apply, hu]
  have h1 : ‖fderiv ℝ (fun x : E3 => ‖x‖) z‖ = 1 := by
    rw [hfd, norm_smul, innerSL_apply_norm, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  have hc := hm.convex z hz u h0
  rw [h1, mul_one] at hc
  have hcoer := hm.coercive z hz u
  have := mul_le_mul_of_nonneg_left hcoer K.κmin_pos.le
  linarith

open MeasureTheory in
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D hiding E3 in
open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D (dsCoef betaOf) in
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (dFr locErr) in
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (h1Const) in
open MathlibExt.Analysis.Scattering.GaugeOpLocal3D (gaugeA) in
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight) in
/-- **Step 3: `h1LocErr_of_lower` discharged by the positivity lemma**, with
`κ_min := kappaBend (κ_min c_G) C_Γ r d η η₂ c` (`= ρ(c)²/(1+|y_c|²)² · margin/2`, the `ρ²` value),
for a box of a cap in the class with the shell foliation, at an admitted height. Only the pointwise
Christoffel bound `C_Γ` at `Ψ c` and the margin sign are hypotheses. -/
theorem PolarBoxData.h1LocErr_of_class {η₂ : ℝ} {hs : 0 < s₀ r d η}
    {hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G}
    {c : E3} {L q σ X0 X1 Gφ Gψ : ℝ} {s φ ψ : E3 → ℝ}
    (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ)
    {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass} {Ucol : Set E3}
    (hm : K.Mem O r d G Ucol (fun z : E3 => ‖z‖)) (hη : η ∈ Set.Ioc 0 K.ηbar)
    (hc : c ∈ region O r d η (K.l₂ * η)) (hηr : η < r) {CΓ : ℝ} (hC : 0 ≤ CΓ)
    (hΓ : ∀ a b, ‖gammaV G (Ψ O r d η c) a b‖ ≤ CΓ * ‖a‖ * ‖b‖)
    (hM : 0 < margin (K.κmin * K.cG) CΓ r d η (K.l₂ * η)) (F : ℝ) (hF : 1 ≤ F)
    (u : Fin 6 → Lp (α := E3) ℂ 2 (volume : Measure E3)) :
    let g := pullMetric O r d η G
    let a₁ := a1C r d η g c
    let a₂ := a2C r d η g c
    let b := bC r d η g c
    let dE := cutE r d η O η₂ G hs hG ψ c
    let dc := cutC r d η O η₂ G hs hG F s ψ c
    let dΓ := cutΓ r d η O η₂ G hs hG ψ c
    let t := xc r d η c
    let eδ := 10 * t * L
    let cδ := 3 / 2 * |q| * t
    let γδ := gammaδ (ρc r d η c) t L X0 X1
    let δ := √2 * (eδ + cδ + γδ)
    let K₁ := √2 * ((6 * t + Gφ * eδ) + (3 / 2 * |q| * t ^ 2 + Gφ * cδ) +
        (gamma1 (ρc r d η c) t X0 X1 + Gφ * γδ))
    let κ_max := ρc r d η c * X0
    (∀ i, WInt (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ
      (locErr (one_pos.trans_le hF) a₁ a₂ b D.cutOff (dsCoef dE dc dΓ) (betaOf (dsCoef dE dc dΓ))
        u i))) ∧
    ∑ i, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ
      (locErr (one_pos.trans_le hF) a₁ a₂ b D.cutOff (dsCoef dE dc dΓ) (betaOf (dsCoef dE dc dΓ))
        u i)) ≤
      3 * (36 * h1Const (F / 4) (2 * Gφ * gaugeA F κ_max) * ∑ j, ‖u j‖ ^ 2 +
        6 * ((48 * (dFr F κ_max + δ) * ∑ j, ‖u j‖) ^ 2 *
          (δ ^ 2 + 3 * (δ + K₁ * (1 / F)) ^ 2 / 4)) +
        6 * ((48 * δ * ∑ j, ‖u j‖) ^ 2 * ((1 * dFr F κ_max) ^ 2 +
          3 * (1 * dFr F κ_max + Gφ * dFr F κ_max * (1 / F)) ^ 2 / 4))) := by
  have hκ0 : 0 ≤ K.κmin * K.cG := (mul_pos K.κmin_pos K.cG_pos).le
  have hη0 : 0 ≤ η := hη.1.le
  have hη₂ : 0 ≤ K.l₂ * η := mul_nonneg K.l₂_pos.le hη0
  have hz : Ψ O r d η c ∈ Ucol := hm.mem_of_region hη hc
  have hz0 : Ψ O r d η c ≠ 0 := by
    have hr0 : 0 < r := lt_of_le_of_lt hη0 hηr
    have hp : ‖d • x₀ O r‖ = d * r := by
      simp only [norm_smul, norm_x₀ (O := O) hr0.le, Real.norm_of_nonneg hm.d_pos.le]
    have hxc := xc_eq (O := O) hs c
    exact (cap_bounds hm.d_pos hηr hη0 hη₂ hp (by linarith [hc.1]) hc.2.le).1
  have hlow := bend_lower hs hG hc hm.d_pos hηr hη0 hη₂ hκ0 hC
    (hconv_of_mem hm hz hz0) hΓ hM.le
  have hκpos : 0 < kappaBend (K.κmin * K.cG) CΓ r d η (K.l₂ * η) c := by
    have hρ := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_pos hs c
    simp only [kappaBend]; positivity
  exact D.h1LocErr_of_lower (η₂ := η₂) (hs := hs) (hG := hG) F hF hκpos hlow u

end Chart

end MathlibExt.Analysis.Scattering.BendPositivity3D
