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

C3 (`margin_ge_of_le_etaCh`, `class_bend_inputs`): under the d-ceiling `DCeiling K`
(`dhi/((1+dhi) rlo) < κ_min c_G`), every admitted chart with `η ≤ etaChClass K` (class constants
only) has `margin ≥ (κ_min c_G − dhi/((1+dhi) rlo))/2 > 0`, so both hypotheses of
`h1LocErr_of_class` come from the class.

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

/-! ## C3: the η threshold from class constants alone

With the d-ceiling `dhi / ((1 + dhi) rlo) < κ` (C2), every chart with `rlo ≤ r`, `0 ≤ d ≤ dhi`
and `0 < η ≤ etaCh` has `margin ≥ (κ − dhi / ((1 + dhi) rlo)) / 2`. -/

section Threshold

/-- The ceiling gap `κ − dhi / ((1 + dhi) rlo)` (positive under C2). -/
def ceilGap (κ rlo dhi : ℝ) : ℝ := κ - dhi / ((1 + dhi) * rlo)

/-- The `T₂` slope: `T₂ ≤ capA rlo l₂ · η` once `η ≤ r / 2`. -/
def capA (rlo l₂ : ℝ) : ℝ := 8 * (1 + l₂) / rlo

/-- **The threshold `η_ch`**, a function of `κ, C_Γ, rlo, dhi, l₂` only. -/
def etaCh (κ CΓ rlo dhi l₂ : ℝ) : ℝ :=
  min (min (rlo / 2) (ceilGap κ rlo dhi / (6 * κ * capA rlo l₂)))
    (min (ceilGap κ rlo dhi * rlo ^ 2 / 24)
      ((ceilGap κ rlo dhi / (18 * (CΓ + 1))) ^ 2 / capA rlo l₂))

lemma etaCh_pos {κ CΓ rlo dhi l₂ : ℝ} (hκ : 0 < κ) (hCΓ : 0 ≤ CΓ) (hrlo : 0 < rlo)
    (hl₂ : 0 ≤ l₂) (hceil : dhi / ((1 + dhi) * rlo) < κ) : 0 < etaCh κ CΓ rlo dhi l₂ := by
  have hδ : 0 < ceilGap κ rlo dhi := sub_pos.2 hceil
  have hA : 0 < capA rlo l₂ := by unfold capA; positivity
  unfold etaCh
  refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) ?_)
  have : 0 < CΓ + 1 := by linarith
  positivity

/-- The gap at `η = 0` is below the ceiling: `d / ((1 + d) r) ≤ dhi / ((1 + dhi) rlo)`. -/
lemma gap0_le {r d rlo dhi : ℝ} (hrlo : 0 < rlo) (hr : rlo ≤ r) (hd : 0 ≤ d) (hdhi : d ≤ dhi) :
    d / ((1 + d) * r) ≤ dhi / ((1 + dhi) * rlo) := by
  have hr0 : 0 < r := lt_of_lt_of_le hrlo hr
  have hd1 : 0 < 1 + d := by linarith
  have hdhi1 : 0 < 1 + dhi := by linarith
  rw [div_le_div_iff₀ (mul_pos hd1 hr0) (mul_pos hdhi1 hrlo)]
  have h1 : d * (1 + dhi) ≤ dhi * (1 + d) := by nlinarith
  have h2 : d * ((1 + dhi) * rlo) ≤ d * ((1 + dhi) * r) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hd
  calc d * ((1 + dhi) * rlo) ≤ d * (1 + dhi) * r := by nlinarith
    _ ≤ dhi * (1 + d) * r := mul_le_mul_of_nonneg_right h1 hr0.le
    _ = dhi * ((1 + d) * r) := by ring

/-- `capGap ≤ d / ((1 + d) r) + 4 η / r²` for `0 ≤ η ≤ r / 2`. -/
lemma capGap_le {r d η : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hη : 0 ≤ η) (hη2 : η ≤ r / 2) :
    capGap r d η ≤ d / ((1 + d) * r) + 4 * η / r ^ 2 := by
  unfold capGap
  have h1 : r / 2 ≤ r - η := by linarith
  have h2 : (1 + d) * r / 2 ≤ (1 + d) * r - η := by nlinarith
  have hp1 : 0 < r - η := by linarith
  have hp2 : 0 < (1 + d) * r - η := by nlinarith
  have hden : 0 < (r - η) * ((1 + d) * r - η) := mul_pos hp1 hp2
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hden (by positivity)]
  have hlow : r / 2 * ((1 + d) * r / 2) ≤ (r - η) * ((1 + d) * r - η) :=
    mul_le_mul h1 h2 (by positivity) hp1.le
  set P := (r - η) * ((1 + d) * r - η) with hP
  have hPe : P = (1 + d) * r ^ 2 - (2 + d) * r * η + η ^ 2 := by rw [hP]; ring
  have f1 : 0 ≤ η * (1 + d) * r * (P - (1 + d) * r ^ 2 / 4) := by
    have : 0 ≤ P - (1 + d) * r ^ 2 / 4 := by nlinarith
    positivity
  have f2 : 0 ≤ η * r ^ 3 := by positivity
  have f3 : 0 ≤ d * r ^ 2 * η ^ 2 := by positivity
  have hgoal : d * r * ((1 + d) * r * r ^ 2) ≤ (d * r ^ 2 + (1 + d) * r * (4 * η)) * P := by
    have e : (d * r ^ 2 + (1 + d) * r * (4 * η)) * P - d * r * ((1 + d) * r * r ^ 2) =
        4 * (η * (1 + d) * r * (P - (1 + d) * r ^ 2 / 4)) + η * r ^ 3 + d * r ^ 2 * η ^ 2 := by
      rw [hPe]; ring
    nlinarith
  linarith [hgoal]

/-- `T₂ ≤ capA rlo l₂ · η` for `0 ≤ η ≤ r / 2`, `η₂ = l₂ η`. -/
lemma capT2_le {r d η rlo l₂ : ℝ} (hrlo : 0 < rlo) (hr : rlo ≤ r) (hd : 0 ≤ d) (hl₂ : 0 ≤ l₂)
    (hη : 0 ≤ η) (hη2 : η ≤ r / 2) : capT2 r d η (l₂ * η) ≤ capA rlo l₂ * η := by
  have hr0 : 0 < r := lt_of_lt_of_le hrlo hr
  unfold capT2 capA
  have h1 : r / 2 ≤ r - η := by linarith
  have h2 : (1 + d) * r / 2 ≤ (1 + d) * r - η := by nlinarith
  have hp1 : 0 < r - η := by linarith
  have hp2 : 0 < (1 + d) * r - η := by nlinarith
  have hlow : r / 2 * ((1 + d) * r / 2) ≤ (r - η) * ((1 + d) * r - η) :=
    mul_le_mul h1 h2 (by positivity) hp1.le
  rw [div_le_iff₀ (mul_pos hp1 hp2)]
  have hnum : 0 ≤ (1 + l₂) * η := by positivity
  have key : 2 * d * r * (η + l₂ * η) * rlo ≤ 8 * (1 + l₂) * η * (r / 2 * ((1 + d) * r / 2)) := by
    have : 2 * d * r * (η + l₂ * η) * rlo = 2 * (d * rlo) * r * ((1 + l₂) * η) := by ring
    rw [this]
    have hdr : d * rlo ≤ (1 + d) * r := by nlinarith
    have : 8 * (1 + l₂) * η * (r / 2 * ((1 + d) * r / 2)) =
        2 * ((1 + d) * r) * r * ((1 + l₂) * η) := by
      ring
    rw [this]
    gcongr
  have : 8 * (1 + l₂) / rlo * η * ((r - η) * ((1 + d) * r - η)) ≥
      8 * (1 + l₂) / rlo * η * (r / 2 * ((1 + d) * r / 2)) := by
    gcongr
  have hdiv : 2 * d * r * (η + l₂ * η) ≤ 8 * (1 + l₂) / rlo * η * (r / 2 * ((1 + d) * r / 2)) := by
    rw [show 8 * (1 + l₂) / rlo * η * (r / 2 * ((1 + d) * r / 2)) =
      (8 * (1 + l₂) * η * (r / 2 * ((1 + d) * r / 2))) / rlo by ring, le_div_iff₀ hrlo]
    exact key
  linarith

/-- **C3: the η threshold.** Under the d-ceiling, every chart with `rlo ≤ r`, `0 ≤ d ≤ dhi` and
`0 < η ≤ etaCh κ C_Γ rlo dhi l₂` has `margin κ C_Γ r d η (l₂ η) ≥ (κ − dhi/((1 + dhi) rlo)) / 2`. -/
theorem margin_ge_of_le_etaCh {κ CΓ r d η rlo dhi l₂ : ℝ} (hκ : 0 < κ) (hCΓ : 0 ≤ CΓ)
    (hrlo : 0 < rlo) (hr : rlo ≤ r) (hd : 0 ≤ d) (hdhi : d ≤ dhi) (hl₂ : 0 ≤ l₂)
    (hceil : dhi / ((1 + dhi) * rlo) < κ) (hη : 0 ≤ η) (hηc : η ≤ etaCh κ CΓ rlo dhi l₂) :
    ceilGap κ rlo dhi / 2 ≤ margin κ CΓ r d η (l₂ * η) := by
  set δ := ceilGap κ rlo dhi with hδdef
  have hδ : 0 < δ := sub_pos.2 hceil
  have hA : 0 < capA rlo l₂ := by unfold capA; positivity
  have hr0 : 0 < r := lt_of_lt_of_le hrlo hr
  have e1 : η ≤ rlo / 2 := hηc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ δ / (6 * κ * capA rlo l₂) := hηc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ δ * rlo ^ 2 / 24 := hηc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ (δ / (18 * (CΓ + 1))) ^ 2 / capA rlo l₂ :=
    hηc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη2 : η ≤ r / 2 := by linarith
  have hT := capT2_le hrlo hr hd hl₂ hη hη2
  have hT0 : 0 ≤ capT2 r d η (l₂ * η) := by
    unfold capT2
    have hp1 : 0 < r - η := by linarith
    have hp2 : 0 < (1 + d) * r - η := by nlinarith
    positivity
  have hG := capGap_le hr0 hd hη hη2
  have hg0 := gap0_le hrlo hr hd hdhi
  -- κ T₂ ≤ δ/6
  have t1 : κ * capT2 r d η (l₂ * η) ≤ δ / 6 := by
    have : κ * (capA rlo l₂ * η) ≤ δ / 6 := by
      rw [le_div_iff₀ (by positivity)] at e2
      nlinarith
    nlinarith
  -- 4η/r² ≤ δ/6
  have t2 : 4 * η / r ^ 2 ≤ δ / 6 := by
    rw [div_le_iff₀ (by positivity)]
    have : rlo ^ 2 ≤ r ^ 2 := by gcongr
    have h24 : 24 * η ≤ δ * rlo ^ 2 := by linarith [(le_div_iff₀ (by norm_num : (0:ℝ) < 24)).1 e3]
    nlinarith
  -- 3 C_Γ √T₂ ≤ δ/6
  have t3 : 3 * CΓ * √(capT2 r d η (l₂ * η)) ≤ δ / 6 := by
    have hc1 : 0 < CΓ + 1 := by linarith
    have hAη : capA rlo l₂ * η ≤ (δ / (18 * (CΓ + 1))) ^ 2 := by
      rw [le_div_iff₀ hA] at e4; linarith
    have hs : √(capT2 r d η (l₂ * η)) ≤ δ / (18 * (CΓ + 1)) := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith
    have hs0 : 0 ≤ √(capT2 r d η (l₂ * η)) := Real.sqrt_nonneg _
    calc 3 * CΓ * √(capT2 r d η (l₂ * η)) ≤ 3 * (CΓ + 1) * √(capT2 r d η (l₂ * η)) := by
          gcongr; linarith
      _ ≤ 3 * (CΓ + 1) * (δ / (18 * (CΓ + 1))) := by gcongr
      _ = δ / 6 := by field_simp; ring
  unfold margin
  have : δ = κ - dhi / ((1 + dhi) * rlo) := rfl
  nlinarith

/-- C3 in the positive form `h1LocErr_of_class` takes (`hM`). -/
theorem margin_pos_of_le_etaCh {κ CΓ r d η rlo dhi l₂ : ℝ} (hκ : 0 < κ) (hCΓ : 0 ≤ CΓ)
    (hrlo : 0 < rlo) (hr : rlo ≤ r) (hd : 0 ≤ d) (hdhi : d ≤ dhi) (hl₂ : 0 ≤ l₂)
    (hceil : dhi / ((1 + dhi) * rlo) < κ) (hη : 0 ≤ η) (hηc : η ≤ etaCh κ CΓ rlo dhi l₂) :
    0 < margin κ CΓ r d η (l₂ * η) :=
  lt_of_lt_of_le (half_pos (sub_pos.2 hceil))
    (margin_ge_of_le_etaCh hκ hCΓ hrlo hr hd hdhi hl₂ hceil hη hηc)

/-- The class Christoffel constant `C_Γ = (243/2) B / c_G` (`norm_gammaV_le_class`). -/
def cGammaClass (K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass) : ℝ :=
  243 / 2 * (K.B / K.cG)

/-- The class threshold `η_ch(K) = etaCh (κ_min c_G) C_Γ rlo dhi l₂`: class constants only. -/
def etaChClass (K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass) : ℝ :=
  etaCh (K.κmin * K.cG) (cGammaClass K) K.rlo K.dhi K.l₂

/-- The d-ceiling (C2) as a class-level proposition: `dhi / ((1 + dhi) rlo) < κ_min c_G`. -/
def DCeiling (K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass) : Prop :=
  K.dhi / ((1 + K.dhi) * K.rlo) < K.κmin * K.cG

lemma etaChClass_pos {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    (hK : DCeiling K) : 0 < etaChClass K :=
  etaCh_pos (mul_pos K.κmin_pos K.cG_pos)
    (by unfold cGammaClass; have := K.B_nonneg; have := K.cG_pos; positivity) K.rlo_pos
    K.l₂_pos.le hK

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Ψ region) in
/-- **The two hypotheses of `h1LocErr_of_class` from the class alone** (C1 + C3): under the
d-ceiling and `η ≤ η_ch(K)`, the Christoffel bound at `Ψ c` holds with `C_Γ = cGammaClass K`, and
`margin ≥ (κ_min c_G − dhi/((1+dhi) rlo)) / 2 > 0`. -/
theorem class_bend_inputs {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} {G : Form3D} {Ucol : Set E3}
    (hm : K.Mem O r d G Ucol (fun z : E3 => ‖z‖)) (hη : η ∈ Set.Ioc 0 K.ηbar) {c : E3}
    (hc : c ∈ region O r d η (K.l₂ * η)) (hK : DCeiling K) (hηc : η ≤ etaChClass K) :
    0 ≤ cGammaClass K ∧
    (∀ a b, ‖gammaV G (Ψ O r d η c) a b‖ ≤ cGammaClass K * ‖a‖ * ‖b‖) ∧
    ceilGap (K.κmin * K.cG) K.rlo K.dhi / 2 ≤
      margin (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) ∧
    0 < margin (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) := by
  have hC : 0 ≤ cGammaClass K := by
    unfold cGammaClass; have := K.B_nonneg; have := K.cG_pos; positivity
  have hz : Ψ O r d η c ∈ Ucol := hm.mem_of_region hη hc
  have hκ := mul_pos K.κmin_pos K.cG_pos
  have hd0 : 0 ≤ d := (K.dlo_pos.trans_le hm.d_mem.1).le
  have hge := margin_ge_of_le_etaCh hκ hC K.rlo_pos hm.rr_mem.1 hd0 hm.d_mem.2 K.l₂_pos.le hK
    hη.1.le hηc
  exact ⟨hC, fun a b => norm_gammaV_le_class hm hz a b, hge,
    lt_of_lt_of_le (half_pos (sub_pos.2 hK)) hge⟩

end Threshold

/-! ## The uniform bend floor on the region (for the box family and the K2B W′ factor)

On the region, `ρ ≥ s₀` and, once `η ≤ etaY`, `|y|² ≤ 1`, so `kappaBend ≥ s₀² · margin / 8`. -/

section Floor

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc Ψ s₀ x₀ region uhat lift ρc_eq
  uhat_apply lift_apply_zero norm_uhat norm_x₀ sqrt_one_add_pos)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-- The lateral threshold: `η ≤ etaY` keeps the region inside `|y| ≤ 1`. -/
def etaY (rlo dlo l₂ : ℝ) : ℝ := min (rlo / 4) (dlo * rlo / (2 * (3 + 2 * l₂ + l₂ ^ 2)))

lemma etaY_pos {rlo dlo l₂ : ℝ} (hrlo : 0 < rlo) (hdlo : 0 < dlo) (hl₂ : 0 ≤ l₂) :
    0 < etaY rlo dlo l₂ := by
  unfold etaY; exact lt_min (by positivity) (by positivity)

/-- `ρ > s₀` on the region. -/
lemma s₀_lt_ρc {η₂ : ℝ} {w : E3} (hw : w ∈ region O r d η η₂) : s₀ r d η < ρc r d η w := by
  rw [ρc_eq]; linarith [hw.1]

/-- `‖Ψ w‖² = ρ² − 2 d r ρ û₀ + d² r²`. -/
lemma norm_Ψ_sq (hr : 0 ≤ r) (w : E3) :
    ‖Ψ O r d η w‖ ^ 2 = ρc r d η w ^ 2 - 2 * d * r * ρc r d η w * uhat w 0 + d ^ 2 * r ^ 2 := by
  have hΨ : Ψ O r d η w = ρc r d η w • O (uhat w) - d • x₀ O r := by
    simp [MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ, sub_eq_add_neg, add_comm]
  have hinner : inner ℝ (O (uhat w)) (x₀ O r) = r * uhat w 0 := by
    rw [MathlibExt.Analysis.Scattering.PolarCapScatChart3D.x₀, inner_smul_right,
      LinearIsometryEquiv.inner_map_map]
    congr 1
    simp [MathlibExt.Analysis.Scattering.PolarCapScatChart3D.e, EuclideanSpace.inner_single_right]
  rw [hΨ, norm_sub_sq_real, inner_smul_left, inner_smul_right, hinner, norm_smul, norm_smul,
    O.norm_map, norm_uhat, norm_x₀ (O := O) hr, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [RCLike.conj_to_real, mul_one]
  simp only [mul_pow, sq_abs]
  ring

/-- The polar direction stays close to the axis: `û₀ > 3/4` on the region for `η ≤ etaY`. -/
theorem uhat_zero_gt {rlo dlo l₂ : ℝ} (hrlo : 0 < rlo) (hr : rlo ≤ r) (hdlo : 0 < dlo)
    (hd : dlo ≤ d) (hd1 : d ≤ 1) (hl₂ : 0 ≤ l₂) (hη : 0 ≤ η) (hηY : η ≤ etaY rlo dlo l₂)
    {w : E3} (hw : w ∈ region O r d η (l₂ * η)) : 3 / 4 < uhat w 0 := by
  have hr0 : 0 < r := lt_of_lt_of_le hrlo hr
  have hd0 : 0 < d := lt_of_lt_of_le hdlo hd
  have e1 : η ≤ rlo / 4 := hηY.trans (min_le_left _ _)
  have e2 : η ≤ dlo * rlo / (2 * (3 + 2 * l₂ + l₂ ^ 2)) := hηY.trans (min_le_right _ _)
  set ρ := ρc r d η w with hρ
  set S := s₀ r d η with hS
  have hSdef : S = (1 + d) * r - η := rfl
  have hρS : S < ρ := s₀_lt_ρc hw
  set u := uhat w 0 with hu
  have hN := norm_Ψ_sq (O := O) (d := d) (η := η) hr0.le w
  have hlt : ‖Ψ O r d η w‖ < r + l₂ * η := hw.2
  have hsq : ‖Ψ O r d η w‖ ^ 2 < (r + l₂ * η) ^ 2 := by
    have := norm_nonneg (Ψ O r d η w); nlinarith
  -- E(ρ) ≥ (3/2) d r ρ
  have hcond : η * (3 + 2 * l₂ + l₂ ^ 2) ≤ d * r / 2 := by
    rw [le_div_iff₀ (by positivity)] at e2
    have : dlo * rlo ≤ d * r := mul_le_mul hd hr hrlo.le hd0.le
    nlinarith
  have hηr : η ≤ r := by linarith
  have hES : 3 / 2 * d * r * S ≤ S ^ 2 + d ^ 2 * r ^ 2 - (r + l₂ * η) ^ 2 := by
    have hid : S ^ 2 + d ^ 2 * r ^ 2 - (r + l₂ * η) ^ 2 - 3 / 2 * d * r * S =
        d * (1 + d) * r ^ 2 / 2 - η * r * (2 + d / 2 + 2 * l₂) + η ^ 2 * (1 - l₂ ^ 2) := by
      rw [hSdef]; ring
    have h1 : η ^ 2 * l₂ ^ 2 ≤ η * r * l₂ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hηr (mul_nonneg hη (sq_nonneg l₂))
      calc η ^ 2 * l₂ ^ 2 = η * (η * l₂ ^ 2) := by ring
        _ ≤ r * (η * l₂ ^ 2) := by
          exact mul_le_mul_of_nonneg_right hηr (mul_nonneg hη (sq_nonneg l₂))
        _ = η * r * l₂ ^ 2 := by ring
    have A1 : d * r ^ 2 / 2 ≤ d * (1 + d) * r ^ 2 / 2 := by
      have : 0 ≤ d ^ 2 * r ^ 2 := by positivity
      nlinarith
    have A2 : η * r * (2 + d / 2 + 2 * l₂) ≤ η * r * (3 + 2 * l₂) := by
      have : 0 ≤ η * r := mul_nonneg hη hr0.le
      nlinarith
    have A3 : 0 ≤ η ^ 2 := sq_nonneg η
    have A5 : r * (η * (3 + 2 * l₂ + l₂ ^ 2)) ≤ r * (d * r / 2) :=
      mul_le_mul_of_nonneg_left hcond hr0.le
    nlinarith
  have hS' : S = r + d * r - η := by rw [hSdef]; ring
  have hdr0 : 0 ≤ d * r := mul_nonneg hd0.le hr0.le
  have hmono : S ^ 2 + d ^ 2 * r ^ 2 - (r + l₂ * η) ^ 2 - 3 / 2 * d * r * S ≤
      ρ ^ 2 + d ^ 2 * r ^ 2 - (r + l₂ * η) ^ 2 - 3 / 2 * d * r * ρ := by
    have h3 : 3 / 2 * (d * r) ≤ ρ + S := by linarith
    have hfac : (ρ ^ 2 + d ^ 2 * r ^ 2 - (r + l₂ * η) ^ 2 - 3 / 2 * d * r * ρ) -
        (S ^ 2 + d ^ 2 * r ^ 2 - (r + l₂ * η) ^ 2 - 3 / 2 * d * r * S) =
        (ρ - S) * (ρ + S - 3 / 2 * (d * r)) := by ring
    have : 0 ≤ (ρ - S) * (ρ + S - 3 / 2 * (d * r)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hE : 3 / 2 * d * r * ρ ≤ ρ ^ 2 + d ^ 2 * r ^ 2 - (r + l₂ * η) ^ 2 := by linarith
  -- so 2 d r ρ u > (3/2) d r ρ, u > 3/4
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by linarith) hρS
  have hdrρ : 0 < d * r * ρ := by positivity
  have h2 : 3 / 2 * (d * r * ρ) < 2 * (d * r * ρ * u) := by
    rw [hN] at hsq
    have e : 2 * d * r * ρ * u = 2 * (d * r * ρ * u) := by ring
    have e' : 3 / 2 * d * r * ρ = 3 / 2 * (d * r * ρ) := by ring
    linarith
  have hu34 : 3 / 4 < u := by
    by_contra hle
    have := mul_le_mul_of_nonneg_left (not_lt.1 hle) hdrρ.le
    linarith
  exact hu34

/-- `û₀ = (1 + |y|²)^{-1/2}` squared: `û₀² (1 + |y|²) = 1`. -/
lemma uhat_zero_sq_mul (w : E3) : uhat w 0 ^ 2 * (1 + w 1 ^ 2 + w 2 ^ 2) = 1 := by
  rw [uhat_apply, lift_apply_zero, mul_one, inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

/-- **The region is laterally thin**: for `η ≤ etaY`, every region point has `|y|² ≤ 1`. -/
theorem lat_le_one {rlo dlo l₂ : ℝ} (hrlo : 0 < rlo) (hr : rlo ≤ r) (hdlo : 0 < dlo)
    (hd : dlo ≤ d) (hd1 : d ≤ 1) (hl₂ : 0 ≤ l₂) (hη : 0 ≤ η) (hηY : η ≤ etaY rlo dlo l₂)
    {w : E3} (hw : w ∈ region O r d η (l₂ * η)) : w 1 ^ 2 + w 2 ^ 2 ≤ 1 := by
  have hu34 := uhat_zero_gt hrlo hr hdlo hd hd1 hl₂ hη hηY hw
  have h := uhat_zero_sq_mul w
  have : (3 / 4 : ℝ) ^ 2 < uhat w 0 ^ 2 := pow_lt_pow_left₀ hu34 (by norm_num) (by norm_num)
  nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]

/-- `‖Ψ‖² = (ρ − d r)² + 2 d r ρ (1 − û₀)`. -/
lemma norm_Ψ_sq' (hr : 0 ≤ r) (w : E3) : ‖Ψ O r d η w‖ ^ 2 =
    (ρc r d η w - d * r) ^ 2 + 2 * d * r * ρc r d η w * (1 - uhat w 0) := by
  rw [norm_Ψ_sq hr]; ring

/-- **`1 − û₀ = O(η)` on the region**: `2 d r ρ (1 − û₀) < (η + η₂)(2r + η₂)`. -/
theorem one_sub_uhat_lt {η₂ : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hηr : η ≤ r)
    (hη₂ : 0 ≤ η₂) {w : E3} (hw : w ∈ region O r d η η₂) :
    2 * d * r * ρc r d η w * (1 - uhat w 0) < (η + η₂) * (2 * r + η₂) := by
  have hN := norm_Ψ_sq' (O := O) (d := d) (η := η) hr.le w
  have hlt : ‖Ψ O r d η w‖ < r + η₂ := hw.2
  have hsq : ‖Ψ O r d η w‖ ^ 2 < (r + η₂) ^ 2 := by
    have := norm_nonneg (Ψ O r d η w); nlinarith
  have hρ := s₀_lt_ρc hw
  have hS : s₀ r d η = (1 + d) * r - η := rfl
  have h1 : r - η ≤ ρc r d η w - d * r := by linarith
  have h2 : (r - η) ^ 2 ≤ (ρc r d η w - d * r) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (r + η₂) ^ 2 - (r - η) ^ 2 ≤ (η + η₂) * (2 * r + η₂) := by nlinarith
  linarith

/-- **`|y|² = O(η)`**: `|y|² ≤ (32/9)(1 − û₀)` once `û₀ > 3/4`. -/
theorem lat_sq_le_of_uhat {w : E3} (hu : 3 / 4 < uhat w 0) :
    w 1 ^ 2 + w 2 ^ 2 ≤ 32 / 9 * (1 - uhat w 0) := by
  have h := uhat_zero_sq_mul w
  set u := uhat w 0
  set Y := w 1 ^ 2 + w 2 ^ 2
  have hY : 0 ≤ Y := by positivity
  have hu1 : u ≤ 1 := by nlinarith
  -- u² Y = 1 − u² = (1 − u)(1 + u) ≤ 2 (1 − u), and u² > 9/16
  have e : u ^ 2 * Y = (1 - u) * (1 + u) := by nlinarith
  have h916 : 9 / 16 * Y ≤ u ^ 2 * Y := by
    have : (9 / 16 : ℝ) ≤ u ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hY
  nlinarith

/-- **The uniform floor of `kappaBend`**: on the region, for `η ≤ etaY` and `0 ≤ margin`,
`kappaBend ≥ s₀² · margin / 8`. -/
theorem kappaBend_ge_floor {rlo dlo l₂ κ CΓ : ℝ} (hrlo : 0 < rlo) (hr : rlo ≤ r)
    (hdlo : 0 < dlo) (hd : dlo ≤ d) (hd1 : d ≤ 1) (hl₂ : 0 ≤ l₂) (hη : 0 ≤ η)
    (hηY : η ≤ etaY rlo dlo l₂) (hs : 0 < s₀ r d η) {c : E3} (hc : c ∈ region O r d η (l₂ * η))
    (hM : 0 ≤ margin κ CΓ r d η (l₂ * η)) :
    s₀ r d η ^ 2 * margin κ CΓ r d η (l₂ * η) / 8 ≤ kappaBend κ CΓ r d η (l₂ * η) c := by
  have hY := lat_le_one hrlo hr hdlo hd hd1 hl₂ hη hηY hc
  have hρ := s₀_lt_ρc hc
  have hq : (1 + c 1 ^ 2 + c 2 ^ 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
  have hq0 : 0 < (1 + c 1 ^ 2 + c 2 ^ 2) ^ 2 := by positivity
  unfold kappaBend
  have hρ2 : s₀ r d η ^ 2 ≤ ρc r d η c ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div, div_div]
  rw [le_div_iff₀ (by positivity)]
  have : s₀ r d η ^ 2 * margin κ CΓ r d η (l₂ * η) / 8 * ((1 + c 1 ^ 2 + c 2 ^ 2) ^ 2 * 2) ≤
      s₀ r d η ^ 2 * margin κ CΓ r d η (l₂ * η) := by
    have h0 : 0 ≤ s₀ r d η ^ 2 * margin κ CΓ r d η (l₂ * η) := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hρ2 hM]

/-- `ρ ≤ r + η₂ + d r` on the region (`‖Ψ + d x₀‖ = ρ`, `‖Ψ‖ < r + η₂`, `‖x₀‖ = r`). -/
lemma ρc_le_of_region (hr : 0 ≤ r) (hd : 0 ≤ d) (hs : 0 < s₀ r d η) {η₂ : ℝ} {w : E3}
    (hw : w ∈ region O r d η η₂) : ρc r d η w ≤ r + η₂ + d * r := by
  have h := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.norm_Ψ_add (O := O) hs w
  have ht := norm_add_le (Ψ O r d η w) (d • x₀ O r)
  rw [h, norm_smul, norm_x₀ (O := O) hr, Real.norm_of_nonneg hd] at ht
  linarith [hw.2]

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (PolarBoxData a1C a2C bC zero_mem_boxSet
  polarBox_at_zero) in
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (pullMetric ρc_pos) in
/-- **The coefficient bound `A`** (K2B W′): `|a₁| + |a₂| + |b| ≤ (3/2) ρ_j X0` at the centre. -/
theorem coef_le {G : Form3D} {c : E3} {L q σ X0 X1 Gφ Gψ : ℝ} {s φ ψ : E3 → ℝ}
    (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ) (hs : 0 < s₀ r d η) :
    |a1C r d η (pullMetric O r d η G) c| + |a2C r d η (pullMetric O r d η G) c| +
      |bC r d η (pullMetric O r d η G) c| ≤ 3 / 2 * (ρc r d η c * X0) := by
  have h0 := zero_mem_boxSet D.box.L_nonneg
  have hc : ∀ i j, |MathlibExt.Analysis.Scattering.PolarCapScatChart3D.chr
      (pullMetric O r d η G) c 0 i j| ≤ X0 := fun i j => by
    have := D.chr0 0 h0 0 i j; rwa [polarBox_at_zero] at this
  have hρ := ρc_pos hs c
  simp only [a1C, a2C, bC, abs_div, abs_neg, abs_mul, abs_of_pos hρ, abs_two]
  have h1 := mul_le_mul_of_nonneg_left (hc 1 1) hρ.le
  have h2 := mul_le_mul_of_nonneg_left (hc 2 2) hρ.le
  have h3 := mul_le_mul_of_nonneg_left (hc 1 2) hρ.le
  linarith

/-- **The class bend floor** `m = rlo² g / 16` (`g` = the d-ceiling gap): for an admitted chart with
`η ≤ min (etaChClass K) (etaY rlo dlo l₂)`, every region point `c` has `m ≤ kappaBend`. -/
theorem class_bend_floor {K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass}
    {G : Form3D} {Ucol : Set E3}
    (hm : K.Mem O r d G Ucol (fun z : E3 => ‖z‖)) (hη : η ∈ Set.Ioc 0 K.ηbar) {c : E3}
    (hc : c ∈ region O r d η (K.l₂ * η)) (hK : DCeiling K) (hηc : η ≤ etaChClass K)
    (hηY : η ≤ etaY K.rlo K.dlo K.l₂) (hs : 0 < s₀ r d η) :
    K.rlo ^ 2 * ceilGap (K.κmin * K.cG) K.rlo K.dhi / 16 ≤
      kappaBend (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) c := by
  obtain ⟨-, -, hge, hpos⟩ := class_bend_inputs hm hη hc hK hηc
  have hr := hm.rr_mem.1
  have hd := hm.d_mem
  have hd1 : d ≤ 1 := hd.2.trans K.dhi_le_one
  have hfl := kappaBend_ge_floor K.rlo_pos hr K.dlo_pos hd.1 hd1 K.l₂_pos.le hη.1.le hηY hs hc
    hpos.le (κ := K.κmin * K.cG) (CΓ := cGammaClass K)
  -- s₀ ≥ rlo: η ≤ etaY ≤ dlo rlo / 6 ≤ d r
  have hdr : η ≤ d * r := by
    have e2 : η ≤ K.dlo * K.rlo / (2 * (3 + 2 * K.l₂ + K.l₂ ^ 2)) := hηY.trans (min_le_right _ _)
    have hl := K.l₂_pos.le
    have h6 : K.dlo * K.rlo / (2 * (3 + 2 * K.l₂ + K.l₂ ^ 2)) ≤ K.dlo * K.rlo := by
      apply div_le_self (by have := K.dlo_pos; have := K.rlo_pos; positivity)
      nlinarith
    have : K.dlo * K.rlo ≤ d * r := mul_le_mul hd.1 hr K.rlo_pos.le (K.dlo_pos.le.trans hd.1)
    linarith
  have hS : K.rlo ≤ s₀ r d η := by
    change K.rlo ≤ (1 + d) * r - η; nlinarith
  have hS2 : K.rlo ^ 2 ≤ s₀ r d η ^ 2 := pow_le_pow_left₀ K.rlo_pos.le hS 2
  have hg0 : 0 ≤ ceilGap (K.κmin * K.cG) K.rlo K.dhi := (sub_pos.2 hK).le
  have hM2 : ceilGap (K.κmin * K.cG) K.rlo K.dhi / 2 ≤
      margin (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) := hge
  calc K.rlo ^ 2 * ceilGap (K.κmin * K.cG) K.rlo K.dhi / 16
      = K.rlo ^ 2 * (ceilGap (K.κmin * K.cG) K.rlo K.dhi / 2) / 8 := by ring
    _ ≤ s₀ r d η ^ 2 * margin (K.κmin * K.cG) (cGammaClass K) r d η (K.l₂ * η) / 8 := by
        gcongr
    _ ≤ _ := hfl

end Floor

/-! ## Placement geometry: the level change over one polar box

`‖Ψ‖² = (ρ − dr)² + 2drρ(1 − û₀)` (`norm_Ψ_sq'`); over a box the change of `ρ` is `O(t²L)` and
of `|y|²` is `O(tL(|y_c| + tL))`, with the level function `1 − û₀` `½`-Lipschitz in `|y|²`. -/

section Placement

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc Ψ s₀ x₀ region uhat lift
  uhat_apply lift_apply_zero)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

/-- `1 − (1 + Y)^{-1/2}` is `½`-Lipschitz on `Y ≥ 0`. -/
lemma one_sub_invSqrt_sub_le {Y Y' : ℝ} (hY : 0 ≤ Y) (hY' : 0 ≤ Y') :
    (1 - (√(1 + Y'))⁻¹) - (1 - (√(1 + Y))⁻¹) ≤ |Y' - Y| / 2 := by
  have ha : 1 ≤ √(1 + Y) := by rw [Real.one_le_sqrt]; linarith
  have hb : 1 ≤ √(1 + Y') := by rw [Real.one_le_sqrt]; linarith
  have hsa := Real.sq_sqrt (show 0 ≤ 1 + Y by linarith)
  have hsb := Real.sq_sqrt (show 0 ≤ 1 + Y' by linarith)
  set a := √(1 + Y)
  set b := √(1 + Y')
  have e : (1 - b⁻¹) - (1 - a⁻¹) = (b - a) / (a * b) := by field_simp; ring
  rw [e]
  have hab : 1 ≤ a * b := by nlinarith
  have h1 : (b - a) / (a * b) ≤ |b - a| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self (b - a), abs_nonneg (b - a)]
  have h2 : |b - a| * 2 ≤ |Y' - Y| := by
    have : Y' - Y = (b - a) * (b + a) := by nlinarith
    rw [this, abs_mul, abs_of_pos (show 0 < b + a by linarith)]
    nlinarith [abs_nonneg (b - a)]
  linarith

/-- `1 − û₀ = 1 − (1 + |y|²)^{-1/2}`. -/
lemma one_sub_uhat_eq (w : E3) : 1 - uhat w 0 = 1 - (√(1 + (w 1 ^ 2 + w 2 ^ 2)))⁻¹ := by
  rw [uhat_apply, lift_apply_zero, mul_one, add_assoc]

/-- **The level change between two points**, exact up to the `½`-Lipschitz step:
`‖Ψ w‖² − ‖Ψ c‖² ≤ (ρ_w − ρ_c)(ρ_w + ρ_c − 2dr) + 2dr(ρ_w − ρ_c)(1 − û₀(c))
+ d r ρ_w |Y_w − Y_c|`. -/
theorem norm_Ψ_sq_sub_le (hr : 0 ≤ r) (hd : 0 ≤ d) (hs : 0 < s₀ r d η) (w c : E3) :
    ‖Ψ O r d η w‖ ^ 2 - ‖Ψ O r d η c‖ ^ 2 ≤
      (ρc r d η w - ρc r d η c) * (ρc r d η w + ρc r d η c - 2 * (d * r)) +
        2 * (d * r) * (ρc r d η w - ρc r d η c) * (1 - uhat c 0) +
        d * r * ρc r d η w * |(w 1 ^ 2 + w 2 ^ 2) - (c 1 ^ 2 + c 2 ^ 2)| := by
  rw [norm_Ψ_sq' (O := O) (d := d) (η := η) hr w, norm_Ψ_sq' (O := O) (d := d) (η := η) hr c]
  have hL := one_sub_invSqrt_sub_le (Y := c 1 ^ 2 + c 2 ^ 2) (Y' := w 1 ^ 2 + w 2 ^ 2)
    (by positivity) (by positivity)
  rw [← one_sub_uhat_eq, ← one_sub_uhat_eq] at hL
  have hρw : 0 < ρc r d η w := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_pos hs w
  have hk : 0 ≤ 2 * d * r * ρc r d η w := by positivity
  have := mul_le_mul_of_nonneg_left hL hk
  nlinarith

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet ρc_polarBox) in
/-- Over a box: `|ρ_w − ρ_c| ≤ 2 t² L` (`t = x_c`, `t < ρ_c`, `4 t L ≤ 1`). -/
lemma abs_ρc_polarBox_sub_le {c Z : E3} {L : ℝ} (hs : 0 < s₀ r d η) (ht : 0 < xc r d η c)
    (htρ : xc r d η c < ρc r d η c) (_hL : 0 ≤ L) (hsmall : 4 * xc r d η c * L ≤ 1)
    (hZ : Z ∈ boxSet L) :
    |ρc r d η (polarBox r d η c Z) - ρc r d η c| ≤ 2 * (xc r d η c ^ 2 * L) := by
  set t := xc r d η c
  set ρ := ρc r d η c
  have hρ : 0 < ρ := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_pos hs c
  have hZ0 : |Z 0| ≤ L := hZ 0
  set a := ρ⁻¹ * t ^ 2 * Z 0
  have ha : |a| ≤ t ^ 2 * L / ρ := by
    simp only [a, abs_mul, abs_inv, abs_of_pos hρ, abs_pow, abs_of_pos ht]
    rw [div_eq_inv_mul]
    have := mul_le_mul_of_nonneg_left hZ0 (sq_nonneg t)
    calc ρ⁻¹ * t ^ 2 * |Z 0| = ρ⁻¹ * (t ^ 2 * |Z 0|) := by ring
      _ ≤ ρ⁻¹ * (t ^ 2 * L) := mul_le_mul_of_nonneg_left this (by positivity)
  have ha1 : |a| ≤ 1 := by
    refine ha.trans ?_
    rw [div_le_one hρ]
    have : t ^ 2 * L ≤ t * (1 / 4) := by nlinarith
    nlinarith
  rw [ρc_polarBox]
  have he := Real.abs_exp_sub_one_le ha1
  have : ρ * Real.exp a - ρ = ρ * (Real.exp a - 1) := by ring
  rw [this, abs_mul, abs_of_pos hρ]
  calc ρ * |Real.exp a - 1| ≤ ρ * (2 * |a|) := by gcongr
    _ ≤ ρ * (2 * (t ^ 2 * L / ρ)) := by gcongr
    _ = 2 * (t ^ 2 * L) := by field_simp

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet) in
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA_apply boxScaleA) in
/-- Over a box the lateral coordinates move by `t Z_i`: `w_i = c_i + t Z_i` (`i = 1, 2`). -/
lemma polarBox_lat (c Z : E3) (i : Fin 3) (hi : i ≠ 0) :
    polarBox r d η c Z i = c i + xc r d η c * Z i := by
  rw [boxMapA_apply]
  fin_cases i
  · exact absurd rfl hi
  · simp [boxScaleA]
  · simp [boxScaleA]

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet) in
/-- Over a box: `| |y_w|² − |y_c|² | ≤ 2 t L (|c₁| + |c₂|) + 2 t² L²`. -/
lemma abs_lat_polarBox_sub_le {c Z : E3} {L : ℝ} (ht : 0 ≤ xc r d η c) (hZ : Z ∈ boxSet L) :
    |((polarBox r d η c Z) 1 ^ 2 + (polarBox r d η c Z) 2 ^ 2) - (c 1 ^ 2 + c 2 ^ 2)| ≤
      2 * xc r d η c * L * (|c 1| + |c 2|) + 2 * (xc r d η c ^ 2 * L ^ 2) := by
  rw [polarBox_lat c Z 1 (by decide), polarBox_lat c Z 2 (by decide)]
  set t := xc r d η c
  have h1 : |Z 1| ≤ L := hZ 1
  have h2 : |Z 2| ≤ L := hZ 2
  have e : (c 1 + t * Z 1) ^ 2 + (c 2 + t * Z 2) ^ 2 - (c 1 ^ 2 + c 2 ^ 2) =
      2 * t * (c 1 * Z 1 + c 2 * Z 2) + t ^ 2 * (Z 1 ^ 2 + Z 2 ^ 2) := by ring
  rw [e]
  have hA : |c 1 * Z 1 + c 2 * Z 2| ≤ L * (|c 1| + |c 2|) := by
    calc |c 1 * Z 1 + c 2 * Z 2| ≤ |c 1| * |Z 1| + |c 2| * |Z 2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |c 1| * L + |c 2| * L := by gcongr
      _ = L * (|c 1| + |c 2|) := by ring
  have hB : Z 1 ^ 2 + Z 2 ^ 2 ≤ 2 * L ^ 2 := by
    have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    linarith
  calc |2 * t * (c 1 * Z 1 + c 2 * Z 2) + t ^ 2 * (Z 1 ^ 2 + Z 2 ^ 2)|
      ≤ |2 * t * (c 1 * Z 1 + c 2 * Z 2)| + |t ^ 2 * (Z 1 ^ 2 + Z 2 ^ 2)| := abs_add_le _ _
    _ = 2 * t * |c 1 * Z 1 + c 2 * Z 2| + t ^ 2 * (Z 1 ^ 2 + Z 2 ^ 2) := by
        rw [abs_mul (2 * t), abs_mul (t ^ 2), abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * t),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ t ^ 2),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ Z 1 ^ 2 + Z 2 ^ 2)]
    _ ≤ 2 * t * (L * (|c 1| + |c 2|)) + t ^ 2 * (2 * L ^ 2) := by gcongr
    _ = 2 * t * L * (|c 1| + |c 2|) + 2 * (t ^ 2 * L ^ 2) := by ring

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet) in
/-- **W2: the height is comparable over a box**: `x_w ∈ [x_c/2, 2 x_c]` (and `x_w > 0`). -/
theorem xc_polarBox_mem {c Z : E3} {L : ℝ} (hs : 0 < s₀ r d η) (ht : 0 < xc r d η c)
    (htρ : xc r d η c < ρc r d η c) (hL : 0 ≤ L) (hsmall : 4 * xc r d η c * L ≤ 1)
    (hZ : Z ∈ boxSet L) :
    xc r d η c / 2 ≤ xc r d η (polarBox r d η c Z) ∧
      xc r d η (polarBox r d η c Z) ≤ 2 * xc r d η c := by
  have h := abs_ρc_polarBox_sub_le hs ht htρ hL hsmall hZ
  have ew := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_eq (r := r) (d := d) (η := η)
    (polarBox r d η c Z)
  have ec := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_eq (r := r) (d := d) (η := η) c
  set t := xc r d η c
  have hx : |xc r d η (polarBox r d η c Z) - t| ≤ 2 * (t ^ 2 * L) := by
    have : xc r d η (polarBox r d η c Z) - t =
        ρc r d η (polarBox r d η c Z) - ρc r d η c := by linarith
    rw [this]; exact h
  have h2 : 2 * (t ^ 2 * L) ≤ t / 2 := by nlinarith
  constructor <;> linarith [(abs_le.1 hx).1, (abs_le.1 hx).2]

/-- The level budget of one box: `t = x_c`, `ρ = ρ_c`, `S = |c₁| + |c₂|`. -/
def boxD (t L ρ dr S : ℝ) : ℝ :=
  2 * (t ^ 2 * L) * (2 * ρ + 2 * (t ^ 2 * L) + 2 * dr) + 2 * dr * (2 * (t ^ 2 * L)) +
    dr * (ρ + 2 * (t ^ 2 * L)) * (2 * t * L * S + 2 * (t ^ 2 * L ^ 2))

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet) in
/-- **The level over a box**: `‖Ψ w‖² ≤ ‖Ψ c‖² + boxD` for `w = Φ_c(Z)`, `Z ∈ boxSet L`. -/
theorem norm_Ψ_polarBox_sq_le {c Z : E3} {L : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (hs : 0 < s₀ r d η)
    (ht : 0 < xc r d η c) (htρ : xc r d η c < ρc r d η c) (hL : 0 ≤ L)
    (hsmall : 4 * xc r d η c * L ≤ 1) (hZ : Z ∈ boxSet L) :
    ‖Ψ O r d η (polarBox r d η c Z)‖ ^ 2 ≤ ‖Ψ O r d η c‖ ^ 2 +
      boxD (xc r d η c) L (ρc r d η c) (d * r) (|c 1| + |c 2|) := by
  have h0 := norm_Ψ_sq_sub_le (O := O) hr hd hs (polarBox r d η c Z) c
  have hρ := abs_ρc_polarBox_sub_le hs ht htρ hL hsmall hZ
  have hY := abs_lat_polarBox_sub_le (r := r) (d := d) (η := η) ht.le hZ
  set t := xc r d η c
  set ρ := ρc r d η c
  set ρw := ρc r d η (polarBox r d η c Z)
  set e := 2 * (t ^ 2 * L)
  have hρ0 : 0 < ρ := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_pos hs c
  have hρw0 : 0 < ρw := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_pos hs _
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  have he : 0 ≤ e := by positivity
  -- 0 ≤ 1 − û₀ ≤ 1
  have hu := uhat_zero_sq_mul c
  have hu0 : 0 < uhat c 0 := by
    rw [uhat_apply, lift_apply_zero, mul_one]
    exact inv_pos.2 (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.sqrt_one_add_pos c)
  have hu1 : uhat c 0 ≤ 1 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
  -- term 1
  have t1 : (ρw - ρ) * (ρw + ρ - 2 * (d * r)) ≤ e * (2 * ρ + e + 2 * (d * r)) := by
    have hab : |ρw + ρ - 2 * (d * r)| ≤ 2 * ρ + e + 2 * (d * r) := by
      rw [abs_le]; constructor <;> linarith [(abs_le.1 hρ).1, (abs_le.1 hρ).2]
    calc (ρw - ρ) * (ρw + ρ - 2 * (d * r)) ≤ |(ρw - ρ) * (ρw + ρ - 2 * (d * r))| := le_abs_self _
      _ = |ρw - ρ| * |ρw + ρ - 2 * (d * r)| := abs_mul _ _
      _ ≤ e * (2 * ρ + e + 2 * (d * r)) := mul_le_mul hρ hab (abs_nonneg _) he
  -- term 2
  have t2 : 2 * (d * r) * (ρw - ρ) * (1 - uhat c 0) ≤ 2 * (d * r) * e := by
    have h1 : ρw - ρ ≤ e := (le_abs_self _).trans hρ
    have h2 : 0 ≤ 1 - uhat c 0 := by linarith
    have h3 : 1 - uhat c 0 ≤ 1 := by linarith
    have : (ρw - ρ) * (1 - uhat c 0) ≤ e := by
      rcases le_total 0 (ρw - ρ) with hp | hn
      · calc (ρw - ρ) * (1 - uhat c 0) ≤ (ρw - ρ) * 1 := mul_le_mul_of_nonneg_left h3 hp
          _ ≤ e := by linarith
      · have : (ρw - ρ) * (1 - uhat c 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn h2
        linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * (d * r))
    linarith
  -- term 3
  have t3 : d * r * ρw * |((polarBox r d η c Z) 1 ^ 2 + (polarBox r d η c Z) 2 ^ 2) -
      (c 1 ^ 2 + c 2 ^ 2)| ≤
        d * r * (ρ + e) * (2 * t * L * (|c 1| + |c 2|) + 2 * (t ^ 2 * L ^ 2)) := by
    have hρw : ρw ≤ ρ + e := by linarith [(abs_le.1 hρ).2]
    set X := |((polarBox r d η c Z) 1 ^ 2 + (polarBox r d η c Z) 2 ^ 2) - (c 1 ^ 2 + c 2 ^ 2)|
    set Bd := 2 * t * L * (|c 1| + |c 2|) + 2 * (t ^ 2 * L ^ 2)
    have h1 := mul_le_mul hρw hY (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hdr
    calc d * r * ρw * X = d * r * (ρw * X) := by ring
      _ ≤ d * r * ((ρ + e) * Bd) := h2
      _ = d * r * (ρ + e) * Bd := by ring
  unfold boxD
  linarith

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet) in
/-- **Placement**: a box whose centre level leaves room `boxD` below the sphere lies in the
region. -/
theorem polarBox_mem_region {c Z : E3} {L η₂ : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (hs : 0 < s₀ r d η)
    (ht : 0 < xc r d η c) (htρ : xc r d η c < ρc r d η c) (hL : 0 ≤ L)
    (hsmall : 4 * xc r d η c * L ≤ 1) (hη₂ : 0 ≤ r + η₂)
    (hroom : ‖Ψ O r d η c‖ ^ 2 + boxD (xc r d η c) L (ρc r d η c) (d * r) (|c 1| + |c 2|) <
      (r + η₂) ^ 2) (hZ : Z ∈ boxSet L) :
    polarBox r d η c Z ∈ region O r d η η₂ := by
  refine ⟨?_, ?_⟩
  · have := (xc_polarBox_mem hs ht htρ hL hsmall hZ).1
    linarith
  · have h := norm_Ψ_polarBox_sq_le (O := O) hr hd hs ht htρ hL hsmall hZ
    have hlt : ‖Ψ O r d η (polarBox r d η c Z)‖ ^ 2 < (r + η₂) ^ 2 := lt_of_le_of_lt h hroom
    exact lt_of_pow_lt_pow_left₀ 2 hη₂ hlt

/-- The two budget constants of `boxD` (`t ≤ T η`, `ρ, dr ≤ P`, `η ≤ R`). -/
def budK1 (T L P R : ℝ) : ℝ :=
  2 * T ^ 2 * L * (4 * P + 2 * T ^ 2 * R ^ 2 * L) + 4 * P * T ^ 2 * L +
    P * (P + 2 * T ^ 2 * R ^ 2 * L) * (2 * T ^ 2 * L ^ 2)

def budK2 (T L P R : ℝ) : ℝ := P * (P + 2 * T ^ 2 * R ^ 2 * L) * (2 * T * L)

/-- **The level budget is `η (η K₁ + K₂ S)`**: `O(η²)` plus the lateral cross term `O(η S)`. -/
theorem boxD_le_budget {t L ρ dr S η T P R : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T * η) (_hT : 0 ≤ T)
    (hη : 0 ≤ η) (hηR : η ≤ R) (hL0 : 0 ≤ L) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ P) (hdr0 : 0 ≤ dr)
    (hdr : dr ≤ P) (hS0 : 0 ≤ S) :
    boxD t L ρ dr S ≤ η * (η * budK1 T L P R + budK2 T L P R * S) := by
  have hP : 0 ≤ P := hρ0.trans hρ
  have ht2 : t ^ 2 ≤ T ^ 2 * η ^ 2 := by
    have := pow_le_pow_left₀ ht0 ht 2; rw [mul_pow] at this; exact this
  have hη2 : η ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hη hηR 2
  -- e := 2 t² L ≤ 2 T² η² L ≤ 2 T² R² L
  have he1 : t ^ 2 * L ≤ T ^ 2 * η ^ 2 * L := mul_le_mul_of_nonneg_right ht2 hL0
  have he2 : T ^ 2 * η ^ 2 * L ≤ T ^ 2 * R ^ 2 * L := by gcongr
  have hA : 2 * ρ + 2 * (t ^ 2 * L) + 2 * dr ≤ 4 * P + 2 * T ^ 2 * R ^ 2 * L := by linarith
  have hB : ρ + 2 * (t ^ 2 * L) ≤ P + 2 * T ^ 2 * R ^ 2 * L := by linarith
  have hC : 2 * t * L * S ≤ 2 * (T * η) * L * S := by gcongr
  have hD : 2 * (t ^ 2 * L ^ 2) ≤ 2 * (T ^ 2 * η ^ 2 * L ^ 2) := by
    have := mul_le_mul_of_nonneg_right ht2 (sq_nonneg L); nlinarith
  have hpos1 : 0 ≤ 2 * ρ + 2 * (t ^ 2 * L) + 2 * dr := by positivity
  have hpos2 : 0 ≤ ρ + 2 * (t ^ 2 * L) := by positivity
  have hpos3 : 0 ≤ 2 * t * L * S + 2 * (t ^ 2 * L ^ 2) := by positivity
  have a1 : 2 * (t ^ 2 * L) * (2 * ρ + 2 * (t ^ 2 * L) + 2 * dr) ≤
      2 * (T ^ 2 * η ^ 2 * L) * (4 * P + 2 * T ^ 2 * R ^ 2 * L) :=
    mul_le_mul (by linarith) hA hpos1 (by positivity)
  have a2 : 2 * dr * (2 * (t ^ 2 * L)) ≤ 2 * P * (2 * (T ^ 2 * η ^ 2 * L)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have a3 : dr * (ρ + 2 * (t ^ 2 * L)) * (2 * t * L * S + 2 * (t ^ 2 * L ^ 2)) ≤
      P * (P + 2 * T ^ 2 * R ^ 2 * L) * (2 * (T * η) * L * S + 2 * (T ^ 2 * η ^ 2 * L ^ 2)) :=
    mul_le_mul (mul_le_mul hdr hB hpos2 hP) (by linarith) hpos3 (by positivity)
  unfold boxD budK1 budK2
  nlinarith [a1, a2, a3]

/-- **The budget fits under `η` smallness**: with the lateral bound `S² ≤ σ η` (`|y|² = O(η)`,
`one_sub_uhat_lt` + `lat_sq_le_of_uhat`), `η K₁ ≤ ε/2` and `K₂² σ η ≤ (ε/2)²` give
`η (η K₁ + K₂ S) ≤ η ε`. -/
theorem budget_le_of_small {η K1 K2 S σ ε : ℝ} (hη : 0 ≤ η) (hK2 : 0 ≤ K2) (hS : 0 ≤ S)
    (hε : 0 ≤ ε) (hSσ : S ^ 2 ≤ σ * η) (h1 : η * K1 ≤ ε / 2)
    (h2 : K2 ^ 2 * (σ * η) ≤ (ε / 2) ^ 2) :
    η * (η * K1 + K2 * S) ≤ η * ε := by
  have hKS : K2 * S ≤ ε / 2 := by
    have : (K2 * S) ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hSσ (sq_nonneg K2)).trans h2
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
  have : η * K1 + K2 * S ≤ ε := by linarith
  exact mul_le_mul_of_nonneg_left this hη

/-- `(|c₁| + |c₂|)² ≤ 2 |y|²`. -/
lemma abs_add_abs_sq_le (c : E3) : (|c 1| + |c 2|) ^ 2 ≤ 2 * (c 1 ^ 2 + c 2 ^ 2) := by
  nlinarith [sq_nonneg (|c 1| - |c 2|), sq_abs (c 1), sq_abs (c 2)]

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet) in
/-- **Placement from the centre level** (family step 3, class form). A box whose centre lies at
level `‖Ψ c‖ < r + η₂ − λ η / 6` (inside `U_lat⁺`, RULING_LATERAL) lies in the region, once the
level budget fits the room `r λ η / 6`: `t ≤ T η`, `ρ, dr ≤ P`, `η ≤ R`, the lateral bound
`(|c₁| + |c₂|)² ≤ σ η`, and the two smallness conditions of `budget_le_of_small` with
`ε = r λ / 6`. -/
theorem polarBox_mem_region_of_level {c Z : E3} {L η₂ lw T P R σ : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : 0 < s₀ r d η) (ht : 0 < xc r d η c) (htρ : xc r d η c < ρc r d η c) (hL : 0 ≤ L)
    (hsmall : 4 * xc r d η c * L ≤ 1) (hη : 0 ≤ η) (hlw : 0 ≤ lw)
    (hroomη : lw * η / 6 ≤ r + 2 * η₂)
    (hlev : ‖Ψ O r d η c‖ < r + η₂ - lw * η / 6)
    (htT : xc r d η c ≤ T * η) (hT : 0 ≤ T) (hηR : η ≤ R) (hρP : ρc r d η c ≤ P) (hdrP : d * r ≤ P)
    (hSσ : (|c 1| + |c 2|) ^ 2 ≤ σ * η)
    (h1 : η * budK1 T L P R ≤ r * lw / 6 / 2)
    (h2 : budK2 T L P R ^ 2 * (σ * η) ≤ (r * lw / 6 / 2) ^ 2) (hZ : Z ∈ boxSet L) :
    polarBox r d η c Z ∈ region O r d η η₂ := by
  have hρ0 : 0 < ρc r d η c := MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_pos hs c
  have hP : 0 ≤ P := hρ0.le.trans hρP
  have hK2 : 0 ≤ budK2 T L P R := by
    unfold budK2; have : 0 ≤ P + 2 * T ^ 2 * R ^ 2 * L := by
      have hR : 0 ≤ R := hη.trans hηR; positivity
    positivity
  have hB := boxD_le_budget (S := |c 1| + |c 2|) ht.le htT hT hη hηR hL hρ0.le hρP
    (mul_nonneg hd hr) hdrP (by positivity)
  have hB2 := budget_le_of_small hη hK2 (by positivity) (by positivity) hSσ h1 h2
  have hΨ2 : ‖Ψ O r d η c‖ ^ 2 < (r + η₂ - lw * η / 6) ^ 2 :=
    pow_lt_pow_left₀ hlev (norm_nonneg _) two_ne_zero
  have hroom : (r + η₂ - lw * η / 6) ^ 2 + η * (r * lw / 6) ≤ (r + η₂) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hlw hη) (by linarith : 0 ≤ r + 2 * η₂ - lw * η / 6)]
  refine polarBox_mem_region hr hd hs ht htρ hL hsmall (by nlinarith) ?_ hZ
  linarith

/-- The height is `O(η)` on the region: `x ≤ η + η₂` (so `T = 1 + l₂` for `η₂ = l₂ η`). -/
lemma xc_le_of_region (hr : 0 ≤ r) (hd : 0 ≤ d) (hs : 0 < s₀ r d η) {η₂ : ℝ} {w : E3}
    (hw : w ∈ region O r d η η₂) : xc r d η w ≤ η + η₂ := by
  have h := ρc_le_of_region (O := O) hr hd hs hw
  rw [MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_eq] at h
  unfold s₀ at h
  linarith

/-- **The lateral sum is `O(√η)` on the region** (class form): for `η₂ = l₂ η`, `η ≤ etaY`,
`(|w₁| + |w₂|)² ≤ σ η` with `σ = 64 (1 + l₂)(2 r + l₂ η) / (9 d r s₀)`. -/
theorem lat_sum_sq_le {rlo dlo l₂ : ℝ} (hrlo : 0 < rlo) (hr : rlo ≤ r) (hdlo : 0 < dlo)
    (hd : dlo ≤ d) (hd1 : d ≤ 1) (hl₂ : 0 ≤ l₂) (hη : 0 ≤ η) (hηY : η ≤ etaY rlo dlo l₂)
    (hηr : η ≤ r) (hs : 0 < s₀ r d η) {w : E3} (hw : w ∈ region O r d η (l₂ * η)) :
    (|w 1| + |w 2|) ^ 2 ≤
      64 * (1 + l₂) * (2 * r + l₂ * η) / (9 * d * r * s₀ r d η) * η := by
  have hr0 : 0 < r := lt_of_lt_of_le hrlo hr
  have hd0 : 0 < d := lt_of_lt_of_le hdlo hd
  have hu := uhat_zero_gt hrlo hr hdlo hd hd1 hl₂ hη hηY hw
  have hlat := lat_sq_le_of_uhat hu
  have h1 := one_sub_uhat_lt (O := O) (d := d) hr0 hη hηr (mul_nonneg hl₂ hη) hw
  have hρ := (s₀_lt_ρc hw).le
  have hS := abs_add_abs_sq_le w
  have hD : 0 < 9 * d * r * s₀ r d η := by positivity
  have hu1 : 0 ≤ 1 - uhat w 0 := by
    have := uhat_zero_sq_mul w
    nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  -- 2 d r s₀ (1 − û₀) ≤ 2 d r ρ (1 − û₀) < (1 + l₂) η (2 r + l₂ η)
  have h2 : 2 * d * r * s₀ r d η * (1 - uhat w 0) < (1 + l₂) * (2 * r + l₂ * η) * η := by
    have : 2 * d * r * s₀ r d η * (1 - uhat w 0) ≤ 2 * d * r * ρc r d η w * (1 - uhat w 0) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (by positivity)) hu1
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  nlinarith

/-- The class constants of the placement: `T = 1 + l₂`, `P = (2 + l₂) rhi`, `R = rlo/2`,
`σ_K = 256 (1 + l₂)(2 + l₂) rhi / (9 dlo rlo²)`. -/
def placeP (rhi l₂ : ℝ) : ℝ := (2 + l₂) * rhi

def placeSig (rlo rhi dlo l₂ : ℝ) : ℝ :=
  256 * (1 + l₂) * (2 + l₂) * rhi / (9 * dlo * rlo ^ 2)

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet) in
/-- **Placement with class constants** (family step 3, class form). For a cap in the class
(`r ∈ [rlo, rhi]`, `d ∈ [dlo, 1]`), `η₂ = l₂ η`, `η ≤ min(etaY, rlo/2)`, and the two class
smallness conditions below, every box of size `L` whose centre lies in the region at level
`‖Ψ c‖ < r + (l₂ − λ/6) η` lies in the region (given `4 (1 + l₂) η L ≤ 1`). -/
theorem polarBox_mem_region_class {rlo rhi dlo l₂ lw L : ℝ} {c Z : E3} (hrlo : 0 < rlo)
    (hr : rlo ≤ r) (hrhi : r ≤ rhi) (hdlo : 0 < dlo) (hd : dlo ≤ d) (hd1 : d ≤ 1) (hl₂ : 0 ≤ l₂)
    (hlw : 0 ≤ lw) (hL : 0 ≤ L) (hη : 0 ≤ η) (hηY : η ≤ etaY rlo dlo l₂) (hηR : η ≤ rlo / 2)
    (hlwη : lw * η / 6 ≤ r) (hηL : 4 * ((1 + l₂) * η) * L ≤ 1)
    (h1 : η * budK1 (1 + l₂) L (placeP rhi l₂) (rlo / 2) ≤ rlo * lw / 6 / 2)
    (h2 : budK2 (1 + l₂) L (placeP rhi l₂) (rlo / 2) ^ 2 * (placeSig rlo rhi dlo l₂ * η) ≤
      (rlo * lw / 6 / 2) ^ 2)
    (hc : c ∈ region O r d η (l₂ * η)) (hlev : ‖Ψ O r d η c‖ < r + l₂ * η - lw * η / 6)
    (hZ : Z ∈ boxSet L) :
    polarBox r d η c Z ∈ region O r d η (l₂ * η) := by
  have hr0 : 0 < r := lt_of_lt_of_le hrlo hr
  have hd0 : 0 ≤ d := (lt_of_lt_of_le hdlo hd).le
  have hηr : η ≤ r := by linarith
  have hs : 0 < s₀ r d η := by unfold s₀; nlinarith
  have hs2 : rlo / 2 ≤ s₀ r d η := by unfold s₀; nlinarith
  have ht : 0 < xc r d η c := hc.1
  have htρ : xc r d η c < ρc r d η c := by
    rw [MathlibExt.Analysis.Scattering.PolarCapScatChart3D.ρc_eq]; linarith
  have htT : xc r d η c ≤ (1 + l₂) * η := by
    have := xc_le_of_region (O := O) hr0.le hd0 hs hc; linarith
  have hsmall : 4 * xc r d η c * L ≤ 1 := by
    have : 4 * xc r d η c * L ≤ 4 * ((1 + l₂) * η) * L := by gcongr
    linarith
  have hρP : ρc r d η c ≤ placeP rhi l₂ := by
    have := ρc_le_of_region (O := O) hr0.le hd0 hs hc
    unfold placeP
    nlinarith [mul_le_mul hd1 hrhi hr0.le zero_le_one]
  have hdrP : d * r ≤ placeP rhi l₂ := by
    unfold placeP; nlinarith [mul_le_mul hd1 hrhi hr0.le zero_le_one]
  -- lateral: σ(r, d, η) ≤ placeSig
  have hlat := lat_sum_sq_le (O := O) hrlo hr hdlo hd hd1 hl₂ hη hηY hηr hs hc
  have hsig : 64 * (1 + l₂) * (2 * r + l₂ * η) / (9 * d * r * s₀ r d η) ≤
      placeSig rlo rhi dlo l₂ := by
    unfold placeSig
    have hd0' : 0 < d := lt_of_lt_of_le hdlo hd
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 64 * (1 + l₂) * (2 * r + l₂ * η) ≤ 64 * (1 + l₂) * ((2 + l₂) * rhi) := by
      have : 2 * r + l₂ * η ≤ (2 + l₂) * rhi := by nlinarith
      gcongr
    have hdd : 9 * dlo * rlo ^ 2 ≤ 2 * (9 * d * r * s₀ r d η) := by
      have h1' : dlo * rlo ≤ d * r := mul_le_mul hd hr hrlo.le hd0
      have h2' : dlo * rlo * rlo ≤ d * r * (2 * s₀ r d η) :=
        mul_le_mul h1' (by linarith) hrlo.le (by positivity)
      nlinarith
    calc 64 * (1 + l₂) * (2 * r + l₂ * η) * (9 * dlo * rlo ^ 2)
        ≤ 64 * (1 + l₂) * ((2 + l₂) * rhi) * (2 * (9 * d * r * s₀ r d η)) := by
          have : 0 ≤ rhi := hr0.le.trans hrhi
          apply mul_le_mul hn hdd (by positivity) (by positivity)
      _ = 256 * (1 + l₂) * (2 + l₂) * rhi * (9 * d * r * s₀ r d η) / 2 := by ring
      _ ≤ 256 * (1 + l₂) * (2 + l₂) * rhi * (9 * d * r * s₀ r d η) := by
          have : 0 ≤ 256 * (1 + l₂) * (2 + l₂) * rhi * (9 * d * r * s₀ r d η) := by
            have : 0 ≤ rhi := hr0.le.trans hrhi
            positivity
          linarith
  have hSσ : (|c 1| + |c 2|) ^ 2 ≤ placeSig rlo rhi dlo l₂ * η :=
    hlat.trans (mul_le_mul_of_nonneg_right hsig hη)
  -- the conditions at ε = r λ / 6 follow from those at rlo
  have hεle : rlo * lw / 6 / 2 ≤ r * lw / 6 / 2 := by
    have := mul_le_mul_of_nonneg_right hr hlw; linarith
  have hK2 : 0 ≤ budK2 (1 + l₂) L (placeP rhi l₂) (rlo / 2) := by
    unfold budK2 placeP
    have : 0 ≤ rhi := hr0.le.trans hrhi
    positivity
  exact polarBox_mem_region_of_level hr0.le hd0 hs ht htρ hL hsmall hη hlw
    (by nlinarith [mul_nonneg hl₂ hη]) hlev htT (by linarith) hηR hρP hdrP hSσ
    (h1.trans hεle) (h2.trans (pow_le_pow_left₀ (by positivity) hεle 2)) hZ

end Placement

/-! ## The box bumps `φ₀`, `ψ₀` (family step 4)

`bumpBox a b Z = ∏ᵢ β(Zᵢ)` with `β` a `ContDiffBump` on `ℝ`, `= 1` on `[−a, a]`, supported in
`(−b, b)`. `φ₀ := bumpBox (L/2) (3L/4)`, `ψ₀ := bumpBox (3L/4) L`: then `φ₀ ψ₀ = φ₀`. -/

section Bumps

open scoped ContDiff
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (boxSet)

/-- The 1D bump: `1` on `[−a, a]`, support `(−b, b)`. -/
def bump1 {a b : ℝ} (ha : 0 < a) (hab : a < b) : ContDiffBump (0 : ℝ) := ⟨a, b, ha, hab⟩

/-- The box bump `∏ᵢ β(Zᵢ)`. -/
def bumpBox {a b : ℝ} (ha : 0 < a) (hab : a < b) (Z : E3) : ℝ := ∏ i, bump1 ha hab (Z i)

variable {a b : ℝ} (ha : 0 < a) (hab : a < b)

lemma contDiff_bumpBox : ContDiff ℝ ∞ (bumpBox ha hab) := by
  unfold bumpBox
  refine contDiff_prod fun i _ => (bump1 ha hab).contDiff.comp ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma bumpBox_nonneg (Z : E3) : 0 ≤ bumpBox ha hab Z :=
  Finset.prod_nonneg fun _ _ => (bump1 ha hab).nonneg

lemma bumpBox_le_one (Z : E3) : bumpBox ha hab Z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (bump1 ha hab).nonneg) fun _ _ => (bump1 ha hab).le_one

lemma abs_bumpBox_le (Z : E3) : |bumpBox ha hab Z| ≤ 1 := by
  rw [abs_of_nonneg (bumpBox_nonneg ha hab Z)]; exact bumpBox_le_one ha hab Z

lemma bumpBox_eq_one {Z : E3} (hZ : Z ∈ boxSet a) : bumpBox ha hab Z = 1 := by
  unfold bumpBox
  refine Finset.prod_eq_one fun i _ => (bump1 ha hab).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hZ i

lemma mem_of_bumpBox_ne {Z : E3} (h : bumpBox ha hab Z ≠ 0) : ∀ i, |Z i| < b := by
  intro i
  have hi : bump1 ha hab (Z i) ≠ 0 := fun h0 =>
    h (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have : Z i ∈ Function.support (bump1 ha hab) := hi
  rw [(bump1 ha hab).support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
  exact this

lemma mem_boxSet_of_bumpBox_ne {Z : E3} (h : bumpBox ha hab Z ≠ 0) : Z ∈ boxSet b :=
  fun i => (mem_of_bumpBox_ne ha hab h i).le

/-- The gradient of the box bump is bounded (a fixed number once `a, b` are fixed). -/
lemma exists_fderiv_bumpBox_le : ∃ G, ∀ Z, ‖fderiv ℝ (bumpBox ha hab) Z‖ ≤ G := by
  have hc : HasCompactSupport (bumpBox ha hab) := by
    refine HasCompactSupport.intro (ProperSpace.isCompact_closedBall (0 : E3) (√3 * b)) ?_
    intro Z hZ
    by_contra h
    apply hZ
    have hb := mem_of_bumpBox_ne ha hab h
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hb0 : 0 < b := ha.trans hab
    rw [show √3 * b = √(3 * b ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb0.le]]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_three]
    have := fun i => (sq_lt_sq' (abs_lt.1 (hb i)).1 (abs_lt.1 (hb i)).2).le
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [this 0, this 1, this 2]
  have hd : Continuous (fderiv ℝ (bumpBox ha hab)) :=
    (contDiff_bumpBox ha hab).continuous_fderiv (by simp)
  obtain ⟨G, hG⟩ := hd.norm.bddAbove_range_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ)).norm
  exact ⟨G, fun Z => hG ⟨Z, rfl⟩⟩

/-- `φ₀ ψ₀ = φ₀` for nested bumps: `ψ₀ = 1` on `boxSet a′ ⊇ supp φ₀` (`b ≤ a′`). -/
lemma bumpBox_mul_of_le {a' b' : ℝ} (ha' : 0 < a') (hab' : a' < b') (hba : b ≤ a') (Z : E3) :
    bumpBox ha hab Z * bumpBox ha' hab' Z = bumpBox ha hab Z := by
  by_cases h : bumpBox ha hab Z = 0
  · rw [h, zero_mul]
  · rw [bumpBox_eq_one ha' hab' fun i => (mem_of_bumpBox_ne ha hab h i).le.trans hba, mul_one]

end Bumps

end MathlibExt.Analysis.Scattering.BendPositivity3D
