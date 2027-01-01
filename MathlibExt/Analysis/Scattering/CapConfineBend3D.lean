/-
Copyright (c) 2027 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Analysis.Scattering.BendPositivity3D
public import MathlibExt.Analysis.Scattering.CapConfineDip3D

/-!
# The bend hypothesis of the cap confinement, from `hess_compare` (cap confinement (L))

Compiled by the flat-metric thread (heavy closure): it imports `BendPositivity3D` (PR #1783), built
with the chart closure. It feeds `CapConfineDip3D.capConfine_fwd` / `capConfine_bwd`:

* `gammaV_expand`, `hessG_X_expand`: `hessG G X z` expands along a direction `n`.
* `bend_floor_small`: at a point `z` of the region, `hess_compare` (#1783) gives the tangential
  floor, and `quad_ge_of_small_fun` turns it into `(1 − ε) m v₀² ≤ hessG G X z w w` whenever
  the normal speed `|X′| = |⟪n_X, w⟫| ≤ δ` is small.
* `hasDerivAt_X'_geod`: along a `G`-geodesic, `X′ = DX(γ)(γ′)` has derivative
  `hessG G X (γ t) (γ′ t) (γ′ t)` (so `X″` in `capConfine_fwd` is this Hessian).

Here `X = ‖· + p‖ − s` is the roof/floor level of the lens, `n_X = (z + p)/‖z + p‖`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CapConfineBend3D

open Set
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D chr e)
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open MathlibExt.Analysis.Scattering.HessPullback3D (gammaV gammaV_apply lin_expand)
open MathlibExt.Analysis.Scattering.BendPositivity3D (hess_compare hessG_X theta fderiv_X_apply)
open MathlibExt.Analysis.Scattering.CapConfineDip3D (quad_ge_of_small_fun hasDerivAt_fderiv_along)

/-- `Γ(v + α n, v + α n)` expanded. -/
lemma gammaV_expand (G : Form3D) (z v n : E3) (α : ℝ) :
    gammaV G z (v + α • n) (v + α • n) = gammaV G z v v + α • gammaV G z v n +
      α • gammaV G z n v + α ^ 2 • gammaV G z n n := by
  ext k
  simp only [gammaV_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `hessG G X z` expands along `n`, for `X = ‖· + p‖ − s` (the `hexp` of
`quad_ge_of_small_fun`). -/
lemma hessG_X_expand (G : Form3D) (p : E3) (s : ℝ) {z : E3} (hzp : z + p ≠ 0) (v n : E3)
    (α : ℝ) :
    hessG G (fun x : E3 => ‖x + p‖ - s) z (v + α • n) (v + α • n) =
      hessG G (fun x : E3 => ‖x + p‖ - s) z v v +
        α * hessG G (fun x : E3 => ‖x + p‖ - s) z v n +
        α * hessG G (fun x : E3 => ‖x + p‖ - s) z n v +
        α ^ 2 * hessG G (fun x : E3 => ‖x + p‖ - s) z n n := by
  simp only [hessG_X G p s hzp, gammaV_expand, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- **The bend floor at small normal speed**, at one point `z` of the region. `hess_compare`
gives `‖v‖² · floor ≤ hessG G X z v v` on `(z + p)⊥`, with
`floor = κ (1 − θ²) − (1/‖z‖ − 1/‖z + p‖) − 3 C_Γ θ`; any `0 ≤ m ≤ floor` and a bound `H` on the
Hessian then give `(1 − ε) m v₀² ≤ hessG G X z w w` for `v₀ ≤ ‖w‖ ≤ v₁` and `|X′| ≤ δ`, once
`(m + H) δ² + 2 H δ v₁ ≤ ε m v₀²`. The (S) row needs `ε < 1/4` (S_ROW.md). -/
theorem bend_floor_small (G : Form3D) (p : E3) (s : ℝ) {z w : E3} (hz : z ≠ 0)
    (hzp : z + p ≠ 0) {κ CΓ m H v₀ v₁ δ ε : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ CΓ)
    (hconv : ∀ u, inner ℝ z u = 0 → κ * ‖u‖ ^ 2 ≤ hessG G (fun x : E3 => ‖x‖) z u u)
    (hΓ : ∀ a b, ‖gammaV G z a b‖ ≤ CΓ * ‖a‖ * ‖b‖) (hm : 0 ≤ m)
    (hfloor : m ≤ κ * (1 - theta z p ^ 2) - (1 / ‖z‖ - 1 / ‖z + p‖) - 3 * CΓ * theta z p)
    (hH : 0 ≤ H)
    (hQ : ∀ a b, |hessG G (fun x : E3 => ‖x + p‖ - s) z a b| ≤ H * ‖a‖ * ‖b‖)
    (hv₀ : v₀ ≤ ‖w‖) (hv₁ : ‖w‖ ≤ v₁) (hv₀0 : 0 ≤ v₀)
    (hX' : |fderiv ℝ (fun x : E3 => ‖x + p‖ - s) z w| ≤ δ)
    (hδ : (m + H) * δ ^ 2 + 2 * H * δ * v₁ ≤ ε * m * v₀ ^ 2) :
    (1 - ε) * m * v₀ ^ 2 ≤ hessG G (fun x : E3 => ‖x + p‖ - s) z w w := by
  have hB : 0 < ‖z + p‖ := norm_pos_iff.2 hzp
  set n : E3 := ‖z + p‖⁻¹ • (z + p) with hn
  have hn1 : ‖n‖ = 1 := by
    rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hB.ne']
  have hnw : inner ℝ n w = fderiv ℝ (fun x : E3 => ‖x + p‖ - s) z w := by
    rw [fderiv_X_apply p s hzp, hn, inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]
  refine quad_ge_of_small_fun (fun a b => hessG G (fun x : E3 => ‖x + p‖ - s) z a b) hn1 hm hH
    (hessG_X_expand G p s hzp · n) ?_ hQ hv₀ hv₁ hv₀0 (hnw ▸ hX') hδ
  intro v hv
  have hv' : inner ℝ (z + p) v = 0 := by
    have := hv
    rw [hn, inner_smul_left, RCLike.conj_to_real] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hB.ne')
  have h := hess_compare G p s hz hzp hv' hκ hC hconv hΓ
  exact (mul_le_mul_of_nonneg_right hfloor (sq_nonneg _)).trans (by rw [mul_comm]; exact h)

/-- **`X″` along a geodesic is the `G`-Hessian.** If `γ′ = w` and `γ″ = −Γ(w, w)` at `t` (the
geodesic equation of `ShellGlobalChart3D.IsGGeodesicOn`, at an interior time), then
`X′(s) = DX(γ s)(γ′ s)` has derivative `hessG G X (γ t) w w`. -/
theorem hasDerivAt_X'_geod (G : Form3D) (p : E3) (s₀ : ℝ) {γ γ' : ℝ → E3} {t : ℝ}
    (hzp : γ t + p ≠ 0) (hγ : HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' (WithLp.toLp 2 fun k =>
      -∑ i, ∑ j, chr G (γ t) k i j * γ' t i * γ' t j) t) :
    HasDerivAt (fun s => fderiv ℝ (fun x : E3 => ‖x + p‖ - s₀) (γ s) (γ' s))
      (hessG G (fun x : E3 => ‖x + p‖ - s₀) (γ t) (γ' t) (γ' t)) t := by
  set X : E3 → ℝ := fun x => ‖x + p‖ - s₀
  have hXc : ContDiffAt ℝ 2 X (γ t) :=
    ((contDiffAt_norm ℝ hzp).comp (γ t) (contDiffAt_id.add contDiffAt_const)).sub
      contDiffAt_const
  have hDd : DifferentiableAt ℝ (fderiv ℝ X) (γ t) :=
    (hXc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := hasDerivAt_fderiv_along hDd.hasFDerivAt hγ hγ' rfl
  convert h using 1
  have hflip : fderiv ℝ (fun y => fderiv ℝ X y (γ' t)) (γ t) (γ' t) =
      fderiv ℝ (fderiv ℝ X) (γ t) (γ' t) (γ' t) := by
    rw [fderiv_clm_apply hDd (differentiableAt_const _)]; simp
  rw [hessG, hflip, lin_expand (fderiv ℝ X (γ t))]
  simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

end MathlibExt.Analysis.Scattering.CapConfineBend3D
