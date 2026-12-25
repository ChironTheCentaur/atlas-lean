/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantLogStability3D
public import MathlibExt.Analysis.Scattering.NearConstantPushGap3D

/-!
# A gauged bump: the change of coordinates in `log_stability_uncond` is needed

The example `log_stability_example` of `NearConstantLogStability3D` is a scalar bump `P = (s φ) • 1`.
Its data gap is `ε = 64 s` while `∫ |P|² = O(s²)`, so the bound already holds with `D = id`.
Here the bump is moved by a fixed change of coordinates `D₀`:
`P = D₀_*(1 + (s φ) • 1) - 1`. The data do not see `D₀` (`gapLe_push`), so the gap is still `≤ 64 s`,
while `∫ |P|² ≥ ∫ |D₀_* 1 - 1|² > 0` for every `s`. Hence for small `s` no bound of the form
`C ε^θ + C δ² / log(1/ε)⁵` (any `C`, any `θ > 0`) can hold with `D = id`.

`D₀` is a rotation of the `(x₀, x₁)` plane by the angle `t · ψ(‖x‖²)`, `ψ = 1` near `0` and
`ψ = 0` for `‖x‖ ≥ L/5`. It preserves `‖x‖`, so its inverse is the rotation by `-t · ψ(‖x‖²)`. The bump
`φ` is radial and lives in the core `‖x‖ < L/20` where `D₀` is a rigid rotation, so
`P = (D₀_* 1 - 1) + (s φ) • 1` with the two terms never overlapping.

## Main results

* `eventually_small_of_param`: a jointly smooth family `f t` with `f 0 = 0` and support in a fixed
  compact set is `Cⁿ`-small for `t` near `0`.
* `rotDiffeo`: the rotation `D₀` as a `CubeDiffeo L`, identity off the ball of radius `L/5`.
* `gauged_family`: for every `0 < δ ≤ 1/6` there are `t`, `c₀ > 0` and `s₁ > 0` such that for
  `0 < s ≤ s₁` the perturbation `P_s = D₀_*(1 + (s φ) • 1) - 1` meets every hypothesis of
  `log_stability_uncond` with gap `64 s`, and `c₀ ≤ ∫ |P_s|²`.
* `gauge_needed`: for every `δ₁ > 0`, `C` and `θ > 0` there is such a `P` with `0 < ε < 1` and
  `C ε^θ + C δ² / log(1/ε)⁵ < ∫ |P|²`, the left side of the bound for `D = id`.
* `log_stability_needs_gauge`: for the constants of `log_stability_uncond` there is a perturbation
  meeting all its hypotheses for which every admissible `D` moves some point.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

namespace MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D
open scoped ContDiff Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantPushGap3D
open MathlibExt.Analysis.Scattering.NearConstantLogStability3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Smallness of a jointly smooth family -/

theorem iteratedFDeriv_slice {f : ℝ → R3 → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (k : ℕ) (t : ℝ) (y : R3) :
    iteratedFDeriv ℝ k (f t) y = (iteratedFDeriv ℝ k (Function.uncurry f) (t, y)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ ℝ R3) := by
  set g : ℝ × R3 → ℝ := fun z => Function.uncurry f ((t, 0) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have e : f t = g ∘ ContinuousLinearMap.inr ℝ ℝ R3 := by
    funext y; simp [g, Function.uncurry]
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ (by exact_mod_cast le_top)]
  congr 1
  simp only [g]
  rw [iteratedFDeriv_comp_add_left]
  simp

theorem continuous_slice {f : ℝ → R3 → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) :
    Continuous fun p : ℝ × R3 => iteratedFDeriv ℝ k (f p.1) p.2 := by
  have h := (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℝ)
    (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ R3)).continuous.comp
    (hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))
  refine h.congr fun p => ?_
  simp only [Function.comp_apply, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  rw [iteratedFDeriv_slice hf]

theorem eventually_small_of_param {f : ℝ → R3 → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h0 : ∀ y, f 0 y = 0) {K : Set R3} (hK : IsCompact K)
    (hzero : ∀ t y, y ∉ K → f t y = 0) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Small n δ (f t) := by
  have hsl : ∀ t, ContDiff ℝ ∞ (f t) := fun t =>
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hout : ∀ t y k, y ∉ K → iteratedFDeriv ℝ k (f t) y = 0 := by
    intro t y k hy
    have hev : f t =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz using hzero t z hz
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
  have hk : ∀ k ∈ Finset.range (n + 1), ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K,
      ‖iteratedFDeriv ℝ k (f t) y‖ < δ := by
    intro k _
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc := ((continuous_slice hf k).norm).continuousAt (x := ((0 : ℝ), y))
    have hz : ‖iteratedFDeriv ℝ k (f 0) y‖ = 0 := by
      have : f 0 = fun _ => (0 : ℝ) := funext h0
      rw [this]; simp
    have hlt : ‖iteratedFDeriv ℝ k (f ((0 : ℝ), y).1) ((0 : ℝ), y).2‖ < δ := by
      simp only; rw [hz]; exact hδ
    exact hc.eventually (gt_mem_nhds hlt)
  rw [← Finset.eventually_all] at hk
  filter_upwards [hk] with t ht
  refine ⟨(hsl t).of_le (by exact_mod_cast le_top), fun k hkn y => ?_⟩
  by_cases hy : y ∈ K
  · exact (ht k (Finset.mem_range.2 (by omega)) y hy).le
  · rw [hout t y k hy, norm_zero]; exact hδ.le

/-! ### The rotation -/

/-- Radial profile: `1` for `u ≤ r²`, `0` for `u ≥ R²`. -/
def prof (r R u : ℝ) : ℝ := Real.smoothTransition ((R ^ 2 - u) / (R ^ 2 - r ^ 2))

/-- Rotation by `θ` in the `(x₀, x₁)` plane. -/
def rot (θ : ℝ) (x : R3) : R3 := !₂[cos θ * x 0 - sin θ * x 1, sin θ * x 0 + cos θ * x 1, x 2]

/-- Rotation by the angle `t · prof(‖x‖²)`. -/
def rotF (r R t : ℝ) (x : R3) : R3 := rot (t * prof r R (‖x‖ ^ 2)) x

theorem norm_sq_eq3 (x : R3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]

@[simp] theorem rot_apply0 (θ : ℝ) (x : R3) : rot θ x 0 = cos θ * x 0 - sin θ * x 1 := rfl
@[simp] theorem rot_apply1 (θ : ℝ) (x : R3) : rot θ x 1 = sin θ * x 0 + cos θ * x 1 := rfl
@[simp] theorem rot_apply2 (θ : ℝ) (x : R3) : rot θ x 2 = x 2 := rfl

theorem norm_rot (θ : ℝ) (x : R3) : ‖rot θ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_eq3, norm_sq_eq3]; simp only [rot_apply0, rot_apply1, rot_apply2]
  have := sin_sq_add_cos_sq θ
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * this

theorem rot_neg_rot (θ : ℝ) (x : R3) : rot (-θ) (rot θ x) = x := by
  have := sin_sq_add_cos_sq θ
  ext i; fin_cases i
  · simp [cos_neg, sin_neg]; linear_combination x 0 * this
  · simp [cos_neg, sin_neg]; linear_combination x 1 * this
  · simp

theorem rotF_neg (r R t : ℝ) (x : R3) : rotF r R (-t) (rotF r R t x) = x := by
  unfold rotF; rw [norm_rot, neg_mul, rot_neg_rot]

theorem rot_zero (x : R3) : rot 0 x = x := by
  ext i; fin_cases i <;> simp

theorem contDiff_ang (r R : ℝ) : ContDiff ℝ ∞ fun p : ℝ × R3 => p.1 * prof r R (‖p.2‖ ^ 2) := by
  refine contDiff_fst.mul ?_
  exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const _)

theorem contDiff_rotF (r R : ℝ) : ContDiff ℝ ∞ fun p : ℝ × R3 => rotF r R p.1 p.2 := by
  have ha := contDiff_ang r R
  have hc := Real.contDiff_cos.comp ha
  have hs := Real.contDiff_sin.comp ha
  have h0 : ContDiff ℝ ∞ fun p : ℝ × R3 => p.2 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × R3 => p.2 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × R3 => p.2 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact (hc.mul h0).sub (hs.mul h1)
  · exact (hs.mul h0).add (hc.mul h1)
  · exact h2

theorem contDiff_rotF_t (r R t : ℝ) : ContDiff ℝ ∞ (rotF r R t) := by
  have hi : ContDiff ℝ ∞ fun x : R3 => ((t, x) : ℝ × R3) := contDiff_const.prodMk contDiff_id
  have := (contDiff_rotF r R).comp hi
  simp only [Function.comp_def] at this
  exact this

theorem contDiff_prof (r R : ℝ) : ContDiff ℝ ∞ (prof r R) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_const.sub contDiff_id).div_const _)

/-- Directional derivative of a coordinate of `rotF` from an explicit one-variable derivative. -/
theorem fderiv_rotF_eq {r R t : ℝ} {x e : R3} {i : Fin 3} {g : ℝ → ℝ} {d : ℝ}
    (hg : ∀ h, rotF r R t (x + h • e) i = g h) (hd : HasDerivAt g d 0) :
    fderiv ℝ (rotF r R t) x e i = d := by
  have hF : HasFDerivAt (rotF r R t) (fderiv ℝ (rotF r R t) x) x :=
    ((contDiff_rotF_t r R t).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun h : ℝ => x + h • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h1 := (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hF.comp_hasDerivAt_of_eq 0 hl (by simp))
  have e2 : ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ) ∘ rotF r R t ∘ fun h : ℝ => x + h • e) = g := by
    funext h; simp [hg h]
  rw [e2] at h1
  simpa using h1.unique hd

theorem hasDerivAt_ang (r R t ρ : ℝ) (q : ℝ → ℝ) (q' : ℝ) (hq : HasDerivAt q q' 0) :
    HasDerivAt (fun h => t * prof r R (q h)) (t * (deriv (prof r R) (q 0) * q')) 0 := by
  have hp : HasDerivAt (prof r R) (deriv (prof r R) (q 0)) (q 0) :=
    ((contDiff_prof r R).differentiable (by simp)).differentiableAt.hasDerivAt
  exact (hp.comp 0 hq).const_mul t

section cols
variable (r R t ρ : ℝ)

/-- The angle derivative along `e₀` at `ρ e₀`. -/
def angD : ℝ := t * (deriv (prof r R) (ρ ^ 2) * (2 * ρ))

theorem single_add (h : ℝ) (j : Fin 3) :
    EuclideanSpace.single (0 : Fin 3) ρ + h • EuclideanSpace.single j (1 : ℝ) =
      (EuclideanSpace.single (0 : Fin 3) ρ + EuclideanSpace.single j h) := by
  ext i; simp [PiLp.single_apply]

theorem col0 :
    fderiv ℝ (rotF r R t) (EuclideanSpace.single 0 ρ) (EuclideanSpace.single 0 1) 0 =
      cos (t * prof r R (ρ ^ 2)) - ρ * angD r R t ρ * sin (t * prof r R (ρ ^ 2)) ∧
    fderiv ℝ (rotF r R t) (EuclideanSpace.single 0 ρ) (EuclideanSpace.single 0 1) 1 =
      sin (t * prof r R (ρ ^ 2)) + ρ * angD r R t ρ * cos (t * prof r R (ρ ^ 2)) ∧
    fderiv ℝ (rotF r R t) (EuclideanSpace.single 0 ρ) (EuclideanSpace.single 0 1) 2 = 0 := by
  have hn : ∀ h : ℝ, ‖EuclideanSpace.single (0 : Fin 3) ρ + h • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2
      = (ρ + h) ^ 2 := fun h => by
    rw [norm_sq_eq3]; simp [PiLp.single_apply]
  have hq : HasDerivAt (fun h : ℝ => (ρ + h) ^ 2) (2 * ρ) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add ρ).fun_pow 2
    simpa using this
  have ha := hasDerivAt_ang r R t ρ _ _ hq
  simp only [add_zero] at ha
  have hl : HasDerivAt (fun h : ℝ => ρ + h) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add ρ
  refine ⟨fderiv_rotF_eq (g := fun h => cos (t * prof r R ((ρ + h) ^ 2)) * (ρ + h)) (fun h => ?_) ?_,
    fderiv_rotF_eq (g := fun h => sin (t * prof r R ((ρ + h) ^ 2)) * (ρ + h)) (fun h => ?_) ?_,
    fderiv_rotF_eq (g := fun _ => 0) (fun h => ?_) (hasDerivAt_const _ _)⟩
  · simp only [rotF, hn, rot_apply0]; simp [PiLp.single_apply]
  · convert (ha.cos).mul hl using 1; simp [angD]; ring
  · simp only [rotF, hn, rot_apply1]; simp [PiLp.single_apply]
  · convert (ha.sin).mul hl using 1; simp [angD]; ring
  · simp only [rotF, rot_apply2]; simp [PiLp.single_apply]

theorem col2 :
    fderiv ℝ (rotF r R t) (EuclideanSpace.single 0 ρ) (EuclideanSpace.single 2 1) 0 = 0 ∧
    fderiv ℝ (rotF r R t) (EuclideanSpace.single 0 ρ) (EuclideanSpace.single 2 1) 1 = 0 ∧
    fderiv ℝ (rotF r R t) (EuclideanSpace.single 0 ρ) (EuclideanSpace.single 2 1) 2 = 1 := by
  have hn : ∀ h : ℝ, ‖EuclideanSpace.single (0 : Fin 3) ρ + h • EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2
      = ρ ^ 2 + h ^ 2 := fun h => by
    rw [norm_sq_eq3]; simp [PiLp.single_apply]
  have hq : HasDerivAt (fun h : ℝ => ρ ^ 2 + h ^ 2) 0 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add (ρ ^ 2)
    simpa using this
  have ha := hasDerivAt_ang r R t ρ _ _ hq
  refine ⟨fderiv_rotF_eq (g := fun h => cos (t * prof r R (ρ ^ 2 + h ^ 2)) * ρ) (fun h => ?_) ?_,
    fderiv_rotF_eq (g := fun h => sin (t * prof r R (ρ ^ 2 + h ^ 2)) * ρ) (fun h => ?_) ?_,
    fderiv_rotF_eq (g := fun h => h) (fun h => ?_) (hasDerivAt_id _)⟩
  · simp only [rotF, hn, rot_apply0]; simp [PiLp.single_apply]
  · convert (ha.cos).mul_const ρ using 1; simp
  · simp only [rotF, hn, rot_apply1]; simp [PiLp.single_apply]
  · convert (ha.sin).mul_const ρ using 1; simp
  · simp only [rotF, rot_apply2]; simp [PiLp.single_apply]

end cols


/-! ### The change of coordinates `D₀` -/

theorem abs_apply_le_norm (x : R3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have h : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq3]; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 (by rwa [sq_abs])

theorem prof_eq_zero {r R u : ℝ} (hrR : r ^ 2 < R ^ 2) (hu : R ^ 2 ≤ u) : prof r R u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem prof_eq_one {r R u : ℝ} (hrR : r ^ 2 < R ^ 2) (hu : u ≤ r ^ 2) : prof r R u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem rotF_of_norm_ge {r R t : ℝ} {x : R3} (hrR : r ^ 2 < R ^ 2) (hx : R ≤ ‖x‖) (hR : 0 ≤ R) :
    rotF r R t x = x := by
  unfold rotF
  rw [prof_eq_zero hrR (pow_le_pow_left₀ hR hx 2), mul_zero, rot_zero]

theorem rotF_zero (r R : ℝ) : rotF r R 0 = id := by
  funext x; simp [rotF, rot_zero]

/-- `rot θ` as a continuous linear map. -/
def rotL (θ : ℝ) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := rot θ
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }

theorem rotL_apply (θ : ℝ) (x : R3) : rotL θ x = rot θ x := rfl

/-- In the core `‖x‖ < r` the map is the rigid rotation by `t`. -/
theorem fderiv_rotF_core {r R t : ℝ} (hrR : r ^ 2 < R ^ 2) {x : R3} (hx : ‖x‖ < r) :
    fderiv ℝ (rotF r R t) x = rotL t := by
  have hev : rotF r R t =ᶠ[𝓝 x] rotL t := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.2 hx)] with y hy
    have hy' : ‖y‖ < r := by
      have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      have h2 := norm_sub_norm_le y x
      rw [Metric.mem_ball, dist_eq_norm] at hy
      linarith
    have hr : 0 ≤ r := (norm_nonneg x).trans hx.le
    rw [rotL_apply, rotF, prof_eq_one hrR (pow_le_pow_left₀ (norm_nonneg y) hy'.le 2), mul_one]
  rw [hev.fderiv_eq, ContinuousLinearMap.fderiv]

/-- The rotation matrix. -/
def rotM (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1]

theorem clmToMat_rotL (θ : ℝ) : clmToMat (rotL θ) = rotM θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clmToMat, rotL_apply, rotM, PiLp.single_apply]

theorem pushforwardMatAt_rotM (θ : ℝ) : pushforwardMatAt (rotM θ) 1 = 1 := by
  have hs := sin_sq_add_cos_sq θ
  have hd : (rotM θ).det = 1 := by
    rw [Matrix.det_fin_three]; simp [rotM]; linear_combination hs
  unfold pushforwardMatAt
  rw [hd, abs_one, inv_one, one_smul, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | linear_combination hs | ring

variable {L : ℝ}

/-- The radii: rotation profile `1` for `‖x‖ ≤ L/10`, `0` for `‖x‖ ≥ L/5`. -/
abbrev rIn (L : ℝ) : ℝ := L / 10
abbrev rOut (L : ℝ) : ℝ := L / 5

theorem rIn_sq_lt (hL : 0 < L) : rIn L ^ 2 < rOut L ^ 2 := by
  unfold rIn rOut; nlinarith

/-- **`D₀`**: rotation by `t · ψ(‖x‖²)` in the `(x₀, x₁)` plane, the identity for `‖x‖ ≥ L/5`. -/
def rotDiffeo (hL : 0 < L) (t : ℝ) : CubeDiffeo L where
  F := rotF (rIn L) (rOut L) t
  G := rotF (rIn L) (rOut L) (-t)
  K := Metric.closedBall 0 (rOut L)
  smooth_F := (contDiff_rotF_t _ _ t).of_le (by norm_cast)
  smooth_G := (contDiff_rotF_t _ _ (-t)).of_le (by norm_cast)
  left_inv := rotF_neg _ _ t
  right_inv := fun x => by simpa using rotF_neg (rIn L) (rOut L) (-t) x
  compact := isCompact_closedBall _ _
  inside := fun x hx i => by
    have := abs_apply_le_norm x i
    rw [mem_closedBall_zero_iff] at hx
    unfold rOut at hx
    linarith
  fix := fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact rotF_of_norm_ge (rIn_sq_lt hL) hx.le (by positivity)

theorem rotDiffeo_F (hL : 0 < L) (t : ℝ) : (rotDiffeo hL t).F = rotF (rIn L) (rOut L) t := rfl
theorem rotDiffeo_G (hL : 0 < L) (t : ℝ) : (rotDiffeo hL t).G = rotF (rIn L) (rOut L) (-t) := rfl

/-- `D₀` fixes every point with some `L/2 ≤ |x j|`. -/
theorem rotDiffeo_fix (hL : 0 < L) (t : ℝ) (x : R3) (hx : ∃ j, L / 2 ≤ |x j|) :
    (rotDiffeo hL t).F x = x := by
  obtain ⟨j, hj⟩ := hx
  have := abs_apply_le_norm x j
  exact rotF_of_norm_ge (rIn_sq_lt hL) (by unfold rOut; linarith) (by positivity)

theorem norm_rotF (r R t : ℝ) (x : R3) : ‖rotF r R t x‖ = ‖x‖ := by
  have := norm_rot (t * prof r R (‖x‖ ^ 2)) x
  rw [← rotF] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- In the core `‖y‖ < L/10`, `D₀_* 1 = 1`. -/
theorem push_one_core (hL : 0 < L) (t : ℝ) {y : R3} (hy : ‖y‖ < rIn L) :
    (rotDiffeo hL t).push (fun _ => 1) y = 1 := by
  rw [CubeDiffeo.push_apply]
  have hG : ‖(rotDiffeo hL t).G y‖ < rIn L := by rw [rotDiffeo_G, norm_rotF]; exact hy
  rw [CubeDiffeo.jac, rotDiffeo_F, fderiv_rotF_core (rIn_sq_lt hL) hG, clmToMat_rotL,
    pushforwardMatAt_rotM]

/-- `D₀_* (a • 1) = a ∘ D₀⁻¹ • D₀_* 1`. -/
theorem push_smul_one (hL : 0 < L) (t : ℝ) (a : R3 → ℝ) (y : R3) :
    (rotDiffeo hL t).push (fun x => a x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) y =
      a ((rotDiffeo hL t).G y) • (rotDiffeo hL t).push (fun _ => 1) y := by
  simp only [CubeDiffeo.push_apply, pushforwardMatAt, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_comm _ _ _

/-! ### `D₀_* 1 - 1` is jointly smooth in `(t, y)` and small for small `t` -/

/-- The Jacobian of `D₀` at `D₀⁻¹ y`, as a function of `(t, y)`. -/
def jacP (L : ℝ) (p : ℝ × R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  clmToMat (fderiv ℝ (rotF (rIn L) (rOut L) p.1) (rotF (rIn L) (rOut L) (-p.1) p.2))

theorem jacP_eq (hL : 0 < L) (p : ℝ × R3) :
    jacP L p = (rotDiffeo hL p.1).jac ((rotDiffeo hL p.1).G p.2) := rfl

theorem contDiff_jacP (L : ℝ) (i j : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × R3 => jacP L p i j := by
  have hf : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × R3) (x : R3) => rotF (rIn L) (rOut L) p.1 x) := by
    have hi : ContDiff ℝ ∞ fun q : (ℝ × R3) × R3 => ((q.1.1, q.2) : ℝ × R3) :=
      (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    have := (contDiff_rotF (rIn L) (rOut L)).comp hi
    simp only [Function.comp_def] at this
    exact this
  have hg : ContDiff ℝ ∞ fun p : ℝ × R3 => rotF (rIn L) (rOut L) (-p.1) p.2 := by
    have hi : ContDiff ℝ ∞ fun p : ℝ × R3 => ((-p.1, p.2) : ℝ × R3) :=
      contDiff_fst.neg.prodMk contDiff_snd
    have := (contDiff_rotF (rIn L) (rOut L)).comp hi
    simp only [Function.comp_def] at this
    exact this
  have hd := hf.fderiv hg (by simp)
  exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp (hd.clm_apply contDiff_const)

/-- The entries of `D₀_* 1 - 1` as a function of `(t, y)`. -/
def qe (hL : 0 < L) (i j : Fin 3) (t : ℝ) (y : R3) : ℝ :=
  ((rotDiffeo hL t).push (fun _ => 1) y - 1) i j

theorem contDiff_qe (hL : 0 < L) (i j : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (qe hL i j)) := by
  have h : ∀ a b, ContDiff ℝ ∞ fun p : ℝ × R3 => jacP L p a b := contDiff_jacP L
  have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
  have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
  have h20 := h 2 0; have h21 := h 2 1; have h22 := h 2 2
  have hdet : ContDiff ℝ ∞ fun p : ℝ × R3 => (jacP L p).det := by
    simp only [Matrix.det_fin_three]; fun_prop
  have hne : ∀ p : ℝ × R3, (jacP L p).det ≠ 0 := fun p => by
    rw [jacP_eq hL]; exact CubeDiffeo.det_jac_ne _ _
  have hinv : ContDiff ℝ ∞ fun p : ℝ × R3 => |(jacP L p).det|⁻¹ := by
    rw [contDiff_iff_contDiffAt]; intro p
    have ha : ContDiffAt ℝ ∞ (fun p : ℝ × R3 => |(jacP L p).det|) p :=
      ContDiffAt.comp (g := fun x : ℝ => |x|) p (contDiffAt_abs (n := (⊤ : ℕ∞)) (hne p))
        hdet.contDiffAt
    exact ha.inv (abs_ne_zero.2 (hne p))
  have e : Function.uncurry (qe hL i j) = fun p : ℝ × R3 =>
      |(jacP L p).det|⁻¹ * (∑ k, jacP L p i k * jacP L p j k) - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    funext p
    simp only [Function.uncurry, qe, CubeDiffeo.push_apply, ← jacP_eq hL, pushforwardMatAt,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
  rw [e]
  refine (hinv.mul ?_).sub contDiff_const
  simp only [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem qe_zero (hL : 0 < L) (i j : Fin 3) (y : R3) : qe hL i j 0 y = 0 := by
  have hF : (rotDiffeo hL 0).F = id := rotF_zero _ _
  have hJ : ∀ x, (rotDiffeo hL 0).jac x = 1 := fun x => by
    rw [CubeDiffeo.jac, hF, fderiv_id, CubeDiffeo.clmToMat_id']
  simp [qe, CubeDiffeo.push_apply, hJ, pushforwardMatAt]

theorem qe_out (hL : 0 < L) (i j : Fin 3) (t : ℝ) {y : R3}
    (hy : y ∉ Metric.closedBall (0 : R3) (rOut L)) : qe hL i j t y = 0 := by
  simp [qe, CubeDiffeo.push_of_not_mem _ _ (show y ∉ (rotDiffeo hL t).K from hy)]

/-- For `t` near `0`, `D₀_* 1 - 1` is `C¹⁸`-small. -/
theorem eventually_mSmall_push (hL : 0 < L) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), MSmall n δ fun y => (rotDiffeo hL t).push (fun _ => 1) y - 1 := by
  have h : ∀ i j : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ), Small n δ (qe hL i j t) := fun i j =>
    eventually_small_of_param (contDiff_qe hL i j) (qe_zero hL i j) (isCompact_closedBall _ _)
      (fun t y hy => qe_out hL i j t hy) n hδ
  have h' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin 3, Small n δ (qe hL i j t) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h i j
  filter_upwards [h'] with t ht i j using ht i j

/-! ### `D₀_* 1 ≠ 1` somewhere, so `∫ |D₀_* 1 - 1|² > 0` -/

theorem contDiff_prof' (r R : ℝ) : Differentiable ℝ (prof r R) :=
  (contDiff_prof r R).differentiable (by simp)

/-- The profile has a non-zero slope somewhere in `(r², R²)`. -/
theorem exists_deriv_prof_ne {r R : ℝ} (hrR : r ^ 2 < R ^ 2) :
    ∃ u ∈ Ioo (r ^ 2) (R ^ 2), deriv (prof r R) u ≠ 0 := by
  obtain ⟨u, hu, hd⟩ := exists_deriv_eq_slope (prof r R) hrR
    (contDiff_prof' r R).continuous.continuousOn (contDiff_prof' r R).differentiableOn
  refine ⟨u, hu, ?_⟩
  rw [hd, prof_eq_zero hrR le_rfl, prof_eq_one hrR le_rfl]
  exact div_ne_zero (by norm_num) (by linarith)

/-- A matrix whose first column has squared length `1 + (ρa)²` and whose last column is `e₂` is not
pushed to `1`. -/
theorem pushforwardMatAt_ne_one {J : Matrix (Fin 3) (Fin 3) ℝ} {α b : ℝ} (hdet : J.det ≠ 0)
    (h00 : J 0 0 = cos α - b * sin α) (h10 : J 1 0 = sin α + b * cos α) (h20 : J 2 0 = 0)
    (h02 : J 0 2 = 0) (h12 : J 1 2 = 0) (h22 : J 2 2 = 1) (hb : b ≠ 0) :
    pushforwardMatAt J 1 ≠ 1 := by
  intro h
  set c := |J.det| with hc_def
  have hc : 0 < c := abs_pos.2 hdet
  unfold pushforwardMatAt at h
  rw [Matrix.mul_one] at h
  have h1 : J * Jᵀ = c • 1 := by
    have := congrArg (fun M => c • M) h
    simp only [smul_smul] at this
    rwa [hc_def, mul_inv_cancel₀ (abs_pos.2 hdet).ne', one_smul] at this
  have h2 : (c⁻¹ • Jᵀ) * J = 1 := by
    apply mul_eq_one_comm.1
    rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have h3 : Jᵀ * J = c • 1 := by
    have := congrArg (fun M => c • M) h2
    simp only [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at this
    exact this
  have e0 := congrFun (congrFun h3 0) 0
  have e2 := congrFun (congrFun h3 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at e0 e2
  rw [h00, h10, h20] at e0
  rw [h02, h12, h22] at e2
  have hs := sin_sq_add_cos_sq α
  have : b ^ 2 = 0 := by linear_combination e0 - e2 - (1 + b ^ 2) * hs
  exact hb (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

/-- `D₀_* 1 ≠ 1` at `D₀(ρ e₀)` for a suitable `ρ`, when `t ≠ 0`. -/
theorem exists_push_one_ne (hL : 0 < L) {t : ℝ} (ht : t ≠ 0) :
    ∃ y : R3, (rotDiffeo hL t).push (fun _ => 1) y ≠ 1 := by
  obtain ⟨u, hu, hd⟩ := exists_deriv_prof_ne (rIn_sq_lt hL)
  have hu0 : 0 < u := lt_of_le_of_lt (sq_nonneg _) hu.1
  set ρ := Real.sqrt u
  have hρ : 0 < ρ := Real.sqrt_pos.2 hu0
  have hρ2 : ρ ^ 2 = u := Real.sq_sqrt hu0.le
  refine ⟨(rotDiffeo hL t).F (EuclideanSpace.single 0 ρ), ?_⟩
  rw [CubeDiffeo.push_F]
  obtain ⟨c00, c10, c20⟩ := col0 (rIn L) (rOut L) t ρ
  obtain ⟨c02, c12, c22⟩ := col2 (rIn L) (rOut L) t ρ
  refine pushforwardMatAt_ne_one (CubeDiffeo.det_jac_ne _ _) c00 c10 c20 c02 c12 c22 ?_
  unfold angD
  rw [hρ2]
  have : (2 : ℝ) * ρ ≠ 0 := by positivity
  exact mul_ne_zero hρ.ne' (mul_ne_zero ht (mul_ne_zero hd this))

theorem frobSq_nonneg (M : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq M := by
  unfold frobSq; positivity

theorem frobSq_eq_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (h : frobSq M = 0) : M = 0 := by
  unfold frobSq at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h
  ext i j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 (hi i (Finset.mem_univ _)) j
    (Finset.mem_univ _)
  simpa using this

theorem continuous_qe (hL : 0 < L) (i j : Fin 3) (t : ℝ) : Continuous (qe hL i j t) := by
  have hi : Continuous fun y : R3 => ((t, y) : ℝ × R3) := continuous_const.prodMk continuous_id
  have := (contDiff_qe hL i j).continuous.comp hi
  simpa [Function.comp_def, Function.uncurry] using this

/-- **The pure-gauge part has positive size.** For `t ≠ 0`, `∫ |D₀_* 1 - 1|² > 0`. -/
theorem integral_frobSq_push_pos (hL : 0 < L) {t : ℝ} (ht : t ≠ 0) :
    0 < ∫ y, frobSq ((rotDiffeo hL t).push (fun _ => 1) y - 1) := by
  obtain ⟨y₀, hy₀⟩ := exists_push_one_ne hL ht
  have e : (fun y => frobSq ((rotDiffeo hL t).push (fun _ => 1) y - 1)) =
      fun y => ∑ i, ∑ j, qe hL i j t y ^ 2 := rfl
  rw [e]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := y₀) ?_ ?_ ?_ ?_
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_qe hL i j t).pow 2
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (rOut L)) fun y hy => ?_
    simp [qe_out hL _ _ t hy]
  · intro y; positivity
  · intro h
    exact hy₀ (sub_eq_zero.1 (frobSq_eq_zero h))

/-! ### The bump, and the decomposition `P = (D₀_* 1 - 1) + (s φ) • 1` -/

/-- A radial bump: `1` for `‖x‖ ≤ L/40`, `0` for `‖x‖ ≥ L/20`. -/
def bump (L : ℝ) (x : R3) : ℝ := prof (L / 40) (L / 20) (‖x‖ ^ 2)

theorem bump_sq_lt (hL : 0 < L) : (L / 40) ^ 2 < (L / 20) ^ 2 := by nlinarith

theorem contDiff_bump (L : ℝ) : ContDiff ℝ ∞ (bump L) :=
  (contDiff_prof _ _).comp (contDiff_norm_sq ℝ)

theorem bump_nonneg (L : ℝ) (x : R3) : 0 ≤ bump L x := Real.smoothTransition.nonneg _
theorem bump_le_one (L : ℝ) (x : R3) : bump L x ≤ 1 := Real.smoothTransition.le_one _

theorem bump_eq_zero (hL : 0 < L) {x : R3} (hx : L / 20 ≤ ‖x‖) : bump L x = 0 :=
  prof_eq_zero (bump_sq_lt hL) (pow_le_pow_left₀ (by positivity) hx 2)

theorem bump_zero (hL : 0 < L) : bump L 0 = 1 :=
  prof_eq_one (bump_sq_lt hL) (by simp; positivity)

theorem bump_rotF (r R t : ℝ) (x : R3) : bump L (rotF r R t x) = bump L x := by
  simp only [bump, norm_rotF]

theorem norm_lt_of_bump_ne (hL : 0 < L) {x : R3} (hx : bump L x ≠ 0) : ‖x‖ < L / 20 := by
  by_contra h; exact hx (bump_eq_zero hL (not_lt.1 h))

/-- The gauged bump `P = D₀_*(1 + (s φ) • 1) - 1`. -/
def gaugedP (hL : 0 < L) (t s : ℝ) (y : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (rotDiffeo hL t).push (fun x => 1 + (s * bump L x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) y - 1

/-- **Decomposition.** `P = (D₀_* 1 - 1) + (s φ) • 1`; the two terms never overlap. -/
theorem gaugedP_eq (hL : 0 < L) (t s : ℝ) (y : R3) :
    gaugedP hL t s y = ((rotDiffeo hL t).push (fun _ => 1) y - 1) +
      (s * bump L y) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have e : (fun x => 1 + (s * bump L x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      fun x => (1 + s * bump L x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext x; rw [add_smul, one_smul]
  unfold gaugedP
  rw [e, push_smul_one, rotDiffeo_G, bump_rotF]
  by_cases hb : bump L y = 0
  · simp [hb]
  · have hy : ‖y‖ < rIn L := by have := norm_lt_of_bump_ne hL hb; unfold rIn; linarith
    rw [push_one_core hL t hy, add_smul, one_smul]
    abel

theorem push_one_eq_of_bump_ne (hL : 0 < L) (t : ℝ) {y : R3} (hb : bump L y ≠ 0) :
    (rotDiffeo hL t).push (fun _ => 1) y - 1 = 0 := by
  have hy : ‖y‖ < rIn L := by have := norm_lt_of_bump_ne hL hb; unfold rIn; linarith
  rw [push_one_core hL t hy, sub_self]

/-- Off the ball of radius `L/5`, `P = 0`. -/
theorem gaugedP_out (hL : 0 < L) (t s : ℝ) {y : R3} (hy : rOut L < ‖y‖) : gaugedP hL t s y = 0 := by
  have hK : y ∉ (rotDiffeo hL t).K := by
    show y ∉ Metric.closedBall 0 (rOut L); rw [mem_closedBall_zero_iff, not_le]; exact hy
  have hb : bump L y = 0 := bump_eq_zero hL (by unfold rOut at hy; linarith)
  simp [gaugedP, CubeDiffeo.push_of_not_mem _ _ hK, hb]

/-- `D₀⁻¹` undoes the gauge: `(D₀⁻¹)_*(1 + P) = 1 + (s φ) • 1`. -/
theorem symm_push_gaugedP (hL : 0 < L) (t s : ℝ) :
    (rotDiffeo hL t).symm.push (fun x => 1 + gaugedP hL t s x) =
      fun x => 1 + (s * bump L x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have e : (fun x => 1 + gaugedP hL t s x) =
      (rotDiffeo hL t).push (fun x => 1 + (s * bump L x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    funext x; simp [gaugedP]
  rw [e, CubeDiffeo.push_symm_push]

/-! ### Ellipticity and the transport of the gap -/

theorem elliptic_of_entries {P : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hs : ∀ x, (1 + P x).IsSymm)
    (hb : ∀ x i j, |P x i j| ≤ 1 / 6) : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x := by
  intro x
  refine ⟨hs x, fun v => ?_⟩
  have key : ∀ i j, |v i * P x i j * v j| ≤ (v i ^ 2 + v j ^ 2) / 12 := fun i j => by
    rw [abs_mul, abs_mul]
    have h1 := hb x i j
    have h2 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    calc |v i| * |P x i j| * |v j| = |P x i j| * (|v i| * |v j|) := by ring
      _ ≤ (1 / 6) * ((v i ^ 2 + v j ^ 2) / 2) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = _ := by ring
  set S := ∑ i, ∑ j, v i * P x i j * v j
  have hS : |S| ≤ (∑ i, v i ^ 2) / 2 := by
    calc |S| ≤ ∑ i, |∑ j, v i * P x i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |v i * P x i j * v j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, (v i ^ 2 + v j ^ 2) / 12 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
      _ = (∑ i, v i ^ 2) / 2 := by simp only [Fin.sum_univ_three]; ring
  have hd : dotProduct v ((1 + P x).mulVec v) = ∑ i, v i ^ 2 + S := by
    simp only [S, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_three]
    simp; ring
  rw [hd]
  have hpos : 0 ≤ ∑ i, v i ^ 2 := by positivity
  have := abs_le.1 hS
  constructor <;> linarith

theorem gapLe_congr {L c C ε : ℝ} (hL : 0 < L) (hc : 0 < c) {A A' B : AnisoMatR 3} (h : A = A')
    (hA : ∀ i j, Continuous fun x => A x i j) (hA' : ∀ i j, Continuous fun x => A' x i j)
    (hB : ∀ i j, Continuous fun x => B x i j) (hEA : IsAnisoElliptic c C A)
    (hEA' : IsAnisoElliptic c C A') (hEB : IsAnisoElliptic c C B)
    (hg : GapLe hL hc hA hB hEA hEB ε) : GapLe hL hc hA' hB hEA' hEB ε := by
  subst h; exact hg

/-! ### The family -/

theorem continuous_one_entries :
    ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
  fun _ _ => continuous_const

theorem hasCompactSupport_bump (hL : 0 < L) : HasCompactSupport (bump L) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) (L / 20)) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx; exact bump_eq_zero hL hx.le

/-- The scalar part `(s φ) • 1` is `C¹⁸`-small for small `s`. -/
theorem exists_mSmall_bump (hL : 0 < L) {η : ℝ} (hη : 0 < η) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 / 128 ∧ ∀ s, 0 ≤ s → s ≤ s₁ →
      MSmall 18 η fun x => (s * bump L x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hφs := contDiff_bump L
  have hbd : ∀ k : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ k (bump L) x‖ ≤ M := fun k =>
    (hφs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((hasCompactSupport_bump hL).iteratedFDeriv k)
  choose Mk hMk using hbd
  set M := ∑ k ∈ Finset.range 19, |Mk k| with hM_def
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨min (η / (M + 1)) (1 / 128), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun s hs0 hs1 => ?_⟩
  have hsM : s * M ≤ η := by
    have h1 : s ≤ η / (M + 1) := hs1.trans (min_le_left _ _)
    calc s * M ≤ η / (M + 1) * M := mul_le_mul_of_nonneg_right h1 hM
      _ ≤ η / (M + 1) * (M + 1) := by gcongr; linarith
      _ = η := by field_simp
  intro i j
  have e : (fun x => ((s * bump L x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) =
      (s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) • bump L := by
    funext x; simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]; ring
  have hc : |s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ s := by
    rw [Matrix.one_apply]; split_ifs <;> simp [abs_of_nonneg hs0, hs0]
  rw [e]
  refine ⟨by
    have := (hφs.of_le (m := ((18 : ℕ) : WithTop ℕ∞)) (by norm_cast)).const_smul
      (s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    exact this, fun k hk x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply
      ((hφs.of_le (m := ((k : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_top)).contDiffAt),
    norm_smul, Real.norm_eq_abs]
  have h1 : ‖iteratedFDeriv ℝ k (bump L) x‖ ≤ M :=
    (hMk k x).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun k => |Mk k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
  calc |s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| * ‖iteratedFDeriv ℝ k (bump L) x‖ ≤ s * M :=
        mul_le_mul hc h1 (norm_nonneg _) hs0
    _ ≤ η := hsM

theorem continuous_gaugedP (hL : 0 < L) (t s : ℝ) (i j : Fin 3) :
    Continuous fun y => gaugedP hL t s y i j := by
  have e : (fun y => gaugedP hL t s y i j) =
      fun y => qe hL i j t y + s * bump L y * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    funext y; rw [gaugedP_eq]; simp [qe]
  rw [e]
  exact (continuous_qe hL i j t).add (((contDiff_bump L).continuous.const_mul s).mul continuous_const)

theorem continuous_frobSq_gaugedP (hL : 0 < L) (t s : ℝ) :
    Continuous fun y => frobSq (gaugedP hL t s y) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_gaugedP hL t s i j).pow 2

/-- **The gauged family.** For every `0 < δ ≤ 1/6` there is a fixed rotation `D₀ = rotDiffeo hL t`
(`t ≠ 0`, identity wherever some `L/2 ≤ |x j|`), a constant `c₀ > 0` and `s₁ > 0` such that for every
`0 < s ≤ s₁` the perturbation `P = D₀_*(1 + (s φ) • 1) - 1` meets every hypothesis of
`log_stability_uncond` with constant `δ` and gap `64 s`, while `∫ |P|² ≥ c₀`. -/
theorem gauged_family (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) (hδ6 : δ ≤ 1 / 6) :
    ∃ t : ℝ, t ≠ 0 ∧ (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → (rotDiffeo hL t).F x = x) ∧
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 / 128 ∧ ∀ s : ℝ, 0 < s → s ≤ s₁ →
      ∃ (hPc : ∀ i j, Continuous fun x => (1 + gaugedP hL t s x) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + gaugedP hL t s x),
        MSmall 18 δ (gaugedP hL t s) ∧ (∀ x, x ∉ boxSetND b3 L → gaugedP hL t s x = 0) ∧
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc continuous_one_entries hE
          isAnisoElliptic_one' (64 * s) ∧
        c₀ ≤ ∫ y, frobSq (gaugedP hL t s y) := by
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨t, ht, ht0⟩ := ((eventually_mSmall_push hL 18 hδ2).filter_mono nhdsWithin_le_nhds
    |>.and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
  refine ⟨t, ht0, rotDiffeo_fix hL t, _, integral_frobSq_push_pos hL ht0, ?_⟩
  obtain ⟨s₁, hs₁, hs₁', hbump⟩ := exists_mSmall_bump hL hδ2
  refine ⟨s₁, hs₁, hs₁', fun s hs hss => ?_⟩
  set P := gaugedP hL t s with hP_def
  have hPeq : P = fun y => ((rotDiffeo hL t).push (fun _ => 1) y - 1) +
      (s * bump L y) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := funext (gaugedP_eq hL t s)
  have hsm : MSmall 18 δ P := by
    rw [hPeq]; have := ht.add (hbump s hs.le hss); rwa [add_halves] at this
  have hPc : ∀ i j, Continuous fun x => (1 + P x) i j := fun i j => by
    simp only [Matrix.add_apply]; exact continuous_const.add (continuous_gaugedP hL t s i j)
  set A : AnisoMatR 3 := fun x => 1 + (s * bump L x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hA1 : (fun x => 1 + P x) = (rotDiffeo hL t).push A := by
    funext x; simp [hP_def, gaugedP, A]
  have hsymA : ∀ x, (A x).IsSymm := fun x => Matrix.isSymm_one.add (Matrix.isSymm_one.smul _)
  have hsym : ∀ x, (1 + P x).IsSymm := fun x => by
    rw [show 1 + P x = (rotDiffeo hL t).push A x from congrFun hA1 x, CubeDiffeo.push_apply]
    exact CubeDiffeo.isSymm_pushforwardMatAt (hsymA _)
  have hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x :=
    elliptic_of_entries hsym fun x i j => ((hsm i j).abs_le x).trans hδ6
  refine ⟨hPc, hE, hsm, ?_, ?_, ?_⟩
  · intro x hx
    apply gaugedP_out hL t s
    have : ¬ ‖x‖ < L / 4 := fun h => hx (ball_subset_box (mem_ball_zero_iff.2 h))
    unfold rOut; linarith [not_lt.1 this]
  · have hs0 : ∀ x, 0 ≤ s * bump L x := fun x => mul_nonneg hs.le (bump_nonneg L x)
    have hs1 : ∀ x, s * bump L x ≤ 1 := fun x => by
      nlinarith [bump_nonneg L x, bump_le_one L x]
    have hAc := continuous_one_add_smul (((contDiff_bump L).continuous).const_mul s)
    have hAE := elliptic_scalar hs0 hs1
    have hg := gapLe_scalar hL (contDiff_bump L).continuous (bump_nonneg L) (bump_le_one L) hs.le hAc
      continuous_one_entries hAE isAnisoElliptic_one'
    have hPA : ∀ i j, Continuous fun x => (rotDiffeo hL t).push A x i j := fun i j => by
      rw [← hA1]; exact hPc i j
    have hEP : IsAnisoElliptic (1 / 2) 2 ((rotDiffeo hL t).push A) := by rw [← hA1]; exact hE
    have hg' := gapLe_push hL (by norm_num : (0 : ℝ) < 1 / 2) (rotDiffeo hL t) (rotDiffeo_fix hL t)
      hAc hAE hPA hEP continuous_one_entries isAnisoElliptic_one' hg
    exact gapLe_congr hL _ hA1.symm hPA hPc _ hEP hE _ hg'
  · -- `∫ |P|² ≥ ∫ |D₀_* 1 - 1|²`, pointwise
    have hQc : Continuous fun y => frobSq ((rotDiffeo hL t).push (fun _ => 1) y - 1) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (continuous_qe hL i j t).pow 2
    have hQs : HasCompactSupport fun y => frobSq ((rotDiffeo hL t).push (fun _ => 1) y - 1) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : R3) (rOut L)) fun y hy => by
        have := fun i j => qe_out hL i j t hy
        simp only [qe] at this
        simp [frobSq, this]
    have hPs : HasCompactSupport fun y => frobSq (P y) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : R3) (rOut L)) fun y hy => by
        rw [mem_closedBall_zero_iff, not_le] at hy
        simp [hP_def, gaugedP_out hL t s hy, frobSq]
    refine integral_mono (hQc.integrable_of_hasCompactSupport hQs)
      ((continuous_frobSq_gaugedP hL t s).integrable_of_hasCompactSupport hPs) fun y => ?_
    simp only [hP_def, gaugedP_eq]
    by_cases hb : bump L y = 0
    · simp [hb]
    · rw [push_one_eq_of_bump_ne hL t hb, zero_add]
      simp only [frobSq, Matrix.zero_apply]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity

/-! ### No bound of the form `C ε^θ + C δ² / log(1/ε)⁵` holds with `D = id` -/

/-- The right side of the bound tends to `0` with the gap. -/
theorem tendsto_rhs (C δ θ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun s : ℝ => C * (64 * s) ^ θ + C * δ ^ 2 / Real.log (64 * s)⁻¹ ^ 5)
      (𝓝[>] 0) (𝓝 0) := by
  have h64 : Tendsto (fun s : ℝ => 64 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_const_mul (64 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs using by
        simp only [mem_Ioi] at hs ⊢; positivity
  have hp : Tendsto (fun s : ℝ => (64 * s) ^ θ) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto
    rw [Real.zero_rpow hθ.ne'] at hc
    exact hc.comp (h64.mono_right nhdsWithin_le_nhds)
  have hl : Tendsto (fun s : ℝ => Real.log (64 * s)⁻¹ ^ 5) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : (5 : ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h64))
  have h2 := (tendsto_const_nhds (x := C * δ ^ 2)).div_atTop hl
  have := (hp.const_mul C).add h2
  simpa using this

/-- **The change of coordinates is needed (any exponent).** For every `δ₁ > 0`, every `C` and every
`θ > 0` there is a perturbation `P` meeting every hypothesis of `log_stability_uncond` (constant
`0 < δ ≤ δ₁`, gap `0 < ε < 1`) with `C ε^θ + C δ² / log(1/ε)⁵ < ∫ |P|²`. So the bound fails for
`D = id`. It is `P = D₀_*(1 + (s φ) • 1) - 1` (`gaugedP`) for small `s`. -/
theorem gauge_needed (hL : 0 < L) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (C θ : ℝ) (hθ : 0 < θ) :
    ∃ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x),
      0 < δ ∧ δ ≤ δ₁ ∧ MSmall 18 δ P ∧ (∀ x, x ∉ boxSetND b3 L → P x = 0) ∧ 0 < ε ∧ ε < 1 ∧
      GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc continuous_one_entries hE isAnisoElliptic_one' ε ∧
      C * ε ^ θ + C * δ ^ 2 / Real.log ε⁻¹ ^ 5 < ∫ y, frobSq (P y) := by
  set δ := min δ₁ (1 / 6)
  have hδ : 0 < δ := lt_min hδ₁ (by norm_num)
  obtain ⟨t, -, -, c₀, hc₀, s₁, hs₁, hs₁', h⟩ := gauged_family hL hδ (min_le_right _ _)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      C * (64 * s) ^ θ + C * δ ^ 2 / Real.log (64 * s)⁻¹ ^ 5 < c₀ ∧ s ∈ Ioo 0 s₁ :=
    ((tendsto_rhs C δ θ hθ).eventually (gt_mem_nhds hc₀)).and (Ioo_mem_nhdsGT hs₁)
  obtain ⟨s, hlt, hs0, hs1⟩ := hev.exists
  obtain ⟨hPc, hE, hsm, hsupp, hgap, hint⟩ := h s hs0 hs1.le
  refine ⟨δ, 64 * s, gaugedP hL t s, hPc, hE, hδ, min_le_left _ _, hsm, hsupp, by positivity,
    by linarith, hgap, lt_of_lt_of_le hlt hint⟩

/-- Pushing by a map that fixes every point changes nothing. -/
theorem push_of_fix {L' : ℝ} (D : CubeDiffeo L') (hD : ∀ x, D.F x = x) (A : AnisoMatR 3) :
    D.push A = A := by
  have hF : D.F = id := funext hD
  have hG : ∀ y, D.G y = y := fun y => by
    conv_lhs => rw [← hD y]
    exact D.left_inv y
  funext y
  rw [CubeDiffeo.push_apply, hG, CubeDiffeo.jac, hF, fderiv_id, CubeDiffeo.clmToMat_id']
  simp [pushforwardMatAt]

/-- **`log_stability_uncond` needs its change of coordinates.** For the constants `δ₁, C` it
provides, there is a perturbation `P` (the gauged bump) meeting every hypothesis, with gap
`0 < ε < 1`, for which the theorem's bound holds for its gauge `D` but fails for `D = id`; so every
`D` the theorem can return moves some point. -/
theorem log_stability_needs_gauge {L : ℝ} (hL : 0 < L) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∃ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
        (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x),
        0 < δ ∧ δ ≤ δ₁ ∧ MSmall 18 δ P ∧ (∀ x, x ∉ boxSetND b3 L → P x = 0) ∧ 0 < ε ∧ ε < 1 ∧
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc continuous_one_entries hE
          isAnisoElliptic_one' ε ∧
        ¬ (∫ y, frobSq ((fun x => 1 + P x) y - 1) ≤ C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) ∧
        ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → D.F x = x) ∧
          (∫ y, frobSq (D.push (fun x => 1 + P x) y - 1) ≤ C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) ∧
          ∃ x, D.F x ≠ x := by
  obtain ⟨δ₁, hδ₁, C, hC, hthm⟩ := log_stability_uncond hL
  obtain ⟨δ, ε, P, hPc, hE, hδ, hδδ₁, hsm, hsupp, hε0, hε1, hgap, hlt⟩ :=
    gauge_needed hL hδ₁ C 1 one_pos
  rw [Real.rpow_one] at hlt
  have hfail : ¬ (∫ y, frobSq ((fun x => 1 + P x) y - 1) ≤ C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) := by
    simp only [add_sub_cancel_left]; exact not_le.2 hlt
  obtain ⟨D, hD, -, hb⟩ := hthm δ ε P hPc continuous_one_entries hE isAnisoElliptic_one' hδδ₁ hsm
    hsupp hε0.le hgap
  have hb' := hb hε1
  refine ⟨δ₁, hδ₁, C, hC, δ, ε, P, hPc, hE, hδ, hδδ₁, hsm, hsupp, hε0, hε1, hgap, hfail, D, hD, hb', ?_⟩
  by_contra hfix
  have hfix' : ∀ x, D.F x = x := fun x => by
    by_contra h; exact hfix ⟨x, h⟩
  rw [push_of_fix D hfix'] at hb'
  exact hfail hb'

end MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D
