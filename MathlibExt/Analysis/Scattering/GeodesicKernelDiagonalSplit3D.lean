/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The curved X-ray kernel near the diagonal: Jacobian and split (BR-11a-2, rung 2)

`GeodesicExpMapKernelSplit3D` gives, for the geodesic family `φ` of a `C³` coercive metric, a local
`C²` inverse exponential map `ψ(z, y) = (y - z) + O(|y - z|²)`. This file computes the leading
behaviour of the kernel with weight `W(z, ω, t)`,
`K(z, y) = W(z, w/|w|, |w|) / (|w|² det D_w exp_z(w))` at `w = ψ(z, y)`.

## Main results

* `contDiffAt_expJac`, `expJac_zero`, `exists_expJac_sub_one_bound`: the Jacobian
  `det D_w exp_z(w)` is `C¹`, equals `1` at `w = 0`, and is `1 + O(|w|)`.
* `exists_curvedKernel_split`: near each `(z₀, z₀)`, off the diagonal,
  `K(z, y) = b(z, ω) |y - z|⁻² + c_diag(z, y) |y - z|⁻²` with `ω = (y - z)/|y - z|`,
  `b(z, ω) = W(z, ω, 0)`, `|c_diag| ≤ C₀ |y - z|` and `‖D c_diag‖ ≤ C₁`, `D` the full derivative in
  `(z, y)`.
* `exists_diagPart_bounds`: the same for any `C²` map `ψ` with `ψ = (y - z) + O(|y - z|²)` and any
  `C¹` density `j` that is `1` on the diagonal.

The gradient bound is the point: the direction `ω` has derivative of size `1/|y - z|`. In blown-up
variables, `w = r (ω + q)` with `r = |y - z|` and `q = O(r)`, `c_diag` is a difference
`Φ(z, ω, q, r, j) - Φ(z, ω, 0, 0, 1)` of values of one `C²` function `Φ = blowUp W`, so the terms
in which `ω` is differentiated carry a factor `O(r)`.

## Scope

* `c_diag` is controlled off the diagonal only, and only near one base point `(z₀, z₀)`; no
  uniformity in `z₀` is stated. In general `c_diag` does **not** extend to a differentiable function
  at the diagonal (for straight lines and `W = 1 + t` it is `|y - z|`, see the test file).
  The kernel estimate `DiagonalVanishingKernelL2ToH1_3D` asks for an amplitude that is
  differentiable everywhere with a continuous derivative, so it does not apply to `c_diag` as it
  stands. With a cut-off `χ` that is `1` near `0` it should be applied to
  `c_diag (1 - χ(|y - z|/ε))`, also cut off in `(z, y)`: both bounds are then uniform in `ε`, and
  the estimate can pass to `ε → 0`. A plain mollification loses the vanishing on the diagonal. None
  of this is done here.
* `b(z, ω) |y - z|⁻²` does not vanish on the diagonal and is not estimated here.
* That `K` is the kernel of the operator `f ↦ ∫∫ W(z, ω, t) f(γ_{z,ω}(t)) dt dω`, `t > 0`, is a
  change of variables that is **not** proved here. `K` is only the local part: rays that leave and
  return near `z` add further terms. For two-sided rays, `t < 0` gives a second kernel of the same
  form with weight `W(z, -ω, -t)`.
* `W` is a hypothesis: `C²` near `(z₀, ω, 0)` for each unit `ω`, with `ω` normalised in the
  Euclidean norm. So `t` is not arc length for `g`, and `W = 1` is not the X-ray transform in unit
  speed for `g`; that one has another weight. No parameter `h` and no cap.

The mathematics is classical (the parametrix of the geodesic X-ray transform); no novelty is
claimed.

## References

* P. Stefanov, G. Uhlmann, *Stability estimates for the X-ray transform of tensor fields and
  boundary rigidity*, Duke Math. J. 123 (2004), no. 3, 445-467,
  doi:10.1215/S0012-7094-04-12332-2 (kernel of the normal operator).
* M. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Chapter 3 (the exponential map).
-/

@[expose] public section

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

namespace MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A `C²` function near a compact set is Lipschitz, with Lipschitz derivative, uniformly. -/
theorem exists_uniform_C2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {Φ : X → ℝ} {K₀ : Set X} (hK₀ : IsCompact K₀)
    (hΦ : ∀ x ∈ K₀, ContDiffAt ℝ 2 Φ x) :
    ∃ δ > 0, ∃ M, 0 ≤ M ∧ ∀ k ∈ K₀, ∀ x y : X, dist x k ≤ δ → dist y k ≤ δ →
      ContDiffAt ℝ 2 Φ x ∧ |Φ x - Φ y| ≤ M * ‖x - y‖ ∧
        ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ M * ‖x - y‖ ∧ ‖fderiv ℝ Φ x‖ ≤ M := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have hN : IsOpen {x | ContDiffAt ℝ 2 Φ x} := isOpen_iff_mem_nhds.2 fun x hx =>
    ContDiffAt.eventually hx (by simp)
  obtain ⟨δ, hδ, hsub⟩ := hK₀.exists_cthickening_subset_open hN hΦ
  have hK : IsCompact (cthickening δ K₀) := hK₀.cthickening
  have h1 : LocallyLipschitzOn (cthickening δ K₀) Φ := fun x hx => by
    obtain ⟨L, t, ht, hL⟩ := (ContDiffAt.of_le (show ContDiffAt ℝ 2 Φ x from hsub hx)
      (m := 1) (by norm_num)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  have h2 : LocallyLipschitzOn (cthickening δ K₀) (fderiv ℝ Φ) := fun x hx => by
    obtain ⟨L, t, ht, hL⟩ := (ContDiffAt.fderiv_right
      (show ContDiffAt ℝ 2 Φ x from hsub hx) (m := 1) (by norm_num)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L₁, hL₁⟩ := h1.exists_lipschitzOnWith_of_compact hK
  obtain ⟨L₂, hL₂⟩ := h2.exists_lipschitzOnWith_of_compact hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hL₂.continuousOn
  refine ⟨δ, hδ, L₁ + L₂ + |B|, by positivity, fun k hk x y hx hy => ?_⟩
  have hxK : x ∈ cthickening δ K₀ := mem_cthickening_of_dist_le x k δ K₀ hk hx
  have hyK : y ∈ cthickening δ K₀ := mem_cthickening_of_dist_le y k δ K₀ hk hy
  have e1 := hL₁.dist_le_mul x hxK y hyK
  have e2 := hL₂.dist_le_mul x hxK y hyK
  rw [Real.dist_eq, dist_eq_norm] at e1
  rw [dist_eq_norm, dist_eq_norm] at e2
  have hn := norm_nonneg (x - y)
  have h3 : (0 : ℝ) ≤ L₁ := L₁.2
  have h4 : (0 : ℝ) ≤ L₂ := L₂.2
  have h5 := abs_nonneg B
  exact ⟨hsub hxK, e1.trans (by gcongr; linarith), e2.trans (by gcongr; linarith),
    (hB x hxK).trans (by linarith [le_abs_self B])⟩

/-- `|y - z|` has derivative at most `2`. -/
theorem exists_hasFDerivAt_dist {p : E3 × E3} (hne : p.2 - p.1 ≠ 0) :
    ∃ n' : E3 × E3 →L[ℝ] ℝ, HasFDerivAt (fun x : E3 × E3 => ‖x.2 - x.1‖) n' p ∧ ‖n'‖ ≤ 2 := by
  have hd : DifferentiableAt ℝ (fun x : E3 × E3 => ‖x.2 - x.1‖) p :=
    DifferentiableAt.norm ℝ (by fun_prop) hne
  have hL : LipschitzWith 2 (fun x : E3 × E3 => ‖x.2 - x.1‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    have e : x.2 - x.1 - (y.2 - y.1) = (x - y).2 - (x - y).1 := by simp; abel
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_fst_le (x - y)
    have h2 := norm_snd_le (x - y)
    push_cast; linarith
  exact ⟨_, hd.hasFDerivAt, by simpa using hd.hasFDerivAt.le_of_lipschitz hL⟩

/-- Dividing by `|y - z|` costs one power of `|y - z|` in the derivative. -/
theorem exists_hasFDerivAt_div_dist {f : E3 × E3 → E3} {f' : E3 × E3 →L[ℝ] E3} {p : E3 × E3}
    (hne : p.2 - p.1 ≠ 0) (hf : HasFDerivAt f f' p) :
    ∃ D : E3 × E3 →L[ℝ] E3, HasFDerivAt (fun x => ‖x.2 - x.1‖⁻¹ • f x) D p ∧
      ‖D‖ ≤ ‖f'‖ / ‖p.2 - p.1‖ + 2 * ‖f p‖ / ‖p.2 - p.1‖ ^ 2 := by
  obtain ⟨n', hn', hnb⟩ := exists_hasFDerivAt_dist hne
  have hr : 0 < ‖p.2 - p.1‖ := norm_pos_iff.2 hne
  have h1 := (hasDerivAt_inv hr.ne').comp_hasFDerivAt p hn'
  refine ⟨_, h1.smul hf, (norm_add_le _ _).trans ?_⟩
  have e1 : ‖(‖p.2 - p.1‖⁻¹) • f'‖ = ‖f'‖ / ‖p.2 - p.1‖ := by
    rw [norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  have e2 : ‖((-(‖p.2 - p.1‖ ^ 2)⁻¹) • n').smulRight (f p)‖ ≤
      2 * ‖f p‖ / ‖p.2 - p.1‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg, norm_inv, norm_pow,
      norm_norm, div_eq_mul_inv]
    calc _ ≤ (‖p.2 - p.1‖ ^ 2)⁻¹ * 2 * ‖f p‖ := by gcongr
      _ = _ := by ring
  exact add_le_add e1.le e2

/-- The unit direction `(y - z) / |y - z|` has derivative at most `4 / |y - z|`. -/
theorem exists_hasFDerivAt_direction {p : E3 × E3} (hne : p.2 - p.1 ≠ 0) :
    ∃ o' : E3 × E3 →L[ℝ] E3, HasFDerivAt (fun x : E3 × E3 => ‖x.2 - x.1‖⁻¹ • (x.2 - x.1)) o' p ∧
      ‖o'‖ ≤ 4 / ‖p.2 - p.1‖ := by
  have hr : 0 < ‖p.2 - p.1‖ := norm_pos_iff.2 hne
  obtain ⟨o', ho', hob⟩ := exists_hasFDerivAt_div_dist (f := fun x : E3 × E3 => x.2 - x.1) hne
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub hasFDerivAt_fst)
  refine ⟨o', ho', hob.trans ?_⟩
  have hΔ2 : ‖ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      have h1 := norm_fst_le v
      have h2 := norm_snd_le v
      exact (norm_sub_le v.2 v.1).trans (by linarith)
  have e : 2 * ‖p.2 - p.1‖ / ‖p.2 - p.1‖ ^ 2 = 2 / ‖p.2 - p.1‖ := by
    rw [pow_two, mul_div_mul_right _ _ hr.ne']
  rw [e]
  calc _ ≤ 2 / ‖p.2 - p.1‖ + 2 / ‖p.2 - p.1‖ := by gcongr
    _ = _ := by ring

/-- The split amplitude in blown-up variables `(z, ω, q, r, j)`, with `w = r (ω + q)`. -/
noncomputable def blowUp (W : E3 × E3 × ℝ → ℝ) (x : E3 × E3 × E3 × ℝ × ℝ) : ℝ :=
  W (x.1, ‖x.2.1 + x.2.2.1‖⁻¹ • (x.2.1 + x.2.2.1), x.2.2.2.1 * ‖x.2.1 + x.2.2.1‖) *
    (‖x.2.1 + x.2.2.1‖ ^ 2)⁻¹ * (x.2.2.2.2)⁻¹

/-- `blowUp W` is `C²` at the blown-up diagonal point `(z₀, ω, 0, 0, 1)`. -/
theorem contDiffAt_blowUp {W : E3 × E3 × ℝ → ℝ} {z₀ ω : E3} (hω : ‖ω‖ = 1)
    (hW : ContDiffAt ℝ 2 W (z₀, ω, 0)) :
    ContDiffAt ℝ 2 (blowUp W) (z₀, ω, 0, 0, 1) := by
  have hs : ContDiffAt ℝ 2 (fun x : E3 × E3 × E3 × ℝ × ℝ => x.2.1 + x.2.2.1) (z₀, ω, 0, 0, 1) := by
    fun_prop
  have hne : ω + (0 : E3) ≠ 0 := by rw [add_zero, ← norm_pos_iff, hω]; exact one_pos
  have hn : ContDiffAt ℝ 2 (fun x : E3 × E3 × E3 × ℝ × ℝ => ‖x.2.1 + x.2.2.1‖)
      (z₀, ω, 0, 0, 1) := hs.norm ℝ hne
  have hn0 : ‖ω + (0 : E3)‖ ≠ 0 := norm_ne_zero_iff.2 hne
  unfold blowUp
  refine ContDiffAt.mul (ContDiffAt.mul ?_ ((hn.pow 2).inv (pow_ne_zero 2 hn0))) ?_
  · refine ContDiffAt.comp (g := W) (z₀, ω, 0, 0, 1) ?_
      (contDiffAt_fst.prodMk (((hn.inv hn0).smul hs).prodMk (ContDiffAt.mul (by fun_prop) hn)))
    simpa [hω] using hW
  · exact ContDiffAt.inv (by fun_prop) one_ne_zero

/-- The part of the kernel that vanishes on the diagonal, times `|z - y|²`: the full kernel
`W(z, w/|w|, |w|) / (j |w|²)` with `w = ψ (z, y)`, minus the frozen part `W(z, ω, 0)`. -/
noncomputable def diagPart (W : E3 × E3 × ℝ → ℝ) (ψ : E3 × E3 → E3) (j : E3 × E3 → ℝ)
    (p : E3 × E3) : ℝ :=
  ‖p.2 - p.1‖ ^ 2 * (W (p.1, ‖ψ p‖⁻¹ • ψ p, ‖ψ p‖) * (‖ψ p‖ ^ 2)⁻¹ * (j p)⁻¹) -
    W (p.1, ‖p.2 - p.1‖⁻¹ • (p.2 - p.1), 0)

/-- The diagonal part as a difference of values of `blowUp W`. -/
theorem diagPart_eq_blowUp (W : E3 × E3 × ℝ → ℝ) (ψ : E3 × E3 → E3) (j : E3 × E3 → ℝ)
    {x : E3 × E3} (hx : x.2 - x.1 ≠ 0) :
    diagPart W ψ j x =
      blowUp W (x.1, ‖x.2 - x.1‖⁻¹ • (x.2 - x.1), ‖x.2 - x.1‖⁻¹ • (ψ x - (x.2 - x.1)),
        ‖x.2 - x.1‖, j x) -
      blowUp W (x.1, ‖x.2 - x.1‖⁻¹ • (x.2 - x.1), 0, 0, 1) := by
  have hx0 : ‖x.2 - x.1‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hon : ‖‖x.2 - x.1‖⁻¹ • (x.2 - x.1)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
  have hs : ‖x.2 - x.1‖⁻¹ • (x.2 - x.1) + ‖x.2 - x.1‖⁻¹ • (ψ x - (x.2 - x.1)) =
      ‖x.2 - x.1‖⁻¹ • ψ x := by
    rw [← smul_add]; congr 1; abel
  have hsn : ‖‖x.2 - x.1‖⁻¹ • ψ x‖ = ‖x.2 - x.1‖⁻¹ * ‖ψ x‖ := by
    rw [norm_smul, norm_inv, norm_norm]
  simp only [blowUp, add_zero, hon, hs, hsn, inv_one, one_smul, one_pow, mul_one]
  rw [smul_smul, mul_inv, inv_inv, mul_inv_cancel_left₀ hx0,
    show ‖x.2 - x.1‖ * ‖ψ x‖⁻¹ * ‖x.2 - x.1‖⁻¹ = ‖ψ x‖⁻¹ by field_simp, mul_pow, mul_inv,
    inv_pow, inv_inv, diagPart]
  ring

/-- Operator norm bounds for the derivative of the blown-up point and of its frozen version. -/
theorem blowUp_deriv_bounds {A r : ℝ} (hr0 : 0 < r) (hAA : A ≤ A / r) (hA1 : 1 ≤ A)
    {o' q' : E3 × E3 →L[ℝ] E3} {n' j' : E3 × E3 →L[ℝ] ℝ} (hoA : ‖o'‖ ≤ A / r) (hqA : ‖q'‖ ≤ A)
    (hnA : ‖n'‖ ≤ A) (hjA : ‖j'‖ ≤ A) :
    ‖(ContinuousLinearMap.fst ℝ E3 E3).prod (o'.prod (q'.prod (n'.prod j')))‖ ≤ A / r ∧
    ‖(ContinuousLinearMap.fst ℝ E3 E3).prod (o'.prod (q'.prod (n'.prod j'))) -
      (ContinuousLinearMap.fst ℝ E3 E3).prod (o'.prod (0 : E3 × E3 →L[ℝ] E3 × ℝ × ℝ))‖ ≤ A := by
  have hA0 : 0 ≤ A := by linarith
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv := norm_nonneg v
    have hvA : A * ‖v‖ ≤ A / r * ‖v‖ := by gcongr
    simp only [ContinuousLinearMap.prod_apply, Prod.norm_mk, ContinuousLinearMap.coe_fst']
    refine max_le ?_ (max_le (o'.le_of_opNorm_le hoA v) (max_le ?_ (max_le ?_ ?_)))
    · refine (norm_fst_le v).trans (le_trans ?_ hvA); nlinarith
    · exact (q'.le_of_opNorm_le hqA v).trans hvA
    · exact (n'.le_of_opNorm_le hnA v).trans hvA
    · exact (j'.le_of_opNorm_le hjA v).trans hvA
  · refine ContinuousLinearMap.opNorm_le_bound _ hA0 fun v => ?_
    have h0 : 0 ≤ A * ‖v‖ := by positivity
    simp only [sub_apply, ContinuousLinearMap.prod_apply, zero_apply,
      Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero]
    exact max_le h0 (max_le h0 (max_le (q'.le_of_opNorm_le hqA v)
      (max_le (n'.le_of_opNorm_le hnA v) (j'.le_of_opNorm_le hjA v))))

/-- Derivative of `Φ ∘ G - Φ ∘ Y` when `G - Y` is `O(r)`, `G'` is `O(1/r)` and `G' - Y'` is
bounded: the `1/r` is paid for by the Lipschitz bound on `Φ'`. -/
theorem exists_hasFDerivAt_comp_sub {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Φ : Z → ℝ} {G Y : X → Z} {G' Y' : X →L[ℝ] Z}
    {p : X} {M A r : ℝ} (hr0 : 0 < r) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hcG : DifferentiableAt ℝ Φ (G p)) (hcY : DifferentiableAt ℝ Φ (Y p))
    (hG' : HasFDerivAt G G' p) (hY' : HasFDerivAt Y Y' p)
    (hdG : ‖fderiv ℝ Φ (G p) - fderiv ℝ Φ (Y p)‖ ≤ M * (A * r)) (hbY : ‖fderiv ℝ Φ (Y p)‖ ≤ M)
    (hGb : ‖G'‖ ≤ A / r) (hGY' : ‖G' - Y'‖ ≤ A) :
    ∃ D : X →L[ℝ] ℝ, HasFDerivAt (fun x => Φ (G x) - Φ (Y x)) D p ∧ ‖D‖ ≤ M * A * A + M * A := by
  refine ⟨_, (hcG.hasFDerivAt.comp p hG').sub (hcY.hasFDerivAt.comp p hY'), ?_⟩
  have e : (fderiv ℝ Φ (G p)).comp G' - (fderiv ℝ Φ (Y p)).comp Y' =
      (fderiv ℝ Φ (G p) - fderiv ℝ Φ (Y p)).comp G' + (fderiv ℝ Φ (Y p)).comp (G' - Y') := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ (M * (A * r)) * (A / r) := by gcongr
      _ = _ := by field_simp
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr

/-- Off the diagonal the blown-up point and its frozen version are `C¹`. -/
theorem contDiffAt_blowUp_points {R : E3 × E3 → E3} {j : E3 × E3 → ℝ} {p : E3 × E3}
    (hu0 : p.2 - p.1 ≠ 0) (hR : ContDiffAt ℝ 1 R p) (hj : ContDiffAt ℝ 1 j p) :
    ContDiffAt ℝ 1 (fun x : E3 × E3 => (x.1, ‖x.2 - x.1‖⁻¹ • (x.2 - x.1),
      ‖x.2 - x.1‖⁻¹ • R x, ‖x.2 - x.1‖, j x)) p ∧
    ContDiffAt ℝ 1 (fun x : E3 × E3 => (x.1, ‖x.2 - x.1‖⁻¹ • (x.2 - x.1),
      (0 : E3), (0 : ℝ), (1 : ℝ))) p := by
  have hdc : ContDiffAt ℝ 1 (fun x : E3 × E3 => x.2 - x.1) p := by fun_prop
  have hnc : ContDiffAt ℝ 1 (fun x : E3 × E3 => ‖x.2 - x.1‖) p := hdc.norm ℝ hu0
  have hic := hnc.inv (norm_ne_zero_iff.2 hu0)
  exact ⟨contDiffAt_fst.prodMk ((hic.smul hdc).prodMk ((hic.smul hR).prodMk (hnc.prodMk hj))),
    contDiffAt_fst.prodMk ((hic.smul hdc).prodMk contDiffAt_const)⟩

/-- Pointwise form of the kernel split at an off-diagonal point `p`, with `r = |y - z|`: the
defect `R = ψ - (y - z)` is `O(r²)` with derivative `O(r)`, `j - 1` is `O(r)`, and `blowUp W` has
uniform `C²` bounds near the points `(z₀, ω, 0, 0, 1)`, `|ω| = 1`. -/
theorem diagPart_bounds_at {W : E3 × E3 × ℝ → ℝ} {ψ : E3 × E3 → E3} {j : E3 × E3 → ℝ}
    {z₀ : E3} {Cq LR Lj M A δ r : ℝ} {p : E3 × E3} (hC0 : 0 ≤ Cq) (hLR0 : 0 ≤ LR) (hLj0 : 0 ≤ Lj)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hA : A = 4 + LR + 3 * Cq + Lj) (hr : r = ‖p.2 - p.1‖)
    (hu0 : p.2 - p.1 ≠ 0) (hrA : A * r ≤ δ) (hrA2 : A * r ≤ 1 / 2) (hr1 : r ≤ 1)
    (hzp : dist p.1 z₀ < δ)
    (hU : ∀ ω : E3, ‖ω‖ = 1 → ∀ x y : E3 × E3 × E3 × ℝ × ℝ,
      dist x (z₀, ω, 0, 0, 1) ≤ δ → dist y (z₀, ω, 0, 0, 1) ≤ δ →
      ContDiffAt ℝ 2 (blowUp W) x ∧ |blowUp W x - blowUp W y| ≤ M * ‖x - y‖ ∧
        ‖fderiv ℝ (blowUp W) x - fderiv ℝ (blowUp W) y‖ ≤ M * ‖x - y‖ ∧
        ‖fderiv ℝ (blowUp W) x‖ ≤ M)
    {R : E3 × E3 → E3} (hR : R = fun x => ψ x - (x.2 - x.1)) (hRcp : ContDiffAt ℝ 2 R p)
    (hRp' : ‖R p‖ ≤ Cq * r ^ 2) (hR' : ‖fderiv ℝ R p‖ ≤ LR * r)
    (hjcp : ContDiffAt ℝ 1 j p) (hjp : |j p - 1| ≤ Lj * r) (hjb : ‖fderiv ℝ j p‖ ≤ Lj) :
    ψ p ≠ 0 ∧ 0 < j p ∧ |diagPart W ψ j p| ≤ M * A * r ∧
      ContDiffAt ℝ 1 (diagPart W ψ j) p ∧
      ‖fderiv ℝ (diagPart W ψ j) p‖ ≤ M * A * A + M * A := by
  have hA4 : 4 ≤ A := by rw [hA]; linarith
  have hr0 : 0 < r := hr ▸ norm_pos_iff.2 hu0
  subst hr
  set r : ℝ := ‖p.2 - p.1‖ with hr
  -- the blown-up point `G` and its frozen version `Y`
  set o : E3 × E3 → E3 := fun x => ‖x.2 - x.1‖⁻¹ • (x.2 - x.1) with ho
  set q : E3 × E3 → E3 := fun x => ‖x.2 - x.1‖⁻¹ • R x with hq
  set G : E3 × E3 → E3 × E3 × E3 × ℝ × ℝ :=
    fun x => (x.1, o x, q x, ‖x.2 - x.1‖, j x) with hG
  set Y : E3 × E3 → E3 × E3 × E3 × ℝ × ℝ := fun x => (x.1, o x, 0, 0, 1) with hY
  have hon : ∀ x : E3 × E3, x.2 - x.1 ≠ 0 → ‖o x‖ = 1 := fun x hx => by
    rw [ho]; simp only; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hsplit : ∀ x : E3 × E3, x.2 - x.1 ≠ 0 →
      diagPart W ψ j x = blowUp W (G x) - blowUp W (Y x) :=
    fun x hx => by
    simpa only [hG, hY, ho, hq, hR] using diagPart_eq_blowUp W ψ j hx
  have hop := hon p hu0
  have hqn : ‖q p‖ ≤ Cq * r := by
    simp only [hq]; rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hr0]
    linarith [hRp']
  have hAr : ∀ c : ℝ, 0 ≤ c → c ≤ A → c * r ≤ A * r := fun c _ h => by gcongr
  have hCA : Cq * r ≤ A * r := hAr _ hC0 (by rw [hA]; linarith)
  have hjA : Lj * r ≤ A * r := hAr _ hLj0 (by rw [hA]; linarith)
  have hrA' : r ≤ A * r := by nlinarith
  have hAr0 : 0 ≤ A * r := hr0.le.trans hrA'
  have hGk : dist (G p) (z₀, o p, 0, 0, 1) ≤ δ := by
    simp only [hG, Prod.dist_eq, dist_self, dist_zero_right, norm_norm, Real.dist_eq]
    refine max_le hzp.le (max_le hδ.le (max_le ?_ (max_le ?_ ?_))) <;> linarith
  have hYk : dist (Y p) (z₀, o p, 0, 0, 1) ≤ δ := by
    simp only [hY, Prod.dist_eq, dist_self]
    exact max_le hzp.le (by simp [hδ.le])
  have hGY : ‖G p - Y p‖ ≤ A * r := by
    simp only [hG, hY, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
      Real.norm_eq_abs, abs_norm]
    refine max_le hAr0 (max_le hAr0 (max_le ?_ (max_le ?_ ?_))) <;> linarith
  obtain ⟨hcG, hvG, hdG, -⟩ := hU _ hop (G p) (Y p) hGk hYk
  obtain ⟨hcY, -, -, hbY⟩ := hU _ hop (Y p) (Y p) hYk hYk
  -- derivatives
  obtain ⟨n', hn', hnb⟩ := exists_hasFDerivAt_dist hu0
  obtain ⟨o', ho'', hob'⟩ := exists_hasFDerivAt_direction hu0
  have hRd : HasFDerivAt R (fderiv ℝ R p) p :=
    (hRcp.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨q', hq', hqb⟩ := exists_hasFDerivAt_div_dist hu0 hRd
  have hjd : HasFDerivAt j (fderiv ℝ j p) p :=
    (hjcp.differentiableAt (by norm_num)).hasFDerivAt
  have hqb' : ‖q'‖ ≤ LR + 2 * Cq := by
    refine hqb.trans (add_le_add ?_ ?_)
    · rwa [← hr, div_le_iff₀ hr0]
    · rw [← hr, div_le_iff₀ (by positivity)]; linarith
  have hG' : HasFDerivAt G ((ContinuousLinearMap.fst ℝ E3 E3).prod (o'.prod (q'.prod
      (n'.prod (fderiv ℝ j p))))) p :=
    hasFDerivAt_fst.prodMk (ho''.prodMk (hq'.prodMk (hn'.prodMk hjd)))
  have hY' : HasFDerivAt Y ((ContinuousLinearMap.fst ℝ E3 E3).prod (o'.prod
      (0 : E3 × E3 →L[ℝ] E3 × ℝ × ℝ))) p :=
    hasFDerivAt_fst.prodMk (ho''.prodMk (hasFDerivAt_const _ _))
  set G' := (ContinuousLinearMap.fst ℝ E3 E3).prod (o'.prod (q'.prod
      (n'.prod (fderiv ℝ j p)))) with hG'd
  set Y' := (ContinuousLinearMap.fst ℝ E3 E3).prod (o'.prod
      (0 : E3 × E3 →L[ℝ] E3 × ℝ × ℝ)) with hY'd
  have hAA : A ≤ A / r := by rw [le_div_iff₀ hr0]; nlinarith
  have hqA : ‖q'‖ ≤ A := hqb'.trans (by rw [hA]; linarith)
  have hnA : ‖n'‖ ≤ A := hnb.trans (by linarith)
  have hjA' : ‖fderiv ℝ j p‖ ≤ A := hjb.trans (by rw [hA]; linarith)
  have hoA : ‖o'‖ ≤ A / r := hob'.trans (by gcongr)
  have hA0 : 0 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨hG'b, hGY'⟩ := blowUp_deriv_bounds hr0 hAA hA1 hoA hqA hnA hjA'
  have hnhds : ∀ᶠ x : E3 × E3 in 𝓝 p, x.2 - x.1 ≠ 0 :=
    (by fun_prop : Continuous fun x : E3 × E3 => x.2 - x.1).continuousAt.eventually_ne hu0
  have hev : diagPart W ψ j =ᶠ[𝓝 p] fun x => blowUp W (G x) - blowUp W (Y x) := by
    filter_upwards [hnhds] with x hx using hsplit x hx
  obtain ⟨D, hD, hDb⟩ := exists_hasFDerivAt_comp_sub hr0 hM hA0
    (hcG.differentiableAt (by norm_num)) (hcY.differentiableAt (by norm_num)) hG' hY'
    (hdG.trans (by gcongr)) hbY hG'b hGY'
  have hjhalf : |j p - 1| ≤ 1 / 2 := by linarith
  refine ⟨fun h0 => ?_, by linarith [(abs_le.1 hjhalf).1], ?_, ?_, ?_⟩
  · have h1 : ‖R p‖ = r := by simp only [hR, h0, zero_sub, norm_neg]; rfl
    rw [h1] at hRp'
    have h2 := mul_le_mul_of_nonneg_right (hCA.trans hrA2) hr0.le
    have h3 : Cq * r ^ 2 = Cq * r * r := by ring
    linarith
  · rw [hsplit p hu0]
    calc _ ≤ M * ‖G p - Y p‖ := hvG
      _ ≤ M * (A * r) := by gcongr
      _ = _ := by ring
  · obtain ⟨hGc, hYc⟩ := contDiffAt_blowUp_points hu0 (hRcp.of_le (by norm_num)) hjcp
    exact ((ContDiffAt.comp p (hcG.of_le (by norm_num)) hGc).sub
      (ContDiffAt.comp p (hcY.of_le (by norm_num)) hYc)).congr_of_eventuallyEq hev
  · rw [(hD.congr_of_eventuallyEq hev).fderiv]; exact hDb

/-- **Kernel split, abstract form.** -/
theorem exists_diagPart_bounds {W : E3 × E3 × ℝ → ℝ} {ψ : E3 × E3 → E3} {j : E3 × E3 → ℝ}
    {z₀ : E3} {Cq : ℝ} (hψ : ContDiffAt ℝ 2 ψ (z₀, z₀))
    (hψq : ∀ᶠ p in 𝓝 (z₀, z₀), ‖ψ p - (p.2 - p.1)‖ ≤ Cq * ‖p.2 - p.1‖ ^ 2)
    (hj : ContDiffAt ℝ 1 j (z₀, z₀)) (hj1 : ∀ᶠ z in 𝓝 z₀, j (z, z) = 1)
    (hW : ∀ ω : E3, ‖ω‖ = 1 → ContDiffAt ℝ 2 W (z₀, ω, 0)) :
    ∃ C₀ C₁, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ p in 𝓝 (z₀, z₀), p.1 ≠ p.2 →
      ψ p ≠ 0 ∧ 0 < j p ∧ |diagPart W ψ j p| ≤ C₀ * ‖p.2 - p.1‖ ∧
        ContDiffAt ℝ 1 (diagPart W ψ j) p ∧ ‖fderiv ℝ (diagPart W ψ j) p‖ ≤ C₁ := by
  classical
  set Δ : E3 × E3 →L[ℝ] E3 :=
    ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3 with hΔ
  have hΔa : ∀ p : E3 × E3, Δ p = p.2 - p.1 := fun p => by simp [hΔ]
  have hΔn : ∀ p : E3 × E3, ‖p.2 - p.1‖ ≤ 2 * ‖p‖ := fun p =>
    (norm_sub_le _ _).trans (by linarith [norm_fst_le p, norm_snd_le p])
  have hΔ2 : ‖Δ‖ ≤ 2 := Δ.opNorm_le_bound (by norm_num) fun p => by rw [hΔa]; exact hΔn p
  -- the defect `R` and its derivative
  set R : E3 × E3 → E3 := fun p => ψ p - Δ p with hR
  have hRc : ContDiffAt ℝ 2 R (z₀, z₀) := hψ.sub Δ.contDiff.contDiffAt
  have hRq : ∀ᶠ p in 𝓝 (z₀, z₀), ‖R p‖ ≤ Cq * ‖p.2 - p.1‖ ^ 2 := by
    filter_upwards [hψq] with p hp; simpa [hR, hΔa] using hp
  have hdiag : Tendsto (fun p : E3 × E3 => (p.1, p.1)) (𝓝 (z₀, z₀)) (𝓝 (z₀, z₀)) :=
    (continuous_fst.prodMk continuous_fst).tendsto' _ _ rfl
  have hR0 : ∀ᶠ p in 𝓝 (z₀, z₀), HasFDerivAt R (0 : E3 × E3 →L[ℝ] E3) (p.1, p.1) := by
    filter_upwards [hdiag.eventually hRq.eventually_nhds] with p hp
    have h0 : R (p.1, p.1) = 0 := by
      have := hp.self_of_nhds; simpa using this
    have hO : (fun x : E3 × E3 => R x) =O[𝓝 (p.1, p.1)] fun x => ‖x - (p.1, p.1)‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (|Cq| * 4) ?_
      filter_upwards [hp] with x hx
      have e : x.2 - x.1 = (x - (p.1, p.1)).2 - (x - (p.1, p.1)).1 := by simp
      have h1 := hΔn (x - (p.1, p.1))
      rw [← e] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖R x‖ ≤ Cq * ‖x.2 - x.1‖ ^ 2 := hx
        _ ≤ |Cq| * ‖x.2 - x.1‖ ^ 2 := by gcongr; exact le_abs_self _
        _ ≤ |Cq| * (2 * ‖x - (p.1, p.1)‖) ^ 2 := by gcongr
        _ = _ := by ring
    exact hO.hasFDerivAt (by norm_num)
  obtain ⟨LR, tR, htR, hLR⟩ := (hRc.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨Lj, tj, htj, hLj⟩ := hj.exists_lipschitzOnWith
  -- the compact set of blown-up centres
  set K₀ : Set (E3 × E3 × E3 × ℝ × ℝ) :=
    (fun ω : E3 => (z₀, ω, (0 : E3), (0 : ℝ), (1 : ℝ))) '' sphere 0 1 with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_sphere 0 1).image (by fun_prop)
  have hΦ : ∀ x ∈ K₀, ContDiffAt ℝ 2 (blowUp W) x := by
    rintro _ ⟨ω, hω, rfl⟩
    have hω1 : ‖ω‖ = 1 := by simpa using hω
    exact contDiffAt_blowUp hω1 (hW ω hω1)
  obtain ⟨δ, hδ, M, hM, hU⟩ := exists_uniform_C2 hK₀c hΦ
  set A : ℝ := 4 + LR + 3 * |Cq| + Lj with hA
  have hLR0 : (0 : ℝ) ≤ LR := LR.2
  have hLj0 : (0 : ℝ) ≤ Lj := Lj.2
  have hC0 := abs_nonneg Cq
  have hA4 : 4 ≤ A := by rw [hA]; linarith
  set η : ℝ := min (min (δ / A) (1 / (2 * A))) 1 with hη
  have hη0 : 0 < η := by rw [hη]; refine lt_min (lt_min ?_ ?_) one_pos <;> positivity
  have hrsmall : ∀ᶠ p : E3 × E3 in 𝓝 (z₀, z₀), ‖p.2 - p.1‖ < η := by
    have : Tendsto (fun p : E3 × E3 => ‖p.2 - p.1‖) (𝓝 (z₀, z₀)) (𝓝 0) :=
      (by fun_prop : Continuous fun p : E3 × E3 => ‖p.2 - p.1‖).tendsto' _ _ (by simp)
    exact this.eventually (gt_mem_nhds hη0)
  have hzsmall : ∀ᶠ p : E3 × E3 in 𝓝 (z₀, z₀), dist p.1 z₀ < δ :=
    continuous_fst.tendsto (z₀, z₀) (ball_mem_nhds _ hδ)
  have hj1' : ∀ᶠ p : E3 × E3 in 𝓝 (z₀, z₀), j (p.1, p.1) = 1 :=
    (continuous_fst.tendsto (z₀, z₀)).eventually hj1
  refine ⟨M * A, M * A * A + M * A, by positivity, by positivity, ?_⟩
  filter_upwards [hRq, hR0, htR, hdiag htR, htj, hdiag htj, hrsmall, hzsmall, hj1',
    hRc.eventually (by simp), hj.eventually (by simp), eventually_mem_nhds_iff.2 htj]
    with p hRp hR0p hpR hpR' hpj hpj' hrp hzp hj1p hRcp hjcp hpjn hne
  -- sizes at `p`
  set r : ℝ := ‖p.2 - p.1‖ with hr
  have hu0 : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hr0 : 0 < r := norm_pos_iff.2 hu0
  have hrA : A * r ≤ δ := by
    have : r ≤ δ / A := hrp.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hrA2 : A * r ≤ 1 / 2 := by
    have : r ≤ 1 / (2 * A) := hrp.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hr1 : r ≤ 1 := hrp.le.trans (min_le_right _ _)
  have hpd : ‖p - (p.1, p.1)‖ = r := by
    rw [show p - (p.1, p.1) = (0, p.2 - p.1) by ext <;> simp, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
  have hR' : ‖fderiv ℝ R p‖ ≤ LR * r := by
    have := hLR.dist_le_mul p hpR _ hpR'
    rwa [hR0p.fderiv, dist_zero_right, dist_eq_norm, hpd] at this
  have hjp : |j p - 1| ≤ Lj * r := by
    have := hLj.dist_le_mul p hpj _ hpj'
    rwa [hj1p, Real.dist_eq, dist_eq_norm, hpd] at this
  have hRp' : ‖R p‖ ≤ |Cq| * r ^ 2 := hRp.trans (by gcongr; exact le_abs_self _)
  have hU' : ∀ ω : E3, ‖ω‖ = 1 → _ := fun ω hω => hU _ ⟨ω, by simpa using hω, rfl⟩
  exact diagPart_bounds_at hC0 hLR0 hLj0 hM hδ hA hr hu0 hrA hrA2 hr1 hzp hU'
    (by rw [hR]; simp only [hΔa]) hRcp hRp' hR' hjcp hjp
    ((hjcp.differentiableAt (by norm_num)).hasFDerivAt.le_of_lipschitzOn hpjn hLj)

/-! ## The Jacobian of the exponential map -/

/-- The determinant of an endomorphism of `ℝ³` is a smooth function of the endomorphism. -/
theorem contDiff_det {n : WithTop ℕ∞} : ContDiff ℝ n (fun A : E3 →L[ℝ] E3 => A.det) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h : (fun A : E3 →L[ℝ] E3 => A.det) =
      fun A => ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) •
        ∏ i, (A (b i)) (σ i) := by
    funext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [LinearMap.toMatrix_apply, b, Units.smul_def]
  rw [h]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  have : (fun A : E3 →L[ℝ] E3 => (A (b i)) (σ i)) =
      ((EuclideanSpace.proj (𝕜 := ℝ) (σ i) : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ E3 (b i))) := by
    funext A; simp
  rw [this]; exact ContinuousLinearMap.contDiff _

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Ω : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- The Jacobian determinant of `w ↦ exp_z w` at `w`, for `p = (z, w)`. -/
noncomputable def expJac (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (p : E3 × E3) : ℝ :=
  (fderiv ℝ (fun w => expMap g φ (p.1, w)) p.2).det

/-- The velocity derivative of the exponential map: `id + ∂_w expG`. -/
theorem hasFDerivAt_expMap_snd (hF : IsGeodesicFamily g Ω C S δ T φ P) {p : E3 × E3}
    (hp : p ∈ P) :
    HasFDerivAt (fun w => expMap g φ (p.1, w)) (ContinuousLinearMap.id ℝ E3 +
      (fderiv ℝ (expG g φ) p).comp (ContinuousLinearMap.inr ℝ E3 E3)) p.2 := by
  have h1 : HasFDerivAt (expG g φ) (fderiv ℝ (expG g φ) p) (p.1, p.2) :=
    ((hF.contDiffOn_expG.contDiffAt (hF.isOpen_P.mem_nhds hp)).differentiableAt
      (by norm_num)).hasFDerivAt
  exact ((hasFDerivAt_id p.2).const_add p.1).add
    (h1.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2))

theorem expJac_eq (hF : IsGeodesicFamily g Ω C S δ T φ P) {p : E3 × E3} (hp : p ∈ P) :
    expJac g φ p = (ContinuousLinearMap.id ℝ E3 +
      (fderiv ℝ (expG g φ) p).comp (ContinuousLinearMap.inr ℝ E3 E3)).det := by
  rw [expJac, (hasFDerivAt_expMap_snd hF hp).fderiv]

/-- The Jacobian is `C¹` on the launch set. -/
theorem contDiffAt_expJac (hF : IsGeodesicFamily g Ω C S δ T φ P) {p : E3 × E3} (hp : p ∈ P) :
    ContDiffAt ℝ 1 (expJac g φ) p := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (expG g φ)) p :=
    (hF.contDiffOn_expG.contDiffAt (hF.isOpen_P.mem_nhds hp)).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun q => ContinuousLinearMap.id ℝ E3 +
      (fderiv ℝ (expG g φ) q).comp (ContinuousLinearMap.inr ℝ E3 E3)) p :=
    contDiffAt_const.add (h1.clm_comp contDiffAt_const)
  refine (contDiff_det.contDiffAt.comp p h2).congr_of_eventuallyEq ?_
  filter_upwards [hF.isOpen_P.mem_nhds hp] with q hq using expJac_eq hF hq

/-- On the zero section the Jacobian is `1`. -/
theorem expJac_zero (hF : IsGeodesicFamily g Ω C S δ T φ P) {z : E3} (hz : (z, (0 : E3)) ∈ P) :
    expJac g φ (z, 0) = 1 := by
  rw [expJac_eq hF hz, (hF.hasFDerivAt_expG_zero hz).fderiv]
  simp [ContinuousLinearMap.det]

/-- **Jacobian expansion**: `|det D_w exp_z (w) - 1| ≤ c ‖w‖` near the zero section. -/
theorem exists_expJac_sub_one_bound (hF : IsGeodesicFamily g Ω C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ p in 𝓝 (z₀, (0 : E3)), |expJac g φ p - 1| ≤ c * ‖p.2‖ := by
  obtain ⟨L, t, ht, hL⟩ := (contDiffAt_expJac hF hz).exists_lipschitzOnWith
  have hd : Tendsto (fun p : E3 × E3 => (p.1, (0 : E3))) (𝓝 (z₀, 0)) (𝓝 (z₀, 0)) :=
    (continuous_fst.prodMk continuous_const).tendsto' _ _ rfl
  refine ⟨L, L.2, ?_⟩
  filter_upwards [ht, hd ht, hd (hF.isOpen_P.mem_nhds hz)] with p hp hp' hP
  have h := hL.dist_le_mul p hp _ hp'
  rw [expJac_zero hF hP, Real.dist_eq, dist_eq_norm] at h
  have e : ‖p - (p.1, (0 : E3))‖ = ‖p.2‖ := by
    rw [show p - (p.1, (0 : E3)) = (0, p.2) by ext <;> simp, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
  rwa [e] at h

/-! ## The split of the curved kernel -/

/-- The curved kernel: weight over Jacobian times `|w|²`, at `w = ψ (z, y) = exp_z⁻¹ y`. This is
the density of `∫ W(z, ω, t) f(exp_z (t ω)) dt dω` (`t > 0`) in the variable `y`; that change of
variables is not proved here. -/
noncomputable def curvedKernel (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (W : E3 × E3 × ℝ → ℝ) (ψ : E3 × E3 → E3) (p : E3 × E3) : ℝ :=
  W (p.1, ‖ψ p‖⁻¹ • ψ p, ‖ψ p‖) / (‖ψ p‖ ^ 2 * expJac g φ (p.1, ψ p))

/-- The remainder amplitude `c_diag (z, y)`. -/
noncomputable def cDiag (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (W : E3 × E3 × ℝ → ℝ) (ψ : E3 × E3 → E3) : E3 × E3 → ℝ :=
  diagPart W ψ (fun p => expJac g φ (p.1, ψ p))

/-- `K = b(z, ω) |y - z|⁻² + c_diag(z, y) |y - z|⁻²` with `b(z, ω) = W(z, ω, 0)` and
`ω = (y - z) / |y - z|`. -/
theorem curvedKernel_eq (W : E3 × E3 × ℝ → ℝ) (ψ : E3 × E3 → E3) {p : E3 × E3}
    (hp : p.1 ≠ p.2) :
    curvedKernel g φ W ψ p =
      W (p.1, ‖p.2 - p.1‖⁻¹ • (p.2 - p.1), 0) * (‖p.2 - p.1‖ ^ 2)⁻¹ +
        cDiag g φ W ψ p * (‖p.2 - p.1‖ ^ 2)⁻¹ := by
  have hr : ‖p.2 - p.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hp.symm))
  rw [curvedKernel, cDiag, diagPart, ← add_mul, add_sub_cancel, div_eq_mul_inv, mul_inv,
    mul_right_comm (‖p.2 - p.1‖ ^ 2), mul_inv_cancel₀ hr, one_mul, mul_assoc]

/-- **Diagonal split of the curved X-ray kernel** (`BR-11a-2`, rung 2). Let `φ` be the geodesic
family of a `C³` coercive metric and let the weight `W(z, ω, t)` be `C²` near `(z₀, ω, 0)` for
every unit `ω`. Then on a neighbourhood `V` of `(z₀, z₀)` there is a `C²` inverse exponential map
`ψ(z, y)` (two-sided, for small `w`), and off the diagonal the kernel is
`b(z, ω) |y - z|⁻² + c_diag(z, y) |y - z|⁻²`, where `|c_diag| ≤ C₀ |y - z|` and the full
derivative of `c_diag` in `(z, y)` is at most `C₁`. -/
theorem exists_curvedKernel_split (hF : IsGeodesicFamily g Ω C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) {W : E3 × E3 × ℝ → ℝ}
    (hW : ∀ ω : E3, ‖ω‖ = 1 → ContDiffAt ℝ 2 W (z₀, ω, 0)) :
    ∃ V : Set (E3 × E3), IsOpen V ∧ (z₀, z₀) ∈ V ∧ ∃ ψ : E3 × E3 → E3, ∃ Cq C₀ C₁ : ℝ,
      0 ≤ Cq ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ContDiffOn ℝ 2 ψ V ∧
      (∀ p ∈ V, (p.1, ψ p) ∈ P ∧ expMap g φ (p.1, ψ p) = p.2 ∧
        ‖ψ p - (p.2 - p.1)‖ ≤ Cq * ‖p.2 - p.1‖ ^ 2) ∧
      (∀ᶠ p in 𝓝 (z₀, (0 : E3)), (p.1, expMap g φ p) ∈ V ∧ ψ (p.1, expMap g φ p) = p.2) ∧
      ∀ p ∈ V, p.1 ≠ p.2 → ψ p ≠ 0 ∧ 0 < expJac g φ (p.1, ψ p) ∧
        curvedKernel g φ W ψ p =
          W (p.1, ‖p.2 - p.1‖⁻¹ • (p.2 - p.1), 0) * (‖p.2 - p.1‖ ^ 2)⁻¹ +
            cDiag g φ W ψ p * (‖p.2 - p.1‖ ^ 2)⁻¹ ∧
        |cDiag g φ W ψ p| ≤ C₀ * ‖p.2 - p.1‖ ∧
        ContDiffAt ℝ 1 (cDiag g φ W ψ) p ∧ ‖fderiv ℝ (cDiag g φ W ψ) p‖ ≤ C₁ := by
  obtain ⟨V₁, hV₁, ψ, Cq, hCq, hψ, hψV, U₁, hU₁, hinv⟩ := hF.exists_expInv hz
  have hψ0 : ∀ z : E3, (z, z) ∈ V₁ → ψ (z, z) = 0 := fun z hzV => by
    simpa using (hψV _ hzV).2.2.1
  have hz0 : ψ (z₀, z₀) = 0 := hψ0 _ (mem_of_mem_nhds hV₁)
  have hψc : ContDiffAt ℝ 2 ψ (z₀, z₀) := hψ.contDiffAt hV₁
  have hj : ContDiffAt ℝ 1 (fun p : E3 × E3 => expJac g φ (p.1, ψ p)) (z₀, z₀) := by
    refine ContDiffAt.comp (g := expJac g φ) (z₀, z₀) ?_
      (contDiffAt_fst.prodMk (hψc.of_le (by norm_num)))
    simpa only [hz0] using contDiffAt_expJac hF hz
  have hdiag : Tendsto (fun z : E3 => (z, z)) (𝓝 z₀) (𝓝 (z₀, z₀)) :=
    (continuous_id.prodMk continuous_id).tendsto' _ _ rfl
  have hj1 : ∀ᶠ z in 𝓝 z₀, expJac g φ (z, ψ (z, z)) = 1 := by
    filter_upwards [hdiag hV₁] with z hzV
    have h0 := hψ0 z hzV
    have hP := (hψV _ hzV).1
    simp only [h0] at hP ⊢
    exact expJac_zero hF hP
  obtain ⟨C₀, C₁, hC₀, hC₁, hev⟩ := exists_diagPart_bounds hψc
    (eventually_of_mem hV₁ fun p hp => (hψV p hp).2.2.1) hj hj1 hW
  obtain ⟨V, hVsub, hVo, hVz⟩ := _root_.mem_nhds_iff.1 (inter_mem hV₁ hev)
  refine ⟨V, hVo, hVz, ψ, Cq, C₀, C₁, hCq, hC₀, hC₁, hψ.mono fun p hp => (hVsub hp).1,
    fun p hp => ?_, ?_, fun p hp hne => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hψV p (hVsub hp).1
    exact ⟨h1, h2, h3⟩
  · have hc : Tendsto (expPair g φ) (𝓝 (z₀, 0)) (𝓝 (z₀, z₀)) := by
      simpa only [hF.expPair_zero hz] using (hF.contDiffAt_expPair hz).continuousAt.tendsto
    filter_upwards [hU₁, hc (hVo.mem_nhds hVz)] with p hp hpV using ⟨hpV, (hinv p hp).2⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := (hVsub hp).2 hne
    exact ⟨h1, h2, curvedKernel_eq W ψ hne, h3, h4, h5⟩

end MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
