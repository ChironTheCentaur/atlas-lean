/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The solenoidal gauge is not enough on a lens cap (BR-10k)

`TensorLensCapCarlemanInjectivity3D` (#1585) proves injectivity of the X-ray transform of symmetric
2-tensors on a lens cap from the hypothesis `GaugedTensorLensCapCoercivity`: a weighted estimate for
fields that are solenoidal in the interior of the cap. This file shows that the hypothesis is FALSE
for the Euclidean metric, on every nonempty cap whose lower face lies above the core, and states the
reduction for other gauges.

## Symmetric fields

The estimates are asked only for symmetric fields (`IsSymmTField`, from #1585). That condition was
missing in an earlier version and was added after review: without it a constant skew array on the
cap refutes every estimate here for a trivial reason.

## The counterexample

Let `w = (|z|⁻³ - r⁻³) e₂ × z`, a harmonic and divergence free field away from `0`, and let `F` be
its symmetrised gradient (times `-2/3`) in the cap and `0` outside: `capTwist`.

* `F` is solenoidal in the cap, because `w` solves the equations of the gauge there.
* `w = 0` on the outer face `|z| = r`, but not on the lower face. A chord of the admissible cone
  stays above the lower face until it leaves the ball of radius `r`, so the integral of `F` over it
  is `0`.
* `F` is not `0`.

A gauge given by test fields with compact support in the cap does not see potentials that are free
on the lower face, and local data do not see them either. A gauge for the cap has to exclude every
potential that vanishes on the outer face, whatever it does on the lower one. The normal gauge does
this by integration along rays from the outer face.

## Main results

* `integral_capTwist`, `isCapSolenoidal_capTwist`, `isSymmTField_capTwist`, `abs_capTwist_le`,
  `capTwist_ne_zero`: the properties of the field. It is symmetric, so the refutation survives the
  symmetry condition (`IsSymmTField`) that #1585 now puts on every estimate.
* `not_gaugedTensorLensCapCoercivity`: the refutation.
* `TensorLensCapCoercivityOn 𝒢`, `tensorLensCapInjectivity_of_coercivityOn`: the hypothesis and the
  reduction for an arbitrary class `𝒢` of fields, with the proof of #1585.
* `not_tensorLensCapCoercivityOn`: the hypothesis fails for every class that contains `capTwist`.
* `IsNormalGauge`: the gauge `F(z)(z + d x₀) = 0`. The direction `z + d x₀` is normal to the level
  sets of the depth, which are spheres about `-d x₀`. For `d > 0` it is not normal to the outer
  face.
* `eq_zero_of_symGrad_normal`: a potential in the normal gauge whose field vanishes on the outer
  face is `0`, with no condition on the lower face. So potentials of the kind above are excluded.

## What is not proved

* The estimate in the normal gauge, `TensorLensCapCoercivityOn (IsNormalGauge x₀ d)`, is NOT proved
  for any cap. `eq_zero_of_symGrad_normal` only shows that the obstruction above is absent.
* With this `H¹` test norm the estimate in the normal gauge is expected to fail as well (a paper
  computation that is not in Lean and not reviewed): `F_n = χ cos(nφ) e_φ ⊗ e_φ`, with `φ` the
  angle about the axis through `x₀`, is symmetric and in the normal gauge; if its form is `O(n⁻⁵)`
  at fixed `h`, the left side with the test field `F_n / n`, at least `c n⁻²`, contradicts it.
  Check this before building on the normal gauge with this test norm.
* Only the Euclidean metric is treated in the refutation and in the normal gauge.
* Nothing here says that the X-ray transform fails to be injective up to potentials. The field is a
  potential; the claim is that it is not removed by the solenoidal gauge of the cap.
* The method of Stefanov, Uhlmann and Vasy is not refuted. Their solenoidal gauge is conjugated by
  the weight and depends on `h`; the gauge of `GaugedTensorLensCapCoercivity` does not.

## References

No mathematical novelty is claimed. P. Stefanov, G. Uhlmann, A. Vasy, *Inverting the local geodesic
X-ray transform on tensors*, J. Anal. Math. 136 (2018), state local injectivity up to
potentials that vanish on the outer boundary only, and use the normal gauge in *Local and global
boundary rigidity and the geodesic X-ray transform in the normal gauge*, Ann. of Math. 194 (2021).
Their gauge is normal to a given hypersurface; `IsNormalGauge` is the variant normal to the spheres
about `-d x₀`.
V. A. Sharafutdinov, *Integral geometry of tensor fields*, VSP, 1994.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D

/-! ## The reduction for an arbitrary class of fields -/

/-- `TensorLensCapCoercivity` asked only for symmetric fields in the class `𝒢`. -/
def TensorLensCapCoercivityOn (𝒢 : TField → Prop) (g : Form3D)
    (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (x₀ : E3) (d r η : ℝ) : Prop :=
  ∃ (S B h₀ c : ℝ) (k : ℕ) (W : ℝ → E3 → Dir → ℝ), 0 < h₀ ∧ 0 < c ∧
    (∀ h z w, |W h z w| ≤ B) ∧
    (∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h) ∧
    ∀ h ∈ Ioo 0 h₀, ∀ F : TField, Measurable F → IsSymmTField F → (∃ m, ∀ z i j, |F z i j| ≤ m) →
      (∀ z ∉ lensCap x₀ d r η, F z = 0) → 𝒢 F → ∀ φ : Fin 3 → Fin 3 → E3 → ℝ,
        (∀ i j, ContDiff ℝ ∞ (φ i j)) → (∀ i j, HasCompactSupport (φ i j)) →
        c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * ∑ i, ∑ j, F z i j * φ i j z) ^ 2 ≤
          (∑ i, ∑ j, ((∫ z, φ i j z ^ 2) + ∫ z, ‖fderiv ℝ (φ i j) z‖ ^ 2)) *
            tensorCapForm g Dg r₀ R x₀ d r η W h F

theorem gaugedTensorLensCapCoercivity_iff {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R : ℝ} {x₀ : E3} {d r η : ℝ} :
    GaugedTensorLensCapCoercivity g Dg r₀ R x₀ d r η ↔
      TensorLensCapCoercivityOn (IsCapSolenoidal g R x₀ d r η) g Dg r₀ R x₀ d r η := Iff.rfl

section Main

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ : E3} {r₀ R r c₀ C M d η : ℝ}

/-- `tensorLensCapInjectivity_of_coercivity` for an arbitrary class `𝒢` of fields. The proof is the
one given there: `F` is fixed while `h → 0`, and the class is only used to apply the estimate. -/
theorem tensorLensCapInjectivity_of_coercivityOn {𝒢 : TField → Prop}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hη : η ≤ r - r₀) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hco : TensorLensCapCoercivityOn 𝒢 g Dg r₀ R x₀ d r η) {F : TField} (hFm : Measurable F)
    (hFs : IsSymmTField F) {m : ℝ} (hFb : ∀ z i j, |F z i j| ≤ m)
    (hF0 : ∀ z ∉ lensCap x₀ d r η, F z = 0) (hsol : 𝒢 F)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s) →
      ∫ t in a..b, quad (F (γ t)) (γ' t) = 0) :
    ∀ i j, ∀ᵐ z, 0 < capDepth x₀ d r η z → F z i j = 0 := by
  obtain ⟨S, B, h₀, c, k, W, hh₀, hc, hW, hWs, hco⟩ := hco
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hFb 0 0 0)
  have hbd := fun h (hh : h ∈ Ioo 0 h₀) =>
    abs_tensorCapForm_le hc₀ hC hM hd hx hrR hη hconv hg hh.1 hW (hWs h hh) hFb hF0 hI
  set Q := ∫ z, (closedBall (0 : E3) r).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) *
          (B * (9 * m / c₀) * (9 * m / c₀ *
            (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))) *
            ((volume : Measure E3).toSphere.real univ))) z
  set U : Set E3 := {z | 0 < capDepth x₀ d r η z}
  have hUo : IsOpen U := isOpen_lt continuous_const contDiff_capDepth.continuous
  intro a b
  set Fa : E3 → ℝ := fun z => F z a b
  have hFam : Measurable Fa := (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hFm)
  have hFi : Integrable Fa := by
    refine ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (integrableOn_const (C := m) (isCompact_closedBall (0 : E3) r).measure_lt_top.ne)).mono'
      hFam.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ lensCap x₀ d r η
    · rw [indicator_of_mem (show z ∈ closedBall (0 : E3) r by simpa using hz.1)]
      exact hFb z a b
    · simp only [Fa, hF0 z hz, Pi.zero_apply, norm_zero]
      exact indicator_nonneg (fun _ _ => hm0) _
  have htest : ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ z, ψ z • Fa z = 0 := by
    intro ψ hψ hψs hψU
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ ∀ z ∈ tsupport ψ, δ ≤ capDepth x₀ d r η z := by
      rcases (tsupport ψ).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨z, hz, hz'⟩ := hψs.isCompact.exists_isMinOn h
          contDiff_capDepth.continuous.continuousOn
        exact ⟨_, hψU hz, fun y hy => hz' hy⟩
    have h1 := nonpos_of_forall_le_exp (X := (∫ z, ψ z • Fa z) ^ 2) (Q := Q)
      (A₁ := (∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2))
      (A₂ := 2 * (∫ z, (ψ z * ‖z + d • x₀‖) ^ 2)) k hc hδ hh₀ fun h hh => by
        set e : E3 → ℝ := fun z => Real.exp (-capDepth x₀ d r η z / h) * ψ z with he
        have hes : ContDiff ℝ ∞ e := (contDiff_capDepth.neg.div_const h).exp.mul hψ
        set φ : Fin 3 → Fin 3 → E3 → ℝ := fun i j => if i = a ∧ j = b then e else 0 with hφ
        have hφs : ∀ i j, ContDiff ℝ ∞ (φ i j) := fun i j => by
          by_cases hij : i = a ∧ j = b
          · simp only [hφ, hij, and_self, ite_true]; exact hes
          · simp only [hφ, hij, ite_false]; exact contDiff_zero_fun
        have hφc : ∀ i j, HasCompactSupport (φ i j) := fun i j => by
          by_cases hij : i = a ∧ j = b
          · simp only [hφ, hij, and_self, ite_true]; exact hψs.mul_left
          · simp only [hφ, hij, ite_false]; exact HasCompactSupport.zero
        have h2 := hco h hh F hFm hFs ⟨m, hFb⟩ hF0 hsol φ hφs hφc
        have hpair : ∀ z, Real.exp (capDepth x₀ d r η z / h) * ∑ i, ∑ j, F z i j * φ i j z =
            ψ z • Fa z := fun z => by
          have hs : ∑ i, ∑ j, F z i j * φ i j z = F z a b * e z := by
            simp only [hφ, ite_and, ite_apply, Pi.zero_apply, mul_ite, mul_zero]
            rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun i _ hi => by simp [hi]]
            simp
          have : Real.exp (capDepth x₀ d r η z / h) * Real.exp (-capDepth x₀ d r η z / h) = 1 := by
            rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
          rw [hs, smul_eq_mul, he]
          linear_combination (F z a b * ψ z) * this
        have hG : ∑ i, ∑ j, ((∫ z, φ i j z ^ 2) + ∫ z, ‖fderiv ℝ (φ i j) z‖ ^ 2) =
            (∫ z, e z ^ 2) + ∫ z, ‖fderiv ℝ e z‖ ^ 2 := by
          have : ∀ i j, ((∫ z, φ i j z ^ 2) + ∫ z, ‖fderiv ℝ (φ i j) z‖ ^ 2) =
              if i = a then (if j = b then (∫ z, e z ^ 2) + ∫ z, ‖fderiv ℝ e z‖ ^ 2 else 0)
              else 0 := fun i j => by
            by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hφ, hi, hj]
          simp only [this]
          rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun i _ hi => by simp [hi]]
          simp
        simp only [hpair, hG] at h2
        have hN := sobolev_damped_le hψ hψs hh.1 hδ'
        refine h2.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd h hh)) ?_).trans
          (mul_le_mul_of_nonneg_right hN ?_))
        · exact add_nonneg (integral_nonneg fun _ => by positivity)
            (integral_nonneg fun _ => by positivity)
        · exact (abs_nonneg _).trans (hbd h hh)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  exact hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := Fa) (μ := volume)
    (hFi.locallyIntegrable.locallyIntegrableOn U) htest

end Main

/-! ## The field -/

/-- The rotation field `e₂ × z = (-z₁, z₀, 0)`. -/
def rot (z : E3) : Fin 3 → ℝ := ![-z 1, z 0, 0]

/-- `|z|⁻⁵ (zᵢ (e₂ × z)ⱼ + zⱼ (e₂ × z)ᵢ)`: up to the factor `-3/2`, the symmetrised gradient of
`(|z|⁻³ - r⁻³) e₂ × z`, for every `r`. -/
def twist (z : E3) (i j : Fin 3) : ℝ := (‖z‖ ^ 5)⁻¹ * (z i * rot z j + z j * rot z i)

theorem continuous_rot : ∀ l, Continuous fun z : E3 => rot z l
  | 0 => (by fun_prop : Continuous fun z : E3 => -z 1)
  | 1 => (by fun_prop : Continuous fun z : E3 => z 0)
  | 2 => continuous_const

theorem twist_symm (z : E3) (i j : Fin 3) : twist z i j = twist z j i := by
  rw [twist, twist, add_comm]

theorem norm_sq_eq (z : E3) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

theorem inner_eq (z v : E3) : inner ℝ z v = z 0 * v 0 + z 1 * v 1 + z 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

theorem euclid_apply (x u w : E3) : euclid3D x u w = inner ℝ u w := rfl

/-- `F(v, v) = 2 |z|⁻⁵ ⟨z, v⟩ ⟨e₂ × z, v⟩`. -/
theorem quad_twist (z v : E3) :
    quad (twist z) v = 2 * (‖z‖ ^ 5)⁻¹ * inner ℝ z v * (z 0 * v 1 - z 1 * v 0) := by
  simp only [quad, twist, rot, inner_eq, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem hasFDerivAt_norm_pow_inv {z : E3} (hz : z ≠ 0) :
    HasFDerivAt (fun z : E3 => (‖z‖ ^ 5)⁻¹) ((-5 * (‖z‖ ^ 7)⁻¹) • innerSL ℝ z) z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : HasFDerivAt (fun z : E3 => √(‖z‖ ^ 2)) _ z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  have h2 := (hasDerivAt_inv (pow_pos hn 5).ne').comp_hasFDerivAt z (h1.pow 5)
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  norm_num
  ring

theorem hasFDerivAt_twist {z : E3} (hz : z ≠ 0) (i j : Fin 3) (v : E3) :
    DifferentiableAt ℝ (fun z => twist z i j) z ∧ fderiv ℝ (fun z => twist z i j) z v =
      -5 * (‖z‖ ^ 7)⁻¹ * inner ℝ z v * (z i * rot z j + z j * rot z i) +
        (‖z‖ ^ 5)⁻¹ * (v i * rot z j + z i * rot v j + (v j * rot z i + z j * rot v i)) := by
  have hc : ∀ k, HasFDerivAt (fun z : E3 => z k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) z :=
    fun k => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
  have hr : ∀ k, ∃ L : E3 →L[ℝ] ℝ,
      HasFDerivAt (fun z : E3 => rot z k) L z ∧ ∀ v, L v = rot v k := by
    intro k
    fin_cases k
    · exact ⟨_, (hc 1).neg, fun v => rfl⟩
    · exact ⟨_, hc 0, fun v => rfl⟩
    · exact ⟨0, hasFDerivAt_const _ _, fun v => rfl⟩
  obtain ⟨Li, hLi, ei⟩ := hr i
  obtain ⟨Lj, hLj, ej⟩ := hr j
  have h : HasFDerivAt (fun z => twist z i j) _ z := (hasFDerivAt_norm_pow_inv hz).mul
    (((hc i).mul hLj).add ((hc j).mul hLi))
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ei, ej, innerSL_apply_apply]
  change _ * (z i * rot v j + rot z j * v i + (z j * rot v i + rot z i * v j)) + _ = _
  ring

/-- The field is divergence free away from `0`. -/
theorem div_twist {z : E3} (hz : z ≠ 0) (j : Fin 3) :
    ∑ i, fderiv ℝ (fun z => twist z i j) z (ee i) = 0 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h7 : (‖z‖ ^ 5)⁻¹ = (‖z‖ ^ 7)⁻¹ * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
    rw [← norm_sq_eq]; field_simp
  simp only [(hasFDerivAt_twist hz _ j _).2, Fin.sum_univ_three, inner_eq, h7]
  fin_cases j <;> simp [rot] <;> ring

/-! ## Chords -/

section Chord

variable {γ γ' γ'' : ℝ → E3} {r₀ R r d η a b s : ℝ} {x₀ : E3}

/-- Euclidean shell geodesics are lines. -/
theorem line_of_geodesic (h : ShellGeodesicOn euclid3D (fun _ _ _ => 0) γ γ' γ'' r₀ R a b)
    (hs : s ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b) :
    γ' t = γ' s ∧ γ t = γ s + (t - s) • γ' s := by
  have h0 : ∀ t ∈ Icc a b, γ'' t = 0 := fun t ht => by
    have := h.ode t ht (γ'' t)
    rw [euclid_apply, real_inner_self_eq_norm_sq] at this
    simpa [koszulForm] using this
  have h1 : ∀ t ∈ Icc a b, γ' t = γ' s := fun t ht => by
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      h.hasDeriv_γ' (fun t ht => by rw [h0 t ht, norm_zero]) hs ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  refine ⟨h1 t ht, ?_⟩
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (f := fun t => γ t - t • γ' s) (f' := fun t => γ' t - (1 : ℝ) • γ' s)
    (fun t ht => (h.hasDeriv_γ t ht).sub ((hasDerivWithinAt_id t _).smul_const _))
    (fun t ht => by rw [h1 t ht, one_smul, sub_self, norm_zero]) hs ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  rw [sub_smul, eq_add_of_sub_eq this]
  abel

/-- The field, cut to the cap. -/
def capTwist (x₀ : E3) (d r η : ℝ) : TField := (lensCap x₀ d r η).indicator twist

/-- **The field has no data**: its integral over every chord of the admissible cone is `0`. Along
the line, `|γ|` is even and `F(γ', γ')` is odd about the point nearest to `0`. -/
theorem integral_capTwist (h : ShellGeodesicOn euclid3D (fun _ _ _ => 0) γ γ' γ'' r₀ R a b)
    (hab : a < b) (ha : ‖γ a‖ = R) (hb : ‖γ b‖ = R) (hs : s ∈ Icc a b)
    (hcone : InCapCone x₀ d r η 1 (γ s) (γ' s)) :
    ∫ t in a..b, quad (capTwist x₀ d r η (γ t)) (γ' t) = 0 := by
  set z := γ s
  set v := γ' s with hv
  set m := inner ℝ z v with hm
  have hv1 : ‖v‖ ^ 2 = 1 := by
    have := h.unit s hs
    rwa [euclid_apply, real_inner_self_eq_norm_sq] at this
  set p : ℝ → E3 := fun τ => z + (τ - m) • v with hp
  have hadd : ∀ (y : E3) (τ : ℝ), ‖y + τ • v‖ ^ 2 = ‖y‖ ^ 2 + 2 * τ * inner ℝ y v + τ ^ 2 := by
    intro y τ
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, hv1, Real.norm_eq_abs, sq_abs]
    ring
  have hn : ∀ τ, ‖p τ‖ ^ 2 = ‖z‖ ^ 2 - m ^ 2 + τ ^ 2 := fun τ => by
    rw [hp]; beta_reduce; rw [hadd, ← hm]; ring
  have hcap : ∀ τ, p τ ∈ lensCap x₀ d r η ↔ ‖p τ‖ ≤ r := fun τ => by
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have e : p τ + d • x₀ = (z + d • x₀) + (τ - m) • v := by rw [hp]; beta_reduce; abel
    rw [e, hadd]
    rw [InCapCone, capDepth] at hcone
    nlinarith [sq_nonneg (τ - m + inner ℝ (z + d • x₀) v)]
  set G : ℝ → ℝ := fun τ => quad (capTwist x₀ d r η (p τ)) v with hG
  have heven : ∀ τ, ‖p (-τ)‖ = ‖p τ‖ := fun τ => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hn, hn, neg_sq]
  have hin : ∀ τ, inner ℝ (p τ) v = τ := fun τ => by
    rw [hp]; beta_reduce
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hv1, ← hm]; simp
  have hodd : ∀ τ, G (-τ) = - G τ := fun τ => by
    simp only [hG, capTwist]
    by_cases hc : ‖p τ‖ ≤ r
    · rw [indicator_of_mem ((hcap τ).2 hc), indicator_of_mem ((hcap _).2 (by rwa [heven])),
        quad_twist, quad_twist, heven, hin, hin]
      simp only [hp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [indicator_of_notMem (fun h => hc ((hcap τ).1 h)),
        indicator_of_notMem (fun h => hc (by rw [← heven]; exact (hcap _).1 h))]
      simp [quad]
  have hint : ∫ t in a..b, quad (capTwist x₀ d r η (γ t)) (γ' t) =
      ∫ t in a..b, G (t - (s - m)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab.le] at ht
    obtain ⟨h1, h2⟩ := line_of_geodesic h hs ht
    simp only [hG, hp]
    rw [h1, h2]
    congr 4
    ring_nf
  have hpa : ∀ t ∈ Icc a b, γ t = p (t - (s - m)) := fun t ht => by
    rw [(line_of_geodesic h hs ht).2, hp]; beta_reduce; congr 2; ring
  have h1 := hn (a - (s - m))
  have h2 := hn (b - (s - m))
  rw [← hpa a (left_mem_Icc.2 hab.le), ha] at h1
  rw [← hpa b (right_mem_Icc.2 hab.le), hb] at h2
  have h3 : (b - (s - m) - (a - (s - m))) * (b - (s - m) + (a - (s - m))) = 0 := by
    linear_combination h1 - h2
  have h4 : a - (s - m) = -(b - (s - m)) := by
    rcases mul_eq_zero.1 h3 with h | h <;> linarith
  rw [hint, intervalIntegral.integral_comp_sub_right, h4]
  have h5 := intervalIntegral.integral_comp_neg (a := -(b - (s - m))) (b := b - (s - m)) G
  simp only [hodd, intervalIntegral.integral_neg, neg_neg] at h5
  linarith

end Chord

/-! ## The gauge -/

section Gauge

variable {r₀ R r d η : ℝ} {x₀ : E3}

theorem continuousOn_twist (i j : Fin 3) : ContinuousOn (fun z => twist z i j) {0}ᶜ :=
  fun _ hz => (hasFDerivAt_twist hz i j 0).1.continuousAt.continuousWithinAt

/-- Integration by parts for one component. -/
theorem ibp_twist {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf0 : (0 : E3) ∉ tsupport f) (i j k : Fin 3) :
    Integrable (fun z => twist z i j * fderiv ℝ f z (ee k)) ∧
    Integrable (fun z => fderiv ℝ (fun z => twist z i j) z (ee k) * f z) ∧
    ∫ z, twist z i j * fderiv ℝ f z (ee k) =
      -∫ z, fderiv ℝ (fun z => twist z i j) z (ee k) * f z := by
  have hsub : tsupport f ⊆ {0}ᶜ := fun z hz h0 => hf0 (by rwa [← show z = 0 from h0])
  have key : ∀ {a g : E3 → ℝ}, ContinuousOn a {0}ᶜ → Continuous g → HasCompactSupport g →
      tsupport g ⊆ tsupport f → Integrable fun z => a z * g z := by
    intro a g ha hg hgc hgs
    refine Continuous.integrable_of_hasCompactSupport ?_ (hgc.mul_left)
    refine (ha.mul hg.continuousOn).continuous_of_tsupport_subset isOpen_compl_singleton ?_
    exact (tsupport_mul_subset_right.trans hgs).trans hsub
  have hd : ContinuousOn (fun z => fderiv ℝ (fun z => twist z i j) z (ee k)) {0}ᶜ := by
    have hrot := continuous_rot
    refine ContinuousOn.congr ?_ fun z hz => (hasFDerivAt_twist hz i j (ee k)).2
    have h5 : ∀ n : ℕ, ContinuousOn (fun z : E3 => (‖z‖ ^ n)⁻¹) {0}ᶜ := fun n =>
      (by fun_prop : Continuous fun z : E3 => ‖z‖ ^ n).continuousOn.inv₀
        fun z hz => pow_ne_zero _ (norm_ne_zero_iff.2 hz)
    have := hrot i; have := hrot j
    refine ((((h5 7).const_mul _).mul (by fun_prop)).mul (by fun_prop)).add
      ((h5 5).mul (by fun_prop))
  have hfd : Continuous fun z => fderiv ℝ f z (ee k) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfdc : HasCompactSupport fun z => fderiv ℝ f z (ee k) := hfc.fderiv_apply ℝ _
  have i1 := key (continuousOn_twist i j) hfd hfdc (tsupport_fderiv_apply_subset ℝ _)
  have i2 := key hd hf.continuous hfc subset_rfl
  exact ⟨i1, i2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1
    (key (continuousOn_twist i j) hf.continuous hfc subset_rfl)
    (fun z hz => (hasFDerivAt_twist (hsub hz) i j 0).1)
    fun z _ => hf.differentiable one_ne_zero z⟩

/-- **The field is solenoidal in the cap.** -/
theorem isCapSolenoidal_capTwist (hrR : r ≤ R) (h0 : (0 : E3) ∉ lensCap x₀ d r η) :
    IsCapSolenoidal euclid3D R x₀ d r η (capTwist x₀ d r η) := by
  intro u hu huc hus
  have hsub : tsupport u ⊆ lensCap x₀ d r η := hus.trans interior_subset
  have hc : ∀ j, ContDiff ℝ 1 fun z => u z j := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.comp (hu.of_le (by simp))
  have hts : ∀ j, tsupport (fun z => u z j) ⊆ tsupport u := fun j =>
    closure_mono fun z hz h => hz (by simp only [h]; rfl)
  have hcc : ∀ j, HasCompactSupport fun z => u z j := fun j =>
    huc.of_isClosed_subset (isClosed_tsupport _) (hts j)
  have h0' : ∀ j, (0 : E3) ∉ tsupport fun z => u z j := fun j h => h0 (hsub (hts j h))
  have hpt : ∀ z, ∑ i, ∑ j, capTwist x₀ d r η z i j * lieField euclid3D R u z i j =
      ∑ j, ∑ i, twist z i j * fderiv ℝ (fun z => u z j) z (ee i) := by
    intro z
    have hfd : ∀ i j, fderiv ℝ (fun z => u z j) z (ee i) = fderiv ℝ u z (ee i) j := fun i j => by
      have := ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp z
        ((hu.differentiable (by simp)) z).hasFDerivAt).fderiv
      exact congrArg (fun L : E3 →L[ℝ] ℝ => L (ee i)) this
    simp only [hfd]
    by_cases hz : z ∈ tsupport u
    · have hzc := hsub hz
      have hzR : z ∈ closedBall (0 : E3) R := by simpa using hzc.1.trans hrR
      have hL : ∀ i j, lieField euclid3D R u z i j =
          1 / 2 * (fderiv ℝ u z (ee i) j + fderiv ℝ u z (ee j) i) := fun i j => by
        simp only [lieField, Set.piecewise, ite_eq_left hzR, euclid_apply]
        simp [EuclideanSpace.inner_single_right]
      simp only [hL, capTwist, indicator_of_mem hzc, Fin.sum_univ_three]
      rw [twist_symm z 1 0, twist_symm z 2 0, twist_symm z 2 1]
      ring
    · have h1 : fderiv ℝ u z = 0 := by
        by_contra h
        exact hz (support_fderiv_subset ℝ h)
      have h2 : u z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hL : ∀ i j, lieField euclid3D R u z i j = 0 := fun i j => by
        simp [lieField, Set.piecewise, h1, h2]
      simp [hL, h1]
  simp only [hpt]
  have hi := fun i j => ibp_twist (hc j) (hcc j) (h0' j) i j i
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hi i j).1]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => (hi i j).1]
  simp only [fun i => (hi i j).2.2, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => (hi i j).2.1, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  simp only [← Finset.sum_mul]
  by_cases hz : z = 0
  · rw [hz, image_eq_zero_of_notMem_tsupport (h0' j), mul_zero]; rfl
  · rw [div_twist hz, zero_mul]; rfl

end Gauge

/-! ## The refutation -/

section Refute

variable {r₀ R r d η : ℝ} {x₀ : E3}

theorem euclid_bounds (r₀ R : ℝ) :
    CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R 1 1 0 := by
  refine ⟨fun x _ u w => (real_inner_comm u w).symm, continuousOn_const,
    fun x _ a b => hasFDerivWithinAt_const _ _ _, fun x _ w => ?_, fun x _ w => ?_,
    fun x _ u v w => by simp⟩
  · rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]
  · rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]

theorem measurable_twist : Measurable twist := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hrot := continuous_rot
  have := (hrot i).measurable; have := (hrot j).measurable
  unfold twist
  fun_prop

theorem norm_gt_of_mem_lensCap (hd : 0 ≤ d) (hx : ‖x₀‖ = r) {z : E3}
    (hz : z ∈ lensCap x₀ d r η) : r - η < ‖z‖ := by
  have h1 := norm_add_le z (d • x₀)
  rw [norm_smul, Real.norm_of_nonneg hd, hx] at h1
  linarith [hz.2]

theorem zero_notMem_lensCap (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hη : η < r) :
    (0 : E3) ∉ lensCap x₀ d r η := fun h => by
  have := norm_gt_of_mem_lensCap hd hx h
  rw [norm_zero] at this
  linarith

theorem abs_twist_le (z : E3) (i j : Fin 3) : |twist z i j| ≤ (‖z‖ ^ 5)⁻¹ * (2 * ‖z‖ ^ 2) := by
  have hc : ∀ k, |z k| ≤ ‖z‖ := fun k => by
    have := PiLp.norm_apply_le z k; rwa [Real.norm_eq_abs] at this
  have hr : ∀ k, |rot z k| ≤ ‖z‖ := by
    intro k; fin_cases k
    · simpa [rot] using hc 1
    · simpa [rot] using hc 0
    · simp [rot]
  have hp : ∀ k l, |z k * rot z l| ≤ ‖z‖ ^ 2 := fun k l => by
    rw [abs_mul, sq]; exact mul_le_mul (hc k) (hr l) (abs_nonneg _) (norm_nonneg _)
  rw [twist, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  linarith [abs_add_le (z i * rot z j) (z j * rot z i), hp i j, hp j i]

theorem abs_capTwist_le (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hη : η < r) (z : E3) (i j : Fin 3) :
    |capTwist x₀ d r η z i j| ≤ ((r - η) ^ 5)⁻¹ * (2 * r ^ 2) := by
  have hr : 0 < r - η := sub_pos.2 hη
  by_cases hz : z ∈ lensCap x₀ d r η
  · rw [capTwist, indicator_of_mem hz]
    have h1 := norm_gt_of_mem_lensCap hd hx hz
    have h2 := hz.1
    refine (abs_twist_le z i j).trans ?_
    gcongr
  · rw [capTwist, indicator_of_notMem hz]
    simp only [Pi.zero_apply, abs_zero]; positivity

/-- The field is not `0` above the lower face of a nonempty cap. -/
theorem capTwist_ne_zero (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hη0 : 0 < η) (hηr : η < r) :
    ¬ ∀ i j, ∀ᵐ z, 0 < capDepth x₀ d r η z → capTwist x₀ d r η z i j = 0 := by
  intro hP
  have hr : 0 < r := by linarith
  have h0 := zero_notMem_lensCap hd hx hηr
  -- an open set in the cap
  set U : Set E3 := {z | ‖z‖ < r ∧ (1 + d) * r - η < ‖z + d • x₀‖} with hU
  have hUo : IsOpen U := (isOpen_lt (f := fun z : E3 => ‖z‖) (g := fun _ => r)
    (by fun_prop) (by fun_prop)).inter (isOpen_lt (f := fun _ => ((1 + d) * r - η : ℝ))
      (g := fun z : E3 => ‖z + d • x₀‖) (by fun_prop) (by fun_prop))
  have hUn : U.Nonempty := by
    refine ⟨(1 - η / (2 * r)) • x₀, ?_, ?_⟩
    · have h1 : 0 < η / (2 * r) := by positivity
      have h2 : η / (2 * r) < 1 := by rw [div_lt_one (by positivity)]; linarith
      rw [norm_smul, hx, Real.norm_of_nonneg (by linarith)]
      nlinarith
    · have h2 : η / (2 * r) < 1 := by rw [div_lt_one (by positivity)]; linarith
      rw [← add_smul, norm_smul, hx, Real.norm_of_nonneg (by linarith)]
      have : η / (2 * r) * r = η / 2 := by field_simp
      nlinarith
  have hUD : ∀ z ∈ U, 0 < capDepth x₀ d r η z := fun z hz => by
    have h1 : 0 ≤ (1 + d) * r - η := by nlinarith
    have := pow_lt_pow_left₀ hz.2 h1 two_ne_zero
    rw [capDepth]; linarith
  -- on that set the field vanishes only on a plane
  have hae : ∀ᵐ z : E3, z ∈ U → z 0 = 0 := by
    filter_upwards [hP 0 0, hP 0 1] with z h1 h2 hz
    have hc : z ∈ lensCap x₀ d r η := ⟨hz.1.le, hz.2⟩
    have hzn : z ≠ 0 := fun h => h0 (h ▸ hc)
    have hq : (‖z‖ ^ 5)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hzn))
    have e1 := h1 (hUD z hz)
    have e2 := h2 (hUD z hz)
    rw [capTwist, indicator_of_mem hc, twist, mul_eq_zero_iff_left hq] at e1 e2
    simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
    have e3 : (z 0 ^ 2) ^ 2 + (z 0 * z 1) ^ 2 = 0 := by
      linear_combination z 0 ^ 2 * e2 - z 0 * z 1 * e1
    have : (z 0 ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (z 0 ^ 2), sq_nonneg (z 0 * z 1)]
    simpa using this
  have hplane : ∀ᵐ z : E3, z 0 ≠ 0 := by
    have h := Measure.addHaar_submodule (volume : Measure E3)
      (LinearMap.ker ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) : E3 →ₗ[ℝ] ℝ)) (fun h => by
        have : ee 0 ∈ (⊤ : Submodule ℝ E3) := trivial
        rw [← h, LinearMap.mem_ker] at this
        simp at this)
    exact measure_eq_zero_iff_ae_notMem.1 h
  have hU0 : volume U = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae, hplane] with z h1 h2 h3
    exact h2 (h1 h3)
  exact (hUo.measure_pos volume hUn).ne' hU0

theorem measurable_capTwist : Measurable (capTwist x₀ d r η) :=
  measurable_twist.indicator <| (measurableSet_le (f := fun z : E3 => ‖z‖) (g := fun _ => r)
    (by fun_prop) (by fun_prop)).inter (measurableSet_lt (f := fun _ => ((1 + d) * r - η : ℝ))
      (g := fun z : E3 => ‖z + d • x₀‖) (by fun_prop) (by fun_prop))

/-- `capTwist` is symmetric, so it lies in the class of fields on which the estimates are asked. -/
theorem isSymmTField_capTwist : IsSymmTField (capTwist x₀ d r η) := fun z i j => by
  by_cases hz : z ∈ lensCap x₀ d r η
  · simp only [capTwist, indicator_of_mem hz]
    exact twist_symm z i j
  · simp only [capTwist, indicator_of_notMem hz, Pi.zero_apply]

/-- **No estimate for a class that contains the field**: `TensorLensCapCoercivityOn 𝒢` is false for
the Euclidean metric, on every nonempty lens cap whose lower face lies above the core, if
`capTwist` is in `𝒢`. -/
theorem not_tensorLensCapCoercivityOn {𝒢 : TField → Prop} (h𝒢 : 𝒢 (capTwist x₀ d r η))
    (hr₀ : 0 ≤ r₀) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hη0 : 0 < η) (hη : η < r - r₀) :
    ¬ TensorLensCapCoercivityOn 𝒢 euclid3D (fun _ _ _ => 0) r₀ R x₀ d r η := by
  intro hco
  have hηr : η < r := by linarith
  have hκ : convexConst 1 1 0 ((1 + d) * R) = 1 := by simp [convexConst]
  exact capTwist_ne_zero hd hx hη0 hηr <| tensorLensCapInjectivity_of_coercivityOn one_pos one_pos
    le_rfl (euclid_bounds r₀ R) hd hx hrR hη.le (by norm_num) hco measurable_capTwist
    isSymmTField_capTwist (abs_capTwist_le hd hx hηr) (fun z hz => indicator_of_notMem hz _) h𝒢
    fun γ γ' γ'' a b s hab hγ ha hb hs _ hc =>
      integral_capTwist hγ hab ha hb hs (by rwa [hκ] at hc)

/-- **`GaugedTensorLensCapCoercivity` is false for the Euclidean metric**, on every nonempty lens
cap whose lower face lies above the core. -/
theorem not_gaugedTensorLensCapCoercivity (hr₀ : 0 ≤ r₀) (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hrR : r ≤ R) (hη0 : 0 < η) (hη : η < r - r₀) :
    ¬ GaugedTensorLensCapCoercivity euclid3D (fun _ _ _ => 0) r₀ R x₀ d r η :=
  not_tensorLensCapCoercivityOn (𝒢 := IsCapSolenoidal euclid3D R x₀ d r η)
    (isCapSolenoidal_capTwist hrR (zero_notMem_lensCap hd hx (by linarith)))
    hr₀ hd hx hrR hη0 hη

end Refute

/-! ## The gauge normal to the depth levels -/

section Normal

variable {r d η : ℝ} {x₀ : E3}

/-- The normal gauge of the Euclidean cap: `F z` is symmetric and annihilates the direction
`z + d x₀`, which is normal to the level sets of the depth. It is normal to the outer face
`|z| = r` only for `d = 0`. -/
def IsNormalGauge (x₀ : E3) (d : ℝ) (F : TField) : Prop :=
  ∀ z, (∀ i j, F z i j = F z j i) ∧ ∀ i, ∑ j, F z i j * (z + d • x₀) j = 0

/-- The symmetrised gradient `½ (∂ᵢ wⱼ + ∂ⱼ wᵢ)`. -/
def symGrad (w : E3 → E3) (z : E3) (i j : Fin 3) : ℝ :=
  1 / 2 * (fderiv ℝ w z (ee i) j + fderiv ℝ w z (ee j) i)

theorem apply_eq_sum (L : E3 →L[ℝ] E3) (y : E3) (i : Fin 3) :
    L y i = ∑ j, L (ee j) i * y j := by
  conv_lhs => rw [← sum_coord y]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The normal gauge for a potential, as an identity for the derivative of `w`. -/
theorem symGrad_normal {w : E3 → E3} {z y : E3} (h : ∀ i, ∑ j, symGrad w z i j * y j = 0) (e : E3) :
    inner ℝ (fderiv ℝ w z y) e + inner ℝ (fderiv ℝ w z e) y = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [symGrad, Fin.sum_univ_three] at h0 h1 h2
  simp only [inner_eq, apply_eq_sum _ y, apply_eq_sum _ e, Fin.sum_univ_three]
  linear_combination 2 * e 0 * h0 + 2 * e 1 * h1 + 2 * e 2 * h2

/-- **The normal gauge excludes potentials.** If `w` vanishes on the outer face `|z| = r` of the
cap and its symmetrised gradient is in the normal gauge inside, then `w = 0` inside. Nothing is
assumed about `w` on the lower face. -/
theorem eq_zero_of_symGrad_normal (hc : 0 ≤ (1 + d) * r - η) (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    {w : E3 → E3} (hw : ContinuousOn w (lensCap x₀ d r η))
    (hwd : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → DifferentiableAt ℝ w z)
    (hout : ∀ z ∈ lensCap x₀ d r η, ‖z‖ = r → w z = 0)
    (hgauge : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r →
      ∀ i, ∑ j, symGrad w z i j * (z + d • x₀) j = 0) :
    ∀ z ∈ lensCap x₀ d r η, w z = 0 := by
  have hUo : IsOpen {z : E3 | ‖z‖ < r ∧ (1 + d) * r - η < ‖z + d • x₀‖} :=
    (isOpen_lt (f := fun z : E3 => ‖z‖) (g := fun _ => r) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun _ => ((1 + d) * r - η : ℝ)) (g := fun z : E3 => ‖z + d • x₀‖)
        (by fun_prop) (by fun_prop))
  -- the ray from `-d x₀` through `z`, up to the outer face
  have hray : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → ∃ s₁ : ℝ, 1 ≤ s₁ ∧
      (∀ s ∈ Icc 1 s₁, s • (z + d • x₀) - d • x₀ ∈ lensCap x₀ d r η) ∧
      (∀ s ∈ Ico 1 s₁, ‖s • (z + d • x₀) - d • x₀‖ < r) ∧
      ‖s₁ • (z + d • x₀) - d • x₀‖ = r := by
    intro z hz hzr
    set y := z + d • x₀ with hy
    have hy0 : 0 < ‖y‖ := hc.trans_lt hz.2
    have hdr : 0 ≤ (1 + d) * r := mul_nonneg (by linarith) (hx ▸ norm_nonneg _)
    set q : ℝ → E3 := fun s => s • y - d • x₀ with hq
    have hq1 : q 1 = z := by simp [hq, hy]
    have hqc : ContinuousOn (fun s => ‖q s‖) (Icc 1 (1 + (1 + d) * r / ‖y‖)) :=
      (by simp only [hq]; fun_prop : Continuous fun s => ‖q s‖).continuousOn
    have hbig : r ≤ ‖q (1 + (1 + d) * r / ‖y‖)‖ := by
      have h1 := norm_sub_norm_le ((1 + (1 + d) * r / ‖y‖) • y) (d • x₀)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hd, hx,
        add_mul, div_mul_cancel₀ _ hy0.ne'] at h1
      simp only [hq]; linarith
    obtain ⟨s₁, hs₁, hs₁r⟩ := intermediate_value_Icc
      (le_add_of_nonneg_right (by positivity)) hqc ⟨by rw [hq1]; exact hzr.le, hbig⟩
    change ‖q s₁‖ = r at hs₁r
    have hin : ∀ s ∈ Ico 1 s₁, ‖q s‖ < r := fun s hs => by
      have h1 : 0 < s₁ - 1 := by linarith [hs.1, hs.2]
      have e : (s₁ - 1) • q s = (s₁ - s) • q 1 + (s - 1) • q s₁ := by
        simp only [hq]; module
      have h2 := norm_add_le ((s₁ - s) • q 1) ((s - 1) • q s₁)
      rw [← e, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h1.le,
        Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg (by linarith [hs.1]),
        hs₁r, hq1] at h2
      have h3 : (s₁ - s) * ‖z‖ < (s₁ - s) * r :=
        mul_lt_mul_of_pos_left hzr (by linarith [hs.2])
      nlinarith
    refine ⟨s₁, hs₁.1, fun s hs => ⟨?_, ?_⟩, hin, hs₁r⟩
    · rcases hs.2.lt_or_eq with h | h
      · exact (hin s ⟨hs.1, h⟩).le
      · rw [h]; exact hs₁r.le
    · rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
      exact hz.2.trans_le (le_mul_of_one_le_left hy0.le hs.1)
  -- derivative along the ray
  have hder : ∀ (y : E3) (s : ℝ), s • y - d • x₀ ∈ lensCap x₀ d r η → ‖s • y - d • x₀‖ < r →
      HasDerivAt (fun s : ℝ => w (s • y - d • x₀)) (fderiv ℝ w (s • y - d • x₀) y) s := by
    intro y s h1 h2
    have h3 : HasDerivAt (fun s : ℝ => s • y - d • x₀) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).sub_const (d • x₀)
    exact (hwd _ h1 h2).hasFDerivAt.comp_hasDerivAt s h3
  have hwc : ∀ (y : E3) (s₁ : ℝ), (∀ s ∈ Icc 1 s₁, s • y - d • x₀ ∈ lensCap x₀ d r η) →
      ContinuousOn (fun s : ℝ => w (s • y - d • x₀)) (Icc 1 s₁) := fun y s₁ h =>
    hw.comp (by fun_prop) h
  -- the normal component vanishes
  have hstep1 : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → inner ℝ (w z) (z + d • x₀) = 0 := by
    intro z hz hzr
    obtain ⟨s₁, h1, hcap, hin, hend⟩ := hray z hz hzr
    set y := z + d • x₀ with hy
    have hconst := constant_of_has_deriv_right_zero
      (f := fun s : ℝ => inner ℝ (w (s • y - d • x₀)) y)
      ((hwc y s₁ hcap).inner continuousOn_const) (fun s hs => by
        have hs' := hcap s ⟨hs.1, hs.2.le⟩
        have h2 := ((hder y s hs' (hin s hs)).inner ℝ (hasDerivAt_const s y))
        have h3 := symGrad_normal (hgauge _ hs' (hin s hs)) y
        rw [sub_add_cancel, map_smul, inner_smul_left, inner_smul_right] at h3
        have h4 : inner ℝ (fderiv ℝ w (s • y - d • x₀) y) y = 0 := by
          have : (2 * s) * inner ℝ (fderiv ℝ w (s • y - d • x₀) y) y = 0 := by
            simp only [conj_trivial] at h3; linarith
          exact (mul_eq_zero.1 this).resolve_left (by linarith [hs.1])
        rw [inner_zero_right, zero_add, h4] at h2
        exact h2.hasDerivWithinAt) s₁ (right_mem_Icc.2 h1)
    simp only [one_smul] at hconst
    rw [hout _ (hcap s₁ (right_mem_Icc.2 h1)) hend, inner_zero_left, hy, add_sub_cancel_right]
      at hconst
    exact hconst.symm
  -- hence the derivative in the normal direction is `w` itself
  have hstep2 : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → ∀ e,
      inner ℝ (fderiv ℝ w z (z + d • x₀)) e = inner ℝ (w z) e := by
    intro z hz hzr e
    have h1 : HasFDerivAt (fun z => inner ℝ (w z) (z + d • x₀)) (0 : E3 →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
        (eventually_of_mem (hUo.mem_nhds ⟨hzr, hz.2⟩) fun p hp => hstep1 p ⟨hp.1.le, hp.2⟩ hp.1)
    have h2 := (hwd z hz hzr).hasFDerivAt.inner ℝ ((hasFDerivAt_id z).add_const (d • x₀))
    have h3 := congrArg (fun L : E3 →L[ℝ] ℝ => L e) (h1.unique h2)
    simp [fderivInnerCLM_apply] at h3
    have h4 := symGrad_normal (hgauge z hz hzr) e
    linarith
  intro z hz
  rcases (show ‖z‖ ≤ r from hz.1).lt_or_eq with hzr | hzr
  swap
  · exact hout z hz hzr
  obtain ⟨s₁, h1, hcap, hin, hend⟩ := hray z hz hzr
  set y := z + d • x₀ with hy
  refine ext_inner_right ℝ fun e => ?_
  have hconst := constant_of_has_deriv_right_zero
    (f := fun s : ℝ => s⁻¹ * inner ℝ (w (s • y - d • x₀)) e)
    ((continuousOn_id.inv₀ fun s hs => by simp only [id]; linarith [hs.1]).mul
      ((hwc y s₁ hcap).inner continuousOn_const)) (fun s hs => by
      have hs0 : s ≠ 0 := by linarith [hs.1]
      have hs' := hcap s ⟨hs.1, hs.2.le⟩
      have h2 := (hasDerivAt_inv hs0).mul
        ((hder y s hs' (hin s hs)).inner ℝ (hasDerivAt_const s e))
      have h3 := hstep2 _ hs' (hin s hs) e
      rw [sub_add_cancel, map_smul, inner_smul_left] at h3
      simp only [conj_trivial] at h3
      refine (h2.congr_deriv ?_).hasDerivWithinAt
      rw [inner_zero_right, zero_add, ← h3]
      field_simp
      ring) s₁ (right_mem_Icc.2 h1)
  simp only [one_smul, inv_one, one_mul] at hconst
  rw [hout _ (hcap s₁ (right_mem_Icc.2 h1)) hend, inner_zero_left, mul_zero, hy,
    add_sub_cancel_right] at hconst
  rw [inner_zero_left]; exact hconst.symm

end Normal

end MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D
