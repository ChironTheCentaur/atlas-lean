/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

/-!
# Conditional conformal rigidity of the outer shell in 3D (BR-9c-1)

Two conformal metrics `g₁` and `g₂ = e^{2f} g₁` on the shell `r₀ ≤ ‖z‖ ≤ R` that satisfy a convexity
condition and have the same lens data for chords of the shell are equal there, that is `f = 0`,
**provided** the scalar ray transform of the known metric `g₁` is Hölder stable in thin collars.
Neither metric has to be radial, no gauge is imposed, `f` is not assumed small beyond what the
convexity condition for `g₂` says, and nothing is assumed in the core `‖z‖ < r₀`.

`conditional_outer_shell_rigidity_3D` does not apply here: it asks for the radial gauge
`(g₂ - g₁)(z, ·) = 0`, and `(g₂ - g₁)(z, z) = (e^{2f} - 1) g₁(z, z)` vanishes only where `f` does.

## Main results

* `integral_conformal_difference`: along a unit-speed `g₁`-geodesic the ray transform of `g₂ - g₁`
  is the integral of the function `e^{2f} - 1`.
* `exists_next_layer_of_stability`: one step inwards for a general pair of metrics, from stability
  of the linearised problem for their difference. No gauge.
* `linearCollarStability_of_scalar`: scalar stability gives that input for conformal pairs.
* `conditional_conformal_outer_shell_rigidity_3D`: the rigidity theorem.
* `euclid_scalarCollarHolderStability_signed`: the stability hypothesis is a theorem for the
  Euclidean metric and functions that do not change sign, with `α = k / (k + 1)`;
  `euclid_conformal_outer_shell_rigidity_of_signed_3D` is the resulting rigidity statement.

## What is assumed

`ScalarCollarHolderStability g₁ …` is a statement about the known metric alone: in collars of depth
`δ`, a `C^k` function `q` that vanishes for `‖z‖ ≥ r_c` satisfies `‖q‖_∞ ≤ K₀ B ^ α` up to the inner
edge of the collar, where `B` bounds its ray integrals divided by the half-length of the ray, and
`K₀` does not depend on `δ`. Without a sign condition on `q` it is not proved here for any metric.

It has the shape of the local scalar estimate of Uhlmann and Vasy, but it is stronger in two ways:
it is in the sup norm up to the inner edge of the collar, and `K₀` is independent of `δ`. Their
estimate carries an exponential weight that degenerates at the inner edge. The only support for the
stronger form is a heuristic: in a flat model of the collar, each tangential frequency solves an
Abel equation along the rays orthogonal to it. That uses dimension 3; in dimension 2 there are no
such rays and the statement is expected to fail.

The `k`-jet of `f` on `S_R` is assumed to vanish, not shown to (part of
`HasConformalShellExtension`), and the data are lens data for chords that stay in the shell
(`SameShellLensData`), not boundary distances.

## References

No mathematical novelty is claimed. Rigidity in a conformal class under a convex foliation is due
to Stefanov, Uhlmann and Vasy, without the stability hypothesis made here. For simple metrics and
all boundary distances, rigidity in a conformal class goes back to Mukhometov, with another proof by
Croke.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*,
  J. Amer. Math. Soc. 29 (2016), 299–332.
* C. B. Croke, *Rigidity and the distance between boundary points*,
  J. Differential Geom. 33 (1991), 445–464.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds DerivLipschitz IsUnitShellGeodesic3D IsCollarRay3D
    LinearCollarStability nonlinear_collar_absorption_holder_3D norm₁ shell_subset_ball)
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

/-! ## Conformal pairs -/

/-- The conformal metric `e^{2f} g`. -/
def conformalChange (f : E3 → ℝ) (g : Form3D) : Form3D := fun z => Real.exp (2 * f z) • g z

/-- The conformal factor minus one, `q = e^{2f} - 1`. -/
def conformalExcess (f : E3 → ℝ) (z : E3) : ℝ := Real.exp (2 * f z) - 1

lemma conformalChange_apply (f : E3 → ℝ) (g : Form3D) (z u w : E3) :
    conformalChange f g z u w = Real.exp (2 * f z) * g z u w := rfl

lemma conformalChange_sub_apply (f : E3 → ℝ) (g : Form3D) (z u w : E3) :
    conformalChange f g z u w - g z u w = conformalExcess f z * g z u w := by
  rw [conformalChange_apply, conformalExcess]; ring

lemma conformalExcess_eq_zero_iff {f : E3 → ℝ} {z : E3} : conformalExcess f z = 0 ↔ f z = 0 := by
  rw [conformalExcess, sub_eq_zero, Real.exp_eq_one_iff]; simp

section Generic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

lemma contDiff_excess_smul {f : V → ℝ} {g : V → F} {k : ℕ} (hf : ContDiff ℝ k f)
    (hg : ContDiff ℝ k g) :
    ContDiff ℝ k fun z => Real.exp (2 * f z) • g z - g z :=
  ((contDiff_const.mul hf).exp.fun_smul hg).sub hg

end Generic

lemma contDiff_conformalExcess {f : E3 → ℝ} {k : ℕ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (conformalExcess f) :=
  (contDiff_const.mul hf).exp.sub contDiff_const

lemma conformalChange_eq_of_eq_zero {f : E3 → ℝ} {z : E3} (h : f z = 0) (g : Form3D) :
    conformalChange f g z = g z := by
  ext u w
  rw [conformalChange_apply, h, mul_zero, Real.exp_zero, one_mul]

/-- `‖e^{2f} g - g‖ ≤ |e^{2f} - 1| ‖g‖` pointwise. -/
lemma norm_conformal_difference_le (f : E3 → ℝ) (g : Form3D) (z : E3) :
    ‖conformalChange f g z - g z‖ ≤ |conformalExcess f z| * ‖g z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _
    (mul_nonneg (abs_nonneg _) (norm_nonneg (g z))) fun u w => ?_
  rw [_root_.sub_apply, _root_.sub_apply, conformalChange_sub_apply, Real.norm_eq_abs, abs_mul,
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs, ← mul_assoc]
  exact (g z).le_opNorm₂ u w

lemma eq_zero_of_conformalChange_eq {f : E3 → ℝ} {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M : ℝ} (hc₀ : 0 < c₀) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {z : E3}
    (hz : z ∈ outerShell3D r₀ R) (h : conformalChange f g z = g z) : f z = 0 := by
  let e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have h1 := hg.lower z hz e
  rw [he, one_pow, mul_one] at h1
  have h2 := conformalChange_sub_apply f g z e e
  rw [h, sub_self] at h2
  exact conformalExcess_eq_zero_iff.1 ((mul_eq_zero.1 h2.symm).resolve_right
    (hc₀.trans_le h1).ne')

/-- **The ray transform of a conformal difference is a scalar ray transform.** Along a unit-speed
`g`-geodesic, `(e^{2f} g - g)(γ', γ') = e^{2f} - 1`. -/
theorem integral_conformal_difference {f : E3 → ℝ} {g : Form3D}
    {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3} {r₀ r_c τ : ℝ}
    (h : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ r_c τ) :
    ∫ t in (-τ)..τ, (conformalChange f g (γ t) (γ' t) (γ' t) - g (γ t) (γ' t) (γ' t)) =
      ∫ t in (-τ)..τ, conformalExcess f (γ t) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by linarith [h.hτ])] at ht
  rw [conformalChange_sub_apply, h.unit t ht, mul_one]

/-! ## The scalar stability hypothesis -/

/-- Functions of class `C^k` on `ℝ³` that vanish for `‖z‖ ≥ r_c`, with `‖D^k q‖ ≤ Λ` for
`‖z‖ ≥ r₀`. The values in the core are unrestricted. -/
structure IsCollarFunction (q : E3 → ℝ) (r₀ r_c : ℝ) (k : ℕ) (Λ : ℝ) : Prop where
  contDiff : ContDiff ℝ k q
  vanish : ∀ z, r_c ≤ ‖z‖ → q z = 0
  bound : ∀ z, r₀ ≤ ‖z‖ → ‖iteratedFDeriv ℝ k q z‖ ≤ Λ

/-- **The hypothesis: Hölder stability of the scalar ray transform of `g₁` in thin collars.** At
every radius `r_c ∈ (r₀, R]` and for every `Λ` there are `K₀` and `δ₁ > 0` such that, in collars of
depth `δ ≤ δ₁`, every `q ∈ 𝓠` of class `C^k` with bound `Λ` whose integrals over the `g₁`-rays of
the collar are at most `B τ` satisfies `|q| ≤ K₀ B ^ α` on the collar. The constant does not depend
on `δ`, and the bound holds up to the inner edge of the collar.

As written it mentions only the known metric `g₁`. But the class `𝓠` is the caller's choice.
`exists_next_conformal_layer` and `conformal_outer_shell_rigidity_of_extension` ask only that `𝓠`
contain `e^{2f} - 1`; `conditional_conformal_outer_shell_rigidity_3D` asks that it contain every
`q` equal to `e^{2f} - 1` on the shell. With `𝓠 = {q | q = e^{2f} - 1 on the shell}`, which meets
both, it is an assumption about the given pair. For `𝓠 = Set.univ` it is NOT proved in this
library for any metric, and it is stronger than the weighted estimate of Uhlmann–Vasy; see the
module docstring. -/
def ScalarCollarHolderStability (g₁ : Form3D) (Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) (k : ℕ) (α : ℝ) (𝓠 : Set (E3 → ℝ)) : Prop :=
  ∀ r_c ∈ Ioc r₀ R, ∀ Λ : ℝ, ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ →
    ∀ q ∈ 𝓠, IsCollarFunction q r₀ r_c k Λ → ∀ B : ℝ, 0 ≤ B →
      (∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
        |∫ t in (-τ)..τ, q (γ t)| ≤ B * τ) →
      ∀ z, r_c - δ ≤ ‖z‖ → ‖z‖ ≤ r_c → |q z| ≤ K₀ * B ^ α

/-- The norm of a metric on the shell is at most its upper ellipticity constant. -/
lemma norm_metric_le {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
    (hc₀ : 0 ≤ c₀) (hC : 0 ≤ C) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {z : E3}
    (hz : z ∈ outerShell3D r₀ R) : ‖g z‖ ≤ C :=
  norm_le_of_quadratic_le (hg.symm z (shell_subset_ball hz))
    (fun v => (by positivity : 0 ≤ c₀ * ‖v‖ ^ 2).trans (hg.lower z hz v)) hC (hg.upper z hz)

/-- **From scalar to tensor stability, for a conformal pair.** If `q = e^{2f} - 1` obeys the scalar
estimate in a collar inside the shell, then `g₂ - g₁ = q g₁` obeys the estimate that the absorption
argument needs, with `K₀` replaced by `C K₀`. -/
theorem linearCollarStability_of_scalar {f : E3 → ℝ} {g₁ : Form3D}
    {Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ r_c c₀ C M δ K₀ α : ℝ} (hc₀ : 0 ≤ c₀) (hC : 0 ≤ C)
    (hδ : δ ≤ r_c - r₀) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M)
    (hst : ∀ B : ℝ, 0 ≤ B →
      (∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
        |∫ t in (-τ)..τ, conformalExcess f (γ t)| ≤ B * τ) →
      ∀ z, r_c - δ ≤ ‖z‖ → ‖z‖ ≤ r_c → |conformalExcess f z| ≤ K₀ * B ^ α) :
    LinearCollarStability g₁ (conformalChange f g₁) Dg₁ r₀ r_c δ (C * K₀) α := by
  intro B hB hray z hz hz'
  have h1 := hst B hB (fun γ γ' γ'' τ hγ => by
    rw [← integral_conformal_difference hγ.toIsUnitShellGeodesic3D]
    exact hray γ γ' γ'' τ hγ) z hz hz'
  have h2 := norm_metric_le hc₀ hC hg₁ (z := z) ⟨by linarith, hz'⟩
  refine (norm_conformal_difference_le f g₁ z).trans ?_
  have h3 := mul_le_mul h1 h2 (norm_nonneg (g₁ z)) ((abs_nonneg _).trans h1)
  linarith

/-! ## One layer -/

/-- **One layer, without a gauge.** For a general pair of metrics with the same lens data that agree
for `‖z‖ ≥ r`: if the linearised problem is Hölder stable for their difference in all thin collars
below `S_r`, then they agree for `‖z‖ ≥ r - δ` for some `δ > 0`. -/
theorem exists_next_layer_of_stability {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α r K₀ δ₁ : ℝ} {k : ℕ}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hreg : ContDiff ℝ k fun z => g₂ z - g₁ z)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) (hr : r ∈ Ioc r₀ R)
    (hvan : ∀ z, r ≤ ‖z‖ → g₂ z = g₁ z) (hK₀ : 0 ≤ K₀) (hδ₁ : 0 < δ₁)
    (hst : ∀ δ, 0 < δ → δ ≤ δ₁ → LinearCollarStability g₁ g₂ Dg₁ r₀ r δ K₀ α) :
    ∃ δ > 0, ∀ z, r - δ ≤ ‖z‖ → g₂ z = g₁ z := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hreg2 : ContDiff ℝ 2 fun z => g₂ z - g₁ z := hreg.of_le (by exact_mod_cast hk)
  have hr0 : 0 < r := hr₀.trans hr.1
  have hvan0 : ∀ z, r ≤ ‖z‖ → g₂ z - g₁ z = 0 := fun z hz => sub_eq_zero.2 (hvan z hz)
  obtain ⟨Λ, M₂, hΛ, hM₂⟩ := exists_deriv_bounds hk hreg hvan0
  obtain ⟨A, hA, hint⟩ := collar_interpolation_order (k := k) (by omega) Λ
  have hconv' : 3 / (2 * c₀) * M * r < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr.2 (by positivity)) hconv
  have hθα : 1 ≤ 2 * (((k : ℝ) - 1) / k) * α := by
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hk0, one_mul]; exact hαk
  obtain ⟨δ₀, hδ₀, -, habs⟩ := nonlinear_collar_absorption_holder_3D (M₂ := M₂) (A := A)
    (θ := ((k : ℝ) - 1) / k) (α := α) (K₀ := K₀) hr.1 hr0 hc₀ hC hM hM hK0 hconv' hA.le
    (div_pos hk1 hk0) (by rw [div_le_one hk0]; linarith) hα hθα hK₀
  obtain ⟨δ, hδ, h1, h2, h3⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ < r - r₀ := by
    have h := hr.1
    refine ⟨min (min δ₀ δ₁) ((r - r₀) / 2), lt_min (lt_min hδ₀ hδ₁) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (by linarith)⟩
  have htt := sameCollarTravelTimes_of_lens hr₀ hr.1 hr.2 hc₀ hC hM hK0 hconv hg₁ hg₂ hK₁ hK₂
    hreg2 hvan hlens h3
  exact ⟨δ, hδ, habs δ hδ h1 g₁ g₂ Dg₁ Dg₂ (collarBounds_mono hg₁ hr.2)
    (collarBounds_mono hg₂ hr.2) (derivLipschitz_mono hK₂ hr.2) hreg2 hvan (fun z _ => hM₂ z) htt
    (fun H hH z hz => hint _ (fun z => g₂ z - g₁ z) (r - δ) r hreg hr0 hvan0 (fun z _ => hΛ z) H
      hH z hz) (hst δ hδ h2)⟩

/-- **One layer for a conformal pair.** If `f` vanishes for `‖z‖ ≥ r`, `r₀ < r ≤ R`, then it
vanishes for `‖z‖ ≥ r - δ` for some `δ > 0`. -/
theorem exists_next_conformal_layer {f : E3 → ℝ} {g₁ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α r : ℝ} {k : ℕ} {𝓠 : Set (E3 → ℝ)}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g₁) (h𝓠 : conformalExcess f ∈ 𝓠)
    (hlens : SameShellLensData g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R)
    (hstab : ScalarCollarHolderStability g₁ Dg₁ r₀ R k α 𝓠) (hr : r ∈ Ioc r₀ R)
    (hvan : ∀ z, r ≤ ‖z‖ → f z = 0) :
    ∃ δ > 0, ∀ z, r - δ ≤ ‖z‖ → f z = 0 := by
  have hq := contDiff_conformalExcess hf
  have hq0 : ∀ z, r ≤ ‖z‖ → conformalExcess f z = 0 := fun z hz =>
    conformalExcess_eq_zero_iff.2 (hvan z hz)
  obtain ⟨Λ, -, hΛ, -⟩ := exists_deriv_bounds hk hq hq0
  obtain ⟨K₀, hK₀, δ₁, hδ₁, hst⟩ := hstab r hr Λ
  have hrr : 0 < r - r₀ := sub_pos.2 hr.1
  obtain ⟨δ, hδ, h⟩ := exists_next_layer_of_stability (K₀ := C * K₀) (δ₁ := min δ₁ (r - r₀)) hr₀ hc₀
    hC hM hK0 hconv hk hα hαk hg₁ hg₂ hK₁ hK₂ (contDiff_excess_smul hf hg) hlens hr
    (fun z hz => conformalChange_eq_of_eq_zero (hvan z hz) g₁) (by positivity) (lt_min hδ₁ hrr)
    fun δ hδ hδ' => linearCollarStability_of_scalar hc₀.le hC.le (hδ'.trans (min_le_right _ _))
      (collarBounds_mono hg₁ hr.2) fun B hB hray =>
        hst δ hδ (hδ'.trans (min_le_left _ _)) _ h𝓠 ⟨hq, hq0, fun z _ => hΛ z⟩ B hB hray
  refine ⟨min δ (r - r₀), lt_min hδ hrr, fun z hz => ?_⟩
  rcases le_total r ‖z‖ with h1 | h1
  · exact hvan z h1
  · exact eq_zero_of_conformalChange_eq hc₀ hg₁
      ⟨by linarith [min_le_right δ (r - r₀)], h1.trans hr.2⟩
      (h z (by linarith [min_le_left δ (r - r₀)]))

/-! ## The rigidity theorem -/

/-- Conformal rigidity for metrics given on the whole ball. The coefficients in the core enter only
through their smoothness; see `conditional_conformal_outer_shell_rigidity_3D`. -/
theorem conformal_outer_shell_rigidity_of_extension {f : E3 → ℝ} {g₁ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α : ℝ} {k : ℕ} {𝓠 : Set (E3 → ℝ)}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g₁) (hout : ∀ z, R ≤ ‖z‖ → f z = 0)
    (h𝓠 : conformalExcess f ∈ 𝓠)
    (hlens : SameShellLensData g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R)
    (hstab : ScalarCollarHolderStability g₁ Dg₁ r₀ R k α 𝓠) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  refine outer_shell_vanishing_of_continuousOn_3D hr₀ hrR hf.continuous.continuousOn ?_
  intro r hr hprev x₀ hx₀
  have hvan : ∀ z, r ≤ ‖z‖ → f z = 0 := fun z hz =>
    eq_zero_of_vanishing_outside hf.continuous (hr₀.trans hr.1)
      (fun z hz => by
        rcases le_total ‖z‖ R with h1 | h1
        · exact hprev z ⟨(hr.1.trans hz).le, h1⟩ hz
        · exact hout z h1) hz
  obtain ⟨δ, hδ, hfin⟩ := exists_next_conformal_layer hr₀ hc₀ hC hM hK0 hconv hk hα hαk hg₁ hg₂ hK₁
    hK₂ hf hg h𝓠 hlens hstab hr hvan
  refine ⟨δ, hδ, fun z hz => hfin z ?_⟩
  have h1 := norm_sub_norm_le x₀ z
  have h2 : ‖x₀‖ = r := by simpa using hx₀
  have h3 : ‖z - x₀‖ < δ := by simpa [dist_eq_norm] using hz.1
  rw [norm_sub_rev] at h1
  linarith

/-- The metric `g₁` and the function `f` **on the shell** extend to a field of forms and a function
of class `C^k` on `ℝ³`, the function vanishing for `‖z‖ ≥ R`, such that both `g₁` and `e^{2f} g₁`
satisfy the stated bounds on the shell. This encodes regularity on the closed shell and the
vanishing of the `k`-jet of `f` on `S_R`. The values of `g₁` and `f` in the core do not occur, and
the extension need not be positive or free of trapping there.

The bounds for `e^{2f} g₁` restrict `f`: they include the convexity bound `M` for its derivative. -/
def HasConformalShellExtension (g₁ g₂ : Form3D) (f : E3 → ℝ)
    (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R c₀ C M K : ℝ) (k : ℕ) : Prop :=
  ∃ (G : Form3D) (F : E3 → ℝ) (DG₁ DG₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ),
    (∀ z ∈ outerShell3D r₀ R, G z = g₁ z ∧ conformalChange F G z = g₂ z ∧ F z = f z ∧
      DG₁ z = Dg₁ z ∧ DG₂ z = Dg₂ z) ∧
    CollarMetricBounds G DG₁ r₀ R c₀ C M ∧
    CollarMetricBounds (conformalChange F G) DG₂ r₀ R c₀ C M ∧
    DerivLipschitz DG₁ R K ∧ DerivLipschitz DG₂ R K ∧
    ContDiff ℝ k F ∧ ContDiff ℝ k G ∧ ∀ z, R ≤ ‖z‖ → F z = 0

/-- **Conditional conformal rigidity of the outer shell (BR-9c-1).** Let `g₁` and `g₂ = e^{2f} g₁`
be Riemannian metrics on the shell `r₀ ≤ ‖z‖ ≤ R`, not necessarily radial, satisfying the convexity
condition `(3 / (2 c₀)) M R < 1`, with matching `k`-jets on `S_R` (`hext`) and the same lens data
for chords of the shell (`hlens`). If the scalar ray transform of `g₁` is Hölder stable in thin
collars with exponent `α ≥ k / (2 (k - 1))` (`hstab`), then `f = 0` and `g₂ = g₁` on the whole
shell.

No gauge is imposed and nothing is assumed in the core `‖z‖ < r₀`. The theorem is conditional:
`hstab` with `𝓠 = Set.univ` is a local scalar stability estimate which this library does not prove,
and which is stronger than the weighted estimate of Uhlmann–Vasy. -/
theorem conditional_conformal_outer_shell_rigidity_3D {g₁ g₂ : Form3D} {f : E3 → ℝ}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α : ℝ} {k : ℕ} {𝓠 : Set (E3 → ℝ)}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hext : HasConformalShellExtension g₁ g₂ f Dg₁ Dg₂ r₀ R c₀ C M K k)
    (h𝓠 : ∀ q : E3 → ℝ, (∀ z ∈ outerShell3D r₀ R, q z = Real.exp (2 * f z) - 1) → q ∈ 𝓠)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hstab : ScalarCollarHolderStability g₁ Dg₁ r₀ R k α 𝓠) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 ∧ g₂ z = g₁ z := by
  obtain ⟨G, F, DG₁, DG₂, he, hG₁, hG₂, hL₁, hL₂, hF, hG, hout⟩ := hext
  have key := conformal_outer_shell_rigidity_of_extension (𝓠 := 𝓠) (α := α) hr₀ hrR hc₀ hC hM hK0
    hconv hk hα hαk hG₁ hG₂ hL₁ hL₂ hF hG hout
    (h𝓠 _ fun z hz => by rw [conformalExcess, (he z hz).2.2.1])
    (fun γ γ' γ'' T hγ h1 h2 => by
      obtain ⟨η, η', η'', hη, h3⟩ := hlens γ γ' γ'' T (unitShellGeodesic_congr
        (fun z hz => ⟨(he z hz).1.symm, (he z hz).2.2.2.1.symm⟩) hγ) h1 h2
      exact ⟨η, η', η'', unitShellGeodesic_congr
        (fun z hz => ⟨(he z hz).2.1, (he z hz).2.2.2.2⟩) hη, h3⟩)
    (fun r_c hr Λ => by
      obtain ⟨K₀, hK₀, δ₁, hδ₁, hst⟩ := hstab r_c hr Λ
      refine ⟨K₀, hK₀, δ₁, hδ₁, fun δ hδ hδ' q hq hN B hB hray => hst δ hδ hδ' q hq hN B hB ?_⟩
      intro γ γ' γ'' τ hγ
      have he' : ∀ z ∈ outerShell3D r₀ r_c, G z = g₁ z ∧ DG₁ z = Dg₁ z := fun z hz =>
        have hz' : z ∈ outerShell3D r₀ R := ⟨hz.1, hz.2.trans hr.2⟩
        ⟨(he z hz').1, (he z hz').2.2.2.1⟩
      exact hray γ γ' γ'' τ ⟨unitShellGeodesic_congr he' hγ.toIsUnitShellGeodesic3D,
        hγ.in_collar, hγ.bdry_pos, hγ.bdry_neg⟩)
  intro z hz
  have h0 := key z hz
  refine ⟨(he z hz).2.2.1 ▸ h0, ?_⟩
  rw [← (he z hz).1, ← (he z hz).2.1, conformalChange_eq_of_eq_zero h0]

/-! ## The stability hypothesis holds for functions of one sign and the Euclidean metric -/

/-- Functions that do not change sign on the shell. -/
def signedFunctions (r₀ R : ℝ) : Set (E3 → ℝ) :=
  {q | (∀ z ∈ outerShell3D r₀ R, 0 ≤ q z) ∨ ∀ z ∈ outerShell3D r₀ R, q z ≤ 0}

/-- There is a unit vector orthogonal to a given vector of `ℝ³`. -/
lemma exists_unit_orthogonal (z : E3) : ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ z e = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨EuclideanSpace.single 0 1, by simp, inner_zero_left _⟩
  have h : 0 < Module.finrank ℝ (ℝ ∙ z)ᗮ := by
    have h1 := (ℝ ∙ z).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hz] at h1
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h
  have hv0 : ‖(v : E3)‖ ≠ 0 := by simpa using hv
  refine ⟨‖(v : E3)‖⁻¹ • (v : E3), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
  · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2, mul_zero]

/-- The collar estimate for a nonnegative function and straight chords: a small integral over the
chord touching at the maximum forces a small maximum. -/
lemma euclid_nonneg_collar_bound {r₀ r_c δ Λ A B : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hA : 0 < A) (hr : 0 < r_c) (hcol : r₀ ≤ r_c - δ) {q : E3 → ℝ}
    (hN : IsCollarFunction q r₀ r_c k Λ) (hpos : ∀ z ∈ outerShell3D r₀ r_c, 0 ≤ q z)
    (hint : ∀ H : ℝ, (∀ z, r_c - δ ≤ ‖z‖ → ‖q z‖ ≤ H) →
      ∀ z, r_c - δ ≤ ‖z‖ → ‖fderiv ℝ q z‖ ≤ A * H ^ (((k : ℝ) - 1) / k)) (hB : 0 ≤ B)
    (hray : ∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ),
      IsCollarRay3D euclid3D (fun _ _ _ => 0) γ γ' γ'' r₀ r_c δ τ →
        |∫ t in (-τ)..τ, q (γ t)| ≤ B * τ) {z : E3} (hz : r_c - δ ≤ ‖z‖) (hz' : ‖z‖ ≤ r_c) :
    |q z| ≤ (4 * A * r_c) ^ ((k : ℝ) / (k + 1)) * B ^ ((k : ℝ) / (k + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hqc : Continuous q := hN.contDiff.continuous
  have hcpt : IsCompact (Metric.closedBall (0 : E3) r_c ∩ {z | r_c - δ ≤ ‖z‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨z₀, hz₀, hmax⟩ := hcpt.exists_isMaxOn ⟨z, by simpa using hz', hz⟩
    hqc.abs.continuousOn
  set H := |q z₀| with hH
  have hzH : |q z| ≤ H := hmax ⟨by simpa using hz', hz⟩
  refine hzH.trans ?_
  have hz₀r : ‖z₀‖ ≤ r_c := by simpa using hz₀.1
  rcases (abs_nonneg (q z₀)).eq_or_lt with h0 | h0
  · rw [hH, ← h0]; positivity
  have hz₀lt : ‖z₀‖ < r_c := lt_of_le_of_ne hz₀r fun he => by
    rw [hN.vanish z₀ he.ge, abs_zero] at h0; exact h0.false
  have hall : ∀ w, r_c - δ ≤ ‖w‖ → ‖q w‖ ≤ H := by
    intro w hw
    rw [Real.norm_eq_abs]
    rcases le_total ‖w‖ r_c with h1 | h1
    · exact hmax ⟨by simpa using h1, hw⟩
    · rw [hN.vanish w h1, abs_zero]; exact h0.le
  set D := A * H ^ (((k : ℝ) - 1) / k) with hD
  have hD0 : 0 < D := by positivity
  have hDh : ∀ w, r_c - δ ≤ ‖w‖ → norm₁ q w ≤ D := hint H hall
  have hshell : z₀ ∈ outerShell3D r₀ r_c := ⟨hcol.trans hz₀.2, hz₀r⟩
  obtain ⟨e, he, ho⟩ := exists_unit_orthogonal z₀
  have hγ := euclid_chord_isCollarRay (r₀ := r₀) (δ := δ) he ho hcol hz₀.2 hz₀lt
  set τ := √(r_c ^ 2 - ‖z₀‖ ^ 2) with hτdef
  have hτ : 0 < τ := hγ.hτ
  have hτr : τ ≤ r_c := by
    rw [hτdef]; exact Real.sqrt_le_iff.2 ⟨hr.le, by linarith [sq_nonneg ‖z₀‖]⟩
  set p : ℝ → ℝ := fun t => q (z₀ + t • e) with hp
  have hpc : Continuous p := hqc.comp (by fun_prop)
  have hdiff : Differentiable ℝ q := hN.contDiff.differentiable (by
    exact_mod_cast (by omega : k ≠ 0))
  have hlip : ∀ t ∈ Icc (-τ) τ, |p t - p 0| ≤ D * |t| := by
    intro t ht
    have h1 := field_lipschitz_along hdiff he hτ.le (fun s hs => hDh _ (hγ.in_collar s hs)) ht
    simpa only [hp, zero_smul, add_zero, Real.norm_eq_abs] using h1
  have hp0 : p 0 = H := by
    simp only [hp, zero_smul, add_zero]; rw [hH, abs_of_nonneg (hpos z₀ hshell)]
  have hpτ : p τ = 0 := hN.vanish _ hγ.bdry_pos.ge
  set s := H / (2 * D) with hs
  have hs0 : 0 < s := by positivity
  have hsτ : s ≤ τ := by
    have h1 := hlip τ ⟨by linarith, le_rfl⟩
    rw [hpτ, zero_sub, abs_neg, abs_of_pos hτ, hp0, abs_of_pos h0] at h1
    rw [hs, div_le_iff₀ (by positivity)]
    nlinarith
  have hplow : ∀ t ∈ Icc (-s) s, H / 2 ≤ p t := by
    intro t ht
    have h1 := (abs_le.1 (hlip t ⟨by linarith [ht.1], ht.2.trans hsτ⟩)).1
    have h2 : D * |t| ≤ H / 2 := by
      calc D * |t| ≤ D * s := by gcongr; exact abs_le.2 ht
        _ = _ := by rw [hs]; field_simp
    linarith
  have hIlow : H / 2 * (2 * s) ≤ ∫ t in (-τ)..τ, p t := by
    calc H / 2 * (2 * s) = ∫ _ in (-s)..s, H / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (-s)..s, p t := intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hpc.intervalIntegrable _ _) hplow
      _ ≤ ∫ t in (-τ)..τ, p t := by
          refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) hsτ ?_
            (hpc.intervalIntegrable _ _)
          refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
          exact hpos _ (hγ.in_shell t (Ioc_subset_Icc_self ht))
  have hdata : ∫ t in (-τ)..τ, p t ≤ B * τ := (le_abs_self _).trans (hray _ _ _ τ hγ)
  have h1 : H ^ 2 ≤ 2 * D * (B * r_c) := by
    have h2 : H / 2 * (2 * s) = H ^ 2 / (2 * D) := by rw [hs]; field_simp
    have h3 : H ^ 2 / (2 * D) ≤ B * r_c := by
      rw [← h2]; exact hIlow.trans (hdata.trans (by gcongr))
    rwa [div_le_iff₀ (by positivity), mul_comm] at h3
  have h5 : H ^ (((k : ℝ) + 1) / k) ≤ 4 * A * r_c * B := by
    have h6 : H ^ (((k : ℝ) + 1) / k) * H ^ (((k : ℝ) - 1) / k) = H ^ 2 := by
      rw [← Real.rpow_add h0, ← Real.rpow_natCast]
      congr 1; field_simp; push_cast; ring
    have h7 : 0 < H ^ (((k : ℝ) - 1) / k) := by positivity
    refine le_of_mul_le_mul_right ?_ h7
    rw [h6]
    calc _ ≤ _ := h1
      _ ≤ 2 * (2 * D * (B * r_c)) := by linarith [(by positivity : 0 ≤ 2 * D * (B * r_c))]
      _ = _ := by rw [hD]; ring
  calc H = (H ^ (((k : ℝ) + 1) / k)) ^ ((k : ℝ) / (k + 1)) := by
        rw [← Real.rpow_mul h0.le, div_mul_div_cancel₀' (by positivity), div_self (by positivity),
          Real.rpow_one]
    _ ≤ (4 * A * r_c * B) ^ ((k : ℝ) / (k + 1)) := by gcongr
    _ = _ := Real.mul_rpow (by positivity) hB

lemma IsCollarFunction.neg {q : E3 → ℝ} {r₀ r_c Λ : ℝ} {k : ℕ}
    (h : IsCollarFunction q r₀ r_c k Λ) : IsCollarFunction (-q) r₀ r_c k Λ :=
  ⟨h.contDiff.neg, fun z hz => by rw [Pi.neg_apply, h.vanish z hz, neg_zero], fun z hz => by
    rw [iteratedFDeriv_neg_apply, norm_neg]; exact h.bound z hz⟩

/-- **The stability hypothesis is a theorem for functions of one sign and the Euclidean metric**,
with exponent `α = k / (k + 1)`. The case of functions that change sign is not proved here. -/
theorem euclid_scalarCollarHolderStability_signed {r₀ R : ℝ} (hr₀ : 0 < r₀) {k : ℕ}
    (hk : 1 ≤ k) :
    ScalarCollarHolderStability euclid3D (fun _ _ _ => 0) r₀ R k ((k : ℝ) / (k + 1))
      (signedFunctions r₀ R) := by
  intro r_c hrc Λ
  have hr : 0 < r_c := hr₀.trans hrc.1
  obtain ⟨A, hA, hint⟩ := collar_interpolation_order hk Λ
  refine ⟨(4 * A * r_c) ^ ((k : ℝ) / (k + 1)), by positivity, r_c - r₀, sub_pos.2 hrc.1, ?_⟩
  intro δ _ hδ' q hq hN B hB hray z hz hz'
  have hcol : r₀ ≤ r_c - δ := by linarith
  have hin : ∀ p : E3 → ℝ, IsCollarFunction p r₀ r_c k Λ →
      ∀ H : ℝ, (∀ z, r_c - δ ≤ ‖z‖ → ‖p z‖ ≤ H) →
        ∀ z, r_c - δ ≤ ‖z‖ → ‖fderiv ℝ p z‖ ≤ A * H ^ (((k : ℝ) - 1) / k) := fun p hp =>
    hint ℝ p (r_c - δ) r_c hp.contDiff hr hp.vanish fun w hw => hp.bound w (hcol.trans hw)
  have hsub : ∀ w ∈ outerShell3D r₀ r_c, w ∈ outerShell3D r₀ R := fun w hw =>
    ⟨hw.1, hw.2.trans hrc.2⟩
  rcases hq with hq | hq
  · exact euclid_nonneg_collar_bound hk hA hr hcol hN (fun w hw => hq w (hsub w hw))
      (hin q hN) hB hray hz hz'
  · have h := euclid_nonneg_collar_bound hk hA hr hcol hN.neg
      (fun w hw => neg_nonneg.2 (hq w (hsub w hw))) (hin _ hN.neg) hB
      (fun γ γ' γ'' τ hγ => by
        simp only [Pi.neg_apply]
        rw [intervalIntegral.integral_neg, abs_neg]; exact hray γ γ' γ'' τ hγ) hz hz'
    rwa [Pi.neg_apply, abs_neg] at h

/-- **A case without the stability hypothesis.** If `e^{2f} I` has the lens data of the Euclidean
metric for chords of the shell, `f` does not change sign on the shell, its `k`-jet vanishes on `S_R`
(`k ≥ 3`) and the convexity condition holds, then `f = 0` on the shell.

This shows that the hypotheses of the conditional theorem can be met. It is not a sharp result: for
`f ≥ 0` the conclusion also follows from comparing the lengths of a chord and of the geodesic that
matches it. For `f ≤ 0` that comparison would need the matching geodesic to be minimising, which
these data do not give. Rigidity of flat domains from all boundary distances is due to Gromov
(Filling Riemannian manifolds, J. Differential Geom. 18 (1983), 1–147). -/
theorem euclid_conformal_outer_shell_rigidity_of_signed_3D {g₂ : Form3D} {f : E3 → ℝ}
    {Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K : ℝ} {k : ℕ} (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hk : 3 ≤ k)
    (hext : HasConformalShellExtension euclid3D g₂ f (fun _ _ _ => 0) Dg₂ r₀ R c₀ C M K k)
    (hf : f ∈ signedFunctions r₀ R)
    (hlens : SameShellLensData euclid3D g₂ (fun _ _ _ => 0) Dg₂ r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 ∧ g₂ z = euclid3D z := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine conditional_conformal_outer_shell_rigidity_3D (α := (k : ℝ) / (k + 1))
    (𝓠 := signedFunctions r₀ R) hr₀ hrR hc₀ hC hM hK0 hconv (by omega) (by positivity)
    (by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith) hext (fun q hq => ?_) hlens
    (euclid_scalarCollarHolderStability_signed hr₀ (by omega))
  refine hf.imp (fun h z hz => ?_) fun h z hz => ?_
  · rw [hq z hz, sub_nonneg, Real.one_le_exp_iff]; linarith [h z hz]
  · rw [hq z hz, sub_nonpos, Real.exp_le_one_iff]; linarith [h z hz]

/-! ## Non-vacuity -/

/-- The hypotheses on the pair of metrics hold for the Euclidean metric and `f = 0`. -/
theorem euclid_conformal_hypotheses {r₀ R : ℝ} (k : ℕ) :
    HasConformalShellExtension euclid3D euclid3D (fun _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
      r₀ R 1 1 0 0 k := by
  have hb : CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R 1 1 0 := by
    refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => hasFDerivWithinAt_const _ _ _,
      fun x _ w => ?_, fun x _ w => ?_, fun x _ u v w => by simp⟩
    · rw [euclid3D, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
    · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  have hl : DerivLipschitz (fun _ _ _ => 0) R 0 := fun x _ y _ a b d => by simp
  have h0 : conformalChange (fun _ => 0) euclid3D = euclid3D :=
    funext fun z => conformalChange_eq_of_eq_zero rfl _
  exact ⟨euclid3D, fun _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
    fun z _ => ⟨rfl, congrFun h0 z, rfl, rfl, rfl⟩, hb, h0.symm ▸ hb, hl, hl, contDiff_const,
    contDiff_const, fun _ _ => rfl⟩

/-- The class for which the stability hypothesis is proved contains nonzero functions at every
radius: `euclid_scalarCollarHolderStability_signed` is not a statement about `q = 0`. -/
theorem exists_nonzero_signed_collarFunction {r₀ R r_c : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r_c)
    {k : ℕ} (hk : 2 ≤ k) : ∃ q ∈ signedFunctions r₀ R, (∃ Λ, IsCollarFunction q r₀ r_c k Λ) ∧
      ∃ z ∈ outerShell3D r₀ r_c, q z ≠ 0 := by
  let χ : ContDiffBump (0 : E3) := ⟨r₀, r_c, hr₀, hr⟩
  have hχ0 : ∀ z : E3, r_c ≤ ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by simpa [dist_zero_right] using hz)
  obtain ⟨Λ, -, hΛ, -⟩ := exists_deriv_bounds hk (χ.contDiff (n := k)) hχ0
  refine ⟨χ, Or.inl fun z _ => χ.nonneg, ⟨Λ, χ.contDiff, hχ0, fun z _ => hΛ z⟩,
    EuclideanSpace.single 0 r₀, ⟨?_, ?_⟩, ?_⟩
  · simp [abs_of_pos hr₀]
  · simp [abs_of_pos hr₀, hr.le]
  · rw [χ.one_of_mem_closedBall (by simp [χ, abs_of_pos hr₀])]; exact one_ne_zero

end MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
