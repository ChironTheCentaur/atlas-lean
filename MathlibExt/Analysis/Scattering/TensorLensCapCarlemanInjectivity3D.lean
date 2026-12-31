/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

/-!
# Lens-cap Carleman reduction for symmetric 2-tensors (BR-10j)

`LensCapCarlemanInjectivity3D` (#1541) reduces injectivity of the geodesic X-ray transform on
functions on a lens cap to one coercivity estimate, `LensCapCoercivity`. This file does the same for
2-tensor fields, in two pieces.

* **P1. The estimate needs a gauge.** Written for all tensor fields, as #1541 writes it for
  functions, the estimate (`TensorLensCapCoercivity`) is FALSE for every metric and every cap with
  nonempty interior. The X-ray transform of 2-tensors has the potential fields in its kernel, and
  the estimate does not exclude them.
* **P2. The reduction in a gauge.** For the estimate restricted to fields that are solenoidal in
  the cap (`GaugedTensorLensCapCoercivity`), #1541's argument goes through. A bounded solenoidal
  field with zero chord integrals vanishes above the lower face of the cap.

## Main results

* `IsTensorChordIntegral`, `tensorChordIntegral`, `tensorCapForm`: the integral of
  `F(γ)(γ', γ')` over a chord, and the weighted form of #1541, for a field of `3 × 3` arrays `F`.
* `hasDerivWithinAt_form`: `d/dt g(γ)(p, q) = Dg(γ)(p, q)(γ') + g(γ)(p', q) + g(γ)(p, q')`.
* `hasDerivWithinAt_lie`: along a geodesic (#1541's `ShellGeodesicOn`),
  `d/dt g(γ)(u(γ), γ') = (½ L_u g)(γ', γ') = g(Du γ', γ') + ½ Dg(γ', γ')(u)`. This uses only `g`,
  its derivative and the geodesic equation, with no Christoffel symbols and no inverse metric.
* `tensorChordIntegral_lie_eq_zero`: the potential field `lieField g R u = ½ L_u g` has zero
  integral over every chord, for `u` vanishing on `S_R`.
* `not_tensorLensCapCoercivity` (P1 headline): if a closed ball lies in the cap, in the shell and
  inside `S_R`, then `TensorLensCapCoercivity` fails. The twin applies it to #1541's flat test cap.
* `abs_tensorCapForm_le`: #1541's `O(1)` bound on the lower layer, for tensor fields.
* `tensorLensCapInjectivity_of_coercivity` (P2 headline): under `GaugedTensorLensCapCoercivity`,
  a bounded measurable symmetric field `F` that vanishes off the cap, is solenoidal in the cap
  (`IsCapSolenoidal`), and has zero integrals over the chords of the admissible cone has every
  component equal to `0` almost everywhere on `{D > 0}`.

## Symmetric fields

Every estimate here is asked only for symmetric fields (`IsSymmTField`). An earlier version of
this file left that condition out, which a review found: then a constant skew array on the cap
has `quad = 0`, hence zero chord integrals and zero form, and zero Frobenius product with every
`lieField`, so both estimates failed for every metric for that trivial reason. P1 refutes the
estimate on symmetric fields, since `lieField` is symmetric (`lieField_symm`).

## The gauge and the weight

The gauge is put on `F` and does not depend on `h`. In #1541's argument `F` is fixed while
`h → 0`, and the weight `e^{2D/h}` sits in the form. Stefanov–Uhlmann–Vasy's conjugated gauge
(orthogonality in `L²(e^{2D/h})`) moves with `h`. In the `O(h)` layer, its representative is
bounded only by about `e^{sup D / h}`, which breaks the `O(1)` bound of `abs_tensorCapForm_le`.
`IsCapSolenoidal` uses the Euclidean pairing of components (`dx` and the Frobenius product), as
#1580 does. It is NOT the `δ_g F = 0` gauge of Sharafutdinov or Stefanov–Uhlmann–Vasy, so an input
proved on paper in their gauge needs a bridge to this one. The proof of P2 does not use the gauge
itself: the gauge only restricts the class of fields on which the hypothesis is asked.

## What is not proved

* `GaugedTensorLensCapCoercivity` is FALSE for the Euclidean metric on every nonempty cap with
  `0 < η < r - r₀`: atlas-lean #1595 (`not_gaugedTensorLensCapCoercivity`) gives a bounded
  cap-solenoidal field, nonzero, with zero data on the cone, and P2 then refutes the hypothesis. So
  this unweighted gauge does not suffice; #1595 proposes a gauge that is local in depth instead.
  P1 shows that some gauge is necessary.
* The gauge step is not proved, even on one cap. P2 assumes that `F` is solenoidal. It does not
  split a general `F` as `F^s + ½ L_v g` with `v ∈ H¹₀` and `F^s` bounded, it does not show that
  `I(½ L_v g) = 0`, and it does not conclude that `F` is a potential on `{D > 0}`.
* The conclusion is about a gauge-solenoidal field on one cap. A global statement on the shell
  (piece P3, released) would glue per-cap potentials and needs a layer-stripping argument with
  the gauge, regularity of the curved Lax–Milgram potential, and `L²` bounds for the chord
  transform, so that `I(d^s_g v) = 0` holds for `v ∈ H¹₀`.

## Conventions

On the sign of the Christoffel symbols: #1541's geodesics solve `g(γ'', w) + K(γ', w) = 0` with
`K(v, w) = ∂_v g(v, w) − ½ ∂_w g(v, v) = g(Γ(v, v), w)`, so `γ'' = −Γ(γ', γ')`. This is the
convention of `CurvedSolenoidalGaugeCoercivity3D` (#1570). This file does not use `Γ`.
`½ L_u g` is `d^s_g` of the 1-form `g(u, ·)`. No mathematical novelty is claimed. The potential
fields in the kernel of the tensor X-ray transform are classical (Sharafutdinov, *Integral
geometry of tensor fields*, 1994). The gauged local problem is that of Stefanov–Uhlmann–Vasy,
"Inverting the local geodesic X-ray transform on tensors", J. Anal. Math. 136 (2018).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)

noncomputable section

namespace MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D

/-- 2-tensor fields, as fields of `3 × 3` arrays in the coordinates of `E3`. -/
abbrev TField : Type := E3 → Fin 3 → Fin 3 → ℝ

/-- `A(a, a) = ∑ᵢⱼ Aᵢⱼ aᵢ aⱼ`. -/
def quad (A : Fin 3 → Fin 3 → ℝ) (a : E3) : ℝ := ∑ i, ∑ j, A i j * a i * a j

/-- `F` is a field of symmetric arrays. The estimates below are asked only for such fields: a
constant skew array has `quad = 0`, so all its chord integrals vanish, and its Frobenius product
with every symmetric field is `0`, so without this condition they fail for a trivial reason. -/
def IsSymmTField (F : TField) : Prop := ∀ z i j, F z i j = F z j i

/-- The `i`-th coordinate vector of `E3`. -/
abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-! ## Tensor chord integrals and the tensor form -/

/-- `I` is the integral of `F(γ)(γ', γ')` over a chord of the shell through `z` with velocity `v`
at time `0`, with both endpoints on `S_R`. -/
def IsTensorChordIntegral (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (F : TField)
    (z v : E3) (I : ℝ) : Prop :=
  ∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧ ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b ∧
    γ 0 = z ∧ γ' 0 = v ∧ ‖γ a‖ = R ∧ ‖γ b‖ = R ∧ I = ∫ t in a..b, quad (F (γ t)) (γ' t)

open Classical in
/-- The tensor chord integral, `0` if there is no chord. -/
def tensorChordIntegral (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (F : TField)
    (z v : E3) : ℝ :=
  if h : ∃ I, IsTensorChordIntegral g Dg r₀ R F z v I then h.choose else 0

/-- #1541's `capForm` for a tensor field: the normal operator `∫ W · I F(z, ℓ) ℓ ⊗ ℓ dw`
paired with `F z`, with the weight `e^{2D/h}`. -/
def tensorCapForm (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (x₀ : E3)
    (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (F : TField) : ℝ :=
  ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) *
    ∫ w : Dir, W h z w * quad (F z) (launch g z w) *
      tensorChordIntegral g Dg r₀ R F z (launch g z w) ∂(volume : Measure E3).toSphere

/-- **The tensor version of #1541's `LensCapCoercivity`**, for all bounded measurable symmetric
tensor fields in the cap, tested against matrix fields `φ` of smooth compactly supported
functions. -/
def TensorLensCapCoercivity (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (x₀ : E3) (d r η : ℝ) : Prop :=
  ∃ (S B h₀ c : ℝ) (k : ℕ) (W : ℝ → E3 → Dir → ℝ), 0 < h₀ ∧ 0 < c ∧
    (∀ h z w, |W h z w| ≤ B) ∧
    (∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h) ∧
    ∀ h ∈ Ioo 0 h₀, ∀ F : TField, Measurable F → IsSymmTField F → (∃ m, ∀ z i j, |F z i j| ≤ m) →
      (∀ z ∉ lensCap x₀ d r η, F z = 0) → ∀ φ : Fin 3 → Fin 3 → E3 → ℝ,
        (∀ i j, ContDiff ℝ ∞ (φ i j)) → (∀ i j, HasCompactSupport (φ i j)) →
        c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * ∑ i, ∑ j, F z i j * φ i j z) ^ 2 ≤
          (∑ i, ∑ j, ((∫ z, φ i j z ^ 2) + ∫ z, ‖fderiv ℝ (φ i j) z‖ ^ 2)) *
            tensorCapForm g Dg r₀ R x₀ d r η W h F

/-! ## Coordinates -/

theorem sum_coord (a : E3) : ∑ i, a i • ee i = a := by
  ext k; simp [Pi.single_apply]

/-- A map additive and homogeneous in each of two arguments is its coordinate sum. -/
theorem bilin_expand {X : Type*} [AddCommGroup X] [Module ℝ X] (B : E3 → E3 → X)
    (hal : ∀ a a' b, B (a + a') b = B a b + B a' b) (hsl : ∀ (s : ℝ) a b, B (s • a) b = s • B a b)
    (har : ∀ a b b', B a (b + b') = B a b + B a b') (hsr : ∀ (s : ℝ) a b, B a (s • b) = s • B a b)
    (a b : E3) : B a b = ∑ i, ∑ j, (a i * b j) • B (ee i) (ee j) := by
  let L : E3 →ₗ[ℝ] E3 →ₗ[ℝ] X := LinearMap.mk₂ ℝ B hal hsl har hsr
  have hL : ∀ x y, L x y = B x y := fun _ _ => rfl
  conv_lhs => rw [← hL, ← sum_coord a, ← sum_coord b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, hL]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-! ## The derivative of the metric is bilinear and symmetric on the ball -/

section Dg

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}

theorem uniqueDiff_ball (hR : 0 < R) {x : E3} (hx : x ∈ closedBall (0 : E3) R) :
    UniqueDiffWithinAt ℝ (closedBall (0 : E3) R) x :=
  uniqueDiffOn_convex (convex_closedBall 0 R)
    (by rw [interior_closedBall _ hR.ne']; exact ⟨0, mem_ball_self hR⟩) x hx

theorem dg_add_left (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) (a a' b : E3) :
    Dg x (a + a') b = Dg x a b + Dg x a' b := by
  have h1 := (hg.deriv x hx a b).add (hg.deriv x hx a' b)
  have h2 := hg.deriv x hx (a + a') b
  simp only [map_add, add_apply] at h2
  exact (uniqueDiff_ball hR hx).eq h2 h1

theorem dg_smul_left (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) (s : ℝ) (a b : E3) : Dg x (s • a) b = s • Dg x a b := by
  have h1 := (hg.deriv x hx a b).const_smul s
  have h2 := hg.deriv x hx (s • a) b
  simp only [map_smul, smul_apply, smul_eq_mul] at h2
  exact (uniqueDiff_ball hR hx).eq h2 h1

theorem dg_symm (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) (a b : E3) : Dg x a b = Dg x b a := by
  have h1 := hg.deriv x hx b a
  have h2 : HasFDerivWithinAt (fun y => g y a b) (Dg x b a) (closedBall 0 R) x :=
    h1.congr (fun y hy => hg.symm y hy a b) (hg.symm x hx a b)
  exact (uniqueDiff_ball hR hx).eq (hg.deriv x hx a b) h2

theorem dg_add_right (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) (a b b' : E3) :
    Dg x a (b + b') = Dg x a b + Dg x a b' := by
  rw [dg_symm hR hg hx, dg_add_left hR hg hx, dg_symm hR hg hx b, dg_symm hR hg hx b']

theorem dg_smul_right (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) (s : ℝ) (a b : E3) : Dg x a (s • b) = s • Dg x a b := by
  rw [dg_symm hR hg hx, dg_smul_left hR hg hx, dg_symm hR hg hx b]

theorem dg_expand (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) (a b c : E3) :
    Dg x a b c = ∑ i, ∑ j, a i * b j * Dg x (ee i) (ee j) c := by
  rw [bilin_expand (Dg x) (dg_add_left hR hg hx) (dg_smul_left hR hg hx)
    (dg_add_right hR hg hx) (dg_smul_right hR hg hx) a b]
  simp [sum_apply]

theorem g_expand (G : E3 →L[ℝ] E3 →L[ℝ] ℝ) (a b : E3) :
    G a b = ∑ i, ∑ j, a i * b j * G (ee i) (ee j) := by
  rw [bilin_expand (fun a b => G a b) (by simp) (by simp) (by simp) (by simp) a b]
  simp

end Dg

/-! ## Derivatives along curves -/

section Chord

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
  {γ γ' γ'' : ℝ → E3} {a b : ℝ}

theorem hasDerivWithinAt_coord {s : Set ℝ} {t : ℝ} {p : ℝ → E3} {p' : E3}
    (hp : HasDerivWithinAt p p' s t) (i : Fin 3) :
    HasDerivWithinAt (fun τ => p τ i) (p' i) s t := by
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hp

/-- **Product rule for the metric.**
`d/dt g(y)(p, q) = Dg(y)(p, q)(y') + g(y)(p', q) + g(y)(p, q')`. -/
theorem hasDerivWithinAt_form (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    {s : Set ℝ} {t : ℝ} {y p q : ℝ → E3} {y' p' q' : E3}
    (hy : HasDerivWithinAt y y' s t) (hmaps : MapsTo y s (closedBall 0 R)) (ht : t ∈ s)
    (hp : HasDerivWithinAt p p' s t) (hq : HasDerivWithinAt q q' s t) :
    HasDerivWithinAt (fun τ => g (y τ) (p τ) (q τ))
      (Dg (y t) (p t) (q t) y' + g (y t) p' (q t) + g (y t) (p t) q') s t := by
  have hyt := hmaps ht
  have hG : ∀ i j, HasDerivWithinAt (fun τ => g (y τ) (ee i) (ee j))
      (Dg (y t) (ee i) (ee j) y') s t := fun i j =>
    (hg.deriv _ hyt (ee i) (ee j)).comp_hasDerivWithinAt t hy hmaps
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
      ((hasDerivWithinAt_coord hp i).mul (hasDerivWithinAt_coord hq j)).mul (hG i j)
  convert hsum using 1
  · funext τ
    rw [g_expand]
    simp [Finset.sum_apply]
  rw [dg_expand hR hg hyt, g_expand (g (y t)) p', g_expand (g (y t)) (p t) q']
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.mul_apply]
  ring

/-- **The Lie derivative along a geodesic.** On a chord (`ShellGeodesicOn`),
`d/dt g(γ)(u(γ), γ') = g(γ)(Du γ', γ') + ½ Dg(γ)(γ', γ')(u(γ))`, which is `(½ L_u g)(γ', γ')`. -/
theorem hasDerivWithinAt_lie (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {u : E3 → E3} (hu : ContDiff ℝ 1 u) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun τ => g (γ τ) (u (γ τ)) (γ' τ))
      (g (γ t) (fderiv ℝ u (γ t) (γ' t)) (γ' t) +
        (1 / 2) * Dg (γ t) (γ' t) (γ' t) (u (γ t))) (Icc a b) t := by
  have hmaps : MapsTo γ (Icc a b) (closedBall 0 R) := fun τ hτ => by
    simpa using (h.in_shell τ hτ).2
  have hp : HasDerivWithinAt (fun τ => u (γ τ)) (fderiv ℝ u (γ t) (γ' t)) (Icc a b) t :=
    ((hu.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivWithinAt t
      (h.hasDeriv_γ t ht)
  have hd := hasDerivWithinAt_form hR hg (h.hasDeriv_γ t ht) hmaps ht hp (h.hasDeriv_γ' t ht)
  convert hd using 1
  have hx := hmaps ht
  have hode := h.ode t ht (u (γ t))
  have hs := hg.symm (γ t) hx (u (γ t)) (γ'' t)
  have hd' := congrArg (fun L : E3 →L[ℝ] ℝ => L (γ' t)) (dg_symm hR hg hx (u (γ t)) (γ' t))
  simp only [koszulForm] at hode
  linarith

end Chord

/-! ## The potential field `½ L_u g` -/

open Classical in
/-- `½ L_u g` as a tensor field: `½ (g(Du eᵢ, eⱼ) + g(Du eⱼ, eᵢ)) + ½ ∂_u g(eᵢ, eⱼ)`. The first
part is cut to the closed ball, where `g` is controlled; the derivative of `g` is written with
`fderiv` so that the field is measurable. -/
def lieField (g : Form3D) (R : ℝ) (u : E3 → E3) : TField := fun x i j =>
  (closedBall (0 : E3) R).piecewise
      (fun x => (1 / 2 : ℝ) * (g x (fderiv ℝ u x (ee i)) (ee j) + g x (fderiv ℝ u x (ee j)) (ee i)))
      0 x +
    (1 / 2 : ℝ) * fderiv ℝ (fun y => g y (ee i) (ee j)) x (u x)

section Lie

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
  {γ γ' γ'' : ℝ → E3} {a b : ℝ} {u : E3 → E3}

theorem fderiv_g_eq (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) (hint : u x ≠ 0 → x ∈ ball (0 : E3) R) (i j : Fin 3) :
    fderiv ℝ (fun y => g y (ee i) (ee j)) x (u x) = Dg x (ee i) (ee j) (u x) := by
  by_cases h0 : u x = 0
  · simp [h0]
  have hn : closedBall (0 : E3) R ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds (hint h0)) ball_subset_closedBall
  rw [((hg.deriv x hx (ee i) (ee j)).hasFDerivAt hn).fderiv]

theorem quad_lieField (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) (hint : u x ≠ 0 → x ∈ ball (0 : E3) R) (w : E3) :
    quad (lieField g R u x) w =
      g x (fderiv ℝ u x w) w + (1 / 2) * Dg x w w (u x) := by
  simp only [quad, lieField, Set.piecewise, ite_eq_left hx, fderiv_g_eq hg hx hint]
  have h1 := g_expand ((g x).comp (fderiv ℝ u x)) w w
  simp only [ContinuousLinearMap.comp_apply] at h1
  have h2 : ∑ i, ∑ j, g x (fderiv ℝ u x (ee j)) (ee i) * w i * w j =
      ∑ i, ∑ j, w i * w j * g x (fderiv ℝ u x (ee i)) (ee j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, dg_expand hR hg hx]
  have h3 : ∑ i, ∑ j, ((1 / 2 : ℝ) * (g x (fderiv ℝ u x (ee i)) (ee j) +
      g x (fderiv ℝ u x (ee j)) (ee i)) + (1 / 2) * Dg x (ee i) (ee j) (u x)) * w i * w j =
      (1 / 2) * ∑ i, ∑ j, w i * w j * g x (fderiv ℝ u x (ee i)) (ee j) +
      (1 / 2) * ∑ i, ∑ j, g x (fderiv ℝ u x (ee j)) (ee i) * w i * w j +
      (1 / 2) * ∑ i, ∑ j, w i * w j * Dg x (ee i) (ee j) (u x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h3, h2]
  ring

/-- **Ray integrals of `½ L_u g`.** Over a chord, the integral of `(½ L_u g)(γ', γ')` is the
difference of `g(u, γ')` at the endpoints. -/
theorem integral_lieField (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (hab : a ≤ b) (hu : ContDiff ℝ 1 u)
    (hint : ∀ x, u x ≠ 0 → x ∈ ball (0 : E3) R) (hmeas : Measurable (lieField g R u))
    {m : ℝ} (hbd : ∀ z i j, |lieField g R u z i j| ≤ m) :
    ∫ t in a..b, quad (lieField g R u (γ t)) (γ' t) =
      g (γ b) (u (γ b)) (γ' b) - g (γ a) (u (γ a)) (γ' a) := by
  have hmaps : ∀ τ ∈ Icc a b, γ τ ∈ closedBall (0 : E3) R := fun τ hτ => by
    simpa using (h.in_shell τ hτ).2
  have hD := fun t (ht : t ∈ Icc a b) => hasDerivWithinAt_lie hR hg h hu ht
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun t ht => (hD t ht).continuousWithinAt) (fun t ht => ?_) ?_
  · have hd := ((hD t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    rw [← quad_lieField hR hg (hmaps t (Ioo_subset_Icc_self ht)) (hint _)] at hd
    exact hd.hasDerivWithinAt
  · have hγ : ContinuousOn γ (Icc a b) := fun t ht => (h.hasDeriv_γ t ht).continuousWithinAt
    have hγ' : ContinuousOn γ' (Icc a b) := fun t ht => (h.hasDeriv_γ' t ht).continuousWithinAt
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'
    have hQ : Continuous fun p : (Fin 3 → Fin 3 → ℝ) × E3 => quad p.1 p.2 := by
      unfold quad
      fun_prop
    have hm : AEStronglyMeasurable (fun t => quad (lieField g R u (γ t)) (γ' t))
        (volume.restrict (Icc a b)) :=
      (hQ.measurable.comp_aemeasurable
        ((hmeas.comp_aemeasurable (hγ.aemeasurable measurableSet_Icc)).prodMk
          (hγ'.aemeasurable measurableSet_Icc))).aestronglyMeasurable
    have hb : ∀ᵐ t ∂(volume.restrict (Icc a b)),
        ‖quad (lieField g R u (γ t)) (γ' t)‖ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, m * K * K := by
      refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hi : |γ' t i| ≤ K := by
        have := PiLp.norm_apply_le (γ' t) i
        rw [Real.norm_eq_abs] at this
        exact this.trans (hK t ht)
      have hj : |γ' t j| ≤ K := by
        have := PiLp.norm_apply_le (γ' t) j
        rw [Real.norm_eq_abs] at this
        exact this.trans (hK t ht)
      have h0 : 0 ≤ m := (abs_nonneg _).trans (hbd 0 0 0)
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK t ht)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hbd _ _ _) hi (abs_nonneg _) h0) hj (abs_nonneg _)
        (mul_nonneg h0 hK0)
    have hi : IntegrableOn (fun t => quad (lieField g R u (γ t)) (γ' t)) (Icc a b) :=
      Integrable.of_bound hm _ hb
    exact (uIcc_of_le hab ▸ hi).intervalIntegrable

/-- **The potential field has zero chord integrals**, for `u` vanishing on `S_R`. -/
theorem tensorChordIntegral_lie_eq_zero (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hu : ContDiff ℝ 1 u) (hint : ∀ x, u x ≠ 0 → x ∈ ball (0 : E3) R)
    (hmeas : Measurable (lieField g R u)) {m : ℝ} (hbd : ∀ z i j, |lieField g R u z i j| ≤ m)
    (z v : E3) : tensorChordIntegral g Dg r₀ R (lieField g R u) z v = 0 := by
  have hS : ∀ x : E3, ‖x‖ = R → u x = 0 := fun x hx => by
    by_contra h0
    have := hint x h0
    rw [mem_ball_zero_iff] at this
    linarith
  rw [tensorChordIntegral]
  split_ifs with hex
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, -, -, hγa, hγb, hI⟩ := hex.choose_spec
    rw [hI, integral_lieField hR hg hγ (by linarith) hu hint hmeas hbd, hS _ hγa, hS _ hγb]
    simp
  · rfl

theorem tensorCapForm_lie_eq_zero (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hu : ContDiff ℝ 1 u) (hint : ∀ x, u x ≠ 0 → x ∈ ball (0 : E3) R)
    (hmeas : Measurable (lieField g R u)) {m : ℝ} (hbd : ∀ z i j, |lieField g R u z i j| ≤ m)
    (x₀ : E3) (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ) :
    tensorCapForm g Dg r₀ R x₀ d r η W h (lieField g R u) = 0 := by
  simp [tensorCapForm, tensorChordIntegral_lie_eq_zero hR hg hu hint hmeas hbd]

end Lie

/-! ## The ungauged hypothesis fails -/

section Refute

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ} {u : E3 → E3}

theorem norm_ee (i : Fin 3) : ‖ee i‖ = 1 := by simp

open Classical in
theorem measurable_lieField (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hu : ContDiff ℝ 1 u) :
    Measurable (lieField g R u) := by
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine Measurable.add ?_ ?_
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_closedBall
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact (hg.cont.clm_apply (hDu.continuousOn.clm_apply continuousOn_const)).clm_apply
        continuousOn_const
    · exact (hg.cont.clm_apply (hDu.continuousOn.clm_apply continuousOn_const)).clm_apply
        continuousOn_const
  · have hev : Continuous fun p : (E3 →L[ℝ] ℝ) × E3 => p.1 p.2 :=
      continuous_fst.clm_apply continuous_snd
    exact measurable_const.mul
      (hev.measurable.comp ((measurable_fderiv ℝ _).prodMk hu.continuous.measurable))

theorem lieField_eq_zero_of_notMem {x : E3} (hx : x ∉ tsupport u) : lieField g R u x = 0 := by
  have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hD0 : fderiv ℝ u x = 0 := by
    by_contra h0
    exact hx (support_fderiv_subset ℝ (Function.mem_support.2 h0))
  funext i j
  simp [lieField, Set.piecewise, hu0, hD0]

/-- `½ L_u g` is symmetric, for `u` vanishing outside the open ball. -/
theorem lieField_symm (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hint : ∀ x, u x ≠ 0 → x ∈ ball (0 : E3) R) : IsSymmTField (lieField g R u) := by
  intro x i j
  by_cases hx : x ∈ closedBall (0 : E3) R
  · simp only [lieField, Set.piecewise, hx, ite_true, fderiv_g_eq hg hx (hint x),
      dg_symm hR hg hx (ee i) (ee j)]
    ring
  · have hu0 : u x = 0 := by
      by_contra h0
      exact hx (ball_subset_closedBall (hint x h0))
    simp [lieField, Set.piecewise, hx, hu0]

/-- On the shell, `|g(a, b)| ≤ (C / 2)(‖a‖² + ‖b‖²)`, by polarization. -/
theorem abs_g_le (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hc₀ : 0 ≤ c₀) (hC : 0 ≤ C) {x : E3}
    (hx : x ∈ outerShell3D r₀ R) (a b : E3) : |g x a b| ≤ C / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hxb : x ∈ closedBall (0 : E3) R := by simpa using hx.2
  have hp := hg.upper x hx (a + b)
  have hm := hg.upper x hx (a - b)
  have lp := hg.lower x hx (a + b)
  have lm := hg.lower x hx (a - b)
  have hs := hg.symm x hxb a b
  simp only [map_add, map_sub, add_apply, sub_apply] at hp hm lp lm
  have hpar := parallelogram_law_with_norm ℝ a b
  have h1 : 0 ≤ c₀ * ‖a + b‖ ^ 2 := by positivity
  have h2 : 0 ≤ c₀ * ‖a - b‖ ^ 2 := by positivity
  have h3 : 0 ≤ C * ‖a + b‖ ^ 2 := by positivity
  have h4 : 0 ≤ C * ‖a - b‖ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_lieField_le (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hsh : tsupport u ⊆ outerShell3D r₀ R ∩ ball 0 R) {D U : ℝ} (hD : ∀ x, ‖fderiv ℝ u x‖ ≤ D)
    (hU : ∀ x, ‖u x‖ ≤ U) (hc₀ : 0 ≤ c₀) (hC : 0 ≤ C) (hM : 0 ≤ M) (x : E3) (i j : Fin 3) :
    |lieField g R u x i j| ≤ C / 2 * (D ^ 2 + 1) + 1 / 2 * M * U := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  by_cases hx : x ∈ tsupport u
  · have hxs := hsh hx
    have hxb : x ∈ closedBall (0 : E3) R := ball_subset_closedBall hxs.2
    have hint : u x ≠ 0 → x ∈ ball (0 : E3) R := fun _ => hxs.2
    simp only [lieField, Set.piecewise, ite_eq_left hxb, fderiv_g_eq hg hxb hint]
    have hDe : ∀ k, ‖fderiv ℝ u x (ee k)‖ ≤ D := fun k =>
      ((fderiv ℝ u x).le_opNorm (ee k)).trans (by rw [norm_ee, mul_one]; exact hD x)
    have h1 : |g x (fderiv ℝ u x (ee i)) (ee j)| ≤ C / 2 * (D ^ 2 + 1) :=
      (abs_g_le hg hc₀ hC hxs.1 _ _).trans (by rw [norm_ee, one_pow]; gcongr; exact hDe i)
    have h2 : |g x (fderiv ℝ u x (ee j)) (ee i)| ≤ C / 2 * (D ^ 2 + 1) :=
      (abs_g_le hg hc₀ hC hxs.1 _ _).trans (by rw [norm_ee, one_pow]; gcongr; exact hDe j)
    have h3 : |Dg x (ee i) (ee j) (u x)| ≤ M * U := by
      have := hg.deriv_bd x hxs.1 (ee i) (ee j) (u x)
      rw [norm_ee, norm_ee, mul_one, mul_one] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hU x) hM)
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rw [lieField_eq_zero_of_notMem hx]
    simp only [Pi.zero_apply, abs_zero]
    positivity

/-- **The ungauged tensor hypothesis fails.** If a closed ball `B(x₁, ρ)` lies in the cap, in the
shell and inside `S_R`, then `TensorLensCapCoercivity` is false. The witness is the potential field
`½ L_u g` with `u = θ (x − x₁)`, `θ` a bump at `x₁`: its chord integrals vanish, so the form is `0`,
while its diagonal is at least `c₀ − ½ M |x − x₁| > 0` near `x₁`. -/
theorem not_tensorLensCapCoercivity (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) {x₀ x₁ : E3} {d r η ρ : ℝ} (hρ : 0 < ρ)
    (hcap : closedBall x₁ ρ ⊆ lensCap x₀ d r η) (hshell : closedBall x₁ ρ ⊆ outerShell3D r₀ R)
    (hin : ‖x₁‖ + ρ < R) : ¬ TensorLensCapCoercivity g Dg r₀ R x₀ d r η := by
  rintro ⟨S, B, h₀, c, k, W, hh₀, hc, -, -, hcoer⟩
  -- the vector field `u` and the potential field `F = ½ L_u g`
  let θ : ContDiffBump x₁ := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  set u : E3 → E3 := fun x => θ x • (x - x₁) with hu_def
  have hu : ContDiff ℝ ∞ u := θ.contDiff.smul (contDiff_id.sub contDiff_const)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
  have hts : tsupport u ⊆ closedBall x₁ (ρ / 2) := by
    refine (tsupport_smul_subset_left _ _).trans ?_
    rw [θ.tsupport_eq]
  have hsub : closedBall x₁ (ρ / 2) ⊆ closedBall x₁ ρ := closedBall_subset_closedBall (by linarith)
  have hball : closedBall x₁ ρ ⊆ ball (0 : E3) R := fun x hx => by
    rw [mem_ball_zero_iff]
    have := norm_le_of_mem_closedBall hx
    linarith
  have hsh : tsupport u ⊆ outerShell3D r₀ R ∩ ball 0 R := fun x hx =>
    ⟨hshell (hsub (hts hx)), hball (hsub (hts hx))⟩
  have hint : ∀ x, u x ≠ 0 → x ∈ ball (0 : E3) R := fun x hx =>
    (hsh (subset_tsupport _ (Function.mem_support.2 hx))).2
  set F := lieField g R u with hF_def
  have hmeas : Measurable F := measurable_lieField hg hu1
  have hcs : HasCompactSupport u := θ.hasCompactSupport.smul_right
  obtain ⟨D, hD⟩ := (hu1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  obtain ⟨U, hU⟩ := hu.continuous.bounded_above_of_compact_support hcs
  have hbd : ∀ z i j, |F z i j| ≤ C / 2 * (D ^ 2 + 1) + 1 / 2 * M * U :=
    abs_lieField_le hg hsh hD hU hc₀.le hC.le hM
  have hzero : ∀ z ∉ lensCap x₀ d r η, F z = 0 := fun z hz =>
    lieField_eq_zero_of_notMem fun h => hz (hcap (hsub (hts h)))
  -- the test field `φ = ψ · Id`
  set r₂ := min (ρ / 8) (c₀ / (M + 1)) with hr₂
  have hr₂0 : 0 < r₂ := lt_min (by positivity) (by positivity)
  let ψ : ContDiffBump x₁ := ⟨r₂ / 2, r₂, by positivity, by linarith⟩
  set φ : Fin 3 → Fin 3 → E3 → ℝ := fun i j => if i = j then ψ else 0 with hφ
  have hφs : ∀ i j, ContDiff ℝ ∞ (φ i j) := fun i j => by
    by_cases hij : i = j
    · simp only [hφ, hij, ite_true]; exact ψ.contDiff
    · simp only [hφ, hij, ite_false]; exact contDiff_zero_fun
  have hφc : ∀ i j, HasCompactSupport (φ i j) := fun i j => by
    by_cases hij : i = j <;> simp [hφ, hij, ψ.hasCompactSupport, HasCompactSupport.zero]
  -- the diagonal of `F` is positive on the support of `ψ`
  have hdiag : ∀ z ∈ ball x₁ r₂, ∀ i, 0 < F z i i := by
    intro z hz i
    have hz4 : z ∈ ball x₁ (ρ / 4) := ball_subset_ball (by
      have := min_le_left (ρ / 8) (c₀ / (M + 1)); linarith) hz
    have hev : u =ᶠ[𝓝 z] fun x => x - x₁ := by
      filter_upwards [isOpen_ball.mem_nhds hz4] with x hx
      simp [hu_def, θ.one_of_mem_closedBall (ball_subset_closedBall hx)]
    have hDu : fderiv ℝ u z = ContinuousLinearMap.id ℝ E3 := by
      rw [hev.fderiv_eq, fderiv_sub_const, fderiv_fun_id]
    have huz : u z = z - x₁ := hev.eq_of_nhds
    have hzR : z ∈ closedBall (0 : E3) R :=
      ball_subset_closedBall (hball (ball_subset_closedBall (ball_subset_ball (by
        have := min_le_left (ρ / 8) (c₀ / (M + 1)); linarith) hz)))
    have hzS : z ∈ outerShell3D r₀ R := hshell (ball_subset_closedBall (ball_subset_ball (by
        have := min_le_left (ρ / 8) (c₀ / (M + 1)); linarith) hz))
    have hq := quad_lieField hR hg hzR (hint z) (ee i)
    have hFii : F z i i = quad (F z) (ee i) := by
      simp [quad]
    rw [hFii, hF_def, hq, hDu, huz, ContinuousLinearMap.id_apply]
    have h1 := hg.lower z hzS (ee i)
    rw [norm_ee, one_pow, mul_one] at h1
    have h2 := hg.deriv_bd z hzS (ee i) (ee i) (z - x₁)
    rw [norm_ee, mul_one, mul_one, ← dist_eq_norm] at h2
    have h3 : dist z x₁ < c₀ / (M + 1) := lt_of_lt_of_le hz (min_le_right _ _)
    have h4 : M * dist z x₁ ≤ c₀ := by
      rw [lt_div_iff₀ (by linarith)] at h3
      nlinarith [dist_nonneg (x := z) (y := x₁)]
    have h5 := (abs_le.1 h2).1
    nlinarith
  -- the pairing is positive
  set f : E3 → ℝ := fun z => Real.exp (capDepth x₀ d r η z / (h₀ / 2)) *
    ∑ i, ∑ j, F z i j * φ i j z with hf
  have hfsum : ∀ z, ∑ i, ∑ j, F z i j * φ i j z = (∑ i, F z i i) * ψ z := by
    intro z
    simp only [hφ, ite_apply, Pi.zero_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_mul]
  have hf0 : 0 ≤ f := by
    intro z
    simp only [hf, hfsum]
    refine mul_nonneg (Real.exp_pos _).le ?_
    by_cases hz : z ∈ ball x₁ r₂
    · exact mul_nonneg (Finset.sum_nonneg fun i _ => (hdiag z hz i).le) ψ.nonneg
    · have : ψ z = 0 := by
        rw [← Function.notMem_support, ψ.support_eq]; exact hz
      simp [this]
  have hfsupp : ball x₁ r₂ ⊆ Function.support f := by
    intro z hz
    simp only [Function.mem_support, hf, hfsum]
    exact (mul_pos (Real.exp_pos _) (mul_pos (Finset.sum_pos (fun i _ => hdiag z hz i)
      Finset.univ_nonempty) (ψ.pos_of_mem_ball hz))).ne'
  have hfsub : Function.support f ⊆ closedBall x₁ r₂ := by
    intro z hz
    by_contra hz'
    have : ψ z = 0 := by
      rw [← Function.notMem_support, ψ.support_eq]
      exact fun h => hz' (ball_subset_closedBall h)
    exact hz (by simp [hf, hfsum, this])
  have hfm : Measurable f := by
    refine ((Real.continuous_exp.comp ?_).measurable).mul ?_
    · exact (by unfold capDepth; fun_prop : Continuous fun z => capDepth x₀ d r η z / (h₀ / 2))
    · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
      exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hmeas)).mul
        ((hφs i j).continuous.measurable)
  obtain ⟨E, hE⟩ := (isCompact_closedBall x₁ r₂).exists_bound_of_continuousOn
    ((Real.continuous_exp.comp (by unfold capDepth; fun_prop :
      Continuous fun z => capDepth x₀ d r η z / (h₀ / 2))).continuousOn)
  have hfi : Integrable f := by
    rw [← integrableOn_iff_integrable_of_support_subset hfsub]
    refine Measure.integrableOn_of_bounded (M := E * ∑ _i : Fin 3, ∑ _j : Fin 3,
      (C / 2 * (D ^ 2 + 1) + 1 / 2 * M * U)) measure_closedBall_lt_top.ne
      hfm.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_closedBall).mono fun z hz => ?_
    simp only [hf, norm_mul]
    refine mul_le_mul (hE z hz) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hE z hz))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hφ1 : |φ i j z| ≤ 1 := by
      by_cases hij : i = j
      · simp only [hφ, hij, ite_true]
        rw [abs_of_nonneg ψ.nonneg]; exact ψ.le_one
      · simp [hφ, hij]
    calc |F z i j| * |φ i j z| ≤ (C / 2 * (D ^ 2 + 1) + 1 / 2 * M * U) * 1 :=
          mul_le_mul (hbd z i j) hφ1 (abs_nonneg _) ((abs_nonneg _).trans (hbd z i j))
      _ = _ := mul_one _
  have hpos : 0 < ∫ z, f z := by
    rw [integral_pos_iff_support_of_nonneg hf0 hfi]
    exact (measure_ball_pos volume x₁ hr₂0).trans_le (measure_mono hfsupp)
  -- the coercivity estimate says the pairing is `0`
  have hh : h₀ / 2 ∈ Ioo 0 h₀ := ⟨by positivity, by linarith⟩
  have key := hcoer (h₀ / 2) hh F hmeas (lieField_symm hR hg hint) ⟨_, hbd⟩ hzero φ hφs hφc
  rw [hF_def, tensorCapForm_lie_eq_zero hR hg hu1 hint (hF_def ▸ hmeas) hbd, mul_zero] at key
  have : 0 < c * (h₀ / 2) ^ k * (∫ z, f z) ^ 2 := by positivity
  exact absurd key (not_le.2 this)

end Refute

/-! ## The gauged hypothesis and the Carleman reduction (piece P2) -/

/-- `F` is solenoidal in the cap, for the Euclidean pairing of components: it is orthogonal to
every potential field `½ L_u g` with `u` smooth and compactly supported in the interior of the
cap. The gauge does not depend on `h`. -/
def IsCapSolenoidal (g : Form3D) (R : ℝ) (x₀ : E3) (d r η : ℝ) (F : TField) : Prop :=
  ∀ u : E3 → E3, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ interior (lensCap x₀ d r η) →
    ∫ z, ∑ i, ∑ j, F z i j * lieField g R u z i j = 0

/-- **`TensorLensCapCoercivity` restricted to the gauge** (THE HYPOTHESIS of the reduction): the
estimate is asked only for fields `F` that are solenoidal in the cap. It is false for the Euclidean
metric on every nonempty cap with `0 < η < r - r₀` (atlas-lean #1595). -/
def GaugedTensorLensCapCoercivity (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (x₀ : E3) (d r η : ℝ) : Prop :=
  ∃ (S B h₀ c : ℝ) (k : ℕ) (W : ℝ → E3 → Dir → ℝ), 0 < h₀ ∧ 0 < c ∧
    (∀ h z w, |W h z w| ≤ B) ∧
    (∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h) ∧
    ∀ h ∈ Ioo 0 h₀, ∀ F : TField, Measurable F → IsSymmTField F → (∃ m, ∀ z i j, |F z i j| ≤ m) →
      (∀ z ∉ lensCap x₀ d r η, F z = 0) → IsCapSolenoidal g R x₀ d r η F →
      ∀ φ : Fin 3 → Fin 3 → E3 → ℝ,
        (∀ i j, ContDiff ℝ ∞ (φ i j)) → (∀ i j, HasCompactSupport (φ i j)) →
        c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * ∑ i, ∑ j, F z i j * φ i j z) ^ 2 ≤
          (∑ i, ∑ j, ((∫ z, φ i j z ^ 2) + ∫ z, ‖fderiv ℝ (φ i j) z‖ ^ 2)) *
            tensorCapForm g Dg r₀ R x₀ d r η W h F

/-- Without the gauge the hypothesis is stronger, so it fails too where the gauged one is not
known to. -/
theorem gauged_of_tensorLensCapCoercivity {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R : ℝ} {x₀ : E3} {d r η : ℝ} (h : TensorLensCapCoercivity g Dg r₀ R x₀ d r η) :
    GaugedTensorLensCapCoercivity g Dg r₀ R x₀ d r η := by
  obtain ⟨S, B, h₀, c, k, W, h1, h2, h3, h4, h5⟩ := h
  exact ⟨S, B, h₀, c, k, W, h1, h2, h3, h4,
    fun h hh F hm hs hb hz _ φ hφ hφc => h5 h hh F hm hs hb hz φ hφ hφc⟩

section Layer

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ z v : E3}
  {r₀ R r c₀ C M d η : ℝ} {F : TField}

theorem abs_quad_le {A : Fin 3 → Fin 3 → ℝ} {m : ℝ} (hA : ∀ i j, |A i j| ≤ m) (a : E3) :
    |quad A a| ≤ 9 * m * ‖a‖ ^ 2 := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hA 0 0)
  have hc : ∀ i, |a i| ≤ ‖a‖ := fun i => by
    have := PiLp.norm_apply_le a i; rwa [Real.norm_eq_abs] at this
  rw [quad]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_ : ∑ j, |A i j * a i * a j| ≤ ∑ _j : Fin 3, m * ‖a‖ ^ 2)).trans
    (le_of_eq (by simp; ring))
  rw [abs_mul, abs_mul, sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul (hA i j) (hc i) (abs_nonneg _) hm) (hc j) (abs_nonneg _)
    (mul_nonneg hm (norm_nonneg _))

/-- Unit-speed vectors are short: `c₀ ‖w‖² ≤ g(w, w) = 1`. -/
theorem norm_sq_le_of_unit (hc₀ : 0 < c₀) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x w : E3}
    (hx : x ∈ outerShell3D r₀ R) (hw : g x w w = 1) : ‖w‖ ^ 2 ≤ 1 / c₀ := by
  rw [le_div_iff₀ hc₀]
  have := hg.lower x hx w
  linarith

theorem abs_tensorChordIntegral_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {m : ℝ} (hF : ∀ z i j, |F z i j| ≤ m) :
    |tensorChordIntegral g Dg r₀ R F z v| ≤
      9 * m / c₀ * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R)))) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hF 0 0 0)
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  rw [tensorChordIntegral]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, -, -, -, -, hI⟩ := h.choose_spec
    rw [hI, ← Real.norm_eq_abs]
    have hab : a ≤ b := by linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 9 * m / c₀)
      fun t ht => ?_).trans ?_
    · have ht' : t ∈ Icc a b := by
        rw [uIoc_of_le hab] at ht; exact Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      refine (abs_quad_le (hF (γ t)) (γ' t)).trans ?_
      have := norm_sq_le_of_unit hc₀ hg (hγ.in_shell t ht') (hγ.unit t ht')
      calc 9 * m * ‖γ' t‖ ^ 2 ≤ 9 * m * (1 / c₀) := by gcongr
        _ = 9 * m / c₀ := by ring
    · rw [abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left (chord_length_le hc₀ hC hM hd hx hrR hconv hg hγ hab)
        (by positivity : (0 : ℝ) ≤ 9 * m / c₀)
  · rw [abs_zero]; positivity

lemma tensorChordIntegral_eq_zero {κ : ℝ} (hz : z ∈ lensCap x₀ d r η)
    (hcone : InCapCone x₀ d r η κ z v)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η κ (γ s) (γ' s) → ∫ t in a..b, quad (F (γ t)) (γ' t) = 0) :
    tensorChordIntegral g Dg r₀ R F z v = 0 := by
  rw [tensorChordIntegral]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h1, h2, h3, h4⟩ := h.choose_spec
    rw [h4]
    refine hI γ γ' γ'' a b 0 (ha.trans hb) hγ h2 h3 ⟨ha.le, hb.le⟩ ?_ ?_
    · rwa [h0]
    · rwa [h0, h1]
  · rfl

/-- **The lower face costs `O(1)`**, for tensor fields: #1541's `abs_capForm_le`. -/
theorem abs_tensorCapForm_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hη : η ≤ r - r₀)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {W : ℝ → E3 → Dir → ℝ} {S B h m : ℝ} (hh : 0 < h)
    (hW : ∀ h z w, |W h z w| ≤ B)
    (hWs : ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    (hm : ∀ z i j, |F z i j| ≤ m) (hF0 : ∀ z ∉ lensCap x₀ d r η, F z = 0)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s) →
      ∫ t in a..b, quad (F (γ t)) (γ' t) = 0) :
    |tensorCapForm g Dg r₀ R x₀ d r η W h F| ≤
      ∫ z, (closedBall (0 : E3) r).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) *
          (B * (9 * m / c₀) * (9 * m / c₀ *
            (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))) *
            ((volume : Measure E3).toSphere.real univ))) z := by
  set κ := convexConst c₀ C M ((1 + d) * R) with hκdef
  have hκ : 0 < κ := div_pos (by linarith) hC
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hW 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  have hsub := lensCap_subset_shell (r₀ := r₀) (R := R) hd hx hrR hη
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  rw [tensorCapForm, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ lensCap x₀ d r η
  swap
  · have : ∀ w : E3, quad (F z) w = 0 := fun w => by simp [quad, hF0 z hz]
    simp only [this, mul_zero, zero_mul, integral_zero, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  rw [indicator_of_mem (show z ∈ closedBall (0 : E3) r by simpa using hz.1)]
  have hq : ∀ w : Dir, |quad (F z) (launch g z w)| ≤ 9 * m / c₀ := fun w => by
    refine (abs_quad_le (hm z) _).trans ?_
    have hu := launch_unit hc₀ (hg.lower z (hsub hz)) (w := (w : E3)) (by simp)
    have := norm_sq_le_of_unit hc₀ hg (hsub hz) hu
    calc 9 * m * ‖launch g z w‖ ^ 2 ≤ 9 * m * (1 / c₀) := by gcongr
      _ = 9 * m / c₀ := by ring
  rcases lt_or_ge (S ^ 2 * h) (2 * κ * capDepth x₀ d r η z) with h1 | h1
  · have h2 : ∀ w : Dir, W h z w * quad (F z) (launch g z w) *
        tensorChordIntegral g Dg r₀ R F z (launch g z w) = 0 := fun w => by
      by_cases hw : W h z w = 0
      · rw [hw, zero_mul, zero_mul]
      · rw [tensorChordIntegral_eq_zero hz (lt_of_le_of_lt (hWs z hz w hw) h1) hI, mul_zero]
    simp only [h2, integral_zero, mul_zero, norm_zero]
    positivity
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : 2 * capDepth x₀ d r η z / h ≤ S ^ 2 / κ := by
      rw [div_le_div_iff₀ hh hκ]; linarith
    have h3 : ‖∫ w : Dir, W h z w * quad (F z) (launch g z w) *
        tensorChordIntegral g Dg r₀ R F z (launch g z w) ∂(volume : Measure E3).toSphere‖ ≤
        B * (9 * m / c₀) * (9 * m / c₀ * (2 * ((1 + d) * R / √κ))) *
          (volume : Measure E3).toSphere.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul (hW h z w) (hq w) (abs_nonneg _) hB)
        (abs_tensorChordIntegral_le hc₀ hC hM hd hx hrR hconv hg hm) (abs_nonneg _)
        (by positivity)
    calc Real.exp (2 * capDepth x₀ d r η z / h) * ‖∫ w : Dir, W h z w * quad (F z)
          (launch g z w) * tensorChordIntegral g Dg r₀ R F z (launch g z w)
          ∂(volume : Measure E3).toSphere‖
        ≤ Real.exp (S ^ 2 / κ) * (B * (9 * m / c₀) * (9 * m / c₀ * (2 * ((1 + d) * R / √κ))) *
          (volume : Measure E3).toSphere.real univ) :=
          mul_le_mul (Real.exp_le_exp.2 h2) h3 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

end Layer

section Main

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ : E3} {r₀ R r c₀ C M d η : ℝ}

/-- **Carleman reduction for 2-tensors** (headline of P2). Under the gauged hypothesis, a bounded
measurable tensor field in the cap that is solenoidal in the cap and has zero integrals over the
chords of the admissible cone vanishes almost everywhere above the lower face `D = 0`. -/
theorem tensorLensCapInjectivity_of_coercivity (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hη : η ≤ r - r₀) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hco : GaugedTensorLensCapCoercivity g Dg r₀ R x₀ d r η) {F : TField} (hFm : Measurable F)
    (hFs : IsSymmTField F) {m : ℝ} (hFb : ∀ z i j, |F z i j| ≤ m)
    (hF0 : ∀ z ∉ lensCap x₀ d r η, F z = 0) (hsol : IsCapSolenoidal g R x₀ d r η F)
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

end MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D
