/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The constant gauge on a flat lens cap (BR-10m-C1)

`FlatTensorCapGauge3D` shows that the solenoidal gauge does not remove potentials on a Euclidean
lens cap, and that the normal gauge `F (z + d x₀) = 0` excludes them. Here the gauge direction is a
fixed unit vector `e`, for the cap the pole `e = x₀ / r`: `IsConstGauge e F` says `F z e = 0` for
every `z`.

## Main results

* `eq_zero_of_symGrad_constGauge`: on a cap where every `+e` ray from the cap goes outward
  (`0 ≤ ⟨z + d x₀, e⟩`), a potential `w`, continuous on the cap and differentiable inside the ball,
  with `w = 0` on the outer face and `dˢw e = 0` inside the ball, vanishes on the whole cap. The
  rays stay in the cap and leave it through the outer face (`exists_exit`).
* `inner_pole_nonneg`: for the pole `e = x₀ / r` that condition holds on a thin cap, `d > 0` and
  `(1 + d²) r² ≤ ((1 + d) r - η)²`, which gives `⟨z, x₀⟩ > 0` on the cap
  (`inner_pos_of_mem_lensCap`).
* `exists_constGauge_split`: a `C^{n+2}` field vanishing for `‖z‖ ≥ r` is `F = F_cg + dˢw` on any
  ball, with `F_cg e = 0` there, `w` of class `C^{n+1}`, `dˢw` of class `C^n`, and `w = 0` on the
  far side `‖z‖ ≥ r`, `⟨z, e⟩ ≥ 0`. The potential is an integral along `+e` rays of length `T`
  (`pot`); the gauge identity holds on the half-space `⟨z, e⟩ > r - T` (`sum_symGrad_pot`).
* `exists_constGauge_split_cap`: the same on a thin cap with `e = x₀ / r`, where the outer face is
  on the far side, so `w = 0` on the outer face as `eq_zero_of_symGrad_constGauge` asks.

## Controls and witnesses

* `not_isConstGauge_capTwist`: the refuting field of `FlatTensorCapGauge3D` is not in the constant
  gauge, at the cap point `(3/5, 0, 4/5)`. It is not `C²`, so the split does not apply to it.
* `not_hpos_shell`: on a shell cap (`d = 0`) the ray condition fails at `-(19/20) e₂`.
* `bumpField`: a smooth field `φ I`, nonzero at `0`, that meets the hypotheses of the split.
* `const_symGrad_constGauge`: without the outer-face condition uniqueness fails; a nonzero
  constant potential has `dˢw = 0`.

## What is not proved

* The split is NOT global. `w` is proved to vanish on the far side only. In the backward shadow
  of the ball (`‖z‖ ≥ r` with `⟨z, e⟩ < 0`) the ray potential is in general nonzero (a paper
  remark, not proved here), so "`w = 0` for `‖z‖ ≥ r`" is not claimed, and `F_cg = F - dˢw` is
  not supported in the ball. The statement is on a ball, or on the cap.
* That `dˢw` integrates to `0` along the chords of a cap form is not proved here. On a thin cap
  the near-tangent chords leave through the outer face, which is on the far side; a user of the
  split has to state and check this for the chords it uses.
* `eq_zero_of_symGrad_constGauge` needs the ray condition; on shell caps it fails
  (`not_hpos_shell`), and nothing is claimed there.
* No estimate in the constant gauge is proved, and the frozen-symbol route to one fails off the
  axis: the bent-ray tangent symbol of `BentRayTangentEllipticity3D` has exact zeros on complex
  `H` with `H e = 0` whenever `e` is tilted from the vertical (`sin β ≠ 0`), at finite frequency.
  This is a paper computation with a high-precision float check, not in Lean. An earlier claim
  that the gauge removes the frozen kernel for `cos β ≠ 0` was wrong.
* Only the Euclidean metric is treated.

## References

No mathematical novelty is claimed. Integration along rays to remove the `e` components of a
symmetric tensor field is the classical construction of a potential; see V. A. Sharafutdinov,
*Integral geometry of tensor fields*, VSP, 1994. P. Stefanov, G. Uhlmann, A. Vasy, *Local and
global boundary rigidity and the geodesic X-ray transform in the normal gauge*, Ann. of Math. 194
(2021), use a gauge normal to a hypersurface instead.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D

/-- The constant gauge: every `F z` annihilates the fixed direction `e`. -/
def IsConstGauge (e : E3) (F : TField) : Prop := ∀ z i, ∑ j, F z i j * e j = 0

section Ray

variable {r d η : ℝ} {x₀ : E3}

/-- On a thin cap every point lies on the side of `x₀`. -/
theorem inner_pos_of_mem_lensCap (hd : 0 < d) (hx : ‖x₀‖ = r) (hc : 0 ≤ (1 + d) * r - η)
    (hthin : (1 + d ^ 2) * r ^ 2 ≤ ((1 + d) * r - η) ^ 2) {z : E3}
    (hz : z ∈ lensCap x₀ d r η) : 0 < inner ℝ z x₀ := by
  have h1 : ((1 + d) * r - η) ^ 2 < ‖z + d • x₀‖ ^ 2 :=
    pow_lt_pow_left₀ hz.2 hc (by norm_num)
  have h2 : ‖z + d • x₀‖ ^ 2 = ‖z‖ ^ 2 + 2 * d * inner ℝ z x₀ + d ^ 2 * r ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hd.le, hx]; ring
  have h3 : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.1 2
  have h4 : 0 < d * inner ℝ z x₀ := by nlinarith
  exact pos_of_mul_pos_right h4 hd.le

variable {e : E3}

/-- From a point of the cap inside the ball, the ray in the direction `e` stays in the cap and
leaves through the outer face. -/
theorem exists_exit (he : ‖e‖ = 1) (hpos : ∀ z ∈ lensCap x₀ d r η, 0 ≤ inner ℝ (z + d • x₀) e)
    {z : E3} (hz : z ∈ lensCap x₀ d r η) (hzr : ‖z‖ < r) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ (∀ s ∈ Icc 0 s₁, z + s • e ∈ lensCap x₀ d r η) ∧
      (∀ s ∈ Ico 0 s₁, ‖z + s • e‖ < r) ∧ ‖z + s₁ • e‖ = r := by
  set q : ℝ → E3 := fun s => z + s • e with hq
  have hq0 : q 0 = z := by simp [hq]
  have hqc : ContinuousOn (fun s => ‖q s‖) (Icc 0 (r + ‖z‖)) :=
    (by simp only [hq]; fun_prop : Continuous fun s => ‖q s‖).continuousOn
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hbig : r ≤ ‖q (r + ‖z‖)‖ := by
    have h1 := norm_sub_le (z + (r + ‖z‖) • e) z
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)] at h1
    simp only [hq]; linarith
  obtain ⟨s₁, hs₁, hs₁r⟩ := intermediate_value_Icc (by positivity) hqc
    ⟨by rw [hq0]; exact hzr.le, hbig⟩
  change ‖q s₁‖ = r at hs₁r
  have hs₁0 : 0 < s₁ := by
    rcases hs₁.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hq0] at hs₁r; linarith
  have hin : ∀ s ∈ Ico 0 s₁, ‖q s‖ < r := fun s hs => by
    have e1 : s₁ • q s = (s₁ - s) • q 0 + s • q s₁ := by simp only [hq]; module
    have h2 := norm_add_le ((s₁ - s) • q 0) (s • q s₁)
    rw [← e1, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hs₁0.le,
      Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1, hs₁r, hq0] at h2
    have h3 : (s₁ - s) * ‖z‖ < (s₁ - s) * r := mul_lt_mul_of_pos_left hzr (by linarith [hs.2])
    nlinarith
  refine ⟨s₁, hs₁0, fun s hs => ⟨?_, ?_⟩, hin, hs₁r⟩
  · rcases hs.2.lt_or_eq with h | h
    · exact (hin s ⟨hs.1, h⟩).le
    · rw [h]; exact hs₁r.le
  · have h1 : ‖z + d • x₀‖ ^ 2 ≤ ‖z + s • e + d • x₀‖ ^ 2 := by
      have : z + s • e + d • x₀ = (z + d • x₀) + s • e := by abel
      have h2 := norm_add_sq_real (z + d • x₀) (s • e)
      rw [inner_smul_right, norm_smul, he, Real.norm_of_nonneg hs.1] at h2
      rw [this, h2]
      nlinarith [hpos z hz, hs.1]
    exact hz.2.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1)

/-- **The constant gauge excludes potentials.** If `w` vanishes on the outer face of the cap and
its symmetrised gradient annihilates `e` inside, then `w = 0` on the cap. Nothing is assumed on the
lower face: the rays `z + t e`, `t ≥ 0`, leave the cap through the outer face. -/
theorem eq_zero_of_symGrad_constGauge (he : ‖e‖ = 1)
    (hpos : ∀ z ∈ lensCap x₀ d r η, 0 ≤ inner ℝ (z + d • x₀) e)
    {w : E3 → E3} (hw : ContinuousOn w (lensCap x₀ d r η))
    (hwd : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → DifferentiableAt ℝ w z)
    (hout : ∀ z ∈ lensCap x₀ d r η, ‖z‖ = r → w z = 0)
    (hgauge : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → ∀ i, ∑ j, symGrad w z i j * e j = 0) :
    ∀ z ∈ lensCap x₀ d r η, w z = 0 := by
  have hUo : IsOpen {z : E3 | ‖z‖ < r ∧ (1 + d) * r - η < ‖z + d • x₀‖} :=
    (isOpen_lt (f := fun z : E3 => ‖z‖) (g := fun _ => r) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun _ => ((1 + d) * r - η : ℝ)) (g := fun z : E3 => ‖z + d • x₀‖)
        (by fun_prop) (by fun_prop))
  have hder : ∀ (z : E3) (s : ℝ), z + s • e ∈ lensCap x₀ d r η → ‖z + s • e‖ < r →
      HasDerivAt (fun s : ℝ => w (z + s • e)) (fderiv ℝ w (z + s • e) e) s := by
    intro z s h1 h2
    have h3 : HasDerivAt (fun s : ℝ => z + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add z
    exact (hwd _ h1 h2).hasFDerivAt.comp_hasDerivAt s h3
  have hwc : ∀ (z : E3) (s₁ : ℝ), (∀ s ∈ Icc 0 s₁, z + s • e ∈ lensCap x₀ d r η) →
      ContinuousOn (fun s : ℝ => w (z + s • e)) (Icc 0 s₁) := fun z s₁ h =>
    hw.comp (by fun_prop) h
  -- along a ray, a coordinate `⟨w, a⟩` with `⟨Dw e, a⟩ = 0` is constant, hence `0`
  have hray0 : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → ∀ a : E3,
      (∀ y ∈ lensCap x₀ d r η, ‖y‖ < r → inner ℝ (fderiv ℝ w y e) a = 0) →
      inner ℝ (w z) a = 0 := by
    intro z hz hzr a ha
    obtain ⟨s₁, h1, hcap, hin, hend⟩ := exists_exit he hpos hz hzr
    have hconst := constant_of_has_deriv_right_zero
      (f := fun s : ℝ => inner ℝ (w (z + s • e)) a)
      ((hwc z s₁ hcap).inner continuousOn_const) (fun s hs => by
        have hs' := hcap s ⟨hs.1, hs.2.le⟩
        have h2 := (hder z s hs' (hin s hs)).inner ℝ (hasDerivAt_const s a)
        rw [inner_zero_right, zero_add, ha _ hs' (hin s hs)] at h2
        exact h2.hasDerivWithinAt) s₁ (right_mem_Icc.2 h1.le)
    simp only [zero_smul, add_zero] at hconst
    rw [hout _ (hcap s₁ (right_mem_Icc.2 h1.le)) hend, inner_zero_left] at hconst
    exact hconst.symm
  -- the `e` component vanishes
  have hstep1 : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → inner ℝ (w z) e = 0 := by
    intro z hz hzr
    refine hray0 z hz hzr e fun y hy hyr => ?_
    have h3 := symGrad_normal (hgauge y hy hyr) e
    linarith
  -- hence `Dw e = 0`
  have hstep2 : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < r → ∀ a, inner ℝ (fderiv ℝ w z e) a = 0 := by
    intro z hz hzr a
    have h1 : HasFDerivAt (fun z => inner ℝ (w z) e) (0 : E3 →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
        (eventually_of_mem (hUo.mem_nhds ⟨hzr, hz.2⟩) fun p hp => hstep1 p ⟨hp.1.le, hp.2⟩ hp.1)
    have h2 := (hwd z hz hzr).hasFDerivAt.inner ℝ (hasFDerivAt_const e z)
    have h3 := congrArg (fun L : E3 →L[ℝ] ℝ => L a) (h1.unique h2)
    simp [fderivInnerCLM_apply] at h3
    have h4 := symGrad_normal (hgauge z hz hzr) a
    linarith
  intro z hz
  rcases (show ‖z‖ ≤ r from hz.1).lt_or_eq with hzr | hzr
  · exact ext_inner_right ℝ fun a => by
      rw [inner_zero_left]; exact hray0 z hz hzr a fun y hy hyr => hstep2 y hy hyr a
  · exact hout z hz hzr

/-- The pole `e = x₀ / r` meets the positivity hypothesis on a thin cap. -/
theorem inner_pole_nonneg (hd : 0 < d) (hx : ‖x₀‖ = r) (hc : 0 ≤ (1 + d) * r - η)
    (hthin : (1 + d ^ 2) * r ^ 2 ≤ ((1 + d) * r - η) ^ 2) :
    ∀ z ∈ lensCap x₀ d r η, 0 ≤ inner ℝ (z + d • x₀) (r⁻¹ • x₀) := fun z hz => by
  have h1 := inner_pos_of_mem_lensCap hd hx hc hthin hz
  rw [inner_smul_right, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hx]
  simp only [conj_trivial]
  have : 0 ≤ r := hx ▸ norm_nonneg _
  positivity

end Ray

section Split

variable {e : E3}

/-- `∫₀ᵀ G(z + t e) dt`, the integral of `G` along the ray from `z` in the direction `e`. -/
def rayInt (e : E3) (T : ℝ) (G : E3 → ℝ) (z : E3) : ℝ := ∫ t in (0 : ℝ)..T, G (z + t • e)

theorem contDiff_rayInt {m : ℕ∞} {G : E3 → ℝ} (hG : ContDiff ℝ m G) (T : ℝ) :
    ContDiff ℝ m (rayInt e T G) :=
  ContDiff.parametric_intervalIntegral (f := fun p : E3 × ℝ => G (p.1 + p.2 • e))
    (hG.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const)))

/-- The derivative of a ray integral in the direction of the ray. -/
theorem fderiv_rayInt_dir {G : E3 → ℝ} (hG : ContDiff ℝ 1 G) (T : ℝ) (z : E3) :
    fderiv ℝ (rayInt e T G) z e = G (z + T • e) - G z := by
  have hd : DifferentiableAt ℝ (rayInt e T G) (z + (0 : ℝ) • e) :=
    (contDiff_rayInt (m := 1) (by exact_mod_cast hG) T).differentiable (by simp) _
  set g : ℝ → ℝ := fun u => G (z + u • e) with hg_def
  have hg : Continuous g := hG.continuous.comp (by fun_prop)
  set Φ : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, g u with hΦ_def
  have hΦ : ∀ x, HasDerivAt Φ (g x) x := fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have heq : (fun s : ℝ => rayInt e T G (z + s • e)) = fun s => Φ (T + s) - Φ s := by
    funext s
    have h1 : (fun t : ℝ => G (z + s • e + t • e)) = fun t => g (t + s) := by
      funext t; simp only [hg_def]; congr 1; rw [add_smul]; abel
    simp only [rayInt, hΦ_def]
    rw [h1, intervalIntegral.integral_comp_add_right g s, zero_add]
    exact (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 (T + s))
      (hg.intervalIntegrable 0 s)).symm
  have h1 : HasDerivAt (fun s : ℝ => rayInt e T G (z + s • e)) (g (T + 0) - g 0) 0 := by
    rw [heq]; exact ((hΦ (T + 0)).comp_const_add T 0).sub (hΦ 0)
  have hl : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h3 := h1.unique h2
  simp only [zero_smul, add_zero, hg_def] at h3
  exact h3.symm

/-- `⟨F e, e⟩`. -/
def fee (F : TField) (e : E3) (z : E3) : ℝ := quad (F z) e

/-- `(F e)ᵢ`. -/
def fe (F : TField) (e : E3) (z : E3) (i : Fin 3) : ℝ := ∑ j, F z i j * e j

/-- The `e` component of the potential: `-∫₀ᵀ ⟨F e, e⟩(z + t e) dt`. -/
def potE (F : TField) (e : E3) (T : ℝ) : E3 → ℝ := -rayInt e T (fee F e)

/-- The integrand of the `i`-th component of the potential, `2 (F e)ᵢ - ∂ᵢ potE`. -/
def potG (F : TField) (e : E3) (T : ℝ) (i : Fin 3) (y : E3) : ℝ :=
  2 * fe F e y i - fderiv ℝ (potE F e T) y (ee i)

/-- The `i`-th component of the potential: `-∫₀ᵀ (2 (F e)ᵢ - ∂ᵢ potE)(z + t e) dt`. -/
def potC (F : TField) (e : E3) (T : ℝ) (i : Fin 3) : E3 → ℝ := -rayInt e T (potG F e T i)

/-- The potential `w`. -/
def pot (F : TField) (e : E3) (T : ℝ) (z : E3) : E3 := ∑ i, potC F e T i z • ee i

theorem pot_apply (F : TField) (T : ℝ) (z : E3) (j : Fin 3) :
    pot F e T z j = potC F e T j z := by
  simp [pot, Pi.single_apply]

end Split

section Identities

variable {e : E3} {F : TField} {T r : ℝ}

theorem contDiff_entry {m : WithTop ℕ∞} (hF : ContDiff ℝ m F) (i j : Fin 3) :
    ContDiff ℝ m fun z => F z i j :=
  contDiff_pi.1 (contDiff_pi.1 hF i) j

theorem contDiff_fee {m : WithTop ℕ∞} (hF : ContDiff ℝ m F) : ContDiff ℝ m (fee F e) := by
  change ContDiff ℝ m fun z => ∑ i, ∑ j, F z i j * e i * e j
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((contDiff_entry hF i j).mul contDiff_const).mul contDiff_const

theorem contDiff_fe {m : WithTop ℕ∞} (hF : ContDiff ℝ m F) (i : Fin 3) :
    ContDiff ℝ m fun z => fe F e z i := by
  simp only [fe]
  exact ContDiff.sum fun j _ => (contDiff_entry hF i j).mul contDiff_const

theorem inner_add_smul_self (he : ‖e‖ = 1) (y : E3) (t : ℝ) :
    inner ℝ (y + t • e) e = inner ℝ y e + t := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring

/-- The closed region `‖y‖ ≥ r`, `⟨y, e⟩ ≥ 0`, which `+e` rays never leave. -/
def farSide (e : E3) (r : ℝ) : Set E3 := {y | r ≤ ‖y‖ ∧ 0 ≤ inner ℝ y e}

theorem add_smul_mem_farSide (he : ‖e‖ = 1) {y : E3} (hy : y ∈ farSide e r) {t : ℝ}
    (ht : 0 ≤ t) : y + t • e ∈ farSide e r := by
  have h1 : ‖y + t • e‖ ^ 2 = ‖y‖ ^ 2 + 2 * t * inner ℝ y e + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_of_nonneg ht]; ring
  refine ⟨?_, by rw [inner_add_smul_self he]; linarith [hy.2]⟩
  have h2 : ‖y‖ ^ 2 ≤ ‖y + t • e‖ ^ 2 := by rw [h1]; nlinarith [hy.2]
  exact hy.1.trans (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h2)

theorem isOpen_farSide' : IsOpen {y : E3 | r < ‖y‖ ∧ 0 < inner ℝ y e} := by
  rw [Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_const (continuous_id.inner continuous_const))

theorem rayInt_congr {G H : E3 → ℝ} (hT : 0 ≤ T) {z : E3}
    (h : ∀ t ∈ Icc 0 T, G (z + t • e) = H (z + t • e)) : rayInt e T G z = rayInt e T H z := by
  simp only [rayInt]
  exact intervalIntegral.integral_congr fun t ht => h t (by rwa [uIcc_of_le hT] at ht)

theorem rayInt_zero {G : E3 → ℝ} (hT : 0 ≤ T) {z : E3}
    (h : ∀ t ∈ Icc 0 T, G (z + t • e) = 0) : rayInt e T G z = 0 := by
  rw [rayInt_congr (H := fun _ => 0) hT h]; simp [rayInt]

theorem rayInt_sum_mul {G : Fin 3 → E3 → ℝ} (hG : ∀ j, Continuous (G j)) (c : E3) (z : E3) :
    ∑ j, rayInt e T (G j) z * c j = rayInt e T (fun y => ∑ j, G j y * c j) z := by
  simp only [rayInt]
  rw [intervalIntegral.integral_finsetSum (f := fun j t => G j (z + t • e) * c j) fun j _ =>
    (((hG j).comp (by fun_prop : Continuous fun t : ℝ => z + t • e)).mul
      continuous_const).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_mul_const _ _).symm

variable (he : ‖e‖ = 1) (hT : 0 ≤ T) (hsupp : ∀ y, r ≤ ‖y‖ → F y = 0)
include he hsupp

omit he in
theorem F_eq_zero_of_mem {y : E3} (hy : y ∈ farSide e r) : F y = 0 := hsupp y hy.1

include hT in
theorem potE_eq_zero {y : E3} (hy : y ∈ farSide e r) : potE F e T y = 0 := by
  simp only [potE, Pi.neg_apply, neg_eq_zero]
  refine rayInt_zero hT fun t ht => ?_
  simp [fee, quad, F_eq_zero_of_mem hsupp (add_smul_mem_farSide he hy ht.1)]

include hT in
theorem fderiv_potE_eq_zero {y : E3} (hy : r < ‖y‖ ∧ 0 < inner ℝ y e) :
    fderiv ℝ (potE F e T) y = 0 := by
  have hev : potE F e T =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (isOpen_farSide'.mem_nhds hy) fun x hx =>
      potE_eq_zero he hT hsupp ⟨hx.1.le, hx.2.le⟩
  rw [hev.fderiv_eq]; exact fderiv_const_apply _

omit hsupp in
theorem mem_farSide' {z : E3} (hz : r < inner ℝ z e) (hr : 0 ≤ r) :
    r < ‖z‖ ∧ 0 < inner ℝ z e := by
  have : inner ℝ z e ≤ ‖z‖ := by
    have := real_inner_le_norm z e; rwa [he, mul_one] at this
  exact ⟨hz.trans_le this, hr.trans_lt hz⟩

theorem fderiv_potE_dir (hF : ContDiff ℝ 1 F) {y : E3} (hy : r ≤ inner ℝ y e + T) :
    fderiv ℝ (potE F e T) y e = fee F e y := by
  have h1 : fderiv ℝ (potE F e T) y = -fderiv ℝ (rayInt e T (fee F e)) y := by
    simpa [potE] using fderiv_neg (f := rayInt e T (fee F e)) (x := y) (𝕜 := ℝ)
  have h2 : F (y + T • e) = 0 := hsupp _ (by
    have := real_inner_le_norm (y + T • e) e
    rw [he, mul_one, inner_add_smul_self he] at this; linarith)
  rw [h1, neg_apply, fderiv_rayInt_dir (contDiff_fee hF) T y]
  simp [fee, quad, h2]

end Identities

section Potential

variable {e : E3} {F : TField} {T r : ℝ}

theorem clm_apply_eq_sum (L : E3 →L[ℝ] ℝ) (v : E3) : L v = ∑ j, L (ee j) * v j := by
  conv_lhs => rw [← sum_coord v]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem inner_eq_sum (a b : E3) : inner ℝ a b = ∑ j, a j * b j := by
  rw [inner_eq, Fin.sum_univ_three]

theorem sum_fe_mul (y : E3) : ∑ j, fe F e y j * e j = fee F e y := by
  simp only [fe, fee, quad, Fin.sum_univ_three]; ring

theorem contDiff_potE {n : ℕ} (hF : ContDiff ℝ (n + 2) F) : ContDiff ℝ (n + 2) (potE F e T) := by
  have := contDiff_rayInt (e := e) (m := ((n + 2 : ℕ) : ℕ∞)) (G := fee F e)
    (by exact_mod_cast contDiff_fee hF) T
  exact_mod_cast this.neg

theorem contDiff_potG {n : ℕ} (hF : ContDiff ℝ (n + 2) F) (i : Fin 3) :
    ContDiff ℝ (n + 1) (potG F e T i) := by
  have h1 : ContDiff ℝ (n + 1) (fderiv ℝ (potE F e T)) :=
    (contDiff_potE hF).fderiv_right (by rw [add_assoc]; norm_num)
  exact (contDiff_const.mul ((contDiff_fe hF i).of_le (by gcongr; norm_num))).sub
    (h1.clm_apply contDiff_const)

theorem contDiff_potC {n : ℕ} (hF : ContDiff ℝ (n + 2) F) (i : Fin 3) :
    ContDiff ℝ (n + 1) (potC F e T i) := by
  have := contDiff_rayInt (e := e) (m := ((n + 1 : ℕ) : ℕ∞)) (G := potG F e T i)
    (by exact_mod_cast contDiff_potG hF i) T
  exact_mod_cast this.neg

theorem contDiff_pot {n : ℕ} (hF : ContDiff ℝ (n + 2) F) : ContDiff ℝ (n + 1) (pot F e T) :=
  ContDiff.sum fun i _ => (contDiff_potC hF i).smul contDiff_const

theorem contDiff_symGrad_pot {n : ℕ} (hF : ContDiff ℝ (n + 2) F) (i j : Fin 3) :
    ContDiff ℝ n fun z => symGrad (pot F e T) z i j := by
  have h1 : ContDiff ℝ n (fderiv ℝ (pot F e T)) := (contDiff_pot hF).fderiv_right le_rfl
  have h2 : ∀ a b : Fin 3, ContDiff ℝ n fun z => fderiv ℝ (pot F e T) z (ee a) b := fun a b =>
    (EuclideanSpace.proj b : E3 →L[ℝ] ℝ).contDiff.comp (h1.clm_apply contDiff_const)
  exact contDiff_const.mul ((h2 i j).add (h2 j i))

theorem fderiv_pot_apply {z : E3} (hd : DifferentiableAt ℝ (pot F e T) z) (v : E3) (j : Fin 3) :
    fderiv ℝ (pot F e T) z v j = fderiv ℝ (potC F e T j) z v := by
  have h := ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hc : (⇑(EuclideanSpace.proj j : E3 →L[ℝ] ℝ) ∘ pot F e T) = potC F e T j := by
    funext y; simp [pot_apply]
  rw [hc] at h
  rw [h]; rfl

theorem fderiv_inner_pot {z : E3} (hd : DifferentiableAt ℝ (pot F e T) z) (v : E3) :
    fderiv ℝ (fun y => inner ℝ (pot F e T y) e) z v = inner ℝ (fderiv ℝ (pot F e T) z v) e := by
  rw [fderiv_inner_apply ℝ hd (differentiableAt_const e) v]; simp

variable (he : ‖e‖ = 1) (hT : 0 ≤ T) (hsupp : ∀ y, r ≤ ‖y‖ → F y = 0)
include he hT hsupp

/-- On the half-space `⟨z, e⟩ ≥ r - T` the `e` component of the potential is `potE`. -/
theorem inner_pot (hF : ContDiff ℝ 2 F) {z : E3} (hz : r ≤ inner ℝ z e + T) :
    inner ℝ (pot F e T z) e = potE F e T z := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hG : ∀ j, Continuous (potG F e T j) := fun j =>
    (contDiff_potG (n := 0) (by simpa using hF) j).continuous
  rw [inner_eq_sum]
  simp only [pot_apply, potC, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [rayInt_sum_mul hG e z, potE, Pi.neg_apply]
  congr 1
  refine rayInt_congr hT fun t ht => ?_
  have hy : r ≤ inner ℝ (z + t • e) e + T := by rw [inner_add_smul_self he]; linarith [ht.1]
  simp only [potG, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_fe_mul]
  rw [show ∑ j, fderiv ℝ (potE F e T) (z + t • e) (ee j) * e j =
      fderiv ℝ (potE F e T) (z + t • e) e from (clm_apply_eq_sum _ e).symm,
    fderiv_potE_dir he hsupp hF1 hy]
  ring

/-- **The gauge identity.** On the open half-space `⟨z, e⟩ > r - T`,
`∑ⱼ (dˢw)ᵢⱼ eⱼ = (F e)ᵢ`. -/
theorem sum_symGrad_pot (hF : ContDiff ℝ 2 F) (hr : 0 ≤ r) {z : E3}
    (hz : r < inner ℝ z e + T) (i : Fin 3) :
    ∑ j, symGrad (pot F e T) z i j * e j = fe F e z i := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hF2 : ContDiff ℝ ((0 : ℕ) + 2) F := by simpa using hF
  have hd : Differentiable ℝ (pot F e T) :=
    (contDiff_pot (e := e) (T := T) hF2).differentiable (by simp)
  -- the `e` component
  have hU : IsOpen {y : E3 | r < inner ℝ y e + T} :=
    isOpen_lt continuous_const ((continuous_id.inner continuous_const).add continuous_const)
  have hev : (fun y => inner ℝ (pot F e T y) e) =ᶠ[𝓝 z] potE F e T :=
    Filter.mem_of_superset (hU.mem_nhds hz) fun y hy => inner_pot he hT hsupp hF hy.le
  have hA : ∑ j, fderiv ℝ (pot F e T) z (ee i) j * e j = fderiv ℝ (potE F e T) z (ee i) := by
    rw [← inner_eq_sum, ← fderiv_inner_pot (hd z), hev.fderiv_eq]
  -- the derivative along `e`
  have hfar : potG F e T i (z + T • e) = 0 := by
    have h1 : r < inner ℝ (z + T • e) e := by rw [inner_add_smul_self he]; linarith
    have h2 := mem_farSide' he h1 hr
    simp [potG, fe, hsupp _ h2.1.le, fderiv_potE_eq_zero he hT hsupp h2]
  have hB : ∑ j, fderiv ℝ (pot F e T) z (ee j) i * e j = potG F e T i z := by
    rw [← apply_eq_sum, fderiv_pot_apply (hd z)]
    have h1 : fderiv ℝ (potC F e T i) z = -fderiv ℝ (rayInt e T (potG F e T i)) z := by
      simpa [potC] using fderiv_neg (f := rayInt e T (potG F e T i)) (x := z) (𝕜 := ℝ)
    rw [h1, neg_apply, fderiv_rayInt_dir (contDiff_potG (n := 0) hF2 i |>.of_le (by simp)) T z,
      hfar]
    ring
  simp only [symGrad, Fin.sum_univ_three] at hA hB ⊢
  simp only [potG] at hB
  linear_combination (1 / 2 : ℝ) * hA + (1 / 2 : ℝ) * hB

/-- **The potential vanishes on the far side** `‖z‖ ≥ r`, `⟨z, e⟩ ≥ 0`. -/
theorem pot_eq_zero (hF : ContDiff ℝ 2 F) (hr : 0 ≤ r) {z : E3} (hz : z ∈ farSide e r) :
    pot F e T z = 0 := by
  have hF2 : ContDiff ℝ ((0 : ℕ) + 2) F := by simpa using hF
  have hG0 : ∀ j, ∀ y ∈ farSide e r, potG F e T j y = 0 := by
    intro j y hy
    have hc : Continuous fun ε : ℝ => potG F e T j (y + ε • e) :=
      (contDiff_potG (n := 0) hF2 j).continuous.comp (by fun_prop)
    have hsub : Ioi (0 : ℝ) ⊆ {ε | potG F e T j (y + ε • e) = 0} := by
      intro ε hε
      have hε' : (0 : ℝ) < ε := hε
      have h1 : ‖y + ε • e‖ ^ 2 = ‖y‖ ^ 2 + 2 * ε * inner ℝ y e + ε ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, he,
          Real.norm_of_nonneg hε'.le]; ring
      have h2 : r < ‖y + ε • e‖ := by
        by_contra hle
        replace hle := not_lt.1 hle
        have : ‖y + ε • e‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        nlinarith [hy.1, hy.2, pow_le_pow_left₀ hr hy.1 2]
      have h3 : 0 < inner ℝ (y + ε • e) e := by rw [inner_add_smul_self he]; linarith [hy.2]
      change potG F e T j (y + ε • e) = 0
      simp [potG, fe, hsupp _ h2.le, fderiv_potE_eq_zero he hT hsupp ⟨h2, h3⟩]
    have hcl := (isClosed_eq hc continuous_const).closure_subset_iff.2 hsub
    rw [closure_Ioi] at hcl
    simpa using hcl (show (0 : ℝ) ∈ Ici 0 from le_refl 0)
  ext j
  rw [pot_apply]
  simp only [potC, Pi.neg_apply, PiLp.zero_apply, neg_eq_zero]
  exact rayInt_zero hT fun t ht => hG0 j _ (add_smul_mem_farSide he hz ht.1)

end Potential

section Main

variable {e : E3} {F : TField} {r : ℝ}

theorem symGrad_comm (w : E3 → E3) (z : E3) (i j : Fin 3) : symGrad w z i j = symGrad w z j i := by
  simp only [symGrad]; ring

/-- **The split on a ball.** A `C^{n+2}` field `F` that vanishes for `‖z‖ ≥ r` is, on the ball of
any radius `ρ`, `F = F_cg + dˢw` with `F_cg = F - dˢw` in the constant gauge `F_cg e = 0`. The
potential `w` is `C^{n+1}`, `dˢw` is `C^n`, and `w` vanishes on the far side `‖z‖ ≥ r`,
`⟨z, e⟩ ≥ 0`. It does not vanish on all of `‖z‖ ≥ r`, and `F_cg` is not supported in the ball. -/
theorem exists_constGauge_split {n : ℕ} (hF : ContDiff ℝ (n + 2) F) (he : ‖e‖ = 1) (hr : 0 ≤ r)
    (hsupp : ∀ y, r ≤ ‖y‖ → F y = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ w : E3 → E3, ContDiff ℝ (n + 1) w ∧ (∀ i j, ContDiff ℝ n fun z => symGrad w z i j) ∧
      (∀ y, r ≤ ‖y‖ → 0 ≤ inner ℝ y e → w y = 0) ∧
      ∀ z ∈ ball (0 : E3) ρ, ∀ i, ∑ j, (F z i j - symGrad w z i j) * e j = 0 := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by exact_mod_cast le_add_self)
  have hT : 0 ≤ ρ + r := by linarith
  refine ⟨pot F e (ρ + r), contDiff_pot hF, contDiff_symGrad_pot hF,
    fun y hy1 hy2 => pot_eq_zero he hT hsupp hF2 hr ⟨hy1, hy2⟩, fun z hz i => ?_⟩
  have hz' : ‖z‖ < ρ := mem_ball_zero_iff.1 hz
  have h1 : -‖z‖ ≤ inner ℝ z e := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm z e); rwa [he, mul_one] at this
  have h2 := sum_symGrad_pot he hT hsupp hF2 hr (by linarith : r < inner ℝ z e + (ρ + r)) i
  simp only [sub_mul, Finset.sum_sub_distrib, h2, fe, sub_self]

/-- **The split on a thin cap**, with the pole `e = x₀ / r`. On a thin cap the outer face lies on
the far side, so the potential vanishes there, as `eq_zero_of_symGrad_constGauge` asks. -/
theorem exists_constGauge_split_cap {n : ℕ} {x₀ : E3} {d η : ℝ} (hF : ContDiff ℝ (n + 2) F)
    (hr : 0 < r) (hx : ‖x₀‖ = r) (hd : 0 < d) (hc : 0 ≤ (1 + d) * r - η)
    (hthin : (1 + d ^ 2) * r ^ 2 ≤ ((1 + d) * r - η) ^ 2)
    (hsupp : ∀ y, r ≤ ‖y‖ → F y = 0) :
    ∃ w : E3 → E3, ContDiff ℝ (n + 1) w ∧ (∀ i j, ContDiff ℝ n fun z => symGrad w z i j) ∧
      (∀ z ∈ lensCap x₀ d r η, ‖z‖ = r → w z = 0) ∧
      ∀ z ∈ lensCap x₀ d r η, ∀ i, ∑ j, (F z i j - symGrad w z i j) * (r⁻¹ • x₀) j = 0 := by
  have he : ‖r⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, hx, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  obtain ⟨w, hw, hsg, hfar, hsplit⟩ :=
    exists_constGauge_split hF he hr.le hsupp (ρ := r + 1) (by linarith)
  refine ⟨w, hw, hsg, fun z hz hzr => hfar z hzr.ge ?_, fun z hz =>
    hsplit z (mem_ball_zero_iff.2 (by linarith [hz.1]))⟩
  have := inner_pos_of_mem_lensCap hd hx hc hthin hz
  rw [inner_smul_right]
  exact mul_nonneg (inv_nonneg.2 hr.le) this.le

end Main

section Control

/-- A point of the thin cap `x₀ = e₂`, `d = 1`, `r = 1`, `η = 1/2`. -/
def capPt : E3 := EuclideanSpace.single 0 (3 / 5) + EuclideanSpace.single 2 (4 / 5)

theorem capPt_apply (i : Fin 3) :
    capPt i = if i = 0 then 3 / 5 else if i = 2 then 4 / 5 else 0 := by
  fin_cases i <;> simp [capPt]

theorem norm_capPt : ‖capPt‖ = 1 := by
  have h : ‖capPt‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [capPt_apply]; norm_num
  have := norm_nonneg capPt
  nlinarith [sq_nonneg (‖capPt‖ - 1), sq_nonneg (‖capPt‖ + 1)]

theorem capPt_mem : capPt ∈ lensCap (EuclideanSpace.single 2 1) 1 1 (1 / 2) := by
  refine ⟨norm_capPt.le, ?_⟩
  have h : ‖capPt + (1 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2 = 18 / 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [capPt_apply]; norm_num
  have h2 : ((1 + 1) * 1 - 1 / 2 : ℝ) ^ 2 <
      ‖capPt + (1 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2 := by
    rw [h]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2

/-- **Control**: the refuting field of `FlatTensorCapGauge3D` is not in the constant gauge of its
cap. (It is not `C²` either, so `exists_constGauge_split` does not apply to it.) -/
theorem not_isConstGauge_capTwist :
    ¬ IsConstGauge ((1 : ℝ)⁻¹ • EuclideanSpace.single 2 1)
      (capTwist (EuclideanSpace.single 2 1) 1 1 (1 / 2)) := fun h => by
  have := h capPt 1
  rw [Fin.sum_univ_three] at this
  simp only [capTwist, indicator_of_mem capPt_mem, twist, norm_capPt, rot, capPt_apply] at this
  norm_num at this

/-- On a shell cap, `d = 0`, the positivity hypothesis of `eq_zero_of_symGrad_constGauge` fails:
the point `-(19/20) e₂` is in the cap and its `+e₂` ray goes inward. -/
theorem not_hpos_shell :
    ¬ ∀ z ∈ lensCap (EuclideanSpace.single 2 1) 0 1 (1 / 2),
      0 ≤ inner ℝ (z + (0 : ℝ) • EuclideanSpace.single 2 1)
        ((1 : ℝ)⁻¹ • EuclideanSpace.single 2 1) :=
  fun h => by
  have hz : EuclideanSpace.single 2 (-(19 / 20) : ℝ) ∈
      lensCap (EuclideanSpace.single 2 1) 0 1 (1 / 2) := by
    refine ⟨?_, ?_⟩ <;> simp <;> norm_num [abs_of_neg]
  have := h _ hz
  simp only [zero_smul, add_zero, inv_one, one_smul, EuclideanSpace.inner_single_left] at this
  norm_num at this

/-- A smooth bump on `‖z‖ < 1/2`. -/
def bump : ContDiffBump (0 : E3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- A witness for `exists_constGauge_split`: `F z = φ(z) I`, with `φ` a smooth bump. -/
def bumpField : TField := fun z i j => if i = j then bump z else 0

theorem contDiff_bumpField {m : ℕ∞} : ContDiff ℝ m bumpField :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
    by_cases h : i = j
    · simp only [bumpField, h, ite_true]; exact bump.contDiff
    · simp only [bumpField, h, ite_false]; exact contDiff_const

theorem bumpField_eq_zero {y : E3} (hy : 1 ≤ ‖y‖) : bumpField y = 0 := by
  have : bump y = 0 := bump.zero_of_le_dist (by
    rw [dist_zero_right]; exact (show bump.rOut ≤ 1 by simp only [bump]; norm_num).trans hy)
  funext i j; simp [bumpField, this]

theorem bumpField_zero : bumpField 0 0 0 = 1 := by
  simp only [bumpField, ite_true]
  exact bump.one_of_mem_closedBall (mem_closedBall_self (by norm_num [bump]))

/-- **Control**: without the outer-face condition, uniqueness fails. A nonzero constant potential
has `dˢw = 0`, so it is in the constant gauge for every `e`. -/
theorem const_symGrad_constGauge (a e z : E3) (i : Fin 3) :
    ∑ j, symGrad (fun _ => a) z i j * e j = 0 := by
  simp [symGrad]

end Control

end MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D
