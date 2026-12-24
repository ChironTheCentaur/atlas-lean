/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalIsakovUniqueness3D

/-!
# AH80 rung 7c, R5 piece T1: weak `H¹` transport through a Kelvin inversion (ℝ³)

Let `I = kelvin a R` be the inversion in the sphere `‖x - a‖ = R` (`R ≠ 0`), and let `Ω` be a
measurable set with `a ∉ Ω`. Write `Ω' = I⁻¹ Ω` (`= I Ω`, since `I` is an involution off `a`) and
`J(x) = (R / ‖x - a‖)⁶` for the Jacobian of `I`.

This file pulls weak `H¹` functions back through `I`: for `U = (u, g₀, g₁, g₂) ∈ H1Dom Ω`, the
tuple
```
  (compAmb U)(y) = (u(I y), (DI(y)ᵀ g(I y))₀, (DI(y)ᵀ g(I y))₁, (DI(y)ᵀ g(I y))₂)
```
lies in `H1Dom Ω'` (the chain rule in weak form, `compAmb_mem_H1Dom`).

* **`contDiff_comp_kelvin`**: `φ ∘ I` is `C²` on all of `ℝ³` for a compactly supported `C²` `φ`
  (it vanishes near `a`).
* **`quasiMeasurePreserving_kelvin`**: `I` is quasi-measure-preserving from `μDom (I⁻¹ S)` to
  `μDom S`, so `f ∘ I` is a.e.-well defined.
* **`inner_compAmb_eq`**: change of variables at the level of `L²` inner products,
  `⟪compAmb U, Φ⟫_{Ω'} = ⟪U, W⟫_Ω` for `W = J · pushJet (Φ ∘ I) (I ·)` (the adjoint transport).
* **`piola_ae`**: the Piola identity `div_x (J(x) DI(I x) e_j φ(I x)) = J(x) (∂_j φ)(I x)`, a.e.,
  proved distributionally (change of variables + integration by parts on `ℝ³`), without second
  derivatives of `I`.
* **`compAmb_mem_H1Dom`**: the main result.

The Piola identity is the reason the pulled-back test for the value slot is only needed as a
continuous function: the `C²` tests of `H1Dom Ω` are the fields `J · φ(I ·) · DI(I ·) e_j`, which
are `C²`, while `(∂_j φ) ∘ I` (only `C¹`) multiplies `u` alone.

Plan of the whole rung: `/mnt/project-files/board-1215-sidework/AH80-spherical-kelvin/r7c-r5/`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kAmp kelvin_kelvin kelvin_ne norm_kelvin_sub contDiffAt_kelvin contDiffAt_kAmp
    kelvinD fderiv_kelvin_apply)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D
  (kelvin_center kelvin_eq_inversion measurable_kelvin)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D
  (setIntegral_kelvin_preimage_smul measurableSet_kelvin_preimage)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — Smoothness of pull-backs -/

section Smooth

variable {a : E3} {R : ℝ}

/-- A function `C²` off `a` that vanishes near `a` is `C²` on all of `ℝ³`. -/
theorem contDiff_of_eventually_zero {n : WithTop ℕ∞} {f : E3 → ℝ}
    (hoff : ∀ x, x ≠ a → ContDiffAt ℝ n f x) (hev : f =ᶠ[𝓝 a] fun _ => 0) : ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = a
  · subst hx; exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact hoff x hx

/-- A compactly supported `φ` with `φ a = 0`, composed with the inversion, vanishes near `a`:
`I` sends a small punctured ball around `a` outside any bounded set. -/
theorem comp_kelvin_eventually_zero (hR : R ≠ 0) {φ : E3 → ℝ} (hφc : HasCompactSupport φ)
    (hφa : φ a = 0) : (fun x => φ (kelvin a R x)) =ᶠ[𝓝 a] fun _ => 0 := by
  obtain ⟨M, hM⟩ := hφc.isCompact.isBounded.subset_closedBall a
  set M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  filter_upwards [Metric.ball_mem_nhds a (show 0 < R ^ 2 / M' by positivity)] with y hy
  by_cases hya : y = a
  · subst hya; simpa [kelvin_center] using hφa
  · have hpos : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hfar : M' < ‖kelvin a R y - a‖ := by
      rw [norm_kelvin_sub hya, lt_div_iff₀ hpos]
      rwa [lt_div_iff₀ hM', mul_comm] at hy
    have hnot : kelvin a R y ∉ tsupport φ := fun hm => by
      have := hM hm
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      have : M ≤ max M 0 := le_max_left _ _
      linarith
    exact image_eq_zero_of_notMem_tsupport hnot

/-- A compactly supported `C²` function with `φ a = 0`, composed with the inversion, is `C²` on
all of `ℝ³`. -/
theorem contDiff_comp_kelvin (hR : R ≠ 0) {n : WithTop ℕ∞} {φ : E3 → ℝ} (hφ : ContDiff ℝ n φ)
    (hφc : HasCompactSupport φ) (hφa : φ a = 0) :
    ContDiff ℝ n (fun x => φ (kelvin a R x)) :=
  contDiff_of_eventually_zero (fun x hx => hφ.contDiffAt.comp x (contDiffAt_kelvin R hx))
    (comp_kelvin_eventually_zero hR hφc hφa)

/-- A weight smooth off `a` times `φ ∘ I` is smooth on all of `ℝ³`. -/
theorem contDiff_mul_comp_kelvin (hR : R ≠ 0) {n : WithTop ℕ∞} {w φ : E3 → ℝ}
    (hw : ∀ x, x ≠ a → ContDiffAt ℝ n w x) (hφ : ContDiff ℝ n φ) (hφc : HasCompactSupport φ)
    (hφa : φ a = 0) : ContDiff ℝ n (fun x => w x * φ (kelvin a R x)) := by
  refine contDiff_of_eventually_zero (fun x hx => (hw x hx).mul
    (hφ.contDiffAt.comp x (contDiffAt_kelvin R hx))) ?_
  filter_upwards [comp_kelvin_eventually_zero hR hφc hφa] with y hy
  rw [hy, mul_zero]

/-- The inversion of a compact set avoiding `a` is a compact set avoiding `a`. -/
theorem isCompact_kelvin_image {K : Set E3} (hK : IsCompact K) (haK : a ∉ K) :
    IsCompact (kelvin a R '' K) :=
  hK.image_of_continuousOn fun x hx =>
    (contDiffAt_kelvin (n := 0) R (by rintro rfl; exact haK hx)).continuousAt.continuousWithinAt

/-- Away from the inversion image of `tsupport φ`, `φ ∘ I` vanishes (given `φ a = 0`). -/
theorem comp_kelvin_eq_zero_of_notMem (hR : R ≠ 0) {φ : E3 → ℝ} (hφa : φ a = 0) {x : E3}
    (hx : x ∉ kelvin a R '' tsupport φ) : φ (kelvin a R x) = 0 := by
  by_cases hxa : x = a
  · subst hxa; rw [kelvin_center]; exact hφa
  · refine image_eq_zero_of_notMem_tsupport fun hm => hx ⟨kelvin a R x, hm, ?_⟩
    exact kelvin_kelvin hR hxa

/-- A function that vanishes wherever `φ ∘ I` does, and outside the inversion image of the compact
`tsupport φ` (which avoids `a`), has compact support inside that image. -/
theorem tsupport_subset_kelvin_image (hR : R ≠ 0) {φ f : E3 → ℝ} (hφc : HasCompactSupport φ)
    (haφ : a ∉ tsupport φ) (hf : ∀ x, φ (kelvin a R x) = 0 → f x = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ kelvin a R '' tsupport φ := by
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport haφ
  have hK := isCompact_kelvin_image (R := R) hφc haφ
  have hz : ∀ x ∉ kelvin a R '' tsupport φ, f x = 0 := fun x hx =>
    hf x (comp_kelvin_eq_zero_of_notMem hR hφa hx)
  refine ⟨HasCompactSupport.intro hK hz, closure_minimal ?_ hK.isClosed⟩
  intro x hx
  by_contra h
  exact hx (hz x h)

end Smooth

/-! ## Section 2 — The inversion is quasi-measure-preserving -/

section QMP

variable {a : E3} {R : ℝ}

/-- The inversion preimage of a null set is null. -/
theorem volume_kelvin_preimage_eq_zero (hR : R ≠ 0) {T : Set E3} (hT : volume T = 0) :
    volume (kelvin a R ⁻¹' T) = 0 := by
  have hsub : kelvin a R ⁻¹' T ⊆ insert a (kelvin a R '' (T \ {a})) := by
    intro y hy
    by_cases hya : y = a
    · exact Or.inl hya
    · refine Or.inr ⟨kelvin a R y, ⟨hy, kelvin_ne hR hya⟩, kelvin_kelvin hR hya⟩
  have hdiff : DifferentiableOn ℝ (kelvin a R) (T \ {a}) := fun x hx =>
    ((contDiffAt_kelvin (n := 1) R hx.2).differentiableAt one_ne_zero).differentiableWithinAt
  have himg : volume (kelvin a R '' (T \ {a})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
      (measure_mono_null Set.sdiff_subset hT)
  refine measure_mono_null hsub ?_
  rw [Set.insert_eq]
  exact measure_union_null (measure_singleton a) himg

/-- `I : (I⁻¹ S, dx) → (S, dx)` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_kelvin (hR : R ≠ 0) {S : Set E3} (_hS : MeasurableSet S) :
    QuasiMeasurePreserving (kelvin a R) (μDom (kelvin a R ⁻¹' S)) (μDom S) := by
  refine ⟨(measurable_kelvin a R).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_kelvin a R) hs,
    Measure.restrict_apply (measurable_kelvin a R hs), ← Set.preimage_inter]
  rw [Measure.restrict_apply hs] at h0
  exact volume_kelvin_preimage_eq_zero hR h0

/-- `I⁻¹ (I⁻¹ Ω) = Ω` when `a ∉ Ω`. -/
theorem kelvin_preimage_preimage (hR : R ≠ 0) {Ω : Set E3} (haΩ : a ∉ Ω) :
    kelvin a R ⁻¹' (kelvin a R ⁻¹' Ω) = Ω := by
  ext x
  simp only [Set.mem_preimage]
  by_cases hxa : x = a
  · subst hxa; simp only [kelvin_center]
  · rw [kelvin_kelvin hR hxa]

/-- `a ∉ I⁻¹ Ω` when `a ∉ Ω`. -/
theorem notMem_kelvin_preimage {Ω : Set E3} (haΩ : a ∉ Ω) : a ∉ kelvin a R ⁻¹' Ω := by
  simpa [Set.mem_preimage, kelvin_center] using haΩ

end QMP

/-! ## Section 3 — Pull-back and push-forward of jets -/

section Jets

variable (a : E3) (R : ℝ)

/-- Chain rule on jets: `(v₀, g) ↦ (v₀, DI(y)ᵀ g)`, i.e. component `j + 1` is
`∑ᵢ gᵢ (DI(y) eⱼ)ᵢ`. -/
def pullJet (v : EuclideanSpace ℝ (Fin 4)) (y : E3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (v 0) (fun j : Fin 3 =>
    ∑ i : Fin 3, v i.succ * (kelvinD a R y (EuclideanSpace.single j 1)) i) k)

/-- The adjoint of `pullJet`: component `i + 1` is `∑ⱼ wⱼ₊₁ (DI(y) eⱼ)ᵢ`. -/
def pushJet (w : EuclideanSpace ℝ (Fin 4)) (y : E3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (w 0) (fun i : Fin 3 =>
    ∑ j : Fin 3, w j.succ * (kelvinD a R y (EuclideanSpace.single j 1)) i) k)

theorem inner_pullJet (v w : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    ⟪pullJet a R v y, w⟫ = ⟪v, pushJet a R w y⟫ := by
  simp only [pullJet, pushJet, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_zero]
  ring

end Jets

/-! ## Section 4 — Bounds -/

section Bounds

variable {a : E3} {R : ℝ}

theorem norm_kelvinD_le (y h : E3) : ‖kelvinD a R y h‖ ≤ 3 * R ^ 2 * kAmp a y ^ 2 * ‖h‖ := by
  have hk : 0 ≤ kAmp a y := inv_nonneg.2 (norm_nonneg _)
  have hk2 : kAmp a y ^ 2 * ‖y - a‖ ^ 2 ≤ 1 := by
    by_cases hya : y = a
    · subst hya; simp
    · have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
      simp only [kAmp]; rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  have hin : |⟪y - a, h⟫| ≤ ‖y - a‖ * ‖h‖ := abs_real_inner_le_norm _ _
  unfold kelvinD
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R ^ 2 *
      kAmp a y ^ 4)]
  have h1 : 2 * R ^ 2 * kAmp a y ^ 4 * |⟪y - a, h⟫| * ‖y - a‖ ≤
      2 * R ^ 2 * kAmp a y ^ 2 * ‖h‖ := by
    have : kAmp a y ^ 4 * |⟪y - a, h⟫| * ‖y - a‖ ≤ kAmp a y ^ 2 * ‖h‖ := by
      calc kAmp a y ^ 4 * |⟪y - a, h⟫| * ‖y - a‖
          ≤ kAmp a y ^ 4 * (‖y - a‖ * ‖h‖) * ‖y - a‖ := by gcongr
        _ = kAmp a y ^ 2 * ‖h‖ * (kAmp a y ^ 2 * ‖y - a‖ ^ 2) := by ring
        _ ≤ kAmp a y ^ 2 * ‖h‖ * 1 := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg R]
  nlinarith [sq_nonneg R, norm_nonneg h, sq_nonneg (kAmp a y)]

/-- `‖pullJet v y‖ ≤ (1 + 27 R⁴ ρ(y)⁴) ‖v‖`. -/
theorem norm_pullJet_le (v : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    ‖pullJet a R v y‖ ≤ (1 + 27 * (R ^ 2 * kAmp a y ^ 2) ^ 2) * ‖v‖ := by
  set c : ℝ := 3 * R ^ 2 * kAmp a y ^ 2
  have hc : ∀ j : Fin 3, ∑ i : Fin 3, ((kelvinD a R y (EuclideanSpace.single j 1)) i) ^ 2 ≤
      c ^ 2 := fun j => by
    have h := norm_kelvinD_le (a := a) (R := R) y (EuclideanSpace.single j 1)
    have h1 : ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ = 1 := by simp
    rw [h1, mul_one] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + ∑ i : Fin 3, v i.succ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp
  have hp : ‖pullJet a R v y‖ ^ 2 = v 0 ^ 2 + ∑ j : Fin 3,
      (∑ i : Fin 3, v i.succ * (kelvinD a R y (EuclideanSpace.single j 1)) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [pullJet]
  have hCS : ∀ j : Fin 3,
      (∑ i : Fin 3, v i.succ * (kelvinD a R y (EuclideanSpace.single j 1)) i) ^ 2 ≤
        (∑ i : Fin 3, v i.succ ^ 2) * c ^ 2 := fun j =>
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (hc j) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum : ‖pullJet a R v y‖ ^ 2 ≤ (1 + 3 * c ^ 2) * ‖v‖ ^ 2 := by
    rw [hp, hv]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hCS j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    have h0 : 0 ≤ ∑ i : Fin 3, v i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (v 0), sq_nonneg c]
  have hC : 1 + 3 * c ^ 2 = 1 + 27 * (R ^ 2 * kAmp a y ^ 2) ^ 2 := by simp only [c]; ring
  rw [hC] at hsum
  set C : ℝ := 1 + 27 * (R ^ 2 * kAmp a y ^ 2) ^ 2
  have hC1 : 1 ≤ C := by simp only [C]; nlinarith [sq_nonneg (R ^ 2 * kAmp a y ^ 2)]
  have : ‖pullJet a R v y‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg ‖v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

end Bounds

/-! ## Section 5 — The pull-back on `L²(Ω; ℝ⁴)` -/

section Comp

variable {a : E3} {R : ℝ} {Ω : Set E3}

theorem measurable_kelvinD (h : E3) : Measurable fun y => kelvinD a R y h := by
  unfold kelvinD kAmp; fun_prop

theorem measurable_pullJet :
    Measurable fun p : EuclideanSpace ℝ (Fin 4) × E3 => pullJet a R p.1 p.2 := by
  unfold pullJet
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun k => ?_)
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cases_zero]
    exact (EuclideanSpace.proj (0 : Fin 4)).continuous.measurable.comp measurable_fst
  · simp only [Fin.cases_succ]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((EuclideanSpace.proj i.succ).continuous.measurable.comp measurable_fst).mul
      ((EuclideanSpace.proj i).continuous.measurable.comp
        ((measurable_kelvinD (EuclideanSpace.single j 1)).comp measurable_snd))

theorem pullJet_add (v w : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    pullJet a R (v + w) y = pullJet a R v y + pullJet a R w y := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [pullJet]
  · simp only [pullJet, PiLp.add_apply, WithLp.ofLp_toLp, Fin.cases_succ, PiLp.toLp_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem pullJet_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    pullJet a R (c • v) y = c • pullJet a R v y := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [pullJet]
  · simp only [pullJet, PiLp.smul_apply, WithLp.ofLp_toLp, Fin.cases_succ, PiLp.toLp_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- `‖F‖² = ∫ ‖F‖²` in `L²`. -/
theorem norm_sq_L2_eq_integral {μ : Measure E3} (F : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

/-- Points of `I⁻¹ Ω` are not `a`, and `ρ(y) = ‖I y - a‖ / R²` there. -/
theorem kAmp_eq_of_ne (hR : R ≠ 0) {y : E3} (hya : y ≠ a) :
    kAmp a y = ‖kelvin a R y - a‖ / R ^ 2 := by
  have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
  rw [norm_kelvin_sub hya, kAmp]
  field_simp

variable {d D : ℝ}

theorem ne_of_mem_of_dist (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) {x : E3} (hx : x ∈ Ω) :
    x ≠ a := by
  rintro rfl; have := hdΩ x hx; simp at this; linarith

theorem notMem_of_dist (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) : a ∉ Ω := fun h =>
  ne_of_mem_of_dist hd hdΩ h rfl

/-- On `I⁻¹ Ω`, `R² ρ² ≤ D² / R²`. -/
theorem sq_kAmp_le (hR : R ≠ 0) (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖)
    (hDΩ : ∀ x ∈ Ω, ‖x - a‖ ≤ D) {y : E3} (hy : y ∈ kelvin a R ⁻¹' Ω) :
    R ^ 2 * kAmp a y ^ 2 ≤ D ^ 2 / R ^ 2 := by
  have hya : y ≠ a := fun h => notMem_of_dist hd hdΩ (by rw [h] at hy; simpa [kelvin_center] using hy)
  rw [kAmp_eq_of_ne hR hya]
  have h0 := norm_nonneg (kelvin a R y - a)
  have h1 := hDΩ _ hy
  have hR2 : 0 < R ^ 2 := by positivity
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hR2]
  have : ‖kelvin a R y - a‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith

/-- The pulled-back jet field. -/
def compFun (a : E3) (R : ℝ) {Ω : Set E3} (U : H1DomAmbient Ω) (y : E3) :
    EuclideanSpace ℝ (Fin 4) :=
  pullJet a R (U (kelvin a R y)) y

theorem aestronglyMeasurable_comp_kelvin (hR : R ≠ 0) (hΩ : MeasurableSet Ω)
    (U : H1DomAmbient Ω) :
    AEStronglyMeasurable (fun y => U (kelvin a R y)) (μDom (kelvin a R ⁻¹' Ω)) :=
  (Lp.aestronglyMeasurable U).comp_quasiMeasurePreserving (quasiMeasurePreserving_kelvin hR hΩ)

theorem aestronglyMeasurable_compFun (hR : R ≠ 0) (hΩ : MeasurableSet Ω) (U : H1DomAmbient Ω) :
    AEStronglyMeasurable (compFun a R U) (μDom (kelvin a R ⁻¹' Ω)) :=
  (measurable_pullJet.comp_aemeasurable
    ((aestronglyMeasurable_comp_kelvin hR hΩ U).aemeasurable.prodMk
      aemeasurable_id)).aestronglyMeasurable

/-- `∫_{I⁻¹Ω} ‖U ∘ I‖² = ∫_Ω J ‖U‖²`, and the integrand is integrable. -/
theorem integrable_norm_sq_comp_kelvin (hR : R ≠ 0) (hΩ : MeasurableSet Ω) (hd : 0 < d)
    (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) (U : H1DomAmbient Ω) :
    IntegrableOn (fun y => ‖U (kelvin a R y)‖ ^ 2) (kelvin a R ⁻¹' Ω) ∧
      ∫ y in kelvin a R ⁻¹' Ω, ‖U (kelvin a R y)‖ ^ 2 =
        ∫ x in Ω, (R / ‖x - a‖) ^ 6 * ‖U x‖ ^ 2 := by
  have haΩ := notMem_of_dist hd hdΩ
  have hpt : ∀ x ∈ Ω, (R / ‖x - a‖) ^ 6 • ‖U (kelvin a R (kelvin a R x))‖ ^ 2 =
      (R / ‖x - a‖) ^ 6 * ‖U x‖ ^ 2 := fun x hx => by
    rw [kelvin_kelvin hR (ne_of_mem_of_dist hd hdΩ hx), smul_eq_mul]
  have hU2 : Integrable (fun x => ‖U x‖ ^ 2) (μDom Ω) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).1 (Lp.memLp U)
  have hJ : Integrable (fun x => (R / ‖x - a‖) ^ 6 * ‖U x‖ ^ 2) (μDom Ω) := by
    refine hU2.bdd_mul (c := (|R| / d) ^ 6) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    have hn : 0 < ‖x - a‖ := hd.trans_le (hdΩ x hx)
    rw [Real.norm_eq_abs, abs_pow, abs_div, abs_norm]
    gcongr
    exact hdΩ x hx
  constructor
  · rw [MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D.integrableOn_kelvin_preimage_iff
      hΩ haΩ hR]
    exact hJ.congr_fun (fun x hx => (hpt x hx).symm) hΩ |>.congr (by rfl)
  · rw [setIntegral_kelvin_preimage_smul hΩ haΩ hR]
    exact setIntegral_congr_fun hΩ hpt

theorem memLp_comp_kelvin (hR : R ≠ 0) (hΩ : MeasurableSet Ω) (hd : 0 < d)
    (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) (U : H1DomAmbient Ω) :
    MemLp (fun y => U (kelvin a R y)) 2 (μDom (kelvin a R ⁻¹' Ω)) :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_comp_kelvin hR hΩ U)).2
    (integrable_norm_sq_comp_kelvin hR hΩ hd hdΩ U).1

theorem memLp_compFun (hR : R ≠ 0) (hΩ : MeasurableSet Ω) (hd : 0 < d)
    (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) (hDΩ : ∀ x ∈ Ω, ‖x - a‖ ≤ D) (U : H1DomAmbient Ω) :
    MemLp (compFun a R U) 2 (μDom (kelvin a R ⁻¹' Ω)) := by
  refine ((memLp_comp_kelvin hR hΩ hd hdΩ U).const_smul (1 + 27 * (D ^ 2 / R ^ 2) ^ 2)).of_le
    (aestronglyMeasurable_compFun hR hΩ U) ?_
  filter_upwards [ae_restrict_mem (measurableSet_kelvin_preimage hΩ a R)] with y hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (norm_pullJet_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h := sq_kAmp_le hR hd hdΩ hDΩ hy
  have h0 : 0 ≤ R ^ 2 * kAmp a y ^ 2 := by positivity
  gcongr

end Comp

/-! ## Section 6 — The Piola identity -/

section Piola

variable {a : E3} {R : ℝ}

theorem contDiffAt_jac {n : WithTop ℕ∞} {x : E3} (hx : x ≠ a) :
    ContDiffAt ℝ n (fun y : E3 => (R / ‖y - a‖) ^ 6) x := by
  have h0 : x - a ≠ 0 := sub_ne_zero.2 hx
  exact (contDiffAt_const.div ((contDiffAt_norm ℝ h0).comp x (contDiffAt_id.sub contDiffAt_const))
    (norm_ne_zero_iff.2 h0)).pow 6

theorem contDiffAt_kelvinD {n : WithTop ℕ∞} {y : E3} (hy : y ≠ a) (h : E3) :
    ContDiffAt ℝ n (fun z => kelvinD a R z h) y := by
  unfold kelvinD
  exact ((contDiffAt_const.mul ((contDiffAt_kAmp hy).pow 2)).smul contDiffAt_const).sub
    (((contDiffAt_const.mul ((contDiffAt_kAmp hy).pow 4)).mul
      ((contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const)).smul
      (contDiffAt_id.sub contDiffAt_const))

/-- The weight of the pulled-back test: `J(x) (DI(I x) eⱼ)ᵢ`. -/
def piolaWeight (a : E3) (R : ℝ) (j i : Fin 3) (x : E3) : ℝ :=
  (R / ‖x - a‖) ^ 6 * (kelvinD a R (kelvin a R x) (EuclideanSpace.single j 1)) i

theorem contDiffAt_piolaWeight (hR : R ≠ 0) {n : WithTop ℕ∞} (j i : Fin 3) {x : E3}
    (hx : x ≠ a) : ContDiffAt ℝ n (piolaWeight a R j i) x := by
  unfold piolaWeight
  refine (contDiffAt_jac hx).mul ?_
  exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp x
    ((contDiffAt_kelvinD (kelvin_ne hR hx) _).comp x (contDiffAt_kelvin R hx))

/-- The pulled-back test field, component `i`: `J(x) (DI(I x) eⱼ)ᵢ φ(I x)`. -/
def piolaField (a : E3) (R : ℝ) (φ : E3 → ℝ) (j i : Fin 3) (x : E3) : ℝ :=
  piolaWeight a R j i x * φ (kelvin a R x)

theorem contDiff_piolaField (hR : R ≠ 0) {n : WithTop ℕ∞} {φ : E3 → ℝ} (hφ : ContDiff ℝ n φ)
    (hφc : HasCompactSupport φ) (hφa : φ a = 0) (j i : Fin 3) :
    ContDiff ℝ n (piolaField a R φ j i) :=
  contDiff_mul_comp_kelvin hR (fun _ hx => contDiffAt_piolaWeight hR j i hx) hφ hφc hφa

theorem piolaField_support (hR : R ≠ 0) {φ : E3 → ℝ} (hφc : HasCompactSupport φ)
    (haφ : a ∉ tsupport φ) (j i : Fin 3) :
    HasCompactSupport (piolaField a R φ j i) ∧
      tsupport (piolaField a R φ j i) ⊆ kelvin a R '' tsupport φ :=
  tsupport_subset_kelvin_image hR hφc haφ fun x hx => by simp [piolaField, hx]

/-- `L v = ∑ᵢ vᵢ L eᵢ`. -/
theorem clm_apply_eq_sum (L : E3 →L[ℝ] ℝ) (v : E3) :
    L v = ∑ i : Fin 3, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, map_smul, smul_eq_mul]

/-- Chain rule for `w ∘ I` in coordinates. -/
theorem gradVec_comp_kelvin {w : E3 → ℝ} (hw : ContDiff ℝ 1 w) {y : E3} (hy : y ≠ a)
    (j : Fin 3) :
    gradVec (fun x => w (kelvin a R x)) y j =
      ∑ i : Fin 3, gradVec w (kelvin a R y) i *
        (kelvinD a R y (EuclideanSpace.single j 1)) i := by
  have hK : DifferentiableAt ℝ (kelvin a R) y :=
    (contDiffAt_kelvin (n := 1) R hy).differentiableAt one_ne_zero
  have hW : DifferentiableAt ℝ w (kelvin a R y) := (hw.differentiable one_ne_zero) _
  change fderiv ℝ (w ∘ kelvin a R) y (EuclideanSpace.single j 1) = _
  rw [fderiv_comp y hW hK, ContinuousLinearMap.comp_apply, fderiv_kelvin_apply R hy,
    clm_apply_eq_sum]
  simp only [gradVec]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `J(y) J(I y) = 1`. -/
theorem jac_mul_jac_kelvin (hR : R ≠ 0) {y : E3} (hy : y ≠ a) :
    (R / ‖y - a‖) ^ 6 * (R / ‖kelvin a R y - a‖) ^ 6 = 1 := by
  have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [norm_kelvin_sub hy, ← mul_pow]
  have : R / ‖y - a‖ * (R / (R ^ 2 / ‖y - a‖)) = 1 := by field_simp
  rw [this, one_pow]

theorem ae_ne (a : E3) : ∀ᵐ x ∂(volume : Measure E3), x ≠ a :=
  measure_eq_zero_iff_ae_notMem.1 (measure_singleton a)

/-- **Piola identity**, distributional form: for a smooth compactly supported `w` vanishing near
`a`, `∫ w · (div B - A) = 0`, where `Bᵢ = piolaField φ j i` and `A = J · (∂ⱼφ) ∘ I`. -/
theorem integral_piola_eq (hR : R ≠ 0) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (haφ : a ∉ tsupport φ) (j : Fin 3) {w : E3 → ℝ}
    (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) (hwa : w a = 0) :
    ∫ x, w x * ((R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) =
      ∫ x, w x * ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i := by
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  set wI : E3 → ℝ := fun x => w (kelvin a R x) with hwI_def
  have hwI : ContDiff ℝ 2 wI := contDiff_comp_kelvin hR hw hwc hwa
  have hwI1 : ContDiff ℝ 1 wI := hwI.of_le (by norm_num)
  have hB : ∀ i, ContDiff ℝ 2 (piolaField a R φ j i) := fun i =>
    contDiff_piolaField hR hφ hφc hφa j i
  have hBc : ∀ i, HasCompactSupport (piolaField a R φ j i) := fun i =>
    (piolaField_support hR hφc haφ j i).1
  -- Step 1: change of variables in the left side
  have step1 : ∫ x, w x * ((R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) =
      ∫ y, wI y * gradVec φ y j := by
    rw [MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D.integral_kelvin_rad a hR]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne a] with y hy
    rw [kelvin_kelvin hR hy]
    have := jac_mul_jac_kelvin hR hy
    simp only [wI]
    linear_combination (w (kelvin a R y) * gradVec φ y j) * this
  -- Step 2: integration by parts on ℝ³
  have hdφ : Continuous fun y => gradVec φ y j :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1 hφ1 j
  have hdwI : Continuous fun y => gradVec wI y j :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1 hwI1 j
  have hcdφ : HasCompactSupport fun y => gradVec φ y j :=
    (hφc.fderiv ℝ).comp_left (g := fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single j 1))
      (by simp)
  have step2 : ∫ y, wI y * gradVec φ y j = -∫ y, gradVec wI y j * φ y := by
    have i1 : Integrable (fun y => fderiv ℝ wI y (EuclideanSpace.single j 1) * φ y) :=
      (hdwI.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have i2 : Integrable (fun y => wI y * fderiv ℝ φ y (EuclideanSpace.single j 1)) :=
      (hwI.continuous.mul hdφ).integrable_of_hasCompactSupport hcdφ.mul_left
    have i3 : Integrable (fun y => wI y * φ y) :=
      (hwI.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
      (fun x _ => hwI1.differentiable one_ne_zero x) (fun x _ => hφ1.differentiable one_ne_zero x)
  -- Step 3+4: chain rule, change of variables back
  have step3 : ∫ y, gradVec wI y j * φ y =
      ∫ x, ∑ i : Fin 3, gradVec w x i * piolaField a R φ j i x := by
    have h3a : ∫ y, gradVec wI y j * φ y = ∫ y, (∑ i : Fin 3, gradVec w (kelvin a R y) i *
        (kelvinD a R y (EuclideanSpace.single j 1)) i) * φ y := by
      refine integral_congr_ae ?_
      filter_upwards [ae_ne a] with y hy
      rw [gradVec_comp_kelvin hw1 hy j]
    rw [h3a, MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D.integral_kelvin_rad a hR]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne a] with x hx
    rw [kelvin_kelvin hR hx, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [piolaField, piolaWeight]
    ring
  -- Step 5: integration by parts in each slot
  have hdw : ∀ i, Continuous fun x => gradVec w x i := fun i =>
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1 hw1 i
  have hdB : ∀ i, Continuous fun x => gradVec (piolaField a R φ j i) x i := fun i =>
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
      ((hB i).of_le (by norm_num)) i
  have step5 : ∀ i : Fin 3, ∫ x, gradVec w x i * piolaField a R φ j i x =
      -∫ x, w x * gradVec (piolaField a R φ j i) x i := fun i => by
    have hcdB : HasCompactSupport fun x => gradVec (piolaField a R φ j i) x i :=
      ((hBc i).fderiv ℝ).comp_left (g := fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
        (by simp)
    have i1 : Integrable (fun x => fderiv ℝ w x (EuclideanSpace.single i 1) *
        piolaField a R φ j i x) :=
      ((hdw i).mul (hB i).continuous).integrable_of_hasCompactSupport (hBc i).mul_left
    have i2 : Integrable (fun x => w x * fderiv ℝ (piolaField a R φ j i) x
        (EuclideanSpace.single i 1)) :=
      (hw.continuous.mul (hdB i)).integrable_of_hasCompactSupport hcdB.mul_left
    have i3 : Integrable (fun x => w x * piolaField a R φ j i x) :=
      (hw.continuous.mul (hB i).continuous).integrable_of_hasCompactSupport (hBc i).mul_left
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
      (fun x _ => hw1.differentiable one_ne_zero x)
      (fun x _ => ((hB i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x)
    change ∫ x, w x * gradVec (piolaField a R φ j i) x i =
      -∫ x, gradVec w x i * piolaField a R φ j i x at this
    linarith
  have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => gradVec w x i * piolaField a R φ j i x) := fun i _ =>
    ((hdw i).mul (hB i).continuous).integrable_of_hasCompactSupport (hBc i).mul_left
  have hint2 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => w x * gradVec (piolaField a R φ j i) x i) := fun i _ =>
    (hw.continuous.mul (hdB i)).integrable_of_hasCompactSupport
      ((((hBc i).fderiv ℝ).comp_left (g := fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
        (by simp)).mul_left)
  rw [step1, step2, step3, integral_finsetSum _ hint1]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hint2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [step5 i]; ring

/-- **Piola identity**, a.e. form:
`∑ᵢ ∂ᵢ (J(x) (DI(I x) eⱼ)ᵢ φ(I x)) = J(x) (∂ⱼ φ)(I x)` for a.e. `x`. -/
theorem piola_ae (hR : R ≠ 0) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (haφ : a ∉ tsupport φ) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure E3), ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i =
      (R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j := by
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport haφ
  set F : E3 → ℝ := fun x => ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i -
    (R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j
  have hFc : ContinuousOn F {a}ᶜ := by
    intro x hx
    have hx' : x ≠ a := hx
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuous_finsetSum _ fun i _ =>
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
        ((contDiff_piolaField hR hφ hφc hφa j i).of_le (by norm_num)) i).continuousAt.sub ?_
    exact (contDiffAt_jac (n := 0) hx').continuousAt.mul
      ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
        (hφ.of_le (by norm_num)) j).continuousAt.comp
          (contDiffAt_kelvin (n := 0) R hx').continuousAt)
  have hzero := isOpen_compl_singleton.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hFc.locallyIntegrableOn (measurableSet_singleton a).compl) (fun g hg hgc hga => by
      have hga' : g a = 0 := image_eq_zero_of_notMem_tsupport fun h => hga h rfl
      have h := integral_piola_eq hR hφ hφc haφ j (hg.of_le (by simp)) hgc hga'
      have i1 : Integrable fun x => g x * ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i :=
        (hg.continuous.mul (continuous_finsetSum _ fun i _ =>
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
            ((contDiff_piolaField hR hφ hφc hφa j i).of_le (by norm_num)) i)).integrable_of_hasCompactSupport
          hgc.mul_right
      have i2 : Integrable fun x => g x * ((R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) := by
        have hc : Continuous fun x => g x * ((R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x = a
          · subst hx
            have hev : (fun y => g y * ((R / ‖y - x‖) ^ 6 * gradVec φ (kelvin x R y) j)) =ᶠ[𝓝 x]
                fun _ => 0 := by
              have : ∀ᶠ y in 𝓝 x, g y = 0 := by
                have : x ∉ tsupport g := fun h => hga h rfl
                exact (notMem_tsupport_iff_eventuallyEq.1 this)
              filter_upwards [this] with y hy; rw [hy, zero_mul]
            exact (continuousAt_const.congr hev.symm)
          · exact hg.continuous.continuousAt.mul ((contDiffAt_jac (n := 0) hx).continuousAt.mul
              ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
                (hφ.of_le (by norm_num)) j).continuousAt.comp
                  (contDiffAt_kelvin (n := 0) R hx).continuousAt))
        exact hc.integrable_of_hasCompactSupport hgc.mul_right
      simp only [F, smul_eq_mul, mul_sub]
      rw [integral_sub i1 i2, h, sub_self])
  filter_upwards [hzero, ae_ne a] with x hx hxa
  exact sub_eq_zero.1 (hx hxa)

end Piola

end MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D
