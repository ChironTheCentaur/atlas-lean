/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometovSimple3D

/-!
# Global stability of conformal boundary rigidity on the 3D cube (BR-GLOBAL-STAB-3D, G1)

Two smooth conformal metrics `g₁ = e^{2μ₁} I`, `g₂ = e^{2μ₂} I` on the cube `Q_L`, both simple
(non-trapping with calibrated chords), whose boundary distance functions differ by at most `η`
in sup norm, satisfy, with `a = e^{μ₁}`, `b = e^{μ₂}`,

  `∫_{Q_L} (a + b) (a - b)² ≤ (2 / √3) η (K₁ + K₂)`,

where `K_j = c⁻¹ m_j(univ)` is the total mass of the Santaló boundary measure of `g_j` divided by
the Santaló constant of the energy band (finite, proved here). There is no closeness assumption
between the two metrics and no derivative of the data: only `sup |d₁ - d₂|`.
Consequences: `∫ |a - b|³ ≤` the same bound, and `η = 0` gives Mukhometov rigidity back.

## The argument (Croke's proof of Mukhometov's theorem, with slack)
For a `g₁`-inflow chord of energy `E ∈ [3/4, 5/4]` and time `τ`, simplicity and the data bound
give `√E τ = d₁ ≤ d₂ + η ≤ len_{g₂} + η = √E ∫₀^τ e^{μ₂ - μ₁} + η`, so
`τ ≤ ∫₀^τ e^{μ₂ - μ₁} + (2/√3) η`. Integrating over the Santaló measure:
`∫ a³ ≤ ∫ b a² + (2/√3) η K₁`; symmetrically `∫ b³ ≤ ∫ a b² + (2/√3) η K₂`; add, using
`(a + b)(a - b)² = (a³ - b a²) + (b³ - a b²)`.

## Main results
* `santalo_le_of_pointwise_add`: the abstract Croke step with slack.
* `chord_le_add_of_dist_le`: the pointwise chord inequality with slack.
* `cross_sum_le`: the sum step.
* `santaloMass`, `santaloMass_ne_top`: the Santaló boundary mass is finite.
* `mukhometov_conformal_stability_3D`: abstract capstone (named Santaló hypotheses).
* `mukhometov_conformal_stability_3D_simple`: capstone for non-trapping metrics with calibrated
  chords, every hypothesis of the abstract form discharged.

Known mathematics in spirit (Croke's argument; Mukhometov and Beylkin's stability estimates use
derivatives of the data); this sup-norm form is formalized here.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D

open MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/-! ## Section 1: abstract Croke step with slack -/

section Abstract

variable {ι X : Type*} [MeasurableSpace ι]

/-- **Abstract Croke step with slack.** A Santaló identity for `1` and `f` and the pointwise
inequality `τ ≤ ∫₀^τ f + κ` give `c A ≤ c B + κ m(univ)`. -/
theorem santalo_le_of_pointwise_add {m : Measure ι} {τ : ι → ℝ} {γ : ι → ℝ → X} {c A B κ : ℝ≥0∞}
    {f : X → ℝ}
    (hone : ∫⁻ b, (∫⁻ _t in Ioo 0 (τ b), ENNReal.ofReal 1) ∂m = c * A)
    (hf : ∫⁻ b, (∫⁻ t in Ioo 0 (τ b), ENNReal.ofReal (f (γ b t))) ∂m = c * B)
    (hpt : ∀ᵐ b ∂m,
      ENNReal.ofReal (τ b) ≤ (∫⁻ t in Ioo 0 (τ b), ENNReal.ofReal (f (γ b t))) + κ) :
    c * A ≤ c * B + κ * m univ := by
  calc c * A = ∫⁻ b, (∫⁻ _t in Ioo 0 (τ b), ENNReal.ofReal 1) ∂m := hone.symm
    _ ≤ ∫⁻ b, ((∫⁻ t in Ioo 0 (τ b), ENNReal.ofReal (f (γ b t))) + κ) ∂m :=
        lintegral_mono_ae (hpt.mono fun b hb => by simpa [Real.volume_Ioo] using hb)
    _ = c * B + κ * m univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, hf]

/-- Dividing the slack form by `c`. -/
lemma le_add_of_mul_le_mul_add {c A B X : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (h : c * A ≤ c * B + X) : A ≤ B + c⁻¹ * X := by
  have h' : c⁻¹ * (c * A) ≤ c⁻¹ * (c * B + X) := by gcongr
  rwa [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul,
    one_mul] at h'

end Abstract

/-! ## Section 2: the chord inequality with slack -/

section Geometric

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

lemma one_le_two_div_sqrt_three_mul {E : ℝ} (hE : 3 / 4 ≤ E) :
    1 ≤ 2 / Real.sqrt 3 * Real.sqrt E := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 3 / 2 ≤ Real.sqrt E := by
    have h := Real.abs_le_sqrt (x := Real.sqrt 3 / 2) (y := E) (by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith)
    rwa [abs_of_nonneg (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ h3]
  linarith

/-- **Pointwise chord inequality with slack.** For a minimizing inflow chord of `g₁ = e^{2μ} I`
and a conformal metric `g₂ = e^{2ν} I` whose boundary distances are at least `d₁ - η`,
`τ ≤ ∫₀^τ e^{ν - μ}(x(t)) dt + (2/√3) η`. -/
theorem chord_le_add_of_dist_le (hd : 0 < d) {L : ℝ} (hLR : Real.sqrt d * (L / 2) ≤ R)
    (hmin : ChordsMinimize hμ hR L) (ν : Ed d → ℝ) (hν : Continuous ν) {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube d L), ∀ p' ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) (expConformalMetric μ) p p' ≤
        riemDist (closure (openCube d L)) (expConformalMetric ν) p p' + η)
    {τ : ℝ} {q : Phase d} (hq : IsInflowChord hμ hR L τ q) :
    ENNReal.ofReal τ ≤ (∫⁻ t in Ioo 0 τ,
      ENNReal.ofReal (Real.exp (ν (conformalGeodesicFlow hμ hR t q).1 -
        μ (conformalGeodesicFlow hμ hR t q).1))) + ENNReal.ofReal (2 / Real.sqrt 3 * η) := by
  have hball : ∀ t ∈ Icc 0 τ, ‖(conformalGeodesicFlow hμ hR t q).1‖ ≤ R := fun t ht =>
    (norm_le_of_mem_closure_openCube hd (hq.mem_closure hμ hR ht)).trans hLR
  set E := conformalEnergy μ q
  have hE0 : 0 < Real.sqrt E := Real.sqrt_pos.2 (by linarith [hq.energy.1])
  have hk := one_le_two_div_sqrt_three_mul hq.energy.1
  have hcont : Continuous fun t => Real.exp (ν (conformalGeodesicFlow hμ hR t q).1 -
      μ (conformalGeodesicFlow hμ hR t q).1) :=
    Real.continuous_exp.comp ((hν.comp (continuous_flow_fst hμ hR q)).sub
      ((hμ.continuous).comp (continuous_flow_fst hμ hR q)))
  have h1 := riemCurveLen_geodesicChord hμ hR μ hq.energy hq.nonneg hball
  simp only [sub_self, Real.exp_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at h1
  have h2 := riemCurveLen_geodesicChord hμ hR ν hq.energy hq.nonneg hball
  rw [intervalIntegral.integral_const_mul] at h2
  set I := ∫ t in 0..τ, Real.exp
      (ν (conformalGeodesicFlow hμ hR t q).1 - μ (conformalGeodesicFlow hμ hR t q).1) with hI
  have hchain : Real.sqrt E * τ ≤ Real.sqrt E * I + η := by
    calc Real.sqrt E * τ = τ * Real.sqrt E := mul_comm _ _
      _ = _ := h1.symm
      _ ≤ _ := hmin τ q hq
      _ ≤ _ := hdist _ hq.start _ hq.exit
      _ ≤ riemCurveLen (expConformalMetric ν) (geodesicChord hμ hR τ q) 0 1 + η := by
          gcongr; exact riemDist_le_riemCurveLen (hq.admissible hμ hR)
      _ = Real.sqrt E * I + η := by rw [h2]
  have hη' : η ≤ Real.sqrt E * (2 / Real.sqrt 3 * η) := by nlinarith
  have hle : τ ≤ I + 2 / Real.sqrt 3 * η :=
    le_of_mul_le_mul_left (by rw [mul_add]; linarith) hE0
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hq.nonneg fun _ _ => (Real.exp_pos _).le
  have hκ0 : 0 ≤ 2 / Real.sqrt 3 * η := by positivity
  rw [intervalIntegral.integral_of_le hq.nonneg] at hI
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← ofReal_integral_eq_lintegral_ofReal
    (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), ← hI, ← ENNReal.ofReal_add hI0 hκ0]
  exact ENNReal.ofReal_le_ofReal hle

end Geometric

/-! ## Section 3: one direction, and the sum step -/

section Cross

/-- One direction of the quantitative Croke argument:
`∫ a³ ≤ ∫ b a² + c⁻¹ ((2/√3) η m(univ))`, `a = e^{μ}`, `b = e^{ν}`. -/
theorem volume_le_cross_add {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hLR : Real.sqrt 3 * (L / 2) ≤ R) {τ : Phase 3 → ℝ} {m : Measure (Phase 3)}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hS : SantaloFormula hμ hR L τ m c)
    (hsupp : ∀ᵐ q ∂m, IsInflowChord hμ hR L (τ q) q) (hmin : ChordsMinimize hμ hR L)
    (ν : Ed 3 → ℝ) (hν : Continuous ν) {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' ≤
        riemDist (closure (openCube 3 L)) (expConformalMetric ν) p p' + η) :
    ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (μ x) ^ 3) ≤
      (∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (ν x) * Real.exp (μ x) ^ 2)) +
        c⁻¹ * (ENNReal.ofReal (2 / Real.sqrt 3 * η) * m univ) := by
  have hone := hS (fun _ => 1) continuous_const fun _ => zero_le_one
  have hf := hS (fun x => Real.exp (ν x - μ x))
    (Real.continuous_exp.comp (hν.sub hμ.continuous)) fun _ => (Real.exp_pos _).le
  have hw1 : ∀ x, (1 : ℝ) * Real.exp (((3 : ℕ) : ℝ) * μ x) = Real.exp (μ x) ^ 3 := fun x => by
    rw [one_mul, Real.exp_nat_mul]
  have hw2 : ∀ x, Real.exp (ν x - μ x) * Real.exp (((3 : ℕ) : ℝ) * μ x) =
      Real.exp (ν x) * Real.exp (μ x) ^ 2 := fun x => by
    rw [Real.exp_nat_mul, Real.exp_sub]
    field_simp
  simp_rw [hw1] at hone
  simp_rw [hw2] at hf
  exact le_add_of_mul_le_mul_add hc0 hctop (santalo_le_of_pointwise_add hone hf
    (hsupp.mono fun q hq =>
      chord_le_add_of_dist_le hμ hR (by norm_num) hLR hmin ν hν hη hdist hq))

variable {d : ℕ}

lemma real_le_add_of_lintegral_le_add {K : Set (Ed d)} (hKc : IsCompact (closure K))
    {g h : Ed d → ℝ} (hg : Continuous g) (hh : Continuous h) (hg0 : ∀ x, 0 ≤ g x)
    (hh0 : ∀ x, 0 ≤ h x) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hle : ∫⁻ x in K, ENNReal.ofReal (g x) ≤ (∫⁻ x in K, ENNReal.ofReal (h x)) + S) :
    ∫ x in K, g x ≤ (∫ x in K, h x) + S.toReal := by
  have hH0 : 0 ≤ ∫ x in K, h x := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => hh0 x)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_of_continuous hKc hg)
      (Eventually.of_forall hg0),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_of_continuous hKc hh)
      (Eventually.of_forall hh0), ← ENNReal.ofReal_toReal hS,
    ← ENNReal.ofReal_add hH0 ENNReal.toReal_nonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hH0 ENNReal.toReal_nonneg)).1 hle

/-- **Sum step.** For continuous positive `a`, `b` on a set `K` with compact closure,
`∫ a³ ≤ ∫ b a² + S₁` and `∫ b³ ≤ ∫ a b² + S₂` give `∫ (a + b)(a - b)² ≤ S₁ + S₂`. -/
theorem cross_sum_le {K : Set (Ed d)} (hKc : IsCompact (closure K)) {a b : Ed d → ℝ}
    (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ x, 0 < a x) (hb0 : ∀ x, 0 < b x)
    {S₁ S₂ : ℝ≥0∞} (hS₁ : S₁ ≠ ⊤) (hS₂ : S₂ ≠ ⊤)
    (h1 : ∫⁻ x in K, ENNReal.ofReal (a x ^ 3) ≤
      (∫⁻ x in K, ENNReal.ofReal (b x * a x ^ 2)) + S₁)
    (h2 : ∫⁻ x in K, ENNReal.ofReal (b x ^ 3) ≤
      (∫⁻ x in K, ENNReal.ofReal (a x * b x ^ 2)) + S₂) :
    ∫ x in K, (a x + b x) * (a x - b x) ^ 2 ≤ S₁.toReal + S₂.toReal := by
  have hI : ∀ {g : Ed d → ℝ}, Continuous g → IntegrableOn g K := fun hg =>
    integrableOn_of_continuous hKc hg
  have c1 : Continuous fun x => a x ^ 3 := by fun_prop
  have c2 : Continuous fun x => b x * a x ^ 2 := by fun_prop
  have c3 : Continuous fun x => b x ^ 3 := by fun_prop
  have c4 : Continuous fun x => a x * b x ^ 2 := by fun_prop
  have r1 := real_le_add_of_lintegral_le_add hKc c1 c2
    (fun x => (pow_pos (ha0 x) 3).le) (fun x => (mul_pos (hb0 x) (pow_pos (ha0 x) 2)).le) hS₁ h1
  have r2 := real_le_add_of_lintegral_le_add hKc c3 c4
    (fun x => (pow_pos (hb0 x) 3).le) (fun x => (mul_pos (ha0 x) (pow_pos (hb0 x) 2)).le) hS₂ h2
  have hsplit : ∫ x in K, (a x + b x) * (a x - b x) ^ 2 =
      (∫ x in K, a x ^ 3) - (∫ x in K, b x * a x ^ 2) +
        ((∫ x in K, b x ^ 3) - ∫ x in K, a x * b x ^ 2) := by
    have i5 : IntegrableOn (fun x => a x ^ 3 - b x * a x ^ 2) K := hI (by fun_prop)
    have i6 : IntegrableOn (fun x => b x ^ 3 - a x * b x ^ 2) K := hI (by fun_prop)
    rw [← integral_sub (hI c1) (hI c2), ← integral_sub (hI c3) (hI c4), ← integral_add i5 i6]
    exact integral_congr_ae (Eventually.of_forall fun x => cross_identity (a x) (b x))
  rw [hsplit]
  linarith

/-- The cube of the difference is controlled by the left side of the sum step. -/
lemma abs_sub_pow_three_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    |a - b| ^ 3 ≤ (a + b) * (a - b) ^ 2 := by
  rw [pow_succ, ← sq_abs (a - b), mul_comm]
  gcongr
  rw [abs_le]; constructor <;> linarith

end Cross

/-! ## Section 4: the abstract capstone -/

section Capstone

/-- Slack constant form: `c⁻¹ (κ m) = κ (c⁻¹ m)` and its `toReal`. -/
lemma toReal_slack {c M : ℝ≥0∞} {κ : ℝ} (hκ : 0 ≤ κ) :
    (c⁻¹ * (ENNReal.ofReal κ * M)).toReal = κ * (c⁻¹ * M).toReal := by
  rw [mul_left_comm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ]

lemma slack_ne_top {c M : ℝ≥0∞} (hc0 : c ≠ 0) (hM : M ≠ ⊤) (κ : ℝ) :
    c⁻¹ * (ENNReal.ofReal κ * M) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)

/-- **Global stability of Mukhometov's conformal rigidity on the 3D cube (abstract form).**
Let `g₁ = e^{2μ₁} I`, `g₂ = e^{2μ₂} I` satisfy the named Santaló hypotheses with finite boundary
masses, and let their boundary distances differ by at most `η`. Then, with `a = e^{μ₁}`,
`b = e^{μ₂}` and `K_j = (c_j⁻¹ m_j(univ)).toReal`,
`∫_{Q_L} (a + b)(a - b)² ≤ (2/√3) η (K₁ + K₂)`. -/
theorem mukhometov_conformal_stability_3D {μ₁ μ₂ : Ed 3 → ℝ} (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁)
    (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hLR : Real.sqrt 3 * (L / 2) ≤ R)
    {τ₁ τ₂ : Phase 3 → ℝ} {m₁ m₂ : Measure (Phase 3)} {c₁ c₂ : ℝ≥0∞}
    (hc₁ : c₁ ≠ 0) (hc₁' : c₁ ≠ ⊤) (hc₂ : c₂ ≠ 0) (hc₂' : c₂ ≠ ⊤)
    (hm₁ : m₁ univ ≠ ⊤) (hm₂ : m₂ univ ≠ ⊤)
    (hS₁ : SantaloFormula hμ₁ hR L τ₁ m₁ c₁) (hS₂ : SantaloFormula hμ₂ hR L τ₂ m₂ c₂)
    (hsupp₁ : ∀ᵐ q ∂m₁, IsInflowChord hμ₁ hR L (τ₁ q) q)
    (hsupp₂ : ∀ᵐ q ∂m₂, IsInflowChord hμ₂ hR L (τ₂ q) q)
    (hmin₁ : ChordsMinimize hμ₁ hR L) (hmin₂ : ChordsMinimize hμ₂ hR L)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (μ₁ x) + Real.exp (μ₂ x)) *
        (Real.exp (μ₁ x) - Real.exp (μ₂ x)) ^ 2 ≤
      2 / Real.sqrt 3 * η * ((c₁⁻¹ * m₁ univ).toReal + (c₂⁻¹ * m₂ univ).toReal) := by
  have hκ : 0 ≤ 2 / Real.sqrt 3 * η := by positivity
  have h1 := volume_le_cross_add hμ₁ hR hLR hc₁ hc₁' hS₁ hsupp₁ hmin₁ μ₂ hμ₂.continuous hη
    fun p hp p' hp' => by linarith [(abs_le.1 (hdist p hp p' hp')).2]
  have h2 := volume_le_cross_add hμ₂ hR hLR hc₂ hc₂' hS₂ hsupp₂ hmin₂ μ₁ hμ₁.continuous hη
    fun p hp p' hp' => by linarith [(abs_le.1 (hdist p hp p' hp')).1]
  have h := cross_sum_le (isCompact_closure_openCube 3 L)
    (Real.continuous_exp.comp hμ₁.continuous) (Real.continuous_exp.comp hμ₂.continuous)
    (fun x => Real.exp_pos _) (fun x => Real.exp_pos _)
    (slack_ne_top hc₁ hm₁ _) (slack_ne_top hc₂ hm₂ _) h1 h2
  rw [toReal_slack hκ, toReal_slack hκ] at h
  calc _ ≤ _ := h
    _ = _ := by ring

end Capstone

/-! ## Section 5: the Santaló boundary mass is finite -/

section Mass

variable {μ : Ed 3 → ℝ}

/-- The total mass of the Santaló boundary measure of `e^{2μ} I` on `Q_L`, energy band
`[3/4, 5/4]`, divided by the band constant (the constant `K` of the stability estimate). -/
noncomputable def santaloMass (μ : Ed 3 → ℝ) (L : ℝ) : ℝ :=
  ((bandConst 3)⁻¹ * santaloMeasure μ L (3 / 4) (5 / 4) univ).toReal

lemma santaloMass_nonneg (μ : Ed 3 → ℝ) (L : ℝ) : 0 ≤ santaloMass μ L := ENNReal.toReal_nonneg

/-- Points of a face slab lie in a fixed ball of phase space, given a lower bound on `μ` on the
faces. -/
lemma faceSlab_subset_closedBall {L M : ℝ} (hL : 0 < L)
    (hM : ∀ y ∈ closure (openCube 3 L), |μ y| ≤ M) (i : Fin 3) (s : Bool) :
    faceSlab (μ := μ) L (3 / 4) (5 / 4) i s ⊆
      closedBall (0 : Phase 3) (max (Real.sqrt 3 * ((L + 2) / 2)) (2 * Real.exp M)) := by
  rintro p ⟨hface, -, hE, ht⟩
  have hy : facePoint L i s p.1 ∈ closure (openCube 3 L) :=
    frontier_subset_closure (openFace_subset_frontier hL i s hface)
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor
  · refine le_max_of_le_left (norm_le_of_forall_abs_le (by norm_num) fun j => ?_)
    by_cases hj : j = i
    · subst hj
      have h1 := ht.1; have h2 := ht.2
      simp only [faceTime] at h1 h2
      have hsq : |faceSign s * p.1 j| = |p.1 j| := by rw [abs_mul, abs_faceSign, one_mul]
      rw [← hsq, abs_le]; constructor <;> linarith
    · have := ((facePoint_mem_openFace_iff L i s p.1).1 hface) j hj
      linarith
  · refine le_max_of_le_right ?_
    have hμy := (abs_le.1 (hM _ hy)).1
    have hE2 := hE.2
    simp only [conformalEnergy] at hE2
    have hexp : Real.exp (-2 * M) ≤ Real.exp (2 * μ (facePoint L i s p.1)) :=
      Real.exp_le_exp.2 (by linarith)
    have hv2 : ‖p.2‖ ^ 2 ≤ 4 * Real.exp M ^ 2 := by
      have hpos : 0 < Real.exp (-2 * M) := Real.exp_pos _
      have hmul : Real.exp (-2 * M) * ‖p.2‖ ^ 2 ≤ 5 / 4 :=
        le_trans (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)) hE2
      have hinv : Real.exp M ^ 2 * Real.exp (-2 * M) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      nlinarith [sq_nonneg ‖p.2‖, Real.exp_pos M]
    nlinarith [norm_nonneg p.2, Real.exp_pos M]

/-- **The Santaló boundary mass is finite** for a continuous `μ`. -/
theorem santaloMeasure_univ_ne_top (hμ : Continuous μ) {L : ℝ} (hL : 0 < L) :
    santaloMeasure μ L (3 / 4) (5 / 4) univ ≠ ⊤ := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ y ∈ closure (openCube 3 L), |μ y| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closure_openCube 3 L).exists_bound_of_continuousOn
      hμ.continuousOn
    exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩
  set r := max (Real.sqrt 3 * ((L + 2) / 2)) (2 * Real.exp M)
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (6 * M) * r)
  have hball : (volume : Measure (Phase 3)) (closedBall 0 r) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  simp only [santaloMeasure, FunLike.coe_sum, Finset.sum_apply]
  refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun s _ => ?_
  have hg : Measurable (fun p : Phase 3 => (facePoint L i s p.1, p.2)) := by
    unfold facePoint; fun_prop
  rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ne_top_of_le_ne_top (b := C * volume (closedBall (0 : Phase 3) r))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball) ?_
  calc ∫⁻ p in faceSlab (μ := μ) L (3 / 4) (5 / 4) i s,
        ENNReal.ofReal (liouvilleWeight 3 μ (facePoint L i s p.1) * |p.2 i|)
      ≤ ∫⁻ _p in faceSlab (μ := μ) L (3 / 4) (5 / 4) i s, C := by
        refine setLIntegral_mono measurable_const fun p hp => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hp' := faceSlab_subset_closedBall hL hM i s hp
        rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hp'
        obtain ⟨hface, -, -, -⟩ := hp
        have hy : facePoint L i s p.1 ∈ closure (openCube 3 L) :=
          frontier_subset_closure (openFace_subset_frontier hL i s hface)
        have hw : liouvilleWeight 3 μ (facePoint L i s p.1) ≤ Real.exp (6 * M) := by
          unfold liouvilleWeight
          refine Real.exp_le_exp.2 ?_
          have := (abs_le.1 (hM _ hy)).2
          push_cast
          linarith
        have hvi : |p.2 i| ≤ ‖p.2‖ := by
          have := PiLp.norm_apply_le p.2 i
          rwa [Real.norm_eq_abs] at this
        exact mul_le_mul hw (hvi.trans hp'.2) (abs_nonneg _) (Real.exp_pos _).le
    _ = C * volume (faceSlab (μ := μ) L (3 / 4) (5 / 4) i s) := by
        rw [setLIntegral_const]
    _ ≤ C * volume (closedBall (0 : Phase 3) r) := by
        gcongr
        exact faceSlab_subset_closedBall hL hM i s

end Mass

/-! ## Section 6: capstone for simple metrics, every hypothesis discharged -/

section Simple

/-- **Global stability of Mukhometov's conformal boundary rigidity on the 3D cube.** Let
`g₁ = e^{2μ₁} I`, `g₂ = e^{2μ₂} I` (`μᵢ` smooth) be non-trapping on `Q_L` with calibrated chords
(simple), and let their distance functions between boundary points differ by at most `η`.
Then, with `a = e^{μ₁}`, `b = e^{μ₂}`,
`∫_{Q_L} (a + b)(a - b)² ≤ (2/√3) η (santaloMass μ₁ L + santaloMass μ₂ L)`.
No closeness of the two metrics is assumed. -/
theorem mukhometov_conformal_stability_3D_simple {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hLR : Real.sqrt 3 * (L / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L T₁) (hNT₂ : IsNonTrapping hμ₂ hR L T₂)
    (hcal₁ : ChordsCalibrated hμ₁ hR L) (hcal₂ : ChordsCalibrated hμ₂ hR L)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (μ₁ x) + Real.exp (μ₂ x)) *
        (Real.exp (μ₁ x) - Real.exp (μ₂ x)) ^ 2 ≤
      2 / Real.sqrt 3 * η * (santaloMass μ₁ L + santaloMass μ₂ L) :=
  mukhometov_conformal_stability_3D hμ₁ hμ₂ hR hLR (bandConst_ne_zero (by norm_num))
    (bandConst_ne_top (by norm_num)) (bandConst_ne_zero (by norm_num))
    (bandConst_ne_top (by norm_num))
    (santaloMeasure_univ_ne_top hμ₁.continuous hL) (santaloMeasure_univ_ne_top hμ₂.continuous hL)
    (santaloFormula_of_nonTrapping hμ₁ hR hL (sqrt_three_half hLR) hNT₁)
    (santaloFormula_of_nonTrapping hμ₂ hR hL (sqrt_three_half hLR) hNT₂)
    (ae_isInflowChord_of_nonTrapping hμ₁ hR hL (sqrt_three_half hLR) hNT₁)
    (ae_isInflowChord_of_nonTrapping hμ₂ hR hL (sqrt_three_half hLR) hNT₂)
    (chordsMinimize_of_calibrated hμ₁ hR hcal₁) (chordsMinimize_of_calibrated hμ₂ hR hcal₂)
    hη hdist

/-- **`L³` form.** Under the same hypotheses, `∫_{Q_L} |e^{μ₁} - e^{μ₂}|³ ≤
(2/√3) η (santaloMass μ₁ L + santaloMass μ₂ L)`. -/
theorem mukhometov_conformal_stability_3D_simple_L3 {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hLR : Real.sqrt 3 * (L / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L T₁) (hNT₂ : IsNonTrapping hμ₂ hR L T₂)
    (hcal₁ : ChordsCalibrated hμ₁ hR L) (hcal₂ : ChordsCalibrated hμ₂ hR L)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, |Real.exp (μ₁ x) - Real.exp (μ₂ x)| ^ 3 ≤
      2 / Real.sqrt 3 * η * (santaloMass μ₁ L + santaloMass μ₂ L) := by
  refine le_trans ?_ (mukhometov_conformal_stability_3D_simple hμ₁ hμ₂ hR hL hLR hNT₁ hNT₂
    hcal₁ hcal₂ hη hdist)
  have hc₁ := Real.continuous_exp.comp hμ₁.continuous
  have hc₂ := Real.continuous_exp.comp hμ₂.continuous
  refine setIntegral_mono_on ?_ ?_ (isOpen_openCube L).measurableSet fun x _ =>
    abs_sub_pow_three_le _ _ (Real.exp_pos _) (Real.exp_pos _)
  · exact integrableOn_of_continuous (isCompact_closure_openCube 3 L) (by fun_prop)
  · exact integrableOn_of_continuous (isCompact_closure_openCube 3 L) (by fun_prop)

end Simple

end MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D
