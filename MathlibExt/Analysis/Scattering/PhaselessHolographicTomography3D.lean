/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
public import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-!
# Phaseless Holographic 3D Tomography

Off-axis / phase-shifting holography records only intensities
`I_m = |r_m + A_∞|²` of the scattered far field `A_∞` superposed with known reference waves
`r_m`. This file proves that the lost phase is recovered exactly and stably, and propagates the
intensity noise `δ_I` into the closed-form 3D Born-Neumann and bandlimited reconstructions.

1. **Exact phase retrieval from `M ≥ 3` phase-shifted references (`holoDemod_holoIntensity`):**
   with `r_m = a · e^{2πi m / M}` (`a ≠ 0`, `M ≥ 3`) the closed-form demodulation
   `A = (M a)⁻¹ ∑_m I_m e^{2πi m/M}` returns the complex amplitude `A` exactly.
2. **Uniqueness from ANY three distinct references on a circle (`eq_of_holoIntensity_three`)**
   and sharpness: two references never suffice (`two_references_not_enough`).
3. **Intensity-noise stability (`norm_holoDemod_sub_le`):** `|I_m^δ - I_m| ≤ δ_I` for every `m`
   gives `|Â - A| ≤ δ_I / a`, so the reference amplitude must be bounded below.
4. **Phaseless `L²` data (`exists_phaseless_L2_estimate`) and phaseless Born-Neumann recovery
   (`phaseless_helmholtz3D_doublyTruncated_rate`):** `L²` intensity noise `δ_I` yields `L²`
   (equivalently, by Plancherel, Fourier) recovery error `O(δ_I / a)` for the doubly-truncated
   inverse Born series of `DoublyTruncatedNoisyTomography`.
5. **Phaseless bandlimited Sobolev stability (`phaseless_bandlimited_L2_holder_stability`):**
   pointwise intensity noise `δ_I` on the Fourier ball plus a far-field model error `β` (e.g. the
   multiple-scattering Born remainder, `β = 0` for linearised data) yields `L²(ℝ³)` recovery of
   an `H^α` contrast at rate `O(((δ_I / a + β) / ‖c‖)^{2α/(2α+3)})`; the physical far field
   differs from its Born sample by `O(‖η‖₂ ‖u - u₀‖_∞)` (`norm_farFieldAmplitude3D_sub_born_le`).
6. **Witness (`exists_smooth_phaseless_holography_witness`):** a nonzero smooth contrast whose
   exact holographic intensities satisfy every hypothesis of item 5 at every noise level.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.Complex Finset
open scoped ComplexConjugate ENNReal

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-! ### Section 1: Exact and stable phase retrieval from phase-shifted references -/

section PhaseRetrieval

/-- The reference phasor `e^{2πi / M}`; the `m`-th reference is shifted by `2πm / M`. -/
def refRoot (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)

/-- `m`-th phase-shifted reference wave `r_m = a · e^{2πi m / M}`. -/
def refWave (a : ℝ) (M : ℕ) (m : Fin M) : ℂ := (a : ℂ) * refRoot M ^ (m : ℕ)

/-- Recorded hologram intensity `|r + A|²`. -/
def holoIntensity (r A : ℂ) : ℝ := ‖r + A‖ ^ 2

/-- Closed-form phase-shifting demodulation `(M a)⁻¹ ∑_m I_m e^{2πi m / M}`. -/
def holoDemod (a : ℝ) (M : ℕ) (I : Fin M → ℝ) : ℂ :=
  ((M : ℂ) * a)⁻¹ * ∑ m : Fin M, (I m : ℂ) * refRoot M ^ (m : ℕ)

theorem isPrimitiveRoot_refRoot {M : ℕ} (hM : M ≠ 0) : IsPrimitiveRoot (refRoot M) M :=
  Complex.isPrimitiveRoot_exp M hM

theorem norm_refRoot_pow {M : ℕ} (hM : M ≠ 0) (m : ℕ) : ‖refRoot M ^ m‖ = 1 := by
  rw [norm_pow, (isPrimitiveRoot_refRoot hM).norm'_eq_one hM, one_pow]

theorem refRoot_pow_eq_exp (M m : ℕ) :
    refRoot M ^ m = Complex.exp (Complex.I * ((2 * Real.pi * m / M : ℝ) : ℂ)) := by
  rw [refRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem sum_geom_fin_eq_zero {ζ : ℂ} {M : ℕ} (hζM : ζ ^ M = 1) (hζ : ζ ≠ 1) :
    ∑ m : Fin M, ζ ^ (m : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => ζ ^ m) M, geom_sum_eq hζ, hζM, sub_self, zero_div]

theorem sum_refRoot_pow {M : ℕ} (hM : 2 ≤ M) : ∑ m : Fin M, refRoot M ^ (m : ℕ) = 0 := by
  have h := isPrimitiveRoot_refRoot (M := M) (by omega)
  exact sum_geom_fin_eq_zero h.pow_eq_one (h.ne_one (by omega))

theorem sum_refRoot_pow_sq {M : ℕ} (hM : 3 ≤ M) :
    ∑ m : Fin M, (refRoot M ^ (m : ℕ)) ^ 2 = 0 := by
  have h := isPrimitiveRoot_refRoot (M := M) (by omega)
  have hsq : ∀ m : Fin M, (refRoot M ^ (m : ℕ)) ^ 2 = (refRoot M ^ 2) ^ (m : ℕ) := fun m => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [hsq]
  refine sum_geom_fin_eq_zero ?_ ?_
  · rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  · intro h2
    have := Nat.le_of_dvd (by norm_num) (h.dvd_of_pow_eq_one 2 h2)
    omega

theorem ofReal_holoIntensity (r A : ℂ) :
    ((holoIntensity r A : ℝ) : ℂ) = (r + A) * conj (r + A) := by
  rw [holoIntensity, Complex.mul_conj']
  push_cast
  ring

theorem holoIntensity_mul_refRoot {a : ℝ} {M : ℕ} (hM : M ≠ 0) (m : Fin M) (A : ℂ) :
    ((holoIntensity (refWave a M m) A : ℝ) : ℂ) * refRoot M ^ (m : ℕ) =
      ((a : ℂ) ^ 2 + A * conj A) * refRoot M ^ (m : ℕ) +
        (a : ℂ) * conj A * (refRoot M ^ (m : ℕ)) ^ 2 + (a : ℂ) * A := by
  set w := refRoot M ^ (m : ℕ) with hw_def
  have hw : conj w * w = 1 := by
    rw [Complex.conj_mul', norm_refRoot_pow hM]
    simp
  rw [ofReal_holoIntensity, refWave, ← hw_def, map_add, map_mul, Complex.conj_ofReal]
  linear_combination ((a : ℂ) ^ 2 * w + (a : ℂ) * A) * hw

/-- **Exact phase retrieval:** for `M ≥ 3` equally phase-shifted references of amplitude
`a ≠ 0`, the demodulated intensities return the complex far-field amplitude `A` exactly. -/
theorem holoDemod_holoIntensity {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 3 ≤ M) (A : ℂ) :
    holoDemod a M (fun m => holoIntensity (refWave a M m) A) = A := by
  have hM0 : M ≠ 0 := by omega
  rw [holoDemod]
  simp_rw [holoIntensity_mul_refRoot hM0]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_refRoot_pow (by omega), sum_refRoot_pow_sq hM, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  field_simp
  simp [nsmul_eq_mul]
  ring

theorem holoDemod_sub (a : ℝ) (M : ℕ) (I J : Fin M → ℝ) :
    holoDemod a M I - holoDemod a M J = holoDemod a M (I - J) := by
  simp only [holoDemod, ← mul_sub, ← Finset.sum_sub_distrib, Pi.sub_apply, Complex.ofReal_sub,
    sub_mul]

theorem norm_holoDemod_le {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (I : Fin M → ℝ)
    (hI : ∀ m, |I m| ≤ δ) : ‖holoDemod a M I‖ ≤ δ / a := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  rw [holoDemod, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha]
  have hsum : ‖∑ m : Fin M, (I m : ℂ) * refRoot M ^ (m : ℕ)‖ ≤ M * δ := by
    calc ‖∑ m : Fin M, (I m : ℂ) * refRoot M ^ (m : ℕ)‖
        ≤ ∑ m : Fin M, ‖(I m : ℂ) * refRoot M ^ (m : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin M, δ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_refRoot_pow hM, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hI m
      _ = M * δ := by simp
  calc (M * a)⁻¹ * ‖∑ m : Fin M, (I m : ℂ) * refRoot M ^ (m : ℕ)‖ ≤ (M * a)⁻¹ * (M * δ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = δ / a := by field_simp

/-- **Intensity-noise stability:** if every recorded intensity is within `δ` of
`|r_m + A|²`, the demodulated amplitude is within `δ / a` of `A`. -/
theorem norm_holoDemod_sub_le {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 3 ≤ M) {δ : ℝ} (A : ℂ)
    (I : Fin M → ℝ) (hI : ∀ m, |I m - holoIntensity (refWave a M m) A| ≤ δ) :
    ‖holoDemod a M I - A‖ ≤ δ / a := by
  conv_lhs => rw [← holoDemod_holoIntensity ha.ne' hM A, holoDemod_sub]
  exact norm_holoDemod_le ha (by omega) _ hI

theorem refRoot_two : refRoot 2 = -1 := by
  rw [refRoot]
  have : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

/-- **Sharpness of `M ≥ 3`:** with the two references `±a`, the amplitudes `i` and `-i` give
identical intensities, so two phase shifts never determine the phase. -/
theorem two_references_not_enough (a : ℝ) :
    Complex.I ≠ -Complex.I ∧ ∀ m : Fin 2,
      holoIntensity (refWave a 2 m) Complex.I = holoIntensity (refWave a 2 m) (-Complex.I) := by
  refine ⟨?_, fun m => ?_⟩
  · intro h
    have := congrArg Complex.im h
    simp at this
    norm_num at this
  · simp only [holoIntensity, refWave, refRoot_two, Complex.sq_norm, Complex.normSq_apply]
    fin_cases m <;> simp

/-- Real-coordinate core: a vector orthogonal to two chords `u = p₁ - p₂`, `v = p₁ - p₃` of a
circle through the origin-centred points is zero unless two of the points coincide. -/
theorem circle_chords_orth_core {ux uy vx vy px py x y : ℝ}
    (cu : 2 * (px * ux + py * uy) = ux ^ 2 + uy ^ 2)
    (cv : 2 * (px * vx + py * vy) = vx ^ 2 + vy ^ 2)
    (hu : ux * x + uy * y = 0) (hv : vx * x + vy * y = 0) :
    (x = 0 ∧ y = 0) ∨ (ux = 0 ∧ uy = 0) ∨ (vx = 0 ∧ vy = 0) ∨ (ux = vx ∧ uy = vy) := by
  by_cases hN : ux ^ 2 + uy ^ 2 = 0
  · exact Or.inr (Or.inl ⟨by nlinarith, by nlinarith⟩)
  by_cases hD : x = 0 ∧ y = 0
  · exact Or.inl hD
  have hdx : (ux * vy - uy * vx) * x = 0 := by linear_combination vy * hu - uy * hv
  have hdy : (ux * vy - uy * vx) * y = 0 := by linear_combination ux * hv - vx * hu
  have hdet : ux * vy - uy * vx = 0 := by
    rcases not_and_or.mp hD with h | h
    · exact (mul_eq_zero.mp hdx).resolve_right h
    · exact (mul_eq_zero.mp hdy).resolve_right h
  have hvx : (ux ^ 2 + uy ^ 2) * vx = (ux * vx + uy * vy) * ux := by
    linear_combination (-uy) * hdet
  have hvy : (ux ^ 2 + uy ^ 2) * vy = (ux * vx + uy * vy) * uy := by
    linear_combination ux * hdet
  have h1 : (ux ^ 2 + uy ^ 2) * (2 * (px * vx + py * vy)) =
      (ux ^ 2 + uy ^ 2) * (ux * vx + uy * vy) := by
    linear_combination 2 * px * hvx + 2 * py * hvy + (ux * vx + uy * vy) * cu
  have hP := mul_left_cancel₀ hN h1
  have h2 : (ux ^ 2 + uy ^ 2) * ((ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2)) =
      (ux ^ 2 + uy ^ 2) * (ux * vx + uy * vy) ^ 2 := by
    linear_combination ((ux ^ 2 + uy ^ 2) * vx + (ux * vx + uy * vy) * ux) * hvx +
      ((ux ^ 2 + uy ^ 2) * vy + (ux * vx + uy * vy) * uy) * hvy
  have hV := mul_left_cancel₀ hN h2
  have hPV : ux * vx + uy * vy = vx ^ 2 + vy ^ 2 := by rw [← hP, cv]
  have hfac : (vx ^ 2 + vy ^ 2) * ((ux ^ 2 + uy ^ 2) - (vx ^ 2 + vy ^ 2)) = 0 := by
    rw [hPV] at hV; linear_combination hV
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact Or.inr (Or.inr (Or.inl ⟨by nlinarith, by nlinarith⟩))
  · have huv : (ux - vx) ^ 2 + (uy - vy) ^ 2 = 0 := by linear_combination h0 - 2 * hPV
    exact Or.inr (Or.inr (Or.inr ⟨by nlinarith, by nlinarith⟩))

/-- **Algebraic uniqueness from any three distinct references on a common circle:** equal
intensities against three distinct references `r₁, r₂, r₃` with `‖r₁‖ = ‖r₂‖ = ‖r₃‖` force
`A = B`. -/
theorem eq_of_holoIntensity_three {r₁ r₂ r₃ A B : ℂ} (h₂ : ‖r₂‖ = ‖r₁‖) (h₃ : ‖r₃‖ = ‖r₁‖)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hI₁ : holoIntensity r₁ A = holoIntensity r₁ B) (hI₂ : holoIntensity r₂ A = holoIntensity r₂ B)
    (hI₃ : holoIntensity r₃ A = holoIntensity r₃ B) : A = B := by
  have sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have c2 := congrArg (· ^ 2) h₂
  have c3 := congrArg (· ^ 2) h₃
  simp only [sq] at c2 c3
  simp only [holoIntensity, sq, Complex.add_re, Complex.add_im] at hI₁ hI₂ hI₃
  rcases circle_chords_orth_core (px := r₁.re) (py := r₁.im) (x := A.re - B.re)
      (y := A.im - B.im) (ux := r₁.re - r₂.re) (uy := r₁.im - r₂.im) (vx := r₁.re - r₃.re)
      (vy := r₁.im - r₃.im) (by linear_combination -c2) (by linear_combination -c3)
      (by linear_combination (hI₁ - hI₂) / 2) (by linear_combination (hI₁ - hI₃) / 2) with
    h | h | h | h
  · exact Complex.ext (by linarith [h.1]) (by linarith [h.2])
  · exact absurd (Complex.ext (by linarith [h.1]) (by linarith [h.2])) h12
  · exact absurd (Complex.ext (by linarith [h.1]) (by linarith [h.2])) h13
  · exact absurd (Complex.ext (by linarith [h.1]) (by linarith [h.2])) h23

end PhaseRetrieval

/-! ### Section 2: Phaseless `L²` data and phaseless Born-Neumann recovery -/

section PhaselessL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise demodulation of a family of recorded intensity maps `I_m : α → ℝ`. -/
def holoDemodFun (a : ℝ) (M : ℕ) (I : Fin M → α → ℝ) (x : α) : ℂ :=
  holoDemod a M (fun m => I m x)

omit [MeasurableSpace α] in
/-- Exact pointwise error identity: demodulated noisy intensities minus the true amplitude is the
demodulation of the intensity errors. -/
theorem holoDemodFun_sub_eq {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 3 ≤ M) (I : Fin M → α → ℝ)
    (ϕ : α → ℂ) (x : α) :
    holoDemodFun a M I x - ϕ x =
      ((M : ℂ) * a)⁻¹ * ∑ m : Fin M,
        ((I m x - holoIntensity (refWave a M m) (ϕ x) : ℝ) : ℂ) * refRoot M ^ (m : ℕ) := by
  conv_lhs => rw [← holoDemod_holoIntensity ha hM (ϕ x)]
  rw [holoDemodFun, holoDemod_sub]
  rfl

private theorem coeFn_finset_sum_Lp {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 μ
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x h1 h2
      rw [h1, Pi.add_apply, h2]

/-- **Phaseless `L²` data estimate:** if the recorded intensity maps differ from
`|r_m + ϕ|²` by `L²` errors `e_m` with `‖e_m‖ ≤ δ`, the pointwise demodulation is an `L²` function
within `δ / a` of the complex data `ϕ`. -/
theorem exists_phaseless_L2_estimate {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 3 ≤ M) {δ : ℝ}
    (ϕ : Lp ℂ 2 μ) (I : Fin M → α → ℝ) (e : Fin M → Lp ℂ 2 μ)
    (he : ∀ m, (fun x => ((I m x - holoIntensity (refWave a M m) ((ϕ : α → ℂ) x) : ℝ) : ℂ))
      =ᵐ[μ] e m)
    (hδ : ∀ m, ‖e m‖ ≤ δ) :
    ∃ hmem : MemLp (holoDemodFun a M I) 2 μ, ‖hmem.toLp (holoDemodFun a M I) - ϕ‖ ≤ δ / a := by
  have hM0 : M ≠ 0 := by omega
  let c : ℂ := ((M : ℂ) * a)⁻¹
  let g : Lp ℂ 2 μ := ϕ + c • ∑ m : Fin M, refRoot M ^ (m : ℕ) • e m
  have hae : holoDemodFun a M I =ᵐ[μ] g := by
    have hall := ae_all_iff.mpr he
    filter_upwards [hall, Lp.coeFn_add ϕ (c • ∑ m : Fin M, refRoot M ^ (m : ℕ) • e m),
      Lp.coeFn_smul c (∑ m : Fin M, refRoot M ^ (m : ℕ) • e m),
      coeFn_finset_sum_Lp Finset.univ (fun m : Fin M => refRoot M ^ (m : ℕ) • e m),
      ae_all_iff.mpr (fun m : Fin M => Lp.coeFn_smul (refRoot M ^ (m : ℕ)) (e m))]
      with x hx h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    have hsub := holoDemodFun_sub_eq ha.ne' hM I (ϕ : α → ℂ) x
    rw [sub_eq_iff_eq_add'] at hsub
    rw [hsub]
    congr 1
    refine congrArg (c * ·) (Finset.sum_congr rfl fun m _ => ?_)
    rw [h4 m, Pi.smul_apply, smul_eq_mul, ← hx m, mul_comm]
  have hmem : MemLp (holoDemodFun a M I) 2 μ := (Lp.memLp g).ae_eq hae.symm
  refine ⟨hmem, ?_⟩
  have htoLp : hmem.toLp (holoDemodFun a M I) = g := by
    apply Lp.ext
    exact hmem.coeFn_toLp.trans (hae.trans (Filter.EventuallyEq.refl _ _))
  rw [htoLp]
  have hgϕ : g - ϕ = c • ∑ m : Fin M, refRoot M ^ (m : ℕ) • e m := by
    simp only [g]; abel
  rw [hgϕ, norm_smul]
  have hc : ‖c‖ = ((M : ℝ) * a)⁻¹ := by
    simp only [c, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha]
  have hsum : ‖∑ m : Fin M, refRoot M ^ (m : ℕ) • e m‖ ≤ M * δ := by
    calc ‖∑ m : Fin M, refRoot M ^ (m : ℕ) • e m‖
        ≤ ∑ m : Fin M, ‖refRoot M ^ (m : ℕ) • e m‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin M, δ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_smul, norm_refRoot_pow hM0, one_mul]
          exact hδ m
      _ = M * δ := by simp
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rw [hc]
  calc ((M : ℝ) * a)⁻¹ * ‖∑ m : Fin M, refRoot M ^ (m : ℕ) • e m‖
      ≤ ((M : ℝ) * a)⁻¹ * (M * δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = δ / a := by field_simp

/-- **Phaseless 3D Helmholtz Born-Neumann recovery at linear rate `O(δ_I)`:**
Under the hypotheses of `helmholtz3D_doublyTruncated_noisy_optimal_rate`, holographic intensity
data recorded against `M ≥ 3` phase-shifted references of amplitude `a > 0`, with `L²` intensity
errors of size `δ_I`, are demodulated in closed form, and the doubly-truncated inverse Born series
run at noise level `δ_I / a` recovers the contrast with error `≤ C · δ_I / a`. -/
theorem phaseless_helmholtz3D_doublyTruncated_rate (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : SupportedL2 X hX}
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius ((1 - α)⁻¹))
    {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 3 ≤ M) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 ≤ C ∧
      ∀ (δ_I : ℝ) (I : Fin M → R3 → ℝ) (e : Fin M → L2R 3), 0 < δ_I → δ_I / a < δ₀ →
        (∀ m, (fun x => ((I m x -
            holoIntensity (refWave a M m) ((S.forwardMap η : L2R 3) x) : ℝ) : ℂ)) =ᵐ[volume] e m) →
        (∀ m, ‖e m‖ ≤ δ_I) →
        ∃ hmem : MemLp (holoDemodFun a M I) 2 volume,
          ‖invBornPartialSum S (papoulisGerchbergTruncCLM X Y hX hY (optimalTruncOrder α (δ_I / a)))
              (hmem.toLp (holoDemodFun a M I)) (max 1 (optimalTruncOrder ρ (δ_I / a))) - η‖ ≤
            C * (δ_I / a) := by
  dsimp only
  obtain ⟨δ₀, C, hδ₀, -, hC, hrate⟩ :=
    helmholtz3D_doublyTruncated_noisy_optimal_rate k θ hX hY hR hXsub hnorm hα0 hα1 hρ0 hρ1 hη
  refine ⟨δ₀, C, hδ₀, hC, fun δ_I I e hδI hlt he hδ => ?_⟩
  obtain ⟨hmem, hest⟩ := exists_phaseless_L2_estimate ha hM _ I e he hδ
  exact ⟨hmem, hrate _ _ (div_pos hδI ha) hlt hest⟩

end PhaselessL2

/-! ### Section 3: Phaseless bandlimited reconstruction with Sobolev `L²` stability -/

section PhaselessSobolev

/-- **Phaseless bandlimited `L²(ℝ³)` Hölder stability `O(ε^{2α/(2α+3)})`:**
Let `η ∈ L^∞(X)` have Sobolev energy `∫ ‖ζ‖^{2α} |𝓕η|² ≤ S_H²`. Suppose the far-field data
`A(ζ)` agree with the Born-Neumann Fourier sample `c · 𝓕η(ζ)` up to a model error `β ≥ 0`, and the
`M ≥ 3` holographic intensities are recorded with pointwise error `δ_I > 0`, on the frequency ball
of radius `ε^{-2/(2α+3)}`, `ε = (δ_I / a + β) / ‖c‖`. Then the demodulated, rescaled data feed the
closed-form bandlimited reconstruction, whose `L²(ℝ³)` error is `≤ (√(4π/3) + S_H) ε^{2α/(2α+3)}`.
-/
theorem phaseless_bandlimited_L2_holder_stability {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {α S_H : ℝ}
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {c : ℂ} (hc : c ≠ 0) {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 3 ≤ M) {β δ_I : ℝ}
    (hβ : 0 ≤ β) (hδI : 0 < δ_I) (A : R3 → ℂ) (I : Fin M → R3 → ℝ)
    (hI_meas : ∀ m, AEStronglyMeasurable (I m) volume)
    (hmodel : ∀ ζ ∈ Metric.closedBall (0 : R3)
        (((δ_I / a + β) / ‖c‖) ^ (-(2 / (2 * α + 3)))),
      ‖A ζ - c * 𝓕 (contrastExt X η) ζ‖ ≤ β)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : R3)
        (((δ_I / a + β) / ‖c‖) ^ (-(2 / (2 * α + 3)))),
      ∀ m, |I m ζ - holoIntensity (refWave a M m) (A ζ)| ≤ δ_I) :
    let ε := (δ_I / a + β) / ‖c‖
    let ρ := ε ^ (-(2 / (2 * α + 3)))
    let F_noisy : R3 → ℂ := fun ζ => c⁻¹ * holoDemodFun a M I ζ
    let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (4 * Real.pi / 3) + S_H) * ε ^ (2 * α / (2 * α + 3)) := by
  dsimp only
  set ε : ℝ := (δ_I / a + β) / ‖c‖ with hε_def
  set ρ : ℝ := ε ^ (-(2 / (2 * α + 3))) with hρ_def
  let F_noisy : R3 → ℂ := fun ζ => c⁻¹ * holoDemodFun a M I ζ
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hεpos : 0 < ε := div_pos (add_pos_of_pos_of_nonneg (div_pos hδI ha) hβ) hcpos
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hεpos _
  have hF_meas : AEStronglyMeasurable F_noisy volume := by
    refine aestronglyMeasurable_const.mul ?_
    have hterm : ∀ m : Fin M, AEStronglyMeasurable
        (fun ζ : R3 => ((I m ζ : ℝ) : ℂ) * refRoot M ^ (m : ℕ)) volume := fun m =>
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hI_meas m)).mul
        aestronglyMeasurable_const
    have hsum : AEStronglyMeasurable
        (fun ζ : R3 => ∑ m : Fin M, ((I m ζ : ℝ) : ℂ) * refRoot M ^ (m : ℕ)) volume :=
      Finset.aestronglyMeasurable_fun_sum _ fun m _ => hterm m
    exact aestronglyMeasurable_const.mul hsum
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖F_noisy ζ - 𝓕 (contrastExt X η) ζ‖ ≤ ε := by
    intro ζ hζ
    have hdem : ‖holoDemodFun a M I ζ - A ζ‖ ≤ δ_I / a :=
      norm_holoDemod_sub_le ha hM (A ζ) (fun m => I m ζ) (hnoise ζ hζ)
    have hmod := hmodel ζ hζ
    have heq : F_noisy ζ - 𝓕 (contrastExt X η) ζ =
        c⁻¹ * ((holoDemodFun a M I ζ - A ζ) + (A ζ - c * 𝓕 (contrastExt X η) ζ)) := by
      simp only [F_noisy]
      field_simp
      ring
    rw [heq, norm_mul, norm_inv, hε_def, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hdem hmod))
      (inv_nonneg.mpr hcpos.le)
  let hmem := memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hεpos.le hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let hball := isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet
  let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
  let Pη : L2R 3 := spectralProj (Metric.closedBall (0 : R3) ρ) hball η_L2
  have hsplit : cgoBandlimitedRecon ρ F_noisy hmem - η_L2 =
      (cgoBandlimitedRecon ρ F_noisy hmem - Pη) - (η_L2 - Pη) := by abel
  rw [hsplit]
  have hband :=
    norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hρ hεpos.le hF_meas hF_err
  have htail :=
    norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hρ hsob_int hsob_le
  have hbal := optimal_cutoff_balance (A := Real.sqrt (4 * Real.pi / 3)) (B := S_H) hα hεpos
  calc ‖(cgoBandlimitedRecon ρ F_noisy hmem - Pη) - (η_L2 - Pη)‖
      ≤ ‖cgoBandlimitedRecon ρ F_noisy hmem - Pη‖ + ‖η_L2 - Pη‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (4 * Real.pi / 3) * ε * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hband htail
    _ = (Real.sqrt (4 * Real.pi / 3) + S_H) * ε ^ (2 * α / (2 * α + 3)) := hbal

/-- **Far-field model error of the Born-Neumann Fourier sample:** on every real observation
direction `ω`, the physical far field with total wavefield `u` differs from the first-Born far
field (incident plane wave `u₀ = e^{ik⟨x,θ⟩}`) by at most
`(k²/4π) √(4πR³/3) ‖η‖₂ ‖u - u₀‖_∞`. This is a source of the model error `β` above; the first-Born
far field itself is `(k²/4π) 𝓕(scatteredSourceFun k θ η u₀)((k/2π)(ω - θ))`
(`farFieldAmplitude3D_eq_fourier`). -/
theorem norm_farFieldAmplitude3D_sub_born_le (k : ℝ) (θ ω : R3) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) :
    ‖farFieldAmplitude3D k η u ω - farFieldAmplitude3D k η (incidentPlaneWave k θ X) ω‖ ≤
      (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        ‖(η : L2R 3)‖ * ‖u - incidentPlaneWave k θ X‖ := by
  have h := norm_farFieldComplexExt3D_sub_le k hR hXsub η u (incidentPlaneWave k θ X)
    (realComplexVec3 ω)
  rw [farFieldComplexExt3D_real, farFieldComplexExt3D_real] at h
  have him : (realComplexVec3 ω).im = 0 := rfl
  rw [him, norm_zero, mul_zero, Real.exp_zero, mul_one] at h
  exact h

end PhaselessSobolev

/-! ### Section 4: Nonvacuity witness -/

section Witness

/-- **Smooth phaseless-holography witness:** for every Sobolev order `α > 0` there is a nonzero
smooth contrast `η` on `closedBall 0 1` (`‖η‖_{L²} ≥ √(π/6)`) such that, for EVERY intensity noise
level `δ_I > 0`, its exact 3-reference holographic intensities of the linearised data `A = 𝓕η`
(`c = 1`, `β = 0`, `a = 1`) satisfy every hypothesis of `phaseless_bandlimited_L2_holder_stability`,
hence the bandlimited phaseless reconstruction is within `(√(4π/3) + S₀) δ_I^{2α/(2α+3)}` of `η`. -/
theorem exists_smooth_phaseless_holography_witness {α : ℝ} (hα : 0 < α) :
    let X : Set R3 := Metric.closedBall (0 : R3) 1
    let hX : MeasurableSet X := isClosed_closedBall.measurableSet
    ∃ (η : LInfR3 X) (S₀ : ℝ), 0 ≤ S₀ ∧
      Real.sqrt (4 * Real.pi / 3 * (1 / 2) ^ 3) ≤ ‖lInfToSupportedL2 hX one_pos Subset.rfl η‖ ∧
      ∀ δ_I : ℝ, 0 < δ_I →
        let I : Fin 3 → R3 → ℝ := fun m ζ =>
          holoIntensity (refWave 1 3 m) (𝓕 (contrastExt X η) ζ)
        let ε := (δ_I / 1 + 0) / ‖(1 : ℂ)‖
        let ρ := ε ^ (-(2 / (2 * α + 3)))
        let F_noisy : R3 → ℂ := fun ζ => (1 : ℂ)⁻¹ * holoDemodFun 1 3 I ζ
        let η_L2 : L2R 3 := (memLp_two_contrastExt hX one_pos Subset.rfl η).toLp (contrastExt X η)
        ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 volume,
          ‖cgoBandlimitedRecon ρ F_noisy hmem - η_L2‖ ≤
            (Real.sqrt (4 * Real.pi / 3) + S₀) * ε ^ (2 * α / (2 * α + 3)) := by
  dsimp only
  obtain ⟨η, S₀, hS₀, -, hnorm, hsob_int, hsob_le⟩ :=
    exists_unit_smooth_ball_contrast (r := 1) one_pos hα
  refine ⟨η, S₀, hS₀, hnorm, fun δ_I hδI => ?_⟩
  have hX : MeasurableSet (Metric.closedBall (0 : R3) 1) := isClosed_closedBall.measurableSet
  have hcont : Continuous (𝓕 (contrastExt (Metric.closedBall (0 : R3) 1) η)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) (integrable_contrastExt hX one_pos Subset.rfl η)
  have hI_meas : ∀ m : Fin 3, AEStronglyMeasurable
      (fun ζ => holoIntensity (refWave 1 3 m)
        (𝓕 (contrastExt (Metric.closedBall (0 : R3) 1) η) ζ)) volume := fun m => by
    unfold holoIntensity
    exact ((continuous_const.add hcont).norm.pow 2).aestronglyMeasurable
  exact phaseless_bandlimited_L2_holder_stability hX one_pos Subset.rfl η hα hS₀ hsob_int hsob_le
    one_ne_zero one_pos le_rfl le_rfl hδI (𝓕 (contrastExt (Metric.closedBall (0 : R3) 1) η))
    (fun m ζ => holoIntensity (refWave 1 3 m) (𝓕 (contrastExt (Metric.closedBall (0 : R3) 1) η) ζ))
    hI_meas (fun ζ _ => by simp) (fun ζ _ m => by simp [hδI.le])

end Witness

end MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D
