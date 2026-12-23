/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsDecay3D

/-!
# `X` shifts fibre modes by one (AH84 rung 5, piece H3)

`modeSplitX_fibreProj : ModeSplitX μ fibreProj Ω` for `μ ∈ C²`: mode `j + 1` of `X u` is
`X₊ u_j + X₋ u_{j+2}`.

Route (duality on every fibre sphere `|ξ| = ρ > 0` over `x`):
* `Xᵢ Y = U + |ξ|² ∂ᵢY / (2d+3)` with `U` harmonic of degree `d + 2`, for `Y` harmonic of degree
  `d + 1` (`upPart_mem`); so on the sphere `Xᵢ Y`, `∂ᵢ Y` lie in degrees `d`, `d + 2`.
* Integration by parts on the unit sphere (`integral_sphere_ibp`), proved by a whole-space
  divergence identity for the tangential field `|ζ|² c − ⟨ζ, c⟩ ζ` against the degree-`0`
  extension `h (ζ / |ζ|)` and a radial bump:
  `∫ Y · (c − ⟨c,s⟩s)·∇h = ∫ h ((D + 2)⟨c,s⟩ Y − c·∇Y)` for `Y` homogeneous of degree `D`.
* So `∫_{S²} (X r)(x, ρ s) Y(s) = 0` for every `Y` harmonic of degree `j + 1` as soon as the modes
  `j`, `j + 2` of `r` vanish (`fibreProj_geoX_eq_zero`); apply this to
  `r = u − u_j − u_{j+2}`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module Filter Topology

/-! ### Polynomial algebra -/

lemma pderiv_pderiv_comm (i j : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, Pi.single_apply]
    by_cases hi : n = i <;> by_cases hj : n = j <;>
      simp [hi, hj, hp, apply_ite (pderiv _)] <;> ring

lemma pderiv_mem_harmonicPoly {d : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly (d + 1))
    (i : Fin 3) : pderiv i Y ∈ harmonicPoly d := by
  obtain ⟨hh, hl⟩ := mem_harmonicPoly.mp hY
  refine mem_harmonicPoly.mpr ⟨by simpa using hh.pderiv (i := i), ?_⟩
  have : ∑ l : Fin 3, pderiv l (pderiv l (pderiv i Y)) = pderiv i (∑ l : Fin 3, pderiv l (pderiv l Y)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pderiv_pderiv_comm l i, pderiv_pderiv_comm l i]
  rw [this, hl, map_zero]

/-- The degree-`d + 2` harmonic part of `Xᵢ Y` for `Y` harmonic of degree `d + 1`. -/
def upPart (d : ℕ) (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  X i * Y - C (1 / (2 * d + 3 : ℝ)) * (nsqPoly * pderiv i Y)

lemma lap_X_mul (i : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    ∑ l : Fin 3, pderiv l (pderiv l (X i * P)) =
      2 * pderiv i P + X i * ∑ l : Fin 3, pderiv l (pderiv l P) := by
  simp only [Fin.sum_univ_three, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add,
    Pi.single_apply, apply_ite (pderiv _), map_one, map_zero]
  fin_cases i <;> simp <;> ring

lemma lap_nsq_mul (P : MvPolynomial (Fin 3) ℝ) :
    ∑ l : Fin 3, pderiv l (pderiv l (nsqPoly * P)) =
      6 * P + 4 * ∑ l : Fin 3, X l * pderiv l P + nsqPoly * ∑ l : Fin 3, pderiv l (pderiv l P) := by
  simp only [nsqPoly, Fin.sum_univ_three, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
    smul_eq_mul, map_add, Pi.single_apply, map_mul]
  have h2 : ∀ l : Fin 3, pderiv l (2 : MvPolynomial (Fin 3) ℝ) = 0 := fun l => by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  simp [h2]
  ring

lemma upPart_mem {d : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly (d + 1)) (i : Fin 3) :
    upPart d i Y ∈ harmonicPoly (d + 2) := by
  obtain ⟨hh, hl⟩ := mem_harmonicPoly.mp hY
  obtain ⟨hWh, hWl⟩ := mem_harmonicPoly.mp (pderiv_mem_harmonicPoly hY i)
  refine mem_harmonicPoly.mpr ⟨?_, ?_⟩
  · refine IsHomogeneous.sub ?_ ?_
    · have := (isHomogeneous_X ℝ i).mul hh
      convert this using 1; ring
    · have := (nsqPoly_isHomogeneous.mul hWh).C_mul (1 / (2 * d + 3 : ℝ))
      convert this using 1; ring
  · have hE := hWh.sum_X_mul_pderiv
    rw [nsmul_eq_mul] at hE
    have hc : (C (1 / (2 * d + 3 : ℝ)) : MvPolynomial (Fin 3) ℝ) * (6 + 4 * (d : MvPolynomial (Fin 3) ℝ)) = 2 := by
      have h3 : (2 * d + 3 : ℝ) ≠ 0 := by positivity
      have h6 : (6 + 4 * (d : MvPolynomial (Fin 3) ℝ)) = C (6 + 4 * (d : ℝ)) := by
        simp only [map_add, map_mul, map_natCast, map_ofNat]
      rw [h6, ← map_mul, show (1 / (2 * d + 3 : ℝ)) * (6 + 4 * d) = 2 by field_simp; ring,
        map_ofNat]
    have hsub : ∀ P Q : MvPolynomial (Fin 3) ℝ, ∑ l : Fin 3, pderiv l (pderiv l (P - Q)) =
        ∑ l : Fin 3, pderiv l (pderiv l P) - ∑ l : Fin 3, pderiv l (pderiv l Q) := by
      intro P Q; simp [Finset.sum_sub_distrib]
    have hCm : ∀ (a : ℝ) (P : MvPolynomial (Fin 3) ℝ), ∑ l : Fin 3, pderiv l (pderiv l (C a * P)) =
        C a * ∑ l : Fin 3, pderiv l (pderiv l P) := by
      intro a P; simp [Derivation.leibniz, pderiv_C, Finset.mul_sum]
    rw [upPart, hsub, hCm, lap_X_mul, lap_nsq_mul, hE, hl, hWl]
    linear_combination (-pderiv i Y) * hc


lemma evalE_X_mul_sphere {d : ℕ} (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) (s : sphere (0 : Ed 3) 1) :
    evalE (X i * Y) s = evalE (upPart d i Y) s + (1 / (2 * d + 3 : ℝ)) * evalE (pderiv i Y) s := by
  have hs : evalE nsqPoly s = 1 := by rw [evalE_nsqPoly, norm_eq_of_mem_sphere]; simp
  simp only [upPart, evalE, map_sub, map_mul, eval_C] at hs ⊢
  rw [hs]; ring

/-! ### Orthogonality on the sphere -/

lemma integral_mul_eq_zero_of_sphProjPoly {k : ℕ} {h : Ed 3 → ℝ} (hh : Continuous h)
    (h0 : sphProjPoly k h = 0) {Q : MvPolynomial (Fin 3) ℝ} (hQ : Q ∈ harmonicPoly k) :
    ∫ s, h s * evalE Q s ∂sphMeas = 0 := by
  have := integral_sub_sphProj_mul_eq_zero (memLp_of_continuousOn hh.continuousOn) hQ
  simpa [sphProj, h0, evalE] using this

/-- If the modes `d` and `d + 2` of `h` vanish, `h ⟂ ∂ᵢY` and `h ⟂ Xᵢ Y` for `Y` harmonic of
degree `d + 1`. -/
lemma integral_mul_pderiv_eq_zero {d : ℕ} {h : Ed 3 → ℝ} (hh : Continuous h)
    (h0 : sphProjPoly d h = 0) {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly (d + 1))
    (i : Fin 3) : ∫ s, h s * evalE (pderiv i Y) s ∂sphMeas = 0 :=
  integral_mul_eq_zero_of_sphProjPoly hh h0 (pderiv_mem_harmonicPoly hY i)

lemma integral_mul_X_mul_eq_zero {d : ℕ} {h : Ed 3 → ℝ} (hh : Continuous h)
    (h0 : sphProjPoly d h = 0) (h2 : sphProjPoly (d + 2) h = 0) {Y : MvPolynomial (Fin 3) ℝ}
    (hY : Y ∈ harmonicPoly (d + 1)) (i : Fin 3) :
    ∫ s, h s * evalE (X i * Y) s ∂sphMeas = 0 := by
  have e : ∀ s : sphere (0 : Ed 3) 1, h s * evalE (X i * Y) s =
      h s * evalE (upPart d i Y) s + (1 / (2 * d + 3 : ℝ)) * (h s * evalE (pderiv i Y) s) := by
    intro s; rw [evalE_X_mul_sphere (d := d)]; ring
  simp_rw [e]
  rw [integral_add (f := fun s : sphere (0 : Ed 3) 1 => h s * evalE (upPart d i Y) s)
      (g := fun s : sphere (0 : Ed 3) 1 => (1 / (2 * d + 3 : ℝ)) * (h s * evalE (pderiv i Y) s))
      (integrable_sphere (g := fun x => h x * evalE (upPart d i Y) x) (hh.mul (continuous_evalE _)))
      ((integrable_sphere (g := fun x => h x * evalE (pderiv i Y) x)
        (hh.mul (continuous_evalE _))).const_mul _), integral_const_mul,
    integral_mul_eq_zero_of_sphProjPoly hh h2 (upPart_mem hY i),
    integral_mul_pderiv_eq_zero hh h0 hY i]
  ring

/-! ### Modes of modes -/

lemma sphProjPoly_evalE_of_ne {j k : ℕ} (hjk : j ≠ k) {P : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicPoly k) : sphProjPoly j (evalE P) = 0 := by
  rw [sphProjPoly_eq_sum j (memLp_of_continuousOn (continuous_evalE P).continuousOn)]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [integral_harmonic_mul_eq_zero (Ne.symm hjk) hP (harmBasis_mem j b), zero_smul]

lemma sphProjPoly_fibreProj (j k : ℕ) (u : Phase 3 → ℝ) (x : Ed 3) {ρ : ℝ} (hρ : 0 < ρ) :
    sphProjPoly j (fun η => fibreProj k u (x, ρ • η)) =
      if j = k then sphProjPoly k (fun η => u (x, ρ • η)) else 0 := by
  rw [sphProjPoly_congr j (h' := evalE (sphProjPoly k (fun η => u (x, ρ • η)))) fun s hs => by
    simpa [sphProj] using fibreProj_smul_sphere k u x hρ ⟨s, hs⟩]
  split_ifs with h
  · subst h; exact sphProjPoly_of_mem (sphProjPoly_mem _ _)
  · exact sphProjPoly_evalE_of_ne h (sphProjPoly_mem _ _)

lemma sphProjPoly_eq_zero_of_fibreProj {k : ℕ} {w : Phase 3 → ℝ} (hw : ∀ p, fibreProj k w p = 0)
    (x : Ed 3) {ρ : ℝ} (hρ : 0 < ρ) : sphProjPoly k (fun η => w (x, ρ • η)) = 0 :=
  eq_zero_of_forall_sphere (sphProjPoly_isHomogeneous _ _) fun s => by
    have := fibreProj_smul_sphere k w x hρ s
    rw [hw] at this
    simpa [sphProj] using this.symm

/-! ### Integration by parts on the unit sphere -/

lemma radialBump_eq_zero_of_not_mem {s : ℝ} (hs : s < 2 ∨ 3 < s) : radialBump s = 0 := by
  have : s ∉ Function.support radialBump := by
    rw [radialBump.support_eq, mem_ball, Real.dist_eq, not_lt]
    change 1 / 2 ≤ |s - 5 / 2|
    rcases hs with hs | hs
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simpa using this

lemma deriv_radialBump_eq_zero_of_not_mem {s : ℝ} (hs : s < 2 ∨ 3 < s) :
    deriv (fun t => radialBump t) s = 0 := by
  have hev : (fun t => radialBump t) =ᶠ[𝓝 s] fun _ => 0 := by
    rcases hs with hs | hs
    · filter_upwards [Iio_mem_nhds hs] with t ht using radialBump_eq_zero_of_not_mem (Or.inl ht)
    · filter_upwards [Ioi_mem_nhds hs] with t ht using radialBump_eq_zero_of_not_mem (Or.inr ht)
  rw [hev.deriv_eq]; simp

/-- **Polar coordinates for an angular integrand.**
`∫_{ℝ³} ρ(|x|) Φ(x/|x|) = (∫_{S²} Φ) ∫_0^∞ r² ρ(r) dr`. -/
lemma integral_radial_mul_angular (ρ : ℝ → ℝ) (Φ : Ed 3 → ℝ) :
    ∫ x : Ed 3, ρ ‖x‖ * Φ (‖x‖⁻¹ • x) =
      (∫ s, Φ s ∂sphMeas) * ∫ r in Ioi (0 : ℝ), r ^ 2 * ρ r := by
  set μ : Measure (Ed 3) := volume
  set g : sphere (0 : Ed 3) 1 × Ioi (0 : ℝ) → ℝ := fun p => Φ p.1 * ρ p.2
  calc ∫ x : Ed 3, ρ ‖x‖ * Φ (‖x‖⁻¹ • x)
      = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), ρ ‖x.1‖ * Φ (‖x.1‖⁻¹ • x.1) ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x => ρ ‖x‖ * Φ (‖x‖⁻¹ • x)), restrict_compl_singleton]
    _ = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), g (homeomorphUnitSphereProd (Ed 3) x)
          ∂(μ.comap (↑)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [g, homeomorphUnitSphereProd_apply_fst_coe,
          homeomorphUnitSphereProd_apply_snd_coe]
        ring
    _ = ∫ p, g p ∂(sphMeas.prod (Measure.volumeIoiPow (finrank ℝ (Ed 3) - 1))) :=
        μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) g
    _ = (∫ s, Φ s ∂sphMeas) * ∫ r : Ioi (0 : ℝ), ρ r ∂(Measure.volumeIoiPow 2) := by
        rw [finrank_Ed3]
        exact integral_prod_mul (fun s : sphere (0 : Ed 3) 1 => Φ s) (fun r : Ioi (0 : ℝ) => ρ r)
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ 2) • ρ a,
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Component `i` of the tangential field `|ζ|² c − ⟨c, ζ⟩ ζ`, times `Y`. -/
def tanPoly (c : Fin 3 → ℝ) (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  (C (c i) * nsqPoly - (∑ l, C (c l) * X l) * X i) * Y

lemma evalE_tanPoly (c : Fin 3 → ℝ) (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) (ζ : Ed 3) :
    evalE (tanPoly c i Y) ζ =
      (c i * ∑ l, ζ l ^ 2 - (∑ l, c l * ζ l) * ζ i) * evalE Y ζ := by
  simp [tanPoly, evalE, nsqPoly]

lemma evalE_pderiv_tanPoly (c : Fin 3 → ℝ) (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) (ζ : Ed 3) :
    evalE (pderiv i (tanPoly c i Y)) ζ =
      (c i * ζ i - ∑ l, c l * ζ l) * evalE Y ζ +
        (c i * ∑ l, ζ l ^ 2 - (∑ l, c l * ζ l) * ζ i) * evalE (pderiv i Y) ζ := by
  have h2 : ∀ l : Fin 3, pderiv l (2 : MvPolynomial (Fin 3) ℝ) = 0 := fun l => by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  fin_cases i <;>
  simp [tanPoly, evalE, nsqPoly, Fin.sum_univ_three, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Pi.single_apply, h2] <;> ring

/-- The normalisation `ζ ↦ ζ / |ζ|`. -/
def nrm (ζ : Ed 3) : Ed 3 := ‖ζ‖⁻¹ • ζ

/-- The derivative of `nrm` at `ζ` in direction `eᵢ`. -/
def dnrm (ζ : Ed 3) (i : Fin 3) : Ed 3 :=
  ‖ζ‖⁻¹ • EuclideanSpace.single i 1 - (ζ i / ‖ζ‖ ^ 3) • ζ

lemma hasDerivAt_nrm_line {ζ : Ed 3} (hζ : ζ ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => nrm (ζ + t • EuclideanSpace.single i 1)) (dnrm ζ i) 0 := by
  set v : Ed 3 := EuclideanSpace.single i 1
  have hl : HasDerivAt (fun t : ℝ => ζ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ
  have hsq := hl.norm_sq
  simp only [zero_smul, add_zero] at hsq
  have hn0 : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  have hsq0 : ‖ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  have hn : HasDerivAt (fun t : ℝ => ‖ζ + t • v‖) (2 * inner ℝ ζ v / (2 * ‖ζ‖)) 0 := by
    have := hsq.sqrt (by simpa using hsq0)
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at this
    exact this
  have hinv := hn.inv (by simpa using hn0)
  have hs := hinv.smul hl
  simp only [zero_smul, add_zero] at hs
  convert hs using 1
  · funext t; simp [nrm]
  have hi : inner ℝ ζ v = ζ i := by simp [v, EuclideanSpace.inner_single_right]
  simp only [Pi.inv_apply, zero_smul, add_zero]
  rw [hi]
  show ‖ζ‖⁻¹ • v - (ζ i / ‖ζ‖ ^ 3) • ζ = _
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

lemma continuousAt_nrm {ζ : Ed 3} (hζ : ζ ≠ 0) : ContinuousAt nrm ζ :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hζ)).smul continuousAt_id

lemma continuousAt_dnrm {ζ : Ed 3} (hζ : ζ ≠ 0) (i : Fin 3) :
    ContinuousAt (fun z => dnrm z i) ζ := by
  have hn : ContinuousAt (fun z : Ed 3 => ‖z‖) ζ := continuous_norm.continuousAt
  have hn0 : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  have hi : Continuous fun z : Ed 3 => z i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  unfold dnrm
  exact ((hn.inv₀ hn0).smul continuousAt_const).sub
    ((hi.continuousAt.div (hn.pow 3) (pow_ne_zero 3 hn0)).smul continuousAt_id)

section IBP

variable (c : Fin 3 → ℝ) (Y : MvPolynomial (Fin 3) ℝ) (h : Ed 3 → ℝ) (i : Fin 3)

/-- The integrand `a(|ζ|²) Vᵢ(ζ) Y(ζ) h(ζ/|ζ|)`. -/
def ibpF (ζ : Ed 3) : ℝ := radialBump (‖ζ‖ ^ 2) * evalE (tanPoly c i Y) ζ * h (nrm ζ)

/-- Its derivative in direction `eᵢ`. -/
def ibpG (ζ : Ed 3) : ℝ :=
  (deriv (fun t => radialBump t) (‖ζ‖ ^ 2) * (2 * ζ i) * evalE (tanPoly c i Y) ζ +
      radialBump (‖ζ‖ ^ 2) * evalE (pderiv i (tanPoly c i Y)) ζ) * h (nrm ζ) +
    radialBump (‖ζ‖ ^ 2) * evalE (tanPoly c i Y) ζ * fderiv ℝ h (nrm ζ) (dnrm ζ i)

variable {c Y h i}

lemma ibp_open : IsOpen {ζ : Ed 3 | ‖ζ‖ < 1} := isOpen_lt continuous_norm continuous_const

lemma ibpF_eq_zero {ζ : Ed 3} (hζ : ‖ζ‖ < 1 ∨ 2 < ‖ζ‖) : ibpF c Y h i ζ = 0 := by
  have : ‖ζ‖ ^ 2 < 2 ∨ 3 < ‖ζ‖ ^ 2 := by
    rcases hζ with hζ | hζ
    · left; nlinarith [norm_nonneg ζ]
    · right; nlinarith
  simp [ibpF, radialBump_eq_zero_of_not_mem this]

lemma ibpG_eq_zero {ζ : Ed 3} (hζ : ‖ζ‖ < 1 ∨ 2 < ‖ζ‖) : ibpG c Y h i ζ = 0 := by
  have : ‖ζ‖ ^ 2 < 2 ∨ 3 < ‖ζ‖ ^ 2 := by
    rcases hζ with hζ | hζ
    · left; nlinarith [norm_nonneg ζ]
    · right; nlinarith
  simp [ibpG, radialBump_eq_zero_of_not_mem this, deriv_radialBump_eq_zero_of_not_mem this]

lemma hasCompactSupport_ibpF : HasCompactSupport (ibpF c Y h i) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Ed 3) 2) fun ζ hζ => by
    rw [mem_closedBall, dist_zero_right, not_le] at hζ
    exact ibpF_eq_zero (Or.inr hζ)

lemma hasCompactSupport_ibpG : HasCompactSupport (ibpG c Y h i) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Ed 3) 2) fun ζ hζ => by
    rw [mem_closedBall, dist_zero_right, not_le] at hζ
    exact ibpG_eq_zero (Or.inr hζ)

lemma ibpF_eventually_zero {ζ : Ed 3} (hζ : ‖ζ‖ < 1) : ibpF c Y h i =ᶠ[𝓝 ζ] fun _ => 0 := by
  filter_upwards [ibp_open.mem_nhds hζ] with z hz using ibpF_eq_zero (Or.inl hz)

lemma ibpG_eventually_zero {ζ : Ed 3} (hζ : ‖ζ‖ < 1) : ibpG c Y h i =ᶠ[𝓝 ζ] fun _ => 0 := by
  filter_upwards [ibp_open.mem_nhds hζ] with z hz using ibpG_eq_zero (Or.inl hz)

lemma continuous_ibpF (hh : Continuous h) : Continuous (ibpF c Y h i) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  by_cases hζ : ‖ζ‖ < 1
  · exact continuousAt_const.congr (ibpF_eventually_zero hζ).symm
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; exact hζ zero_lt_one
  have hb : Continuous fun z : Ed 3 => radialBump (‖z‖ ^ 2) := radialBump.continuous.comp (by fun_prop)
  exact (hb.continuousAt.mul (continuous_evalE _).continuousAt).mul
    (hh.continuousAt.comp (continuousAt_nrm hζ0))

lemma continuous_ibpG (hh : ContDiff ℝ 1 h) : Continuous (ibpG c Y h i) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  by_cases hζ : ‖ζ‖ < 1
  · exact continuousAt_const.congr (ibpG_eventually_zero hζ).symm
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; exact hζ zero_lt_one
  have hb : Continuous fun z : Ed 3 => radialBump (‖z‖ ^ 2) := radialBump.continuous.comp (by fun_prop)
  have hb' : Continuous fun z : Ed 3 => deriv (fun t => radialBump t) (‖z‖ ^ 2) :=
    (radialBump.contDiff (n := 1).continuous_deriv le_rfl).comp (by fun_prop)
  have hi : Continuous fun z : Ed 3 => z i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hfd : ContinuousAt (fun z => fderiv ℝ h (nrm z)) ζ :=
    (hh.continuous_fderiv one_ne_zero).continuousAt.comp (continuousAt_nrm hζ0)
  unfold ibpG
  refine ContinuousAt.add (ContinuousAt.mul ?_ (hh.continuous.continuousAt.comp (continuousAt_nrm hζ0)))
    ?_
  · exact ((hb'.mul (continuous_const.mul hi)).mul (continuous_evalE _)).continuousAt.add
      (hb.mul (continuous_evalE _)).continuousAt
  · exact (hb.mul (continuous_evalE _)).continuousAt.mul (hfd.clm_apply (continuousAt_dnrm hζ0 i))

lemma hasLineDerivAt_ibpF (hh : ContDiff ℝ 1 h) (ζ : Ed 3) :
    HasLineDerivAt ℝ (ibpF c Y h i) (ibpG c Y h i ζ) ζ (EuclideanSpace.single i 1) := by
  set v : Ed 3 := EuclideanSpace.single i 1
  have hl : Tendsto (fun t : ℝ => ζ + t • v) (𝓝 0) (𝓝 ζ) := by
    have : Continuous fun t : ℝ => ζ + t • v := by fun_prop
    simpa using this.tendsto 0
  by_cases hζ : ‖ζ‖ < 1
  · rw [ibpG_eq_zero (Or.inl hζ)]
    unfold HasLineDerivAt
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    exact (ibpF_eventually_zero hζ).comp_tendsto hl
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; exact hζ zero_lt_one
  have ha : HasDerivAt (fun t : ℝ => radialBump (‖ζ + t • v‖ ^ 2))
      (deriv (fun t => radialBump t) (‖ζ‖ ^ 2) * (2 * ζ i)) 0 := by
    have := hasLineDerivAt_radial (c := fun t => radialBump t)
      (radialBump.contDiff (n := 1).differentiable one_ne_zero) ζ v
    have hi : inner ℝ ζ v = ζ i := by simp [v, EuclideanSpace.inner_single_right]
    rw [hi] at this
    exact this
  have hb : HasDerivAt (fun t : ℝ => evalE (tanPoly c i Y) (ζ + t • v))
      (evalE (pderiv i (tanPoly c i Y)) ζ) 0 := by
    have := hasDerivAt_evalE_line (tanPoly c i Y) ζ v
    convert this using 1
    simp [v, PiLp.single_apply]
  have hc : HasDerivAt (fun t : ℝ => h (nrm (ζ + t • v))) (fderiv ℝ h (nrm ζ) (dnrm ζ i)) 0 := by
    have hd : HasFDerivAt h (fderiv ℝ h (nrm ζ)) (nrm (ζ + (0 : ℝ) • v)) := by
      simpa using (hh.differentiable one_ne_zero (nrm ζ)).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_nrm_line hζ0 i)
  have := (ha.mul hb).mul hc
  unfold HasLineDerivAt ibpF ibpG
  convert this using 1
  simp only [zero_smul, add_zero, Pi.mul_apply]

/-- `∫ ∂ᵢ(ibpF) = 0`. -/
lemma integral_ibpG (hh : ContDiff ℝ 1 h) : ∫ ζ, ibpG c Y h i ζ = 0 := by
  have hG := (continuous_ibpG (c := c) (Y := Y) (i := i) hh).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Ed 3))) hasCompactSupport_ibpG
  have hF := (continuous_ibpF (c := c) (Y := Y) (i := i) hh.continuous).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Ed 3))) hasCompactSupport_ibpF
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Ed 3))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (v := EuclideanSpace.single i 1) (f := fun _ => (1 : ℝ)) (f' := fun _ => 0)
    (g := ibpF c Y h i) (g' := ibpG c Y h i) (by simp)
    (by simpa using hG) (by simpa using hF)
    (fun x _ => by unfold HasLineDerivAt; simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (fun x _ => hasLineDerivAt_ibpF hh x)
  simpa using key

end IBP

/-- The angular integrand of the sphere identity. -/
def angPhi (c : Fin 3 → ℝ) (Y : MvPolynomial (Fin 3) ℝ) (h : Ed 3 → ℝ) (D : ℕ) (s : Ed 3) : ℝ :=
  evalE Y s * ∑ j, (c j - (∑ l, c l * s l) * s j) * fderiv ℝ h s (EuclideanSpace.single j 1) +
    h s * (∑ l, c l * evalE (pderiv l Y) s - (D + 2) * (∑ l, c l * s l) * evalE Y s)

lemma eq_sum_single (s : Ed 3) : s = ∑ j, s j • EuclideanSpace.single j (1 : ℝ) := by
  ext k; simp [Pi.single_apply]

lemma sum_ibpG_smul {c : Fin 3 → ℝ} {D : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y.IsHomogeneous D)
    (h : Ed 3 → ℝ) {r : ℝ} (hr : 0 < r) {s : Ed 3} (hs : ‖s‖ = 1) :
    ∑ i, ibpG c Y h i (r • s) = radialBump (r ^ 2) * r ^ (D + 1) * angPhi c Y h D s := by
  have hn : ‖r • s‖ = r := by rw [norm_smul, hs, mul_one, Real.norm_of_nonneg hr.le]
  have hnrm : nrm (r • s) = s := by
    rw [nrm, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hs2 : ∑ l, s l ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq s
    rw [hs] at this
    have h1 := congrArg (· ^ 2) this
    simp only [one_pow] at h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  set L : Fin 3 → ℝ := fun j => fderiv ℝ h s (EuclideanSpace.single j 1)
  have hLs : fderiv ℝ h s s = ∑ j, s j * L j := by
    have e := congrArg (fderiv ℝ h s) (eq_sum_single s)
    rw [e]; simp [map_sum, L]
  set q := r⁻¹ with hqdef
  have hq : r * q = 1 := mul_inv_cancel₀ hr.ne'
  have hdn : ∀ i, fderiv ℝ h s (dnrm (r • s) i) = q * (L i - s i * ∑ j, s j * L j) := by
    intro i
    simp only [dnrm, hn, map_sub, map_smul, smul_eq_mul, PiLp.smul_apply, hLs]
    simp only [L, hqdef]
    field_simp
  have hE := sum_mul_evalE_pderiv hY s
  have hY' := evalE_smul_arg hY r s
  have hco : ∀ l, (r • s) l = r * s l := fun l => by simp
  simp only [ibpG, hn, hnrm, hdn, evalE_tanPoly, evalE_pderiv_tanPoly, hco, hY', angPhi]
  have hr0 : r ≠ 0 := hr.ne'
  rcases D with _ | d
  · have hp : ∀ l, pderiv l Y = 0 := pderiv_eq_zero_of_isHomogeneous_zero hY
    have h0 : ∀ x, evalE (0 : MvPolynomial (Fin 3) ℝ) x = 0 := fun x => by simp [evalE]
    simp only [hp, h0] at hE ⊢
    simp only [Fin.sum_univ_three] at hs2 hE ⊢
    linear_combination (radialBump (r ^ 2) * r ^ 1 * (evalE Y s * (c 0 * L 0 + c 1 * L 1 + c 2 * L 2))) * hs2 +
      (radialBump (r ^ 2) * r ^ 1 * evalE Y s *
        ((c 0 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 0) *
          (L 0 - s 0 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)) +
         (c 1 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 1) *
          (L 1 - s 1 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)) +
         (c 2 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 2) *
          (L 2 - s 2 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)))) * hq
  · have hP' : ∀ l, evalE (pderiv l Y) (r • s) = r ^ d * evalE (pderiv l Y) s := fun l => by
      simpa using evalE_smul_arg (hY.pderiv (i := l)) r s
    simp only [hP']
    simp only [Fin.sum_univ_three] at hs2 hE ⊢
    linear_combination (radialBump (r ^ 2) * r ^ (d + 2) * (h s * (c 0 * evalE (pderiv 0 Y) s +
        c 1 * evalE (pderiv 1 Y) s + c 2 * evalE (pderiv 2 Y) s) +
        evalE Y s * (c 0 * L 0 + c 1 * L 1 + c 2 * L 2))) * hs2 -
      (radialBump (r ^ 2) * r ^ (d + 2) * h s * (c 0 * s 0 + c 1 * s 1 + c 2 * s 2)) * hE +
      (radialBump (r ^ 2) * r ^ (d + 2) * evalE Y s *
        ((c 0 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 0) *
          (L 0 - s 0 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)) +
         (c 1 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 1) *
          (L 1 - s 1 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)) +
         (c 2 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 2) *
          (L 2 - s 2 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)))) * hq


/-- **Integration by parts on `S²`.** For `h ∈ C¹(ℝ³)`, `Y` homogeneous of degree `D` and
`c ∈ ℝ³`: `∫_{S²} Y (c − ⟨c,s⟩s)·∇h + h (c·∇Y − (D+2)⟨c,s⟩Y) dσ = 0`. -/
theorem integral_sphere_ibp {h : Ed 3 → ℝ} (hh : ContDiff ℝ 1 h) {D : ℕ}
    {Y : MvPolynomial (Fin 3) ℝ} (hY : Y.IsHomogeneous D) (c : Fin 3 → ℝ) :
    ∫ s, angPhi c Y h D s ∂sphMeas = 0 := by
  have hsum : ∫ ζ : Ed 3, ∑ i, ibpG c Y h i ζ = 0 := by
    rw [integral_finsetSum _ fun i _ =>
      (continuous_ibpG hh).integrable_of_hasCompactSupport hasCompactSupport_ibpG]
    exact Finset.sum_eq_zero fun i _ => integral_ibpG hh
  have hpt : ∀ ζ : Ed 3, ∑ i, ibpG c Y h i ζ =
      (fun r => radialBump (r ^ 2) * r ^ (D + 1)) ‖ζ‖ * angPhi c Y h D (‖ζ‖⁻¹ • ζ) := by
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      simp [ibpG_eq_zero (Or.inl (by simp : ‖(0 : Ed 3)‖ < 1))]
    have hr : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    have hs : ‖‖ζ‖⁻¹ • ζ‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    have := sum_ibpG_smul (c := c) hY h hr hs
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at this
    rw [this]
  simp_rw [hpt] at hsum
  have hpolar := integral_radial_mul_angular (fun r => radialBump (r ^ 2) * r ^ (D + 1))
    (angPhi c Y h D)
  rw [hpolar] at hsum
  have hpos := radial_factor_pos (D + 1)
  rcases mul_eq_zero.mp hsum with h0 | h0
  · exact h0
  · exact absurd h0 hpos.ne'

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
