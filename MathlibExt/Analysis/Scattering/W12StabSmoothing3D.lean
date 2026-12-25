/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12MollifiedRate3D

/-!
# Explicit smoothing bounds for stability of the 3D `W^{1,2}` Calderón problem (SB1)

CAL-STAB-ROUGH-W12-3D, rung SB1 (paper `PAPER_STABILITY.md`, §4.1 = Q1 and §4.2 = Lemma U, plus
the product-rule modulus of §4.7). Everything is stated with explicit constants and with the
mollifier `ρ_ε = molKer T`, `ε = molEps T`, of the qualitative uniqueness proof (RC1, #1322).

* `integral_sq_sub_molH_le_modulus`: **explicit mollifier rate (Q1).** If `h ∈ L²(ℝ³)` has weak
  gradient `a ∈ L²` and `∫ ‖a(· − z) − a‖² ≤ δ` for `|z| ≤ ε`, then `∫ (h − ρ_ε ⋆ h)² ≤ 81 ε² δ`.
  `integral_sq_sub_molH_le_omega`: the same with a modulus, `≤ 81 ε² ω(ε)²` (`ω` monotone).
  This is the quantitative form of RC1's `tendsto_sq_mul_integral_sq_sub_molH`, reusing its
  fixed-`s` estimate `integral_sq_sub_molH_le_of`. (The paper's constant is `1/4` and its
  argument is `ω(2ε)`; the constant `81` is what the reused route gives. Only explicitness is used
  downstream.)
* `lintegral_sq_sub_molH_le_translate`: **`‖f − ρ_ε ⋆ f‖₂² ≤ sup_{|z|≤ε} ‖τ_z f − f‖₂²`** for
  every `f ∈ L²(ℝ³)` (Jensen + Tonelli; no smoothness).
* `sq_molH_le`, `integral_sq_molKer`: `(ρ_ε ⋆ g)(x)² ≤ ‖ρ_ε‖₂² ‖g‖₂²` and
  `‖ρ_ε‖₂² = ε⁻³ ‖ρ₁‖₂²`.
* `setLIntegral_sq_le_of_bounded`: **abstract Lemma U.** `‖φ‖ ≤ K` ⇒
  `∫_{λ ≤ ‖g‖²} ‖g‖² ≤ 2 ∫ ‖g − φ‖² + 2 K² ∫ ‖g‖² / λ` (any measure, any normed target).
* `setLIntegral_sq_le_lemmaU`: **Lemma U (§4.2)** for `g ∈ L²(ℝ³)`:
  `∫_{λ ≤ g²} g² ≤ 2 δ + 2 ε⁻³ ‖ρ₁‖₂² ‖g‖₂⁴ / λ` when `‖τ_z g − g‖₂² ≤ δ` on `|z| ≤ ε`.
* `lintegral_sq_mul_sub_mul_le`: **product-rule modulus (§4.7)**, pointwise-abstract form:
  `‖φ' u' − φ u‖₂² ≤ 3 B² ‖u' − u‖₂² + 12 B² ∫_{λ<|u'|} u'² + 3 λ² ‖φ' − φ‖₂²` when `|φ|, |φ'| ≤ B`
  (applied with `φ' = τ_y φ`, `u' = τ_y u`).

All integrals of squares are `lintegral`s of `ENNReal.ofReal`, so no integrability side
conditions are needed in the abstract statements.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabSmoothing3D

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal _root_.InnerProductSpace

open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the explicit mollifier rate (Q1) -/

/-- A component of a vector difference is bounded by the vector difference. -/
theorem sq_inner_single_sub_le (v w : R3) (m : Fin 3) :
    (inner ℝ v (EuclideanSpace.single m (1 : ℝ)) - inner ℝ w (EuclideanSpace.single m (1 : ℝ))) ^ 2
      ≤ ‖v - w‖ ^ 2 := by
  rw [← inner_sub_left]
  have h := abs_real_inner_le_norm (v - w) (EuclideanSpace.single m (1 : ℝ))
  have h1 : ‖EuclideanSpace.single m (1 : ℝ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

variable {h : R3 → ℝ} {a : R3 → R3}

/-- **Explicit mollifier rate (Q1)**: if the weak gradient `a ∈ L²` of `h ∈ L²` has translation
defect `∫ ‖a(· − z) − a‖² ≤ δ` for all `|z| ≤ ε`, then `∫ (h − ρ_ε ⋆ h)² ≤ 81 ε² δ`. -/
theorem integral_sq_sub_molH_le_modulus (hh : MemLp h 2 volume) (hw : HasWeakGrad h a)
    (ha : MemLp a 2 volume) (T : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ∀ z : R3, ‖z‖ ≤ molEps T →
      ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤ ENNReal.ofReal δ) :
    ∫ x, (h x - molH T h x) ^ 2 ≤ 81 * molEps T ^ 2 * δ := by
  have ham2 : ∀ m : Fin 3, MemLp (fun x => inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ)))
      2 volume := fun m => ha.inner_const _
  have hzm : ∀ z : R3, ‖z‖ ≤ molEps T → ∀ m : Fin 3, ∫⁻ x, ENNReal.ofReal
      ((inner ℝ (a (x - z)) (EuclideanSpace.single m (1 : ℝ)) -
        inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) ≤ ENNReal.ofReal δ :=
    fun z hzε m => le_trans (lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (sq_inner_single_sub_le _ _ m)) (hz z hzε)
  have hd : Tendsto (fun s => ∫ x, (molH s h x - h x) ^ 2) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs, sq_abs] using tendsto_integral_sq_molH_sub hh
  have hes : ∀ m : Fin 3, Tendsto (fun s => ∫ x, (molH s (fun y =>
      inner ℝ (a y) (EuclideanSpace.single m (1 : ℝ))) x -
        inner ℝ (a x) (EuclideanSpace.single m (1 : ℝ))) ^ 2) atTop (𝓝 0) := fun m => by
    simpa [Real.norm_eq_abs, sq_abs] using tendsto_integral_sq_molH_sub (ham2 m)
  have hlim := ((hd.const_mul 3).add (((tendsto_finsetSum Finset.univ fun m _ =>
    (((hes m).const_mul 2).add_const δ).const_mul 9).const_mul (molEps T ^ 2)).const_mul
      3)).add (hd.const_mul 3)
  have key := ge_of_tendsto' hlim fun s => integral_sq_sub_molH_le_of hh hw ha T s hδ hzm
  simp only [mul_zero, zero_add, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at key
  calc ∫ x, (h x - molH T h x) ^ 2 ≤ 3 * (molEps T ^ 2 * ((3 : ℝ) * (9 * δ))) := key
    _ = 81 * molEps T ^ 2 * δ := by ring

/-- **Explicit mollifier rate with a modulus**: if `∫ ‖a(· − z) − a‖² ≤ ω(|z|)²` for all `z`, with
`ω` monotone and nonnegative, then `∫ (h − ρ_ε ⋆ h)² ≤ 81 ε² ω(ε)²`. -/
theorem integral_sq_sub_molH_le_omega (hh : MemLp h 2 volume) (hw : HasWeakGrad h a)
    (ha : MemLp a 2 volume) {ω : ℝ → ℝ} (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤ ENNReal.ofReal (ω ‖z‖ ^ 2))
    (T : ℝ) :
    ∫ x, (h x - molH T h x) ^ 2 ≤ 81 * molEps T ^ 2 * ω (molEps T) ^ 2 :=
  integral_sq_sub_molH_le_modulus hh hw ha T (sq_nonneg _) fun z hz =>
    (hω z).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hω0 _) (hωm hz) 2))

/-- The same in the `T`-form used by the stability proof: for `T ≥ 1`,
`T² ∫ (h − ρ_{1/T} ⋆ h)² ≤ 81 ω(1/T)²`. -/
theorem sq_mul_integral_sq_sub_molH_le_omega (hh : MemLp h 2 volume) (hw : HasWeakGrad h a)
    (ha : MemLp a 2 volume) {ω : ℝ → ℝ} (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤ ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T : ℝ} (hT : 1 ≤ T) :
    T ^ 2 * ∫ x, (h x - molH T h x) ^ 2 ≤ 81 * ω T⁻¹ ^ 2 := by
  have key := integral_sq_sub_molH_le_omega hh hw ha hωm hω0 hω T
  rw [molEps_eq T hT] at key
  have hT0 : 0 < T := by linarith
  calc T ^ 2 * ∫ x, (h x - molH T h x) ^ 2 ≤ T ^ 2 * (81 * T⁻¹ ^ 2 * ω T⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg _)
    _ = 81 * ω T⁻¹ ^ 2 := by field_simp

/-! ## Section 2: `‖f − ρ_ε ⋆ f‖₂² ≤ sup_{|z| ≤ ε} ‖τ_z f − f‖₂²` -/

/-- Pointwise Jensen: `(f x − ρ_ε ⋆ f (x))² ≤ ∫ ρ_ε(y) (f x − f(x − y))² dy`. -/
theorem sq_sub_molH_le (T : ℝ) {f : R3 → ℝ} (hf : MemLp f 2 volume) (x : R3) :
    (f x - molH T f x) ^ 2 ≤ ∫ y, molKer T y * (f x - f (x - y)) ^ 2 := by
  have hl : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hl2 : LocallyIntegrable (fun y => f y ^ 2) volume :=
    hf.integrable_sq.locallyIntegrable
  have hK := hasCompactSupport_molKer T
  have hKc := continuous_molKer T
  -- `y ↦ f (x − y)` is locally integrable, as is its square
  have hfx : MemLp (fun y => f (x - y)) 2 volume :=
    hf.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hlx : LocallyIntegrable (fun y => f (x - y)) volume :=
    hfx.locallyIntegrable (by norm_num)
  have hlx2 : LocallyIntegrable (fun y => f (x - y) ^ 2) volume :=
    hfx.integrable_sq.locallyIntegrable
  have i0 : Integrable (molKer T) := integrable_molKer T
  have i1 : Integrable fun y => molKer T y * f (x - y) :=
    hlx.integrable_smul_left_of_hasCompactSupport hKc hK
  have i2 : Integrable fun y => molKer T y * f (x - y) ^ 2 :=
    hlx2.integrable_smul_left_of_hasCompactSupport hKc hK
  have iw : Integrable fun y => molKer T y * (f x - f (x - y)) := by
    have : (fun y => molKer T y * (f x - f (x - y))) =
        fun y => molKer T y * f x - molKer T y * f (x - y) := by funext y; ring
    rw [this]; exact (i0.mul_const _).sub i1
  have iw2 : Integrable fun y => molKer T y * (f x - f (x - y)) ^ 2 := by
    have : (fun y => molKer T y * (f x - f (x - y)) ^ 2) =
        fun y => (molKer T y * f x ^ 2 - 2 * f x * (molKer T y * f (x - y))) +
          molKer T y * f (x - y) ^ 2 := by funext y; ring
    rw [this]; exact ((i0.mul_const _).sub (i1.const_mul _)).add i2
  have heq : f x - molH T f x = ∫ y, molKer T y * (f x - f (x - y)) := by
    have : (fun y => molKer T y * (f x - f (x - y))) =
        fun y => molKer T y * f x - molKer T y * f (x - y) := by funext y; ring
    rw [this, integral_sub (i0.mul_const _) i1, integral_mul_const, integral_molKer, one_mul,
      molH_apply]
  rw [heq]
  exact sq_integral_mul_le (molKer_nonneg T) (integral_molKer T) i0 iw iw2

/-- **`L²` smoothing by translation**: if `∫ (f(· − z) − f)² ≤ δ` for all `|z| ≤ ε`, then
`∫ (f − ρ_ε ⋆ f)² ≤ δ`. -/
theorem lintegral_sq_sub_molH_le_translate (T : ℝ) {f : R3 → ℝ} (hf : MemLp f 2 volume) {δ : ℝ}
    (hz : ∀ z : R3, ‖z‖ ≤ molEps T →
      ∫⁻ x, ENNReal.ofReal ((f (x - z) - f x) ^ 2) ≤ ENNReal.ofReal δ) :
    ∫⁻ x, ENNReal.ofReal ((f x - molH T f x) ^ 2) ≤ ENNReal.ofReal δ := by
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  -- joint a.e.-measurability of `(x, y) ↦ ρ_ε(y) (f x − f (x − y))²`
  have hsub : AEStronglyMeasurable (fun p : R3 × R3 => f (p.1 - p.2))
      (volume.prod volume) :=
    hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
  have hfst : AEStronglyMeasurable (fun p : R3 × R3 => f p.1) (volume.prod volume) :=
    hfm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst)
  have hF : AEMeasurable (Function.uncurry fun (x y : R3) =>
      ENNReal.ofReal (molKer T y * (f x - f (x - y)) ^ 2)) (volume.prod volume) := by
    have : AEStronglyMeasurable (fun p : R3 × R3 => molKer T p.2 * (f p.1 - f (p.1 - p.2)) ^ 2)
        (volume.prod volume) :=
      ((continuous_molKer T).comp continuous_snd).aestronglyMeasurable.mul
        ((hfst.sub hsub).pow 2)
    exact this.aemeasurable.ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal ((f x - molH T f x) ^ 2)
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (molKer T y * (f x - f (x - y)) ^ 2) := by
        refine lintegral_mono fun x => ?_
        refine (ENNReal.ofReal_le_ofReal (sq_sub_molH_le T hf x)).trans ?_
        have hm : AEStronglyMeasurable (fun y => molKer T y * (f x - f (x - y)) ^ 2) volume :=
          (continuous_molKer T).aestronglyMeasurable.mul
            ((aestronglyMeasurable_const.sub (hf.comp_measurePreserving
              (volume.measurePreserving_sub_left x)).aestronglyMeasurable).pow 2)
        rw [integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun y => mul_nonneg (molKer_nonneg T y) (sq_nonneg _)) hm]
        · exact ENNReal.ofReal_toReal_le
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (molKer T y * (f x - f (x - y)) ^ 2) :=
        lintegral_lintegral_swap hF
    _ ≤ ∫⁻ y, ENNReal.ofReal (molKer T y) * ENNReal.ofReal δ := by
        refine lintegral_mono fun y => ?_
        simp_rw [ENNReal.ofReal_mul (molKer_nonneg T y)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        by_cases hy : ‖y‖ ≤ molEps T
        · gcongr
          refine le_trans (le_of_eq ?_) (hz y hy)
          refine lintegral_congr fun x => ?_
          congr 1; ring
        · rw [molKer_eq_zero_of_le T (le_of_lt (not_le.1 hy)), ENNReal.ofReal_zero, zero_mul,
            zero_mul]
    _ = ENNReal.ofReal δ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_molKer T)
            (Eventually.of_forall (molKer_nonneg T)), integral_molKer, ENNReal.ofReal_one,
          one_mul]

/-! ## Section 3: the sup bound of `ρ_ε ⋆ g` and the scaling of `‖ρ_ε‖₂` -/

/-- **Cauchy–Schwarz**: `(ρ_ε ⋆ g)(x)² ≤ ‖ρ_ε‖₂² ‖g‖₂²`. -/
theorem sq_molH_le (T : ℝ) {g : R3 → ℝ} (hg : MemLp g 2 volume) (x : R3) :
    molH T g x ^ 2 ≤ (∫ y, molKer T y ^ 2) * ∫ y, g y ^ 2 := by
  have hK2 : MemLp (molKer T) 2 volume :=
    (continuous_molKer T).memLp_of_hasCompactSupport (hasCompactSupport_molKer T)
  have hgx : MemLp (fun y => g (x - y)) 2 volume :=
    hg.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (Eventually.of_forall (molKer_nonneg T)) (Eventually.of_forall fun y => abs_nonneg (g (x - y)))
    (by rw [ENNReal.ofReal_ofNat]; exact hK2) (by rw [ENNReal.ofReal_ofNat]; exact hgx.abs)
  have htr : ∫ y, |g (x - y)| ^ (2 : ℝ) = ∫ y, g y ^ 2 := by
    simp_rw [Real.rpow_two, sq_abs]
    exact integral_sub_left_eq_self (fun y => g y ^ 2) volume x
  rw [htr] at hcs
  simp_rw [Real.rpow_two] at hcs
  have hA : |molH T g x| ≤ ∫ y, molKer T y * |g (x - y)| := by
    rw [molH_apply]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [abs_mul, abs_of_nonneg (molKer_nonneg T y)]
  have hI0 : 0 ≤ ∫ y, molKer T y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hJ0 : 0 ≤ ∫ y, g y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have h1 : |molH T g x| ≤ (∫ y, molKer T y ^ 2) ^ (1 / 2 : ℝ) * (∫ y, g y ^ 2) ^ (1 / 2 : ℝ) :=
    hA.trans (by simpa [one_div] using hcs)
  have h1' : |molH T g x| ≤ Real.sqrt ((∫ y, molKer T y ^ 2) * ∫ y, g y ^ 2) := by
    rw [Real.sqrt_mul hI0, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; exact h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
  rwa [sq_abs, Real.sq_sqrt (mul_nonneg hI0 hJ0)] at h2

/-- **Scaling**: `‖ρ_ε‖₂² = ε⁻³ ‖ρ₁‖₂²`. -/
theorem integral_sq_molKer (T : ℝ) :
    ∫ y, molKer T y ^ 2 = (molEps T)⁻¹ ^ 3 * ∫ y, molKer 1 y ^ 2 := by
  have hε := molEps_pos T
  have hsc := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure R3)
    (fun y => molKer 1 y ^ 2) hε.le
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hsc
  simp_rw [molKer_eq_scale T, mul_pow]
  rw [integral_const_mul, hsc]
  field_simp

/-! ## Section 4: Lemma U (explicit uniform integrability) -/

/-- **Abstract Lemma U**: if `‖φ‖ ≤ K` everywhere and `0 < λ`, then
`∫_{λ ≤ ‖g‖²} ‖g‖² ≤ 2 ∫ ‖g − φ‖² + 2 K² (∫ ‖g‖²) / λ`. -/
theorem setLIntegral_sq_le_of_bounded {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {g φ : α → E} (hg : AEStronglyMeasurable g μ) {K lam : ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ K) (hlam : 0 < lam) :
    ∫⁻ x in {x | lam ≤ ‖g x‖ ^ 2}, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤
      2 * ∫⁻ x, ENNReal.ofReal (‖g x - φ x‖ ^ 2) ∂μ +
        2 * ENNReal.ofReal (K ^ 2) *
          ((∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) / ENNReal.ofReal lam) := by
  set S := {x | lam ≤ ‖g x‖ ^ 2}
  have hpt : ∀ x, ENNReal.ofReal (‖g x‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖g x - φ x‖ ^ 2) + 2 * ENNReal.ofReal (K ^ 2) := by
    intro x
    have hK : ‖φ x‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφ x) 2
    have htri : ‖g x‖ ≤ ‖g x - φ x‖ + ‖φ x‖ := by
      simpa using norm_add_le (g x - φ x) (φ x)
    have : ‖g x‖ ^ 2 ≤ 2 * ‖g x - φ x‖ ^ 2 + 2 * K ^ 2 := by
      nlinarith [norm_nonneg (g x), norm_nonneg (g x - φ x), norm_nonneg (φ x),
        sq_nonneg (‖g x - φ x‖ - ‖φ x‖)]
    calc ENNReal.ofReal (‖g x‖ ^ 2) ≤ ENNReal.ofReal (2 * ‖g x - φ x‖ ^ 2 + 2 * K ^ 2) :=
          ENNReal.ofReal_le_ofReal this
      _ = 2 * ENNReal.ofReal (‖g x - φ x‖ ^ 2) + 2 * ENNReal.ofReal (K ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hm : AEMeasurable (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) μ :=
    (hg.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hS : S = {x | ENNReal.ofReal lam ≤ ENNReal.ofReal (‖g x‖ ^ 2)} := by
    ext x; simp only [S, mem_ofPred_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).symm
  have hcheb : μ S ≤ (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) / ENNReal.ofReal lam := by
    rw [hS]
    exact meas_ge_le_lintegral_div hm (by simpa using hlam) ENNReal.ofReal_ne_top
  calc ∫⁻ x in S, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ
      ≤ ∫⁻ x in S, (2 * ENNReal.ofReal (‖g x - φ x‖ ^ 2) + 2 * ENNReal.ofReal (K ^ 2)) ∂μ :=
        lintegral_mono fun x => hpt x
    _ = ∫⁻ x in S, 2 * ENNReal.ofReal (‖g x - φ x‖ ^ 2) ∂μ + 2 * ENNReal.ofReal (K ^ 2) * μ S := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ 2 * ∫⁻ x, ENNReal.ofReal (‖g x - φ x‖ ^ 2) ∂μ + 2 * ENNReal.ofReal (K ^ 2) *
          ((∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) / ENNReal.ofReal lam) := by
        gcongr
        rw [lintegral_const_mul' _ _ (by norm_num)]
        gcongr
        exact Measure.restrict_le_self

/-- **Lemma U (paper §4.2)**: for `g ∈ L²(ℝ³)` whose translation defect is `≤ δ` on `|z| ≤ ε`, and
`0 < λ`, `∫_{λ ≤ g²} g² ≤ 2 δ + 2 ε⁻³ ‖ρ₁‖₂² ‖g‖₂⁴ / λ`. -/
theorem setLIntegral_sq_le_lemmaU (T : ℝ) {g : R3 → ℝ} (hg : MemLp g 2 volume) {δ lam : ℝ}
    (hlam : 0 < lam)
    (hz : ∀ z : R3, ‖z‖ ≤ molEps T →
      ∫⁻ x, ENNReal.ofReal ((g (x - z) - g x) ^ 2) ≤ ENNReal.ofReal δ) :
    ∫⁻ x in {x | lam ≤ g x ^ 2}, ENNReal.ofReal (g x ^ 2) ≤
      2 * ENNReal.ofReal δ + 2 * ENNReal.ofReal
        ((molEps T)⁻¹ ^ 3 * (∫ y, molKer 1 y ^ 2) * (∫ y, g y ^ 2) ^ 2 / lam) := by
  set I := ∫ y, g y ^ 2 with hI
  set k := (molEps T)⁻¹ ^ 3 * ∫ y, molKer 1 y ^ 2 with hk
  have hI0 : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
  have hk0 : 0 ≤ k := by rw [hk, ← integral_sq_molKer]; exact integral_nonneg fun y => sq_nonneg _
  have hφ : ∀ x, ‖molH T g x‖ ≤ Real.sqrt (k * I) := by
    intro x
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [hk, ← integral_sq_molKer]
    exact sq_molH_le T hg x
  have hU := setLIntegral_sq_le_of_bounded (μ := volume) hg.aestronglyMeasurable hφ hlam
  simp only [Real.norm_eq_abs, sq_abs] at hU
  have hsm := lintegral_sq_sub_molH_le_translate T hg hz
  have hgI : ∫⁻ x, ENNReal.ofReal (g x ^ 2) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _)).symm
  rw [hgI, Real.sq_sqrt (mul_nonneg hk0 hI0)] at hU
  refine hU.trans (add_le_add (by gcongr) (le_of_eq ?_))
  rw [← ENNReal.ofReal_div_of_pos hlam, mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hk0 hI0)]
  congr 2
  ring

/-! ## Section 5: the product-rule modulus (paper §4.7) -/

/-- Pointwise form: `|φ|, |φ'| ≤ B` ⇒
`(φ' u' − φ u)² ≤ 3 B² (u' − u)² + 12 B² 1_{λ<|u'|} u'² + 3 λ² (φ' − φ)²`. -/
theorem sq_mul_sub_mul_le {B lam φ φ' u u' : ℝ} (hφ : |φ| ≤ B) (hφ' : |φ'| ≤ B) :
    (φ' * u' - φ * u) ^ 2 ≤ 3 * B ^ 2 * (u' - u) ^ 2 +
      12 * B ^ 2 * ({t : ℝ | lam < |t|}.indicator (fun t => t ^ 2) u') +
        3 * lam ^ 2 * (φ' - φ) ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hφ
  have e : φ' * u' - φ * u = φ * (u' - u) + (φ' - φ) * u' := by ring
  have hA : (φ * (u' - u)) ^ 2 ≤ B ^ 2 * (u' - u) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hφ 2)
      (sq_nonneg _)
  have hd : |φ' - φ| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  by_cases hs : lam < |u'|
  · rw [indicator_of_mem (show u' ∈ {t : ℝ | lam < |t|} from hs)]
    have hC : ((φ' - φ) * u') ^ 2 ≤ 4 * B ^ 2 * u' ^ 2 := by
      rw [mul_pow]
      have : (φ' - φ) ^ 2 ≤ (2 * B) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      nlinarith [sq_nonneg u']
    rw [e]
    nlinarith [sq_nonneg (φ * (u' - u) - (φ' - φ) * u'), sq_nonneg (φ' - φ), sq_nonneg lam]
  · rw [indicator_of_notMem (show u' ∉ {t : ℝ | lam < |t|} from hs), mul_zero, add_zero]
    have hu : |u'| ≤ lam := not_lt.1 hs
    have hC : ((φ' - φ) * u') ^ 2 ≤ lam ^ 2 * (φ' - φ) ^ 2 := by
      rw [mul_pow, mul_comm (lam ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (by rw [← sq_abs u']; exact pow_le_pow_left₀ (abs_nonneg _) hu 2) (sq_nonneg _)
    rw [e]
    nlinarith [sq_nonneg (φ * (u' - u) - (φ' - φ) * u')]

/-- **Product-rule modulus (§4.7)**: if `|φ|, |φ'| ≤ B`, then (any `λ`)
`∫ (φ' u' − φ u)² ≤ 3 B² ∫ (u' − u)² + 12 B² ∫_{λ<|u'|} u'² + 3 λ² ∫ (φ' − φ)²`.
Applied with `φ' = φ(· − y)`, `u' = u(· − y)`; the middle term is Lemma U's tail of `u`. -/
theorem lintegral_sq_mul_sub_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ φ' u u' : α → ℝ} {B lam : ℝ} (hφ : ∀ x, |φ x| ≤ B) (hφ' : ∀ x, |φ' x| ≤ B)
    (hum : AEMeasurable u μ) (hu'm : AEMeasurable u' μ) :
    ∫⁻ x, ENNReal.ofReal ((φ' x * u' x - φ x * u x) ^ 2) ∂μ ≤
      ENNReal.ofReal (3 * B ^ 2) * ∫⁻ x, ENNReal.ofReal ((u' x - u x) ^ 2) ∂μ +
        ENNReal.ofReal (12 * B ^ 2) * ∫⁻ x in {x | lam < |u' x|}, ENNReal.ofReal (u' x ^ 2) ∂μ +
          ENNReal.ofReal (3 * lam ^ 2) * ∫⁻ x, ENNReal.ofReal ((φ' x - φ x) ^ 2) ∂μ := by
  set S := {x | lam < |u' x|}
  have hSm : NullMeasurableSet S μ :=
    nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable hu'm)
  have hpt : ∀ x, ENNReal.ofReal ((φ' x * u' x - φ x * u x) ^ 2) ≤
      ENNReal.ofReal (3 * B ^ 2) * ENNReal.ofReal ((u' x - u x) ^ 2) +
        (S.indicator fun x => ENNReal.ofReal (12 * B ^ 2) * ENNReal.ofReal (u' x ^ 2)) x +
          ENNReal.ofReal (3 * lam ^ 2) * ENNReal.ofReal ((φ' x - φ x) ^ 2) := by
    intro x
    have hB : 0 ≤ B := (abs_nonneg _).trans (hφ x)
    refine (ENNReal.ofReal_le_ofReal (sq_mul_sub_mul_le (lam := lam) (hφ x) (hφ' x))).trans ?_
    refine (ENNReal.ofReal_add_le).trans (add_le_add (ENNReal.ofReal_add_le.trans
      (add_le_add (le_of_eq ?_) (le_of_eq ?_))) (le_of_eq ?_))
    · exact ENNReal.ofReal_mul (by positivity)
    · by_cases hs : x ∈ S
      · rw [indicator_of_mem (show u' x ∈ {t : ℝ | lam < |t|} from hs), indicator_of_mem hs,
          ENNReal.ofReal_mul (by positivity)]
      · rw [indicator_of_notMem (show u' x ∉ {t : ℝ | lam < |t|} from hs),
          indicator_of_notMem hs, mul_zero, ENNReal.ofReal_zero]
    · exact ENNReal.ofReal_mul (by positivity)
  have m1 : AEMeasurable (fun x => ENNReal.ofReal (3 * B ^ 2) *
      ENNReal.ofReal ((u' x - u x) ^ 2)) μ :=
    (((hu'm.sub hum).pow_const 2).ennreal_ofReal).const_mul _
  have m2 : AEMeasurable (S.indicator fun x => ENNReal.ofReal (12 * B ^ 2) *
      ENNReal.ofReal (u' x ^ 2)) μ :=
    (((hu'm.pow_const 2).ennreal_ofReal).const_mul _).indicator₀ hSm
  have m12 : AEMeasurable (fun x => ENNReal.ofReal (3 * B ^ 2) *
      ENNReal.ofReal ((u' x - u x) ^ 2) + (S.indicator fun x => ENNReal.ofReal (12 * B ^ 2) *
        ENNReal.ofReal (u' x ^ 2)) x) μ := m1.add m2
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left' m12, lintegral_add_left' m1, lintegral_indicator₀ hSm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end MathlibExt.Analysis.Scattering.W12StabSmoothing3D
