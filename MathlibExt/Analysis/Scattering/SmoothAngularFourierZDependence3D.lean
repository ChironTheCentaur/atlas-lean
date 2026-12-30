/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D

/-!
# `z`-dependence of the angular Fourier expansion (BR-11b-2b, piece B-2b)

`#1554` (`SmoothAngularFourierExpansion3D`) expands `b(z, θ, s)` at fixed `z` in the box modes
`e^{ikθ} e^{iπms/P}` and bounds the coefficients `c_{k,m}(z) = c_{k,m}[b(z, ·)]` on a ball from
hypotheses `‖∂θ^a ∂s^c b(z)‖ ≤ G₀ ‖z - z₀‖`. Here the coefficients are differentiated in `z`.

* `hasFDerivAt_fourierCoeffOn`: differentiation under an interval Fourier coefficient.
* `hasFDerivAt_boxCoeff`, `boxDeriv_apply`: for `b` that is `C¹` in `z` with derivative `db`
  continuous in `(θ, s)` and bounded, `∂ᵥ c_{k,m}(z) = c_{k,m}[∂ᵥ b(z, ·)]`.
* `norm_boxDeriv_le`: if each `(θ, s) ↦ ∂ᵥ b(z, θ, s)` has the regularity of `BoxSmooth` with the
  four angular derivatives bounded by `G₁ ‖v‖`, then `‖∂c_{k,m}(z)‖ ≤ 8(1 + (P/π)²) G₁ wₖ wₘ`,
  `w_n = 1/(1+n²)`.
* `norm_ampCoeff_le_of_C1`: with `b(z₀, ·) = 0`, the mean value theorem gives
  `‖c_{k,m}(z)‖ ≤ 8(1 + (P/π)²) G₁ wₖ wₘ ‖z - z₀‖`, so `Σ_{k,m} sup_{B_L} ‖c_{k,m}‖ = O(L)` from
  `C¹_z` data, with no hypothesis on `b(z)` itself.
* Truncations `T_S(z, θ, s) = Σ_{(k,m)∈S} c_{k,m}(z) e^{ikθ} e^{iπms/P}`: `hasFDerivAt_trunc` and
  the re-summed gradient bound `norm_truncDeriv_apply_le`,
  `‖∂ᵥ T_S(z, θ, s)‖ ≤ 8(1 + (P/π)²) G₁ Z² ‖v‖` uniformly in the finite set `S`, `z`, `θ`, `s`
  (`Z = Σ_n w_n`); `T_S → b` and `∂ᵥ T_S → ∂ᵥ b` pointwise on `(0, 2π] × (-P, P]`.
* `smooth_angular_fourier_z_dependence`: the B-2b headline collecting these.

## Scope

Not done here (released on `#1554`): wiring into `#1542`'s `weak_lineDeriv_factOp_le`. That needs
`HasTemperateGrowth` coefficients (`C^∞` in `z`, which `C¹_z` data cannot give), real `c` and `φ`
(pair `(k, m)` with `(-k, -m)` for real `b`, `#1554` review F1), and a cut-off in `s` (B-2c). The
convergence `T_S → T` proved here is that of the amplitude and of its gradient, not of `#1542`'s
operator. The `O(L)` bound holds only on `‖z - z₀‖ ≤ L` (it grows like `‖z - z₀‖` outside), while
`#1542`'s coefficient and gradient bounds are global in `z`: wiring also needs a cut-off `χ_L(z)`,
which adds `O(1/L) · O(L) = O(1)` to the gradient constant (`#1563` review F1). `C^∞` in `z` is
cheap: mollifying in `z` at a scale much smaller than `L` keeps every sup bound used here, since
convolution does not increase sup norms. Mathematics classical (differentiation under the
integral, mean value theorem).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D

open Real Complex MeasureTheory Set
open scoped Interval
open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## One variable: differentiating an interval Fourier coefficient -/

section OneVar

theorem continuous_fourier_neg {T : ℝ} (n : ℤ) :
    Continuous fun t : ℝ => (fourier (-n) (t : AddCircle T) : ℂ) :=
  continuous_fourier_coe (-n)

/-- The candidate derivative `(1/(b-a)) ∫_a^b e_{-n}(t) L(t) dt` of `x ↦ ĉ_n[F x]`. -/
def coeffDeriv (a b : ℝ) (L : ℝ → E →L[ℝ] ℂ) (n : ℤ) : E →L[ℝ] ℂ :=
  (1 / (b - a) : ℂ) • ∫ t in a..b, (fourier (-n) (t : AddCircle (b - a)) : ℂ) • L t

variable {a b : ℝ} (hab : a < b)

include hab in
/-- `coeffDeriv` applied to `v` is the Fourier coefficient of `t ↦ L t v`. -/
theorem coeffDeriv_apply {L : ℝ → E →L[ℝ] ℂ} (hL : Continuous L) (n : ℤ) (v : E) :
    coeffDeriv a b L n v = fourierCoeffOn hab (fun t => L t v) n := by
  rw [coeffDeriv, smul_apply, ContinuousLinearMap.intervalIntegral_apply
    (φ := fun t => (fourier (-n) (t : AddCircle (b - a)) : ℂ) • L t)
    (((continuous_fourier_neg n).smul hL).intervalIntegrable _ _),
    fourierCoeffOn_eq_integral _ _ hab, Complex.real_smul, smul_eq_mul]
  simp only [smul_apply]
  push_cast; rfl

include hab in
theorem norm_coeffDeriv_le {L : ℝ → E →L[ℝ] ℂ} {B : ℝ} (hB : ∀ t, ‖L t‖ ≤ B) (n : ℤ) :
    ‖coeffDeriv a b L n‖ ≤ B := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a)
  rw [coeffDeriv, norm_smul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := B)
    (f := fun t => (fourier (-n) (t : AddCircle (b - a)) : ℂ) • L t) (fun t _ => by
      rw [norm_smul, norm_fourier_apply, one_mul]; exact hB t)
  rw [abs_of_pos hba] at h
  have hn : ‖(1 / (b - a) : ℂ)‖ = 1 / (b - a) := by
    rw [norm_div, norm_one]; norm_cast; rw [Real.norm_of_nonneg hba.le]
  rw [hn]
  calc 1 / (b - a) * ‖∫ t in a..b, (fourier (-n) (t : AddCircle (b - a)) : ℂ) • L t‖
      ≤ 1 / (b - a) * (B * (b - a)) := by gcongr
    _ = B := by field_simp

/-- Continuity of `coeffDeriv` in a parameter. -/
theorem continuous_coeffDeriv {L : ℝ → ℝ → E →L[ℝ] ℂ}
    (hL : Continuous fun q : ℝ × ℝ => L q.1 q.2) (n : ℤ) :
    Continuous fun θ => coeffDeriv a b (L θ) n := by
  unfold coeffDeriv
  refine Continuous.const_smul (?_ : Continuous fun θ =>
    ∫ t in a..b, (fourier (-n) (t : AddCircle (b - a)) : ℂ) • L θ t) (1 / (b - a) : ℂ)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ t => (fourier (-n) (t : AddCircle (b - a)) : ℂ) • L θ t)
    (((continuous_fourier_neg (T := b - a) n).comp continuous_snd).smul hL) _ _

/-- **Differentiation under an interval Fourier coefficient.** If `x ↦ F x t` has derivative
`F' x t`, with `F x`, `F' x` continuous in `t` and `‖F' x t‖ ≤ B`, then
`x ↦ ĉ_n[F x]` has derivative `coeffDeriv a b (F' x₀) n` at `x₀`. -/
theorem hasFDerivAt_fourierCoeffOn {F : E → ℝ → ℂ} {F' : E → ℝ → E →L[ℝ] ℂ} {B : ℝ}
    (hF : ∀ x t, HasFDerivAt (fun x => F x t) (F' x t) x)
    (hFc : ∀ x, Continuous (F x)) (hF'c : ∀ x, Continuous (F' x))
    (hB : ∀ x t, ‖F' x t‖ ≤ B) (n : ℤ) (x₀ : E) :
    HasFDerivAt (fun x => fourierCoeffOn hab (F x) n) (coeffDeriv a b (F' x₀) n) x₀ := by
  have hm := continuous_fourier_neg (T := b - a) n
  simp_rw [fourierCoeffOn_eq_integral _ _ hab]
  have hreal : ∀ x, (1 / (b - a) : ℝ) • ∫ t in a..b, fourier (-n) (t : AddCircle (b - a)) • F x t
      = (1 / (b - a) : ℂ) • ∫ t in a..b, fourier (-n) (t : AddCircle (b - a)) • F x t := by
    intro x; rw [Complex.real_smul, smul_eq_mul]; push_cast; rfl
  simp_rw [hreal]
  refine (?_ : HasFDerivAt
    (fun x => ∫ t in a..b, (fourier (-n) (t : AddCircle (b - a)) : ℂ) • F x t)
    (∫ t in a..b, (fourier (-n) (t : AddCircle (b - a)) : ℂ) • F' x₀ t) x₀).const_smul
      (1 / (b - a) : ℂ)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (s := univ) (F := fun x t => (fourier (-n) (t : AddCircle (b - a)) : ℂ) • F x t)
    (F' := fun x t => (fourier (-n) (t : AddCircle (b - a)) : ℂ) • F' x t)
    (bound := fun _ => B) Filter.univ_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun x => (hm.smul (hFc x)).aestronglyMeasurable
  · exact (hm.smul (hFc x₀)).intervalIntegrable _ _
  · exact (hm.smul (hF'c x₀)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t _ x _ => ?_
    rw [norm_smul, norm_fourier_apply, one_mul]; exact hB x t
  · exact Filter.Eventually.of_forall fun t _ x _ =>
      ((hF x t).const_smul ((fourier (-n) (t : AddCircle (b - a)) : ℂ)) :)

end OneVar

/-! ## The box: `∂ᵥ c_{k,m}(z) = c_{k,m}[∂ᵥ b(z, ·)]` -/

section Box

variable {P : ℝ} (hP : 0 < P)

/-- `C¹` dependence on `z` of an amplitude `b(z, θ, s)`: derivative `db z θ s`, continuous in
`(θ, s)` (operator norm) and bounded by `G₁`. -/
structure AmpC1 (b : E → ℝ → ℝ → ℂ) (db : E → ℝ → ℝ → E →L[ℝ] ℂ) (G₁ : ℝ) : Prop where
  hasFDeriv : ∀ z θ s, HasFDerivAt (fun z => b z θ s) (db z θ s) z
  cont : ∀ z, Continuous fun q : ℝ × ℝ => b z q.1 q.2
  cont_d : ∀ z, Continuous fun q : ℝ × ℝ => db z q.1 q.2
  bound : ∀ z θ s, ‖db z θ s‖ ≤ G₁

/-- The derivative of `z ↦ c_{k,m}(z)`: inner `s`-coefficient, then `θ`-coefficient. -/
def boxDeriv (P : ℝ) (db : E → ℝ → ℝ → E →L[ℝ] ℂ) (z : E) (k m : ℤ) : E →L[ℝ] ℂ :=
  coeffDeriv 0 (2 * π) (fun θ => coeffDeriv (-P) P (db z θ) m) k

theorem continuous_slice {F : Type*} [TopologicalSpace F] {g : ℝ → ℝ → F}
    (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) (θ : ℝ) : Continuous (g θ) :=
  hg.comp (Continuous.prodMk_right θ)

include hP in
/-- **The coefficients are differentiable in `z`.** -/
theorem hasFDerivAt_boxCoeff {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (k m : ℤ) (z₀ : E) :
    HasFDerivAt (fun z => boxCoeff hP (b z) k m) (boxDeriv P db z₀ k m) z₀ := by
  have hin : ∀ z θ, HasFDerivAt (fun z => sCoeff hP (b z θ) m) (coeffDeriv (-P) P (db z θ) m) z :=
    fun z θ => hasFDerivAt_fourierCoeffOn (neg_lt_self hP) (F := fun z s => b z θ s)
      (fun z s => H.hasFDeriv z θ s) (fun z => continuous_slice (H.cont z) θ)
      (fun z => continuous_slice (H.cont_d z) θ) (fun z s => H.bound z θ s) m z
  exact hasFDerivAt_fourierCoeffOn Real.two_pi_pos (F := fun z θ => sCoeff hP (b z θ) m) hin
    (fun z => continuous_sCoeff hP (H.cont z) m) (fun z => continuous_coeffDeriv (H.cont_d z) m)
    (fun z θ => norm_coeffDeriv_le (neg_lt_self hP) (fun s => H.bound z θ s) m) k z₀

include hP in
/-- `∂ᵥ c_{k,m}(z) = c_{k,m}[∂ᵥ b(z, ·)]`. -/
theorem boxDeriv_apply {db : E → ℝ → ℝ → E →L[ℝ] ℂ}
    (hd : ∀ z, Continuous fun q : ℝ × ℝ => db z q.1 q.2) (z : E) (k m : ℤ) (v : E) :
    boxDeriv P db z k m v = boxCoeff hP (fun θ s => db z θ s v) k m := by
  rw [boxDeriv, coeffDeriv_apply Real.two_pi_pos (continuous_coeffDeriv (hd z) m)]
  unfold boxCoeff tCoeff
  congr 1
  funext θ
  rw [coeffDeriv_apply (neg_lt_self hP) (continuous_slice (hd z) θ)]
  rfl

end Box

/-! ## Size of the derivative, and smallness on a ball from `C¹_z` data -/

section Size

variable {P : ℝ} (hP : 0 < P)

theorem four_boxSize_eq (P x : ℝ) : 4 * boxSize P x x x x = ampConst P * x := by
  unfold boxSize ampConst; ring

/-- Angular regularity of the `z`-derivative: for each `z` and `v`, `(θ, s) ↦ ∂ᵥ b(z, θ, s)` has
the regularity of `BoxSmooth`, with its `∂s²`, `∂θ²`, `∂s²∂θ²` derivatives bounded by `G₁ ‖v‖`. -/
structure AmpDerivSmooth (P : ℝ) (db : E → ℝ → ℝ → E →L[ℝ] ℂ) (G₁ : ℝ) where
  /-- The `BoxSmooth` data of `∂ᵥ b(z, ·)`. -/
  sm : ∀ z v, BoxSmooth P fun θ s => db z θ s v
  hss : ∀ z v θ s, ‖(sm z v).gss θ s‖ ≤ G₁ * ‖v‖
  htt : ∀ z v θ s, ‖(sm z v).gtt θ s‖ ≤ G₁ * ‖v‖
  httss : ∀ z v θ s, ‖(sm z v).gttss θ s‖ ≤ G₁ * ‖v‖

theorem norm_db_apply_le {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ : ℝ} (hB : ∀ z θ s, ‖db z θ s‖ ≤ G₁)
    (z : E) (v : E) (θ s : ℝ) : ‖db z θ s v‖ ≤ G₁ * ‖v‖ :=
  ((db z θ s).le_opNorm v).trans (by gcongr; exact hB z θ s)

include hP in
/-- `‖∂ᵥ c_{k,m}(z)‖ ≤ 8(1 + (P/π)²) G₁ ‖v‖ wₖ wₘ`. -/
theorem norm_boxDeriv_apply_le {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) (z : E) (k m : ℤ) (v : E) :
    ‖boxDeriv P db z k m v‖ ≤ ampConst P * G₁ * ‖v‖ * (wt k * wt m) := by
  rw [boxDeriv_apply hP H.cont_d]
  refine (norm_boxCoeff_le_wt hP (D.sm z v) (norm_db_apply_le H.bound z v) (D.hss z v)
    (D.htt z v) (D.httss z v) k m).trans (le_of_eq ?_)
  rw [four_boxSize_eq]; ring

include hP in
/-- Operator-norm bound: `‖∂c_{k,m}(z)‖ ≤ 8(1 + (P/π)²) G₁ wₖ wₘ`. -/
theorem norm_boxDeriv_le {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) (z : E) (k m : ℤ) :
    ‖boxDeriv P db z k m‖ ≤ ampConst P * G₁ * (wt k * wt m) := by
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound z 0 0)
  have hw := (mul_pos (wt_pos k) (wt_pos m)).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := ampConst_nonneg P; positivity)
    fun v => (norm_boxDeriv_apply_le hP H D z k m v).trans (le_of_eq ?_)
  ring

include hP in
theorem boxCoeff_zero (k m : ℤ) : boxCoeff hP (fun _ _ => (0 : ℂ)) k m = 0 := by
  simp [boxCoeff, tCoeff, sCoeff, fourierCoeffOn_eq_integral]

include hP in
/-- **Smallness from `C¹_z` data.** With `b(z₀, ·) = 0`, the mean value theorem gives
`‖c_{k,m}(z)‖ ≤ 8(1 + (P/π)²) G₁ ‖z - z₀‖ wₖ wₘ`. -/
theorem norm_ampCoeff_le_of_C1 {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) {z₀ : E} (h₀ : ∀ θ s, b z₀ θ s = 0)
    (z : E) (k m : ℤ) :
    ‖boxCoeff hP (b z) k m‖ ≤ ampConst P * G₁ * (wt k * wt m) * ‖z - z₀‖ := by
  have hz0 : boxCoeff hP (b z₀) k m = 0 := by
    have : b z₀ = fun _ _ => (0 : ℂ) := funext fun θ => funext fun s => h₀ θ s
    rw [this, boxCoeff_zero hP]
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => boxCoeff hP (b z) k m) (f' := fun z => boxDeriv P db z k m)
    (fun x _ => (hasFDerivAt_boxCoeff hP H k m x).hasFDerivWithinAt)
    (fun x _ => norm_boxDeriv_le hP H D x k m) (mem_univ z₀) (mem_univ z)
  simpa [hz0] using this

include hP in
/-- **`Σ_{k,m} sup_{B_L} ‖c_{k,m}‖ = O(L)` from `C¹_z` data.** -/
theorem sup_ampCoeff_le_of_C1 {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ L : ℝ}
    (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) {z₀ : E} (h₀ : ∀ θ s, b z₀ θ s = 0) :
    (∀ z, ‖z - z₀‖ ≤ L → ∀ k m : ℤ,
        ‖boxCoeff hP (b z) k m‖ ≤ ampConst P * G₁ * L * (wt k * wt m)) ∧
      HasSum (fun q : ℤ × ℤ => ampConst P * G₁ * L * (wt q.1 * wt q.2))
        (ampConst P * G₁ * L * wtSum ^ 2) := by
  refine ⟨fun z hz k m => (norm_ampCoeff_le_of_C1 hP H D h₀ z k m).trans ?_, ?_⟩
  · have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound z 0 0)
    have hw := (mul_pos (wt_pos k) (wt_pos m)).le
    have hA := ampConst_nonneg P
    calc ampConst P * G₁ * (wt k * wt m) * ‖z - z₀‖ ≤ ampConst P * G₁ * (wt k * wt m) * L := by
          gcongr
      _ = ampConst P * G₁ * L * (wt k * wt m) := by ring
  · rw [← tsum_wt_prod]
    exact summable_wt_prod.hasSum.mul_left _

end Size

/-! ## Finite truncations and the re-summed gradient bound -/

section Trunc

variable {P : ℝ} (hP : 0 < P)

/-- The truncation `T_S(z, θ, s) = Σ_{(k,m)∈S} c_{k,m}(z) e^{ikθ} e^{iπms/P}`. -/
def trunc (b : E → ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)) (z : E) (θ s : ℝ) : ℂ :=
  ∑ q ∈ S, boxCoeff hP (b z) q.1 q.2 * (eT q.1 θ * eS P q.2 s)

/-- Its `z`-derivative `Σ_{(k,m)∈S} e^{ikθ} e^{iπms/P} ∂c_{k,m}(z)`. -/
def truncDeriv (P : ℝ) (db : E → ℝ → ℝ → E →L[ℝ] ℂ) (S : Finset (ℤ × ℤ)) (z : E) (θ s : ℝ) :
    E →L[ℝ] ℂ :=
  ∑ q ∈ S, (eT q.1 θ * eS P q.2 s) • boxDeriv P db z q.1 q.2

include hP in
theorem hasFDerivAt_trunc {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (S : Finset (ℤ × ℤ)) (θ s : ℝ) (z : E) :
    HasFDerivAt (fun z => trunc hP b S z θ s) (truncDeriv P db S z θ s) z := by
  unfold trunc truncDeriv
  exact HasFDerivAt.fun_sum fun q _ => (hasFDerivAt_boxCoeff hP H q.1 q.2 z).mul_const _

include hP in
theorem truncDeriv_apply {db : E → ℝ → ℝ → E →L[ℝ] ℂ}
    (hd : ∀ z, Continuous fun q : ℝ × ℝ => db z q.1 q.2) (S : Finset (ℤ × ℤ)) (z : E)
    (θ s : ℝ) (v : E) :
    truncDeriv P db S z θ s v =
      ∑ q ∈ S, boxCoeff hP (fun θ s => db z θ s v) q.1 q.2 * (eT q.1 θ * eS P q.2 s) := by
  unfold truncDeriv
  rw [sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_apply, boxDeriv_apply hP hd, smul_eq_mul, mul_comm]

include hP in
/-- **Re-summed gradient bound**, uniform in the finite set `S`, in `z` and in `(θ, s)`:
`‖∂ᵥ T_S(z, θ, s)‖ ≤ 8(1 + (P/π)²) G₁ Z² ‖v‖`. -/
theorem norm_truncDeriv_apply_le {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) (S : Finset (ℤ × ℤ)) (z : E) (θ s : ℝ)
    (v : E) : ‖truncDeriv P db S z θ s v‖ ≤ ampConst P * G₁ * wtSum ^ 2 * ‖v‖ := by
  rw [truncDeriv_apply hP H.cont_d]
  refine (norm_sum_boxCoeff_le hP (D.sm z v) (norm_db_apply_le H.bound z v) (D.hss z v)
    (D.htt z v) (D.httss z v) S θ s).trans (le_of_eq ?_)
  rw [four_boxSize_eq]; ring

include hP in
/-- The gradient of the truncation converges to the gradient of the amplitude:
`∂ᵥ T_S(z, θ, s) → ∂ᵥ b(z, θ, s)` on `(0, 2π] × (-P, P]`. -/
theorem hasSum_truncDeriv {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) (z v : E) {θ s : ℝ}
    (hθ : θ ∈ Ioc 0 (2 * π)) (hs : s ∈ Ioc (-P) P) :
    HasSum (fun q : ℤ × ℤ => boxDeriv P db z q.1 q.2 v * (eT q.1 θ * eS P q.2 s))
      (db z θ s v) := by
  simp_rw [boxDeriv_apply hP H.cont_d]
  exact hasSum_boxCoeff hP (D.sm z v) (norm_db_apply_le H.bound z v) (D.hss z v) (D.htt z v)
    (D.httss z v) hθ hs

end Trunc

/-! ## Headline -/

section Headline

variable {P : ℝ} (hP : 0 < P)

/-- **B-2b headline.** Let `b(z, θ, s)` be `C¹` in `z` with derivative `db` (continuous in
`(θ, s)`, `‖db‖ ≤ G₁`), with `b(z₀, ·) = 0`, `b(z, ·)` in `BoxSmooth` with bounded derivatives,
and `∂ᵥ b(z, ·)` in `BoxSmooth` with derivatives `≤ G₁ ‖v‖`. Then, with
`C = 8(1 + (P/π)²)` and `Z = Σ_n 1/(1+n²)`:
* `∂ᵥ c_{k,m}(z) = c_{k,m}[∂ᵥ b(z, ·)]` (as a Fréchet derivative);
* `sup_{‖z - z₀‖ ≤ L} ‖c_{k,m}(z)‖ ≤ C G₁ L wₖ wₘ`, and these bounds sum to `C G₁ L Z²`;
* every truncation `T_S` is differentiable in `z` with `‖∂ᵥ T_S(z, θ, s)‖ ≤ C G₁ Z² ‖v‖`;
* `T_S → b` and `∂ᵥ T_S → ∂ᵥ b` on `(0, 2π] × (-P, P]` (`HasSum` over `ℤ²`). -/
theorem smooth_angular_fourier_z_dependence {b : E → ℝ → ℝ → ℂ} {db : E → ℝ → ℝ → E →L[ℝ] ℂ}
    {G₁ L : ℝ} (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) {z₀ : E}
    (h₀ : ∀ θ s, b z₀ θ s = 0) (G : ∀ z, BoxSmooth P (b z))
    (hGb : ∀ z, ∃ A, (∀ θ s, ‖b z θ s‖ ≤ A) ∧ (∀ θ s, ‖(G z).gss θ s‖ ≤ A) ∧
      (∀ θ s, ‖(G z).gtt θ s‖ ≤ A) ∧ ∀ θ s, ‖(G z).gttss θ s‖ ≤ A) :
    (∀ z k m v, HasFDerivAt (fun z => boxCoeff hP (b z) k m) (boxDeriv P db z k m) z ∧
        boxDeriv P db z k m v = boxCoeff hP (fun θ s => db z θ s v) k m) ∧
      (∀ z, ‖z - z₀‖ ≤ L → ∀ k m : ℤ,
        ‖boxCoeff hP (b z) k m‖ ≤ ampConst P * G₁ * L * (wt k * wt m)) ∧
      HasSum (fun q : ℤ × ℤ => ampConst P * G₁ * L * (wt q.1 * wt q.2))
        (ampConst P * G₁ * L * wtSum ^ 2) ∧
      (∀ S z θ s v, HasFDerivAt (fun z => trunc hP b S z θ s) (truncDeriv P db S z θ s) z ∧
        ‖truncDeriv P db S z θ s v‖ ≤ ampConst P * G₁ * wtSum ^ 2 * ‖v‖) ∧
      ∀ z v, ∀ θ ∈ Ioc 0 (2 * π), ∀ s ∈ Ioc (-P) P,
        HasSum (fun q : ℤ × ℤ => boxCoeff hP (b z) q.1 q.2 * (eT q.1 θ * eS P q.2 s)) (b z θ s) ∧
        HasSum (fun q : ℤ × ℤ => boxDeriv P db z q.1 q.2 v * (eT q.1 θ * eS P q.2 s))
          (db z θ s v) := by
  obtain ⟨hsup, hsum⟩ := sup_ampCoeff_le_of_C1 (L := L) hP H D h₀
  refine ⟨fun z k m v => ⟨hasFDerivAt_boxCoeff hP H k m z, boxDeriv_apply hP H.cont_d z k m v⟩,
    hsup, hsum, fun S z θ s v => ⟨hasFDerivAt_trunc hP H S θ s z,
      norm_truncDeriv_apply_le hP H D S z θ s v⟩, fun z v θ hθ s hs => ⟨?_,
      hasSum_truncDeriv hP H D z v hθ hs⟩⟩
  obtain ⟨A, h00, h02, h20, h22⟩ := hGb z
  exact hasSum_boxCoeff hP (G z) h00 h02 h20 h22 hθ hs

end Headline

end MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D
