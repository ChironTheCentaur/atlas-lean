/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D

/-!
# Flat-Face Local Partial-Data Simultaneous Uniqueness for 3D Polynomial Semilinear Calderón

**Track E (`SEMILINEAR-CAL-3D`) Rung 3 — Krupchyk–Uhlmann (2020) / Lassas–Liimatainen–Lin–Salo
(2021) Local Partial-Data `Γ × Γ` Simultaneous Inductive Recovery for Realizable Weak `H¹ ∩ C`
Polynomial Semilinear Elliptic Equations `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0` in 3D**

On the 3D cube `Q_L = (-L/2, L/2)³`, let `Γ₀ = {x ∈ ∂Q_L : x 0 = -L / 2}` be the inaccessible
flat face and `Γ = ∂Q_L \ Γ₀` the 5 accessible faces. Suppose we ONLY measure the nonlinear weak
`H¹` Dirichlet-to-Neumann pairing `weakPolySemilinearDtN(a)(g, h)` on traces `g` and tests `h`
that **BOTH vanish identically on the inaccessible face `x 0 = -L / 2`** (local partial data on
`Γ × Γ` — ZERO excitation and ZERO flux measurement on `Γ₀`).

We prove, completely formally with zero custom axioms and zero positivity/smallness assumptions
on `a_2, …, a_N`, and ZERO CGO machinery:

1. **Face-vanishing harmonic exponential family (`faceHarmCos`, `faceHarmSin`,
   `laplacianR_faceHarmCos_eq_zero`, `laplacianR_faceHarmSin_eq_zero`):**
   For any `a₀ : ℝ` and tangential `a', b' ∈ ℝ³` with `a' 0 = 0`, `b' 0 = 0`, `⟪a', b'⟫ = 0`,
   and `‖b'‖² = a₀² + ‖a'‖²`, the functions
   `exp ⟪b', x⟫ * sin(a₀ (x 0 + L/2)) * cos ⟪a', x⟫` and
   `exp ⟪b', x⟫ * sin(a₀ (x 0 + L/2)) * sin ⟪a', x⟫`
   are exactly harmonic on `ℝ³` and vanish identically on `{x : x 0 = -L / 2}`.
2. **Elementary Bessel cancellation lemma (`intervalIntegral_mul_cos_eq_zero_of_one_sub_cos`):**
   If `f : ℝ → ℝ` is continuous and `∫_0^L f(s) (1 - cos(t s)) ds = 0` for all `t ∈ ℝ`, then
   `∫_0^L f(s) cos(t s) ds = 0` for all `t ∈ ℝ`, proved in ~35 lines directly from nonnegativity of
   `∫_0^L (f(s) - (2c/L) ∑_{m=1}^M cos(2π m s / L))² ds ≥ 0`.
3. **Even-folding Fourier reduction (`boxFourier3D_foldCoord0_eq_zero`):**
   For `W(x) = (a_k(x) - b_k(x)) * (x 0 + L/2)^{k-1}`, the folded continuous function
   `G(x) = W(|2 * x 0| - L/2, x 1, x 2)` on `closedBox3 L` has vanishing 3D Fourier transform
   `boxFourier3D L G ξ = 0` for all `ξ ∈ ℝ³`, yielding `G = 0` on `closedBox3 L`, hence
   `a_k = b_k` on `boxSetND b3 L`, and by continuity on all of `closedBox3 L`.
4. **Headline Theorem (`partialData_poly_semilinear_simultaneous_uniqueness_3D`):**
   Strong induction on `k ∈ {2, …, N}` simultaneously recovers `a_k x = b_k x` for EVERY `2 ≤ k ≤ N`
   and EVERY `x ∈ closedBox3 L` purely from local partial-data `Γ × Γ` weak `H¹` DtN equality!
5. **Concrete Non-Vacuous Degree-3 Local Partial-Data Witness
   (`concrete_partialData_poly_semilinear_witness_3D`):**
   Explicit degree-3 pair sharing `a_2 = b_2 = slBump3D` and differing at `a_3 = slBump3D ≠ 0 = b_3`
   with distinct nonlinear weak `H¹` DtN pairings on a trace `g` and test `h` BOTH vanishing on
   the inaccessible face `x 0 = -1/2`.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D

namespace MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D

/-! ### Section 1: Face-Vanishing Harmonic Exponentials on `ℝ³` -/

/-- Face-vanishing cosine harmonic exponential:
`faceHarmCos L a₀ a' b' x = exp ⟪b', x⟫ * sin(a₀ (x 0 + L / 2)) * cos ⟪a', x⟫`. -/
noncomputable def faceHarmCos (L a₀ : ℝ) (a' b' : R3) (x : R3) : ℝ :=
  Real.exp ⟪b', x⟫_ℝ * Real.sin (a₀ * (x 0 + L / 2)) * Real.cos ⟪a', x⟫_ℝ

/-- Face-vanishing sine harmonic exponential:
`faceHarmSin L a₀ a' b' x = exp ⟪b', x⟫ * sin(a₀ (x 0 + L / 2)) * sin ⟪a', x⟫`. -/
noncomputable def faceHarmSin (L a₀ : ℝ) (a' b' : R3) (x : R3) : ℝ :=
  Real.exp ⟪b', x⟫_ℝ * Real.sin (a₀ * (x 0 + L / 2)) * Real.sin ⟪a', x⟫_ℝ

lemma faceHarmCos_eq_zero_of_face (L a₀ : ℝ) (a' b' : R3) {x : R3} (hx : x 0 = -L / 2) :
    faceHarmCos L a₀ a' b' x = 0 := by
  unfold faceHarmCos; rw [hx]; ring_nf; simp

lemma faceHarmSin_eq_zero_of_face (L a₀ : ℝ) (a' b' : R3) {x : R3} (hx : x 0 = -L / 2) :
    faceHarmSin L a₀ a' b' x = 0 := by
  unfold faceHarmSin; rw [hx]; ring_nf; simp

lemma contDiff_faceHarmCos (L a₀ : ℝ) (a' b' : R3) : ContDiff ℝ 2 (faceHarmCos L a₀ a' b') := by
  unfold faceHarmCos
  have h1 : ContDiff ℝ 2 (fun x : R3 => Real.exp ⟪b', x⟫_ℝ) :=
    Real.contDiff_exp.comp (innerSL ℝ b').contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => Real.sin (a₀ * (x 0 + L / 2))) :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have h3 : ContDiff ℝ 2 (fun x : R3 => Real.cos ⟪a', x⟫_ℝ) :=
    Real.contDiff_cos.comp (innerSL ℝ a').contDiff
  exact (h1.mul h2).mul h3

lemma contDiff_faceHarmSin (L a₀ : ℝ) (a' b' : R3) : ContDiff ℝ 2 (faceHarmSin L a₀ a' b') := by
  unfold faceHarmSin
  have h1 : ContDiff ℝ 2 (fun x : R3 => Real.exp ⟪b', x⟫_ℝ) :=
    Real.contDiff_exp.comp (innerSL ℝ b').contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => Real.sin (a₀ * (x 0 + L / 2))) :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have h3 : ContDiff ℝ 2 (fun x : R3 => Real.sin ⟪a', x⟫_ℝ) :=
    Real.contDiff_sin.comp (innerSL ℝ a').contDiff
  exact (h1.mul h2).mul h3

private lemma pd_mem_closedBox3_of_coord {L : ℝ} {x : R3}
    (hx : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
  ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]

private lemma pd_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨t, ht, rfl⟩
  have heq : (boxCoordEquiv b3 t) j = t j := by
    rw [← sl_inner_b3 j, boxCoordEquiv_inner]
  rw [heq]; exact ht j (Set.mem_univ j)

private lemma pd_intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hfk := hf k (Finset.mem_insert_self k s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
      clear hf hk ih hfk
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m t hm iht =>
        have hfm := hfs m (Finset.mem_insert_self m t)
        have hft : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
          fun i hi => hfs i (Finset.mem_insert_of_mem hi)
        simp only [Finset.sum_insert hm]
        exact IntervalIntegrable.add hfm (iht hft)
    rw [intervalIntegral.integral_add hfk hsum_int, ih hfs]

private lemma dirDerivR_x0_shift (L : ℝ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => y 0 + L / 2) x = if j = 0 then 1 else 0 := by
  unfold dirDerivR
  have hfd : HasFDerivAt (fun y : R3 => y 0 + L / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const
      (L / 2)
  rw [hfd.fderiv]
  change (b3 j) 0 = if j = 0 then 1 else 0
  fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]

lemma laplacianR_x0_shift_eq_zero (L : ℝ) (x : R3) :
    laplacianR (fun y : R3 => y 0 + L / 2) x = 0 := by
  unfold laplacianR
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : dirDerivR b3 j (fun y : R3 => y 0 + L / 2) = fun _ => if j = 0 then 1 else 0 :=
    funext (dirDerivR_x0_shift L j)
  rw [h1]; unfold dirDerivR; simp

private lemma dirDerivR_sin_x0 (L a₀ : ℝ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => Real.sin (a₀ * (y 0 + L / 2))) x =
      if j = 0 then a₀ * Real.cos (a₀ * (x 0 + L / 2)) else 0 := by
  unfold dirDerivR
  have hlin : HasFDerivAt (fun y : R3 => a₀ * (y 0 + L / 2))
      (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    have h0 : HasFDerivAt (fun y : R3 => y 0 + L / 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const
        (L / 2)
    exact h0.const_mul a₀
  have hfd := (Real.hasDerivAt_sin (a₀ * (x 0 + L / 2))).comp_hasFDerivAt x hlin
  have hfdeq : fderiv ℝ (fun y : R3 => Real.sin (a₀ * (y 0 + L / 2))) x =
      Real.cos (a₀ * (x 0 + L / 2)) •
        (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) := hfd.fderiv
  rw [hfdeq]
  simp only [smul_apply, smul_eq_mul]
  change Real.cos (a₀ * (x 0 + L / 2)) * (a₀ * (b3 j) 0) = _
  fin_cases j
  · simp [b3, EuclideanSpace.basisFun_apply]; ring
  · simp [b3, EuclideanSpace.basisFun_apply]
  · simp [b3, EuclideanSpace.basisFun_apply]

private lemma dirDerivR_cos_x0 (L a₀ : ℝ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => Real.cos (a₀ * (y 0 + L / 2))) x =
      if j = 0 then -a₀ * Real.sin (a₀ * (x 0 + L / 2)) else 0 := by
  unfold dirDerivR
  have hlin : HasFDerivAt (fun y : R3 => a₀ * (y 0 + L / 2))
      (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    have h0 : HasFDerivAt (fun y : R3 => y 0 + L / 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const
        (L / 2)
    exact h0.const_mul a₀
  have hfd := (Real.hasDerivAt_cos (a₀ * (x 0 + L / 2))).comp_hasFDerivAt x hlin
  have hfdeq : fderiv ℝ (fun y : R3 => Real.cos (a₀ * (y 0 + L / 2))) x =
      (-Real.sin (a₀ * (x 0 + L / 2))) •
        (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) := hfd.fderiv
  rw [hfdeq]
  simp only [smul_apply, smul_eq_mul]
  change -Real.sin (a₀ * (x 0 + L / 2)) * (a₀ * (b3 j) 0) = _
  fin_cases j
  · simp [b3, EuclideanSpace.basisFun_apply]; ring
  · simp [b3, EuclideanSpace.basisFun_apply]
  · simp [b3, EuclideanSpace.basisFun_apply]

private lemma dirDerivR_mul_real {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y => f y * g y) x =
      dirDerivR b3 j f x * g x + f x * dirDerivR b3 j g x := by
  unfold dirDerivR
  have hfd := (hf.differentiable (by norm_num) x).hasFDerivAt.mul
    (hg.differentiable (by norm_num) x).hasFDerivAt
  have hfdeq : fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x := hfd.fderiv
  rw [hfdeq]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `faceHarmCos L a₀ a' b'` is harmonic on `ℝ³` whenever `a' 0 = 0`, `b' 0 = 0`, `⟪a', b'⟫ = 0`,
and `‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2`. -/
lemma laplacianR_faceHarmCos_eq_zero {L a₀ : ℝ} {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0)
    (hnorm : ‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2) (x : R3) :
    laplacianR (faceHarmCos L a₀ a' b') x = 0 := by
  set s0 : R3 → ℝ := fun y => Real.sin (a₀ * (y 0 + L / 2))
  set hc : R3 → ℝ := harmCosExp a' b'
  have hs0_cd : ContDiff ℝ 2 s0 :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have hhc_cd : ContDiff ℝ 2 hc := contDiff_harmCosExp a' b'
  have hfun : faceHarmCos L a₀ a' b' = fun y => s0 y * hc y := by
    ext y; dsimp only [s0, hc]; unfold faceHarmCos harmCosExp; ring
  have hd1 : ∀ j : Fin 3, dirDerivR b3 j (faceHarmCos L a₀ a' b') = fun y =>
      dirDerivR b3 j s0 y * hc y + s0 y * dirDerivR b3 j hc y := fun j => by
    ext y; rw [hfun]; exact dirDerivR_mul_real (hs0_cd.of_le (by norm_num))
      (hhc_cd.of_le (by norm_num)) j y
  have hd2_0 : dirDerivR b3 0 (dirDerivR b3 0 (faceHarmCos L a₀ a' b')) x =
      -a₀ ^ 2 * s0 x * hc x := by
    have hhc0 : ∀ y : R3, dirDerivR b3 0 hc y = 0 := fun y => by
      dsimp only [hc]; rw [dirDerivR_harmCosExp, hb0, ha0]; ring
    have hd1_0 : dirDerivR b3 0 (faceHarmCos L a₀ a' b') =
        fun y => (a₀ * Real.cos (a₀ * (y 0 + L / 2))) * hc y := by
      ext y; rw [hd1 0]; dsimp only; rw [hhc0 y, mul_zero, add_zero]
      dsimp only [s0]; rw [dirDerivR_sin_x0]; simp
    rw [hd1_0]
    have hcos_cd : ContDiff ℝ 1 (fun y : R3 => a₀ * Real.cos (a₀ * (y 0 + L / 2))) :=
      contDiff_const.mul (Real.contDiff_cos.comp
        (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
          contDiff_const)))
    rw [dirDerivR_mul_real hcos_cd (hhc_cd.of_le (by norm_num)) 0 x, hhc0 x, mul_zero, add_zero]
    have hder : dirDerivR b3 0 (fun y : R3 => a₀ * Real.cos (a₀ * (y 0 + L / 2))) x =
        a₀ * (-a₀ * Real.sin (a₀ * (x 0 + L / 2))) := by
      unfold dirDerivR
      have hcos1 : ContDiff ℝ 1 (fun y : R3 => Real.cos (a₀ * (y 0 + L / 2))) :=
        Real.contDiff_cos.comp
          (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
            contDiff_const))
      have hfd := (hcos1.differentiable (by norm_num) x).hasFDerivAt.const_mul a₀
      rw [hfd.fderiv]; simp only [smul_apply, smul_eq_mul]
      have hstep := dirDerivR_cos_x0 L a₀ 0 x
      simp only [ite_true] at hstep; unfold dirDerivR at hstep; rw [hstep]
    rw [hder]; dsimp only [s0]; ring
  have hd2_nz : ∀ j : Fin 3, j ≠ 0 →
      dirDerivR b3 j (dirDerivR b3 j (faceHarmCos L a₀ a' b')) x =
        s0 x * ((b' j ^ 2 - a' j ^ 2) * harmCosExp a' b' x -
          2 * a' j * b' j * harmSinExp a' b' x) := fun j hj => by
    have hs0_j : ∀ y : R3, dirDerivR b3 j s0 y = 0 := fun y => by
      dsimp only [s0]; rw [dirDerivR_sin_x0]; simp [hj]
    have hd1_j : dirDerivR b3 j (faceHarmCos L a₀ a' b') = fun y => s0 y * dirDerivR b3 j hc y := by
      ext y; rw [hd1 j]; dsimp only; rw [hs0_j y, zero_mul, zero_add]
    rw [hd1_j]
    have hdhc_eq : dirDerivR b3 j hc = fun y =>
        b' j * harmCosExp a' b' y - a' j * harmSinExp a' b' y :=
      funext (dirDerivR_harmCosExp a' b' j)
    have hdhc_cd : ContDiff ℝ 1 (dirDerivR b3 j hc) := by
      rw [hdhc_eq]
      exact (contDiff_const.mul ((contDiff_harmCosExp a' b').of_le (by norm_num))).sub
        (contDiff_const.mul ((contDiff_harmSinExp a' b').of_le (by norm_num)))
    rw [dirDerivR_mul_real (hs0_cd.of_le (by norm_num)) hdhc_cd j x, hs0_j x, zero_mul, zero_add]
    congr 1
    rw [hdhc_eq]
    unfold dirDerivR
    have hfd1 := ((contDiff_harmCosExp a' b').differentiable
      (by norm_num) x).hasFDerivAt.const_mul (b' j)
    have hfd2 := ((contDiff_harmSinExp a' b').differentiable
      (by norm_num) x).hasFDerivAt.const_mul (a' j)
    have hfdeq : fderiv ℝ (fun y => b' j * harmCosExp a' b' y - a' j * harmSinExp a' b' y) x =
        b' j • fderiv ℝ (harmCosExp a' b') x - a' j • fderiv ℝ (harmSinExp a' b') x :=
      (hfd1.sub hfd2).fderiv
    rw [hfdeq]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have hc1 := dirDerivR_harmCosExp a' b' j x
    have hs1 := dirDerivR_harmSinExp a' b' j x
    unfold dirDerivR at hc1 hs1; rw [hc1, hs1]; ring
  unfold laplacianR
  rw [Fin.sum_univ_three, hd2_0, hd2_nz 1 (by decide), hd2_nz 2 (by decide)]
  have hnb : b' 1 ^ 2 + b' 2 ^ 2 = ‖b'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hb0]; simp [sq_abs]
  have hna : a' 1 ^ 2 + a' 2 ^ 2 = ‖a'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ha0]; simp [sq_abs]
  have hin : a' 1 * b' 1 + a' 2 * b' 2 = 0 := by
    have h := horth
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simp only [Pi.star_apply, star_trivial, ha0, hb0, mul_zero, zero_add] at h
    linarith
  dsimp only [hc]
  have hfac : -a₀ ^ 2 * s0 x * harmCosExp a' b' x +
        s0 x * ((b' 1 ^ 2 - a' 1 ^ 2) * harmCosExp a' b' x - 2 * a' 1 * b' 1 * harmSinExp a' b' x) +
        s0 x * ((b' 2 ^ 2 - a' 2 ^ 2) * harmCosExp a' b' x - 2 * a' 2 * b' 2 * harmSinExp a' b' x) =
      s0 x * ((b' 1 ^ 2 + b' 2 ^ 2 - (a' 1 ^ 2 + a' 2 ^ 2) - a₀ ^ 2) * harmCosExp a' b' x -
        2 * (a' 1 * b' 1 + a' 2 * b' 2) * harmSinExp a' b' x) := by ring
  rw [hfac, hnb, hna, hin, hnorm]; ring

/-- `faceHarmSin L a₀ a' b'` is harmonic on `ℝ³` whenever `a' 0 = 0`, `b' 0 = 0`, `⟪a', b'⟫ = 0`,
and `‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2`. -/
lemma laplacianR_faceHarmSin_eq_zero {L a₀ : ℝ} {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0)
    (hnorm : ‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2) (x : R3) :
    laplacianR (faceHarmSin L a₀ a' b') x = 0 := by
  set s0 : R3 → ℝ := fun y => Real.sin (a₀ * (y 0 + L / 2))
  set hs : R3 → ℝ := harmSinExp a' b'
  have hs0_cd : ContDiff ℝ 2 s0 :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have hhs_cd : ContDiff ℝ 2 hs := contDiff_harmSinExp a' b'
  have hfun : faceHarmSin L a₀ a' b' = fun y => s0 y * hs y := by
    ext y; dsimp only [s0, hs]; unfold faceHarmSin harmSinExp; ring
  have hd1 : ∀ j : Fin 3, dirDerivR b3 j (faceHarmSin L a₀ a' b') = fun y =>
      dirDerivR b3 j s0 y * hs y + s0 y * dirDerivR b3 j hs y := fun j => by
    ext y; rw [hfun]; exact dirDerivR_mul_real (hs0_cd.of_le (by norm_num))
      (hhs_cd.of_le (by norm_num)) j y
  have hd2_0 : dirDerivR b3 0 (dirDerivR b3 0 (faceHarmSin L a₀ a' b')) x =
      -a₀ ^ 2 * s0 x * hs x := by
    have hhs0 : ∀ y : R3, dirDerivR b3 0 hs y = 0 := fun y => by
      dsimp only [hs]; rw [dirDerivR_harmSinExp, hb0, ha0]; ring
    have hd1_0 : dirDerivR b3 0 (faceHarmSin L a₀ a' b') =
        fun y => (a₀ * Real.cos (a₀ * (y 0 + L / 2))) * hs y := by
      ext y; rw [hd1 0]; dsimp only; rw [hhs0 y, mul_zero, add_zero]
      dsimp only [s0]; rw [dirDerivR_sin_x0]; simp
    rw [hd1_0]
    have hcos_cd : ContDiff ℝ 1 (fun y : R3 => a₀ * Real.cos (a₀ * (y 0 + L / 2))) :=
      contDiff_const.mul (Real.contDiff_cos.comp
        (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
          contDiff_const)))
    rw [dirDerivR_mul_real hcos_cd (hhs_cd.of_le (by norm_num)) 0 x, hhs0 x, mul_zero, add_zero]
    have hder : dirDerivR b3 0 (fun y : R3 => a₀ * Real.cos (a₀ * (y 0 + L / 2))) x =
        a₀ * (-a₀ * Real.sin (a₀ * (x 0 + L / 2))) := by
      unfold dirDerivR
      have hcos1 : ContDiff ℝ 1 (fun y : R3 => Real.cos (a₀ * (y 0 + L / 2))) :=
        Real.contDiff_cos.comp
          (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
            contDiff_const))
      have hfd := (hcos1.differentiable (by norm_num) x).hasFDerivAt.const_mul a₀
      rw [hfd.fderiv]; simp only [smul_apply, smul_eq_mul]
      have hstep := dirDerivR_cos_x0 L a₀ 0 x
      simp only [ite_true] at hstep; unfold dirDerivR at hstep; rw [hstep]
    rw [hder]; dsimp only [s0]; ring
  have hd2_nz : ∀ j : Fin 3, j ≠ 0 →
      dirDerivR b3 j (dirDerivR b3 j (faceHarmSin L a₀ a' b')) x =
        s0 x * ((b' j ^ 2 - a' j ^ 2) * harmSinExp a' b' x +
          2 * a' j * b' j * harmCosExp a' b' x) := fun j hj => by
    have hs0_j : ∀ y : R3, dirDerivR b3 j s0 y = 0 := fun y => by
      dsimp only [s0]; rw [dirDerivR_sin_x0]; simp [hj]
    have hd1_j : dirDerivR b3 j (faceHarmSin L a₀ a' b') = fun y => s0 y * dirDerivR b3 j hs y := by
      ext y; rw [hd1 j]; dsimp only; rw [hs0_j y, zero_mul, zero_add]
    rw [hd1_j]
    have hdhs_eq : dirDerivR b3 j hs = fun y =>
        b' j * harmSinExp a' b' y + a' j * harmCosExp a' b' y :=
      funext (dirDerivR_harmSinExp a' b' j)
    have hdhs_cd : ContDiff ℝ 1 (dirDerivR b3 j hs) := by
      rw [hdhs_eq]
      exact (contDiff_const.mul ((contDiff_harmSinExp a' b').of_le (by norm_num))).add
        (contDiff_const.mul ((contDiff_harmCosExp a' b').of_le (by norm_num)))
    rw [dirDerivR_mul_real (hs0_cd.of_le (by norm_num)) hdhs_cd j x, hs0_j x, zero_mul, zero_add]
    congr 1
    rw [hdhs_eq]
    unfold dirDerivR
    have hfd1 := ((contDiff_harmSinExp a' b').differentiable
      (by norm_num) x).hasFDerivAt.const_mul (b' j)
    have hfd2 := ((contDiff_harmCosExp a' b').differentiable
      (by norm_num) x).hasFDerivAt.const_mul (a' j)
    have hfdeq : fderiv ℝ (fun y => b' j * harmSinExp a' b' y + a' j * harmCosExp a' b' y) x =
        b' j • fderiv ℝ (harmSinExp a' b') x + a' j • fderiv ℝ (harmCosExp a' b') x :=
      (hfd1.add hfd2).fderiv
    rw [hfdeq]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hc1 := dirDerivR_harmCosExp a' b' j x
    have hs1 := dirDerivR_harmSinExp a' b' j x
    unfold dirDerivR at hc1 hs1; rw [hc1, hs1]; ring
  unfold laplacianR
  rw [Fin.sum_univ_three, hd2_0, hd2_nz 1 (by decide), hd2_nz 2 (by decide)]
  have hnb : b' 1 ^ 2 + b' 2 ^ 2 = ‖b'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hb0]; simp [sq_abs]
  have hna : a' 1 ^ 2 + a' 2 ^ 2 = ‖a'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ha0]; simp [sq_abs]
  have hin : a' 1 * b' 1 + a' 2 * b' 2 = 0 := by
    have h := horth
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simp only [Pi.star_apply, star_trivial, ha0, hb0, mul_zero, zero_add] at h
    linarith
  dsimp only [hs]
  have hfac : -a₀ ^ 2 * s0 x * harmSinExp a' b' x +
        s0 x * ((b' 1 ^ 2 - a' 1 ^ 2) * harmSinExp a' b' x + 2 * a' 1 * b' 1 * harmCosExp a' b' x) +
        s0 x * ((b' 2 ^ 2 - a' 2 ^ 2) * harmSinExp a' b' x + 2 * a' 2 * b' 2 * harmCosExp a' b' x) =
      s0 x * ((b' 1 ^ 2 + b' 2 ^ 2 - (a' 1 ^ 2 + a' 2 ^ 2) - a₀ ^ 2) * harmSinExp a' b' x +
        2 * (a' 1 * b' 1 + a' 2 * b' 2) * harmCosExp a' b' x) := by ring
  rw [hfac, hnb, hna, hin, hnorm]; ring

/-- For any `a₀ : ℝ` and tangential vector `a' : R3` (`a' 0 = 0`), there exists a tangential vector
`b' : R3` (`b' 0 = 0`) orthogonal to `a'` with `‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2`. -/
lemma exists_tangential_ortho_R3 (a₀ : ℝ) {a' : R3} (ha0 : a' 0 = 0) :
    ∃ b' : R3, b' 0 = 0 ∧ ⟪a', b'⟫_ℝ = 0 ∧ ‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2 := by
  by_cases ha : a' = 0
  · subst ha
    refine ⟨WithLp.toLp 2 ![0, a₀, 0], by simp, by simp, ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]
  · have hna_pos : 0 < ‖a'‖ := norm_pos_iff.mpr ha
    set ρ : ℝ := Real.sqrt (a₀ ^ 2 + ‖a'‖ ^ 2) / ‖a'‖
    set b' : R3 := WithLp.toLp 2 ![0, -ρ * a' 2, ρ * a' 1]
    have hna2 : a' 1 ^ 2 + a' 2 ^ 2 = ‖a'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ha0]; simp [sq_abs]
    refine ⟨b', by simp [b'], ?_, ?_⟩
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [b', ha0]; ring
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [b', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_zero, zero_pow,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add, Real.norm_eq_abs, sq_abs]
      have hfac : (-ρ * a' 2) ^ 2 + (ρ * a' 1) ^ 2 = ρ ^ 2 * (a' 1 ^ 2 + a' 2 ^ 2) := by ring
      rw [hfac, hna2]
      dsimp only [ρ]
      rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (pow_pos hna_pos 2).ne']

/-! ### Section 2: Elementary Bessel Cancellation & Even-Folding Fourier Identity -/

private lemma intervalIntegral_cos_two_pi_int_eq_zero {L : ℝ} (hL : 0 < L) {k : ℤ} (hk : k ≠ 0) :
    ∫ s in (0 : ℝ)..L, Real.cos (2 * Real.pi * (k : ℝ) * s / L) = 0 := by
  set ω : ℝ := 2 * Real.pi * (k : ℝ) / L
  have hω : ω ≠ 0 := by
    dsimp only [ω]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr hk)) hL.ne'
  have hder : ∀ s ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => ω⁻¹ * Real.sin (ω * t)) (Real.cos (ω * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => ω * t) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have h2 := ((Real.hasDerivAt_sin (ω * s)).comp s h1).const_mul ω⁻¹
    refine h2.congr_deriv ?_; field_simp [hω]
  have hint : IntervalIntegrable (fun s : ℝ => Real.cos (ω * s)) volume 0 L :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
  have hrew : (fun s : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * s / L)) =
      fun s => Real.cos (ω * s) := funext fun s => by dsimp only [ω]; ring_nf
  rw [hrew, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  have hωL : ω * L = ((2 * k : ℤ) : ℝ) * Real.pi := by
    dsimp only [ω]; push_cast; field_simp [hL.ne']
  rw [mul_zero, Real.sin_zero, hωL, Real.sin_int_mul_pi]; ring

private lemma intervalIntegral_cos_ortho {L : ℝ} (hL : 0 < L) (m n : ℕ) :
    ∫ s in (0 : ℝ)..L,
      Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * s / L) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * s / L) =
      if m = n then L / 2 else 0 := by
  have hpt : ∀ s : ℝ,
      Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * s / L) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * s / L) =
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * s / L) +
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((m + n + 2 : ℤ) : ℤ) : ℝ) * s / L) := fun s => by
    have hcm : ∀ u v : ℝ, Real.cos u * Real.cos v =
        (1 / 2 : ℝ) * Real.cos (u - v) + (1 / 2 : ℝ) * Real.cos (u + v) := fun u v => by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [hcm]
    have h1 : 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * s / L -
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) * s / L =
        2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * s / L := by push_cast; ring
    have h2 : 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * s / L +
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) * s / L =
        2 * Real.pi * (((m + n + 2 : ℤ) : ℤ) : ℝ) * s / L := by push_cast; ring
    rw [h1, h2]
  simp_rw [hpt]
  have hi1 : IntervalIntegrable (fun s : ℝ => (1 / 2 : ℝ) *
      Real.cos (2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * s / L)) volume 0 L :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const L))).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun s : ℝ => (1 / 2 : ℝ) *
      Real.cos (2 * Real.pi * (((m + n + 2 : ℤ) : ℤ) : ℝ) * s / L)) volume 0 L :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const L))).intervalIntegrable 0 L
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral_cos_two_pi_int_eq_zero hL (by omega : ((m + n + 2 : ℤ) : ℤ) ≠ 0),
    mul_zero, add_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, ite_true]
    ring
  · simp only [hmn, ↓reduceIte]
    rw [intervalIntegral_cos_two_pi_int_eq_zero hL (by omega : (m : ℤ) - (n : ℤ) ≠ 0), mul_zero]

/-- **Elementary Bessel Cancellation Lemma:** if `f : ℝ → ℝ` is continuous and
`∫ s in 0..L, f s * (1 - cos(t * s)) = 0` for every `t : ℝ`, then
`∫ s in 0..L, f s * cos(t * s) = 0` for every `t : ℝ`. -/
lemma intervalIntegral_mul_cos_eq_zero_of_one_sub_cos {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t : ℝ, ∫ s in (0 : ℝ)..L, f s * (1 - Real.cos (t * s)) = 0) :
    ∀ t : ℝ, ∫ s in (0 : ℝ)..L, f s * Real.cos (t * s) = 0 := by
  set c : ℝ := ∫ s in (0 : ℝ)..L, f s
  have hcos_eq : ∀ t : ℝ, ∫ s in (0 : ℝ)..L, f s * Real.cos (t * s) = c := fun t => by
    have hpt : ∀ s : ℝ, f s * (1 - Real.cos (t * s)) = f s - f s * Real.cos (t * s) := fun s => by
      ring
    have ht := h0 t
    simp_rw [hpt] at ht
    have hi_fc : IntervalIntegrable (fun s => f s * Real.cos (t * s)) volume 0 L :=
      (hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
        0 L
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 L) hi_fc] at ht
    linarith
  have hc_zero : c = 0 := by
    set e : ℕ → ℝ → ℝ := fun m s => Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * s / L)
    have he_c : ∀ m : ℕ, Continuous (e m) := fun m =>
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)
    have hfe : ∀ m : ℕ, ∫ s in (0 : ℝ)..L, f s * e m s = c := fun m => by
      have hrew : (fun s => f s * e m s) =
          fun s => f s * Real.cos ((2 * Real.pi * ((m + 1 : ℕ) : ℝ) / L) * s) :=
        funext fun s => by dsimp only [e]; ring_nf
      rw [hrew]; exact hcos_eq _
    have hbound : ∀ M : ℕ, (2 / L) * (M : ℝ) * c ^ 2 ≤ ∫ s in (0 : ℝ)..L, f s ^ 2 := fun M => by
      set α : ℝ := 2 * c / L
      set g : ℝ → ℝ := fun s => ∑ m ∈ Finset.range M, e m s
      have hg_c : Continuous g := sl_cont_finset_sum _ fun m _ => he_c m
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..L, (f s - α * g s) ^ 2 :=
        intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _
      have hexp : ∀ s : ℝ, (f s - α * g s) ^ 2 =
          f s ^ 2 - 2 * α * (f s * g s) + α ^ 2 * g s ^ 2 := fun s => by ring
      have hi_f2 : IntervalIntegrable (fun s => f s ^ 2) volume 0 L :=
        (hf.pow 2).intervalIntegrable 0 L
      have hi_fg : IntervalIntegrable (fun s => 2 * α * (f s * g s)) volume 0 L :=
        (continuous_const.mul (hf.mul hg_c)).intervalIntegrable 0 L
      have hi_g2 : IntervalIntegrable (fun s => α ^ 2 * g s ^ 2) volume 0 L :=
        (continuous_const.mul (hg_c.pow 2)).intervalIntegrable 0 L
      have hint_fg : ∫ s in (0 : ℝ)..L, f s * g s = (M : ℝ) * c := by
        have hrew : (fun s => f s * g s) = fun s => ∑ m ∈ Finset.range M, f s * e m s :=
          funext fun s => by dsimp only [g]; rw [Finset.mul_sum]
        rw [hrew, pd_intervalIntegral_finset_sum (f := fun m s => f s * e m s) _ fun m _ =>
          (hf.mul (he_c m)).intervalIntegrable 0 L]
        simp only [hfe, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hint_g2 : ∫ s in (0 : ℝ)..L, g s ^ 2 = (M : ℝ) * (L / 2) := by
        have hrew : (fun s => g s ^ 2) =
            fun s => ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, e m s * e n s :=
          funext fun s => by dsimp only [g]; rw [sq, Finset.sum_mul_sum]
        rw [hrew, pd_intervalIntegral_finset_sum
          (f := fun m s => ∑ n ∈ Finset.range M, e m s * e n s) _ fun m _ =>
          (sl_cont_finset_sum _ fun n _ => (he_c m).mul (he_c n)).intervalIntegrable 0 L]
        have hinner : ∀ m ∈ Finset.range M,
            ∫ s in (0 : ℝ)..L, (∑ n ∈ Finset.range M, e m s * e n s) = L / 2 := fun m hm => by
          rw [pd_intervalIntegral_finset_sum (f := fun n s => e m s * e n s) _ fun n _ =>
            ((he_c m).mul (he_c n)).intervalIntegrable 0 L]
          simp_rw [e, intervalIntegral_cos_ortho hL]
          simp only [Finset.sum_ite_eq, hm, ↓reduceIte]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp_rw [hexp] at hnn
      rw [intervalIntegral.integral_add (hi_f2.sub hi_fg) hi_g2,
        intervalIntegral.integral_sub hi_f2 hi_fg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint_fg, hint_g2] at hnn
      have halg : -2 * α * ((M : ℝ) * c) + α ^ 2 * ((M : ℝ) * (L / 2)) =
          -((2 / L) * (M : ℝ) * c ^ 2) := by dsimp only [α]; field_simp [hL.ne']; ring
      linarith
    by_contra hc_ne
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    have hcoeff_pos : 0 < (2 / L) * c ^ 2 := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt ((∫ s in (0 : ℝ)..L, f s ^ 2) / ((2 / L) * c ^ 2))
    have h1 := hbound M
    have h2 := (div_lt_iff₀ hcoeff_pos).mp hM
    linarith
  intro t; rw [hcos_eq t, hc_zero]

/-- Coordinate-0 even folding map `foldCoord0 L (z₀, z₁, z₂) = (|2 z₀| - L / 2, z₁, z₂)`,
mapping `closedBox3 L` continuously into `closedBox3 L`. -/
noncomputable def foldCoord0 (L : ℝ) (z : R3) : R3 :=
  WithLp.toLp 2 ![|2 * z 0| - L / 2, z 1, z 2]

lemma continuous_foldCoord0 (L : ℝ) : Continuous (foldCoord0 L) := by
  unfold foldCoord0
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).abs).sub
      continuous_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

lemma foldCoord0_boxPoint (L t : ℝ) (y : Fin 2 → ℝ) :
    foldCoord0 L (boxPoint b3 0 t y) = boxPoint b3 0 (|2 * t| - L / 2) y := by
  have h0 : (boxPoint b3 0 t y) 0 = t := by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 t y
  have h1 : (boxPoint b3 0 t y) 1 = y 0 := by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 0
  have h2 : (boxPoint b3 0 t y) 2 = y 1 := by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 1
  have r0 : (boxPoint b3 0 (|2 * t| - L / 2) y) 0 = |2 * t| - L / 2 := by
    simpa [b3, EuclideanSpace.inner_single_left] using
      boxPoint_inner_same b3 0 (|2 * t| - L / 2) y
  have r1 : (boxPoint b3 0 (|2 * t| - L / 2) y) 1 = y 0 := by
    simpa [b3, EuclideanSpace.inner_single_left] using
      boxPoint_inner_succAbove b3 0 (|2 * t| - L / 2) y 0
  have r2 : (boxPoint b3 0 (|2 * t| - L / 2) y) 2 = y 1 := by
    simpa [b3, EuclideanSpace.inner_single_left] using
      boxPoint_inner_succAbove b3 0 (|2 * t| - L / 2) y 1
  ext i
  fin_cases i
  · change |2 * (boxPoint b3 0 t y) 0| - L / 2 = (boxPoint b3 0 (|2 * t| - L / 2) y) 0
    rw [h0, r0]
  · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (|2 * t| - L / 2) y) 1
    rw [h1, r1]
  · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (|2 * t| - L / 2) y) 2
    rw [h2, r2]

/-- **1D Even-Folding Cosine Fourier Identity:** for any continuous `g : ℝ → ℂ` and `L > 0`,
`∫ t in (-L/2)..(L/2), g (|2 t| - L / 2) * exp(-i ω t) =
  ∫ u in (-L/2)..(L/2), g u * cos((ω / 2) * (u + L / 2))`. -/
private lemma intervalIntegral_fold_exp_eq_cos {L : ℝ} (hL : 0 < L) (ω : ℝ)
    {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ t in (-L / 2)..(L / 2), g (|2 * t| - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) =
      ∫ u in (-L / 2)..(L / 2), g u * (Real.cos ((ω / 2) * (u + L / 2)) : ℂ) := by
  have hcont : Continuous (fun t : ℝ =>
      g (|2 * t| - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ))) :=
    (hg.comp (((continuous_const.mul continuous_id).abs).sub continuous_const)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-L / 2) 0) (hcont.intervalIntegrable 0 (L / 2))]
  have hpos : ∫ t in (0 : ℝ)..(L / 2),
        g (|2 * t| - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) =
      (1 / 2 : ℂ) * ∫ u in (-L / 2)..(L / 2),
        g u * Complex.exp (-Complex.I * ((ω / 2) * (u + L / 2) : ℂ)) := by
    have hcongr : ∫ t in (0 : ℝ)..(L / 2),
          g (|2 * t| - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) =
        ∫ t in (0 : ℝ)..(L / 2),
          g (2 * t - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ L / 2)] at ht
      rw [abs_of_nonneg (by linarith [ht.1])]
    rw [hcongr]
    set F : ℝ → ℂ := fun u => g u * Complex.exp (-Complex.I * ((ω / 2) * (u + L / 2) : ℂ))
    have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := L / 2) (c := (2 : ℝ))
      (d := L / 2) (f := F) (by norm_num)
    have hrew : (fun t : ℝ => F (2 * t - L / 2)) =
        fun t => g (2 * t - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) := funext fun t => by
      dsimp only [F]; congr 2; push_cast; ring
    rw [hrew] at hsub
    have ha : (2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
    have hb : (2 : ℝ) * (L / 2) - L / 2 = L / 2 := by ring
    rw [ha, hb, Complex.real_smul] at hsub
    have hhalf : ((2⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [hhalf] at hsub; exact hsub
  have hneg : ∫ t in (-L / 2)..(0 : ℝ),
        g (|2 * t| - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) =
      (1 / 2 : ℂ) * ∫ u in (-L / 2)..(L / 2),
        g u * Complex.exp (Complex.I * ((ω / 2) * (u + L / 2) : ℂ)) := by
    have hcongr : ∫ t in (-L / 2)..(0 : ℝ),
          g (|2 * t| - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) =
        ∫ t in (-L / 2)..(0 : ℝ),
          g ((-2) * t - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : -L / 2 ≤ 0)] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]; ring_nf
    rw [hcongr]
    set G : ℝ → ℂ := fun u => g u * Complex.exp (Complex.I * ((ω / 2) * (u + L / 2) : ℂ))
    have hsub := intervalIntegral.integral_comp_mul_sub (a := -L / 2) (b := (0 : ℝ)) (c := (-2 : ℝ))
      (d := L / 2) (f := G) (by norm_num)
    have hrew : (fun t : ℝ => G ((-2) * t - L / 2)) =
        fun t => g ((-2) * t - L / 2) * Complex.exp (-Complex.I * (ω * t : ℂ)) := funext fun t => by
      dsimp only [G]; congr 2; push_cast; ring
    rw [hrew] at hsub
    have ha : (-2 : ℝ) * (-L / 2) - L / 2 = L / 2 := by ring
    have hb : (-2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
    rw [ha, hb] at hsub
    rw [intervalIntegral.integral_symm (-L / 2) (L / 2)] at hsub
    rw [Complex.real_smul] at hsub
    have hneg_inv : (((-2 : ℝ)⁻¹ : ℝ) : ℂ) * -(∫ x in (-L / 2)..(L / 2), G x) =
        (1 / 2 : ℂ) * ∫ x in (-L / 2)..(L / 2), G x := by push_cast; ring
    rw [hneg_inv] at hsub; exact hsub
  rw [hneg, hpos, ← mul_add]
  have hi_p : IntervalIntegrable (fun u : ℝ =>
      g u * Complex.exp (Complex.I * ((ω / 2) * (u + L / 2) : ℂ))) volume (-L / 2) (L / 2) :=
    (hg.mul (Complex.continuous_exp.comp (continuous_const.mul
      (continuous_const.mul
        (Complex.continuous_ofReal.add continuous_const))))).intervalIntegrable _ _
  have hi_m : IntervalIntegrable (fun u : ℝ =>
      g u * Complex.exp (-Complex.I * ((ω / 2) * (u + L / 2) : ℂ))) volume (-L / 2) (L / 2) :=
    (hg.mul (Complex.continuous_exp.comp (continuous_const.mul
      (continuous_const.mul
        (Complex.continuous_ofReal.add continuous_const))))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hi_p hi_m, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hcos : (Real.cos ((ω / 2) * (u + L / 2)) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((ω / 2) * (u + L / 2) : ℂ)) +
        Complex.exp (-Complex.I * ((ω / 2) * (u + L / 2) : ℂ))) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (((ω / 2) * (u + L / 2) : ℝ) : ℂ) * Complex.I =
        Complex.I * ((ω / 2) * (u + L / 2) : ℂ) := by push_cast; ring
    have h2 : (-(((ω / 2) * (u + L / 2) : ℝ) : ℂ)) * Complex.I =
        -Complex.I * ((ω / 2) * (u + L / 2) : ℂ) := by push_cast; ring
    rw [h1, h2]; ring
  rw [hcos]; ring

/-- **Even-Folding 3D Box Fourier Identity:** for any continuous `W : R3 → ℝ`, `L > 0`, and
`ξ : R3`, writing `ξ' = WithLp.toLp 2 ![0, ξ 1, ξ 2]`:
`boxFourier3D L (fun z => W (foldCoord0 L z)) ξ =
  ∫ x in boxSetND b3 L, (W x : ℂ) * Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) *
    Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))`. -/
lemma boxFourier3D_foldCoord0_eq {L : ℝ} (hL : 0 < L) {W : R3 → ℝ} (hW : Continuous W) (ξ : R3) :
    let ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
    boxFourier3D L (fun z => W (foldCoord0 L z)) ξ =
      ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) := by
  intro ξ'
  change (∫ z in boxSetND b3 L,
      Complex.exp (Complex.I * (⟪-ξ, z⟫_ℝ : ℂ)) * ((W (foldCoord0 L z) : ℝ) : ℂ)) = _
  have hf_l : Continuous (fun z : R3 =>
      Complex.exp (Complex.I * (⟪-ξ, z⟫_ℝ : ℂ)) * ((W (foldCoord0 L z) : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (innerSL ℝ (-ξ)).continuous))).mul
      (Complex.continuous_ofReal.comp (hW.comp (continuous_foldCoord0 L)))
  have hf_r : Continuous (fun x : R3 =>
      ((W x : ℝ) : ℂ) * (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
    ((Complex.continuous_ofReal.comp hW).mul
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
          continuous_const))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
  rw [integral_boxSetND_eq_iterated b3 hL 0 hf_l, integral_boxSetND_eq_iterated b3 hL 0 hf_r]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hinner_l : ∀ t : ℝ, ⟪-ξ, boxPoint b3 0 t y⟫_ℝ = -(ξ 0 * t + (ξ 1 * y 0 + ξ 2 * y 1)) := by
    intro t
    have h0 : (boxPoint b3 0 t y) 0 = t := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 t y
    have h1 : (boxPoint b3 0 t y) 1 = y 0 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 0
    have h2 : (boxPoint b3 0 t y) 2 = y 1 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 1
    rw [inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      h0, h1, h2]
    simp; ring
  have hinner_r : ∀ u : ℝ, ⟪ξ', boxPoint b3 0 u y⟫_ℝ = ξ 1 * y 0 + ξ 2 * y 1 := by
    intro u
    have h1 : (boxPoint b3 0 u y) 1 = y 0 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 u y 0
    have h2 : (boxPoint b3 0 u y) 2 = y 1 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 u y 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, h1, h2]
    simp [ξ']; ring
  have h0_r : ∀ u : ℝ, (boxPoint b3 0 u y) 0 = u := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 u y
  set phaseY : ℂ := Complex.exp (-Complex.I * ((ξ 1 * y 0 + ξ 2 * y 1 : ℝ) : ℂ))
  have hl_pt : ∀ t : ℝ,
      Complex.exp (Complex.I * (⟪-ξ, boxPoint b3 0 t y⟫_ℝ : ℂ)) *
          ((W (foldCoord0 L (boxPoint b3 0 t y)) : ℝ) : ℂ) =
        phaseY * (((W (boxPoint b3 0 (|2 * t| - L / 2) y) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ 0 * t : ℂ))) := fun t => by
    rw [foldCoord0_boxPoint, hinner_l t]
    have hexp : Complex.exp (Complex.I * ((-(ξ 0 * t + (ξ 1 * y 0 + ξ 2 * y 1)) : ℝ) : ℂ)) =
        phaseY * Complex.exp (-Complex.I * (ξ 0 * t : ℂ)) := by
      dsimp only [phaseY]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hr_pt : ∀ u : ℝ,
      ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
          (Real.cos ((ξ 0 / 2) * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
          Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ)) =
        phaseY * (((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
          (Real.cos ((ξ 0 / 2) * (u + L / 2)) : ℂ)) := fun u => by
    rw [h0_r u, hinner_r u]; dsimp only [phaseY]; ring
  simp_rw [hl_pt, hr_pt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1
  have hg_cont : Continuous (fun u : ℝ => ((W (boxPoint b3 0 u y) : ℝ) : ℂ)) := by
    have hbp : Continuous (fun u : ℝ => boxPoint b3 0 u y) := by
      have hfun : (fun u : ℝ => boxPoint b3 0 u y) = fun u => boxPoint b3 0 0 y + u • b3 0 :=
        funext fun u => boxPoint_eq_add_smul b3 0 u y
      rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)
    exact Complex.continuous_ofReal.comp (hW.comp hbp)
  exact intervalIntegral_fold_exp_eq_cos hL (ξ 0) hg_cont

/-! ### Section 3: Flat-Face Local Partial-Data Simultaneous Uniqueness & Concrete Witness -/

/-- Inductive step at order `k`: if `a_j = b_j` for all `2 ≤ j < k` and the nonlinear weak `H¹`
DtN maps agree on ALL small `C²` traces `g` and `C²` tests `h` vanishing on the inaccessible flat
face `{x : x 0 = -L / 2}`, then `a_k x = b_k x` for EVERY `x ∈ closedBox3 L`! -/
lemma partialData_poly_semilinear_step_uniqueness_3D
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN_partial : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_face : ∀ x : R3, x 0 = -L / 2 → g x = 0)
      (_hh_face : ∀ x : R3, x 0 = -L / 2 → h x = 0)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, a k x = b k x := by
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  set W : R3 → ℝ := fun x => (a k x - b k x) * (x 0 + L / 2) ^ (k - 1)
  have hW_cont : Continuous W :=
    ((ha_c k hk_mem).sub (hb_c k hk_mem)).mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const).pow (k - 1))
  -- Step 1: For every tangential `ξ'` (`ξ' 0 = 0`) and every `t : ℝ`,
  -- `∫_{Q_L} W(x) * (1 - cos(t (x 0 + L / 2))) * exp(-i ⟪ξ', x⟫) = 0`!
  have hone_sub_cos_zero : ∀ (ξ' : R3), ξ' 0 = 0 → ∀ t : ℝ,
      ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (1 - Real.cos (t * (x 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) = 0 := by
    intro ξ' hξ'0 t
    set a₀ : ℝ := t / 2
    set a' : R3 := (-(1 / 2 : ℝ)) • ξ'
    have ha'0 : a' 0 = 0 := by dsimp only [a']; simp [hξ'0]
    obtain ⟨b', hb'0, hab_orth, hab_norm⟩ := exists_tangential_ortho_R3 a₀ ha'0
    have hneg_orth : ⟪a', -b'⟫_ℝ = 0 := by rw [inner_neg_right, hab_orth, neg_zero]
    have hneg_norm : ‖-b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2 := by rw [norm_neg]; exact hab_norm
    have hneg_b0 : (-b') 0 = 0 := by simp [hb'0]
    set B : ℝ := max L (Real.exp (‖b'‖ * (Real.sqrt 3 * L / 2)))
    have hB_pos : 0 < B := lt_of_lt_of_le hL (le_max_left _ _)
    have hbox_norm : ∀ x ∈ closedBox3 L, ‖x‖ ≤ Real.sqrt 3 * L / 2 := fun x hx => by
      have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hcoord : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ (L / 2) ^ 2 := fun i => by
          have h := pd_mem_closedBox3_coord hx i
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [h.1], h.2⟩) 2
        have hr : (Real.sqrt 3 * L / 2) ^ 2 = 3 * (L / 2) ^ 2 := by
          rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
        linarith [hcoord 0, hcoord 1, hcoord 2]
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ ≤ Real.sqrt ((Real.sqrt 3 * L / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 3 * L / 2 := Real.sqrt_sq (by positivity)
    have hface_bd : ∀ (b'' : R3), ‖b''‖ = ‖b'‖ → ∀ x ∈ closedBox3 L,
        |faceHarmCos L a₀ a' b'' x| ≤ B ∧ |faceHarmSin L a₀ a' b'' x| ≤ B := fun b'' hb'' x hx => by
      have hexp : Real.exp ⟪b'', x⟫_ℝ ≤ B := by
        refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_right L _)
        calc ⟪b'', x⟫_ℝ ≤ |⟪b'', x⟫_ℝ| := le_abs_self _
          _ ≤ ‖b''‖ * ‖x‖ := abs_real_inner_le_norm b'' x
          _ ≤ ‖b'‖ * (Real.sqrt 3 * L / 2) := by
              rw [hb'']; exact mul_le_mul_of_nonneg_left (hbox_norm x hx) (norm_nonneg _)
      constructor
      · unfold faceHarmCos; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp ⟪b'', x⟫_ℝ * |Real.sin (a₀ * (x 0 + L / 2))| * |Real.cos ⟪a', x⟫_ℝ|
            ≤ Real.exp ⟪b'', x⟫_ℝ * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le)
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = Real.exp ⟪b'', x⟫_ℝ := by ring
          _ ≤ B := hexp
      · unfold faceHarmSin; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp ⟪b'', x⟫_ℝ * |Real.sin (a₀ * (x 0 + L / 2))| * |Real.sin ⟪a', x⟫_ℝ|
            ≤ Real.exp ⟪b'', x⟫_ℝ * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le)
                (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = Real.exp ⟪b'', x⟫_ℝ := by ring
          _ ≤ B := hexp
    have hshift_bd : ∀ x ∈ closedBox3 L, |x 0 + L / 2| ≤ B := fun x hx => by
      have h0 := pd_mem_closedBox3_coord hx 0
      rw [abs_of_nonneg (by linarith [h0.1])]
      exact (by linarith [h0.2] : x 0 + L / 2 ≤ L).trans (le_max_left _ _)
    have hpair_zero : ∀ (f₀ g₁ : R3 → ℝ) (hf₀ : ContDiff ℝ 2 f₀) (hg₁ : ContDiff ℝ 2 g₁),
        (∀ x ∈ closedBox3 L, laplacianR f₀ x = 0) →
        (∀ x ∈ closedBox3 L, laplacianR g₁ x = 0) →
        (∀ x : R3, x 0 = -L / 2 → f₀ x = 0) →
        (∀ x : R3, x 0 = -L / 2 → g₁ x = 0) →
        (∀ x ∈ closedBox3 L, |f₀ x| ≤ B) →
        (∀ x ∈ closedBox3 L, |g₁ x| ≤ B) →
        ∫ x in boxSetND b3 L, W x * f₀ x * g₁ x = 0 := by
      intro f₀ g₁ hf₀ hg₁ hf₀_h hg₁_h hf₀_f hg₁_f hf₀_b hg₁_b
      let j0 : Fin k := ⟨0, by omega⟩
      let f : Fin k → R3 → ℝ := fun j => if j = j0 then g₁ else fun y => y 0 + L / 2
      have hprod_eq : ∀ x : R3, ∏ j : Fin k, f j x = g₁ x * (x 0 + L / 2) ^ (k - 1) := fun x => by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => f j x) (Finset.mem_univ j0)]
        have h0 : f j0 x = g₁ x := by simp [f]
        have hrest : ∏ j ∈ Finset.univ.erase j0, f j x = (x 0 + L / 2) ^ (k - 1) := by
          have hcongr : ∏ j ∈ Finset.univ.erase j0, f j x =
              ∏ _j ∈ Finset.univ.erase j0, (x 0 + L / 2) :=
            Finset.prod_congr rfl fun j hj => by
              have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
              simp [f, hne]
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
            Finset.card_univ, Fintype.card_fin]
        rw [h0, hrest]
      have hf_cd : ∀ j : Fin k, ContDiff ℝ 2 (f j) := fun j => by
        dsimp only [f]; split_ifs
        · exact hg₁
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add contDiff_const
      have hf_harm : ∀ j : Fin k, ∀ x ∈ closedBox3 L, laplacianR (f j) x = 0 := fun j x hx => by
        dsimp only [f]; split_ifs
        · exact hg₁_h x hx
        · exact laplacianR_x0_shift_eq_zero L x
      have hf_face : ∀ j : Fin k, ∀ x : R3, x 0 = -L / 2 → f j x = 0 := fun j x hx => by
        dsimp only [f]; split_ifs
        · exact hg₁_f x hx
        · dsimp only; rw [hx]; ring
      have hf_b : ∀ j : Fin k, ∀ x ∈ closedBox3 L, |f j x| ≤ B := fun j x hx => by
        dsimp only [f]; split_ifs
        · exact hg₁_b x hx
        · exact hshift_bd x hx
      set C_err : ℝ := ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1))
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hCerr_nn : 0 ≤ C_err := by
        dsimp only [C_err]; have hpe := polyErrConst_nonneg (L := L) hMa N; positivity
      have habs_le : |∫ x in boxSetND b3 L, W x * f₀ x * g₁ x| ≤ 0 := by
        refine le_of_forall_pos_le_add fun η hη => ?_
        set ε : ℝ := min (polySemilinearRadius L M_a N / ((k : ℝ) * B)) (η / (C_err + 1))
        have hε_pos : 0 < ε :=
          lt_min (div_pos (polySemilinearRadius_pos hMa N) (mul_pos hk_pos hB_pos))
            (div_pos hη (by linarith))
        have hsmall : ε * (k : ℝ) * B ≤ polySemilinearRadius L M_a N := by
          calc ε * (k : ℝ) * B = ε * ((k : ℝ) * B) := by ring
            _ ≤ (polySemilinearRadius L M_a N / ((k : ℝ) * B)) * ((k : ℝ) * B) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos hk_pos hB_pos).le
            _ = polySemilinearRadius L M_a N := div_mul_cancel₀ _ (mul_pos hk_pos hB_pos).ne'
        have hlin := poly_semilinear_higher_order_linearization_bound hL hMa hB_pos.le hε_pos le_rfl
          hk2 hkN ha_c hb_c ha_b hb_b hagree hf₀ hf₀_h hf₀_b hf_cd hf_harm hf_b hsmall
          (fun S => by
            have hS_face : ∀ x : R3, x 0 = -L / 2 → ε * ∑ i ∈ S, f i x = 0 := fun x hx => by
              rw [Finset.sum_eq_zero fun i _ => hf_face i x hx, mul_zero]
            dsimp only
            rw [hDtN_partial _ _ _ hf₀ hS_face hf₀_f _, sub_self, abs_zero])
        have hrew_int : (∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x) =
            ∫ x in boxSetND b3 L, W x * f₀ x * g₁ x := by
          refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
          rw [hprod_eq x]; dsimp only [W]; ring
        rw [hrew_int, mul_zero, zero_add] at hlin
        have hCε : C_err * ε ≤ η := by
          calc C_err * ε ≤ (C_err + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
            _ ≤ (C_err + 1) * (η / (C_err + 1)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
            _ = η := mul_div_cancel₀ _ (by linarith)
        dsimp only [C_err] at hCε; linarith
      exact abs_nonpos_iff.mp habs_le
    have hcc := hpair_zero (faceHarmCos L a₀ a' b') (faceHarmCos L a₀ a' (-b'))
      (contDiff_faceHarmCos L a₀ a' b') (contDiff_faceHarmCos L a₀ a' (-b'))
      (fun x _ => laplacianR_faceHarmCos_eq_zero ha'0 hb'0 hab_orth hab_norm x)
      (fun x _ => laplacianR_faceHarmCos_eq_zero ha'0 hneg_b0 hneg_orth hneg_norm x)
      (fun _ hx => faceHarmCos_eq_zero_of_face L a₀ a' b' hx)
      (fun _ hx => faceHarmCos_eq_zero_of_face L a₀ a' (-b') hx)
      (fun x hx => (hface_bd b' rfl x hx).1) (fun x hx => (hface_bd (-b') (norm_neg _) x hx).1)
    have hss := hpair_zero (faceHarmSin L a₀ a' b') (faceHarmSin L a₀ a' (-b'))
      (contDiff_faceHarmSin L a₀ a' b') (contDiff_faceHarmSin L a₀ a' (-b'))
      (fun x _ => laplacianR_faceHarmSin_eq_zero ha'0 hb'0 hab_orth hab_norm x)
      (fun x _ => laplacianR_faceHarmSin_eq_zero ha'0 hneg_b0 hneg_orth hneg_norm x)
      (fun _ hx => faceHarmSin_eq_zero_of_face L a₀ a' b' hx)
      (fun _ hx => faceHarmSin_eq_zero_of_face L a₀ a' (-b') hx)
      (fun x hx => (hface_bd b' rfl x hx).2) (fun x hx => (hface_bd (-b') (norm_neg _) x hx).2)
    have hcs := hpair_zero (faceHarmCos L a₀ a' b') (faceHarmSin L a₀ a' (-b'))
      (contDiff_faceHarmCos L a₀ a' b') (contDiff_faceHarmSin L a₀ a' (-b'))
      (fun x _ => laplacianR_faceHarmCos_eq_zero ha'0 hb'0 hab_orth hab_norm x)
      (fun x _ => laplacianR_faceHarmSin_eq_zero ha'0 hneg_b0 hneg_orth hneg_norm x)
      (fun _ hx => faceHarmCos_eq_zero_of_face L a₀ a' b' hx)
      (fun _ hx => faceHarmSin_eq_zero_of_face L a₀ a' (-b') hx)
      (fun x hx => (hface_bd b' rfl x hx).1) (fun x hx => (hface_bd (-b') (norm_neg _) x hx).2)
    have hsc := hpair_zero (faceHarmSin L a₀ a' b') (faceHarmCos L a₀ a' (-b'))
      (contDiff_faceHarmSin L a₀ a' b') (contDiff_faceHarmCos L a₀ a' (-b'))
      (fun x _ => laplacianR_faceHarmSin_eq_zero ha'0 hb'0 hab_orth hab_norm x)
      (fun x _ => laplacianR_faceHarmCos_eq_zero ha'0 hneg_b0 hneg_orth hneg_norm x)
      (fun _ hx => faceHarmSin_eq_zero_of_face L a₀ a' b' hx)
      (fun _ hx => faceHarmCos_eq_zero_of_face L a₀ a' (-b') hx)
      (fun x hx => (hface_bd b' rfl x hx).2) (fun x hx => (hface_bd (-b') (norm_neg _) x hx).1)
    have htrig_cos : ∀ x : R3, (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ =
        2 * (faceHarmCos L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x -
          faceHarmSin L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x) := fun x => by
      unfold faceHarmCos faceHarmSin
      have hexp1 : Real.exp ⟪b', x⟫_ℝ * Real.exp ⟪-b', x⟫_ℝ = 1 := by
        rw [← Real.exp_add, inner_neg_left, add_neg_cancel, Real.exp_zero]
      have h2a : 2 * ⟪a', x⟫_ℝ = -⟪ξ', x⟫_ℝ := by
        dsimp only [a']; rw [inner_smul_left]; simp
      have hsin2 : 1 - Real.cos (t * (x 0 + L / 2)) = 2 * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 := by
        have h2a0 : t * (x 0 + L / 2) = 2 * (a₀ * (x 0 + L / 2)) := by dsimp only [a₀]; ring
        rw [h2a0, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (a₀ * (x 0 + L / 2))]
      have hcos2 : Real.cos ⟪ξ', x⟫_ℝ =
          Real.cos ⟪a', x⟫_ℝ ^ 2 - Real.sin ⟪a', x⟫_ℝ ^ 2 := by
        rw [← Real.cos_neg, ← h2a, two_mul, Real.cos_add]; ring
      rw [hsin2, hcos2]
      calc 2 * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 * (Real.cos ⟪a', x⟫_ℝ ^ 2 - Real.sin ⟪a', x⟫_ℝ ^ 2)
          = 2 * (Real.exp ⟪b', x⟫_ℝ * Real.exp ⟪-b', x⟫_ℝ) * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 *
              (Real.cos ⟪a', x⟫_ℝ ^ 2 - Real.sin ⟪a', x⟫_ℝ ^ 2) := by rw [hexp1, mul_one]
        _ = _ := by ring
    have htrig_sin : ∀ x : R3, (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) =
        2 * (faceHarmCos L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x +
          faceHarmSin L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x) := fun x => by
      unfold faceHarmCos faceHarmSin
      have hexp1 : Real.exp ⟪b', x⟫_ℝ * Real.exp ⟪-b', x⟫_ℝ = 1 := by
        rw [← Real.exp_add, inner_neg_left, add_neg_cancel, Real.exp_zero]
      have h2a : 2 * ⟪a', x⟫_ℝ = -⟪ξ', x⟫_ℝ := by
        dsimp only [a']; rw [inner_smul_left]; simp
      have hsin2 : 1 - Real.cos (t * (x 0 + L / 2)) = 2 * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 := by
        have h2a0 : t * (x 0 + L / 2) = 2 * (a₀ * (x 0 + L / 2)) := by dsimp only [a₀]; ring
        rw [h2a0, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (a₀ * (x 0 + L / 2))]
      have hsin_2a : -Real.sin ⟪ξ', x⟫_ℝ = 2 * Real.sin ⟪a', x⟫_ℝ * Real.cos ⟪a', x⟫_ℝ := by
        rw [← Real.sin_neg, ← h2a, two_mul, Real.sin_add]; ring
      rw [hsin2, hsin_2a]
      calc 2 * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 * (2 * Real.sin ⟪a', x⟫_ℝ * Real.cos ⟪a', x⟫_ℝ)
          = 2 * (Real.exp ⟪b', x⟫_ℝ * Real.exp ⟪-b', x⟫_ℝ) * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 *
              (2 * Real.sin ⟪a', x⟫_ℝ * Real.cos ⟪a', x⟫_ℝ) := by rw [hexp1, mul_one]
        _ = _ := by ring
    have hre_zero : ∫ x in boxSetND b3 L,
        W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ = 0 := by
      have hcongr : (∫ x in boxSetND b3 L,
            W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ) =
          2 * ((∫ x in boxSetND b3 L,
              W x * faceHarmCos L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x) -
            (∫ x in boxSetND b3 L,
              W x * faceHarmSin L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x)) := by
        have hi_cc : IntegrableOn
            (fun x => W x * faceHarmCos L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x)
            (boxSetND b3 L) volume :=
          integrableOn_boxSetND_of_continuousR b3 L
            ((hW_cont.mul (contDiff_faceHarmCos L a₀ a' b').continuous).mul
              (contDiff_faceHarmCos L a₀ a' (-b')).continuous)
        have hi_ss : IntegrableOn
            (fun x => W x * faceHarmSin L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x)
            (boxSetND b3 L) volume :=
          integrableOn_boxSetND_of_continuousR b3 L
            ((hW_cont.mul (contDiff_faceHarmSin L a₀ a' b').continuous).mul
              (contDiff_faceHarmSin L a₀ a' (-b')).continuous)
        rw [← integral_sub hi_cc hi_ss, ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          have h := htrig_cos x; rw [mul_assoc, h]; ring
      rw [hcongr, hcc, hss]; ring
    have him_zero : ∫ x in boxSetND b3 L,
        W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) = 0 := by
      have hcongr : (∫ x in boxSetND b3 L,
            W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ)) =
          2 * ((∫ x in boxSetND b3 L,
              W x * faceHarmCos L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x) +
            (∫ x in boxSetND b3 L,
              W x * faceHarmSin L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x)) := by
        have hi_cs : IntegrableOn
            (fun x => W x * faceHarmCos L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x)
            (boxSetND b3 L) volume :=
          integrableOn_boxSetND_of_continuousR b3 L
            ((hW_cont.mul (contDiff_faceHarmCos L a₀ a' b').continuous).mul
              (contDiff_faceHarmSin L a₀ a' (-b')).continuous)
        have hi_sc : IntegrableOn
            (fun x => W x * faceHarmSin L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x)
            (boxSetND b3 L) volume :=
          integrableOn_boxSetND_of_continuousR b3 L
            ((hW_cont.mul (contDiff_faceHarmSin L a₀ a' b').continuous).mul
              (contDiff_faceHarmCos L a₀ a' (-b')).continuous)
        rw [← integral_add hi_cs hi_sc, ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          have h := htrig_sin x; rw [mul_assoc, h]; ring
      rw [hcongr, hcs, hsc]; ring
    have hptC : ∀ x : R3,
        ((W x : ℝ) : ℂ) * (1 - Real.cos (t * (x 0 + L / 2)) : ℂ) *
          Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) =
        ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ) +
        ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ) *
          Complex.I := fun x => by
      have harg : -Complex.I * (⟪ξ', x⟫_ℝ : ℂ) = ((-⟪ξ', x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp_rw [hptC]
    have hc1 : Continuous (fun x : R3 =>
        ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((hW_cont.mul (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
            continuous_const))))).mul (Real.continuous_cos.comp (innerSL ℝ ξ').continuous))
    have hc2 : Continuous (fun x : R3 =>
        ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ) *
          Complex.I) :=
      (Complex.continuous_ofReal.comp
        ((hW_cont.mul (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
            continuous_const))))).mul
          (Real.continuous_sin.comp (innerSL ℝ ξ').continuous).neg)).mul continuous_const
    rw [integral_add (integrableOn_boxSetND_of_continuousC b3 L hc1)
      (integrableOn_boxSetND_of_continuousC b3 L hc2), integral_mul_const]
    have hr1 : (∫ x in boxSetND b3 L,
        ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ)) =
        ((∫ x in boxSetND b3 L,
          W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ) :=
      integral_ofReal
    have hr2 : (∫ x in boxSetND b3 L,
        ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ)) =
        ((∫ x in boxSetND b3 L,
          W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hr1, hr2, hre_zero, him_zero]
    simp
  -- Step 2: Apply Bessel cancellation to `s ↦ ∫_{y ∈ boxCube 2 L} W(s-L/2, y) e^{-iξ'·y}`
  -- to get `boxFourier3D L (fun z => W (foldCoord0 L z)) ξ = 0` for EVERY `ξ : R3`!
  have hG_four : ∀ ξ : R3, boxFourier3D L (fun z => W (foldCoord0 L z)) ξ = 0 := fun ξ => by
    set ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
    have hξ'0 : ξ' 0 = 0 := by simp [ξ']
    rw [boxFourier3D_foldCoord0_eq hL hW_cont ξ]
    set hRe : ℝ → ℝ := fun s => ∫ y in boxCube 2 L,
      W (boxPoint b3 0 (s - L / 2) y) * Real.cos ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ
    set hIm : ℝ → ℝ := fun s => ∫ y in boxCube 2 L,
      W (boxPoint b3 0 (s - L / 2) y) * (-Real.sin ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ)
    have hbp_c : Continuous (fun p : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 (p.1 - L / 2) p.2) := by
      have hfun : (fun p : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 (p.1 - L / 2) p.2) =
          fun p => boxPoint b3 0 0 p.2 + (p.1 - L / 2) • b3 0 :=
        funext fun p => boxPoint_eq_add_smul b3 0 (p.1 - L / 2) p.2
      rw [hfun]
      exact ((continuous_boxPoint b3 0 0).comp continuous_snd).add
        ((continuous_fst.sub continuous_const).smul continuous_const)
    have hK_box : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub_K : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
    have hcont_int : ∀ (Φ : ℝ × (Fin 2 → ℝ) → ℝ), Continuous Φ →
        Continuous (fun s : ℝ => ∫ y in boxCube 2 L, Φ (s, y)) := fun Φ hΦ => by
      refine continuous_iff_continuousAt.mpr fun s₀ => ?_
      have hKprod : IsCompact (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ
          (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2))) :=
        isCompact_Icc.prod hK_box
      obtain ⟨M, hM⟩ := hKprod.exists_bound_of_continuousOn hΦ.continuousOn
      have hfin : volume (boxCube 2 L) < ∞ := by
        have hvol : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
          unfold boxCube
          rw [volume_pi_pi]
          have hL2 : L / 2 - -L / 2 = L := by ring
          simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
        rw [hvol]; exact ENNReal.ofReal_lt_top
      refine continuousAt_of_dominated (bound := fun _ => M)
        (Eventually.of_forall fun s =>
          (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (by
          filter_upwards [Icc_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1)]
            with s hs
          filter_upwards [ae_restrict_mem (measurableSet_boxCube 2 L)] with y hy
          exact hM (s, y) ⟨hs, hsub_K hy⟩)
        (integrableOn_const hfin.ne)
        (Eventually.of_forall fun y =>
          (hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt)
    have hhRe_c : Continuous hRe := hcont_int
      (fun p => W (boxPoint b3 0 (p.1 - L / 2) p.2) *
        Real.cos ⟪ξ', boxPoint b3 0 (p.1 - L / 2) p.2⟫_ℝ)
      ((hW_cont.comp hbp_c).mul (Real.continuous_cos.comp ((innerSL ℝ ξ').continuous.comp hbp_c)))
    have hhIm_c : Continuous hIm := hcont_int
      (fun p => W (boxPoint b3 0 (p.1 - L / 2) p.2) *
        (-Real.sin ⟪ξ', boxPoint b3 0 (p.1 - L / 2) p.2⟫_ℝ))
      ((hW_cont.comp hbp_c).mul
        ((Real.continuous_sin.comp ((innerSL ℝ ξ').continuous.comp hbp_c)).neg))
    have hfub_slice : ∀ (ψ : ℝ → ℝ), Continuous ψ →
        (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (ψ (x 0 + L / 2) : ℂ) *
          Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) =
        ((∫ s in (0 : ℝ)..L, hRe s * ψ s : ℝ) : ℂ) +
        ((∫ s in (0 : ℝ)..L, hIm s * ψ s : ℝ) : ℂ) * Complex.I := fun ψ hψ => by
      have hfc : Continuous (fun x : R3 =>
          ((W x : ℝ) : ℂ) * (ψ (x 0 + L / 2) : ℂ) * Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
        ((Complex.continuous_ofReal.comp hW_cont).mul
          (Complex.continuous_ofReal.comp (hψ.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const)))).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
      rw [integral_boxSetND_eq_iterated b3 hL 0 hfc]
      have hshift_in : ∀ y : Fin 2 → ℝ,
          (∫ u in (-L / 2)..(L / 2),
            ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
              (ψ ((boxPoint b3 0 u y) 0 + L / 2) : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))) =
          ∫ s in (0 : ℝ)..L,
            ((W (boxPoint b3 0 (s - L / 2) y) : ℝ) : ℂ) * (ψ s : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ : ℂ)) := fun y => by
        have hsub := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := L) (d := L / 2)
          (f := fun u : ℝ => ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
            (ψ (u + L / 2) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ)))
        have ha : (0 : ℝ) - L / 2 = -L / 2 := by ring
        have hb : L - L / 2 = L / 2 := by ring
        rw [ha, hb] at hsub
        have h1 : (fun u : ℝ => ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
            (ψ ((boxPoint b3 0 u y) 0 + L / 2) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))) =
            fun u => ((W (boxPoint b3 0 u y) : ℝ) : ℂ) * (ψ (u + L / 2) : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ)) := funext fun u => by
          have h0 : (boxPoint b3 0 u y) 0 = u := by
            simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 u y
          rw [h0]
        rw [h1, ← hsub]
        refine intervalIntegral.integral_congr fun s _ => by ring_nf
      simp_rw [hshift_in]
      -- Swap `∫ y in boxCube 2 L` and `∫ s in 0..L` via Fubini on `Ioc 0 L ×ˢ boxCube 2 L`:
      have hswap : (∫ y in boxCube 2 L, ∫ s in (0 : ℝ)..L,
            ((W (boxPoint b3 0 (s - L / 2) y) : ℝ) : ℂ) * (ψ s : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ : ℂ))) =
          ∫ s in (0 : ℝ)..L, ∫ y in boxCube 2 L,
            ((W (boxPoint b3 0 (s - L / 2) y) : ℝ) : ℂ) * (ψ s : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ : ℂ)) := by
        simp_rw [intervalIntegral.integral_of_le hL.le]
        have hF_c : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
            ((W (boxPoint b3 0 (p.1 - L / 2) p.2) : ℝ) : ℂ) * (ψ p.1 : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 (p.1 - L / 2) p.2⟫_ℝ : ℂ))) :=
          ((Complex.continuous_ofReal.comp (hW_cont.comp hbp_c)).mul
            (Complex.continuous_ofReal.comp (hψ.comp continuous_fst))).mul
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp ((innerSL ℝ ξ').continuous.comp hbp_c))))
        have hF_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
            ((W (boxPoint b3 0 (p.1 - L / 2) p.2) : ℝ) : ℂ) * (ψ p.1 : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 (p.1 - L / 2) p.2⟫_ℝ : ℂ)))
            (((volume : Measure ℝ).restrict (Set.Ioc 0 L)).prod
              ((volume : Measure (Fin 2 → ℝ)).restrict (boxCube 2 L))) := by
          rw [Measure.prod_restrict]
          exact (hF_c.continuousOn.integrableOn_compact (isCompact_Icc.prod hK_box)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self hsub_K)
        exact (MeasureTheory.integral_integral_swap hF_int).symm
      rw [hswap]
      have hinner_split : ∀ s : ℝ,
          (∫ y in boxCube 2 L,
            ((W (boxPoint b3 0 (s - L / 2) y) : ℝ) : ℂ) * (ψ s : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ : ℂ))) =
          ((hRe s * ψ s : ℝ) : ℂ) + ((hIm s * ψ s : ℝ) : ℂ) * Complex.I := fun s => by
        have hpt : ∀ y : Fin 2 → ℝ,
            ((W (boxPoint b3 0 (s - L / 2) y) : ℝ) : ℂ) * (ψ s : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ : ℂ)) =
            (((W (boxPoint b3 0 (s - L / 2) y) *
                Real.cos ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ) * ψ s : ℝ) : ℂ) +
            (((W (boxPoint b3 0 (s - L / 2) y) *
                (-Real.sin ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ)) * ψ s : ℝ) : ℂ) *
              Complex.I := fun y => by
          have harg : -Complex.I * (⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ : ℂ) =
              ((-⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]; push_cast; ring
        simp_rw [hpt]
        have hc1 : Continuous (fun y : Fin 2 → ℝ =>
            (((W (boxPoint b3 0 (s - L / 2) y) *
              Real.cos ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ) * ψ s : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (((hW_cont.comp (continuous_boxPoint b3 0 (s - L / 2))).mul
              (Real.continuous_cos.comp
                ((innerSL ℝ ξ').continuous.comp (continuous_boxPoint b3 0 (s - L / 2))))).mul
              continuous_const)
        have hc2 : Continuous (fun y : Fin 2 → ℝ =>
            (((W (boxPoint b3 0 (s - L / 2) y) *
              (-Real.sin ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ)) * ψ s : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp
            (((hW_cont.comp (continuous_boxPoint b3 0 (s - L / 2))).mul
              (Real.continuous_sin.comp
                ((innerSL ℝ ξ').continuous.comp (continuous_boxPoint b3 0 (s - L / 2)))).neg).mul
              continuous_const)).mul continuous_const
        rw [integral_add
          ((hc1.continuousOn.integrableOn_compact hK_box).mono_set hsub_K)
          ((hc2.continuousOn.integrableOn_compact hK_box).mono_set hsub_K),
          integral_mul_const]
        have hr1 : (∫ y in boxCube 2 L,
            (((W (boxPoint b3 0 (s - L / 2) y) *
              Real.cos ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ) * ψ s : ℝ) : ℂ)) =
            ((∫ y in boxCube 2 L,
              (W (boxPoint b3 0 (s - L / 2) y) *
                Real.cos ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ) * ψ s : ℝ) : ℂ) :=
          integral_ofReal
        have hr2 : (∫ y in boxCube 2 L,
            (((W (boxPoint b3 0 (s - L / 2) y) *
              (-Real.sin ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ)) * ψ s : ℝ) : ℂ)) =
            ((∫ y in boxCube 2 L,
              (W (boxPoint b3 0 (s - L / 2) y) *
                (-Real.sin ⟪ξ', boxPoint b3 0 (s - L / 2) y⟫_ℝ)) * ψ s : ℝ) : ℂ) :=
          integral_ofReal
        rw [hr1, hr2, integral_mul_const, integral_mul_const]
      simp_rw [hinner_split]
      have hi1 : IntervalIntegrable (fun s => ((hRe s * ψ s : ℝ) : ℂ)) volume 0 L :=
        (Complex.continuous_ofReal.comp (hhRe_c.mul hψ)).intervalIntegrable 0 L
      have hi2 : IntervalIntegrable (fun s => ((hIm s * ψ s : ℝ) : ℂ) * Complex.I) volume 0 L :=
        ((Complex.continuous_ofReal.comp (hhIm_c.mul hψ)).mul continuous_const).intervalIntegrable
          0 L
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
      have h1 : (∫ s in (0 : ℝ)..L, ((hRe s * ψ s : ℝ) : ℂ)) =
          ((∫ s in (0 : ℝ)..L, hRe s * ψ s : ℝ) : ℂ) := intervalIntegral.integral_ofReal
      have h2 : (∫ s in (0 : ℝ)..L, ((hIm s * ψ s : ℝ) : ℂ)) =
          ((∫ s in (0 : ℝ)..L, hIm s * ψ s : ℝ) : ℂ) := intervalIntegral.integral_ofReal
      rw [h1, h2]
    have hRe_0 : ∀ t : ℝ, ∫ s in (0 : ℝ)..L, hRe s * (1 - Real.cos (t * s)) = 0 := fun t => by
      have h0 := hone_sub_cos_zero ξ' hξ'0 t
      have hfs := hfub_slice (fun s => 1 - Real.cos (t * s))
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      have heq : ((∫ s in (0 : ℝ)..L, hRe s * (1 - Real.cos (t * s)) : ℝ) : ℂ) +
          ((∫ s in (0 : ℝ)..L, hIm s * (1 - Real.cos (t * s)) : ℝ) : ℂ) * Complex.I = 0 := by
        simpa [← hfs] using h0
      simpa using congrArg Complex.re heq
    have hIm_0 : ∀ t : ℝ, ∫ s in (0 : ℝ)..L, hIm s * (1 - Real.cos (t * s)) = 0 := fun t => by
      have h0 := hone_sub_cos_zero ξ' hξ'0 t
      have hfs := hfub_slice (fun s => 1 - Real.cos (t * s))
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      have heq : ((∫ s in (0 : ℝ)..L, hRe s * (1 - Real.cos (t * s)) : ℝ) : ℂ) +
          ((∫ s in (0 : ℝ)..L, hIm s * (1 - Real.cos (t * s)) : ℝ) : ℂ) * Complex.I = 0 := by
        simpa [← hfs] using h0
      simpa using congrArg Complex.im heq
    rw [hfub_slice (fun s => Real.cos ((ξ 0 / 2) * s))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)),
      intervalIntegral_mul_cos_eq_zero_of_one_sub_cos hL hhRe_c hRe_0 (ξ 0 / 2),
      intervalIntegral_mul_cos_eq_zero_of_one_sub_cos hL hhIm_c hIm_0 (ξ 0 / 2)]
    simp
  -- Step 3: Fourier inversion gives `G = 0`, hence `a_k = b_k` on `boxSetND b3 L`,
  -- and by continuity on all of `closedBox3 L`!
  have hG_zero := eq_zero_on_closedBox3_of_boxFourier_eq_zero hL
    (hW_cont.comp (continuous_foldCoord0 L)) (fun ξ => hG_four (-ξ))
  have hopen : ∀ x ∈ boxSetND b3 L, a k x = b k x := fun x hx => by
    have h0_mem : -L / 2 < x 0 ∧ x 0 ≤ L / 2 := by
      have h := hx 0; rw [Set.mem_Ioc, sl_inner_b3] at h; exact h
    have h1_mem : -L / 2 < x 1 ∧ x 1 ≤ L / 2 := by
      have h := hx 1; rw [Set.mem_Ioc, sl_inner_b3] at h; exact h
    have h2_mem : -L / 2 < x 2 ∧ x 2 ≤ L / 2 := by
      have h := hx 2; rw [Set.mem_Ioc, sl_inner_b3] at h; exact h
    set z : R3 := WithLp.toLp 2 ![(x 0 + L / 2) / 2, x 1, x 2]
    have hz_cl : z ∈ closedBox3 L := pd_mem_closedBox3_of_coord fun i => by
      fin_cases i
      · change -L / 2 ≤ (x 0 + L / 2) / 2 ∧ (x 0 + L / 2) / 2 ≤ L / 2
        constructor <;> linarith [h0_mem.1, h0_mem.2]
      · change -L / 2 ≤ x 1 ∧ x 1 ≤ L / 2; exact ⟨h1_mem.1.le, h1_mem.2⟩
      · change -L / 2 ≤ x 2 ∧ x 2 ≤ L / 2; exact ⟨h2_mem.1.le, h2_mem.2⟩
    have hfold_z : foldCoord0 L z = x := by
      ext i; fin_cases i
      · change |2 * ((x 0 + L / 2) / 2)| - L / 2 = x 0
        rw [abs_of_pos (by linarith [h0_mem.1])]; ring
      · simp [foldCoord0, z]
      · simp [foldCoord0, z]
    have hWz : W x = 0 := by rw [← hfold_z]; exact hG_zero z hz_cl
    have hpow_pos : 0 < (x 0 + L / 2) ^ (k - 1) := pow_pos (by linarith [h0_mem.1]) (k - 1)
    have hdiff : a k x - b k x = 0 := (mul_eq_zero.mp hWz).resolve_right hpow_pos.ne'
    linarith
  intro x hx
  have hcl_mem : x ∈ closure (boxSetND b3 L) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε / (Real.sqrt 3 * L + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set y : R3 := (1 - δ) • x
    refine ⟨y, ?_, ?_⟩
    · intro i
      have hi := pd_mem_closedBox3_coord hx i
      rw [Set.mem_Ioc, sl_inner_b3]
      dsimp only [y]; simp only [PiLp.smul_apply, smul_eq_mul]
      constructor
      · nlinarith [hi.1, hL, hδ_pos]
      · nlinarith [hi.2, hL, hδ_pos]
    · rw [dist_eq_norm]
      have hsub : x - y = δ • x := by dsimp only [y]; rw [sub_smul, one_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hx_le : ‖x‖ ≤ Real.sqrt 3 * L / 2 := by
        have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have hcoord : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ (L / 2) ^ 2 := fun i => by
            have h := pd_mem_closedBox3_coord hx i
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [h.1], h.2⟩) 2
          have hr : (Real.sqrt 3 * L / 2) ^ 2 = 3 * (L / 2) ^ 2 := by
            rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
          linarith [hcoord 0, hcoord 1, hcoord 2]
        calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
          _ ≤ Real.sqrt ((Real.sqrt 3 * L / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt 3 * L / 2 := Real.sqrt_sq (by positivity)
      have hlt_rad : Real.sqrt 3 * L / 2 < Real.sqrt 3 * L + 1 := by
        linarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hL]
      calc δ * ‖x‖ ≤ δ * (Real.sqrt 3 * L / 2) := mul_le_mul_of_nonneg_left hx_le hδ_pos.le
        _ < δ * (Real.sqrt 3 * L + 1) := mul_lt_mul_of_pos_left hlt_rad hδ_pos
        _ ≤ (ε / (Real.sqrt 3 * L + 1)) * (Real.sqrt 3 * L + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
  have hclosed : IsClosed {y : R3 | a k y = b k y} :=
    isClosed_eq (ha_c k hk_mem) (hb_c k hk_mem)
  exact closure_minimal (fun y hy => hopen y hy) hclosed hcl_mem

/-- **HEADLINE THEOREM 1 (Krupchyk–Uhlmann / LLLS Local Partial-Data `Γ × Γ` Simultaneous
Inductive Uniqueness for Realizable Weak `H¹ ∩ C` 3D Polynomial Semilinear Calderón):**
For ANY degree `N ≥ 2` and ANY two families of continuous signed coefficients
`a_2, …, a_N, b_2, …, b_N ∈ C(closedBox3 L)` (ZERO positivity, ZERO smallness, ZERO `C²` regularity,
ZERO CGO assumptions!), if their nonlinear weak `H¹` Dirichlet-to-Neumann maps agree ONLY on
traces `g` and tests `h` that BOTH vanish identically on the inaccessible flat face
`Γ₀ = {x ∈ ∂Q_L : x 0 = -L / 2}`, then **`a_k x = b_k x` simultaneously for EVERY `2 ≤ k ≤ N`
and EVERY `x ∈ closedBox3 L`**! -/
theorem partialData_poly_semilinear_simultaneous_uniqueness_3D
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hDtN_partial : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_face : ∀ x : R3, x 0 = -L / 2 → g x = 0)
      (_hh_face : ∀ x : R3, x 0 = -L / 2 → h x = 0)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk_mem
    have ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk_mem
    have hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x := fun j hj2 hjk =>
      ih j hjk (Finset.mem_Icc.mpr ⟨hj2, le_trans hjk.le hkN⟩)
    exact partialData_poly_semilinear_step_uniqueness_3D hL hMa hk2 hkN
      ha_c hb_c ha_b hb_b hagree hDtN_partial

/-- **HEADLINE THEOREM 2 (Concrete Degree-3 Non-Vacuous Local Partial-Data `Γ × Γ` Witness):**
On `Q_1` with `N = 3`, `M_a = 1`, the two cubic nonlinearities sharing `a_2 = b_2 = slBump3D` and
differing at `a_3 = slBump3D ≠ 0 = b_3` produce **DISTINCT** nonlinear weak `H¹` DtN pairings on a
concrete trace `g` and test `h` that **BOTH vanish identically on the inaccessible face
`x 0 = -1 / 2`**! -/
theorem concrete_partialData_poly_semilinear_witness_3D :
    let hL : (0 : ℝ) < 1 := by norm_num
    let hMa : (0 : ℝ) ≤ 1 := by norm_num
    let a : ℕ → R3 → ℝ := fun j => if j = 2 ∨ j = 3 then slBump3D else fun _ => 0
    let b : ℕ → R3 → ℝ := fun j => if j = 2 then slBump3D else fun _ => 0
    let ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j) := fun j _ => by
      dsimp only [a]; split_ifs
      · exact slBump3D_contDiff.continuous
      · exact continuous_const
    let hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j) := fun j _ => by
      dsimp only [b]; split_ifs
      · exact slBump3D_contDiff.continuous
      · exact continuous_const
    let hsl_b : ∀ x ∈ closedBox3 1, |slBump3D x| ≤ 1 := fun x _ => by
      unfold slBump3D
      have h0 : 0 ≤ slBump1D (x 0) := slBump1D.nonneg
      have h1 : 0 ≤ slBump1D (x 1) := slBump1D.nonneg
      have h2 : 0 ≤ slBump1D (x 2) := slBump1D.nonneg
      have l0 : slBump1D (x 0) ≤ 1 := slBump1D.le_one
      have l1 : slBump1D (x 1) ≤ 1 := slBump1D.le_one
      have l2 : slBump1D (x 2) ≤ 1 := slBump1D.le_one
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul l0 l1 h1 zero_le_one) l2 h2
        (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
    let ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |a j x| ≤ 1 := fun j _ x hx => by
      dsimp only [a]; split_ifs
      · exact hsl_b x hx
      · simp
    let hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |b j x| ≤ 1 := fun j _ x hx => by
      dsimp only [b]; split_ifs
      · exact hsl_b x hx
      · simp
    (a 2 = b 2 ∧ a 3 0 = 1 ∧ b 3 0 = 0) ∧
    (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
       (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius 1 1 3),
      (∀ x : R3, x 0 = -1 / 2 → g x = 0) ∧
      (∀ x : R3, x 0 = -1 / 2 → h x = 0) ∧
      weakPolySemilinearDtN hL hMa 3 ha_c ha_b hg hsm
          (embH1 1 hL h (hh.of_le (by norm_num))) ≠
        weakPolySemilinearDtN hL hMa 3 hb_c hb_b hg hsm
          (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL hMa a b ha_c hb_c hsl_b ha_b hb_b
  have hb0 : slBump1D 0 = 1 := slBump1D.one_of_mem_closedBall (by simp [slBump1D])
  have hw0 : slBump3D 0 = 1 := by
    unfold slBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
  refine ⟨⟨by simp [a, b], by simp [a, hw0], by simp [b]⟩, ?_⟩
  by_contra hall
  push Not at hall
  have hDtN_p : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_ : ∀ x : R3, x 0 = -1 / 2 → g x = 0) (_ : ∀ x : R3, x 0 = -1 / 2 → h x = 0)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius 1 1 3),
      weakPolySemilinearDtN hL hMa 3 ha_c ha_b hg hsm (embH1 1 hL h (hh.of_le (by norm_num))) =
      weakPolySemilinearDtN hL hMa 3 hb_c hb_b hg hsm (embH1 1 hL h (hh.of_le (by norm_num))) :=
    fun g h hg hh hgf hhf hsm => hall g h hg hh hsm hgf hhf
  have huniq := partialData_poly_semilinear_simultaneous_uniqueness_3D hL hMa 3 ha_c hb_c ha_b hb_b
    hDtN_p 3 (by decide)
  have h0_mem : (0 : R3) ∈ closedBox3 1 :=
    boxSetND_subset_closedBox3 1 (fun j => by
      simp [b3]; norm_num)
  have h0_eq := huniq 0 h0_mem
  simp [a, b, hw0] at h0_eq

end MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D
