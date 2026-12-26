/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D

/-!
# Partial-Data `Γ × Γ` Wavenumber-Increasing Stability for 3D Nonlinear Helmholtz / Kerr

We prove **explicit uniform-in-`k` wavenumber-increasing `H⁻¹(Q_L)` stability** and
**simultaneous inductive uniqueness** for the 3D polynomial nonlinear Helmholtz / scalar Kerr
equation
$$-\Delta u - k^2 u + \sum_{j=2}^N a_j(x)\, u^j = 0 \quad \text{in } Q_L = (-L/2, L/2]^3,
\qquad u - g \in H^1_0(Q_L)$$
from **local partial-data `Γ × Γ` realizable weak `H¹(Q_L) ∩ C(closedBox3 L)` Dirichlet-to-Neumann
measurements** where BOTH the Dirichlet excitation `g` AND the boundary test `h` vanish identically
on the inaccessible flat face `Γ₀ = {x ∈ ∂Q_L : x_0 = -L / 2}`!

## Mathematical Architecture
1. **Face-Vanishing Helmholtz Probes (`faceHelmCos`, `faceHelmSin`, `faceHelmProbe`):**
   Exact Helmholtz solutions `sin(a₀ (x_0 + L / 2)) · e^{⟪b', x⟫} {cos, sin}(⟪a', x⟫)` with
   `a'_0 = b'_0 = 0`, `⟪a', b'⟫ = 0`, `a₀² + ‖a'‖² - ‖b'‖² = k²`, vanishing identically on `Γ₀`.
2. **`k`-Independent Zero-Boundary Weight `sin((π / (2 L)) (x_0 + L / 2))^{m - 1}`:**
   Pairing `m - 1` real bounded alternating tangential filler probes (`a_{j,0} = π / (2 L)`,
   `a'_j = ((-1)^j √(k² - (π / (2 L))²)) e_1`, `b'_j = 0`) with two principal face-vanishing
   probes (`a_{0,0} = a_{1,0} = α`) yields the `k`-independent strictly positive interior weight
   `sin((π / (2 L)) (x_0 + L / 2))^{m - 1}` (bounded below by `(η / L)^{m - 1}` at distance `η`
   from `Γ₀` via Jordan's inequality) AND keeps `‖∑_{j=2}^m a'_j‖ ≤ k` for every `m ≥ 2`.
3. **Regime A (Zero-Growth Real Plane Waves) + Regime B (`k`-Free Evanescent Exponent):**
   - For `|α| ≤ k / 2` and `‖η'‖ ≤ k / 2`, a 2D tangential circle-sum produces real bounded probes
     (`b' = 0`, `B = 1`), giving unconditional `O((1 + k)² δ^{1 / (m + 1)})` Hölder stability.
   - For arbitrary `α, η'`, the algebraic inequality `(‖η'‖ + k)² / 4 - k² ≤ ‖η'‖² / 2` gives an
     evanescent exponent `η_ev ≤ |α| + ‖η'‖` with **ZERO `k`-dependence** (`B = exp(L(|α|+‖η'‖))`).
4. **Zero-Boundary-Term 1D IBP + Even Folding:**
   Subtracting at `α = ξ_0 / 4` and `α = π M_osc / L` removes the DC mode and transfers the
   high-oscillation cosine term via slicewise 1D integration by parts (`sin(2 π M_osc) = 0`),
   yielding explicit `O((k + log(1/δ) / D)^{-2/5})` asymptotic decay uniform in `k ≥ 2 π / L`.

## Headline Results
1. `partialData_nonlinear_helmholtz_folded_increasing_stability_3D`: global folded weighted
   `H⁻¹(Q_L)` uniform-in-`k` increasing stability
   `C₁ (1 + k)⁴ δ^{1/(m+1)} + C₂ / (k + log(1/δ)/D)^{2/5}`.
2. `partialData_nonlinear_helmholtz_interior_increasing_stability_3D`: unweighted interior
   `H⁻¹(Q_L)` increasing stability for every `C_c²(Q_L)` test vanishing within `η > 0` of `Γ₀`.
3. `partialData_nonlinear_helmholtz_simultaneous_uniqueness_3D`: simultaneous inductive uniqueness
   of all `C¹` `a_2, …, a_N` on `closedBox3 L` from `Γ × Γ` DtN at any spectral-gap `k ≥ π / L`.
4. `concrete_partialData_nonlinear_helmholtz_kerr_witness_3D`: non-vacuous 3D scalar Kerr witness
   across `k_M = halfIntWavenumber 1 M` (`M ≥ 4`) with face-vanishing realization, weak-`H¹`
   uniqueness, and genuine `Γ × Γ` nonlinear DtN separation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real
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
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering.PartialDataNonlinearHelmholtzIncreasingStability3D

/-! ### Section 1: Face-Vanishing Helmholtz Probes and Unified `Γ × Γ` Fourier Identity -/

/-- Vanishing predicate on the single inaccessible flat face `Γ₀ = {x ∈ ℝ³ : x 0 = -L / 2}`. -/
def VanishesFace0 (L : ℝ) (f : R3 → ℝ) : Prop :=
  ∀ x : R3, x 0 = -L / 2 → f x = 0

/-- Face-vanishing cosine Helmholtz exponential probe on `ℝ³`:
`sin(a₀ (x 0 + L / 2)) * exp ⟪b', x⟫ * cos ⟪a', x⟫`. -/
def faceHelmCos (L a₀ : ℝ) (a' b' : R3) (x : R3) : ℝ :=
  Real.sin (a₀ * (x 0 + L / 2)) * harmCosExp a' b' x

/-- Face-vanishing sine Helmholtz exponential probe on `ℝ³`:
`sin(a₀ (x 0 + L / 2)) * exp ⟪b', x⟫ * sin ⟪a', x⟫`. -/
def faceHelmSin (L a₀ : ℝ) (a' b' : R3) (x : R3) : ℝ :=
  Real.sin (a₀ * (x 0 + L / 2)) * harmSinExp a' b' x

/-- Boolean selector for face-vanishing Helmholtz probes (`true ↦ cos`, `false ↦ sin`). -/
def faceHelmProbe (L a₀ : ℝ) (a' b' : R3) (s : Bool) (x : R3) : ℝ :=
  if s then faceHelmCos L a₀ a' b' x else faceHelmSin L a₀ a' b' x

lemma faceHelmCos_vanishesFace0 (L a₀ : ℝ) (a' b' : R3) :
    VanishesFace0 L (faceHelmCos L a₀ a' b') := fun x hx => by
  unfold faceHelmCos; rw [hx]; ring_nf; simp

lemma faceHelmSin_vanishesFace0 (L a₀ : ℝ) (a' b' : R3) :
    VanishesFace0 L (faceHelmSin L a₀ a' b') := fun x hx => by
  unfold faceHelmSin; rw [hx]; ring_nf; simp

lemma faceHelmProbe_vanishesFace0 (L a₀ : ℝ) (a' b' : R3) (s : Bool) :
    VanishesFace0 L (faceHelmProbe L a₀ a' b' s) := by
  cases s
  · exact faceHelmSin_vanishesFace0 L a₀ a' b'
  · exact faceHelmCos_vanishesFace0 L a₀ a' b'

lemma contDiff_sin_x0_shift (L a₀ : ℝ) :
    ContDiff ℝ 2 (fun x : R3 => Real.sin (a₀ * (x 0 + L / 2))) :=
  Real.contDiff_sin.comp
    (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
      contDiff_const))

lemma contDiff_faceHelmCos (L a₀ : ℝ) (a' b' : R3) :
    ContDiff ℝ 2 (faceHelmCos L a₀ a' b') :=
  (contDiff_sin_x0_shift L a₀).mul (contDiff_harmCosExp a' b')

lemma contDiff_faceHelmSin (L a₀ : ℝ) (a' b' : R3) :
    ContDiff ℝ 2 (faceHelmSin L a₀ a' b') :=
  (contDiff_sin_x0_shift L a₀).mul (contDiff_harmSinExp a' b')

lemma contDiff_faceHelmProbe (L a₀ : ℝ) (a' b' : R3) (s : Bool) :
    ContDiff ℝ 2 (faceHelmProbe L a₀ a' b' s) := by
  cases s
  · exact contDiff_faceHelmSin L a₀ a' b'
  · exact contDiff_faceHelmCos L a₀ a' b'

private lemma pdh_mem_closedBox3_of_coord {L : ℝ} {x : R3}
    (hx : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
  ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]

private lemma pdh_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨t, ht, rfl⟩
  have heq : (boxCoordEquiv b3 t) j = t j := by
    rw [← sl_inner_b3 j, boxCoordEquiv_inner]
  rw [heq]; exact ht j (Set.mem_univ j)

private lemma pdh_dirDerivR_sin_x0 (L a₀ : ℝ) (j : Fin 3) (x : R3) :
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
      Real.cos (a₀ * (x 0 + L / 2)) • (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) := hfd.fderiv
  rw [hfdeq]
  simp only [smul_apply, smul_eq_mul]
  change Real.cos (a₀ * (x 0 + L / 2)) * (a₀ * (b3 j) 0) = _
  fin_cases j
  · simp [b3, EuclideanSpace.basisFun_apply]; ring
  · simp [b3, EuclideanSpace.basisFun_apply]
  · simp [b3, EuclideanSpace.basisFun_apply]

private lemma pdh_dirDerivR_cos_x0 (L a₀ : ℝ) (j : Fin 3) (x : R3) :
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
      (-Real.sin (a₀ * (x 0 + L / 2))) • (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) :=
    hfd.fderiv
  rw [hfdeq]
  simp only [smul_apply, smul_eq_mul]
  change (-Real.sin (a₀ * (x 0 + L / 2))) * (a₀ * (b3 j) 0) = _
  fin_cases j
  · simp [b3, EuclideanSpace.basisFun_apply]; ring
  · simp [b3, EuclideanSpace.basisFun_apply]
  · simp [b3, EuclideanSpace.basisFun_apply]

private lemma pdh_dirDerivR_mul {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y => f y * g y) x =
      dirDerivR b3 j f x * g x + f x * dirDerivR b3 j g x := by
  unfold dirDerivR
  have hfd := ((hf.differentiable (by norm_num) x).hasFDerivAt).mul
    ((hg.differentiable (by norm_num) x).hasFDerivAt)
  have hfdeq : fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x := hfd.fderiv
  rw [hfdeq]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dirDerivR_faceHelmCos {L a₀ : ℝ} {a' b' : R3} (ha'0 : a' 0 = 0) (hb'0 : b' 0 = 0)
    (j : Fin 3) (x : R3) :
    dirDerivR b3 j (faceHelmCos L a₀ a' b') x =
      if j = 0 then a₀ * Real.cos (a₀ * (x 0 + L / 2)) * harmCosExp a' b' x
      else Real.sin (a₀ * (x 0 + L / 2)) *
        (b' j * harmCosExp a' b' x - a' j * harmSinExp a' b' x) := by
  have hmul := pdh_dirDerivR_mul ((contDiff_sin_x0_shift L a₀).of_le (by norm_num))
    ((contDiff_harmCosExp a' b').of_le (by norm_num)) j x
  change dirDerivR b3 j (fun y => Real.sin (a₀ * (y 0 + L / 2)) * harmCosExp a' b' y) x = _
  rw [hmul, pdh_dirDerivR_sin_x0, dirDerivR_harmCosExp]
  by_cases hj : j = 0
  · subst hj; simp [ha'0, hb'0]
  · simp [hj]

private lemma dirDerivR_faceHelmSin {L a₀ : ℝ} {a' b' : R3} (ha'0 : a' 0 = 0) (hb'0 : b' 0 = 0)
    (j : Fin 3) (x : R3) :
    dirDerivR b3 j (faceHelmSin L a₀ a' b') x =
      if j = 0 then a₀ * Real.cos (a₀ * (x 0 + L / 2)) * harmSinExp a' b' x
      else Real.sin (a₀ * (x 0 + L / 2)) *
        (b' j * harmSinExp a' b' x + a' j * harmCosExp a' b' x) := by
  have hmul := pdh_dirDerivR_mul ((contDiff_sin_x0_shift L a₀).of_le (by norm_num))
    ((contDiff_harmSinExp a' b').of_le (by norm_num)) j x
  change dirDerivR b3 j (fun y => Real.sin (a₀ * (y 0 + L / 2)) * harmSinExp a' b' y) x = _
  rw [hmul, pdh_dirDerivR_sin_x0, dirDerivR_harmSinExp]
  by_cases hj : j = 0
  · subst hj; simp [ha'0, hb'0]
  · simp [hj]

lemma helmOpR_faceHelmCos_eq_zero {L k a₀ : ℝ} {a' b' : R3}
    (ha'0 : a' 0 = 0) (hb'0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0)
    (hnorm : a₀ ^ 2 + ‖a'‖ ^ 2 - ‖b'‖ ^ 2 = k ^ 2) (x : R3) :
    helmOpR k (faceHelmCos L a₀ a' b') x = 0 := by
  have hcos_cd : ContDiff ℝ 1 (fun y : R3 => Real.cos (a₀ * (y 0 + L / 2))) :=
    Real.contDiff_cos.comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have hd2_0 : dirDerivR b3 0 (dirDerivR b3 0 (faceHelmCos L a₀ a' b')) x =
      -(a₀ ^ 2) * faceHelmCos L a₀ a' b' x := by
    have hfun : dirDerivR b3 0 (faceHelmCos L a₀ a' b') =
        fun y => (a₀ * Real.cos (a₀ * (y 0 + L / 2))) * harmCosExp a' b' y :=
      funext fun y => by simpa using dirDerivR_faceHelmCos (L := L) (a₀ := a₀) ha'0 hb'0 0 y
    rw [hfun]
    have hmul := pdh_dirDerivR_mul ((contDiff_const (c := a₀)).mul hcos_cd)
      ((contDiff_harmCosExp a' b').of_le (by norm_num)) 0 x
    rw [hmul, dirDerivR_harmCosExp, ha'0, hb'0]
    have hcmul := pdh_dirDerivR_mul (contDiff_const (c := a₀)) hcos_cd 0 x
    have hc0 : dirDerivR b3 0 (fun _ : R3 => a₀) x = 0 := by unfold dirDerivR; simp
    rw [hcmul, hc0, pdh_dirDerivR_cos_x0]; simp only [↓reduceIte, faceHelmCos]; ring
  have hd2_ne : ∀ j : Fin 3, j ≠ 0 →
      dirDerivR b3 j (dirDerivR b3 j (faceHelmCos L a₀ a' b')) x =
        Real.sin (a₀ * (x 0 + L / 2)) *
          ((b' j ^ 2 - a' j ^ 2) * harmCosExp a' b' x -
            2 * a' j * b' j * harmSinExp a' b' x) := fun j hj => by
    have hfun : dirDerivR b3 j (faceHelmCos L a₀ a' b') =
        fun y => Real.sin (a₀ * (y 0 + L / 2)) *
          (b' j * harmCosExp a' b' y - a' j * harmSinExp a' b' y) :=
      funext fun y => by simpa [hj] using dirDerivR_faceHelmCos (L := L) (a₀ := a₀) ha'0 hb'0 j y
    rw [hfun]
    have hcomb_cd : ContDiff ℝ 1 (fun y => b' j * harmCosExp a' b' y - a' j * harmSinExp a' b' y) :=
      (contDiff_const.mul ((contDiff_harmCosExp a' b').of_le (by norm_num))).sub
        (contDiff_const.mul ((contDiff_harmSinExp a' b').of_le (by norm_num)))
    have hmul := pdh_dirDerivR_mul ((contDiff_sin_x0_shift L a₀).of_le (by norm_num)) hcomb_cd j x
    rw [hmul, pdh_dirDerivR_sin_x0]; simp only [hj, ↓reduceIte, zero_mul, zero_add]
    congr 1
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y => b' j * harmCosExp a' b' y - a' j * harmSinExp a' b' y)
        (b' j • fderiv ℝ (harmCosExp a' b') x - a' j • fderiv ℝ (harmSinExp a' b') x) x :=
      (((contDiff_harmCosExp a' b').differentiable (by norm_num) x).hasFDerivAt.const_smul
        (b' j)).sub
        (((contDiff_harmSinExp a' b').differentiable (by norm_num) x).hasFDerivAt.const_smul (a' j))
    rw [hfd.fderiv]; simp only [sub_apply, smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (harmCosExp a' b') x (b3 j) = dirDerivR b3 j (harmCosExp a' b') x := rfl
    have h2 : fderiv ℝ (harmSinExp a' b') x (b3 j) = dirDerivR b3 j (harmSinExp a' b') x := rfl
    rw [h1, h2, dirDerivR_harmCosExp, dirDerivR_harmSinExp]; ring
  have hsum_sq : (b' 1 ^ 2 - a' 1 ^ 2) + (b' 2 ^ 2 - a' 2 ^ 2) = ‖b'‖ ^ 2 - ‖a'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, ha'0, hb'0]; ring
  have hsum_ab : a' 1 * b' 1 + a' 2 * b' 2 = 0 := by
    have h := horth
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simp [ha'0, hb'0] at h; linarith
  unfold helmOpR laplacianR
  rw [Fin.sum_univ_three, hd2_0, hd2_ne 1 (by decide), hd2_ne 2 (by decide)]
  unfold faceHelmCos
  have hcomb : -(a₀ ^ 2) * (Real.sin (a₀ * (x 0 + L / 2)) * harmCosExp a' b' x) +
      Real.sin (a₀ * (x 0 + L / 2)) *
        ((b' 1 ^ 2 - a' 1 ^ 2) * harmCosExp a' b' x - 2 * a' 1 * b' 1 * harmSinExp a' b' x) +
      Real.sin (a₀ * (x 0 + L / 2)) *
        ((b' 2 ^ 2 - a' 2 ^ 2) * harmCosExp a' b' x - 2 * a' 2 * b' 2 * harmSinExp a' b' x) =
      (-(a₀ ^ 2) + ((b' 1 ^ 2 - a' 1 ^ 2) + (b' 2 ^ 2 - a' 2 ^ 2))) *
        (Real.sin (a₀ * (x 0 + L / 2)) * harmCosExp a' b' x) -
      2 * (a' 1 * b' 1 + a' 2 * b' 2) *
        (Real.sin (a₀ * (x 0 + L / 2)) * harmSinExp a' b' x) := by ring
  rw [hcomb, hsum_sq, hsum_ab]
  have hrel : -(a₀ ^ 2) + (‖b'‖ ^ 2 - ‖a'‖ ^ 2) = -(k ^ 2) := by linarith
  rw [hrel]; ring

lemma helmOpR_faceHelmSin_eq_zero {L k a₀ : ℝ} {a' b' : R3}
    (ha'0 : a' 0 = 0) (hb'0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0)
    (hnorm : a₀ ^ 2 + ‖a'‖ ^ 2 - ‖b'‖ ^ 2 = k ^ 2) (x : R3) :
    helmOpR k (faceHelmSin L a₀ a' b') x = 0 := by
  have hcos_cd : ContDiff ℝ 1 (fun y : R3 => Real.cos (a₀ * (y 0 + L / 2))) :=
    Real.contDiff_cos.comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have hd2_0 : dirDerivR b3 0 (dirDerivR b3 0 (faceHelmSin L a₀ a' b')) x =
      -(a₀ ^ 2) * faceHelmSin L a₀ a' b' x := by
    have hfun : dirDerivR b3 0 (faceHelmSin L a₀ a' b') =
        fun y => (a₀ * Real.cos (a₀ * (y 0 + L / 2))) * harmSinExp a' b' y :=
      funext fun y => by simpa using dirDerivR_faceHelmSin (L := L) (a₀ := a₀) ha'0 hb'0 0 y
    rw [hfun]
    have hmul := pdh_dirDerivR_mul ((contDiff_const (c := a₀)).mul hcos_cd)
      ((contDiff_harmSinExp a' b').of_le (by norm_num)) 0 x
    rw [hmul, dirDerivR_harmSinExp, ha'0, hb'0]
    have hcmul := pdh_dirDerivR_mul (contDiff_const (c := a₀)) hcos_cd 0 x
    have hc0 : dirDerivR b3 0 (fun _ : R3 => a₀) x = 0 := by unfold dirDerivR; simp
    rw [hcmul, hc0, pdh_dirDerivR_cos_x0]; simp only [↓reduceIte, faceHelmSin]; ring
  have hd2_ne : ∀ j : Fin 3, j ≠ 0 →
      dirDerivR b3 j (dirDerivR b3 j (faceHelmSin L a₀ a' b')) x =
        Real.sin (a₀ * (x 0 + L / 2)) *
          ((b' j ^ 2 - a' j ^ 2) * harmSinExp a' b' x +
            2 * a' j * b' j * harmCosExp a' b' x) := fun j hj => by
    have hfun : dirDerivR b3 j (faceHelmSin L a₀ a' b') =
        fun y => Real.sin (a₀ * (y 0 + L / 2)) *
          (b' j * harmSinExp a' b' y + a' j * harmCosExp a' b' y) :=
      funext fun y => by simpa [hj] using dirDerivR_faceHelmSin (L := L) (a₀ := a₀) ha'0 hb'0 j y
    rw [hfun]
    have hcomb_cd : ContDiff ℝ 1 (fun y => b' j * harmSinExp a' b' y + a' j * harmCosExp a' b' y) :=
      (contDiff_const.mul ((contDiff_harmSinExp a' b').of_le (by norm_num))).add
        (contDiff_const.mul ((contDiff_harmCosExp a' b').of_le (by norm_num)))
    have hmul := pdh_dirDerivR_mul ((contDiff_sin_x0_shift L a₀).of_le (by norm_num)) hcomb_cd j x
    rw [hmul, pdh_dirDerivR_sin_x0]; simp only [hj, ↓reduceIte, zero_mul, zero_add]
    congr 1
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y => b' j * harmSinExp a' b' y + a' j * harmCosExp a' b' y)
        (b' j • fderiv ℝ (harmSinExp a' b') x + a' j • fderiv ℝ (harmCosExp a' b') x) x :=
      (((contDiff_harmSinExp a' b').differentiable (by norm_num) x).hasFDerivAt.const_smul
        (b' j)).add
        (((contDiff_harmCosExp a' b').differentiable (by norm_num) x).hasFDerivAt.const_smul (a' j))
    rw [hfd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (harmSinExp a' b') x (b3 j) = dirDerivR b3 j (harmSinExp a' b') x := rfl
    have h2 : fderiv ℝ (harmCosExp a' b') x (b3 j) = dirDerivR b3 j (harmCosExp a' b') x := rfl
    rw [h1, h2, dirDerivR_harmSinExp, dirDerivR_harmCosExp]; ring
  have hsum_sq : (b' 1 ^ 2 - a' 1 ^ 2) + (b' 2 ^ 2 - a' 2 ^ 2) = ‖b'‖ ^ 2 - ‖a'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, ha'0, hb'0]; ring
  have hsum_ab : a' 1 * b' 1 + a' 2 * b' 2 = 0 := by
    have h := horth
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simp [ha'0, hb'0] at h; linarith
  unfold helmOpR laplacianR
  rw [Fin.sum_univ_three, hd2_0, hd2_ne 1 (by decide), hd2_ne 2 (by decide)]
  unfold faceHelmSin
  have hcomb : -(a₀ ^ 2) * (Real.sin (a₀ * (x 0 + L / 2)) * harmSinExp a' b' x) +
      Real.sin (a₀ * (x 0 + L / 2)) *
        ((b' 1 ^ 2 - a' 1 ^ 2) * harmSinExp a' b' x + 2 * a' 1 * b' 1 * harmCosExp a' b' x) +
      Real.sin (a₀ * (x 0 + L / 2)) *
        ((b' 2 ^ 2 - a' 2 ^ 2) * harmSinExp a' b' x + 2 * a' 2 * b' 2 * harmCosExp a' b' x) =
      (-(a₀ ^ 2) + ((b' 1 ^ 2 - a' 1 ^ 2) + (b' 2 ^ 2 - a' 2 ^ 2))) *
        (Real.sin (a₀ * (x 0 + L / 2)) * harmSinExp a' b' x) +
      2 * (a' 1 * b' 1 + a' 2 * b' 2) *
        (Real.sin (a₀ * (x 0 + L / 2)) * harmCosExp a' b' x) := by ring
  rw [hcomb, hsum_sq, hsum_ab]
  have hrel : -(a₀ ^ 2) + (‖b'‖ ^ 2 - ‖a'‖ ^ 2) = -(k ^ 2) := by linarith
  rw [hrel]; ring

lemma helmOpR_faceHelmProbe_eq_zero {L k a₀ : ℝ} {a' b' : R3}
    (ha'0 : a' 0 = 0) (hb'0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0)
    (hnorm : a₀ ^ 2 + ‖a'‖ ^ 2 - ‖b'‖ ^ 2 = k ^ 2) (s : Bool) (x : R3) :
    helmOpR k (faceHelmProbe L a₀ a' b' s) x = 0 := by
  cases s
  · exact helmOpR_faceHelmSin_eq_zero ha'0 hb'0 horth hnorm x
  · exact helmOpR_faceHelmCos_eq_zero ha'0 hb'0 horth hnorm x

lemma abs_faceHelmProbe_le {L a₀ B : ℝ} {a' b' : R3} (s : Bool) {x : R3}
    (hexp : Real.exp ⟪b', x⟫_ℝ ≤ B) :
    |faceHelmProbe L a₀ a' b' s x| ≤ B := by
  have hs_le : |Real.sin (a₀ * (x 0 + L / 2))| ≤ 1 := Real.abs_sin_le_one _
  cases s
  · unfold faceHelmProbe faceHelmSin harmSinExp
    simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp ⟪b', x⟫_ℝ * |Real.sin ⟪a', x⟫_ℝ| ≤ B :=
      ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)).trans hexp
    exact (mul_le_mul hs_le h1 (by positivity) zero_le_one).trans_eq (one_mul _)
  · unfold faceHelmProbe faceHelmCos harmCosExp
    simp only [↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp ⟪b', x⟫_ℝ * |Real.cos ⟪a', x⟫_ℝ| ≤ B :=
      ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)).trans hexp
    exact (mul_le_mul hs_le h1 (by positivity) zero_le_one).trans_eq (one_mul _)

lemma norm_embH1_faceHelmProbe_le {L a₀ B Λ : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    {a' b' : R3} (ha'0 : a' 0 = 0) (hb'0 : b' 0 = 0)
    (hexp : ∀ x ∈ closedBox3 L, Real.exp ⟪b', x⟫_ℝ ≤ B)
    (hgrad : a₀ ^ 2 + 2 * (‖a'‖ ^ 2 + ‖b'‖ ^ 2) ≤ Λ ^ 2) (s : Bool) :
    ‖embH1 L hL (faceHelmProbe L a₀ a' b' s)
        ((contDiff_faceHelmProbe L a₀ a' b' s).of_le (by norm_num))‖ ≤
      Real.sqrt (L ^ 3) * (1 + Λ) * B := by
  have hpt : ∀ x ∈ closedBox3 L, |faceHelmProbe L a₀ a' b' s x| ≤ B :=
    fun x hx => abs_faceHelmProbe_le s (hexp x hx)
  have hgrad_pt : ∀ x ∈ closedBox3 L,
      ∑ d : Fin 3, (gradVec (faceHelmProbe L a₀ a' b' s) x d) ^ 2 ≤ Λ ^ 2 * B ^ 2 := by
    intro x hx
    have hgd : ∀ d : Fin 3,
        gradVec (faceHelmProbe L a₀ a' b' s) x d = dirDerivR b3 d (faceHelmProbe L a₀ a' b' s) x :=
      fun d => by simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
    simp_rw [hgd]
    have hc2 : harmCosExp a' b' x ^ 2 ≤ B ^ 2 := by
      have h1 : |harmCosExp a' b' x| ≤ B := by
        unfold harmCosExp; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq
          (mul_one _)).trans (hexp x hx)
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at this
    have hs2 : harmSinExp a' b' x ^ 2 ≤ B ^ 2 := by
      have h1 : |harmSinExp a' b' x| ≤ B := by
        unfold harmSinExp; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans_eq
          (mul_one _)).trans (hexp x hx)
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at this
    have hsin2 : Real.sin (a₀ * (x 0 + L / 2)) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (a₀ * (x 0 + L / 2))) 2
      simpa [sq_abs] using this
    have hcos2 : Real.cos (a₀ * (x 0 + L / 2)) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one (a₀ * (x 0 + L / 2))) 2
      simpa [sq_abs] using this
    have hsum_a : a' 1 ^ 2 + a' 2 ^ 2 = ‖a'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, ha'0]
    have hsum_b : b' 1 ^ 2 + b' 2 ^ 2 = ‖b'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, hb'0]
    rw [Fin.sum_univ_three]
    cases s
    · have hpf : faceHelmProbe L a₀ a' b' false = faceHelmSin L a₀ a' b' := rfl
      rw [hpf, dirDerivR_faceHelmSin ha'0 hb'0 0, dirDerivR_faceHelmSin ha'0 hb'0 1,
        dirDerivR_faceHelmSin ha'0 hb'0 2]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq]
      have h0 : (a₀ * Real.cos (a₀ * (x 0 + L / 2)) * harmSinExp a' b' x) ^ 2 ≤ a₀ ^ 2 * B ^ 2 := by
        have hrew : (a₀ * Real.cos (a₀ * (x 0 + L / 2)) * harmSinExp a' b' x) ^ 2 =
            a₀ ^ 2 * (Real.cos (a₀ * (x 0 + L / 2)) ^ 2 * harmSinExp a' b' x ^ 2) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul hcos2 hs2 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)) (sq_nonneg _)
      have hne : ∀ d : Fin 3,
          (Real.sin (a₀ * (x 0 + L / 2)) *
            (b' d * harmSinExp a' b' x + a' d * harmCosExp a' b' x)) ^ 2 ≤
          2 * (b' d ^ 2 + a' d ^ 2) * B ^ 2 := fun d => by
        have h1 : (b' d * harmSinExp a' b' x + a' d * harmCosExp a' b' x) ^ 2 ≤
            2 * (b' d ^ 2 + a' d ^ 2) * B ^ 2 := by
          have h2 : (b' d * harmSinExp a' b' x + a' d * harmCosExp a' b' x) ^ 2 ≤
              2 * (b' d ^ 2 * harmSinExp a' b' x ^ 2 + a' d ^ 2 * harmCosExp a' b' x ^ 2) := by
            nlinarith [sq_nonneg (b' d * harmSinExp a' b' x - a' d * harmCosExp a' b' x)]
          have h3 : b' d ^ 2 * harmSinExp a' b' x ^ 2 + a' d ^ 2 * harmCosExp a' b' x ^ 2 ≤
              b' d ^ 2 * B ^ 2 + a' d ^ 2 * B ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hs2 (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hc2 (sq_nonneg _))
          linarith
        rw [mul_pow]
        exact (mul_le_mul hsin2 h1 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h1 := hne 1
      have h2 := hne 2
      have htot : a₀ ^ 2 * B ^ 2 + 2 * (b' 1 ^ 2 + a' 1 ^ 2) * B ^ 2 +
          2 * (b' 2 ^ 2 + a' 2 ^ 2) * B ^ 2 =
          (a₀ ^ 2 + 2 * ((a' 1 ^ 2 + a' 2 ^ 2) + (b' 1 ^ 2 + b' 2 ^ 2))) * B ^ 2 := by ring
      have hcomb : (a₀ * Real.cos (a₀ * (x 0 + L / 2)) * harmSinExp a' b' x) ^ 2 +
          (Real.sin (a₀ * (x 0 + L / 2)) *
            (b' 1 * harmSinExp a' b' x + a' 1 * harmCosExp a' b' x)) ^ 2 +
          (Real.sin (a₀ * (x 0 + L / 2)) *
            (b' 2 * harmSinExp a' b' x + a' 2 * harmCosExp a' b' x)) ^ 2 ≤
          (a₀ ^ 2 + 2 * (‖a'‖ ^ 2 + ‖b'‖ ^ 2)) * B ^ 2 := by
        rw [← hsum_a, ← hsum_b, ← htot]; linarith
      exact hcomb.trans (mul_le_mul_of_nonneg_right hgrad (sq_nonneg B))
    · have hpt' : faceHelmProbe L a₀ a' b' true = faceHelmCos L a₀ a' b' := rfl
      rw [hpt', dirDerivR_faceHelmCos ha'0 hb'0 0, dirDerivR_faceHelmCos ha'0 hb'0 1,
        dirDerivR_faceHelmCos ha'0 hb'0 2]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq]
      have h0 : (a₀ * Real.cos (a₀ * (x 0 + L / 2)) * harmCosExp a' b' x) ^ 2 ≤ a₀ ^ 2 * B ^ 2 := by
        have hrew : (a₀ * Real.cos (a₀ * (x 0 + L / 2)) * harmCosExp a' b' x) ^ 2 =
            a₀ ^ 2 * (Real.cos (a₀ * (x 0 + L / 2)) ^ 2 * harmCosExp a' b' x ^ 2) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul hcos2 hc2 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)) (sq_nonneg _)
      have hne : ∀ d : Fin 3,
          (Real.sin (a₀ * (x 0 + L / 2)) *
            (b' d * harmCosExp a' b' x - a' d * harmSinExp a' b' x)) ^ 2 ≤
          2 * (b' d ^ 2 + a' d ^ 2) * B ^ 2 := fun d => by
        have h1 : (b' d * harmCosExp a' b' x - a' d * harmSinExp a' b' x) ^ 2 ≤
            2 * (b' d ^ 2 + a' d ^ 2) * B ^ 2 := by
          have h2 : (b' d * harmCosExp a' b' x - a' d * harmSinExp a' b' x) ^ 2 ≤
              2 * (b' d ^ 2 * harmCosExp a' b' x ^ 2 + a' d ^ 2 * harmSinExp a' b' x ^ 2) := by
            nlinarith [sq_nonneg (b' d * harmCosExp a' b' x + a' d * harmSinExp a' b' x)]
          have h3 : b' d ^ 2 * harmCosExp a' b' x ^ 2 + a' d ^ 2 * harmSinExp a' b' x ^ 2 ≤
              b' d ^ 2 * B ^ 2 + a' d ^ 2 * B ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hc2 (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hs2 (sq_nonneg _))
          linarith
        rw [mul_pow]
        exact (mul_le_mul hsin2 h1 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h1 := hne 1
      have h2 := hne 2
      have htot : a₀ ^ 2 * B ^ 2 + 2 * (b' 1 ^ 2 + a' 1 ^ 2) * B ^ 2 +
          2 * (b' 2 ^ 2 + a' 2 ^ 2) * B ^ 2 =
          (a₀ ^ 2 + 2 * ((a' 1 ^ 2 + a' 2 ^ 2) + (b' 1 ^ 2 + b' 2 ^ 2))) * B ^ 2 := by ring
      have hcomb : (a₀ * Real.cos (a₀ * (x 0 + L / 2)) * harmCosExp a' b' x) ^ 2 +
          (Real.sin (a₀ * (x 0 + L / 2)) *
            (b' 1 * harmCosExp a' b' x - a' 1 * harmSinExp a' b' x)) ^ 2 +
          (Real.sin (a₀ * (x 0 + L / 2)) *
            (b' 2 * harmCosExp a' b' x - a' 2 * harmSinExp a' b' x)) ^ 2 ≤
          (a₀ ^ 2 + 2 * (‖a'‖ ^ 2 + ‖b'‖ ^ 2)) * B ^ 2 := by
        rw [← hsum_a, ← hsum_b, ← htot]; linarith
      exact hcomb.trans (mul_le_mul_of_nonneg_right hgrad (sq_nonneg B))
  have hsq : ‖embH1 L hL (faceHelmProbe L a₀ a' b' s)
      ((contDiff_faceHelmProbe L a₀ a' b' s).of_le (by norm_num))‖ ^ 2 ≤
      (Real.sqrt (L ^ 3) * (1 + Λ) * B) ^ 2 := by
    rw [h1_norm_sq_eq L _, h1ValNormSq_embH1 hL _, h1GradNormSq_embH1 hL _]
    have hval_le : ∫ x in boxSetND b3 L, (faceHelmProbe L a₀ a' b' s x) ^ 2 ≤
        L ^ 3 * B ^ 2 := by
      have hle := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (faceHelmProbe L a₀ a' b' s x) ^ 2)
          ((contDiff_faceHelmProbe L a₀ a' b' s).continuous.pow 2))
        (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
        (measurableSet_boxSetND b3 L)
        (fun x hx => by
          have h := pow_le_pow_left₀ (abs_nonneg _) (hpt x (boxSetND_subset_closedBox3 L hx)) 2
          rwa [sq_abs] at h)
      have hvol : ∫ _x in boxSetND b3 L, B ^ 2 = L ^ 3 * B ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
          ENNReal.toReal_ofReal (by positivity)]
      linarith
    have hgrad_le : ∫ x in boxSetND b3 L,
        ∑ d : Fin 3, (gradVec (faceHelmProbe L a₀ a' b' s) x d) ^ 2 ≤
        L ^ 3 * (Λ ^ 2 * B ^ 2) := by
      have hcg : Continuous (fun x : R3 =>
          ∑ d : Fin 3, (gradVec (faceHelmProbe L a₀ a' b' s) x d) ^ 2) :=
        sl_cont_finset_sum Finset.univ fun d _ =>
          (continuous_gradVec_coord_h1
            ((contDiff_faceHelmProbe L a₀ a' b' s).of_le (by norm_num)) d).pow 2
      have hle := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hcg)
        (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
        (measurableSet_boxSetND b3 L)
        (fun x hx => hgrad_pt x (boxSetND_subset_closedBox3 L hx))
      have hvol : ∫ _x in boxSetND b3 L, Λ ^ 2 * B ^ 2 = L ^ 3 * (Λ ^ 2 * B ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
          ENNReal.toReal_ofReal (by positivity)]
      linarith
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h1L : 1 + Λ ^ 2 ≤ (1 + Λ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1L (mul_nonneg (pow_pos hL 3).le (sq_nonneg B))
    linarith
  calc ‖embH1 L hL (faceHelmProbe L a₀ a' b' s)
        ((contDiff_faceHelmProbe L a₀ a' b' s).of_le (by norm_num))‖
      = Real.sqrt (‖embH1 L hL (faceHelmProbe L a₀ a' b' s)
          ((contDiff_faceHelmProbe L a₀ a' b' s).of_le (by norm_num))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.sqrt (L ^ 3) * (1 + Λ) * B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (L ^ 3) * (1 + Λ) * B := Real.sqrt_sq (by positivity)

/-- **Unified `Γ × Γ` Weighted `(1 - cos(2 α (x 0 + L / 2)))` Fourier Bound:**
From any `(m + 1)`-tuple of face-vanishing Helmholtz probes with principal vertical frequency `α`
on indices `0, 1` and filler vertical frequency `α_f` on indices `2, …, m`, the noisy `Γ × Γ`
nonlinear Helmholtz DtN bound directly controls
`‖∫_{Q_L} (a_m - b_m) sin(α_f (x_0 + L/2))^{m-1} (1 - cos(2 α (x_0 + L/2))) e^{i ⟪η', x⟫}‖`! -/
theorem pdHelm_weighted_one_sub_cos_of_decomp
    {L M_a k B Λ ε δ α α_f : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hB1 : 1 ≤ B) (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (η' : R3) (av bv : Fin (m + 1) → R3)
    (hav0 : ∀ j : Fin (m + 1), av j 0 = 0)
    (hbv0 : ∀ j : Fin (m + 1), bv j 0 = 0)
    (hsum_a : ∑ j : Fin (m + 1), av j = η')
    (hsum_b : ∑ j : Fin (m + 1), bv j = 0)
    (horth : ∀ j : Fin (m + 1), ⟪av j, bv j⟫_ℝ = 0)
    (hhelm_norm : ∀ j : Fin (m + 1),
      (if j.1 < 2 then α else α_f) ^ 2 + ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2)
    (hexp_b : ∀ j : Fin (m + 1), ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B)
    (hgrad0 : α ^ 2 + 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ Λ ^ 2)
    (hsmall_eps : ε * (m : ℝ) * B ≤ helmPolyRadius L M_a N k) :
    let W : R3 → ℝ := fun x => (a m x - b m x) * Real.sin (α_f * (x 0 + L / 2)) ^ (m - 1)
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + Λ) * B
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ ≤
      (2 : ℝ) ^ (m + 2) *
        (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) := by
  intro W H
  have hB0 : 0 ≤ B := by linarith
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  let a₀v : Fin (m + 1) → ℝ := fun j => if j.1 < 2 then α else α_f
  have ha₀_0 : a₀v 0 = α := by simp [a₀v]
  let j0 : Fin (m + 1) := 0
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have hv := congrArg Fin.val h; dsimp [j0, j1] at hv; omega
  have hsin_prod : ∀ x : R3,
      ∏ j : Fin (m + 1), Real.sin (a₀v j * (x 0 + L / 2)) =
        Real.sin (α * (x 0 + L / 2)) ^ 2 * Real.sin (α_f * (x 0 + L / 2)) ^ (m - 1) := fun x => by
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun j : Fin (m + 1) => Real.sin (a₀v j * (x 0 + L / 2))) (Finset.mem_univ j0)
    have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
      Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
    have hsplit2 := Finset.mul_prod_erase (Finset.univ.erase j0)
      (fun j : Fin (m + 1) => Real.sin (a₀v j * (x 0 + L / 2))) hj1_mem
    have hrest : ∏ j ∈ (Finset.univ.erase j0).erase j1, Real.sin (a₀v j * (x 0 + L / 2)) =
        Real.sin (α_f * (x 0 + L / 2)) ^ (m - 1) := by
      have hcongr : ∏ j ∈ (Finset.univ.erase j0).erase j1, Real.sin (a₀v j * (x 0 + L / 2)) =
          ∏ _j ∈ (Finset.univ.erase j0).erase j1, Real.sin (α_f * (x 0 + L / 2)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hge2 : ¬(j.1 < 2) := by
          intro hlt
          have hv : j.1 = 0 ∨ j.1 = 1 := by omega
          rcases hv with hv0 | hv1
          · exact h0 (Fin.ext hv0)
          · exact h1 (Fin.ext hv1)
        dsimp only [a₀v]; simp only [hge2, ↓reduceIte]
      rw [hcongr, Finset.prod_const]
      have hc : ((Finset.univ.erase j0).erase j1).card = m - 1 := by
        rw [Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ j0),
          Finset.card_univ, Fintype.card_fin]; omega
      rw [hc]
    have ha0 : a₀v j0 = α := by simp [a₀v, j0]
    have ha1 : a₀v j1 = α := by simp [a₀v, j1]
    rw [← hsplit, ← hsplit2, ha0, ha1, hrest]; ring
  have hprobe_split : ∀ (j : Fin (m + 1)) (s : Bool) (x : R3),
      faceHelmProbe L (a₀v j) (av j) (bv j) s x =
        Real.sin (a₀v j * (x 0 + L / 2)) * helmExpProbe (av j) (bv j) s x := fun j s x => by
    cases s <;> rfl
  have hsin_sq : ∀ x : R3,
      1 - Real.cos (2 * α * (x 0 + L / 2)) = 2 * Real.sin (α * (x 0 + L / 2)) ^ 2 := fun x => by
    have hrew : 2 * α * (x 0 + L / 2) = 2 * (α * (x 0 + L / 2)) := by ring
    rw [hrew, Real.cos_two_mul']
    have hcs := Real.sin_sq_add_cos_sq (α * (x 0 + L / 2))
    linarith
  have hexpand : ∀ x : R3,
      ((W x : ℝ) : ℂ) * ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ)) =
        (2 : ℂ) * ∑ σ : Fin (m + 1) → Bool,
          (∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
          (((a m x - b m x) *
              faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0) x *
              ∏ i : Fin m,
                faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x : ℝ) : ℂ) := by
    intro x
    have hcexp := cexp_I_sum_eq_harmExp_bool_sum av bv hsum_b x
    rw [hsum_a] at hcexp
    rw [hcexp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod_f : faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0) x *
        ∏ i : Fin m, faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x =
        ∏ j : Fin (m + 1), faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x :=
      (Fin.prod_univ_succ fun j : Fin (m + 1) =>
        faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x).symm
    rw [mul_assoc (a m x - b m x), hprod_f]
    have hprod_sep : ∏ j : Fin (m + 1), faceHelmProbe L (a₀v j) (av j) (bv j) (σ j) x =
        (∏ j : Fin (m + 1), Real.sin (a₀v j * (x 0 + L / 2))) *
          ∏ j : Fin (m + 1), helmExpProbe (av j) (bv j) (σ j) x := by
      simp_rw [hprobe_split]; exact Finset.prod_mul_distrib
    rw [hprod_sep, hsin_prod x, hsin_sq x]
    dsimp only [W]; push_cast; ring
  have hterm_bd : ∀ σ : Fin (m + 1) → Bool,
      |∫ x in boxSetND b3 L, (a m x - b m x) *
          faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0) x *
          ∏ i : Fin m,
            faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x| ≤
        ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε := by
    intro σ
    have hH1_0 : ‖embH1 L hL (faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0))
        ((contDiff_faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0)).of_le (by norm_num))‖ ≤ H := by
      rw [ha₀_0]
      exact norm_embH1_faceHelmProbe_le hL hB0 hΛ (hav0 0) (hbv0 0) (hexp_b 0) hgrad0 (σ 0)
    have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
    refine helm_poly_higher_order_linearization_bound hL hk hMa hB0 hε (mul_nonneg hδ hH_nn)
      hm2 hmN ha_c hb_c ha_b hb_b hagree
      (contDiff_faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0))
      (fun x _ => helmOpR_faceHelmProbe_eq_zero (hav0 0) (hbv0 0) (horth 0) (hhelm_norm 0) (σ 0) x)
      (fun x hx => abs_faceHelmProbe_le (σ 0) (hexp_b 0 x hx))
      (fun i => contDiff_faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ))
      (fun i x _ => helmOpR_faceHelmProbe_eq_zero (hav0 i.succ) (hbv0 i.succ) (horth i.succ)
        (hhelm_norm i.succ) (σ i.succ) x)
      (fun i x hx => abs_faceHelmProbe_le (σ i.succ) (hexp_b i.succ x hx))
      hsmall_eps (fun S => ?_)
    have hgS_face : VanishesFace0 L
        (fun x => ε * ∑ i ∈ S,
          faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x) := fun x hx => by
      have h0 : ∑ i ∈ S,
          faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x = 0 :=
        Finset.sum_eq_zero fun i _ =>
          faceHelmProbe_vanishesFace0 L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x hx
      dsimp only; rw [h0, mul_zero]
    have hh_face : VanishesFace0 L (faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0)) :=
      faceHelmProbe_vanishesFace0 L (a₀v 0) (av 0) (bv 0) (σ 0)
    exact (hDtN _ _ _ (contDiff_faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0))
      hgS_face hh_face _).trans (mul_le_mul_of_nonneg_left hH1_0 hδ)
  have hint_σ : ∀ σ : Fin (m + 1) → Bool,
      IntegrableOn (fun x : R3 =>
        (∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
          (((a m x - b m x) *
            faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0) x *
            ∏ i : Fin m,
              faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x : ℝ) : ℂ))
        (boxSetND b3 L) volume := fun σ => by
    refine integrableOn_boxSetND_of_continuousC b3 L ?_
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    refine (((ha_c m hm_mem).sub (hb_c m hm_mem)).mul
      (contDiff_faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0)).continuous).mul ?_
    exact sl_cont_finset_prod _ fun i _ =>
      (contDiff_faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ)).continuous
  have hsum_eq : (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))) =
      (2 : ℂ) * ∑ σ : Fin (m + 1) → Bool,
        (∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
        ((∫ x in boxSetND b3 L, (a m x - b m x) *
            faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0) x *
            ∏ i : Fin m,
              faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [integral_const_mul, sl_integral_finset_sum _ fun σ _ => hint_σ σ]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul]; congr 1; exact integral_ofReal
  rw [hsum_eq, norm_mul, Complex.norm_ofNat]
  have hnorm_sum := norm_sum_le (Finset.univ : Finset (Fin (m + 1) → Bool))
    (fun σ => (∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
      ((∫ x in boxSetND b3 L, (a m x - b m x) *
          faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0) x *
          ∏ i : Fin m,
            faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x : ℝ) : ℂ))
  have hterm_norm : ∀ σ : Fin (m + 1) → Bool,
      ‖(∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
        ((∫ x in boxSetND b3 L, (a m x - b m x) *
            faceHelmProbe L (a₀v 0) (av 0) (bv 0) (σ 0) x *
            ∏ i : Fin m,
              faceHelmProbe L (a₀v i.succ) (av i.succ) (bv i.succ) (σ i.succ) x : ℝ) : ℂ)‖ ≤
      ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε := fun σ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod_norm : ‖∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      cases σ j <;> simp
    rw [hprod_norm, one_mul]; exact hterm_bd σ
  have hcard : (Finset.univ : Finset (Fin (m + 1) → Bool)).card = 2 ^ (m + 1) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 2) := by
    rw [pow_succ', pow_succ']; ring
  calc (2 : ℝ) * ‖∑ σ : Fin (m + 1) → Bool, _‖
      ≤ (2 : ℝ) * ∑ σ : Fin (m + 1) → Bool, ‖_‖ :=
        mul_le_mul_of_nonneg_left hnorm_sum (by norm_num)
    _ ≤ (2 : ℝ) * ∑ _σ : Fin (m + 1) → Bool,
          (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
            ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
              (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hterm_norm σ) (by norm_num)
    _ = (2 : ℝ) * ((2 : ℝ) ^ (m + 1) *
          (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
            ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
              (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε)) := by
        rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]; push_cast; rfl
    _ = (2 : ℝ) ^ (m + 2) *
          (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
            ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
              (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) := by
        rw [← mul_assoc, h2pow]

/-! ### Section 2: Tangential Circle-Sum, Alternating Filler Probes, Regime A & Regime B -/

/-- Explicit tangential unit vector in the `(x_1, x_2)` plane orthogonal to any tangential `ζ'`. -/
private def tanOrthoUnit (ζ' : R3) : R3 :=
  if ζ' = 0 then b3 1 else (‖ζ'‖⁻¹) • WithLp.toLp 2 ![0, -ζ' 2, ζ' 1]

private lemma tanOrthoUnit_coord0 (ζ' : R3) : tanOrthoUnit ζ' 0 = 0 := by
  unfold tanOrthoUnit; split_ifs
  · simp [b3, EuclideanSpace.basisFun_apply]
  · change ‖ζ'‖⁻¹ * (0 : ℝ) = 0; ring

private lemma tanOrthoUnit_inner {ζ' : R3} (hζ0 : ζ' 0 = 0) : ⟪ζ', tanOrthoUnit ζ'⟫_ℝ = 0 := by
  unfold tanOrthoUnit; split_ifs with h0
  · subst h0; simp
  · rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    change ‖ζ'‖⁻¹ * (0 * ζ' 0 + (-ζ' 2) * ζ' 1 + ζ' 1 * ζ' 2) = 0
    rw [hζ0]; ring

private lemma tanOrthoUnit_norm {ζ' : R3} (hζ0 : ζ' 0 = 0) : ‖tanOrthoUnit ζ'‖ = 1 := by
  unfold tanOrthoUnit; split_ifs with h0
  · exact b3.orthonormal.1 1
  · have hpos : 0 < ‖ζ'‖ := norm_pos_iff.mpr h0
    have hrot_sq : ‖(WithLp.toLp 2 ![0, -ζ' 2, ζ' 1] : R3)‖ ^ 2 = ‖ζ'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      change ‖(0 : ℝ)‖ ^ 2 + ‖-ζ' 2‖ ^ 2 + ‖ζ' 1‖ ^ 2 =
        ‖ζ' 0‖ ^ 2 + ‖ζ' 1‖ ^ 2 + ‖ζ' 2‖ ^ 2
      simp [Real.norm_eq_abs, sq_abs, hζ0]; ring
    have hrot : ‖(WithLp.toLp 2 ![0, -ζ' 2, ζ' 1] : R3)‖ = ‖ζ'‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, -ζ' 2, ζ' 1] : R3), norm_nonneg ζ']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hrot,
      inv_mul_cancel₀ hpos.ne']

/-- **2D Tangential Circle-Sum Decomposition:** every tangential vector `ζ'` (`ζ' 0 = 0`) with
`‖ζ'‖ ≤ 2 r` (`r ≥ 0`) splits as `u + v = ζ'` with `u 0 = v 0 = 0` and `‖u‖ = ‖v‖ = r`. -/
lemma exists_tan_pair_sum_eq {r : ℝ} (hr : 0 ≤ r) {ζ' : R3} (hζ0 : ζ' 0 = 0)
    (hnorm : ‖ζ'‖ ≤ 2 * r) :
    ∃ u v : R3, u 0 = 0 ∧ v 0 = 0 ∧ u + v = ζ' ∧ ‖u‖ = r ∧ ‖v‖ = r := by
  set h : ℝ := Real.sqrt (r ^ 2 - ‖ζ'‖ ^ 2 / 4)
  have hdisc : 0 ≤ r ^ 2 - ‖ζ'‖ ^ 2 / 4 := by nlinarith [norm_nonneg ζ']
  have hh_sq : h ^ 2 = r ^ 2 - ‖ζ'‖ ^ 2 / 4 := Real.sq_sqrt hdisc
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  set e : R3 := tanOrthoUnit ζ'
  have he0 : e 0 = 0 := tanOrthoUnit_coord0 ζ'
  have he_orth : ⟪ζ', e⟫_ℝ = 0 := tanOrthoUnit_inner hζ0
  have he_norm : ‖e‖ = 1 := tanOrthoUnit_norm hζ0
  refine ⟨(1 / 2 : ℝ) • ζ' + h • e, (1 / 2 : ℝ) • ζ' - h • e, ?_, ?_, ?_, ?_, ?_⟩
  · change (1 / 2 : ℝ) * ζ' 0 + h * e 0 = 0; rw [hζ0, he0]; ring
  · change (1 / 2 : ℝ) * ζ' 0 - h * e 0 = 0; rw [hζ0, he0]; ring
  · calc (1 / 2 : ℝ) • ζ' + h • e + ((1 / 2 : ℝ) • ζ' - h • e)
          = (1 / 2 : ℝ) • ζ' + (1 / 2 : ℝ) • ζ' := by abel
      _ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • ζ' := (add_smul _ _ _).symm
      _ = ζ' := by norm_num
  · have hsq : ‖(1 / 2 : ℝ) • ζ' + h • e‖ ^ 2 = r ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, he_orth, he_norm]
      simp only [conj_trivial, mul_zero, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hh_nn]
      nlinarith [hh_sq]
    nlinarith [norm_nonneg ((1 / 2 : ℝ) • ζ' + h • e)]
  · have hsq : ‖(1 / 2 : ℝ) • ζ' - h • e‖ ^ 2 = r ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, he_orth, he_norm]
      simp only [conj_trivial, mul_zero, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hh_nn]
      nlinarith [hh_sq]
    nlinarith [norm_nonneg ((1 / 2 : ℝ) • ζ' - h • e)]

/-- Alternating sign sum bound: `|∑_{i < n} (-1)^i| ≤ 1`. -/
private lemma abs_sum_alt_sign_le_one (n : ℕ) :
    |∑ i ∈ Finset.range n, (if Even i then (1 : ℝ) else -1)| ≤ 1 := by
  have hval : ∑ i ∈ Finset.range n, (if Even i then (1 : ℝ) else -1) =
      if Even n then 0 else 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hnot : ¬Even (k + 1) := by
          rcases hk with ⟨r, rfl⟩; intro ⟨s, hs⟩; omega
        simp [hk, hnot]
      · have hev : Even (k + 1) := by
          rw [Nat.not_even_iff_odd] at hk; rcases hk with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
        simp [hk, hev]
  rw [hval]; split_ifs <;> norm_num

/-- Alternating tangential filler wavevectors (`j ≥ 2`): `((-1)^j √(k² - (π/(2L))²)) • b3 1`. -/
private def pdHelmFillA (L k : ℝ) (j : ℕ) : R3 :=
  (if Even j then Real.sqrt (k ^ 2 - (Real.pi / (2 * L)) ^ 2)
    else -Real.sqrt (k ^ 2 - (Real.pi / (2 * L)) ^ 2)) • b3 1

private lemma pdHelmFillA_coord0 (L k : ℝ) (j : ℕ) : pdHelmFillA L k j 0 = 0 := by
  unfold pdHelmFillA
  change (if Even j then _ else _) * (b3 1) 0 = 0
  simp [b3, EuclideanSpace.basisFun_apply]

private lemma pdHelmFillA_norm_sq {L k : ℝ} (hL : 0 < L) (hk_ge : Real.pi / L ≤ k) (j : ℕ) :
    (Real.pi / (2 * L)) ^ 2 + ‖pdHelmFillA L k j‖ ^ 2 = k ^ 2 := by
  have hdisc : 0 ≤ k ^ 2 - (Real.pi / (2 * L)) ^ 2 := by
    have h1 : Real.pi / (2 * L) ≤ k := by
      have : Real.pi / (2 * L) ≤ Real.pi / L := by
        rw [div_le_div_iff₀ (by positivity) hL]; nlinarith [Real.pi_pos]
      linarith
    nlinarith [div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * L)]
  unfold pdHelmFillA
  rw [norm_smul, b3.orthonormal.1 1, mul_one, Real.norm_eq_abs]
  have hsq : |if Even j then Real.sqrt (k ^ 2 - (Real.pi / (2 * L)) ^ 2)
      else -Real.sqrt (k ^ 2 - (Real.pi / (2 * L)) ^ 2)| ^ 2 =
      k ^ 2 - (Real.pi / (2 * L)) ^ 2 := by
    split_ifs <;> simp [sq_abs, Real.sq_sqrt hdisc]
  rw [hsq]; ring

private lemma norm_sum_pdHelmFillA_le {L k : ℝ} (hL : 0 < L) (hk_ge : Real.pi / L ≤ k)
    {m : ℕ} (hm2 : 2 ≤ m) :
    let j0 : Fin (m + 1) := 0
    let j1 : Fin (m + 1) := ⟨1, by omega⟩
    (∑ j ∈ (Finset.univ.erase j0).erase j1, pdHelmFillA L k j.1) 0 = 0 ∧
    ‖∑ j ∈ (Finset.univ.erase j0).erase j1, pdHelmFillA L k j.1‖ ≤ k := by
  intro j0 j1
  have hk_pos : 0 < k := lt_of_lt_of_le (div_pos Real.pi_pos hL) hk_ge
  set r : ℝ := Real.sqrt (k ^ 2 - (Real.pi / (2 * L)) ^ 2)
  have hr_le : r ≤ k := by
    dsimp only [r]
    have h1 : k ^ 2 - (Real.pi / (2 * L)) ^ 2 ≤ k ^ 2 := by nlinarith
    calc Real.sqrt (k ^ 2 - (Real.pi / (2 * L)) ^ 2) ≤ Real.sqrt (k ^ 2) := Real.sqrt_le_sqrt h1
      _ = k := Real.sqrt_sq hk_pos.le
  have hcoord : (∑ j ∈ (Finset.univ.erase j0).erase j1, pdHelmFillA L k j.1) 0 = 0 := by
    have hsum : ∀ (S : Finset (Fin (m + 1))) (f : Fin (m + 1) → R3),
        (∑ j ∈ S, f j) 0 = ∑ j ∈ S, f j 0 := fun S f => by
      exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) f S
    rw [hsum]; exact Finset.sum_eq_zero fun j _ => pdHelmFillA_coord0 L k j.1
  refine ⟨hcoord, ?_⟩
  have hsum_eq : ∑ j ∈ (Finset.univ.erase j0).erase j1, pdHelmFillA L k j.1 =
      (∑ i ∈ Finset.range (m - 1), (if Even i then (1 : ℝ) else -1)) • (r • b3 1) := by
    have hrew : ∀ j : Fin (m + 1), pdHelmFillA L k j.1 =
        (if Even j.1 then (1 : ℝ) else -1) • (r • b3 1) := fun j => by
      unfold pdHelmFillA; split_ifs <;> simp [r, neg_smul]
    simp_rw [hrew, ← Finset.sum_smul]
    congr 1
    refine Finset.sum_bij (fun (j : Fin (m + 1)) _ => j.1 - 2) ?_ ?_ ?_ ?_
    · intro j hj
      have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj2 : 2 ≤ j.1 := by
        by_contra hlt
        have hv : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hv with hv0 | hv1
        · exact h0 (Fin.ext hv0)
        · exact h1 (Fin.ext hv1)
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      have ha1 : a ≠ j1 := (Finset.mem_erase.mp ha).1
      have ha0 : a ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have hb1 : b ≠ j1 := (Finset.mem_erase.mp hb).1
      have hb0 : b ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      have ha2 : 2 ≤ a.1 := by
        by_contra hlt; have hv : a.1 = 0 ∨ a.1 = 1 := by omega
        rcases hv with hv0 | hv1
        · exact ha0 (Fin.ext hv0)
        · exact ha1 (Fin.ext hv1)
      have hb2 : 2 ≤ b.1 := by
        by_contra hlt; have hv : b.1 = 0 ∨ b.1 = 1 := by omega
        rcases hv with hv0 | hv1
        · exact hb0 (Fin.ext hv0)
        · exact hb1 (Fin.ext hv1)
      exact Fin.ext (by omega)
    · intro i hi
      have hi' : i < m - 1 := Finset.mem_range.mp hi
      have hi_lt : i + 2 < m + 1 := by omega
      refine ⟨⟨i + 2, hi_lt⟩, ?_, by dsimp; omega⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro h; have hv := congrArg Fin.val h; dsimp [j1] at hv; omega
      · intro h; have hv := congrArg Fin.val h; dsimp [j0] at hv; omega
    · intro j hj
      have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj2 : 2 ≤ j.1 := by
        by_contra hlt; have hv : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hv with hv0 | hv1
        · exact h0 (Fin.ext hv0)
        · exact h1 (Fin.ext hv1)
      have hev : Even j.1 ↔ Even (j.1 - 2) := by
        have hsum : j.1 - 2 + 2 = j.1 := by omega
        constructor
        · rintro ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
        · rintro ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
      simp [hev]
  rw [hsum_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    b3.orthonormal.1 1, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc |∑ i ∈ Finset.range (m - 1), (if Even i then (1 : ℝ) else -1)| * r
      ≤ 1 * k := mul_le_mul (abs_sum_alt_sign_le_one (m - 1)) hr_le (Real.sqrt_nonneg _) zero_le_one
    _ = k := one_mul k

/-- Explicit `k`-independent low-frequency Hölder constant for partial-data `Γ × Γ`
nonlinear Helmholtz stability. -/
def pdHelmLowFreqConst (L M_a : ℝ) (N m : ℕ) : ℝ :=
  max
    ((2 : ℝ) ^ (2 * m + 2) / (m.factorial : ℝ) *
      (3 * Real.sqrt (L ^ 3) +
        L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)))
    (16 * M_a * L ^ 3 * (m : ℝ) * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1))

lemma pdHelmLowFreqConst_nonneg {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N m : ℕ) :
    0 ≤ pdHelmLowFreqConst L M_a N m := by
  unfold pdHelmLowFreqConst
  have := helmGreenPolyCoeff_nonneg L
  exact le_trans (by positivity) (le_max_right _ _)

/-- **REGIME A (Zero-Growth Real Face-Vanishing Probes for `|α| ≤ k / 2` and `‖η'‖ ≤ k / 2`):**
For EVERY spectral-gap `k ≥ π / L`, EVERY `|α| ≤ k / 2`, EVERY tangential `η'` (`η' 0 = 0`) with
`‖η'‖ ≤ k / 2`, and EVERY `δ > 0`, the weighted `(1 - cos(2 α (x 0 + L / 2)))` Fourier mode enjoys
an UNCONDITIONAL polynomial-in-`k` Hölder bound `O((1 + k)² δ^{1 / (m + 1)})`! -/
theorem pdHelm_one_sub_cos_holder_low_freq
    {L M_a k δ α : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {η' : R3} (hη'0 : η' 0 = 0) (hα : |α| ≤ k / 2) (hη' : ‖η'‖ ≤ k / 2) :
    let W : R3 → ℝ := fun x =>
      (a m x - b m x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) ^ (m - 1)
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ ≤
      pdHelmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1)) := by
  intro W
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set ε₀ : ℝ := δ ^ (1 / ((m : ℝ) + 1))
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos hδ_pos _
  set R_k : ℝ := helmPolyRadius L M_a N k
  have hRk_pos : 0 < R_k := helmPolyRadius_pos hMa hk.1.le N
  by_cases hsm : ε₀ * (m : ℝ) ≤ R_k
  · let j0 : Fin (m + 1) := 0
    let j1 : Fin (m + 1) := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by intro h; have hv := congrArg Fin.val h; dsimp [j0, j1] at hv; omega
    set S_fill : R3 := ∑ j ∈ (Finset.univ.erase j0).erase j1, pdHelmFillA L k j.1
    obtain ⟨hS0, hS_norm⟩ := norm_sum_pdHelmFillA_le hL hk_ge hm2
    set ζ' : R3 := η' - S_fill
    have hζ0 : ζ' 0 = 0 := by
      change η' 0 - S_fill 0 = 0; rw [hη'0, hS0, sub_zero]
    have hζ_norm : ‖ζ'‖ ≤ (3 / 2 : ℝ) * k := by
      have h1 : ‖ζ'‖ ≤ ‖η'‖ + ‖S_fill‖ := norm_sub_le η' S_fill
      linarith
    set r_tan : ℝ := Real.sqrt (k ^ 2 - α ^ 2)
    have hα_sq : α ^ 2 ≤ k ^ 2 / 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg α) hα 2
      rw [sq_abs] at h1; linarith
    have hrtan_sq : r_tan ^ 2 = k ^ 2 - α ^ 2 := Real.sq_sqrt (by nlinarith)
    have hζ_le_2r : ‖ζ'‖ ≤ 2 * r_tan := by
      have hsq : ‖ζ'‖ ^ 2 ≤ (2 * r_tan) ^ 2 := by
        have h1 : ‖ζ'‖ ^ 2 ≤ ((3 / 2 : ℝ) * k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hζ_norm 2
        nlinarith [hrtan_sq, hα_sq]
      nlinarith [norm_nonneg ζ', Real.sqrt_nonneg (k ^ 2 - α ^ 2)]
    obtain ⟨u, v, hu0, hv0, huv_sum, hu_norm, hv_norm⟩ :=
      exists_tan_pair_sum_eq (Real.sqrt_nonneg _) hζ0 hζ_le_2r
    let av : Fin (m + 1) → R3 := fun j =>
      if j = j0 then u else if j = j1 then v else pdHelmFillA L k j.1
    let bv : Fin (m + 1) → R3 := fun _ => 0
    have hav0 : ∀ j : Fin (m + 1), av j 0 = 0 := fun j => by
      dsimp only [av]; split_ifs
      · exact hu0
      · exact hv0
      · exact pdHelmFillA_coord0 L k j.1
    have hsum_a : ∑ j : Fin (m + 1), av j = η' := by
      have hsplit := Finset.add_sum_erase Finset.univ av (Finset.mem_univ j0)
      have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
        Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j0) av hj1_mem
      have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, av j = S_fill := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [av, h0, h1]
      have ha0 : av j0 = u := by simp [av]
      have ha1 : av j1 = v := by simp [av, hj01.symm]
      rw [← hsplit, ← hsplit2, ha0, ha1, hrest, ← add_assoc, huv_sum]
      dsimp only [ζ']; abel
    have hhelm_norm : ∀ j : Fin (m + 1),
        (if j.1 < 2 then α else Real.pi / (2 * L)) ^ 2 + ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2 := by
      intro j
      simp only [bv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      by_cases h0 : j = j0
      · subst h0
        have hlt : j0.1 < 2 := by dsimp [j0]; omega
        simp only [av, ↓reduceIte, hlt, hu_norm]; rw [hrtan_sq]; ring
      · by_cases h1 : j = j1
        · subst h1
          have hlt : j1.1 < 2 := by dsimp [j1]; omega
          simp only [av, hj01.symm, ↓reduceIte, hlt, hv_norm]; rw [hrtan_sq]; ring
        · have hge2 : ¬(j.1 < 2) := by
            intro hlt; have hv : j.1 = 0 ∨ j.1 = 1 := by omega
            rcases hv with hv0 | hv1
            · exact h0 (Fin.ext hv0)
            · exact h1 (Fin.ext hv1)
          simp only [av, h0, h1, hge2, ↓reduceIte]
          exact pdHelmFillA_norm_sq hL hk_ge j.1
    have hgrad0 : α ^ 2 + 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ (2 * (1 + k)) ^ 2 := by
      have ha0 : av 0 = u := by simp [av, j0]
      rw [ha0, hu_norm, hrtan_sq]
      simp only [bv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg α, hk.1]
    have hfb := pdHelm_weighted_one_sub_cos_of_decomp (B := 1) (Λ := 2 * (1 + k)) (ε := ε₀)
      (α := α) (α_f := Real.pi / (2 * L)) hL hk hMa le_rfl (by linarith [hk.1]) hε₀_pos hδ_pos.le
      hm2 hmN ha_c hb_c ha_b hb_b hagree hDtN η' av bv hav0 (fun _ => rfl) hsum_a
      (by simp [bv]) (fun _ => by simp [bv]) hhelm_norm (fun _ _ _ => by simp [bv]) hgrad0
      (by simpa [R_k] using hsm)
    dsimp only at hfb
    have hδ_div : δ / ε₀ ^ m = ε₀ := by
      have hpow : ε₀ ^ m = δ ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
        dsimp only [ε₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; congr 1; ring
      rw [hpow, div_eq_iff (Real.rpow_pos_of_pos hδ_pos _).ne']
      dsimp only [ε₀]
      rw [← Real.rpow_add hδ_pos]
      have h1 : 1 / ((m : ℝ) + 1) + (m : ℝ) / ((m : ℝ) + 1) = 1 := by
        field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring
      rw [h1, Real.rpow_one]
    have h1k_le_sq : 1 + 2 * (1 + k) ≤ 3 * (1 + k) ^ 2 := by nlinarith [hk.1]
    have hterm1 : ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε₀ ^ m)) *
          (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k)) * 1)) ≤
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (3 * Real.sqrt (L ^ 3)) * (1 + k) ^ 2 * ε₀ := by
      have hrew : ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε₀ ^ m)) *
            (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k)) * 1)) =
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) * (1 + 2 * (1 + k)) *
            (δ / ε₀ ^ m) := by ring
      rw [hrew, hδ_div]
      calc ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) * (1 + 2 * (1 + k)) * ε₀
          ≤ ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) * (3 * (1 + k) ^ 2) * ε₀ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1k_le_sq (by positivity)) hε₀_pos.le
        _ = ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (3 * Real.sqrt (L ^ 3)) * (1 + k) ^ 2 * ε₀ := by
            ring
    have hterm2 : ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (L ^ 3 * 1 * helmErrConst L M_a N k * (2 * (m : ℝ) * 1) ^ (m + 1)) * ε₀ ≤
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) * (1 + k) ^ 2 * ε₀ := by
      have herr := helmErrConst_le_poly hL hMa hk.1.le N
      have hrew1 : ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * 1 * helmErrConst L M_a N k * (2 * (m : ℝ) * 1) ^ (m + 1)) * ε₀ =
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (L ^ 3 * (2 * (m : ℝ)) ^ (m + 1)) * ε₀ *
            helmErrConst L M_a N k := by ring
      have hrew2 : ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) * (1 + k) ^ 2 * ε₀ =
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (L ^ 3 * (2 * (m : ℝ)) ^ (m + 1)) * ε₀ *
            (helmErrPolyCoeff L M_a N * (1 + k) ^ 2) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left herr (by positivity)
    have hpow2 : (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m + 2) := by
      rw [← pow_add]; congr 1; omega
    have hcoeff_le : (2 : ℝ) ^ (2 * m + 2) / (m.factorial : ℝ) *
        (3 * Real.sqrt (L ^ 3) +
          L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) ≤
        pdHelmLowFreqConst L M_a N m := le_max_left _ _
    have hsum_bd : (2 : ℝ) ^ (m + 2) *
          (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε₀ ^ m)) *
              (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k)) * 1)) +
            ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
              (L ^ 3 * 1 * helmErrConst L M_a N k * (2 * (m : ℝ) * 1) ^ (m + 1)) * ε₀) ≤
        pdHelmLowFreqConst L M_a N m * (1 + k) ^ 2 * ε₀ := by
      have h1 : (2 : ℝ) ^ (m + 2) *
            (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε₀ ^ m)) *
                (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k)) * 1)) +
              ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                (L ^ 3 * 1 * helmErrConst L M_a N k * (2 * (m : ℝ) * 1) ^ (m + 1)) * ε₀) ≤
          (2 : ℝ) ^ (m + 2) *
            (((2 : ℝ) ^ m / (m.factorial : ℝ)) * (3 * Real.sqrt (L ^ 3)) * (1 + k) ^ 2 * ε₀ +
              ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                (L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
                (1 + k) ^ 2 * ε₀) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      have hfac : (2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ m / (m.factorial : ℝ)) =
          (2 : ℝ) ^ (2 * m + 2) / (m.factorial : ℝ) := by rw [← mul_div_assoc, hpow2]
      have h2 : (2 : ℝ) ^ (m + 2) *
            (((2 : ℝ) ^ m / (m.factorial : ℝ)) * (3 * Real.sqrt (L ^ 3)) * (1 + k) ^ 2 * ε₀ +
              ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                (L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
                (1 + k) ^ 2 * ε₀) =
          ((2 : ℝ) ^ (2 * m + 2) / (m.factorial : ℝ) *
            (3 * Real.sqrt (L ^ 3) +
              L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1))) *
            (1 + k) ^ 2 * ε₀ := by
        calc _ = ((2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ m / (m.factorial : ℝ))) *
              (3 * Real.sqrt (L ^ 3) +
                L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
              (1 + k) ^ 2 * ε₀ := by ring
          _ = _ := by rw [hfac]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)) hε₀_pos.le)
    exact hfb.trans hsum_bd
  · -- Large-noise branch `R_k < ε₀ * m`: trivial `L¹` bound `4 M_a L³` times `1 ≤ R_k⁻¹ m ε₀`!
    push Not at hsm
    have hvol : volume (boxSetND b3 L) = ENNReal.ofReal (L ^ 3) := by
      rw [volume_boxSetND b3 hL]
    have hW_c : Continuous W :=
      ((ha_c m hm_mem).sub (hb_c m hm_mem)).mul
        ((contDiff_sin_x0_shift L (Real.pi / (2 * L))).continuous.pow (m - 1))
    have hfc : Continuous (fun x : R3 => ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))) :=
      ((Complex.continuous_ofReal.comp hW_c).mul
        (Complex.continuous_ofReal.comp (continuous_const.sub
          (Real.continuous_cos.comp (continuous_const.mul
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const)))))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (innerSL ℝ η').continuous)))
    have htriv : ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ ≤ 4 * M_a * L ^ 3 := by
      have hi : IntegrableOn (fun x : R3 => ‖((W x : ℝ) : ℂ) *
          ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L hfc.norm
      have hc : IntegrableOn (fun _ : R3 => 4 * M_a) (boxSetND b3 L) volume :=
        integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hi hc (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_)
      · have hcl := boxSetND_subset_closedBox3 L hx
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have he1 : ‖Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [he1, mul_one]
        have hW_bd : |W x| ≤ 2 * M_a := by
          dsimp only [W]; rw [abs_mul, abs_pow]
          have h1 : |a m x - b m x| ≤ 2 * M_a :=
            (abs_sub _ _).trans (by linarith [ha_b m hm_mem x hcl, hb_b m hm_mem x hcl])
          have h2 : |Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))| ^ (m - 1) ≤ 1 := by
            calc |Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2))| ^ (m - 1)
                ≤ 1 ^ (m - 1) := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) _
              _ = 1 := one_pow _
          exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_one _)
        have hcos_bd : |1 - Real.cos (2 * α * (x 0 + L / 2))| ≤ 2 := by
          have := Real.abs_cos_le_one (2 * α * (x 0 + L / 2))
          rw [abs_le] at this ⊢; constructor <;> linarith
        calc |W x| * |1 - Real.cos (2 * α * (x 0 + L / 2))| ≤ (2 * M_a) * 2 :=
              mul_le_mul hW_bd hcos_bd (abs_nonneg _) (by positivity)
          _ = 4 * M_a := by ring
      · rw [setIntegral_const, smul_eq_mul, Measure.real, hvol,
          ENNReal.toReal_ofReal (by positivity)]; ring
    have h1_le : (1 : ℝ) ≤ R_k⁻¹ * (m : ℝ) * ε₀ := by
      have h1 : R_k / R_k ≤ (ε₀ * (m : ℝ)) / R_k := div_le_div_of_nonneg_right hsm.le hRk_pos.le
      rw [div_self hRk_pos.ne'] at h1; exact h1.trans_eq (by ring)
    have hRinv := helmPolyRadius_inv_le_poly hL hMa hk.1.le N
    have hcoeff_le : 16 * M_a * L ^ 3 * (m : ℝ) * ((N : ℝ) + 1) ^ 2 *
        (helmGreenPolyCoeff L * M_a + 1) ≤ pdHelmLowFreqConst L M_a N m := le_max_right _ _
    calc ‖∫ x in boxSetND b3 L, _‖
        ≤ 4 * M_a * L ^ 3 := htriv
      _ = (4 * M_a * L ^ 3) * 1 := (mul_one _).symm
      _ ≤ (4 * M_a * L ^ 3) * (R_k⁻¹ * (m : ℝ) * ε₀) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 4 * M_a * L ^ 3 * (m : ℝ) * R_k⁻¹ * ε₀ := by ring
      _ ≤ 4 * M_a * L ^ 3 * (m : ℝ) *
            (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1) * (1 + k) ^ 2) * ε₀ := by
          have ha := mul_le_mul_of_nonneg_left hRinv (by positivity : 0 ≤ 4 * M_a * L ^ 3 * (m : ℝ))
          exact mul_le_mul_of_nonneg_right ha hε₀_pos.le
      _ = (16 * M_a * L ^ 3 * (m : ℝ) * ((N : ℝ) + 1) ^ 2 *
            (helmGreenPolyCoeff L * M_a + 1)) * (1 + k) ^ 2 * ε₀ := by ring
      _ ≤ pdHelmLowFreqConst L M_a N m * (1 + k) ^ 2 * ε₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)) hε₀_pos.le

private lemma pdh_abs_sum_le_two_norm {v : R3} (hv0 : v 0 = 0) :
    |v 1| + |v 2| ≤ 2 * ‖v‖ := by
  have hn : ‖v‖ ^ 2 = v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, hv0]
  have hsq : (|v 1| + |v 2|) ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    nlinarith [sq_nonneg (|v 1| - |v 2|), sq_abs (v 1), sq_abs (v 2)]
  nlinarith [abs_nonneg (v 1), abs_nonneg (v 2), norm_nonneg v]

/-- **REGIME B (`k`-Free Evanescent Exponent Bound for ARBITRARY `α, η'`):**
For EVERY spectral-gap `k ≥ π / L`, EVERY `α : ℝ`, EVERY tangential `η'` (`η' 0 = 0`), and every
`ε > 0` satisfying `ε * m * exp(L (|α| + ‖η'‖)) ≤ helmPolyRadius L M_a N k`, the algebraic miracle
`(‖η'‖ + k)² / 4 - k² ≤ ‖η'‖² / 2` eliminates ALL `k`-dependence from the exponential growth
`B = exp(L (|α| + ‖η'‖))`! -/
theorem pdHelm_one_sub_cos_cgo_bound
    {L M_a k ε δ α : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {η' : R3} (hη'0 : η' 0 = 0)
    (hsmall_eps :
      ε * (m : ℝ) * Real.exp (L * (|α| + ‖η'‖)) ≤ helmPolyRadius L M_a N k) :
    let W : R3 → ℝ := fun x =>
      (a m x - b m x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) ^ (m - 1)
    let B : ℝ := Real.exp (L * (|α| + ‖η'‖))
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + 2 * (1 + k + |α| + ‖η'‖)) * B
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪η', x⟫_ℝ : ℂ))‖ ≤
      (2 : ℝ) ^ (m + 2) *
        (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) := by
  intro W B H
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  have hΛ_nn : 0 ≤ 2 * (1 + k + |α| + ‖η'‖) := by
    have := hk.1; positivity
  let j0 : Fin (m + 1) := 0
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have hv := congrArg Fin.val h; dsimp [j0, j1] at hv; omega
  set S_fill : R3 := ∑ j ∈ (Finset.univ.erase j0).erase j1, pdHelmFillA L k j.1
  obtain ⟨hS0, hS_norm⟩ := norm_sum_pdHelmFillA_le hL hk_ge hm2
  set ζ' : R3 := η' - S_fill
  have hζ0 : ζ' 0 = 0 := by change η' 0 - S_fill 0 = 0; rw [hη'0, hS0, sub_zero]
  have hζ_norm : ‖ζ'‖ ≤ ‖η'‖ + k := (norm_sub_le η' S_fill).trans (by linarith)
  by_cases hsub : α ^ 2 + ‖ζ'‖ ^ 2 / 4 ≤ k ^ 2
  · -- Real tangential probes (`b' = 0`, `exp ⟪0, x⟫ = 1 ≤ B`)
    set r_tan : ℝ := Real.sqrt (k ^ 2 - α ^ 2)
    have hrtan_sq : r_tan ^ 2 = k ^ 2 - α ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖ζ'‖])
    have hζ_le_2r : ‖ζ'‖ ≤ 2 * r_tan := by
      have hsq : ‖ζ'‖ ^ 2 ≤ (2 * r_tan) ^ 2 := by nlinarith [hrtan_sq]
      nlinarith [norm_nonneg ζ', Real.sqrt_nonneg (k ^ 2 - α ^ 2)]
    obtain ⟨u, v, hu0, hv0, huv_sum, hu_norm, hv_norm⟩ :=
      exists_tan_pair_sum_eq (Real.sqrt_nonneg _) hζ0 hζ_le_2r
    let av : Fin (m + 1) → R3 := fun j =>
      if j = j0 then u else if j = j1 then v else pdHelmFillA L k j.1
    let bv : Fin (m + 1) → R3 := fun _ => 0
    have hav0 : ∀ j : Fin (m + 1), av j 0 = 0 := fun j => by
      dsimp only [av]; split_ifs
      · exact hu0
      · exact hv0
      · exact pdHelmFillA_coord0 L k j.1
    have hsum_a : ∑ j : Fin (m + 1), av j = η' := by
      have hsplit := Finset.add_sum_erase Finset.univ av (Finset.mem_univ j0)
      have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
        Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j0) av hj1_mem
      have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, av j = S_fill := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [av, h0, h1]
      have ha0 : av j0 = u := by simp [av]
      have ha1 : av j1 = v := by simp [av, hj01.symm]
      rw [← hsplit, ← hsplit2, ha0, ha1, hrest, ← add_assoc, huv_sum]; dsimp only [ζ']; abel
    have hhelm_norm : ∀ j : Fin (m + 1),
        (if j.1 < 2 then α else Real.pi / (2 * L)) ^ 2 + ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2 := by
      intro j
      simp only [bv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      by_cases h0 : j = j0
      · subst h0
        have hlt : j0.1 < 2 := by dsimp [j0]; omega
        simp only [av, ↓reduceIte, hlt, hu_norm]; rw [hrtan_sq]; ring
      · by_cases h1 : j = j1
        · subst h1
          have hlt : j1.1 < 2 := by dsimp [j1]; omega
          simp only [av, hj01.symm, ↓reduceIte, hlt, hv_norm]; rw [hrtan_sq]; ring
        · have hge2 : ¬(j.1 < 2) := by
            intro hlt; have hv : j.1 = 0 ∨ j.1 = 1 := by omega
            rcases hv with hv0 | hv1
            · exact h0 (Fin.ext hv0)
            · exact h1 (Fin.ext hv1)
          simp only [av, h0, h1, hge2, ↓reduceIte]
          exact pdHelmFillA_norm_sq hL hk_ge j.1
    have hgrad0 : α ^ 2 + 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ (2 * (1 + k + |α| + ‖η'‖)) ^ 2 := by
      have ha0 : av 0 = u := by simp [av, j0]
      rw [ha0, hu_norm, hrtan_sq]
      simp only [bv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg α, hk.1, abs_nonneg α, norm_nonneg η']
    exact pdHelm_weighted_one_sub_cos_of_decomp (B := B) (Λ := 2 * (1 + k + |α| + ‖η'‖))
      (ε := ε) (α := α) (α_f := Real.pi / (2 * L)) hL hk hMa hB1 hΛ_nn hε hδ hm2 hmN ha_c hb_c
      ha_b hb_b hagree hDtN η' av bv hav0 (fun _ => rfl) hsum_a (by simp [bv])
      (fun _ => by simp [bv]) hhelm_norm (fun _ _ _ => by simp [bv, hB1]) hgrad0 hsmall_eps
  · -- Evanescent tangential Helmholtz CGO pair with `η_ev ≤ |α| + ‖η'‖` (ZERO `k` in exponent!)
    push Not at hsub
    set η_ev : ℝ := Real.sqrt (α ^ 2 + ‖ζ'‖ ^ 2 / 4 - k ^ 2)
    have hηev_sq : η_ev ^ 2 = α ^ 2 + ‖ζ'‖ ^ 2 / 4 - k ^ 2 := Real.sq_sqrt (by linarith)
    have hηev_nn : 0 ≤ η_ev := Real.sqrt_nonneg _
    -- Key algebraic miracle: `(‖η'‖ + k)² / 4 - k² ≤ ‖η'‖² / 2`!
    have hηev_le : η_ev ≤ |α| + ‖η'‖ := by
      have hsq : η_ev ^ 2 ≤ (|α| + ‖η'‖) ^ 2 := by
        have hζ2 : ‖ζ'‖ ^ 2 ≤ (‖η'‖ + k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ_norm 2
        have hmiracle : (‖η'‖ + k) ^ 2 / 4 - k ^ 2 ≤ ‖η'‖ ^ 2 / 2 := by
          nlinarith [sq_nonneg (‖η'‖ - k), sq_nonneg k]
        have hα2 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
        nlinarith [hηev_sq, hζ2, hmiracle, hα2, abs_nonneg α, norm_nonneg η']
      nlinarith [abs_nonneg α, norm_nonneg η']
    set e : R3 := tanOrthoUnit ζ'
    have he0 : e 0 = 0 := tanOrthoUnit_coord0 ζ'
    have he_orth : ⟪ζ', e⟫_ℝ = 0 := tanOrthoUnit_inner hζ0
    have he_norm : ‖e‖ = 1 := tanOrthoUnit_norm hζ0
    set v_cgo : R3 := (1 / 2 : ℝ) • ζ'
    set w_cgo : R3 := η_ev • e
    have hv_norm : ‖v_cgo‖ = ‖ζ'‖ / 2 := by
      dsimp only [v_cgo]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
    have hw_norm : ‖w_cgo‖ = η_ev := by
      dsimp only [w_cgo]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hηev_nn, he_norm, mul_one]
    have hvw_orth : ⟪v_cgo, w_cgo⟫_ℝ = 0 := by
      dsimp only [v_cgo, w_cgo]; rw [inner_smul_left, inner_smul_right, he_orth]; simp
    let av : Fin (m + 1) → R3 := fun j =>
      if j = j0 ∨ j = j1 then v_cgo else pdHelmFillA L k j.1
    let bv : Fin (m + 1) → R3 := fun j =>
      if j = j0 then w_cgo else if j = j1 then -w_cgo else 0
    have hav0 : ∀ j : Fin (m + 1), av j 0 = 0 := fun j => by
      dsimp only [av]; split_ifs
      · change (1 / 2 : ℝ) * ζ' 0 = 0; rw [hζ0]; ring
      · exact pdHelmFillA_coord0 L k j.1
    have hbv0 : ∀ j : Fin (m + 1), bv j 0 = 0 := fun j => by
      dsimp only [bv]; split_ifs
      · change η_ev * e 0 = 0; rw [he0]; ring
      · change -(η_ev * e 0) = 0; rw [he0]; ring
      · rfl
    have hsum_a : ∑ j : Fin (m + 1), av j = η' := by
      have hsplit := Finset.add_sum_erase Finset.univ av (Finset.mem_univ j0)
      have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
        Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j0) av hj1_mem
      have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, av j = S_fill := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [av, h0, h1]
      have ha0 : av j0 = v_cgo := by simp [av]
      have ha1 : av j1 = v_cgo := by simp [av]
      have h2v : v_cgo + v_cgo = ζ' := by dsimp only [v_cgo]; rw [← add_smul]; norm_num
      rw [← hsplit, ← hsplit2, ha0, ha1, hrest, ← add_assoc, h2v]; dsimp only [ζ']; abel
    have hsum_b : ∑ j : Fin (m + 1), bv j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ bv (Finset.mem_univ j0)
      have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
        Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j0) bv hj1_mem
      have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, bv j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
          have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [bv, h0, h1]
      have hb0 : bv j0 = w_cgo := by simp [bv]
      have hb1 : bv j1 = -w_cgo := by simp [bv, hj01.symm]
      rw [← hsplit, ← hsplit2, hb0, hb1, hrest]; simp
    have horth : ∀ j : Fin (m + 1), ⟪av j, bv j⟫_ℝ = 0 := fun j => by
      by_cases h0 : j = j0
      · subst h0; simp [av, bv, hvw_orth]
      · by_cases h1 : j = j1
        · subst h1; simp [av, bv, h0, inner_neg_right, hvw_orth]
        · simp [bv, h0, h1]
    have hhelm_norm : ∀ j : Fin (m + 1),
        (if j.1 < 2 then α else Real.pi / (2 * L)) ^ 2 + ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2 := by
      intro j
      by_cases h0 : j = j0
      · subst h0
        have hlt : j0.1 < 2 := by dsimp [j0]; omega
        have ha : av j0 = v_cgo := by simp [av]
        have hb : bv j0 = w_cgo := by simp [bv]
        simp only [hlt, ↓reduceIte, ha, hb, hv_norm, hw_norm, hηev_sq]; ring
      · by_cases h1 : j = j1
        · subst h1
          have hlt : j1.1 < 2 := by dsimp [j1]; omega
          have ha : av j1 = v_cgo := by simp [av]
          have hb : bv j1 = -w_cgo := by simp [bv, hj01.symm]
          simp only [hlt, ↓reduceIte, ha, hb, norm_neg, hv_norm, hw_norm, hηev_sq]; ring
        · have hge2 : ¬(j.1 < 2) := by
            intro hlt; have hv : j.1 = 0 ∨ j.1 = 1 := by omega
            rcases hv with hv0 | hv1
            · exact h0 (Fin.ext hv0)
            · exact h1 (Fin.ext hv1)
          simp only [av, bv, h0, h1, hge2, or_self, ↓reduceIte, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
          exact pdHelmFillA_norm_sq hL hk_ge j.1
    have hexp_b : ∀ j : Fin (m + 1), ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B := by
      intro j x hx
      refine Real.exp_le_exp.mpr ?_
      have hbv_norm : ‖bv j‖ ≤ η_ev := by
        dsimp only [bv]; split_ifs
        · rw [hw_norm]
        · rw [norm_neg, hw_norm]
        · rw [norm_zero]; exact hηev_nn
      have h1c := pdh_mem_closedBox3_coord hx 1
      have h2c := pdh_mem_closedBox3_coord hx 2
      have hx1 : |x 1| ≤ L / 2 := abs_le.mpr ⟨by linarith [h1c.1], h1c.2⟩
      have hx2 : |x 2| ≤ L / 2 := abs_le.mpr ⟨by linarith [h2c.1], h2c.2⟩
      have hsum12 : |bv j 1| + |bv j 2| ≤ 2 * ‖bv j‖ := pdh_abs_sum_le_two_norm (hbv0 j)
      have hinner_le : ⟪bv j, x⟫_ℝ ≤ L * ‖bv j‖ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [star_trivial, hbv0 j, mul_zero, zero_add]
        have h1 : x 1 * bv j 1 ≤ (L / 2) * |bv j 1| :=
          (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx1 (abs_nonneg _))
        have h2 : x 2 * bv j 2 ≤ (L / 2) * |bv j 2| :=
          (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx2 (abs_nonneg _))
        have h12 : (L / 2) * |bv j 1| + (L / 2) * |bv j 2| ≤ L * ‖bv j‖ := by
          have hm := mul_le_mul_of_nonneg_left hsum12 (by positivity : 0 ≤ L / 2)
          linarith only [hm, show (L / 2) * (|bv j 1| + |bv j 2|) =
            (L / 2) * |bv j 1| + (L / 2) * |bv j 2| by ring,
            show (L / 2) * (2 * ‖bv j‖) = L * ‖bv j‖ by ring]
        linarith only [h1, h2, h12]
      exact hinner_le.trans (mul_le_mul_of_nonneg_left (hbv_norm.trans hηev_le) hL.le)
    have hgrad0 : α ^ 2 + 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ (2 * (1 + k + |α| + ‖η'‖)) ^ 2 := by
      have ha0 : av 0 = v_cgo := by simp [av, j0]
      have hb0 : bv 0 = w_cgo := by simp [bv, j0]
      rw [ha0, hb0, hv_norm, hw_norm, hηev_sq]
      have hζ2 : ‖ζ'‖ ^ 2 ≤ (‖η'‖ + k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ_norm 2
      have hα2 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
      have h1 : α ^ 2 + 2 * ((‖ζ'‖ / 2) ^ 2 + (α ^ 2 + ‖ζ'‖ ^ 2 / 4 - k ^ 2)) =
          3 * |α| ^ 2 + ‖ζ'‖ ^ 2 - 2 * k ^ 2 := by rw [hα2]; ring
      rw [h1]
      have h2 : 3 * |α| ^ 2 + ‖ζ'‖ ^ 2 - 2 * k ^ 2 ≤ 3 * |α| ^ 2 + (‖η'‖ + k) ^ 2 - 2 * k ^ 2 := by
        linarith
      have h3 : 3 * |α| ^ 2 + (‖η'‖ + k) ^ 2 - 2 * k ^ 2 ≤ (2 * (1 + k + |α| + ‖η'‖)) ^ 2 := by
        have hk0 : 0 ≤ k := hk.1.le
        have ha0' : 0 ≤ |α| := abs_nonneg α
        have hη0' : 0 ≤ ‖η'‖ := norm_nonneg η'
        have hdiff : (2 * (1 + k + |α| + ‖η'‖)) ^ 2 -
            (3 * |α| ^ 2 + (‖η'‖ + k) ^ 2 - 2 * k ^ 2) =
            4 + 8 * k + 8 * |α| + 8 * ‖η'‖ + 5 * k ^ 2 + |α| ^ 2 + 3 * ‖η'‖ ^ 2 +
            8 * k * |α| + 6 * k * ‖η'‖ + 8 * |α| * ‖η'‖ := by ring
        have hnn : 0 ≤ 4 + 8 * k + 8 * |α| + 8 * ‖η'‖ + 5 * k ^ 2 + |α| ^ 2 + 3 * ‖η'‖ ^ 2 +
            8 * k * |α| + 6 * k * ‖η'‖ + 8 * |α| * ‖η'‖ := by positivity
        linarith
      exact h2.trans h3
    exact pdHelm_weighted_one_sub_cos_of_decomp (B := B) (Λ := 2 * (1 + k + |α| + ‖η'‖))
      (ε := ε) (α := α) (α_f := Real.pi / (2 * L)) hL hk hMa hB1 hΛ_nn hε hδ hm2 hmN ha_c hb_c
      ha_b hb_b hagree hDtN η' av bv hav0 hbv0 hsum_a hsum_b horth hhelm_norm hexp_b hgrad0
      hsmall_eps

/-! ### Section 3: Even-Folding Fourier Identity and Slicewise Zero-Boundary 1D IBP -/

/-- Even-folding coordinate map `z ↦ (|2 z_0| - L / 2, z_1, z_2)` mapping `closedBox3 L` onto
`closedBox3 L`. -/
def pdFoldCoord0 (L : ℝ) (z : R3) : R3 :=
  WithLp.toLp 2 ![|2 * z 0| - L / 2, z 1, z 2]

lemma continuous_pdFoldCoord0 (L : ℝ) : Continuous (pdFoldCoord0 L) := by
  unfold pdFoldCoord0
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).abs).sub
      continuous_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

lemma pdFoldCoord0_mem_closedBox3 {L : ℝ} {z : R3} (hz : z ∈ closedBox3 L) :
    pdFoldCoord0 L z ∈ closedBox3 L := by
  refine pdh_mem_closedBox3_of_coord fun j => ?_
  fin_cases j
  · change -L / 2 ≤ |2 * z 0| - L / 2 ∧ |2 * z 0| - L / 2 ≤ L / 2
    have h0 := pdh_mem_closedBox3_coord hz 0
    have habs : |2 * z 0| ≤ L := by rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
    exact ⟨by linarith [abs_nonneg (2 * z 0)], by linarith⟩
  · exact pdh_mem_closedBox3_coord hz 1
  · exact pdh_mem_closedBox3_coord hz 2

private lemma pdh_boxPoint_coord0 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 0 = t := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 t y

private lemma pdh_boxPoint_coord1 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 1 = y 0 := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 0

private lemma pdh_boxPoint_coord2 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 2 = y 1 := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 1

private lemma pdFoldCoord0_boxPoint (L t : ℝ) (y : Fin 2 → ℝ) :
    pdFoldCoord0 L (boxPoint b3 0 t y) = boxPoint b3 0 (|2 * t| - L / 2) y := by
  ext i; fin_cases i
  · change |2 * (boxPoint b3 0 t y) 0| - L / 2 = (boxPoint b3 0 (|2 * t| - L / 2) y) 0
    rw [pdh_boxPoint_coord0, pdh_boxPoint_coord0]
  · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (|2 * t| - L / 2) y) 1
    rw [pdh_boxPoint_coord1, pdh_boxPoint_coord1]
  · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (|2 * t| - L / 2) y) 2
    rw [pdh_boxPoint_coord2, pdh_boxPoint_coord2]

private lemma pdh_intervalIntegral_fold_exp_eq_cos {L : ℝ} (hL : 0 < L) (ω : ℝ)
    {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ t in (-L / 2)..(L / 2), g (|2 * t| - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) =
      ∫ u in (-L / 2)..(L / 2), g u * (Real.cos ((ω / 2) * (u + L / 2)) : ℂ) := by
  have hcont : Continuous (fun t : ℝ =>
      g (|2 * t| - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ))) :=
    (hg.comp (((continuous_const.mul continuous_id).abs).sub continuous_const)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-L / 2) 0) (hcont.intervalIntegrable 0 (L / 2))]
  have hpos : ∫ t in (0 : ℝ)..(L / 2),
        g (|2 * t| - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) =
      (1 / 2 : ℂ) * ∫ u in (-L / 2)..(L / 2),
        g u * Complex.exp (Complex.I * ((ω / 2) * (u + L / 2) : ℂ)) := by
    have hcongr : ∫ t in (0 : ℝ)..(L / 2),
          g (|2 * t| - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) =
        ∫ t in (0 : ℝ)..(L / 2),
          g (2 * t - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ L / 2)] at ht
      rw [abs_of_nonneg (by linarith [ht.1])]
    rw [hcongr]
    set F : ℝ → ℂ := fun u => g u * Complex.exp (Complex.I * ((ω / 2) * (u + L / 2) : ℂ))
    have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := L / 2) (c := (2 : ℝ))
      (d := L / 2) (f := F) (by norm_num)
    have hrew : (fun t : ℝ => F (2 * t - L / 2)) =
        fun t => g (2 * t - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) := funext fun t => by
      dsimp only [F]; congr 2; push_cast; ring
    rw [hrew] at hsub
    have ha : (2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
    have hb : (2 : ℝ) * (L / 2) - L / 2 = L / 2 := by ring
    rw [ha, hb, Complex.real_smul] at hsub
    have hhalf : ((2⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [hhalf] at hsub; exact hsub
  have hneg : ∫ t in (-L / 2)..(0 : ℝ),
        g (|2 * t| - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) =
      (1 / 2 : ℂ) * ∫ u in (-L / 2)..(L / 2),
        g u * Complex.exp (-Complex.I * ((ω / 2) * (u + L / 2) : ℂ)) := by
    have hcongr : ∫ t in (-L / 2)..(0 : ℝ),
          g (|2 * t| - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) =
        ∫ t in (-L / 2)..(0 : ℝ),
          g ((-2) * t - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : -L / 2 ≤ 0)] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]; ring_nf
    rw [hcongr]
    set G : ℝ → ℂ := fun u => g u * Complex.exp (-Complex.I * ((ω / 2) * (u + L / 2) : ℂ))
    have hsub := intervalIntegral.integral_comp_mul_sub (a := -L / 2) (b := (0 : ℝ)) (c := (-2 : ℝ))
      (d := L / 2) (f := G) (by norm_num)
    have hrew : (fun t : ℝ => G ((-2) * t - L / 2)) =
        fun t => g ((-2) * t - L / 2) * Complex.exp (Complex.I * (ω * t : ℂ)) := funext fun t => by
      dsimp only [G]; congr 2; push_cast; ring
    rw [hrew] at hsub
    have ha : (-2 : ℝ) * (-L / 2) - L / 2 = L / 2 := by ring
    have hb : (-2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
    rw [ha, hb, intervalIntegral.integral_symm (-L / 2) (L / 2), Complex.real_smul] at hsub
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
  rw [← intervalIntegral.integral_add hi_m hi_p, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hcos : (Real.cos ((ω / 2) * (u + L / 2)) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (-Complex.I * ((ω / 2) * (u + L / 2) : ℂ)) +
        Complex.exp (Complex.I * ((ω / 2) * (u + L / 2) : ℂ))) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (((ω / 2) * (u + L / 2) : ℝ) : ℂ) * Complex.I =
        Complex.I * ((ω / 2) * (u + L / 2) : ℂ) := by push_cast; ring
    have h2 : (-(((ω / 2) * (u + L / 2) : ℝ) : ℂ)) * Complex.I =
        -Complex.I * ((ω / 2) * (u + L / 2) : ℂ) := by push_cast; ring
    rw [h1, h2]; ring
  rw [hcos]; ring

/-- **3D Even-Folded Fourier Identity:** for any continuous `W : R3 → ℝ` and any `ξ : R3`, writing
`ξ' = ![0, ξ 1, ξ 2]`:
`boxFourier3D L (W ∘ pdFoldCoord0 L) (-ξ) =
  ∫ x in boxSetND b3 L, (W x : ℂ) * cos((ξ 0 / 2)(x 0 + L / 2)) * exp(i ⟪ξ', x⟫)`! -/
lemma boxFourier3D_pdFoldCoord0_neg_eq {L : ℝ} (hL : 0 < L) {W : R3 → ℝ} (hW : Continuous W)
    (ξ : R3) :
    let ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
    boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ) =
      ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) := by
  intro ξ'
  unfold boxFourier3D
  change ∫ z in boxSetND b3 L,
      Complex.exp (Complex.I * (⟪-(-ξ), z⟫_ℝ : ℂ)) * ((W (pdFoldCoord0 L z) : ℝ) : ℂ) = _
  simp only [neg_neg]
  have hfc_l : Continuous (fun z : R3 =>
      Complex.exp (Complex.I * (⟪ξ, z⟫_ℝ : ℂ)) * ((W (pdFoldCoord0 L z) : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (innerSL ℝ ξ).continuous))).mul
      (Complex.continuous_ofReal.comp (hW.comp (continuous_pdFoldCoord0 L)))
  have hfc_r : Continuous (fun x : R3 => ((W x : ℝ) : ℂ) *
      (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
    ((Complex.continuous_ofReal.comp hW).mul
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
          continuous_const))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
  rw [integral_boxSetND_eq_iterated b3 hL 0 hfc_l, integral_boxSetND_eq_iterated b3 hL 0 hfc_r]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hinner_l : ∀ t : ℝ, ⟪ξ, boxPoint b3 0 t y⟫_ℝ = ξ 0 * t + (ξ 1 * y 0 + ξ 2 * y 1) := by
    intro t
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      pdh_boxPoint_coord0, pdh_boxPoint_coord1, pdh_boxPoint_coord2]
    simp; ring
  have hinner_r : ∀ u : ℝ, ⟪ξ', boxPoint b3 0 u y⟫_ℝ = ξ 1 * y 0 + ξ 2 * y 1 := by
    intro u
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      pdh_boxPoint_coord1, pdh_boxPoint_coord2]
    change (boxPoint b3 0 u y) 0 * (0 : ℝ) + y 0 * ξ 1 + y 1 * ξ 2 = _
    ring
  set phaseY : ℂ := Complex.exp (Complex.I * ((ξ 1 * y 0 + ξ 2 * y 1 : ℝ) : ℂ))
  have hl_pt : ∀ t : ℝ,
      Complex.exp (Complex.I * (⟪ξ, boxPoint b3 0 t y⟫_ℝ : ℂ)) *
          ((W (pdFoldCoord0 L (boxPoint b3 0 t y)) : ℝ) : ℂ) =
        phaseY * (((W (boxPoint b3 0 (|2 * t| - L / 2) y) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ 0 * t : ℂ))) := fun t => by
    rw [pdFoldCoord0_boxPoint, hinner_l t]
    have hexp : Complex.exp (Complex.I * ((ξ 0 * t + (ξ 1 * y 0 + ξ 2 * y 1) : ℝ) : ℂ)) =
        phaseY * Complex.exp (Complex.I * (ξ 0 * t : ℂ)) := by
      dsimp only [phaseY]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hr_pt : ∀ u : ℝ,
      ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
          (Real.cos ((ξ 0 / 2) * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ)) =
        phaseY * (((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
          (Real.cos ((ξ 0 / 2) * (u + L / 2)) : ℂ)) := fun u => by
    rw [pdh_boxPoint_coord0, hinner_r u]; dsimp only [phaseY]; ring
  simp_rw [hl_pt, hr_pt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1
  have hg_cont : Continuous (fun u : ℝ => ((W (boxPoint b3 0 u y) : ℝ) : ℂ)) := by
    have hbp : Continuous (fun u : ℝ => boxPoint b3 0 u y) := by
      have hfun : (fun u : ℝ => boxPoint b3 0 u y) = fun u => boxPoint b3 0 0 y + u • b3 0 :=
        funext fun u => boxPoint_eq_add_smul b3 0 u y
      rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)
    exact Complex.continuous_ofReal.comp (hW.comp hbp)
  exact pdh_intervalIntegral_fold_exp_eq_cos hL (ξ 0) hg_cont

/-- **Zero-Boundary-Term 1D Cosine IBP:** for any `C¹` `f` on `[0, L]` with `|f'| ≤ M_f'` and
integer `M ≥ 1`, `|∫_0^L f(s) cos((2 π M / L) s) ds| ≤ L² M_f' / (2 π M)`. -/
lemma pdIntervalIntegral_mul_cos_two_pi_m_le {L M_f' : ℝ} (hL : 0 < L) (hMf' : 0 ≤ M_f')
    {M : ℕ} (hM : 1 ≤ M) {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ Set.uIcc 0 L, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Set.uIcc 0 L))
    (hf'_bd : ∀ s ∈ Set.Icc 0 L, |f' s| ≤ M_f') :
    |∫ s in (0 : ℝ)..L, f s * Real.cos ((2 * Real.pi * (M : ℝ) / L) * s)| ≤
      L ^ 2 * M_f' / (2 * Real.pi * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set ω : ℝ := 2 * Real.pi * (M : ℝ) / L
  have hω_pos : 0 < ω := by dsimp only [ω]; positivity
  set v : ℝ → ℝ := fun s => ω⁻¹ * Real.sin (ω * s)
  have hv_deriv : ∀ s ∈ Set.uIcc 0 L, HasDerivAt v (Real.cos (ω * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => ω * t) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have h2 := (Real.hasDerivAt_sin (ω * s)).comp s h1
    have h3 := h2.const_mul ω⁻¹
    have heq : ω⁻¹ * (Real.cos (ω * s) * ω) = Real.cos (ω * s) := by
      field_simp [hω_pos.ne']
    rwa [heq] at h3
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hv_deriv
    hf'_cont.intervalIntegrable
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L)
  have hv0 : v 0 = 0 := by simp [v]
  have hvL : v L = 0 := by
    dsimp only [v, ω]
    have harg : 2 * Real.pi * (M : ℝ) / L * L = ((2 * M : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hL.ne']
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  rw [hvL, hv0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [hibp, abs_neg]
  have hint_bd : |∫ s in (0 : ℝ)..L, f' s * v s| ≤ ∫ _s in (0 : ℝ)..L, ω⁻¹ * M_f' := by
    refine (intervalIntegral.abs_integral_le_integral_abs hL.le).trans
      (intervalIntegral.integral_mono_on hL.le ?_ intervalIntegrable_const fun s hs => ?_)
    · have hv_c : ContinuousOn v (Set.uIcc 0 L) :=
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).continuousOn
      exact (hf'_cont.mul hv_c).abs.intervalIntegrable
    · rw [abs_mul]
      have hv_le : |v s| ≤ ω⁻¹ := by
        dsimp only [v]; rw [abs_mul, abs_of_pos (inv_pos.mpr hω_pos)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (inv_pos.mpr hω_pos).le).trans_eq
          (mul_one _)
      calc |f' s| * |v s| ≤ M_f' * ω⁻¹ := mul_le_mul (hf'_bd s hs) hv_le (abs_nonneg _) hMf'
        _ = ω⁻¹ * M_f' := mul_comm _ _
  have hconst : ∫ _s in (0 : ℝ)..L, ω⁻¹ * M_f' = L ^ 2 * M_f' / (2 * Real.pi * (M : ℝ)) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [ω]; field_simp [hL.ne', hM_pos.ne', Real.pi_pos.ne']
  linarith

/-- **3D Slicewise Zero-Boundary-Term Cosine IBP:** for any `C¹` `W : R3 → ℝ` with
`|dirDerivR b3 0 W x| ≤ M_dW` on `closedBox3 L`, tangential `ξ'` (`ξ' 0 = 0`), and `M ≥ 1`:
`‖∫_{Q_L} (W x : ℂ) cos((2 π M / L)(x 0 + L/2)) exp(i ⟪ξ', x⟫)‖ ≤ L⁴ M_dW / (2 π M)`. -/
lemma pdBoxIntegral_mul_cos_two_pi_m_le {L M_dW : ℝ} (hL : 0 < L) (hMdW : 0 ≤ M_dW)
    {W : R3 → ℝ} (hW_c1 : ContDiff ℝ 1 W)
    (hdW_bd : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 W x| ≤ M_dW)
    {ξ' : R3} (hξ'0 : ξ' 0 = 0) {M : ℕ} (hM : 1 ≤ M) :
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        (Real.cos ((2 * Real.pi * (M : ℝ) / L) * (x 0 + L / 2)) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ ≤
      L ^ 4 * M_dW / (2 * Real.pi * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set ω : ℝ := 2 * Real.pi * (M : ℝ) / L
  have hfc : Continuous (fun x : R3 => ((W x : ℝ) : ℂ) *
      (Real.cos (ω * (x 0 + L / 2)) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
    ((Complex.continuous_ofReal.comp hW_c1.continuous).mul
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
          continuous_const))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
  rw [integral_boxSetND_eq_iterated b3 hL 0 hfc]
  have hslice_le : ∀ y ∈ boxCube 2 L,
      ‖∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
        (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))‖ ≤
      L ^ 2 * M_dW / (2 * Real.pi * (M : ℝ)) := fun y hy => by
    have hinner_const : ∀ u : ℝ,
        ⟪ξ', boxPoint b3 0 u y⟫_ℝ = ⟪ξ', boxPoint b3 0 0 y⟫_ℝ := fun u => by
      rw [boxPoint_eq_add_smul b3 0 u y, inner_add_right, inner_smul_right]
      have h0 : ⟪ξ', b3 0⟫_ℝ = 0 := by
        simpa [b3, EuclideanSpace.inner_single_right] using hξ'0
      rw [h0, mul_zero, add_zero]
    have hpull : (∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
          (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))) =
        Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 0 y⟫_ℝ : ℂ)) *
          ((∫ s in (0 : ℝ)..L, W (boxPoint b3 0 (s - L / 2) y) * Real.cos (ω * s) : ℝ) : ℂ) := by
      have hsub := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := L) (d := L / 2)
        (f := fun u : ℝ => W (boxPoint b3 0 u y) * Real.cos (ω * (u + L / 2)))
      have ha : (0 : ℝ) - L / 2 = -L / 2 := by ring
      have hb : L - L / 2 = L / 2 := by ring
      rw [ha, hb] at hsub
      have hof : ((∫ s in (0 : ℝ)..L,
            W (boxPoint b3 0 (s - L / 2) y) * Real.cos (ω * s) : ℝ) : ℂ) =
          ∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) *
            Real.cos (ω * (u + L / 2)) : ℝ) : ℂ) := by
        have hre : (∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) *
            Real.cos (ω * (u + L / 2)) : ℝ) : ℂ)) =
            ((∫ u in (-L / 2)..(L / 2), W (boxPoint b3 0 u y) *
              Real.cos (ω * (u + L / 2)) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
        rw [hre, ← hsub]
        congr 1; refine intervalIntegral.integral_congr fun s _ => by ring_nf
      rw [hof, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hinner_const u, pdh_boxPoint_coord0]; push_cast; ring
    have hnorm_e : ‖Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 0 y⟫_ℝ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hpull, norm_mul, hnorm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hderiv : ∀ s ∈ Set.uIcc 0 L,
        HasDerivAt (fun t : ℝ => W (boxPoint b3 0 (t - L / 2) y))
          (dirDerivR b3 0 W (boxPoint b3 0 (s - L / 2) y)) s := fun s _ => by
      have hline : HasDerivAt (fun t : ℝ => boxPoint b3 0 (t - L / 2) y) (b3 0) s := by
        have heq : (fun t : ℝ => boxPoint b3 0 (t - L / 2) y) =
            fun t => boxPoint b3 0 0 y + (t - L / 2) • b3 0 :=
          funext fun t => boxPoint_eq_add_smul b3 0 (t - L / 2) y
        rw [heq]
        have h1 : HasDerivAt (fun t : ℝ => t - L / 2) 1 s := (hasDerivAt_id s).sub_const (L / 2)
        simpa using (h1.smul_const (b3 0)).const_add (boxPoint b3 0 0 y)
      exact ((hW_c1.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s hline
    have hf'_cont : ContinuousOn (fun s : ℝ => dirDerivR b3 0 W (boxPoint b3 0 (s - L / 2) y))
        (Set.uIcc 0 L) := by
      have hline_c : Continuous (fun s : ℝ => boxPoint b3 0 (s - L / 2) y) := by
        have heq : (fun s : ℝ => boxPoint b3 0 (s - L / 2) y) =
            fun s => boxPoint b3 0 0 y + (s - L / 2) • b3 0 :=
          funext fun s => boxPoint_eq_add_smul b3 0 (s - L / 2) y
        rw [heq]; exact continuous_const.add ((continuous_id.sub continuous_const).smul
          continuous_const)
      exact ((continuous_dirDerivR b3 0 hW_c1).comp hline_c).continuousOn
    have hf'_bd : ∀ s ∈ Set.Icc 0 L, |dirDerivR b3 0 W (boxPoint b3 0 (s - L / 2) y)| ≤ M_dW := by
      intro s hs
      have hcl : boxPoint b3 0 (s - L / 2) y ∈ closedBox3 L :=
        pdh_mem_closedBox3_of_coord fun i => by
          rw [← sl_inner_b3 i]
          by_cases hi : i = 0
          · subst hi; rw [boxPoint_inner_same b3 0 (s - L / 2) y]
            constructor <;> linarith [hs.1, hs.2]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            rw [boxPoint_inner_succAbove b3 0 (s - L / 2) y j]
            have hyj := hy j trivial
            exact ⟨hyj.1.le, hyj.2⟩
      exact hdW_bd _ hcl
    exact pdIntervalIntegral_mul_cos_two_pi_m_le hL hMdW hM hderiv hf'_cont hf'_bd
  have hnorm_le := norm_integral_le_integral_norm
    (f := fun y : Fin 2 → ℝ => ∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
      (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ)))
    (μ := (volume : Measure (Fin 2 → ℝ)).restrict (boxCube 2 L))
  have hint_slice : IntegrableOn (fun y : Fin 2 → ℝ =>
      ‖∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
        (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))‖) (boxCube 2 L) volume := by
    have hK : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
    have hbp_c : Continuous (fun p : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 p.1 p.2) := by
      have hfun : (fun p : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 p.1 p.2) =
          fun p => boxPoint b3 0 0 p.2 + p.1 • b3 0 :=
        funext fun p => boxPoint_eq_add_smul b3 0 p.1 p.2
      rw [hfun]
      exact ((continuous_boxPoint b3 0 0).comp continuous_snd).add
        (continuous_fst.smul continuous_const)
    have hPhi_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        ((W (boxPoint b3 0 p.2 p.1) : ℝ) : ℂ) *
        (Real.cos (ω * ((boxPoint b3 0 p.2 p.1) 0 + L / 2)) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 p.2 p.1⟫_ℝ : ℂ))) :=
      hfc.comp (hbp_c.comp continuous_swap)
    have hint_c : Continuous (fun y : Fin 2 → ℝ =>
        ∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
          (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))) := by
      refine continuous_iff_continuousAt.mpr fun y₀ => ?_
      have hKprod : IsCompact (Metric.closedBall y₀ 1 ×ˢ Set.Icc (-L / 2) (L / 2)) :=
        (isCompact_closedBall y₀ 1).prod isCompact_Icc
      obtain ⟨M_bd, hM_bd⟩ := hKprod.exists_bound_of_continuousOn hPhi_c.continuousOn
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M_bd)
        (Eventually.of_forall fun y =>
          (hPhi_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (by
          filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
          filter_upwards with u hu
          rw [Set.uIoc_of_le (by linarith : -L / 2 ≤ L / 2)] at hu
          exact hM_bd (y, u) ⟨hy, ⟨hu.1.le, hu.2⟩⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun u _ =>
          (hPhi_c.comp (continuous_id.prodMk continuous_const)).continuousAt)
    exact (hint_c.norm.continuousOn.integrableOn_compact hK).mono_set hsub
  have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
    unfold boxCube; rw [volume_pi_pi]
    have hL2 : L / 2 - -L / 2 = L := by ring
    simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
  have hconst_i : IntegrableOn (fun _ : Fin 2 → ℝ => L ^ 2 * M_dW / (2 * Real.pi * (M : ℝ)))
      (boxCube 2 L) volume :=
    integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  have hmono := setIntegral_mono_on hint_slice hconst_i (measurableSet_boxCube 2 L) hslice_le
  have hconst_eval : ∫ _y in boxCube 2 L, (L ^ 2 * M_dW / (2 * Real.pi * (M : ℝ))) =
      L ^ 4 * M_dW / (2 * Real.pi * (M : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol2,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  exact hnorm_le.trans (hmono.trans_eq hconst_eval)

/-- Regularity and `∂₀` derivative bound for the `k`-independent weighted difference
`W(x) = (a_m(x) - b_m(x)) * sin((π / (2 L)) (x_0 + L / 2))^{m - 1}`. -/
private lemma pdHelm_weighted_diff_c1_and_deriv {L M_a M_da : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da) {m : ℕ} (hm2 : 2 ≤ m) {f g : R3 → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_a) (hg_b : ∀ x ∈ closedBox3 L, |g x| ≤ M_a)
    (hf_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 f x| ≤ M_da)
    (hg_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 g x| ≤ M_da) :
    let W : R3 → ℝ := fun x =>
      (f x - g x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) ^ (m - 1)
    ContDiff ℝ 1 W ∧
    (∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a) ∧
    (∀ x ∈ closedBox3 L,
      |dirDerivR b3 0 W x| ≤ 2 * M_da + ((m : ℝ) - 1) * (Real.pi / L) * M_a) := by
  intro W
  set α_f : ℝ := Real.pi / (2 * L)
  have hαf_pos : 0 < α_f := by dsimp only [α_f]; positivity
  have hsin_cd : ContDiff ℝ 1 (fun x : R3 => Real.sin (α_f * (x 0 + L / 2))) :=
    (contDiff_sin_x0_shift L α_f).of_le (by norm_num)
  have hpow_cd : ContDiff ℝ 1 (fun x : R3 => Real.sin (α_f * (x 0 + L / 2)) ^ (m - 1)) :=
    hsin_cd.pow (m - 1)
  have hW_cd : ContDiff ℝ 1 W := (hf_cd.sub hg_cd).mul hpow_cd
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx => by
    dsimp only [W]; rw [abs_mul, abs_pow]
    have h1 : |f x - g x| ≤ 2 * M_a := (abs_sub _ _).trans (by linarith [hf_b x hx, hg_b x hx])
    have h2 : |Real.sin (α_f * (x 0 + L / 2))| ^ (m - 1) ≤ 1 := by
      calc |Real.sin (α_f * (x 0 + L / 2))| ^ (m - 1) ≤ 1 ^ (m - 1) :=
            pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) _
        _ = 1 := one_pow _
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_one _)
  have hW_db : ∀ x ∈ closedBox3 L,
      |dirDerivR b3 0 W x| ≤ 2 * M_da + ((m : ℝ) - 1) * (Real.pi / L) * M_a := fun x hx => by
    have hmul := pdh_dirDerivR_mul (hf_cd.sub hg_cd) hpow_cd 0 x
    change |dirDerivR b3 0 (fun y => (f y - g y) *
      Real.sin (α_f * (y 0 + L / 2)) ^ (m - 1)) x| ≤ _
    rw [hmul]
    have hsub_d : dirDerivR b3 0 (fun y => f y - g y) x =
        dirDerivR b3 0 f x - dirDerivR b3 0 g x := by
      unfold dirDerivR
      have hfd := ((hf_cd.differentiable (by norm_num) x).hasFDerivAt).sub
        ((hg_cd.differentiable (by norm_num) x).hasFDerivAt)
      have hfdeq : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := hfd.fderiv
      rw [hfdeq]; simp only [sub_apply]
    have hpow_d : dirDerivR b3 0 (fun y => Real.sin (α_f * (y 0 + L / 2)) ^ (m - 1)) x =
        ((m - 1 : ℕ) : ℝ) * Real.sin (α_f * (x 0 + L / 2)) ^ (m - 1 - 1) *
          (α_f * Real.cos (α_f * (x 0 + L / 2))) := by
      unfold dirDerivR
      have hfd := (hasDerivAt_pow (m - 1) (Real.sin (α_f * (x 0 + L / 2)))).comp_hasFDerivAt x
        ((hsin_cd.differentiable (by norm_num) x).hasFDerivAt)
      have hfdeq : fderiv ℝ (fun y => Real.sin (α_f * (y 0 + L / 2)) ^ (m - 1)) x =
          (((m - 1 : ℕ) : ℝ) * Real.sin (α_f * (x 0 + L / 2)) ^ (m - 1 - 1)) •
            fderiv ℝ (fun y : R3 => Real.sin (α_f * (y 0 + L / 2))) x := hfd.fderiv
      rw [hfdeq]; simp only [smul_apply, smul_eq_mul]
      have hd0 : fderiv ℝ (fun y : R3 => Real.sin (α_f * (y 0 + L / 2))) x (b3 0) =
          α_f * Real.cos (α_f * (x 0 + L / 2)) := by
        change dirDerivR b3 0 (fun y : R3 => Real.sin (α_f * (y 0 + L / 2))) x = _
        rw [pdh_dirDerivR_sin_x0]; simp
      rw [hd0]
    rw [hsub_d, hpow_d]
    have ht1 : |(dirDerivR b3 0 f x - dirDerivR b3 0 g x) *
        Real.sin (α_f * (x 0 + L / 2)) ^ (m - 1)| ≤ 2 * M_da := by
      rw [abs_mul, abs_pow]
      have h1 : |dirDerivR b3 0 f x - dirDerivR b3 0 g x| ≤ 2 * M_da :=
        (abs_sub _ _).trans (by linarith [hf_db x hx, hg_db x hx])
      have h2 : |Real.sin (α_f * (x 0 + L / 2))| ^ (m - 1) ≤ 1 := by
        calc |Real.sin (α_f * (x 0 + L / 2))| ^ (m - 1) ≤ 1 ^ (m - 1) :=
              pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) _
          _ = 1 := one_pow _
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_one _)
    have ht2 : |(f x - g x) * (((m - 1 : ℕ) : ℝ) *
        Real.sin (α_f * (x 0 + L / 2)) ^ (m - 1 - 1) *
        (α_f * Real.cos (α_f * (x 0 + L / 2))))| ≤ ((m : ℝ) - 1) * (Real.pi / L) * M_a := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_of_pos hαf_pos]
      have h1 : |f x - g x| ≤ 2 * M_a := (abs_sub _ _).trans (by linarith [hf_b x hx, hg_b x hx])
      have h2 : |Real.sin (α_f * (x 0 + L / 2))| ^ (m - 1 - 1) ≤ 1 := by
        calc |Real.sin (α_f * (x 0 + L / 2))| ^ (m - 1 - 1) ≤ 1 ^ (m - 1 - 1) :=
              pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) _
          _ = 1 := one_pow _
      have h3 : |Real.cos (α_f * (x 0 + L / 2))| ≤ 1 := Real.abs_cos_le_one _
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hm1]
      have hm1_nn : 0 ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hprod : ((m : ℝ) - 1) * |Real.sin (α_f * (x 0 + L / 2))| ^ (m - 1 - 1) *
          (α_f * |Real.cos (α_f * (x 0 + L / 2))|) ≤ ((m : ℝ) - 1) * α_f := by
        have ha := mul_le_mul_of_nonneg_left h2 hm1_nn
        have hb := mul_le_mul_of_nonneg_left h3 hαf_pos.le
        rw [mul_one] at ha hb
        exact mul_le_mul ha hb (by positivity) hm1_nn
      calc |f x - g x| * (((m : ℝ) - 1) * |Real.sin (α_f * (x 0 + L / 2))| ^ (m - 1 - 1) *
              (α_f * |Real.cos (α_f * (x 0 + L / 2))|))
          ≤ (2 * M_a) * (((m : ℝ) - 1) * α_f) :=
            mul_le_mul h1 hprod (by positivity) (by positivity)
        _ = ((m : ℝ) - 1) * (Real.pi / L) * M_a := by dsimp only [α_f]; field_simp [hL.ne']
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  exact ⟨hW_cd, hW_b, hW_db⟩

/-- Subtraction identity linking `boxFourier3D L (W ∘ pdFoldCoord0 L) (-ξ)` to two
`(1 - cos(2 α (x 0 + L / 2)))` modes plus a zero-boundary cosine IBP mode. -/
private lemma norm_boxFourier3D_pdFoldCoord0_le_sub {L : ℝ} (hL : 0 < L)
    {W : R3 → ℝ} (hW : Continuous W) (ξ : R3) (M : ℕ) :
    let ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
    let α₁ : ℝ := ξ 0 / 4
    let α₂ : ℝ := Real.pi * (M : ℝ) / L
    ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤
      ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          ((1 - Real.cos (2 * α₁ * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ +
      ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          ((1 - Real.cos (2 * α₂ * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ +
      ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          (Real.cos ((2 * Real.pi * (M : ℝ) / L) * (x 0 + L / 2)) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ := by
  intro ξ' α₁ α₂
  rw [boxFourier3D_pdFoldCoord0_neg_eq hL hW ξ]
  have hmk_int : ∀ ω : ℝ, IntegrableOn (fun x : R3 => ((W x : ℝ) : ℂ) *
      (Real.cos (ω * (x 0 + L / 2)) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)))
      (boxSetND b3 L) volume := fun ω =>
    integrableOn_boxSetND_of_continuousC b3 L
      (((Complex.continuous_ofReal.comp hW).mul
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
          (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
            continuous_const))))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous))))
  have hmk_1m : ∀ α : ℝ, IntegrableOn (fun x : R3 => ((W x : ℝ) : ℂ) *
      ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) (boxSetND b3 L) volume := fun α =>
    integrableOn_boxSetND_of_continuousC b3 L
      (((Complex.continuous_ofReal.comp hW).mul
        (Complex.continuous_ofReal.comp (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
            continuous_const)))))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous))))
  have hsplit : (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) =
      -(∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          ((1 - Real.cos (2 * α₁ * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) +
      (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          ((1 - Real.cos (2 * α₂ * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) +
      (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          (Real.cos ((2 * Real.pi * (M : ℝ) / L) * (x 0 + L / 2)) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) := by
    let f₁ : R3 → ℂ := fun x => ((W x : ℝ) : ℂ) *
      ((1 - Real.cos (2 * α₁ * (x 0 + L / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))
    let f₂ : R3 → ℂ := fun x => ((W x : ℝ) : ℂ) *
      ((1 - Real.cos (2 * α₂ * (x 0 + L / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))
    let f₃ : R3 → ℂ := fun x => ((W x : ℝ) : ℂ) *
      (Real.cos ((2 * Real.pi * (M : ℝ) / L) * (x 0 + L / 2)) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))
    have hpt : ∀ x : R3, ((W x : ℝ) : ℂ) *
        (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) = (-f₁ x + f₂ x) + f₃ x := fun x => by
      dsimp only [f₁, f₂, f₃]
      have h1 : 2 * α₁ * (x 0 + L / 2) = (ξ 0 / 2) * (x 0 + L / 2) := by dsimp only [α₁]; ring
      have h2 : 2 * α₂ * (x 0 + L / 2) = (2 * Real.pi * (M : ℝ) / L) * (x 0 + L / 2) := by
        dsimp only [α₂]; ring
      rw [h1, h2]; push_cast; ring
    have hi1 : IntegrableOn (fun x => -f₁ x) (boxSetND b3 L) volume := (hmk_1m α₁).neg
    have hi2 : IntegrableOn f₂ (boxSetND b3 L) volume := hmk_1m α₂
    have hi12 : IntegrableOn (fun x => -f₁ x + f₂ x) (boxSetND b3 L) volume := hi1.add hi2
    have hi3 : IntegrableOn f₃ (boxSetND b3 L) volume := hmk_int (2 * Real.pi * (M : ℝ) / L)
    have hcongr : (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) =
        ∫ x in boxSetND b3 L, ((-f₁ x + f₂ x) + f₃ x) :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x
    rw [hcongr, integral_add hi12 hi3, integral_add hi1 hi2, MeasureTheory.integral_neg]
  rw [hsplit]
  have htr1 := norm_add_le
    (-(∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α₁ * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) +
      (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α₂ * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))))
    (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
      (Real.cos ((2 * Real.pi * (M : ℝ) / L) * (x 0 + L / 2)) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)))
  have htr2 := norm_add_le
    (-(∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α₁ * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))))
    (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
      ((1 - Real.cos (2 * α₂ * (x 0 + L / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)))
  rw [norm_neg] at htr2
  linarith

/-! ### Section 4: Headline Theorem 1 — Global Folded Weighted `H⁻¹` Increasing Stability -/

/-- Elementary exponential-vs-polynomial bound: `t⁶ * exp(-t / (4 m)) ≤ 2949120 * m⁶` for
all `t > 0` and `m ≥ 1`. -/
private lemma pdh_rpow_six_mul_exp_neg_div_4m_le {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    t ^ 6 * Real.exp (-t / (4 * (m : ℝ))) ≤ 2949120 * (m : ℝ) ^ 6 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set z : ℝ := t / (4 * (m : ℝ))
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hpow : z ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) ≤ Real.exp z :=
    Real.pow_div_factorial_le_exp z hz_pos.le 6
  have hmul' := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-z)).le
  have hcan' : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hcan'] at hmul'
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hz6 : z ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) = t ^ 6 / (2949120 * (m : ℝ) ^ 6) := by
    rw [hfac]; dsimp only [z]; rw [div_pow, mul_pow]; norm_num; ring
  rw [hz6] at hmul'
  have hneg : -z = -t / (4 * (m : ℝ)) := by dsimp only [z]; ring
  have hden : (0 : ℝ) < 2949120 * (m : ℝ) ^ 6 := by positivity
  rw [hneg, div_mul_eq_mul_div, div_le_one hden] at hmul'
  exact hmul'

private lemma pdh_abs_coord0_le_norm (ξ : R3) : |ξ 0| ≤ ‖ξ‖ := by
  have hsq : |ξ 0| ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  nlinarith [abs_nonneg (ξ 0), norm_nonneg ξ]

private lemma pdh_norm_tan_le (ξ : R3) : ‖(WithLp.toLp 2 ![0, ξ 1, ξ 2] : R3)‖ ≤ ‖ξ‖ := by
  have hsq : ‖(WithLp.toLp 2 ![0, ξ 1, ξ 2] : R3)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    change ‖(0 : ℝ)‖ ^ 2 + ‖ξ 1‖ ^ 2 + ‖ξ 2‖ ^ 2 ≤ ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 + ‖ξ 2‖ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    linarith [sq_nonneg ‖ξ 0‖]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, ξ 1, ξ 2] : R3), norm_nonneg ξ]

private lemma pdh_le_of_sq_le_sq {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by nlinarith

/-- Helper balancing `(R_cut / π)^{3/2} / M_osc` and `1 / R_cut` at `R_cut = (π / L) S^{2/5}`
with `M_osc = ⌊S⌋₊` for any `S ≥ 1`. -/
private lemma pdh_osc_tail_balance {L M_a M_dW S : ℝ} (hL : 0 < L) (_hMa : 0 ≤ M_a)
    (hMdW : 0 ≤ M_dW) (hS1 : 1 ≤ S) :
    let M_osc : ℕ := Nat.floor S
    let R_cut : ℝ := (Real.pi / L) * S ^ (2 / 5 : ℝ)
    (L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
      2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
      (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi +
        2 * M_a * Real.sqrt (L ^ 3) * L / Real.pi) / S ^ (2 / 5 : ℝ) := by
  intro M_osc R_cut
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hM_ge1 : 1 ≤ M_osc := Nat.le_floor (by exact_mod_cast hS1)
  have hM_pos : (0 : ℝ) < (M_osc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge_half : S / 2 ≤ (M_osc : ℝ) := by
    have hlt : S < (M_osc : ℝ) + 1 := Nat.lt_floor_add_one S
    have h1 : (1 : ℝ) ≤ (M_osc : ℝ) := by exact_mod_cast hM_ge1
    linarith
  have hS25_pos : 0 < S ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hS_pos _
  have hR_div : R_cut / Real.pi = L⁻¹ * S ^ (2 / 5 : ℝ) := by
    dsimp only [R_cut]; field_simp [Real.pi_pos.ne', hL.ne']
  have hR32 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) = (L⁻¹) ^ (3 / 2 : ℝ) * S ^ (3 / 5 : ℝ) := by
    rw [hR_div, Real.mul_rpow (inv_pos.mpr hL).le hS25_pos.le, ← Real.rpow_mul hS_pos.le]
    congr 2; norm_num
  have hS35_div : S ^ (3 / 5 : ℝ) / S = 1 / S ^ (2 / 5 : ℝ) := by
    rw [div_eq_div_iff hS_pos.ne' hS25_pos.ne', one_mul, ← Real.rpow_add hS_pos]
    have h1 : (3 / 5 : ℝ) + (2 / 5 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  have hterm1 : (L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
      (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi) / S ^ (2 / 5 : ℝ) := by
    rw [hR32]
    have hden : Real.pi * S ≤ 2 * Real.pi * (M_osc : ℝ) := by
      have := mul_le_mul_of_nonneg_left hM_ge_half (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    have hdiv : L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ)) ≤ L ^ 4 * M_dW / (Real.pi * S) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    calc (L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))) * ((L⁻¹) ^ (3 / 2 : ℝ) * S ^ (3 / 5 : ℝ))
        ≤ (L ^ 4 * M_dW / (Real.pi * S)) * ((L⁻¹) ^ (3 / 2 : ℝ) * S ^ (3 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi) * (S ^ (3 / 5 : ℝ) / S) := by ring
      _ = (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi) * (1 / S ^ (2 / 5 : ℝ)) := by
          rw [hS35_div]
      _ = (L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi) / S ^ (2 / 5 : ℝ) := by ring
  have hterm2 : 2 * M_a * Real.sqrt (L ^ 3) / R_cut =
      (2 * M_a * Real.sqrt (L ^ 3) * L / Real.pi) / S ^ (2 / 5 : ℝ) := by
    dsimp only [R_cut]; field_simp [Real.pi_pos.ne', hL.ne', hS25_pos.ne']
  rw [hterm2, add_div]
  exact add_le_add hterm1 le_rfl

/-- Factored Case 2a evanescent CGO mode estimate (`k < 2 t / D`, `t ≥ A₀ + 1`,
`|α| + ‖ξ'‖ ≤ t / D`) keeping heartbeat usage well below default limits. -/
private lemma pdh_cgo_mode_case2a
    {L M_a k δ α : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_pi : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ' : R3} (hξ'0 : ξ' 0 = 0)
    (hk_lt : k < 2 * Real.log (1 / δ) / (4 * (m : ℝ) * ((m : ℝ) + 2) * L))
    (ht_A₀ :
      (m : ℝ) * (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1)) *
        (1 + 2 / (4 * (m : ℝ) * ((m : ℝ) + 2) * L)) ^ 2 * (2949120 * (m : ℝ) ^ 6) + 1 ≤
      Real.log (1 / δ))
    (hle : |α| + ‖ξ'‖ ≤ Real.log (1 / δ) / (4 * (m : ℝ) * ((m : ℝ) + 2) * L)) :
    let D : ℝ := 4 * (m : ℝ) * ((m : ℝ) + 2) * L
    let t : ℝ := Real.log (1 / δ)
    let K_cgo : ℝ := (2 : ℝ) ^ (2 * m + 2) / (m.factorial : ℝ) *
      (Real.sqrt (L ^ 3) + L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1))
    let W : R3 → ℝ := fun x =>
      (a m x - b m x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) ^ (m - 1)
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ ≤
      K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) := by
  intro D t K_cgo W
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hGC_nn : 0 ≤ helmGreenPolyCoeff L := helmGreenPolyCoeff_nonneg L
  have hEC_nn : 0 ≤ helmErrPolyCoeff L M_a N := helmErrPolyCoeff_nonneg hMa N
  set c_r : ℝ := 4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1)
  have hcr_nn : 0 ≤ c_r := by dsimp only [c_r]; positivity
  set A₀ : ℝ := (m : ℝ) * c_r * (1 + 2 / D) ^ 2 * (2949120 * (m : ℝ) ^ 6)
  have ht_ge1 : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  set ε : ℝ := Real.exp (-t / (2 * (m : ℝ)))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hδ_eq : δ = Real.exp (-t) := by
    dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
  have h1k_le : 1 + k ≤ (1 + 2 / D) * t := by
    have h1 : (1 + 2 / D) * t = t + 2 * t / D := by ring
    linarith only [ht_ge1, hk_lt, h1]
  have h1k_sq : (1 + k) ^ 2 ≤ (1 + 2 / D) ^ 2 * t ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith only [hk.1]) h1k_le 2
    rwa [mul_pow] at h1
  have h1k_sq3 : (1 + k) ^ 2 ≤ (3 + 6 / D) ^ 2 * t ^ 2 := by
    have h26 : 2 / D ≤ 6 / D := div_le_div_of_nonneg_right (by norm_num) hD_pos.le
    have h3 : (1 + 2 / D) ^ 2 ≤ (3 + 6 / D) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h26]) 2
    exact h1k_sq.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg t))
  have hsmall : ε * (m : ℝ) * Real.exp (L * (|α| + ‖ξ'‖)) ≤ helmPolyRadius L M_a N k := by
    have hB_le : Real.exp (L * (|α| + ‖ξ'‖)) ≤ Real.exp (t / (4 * (m : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : L * (|α| + ‖ξ'‖) ≤ L * (t / D) := mul_le_mul_of_nonneg_left hle hL.le
      have h2 : L * (t / D) = t / (4 * (m : ℝ) * ((m : ℝ) + 2)) := by
        dsimp only [D]; field_simp [hL.ne', hm_pos.ne']
      have h3 : t / (4 * (m : ℝ) * ((m : ℝ) + 2)) ≤ t / (4 * (m : ℝ)) :=
        div_le_div_of_nonneg_left ht_pos.le (by positivity) (by
          have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
          simpa using mul_le_mul_of_nonneg_left hm2_ge1 (by positivity : 0 ≤ 4 * (m : ℝ)))
      linarith only [h1, h2, h3]
    have hεB : ε * Real.exp (L * (|α| + ‖ξ'‖)) ≤ Real.exp (-t / (4 * (m : ℝ))) := by
      calc ε * Real.exp (L * (|α| + ‖ξ'‖))
          ≤ Real.exp (-t / (2 * (m : ℝ))) * Real.exp (t / (4 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hB_le hε_pos.le
        _ = Real.exp (-t / (4 * (m : ℝ))) := by
            rw [← Real.exp_add]; congr 1; field_simp [hm_pos.ne']; ring
    have ht2_exp : t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) ≤ (2949120 * (m : ℝ) ^ 6) / t := by
      rw [le_div_iff₀ ht_pos]
      have ht3_le6 : t ^ 2 * t ≤ t ^ 6 := by
        have h := pow_le_pow_right₀ ht_ge1 (by norm_num : 3 ≤ 6)
        have hrew : t ^ 2 * t = t ^ 3 := by ring
        linarith only [h, hrew]
      have h1 := mul_le_mul_of_nonneg_right ht3_le6 (Real.exp_pos (-t / (4 * (m : ℝ)))).le
      have h2 := pdh_rpow_six_mul_exp_neg_div_4m_le ht_pos hm_pos_nat
      have hrew2 : t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) * t =
          t ^ 2 * t * Real.exp (-t / (4 * (m : ℝ))) := by ring
      linarith only [h1, h2, hrew2]
    have hRk_pos := helmPolyRadius_pos (L := L) hMa hk.1.le N
    have hRinv := helmPolyRadius_inv_le_poly hL hMa hk.1.le N
    have hprod1 : (helmPolyRadius L M_a N k)⁻¹ *
        (ε * (m : ℝ) * Real.exp (L * (|α| + ‖ξ'‖))) ≤ 1 := by
      have h1 : (helmPolyRadius L M_a N k)⁻¹ ≤ c_r * ((1 + 2 / D) ^ 2 * t ^ 2) :=
        hRinv.trans (mul_le_mul_of_nonneg_left h1k_sq hcr_nn)
      have h2 : ε * (m : ℝ) * Real.exp (L * (|α| + ‖ξ'‖)) ≤
          (m : ℝ) * Real.exp (-t / (4 * (m : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hεB hm_pos.le
        have hrew : ε * (m : ℝ) * Real.exp (L * (|α| + ‖ξ'‖)) =
            (m : ℝ) * (ε * Real.exp (L * (|α| + ‖ξ'‖))) := by ring
        linarith only [this, hrew]
      calc (helmPolyRadius L M_a N k)⁻¹ * (ε * (m : ℝ) * Real.exp (L * (|α| + ‖ξ'‖)))
          ≤ (c_r * ((1 + 2 / D) ^ 2 * t ^ 2)) * ((m : ℝ) * Real.exp (-t / (4 * (m : ℝ)))) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (m : ℝ) * c_r * (1 + 2 / D) ^ 2 * (t ^ 2 * Real.exp (-t / (4 * (m : ℝ)))) := by ring
        _ ≤ (m : ℝ) * c_r * (1 + 2 / D) ^ 2 * ((2949120 * (m : ℝ) ^ 6) / t) :=
            mul_le_mul_of_nonneg_left ht2_exp (by positivity)
        _ = A₀ / t := by dsimp only [A₀]; ring
        _ ≤ 1 := by rw [div_le_one ht_pos]; linarith only [ht_A₀]
    have h2 := mul_le_mul_of_nonneg_left hprod1 hRk_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hRk_pos.ne', one_mul, mul_one] at h2
    exact h2
  have hfb := pdHelm_one_sub_cos_cgo_bound hL hk hk_pi hMa hε_pos hδ_pos.le hm2 hmN ha_c hb_c
    ha_b hb_b hagree hDtN hξ'0 hsmall
  dsimp only at hfb
  set B : ℝ := Real.exp (L * (|α| + ‖ξ'‖))
  have hB_pow : B ^ (m + 2) ≤ Real.exp (t / (4 * (m : ℝ))) := by
    dsimp only [B]; rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1 : L * (|α| + ‖ξ'‖) ≤ L * (t / D) := mul_le_mul_of_nonneg_left hle hL.le
    have h2 : ((m + 2 : ℕ) : ℝ) * (L * (t / D)) = t / (4 * (m : ℝ)) := by
      push_cast; dsimp only [D]; field_simp [hL.ne', hm_pos.ne',
        (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
    linarith only [h2, h3]
  have hB_le4 : B ≤ Real.exp (t / 4) := by
    dsimp only [B]; refine Real.exp_le_exp.mpr ?_
    have h1 : L * (|α| + ‖ξ'‖) ≤ L * (t / D) := mul_le_mul_of_nonneg_left hle hL.le
    have h2 : L * (t / D) = t / (4 * (m : ℝ) * ((m : ℝ) + 2)) := by
      dsimp only [D]; field_simp [hL.ne', hm_pos.ne']
    have h3 : t / (4 * (m : ℝ) * ((m : ℝ) + 2)) ≤ t / 4 :=
      div_le_div_of_nonneg_left ht_pos.le (by norm_num) (by
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
        have hprod : (1 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 2) := by
          simpa using mul_le_mul hm_ge1 hm2_ge1 zero_le_one (by positivity)
        linarith only [hprod])
    linarith only [h1, h2, h3]
  have hδε : δ / ε ^ m = Real.exp (-t / 2) := by
    rw [hδ_eq]; dsimp only [ε]; rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; field_simp [hm_pos.ne']; ring
  have hδεB : (δ / ε ^ m) * B ≤ Real.exp (-t / (4 * (m : ℝ))) := by
    calc (δ / ε ^ m) * B
        ≤ Real.exp (-t / 2) * Real.exp (t / 4) := by
          rw [hδε]; exact mul_le_mul_of_nonneg_left hB_le4 (Real.exp_pos _).le
      _ = Real.exp (-t / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-t / (4 * (m : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : t / (4 * (m : ℝ)) ≤ t / 4 :=
            div_le_div_of_nonneg_left ht_pos.le (by norm_num) (by
              have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
              linarith only [hm2r])
          rw [neg_div, neg_div]; linarith only [h1]
  have hBε : B ^ (m + 2) * ε ≤ Real.exp (-t / (4 * (m : ℝ))) := by
    calc B ^ (m + 2) * ε
        ≤ Real.exp (t / (4 * (m : ℝ))) * Real.exp (-t / (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hB_pow hε_pos.le
      _ = Real.exp (-t / (4 * (m : ℝ))) := by
          rw [← Real.exp_add]; congr 1; field_simp [hm_pos.ne']; ring
  have hlin_le : 1 + 2 * (1 + k + |α| + ‖ξ'‖) ≤ (3 + 6 / D) ^ 2 * t ^ 2 := by
    have h1 : 1 + 2 * (1 + k + |α| + ‖ξ'‖) ≤ (3 + 6 / D) * t := by
      have h2 : (3 + 6 / D) * t = 3 * t + 6 * t / D := by ring
      have h3 : 2 * (t / D) = 2 * t / D := by ring
      have h4 : 2 * (2 * t / D) = 4 * t / D := by ring
      have h5 : 4 * t / D + 2 * t / D = 6 * t / D := by ring
      have h6 : 1 + 2 * (1 + k + |α| + ‖ξ'‖) = 3 + 2 * k + 2 * (|α| + ‖ξ'‖) := by ring
      linarith only [ht_ge1, hk_lt, hle, h2, h3, h4, h5, h6]
    have hge1 : 1 ≤ (3 + 6 / D) * t := by
      have h3 : (1 : ℝ) ≤ 3 + 6 / D := by
        linarith only [div_pos (by norm_num : (0 : ℝ) < 6) hD_pos]
      simpa using mul_le_mul h3 ht_ge1 zero_le_one (by positivity)
    have hsq : (3 + 6 / D) * t ≤ ((3 + 6 / D) * t) ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ (3 + 6 / D) * t)
    rw [mul_pow] at hsq
    exact h1.trans hsq
  have hterm1 : ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
        (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k + |α| + ‖ξ'‖)) * B)) ≤
      ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
        ((3 + 6 / D) ^ 2 * t ^ 2) * Real.exp (-t / (4 * (m : ℝ))) := by
    have hrew : ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
          (δ * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k + |α| + ‖ξ'‖)) * B)) =
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
          ((1 + 2 * (1 + k + |α| + ‖ξ'‖)) * ((δ / ε ^ m) * B)) := by ring
    rw [hrew]
    calc ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
          ((1 + 2 * (1 + k + |α| + ‖ξ'‖)) * ((δ / ε ^ m) * B))
        ≤ ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
            (((3 + 6 / D) ^ 2 * t ^ 2) * Real.exp (-t / (4 * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hlin_le hδεB (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have hterm2 : ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
        (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε ≤
      ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
        (L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
        ((3 + 6 / D) ^ 2 * t ^ 2) * Real.exp (-t / (4 * (m : ℝ))) := by
    have hErr : helmErrConst L M_a N k ≤
        helmErrPolyCoeff L M_a N * ((3 + 6 / D) ^ 2 * t ^ 2) :=
      (helmErrConst_le_poly hL hMa hk.1.le N).trans
        (mul_le_mul_of_nonneg_left h1k_sq3 hEC_nn)
    have hrew : L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) * ε =
        L ^ 3 * (2 * (m : ℝ)) ^ (m + 1) * (helmErrConst L M_a N k * (B ^ (m + 2) * ε)) := by
      rw [mul_pow]; ring
    calc ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε
        = ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (L ^ 3 * (2 * (m : ℝ)) ^ (m + 1)) *
            (helmErrConst L M_a N k * (B ^ (m + 2) * ε)) := by rw [mul_assoc, hrew]; ring
      _ ≤ ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (L ^ 3 * (2 * (m : ℝ)) ^ (m + 1)) *
            ((helmErrPolyCoeff L M_a N * ((3 + 6 / D) ^ 2 * t ^ 2)) *
              Real.exp (-t / (4 * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hErr hBε (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have hpow2 : (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  have hfac : (2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ m / (m.factorial : ℝ)) =
      (2 : ℝ) ^ (2 * m + 2) / (m.factorial : ℝ) := by rw [← mul_div_assoc, hpow2]
  have hsum_eq : (2 : ℝ) ^ (m + 2) *
      (((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
          ((3 + 6 / D) ^ 2 * t ^ 2) * Real.exp (-t / (4 * (m : ℝ))) +
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
          ((3 + 6 / D) ^ 2 * t ^ 2) * Real.exp (-t / (4 * (m : ℝ)))) =
      K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) := by
    dsimp only [K_cgo]
    calc _ = ((2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ m / (m.factorial : ℝ))) *
          (Real.sqrt (L ^ 3) + L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
          (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) := by ring
      _ = _ := by rw [hfac]
  exact hfb.trans
    ((mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)).trans_eq hsum_eq)

/-- **HEADLINE THEOREM 1 (Global Folded Weighted `H⁻¹(Q_L)` Uniform-in-`k` Wavenumber-Increasing
Stability from Local Partial-Data `Γ × Γ` Nonlinear Helmholtz DtN Measurements in 3D):**
For ANY cube side `L > 0`, bounds `M_a, M_da ≥ 0`, polynomial degree `N ≥ 2`, and Taylor order
`2 ≤ m ≤ N`, there exist **explicit `k`-independent and `δ`-independent constants `C₁, C₂ ≥ 0`**
such that for **EVERY** spectral-gap wavenumber `k ≥ 2 π / L`, **EVERY** noise level
`0 < δ ≤ 1 / 4`, **EVERY** pair of `C¹` polynomial nonlinearities `a, b` agreeing below order `m`
with `|a_j|, |b_j| ≤ M_a` and `|∂₀ a_m|, |∂₀ b_m| ≤ M_da`, and **EVERY** `C²` test `φ` supported
in `Q_L`, if the realizable weak `H¹` nonlinear Helmholtz DtN maps satisfy the local partial-data
`Γ × Γ` bound `|Λ_{a,k}(g, h) - Λ_{b,k}(g, h)| ≤ δ ‖h‖_{H¹}` ONLY on traces `g` and tests `h`
vanishing identically on the inaccessible face `Γ₀ = {x 0 = -L / 2}`, then writing
`W(x) = (a_m(x) - b_m(x)) * sin((π / (2 L)) (x_0 + L / 2))^{m - 1}` and `D = 4 m (m + 2) L`:
$$\left|\int_{Q_L} W(\mathrm{pdFoldCoord0}_L(z))\,\varphi(z)\,dz\right| \le
  \left(C_1 (1 + k)^4 \delta^{\frac{1}{m+1}} +
    \frac{C_2}{(k + \log(1/\delta) / D)^{2/5}}\right) \|\varphi\|_{H^1(Q_L)}.$$ -/
theorem partialData_nonlinear_helmholtz_folded_increasing_stability_3D
    {L M_a M_da : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    let D : ℝ := 4 * (m : ℝ) * ((m : ℝ) + 2) * L
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (_hk_ge : 2 * Real.pi / L ≤ k)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 4)
        {a b : ℕ → R3 → ℝ}
        (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
        (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
        (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
        (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
        (_ha_cd : ContDiff ℝ 1 (a m)) (_hb_cd : ContDiff ℝ 1 (b m))
        (_ha_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (a m) x| ≤ M_da)
        (_hb_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (b m) x| ≤ M_da)
        (_hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
          (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
          |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
            weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
        (_hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0),
        let W : R3 → ℝ := fun x =>
          (a m x - b m x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) ^ (m - 1)
        |∫ z in boxSetND b3 L, W (pdFoldCoord0 L z) * φ z| ≤
          (C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) +
            C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ)) *
          ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro D
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hEC_nn : 0 ≤ helmErrPolyCoeff L M_a N := helmErrPolyCoeff_nonneg hMa N
  have hLF_nn : 0 ≤ pdHelmLowFreqConst L M_a N m := pdHelmLowFreqConst_nonneg hL hMa N m
  set M_dW : ℝ := 2 * M_da + ((m : ℝ) - 1) * (Real.pi / L) * M_a
  have hMdW_nn : 0 ≤ M_dW := by
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    dsimp only [M_dW]; positivity
  set c_r : ℝ := 4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1)
  set A₀ : ℝ := (m : ℝ) * c_r * (1 + 2 / D) ^ 2 * (2949120 * (m : ℝ) ^ 6)
  set t₀ : ℝ := max 1 (max (2 * Real.pi * D / L) (A₀ + 1))
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge1
  set K_cgo : ℝ := (2 : ℝ) ^ (2 * m + 2) / (m.factorial : ℝ) *
    (Real.sqrt (L ^ 3) + L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1))
  have hKcgo_nn : 0 ≤ K_cgo := by dsimp only [K_cgo]; positivity
  set C_bal : ℝ := L ^ 4 * M_dW * (L⁻¹) ^ (3 / 2 : ℝ) / Real.pi +
    2 * M_a * Real.sqrt (L ^ 3) * L / Real.pi
  have hCbal_nn : 0 ≤ C_bal := by dsimp only [C_bal]; positivity
  set C_cgo_eff : ℝ := 2 * K_cgo * (3 + 6 / D) ^ 2 * (1 / D) ^ (3 / 2 : ℝ) *
    (2949120 * (m : ℝ) ^ 6) * (L / (2 * Real.pi * D))
  have hCcgo_nn : 0 ≤ C_cgo_eff := by dsimp only [C_cgo_eff]; positivity
  set C₁ : ℝ := 2 * pdHelmLowFreqConst L M_a N m
  set C₂ : ℝ := max
    ((C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ))
    (2 * M_a * Real.sqrt (L ^ 3) * (3 * t₀ / D) ^ (2 / 5 : ℝ))
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, ?_⟩
  intro k δ hk hk_ge hδ_pos hδ_le a b ha_c hb_c ha_b hb_b ha_cd hb_cd ha_db hb_db hagree hDtN
    φ hφ hφ_supp W
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hk_pi : Real.pi / L ≤ k := by
    have : Real.pi / L ≤ 2 * Real.pi / L :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hL.le
    linarith
  obtain ⟨hW_cd, hW_b, hW_db⟩ := pdHelm_weighted_diff_c1_and_deriv hL hMa hMda hm2 ha_cd hb_cd
    (ha_b m hm_mem) (hb_b m hm_mem) ha_db hb_db
  have hW_fold_cont : Continuous (fun z => W (pdFoldCoord0 L z)) :=
    hW_cd.continuous.comp (continuous_pdFoldCoord0 L)
  have hW_fold_bd : ∀ z ∈ closedBox3 L, |W (pdFoldCoord0 L z)| ≤ 2 * M_a := fun z hz =>
    hW_b _ (pdFoldCoord0_mem_closedBox3 hz)
  set t : ℝ := Real.log (1 / δ)
  have ht_ge1 : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hden_pos : 0 < k + t / D := by have := hk.1; positivity
  have hden25_pos : 0 < (k + t / D) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hden_pos _
  have hHolder_nn : 0 ≤ C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) := by
    have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 1)); positivity
  have hφ_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  by_cases hregime : t / D ≤ k / 2
  · -- **CASE 1 (High-`k` Regime `t / D ≤ k / 2`):** BOTH `α₁` and `α₂` stay inside Regime A!
    set S : ℝ := L * k / (2 * Real.pi)
    have hS1 : 1 ≤ S := by
      dsimp only [S]; rw [one_le_div (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h1 := mul_le_mul_of_nonneg_left hk_ge hL.le
      have h2 : L * (2 * Real.pi / L) = 2 * Real.pi := by field_simp [hL.ne']
      linarith
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    set M_osc : ℕ := Nat.floor S
    have hM_ge1 : 1 ≤ M_osc := Nat.le_floor (by exact_mod_cast hS1)
    have hM_le_S : (M_osc : ℝ) ≤ S := Nat.floor_le hS_pos.le
    set R_cut : ℝ := (Real.pi / L) * S ^ (2 / 5 : ℝ)
    have hR_pos : 0 < R_cut := by dsimp only [R_cut]; positivity
    have hS25_le_S : S ^ (2 / 5 : ℝ) ≤ S := by
      have h := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h
    have hR_le_k2 : R_cut ≤ k / 2 := by
      have h1 : (Real.pi / L) * S = k / 2 := by
        dsimp only [S]; field_simp [Real.pi_pos.ne', hL.ne']
      calc R_cut = (Real.pi / L) * S ^ (2 / 5 : ℝ) := rfl
        _ ≤ (Real.pi / L) * S := mul_le_mul_of_nonneg_left hS25_le_S (by positivity)
        _ = k / 2 := h1
    set ε_R : ℝ := 2 * pdHelmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1)) +
      L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))
    have hε_R_nn : 0 ≤ ε_R := by
      have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 1))
      have : (0 : ℝ) < (M_osc : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [ε_R]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
      set ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
      have hξ'0 : ξ' 0 = 0 := rfl
      have hξ'_norm : ‖ξ'‖ ≤ ‖ξ‖ := pdh_norm_tan_le ξ
      have hξ'_le : ‖ξ'‖ ≤ k / 2 := (hξ'_norm.trans hξ).trans hR_le_k2
      have hα1_le : |ξ 0 / 4| ≤ k / 2 := by
        have h0_le : |ξ 0| ≤ ‖ξ‖ := pdh_abs_coord0_le_norm ξ
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [h0_le.trans (hξ.trans hR_le_k2)]
      have hα2_le : |Real.pi * (M_osc : ℝ) / L| ≤ k / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : Real.pi * S / L = k / 2 := by
          dsimp only [S]; field_simp [Real.pi_pos.ne', hL.ne']
        have h2 : Real.pi * (M_osc : ℝ) / L ≤ Real.pi * S / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_S Real.pi_pos.le) hL.le
        linarith
      have hsub := norm_boxFourier3D_pdFoldCoord0_le_sub hL hW_cd.continuous ξ M_osc
      have hb1 := pdHelm_one_sub_cos_holder_low_freq hL hk hk_pi hMa hδ_pos hm2 hmN ha_c hb_c ha_b
        hb_b hagree hDtN hξ'0 hα1_le hξ'_le
      have hb2 := pdHelm_one_sub_cos_holder_low_freq hL hk hk_pi hMa hδ_pos hm2 hmN ha_c hb_c ha_b
        hb_b hagree hDtN hξ'0 hα2_le hξ'_le
      have hibp := pdBoxIntegral_mul_cos_two_pi_m_le hL hMdW_nn hW_cd hW_db hξ'0 hM_ge1
      dsimp only at hsub hb1 hb2
      have hsum_le : ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤
          pdHelmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1)) +
          pdHelmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1)) +
          L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ)) := by linarith
      exact hsum_le.trans_eq (by dsimp only [ε_R]; ring)
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
      hR_pos hε_R_nn hW_fold_cont hW_fold_bd hlow hφ hφ_supp
    have hRpi_le : R_cut / Real.pi ≤ 1 + k := by
      have h1 : R_cut / Real.pi ≤ (k / 2) / Real.pi :=
        div_le_div_of_nonneg_right hR_le_k2 Real.pi_pos.le
      have h2 : (k / 2) / Real.pi ≤ k := by
        rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        simpa using mul_le_mul_of_nonneg_left h2pi hk.1.le
      linarith
    have hRpi32_le : (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ (1 + k) ^ 2 := by
      have h1 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hRpi_le (by norm_num)
      have h2 : (1 + k) ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hk.1]) (by norm_num)
      rw [Real.rpow_two] at h2
      exact h1.trans h2
    have hnoise_term : (2 * pdHelmLowFreqConst L M_a N m * (1 + k) ^ 2 *
          δ ^ (1 / ((m : ℝ) + 1))) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
        C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hRpi32_le
        (by have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 1)); positivity :
          0 ≤ 2 * pdHelmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1)))
      exact h1.trans_eq (by dsimp only [C₁]; ring)
    have hbal := pdh_osc_tail_balance hL hMa hMdW_nn hS1
    have hden_le : k + t / D ≤ (6 * Real.pi / L) * S := by
      have h1 : (6 * Real.pi / L) * S = 3 * k := by
        dsimp only [S]; field_simp [Real.pi_pos.ne', hL.ne']; ring
      linarith [hk.1]
    have hS25_inv : 1 / S ^ (2 / 5 : ℝ) ≤
        (6 * Real.pi / L) ^ (2 / 5 : ℝ) / (k + t / D) ^ (2 / 5 : ℝ) := by
      have hrp := Real.rpow_le_rpow hden_pos.le hden_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [Real.mul_rpow (by positivity) hS_pos.le] at hrp
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hS_pos _) hden25_pos, one_mul]
      linarith
    have hasymp : C_bal / S ^ (2 / 5 : ℝ) ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
      have h1 : C_bal / S ^ (2 / 5 : ℝ) = C_bal * (1 / S ^ (2 / 5 : ℝ)) := by ring
      have h2 : C_bal ≤ C_bal + C_cgo_eff := by linarith
      have h3 : (C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ) ≤ C₂ := le_max_left _ _
      rw [h1]
      calc C_bal * (1 / S ^ (2 / 5 : ℝ))
          ≤ C_bal * ((6 * Real.pi / L) ^ (2 / 5 : ℝ) / (k + t / D) ^ (2 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hS25_inv hCbal_nn
        _ = (C_bal * (6 * Real.pi / L) ^ (2 / 5 : ℝ)) / (k + t / D) ^ (2 / 5 : ℝ) := by ring
        _ ≤ ((C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ)) / (k + t / D) ^ (2 / 5 : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2 (by positivity)) hden25_pos.le
        _ ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) :=
            div_le_div_of_nonneg_right h3 hden25_pos.le
    have hcoeff : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
        C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) + C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
      dsimp only [ε_R]; rw [add_mul, add_assoc]
      exact add_le_add hnoise_term (hbal.trans hasymp)
    exact hstab.trans (mul_le_mul_of_nonneg_right hcoeff hφ_nn)
  · -- **CASE 2 (Low-Noise Regime `k / 2 < t / D`):** `k < 2 t / D` and `k + t / D < 3 t / D`!
    push Not at hregime
    have hk_lt : k < 2 * t / D := by linarith only [hregime, show 2 * (t / D) = 2 * t / D by ring]
    by_cases ht_big : t₀ ≤ t
    · -- **Subcase 2a (`t ≥ t₀`):** Regime B with `k`-FREE evanescent exponent `η_ev ≤ |α| + ‖ξ'‖`!
      have ht_2pi : 2 * Real.pi * D / L ≤ t :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ht_big)
      have ht_A₀ : A₀ + 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht_big)
      set S_t : ℝ := (L / (2 * Real.pi)) * (t / D)
      have hSt1 : 1 ≤ S_t := by
        dsimp only [S_t]
        have h1 : 1 = (L / (2 * Real.pi)) * ((2 * Real.pi * D / L) / D) := by
          field_simp [hL.ne', Real.pi_pos.ne', hD_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ht_2pi hD_pos.le) (by positivity)
      have hSt_pos : 0 < S_t := lt_of_lt_of_le zero_lt_one hSt1
      set M_osc : ℕ := Nat.floor S_t
      have hM_ge1 : 1 ≤ M_osc := Nat.le_floor (by exact_mod_cast hSt1)
      have hM_le_St : (M_osc : ℝ) ≤ S_t := Nat.floor_le hSt_pos.le
      set R_cut : ℝ := (Real.pi / L) * S_t ^ (2 / 5 : ℝ)
      have hR_pos : 0 < R_cut := by dsimp only [R_cut]; positivity
      have hSt25_le_St : S_t ^ (2 / 5 : ℝ) ≤ S_t := by
        have h := Real.rpow_le_rpow_of_exponent_le hSt1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have hR_le_t2D : R_cut ≤ t / (2 * D) := by
        have h1 : (Real.pi / L) * S_t = t / (2 * D) := by
          dsimp only [S_t]; field_simp [Real.pi_pos.ne', hL.ne', hD_pos.ne']
        calc R_cut = (Real.pi / L) * S_t ^ (2 / 5 : ℝ) := rfl
          _ ≤ (Real.pi / L) * S_t := mul_le_mul_of_nonneg_left hSt25_le_St (by positivity)
          _ = t / (2 * D) := h1
      have hcgo_mode : ∀ (α : ℝ) (ξ' : R3), ξ' 0 = 0 → |α| + ‖ξ'‖ ≤ t / D →
          ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
              ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ ≤
            K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) :=
        fun α ξ' hξ'0 hle => pdh_cgo_mode_case2a hL hk hk_pi hMa hδ_pos hδ_le hm2 hmN ha_c hb_c
          ha_b hb_b hagree hDtN hξ'0 hk_lt ht_A₀ hle
      set ε_R : ℝ := 2 * K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) +
        L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ))
      have hε_R_nn : 0 ≤ ε_R := by
        have : (0 : ℝ) < (M_osc : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [ε_R]; positivity
      have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
          ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
        set ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
        have hξ'0 : ξ' 0 = 0 := rfl
        have hξ'_norm : ‖ξ'‖ ≤ ‖ξ‖ := pdh_norm_tan_le ξ
        have hξ'_le : ‖ξ'‖ ≤ t / (2 * D) := (hξ'_norm.trans hξ).trans hR_le_t2D
        have hα1_sum : |ξ 0 / 4| + ‖ξ'‖ ≤ t / D := by
          have h0_le : |ξ 0| ≤ ‖ξ‖ := pdh_abs_coord0_le_norm ξ
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h1 : |ξ 0| ≤ t / (2 * D) := h0_le.trans (hξ.trans hR_le_t2D)
          have htd_nn : 0 ≤ t / D := div_nonneg ht_pos.le hD_pos.le
          have hhalf : t / (2 * D) = (t / D) / 2 := by rw [div_div, mul_comm D 2]
          linarith only [h1, hξ'_le, htd_nn, hhalf]
        have hα2_sum : |Real.pi * (M_osc : ℝ) / L| + ‖ξ'‖ ≤ t / D := by
          rw [abs_of_nonneg (by positivity)]
          have h1 : Real.pi * S_t / L = t / (2 * D) := by
            dsimp only [S_t]; field_simp [Real.pi_pos.ne', hL.ne', hD_pos.ne']
          have h2 : Real.pi * (M_osc : ℝ) / L ≤ Real.pi * S_t / L :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_St Real.pi_pos.le) hL.le
          have hhalf : t / (2 * D) = (t / D) / 2 := by rw [div_div, mul_comm D 2]
          linarith only [h1, h2, hξ'_le, hhalf]
        have hsub := norm_boxFourier3D_pdFoldCoord0_le_sub hL hW_cd.continuous ξ M_osc
        have hb1 := hcgo_mode (ξ 0 / 4) ξ' hξ'0 hα1_sum
        have hb2 := hcgo_mode (Real.pi * (M_osc : ℝ) / L) ξ' hξ'0 hα2_sum
        have hibp := pdBoxIntegral_mul_cos_two_pi_m_le hL hMdW_nn hW_cd hW_db hξ'0 hM_ge1
        dsimp only at hsub
        have hsum_le : ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤
            K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) +
            K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) +
            L ^ 4 * M_dW / (2 * Real.pi * (M_osc : ℝ)) := by linarith only [hsub, hb1, hb2, hibp]
        exact hsum_le.trans_eq (by dsimp only [ε_R]; ring)
      have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
        hR_pos hε_R_nn hW_fold_cont hW_fold_bd hlow hφ hφ_supp
      have hRpi_le : R_cut / Real.pi ≤ (1 / D) * t := by
        have h1 : R_cut / Real.pi ≤ (t / (2 * D)) / Real.pi :=
          div_le_div_of_nonneg_right hR_le_t2D Real.pi_pos.le
        have h2 : (t / (2 * D)) / Real.pi ≤ (1 / D) * t := by
          rw [div_div, one_div_mul_eq_div,
            div_le_div_iff₀ (mul_pos (mul_pos zero_lt_two hD_pos) Real.pi_pos) hD_pos]
          have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
          have hmul := mul_le_mul_of_nonneg_left h2pi (mul_pos ht_pos hD_pos).le
          have hrew : t * D * (2 * Real.pi) = t * (2 * D * Real.pi) := by ring
          linarith only [hmul, hrew]
        exact h1.trans h2
      have hRpi32_le : (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ (1 / D) ^ (3 / 2 : ℝ) * t ^ 2 := by
        have h1 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ ((1 / D) * t) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hRpi_le (by norm_num)
        rw [Real.mul_rpow (by positivity) ht_pos.le] at h1
        have h2 : t ^ (3 / 2 : ℝ) ≤ t ^ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
          rwa [Real.rpow_two] at this
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have ht4_exp : t ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) ≤
          (2949120 * (m : ℝ) ^ 6) / t := by
        rw [le_div_iff₀ ht_pos]
        have ht5_le6 : t ^ 2 * t ^ 2 * t ≤ t ^ 6 := by
          have h := pow_le_pow_right₀ ht_ge1 (by norm_num : 5 ≤ 6)
          have hrew : t ^ 2 * t ^ 2 * t = t ^ 5 := by ring
          linarith only [h, hrew]
        have h1 := mul_le_mul_of_nonneg_right ht5_le6 (Real.exp_pos (-t / (4 * (m : ℝ)))).le
        have h2 := pdh_rpow_six_mul_exp_neg_div_4m_le ht_pos hm_pos_nat
        have hrew2 : t ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ))) * t =
            t ^ 2 * t ^ 2 * t * Real.exp (-t / (4 * (m : ℝ))) := by ring
        linarith only [h1, h2, hrew2]
      have ht_inv_St : 1 / t ≤ (L / (2 * Real.pi * D)) / S_t ^ (2 / 5 : ℝ) := by
        have h1 : 1 / t = (L / (2 * Real.pi * D)) / S_t := by
          dsimp only [S_t]; field_simp [hL.ne', Real.pi_pos.ne', hD_pos.ne', ht_pos.ne']
        rw [h1]
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hSt_pos _) hSt25_le_St
      have hcgo_term : (2 * K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ)))) *
            (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤ C_cgo_eff / S_t ^ (2 / 5 : ℝ) := by
        calc (2 * K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ)))) *
              (R_cut / Real.pi) ^ (3 / 2 : ℝ)
            ≤ (2 * K_cgo * (3 + 6 / D) ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ)))) *
                ((1 / D) ^ (3 / 2 : ℝ) * t ^ 2) :=
              mul_le_mul_of_nonneg_left hRpi32_le (by positivity)
          _ = (2 * K_cgo * (3 + 6 / D) ^ 2 * (1 / D) ^ (3 / 2 : ℝ)) *
                (t ^ 2 * t ^ 2 * Real.exp (-t / (4 * (m : ℝ)))) := by ring
          _ ≤ (2 * K_cgo * (3 + 6 / D) ^ 2 * (1 / D) ^ (3 / 2 : ℝ)) *
                ((2949120 * (m : ℝ) ^ 6) / t) :=
              mul_le_mul_of_nonneg_left ht4_exp (by positivity)
          _ = (2 * K_cgo * (3 + 6 / D) ^ 2 * (1 / D) ^ (3 / 2 : ℝ) *
                (2949120 * (m : ℝ) ^ 6)) * (1 / t) := by ring
          _ ≤ (2 * K_cgo * (3 + 6 / D) ^ 2 * (1 / D) ^ (3 / 2 : ℝ) *
                (2949120 * (m : ℝ) ^ 6)) * ((L / (2 * Real.pi * D)) / S_t ^ (2 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left ht_inv_St (by positivity)
          _ = C_cgo_eff / S_t ^ (2 / 5 : ℝ) := by dsimp only [C_cgo_eff]; ring
      have hbal := pdh_osc_tail_balance hL hMa hMdW_nn hSt1
      have hden_le : k + t / D ≤ (6 * Real.pi / L) * S_t := by
        have h1 : (6 * Real.pi / L) * S_t = 3 * t / D := by
          dsimp only [S_t]; field_simp [Real.pi_pos.ne', hL.ne', hD_pos.ne']; ring
        have h2 : 2 * t / D + t / D = 3 * t / D := by ring
        linarith only [hk_lt, h1, h2]
      have hSt25_inv : 1 / S_t ^ (2 / 5 : ℝ) ≤
          (6 * Real.pi / L) ^ (2 / 5 : ℝ) / (k + t / D) ^ (2 / 5 : ℝ) := by
        have hrp := Real.rpow_le_rpow hden_pos.le hden_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
        rw [Real.mul_rpow (by positivity) hSt_pos.le] at hrp
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hSt_pos _) hden25_pos, one_mul]
        linarith only [hrp]
      have hcomb : (C_cgo_eff + C_bal) / S_t ^ (2 / 5 : ℝ) ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
        have h1 : (C_cgo_eff + C_bal) / S_t ^ (2 / 5 : ℝ) =
            (C_bal + C_cgo_eff) * (1 / S_t ^ (2 / 5 : ℝ)) := by ring
        have h2 : (C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ) ≤ C₂ := le_max_left _ _
        rw [h1]
        calc (C_bal + C_cgo_eff) * (1 / S_t ^ (2 / 5 : ℝ))
            ≤ (C_bal + C_cgo_eff) * ((6 * Real.pi / L) ^ (2 / 5 : ℝ) / (k + t / D) ^ (2 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left hSt25_inv (by positivity)
          _ = ((C_bal + C_cgo_eff) * (6 * Real.pi / L) ^ (2 / 5 : ℝ)) /
                (k + t / D) ^ (2 / 5 : ℝ) := by
              ring
          _ ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := div_le_div_of_nonneg_right h2 hden25_pos.le
      have hcoeff : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
          C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) + C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
        have hstep : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
            (C_cgo_eff + C_bal) / S_t ^ (2 / 5 : ℝ) := by
          dsimp only [ε_R]; rw [add_mul, add_assoc, add_div]
          exact add_le_add hcgo_term hbal
        linarith only [hHolder_nn, hstep.trans hcomb]
      exact hstab.trans (mul_le_mul_of_nonneg_right hcoeff hφ_nn)
    · -- **Subcase 2b (`1 ≤ t < t₀`):** `k + t / D < 3 t₀ / D`; direct Cauchy-Schwarz!
      push Not at ht_big
      have hden_lt : k + t / D ≤ 3 * t₀ / D := by
        have h1 : 3 * t / D ≤ 3 * t₀ / D :=
          div_le_div_of_nonneg_right (by linarith only [ht_big]) hD_pos.le
        have h2 : 2 * t / D + t / D = 3 * t / D := by ring
        linarith only [hk_lt, h1, h2]
      have hden_rpow : (k + t / D) ^ (2 / 5 : ℝ) ≤ (3 * t₀ / D) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow hden_pos.le hden_lt (by norm_num)
      have hvol : volume (boxSetND b3 L) = ENNReal.ofReal (L ^ 3) := by
        rw [volume_boxSetND b3 hL]
      set gL2 : Lp ℝ 2 (μBox3 L) :=
        (memLp_two_μBox3_of_continuous L hW_fold_cont).toLp (fun z => W (pdFoldCoord0 L z))
      have hinner_eq : ∫ z in boxSetND b3 L, W (pdFoldCoord0 L z) * φ z =
          ⟪gL2, h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_two_μBox3_of_continuous L hW_fold_cont).coeFn_toLp,
          (memLp_two_μBox3_of_continuous L hφ.continuous).coeFn_toLp] with z hzg hzφ
        change W (pdFoldCoord0 L z) * φ z =
          (h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))) z * gL2 z
        rw [hzg]; change W (pdFoldCoord0 L z) * φ z =
          ((memLp_two_μBox3_of_continuous L hφ.continuous).toLp φ) z * W (pdFoldCoord0 L z)
        rw [hzφ, mul_comm]
      have hgL2_norm : ‖gL2‖ ≤ 2 * M_a * Real.sqrt (L ^ 3) := by
        have hsq : ‖gL2‖ ^ 2 ≤ (2 * M_a * Real.sqrt (L ^ 3)) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : ∫ z, ⟪gL2 z, gL2 z⟫_ℝ ∂(μBox3 L) =
              ∫ z in boxSetND b3 L, (W (pdFoldCoord0 L z)) ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(memLp_two_μBox3_of_continuous L hW_fold_cont).coeFn_toLp] with z hz
            rw [hz, RCLike.inner_apply, conj_trivial, sq]
          rw [hcongr]
          have hi : IntegrableOn (fun z : R3 => (W (pdFoldCoord0 L z)) ^ 2)
              (boxSetND b3 L) volume :=
            integrableOn_boxSetND_of_continuousR b3 L (f := fun z => (W (pdFoldCoord0 L z)) ^ 2)
              (hW_fold_cont.pow 2)
          have hc : IntegrableOn (fun _ : R3 => (2 * M_a) ^ 2) (boxSetND b3 L) volume :=
            integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)
          have hmono := setIntegral_mono_on hi hc (measurableSet_boxSetND b3 L) fun z hz => by
            have h := pow_le_pow_left₀ (abs_nonneg _)
              (hW_fold_bd z (boxSetND_subset_closedBox3 L hz)) 2
            rwa [sq_abs] at h
          refine hmono.trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol,
            ENNReal.toReal_ofReal (by positivity), mul_pow (2 * M_a),
            Real.sq_sqrt (by positivity)]
          ring
        calc ‖gL2‖ = Real.sqrt (‖gL2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((2 * M_a * Real.sqrt (L ^ 3)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * M_a * Real.sqrt (L ^ 3) := Real.sqrt_sq (by positivity)
      have hval_le : ‖h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖ ≤
          ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
        have hsq : ‖h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖ ^ 2 ≤
            ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ ^ 2 := by
          rw [h1_norm_sq_eq]; unfold h1ValNormSq h1GradNormSq
          linarith only [sq_nonneg ‖h1GradLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖]
        exact pdh_le_of_sq_le_sq (norm_nonneg _) hφ_nn hsq
      have hcs : |∫ z in boxSetND b3 L, W (pdFoldCoord0 L z) * φ z| ≤
          2 * M_a * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
        rw [hinner_eq]
        exact (abs_real_inner_le_norm gL2 _).trans
          (mul_le_mul hgL2_norm hval_le (norm_nonneg _) (by positivity))
      have h1_le : 2 * M_a * Real.sqrt (L ^ 3) ≤ C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
        rw [le_div_iff₀ hden25_pos]
        have h2 : 2 * M_a * Real.sqrt (L ^ 3) * (3 * t₀ / D) ^ (2 / 5 : ℝ) ≤ C₂ := le_max_right _ _
        exact (mul_le_mul_of_nonneg_left hden_rpow (by positivity)).trans h2
      have hcoeff : 2 * M_a * Real.sqrt (L ^ 3) ≤
          C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) + C₂ / (k + t / D) ^ (2 / 5 : ℝ) := by
        linarith
      exact hcs.trans (mul_le_mul_of_nonneg_right hcoeff hφ_nn)

/-! ### Section 5: Unfolded Test and Headline Theorem 2 — Unweighted Interior `H⁻¹` Stability -/

/-- Unfolded `C²` test function cancelling the `k`-independent face-vanishing weight
`sin((π / (2 L)) (x 0 + L / 2))^{m - 1}` on `{x 0 ≥ -L / 2 + η}` via the positive half-cube
branch `x 0 = 2 z 0 - L / 2` (`(π / (2 L))(x 0 + L / 2) = (π / L) z 0`). -/
def unfoldHelmTest (L η : ℝ) (m : ℕ) (φ : R3 → ℝ) (z : R3) : ℝ :=
  if η / 4 < z 0 ∧ z 0 < 3 * L / 4 then
    2 * φ (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]) /
      Real.sin ((Real.pi / L) * z 0) ^ (m - 1)
  else 0

private lemma pdh_continuous_boxPoint_coord (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => boxPoint b3 0 t y) := by
  have heq : (fun t : ℝ => boxPoint b3 0 t y) = fun t => boxPoint b3 0 0 y + t • b3 0 :=
    funext fun t => boxPoint_eq_add_smul b3 0 t y
  rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma pdh_integral_boxSetND_eq_iterated_real {L : ℝ} (hL : 0 < L)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) := by
  have hC := integral_boxSetND_eq_iterated b3 hL 0 (Complex.continuous_ofReal.comp hf)
  have hl : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)) = ((∫ x in boxSetND b3 L, f x : ℝ) : ℂ) :=
    integral_ofReal
  have hr_in : ∀ y : Fin 2 → ℝ,
      (∫ t in (-L / 2)..(L / 2), ((f (boxPoint b3 0 t y) : ℝ) : ℂ)) =
        ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) : ℝ) : ℂ) := fun _ =>
    intervalIntegral.integral_ofReal
  have hC' : ∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ) =
      ∫ y in boxCube 2 L, ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) : ℝ) : ℂ) :=
    hC.trans (setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => hr_in y)
  have hr : (∫ y in boxCube 2 L, ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 0 t y) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hl, hr] at hC'
  exact Complex.ofReal_injective hC'

private lemma contDiff_unfoldCoordMap (L : ℝ) :
    ContDiff ℝ 2 (fun z : R3 => (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2] : R3)) := by
  have heq : (fun z : R3 => (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2] : R3)) =
      fun z => z + (z 0 - L / 2) • b3 0 := by
    ext z j; fin_cases j
    · change 2 * z 0 - L / 2 = z 0 + (z 0 - L / 2) * (b3 0) 0
      simp [b3, EuclideanSpace.basisFun_apply]; ring
    · change z 1 = z 1 + (z 0 - L / 2) * (b3 0) 1
      simp [b3, EuclideanSpace.basisFun_apply]
    · change z 2 = z 2 + (z 0 - L / 2) * (b3 0) 2
      simp [b3, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact contDiff_id.add
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).sub contDiff_const).smul contDiff_const)

private lemma contDiff_unfoldHelmTest {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η < L) (m : ℕ)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    ContDiff ℝ 2 (unfoldHelmTest L η m φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz_lo : z 0 < η / 2
  · have hopen : IsOpen {w : R3 | w 0 < η / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
    have hev : unfoldHelmTest L η m φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz_lo) fun w hw => by
        unfold unfoldHelmTest; split_ifs
        · have hle : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) 0 ≤ -L / 2 + η := by
            change 2 * w 0 - L / 2 ≤ -L / 2 + η; linarith [show w 0 < η / 2 from hw]
          rw [hφ_eta _ hle, mul_zero, zero_div]
        · rfl
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · push Not at hz_lo
    by_cases hz_hi : L / 2 < z 0
    · have hopen : IsOpen {w : R3 | L / 2 < w 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      have hev : unfoldHelmTest L η m φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hz_hi) fun w hw => by
          unfold unfoldHelmTest; split_ifs
          · have hnot : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) ∉ boxSetND b3 L := by
              intro hmem
              have hcl := boxSetND_subset_closedBox3 L hmem
              have h0 := (pdh_mem_closedBox3_coord hcl 0).2
              change 2 * w 0 - L / 2 ≤ L / 2 at h0
              linarith [show L / 2 < w 0 from hw]
            rw [hφ_supp _ hnot, mul_zero, zero_div]
          · rfl
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · push Not at hz_hi
      have hopen : IsOpen {w : R3 | η / 4 < w 0 ∧ w 0 < 3 * L / 4} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
      have hmem : z ∈ {w : R3 | η / 4 < w 0 ∧ w 0 < 3 * L / 4} := ⟨by linarith, by linarith⟩
      have hev : unfoldHelmTest L η m φ =ᶠ[𝓝 z] fun w =>
          2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2]) /
            Real.sin ((Real.pi / L) * w 0) ^ (m - 1) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => by
          unfold unfoldHelmTest; simp only [hw.1, hw.2, and_self, ↓reduceIte]
      have hz_pos : 0 < z 0 := by linarith
      have hsin_pos : 0 < Real.sin ((Real.pi / L) * z 0) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have h1 : (Real.pi / L) * z 0 ≤ (Real.pi / L) * (L / 2) :=
          mul_le_mul_of_nonneg_left hz_hi (by positivity)
        have h2 : (Real.pi / L) * (L / 2) = Real.pi / 2 := by field_simp [hL.ne']
        linarith [Real.pi_pos]
      have hnum : ContDiffAt ℝ 2 (fun w : R3 =>
          2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2])) z :=
        contDiffAt_const.mul ((hφ.comp (contDiff_unfoldCoordMap L)).contDiffAt)
      have hden : ContDiffAt ℝ 2 (fun w : R3 => Real.sin ((Real.pi / L) * w 0) ^ (m - 1)) z :=
        ((Real.contDiff_sin.comp
          (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).pow
          (m - 1)).contDiffAt
      exact (hnum.div hden (pow_ne_zero _ hsin_pos.ne')).congr_of_eventuallyEq hev

private lemma unfoldHelmTest_supp {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (m : ℕ)
    {φ : R3 → ℝ} (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (_hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    ∀ z : R3, z ∉ boxSetND b3 L → unfoldHelmTest L η m φ z = 0 := by
  intro z hz
  unfold unfoldHelmTest; split_ifs with hstrip
  · set x : R3 := WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]
    by_cases hx : x ∈ boxSetND b3 L
    · exfalso; apply hz; intro j
      have hj := hx j; rw [Set.mem_Ioc, sl_inner_b3] at hj ⊢
      fin_cases j
      · change -L / 2 < z 0 ∧ z 0 ≤ L / 2
        change -L / 2 < x 0 ∧ x 0 ≤ L / 2 at hj
        simp only [x, Matrix.cons_val_zero] at hj
        constructor <;> linarith [hstrip.1]
      · change -L / 2 < z 1 ∧ z 1 ≤ L / 2
        change -L / 2 < x 1 ∧ x 1 ≤ L / 2 at hj
        simpa [x] using hj
      · change -L / 2 < z 2 ∧ z 2 ≤ L / 2
        change -L / 2 < x 2 ∧ x 2 ≤ L / 2 at hj
        simpa [x] using hj
    · rw [hφ_supp x hx, mul_zero, zero_div]
  · rfl

private lemma integral_pdFoldCoord0_mul_unfoldHelmTest_eq {L η : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hηL : η < L) {m : ℕ} {g φ : R3 → ℝ} (hg : Continuous g) (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    let W : R3 → ℝ := fun x => g x * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) ^ (m - 1)
    ∫ z in boxSetND b3 L, W (pdFoldCoord0 L z) * unfoldHelmTest L η m φ z =
      ∫ x in boxSetND b3 L, g x * φ x := by
  intro W
  have hψ_cd := contDiff_unfoldHelmTest hL hη hηL m hφ hφ_supp hφ_eta
  have hW_c : Continuous W := hg.mul
    ((contDiff_sin_x0_shift L (Real.pi / (2 * L))).continuous.pow (m - 1))
  have hlhs_c : Continuous (fun z : R3 => W (pdFoldCoord0 L z) * unfoldHelmTest L η m φ z) :=
    (hW_c.comp (continuous_pdFoldCoord0 L)).mul hψ_cd.continuous
  have hrhs_c : Continuous (fun x : R3 => g x * φ x) := hg.mul hφ.continuous
  rw [pdh_integral_boxSetND_eq_iterated_real hL hlhs_c,
    pdh_integral_boxSetND_eq_iterated_real hL hrhs_c]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have h_ic : Continuous (fun t : ℝ =>
      W (pdFoldCoord0 L (boxPoint b3 0 t y)) * unfoldHelmTest L η m φ (boxPoint b3 0 t y)) :=
    hlhs_c.comp (pdh_continuous_boxPoint_coord y)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := -L / 2) (b := 0) (c := L / 2)
    (h_ic.intervalIntegrable _ _) (h_ic.intervalIntegrable _ _)]
  have hzero_neg : ∫ t in (-L / 2)..0,
      W (pdFoldCoord0 L (boxPoint b3 0 t y)) * unfoldHelmTest L η m φ (boxPoint b3 0 t y) = 0 := by
    calc ∫ t in (-L / 2)..0,
          W (pdFoldCoord0 L (boxPoint b3 0 t y)) * unfoldHelmTest L η m φ (boxPoint b3 0 t y)
        = ∫ _t in (-L / 2)..0, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by linarith : -L / 2 ≤ 0)] at ht
          have h0 : (boxPoint b3 0 t y) 0 = t := pdh_boxPoint_coord0 t y
          have hnot : ¬(η / 4 < (boxPoint b3 0 t y) 0 ∧ (boxPoint b3 0 t y) 0 < 3 * L / 4) := by
            rw [h0]; intro h; linarith [h.1, ht.2]
          simp [unfoldHelmTest, hnot]
      _ = 0 := intervalIntegral.integral_zero
  rw [hzero_neg, zero_add]
  have hcongr_pos : ∫ t in (0 : ℝ)..(L / 2),
      W (pdFoldCoord0 L (boxPoint b3 0 t y)) * unfoldHelmTest L η m φ (boxPoint b3 0 t y) =
      ∫ t in (0 : ℝ)..(L / 2), 2 * (g (boxPoint b3 0 (2 * t - L / 2) y) *
        φ (boxPoint b3 0 (2 * t - L / 2) y)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ L / 2)] at ht
    have h0 : (boxPoint b3 0 t y) 0 = t := pdh_boxPoint_coord0 t y
    have hbp_eq : (WithLp.toLp 2 ![2 * (boxPoint b3 0 t y) 0 - L / 2,
        (boxPoint b3 0 t y) 1, (boxPoint b3 0 t y) 2] : R3) =
        boxPoint b3 0 (2 * t - L / 2) y := by
      ext j; fin_cases j
      · change 2 * (boxPoint b3 0 t y) 0 - L / 2 = (boxPoint b3 0 (2 * t - L / 2) y) 0
        rw [pdh_boxPoint_coord0, pdh_boxPoint_coord0]
      · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (2 * t - L / 2) y) 1
        rw [pdh_boxPoint_coord1, pdh_boxPoint_coord1]
      · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (2 * t - L / 2) y) 2
        rw [pdh_boxPoint_coord2, pdh_boxPoint_coord2]
    have hfold_eq : pdFoldCoord0 L (boxPoint b3 0 t y) = boxPoint b3 0 (2 * t - L / 2) y := by
      rw [pdFoldCoord0_boxPoint, abs_of_nonneg (by linarith [ht.1])]
    unfold unfoldHelmTest
    split_ifs with hstrip
    · rw [hbp_eq, hfold_eq]; dsimp only [W]
      have harg : (Real.pi / (2 * L)) * ((boxPoint b3 0 (2 * t - L / 2) y) 0 + L / 2) =
          (Real.pi / L) * t := by
        rw [pdh_boxPoint_coord0]; field_simp [hL.ne']; ring
      have ht_pos : 0 < t := by rw [h0] at hstrip; linarith [hstrip.1]
      have hsin_pos : 0 < Real.sin ((Real.pi / L) * t) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have h1 : (Real.pi / L) * t ≤ (Real.pi / L) * (L / 2) :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        have h2 : (Real.pi / L) * (L / 2) = Real.pi / 2 := by field_simp [hL.ne']
        linarith [Real.pi_pos]
      rw [harg, h0]
      have hpow_ne : Real.sin ((Real.pi / L) * t) ^ (m - 1) ≠ 0 := pow_ne_zero _ hsin_pos.ne'
      set S0 : ℝ := Real.sin ((Real.pi / L) * t) ^ (m - 1)
      have hrew : g (boxPoint b3 0 (2 * t - L / 2) y) * S0 *
            (2 * φ (boxPoint b3 0 (2 * t - L / 2) y) / S0) =
          2 * (g (boxPoint b3 0 (2 * t - L / 2) y) * φ (boxPoint b3 0 (2 * t - L / 2) y)) *
            (S0 / S0) := by ring
      rw [hrew, div_self hpow_ne, mul_one]
    · have hle : (boxPoint b3 0 (2 * t - L / 2) y) 0 ≤ -L / 2 + η := by
        have hlt3 : t < 3 * L / 4 := by linarith [ht.2]
        have hnot_lo : ¬(η / 4 < t) := by
          intro h; apply hstrip; rw [h0]; exact ⟨h, hlt3⟩
        rw [pdh_boxPoint_coord0]; linarith
      rw [hφ_eta _ hle, mul_zero, mul_zero, mul_zero]
  rw [hcongr_pos, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun u : ℝ => g (boxPoint b3 0 u y) * φ (boxPoint b3 0 u y))
    (a := (0 : ℝ)) (b := L / 2) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0) (L / 2)
  have hlim1 : (2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
  have hlim2 : (2 : ℝ) * (L / 2) - L / 2 = L / 2 := by ring
  rw [hlim1, hlim2] at hsub
  have hmul : 2 * ∫ t in (0 : ℝ)..(L / 2),
      g (boxPoint b3 0 (2 * t - L / 2) y) * φ (boxPoint b3 0 (2 * t - L / 2) y) =
      2 * ((2 : ℝ)⁻¹ * ∫ u in (-L / 2)..(L / 2),
        g (boxPoint b3 0 u y) * φ (boxPoint b3 0 u y)) := by
    rw [hsub, smul_eq_mul]
  rw [hmul]; ring

private lemma norm_embH1_unfoldHelmTest_le {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η < L)
    (m : ℕ) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    let ψ := unfoldHelmTest L η m φ
    ‖embH1 L hL ψ ((contDiff_unfoldHelmTest hL hη hηL m hφ hφ_supp hφ_eta).of_le (by norm_num))‖ ≤
      (4 * (L / η) ^ (m - 1) + (2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro ψ
  have hψ_cd := contDiff_unfoldHelmTest hL hη hηL m hφ hφ_supp hφ_eta
  have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  set C_u : ℝ := 4 * (L / η) ^ (m - 1) + (2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u]; positivity
  set Fφ : R3 → ℝ := fun x => φ x ^ 2 + ∑ j : Fin 3, dirDerivR b3 j φ x ^ 2
  have hFφ_nn : ∀ x : R3, 0 ≤ Fφ x := fun x =>
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hFφ_zero : ∀ x : R3, x 0 < -L / 2 + η → Fφ x = 0 := fun x hx => by
    have hopen : IsOpen {w : R3 | w 0 < -L / 2 + η} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun w hw => hφ_eta w (le_of_lt hw)
    have hφx : φ x = 0 := hev.self_of_nhds
    have hfd0 : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    have hdj0 : ∀ j : Fin 3, dirDerivR b3 j φ x = 0 := fun j => by
      unfold dirDerivR; rw [hfd0]; simp
    dsimp only [Fφ]; simp [hφx, hdj0]
  have hpt_sq : ∀ z : R3,
      ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2 ≤
        2 * C_u ^ 2 * Fφ (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]) := by
    intro z
    set x : R3 := WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]
    by_cases hz_band : η / 2 ≤ z 0 ∧ z 0 ≤ L / 2
    · set u : ℝ := (Real.pi / L) * z 0
      set s : ℝ := Real.sin u
      have hz_pos : 0 < z 0 := by linarith [hz_band.1]
      have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
      have hu_le : u ≤ Real.pi / 2 := by
        dsimp only [u]
        have h1 : (Real.pi / L) * z 0 ≤ (Real.pi / L) * (L / 2) :=
          mul_le_mul_of_nonneg_left hz_band.2 (by positivity)
        have h2 : (Real.pi / L) * (L / 2) = Real.pi / 2 := by field_simp [hL.ne']
        linarith
      -- Jordan's inequality: `sin((π / L) z 0) ≥ (2 / π) ((π / L) z 0) = 2 z 0 / L ≥ η / L > 0`!
      have hs_ge : η / L ≤ s := by
        have hj := Real.mul_le_sin hu_nn hu_le
        have h1 : 2 / Real.pi * u = 2 * z 0 / L := by
          dsimp only [u]; field_simp [Real.pi_pos.ne', hL.ne']
        have h2 : η / L ≤ 2 * z 0 / L := div_le_div_of_nonneg_right (by linarith [hz_band.1]) hL.le
        linarith
      have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hη hL) hs_ge
      have hinv_s : s⁻¹ ≤ L / η := by
        rw [inv_eq_one_div, div_le_div_iff₀ hs_pos hη, one_mul]
        have := mul_le_mul_of_nonneg_left hs_ge hL.le
        have hLcan : L * (η / L) = η := mul_div_cancel₀ _ hL.ne'
        linarith
      have hopen : IsOpen {w : R3 | η / 4 < w 0 ∧ w 0 < 3 * L / 4} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
      have hmem : z ∈ {w : R3 | η / 4 < w 0 ∧ w 0 < 3 * L / 4} :=
        ⟨by linarith [hz_band.1], by linarith [hz_band.2]⟩
      have hev : ψ =ᶠ[𝓝 z] fun w : R3 =>
          (2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2])) *
            (Real.sin ((Real.pi / L) * w 0) ^ (m - 1))⁻¹ :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => by
          change unfoldHelmTest L η m φ w = _
          unfold unfoldHelmTest; simp only [hw.1, hw.2, and_self, ↓reduceIte]; rw [div_eq_mul_inv]
      have hval : |ψ z| ≤ (2 * (L / η) ^ (m - 1)) * |φ x| := by
        simp only [ψ, unfoldHelmTest, hmem.1, hmem.2, and_self, ↓reduceIte]
        rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_pow, abs_of_pos hs_pos]
        have hpow : (s ^ (m - 1))⁻¹ ≤ (L / η) ^ (m - 1) := by
          rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.mpr hs_pos).le hinv_s (m - 1)
        calc 2 * |φ x| / s ^ (m - 1) = 2 * (s ^ (m - 1))⁻¹ * |φ x| := by ring
          _ ≤ 2 * (L / η) ^ (m - 1) * |φ x| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (by norm_num)) (abs_nonneg _)
      have hM_fd : HasFDerivAt
          (fun w : R3 => (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3))
          (ContinuousLinearMap.id ℝ R3 +
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)) z := by
        have hlin : (fun w : R3 => (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3)) =
            fun w : R3 => (ContinuousLinearMap.id ℝ R3 +
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)) w +
              (-L / 2) • b3 0 := by
          ext w j; fin_cases j
          · simp [b3, EuclideanSpace.basisFun_apply]; ring
          · simp [b3, EuclideanSpace.basisFun_apply]
          · simp [b3, EuclideanSpace.basisFun_apply]
        rw [hlin]
        exact ((ContinuousLinearMap.id ℝ R3 +
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)).hasFDerivAt).add_const _
      have hφM_fd := (hφ1.differentiable (by norm_num) x).hasFDerivAt.comp z hM_fd
      have hnum_fd := hφM_fd.const_mul (2 : ℝ)
      have hu_fd : HasFDerivAt (fun w : R3 => (Real.pi / L) * w 0)
          ((Real.pi / L) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (Real.pi / L)
      have hsin_d : HasDerivAt (fun t : ℝ => (Real.sin t ^ (m - 1))⁻¹)
          (-(((m - 1 : ℕ) : ℝ) * s ^ (m - 1 - 1) * Real.cos u) / (s ^ (m - 1)) ^ 2) u := by
        have hpow_d := (hasDerivAt_pow (m - 1) s).comp u (Real.hasDerivAt_sin u)
        exact hpow_d.inv (pow_ne_zero (m - 1) hs_pos.ne')
      have hden_inv_fd := hsin_d.comp_hasFDerivAt z hu_fd
      have hψ_fd := (hnum_fd.mul hden_inv_fd).congr_of_eventuallyEq hev
      have hdj : ∀ j : Fin 3, |dirDerivR b3 j ψ z| ≤
          if j = 0 then (4 * (L / η) ^ (m - 1)) * |dirDerivR b3 0 φ x| +
              ((2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m) * |φ x|
          else (2 * (L / η) ^ (m - 1)) * |dirDerivR b3 j φ x| := fun j => by
        have hdd : dirDerivR b3 j ψ z = (fderiv ℝ ψ z) (b3 j) := rfl
        rw [hdd, hψ_fd.fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
          Function.comp_apply]
        have hproj : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (b3 j) =
            if j = 0 then 1 else 0 := by
          change (b3 j) 0 = _
          fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]
        rw [hproj]
        by_cases hj : j = 0
        · subst hj; simp only [↓reduceIte, one_smul, mul_one]
          have h2v : (fderiv ℝ φ x) (b3 0 + b3 0) = 2 * dirDerivR b3 0 φ x := by
            rw [map_add]; unfold dirDerivR; ring
          rw [h2v]
          have hfrac : 2 * φ x *
                (-(((m - 1 : ℕ) : ℝ) * s ^ (m - 1 - 1) * Real.cos u) /
                  (s ^ (m - 1)) ^ 2 * (Real.pi / L)) +
              (s ^ (m - 1))⁻¹ * (2 * (2 * dirDerivR b3 0 φ x)) =
              4 * dirDerivR b3 0 φ x / s ^ (m - 1) -
              2 * ((m - 1 : ℕ) : ℝ) * (Real.pi / L) * Real.cos u * φ x / s ^ m := by
            cases m with
            | zero => simp; ring
            | succ r =>
              cases r with
              | zero => simp; ring
              | succ r' =>
                simp only [Nat.add_sub_cancel]
                field_simp [hs_pos.ne']
                ring
          rw [hfrac]
          have ha1 : |4 * dirDerivR b3 0 φ x / s ^ (m - 1)| ≤
              (4 * (L / η) ^ (m - 1)) * |dirDerivR b3 0 φ x| := by
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow,
              abs_of_pos hs_pos]
            have hpow : (s ^ (m - 1))⁻¹ ≤ (L / η) ^ (m - 1) := by
              rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.mpr hs_pos).le hinv_s (m - 1)
            calc 4 * |dirDerivR b3 0 φ x| / s ^ (m - 1) =
                  4 * (s ^ (m - 1))⁻¹ * |dirDerivR b3 0 φ x| := by ring
              _ ≤ 4 * (L / η) ^ (m - 1) * |dirDerivR b3 0 φ x| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow (by norm_num)) (abs_nonneg _)
          have ha2 : |2 * ((m - 1 : ℕ) : ℝ) * (Real.pi / L) * Real.cos u * φ x / s ^ m| ≤
              ((2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m) * |φ x| := by
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
              Nat.abs_cast, abs_of_pos (div_pos Real.pi_pos hL), abs_pow, abs_of_pos hs_pos]
            have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
            have hpow : (s ^ m)⁻¹ ≤ (L / η) ^ m := by
              rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.mpr hs_pos).le hinv_s m
            have hnum_le : 2 * ((m - 1 : ℕ) : ℝ) * (Real.pi / L) * |Real.cos u| * |φ x| ≤
                (2 * Real.pi * (m : ℝ) / L) * |φ x| := by
              have h1 : 2 * ((m - 1 : ℕ) : ℝ) * (Real.pi / L) * |Real.cos u| ≤
                  2 * (m : ℝ) * (Real.pi / L) * 1 := by
                have ha := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hm1_le zero_le_two) (div_pos Real.pi_pos hL).le
                exact mul_le_mul ha (Real.abs_cos_le_one u) (abs_nonneg _) (by positivity)
              have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ x))
              exact h2.trans_eq (by ring)
            calc 2 * ((m - 1 : ℕ) : ℝ) * (Real.pi / L) * |Real.cos u| * |φ x| / s ^ m
                = (s ^ m)⁻¹ * (2 * ((m - 1 : ℕ) : ℝ) * (Real.pi / L) * |Real.cos u| * |φ x|) := by
                  ring
              _ ≤ (L / η) ^ m * ((2 * Real.pi * (m : ℝ) / L) * |φ x|) :=
                  mul_le_mul hpow hnum_le (by positivity) (by positivity)
              _ = _ := by ring
          exact (abs_sub _ _).trans (add_le_add ha1 ha2)
        · simp only [hj, ↓reduceIte, zero_smul, add_zero, mul_zero, zero_add]
          have hfrac : (s ^ (m - 1))⁻¹ * (2 * (fderiv ℝ φ x) (b3 j)) =
              2 * dirDerivR b3 j φ x / s ^ (m - 1) := by unfold dirDerivR; rw [div_eq_mul_inv]; ring
          rw [hfrac, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_pow, abs_of_pos hs_pos]
          have hpow : (s ^ (m - 1))⁻¹ ≤ (L / η) ^ (m - 1) := by
            rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.mpr hs_pos).le hinv_s (m - 1)
          calc 2 * |dirDerivR b3 j φ x| / s ^ (m - 1) =
                2 * (s ^ (m - 1))⁻¹ * |dirDerivR b3 j φ x| := by ring
            _ ≤ 2 * (L / η) ^ (m - 1) * |dirDerivR b3 j φ x| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow (by norm_num)) (abs_nonneg _)
      have hA_le : 4 * (L / η) ^ (m - 1) ≤ C_u := by
        dsimp only [C_u]; linarith [(by positivity : 0 ≤ (2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m)]
      have hB_le : (2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m ≤ C_u := by
        dsimp only [C_u]; linarith [(by positivity : 0 ≤ 4 * (L / η) ^ (m - 1))]
      have h2_le : 2 * (L / η) ^ (m - 1) ≤ C_u :=
        (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (by positivity)).trans hA_le
      have hv_sq : ψ z ^ 2 ≤ C_u ^ 2 * φ x ^ 2 := by
        have h1 : |ψ z| ≤ C_u * |φ x| :=
          hval.trans (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs, mul_pow, sq_abs] at this
      have hd0_sq : dirDerivR b3 0 ψ z ^ 2 ≤
          C_u ^ 2 * dirDerivR b3 0 φ x ^ 2 + C_u ^ 2 * φ x ^ 2 := by
        have h0 := hdj 0; simp only [↓reduceIte] at h0
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h0 2; rw [sq_abs] at hsq
        set A0 : ℝ := 4 * (L / η) ^ (m - 1)
        set B0 : ℝ := (2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m
        have hA0_nn : 0 ≤ A0 := by dsimp only [A0]; positivity
        have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
        have hcs : (A0 * |dirDerivR b3 0 φ x| + B0 * |φ x|) ^ 2 ≤
            (A0 + B0) * (A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2) := by
          nlinarith [mul_nonneg (mul_nonneg hA0_nn hB0_nn)
            (sq_nonneg (|dirDerivR b3 0 φ x| - |φ x|))]
        have hAB : A0 + B0 = C_u := rfl
        have h1 : A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2 ≤
            C_u * dirDerivR b3 0 φ x ^ 2 + C_u * φ x ^ 2 := by
          rw [sq_abs, sq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right hA_le (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hB_le (sq_nonneg _))
        calc dirDerivR b3 0 ψ z ^ 2
            ≤ C_u * (A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2) := by
              rw [← hAB]; exact hsq.trans hcs
          _ ≤ C_u * (C_u * dirDerivR b3 0 φ x ^ 2 + C_u * φ x ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hCu_nn
          _ = C_u ^ 2 * dirDerivR b3 0 φ x ^ 2 + C_u ^ 2 * φ x ^ 2 := by ring
      have hdj_sq : ∀ j : Fin 3, j ≠ 0 →
          dirDerivR b3 j ψ z ^ 2 ≤ C_u ^ 2 * dirDerivR b3 j φ x ^ 2 := fun j hj => by
        have h := hdj j; simp only [hj, ↓reduceIte] at h
        have h1 : |dirDerivR b3 j ψ z| ≤ C_u * |dirDerivR b3 j φ x| :=
          h.trans (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs, mul_pow, sq_abs] at this
      rw [Fin.sum_univ_three]
      dsimp only [Fφ]; rw [Fin.sum_univ_three]
      have h1 := hdj_sq 1 (by decide)
      have h2 := hdj_sq 2 (by decide)
      nlinarith [sq_nonneg C_u, sq_nonneg (dirDerivR b3 0 φ x),
        sq_nonneg (dirDerivR b3 1 φ x), sq_nonneg (dirDerivR b3 2 φ x)]
    · -- Outside `[η / 2, L / 2]`, `ψ = 0` on an open neighborhood of `z`!
      have hzero_nbhd : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        by_cases hlo : z 0 < η / 2
        · have hopen : IsOpen {w : R3 | w 0 < η / 2} :=
            isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
          refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hlo) fun w hw => ?_
          change unfoldHelmTest L η m φ w = 0
          unfold unfoldHelmTest; split_ifs
          · have hle : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) 0 ≤ -L / 2 + η := by
              change 2 * w 0 - L / 2 ≤ -L / 2 + η; linarith [show w 0 < η / 2 from hw]
            rw [hφ_eta _ hle, mul_zero, zero_div]
          · rfl
        · have hhi : L / 2 < z 0 := by
            by_contra hle; exact hz_band ⟨by linarith, by linarith⟩
          have hopen : IsOpen {w : R3 | L / 2 < w 0} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
          refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hhi) fun w hw => ?_
          change unfoldHelmTest L η m φ w = 0
          unfold unfoldHelmTest; split_ifs
          · have hnot : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) ∉ boxSetND b3 L := by
              intro hmem
              have hcl := boxSetND_subset_closedBox3 L hmem
              have h0 := (pdh_mem_closedBox3_coord hcl 0).2
              change 2 * w 0 - L / 2 ≤ L / 2 at h0
              linarith [show L / 2 < w 0 from hw]
            rw [hφ_supp _ hnot, mul_zero, zero_div]
          · rfl
      have hψ0 : ψ z = 0 := hzero_nbhd.self_of_nhds
      have hfd0 : fderiv ℝ ψ z = 0 := by rw [hzero_nbhd.fderiv_eq, fderiv_const_apply]
      have hdj0 : ∀ j : Fin 3, dirDerivR b3 j ψ z = 0 := fun j => by
        unfold dirDerivR; rw [hfd0]; simp
      simp only [hψ0, hdj0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (by positivity) (hFφ_nn x)
  have hFφ_cont : Continuous Fφ :=
    (hφ1.continuous.pow 2).add (sl_cont_finset_sum _ fun j _ =>
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hφ1.continuous_fderiv (by norm_num))).pow 2))
  have hFψ_cont : Continuous (fun z : R3 => ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2) :=
    (hψ1.continuous.pow 2).add (sl_cont_finset_sum _ fun j _ =>
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hψ1.continuous_fderiv (by norm_num))).pow 2))
  have hFrhs_cont : Continuous (fun z : R3 =>
      2 * C_u ^ 2 * Fφ (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2])) :=
    continuous_const.mul (hFφ_cont.comp (contDiff_unfoldCoordMap L).continuous)
  have hsq_int : ∫ z in boxSetND b3 L, (ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2) ≤
      C_u ^ 2 * ∫ x in boxSetND b3 L, Fφ x := by
    have hmono := setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L hFψ_cont)
      (integrableOn_boxSetND_of_continuousR b3 L hFrhs_cont)
      (measurableSet_boxSetND b3 L) fun z _ => hpt_sq z
    refine hmono.trans_eq ?_
    rw [pdh_integral_boxSetND_eq_iterated_real hL hFrhs_cont,
      pdh_integral_boxSetND_eq_iterated_real hL hFφ_cont, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    have hbase_c : Continuous (fun t : ℝ => Fφ (boxPoint b3 0 (2 * t - L / 2) y)) :=
      hFφ_cont.comp ((pdh_continuous_boxPoint_coord y).comp
        ((continuous_const.mul continuous_id).sub continuous_const))
    have heq_f : ∀ t : ℝ, 2 * C_u ^ 2 *
        Fφ (WithLp.toLp 2 ![2 * (boxPoint b3 0 t y) 0 - L / 2,
          (boxPoint b3 0 t y) 1, (boxPoint b3 0 t y) 2]) =
        2 * C_u ^ 2 * Fφ (boxPoint b3 0 (2 * t - L / 2) y) := fun t => by
      congr 2; ext j; fin_cases j
      · change 2 * (boxPoint b3 0 t y) 0 - L / 2 = (boxPoint b3 0 (2 * t - L / 2) y) 0
        rw [pdh_boxPoint_coord0, pdh_boxPoint_coord0]
      · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (2 * t - L / 2) y) 1
        rw [pdh_boxPoint_coord1, pdh_boxPoint_coord1]
      · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (2 * t - L / 2) y) 2
        rw [pdh_boxPoint_coord2, pdh_boxPoint_coord2]
    simp_rw [heq_f]
    rw [intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hbase_c.intervalIntegrable (-L / 2) 0) (hbase_c.intervalIntegrable 0 (L / 2))]
    have hzero : ∫ t in (-L / 2)..0, Fφ (boxPoint b3 0 (2 * t - L / 2) y) = 0 := by
      calc ∫ t in (-L / 2)..0, Fφ (boxPoint b3 0 (2 * t - L / 2) y)
          = ∫ _t in (-L / 2)..0, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by linarith : -L / 2 ≤ 0)] at ht
            refine hFφ_zero _ ?_
            rw [pdh_boxPoint_coord0]; linarith [ht.2]
        _ = 0 := intervalIntegral.integral_zero
    rw [hzero, zero_add]
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun u : ℝ => Fφ (boxPoint b3 0 u y))
      (a := (0 : ℝ)) (b := L / 2) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0) (L / 2)
    have hlim1 : (2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
    have hlim2 : (2 : ℝ) * (L / 2) - L / 2 = L / 2 := by ring
    rw [hlim1, hlim2] at hsub
    rw [hsub, smul_eq_mul]; ring
  have hnorm_eq : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 1 g),
      ‖embH1 L hL g hg‖ ^ 2 =
        ∫ x in boxSetND b3 L, (g x ^ 2 + ∑ j : Fin 3, dirDerivR b3 j g x ^ 2) := fun g hg => by
    rw [h1_norm_sq_eq L (embH1 L hL g hg), h1ValNormSq_embH1 hL hg, h1GradNormSq_embH1 hL hg]
    have hi1 : IntegrableOn (fun x : R3 => g x ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (f := fun x => g x ^ 2) (hg.continuous.pow 2)
    have hgd : ∀ (x : R3) (j : Fin 3), gradVec g x j = dirDerivR b3 j g x := fun x j => by
      simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
    simp_rw [hgd]
    have hi2 : IntegrableOn (fun x : R3 => ∑ j : Fin 3, dirDerivR b3 j g x ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => ∑ j : Fin 3, dirDerivR b3 j g x ^ 2)
        (sl_cont_finset_sum Finset.univ fun j _ => (continuous_dirDerivR b3 j hg).pow 2)
    exact (integral_add hi1 hi2).symm
  have hsq : ‖embH1 L hL ψ hψ1‖ ^ 2 ≤ (C_u * ‖embH1 L hL φ hφ1‖) ^ 2 := by
    rw [mul_pow, hnorm_eq ψ hψ1, hnorm_eq φ hφ1]; exact hsq_int
  calc ‖embH1 L hL ψ hψ1‖ = Real.sqrt (‖embH1 L hL ψ hψ1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((C_u * ‖embH1 L hL φ hφ1‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C_u * ‖embH1 L hL φ hφ1‖ := Real.sqrt_sq (mul_nonneg hCu_nn (norm_nonneg _))

/-- **HEADLINE THEOREM 2 (Unweighted Interior `H⁻¹(Q_L)` Uniform-in-`k` Wavenumber-Increasing
Stability from Local Partial-Data `Γ × Γ` Nonlinear Helmholtz DtN Measurements in 3D):**
For ANY cube side `L > 0`, bounds `M_a, M_da ≥ 0`, polynomial degree `N ≥ 2`, and Taylor order
`2 ≤ m ≤ N`, there exist **explicit `k`-independent, `δ`-independent, AND `η`-independent
constants `C₁, C₂ ≥ 0`** such that for EVERY spectral-gap wavenumber `k ≥ 2 π / L`, EVERY noise
level `0 < δ ≤ 1 / 4`, EVERY margin `η > 0`, and EVERY `C²` test `φ` supported in `Q_L` vanishing
within distance `η` of the single inaccessible face `Γ₀ = {x 0 = -L / 2}`, writing
`D = 4 m (m + 2) L`:
$$\left|\int_{Q_L} (a_m - b_m)\,\varphi\right| \le
  \left(4\left(\frac{L}{\eta}\right)^{m-1} + \frac{2\pi m}{L}\left(\frac{L}{\eta}\right)^m\right)
  \left(C_1 (1 + k)^4 \delta^{\frac{1}{m+1}} +
    \frac{C_2}{(k + \log(1/\delta) / D)^{2/5}}\right) \|\varphi\|_{H^1(Q_L)}.$$ -/
theorem partialData_nonlinear_helmholtz_interior_increasing_stability_3D
    {L M_a M_da : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    let D : ℝ := 4 * (m : ℝ) * ((m : ℝ) + 2) * L
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {k δ η : ℝ} (hk : IsHelmholtzSpectralGap L k) (_hk_ge : 2 * Real.pi / L ≤ k)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 4) (_hη : 0 < η)
        {a b : ℕ → R3 → ℝ}
        (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
        (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
        (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
        (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
        (_ha_cd : ContDiff ℝ 1 (a m)) (_hb_cd : ContDiff ℝ 1 (b m))
        (_ha_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (a m) x| ≤ M_da)
        (_hb_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (b m) x| ≤ M_da)
        (_hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
          (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
          |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
            weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
        (_hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
        (_hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0),
        |∫ x in boxSetND b3 L, (a m x - b m x) * φ x| ≤
          (4 * (L / η) ^ (m - 1) + (2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m) *
          (C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) +
            C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ)) *
          ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro D
  obtain ⟨C₁, C₂, hC₁_nn, hC₂_nn, hfold_all⟩ :=
    partialData_nonlinear_helmholtz_folded_increasing_stability_3D hL hMa hMda hm2 hmN
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, ?_⟩
  intro k δ η hk hk_ge hδ_pos hδ_le hη a b ha_c hb_c ha_b hb_b ha_cd hb_cd ha_db hb_db hagree hDtN
    φ hφ hφ_supp hφ_eta
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hD_pos : 0 < D := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    dsimp only [D]; positivity
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; linarith)
  have hbr_nn : 0 ≤ C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) +
      C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ) := by
    have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 1))
    have : 0 < k + Real.log (1 / δ) / D := by have := hk.1; positivity
    positivity
  by_cases hηL : η < L
  · have hψ_cd := contDiff_unfoldHelmTest hL hη hηL m hφ hφ_supp hφ_eta
    have hψ_supp := unfoldHelmTest_supp hL hη m hφ_supp hφ_eta
    have hint_eq := integral_pdFoldCoord0_mul_unfoldHelmTest_eq hL hη hηL (m := m)
      (g := fun x => a m x - b m x) ((ha_c m hm_mem).sub (hb_c m hm_mem)) hφ hφ_supp hφ_eta
    rw [← hint_eq]
    have hfold := hfold_all hk hk_ge hδ_pos hδ_le ha_c hb_c ha_b hb_b ha_cd hb_cd ha_db hb_db
      hagree hDtN hψ_cd hψ_supp
    have hnorm := norm_embH1_unfoldHelmTest_le hL hη hηL m hφ hφ_supp hφ_eta
    calc |∫ z in boxSetND b3 L, _ * unfoldHelmTest L η m φ z|
        ≤ (C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) +
            C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ)) *
            ‖embH1 L hL (unfoldHelmTest L η m φ) (hψ_cd.of_le (by norm_num))‖ := hfold
      _ ≤ (C₁ * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) +
            C₂ / (k + Real.log (1 / δ) / D) ^ (2 / 5 : ℝ)) *
            ((4 * (L / η) ^ (m - 1) + (2 * Real.pi * (m : ℝ) / L) * (L / η) ^ m) *
              ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
          mul_le_mul_of_nonneg_left hnorm hbr_nn
      _ = _ := by ring
  · -- When `L ≤ η`, `φ` vanishes identically on `boxSetND b3 L`, so LHS = 0 ≤ RHS!
    push Not at hηL
    have hzero : ∫ x in boxSetND b3 L, (a m x - b m x) * φ x = 0 := by
      calc ∫ x in boxSetND b3 L, (a m x - b m x) * φ x
          = ∫ _x in boxSetND b3 L, (0 : ℝ) :=
            setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
              have hcl := boxSetND_subset_closedBox3 L hx
              have h0 := (pdh_mem_closedBox3_coord hcl 0).2
              rw [hφ_eta x (by linarith), mul_zero]
        _ = 0 := MeasureTheory.integral_zero _ _
    rw [hzero, abs_zero]
    have hφ_nn := norm_nonneg (embH1 L hL φ (hφ.of_le (by norm_num)))
    exact mul_nonneg (mul_nonneg (by positivity) hbr_nn) hφ_nn

/-! ### Section 6: Headline Theorems 3 & 4 — Simultaneous `Γ × Γ` Uniqueness & 3D Kerr Witness -/

/-- Inductive uniqueness step for Taylor order `m` from exact `Γ × Γ` DtN agreement at ANY
single spectral-gap wavenumber `k ≥ π / L`. -/
lemma partialData_nonlinear_helmholtz_step_uniqueness_3D
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (ha_cd : ContDiff ℝ 1 (a m)) (hb_cd : ContDiff ℝ 1 (b m))
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, a m x = b m x := by
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨M_da1, hMda1⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (continuous_dirDerivR b3 0 ha_cd).continuousOn
  obtain ⟨M_da2, hMda2⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (continuous_dirDerivR b3 0 hb_cd).continuousOn
  set M_da : ℝ := max 0 (max M_da1 M_da2)
  have hMda_nn : 0 ≤ M_da := le_max_left _ _
  have ha_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (a m) x| ≤ M_da := fun x hx => by
    have h1 : |dirDerivR b3 0 (a m) x| ≤ M_da1 := by simpa [Real.norm_eq_abs] using hMda1 x hx
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hb_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (b m) x| ≤ M_da := fun x hx => by
    have h1 : |dirDerivR b3 0 (b m) x| ≤ M_da2 := by simpa [Real.norm_eq_abs] using hMda2 x hx
    exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  set W : R3 → ℝ := fun x =>
    (a m x - b m x) * Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) ^ (m - 1)
  obtain ⟨hW_cd, _, hW_db⟩ := pdHelm_weighted_diff_c1_and_deriv hL hMa hMda_nn hm2 ha_cd hb_cd
    (ha_b m hm_mem) (hb_b m hm_mem) ha_db hb_db
  set M_dW : ℝ := 2 * M_da + ((m : ℝ) - 1) * (Real.pi / L) * M_a
  have hMdW_nn : 0 ≤ M_dW := by
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    dsimp only [M_dW]; positivity
  have hDtN_zero : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      0 * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := fun g h hg hh hgf hhf hsm => by
    rw [hDtN g h hg hh hgf hhf hsm, sub_self, abs_zero, zero_mul]
  have hmode_zero : ∀ (α : ℝ) (ξ' : R3), ξ' 0 = 0 →
      ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
          ((1 - Real.cos (2 * α * (x 0 + L / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ = 0 := fun α ξ' hξ'0 => by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    rw [zero_add]
    set B : ℝ := Real.exp (L * (|α| + ‖ξ'‖))
    have hB_pos : 0 < B := Real.exp_pos _
    set C_err : ℝ := (2 : ℝ) ^ (m + 2) * (((2 : ℝ) ^ m / (m.factorial : ℝ)) *
      (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)))
    have hCerr_nn : 0 ≤ C_err := by
      have := helmErrConst_nonneg (L := L) hMa hk.1.le N; dsimp only [C_err]; positivity
    set ε : ℝ := min (helmPolyRadius L M_a N k / ((m : ℝ) * B)) (τ / (C_err + 1))
    have hε_pos : 0 < ε :=
      lt_min (div_pos (helmPolyRadius_pos hMa hk.1.le N) (mul_pos hm_pos hB_pos))
        (div_pos hτ (by linarith))
    have hsmall : ε * (m : ℝ) * B ≤ helmPolyRadius L M_a N k := by
      calc ε * (m : ℝ) * B = ε * ((m : ℝ) * B) := by ring
        _ ≤ (helmPolyRadius L M_a N k / ((m : ℝ) * B)) * ((m : ℝ) * B) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos hm_pos hB_pos).le
        _ = helmPolyRadius L M_a N k := div_mul_cancel₀ _ (mul_pos hm_pos hB_pos).ne'
    have hfb := pdHelm_one_sub_cos_cgo_bound hL hk hk_ge hMa hε_pos le_rfl hm2 hmN ha_c hb_c ha_b
      hb_b hagree hDtN_zero hξ'0 hsmall
    dsimp only at hfb
    have hbd : (2 : ℝ) ^ (m + 2) *
        (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
            (0 * (Real.sqrt (L ^ 3) * (1 + 2 * (1 + k + |α| + ‖ξ'‖)) * B)) +
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) =
        C_err * ε := by dsimp only [C_err, B]; ring
    rw [hbd] at hfb
    have hCε : C_err * ε ≤ τ := by
      calc C_err * ε ≤ (C_err + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
        _ ≤ (C_err + 1) * (τ / (C_err + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = τ := mul_div_cancel₀ _ (by linarith)
    exact hfb.trans hCε
  have hboxF : ∀ ξ : R3, boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ) = 0 := fun ξ => by
    have hnorm0 : ‖boxFourier3D L (fun z => W (pdFoldCoord0 L z)) (-ξ)‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun τ hτ => ?_
      rw [zero_add]
      set ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
      have hξ'0 : ξ' 0 = 0 := rfl
      set M : ℕ := Nat.floor (L ^ 4 * M_dW / (2 * Real.pi * τ)) + 1
      have hM_ge1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
      have hM_gt : L ^ 4 * M_dW / (2 * Real.pi * τ) < (M : ℝ) := by
        dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
      have hsub := norm_boxFourier3D_pdFoldCoord0_le_sub hL hW_cd.continuous ξ M
      dsimp only at hsub
      rw [hmode_zero (ξ 0 / 4) ξ' hξ'0, hmode_zero (Real.pi * (M : ℝ) / L) ξ' hξ'0,
        zero_add, zero_add] at hsub
      have hibp := pdBoxIntegral_mul_cos_two_pi_m_le hL hMdW_nn hW_cd hW_db hξ'0 hM_ge1
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle_τ : L ^ 4 * M_dW / (2 * Real.pi * (M : ℝ)) ≤ τ := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi * τ)).mp hM_gt
        linarith
      exact hsub.trans (hibp.trans hle_τ)
    exact norm_le_zero_iff.mp hnorm0
  have hfold_zero := eq_zero_on_closedBox3_of_boxFourier_eq_zero hL
    (f := fun z => W (pdFoldCoord0 L z)) (hW_cd.continuous.comp (continuous_pdFoldCoord0 L)) hboxF
  have hW_zero : ∀ x ∈ closedBox3 L, W x = 0 := fun x hx => by
    set z : R3 := WithLp.toLp 2 ![(x 0 + L / 2) / 2, x 1, x 2]
    have hz_mem : z ∈ closedBox3 L := pdh_mem_closedBox3_of_coord fun j => by
      fin_cases j
      · change -L / 2 ≤ (x 0 + L / 2) / 2 ∧ (x 0 + L / 2) / 2 ≤ L / 2
        have h0 := pdh_mem_closedBox3_coord hx 0
        exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · exact pdh_mem_closedBox3_coord hx 1
      · exact pdh_mem_closedBox3_coord hx 2
    have hfold_eq : pdFoldCoord0 L z = x := by
      have h0 := (pdh_mem_closedBox3_coord hx 0).1
      ext j; fin_cases j
      · change |2 * ((x 0 + L / 2) / 2)| - L / 2 = x 0
        rw [show 2 * ((x 0 + L / 2) / 2) = x 0 + L / 2 by ring, abs_of_nonneg (by linarith)]; ring
      · rfl
      · rfl
    rw [← hfold_eq]; exact hfold_zero z hz_mem
  have hpos_eq : ∀ x ∈ closedBox3 L, -L / 2 < x 0 → a m x = b m x := fun x hx hgt => by
    have hWx := hW_zero x hx
    dsimp only [W] at hWx
    have hsin_pos : 0 < Real.sin ((Real.pi / (2 * L)) * (x 0 + L / 2)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (by linarith)) ?_
      have h0 := (pdh_mem_closedBox3_coord hx 0).2
      have h1 : (Real.pi / (2 * L)) * (x 0 + L / 2) ≤ (Real.pi / (2 * L)) * L :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (Real.pi / (2 * L)) * L = Real.pi / 2 := by field_simp [hL.ne']
      linarith [Real.pi_pos]
    have hsub0 : a m x - b m x = 0 :=
      (mul_eq_zero.mp hWx).resolve_right (pow_ne_zero _ hsin_pos.ne')
    linarith
  intro x hx
  by_cases hgt : -L / 2 < x 0
  · exact hpos_eq x hx hgt
  · -- `x 0 = -L / 2`: approximate from the interior along `x_n = (x 0 + L / (n + 2), x 1, x 2)`!
    have hx0 : x 0 = -L / 2 := le_antisymm (not_lt.mp hgt) (pdh_mem_closedBox3_coord hx 0).1
    let seq : ℕ → R3 := fun n => WithLp.toLp 2 ![-L / 2 + L / ((n : ℝ) + 2), x 1, x 2]
    have hseq_tend : Tendsto seq atTop (𝓝 x) := by
      have heq : seq = fun n : ℕ => x + (L / ((n : ℝ) + 2)) • b3 0 := by
        ext n j; fin_cases j
        · change -L / 2 + L / ((n : ℝ) + 2) = x 0 + (L / ((n : ℝ) + 2)) * (b3 0) 0
          rw [hx0]; simp [b3, EuclideanSpace.basisFun_apply]
        · change x 1 = x 1 + (L / ((n : ℝ) + 2)) * (b3 0) 1
          simp [b3, EuclideanSpace.basisFun_apply]
        · change x 2 = x 2 + (L / ((n : ℝ) + 2)) * (b3 0) 2
          simp [b3, EuclideanSpace.basisFun_apply]
      rw [heq]
      have hlim : Tendsto (fun n : ℕ => L / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := x)).add (hlim.smul_const (b3 0))
    have hseq_eq : ∀ n : ℕ, a m (seq n) - b m (seq n) = 0 := fun n => by
      have hmem : seq n ∈ closedBox3 L := pdh_mem_closedBox3_of_coord fun j => by
        fin_cases j
        · change -L / 2 ≤ -L / 2 + L / ((n : ℝ) + 2) ∧ -L / 2 + L / ((n : ℝ) + 2) ≤ L / 2
          have hpos : 0 < L / ((n : ℝ) + 2) := div_pos hL (by positivity)
          have hleL : L / ((n : ℝ) + 2) ≤ L := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact ⟨by linarith, by linarith⟩
        · exact pdh_mem_closedBox3_coord hx 1
        · exact pdh_mem_closedBox3_coord hx 2
      have hgt_n : -L / 2 < (seq n) 0 := by
        change -L / 2 < -L / 2 + L / ((n : ℝ) + 2)
        linarith [div_pos hL (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      linarith [hpos_eq (seq n) hmem hgt_n]
    have hdiff_tend : Tendsto (fun n => a m (seq n) - b m (seq n)) atTop (𝓝 (a m x - b m x)) :=
      (((ha_c m hm_mem).sub (hb_c m hm_mem)).continuousAt).tendsto.comp hseq_tend
    have hzero_tend : Tendsto (fun n => a m (seq n) - b m (seq n)) atTop (𝓝 0) := by
      simp_rw [hseq_eq]; exact tendsto_const_nhds
    linarith [tendsto_nhds_unique hdiff_tend hzero_tend]

/-- **HEADLINE THEOREM 3 (Simultaneous Inductive Uniqueness from Local Partial-Data `Γ × Γ`
Nonlinear Helmholtz DtN Measurements at ANY Single Spectral-Gap Wavenumber `k ≥ π / L`):**
If two `C¹` polynomial nonlinearities `a_2, …, a_N, b_2, …, b_N` have identical realizable weak
`H¹` nonlinear Helmholtz DtN maps restricted to traces `g` and tests `h` BOTH vanishing on the
single inaccessible face `Γ₀ = {x 0 = -L / 2}`, then **`a_m x = b_m x` simultaneously for EVERY
`2 ≤ m ≤ N` and EVERY `x ∈ closedBox3 L`**! -/
theorem partialData_nonlinear_helmholtz_simultaneous_uniqueness_3D
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hk_ge : Real.pi / L ≤ k)
    (hMa : 0 ≤ M_a) (N : ℕ)
    {a b : ℕ → R3 → ℝ}
    (ha_cd : ∀ j ∈ Finset.Icc 2 N, ContDiff ℝ 1 (a j))
    (hb_cd : ∀ j ∈ Finset.Icc 2 N, ContDiff ℝ 1 (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_f : VanishesFace0 L g) (_hh_f : VanishesFace0 L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      weakHelmPolyDtN hL hk hMa N (fun j hj => (ha_cd j hj).continuous) ha_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
      weakHelmPolyDtN hL hk hMa N (fun j hj => (hb_cd j hj).continuous) hb_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ m ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a m x = b m x := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_mem
    have ⟨hm2, hmN⟩ := Finset.mem_Icc.mp hm_mem
    have hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x := fun j hj2 hjm =>
      ih j hjm (Finset.mem_Icc.mpr ⟨hj2, le_trans hjm.le hmN⟩)
    exact partialData_nonlinear_helmholtz_step_uniqueness_3D hL hk hk_ge hMa hm2 hmN
      (fun j hj => (ha_cd j hj).continuous) (fun j hj => (hb_cd j hj).continuous)
      ha_b hb_b (ha_cd m hm_mem) (hb_cd m hm_mem) hagree hDtN

/-- **HEADLINE THEOREM 4 (Non-Vacuous Concrete 3D Scalar Kerr Partial-Data `Γ × Γ` Witness Across
the Unbounded Spectral-Gap Sequence `k_M = π √(M + 1/2)` for ALL `M ≥ 4`):**
On `Q_1` with `N = 3`, `M_a = 1`, for the genuine 3D scalar Kerr equation
`-Δ u - k_M² u + slBump3D(x) u³ = 0` vs. the linear Helmholtz equation `-Δ u - k_M² u = 0`, for
**EVERY `M ≥ 4`**:
1. `2 π ≤ k_M` (inside the full uniform-in-`k` partial-data increasing-stability regime!),
   `IsHelmholtzSpectralGap 1 k_M`, and `a_3 0 = 1 ≠ 0 = b_3 0`;
2. A nonzero face-vanishing trace `c * (x 0 + 1 / 2) * cornerSqTrace 1 x` (`c > 0`, vanishing
   identically on `Γ₀ = {x 0 = -1 / 2}`) admits a realizable weak `H¹(Q_1) ∩ C(closedBox3 1)`
   solution satisfying **BOTH** boundary realization AND full weak-`H¹` small-solution uniqueness;
3. There exist `C²` traces `g, h` **BOTH vanishing on the inaccessible face `x 0 = -1 / 2`** at
   which the Kerr and linear nonlinear Helmholtz weak `H¹` DtN maps are **STRICTLY DISTINCT**! -/
theorem concrete_partialData_nonlinear_helmholtz_kerr_witness_3D {M : ℕ} (hM : 4 ≤ M) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let k : ℝ := halfIntWavenumber 1 M
    let hk : IsHelmholtzSpectralGap 1 k := isHelmholtzSpectralGap_halfIntWavenumber hL M
    let hMa : (0 : ℝ) ≤ 1 := by norm_num
    let a : ℕ → R3 → ℝ := fun j => if j = 3 then slBump3D else fun _ => 0
    let b : ℕ → R3 → ℝ := fun _ _ => 0
    let ha_cd : ∀ j ∈ Finset.Icc 2 3, ContDiff ℝ 1 (a j) := fun j _ => by
      dsimp only [a]; split_ifs
      · exact slBump3D_contDiff.of_le (by norm_num)
      · exact contDiff_const
    let hb_cd : ∀ j ∈ Finset.Icc 2 3, ContDiff ℝ 1 (b j) := fun _ _ => contDiff_const
    let ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j) := fun j hj => (ha_cd j hj).continuous
    let hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j) := fun j hj => (hb_cd j hj).continuous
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
    let hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |b j x| ≤ 1 := fun _ _ _ _ => by simp [b]
    (2 * Real.pi / 1 ≤ k ∧ a 3 0 = 1 ∧ b 3 0 = 0) ∧
    (∃ c : ℝ, 0 < c ∧
      VanishesFace0 1 (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x) ∧
      ∃ (hg : ContDiff ℝ 2 (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x))
        (hsm : ‖weakHelmLiftCB hL hk (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x) hg‖ ≤
          helmPolyRadius 1 1 3 k),
        weakHelmPolySolH1 hL hk hMa 3 ha_c ha_b hg hsm -
          embH1 1 hL (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x)
            (hg.of_le (by norm_num)) ∈ H10Box3 1 hL ∧
        ∀ (w : H1Box3 1) (v : C(closedBox3 1, ℝ)),
          ‖v‖ ≤ 2 * helmPolyRadius 1 1 3 k →
          w - embH1 1 hL (fun x : R3 => c * (x 0 + 1 / 2) * cornerSqTrace 1 x)
            (hg.of_le (by norm_num)) ∈ H10Box3 1 hL →
          h1ValLp 1 w =
            (memLp_two_μBox3_of_continuous 1 (continuous_extBox3 hL v)).toLp (extBox3 hL v) →
          (∀ φ : H10Box3 1 hL,
            ⟪h1GradLp 1 w, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 w, h1ValLp 1 φ.1⟫_ℝ +
              ⟪(memLp_two_μBox3_of_continuous 1
                (continuous_polyNonlin ha_c (continuous_extBox3 hL v))).toLp
                (polyNonlin 3 a (extBox3 hL v)), h1ValLp 1 φ.1⟫_ℝ = 0) →
          v = weakHelmPolySolC hL hk hMa 3 ha_c ha_b hg hsm ∧
          w = weakHelmPolySolH1 hL hk hMa 3 ha_c ha_b hg hsm) ∧
    (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
       VanishesFace0 1 g ∧ VanishesFace0 1 h ∧
       ∃ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius 1 1 3 k),
         weakHelmPolyDtN hL hk hMa 3 ha_c ha_b hg hsm
             (embH1 1 hL h (hh.of_le (by norm_num))) ≠
           weakHelmPolyDtN hL hk hMa 3 hb_c hb_b hg hsm
             (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL k hk hMa a b ha_cd hb_cd ha_c hb_c hsl_b ha_b hb_b
  have hb0 : slBump1D 0 = 1 := slBump1D.one_of_mem_closedBall (by simp [slBump1D])
  have ha30 : a 3 0 = 1 := by simp [a, slBump3D, hb0]
  have hb30 : b 3 0 = 0 := rfl
  have hk_ge2 : 2 * Real.pi / 1 ≤ k := by
    have hge := halfIntWavenumber_ge_sqrt hL M
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsqrt : (2 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hM4
    have h1 : 2 * Real.pi ≤ Real.pi * Real.sqrt (M : ℝ) := by nlinarith [Real.pi_pos]
    have h2 : Real.pi / 1 * Real.sqrt (M : ℝ) = Real.pi * Real.sqrt (M : ℝ) := by ring
    linarith
  have hk_pi : Real.pi / 1 ≤ k := by linarith [Real.pi_pos]
  refine ⟨⟨hk_ge2, ha30, hb30⟩, ?_, ?_⟩
  · -- Part 2: Nonzero face-vanishing trace `c * (x 0 + 1 / 2) * cornerSqTrace 1 x`
    let g₀ : R3 → ℝ := fun x => (x 0 + 1 / 2) * cornerSqTrace 1 x
    have hg₀ : ContDiff ℝ 2 g₀ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add contDiff_const).mul
        ((contDiff_cornerSqTrace 1).of_le (by norm_num))
    set M_lift : ℝ := ‖weakHelmLiftCB hL hk g₀ hg₀‖
    set c : ℝ := helmPolyRadius 1 1 3 k / (M_lift + 1)
    have hc_pos : 0 < c :=
      div_pos (helmPolyRadius_pos hMa hk.1.le 3) (by positivity)
    let g_face : R3 → ℝ := fun x => c * (x 0 + 1 / 2) * cornerSqTrace 1 x
    have hg_eq : g_face = fun x => c * g₀ x := funext fun x => by dsimp only [g_face, g₀]; ring
    have hg : ContDiff ℝ 2 g_face := by rw [hg_eq]; exact contDiff_const.mul hg₀
    have hg_face0 : VanishesFace0 1 g_face := fun x hx => by
      dsimp only [g_face]; rw [hx]; ring
    have hsm : ‖weakHelmLiftCB hL hk g_face hg‖ ≤ helmPolyRadius 1 1 3 k := by
      have hlin : weakHelmLiftCB hL hk g_face hg = c • weakHelmLiftCB hL hk g₀ hg₀ := by
        ext ⟨x, hx⟩
        change weakHelmLiftC 1 k g_face x = c * weakHelmLiftC 1 k g₀ x
        unfold weakHelmLiftC
        have hhop : helmOpR k g_face = fun y => c * helmOpR k g₀ y := funext fun y => by
          rw [hg_eq]; unfold helmOpR laplacianR
          have hdd : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun w => c * g₀ w)) y =
              c * dirDerivR b3 j (dirDerivR b3 j g₀) y := fun j => by
            have h1 : dirDerivR b3 j (fun w => c * g₀ w) = fun w => c * dirDerivR b3 j g₀ w := by
              ext w; unfold dirDerivR
              have hfd := ((hg₀.differentiable (by norm_num) w).hasFDerivAt).const_mul c
              rw [hfd.fderiv]; simp only [smul_apply, smul_eq_mul]
            rw [h1]
            have hd1 : DifferentiableAt ℝ (dirDerivR b3 j g₀) y := by
              have hcd1 : ContDiff ℝ 1 (dirDerivR b3 j g₀) := by
                have heq : dirDerivR b3 j g₀ =
                    fun w => (ContinuousLinearMap.apply ℝ ℝ (b3 j)) (fderiv ℝ g₀ w) := rfl
                rw [heq]
                exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
                  (hg₀.fderiv_right (by norm_num))
              exact hcd1.differentiable (by norm_num) y
            have hfd := hd1.hasFDerivAt.const_mul c
            change (fderiv ℝ (fun w => c * dirDerivR b3 j g₀ w) y) (b3 j) =
              c * (fderiv ℝ (dirDerivR b3 j g₀) y) (b3 j)
            rw [hfd.fderiv]; simp only [smul_apply, smul_eq_mul]
          simp_rw [hdd, ← Finset.mul_sum]; ring
        rw [hhop, helmGreenC_smul]; rw [hg_eq]; ring
      rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c]
      calc helmPolyRadius 1 1 3 k / (M_lift + 1) * M_lift
          ≤ helmPolyRadius 1 1 3 k / (M_lift + 1) * (M_lift + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (div_pos (helmPolyRadius_pos hMa hk.1.le 3) (by positivity)).le
        _ = helmPolyRadius 1 1 3 k := div_mul_cancel₀ _ (by positivity)
    refine ⟨c, hc_pos, hg_face0, hg, hsm, weakHelmPolySolH1_sub_mem hL hk hMa 3 ha_c ha_b hg hsm,
      fun w v hv hw hval hpde =>
        weakHelmPolySolH1_unique_of_weak_pde hL hk hMa 3 ha_c ha_b hg hsm hv hw hval hpde⟩
  · -- Part 3: Genuine `Γ × Γ` DtN separation on face-vanishing `g, h`!
    by_contra hno
    push Not at hno
    have huniq := partialData_nonlinear_helmholtz_simultaneous_uniqueness_3D hL hk hk_pi hMa 3
      ha_cd hb_cd ha_b hb_b fun g h hg hh hgf hhf hsm => hno g h hg hh hgf hhf hsm
    have h0mem : (0 : R3) ∈ closedBox3 1 :=
      pdh_mem_closedBox3_of_coord fun j => by simp; norm_num
    have heq := huniq 3 (by simp) 0 h0mem
    rw [ha30, hb30] at heq
    norm_num at heq

end MathlibExt.Analysis.Scattering.PartialDataNonlinearHelmholtzIncreasingStability3D
