/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Disjoint Single-Face (`F_+ × F_-`) Wavenumber-Increasing Stability & Uniqueness for the
3D Polynomial Nonlinear Helmholtz / Kerr Problem

**Track I (`DISJOINT-FACE-NONLINEAR-HELMHOLTZ-INCREASING-STAB-3D`) Rung 1 — Waveguide-Propagation
Transition Breaking the Elliptic `k = 0` Double-Log Bottleneck on Disjoint Opposite Faces**

On the 3D cube `Q_L = (-L/2, L/2]³`, let `F_+ = {x ∈ ∂Q_L : x 0 = +L / 2}` be the **single source
face** and `F_- = {x ∈ ∂Q_L : x 0 = -L / 2}` be the **disjoint opposite receiver face**
(`F_+ ∩ F_- = ∅`, separated by distance `L > 0`). We consider the 3D polynomial nonlinear
Helmholtz / scalar Kerr equation
$$-\Delta u - k^2 u + \sum_{j=2}^N a_j(x)\, u^j = 0 \quad \text{in } Q_L,
\qquad u - g \in H^1_0(Q_L)$$
at any spectral-gap wavenumber `k ≥ π / L`, with noisy realizable weak `H¹(Q_L) ∩ C(closedBox3 L)`
nonlinear Dirichlet-to-Neumann (DtN) measurements `Λ_{a,k}(g, h)` restricted **exclusively** to
Dirichlet sources `g` supported on `F_+` (`VanishesOffTopFace L g`) and Neumann receiver tests `h`
supported on the disjoint opposite face `F_-` (`VanishesOffBotFace L h`).

At `k = 0`, all single-face harmonic modes on `Q_L` are evanescent (`sinh`), forcing an
exponentially severe double-logarithmic `(log log(1 / δ))^{-1/5}` stability barrier. For `k > 0`,
transverse modes with `μ(a, b) = (π / L) √((a + 1)² + (b + 1)²) < k` transition into **propagating
waveguide modes** (`sin(ω_k(a, b)(x 0 ± L/2))`, zero exponential growth!), breaking the double-log
barrier into **polynomial-in-`k` Hölder + `O(k^{-1/5})` algebraic increasing stability**:

1. **Exact Propagating & Evanescent Single-Face Helmholtz Waveguide Modes:**
   `topFaceHelmProp` / `botFaceHelmProp` (`μ < k`, zero exponential growth) and
   `topFaceHelmEvan` / `botFaceHelmEvan` (`μ > k`, evanescent tail), each solving `helmOpR k = 0`
   exactly on `ℝ³` with single-face boundary support.
2. **3D Neumann Cosine Parseval & Bessel `H¹` Bounds (`neuCos3D_parseval`):**
   Complete orthonormal 3D Neumann cosine basis paired with the 3D Dirichlet sine basis
   `dirSine3D`, enabling **100% unweighted** recovery for BOTH quadratic (`m = 2`, Dirichlet sine)
   and cubic Kerr (`m = 3`, Neumann cosine) nonlinearities in the propagating regime, AND
   **100% unweighted** recovery for **EVERY `m ≥ 2`** in the evanescent regime.
3. **Fixed-Receiver Propagating Waveguide Resonance
   (`disjointFace_nonlinear_helmholtz_propagating_increasing_stability_3D`):**
   - Even `m = 2 + 2r`: 3-mode propagating triple (`ω₁ + ω₂ ≈ ω₃ + N₀`, `2 ω₃ ≤ 1.89 R_k`) with
     zero phase search (`ΔB₃ = 1`), separating all `j ≥ 1` filler harmonics in one triangle
     inequality.
   - Odd `m = 3 + 2r` (including **unweighted cubic Kerr `m = 3`**): symmetric-pair 4-mode
     propagating quadruple (`ω₁ + ω₂ + ω₃ ≈ ω₄ + N₀`, `2 ω₄ ≤ 1.75 R_k`) with zero phase search
     (`ΔA₄ = 1`) and `O(R_k^{-1/2})` fine-knob accuracy.
   - Yields `|∫_{Q_L} W_m (a_m - b_m) φ| ≤ (C₁ (1 + k)^{C₂} δ^{1/(m+1)} + C₃ / k^{1/5}) ‖embH1 φ‖`,
     with `W_2 = W_3 ≡ 1` (100% unweighted!).
4. **Zero-Filler `m`-Mode Evanescent Stability & Uniform Hybrid Increasing Stability:**
   - `disjointFace_nonlinear_helmholtz_evanescent_stability_3D`: **100% unweighted**
     `O((log log(1 / δ))^{-1/5})` stability for ALL `m ≥ 2` at any fixed spectral-gap `k ≥ π / L`.
   - `disjointFace_nonlinear_helmholtz_hybrid_increasing_stability_3D`: **uniform** hybrid bound
     `C₁ (1 + k)^{C₂} δ^{1/(m+1)} + C₃ / (k^{1/5} + (log log(1 / δ))^{1/5})` across ALL
     spectral-gap `k ≥ π / L` and ALL `0 < δ ≤ 1 / 27`, with constants independent of `k` and `δ`.
5. **Exact Simultaneous Inductive Uniqueness for Arbitrary Continuous Nonlinearities & Non-Vacuous
   Disjoint-Face 3D Cubic Kerr Witness:**
   `disjointFace_nonlinear_helmholtz_simultaneous_uniqueness_3D` (zero `C¹` hypothesis!) and
   `concrete_disjointFace_nonlinear_helmholtz_kerr_witness_3D`.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology Polynomial
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D

/-! ### Section 1: Disjoint Faces, 3D Neumann Cosine Basis & Parseval/Bessel Bounds -/

/-- A function `g : R3 → ℝ` vanishes on all five faces `∂Q_L \ F_+` (`F_+ = {x 0 = L/2}`). -/
def VanishesOffTopFace (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 0 = -L / 2 ∨ x 1 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → g x = 0

/-- A function `h : R3 → ℝ` vanishes on all five faces `∂Q_L \ F_-` (`F_- = {x 0 = -L/2}`). -/
def VanishesOffBotFace (L : ℝ) (h : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 0 = L / 2 ∨ x 1 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → h x = 0

lemma dfh_mem_closedBox3_of_coord {L : ℝ} {x : R3}
    (hx : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
  ext j
  have h1 : ⟪b3 j, boxCoordEquiv b3 (fun i => x i)⟫_ℝ = x j := boxCoordEquiv_inner b3 _ j
  have h2 := sl_inner_b3 j (boxCoordEquiv b3 (fun i => x i))
  linarith

lemma dfh_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨c, hc, rfl⟩
  have h1 := hc j trivial
  have h2 : (boxCoordEquiv b3 c) j = c j := by
    rw [← sl_inner_b3 j, boxCoordEquiv_inner]
  rwa [h2]

lemma dfh_boxSetND_subset_closedBox3 {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) :
    x ∈ closedBox3 L := by
  refine dfh_mem_closedBox3_of_coord fun j => ?_
  have hj := hx j; rw [sl_inner_b3 j] at hj
  exact ⟨hj.1.le, hj.2⟩

private lemma dfh_integral_boxSetND_eq_iterated_real {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) := by
  have hC := integral_boxSetND_eq_iterated b3 hL j (Complex.continuous_ofReal.comp hf)
  have hL_eq : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L, f x : ℝ) : ℂ) := integral_ofReal
  have hR_eq : (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2),
        ((f (boxPoint b3 j t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ) := by
    have hin : ∀ y : Fin 2 → ℝ,
        (∫ t in (-L / 2)..(L / 2), ((f (boxPoint b3 j t y) : ℝ) : ℂ)) =
          ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ) := fun _ =>
      intervalIntegral.integral_ofReal
    simp_rw [hin]; exact integral_ofReal
  exact Complex.ofReal_injective (hL_eq.symm.trans (hC.trans hR_eq))

private lemma dfh_continuous_boxPoint_coord (j : Fin 3) (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => boxPoint b3 j t y) := by
  have hfun : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
    funext fun t => boxPoint_eq_add_smul b3 j t y
  rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma dfh_continuous_boxPoint_pair (j : Fin 3) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) := by
  have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) =
      fun p => p.2 • b3 j + ∑ r : Fin 2, p.1 r • b3 (j.succAbove r) := funext fun p => by
    ext i
    have hcoord : (boxPoint b3 j p.2 p.1) i = ⟪b3 i, boxPoint b3 j p.2 p.1⟫_ℝ :=
      (sl_inner_b3 i _).symm
    have hrhs : (p.2 • b3 j + ∑ r : Fin 2, p.1 r • b3 (j.succAbove r)) i =
        ⟪b3 i, p.2 • b3 j + ∑ r : Fin 2, p.1 r • b3 (j.succAbove r)⟫_ℝ :=
      (sl_inner_b3 i _).symm
    rw [hcoord, hrhs, inner_add_right, inner_smul_right, inner_sum]
    by_cases hi : i = j
    · subst hi
      rw [boxPoint_inner_same b3 i p.2 p.1, b3.inner_eq_one, mul_one]
      have h0 : ∑ r : Fin 2, ⟪b3 i, p.1 r • b3 (i.succAbove r)⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun r _ => by
          rw [inner_smul_right, b3.inner_eq_zero (i.succAbove_ne r).symm, mul_zero]
      linarith
    · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [boxPoint_inner_succAbove b3 j p.2 p.1 r₀,
        b3.inner_eq_zero (j.succAbove_ne r₀), mul_zero, zero_add]
      rw [Finset.sum_eq_single r₀]
      · rw [inner_smul_right, b3.inner_eq_one, mul_one]
      · intro r _ hne
        rw [inner_smul_right,
          b3.inner_eq_zero (fun h => hne (j.succAbove_right_injective h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ r₀) h
  rw [hfun]
  exact (continuous_snd.smul continuous_const).add
    (sl_cont_finset_sum Finset.univ fun r _ =>
      ((continuous_apply r).comp continuous_fst).smul continuous_const)

private lemma dfh_boxPoint_mem_closedBox3 {L : ℝ} (j : Fin 3) {t : ℝ} {y : Fin 2 → ℝ}
    (ht : t ∈ Set.Icc (-L / 2) (L / 2)) (hy : y ∈ boxCube 2 L) :
    boxPoint b3 j t y ∈ closedBox3 L :=
  dfh_mem_closedBox3_of_coord fun i => by
    rw [← sl_inner_b3 i]
    by_cases hi : i = j
    · subst hi; rw [boxPoint_inner_same b3 i t y]; exact ht
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [boxPoint_inner_succAbove b3 j t y r]
      have hyr := hy r trivial; exact ⟨hyr.1.le, hyr.2⟩

/-- Weight `w(0) = 1`, `w(n) = 2` (`n ≥ 1`) for the `L²`-normalized 1D Neumann cosine basis. -/
def neuWeight (n : ℕ) : ℝ := if n = 0 then 1 else 2

lemma neuWeight_pos (n : ℕ) : 0 < neuWeight n := by
  unfold neuWeight; split_ifs <;> norm_num

lemma neuWeight_le_two (n : ℕ) : neuWeight n ≤ 2 := by
  unfold neuWeight; split_ifs <;> norm_num

/-- `L²`-normalized 1D Neumann cosine basis on `[-L/2, L/2]`:
`neuCos1D L n t = √(neuWeight n / L) * cos(π * n * (t + L/2) / L)`. -/
noncomputable def neuCos1D (L : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (neuWeight n / L) * Real.cos (Real.pi * (n : ℝ) * (t + L / 2) / L)

/-- 3D `L²`-normalized Neumann cosine eigenfunction on `Q_L`. -/
noncomputable def neuCos3D (L : ℝ) (n : Fin 3 → ℕ) (x : R3) : ℝ :=
  neuCos1D L (n 0) (x 0) * neuCos1D L (n 1) (x 1) * neuCos1D L (n 2) (x 2)

/-- 3D Neumann cosine coefficient `⟨f, neuCos3D L n⟩_{L²(Q_L)}`. -/
noncomputable def neuCosCoeff (L : ℝ) (f : R3 → ℝ) (n : Fin 3 → ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, f x * neuCos3D L n x

/-- 3D Neumann eigenvalue `(π / L)² * (n₀² + n₁² + n₂²)`. -/
noncomputable def neuEig3D (L : ℝ) (n : Fin 3 → ℕ) : ℝ :=
  (Real.pi / L) ^ 2 * (((n 0 : ℝ) ^ 2) + ((n 1 : ℝ) ^ 2) + ((n 2 : ℝ) ^ 2))

lemma neuEig3D_nonneg (L : ℝ) (n : Fin 3 → ℕ) : 0 ≤ neuEig3D L n := by
  unfold neuEig3D; positivity

lemma abs_neuCos1D_le {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ) :
    |neuCos1D L n t| ≤ Real.sqrt (2 / L) := by
  unfold neuCos1D
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (neuWeight n / L) * |Real.cos (Real.pi * (n : ℝ) * (t + L / 2) / L)|
      ≤ Real.sqrt (neuWeight n / L) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (neuWeight n / L) := mul_one _
    _ ≤ Real.sqrt (2 / L) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two n) hL.le)

lemma neuCos1D_contDiff (L : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (neuCos1D L n) := by
  unfold neuCos1D
  exact contDiff_const.mul (Real.contDiff_cos.comp
    ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const L))

lemma neuCos3D_contDiff (L : ℝ) (n : Fin 3 → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (neuCos3D L n) := by
  unfold neuCos3D
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => neuCos1D L (n 0) (x 0)) :=
    (neuCos1D_contDiff L (n 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => neuCos1D L (n 1) (x 1)) :=
    (neuCos1D_contDiff L (n 1)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => neuCos1D L (n 2) (x 2)) :=
    (neuCos1D_contDiff L (n 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma integral_neuCos1D_mul {L : ℝ} (hL : 0 < L) (a b : ℕ) :
    ∫ t in (-L / 2)..(L / 2), neuCos1D L a t * neuCos1D L b t = if a = b then 1 else 0 := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hcos_int : ∀ m : ℕ, m ≠ 0 →
      ∫ t in (-L / 2)..(L / 2), Real.cos (Real.pi * (m : ℝ) * (t + L / 2) / L) = 0 := by
    intro m hm
    set ω : ℝ := Real.pi * (m : ℝ) / L
    have hω_ne : ω ≠ 0 := by
      dsimp only [ω]
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hm)) hL_ne
    have hfun : (fun t : ℝ => Real.cos (Real.pi * (m : ℝ) * (t + L / 2) / L)) =
        fun t => Real.cos (ω * (t + L / 2)) := funext fun t => by dsimp only [ω]; ring_nf
    rw [hfun]
    have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => Real.sin (ω * (s + L / 2)) / ω)
          (Real.cos (ω * (t + L / 2))) t := fun t _ => by
      have h1 : HasDerivAt (fun s => ω * (s + L / 2)) ω t := by
        simpa using (hasDerivAt_id t |>.add_const (L / 2)).const_mul ω
      have h2 := (h1.sin).div_const ω
      refine h2.congr_deriv ?_; field_simp [hω_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const))
        |>.intervalIntegrable _ _)]
    have hlo : ω * (-L / 2 + L / 2) = 0 := by ring
    have hhi : ω * (L / 2 + L / 2) = (m : ℝ) * Real.pi := by
      dsimp only [ω]; field_simp [hL_ne]; ring
    rw [hlo, hhi, Real.sin_zero, Real.sin_nat_mul_pi]; ring
  have hprod : ∀ t : ℝ, neuCos1D L a t * neuCos1D L b t =
      (Real.sqrt (neuWeight a / L) * Real.sqrt (neuWeight b / L) / 2) *
        (Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L) +
         Real.cos (Real.pi * ((a : ℝ) + (b : ℝ)) * (t + L / 2) / L)) := fun t => by
    unfold neuCos1D
    have hsub := Real.cos_sub (Real.pi * (a : ℝ) * (t + L / 2) / L)
      (Real.pi * (b : ℝ) * (t + L / 2) / L)
    have hadd := Real.cos_add (Real.pi * (a : ℝ) * (t + L / 2) / L)
      (Real.pi * (b : ℝ) * (t + L / 2) / L)
    have ha1 : Real.pi * (a : ℝ) * (t + L / 2) / L - Real.pi * (b : ℝ) * (t + L / 2) / L =
        Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L := by ring
    have ha2 : Real.pi * (a : ℝ) * (t + L / 2) / L + Real.pi * (b : ℝ) * (t + L / 2) / L =
        Real.pi * ((a : ℝ) + (b : ℝ)) * (t + L / 2) / L := by ring
    rw [ha1] at hsub; rw [ha2] at hadd
    have hcos_prod : Real.cos (Real.pi * (a : ℝ) * (t + L / 2) / L) *
        Real.cos (Real.pi * (b : ℝ) * (t + L / 2) / L) =
        (Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L) +
         Real.cos (Real.pi * ((a : ℝ) + (b : ℝ)) * (t + L / 2) / L)) / 2 := by linarith
    linear_combination (Real.sqrt (neuWeight a / L) * Real.sqrt (neuWeight b / L)) * hcos_prod
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable
      (fun t => Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L))
      volume (-L / 2) (L / 2) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).div_const L)).intervalIntegrable
      _ _
  have hi2 : IntervalIntegrable
      (fun t => Real.cos (Real.pi * ((a : ℝ) + (b : ℝ)) * (t + L / 2) / L))
      volume (-L / 2) (L / 2) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).div_const L)).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  have hsum_cast : (fun t : ℝ => Real.cos (Real.pi * ((a : ℝ) + (b : ℝ)) * (t + L / 2) / L)) =
      fun t => Real.cos (Real.pi * ((a + b : ℕ) : ℝ) * (t + L / 2) / L) := by
    ext t; push_cast; rfl
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, sub_self, mul_zero, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hlen : L / 2 - -L / 2 = L := by ring
    rw [hlen]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.cast_zero, add_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, hlen]
      have hnn : 0 ≤ neuWeight 0 / L := div_nonneg (neuWeight_pos 0).le hL.le
      rw [← Real.sqrt_mul hnn, Real.sqrt_mul_self hnn]
      unfold neuWeight; simp only [↓reduceIte]; field_simp [hL_ne]; ring
    · rw [hsum_cast, hcos_int (a + a) (by omega), add_zero]
      have hnn : 0 ≤ neuWeight a / L := div_nonneg (neuWeight_pos a).le hL.le
      rw [← Real.sqrt_mul hnn, Real.sqrt_mul_self hnn]
      unfold neuWeight; simp only [ha0, ↓reduceIte]; field_simp [hL_ne]
  · simp only [hab, ↓reduceIte]
    have h2 : ∫ t in (-L / 2)..(L / 2),
        Real.cos (Real.pi * ((a : ℝ) + (b : ℝ)) * (t + L / 2) / L) = 0 := by
      rw [hsum_cast]; exact hcos_int (a + b) (by omega)
    have h1 : ∫ t in (-L / 2)..(L / 2),
        Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L) = 0 := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have heq : (fun t : ℝ => Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L)) =
            fun t => Real.cos (Real.pi * ((b - a : ℕ) : ℝ) * (t + L / 2) / L) := by
          ext t; rw [Nat.cast_sub hlt.le, ← Real.cos_neg]; congr 1; ring
        rw [heq]; exact hcos_int (b - a) (by omega)
      · have heq : (fun t : ℝ => Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L)) =
            fun t => Real.cos (Real.pi * ((a - b : ℕ) : ℝ) * (t + L / 2) / L) := by
          ext t; rw [Nat.cast_sub hgt.le]
        rw [heq]; exact hcos_int (a - b) (by omega)
    rw [h1, h2]; ring

/-! #### 3D Neumann Cosine Parseval via Continuous Even Extension on `UnitAddTorus (Fin 3)` -/

private def dfOctSign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def dfOctantMap (L : ℝ) (σ : Fin 3 → Bool) (x : R3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => dfOctSign (σ j) * (x j + L / 2))

private noncomputable def dfOctantMapInv (L : ℝ) (σ : Fin 3 → Bool) (y : R3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => dfOctSign (σ j) * y j - L / 2)

private lemma dfOctantMap_left_inv (L : ℝ) (σ : Fin 3 → Bool) :
    Function.LeftInverse (dfOctantMapInv L σ) (dfOctantMap L σ) := fun x => by
  ext j; simp only [dfOctantMapInv, dfOctantMap, WithLp.ofLp_toLp]
  cases σ j <;> simp [dfOctSign]

private lemma dfOctantMap_right_inv (L : ℝ) (σ : Fin 3 → Bool) :
    Function.RightInverse (dfOctantMapInv L σ) (dfOctantMap L σ) := fun y => by
  ext j; simp only [dfOctantMapInv, dfOctantMap, WithLp.ofLp_toLp]
  cases σ j <;> simp [dfOctSign]

private lemma dfOctantMap_measurePreserving (L : ℝ) (σ : Fin 3 → Bool) :
    MeasurePreserving (dfOctantMap L σ) volume volume := by
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t j => dfOctSign (σ j) * (t j + L / 2)
  have hg_mp : MeasurePreserving g volume volume := by
    have h1d : ∀ j : Fin 3, MeasurePreserving (fun s : ℝ => dfOctSign (σ j) * (s + L / 2))
        volume volume := fun j => by
      have htr : MeasurePreserving (fun s : ℝ => s + L / 2) volume volume :=
        measurePreserving_add_right volume (L / 2)
      cases hσ : σ j
      · have hneg : (fun s : ℝ => dfOctSign false * (s + L / 2)) =
            (fun s => -s) ∘ (fun s => s + L / 2) := funext fun s => by simp [dfOctSign]
        rw [hneg]; exact (Measure.measurePreserving_neg volume).comp htr
      · have hid : (fun s : ℝ => dfOctSign true * (s + L / 2)) = fun s => s + L / 2 :=
          funext fun s => by simp [dfOctSign]
        rw [hid]; exact htr
    exact volume_preserving_pi h1d
  have hcomp : dfOctantMap L σ = (WithLp.toLp 2) ∘ g ∘ (WithLp.ofLp (p := 2)) := rfl
  rw [hcomp]
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp
    (hg_mp.comp (PiLp.volume_preserving_ofLp (Fin 3)))

private def dfOpenBox3 (L : ℝ) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, x j ∈ Set.Ioo (-L / 2) (L / 2)}

private def dfOpenOctant3 (L : ℝ) (σ : Fin 3 → Bool) : Set R3 :=
  {y : R3 | ∀ j : Fin 3, y j ∈ if σ j then Set.Ioo (0 : ℝ) L else Set.Ioo (-L) 0}

private lemma measurableSet_dfOpenBox3 (L : ℝ) : MeasurableSet (dfOpenBox3 L) := by
  have h : dfOpenBox3 L = ⋂ j : Fin 3, (fun x : R3 => x j) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
    ext x; simp [dfOpenBox3]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma measurableSet_dfOpenOctant3 (L : ℝ) (σ : Fin 3 → Bool) :
    MeasurableSet (dfOpenOctant3 L σ) := by
  have h : dfOpenOctant3 L σ =
      ⋂ j : Fin 3, (fun y : R3 => y j) ⁻¹'
        (if σ j then Set.Ioo (0 : ℝ) L else Set.Ioo (-L) 0) := by
    ext y; simp [dfOpenOctant3]
  rw [h]
  exact MeasurableSet.iInter fun j => by
    cases σ j <;> exact measurableSet_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma df_hyperplane_null (c : ℝ) (j : Fin 3) :
    volume {y : R3 | y j = c} = 0 := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hpre : e ⁻¹' {y : R3 | y j = c} =
      Set.univ.pi (fun i => if i = j then ({c} : Set ℝ) else Set.univ) := by
    ext t; simp [e]
  have hm : MeasurableSet {y : R3 | y j = c} :=
    (measurableSet_singleton c).preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma dfOpenBox3_ae_eq_boxSetND {L : ℝ} (_hL : 0 < L) :
    (dfOpenBox3 L : Set R3) =ᵐ[volume] boxSetND b3 L := by
  have hsub : dfOpenBox3 L ⊆ boxSetND b3 L := fun x hx j => by
    rw [sl_inner_b3 j]; exact ⟨(hx j).1, (hx j).2.le⟩
  have hdiff : boxSetND b3 L \ dfOpenBox3 L ⊆ ⋃ j : Fin 3, {x : R3 | x j = L / 2} := by
    intro x ⟨hbox, hnot⟩
    simp only [dfOpenBox3, Set.mem_ofPred_eq, not_forall] at hnot
    obtain ⟨j, hj⟩ := hnot
    have hxj := hbox j; rw [sl_inner_b3 j] at hxj
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hlt : ¬ x j < L / 2 := fun h => hj ⟨hxj.1, h⟩
    linarith [hxj.2]
  exact MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp,
     measure_mono_null hdiff (measure_iUnion_null (df_hyperplane_null (L / 2)))⟩

private lemma iUnion_dfOpenOctant3_ae_eq_box2L {L : ℝ} (_hL : 0 < L) :
    (⋃ σ : Fin 3 → Bool, dfOpenOctant3 L σ) =ᵐ[volume] boxSet b3 (2 * L) := by
  have hsub : (⋃ σ : Fin 3 → Bool, dfOpenOctant3 L σ) ⊆ boxSet b3 (2 * L) := by
    intro y hy j
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hy
    rw [sl_inner_b3 j]
    have h := hσ j
    cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h <;>
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hdiff : boxSet b3 (2 * L) \ (⋃ σ : Fin 3 → Bool, dfOpenOctant3 L σ) ⊆
      (⋃ j : Fin 3, {y : R3 | y j = 0}) ∪ (⋃ j : Fin 3, {y : R3 | y j = L}) := by
    intro y ⟨hbox, hnot⟩
    by_contra hmem
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hmem
    let σ : Fin 3 → Bool := fun j => decide (0 < y j)
    apply hnot
    refine Set.mem_iUnion.mpr ⟨σ, fun j => ?_⟩
    have hj := hbox j; rw [sl_inner_b3 j] at hj
    have hne0 := hmem.1 j; have hneL := hmem.2 j
    by_cases hpos : 0 < y j
    · simp only [σ, hpos, decide_true, ↓reduceIte]
      exact ⟨hpos, lt_of_le_of_ne (by linarith [hj.2]) hneL⟩
    · simp only [σ, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [hj.1], lt_of_le_of_ne (not_lt.mp hpos) hne0⟩
  have hnull : volume ((⋃ j : Fin 3, {y : R3 | y j = 0}) ∪ (⋃ j : Fin 3, {y : R3 | y j = L})) = 0 :=
    measure_union_null (measure_iUnion_null (df_hyperplane_null 0))
      (measure_iUnion_null (df_hyperplane_null L))
  exact MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, measure_mono_null hdiff hnull⟩

/-- Triply-even continuous extension of `f : R3 → ℝ` from `[-L/2, L/2]³` to `[-L, L]³`. -/
private noncomputable def evenExt3D (L : ℝ) (f : R3 → ℝ) (y : R3) : ℂ :=
  ((f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) : ℝ) : ℂ)

private lemma continuous_evenExt3D (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    Continuous (evenExt3D L f) := by
  have hfold : Continuous (fun y : R3 => WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun j =>
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.abs).sub continuous_const)
  exact Complex.continuous_ofReal.comp (hf.comp hfold)

private lemma evenExt3D_octantMap {L : ℝ} (f : R3 → ℝ) (σ : Fin 3 → Bool) {x : R3}
    (hx : x ∈ dfOpenBox3 L) : evenExt3D L f (dfOctantMap L σ x) = (f x : ℂ) := by
  unfold evenExt3D
  congr 1; congr 1
  ext j
  simp only [dfOctantMap, WithLp.ofLp_toLp, abs_mul]
  have hs : |dfOctSign (σ j)| = 1 := by cases σ j <;> simp [dfOctSign]
  rw [hs, one_mul, abs_of_pos (by linarith [(hx j).1])]; ring

private lemma evenExt_memLp {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) (hf : Continuous f) :
    MemLp (fun τ : UnitAddTorus (Fin 3) => evenExt3D L f (torusToBox b3 (2 * L) τ))
      2 torusMeasure3 := by
  have hcomp_meas : Measurable (fun τ : UnitAddTorus (Fin 3) =>
      evenExt3D L f (torusToBox b3 (2 * L) τ)) :=
    (continuous_evenExt3D L hf).measurable.comp (measurable_torusToBox b3 (2 * L))
  obtain ⟨M, hM⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hcomp_meas.aestronglyMeasurable M (Filter.Eventually.of_forall fun τ => ?_)
  have hy := torusToBox_mem_boxSet b3 (by positivity : 0 < 2 * L) τ
  set y := torusToBox b3 (2 * L) τ
  have hfold_mem : WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2) ∈ closedBox3 L := by
    refine dfh_mem_closedBox3_of_coord fun j => ?_
    have hj := hy j; rw [sl_inner_b3 j] at hj
    have habs : |y j| ≤ L := abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
    exact ⟨by linarith [abs_nonneg (y j)], by linarith⟩
  unfold evenExt3D
  rw [Complex.norm_real]
  exact hM _ hfold_mem

private noncomputable def evenExtTorusLp {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) (hf : Continuous f) :
    Lp ℂ 2 torusMeasure3 :=
  (evenExt_memLp hL f hf).toLp _

private lemma df_mFourier_neg_eq_exp_torusToBox {L : ℝ} (hL : 0 < L) (k : Fin 3 → ℤ)
    (τ : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier (-k) τ =
      ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
        ((torusToBox b3 (2 * L) τ) j : ℂ) / (L : ℂ)) := by
  have heq_τ : ∀ j : Fin 3,
      τ j = (((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j : ℝ) :
        AddCircle (1 : ℝ)) := fun _ => by simp
  have hcoord : ∀ j : Fin 3,
      (torusToBox b3 (2 * L) τ) j =
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j :=
          fun j => by
    unfold torusToBox
    have h1 : ⟪b3 j, b3.repr.symm (WithLp.toLp 2 (fun i =>
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 i))⟫ =
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
      rw [← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa [b3, EuclideanSpace.inner_single_left] using h1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [heq_τ j, fourier_coe_apply, hcoord j]
  congr 1
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast; field_simp [hL_ne]

private lemma sum_octant_exp_eq_cosine {L : ℝ} (k : Fin 3 → ℤ) (x : R3) :
    ∑ σ : Fin 3 → Bool,
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((dfOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)) =
      (8 : ℂ) * ∏ j : Fin 3, (Real.cos (Real.pi * (k j : ℝ) * (x j + L / 2) / L) : ℂ) := by
  let g : Fin 3 → Bool → ℂ := fun j b =>
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
      ((dfOctSign b * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))
  change ∑ σ : Fin 3 → Bool, ∏ j : Fin 3, g j (σ j) = _
  rw [← Fintype.prod_sum g]
  have hfac : ∀ j : Fin 3, ∑ b : Bool, g j b =
      (2 : ℂ) * (Real.cos (Real.pi * (k j : ℝ) * (x j + L / 2) / L) : ℂ) := fun j => by
    rw [Fintype.sum_bool]
    dsimp only [g, dfOctSign]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, Complex.ofReal_neg]
    set θ : ℝ := Real.pi * (k j : ℝ) * (x j + L / 2) / L
    have hθ_c : (θ : ℂ) = (Real.pi : ℂ) * (k j : ℂ) * ((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) := by
      dsimp only [θ]; push_cast; rfl
    have h1 : -(Real.pi : ℂ) * Complex.I * (k j : ℂ) * ((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) =
        -(θ : ℂ) * Complex.I := by rw [hθ_c]; ring
    have h2 : -(Real.pi : ℂ) * Complex.I * (k j : ℂ) * -((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) =
        (θ : ℂ) * Complex.I := by rw [hθ_c]; ring
    rw [h1, h2, Complex.ofReal_cos, Complex.cos]; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma df_setIntegral_iUnion_fintype {ι : Type*} [Fintype ι] {s : ι → Set R3}
    {f : R3 → ℂ} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (hf : ∀ i, IntegrableOn f (s i) volume) :
    ∫ y in ⋃ i, s i, f y = ∑ i : ι, ∫ y in s i, f y := by
  classical
  have hsub : (⋃ i : ι, s i) = ⋃ i ∈ (Finset.univ : Finset ι), s i := by simp
  rw [hsub]
  exact MeasureTheory.integral_biUnion_finset Finset.univ (fun i _ => hs i)
    (fun i _ j _ hij => hd hij) (fun i _ => hf i)

private lemma df_octant_disjoint (L : ℝ) :
    Pairwise (Function.onFun Disjoint (dfOpenOctant3 L)) := by
  intro σ₁ σ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y h1 h2
  have hex : ∃ j : Fin 3, σ₁ j ≠ σ₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hy1 := h1 j; have hy2 := h2 j
  cases hσ1 : σ₁ j <;> cases hσ2 : σ₂ j <;>
    simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hy1 hy2 hj
  · exact absurd rfl hj
  · linarith [hy1.2, hy2.1]
  · linarith [hy1.1, hy2.2]
  · exact absurd rfl hj

private lemma df_octant_preimage (L : ℝ) (σ : Fin 3 → Bool) :
    dfOctantMap L σ ⁻¹' dfOpenOctant3 L σ = dfOpenBox3 L := by
  ext x
  simp only [Set.mem_preimage, dfOpenOctant3, dfOpenBox3, Set.mem_ofPred_eq, dfOctantMap]
  refine forall_congr' fun j => ?_
  cases σ j <;> simp only [dfOctSign, Bool.false_eq_true, ↓reduceIte,
    Set.mem_Ioo, one_mul, neg_one_mul] <;>
    (constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)

private lemma mFourierCoeff_evenExtTorusLp {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) (hf : Continuous f)
    (k : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (evenExtTorusLp hL f hf) k =
      ((1 / L ^ 3 : ℝ) : ℂ) *
        ((∫ x in boxSetND b3 L,
          f x * ∏ j : Fin 3,
            Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) : ℝ) : ℂ) := by
  have hraw : UnitAddTorus.mFourierCoeff (evenExtTorusLp hL f hf) k =
      ∫ τ, UnitAddTorus.mFourier (-k) τ *
        evenExt3D L f (torusToBox b3 (2 * L) τ) ∂torusMeasure3 := by
    rw [UnitAddTorus.mFourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [(evenExt_memLp hL f hf).coeFn_toLp] with τ hτ
    rw [evenExtTorusLp, hτ, smul_eq_mul]
  rw [hraw]
  let G : R3 → ℂ := fun y =>
    (∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) * (y j : ℂ) / (L : ℂ))) *
      evenExt3D L f y
  have hG_eq : (fun τ => UnitAddTorus.mFourier (-k) τ *
      evenExt3D L f (torusToBox b3 (2 * L) τ)) = fun τ => G (torusToBox b3 (2 * L) τ) :=
    funext fun τ => by dsimp only [G]; rw [df_mFourier_neg_eq_exp_torusToBox hL k τ]
  have hG_cont : Continuous G := by
    refine (sl_cont_finset_prod Finset.univ fun j _ => ?_).mul (continuous_evenExt3D L hf)
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).div_const _)
  rw [hG_eq, integral_torusToBox b3 (by positivity : 0 < 2 * L) hG_cont.aestronglyMeasurable]
  rw [← setIntegral_congr_set (iUnion_dfOpenOctant3_ae_eq_box2L hL)]
  have hG_int : ∀ σ : Fin 3 → Bool, IntegrableOn G (dfOpenOctant3 L σ) volume := fun σ =>
    (integrableOn_boxSetND_of_continuousC b3 (2 * L) hG_cont).mono_set (fun y hy j => by
      rw [sl_inner_b3 j]
      have h := hy j
      cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h <;>
        exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  rw [df_setIntegral_iUnion_fintype (fun σ => measurableSet_dfOpenOctant3 L σ)
    (df_octant_disjoint L) hG_int]
  have hoct_eq : ∀ σ : Fin 3 → Bool, ∫ y in dfOpenOctant3 L σ, G y =
      ∫ x in dfOpenBox3 L, (f x : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((dfOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)) := fun σ => by
    have hmp := dfOctantMap_measurePreserving L σ
    let eσ : R3 ≃ᵐ R3 :=
      { toFun := dfOctantMap L σ, invFun := dfOctantMapInv L σ
        left_inv := dfOctantMap_left_inv L σ, right_inv := dfOctantMap_right_inv L σ
        measurable_toFun := hmp.measurable
        measurable_invFun := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun j =>
            (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).sub
              measurable_const) }
    have hchg := hmp.setIntegral_preimage_emb eσ.measurableEmbedding G (dfOpenOctant3 L σ)
    rw [df_octant_preimage L σ] at hchg
    rw [← hchg]
    refine setIntegral_congr_fun (measurableSet_dfOpenBox3 L) fun x hx => ?_
    dsimp only [G]
    rw [evenExt3D_octantMap f σ hx]
    simp only [dfOctantMap, WithLp.ofLp_toLp]; ring
  simp_rw [hoct_eq]
  have hterm_int : ∀ σ : Fin 3 → Bool, IntegrableOn
      (fun x : R3 => (f x : ℂ) * ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I *
        (k j : ℂ) * ((dfOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)))
      (dfOpenBox3 L) volume := fun σ => by
    have hcont : Continuous (fun x : R3 => (f x : ℂ) * ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) *
        Complex.I * (k j : ℂ) * ((dfOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))) := by
      refine (Complex.continuous_ofReal.comp hf).mul (sl_cont_finset_prod Finset.univ fun j _ => ?_)
      exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).add
            continuous_const)))).div_const _)
    exact (integrableOn_boxSetND_of_continuousC b3 L hcont).mono_set (fun x hx j => by
      rw [sl_inner_b3 j]; exact ⟨(hx j).1, (hx j).2.le⟩)
  rw [← sl_integral_finset_sum Finset.univ (fun σ _ => hterm_int σ)]
  have hsum_fn : (fun x : R3 => ∑ σ : Fin 3 → Bool, (f x : ℂ) *
      ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
        ((dfOctSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))) =
      fun x => (8 : ℂ) *
        ((f x * ∏ j : Fin 3,
          Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)) : ℂ) :=
    funext fun x => by
      rw [← Finset.mul_sum, sum_octant_exp_eq_cosine k x]
      have hcos_abs : ∀ j : Fin 3,
          Real.cos (Real.pi * (k j : ℝ) * (x j + L / 2) / L) =
            Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) := fun j => by
        rcases Int.natAbs_eq (k j) with hpos | hneg
        · have hkr : (k j : ℝ) = ((k j).natAbs : ℝ) := by
            conv_lhs => rw [hpos]
            simp
          rw [hkr]
        · have hkr : (k j : ℝ) = -((k j).natAbs : ℝ) := by
            conv_lhs => rw [hneg]
            simp
          rw [hkr]
          have h1 : Real.pi * -((k j).natAbs : ℝ) * (x j + L / 2) / L =
              -(Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) := by ring
          rw [h1, Real.cos_neg]
      simp_rw [hcos_abs]; push_cast; ring
  rw [hsum_fn, integral_const_mul, setIntegral_congr_set (dfOpenBox3_ae_eq_boxSetND hL)]
  simp_rw [← Complex.ofReal_mul]
  have hfcos_int : IntegrableOn (fun x : R3 => f x * ∏ j : Fin 3,
      Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L
      (hf.mul (sl_cont_finset_prod Finset.univ fun j _ =>
        Real.continuous_cos.comp ((continuous_const.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).add continuous_const)).div_const L)))
  have hint_c : (∫ x in boxSetND b3 L,
      ((f x * ∏ j : Fin 3, Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L,
        f x * ∏ j : Fin 3, Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hfcos_int
  rw [hint_c, Complex.real_smul]
  set I : ℝ := ∫ x in boxSetND b3 L,
    f x * ∏ j : Fin 3, Real.cos (Real.pi * ((k j).natAbs : ℝ) * (x j + L / 2) / L)
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast; field_simp [hL_ne]; ring

/-- **3D Neumann Cosine Parseval Identity on `Q_L`:**
For any continuous `f, g : R3 → ℝ`,
`∑'_{n : Fin 3 → ℕ} neuCosCoeff L f n * neuCosCoeff L g n = ∫ x in boxSetND b3 L, f x * g x`. -/
theorem neuCos3D_parseval {L : ℝ} (hL : 0 < L) {f g : R3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n : Fin 3 → ℕ => neuCosCoeff L f n * neuCosCoeff L g n)
      (∫ x in boxSetND b3 L, f x * g x) := by
  have hpars :=
    UnitAddTorus.hasSum_prod_mFourierCoeff (evenExtTorusLp hL f hf) (evenExtTorusLp hL g hg)
  have hrhs : ∫ τ, starRingEnd ℂ (evenExtTorusLp hL f hf τ) *
      evenExtTorusLp hL g hg τ ∂torusMeasure3 =
      ((1 / L ^ 3 * ∫ x in boxSetND b3 L, f x * g x : ℝ) : ℂ) := by
    have hcongr : ∫ τ, starRingEnd ℂ (evenExtTorusLp hL f hf τ) *
        evenExtTorusLp hL g hg τ ∂torusMeasure3 =
        ∫ τ, starRingEnd ℂ (evenExt3D L f (torusToBox b3 (2 * L) τ)) *
          evenExt3D L g (torusToBox b3 (2 * L) τ) ∂torusMeasure3 := by
      refine integral_congr_ae ?_
      filter_upwards [(evenExt_memLp hL f hf).coeFn_toLp,
        (evenExt_memLp hL g hg).coeFn_toLp] with τ h1 h2
      rw [evenExtTorusLp, evenExtTorusLp, h1, h2]
    rw [hcongr]
    let H : R3 → ℂ := fun y => starRingEnd ℂ (evenExt3D L f y) * evenExt3D L g y
    have hH_val : ∀ y : R3, H y = ((f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) *
        g (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) : ℝ) : ℂ) := fun y => by
      dsimp only [H, evenExt3D]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hH_cont : Continuous H :=
      (Complex.continuous_conj.comp (continuous_evenExt3D L hf)).mul (continuous_evenExt3D L hg)
    rw [integral_torusToBox b3 (by positivity : 0 < 2 * L) hH_cont.aestronglyMeasurable]
    rw [← setIntegral_congr_set (iUnion_dfOpenOctant3_ae_eq_box2L hL)]
    have hH_int : ∀ σ : Fin 3 → Bool, IntegrableOn H (dfOpenOctant3 L σ) volume := fun σ =>
      (integrableOn_boxSetND_of_continuousC b3 (2 * L) hH_cont).mono_set (fun y hy j => by
        rw [sl_inner_b3 j]
        have h := hy j
        cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h <;>
          exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    rw [df_setIntegral_iUnion_fintype (fun σ => measurableSet_dfOpenOctant3 L σ)
      (df_octant_disjoint L) hH_int]
    have hoct : ∀ σ : Fin 3 → Bool, ∫ y in dfOpenOctant3 L σ, H y =
        ((∫ x in boxSetND b3 L, f x * g x : ℝ) : ℂ) := fun σ => by
      have hmp := dfOctantMap_measurePreserving L σ
      let eσ : R3 ≃ᵐ R3 :=
        { toFun := dfOctantMap L σ, invFun := dfOctantMapInv L σ
          left_inv := dfOctantMap_left_inv L σ, right_inv := dfOctantMap_right_inv L σ
          measurable_toFun := hmp.measurable
          measurable_invFun := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
            (measurable_pi_iff.mpr fun j =>
              (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).sub
                measurable_const) }
      have hchg := hmp.setIntegral_preimage_emb eσ.measurableEmbedding H (dfOpenOctant3 L σ)
      rw [df_octant_preimage L σ] at hchg
      rw [← hchg]
      have hcongr2 : ∫ x in dfOpenBox3 L, H (dfOctantMap L σ x) =
          ∫ x in dfOpenBox3 L, ((f x * g x : ℝ) : ℂ) := by
        refine setIntegral_congr_fun (measurableSet_dfOpenBox3 L) fun x hx => ?_
        rw [hH_val]
        have habs : WithLp.toLp 2 (fun j : Fin 3 => |(dfOctantMap L σ x) j| - L / 2) = x := by
          ext j; simp only [dfOctantMap, WithLp.ofLp_toLp, abs_mul]
          have h1 : |dfOctSign (σ j)| = 1 := by cases σ j <;> simp [dfOctSign]
          rw [h1, one_mul, abs_of_pos (by linarith [(hx j).1])]; ring
        rw [habs]
      rw [hcongr2, setIntegral_congr_set (dfOpenBox3_ae_eq_boxSetND hL)]
      exact integral_ofReal
    simp_rw [hoct, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
    rw [hcard, nsmul_eq_mul, Complex.real_smul]
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast; field_simp [hL_ne]; ring
  change HasSum _ (∫ τ, starRingEnd ℂ (evenExtTorusLp hL f hf τ) *
    evenExtTorusLp hL g hg τ ∂torusMeasure3) at hpars
  rw [hrhs] at hpars
  let rawC : (R3 → ℝ) → (Fin 3 → ℕ) → ℝ := fun h n =>
    ∫ x in boxSetND b3 L,
      h x * ∏ j : Fin 3, Real.cos (Real.pi * (n j : ℝ) * (x j + L / 2) / L)
  have hterm_re : HasSum
      (fun k : Fin 3 → ℤ => (1 / L ^ 6) * rawC f (fun j => (k j).natAbs) *
        rawC g (fun j => (k j).natAbs))
      ((1 / L ^ 3) * ∫ x in boxSetND b3 L, f x * g x) := by
    have h1 := Complex.reCLM.hasSum hpars
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h1
    refine h1.congr_fun fun k => ?_
    rw [mFourierCoeff_evenExtTorusLp hL f hf k, mFourierCoeff_evenExtTorusLp hL g hg k]
    rw [RingHom.map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    dsimp only [rawC]; ring
  let abs3 : (Fin 3 → ℤ) → (Fin 3 → ℕ) := fun k j => (k j).natAbs
  let fiber : (Fin 3 → ℕ) → Finset (Fin 3 → ℤ) := fun n =>
    Fintype.piFinset fun j => ({(n j : ℤ), -(n j : ℤ)} : Finset ℤ)
  have hmem_fiber : ∀ (n : Fin 3 → ℕ) (k : Fin 3 → ℤ), k ∈ fiber n ↔ abs3 k = n := fun n k => by
    simp only [fiber, abs3, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h; ext j
      rcases h j with hj | hj <;> rw [hj] <;> simp
    · intro h j
      have hj : (k j).natAbs = n j := congrFun h j
      rcases Int.natAbs_eq (k j) with hpos | hneg
      · left; rw [hpos, hj]
      · right; rw [hneg, hj]
  have hcard_fiber : ∀ n : Fin 3 → ℕ,
      ((fiber n).card : ℝ) = neuWeight (n 0) * neuWeight (n 1) * neuWeight (n 2) := fun n => by
    have h1 : (fiber n).card = ∏ j : Fin 3, (({(n j : ℤ), -(n j : ℤ)} : Finset ℤ).card) := by
      simp [fiber, Fintype.card_piFinset]
    rw [h1, Fin.prod_univ_three]
    have hc : ∀ m : ℕ, (({(m : ℤ), -(m : ℤ)} : Finset ℤ).card : ℝ) = neuWeight m := fun m => by
      unfold neuWeight
      by_cases hm : m = 0
      · subst hm; simp
      · have hne : (m : ℤ) ≠ -(m : ℤ) := by omega
        simp [hm, Finset.card_pair hne]
    push_cast; rw [hc, hc, hc]
  let eFib : (Σ n : Fin 3 → ℕ, (fiber n)) ≃ (Fin 3 → ℤ) :=
    { toFun := fun p => p.2.1
      invFun := fun k => ⟨abs3 k, ⟨k, (hmem_fiber (abs3 k) k).mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩⟩ => by
        have heq : abs3 k = n := (hmem_fiber n k).mp hk
        subst heq; rfl
      right_inv := fun _ => rfl }
  have hsigma_hs : HasSum
      (fun p : Σ n : Fin 3 → ℕ, (fiber n) =>
        (1 / L ^ 6) * rawC f p.1 * rawC g p.1)
      ((1 / L ^ 3) * ∫ x in boxSetND b3 L, f x * g x) := by
    have h1 := (eFib.hasSum_iff).mpr hterm_re
    refine h1.congr_fun fun ⟨n, ⟨k, hk⟩⟩ => ?_
    have heq : abs3 k = n := (hmem_fiber n k).mp hk
    simp only [Function.comp_apply, eFib, Equiv.coe_fn_mk]
    change _ = (1 / L ^ 6) * rawC f (abs3 k) * rawC g (abs3 k)
    rw [heq]
  have hfiber_sum : ∀ n : Fin 3 → ℕ,
      HasSum (fun _k : (fiber n) => (1 / L ^ 6) * rawC f n * rawC g n)
        ((1 / L ^ 3) * (neuCosCoeff L f n * neuCosCoeff L g n)) := fun n => by
    have hhs := hasSum_fintype (f := fun _k : (fiber n) =>
      (1 / L ^ 6) * rawC f n * rawC g n)
    have hval : ∑ _k : (fiber n), (1 / L ^ 6) * rawC f n * rawC g n =
        (1 / L ^ 3) * (neuCosCoeff L f n * neuCosCoeff L g n) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hcard_fiber n]
      have hcoeff : ∀ h : R3 → ℝ, neuCosCoeff L h n =
          Real.sqrt (neuWeight (n 0) / L) * Real.sqrt (neuWeight (n 1) / L) *
            Real.sqrt (neuWeight (n 2) / L) * rawC h n := fun h => by
        unfold neuCosCoeff neuCos3D neuCos1D
        dsimp only [rawC]
        rw [← integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        have hp : ∏ j : Fin 3, Real.cos (Real.pi * (n j : ℝ) * (x j + L / 2) / L) =
            Real.cos (Real.pi * (n 0 : ℝ) * (x 0 + L / 2) / L) *
            Real.cos (Real.pi * (n 1 : ℝ) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * (n 2 : ℝ) * (x 2 + L / 2) / L) := Fin.prod_univ_three _
        rw [hp]; ring
      rw [hcoeff f, hcoeff g]
      have hsq : ∀ m : ℕ, Real.sqrt (neuWeight m / L) * Real.sqrt (neuWeight m / L) =
          neuWeight m / L := fun m => Real.mul_self_sqrt (div_nonneg (neuWeight_pos m).le hL.le)
      have hL_ne : L ≠ 0 := hL.ne'
      calc neuWeight (n 0) * neuWeight (n 1) * neuWeight (n 2) *
            (1 / L ^ 6 * rawC f n * rawC g n)
          = (1 / L ^ 3) * ((neuWeight (n 0) / L) * (neuWeight (n 1) / L) *
              (neuWeight (n 2) / L) * rawC f n * rawC g n) := by field_simp [hL_ne]
        _ = (1 / L ^ 3) * ((Real.sqrt (neuWeight (n 0) / L) * Real.sqrt (neuWeight (n 0) / L)) *
              (Real.sqrt (neuWeight (n 1) / L) * Real.sqrt (neuWeight (n 1) / L)) *
              (Real.sqrt (neuWeight (n 2) / L) * Real.sqrt (neuWeight (n 2) / L)) *
              rawC f n * rawC g n) := by rw [hsq, hsq, hsq]
        _ = _ := by ring
    rwa [hval] at hhs
  have hgroup : HasSum (fun n : Fin 3 → ℕ => (1 / L ^ 3) * (neuCosCoeff L f n * neuCosCoeff L g n))
      ((1 / L ^ 3) * ∫ x in boxSetND b3 L, f x * g x) :=
    hsigma_hs.sigma hfiber_sum
  have hfinal := hgroup.mul_left (L ^ 3)
  have hL3_ne : L ^ 3 ≠ 0 := pow_ne_zero 3 hL.ne'
  refine (hfinal.congr_fun fun n => ?_).trans_eq ?_
  · field_simp [hL3_ne]
  · field_simp [hL3_ne]

/-- Product of 3 1D integrals over `[-L/2, L/2]` equals the `boxSetND b3 L` integral. -/
lemma boxIntegral_sep3 {L : ℝ} (hL : 0 < L) {f0 f1 f2 : ℝ → ℝ} :
    ∫ x in boxSetND b3 L, f0 (x 0) * f1 (x 1) * f2 (x 2) =
      (∫ t in (-L / 2)..(L / 2), f0 t) * (∫ t in (-L / 2)..(L / 2), f1 t) *
        (∫ t in (-L / 2)..(L / 2), f2 t) := by
  let e : (Fin 3 → ℝ) ≃ᵐ R3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  let piBox : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Set.Ioc (-L / 2) (L / 2))
  have himg : e ⁻¹' boxSetND b3 L = piBox := by
    ext t
    simp only [Set.mem_preimage, boxSetND, piBox, Set.mem_univ_pi, Set.mem_Ioc, e,
      MeasurableEquiv.toLp_apply, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [sl_inner_b3 j]
  have hset : ∫ x in boxSetND b3 L, f0 (x 0) * f1 (x 1) * f2 (x 2) =
      ∫ t in piBox, f0 (t 0) * f1 (t 1) * f2 (t 2) := by
    rw [← himg]
    exact (hmp.setIntegral_preimage_emb e.measurableEmbedding _ _).symm
  rw [hset]
  let fs : Fin 3 → ℝ → ℝ := fun j => match j with | 0 => f0 | 1 => f1 | 2 => f2
  have hprod : (fun t : Fin 3 → ℝ => f0 (t 0) * f1 (t 1) * f2 (t 2)) =
      fun t => ∏ j : Fin 3, fs j (t j) := funext fun t => by rw [Fin.prod_univ_three]
  rw [hprod, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
  have hind : piBox.indicator (fun u : Fin 3 → ℝ => ∏ j : Fin 3, fs j (u j)) =
      fun t => ∏ j : Fin 3, (Set.Ioc (-L / 2) (L / 2)).indicator (fs j) (t j) := funext fun t => by
    by_cases ht : t ∈ piBox
    · rw [Set.indicator_of_mem ht]
      exact Finset.prod_congr rfl fun j _ =>
        (Set.indicator_of_mem (show t j ∈ Set.Ioc (-L / 2) (L / 2) from ht j (Set.mem_univ j))
          (fs j)).symm
    · rw [Set.indicator_of_notMem ht]
      simp only [piBox, Set.mem_univ_pi, not_forall] at ht
      obtain ⟨j, hj⟩ := ht
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod
    (f := fun j s => (Set.Ioc (-L / 2) (L / 2)).indicator (fs j) s)]
  have hterm : ∀ j : Fin 3,
      ∫ s, (Set.Ioc (-L / 2) (L / 2)).indicator (fs j) s = ∫ s in (-L / 2)..(L / 2), fs j s := by
    intro j
    rw [integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
  simp_rw [hterm, Fin.prod_univ_three]
  rfl

/-- Integration by parts of `neuCosCoeff L φ n` in any coordinate `j : Fin 3` for `φ ∈ C¹`
vanishing on `∂Q_L` (`n j ≥ 1`), uniformly via `boxPoint b3 j`. -/
lemma mul_neuCosCoeff_eq_dirDeriv {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ)
    (n : Fin 3 → ℕ) (j : Fin 3) (hnj : 1 ≤ n j) :
    (Real.pi * (n j : ℝ) / L) * neuCosCoeff L φ n =
      -∫ x in boxSetND b3 L, dirDerivR b3 j φ x *
        (if j = 0 then dirSine1D L (n 0 - 1) (x 0) else neuCos1D L (n 0) (x 0)) *
        (if j = 1 then dirSine1D L (n 1 - 1) (x 1) else neuCos1D L (n 1) (x 1)) *
        (if j = 2 then dirSine1D L (n 2 - 1) (x 2) else neuCos1D L (n 2) (x 2)) := by
  have hne0 : n j ≠ 0 := by omega
  have hw_eq : neuWeight (n j) = 2 := by unfold neuWeight; simp [hne0]
  have h1d : ∀ (ψ ψ' : ℝ → ℝ),
      (∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt ψ (ψ' t) t) →
      Continuous ψ' → ψ (-L / 2) = 0 → ψ (L / 2) = 0 →
      (Real.pi * (n j : ℝ) / L) * ∫ t in (-L / 2)..(L / 2), ψ t * neuCos1D L (n j) t =
        -∫ t in (-L / 2)..(L / 2), ψ' t * dirSine1D L (n j - 1) t := by
    intro ψ ψ' hder hψ'_c hlo hhi
    set ω : ℝ := Real.pi * (n j : ℝ) / L
    have hsin_eq : ∀ t : ℝ, dirSine1D L (n j - 1) t =
        Real.sqrt (2 / L) * Real.sin (ω * (t + L / 2)) := fun t => by
      unfold dirSine1D; congr 1; congr 1
      have hcast : ((n j - 1 : ℕ) : ℝ) + 1 = (n j : ℝ) := by
        rw [Nat.cast_sub hnj]; push_cast; ring
      rw [hcast]; dsimp only [ω]; ring
    have hcos_eq : ∀ t : ℝ, neuCos1D L (n j) t =
        Real.sqrt (2 / L) * Real.cos (ω * (t + L / 2)) := fun t => by
      unfold neuCos1D; rw [hw_eq]; dsimp only [ω]; ring_nf
    have hprod_der : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => ψ s * dirSine1D L (n j - 1) s)
          (ψ' t * dirSine1D L (n j - 1) t + ω * (ψ t * neuCos1D L (n j) t)) t := fun t ht => by
      have hd2 : HasDerivAt (dirSine1D L (n j - 1)) (ω * neuCos1D L (n j) t) t := by
        have hfun : dirSine1D L (n j - 1) =
            fun s => Real.sqrt (2 / L) * Real.sin (ω * (s + L / 2)) := funext hsin_eq
        rw [hfun]
        have ha : HasDerivAt (fun s => ω * (s + L / 2)) ω t := by
          simpa using (hasDerivAt_id t |>.add_const (L / 2)).const_mul ω
        have hb := (ha.sin).const_mul (Real.sqrt (2 / L))
        refine hb.congr_deriv ?_
        rw [hcos_eq]; ring
      convert (hder t ht).mul hd2 using 1; ring
    have hψ_c : ContinuousOn ψ (Set.uIcc (-L / 2) (L / 2)) := fun t ht =>
      (hder t ht).continuousAt.continuousWithinAt
    have hiA : IntervalIntegrable (fun t => ψ' t * dirSine1D L (n j - 1) t)
        volume (-L / 2) (L / 2) :=
      (hψ'_c.mul (dirSine1D_contDiff L (n j - 1)).continuous).intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun t => ω * (ψ t * neuCos1D L (n j) t))
        volume (-L / 2) (L / 2) :=
      (continuousOn_const.mul (hψ_c.mul (neuCos1D_contDiff L (n j)).continuous.continuousOn))
        |>.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_der (hiA.add hiB)
    rw [hhi, hlo, zero_mul, zero_mul, sub_zero,
      intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul] at hftc
    linarith
  have hdφ_c : Continuous (dirDerivR b3 j φ) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hφ.continuous_fderiv (by norm_num))
  have hrhs_c : Continuous (fun x : R3 => dirDerivR b3 j φ x *
      (if j = 0 then dirSine1D L (n 0 - 1) (x 0) else neuCos1D L (n 0) (x 0)) *
      (if j = 1 then dirSine1D L (n 1 - 1) (x 1) else neuCos1D L (n 1) (x 1)) *
      (if j = 2 then dirSine1D L (n 2 - 1) (x 2) else neuCos1D L (n 2) (x 2))) := by
    have hc : ∀ i : Fin 3, Continuous (fun x : R3 =>
        if j = i then dirSine1D L (n i - 1) (x i) else neuCos1D L (n i) (x i)) := fun i => by
      split_ifs
      · exact (dirSine1D_contDiff L (n i - 1)).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      · exact (neuCos1D_contDiff L (n i)).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact ((hdφ_c.mul (hc 0)).mul (hc 1)).mul (hc 2)
  unfold neuCosCoeff
  have hφn_c : Continuous (fun x : R3 => φ x * neuCos3D L n x) :=
    hφ.continuous.mul (neuCos3D_contDiff L n).continuous
  rw [dfh_integral_boxSetND_eq_iterated_real hL j hφn_c,
    dfh_integral_boxSetND_eq_iterated_real hL j hrhs_c, ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
  have hfactor : ∀ (x : R3) (c : ℝ),
      (x j = c) →
      (neuCos3D L n x = (∏ r : Fin 2, neuCos1D L (n (j.succAbove r)) (x (j.succAbove r))) *
        neuCos1D L (n j) c) ∧
      ((if j = 0 then dirSine1D L (n 0 - 1) (x 0) else neuCos1D L (n 0) (x 0)) *
       (if j = 1 then dirSine1D L (n 1 - 1) (x 1) else neuCos1D L (n 1) (x 1)) *
       (if j = 2 then dirSine1D L (n 2 - 1) (x 2) else neuCos1D L (n 2) (x 2)) =
       (∏ r : Fin 2, neuCos1D L (n (j.succAbove r)) (x (j.succAbove r))) *
        dirSine1D L (n j - 1) c) := fun x c hxc => by
    unfold neuCos3D
    rw [Fin.prod_univ_two]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · rw [hxc]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.castSucc_zero,
        Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, lt_self_iff_false,
        ↓reduceIte, Nat.not_lt_zero, Fin.isValue, Fin.reduceEq]
      exact ⟨by ring, by ring⟩
    · rw [hxc]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.castSucc_zero,
        Fin.castSucc_one, Fin.succ_one_eq_two, Nat.zero_lt_one, lt_self_iff_false,
        ↓reduceIte, Fin.isValue, Fin.reduceEq]
      exact ⟨by ring, by ring⟩
    · rw [hxc]
      have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
      have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
      rw [h20, h21]
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, and_self]
  have hconst_y : ∀ t : ℝ, ∏ r : Fin 2,
      neuCos1D L (n (j.succAbove r)) ((boxPoint b3 j t y) (j.succAbove r)) =
      ∏ r : Fin 2, neuCos1D L (n (j.succAbove r)) (y r) := fun t =>
    Finset.prod_congr rfl fun r _ => by
      have hcoord : (boxPoint b3 j t y) (j.succAbove r) = y r := by
        rw [← sl_inner_b3, boxPoint_inner_succAbove b3 j t y r]
      rw [hcoord]
  set cy : ℝ := ∏ r : Fin 2, neuCos1D L (n (j.succAbove r)) (y r)
  have hL_slice : (∫ t in (-L / 2)..(L / 2),
      φ (boxPoint b3 j t y) * neuCos3D L n (boxPoint b3 j t y)) =
      cy * ∫ t in (-L / 2)..(L / 2), φ (boxPoint b3 j t y) * neuCos1D L (n j) t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hjt : (boxPoint b3 j t y) j = t := by rw [← sl_inner_b3, boxPoint_inner_same b3 j t y]
    rw [(hfactor _ t hjt).1, hconst_y t]; dsimp only [cy]; ring
  have hR_slice : (∫ t in (-L / 2)..(L / 2), dirDerivR b3 j φ (boxPoint b3 j t y) *
        (if j = 0 then dirSine1D L (n 0 - 1) ((boxPoint b3 j t y) 0) else
          neuCos1D L (n 0) ((boxPoint b3 j t y) 0)) *
        (if j = 1 then dirSine1D L (n 1 - 1) ((boxPoint b3 j t y) 1) else
          neuCos1D L (n 1) ((boxPoint b3 j t y) 1)) *
        (if j = 2 then dirSine1D L (n 2 - 1) ((boxPoint b3 j t y) 2) else
          neuCos1D L (n 2) ((boxPoint b3 j t y) 2))) =
      cy * ∫ t in (-L / 2)..(L / 2), dirDerivR b3 j φ (boxPoint b3 j t y) *
        dirSine1D L (n j - 1) t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hjt : (boxPoint b3 j t y) j = t := by rw [← sl_inner_b3, boxPoint_inner_same b3 j t y]
    have h2 := (hfactor (boxPoint b3 j t y) t hjt).2
    rw [hconst_y t] at h2
    have hmul : dirDerivR b3 j φ (boxPoint b3 j t y) *
        ((if j = 0 then dirSine1D L (n 0 - 1) ((boxPoint b3 j t y) 0) else
          neuCos1D L (n 0) ((boxPoint b3 j t y) 0)) *
        (if j = 1 then dirSine1D L (n 1 - 1) ((boxPoint b3 j t y) 1) else
          neuCos1D L (n 1) ((boxPoint b3 j t y) 1)) *
        (if j = 2 then dirSine1D L (n 2 - 1) ((boxPoint b3 j t y) 2) else
          neuCos1D L (n 2) ((boxPoint b3 j t y) 2))) =
        cy * (dirDerivR b3 j φ (boxPoint b3 j t y) * dirSine1D L (n j - 1) t) := by
      rw [h2]; dsimp only [cy]; ring
    linarith
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun s => φ (boxPoint b3 j s y)) (dirDerivR b3 j φ (boxPoint b3 j t y)) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ => boxPoint b3 j s y) (b3 j) t := by
      have heq : (fun s : ℝ => boxPoint b3 j s y) = fun s => boxPoint b3 j 0 y + s • b3 j :=
        funext fun s => boxPoint_eq_add_smul b3 j s y
      rw [heq]; simpa using ((hasDerivAt_id t).smul_const (b3 j)).const_add (boxPoint b3 j 0 y)
    exact (hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline
  have hlo : φ (boxPoint b3 j (-L / 2) y) = 0 := (hφ_bdry j y hy).2
  have hhi : φ (boxPoint b3 j (L / 2) y) = 0 := (hφ_bdry j y hy).1
  have hstep := h1d (fun s => φ (boxPoint b3 j s y)) (fun s => dirDerivR b3 j φ (boxPoint b3 j s y))
    hderiv (hdφ_c.comp (dfh_continuous_boxPoint_coord j y)) hlo hhi
  rw [hL_slice, hR_slice]
  calc Real.pi * (n j : ℝ) / L * (cy * ∫ t in (-L / 2)..(L / 2),
          φ (boxPoint b3 j t y) * neuCos1D L (n j) t)
      = cy * (Real.pi * (n j : ℝ) / L * ∫ t in (-L / 2)..(L / 2),
          φ (boxPoint b3 j t y) * neuCos1D L (n j) t) := by ring
    _ = cy * (-∫ t in (-L / 2)..(L / 2),
          dirDerivR b3 j φ (boxPoint b3 j t y) * dirSine1D L (n j - 1) t) := by rw [hstep]
    _ = _ := by ring

/-- Finite Bessel inequality on `boxSetND b3 L` for any finite orthonormal family of continuous
functions. -/
lemma bessel_finite_box {ι : Type*} [DecidableEq ι] {L : ℝ} (_hL : 0 < L)
    (s : Finset ι) (e : ι → R3 → ℝ) (he_c : ∀ i ∈ s, Continuous (e i))
    (horth : ∀ i ∈ s, ∀ j ∈ s,
      ∫ x in boxSetND b3 L, e i x * e j x = if i = j then 1 else 0)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∑ i ∈ s, (∫ x in boxSetND b3 L, f x * e i x) ^ 2 ≤
      ∫ x in boxSetND b3 L, f x ^ 2 := by
  let c : ι → ℝ := fun i => ∫ x in boxSetND b3 L, f x * e i x
  let g : R3 → ℝ := fun x => f x - ∑ i ∈ s, c i * e i x
  have hnonneg : 0 ≤ ∫ x in boxSetND b3 L, g x ^ 2 :=
    MeasureTheory.setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => sq_nonneg _
  have hsq : ∀ x : R3, g x ^ 2 = f x ^ 2 - 2 * ∑ i ∈ s, c i * (f x * e i x) +
      ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (e i x * e j x) := fun x => by
    dsimp only [g]
    have h1 : (f x - ∑ i ∈ s, c i * e i x) ^ 2 =
        f x ^ 2 - 2 * f x * (∑ i ∈ s, c i * e i x) +
          (∑ i ∈ s, c i * e i x) * (∑ j ∈ s, c j * e j x) := by ring
    rw [h1, Finset.sum_mul_sum]
    congr 1
    · congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint_f2 : IntegrableOn (fun x => f x ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L (hf.pow 2)
  have hint_cross : IntegrableOn (fun x => 2 * ∑ i ∈ s, c i * (f x * e i x))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const.mul (sl_cont_finset_sum s fun i hi =>
        continuous_const.mul (hf.mul (he_c i hi))))
  have hint_quad : IntegrableOn (fun x => ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (e i x * e j x))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L
      (sl_cont_finset_sum s fun i hi => sl_cont_finset_sum s fun j hj =>
        continuous_const.mul ((he_c i hi).mul (he_c j hj)))
  have hint_sub : IntegrableOn (fun x => f x ^ 2 - 2 * ∑ i ∈ s, c i * (f x * e i x))
      (boxSetND b3 L) volume := hint_f2.sub hint_cross
  have hexp : ∫ x in boxSetND b3 L, g x ^ 2 =
      (∫ x in boxSetND b3 L, f x ^ 2) - ∑ i ∈ s, c i ^ 2 := by
    simp_rw [hsq]
    rw [integral_add hint_sub hint_quad, integral_sub hint_f2 hint_cross]
    have hI2 : ∫ x in boxSetND b3 L, 2 * ∑ i ∈ s, c i * (f x * e i x) =
        2 * ∑ i ∈ s, c i ^ 2 := by
      rw [integral_const_mul, sl_integral_finset_sum s (f := fun i x => c i * (f x * e i x))
        fun i hi => integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => c i * (f x * e i x)) (continuous_const.mul (hf.mul (he_c i hi)))]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]; dsimp only [c]; ring
    have hI3 : ∫ x in boxSetND b3 L, ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (e i x * e j x) =
        ∑ i ∈ s, c i ^ 2 := by
      rw [sl_integral_finset_sum s (f := fun i x => ∑ j ∈ s, (c i * c j) * (e i x * e j x))
        fun i hi => integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => ∑ j ∈ s, (c i * c j) * (e i x * e j x))
          (sl_cont_finset_sum s fun j hj =>
            continuous_const.mul ((he_c i hi).mul (he_c j hj)))]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [sl_integral_finset_sum s (f := fun j x => (c i * c j) * (e i x * e j x))
        fun j hj => integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (c i * c j) * (e i x * e j x))
          (continuous_const.mul ((he_c i hi).mul (he_c j hj)))]
      have hterm : ∀ j ∈ s, ∫ x in boxSetND b3 L, (c i * c j) * (e i x * e j x) =
          if i = j then c i ^ 2 else 0 := fun j hj => by
        rw [integral_const_mul, horth i hi j hj]
        split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i,
        ite_eq_left_iff.mpr (fun h => absurd hi h)]
    rw [hI2, hI3]; ring
  linarith

/-- `H¹(Q_L)` norm-squared identity for `embH1 L hL φ hφ`. -/
lemma norm_embH1_sq_eq {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ‖embH1 L hL φ hφ‖ ^ 2 =
      (∫ x in boxSetND b3 L, φ x ^ 2) +
        ∑ j : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 j φ x ^ 2 := by
  rw [h1_norm_sq_eq L _, h1ValNormSq_embH1 hL hφ, h1GradNormSq_embH1 hL hφ]
  congr 1
  have hgd : ∀ (x : R3) (j : Fin 3), gradVec φ x j = dirDerivR b3 j φ x := fun x j => by
    simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
  have hrew : (∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec φ x j ^ 2) =
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDerivR b3 j φ x ^ 2 :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
      Finset.sum_congr rfl fun j _ => by rw [hgd])
  rw [hrew, sl_integral_finset_sum Finset.univ (f := fun j x => dirDerivR b3 j φ x ^ 2)
    fun j _ => integrableOn_boxSetND_of_continuousR b3 L
      (f := fun x => dirDerivR b3 j φ x ^ 2)
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hφ.continuous_fderiv (by norm_num))).pow 2)]

/-- **3D Neumann Cosine `H¹` Bessel Bound:** -/
lemma summable_and_tsum_one_add_neuEig3D_mul_sq_le {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    Summable (fun n : Fin 3 → ℕ => (1 + neuEig3D L n) * neuCosCoeff L φ n ^ 2) ∧
      (∑' n : Fin 3 → ℕ, (1 + neuEig3D L n) * neuCosCoeff L φ n ^ 2) ≤
        ‖embH1 L hL φ hφ‖ ^ 2 := by
  have hfin : ∀ s : Finset (Fin 3 → ℕ),
      ∑ n ∈ s, (1 + neuEig3D L n) * neuCosCoeff L φ n ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 := by
    intro s
    have hL2 : ∑ n ∈ s, neuCosCoeff L φ n ^ 2 ≤ ∫ x in boxSetND b3 L, φ x ^ 2 := by
      refine bessel_finite_box hL s (fun n => neuCos3D L n)
        (fun n _ => (neuCos3D_contDiff L n).continuous) (fun a _ b _ => ?_) hφ.continuous
      have hsep : (fun x : R3 => neuCos3D L a x * neuCos3D L b x) =
          fun x => (neuCos1D L (a 0) (x 0) * neuCos1D L (b 0) (x 0)) *
            (neuCos1D L (a 1) (x 1) * neuCos1D L (b 1) (x 1)) *
            (neuCos1D L (a 2) (x 2) * neuCos1D L (b 2) (x 2)) := funext fun x => by
        unfold neuCos3D; ring
      rw [hsep]
      rw [boxIntegral_sep3 hL
        (f0 := fun t => neuCos1D L (a 0) t * neuCos1D L (b 0) t)
        (f1 := fun t => neuCos1D L (a 1) t * neuCos1D L (b 1) t)
        (f2 := fun t => neuCos1D L (a 2) t * neuCos1D L (b 2) t)]
      rw [integral_neuCos1D_mul hL, integral_neuCos1D_mul hL, integral_neuCos1D_mul hL]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        have hne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2 := by
          by_contra hall; push Not at hall
          exact hab (funext fun i => by fin_cases i <;> tauto)
        rcases hne with h0 | h1 | h2
        · simp [h0]
        · simp [h1]
        · simp [h2]
    have hd_part : ∀ j : Fin 3,
        ∑ n ∈ s, (Real.pi * (n j : ℝ) / L) ^ 2 * neuCosCoeff L φ n ^ 2 ≤
          ∫ x in boxSetND b3 L, dirDerivR b3 j φ x ^ 2 := fun j => by
      let s' := s.filter (fun n => 1 ≤ n j)
      have hfilt : ∑ n ∈ s, (Real.pi * (n j : ℝ) / L) ^ 2 * neuCosCoeff L φ n ^ 2 =
          ∑ n ∈ s', (Real.pi * (n j : ℝ) / L) ^ 2 * neuCosCoeff L φ n ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with h
        · rfl
        · have hn0 : n j = 0 := by omega
          simp [hn0]
      rw [hfilt]
      let e : (Fin 3 → ℕ) → R3 → ℝ := fun n x =>
        (if j = 0 then dirSine1D L (n 0 - 1) (x 0) else neuCos1D L (n 0) (x 0)) *
        (if j = 1 then dirSine1D L (n 1 - 1) (x 1) else neuCos1D L (n 1) (x 1)) *
        (if j = 2 then dirSine1D L (n 2 - 1) (x 2) else neuCos1D L (n 2) (x 2))
      have he_c : ∀ n ∈ s', Continuous (e n) := fun n _ => by
        dsimp only [e]
        have hc : ∀ i : Fin 3, Continuous (fun x : R3 =>
            if j = i then dirSine1D L (n i - 1) (x i) else neuCos1D L (n i) (x i)) := fun i => by
          split_ifs
          · exact (dirSine1D_contDiff L (n i - 1)).continuous.comp
              (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
          · exact (neuCos1D_contDiff L (n i)).continuous.comp
              (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
        exact ((hc 0).mul (hc 1)).mul (hc 2)
      have hterm_eq : ∀ n ∈ s',
          (Real.pi * (n j : ℝ) / L) ^ 2 * neuCosCoeff L φ n ^ 2 =
            (∫ x in boxSetND b3 L, dirDerivR b3 j φ x * e n x) ^ 2 := fun n hn => by
        have hnj : 1 ≤ n j := (Finset.mem_filter.mp hn).2
        have hibp := mul_neuCosCoeff_eq_dirDeriv hL hφ hφ_bdry n j hnj
        have hsq : ((Real.pi * (n j : ℝ) / L) * neuCosCoeff L φ n) ^ 2 =
            (-∫ x in boxSetND b3 L, dirDerivR b3 j φ x * e n x) ^ 2 := by
          rw [hibp]; congr 1; congr 1
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only [e]; ring
        rw [mul_pow, neg_sq] at hsq; exact hsq
      rw [Finset.sum_congr rfl hterm_eq]
      have hdφ_c : Continuous (dirDerivR b3 j φ) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hφ.continuous_fderiv (by norm_num))
      refine bessel_finite_box hL s' e he_c (fun a ha b hb => ?_) hdφ_c
      have ha1 : 1 ≤ a j := (Finset.mem_filter.mp ha).2
      have hb1 : 1 ≤ b j := (Finset.mem_filter.mp hb).2
      have hsep : (fun x : R3 => e a x * e b x) = fun x =>
          ((if j = 0 then dirSine1D L (a 0 - 1) (x 0) else neuCos1D L (a 0) (x 0)) *
           (if j = 0 then dirSine1D L (b 0 - 1) (x 0) else neuCos1D L (b 0) (x 0))) *
          ((if j = 1 then dirSine1D L (a 1 - 1) (x 1) else neuCos1D L (a 1) (x 1)) *
           (if j = 1 then dirSine1D L (b 1 - 1) (x 1) else neuCos1D L (b 1) (x 1))) *
          ((if j = 2 then dirSine1D L (a 2 - 1) (x 2) else neuCos1D L (a 2) (x 2)) *
           (if j = 2 then dirSine1D L (b 2 - 1) (x 2) else neuCos1D L (b 2) (x 2))) :=
        funext fun x => by dsimp only [e]; ring
      rw [hsep]
      rw [boxIntegral_sep3 hL
        (f0 := fun t =>
          (if j = 0 then dirSine1D L (a 0 - 1) t else neuCos1D L (a 0) t) *
          (if j = 0 then dirSine1D L (b 0 - 1) t else neuCos1D L (b 0) t))
        (f1 := fun t =>
          (if j = 1 then dirSine1D L (a 1 - 1) t else neuCos1D L (a 1) t) *
          (if j = 1 then dirSine1D L (b 1 - 1) t else neuCos1D L (b 1) t))
        (f2 := fun t =>
          (if j = 2 then dirSine1D L (a 2 - 1) t else neuCos1D L (a 2) t) *
          (if j = 2 then dirSine1D L (b 2 - 1) t else neuCos1D L (b 2) t))]
      have hsub_eq : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → (u - 1 = v - 1 ↔ u = v) := fun u v hu hv => by omega
      fin_cases j
      · change 1 ≤ a 0 at ha1; change 1 ≤ b 0 at hb1
        simp only [Fin.zero_eta, ↓reduceIte, Fin.reduceEq,
          integral_dirSine1D_mul hL, integral_neuCos1D_mul hL, hsub_eq _ _ ha1 hb1]
        by_cases hab : a = b
        · subst hab; simp
        · simp only [hab, ↓reduceIte]
          have hne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2 := by
            by_contra hall; push Not at hall; exact hab (funext fun i => by fin_cases i <;> tauto)
          rcases hne with h0 | h1 | h2 <;> [simp [h0]; simp [h1]; simp [h2]]
      · change 1 ≤ a 1 at ha1; change 1 ≤ b 1 at hb1
        simp only [Fin.mk_one, ↓reduceIte, Fin.reduceEq,
          integral_dirSine1D_mul hL, integral_neuCos1D_mul hL, hsub_eq _ _ ha1 hb1]
        by_cases hab : a = b
        · subst hab; simp
        · simp only [hab, ↓reduceIte]
          have hne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2 := by
            by_contra hall; push Not at hall; exact hab (funext fun i => by fin_cases i <;> tauto)
          rcases hne with h0 | h1 | h2 <;> [simp [h0]; simp [h1]; simp [h2]]
      · change 1 ≤ a 2 at ha1; change 1 ≤ b 2 at hb1
        simp only [Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq,
          integral_dirSine1D_mul hL, integral_neuCos1D_mul hL, hsub_eq _ _ ha1 hb1]
        by_cases hab : a = b
        · subst hab; simp
        · simp only [hab, ↓reduceIte]
          have hne : a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2 := by
            by_contra hall; push Not at hall; exact hab (funext fun i => by fin_cases i <;> tauto)
          rcases hne with h0 | h1 | h2 <;> [simp [h0]; simp [h1]; simp [h2]]
    have hsum_eq : ∑ n ∈ s, (1 + neuEig3D L n) * neuCosCoeff L φ n ^ 2 =
        (∑ n ∈ s, neuCosCoeff L φ n ^ 2) +
          ∑ j : Fin 3, ∑ n ∈ s, (Real.pi * (n j : ℝ) / L) ^ 2 * neuCosCoeff L φ n ^ 2 := by
      rw [Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by unfold neuEig3D; ring
    rw [hsum_eq, norm_embH1_sq_eq hL hφ]
    exact add_le_add hL2 (Finset.sum_le_sum fun j _ => hd_part j)
  have hnn : ∀ n : Fin 3 → ℕ, 0 ≤ (1 + neuEig3D L n) * neuCosCoeff L φ n ^ 2 := fun n =>
    mul_nonneg (by linarith [neuEig3D_nonneg L n]) (sq_nonneg _)
  have hsum := summable_of_sum_le hnn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **3D Dirichlet Sine `H¹` Bessel Bound (`dirEig3D`):** -/
lemma summable_and_tsum_one_add_dirEig3D_mul_sq_le {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    Summable (fun n : Fin 3 → ℕ => (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2) ∧
      (∑' n : Fin 3 → ℕ, (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2) ≤
        ‖embH1 L hL φ hφ‖ ^ 2 := by
  have hfin : ∀ s : Finset (Fin 3 → ℕ),
      ∑ n ∈ s, (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 := by
    intro s
    let e : (Fin 3 → ℕ) → H1Box3 L := fun n =>
      (Real.sqrt (1 + dirEig3D L n))⁻¹ • (dirSineH10 hL n).1
    have horth : ∀ a ∈ s, ∀ b ∈ s, ⟪e a, e b⟫_ℝ = if a = b then 1 else 0 := fun a _ b _ => by
      dsimp only [e]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have hin : ⟪(dirSineH10 hL a).1, (dirSineH10 hL b).1⟫_ℝ =
          if a = b then 1 + dirEig3D L a else 0 := inner_dirSineH10 hL a b
      rw [hin]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        have hp : 0 < 1 + dirEig3D L a := by linarith [dirEig3D_pos hL a]
        have hs : Real.sqrt (1 + dirEig3D L a) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
        have hsq : Real.sqrt (1 + dirEig3D L a) ^ 2 = 1 + dirEig3D L a := Real.sq_sqrt hp.le
        field_simp [hs]; linarith
      · simp [hab]
    have hcoeff : ∀ n : Fin 3 → ℕ,
        ⟪e n, embH1 L hL φ hφ⟫_ℝ = Real.sqrt (1 + dirEig3D L n) * dirSineCoeff L φ n := fun n => by
      dsimp only [e]
      rw [inner_smul_left]
      simp only [conj_trivial]
      have hsplit : ⟪(dirSineH10 hL n).1, embH1 L hL φ hφ⟫_ℝ =
          ⟪h1ValLp L (dirSineH10 hL n).1, h1ValLp L (embH1 L hL φ hφ)⟫_ℝ +
          ⟪h1GradLp L (dirSineH10 hL n).1, h1GradLp L (embH1 L hL φ hφ)⟫_ℝ := by
        have h1 := h1_norm_sq_eq L ((dirSineH10 hL n).1 + embH1 L hL φ hφ)
        have h2 := h1_norm_sq_eq L ((dirSineH10 hL n).1 - embH1 L hL φ hφ)
        simp only [h1ValNormSq, h1GradNormSq, map_add, map_sub] at h1 h2
        rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1
        rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real] at h2
        linarith
      have hval : ⟪h1ValLp L (dirSineH10 hL n).1, h1ValLp L (embH1 L hL φ hφ)⟫_ℝ =
          dirSineCoeff L φ n := by
        rw [MeasureTheory.L2.inner_def]
        have h1 : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L)),
            ⟪h1ValLp L (dirSineH10 hL n).1 x, h1ValLp L (embH1 L hL φ hφ) x⟫_ℝ =
              φ x * dirSine3D L n x := by
          filter_upwards [h1ValLp_embH1_coeFn L hL (dirSine3D L n)
              ((dirSine3D_contDiff L n).of_le (by simp)),
            h1ValLp_embH1_coeFn L hL φ hφ] with x hx1 hx2
          change ⟪h1ValLp L (embH1 L hL (dirSine3D L n)
            ((dirSine3D_contDiff L n).of_le (by simp))) x, h1ValLp L (embH1 L hL φ hφ) x⟫_ℝ = _
          rw [hx1, hx2]; simp
        exact integral_congr_ae h1
      have hgrad : ⟪h1GradLp L (dirSineH10 hL n).1, h1GradLp L (embH1 L hL φ hφ)⟫_ℝ =
          dirEig3D L n * dirSineCoeff L φ n :=
        grad_inner_dirSine3D_eq hL n hφ hφ_bdry
      rw [hsplit, hval, hgrad]
      have hp : 0 < 1 + dirEig3D L n := by linarith [dirEig3D_pos hL n]
      have hs : Real.sqrt (1 + dirEig3D L n) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      calc (Real.sqrt (1 + dirEig3D L n))⁻¹ *
            (dirSineCoeff L φ n + dirEig3D L n * dirSineCoeff L φ n)
          = ((Real.sqrt (1 + dirEig3D L n))⁻¹ * Real.sqrt (1 + dirEig3D L n) ^ 2) *
              dirSineCoeff L φ n := by rw [Real.sq_sqrt hp.le]; ring
        _ = Real.sqrt (1 + dirEig3D L n) * dirSineCoeff L φ n := by field_simp [hs]
    have hnonneg : 0 ≤ ‖embH1 L hL φ hφ - ∑ n ∈ s, ⟪e n, embH1 L hL φ hφ⟫_ℝ • e n‖ ^ 2 :=
      sq_nonneg _
    have hsum_norm : RCLike.re ⟪∑ n ∈ s, ⟪e n, embH1 L hL φ hφ⟫_ℝ • e n,
        ∑ m ∈ s, ⟪e m, embH1 L hL φ hφ⟫_ℝ • e m⟫_ℝ =
        ∑ n ∈ s, ⟪e n, embH1 L hL φ hφ⟫_ℝ ^ 2 := by
      simp only [RCLike.re_to_real, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        conj_trivial]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hterm : ∀ m ∈ s, ⟪e m, embH1 L hL φ hφ⟫_ℝ * ⟪e m, e n⟫_ℝ =
          if n = m then ⟪e n, embH1 L hL φ hφ⟫_ℝ else 0 := fun m hm => by
        have hcomm : ⟪e m, e n⟫_ℝ = ⟪e n, e m⟫_ℝ := real_inner_comm (e n) (e m)
        rw [hcomm, horth n hn m hm]
        split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s n,
        ite_eq_left_iff.mpr (fun h => absurd hn h)]
      ring
    have hcross : ∑ n ∈ s, ⟪embH1 L hL φ hφ, ⟪e n, embH1 L hL φ hφ⟫_ℝ • e n⟫_ℝ =
        ∑ n ∈ s, ⟪e n, embH1 L hL φ hφ⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_right, real_inner_comm]; ring
    have hsn : ‖∑ n ∈ s, ⟪e n, embH1 L hL φ hφ⟫_ℝ • e n‖ ^ 2 =
        ∑ n ∈ s, ⟪e n, embH1 L hL φ hφ⟫_ℝ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ)]; exact hsum_norm
    rw [norm_sub_sq_real, inner_sum, hcross, hsn] at hnonneg
    have hbessel : ∑ n ∈ s, ⟪e n, embH1 L hL φ hφ⟫_ℝ ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 := by linarith
    refine (Finset.sum_congr rfl fun n _ => ?_).trans_le hbessel
    rw [hcoeff n, mul_pow, Real.sq_sqrt (by linarith [dirEig3D_pos hL n])]
  have hnn : ∀ n : Fin 3 → ℕ, 0 ≤ (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2 := fun n =>
    mul_nonneg (by linarith [dirEig3D_pos hL n]) (sq_nonneg _)
  have hsum := summable_of_sum_le hnn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Cauchy–Schwarz for `tsum` of nonnegative sequences. -/
lemma dfh_tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha2 : Summable (fun i => a i ^ 2)) (hb2 : Summable (fun i => b i ^ 2)) :
    Summable (fun i => a i * b i) ∧
      (∑' i, a i * b i) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hle : ∀ i, a i * b i ≤ (a i ^ 2 + b i ^ 2) / 2 := fun i => by
    nlinarith [sq_nonneg (a i - b i)]
  have hab : Summable (fun i => a i * b i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (hb i)) hle
      ((ha2.add hb2).div_const 2)
  refine ⟨hab, ?_⟩
  have hfin : ∀ s : Finset ι,
      ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := fun s => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
    have h1 : ∑ i ∈ s, a i ^ 2 ≤ ∑' i, a i ^ 2 := ha2.sum_le_tsum s (fun i _ => sq_nonneg _)
    have h2 : ∑ i ∈ s, b i ^ 2 ≤ ∑' i, b i ^ 2 := hb2.sum_le_tsum s (fun i _ => sq_nonneg _)
    have hmul := mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (tsum_nonneg fun i => sq_nonneg _)
    have hsq := Real.sqrt_le_sqrt (hcs.trans hmul)
    rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb i)),
      Real.sqrt_mul (tsum_nonneg fun i => sq_nonneg _)] at hsq
    exact hsq
  exact hab.tsum_le_of_sum_le hfin

/-- **Parseval Low-Mode + `H¹` High-Mode Cutoff Bound (Dirichlet Sine Basis):** -/
lemma abs_boxIntegral_le_of_dirSineCoeff_bound
    {L M_W E_low : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hE : 0 ≤ E_low)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (M : ℕ) (hM1 : 1 ≤ M)
    (hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) → |dirSineCoeff L W n| ≤ E_low)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      (E_low * Real.sqrt ((M : ℝ) ^ 3) +
        (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)) *
        ‖embH1 L hL φ hφ‖ := by
  have hpars := dirSine3D_parseval hL hW hφ.continuous
  have hparsW := dirSine3D_parseval hL hW hW
  have ⟨hsum_φ, htsum_φ⟩ := summable_and_tsum_one_add_dirEig3D_mul_sq_le hL hφ hφ_bdry
  have hW_sq_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L W n ^ 2) := by
    simpa [sq] using hparsW.summable
  have hW_sq_le : (∑' n : Fin 3 → ℕ, dirSineCoeff L W n ^ 2) ≤ (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
    have heq : (∑' n : Fin 3 → ℕ, dirSineCoeff L W n ^ 2) = ∫ x in boxSetND b3 L, W x * W x := by
      simpa [sq] using hparsW.tsum_eq
    rw [heq]
    have hi1 := integrableOn_boxSetND_of_continuousR b3 L (f := fun x => W x * W x) (hW.mul hW)
    have hi2 := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun _ => M_W ^ 2) continuous_const
    refine (MeasureTheory.setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x hx => by
      have h1 := hW_b x (dfh_boxSetND_subset_closedBox3 hx)
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hφ_sq_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L φ n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      have hp := dirEig3D_pos hL n; nlinarith [sq_nonneg (dirSineCoeff L φ n)]) hsum_φ
  have hprod_sum := hpars.summable
  set S_M : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun _ : Fin 3 => Finset.range M)
  have hmem_S : ∀ n : Fin 3 → ℕ, n ∈ S_M ↔ ∀ j : Fin 3, n j < M := fun n => by
    simp [S_M, Fintype.mem_piFinset, Finset.mem_range]
  have hcard_S : (S_M.card : ℝ) = (M : ℝ) ^ 3 := by
    have hc : S_M.card = M ^ 3 := by
      simp [S_M, Fintype.card_piFinset, Finset.card_range, pow_three]
    exact_mod_cast hc
  rw [← hpars.tsum_eq, ← hprod_sum.sum_add_tsum_compl (s := S_M)]
  have hlow_bound : |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n| ≤
      E_low * Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖ := by
    have h1 : |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n| ≤
        E_low * ∑ n ∈ S_M, |dirSineCoeff L φ n| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun n hn => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hlow n ((hmem_S n).mp hn)) (abs_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _).symm
    have hcs : ∑ n ∈ S_M, |dirSineCoeff L φ n| ≤
        Real.sqrt (S_M.card : ℝ) * Real.sqrt (∑ n ∈ S_M, dirSineCoeff L φ n ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq S_M (fun _ => (1 : ℝ))
        (fun n => |dirSineCoeff L φ n|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hsq
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hsum_le : ∑ n ∈ S_M, dirSineCoeff L φ n ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 :=
      (Finset.sum_le_sum fun n _ => by
        have hp := dirEig3D_pos hL n; nlinarith [sq_nonneg (dirSineCoeff L φ n)]).trans
        ((hsum_φ.sum_le_tsum S_M fun n _ =>
          mul_nonneg (by linarith [dirEig3D_pos hL n]) (sq_nonneg _)).trans htsum_φ)
    have hsqrt_le : Real.sqrt (∑ n ∈ S_M, dirSineCoeff L φ n ^ 2) ≤ ‖embH1 L hL φ hφ‖ :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
    rw [hcard_S] at hcs
    calc |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n|
        ≤ E_low * ∑ n ∈ S_M, |dirSineCoeff L φ n| := h1
      _ ≤ E_low * (Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le
            (Real.sqrt_nonneg _))) hE
      _ = _ := by ring
  have hhigh_bound : |∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| ≤
      (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
    have hW_sub : Summable (fun n : {x // x ∉ S_M} => |dirSineCoeff L W n.1| ^ 2) :=
      (hW_sq_sum.congr fun n => (sq_abs _).symm).subtype _
    have hφ_sub : Summable (fun n : {x // x ∉ S_M} => |dirSineCoeff L φ n.1| ^ 2) :=
      (hφ_sq_sum.congr fun n => (sq_abs _).symm).subtype _
    have ⟨habs_sub, hcs_sub⟩ := dfh_tsum_mul_le_sqrt_mul_sqrt
      (fun n : {x // x ∉ S_M} => abs_nonneg (dirSineCoeff L W n.1))
      (fun n : {x // x ∉ S_M} => abs_nonneg (dirSineCoeff L φ n.1)) hW_sub hφ_sub
    have habs_le : |∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| ≤
        ∑' n : {x // x ∉ S_M}, |dirSineCoeff L W n.1| * |dirSineCoeff L φ n.1| := by
      have h1 := norm_tsum_le_tsum_norm (habs_sub.congr fun n => by
        rw [Real.norm_eq_abs, abs_mul])
      simpa only [Real.norm_eq_abs, abs_mul] using h1
    have hW_tail : (∑' n : {x // x ∉ S_M}, |dirSineCoeff L W n.1| ^ 2) ≤
        (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
      have h1 : (∑' n : {x // x ∉ S_M}, |dirSineCoeff L W n.1| ^ 2) ≤
          ∑' n : Fin 3 → ℕ, dirSineCoeff L W n ^ 2 := by
        simp_rw [sq_abs]
        exact Summable.tsum_subtype_le _ {x | x ∉ S_M} (fun _ => sq_nonneg _) hW_sq_sum
      exact h1.trans hW_sq_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hfac_pos : (0 : ℝ) < (Real.pi * (M : ℝ) / L) ^ 2 := by positivity
    have hφ_tail : (∑' n : {x // x ∉ S_M}, |dirSineCoeff L φ n.1| ^ 2) ≤
        (L / (Real.pi * (M : ℝ))) ^ 2 * ‖embH1 L hL φ hφ‖ ^ 2 := by
      have hpoint : ∀ n : {x // x ∉ S_M},
          (Real.pi * (M : ℝ) / L) ^ 2 * |dirSineCoeff L φ n.1| ^ 2 ≤
            (1 + dirEig3D L n.1) * dirSineCoeff L φ n.1 ^ 2 := fun n => by
        rw [sq_abs]
        have hnot : ¬ ∀ j : Fin 3, n.1 j < M := fun h => n.2 ((hmem_S n.1).mpr h)
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        have hj_r : (M : ℝ) ≤ (n.1 j : ℝ) + 1 := by
          have : (M : ℝ) ≤ (n.1 j : ℝ) := by exact_mod_cast hj
          linarith
        have heig : (Real.pi * (M : ℝ) / L) ^ 2 ≤ dirEig3D L n.1 := by
          unfold dirEig3D
          have hsq : (M : ℝ) ^ 2 ≤ ((n.1 0 : ℝ) + 1) ^ 2 + ((n.1 1 : ℝ) + 1) ^ 2 +
              ((n.1 2 : ℝ) + 1) ^ 2 := by
            have hsqj : (M : ℝ) ^ 2 ≤ ((n.1 j : ℝ) + 1) ^ 2 :=
              pow_le_pow_left₀ hM_pos.le hj_r 2
            fin_cases j
            · change (M : ℝ) ^ 2 ≤ ((n.1 0 : ℝ) + 1) ^ 2 at hsqj
              linarith [sq_nonneg ((n.1 1 : ℝ) + 1), sq_nonneg ((n.1 2 : ℝ) + 1)]
            · change (M : ℝ) ^ 2 ≤ ((n.1 1 : ℝ) + 1) ^ 2 at hsqj
              linarith [sq_nonneg ((n.1 0 : ℝ) + 1), sq_nonneg ((n.1 2 : ℝ) + 1)]
            · change (M : ℝ) ^ 2 ≤ ((n.1 2 : ℝ) + 1) ^ 2 at hsqj
              linarith [sq_nonneg ((n.1 0 : ℝ) + 1), sq_nonneg ((n.1 1 : ℝ) + 1)]
          calc (Real.pi * (M : ℝ) / L) ^ 2 = (Real.pi / L) ^ 2 * (M : ℝ) ^ 2 := by ring
            _ ≤ (Real.pi / L) ^ 2 * _ := mul_le_mul_of_nonneg_left hsq (by positivity)
        nlinarith [sq_nonneg (dirSineCoeff L φ n.1)]
      have hsum_sub := hsum_φ.subtype (fun x => x ∉ S_M)
      have hts := Summable.tsum_le_tsum hpoint (hφ_sub.mul_left _) hsum_sub
      rw [tsum_mul_left] at hts
      have hsub_le : (∑' n : {x // x ∉ S_M}, (1 + dirEig3D L n.1) * dirSineCoeff L φ n.1 ^ 2) ≤
          ‖embH1 L hL φ hφ‖ ^ 2 :=
        (Summable.tsum_subtype_le _ {x | x ∉ S_M}
          (fun n => mul_nonneg (by linarith [dirEig3D_pos hL n]) (sq_nonneg _)) hsum_φ).trans
          htsum_φ
      have hcomb := hts.trans hsub_le
      have hinv : (L / (Real.pi * (M : ℝ))) ^ 2 = ((Real.pi * (M : ℝ) / L) ^ 2)⁻¹ := by
        field_simp [hL.ne', Real.pi_ne_zero, hM_pos.ne']
      rw [hinv]
      exact (le_inv_mul_iff₀ hfac_pos).mpr hcomb
    have hsqrtW : Real.sqrt (∑' n : {x // x ∉ S_M}, |dirSineCoeff L W n.1| ^ 2) ≤
        M_W * Real.sqrt (L ^ 3) :=
      (Real.sqrt_le_sqrt hW_tail).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrtφ : Real.sqrt (∑' n : {x // x ∉ S_M}, |dirSineCoeff L φ n.1| ^ 2) ≤
        (L / (Real.pi * (M : ℝ))) * ‖embH1 L hL φ hφ‖ := by
      have h1 := Real.sqrt_le_sqrt hφ_tail
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1
    calc |∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1|
        ≤ Real.sqrt (∑' n : {x // x ∉ S_M}, |dirSineCoeff L W n.1| ^ 2) *
          Real.sqrt (∑' n : {x // x ∉ S_M}, |dirSineCoeff L φ n.1| ^ 2) := habs_le.trans hcs_sub
      _ ≤ (M_W * Real.sqrt (L ^ 3)) * ((L / (Real.pi * (M : ℝ))) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul hsqrtW hsqrtφ (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  calc |(∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n) +
        ∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1|
      ≤ |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n| +
        |∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Parseval Low-Mode + `H¹` High-Mode Cutoff Bound (Neumann Cosine Basis):** -/
lemma abs_boxIntegral_le_of_neuCosCoeff_bound
    {L M_W E_low : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hE : 0 ≤ E_low)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (M : ℕ) (hM1 : 1 ≤ M)
    (hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) → |neuCosCoeff L W n| ≤ E_low)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      (E_low * Real.sqrt ((M : ℝ) ^ 3) +
        (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)) *
        ‖embH1 L hL φ hφ‖ := by
  have hpars := neuCos3D_parseval hL hW hφ.continuous
  have hparsW := neuCos3D_parseval hL hW hW
  have ⟨hsum_φ, htsum_φ⟩ := summable_and_tsum_one_add_neuEig3D_mul_sq_le hL hφ hφ_bdry
  have hW_sq_sum : Summable (fun n : Fin 3 → ℕ => neuCosCoeff L W n ^ 2) := by
    simpa [sq] using hparsW.summable
  have hW_sq_le : (∑' n : Fin 3 → ℕ, neuCosCoeff L W n ^ 2) ≤ (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
    have heq : (∑' n : Fin 3 → ℕ, neuCosCoeff L W n ^ 2) = ∫ x in boxSetND b3 L, W x * W x := by
      simpa [sq] using hparsW.tsum_eq
    rw [heq]
    have hi1 := integrableOn_boxSetND_of_continuousR b3 L (f := fun x => W x * W x) (hW.mul hW)
    have hi2 := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun _ => M_W ^ 2) continuous_const
    refine (MeasureTheory.setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x hx => by
      have h1 := hW_b x (dfh_boxSetND_subset_closedBox3 hx)
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hφ_sq_sum : Summable (fun n : Fin 3 → ℕ => neuCosCoeff L φ n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      have hp := neuEig3D_nonneg L n; nlinarith [sq_nonneg (neuCosCoeff L φ n)]) hsum_φ
  have hprod_sum := hpars.summable
  set S_M : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun _ : Fin 3 => Finset.range M)
  have hmem_S : ∀ n : Fin 3 → ℕ, n ∈ S_M ↔ ∀ j : Fin 3, n j < M := fun n => by
    simp [S_M, Fintype.mem_piFinset, Finset.mem_range]
  have hcard_S : (S_M.card : ℝ) = (M : ℝ) ^ 3 := by
    have hc : S_M.card = M ^ 3 := by
      simp [S_M, Fintype.card_piFinset, Finset.card_range, pow_three]
    exact_mod_cast hc
  rw [← hpars.tsum_eq, ← hprod_sum.sum_add_tsum_compl (s := S_M)]
  have hlow_bound : |∑ n ∈ S_M, neuCosCoeff L W n * neuCosCoeff L φ n| ≤
      E_low * Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖ := by
    have h1 : |∑ n ∈ S_M, neuCosCoeff L W n * neuCosCoeff L φ n| ≤
        E_low * ∑ n ∈ S_M, |neuCosCoeff L φ n| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun n hn => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hlow n ((hmem_S n).mp hn)) (abs_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _).symm
    have hcs : ∑ n ∈ S_M, |neuCosCoeff L φ n| ≤
        Real.sqrt (S_M.card : ℝ) * Real.sqrt (∑ n ∈ S_M, neuCosCoeff L φ n ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq S_M (fun _ => (1 : ℝ))
        (fun n => |neuCosCoeff L φ n|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hsq
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hsum_le : ∑ n ∈ S_M, neuCosCoeff L φ n ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 :=
      (Finset.sum_le_sum fun n _ => by
        have hp := neuEig3D_nonneg L n; nlinarith [sq_nonneg (neuCosCoeff L φ n)]).trans
        ((hsum_φ.sum_le_tsum S_M fun n _ =>
          mul_nonneg (by linarith [neuEig3D_nonneg L n]) (sq_nonneg _)).trans htsum_φ)
    have hsqrt_le : Real.sqrt (∑ n ∈ S_M, neuCosCoeff L φ n ^ 2) ≤ ‖embH1 L hL φ hφ‖ :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
    rw [hcard_S] at hcs
    calc |∑ n ∈ S_M, neuCosCoeff L W n * neuCosCoeff L φ n|
        ≤ E_low * ∑ n ∈ S_M, |neuCosCoeff L φ n| := h1
      _ ≤ E_low * (Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le
            (Real.sqrt_nonneg _))) hE
      _ = _ := by ring
  have hhigh_bound : |∑' n : {x // x ∉ S_M}, neuCosCoeff L W n.1 * neuCosCoeff L φ n.1| ≤
      (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
    have hW_sub : Summable (fun n : {x // x ∉ S_M} => |neuCosCoeff L W n.1| ^ 2) :=
      (hW_sq_sum.congr fun n => (sq_abs _).symm).subtype _
    have hφ_sub : Summable (fun n : {x // x ∉ S_M} => |neuCosCoeff L φ n.1| ^ 2) :=
      (hφ_sq_sum.congr fun n => (sq_abs _).symm).subtype _
    have ⟨habs_sub, hcs_sub⟩ := dfh_tsum_mul_le_sqrt_mul_sqrt
      (fun n : {x // x ∉ S_M} => abs_nonneg (neuCosCoeff L W n.1))
      (fun n : {x // x ∉ S_M} => abs_nonneg (neuCosCoeff L φ n.1)) hW_sub hφ_sub
    have habs_le : |∑' n : {x // x ∉ S_M}, neuCosCoeff L W n.1 * neuCosCoeff L φ n.1| ≤
        ∑' n : {x // x ∉ S_M}, |neuCosCoeff L W n.1| * |neuCosCoeff L φ n.1| := by
      have h1 := norm_tsum_le_tsum_norm (habs_sub.congr fun n => by
        rw [Real.norm_eq_abs, abs_mul])
      simpa only [Real.norm_eq_abs, abs_mul] using h1
    have hW_tail : (∑' n : {x // x ∉ S_M}, |neuCosCoeff L W n.1| ^ 2) ≤
        (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
      have h1 : (∑' n : {x // x ∉ S_M}, |neuCosCoeff L W n.1| ^ 2) ≤
          ∑' n : Fin 3 → ℕ, neuCosCoeff L W n ^ 2 := by
        simp_rw [sq_abs]
        exact Summable.tsum_subtype_le _ {x | x ∉ S_M} (fun _ => sq_nonneg _) hW_sq_sum
      exact h1.trans hW_sq_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hfac_pos : (0 : ℝ) < (Real.pi * (M : ℝ) / L) ^ 2 := by positivity
    have hφ_tail : (∑' n : {x // x ∉ S_M}, |neuCosCoeff L φ n.1| ^ 2) ≤
        (L / (Real.pi * (M : ℝ))) ^ 2 * ‖embH1 L hL φ hφ‖ ^ 2 := by
      have hpoint : ∀ n : {x // x ∉ S_M},
          (Real.pi * (M : ℝ) / L) ^ 2 * |neuCosCoeff L φ n.1| ^ 2 ≤
            (1 + neuEig3D L n.1) * neuCosCoeff L φ n.1 ^ 2 := fun n => by
        rw [sq_abs]
        have hnot : ¬ ∀ j : Fin 3, n.1 j < M := fun h => n.2 ((hmem_S n.1).mpr h)
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        have hj_r : (M : ℝ) ≤ (n.1 j : ℝ) := by exact_mod_cast hj
        have heig : (Real.pi * (M : ℝ) / L) ^ 2 ≤ neuEig3D L n.1 := by
          unfold neuEig3D
          have hsq : (M : ℝ) ^ 2 ≤ (n.1 0 : ℝ) ^ 2 + (n.1 1 : ℝ) ^ 2 + (n.1 2 : ℝ) ^ 2 := by
            have hsqj : (M : ℝ) ^ 2 ≤ (n.1 j : ℝ) ^ 2 := pow_le_pow_left₀ hM_pos.le hj_r 2
            fin_cases j
            · change (M : ℝ) ^ 2 ≤ (n.1 0 : ℝ) ^ 2 at hsqj
              linarith [sq_nonneg (n.1 1 : ℝ), sq_nonneg (n.1 2 : ℝ)]
            · change (M : ℝ) ^ 2 ≤ (n.1 1 : ℝ) ^ 2 at hsqj
              linarith [sq_nonneg (n.1 0 : ℝ), sq_nonneg (n.1 2 : ℝ)]
            · change (M : ℝ) ^ 2 ≤ (n.1 2 : ℝ) ^ 2 at hsqj
              linarith [sq_nonneg (n.1 0 : ℝ), sq_nonneg (n.1 1 : ℝ)]
          calc (Real.pi * (M : ℝ) / L) ^ 2 = (Real.pi / L) ^ 2 * (M : ℝ) ^ 2 := by ring
            _ ≤ (Real.pi / L) ^ 2 * _ := mul_le_mul_of_nonneg_left hsq (by positivity)
        nlinarith [sq_nonneg (neuCosCoeff L φ n.1)]
      have hsum_sub := hsum_φ.subtype (fun x => x ∉ S_M)
      have hts := Summable.tsum_le_tsum hpoint (hφ_sub.mul_left _) hsum_sub
      rw [tsum_mul_left] at hts
      have hsub_le : (∑' n : {x // x ∉ S_M}, (1 + neuEig3D L n.1) * neuCosCoeff L φ n.1 ^ 2) ≤
          ‖embH1 L hL φ hφ‖ ^ 2 :=
        (Summable.tsum_subtype_le _ {x | x ∉ S_M}
          (fun n => mul_nonneg (by linarith [neuEig3D_nonneg L n]) (sq_nonneg _)) hsum_φ).trans
          htsum_φ
      have hcomb := hts.trans hsub_le
      have hinv : (L / (Real.pi * (M : ℝ))) ^ 2 = ((Real.pi * (M : ℝ) / L) ^ 2)⁻¹ := by
        field_simp [hL.ne', Real.pi_ne_zero, hM_pos.ne']
      rw [hinv]
      exact (le_inv_mul_iff₀ hfac_pos).mpr hcomb
    have hsqrtW : Real.sqrt (∑' n : {x // x ∉ S_M}, |neuCosCoeff L W n.1| ^ 2) ≤
        M_W * Real.sqrt (L ^ 3) :=
      (Real.sqrt_le_sqrt hW_tail).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrtφ : Real.sqrt (∑' n : {x // x ∉ S_M}, |neuCosCoeff L φ n.1| ^ 2) ≤
        (L / (Real.pi * (M : ℝ))) * ‖embH1 L hL φ hφ‖ := by
      have h1 := Real.sqrt_le_sqrt hφ_tail
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1
    calc |∑' n : {x // x ∉ S_M}, neuCosCoeff L W n.1 * neuCosCoeff L φ n.1|
        ≤ Real.sqrt (∑' n : {x // x ∉ S_M}, |neuCosCoeff L W n.1| ^ 2) *
          Real.sqrt (∑' n : {x // x ∉ S_M}, |neuCosCoeff L φ n.1| ^ 2) := habs_le.trans hcs_sub
      _ ≤ (M_W * Real.sqrt (L ^ 3)) * ((L / (Real.pi * (M : ℝ))) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul hsqrtW hsqrtφ (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  calc |(∑ n ∈ S_M, neuCosCoeff L W n * neuCosCoeff L φ n) +
        ∑' n : {x // x ∉ S_M}, neuCosCoeff L W n.1 * neuCosCoeff L φ n.1|
      ≤ |∑ n ∈ S_M, neuCosCoeff L W n * neuCosCoeff L φ n| +
        |∑' n : {x // x ∉ S_M}, neuCosCoeff L W n.1 * neuCosCoeff L φ n.1| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Direct `L²` Cauchy–Schwarz bound on `|∫_{Q_L} W φ|` from `‖embH1 φ‖`. -/
lemma abs_boxIntegral_le_L2_embH1 {L M_W : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    |∫ x in boxSetND b3 L, W x * φ x| ≤ M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
  have hpars := dirSine3D_parseval hL hW hφ.continuous
  have hparsW := dirSine3D_parseval hL hW hW
  have ⟨hsum_φ, htsum_φ⟩ := summable_and_tsum_one_add_dirEig3D_mul_sq_le hL hφ hφ_bdry
  have hW_sq_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L W n ^ 2) := by
    simpa [sq] using hparsW.summable
  have hφ_sq_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L φ n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      have hp := dirEig3D_pos hL n; nlinarith [sq_nonneg (dirSineCoeff L φ n)]) hsum_φ
  have ⟨habs_sum, hcs⟩ := dfh_tsum_mul_le_sqrt_mul_sqrt
    (fun n => abs_nonneg (dirSineCoeff L W n))
    (fun n => abs_nonneg (dirSineCoeff L φ n))
    (by simpa [sq_abs] using hW_sq_sum) (by simpa [sq_abs] using hφ_sq_sum)
  have habs_le : |∫ x in boxSetND b3 L, W x * φ x| ≤
      ∑' n : Fin 3 → ℕ, |dirSineCoeff L W n| * |dirSineCoeff L φ n| := by
    rw [← hpars.tsum_eq]
    have h1 := norm_tsum_le_tsum_norm (habs_sum.congr fun n => by rw [Real.norm_eq_abs, abs_mul])
    simpa only [Real.norm_eq_abs, abs_mul] using h1
  have hW_le : (∑' n : Fin 3 → ℕ, |dirSineCoeff L W n| ^ 2) ≤ (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
    simp_rw [sq_abs]
    have heq : (∑' n : Fin 3 → ℕ, dirSineCoeff L W n ^ 2) = ∫ x in boxSetND b3 L, W x * W x := by
      simpa [sq] using hparsW.tsum_eq
    rw [heq]
    have hi1 := integrableOn_boxSetND_of_continuousR b3 L (f := fun x => W x * W x) (hW.mul hW)
    have hi2 := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun _ => M_W ^ 2) continuous_const
    refine (MeasureTheory.setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x hx => by
      have h1 := hW_b x (dfh_boxSetND_subset_closedBox3 hx)
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hφ_le : (∑' n : Fin 3 → ℕ, |dirSineCoeff L φ n| ^ 2) ≤ ‖embH1 L hL φ hφ‖ ^ 2 := by
    simp_rw [sq_abs]
    exact (Summable.tsum_le_tsum (fun n => by
      have hp := dirEig3D_pos hL n; nlinarith [sq_nonneg (dirSineCoeff L φ n)])
      hφ_sq_sum hsum_φ).trans htsum_φ
  calc |∫ x in boxSetND b3 L, W x * φ x|
      ≤ Real.sqrt (∑' n, |dirSineCoeff L W n| ^ 2) *
        Real.sqrt (∑' n, |dirSineCoeff L φ n| ^ 2) := habs_le.trans hcs
    _ ≤ (M_W * Real.sqrt (L ^ 3)) * ‖embH1 L hL φ hφ‖ :=
        mul_le_mul ((Real.sqrt_le_sqrt hW_le).trans_eq (Real.sqrt_sq (by positivity)))
          ((Real.sqrt_le_sqrt hφ_le).trans_eq (Real.sqrt_sq (norm_nonneg _)))
          (Real.sqrt_nonneg _) (by positivity)

/-! ### Section 2: Exact Propagating & Evanescent Single-Face Helmholtz Waveguide Modes -/

/-- Transverse Dirichlet-sine wavenumber `μ(n₁, n₂) = (π / L) √((n₁ + 1)² + (n₂ + 1)²)`. -/
noncomputable def wgTransFreq (L : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (Real.pi / L) * Real.sqrt (((n₁ : ℝ) + 1) ^ 2 + ((n₂ : ℝ) + 1) ^ 2)

lemma wgTransFreq_pos {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) : 0 < wgTransFreq L n₁ n₂ := by
  unfold wgTransFreq
  exact mul_pos (div_pos Real.pi_pos hL) (Real.sqrt_pos.mpr (by positivity))

lemma wgTransFreq_sq (L : ℝ) (n₁ n₂ : ℕ) :
    wgTransFreq L n₁ n₂ ^ 2 =
      (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 + (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 := by
  unfold wgTransFreq
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- Propagating axial wavenumber `ω_k(n₁, n₂) = √(k² - μ(n₁, n₂)²)`. -/
noncomputable def wgPropFreq (L k : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  Real.sqrt (k ^ 2 - wgTransFreq L n₁ n₂ ^ 2)

/-- Evanescent axial decay rate `γ_k(n₁, n₂) = √(μ(n₁, n₂)² - k²)`. -/
noncomputable def wgEvanFreq (L k : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  Real.sqrt (wgTransFreq L n₁ n₂ ^ 2 - k ^ 2)

/-- Exact propagating top-face (`F_+`) Helmholtz waveguide mode (`μ(n₁, n₂) < k`). -/
noncomputable def topFaceHelmProp (L k : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.sin (wgPropFreq L k n₁ n₂ * (x 0 + L / 2)) *
    dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)

/-- Exact propagating bottom-face (`F_-`) Helmholtz waveguide mode (`μ(m₁, m₂) < k`). -/
noncomputable def botFaceHelmProp (L k : ℝ) (m₁ m₂ : ℕ) (x : R3) : ℝ :=
  Real.sin (wgPropFreq L k m₁ m₂ * (L / 2 - x 0)) *
    dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)

/-- Exact evanescent top-face (`F_+`) Helmholtz waveguide mode (`μ(n₁, n₂) > k`). -/
noncomputable def topFaceHelmEvan (L k : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.sinh (wgEvanFreq L k n₁ n₂ * (x 0 + L / 2)) *
    dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)

/-- Exact evanescent bottom-face (`F_-`) Helmholtz waveguide mode (`μ(m₁, m₂) > k`). -/
noncomputable def botFaceHelmEvan (L k : ℝ) (m₁ m₂ : ℕ) (x : R3) : ℝ :=
  Real.sinh (wgEvanFreq L k m₁ m₂ * (L / 2 - x 0)) *
    dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)

lemma topFaceHelmProp_vanishesOffTopFace {L k : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) :
    VanishesOffTopFace L (topFaceHelmProp L k n₁ n₂) := by
  intro x hx; unfold topFaceHelmProp
  rcases hx with h0 | h1m | h1p | h2m | h2p
  · rw [h0, show -L / 2 + L / 2 = 0 by ring, mul_zero, Real.sin_zero, zero_mul, zero_mul]
  · rw [h1m, dirSine1D_neg_half hL, mul_zero, zero_mul]
  · rw [h1p, dirSine1D_pos_half hL, mul_zero, zero_mul]
  · rw [h2m, dirSine1D_neg_half hL, mul_zero]
  · rw [h2p, dirSine1D_pos_half hL, mul_zero]

lemma botFaceHelmProp_vanishesOffBotFace {L k : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ) :
    VanishesOffBotFace L (botFaceHelmProp L k m₁ m₂) := by
  intro x hx; unfold botFaceHelmProp
  rcases hx with h0 | h1m | h1p | h2m | h2p
  · rw [h0, show L / 2 - L / 2 = 0 by ring, mul_zero, Real.sin_zero, zero_mul, zero_mul]
  · rw [h1m, dirSine1D_neg_half hL, mul_zero, zero_mul]
  · rw [h1p, dirSine1D_pos_half hL, mul_zero, zero_mul]
  · rw [h2m, dirSine1D_neg_half hL, mul_zero]
  · rw [h2p, dirSine1D_pos_half hL, mul_zero]

lemma topFaceHelmEvan_vanishesOffTopFace {L k : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) :
    VanishesOffTopFace L (topFaceHelmEvan L k n₁ n₂) := by
  intro x hx; unfold topFaceHelmEvan
  rcases hx with h0 | h1m | h1p | h2m | h2p
  · rw [h0, show -L / 2 + L / 2 = 0 by ring, mul_zero, Real.sinh_zero, zero_mul, zero_mul]
  · rw [h1m, dirSine1D_neg_half hL, mul_zero, zero_mul]
  · rw [h1p, dirSine1D_pos_half hL, mul_zero, zero_mul]
  · rw [h2m, dirSine1D_neg_half hL, mul_zero]
  · rw [h2p, dirSine1D_pos_half hL, mul_zero]

lemma botFaceHelmEvan_vanishesOffBotFace {L k : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ) :
    VanishesOffBotFace L (botFaceHelmEvan L k m₁ m₂) := by
  intro x hx; unfold botFaceHelmEvan
  rcases hx with h0 | h1m | h1p | h2m | h2p
  · rw [h0, show L / 2 - L / 2 = 0 by ring, mul_zero, Real.sinh_zero, zero_mul, zero_mul]
  · rw [h1m, dirSine1D_neg_half hL, mul_zero, zero_mul]
  · rw [h1p, dirSine1D_pos_half hL, mul_zero, zero_mul]
  · rw [h2m, dirSine1D_neg_half hL, mul_zero]
  · rw [h2p, dirSine1D_pos_half hL, mul_zero]

lemma contDiff_topFaceHelmProp (L k : ℝ) (n₁ n₂ : ℕ) :
    ContDiff ℝ 2 (topFaceHelmProp L k n₁ n₂) := by
  unfold topFaceHelmProp
  have h0 : ContDiff ℝ 2 (fun x : R3 => Real.sin (wgPropFreq L k n₁ n₂ * (x 0 + L / 2))) :=
    (Real.contDiff_sin.of_le le_top).comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.add contDiff_const))
  have h1 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L n₁ (x 1)) :=
    ((dirSine1D_contDiff L n₁).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L n₂ (x 2)) :=
    ((dirSine1D_contDiff L n₂).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma contDiff_botFaceHelmProp (L k : ℝ) (m₁ m₂ : ℕ) :
    ContDiff ℝ 2 (botFaceHelmProp L k m₁ m₂) := by
  unfold botFaceHelmProp
  have h0 : ContDiff ℝ 2 (fun x : R3 => Real.sin (wgPropFreq L k m₁ m₂ * (L / 2 - x 0))) :=
    (Real.contDiff_sin.of_le le_top).comp
      (contDiff_const.mul (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff))
  have h1 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L m₁ (x 1)) :=
    ((dirSine1D_contDiff L m₁).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L m₂ (x 2)) :=
    ((dirSine1D_contDiff L m₂).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma contDiff_topFaceHelmEvan (L k : ℝ) (n₁ n₂ : ℕ) :
    ContDiff ℝ 2 (topFaceHelmEvan L k n₁ n₂) := by
  unfold topFaceHelmEvan
  have h0 : ContDiff ℝ 2 (fun x : R3 => Real.sinh (wgEvanFreq L k n₁ n₂ * (x 0 + L / 2))) :=
    (Real.contDiff_sinh.of_le le_top).comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.add contDiff_const))
  have h1 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L n₁ (x 1)) :=
    ((dirSine1D_contDiff L n₁).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L n₂ (x 2)) :=
    ((dirSine1D_contDiff L n₂).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma contDiff_botFaceHelmEvan (L k : ℝ) (m₁ m₂ : ℕ) :
    ContDiff ℝ 2 (botFaceHelmEvan L k m₁ m₂) := by
  unfold botFaceHelmEvan
  have h0 : ContDiff ℝ 2 (fun x : R3 => Real.sinh (wgEvanFreq L k m₁ m₂ * (L / 2 - x 0))) :=
    (Real.contDiff_sinh.of_le le_top).comp
      (contDiff_const.mul (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff))
  have h1 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L m₁ (x 1)) :=
    ((dirSine1D_contDiff L m₁).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L m₂ (x 2)) :=
    ((dirSine1D_contDiff L m₂).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

/-- Directional derivative of a separable product `f₀(x 0) * f₁(x 1) * f₂(x 2)` along `b3 j`. -/
private lemma dirDerivR_sep3 {f₀ f₁ f₂ f₀' f₁' f₂' : ℝ → ℝ}
    (hd0 : ∀ t, HasDerivAt f₀ (f₀' t) t)
    (hd1 : ∀ t, HasDerivAt f₁ (f₁' t) t)
    (hd2 : ∀ t, HasDerivAt f₂ (f₂' t) t) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) x =
      match j with
      | 0 => f₀' (x 0) * f₁ (x 1) * f₂ (x 2)
      | 1 => f₀ (x 0) * f₁' (x 1) * f₂ (x 2)
      | 2 => f₀ (x 0) * f₁ (x 1) * f₂' (x 2) := by
  have hb3_coord : ∀ (i k : Fin 3), (b3 k) i = if i = k then 1 else 0 := fun i k => by
    rw [← sl_inner_b3 i]
    by_cases h : i = k
    · subst h; rw [b3.inner_eq_one]; simp
    · rw [b3.inner_eq_zero h]; simp [h]
  have h0 : HasFDerivAt (fun y : R3 => f₀ (y 0))
      (f₀' (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (hd0 (x 0)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : R3 => f₁ (y 1))
      (f₁' (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
    (hd1 (x 1)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : R3 => f₂ (y 2))
      (f₂' (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (hd2 (x 2)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hprod := (h0.fun_mul h1).fun_mul h2
  unfold dirDerivR
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change f₀ (x 0) * f₁ (x 1) * (f₂' (x 2) * (b3 j) 2) +
      f₂ (x 2) * (f₀ (x 0) * (f₁' (x 1) * (b3 j) 1) + f₁ (x 1) * (f₀' (x 0) * (b3 j) 0)) = _
  simp only [hb3_coord]
  fin_cases j <;> simp <;> ring

private lemma laplacianR_sep3 {f₀ f₁ f₂ f₀' f₁' f₂' f₀'' f₁'' f₂'' : ℝ → ℝ}
    (hd0 : ∀ t, HasDerivAt f₀ (f₀' t) t) (hd0' : ∀ t, HasDerivAt f₀' (f₀'' t) t)
    (hd1 : ∀ t, HasDerivAt f₁ (f₁' t) t) (hd1' : ∀ t, HasDerivAt f₁' (f₁'' t) t)
    (hd2 : ∀ t, HasDerivAt f₂ (f₂' t) t) (hd2' : ∀ t, HasDerivAt f₂' (f₂'' t) t)
    (x : R3) :
    laplacianR (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) x =
      f₀'' (x 0) * f₁ (x 1) * f₂ (x 2) +
      f₀ (x 0) * f₁'' (x 1) * f₂ (x 2) +
      f₀ (x 0) * f₁ (x 1) * f₂'' (x 2) := by
  unfold laplacianR
  rw [Fin.sum_univ_three]
  have h0 : dirDerivR b3 0 (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) =
      fun y => f₀' (y 0) * f₁ (y 1) * f₂ (y 2) := funext fun y => dirDerivR_sep3 hd0 hd1 hd2 0 y
  have h1 : dirDerivR b3 1 (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) =
      fun y => f₀ (y 0) * f₁' (y 1) * f₂ (y 2) := funext fun y => dirDerivR_sep3 hd0 hd1 hd2 1 y
  have h2 : dirDerivR b3 2 (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) =
      fun y => f₀ (y 0) * f₁ (y 1) * f₂' (y 2) := funext fun y => dirDerivR_sep3 hd0 hd1 hd2 2 y
  rw [h0, h1, h2, dirDerivR_sep3 hd0' hd1 hd2 0 x, dirDerivR_sep3 hd0 hd1' hd2 1 x,
    dirDerivR_sep3 hd0 hd1 hd2' 2 x]

private lemma dirSine1D_hasDerivAt_pair (L : ℝ) (n : ℕ) :
    (∀ t, HasDerivAt (dirSine1D L n)
      (Real.sqrt (2 / L) * (Real.pi * ((n : ℝ) + 1) / L) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * (t + L / 2) / L)) t) ∧
    (∀ t, HasDerivAt (fun s => Real.sqrt (2 / L) * (Real.pi * ((n : ℝ) + 1) / L) *
        Real.cos (Real.pi * ((n : ℝ) + 1) * (s + L / 2) / L))
      (-((Real.pi * ((n : ℝ) + 1) / L) ^ 2) * dirSine1D L n t) t) := by
  set α : ℝ := Real.pi * ((n : ℝ) + 1) / L
  constructor
  · intro t
    have hfun : dirSine1D L n = fun s => Real.sqrt (2 / L) * Real.sin (α * (s + L / 2)) :=
      funext fun s => by unfold dirSine1D; dsimp only [α]; ring_nf
    rw [hfun]
    have h1 : HasDerivAt (fun s => α * (s + L / 2)) α t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul α
    refine (h1.sin.const_mul (Real.sqrt (2 / L))).congr_deriv ?_
    dsimp only [α]; ring_nf
  · intro t
    have hfun : (fun s => Real.sqrt (2 / L) * α *
        Real.cos (Real.pi * ((n : ℝ) + 1) * (s + L / 2) / L)) =
        fun s => (Real.sqrt (2 / L) * α) * Real.cos (α * (s + L / 2)) :=
      funext fun s => by dsimp only [α]; ring_nf
    rw [hfun]
    have h1 : HasDerivAt (fun s => α * (s + L / 2)) α t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul α
    refine (h1.cos.const_mul (Real.sqrt (2 / L) * α)).congr_deriv ?_
    unfold dirSine1D; dsimp only [α]; ring_nf

lemma helmOpR_topFaceHelmProp_eq_zero {L k : ℝ} {n₁ n₂ : ℕ}
    (hprop : wgTransFreq L n₁ n₂ ^ 2 ≤ k ^ 2) (x : R3) :
    helmOpR k (topFaceHelmProp L k n₁ n₂) x = 0 := by
  set ω := wgPropFreq L k n₁ n₂
  have hω2 : ω ^ 2 = k ^ 2 - wgTransFreq L n₁ n₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hprop)
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sin (ω * (s + L / 2)))
      (ω * Real.cos (ω * (t + L / 2))) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (s + L / 2)) ω t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul ω
    exact h1.sin.congr_deriv (by ring)
  have hd0' : ∀ t, HasDerivAt (fun s => ω * Real.cos (ω * (s + L / 2)))
      (-(ω ^ 2) * Real.sin (ω * (t + L / 2))) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (s + L / 2)) ω t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul ω
    exact (h1.cos.const_mul ω).congr_deriv (by ring)
  have ⟨hd1, hd1'⟩ := dirSine1D_hasDerivAt_pair L n₁
  have ⟨hd2, hd2'⟩ := dirSine1D_hasDerivAt_pair L n₂
  have hlap := laplacianR_sep3 hd0 hd0' hd1 hd1' hd2 hd2' x
  unfold helmOpR topFaceHelmProp
  rw [hlap]
  have hmu2 := wgTransFreq_sq L n₁ n₂
  have hfac : ω ^ 2 + (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 +
      (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 - k ^ 2 = 0 := by linarith
  linear_combination -(Real.sin (ω * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
    dirSine1D L n₂ (x 2)) * hfac

lemma helmOpR_botFaceHelmProp_eq_zero {L k : ℝ} {m₁ m₂ : ℕ}
    (hprop : wgTransFreq L m₁ m₂ ^ 2 ≤ k ^ 2) (x : R3) :
    helmOpR k (botFaceHelmProp L k m₁ m₂) x = 0 := by
  set ω := wgPropFreq L k m₁ m₂
  have hω2 : ω ^ 2 = k ^ 2 - wgTransFreq L m₁ m₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hprop)
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sin (ω * (L / 2 - s)))
      (-ω * Real.cos (ω * (L / 2 - t))) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (L / 2 - s)) (-ω) t := by
      simpa using ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).const_mul ω
    exact h1.sin.congr_deriv (by ring)
  have hd0' : ∀ t, HasDerivAt (fun s => -ω * Real.cos (ω * (L / 2 - s)))
      (-(ω ^ 2) * Real.sin (ω * (L / 2 - t))) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (L / 2 - s)) (-ω) t := by
      simpa using ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).const_mul ω
    exact (h1.cos.const_mul (-ω)).congr_deriv (by ring)
  have ⟨hd1, hd1'⟩ := dirSine1D_hasDerivAt_pair L m₁
  have ⟨hd2, hd2'⟩ := dirSine1D_hasDerivAt_pair L m₂
  have hlap := laplacianR_sep3 hd0 hd0' hd1 hd1' hd2 hd2' x
  unfold helmOpR botFaceHelmProp
  rw [hlap]
  have hmu2 := wgTransFreq_sq L m₁ m₂
  have hfac : ω ^ 2 + (Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2 +
      (Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2 - k ^ 2 = 0 := by linarith
  linear_combination -(Real.sin (ω * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) *
    dirSine1D L m₂ (x 2)) * hfac

lemma helmOpR_topFaceHelmEvan_eq_zero {L k : ℝ} {n₁ n₂ : ℕ}
    (hevan : k ^ 2 ≤ wgTransFreq L n₁ n₂ ^ 2) (x : R3) :
    helmOpR k (topFaceHelmEvan L k n₁ n₂) x = 0 := by
  set γ := wgEvanFreq L k n₁ n₂
  have hγ2 : γ ^ 2 = wgTransFreq L n₁ n₂ ^ 2 - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hevan)
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sinh (γ * (s + L / 2)))
      (γ * Real.cosh (γ * (t + L / 2))) t := fun t => by
    have h1 : HasDerivAt (fun s => γ * (s + L / 2)) γ t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul γ
    exact h1.sinh.congr_deriv (by ring)
  have hd0' : ∀ t, HasDerivAt (fun s => γ * Real.cosh (γ * (s + L / 2)))
      (γ ^ 2 * Real.sinh (γ * (t + L / 2))) t := fun t => by
    have h1 : HasDerivAt (fun s => γ * (s + L / 2)) γ t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul γ
    exact (h1.cosh.const_mul γ).congr_deriv (by ring)
  have ⟨hd1, hd1'⟩ := dirSine1D_hasDerivAt_pair L n₁
  have ⟨hd2, hd2'⟩ := dirSine1D_hasDerivAt_pair L n₂
  have hlap := laplacianR_sep3 hd0 hd0' hd1 hd1' hd2 hd2' x
  unfold helmOpR topFaceHelmEvan
  rw [hlap]
  have hmu2 := wgTransFreq_sq L n₁ n₂
  have hfac : -γ ^ 2 + (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 +
      (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 - k ^ 2 = 0 := by linarith
  linear_combination -(Real.sinh (γ * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
    dirSine1D L n₂ (x 2)) * hfac

lemma helmOpR_botFaceHelmEvan_eq_zero {L k : ℝ} {m₁ m₂ : ℕ}
    (hevan : k ^ 2 ≤ wgTransFreq L m₁ m₂ ^ 2) (x : R3) :
    helmOpR k (botFaceHelmEvan L k m₁ m₂) x = 0 := by
  set γ := wgEvanFreq L k m₁ m₂
  have hγ2 : γ ^ 2 = wgTransFreq L m₁ m₂ ^ 2 - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hevan)
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sinh (γ * (L / 2 - s)))
      (-γ * Real.cosh (γ * (L / 2 - t))) t := fun t => by
    have h1 : HasDerivAt (fun s => γ * (L / 2 - s)) (-γ) t := by
      simpa using ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).const_mul γ
    exact h1.sinh.congr_deriv (by ring)
  have hd0' : ∀ t, HasDerivAt (fun s => -γ * Real.cosh (γ * (L / 2 - s)))
      (γ ^ 2 * Real.sinh (γ * (L / 2 - t))) t := fun t => by
    have h1 : HasDerivAt (fun s => γ * (L / 2 - s)) (-γ) t := by
      simpa using ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).const_mul γ
    exact (h1.cosh.const_mul (-γ)).congr_deriv (by ring)
  have ⟨hd1, hd1'⟩ := dirSine1D_hasDerivAt_pair L m₁
  have ⟨hd2, hd2'⟩ := dirSine1D_hasDerivAt_pair L m₂
  have hlap := laplacianR_sep3 hd0 hd0' hd1 hd1' hd2 hd2' x
  unfold helmOpR botFaceHelmEvan
  rw [hlap]
  have hmu2 := wgTransFreq_sq L m₁ m₂
  have hfac : -γ ^ 2 + (Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2 +
      (Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2 - k ^ 2 = 0 := by linarith
  linear_combination -(Real.sinh (γ * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) *
    dirSine1D L m₂ (x 2)) * hfac

/-- Uniform `C(closedBox3 L)` bound on propagating waveguide modes (zero exponential growth!). -/
lemma abs_topFaceHelmProp_le {L k : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) (x : R3) :
    |topFaceHelmProp L k n₁ n₂ x| ≤ 2 / L := by
  unfold topFaceHelmProp
  rw [abs_mul, abs_mul]
  calc _ ≤ 1 * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
        mul_le_mul (mul_le_mul (Real.abs_sin_le_one _) (abs_dirSine1D_le hL n₁ _)
          (abs_nonneg _) zero_le_one) (abs_dirSine1D_le hL n₂ _) (abs_nonneg _) (by positivity)
    _ = 2 / L := by rw [one_mul, Real.mul_self_sqrt (by positivity)]

lemma abs_botFaceHelmProp_le {L k : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ) (x : R3) :
    |botFaceHelmProp L k m₁ m₂ x| ≤ 2 / L := by
  unfold botFaceHelmProp
  rw [abs_mul, abs_mul]
  calc _ ≤ 1 * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
        mul_le_mul (mul_le_mul (Real.abs_sin_le_one _) (abs_dirSine1D_le hL m₁ _)
          (abs_nonneg _) zero_le_one) (abs_dirSine1D_le hL m₂ _) (abs_nonneg _) (by positivity)
    _ = 2 / L := by rw [one_mul, Real.mul_self_sqrt (by positivity)]

/-- `H¹(Q_L)` norm bound for propagating bottom-face mode `botFaceHelmProp` (`O(1 + k)`). -/
lemma norm_embH1_botFaceHelmProp_le {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k) {m₁ m₂ : ℕ}
    (hprop : wgTransFreq L m₁ m₂ ^ 2 ≤ k ^ 2) :
    ‖embH1 L hL (botFaceHelmProp L k m₁ m₂)
      ((contDiff_botFaceHelmProp L k m₁ m₂).of_le (by norm_num))‖ ≤
      (2 * Real.sqrt L) * (1 + k) := by
  have hsq := norm_embH1_sq_eq hL ((contDiff_botFaceHelmProp L k m₁ m₂).of_le (by norm_num))
  set ω := wgPropFreq L k m₁ m₂
  set α₁ := Real.pi * ((m₁ : ℝ) + 1) / L
  set α₂ := Real.pi * ((m₂ : ℝ) + 1) / L
  have hμ2 := wgTransFreq_sq L m₁ m₂
  have hω2 : ω ^ 2 = k ^ 2 - wgTransFreq L m₁ m₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hprop)
  have hsum_freq : ω ^ 2 + α₁ ^ 2 + α₂ ^ 2 = k ^ 2 := by linarith
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sin (ω * (L / 2 - s)))
      (-ω * Real.cos (ω * (L / 2 - t))) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (L / 2 - s)) (-ω) t := by
      simpa using ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).const_mul ω
    exact h1.sin.congr_deriv (by ring)
  have hpt : ∀ x ∈ boxSetND b3 L,
      botFaceHelmProp L k m₁ m₂ x ^ 2 +
        ∑ j : Fin 3, dirDerivR b3 j (botFaceHelmProp L k m₁ m₂) x ^ 2 ≤
        (2 / L) ^ 2 * (1 + k ^ 2) := fun x _ => by
    rw [Fin.sum_univ_three]
    have hd_val := fun j => dirDerivR_sep3 hd0 (dirSine1D_hasDerivAt_pair L m₁).1
      (dirSine1D_hasDerivAt_pair L m₂).1 j x
    change botFaceHelmProp L k m₁ m₂ x ^ 2 +
      (dirDerivR b3 0 (fun y => Real.sin (ω * (L / 2 - y 0)) * dirSine1D L m₁ (y 1) *
          dirSine1D L m₂ (y 2)) x ^ 2 +
       dirDerivR b3 1 (fun y => Real.sin (ω * (L / 2 - y 0)) * dirSine1D L m₁ (y 1) *
          dirSine1D L m₂ (y 2)) x ^ 2 +
       dirDerivR b3 2 (fun y => Real.sin (ω * (L / 2 - y 0)) * dirSine1D L m₁ (y 1) *
          dirSine1D L m₂ (y 2)) x ^ 2) ≤ _
    rw [hd_val 0, hd_val 1, hd_val 2]
    have hb0 : botFaceHelmProp L k m₁ m₂ x ^ 2 ≤ (2 / L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_botFaceHelmProp_le hL m₁ m₂ x) 2
    have h1_le : (-ω * Real.cos (ω * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) *
        dirSine1D L m₂ (x 2)) ^ 2 ≤ (2 / L) ^ 2 * ω ^ 2 := by
      have ha : |-ω * Real.cos (ω * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) *
          dirSine1D L m₂ (x 2)| ≤ (2 / L) * ω := by
        have hω_nn : 0 ≤ ω := Real.sqrt_nonneg _
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hω_nn]
        calc ω * |Real.cos _| * |dirSine1D L m₁ (x 1)| * |dirSine1D L m₂ (x 2)|
            ≤ ω * 1 * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                hω_nn) (abs_dirSine1D_le hL m₁ _) (abs_nonneg _) (by positivity))
                (abs_dirSine1D_le hL m₂ _) (abs_nonneg _) (by positivity)
          _ = (2 / L) * ω := by rw [mul_one, mul_assoc, Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = (2 / L) ^ 2 * ω ^ 2 := by ring
    have h2_le : (Real.sin (ω * (L / 2 - x 0)) * (Real.sqrt (2 / L) * α₁ *
        Real.cos (Real.pi * ((m₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L m₂ (x 2)) ^ 2 ≤
        (2 / L) ^ 2 * α₁ ^ 2 := by
      have ha : |Real.sin (ω * (L / 2 - x 0)) * (Real.sqrt (2 / L) * α₁ *
          Real.cos (Real.pi * ((m₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L m₂ (x 2)| ≤
          (2 / L) * α₁ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ α₁)]
        calc _ ≤ 1 * (Real.sqrt (2 / L) * α₁ * 1) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (Real.abs_sin_le_one _)
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                (by positivity) zero_le_one) (abs_dirSine1D_le hL m₂ _)
                (abs_nonneg _) (by positivity)
          _ = (2 / L) * α₁ := by
              rw [one_mul, mul_one, mul_comm (Real.sqrt (2 / L)) α₁, mul_assoc,
                Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * α₁) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = (2 / L) ^ 2 * α₁ ^ 2 := by ring
    have h3_le : (Real.sin (ω * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) * (Real.sqrt (2 / L) * α₂ *
        Real.cos (Real.pi * ((m₂ : ℝ) + 1) * (x 2 + L / 2) / L))) ^ 2 ≤
        (2 / L) ^ 2 * α₂ ^ 2 := by
      have ha : |Real.sin (ω * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) * (Real.sqrt (2 / L) * α₂ *
          Real.cos (Real.pi * ((m₂ : ℝ) + 1) * (x 2 + L / 2) / L))| ≤
          (2 / L) * α₂ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ α₂)]
        calc _ ≤ 1 * Real.sqrt (2 / L) * (Real.sqrt (2 / L) * α₂ * 1) :=
              mul_le_mul (mul_le_mul (Real.abs_sin_le_one _) (abs_dirSine1D_le hL m₁ _)
                (abs_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                (by positivity) (by positivity)
          _ = (2 / L) * α₂ := by
              rw [one_mul, mul_one, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * α₂) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = (2 / L) ^ 2 * α₂ ^ 2 := by ring
    nlinarith
  have hi_f := integrableOn_boxSetND_of_continuousR b3 L
    (f := fun x => botFaceHelmProp L k m₁ m₂ x ^ 2)
    ((contDiff_botFaceHelmProp L k m₁ m₂).continuous.pow 2)
  have hi_d : ∀ j : Fin 3, IntegrableOn (fun x => dirDerivR b3 j (botFaceHelmProp L k m₁ m₂) x ^ 2)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuousR b3 L
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (((contDiff_botFaceHelmProp L k m₁ m₂).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero)).pow 2)
  have htot : ‖embH1 L hL (botFaceHelmProp L k m₁ m₂)
      ((contDiff_botFaceHelmProp L k m₁ m₂).of_le (by norm_num))‖ ^ 2 ≤
      ((2 * Real.sqrt L) * (1 + k)) ^ 2 := by
    rw [hsq, ← sl_integral_finset_sum Finset.univ (fun j _ => hi_d j),
      ← integral_add hi_f (sl_integrable_finset_sum Finset.univ (fun j _ => hi_d j))]
    have hi_sum : IntegrableOn (fun x => botFaceHelmProp L k m₁ m₂ x ^ 2 +
        ∑ j : Fin 3, dirDerivR b3 j (botFaceHelmProp L k m₁ m₂) x ^ 2) (boxSetND b3 L) volume :=
      hi_f.add (sl_integrable_finset_sum Finset.univ (fun j _ => hi_d j))
    refine (MeasureTheory.setIntegral_mono_on hi_sum
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun _ => (2 / L) ^ 2 * (1 + k ^ 2)) continuous_const)
      (measurableSet_boxSetND b3 L) hpt).trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    have h1 : L ^ 3 * ((2 / L) ^ 2 * (1 + k ^ 2)) = 4 * L * (1 + k ^ 2) := by
      field_simp [hL.ne']; ring
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt hL.le]
    nlinarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (by positivity)))

/-- Sup-norm bound on evanescent modes on `closedBox3 L`. -/
lemma abs_topFaceHelmEvan_le {L k : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ)
    {x : R3} (hx : x ∈ closedBox3 L) :
    |topFaceHelmEvan L k n₁ n₂ x| ≤ (2 / L) * Real.exp (wgEvanFreq L k n₁ n₂ * L) := by
  unfold topFaceHelmEvan
  rw [abs_mul, abs_mul]
  have hx0 := dfh_mem_closedBox3_coord hx 0
  have hγ : 0 ≤ wgEvanFreq L k n₁ n₂ := Real.sqrt_nonneg _
  have harg_nn : 0 ≤ wgEvanFreq L k n₁ n₂ * (x 0 + L / 2) := mul_nonneg hγ (by linarith [hx0.1])
  have harg_le : wgEvanFreq L k n₁ n₂ * (x 0 + L / 2) ≤ wgEvanFreq L k n₁ n₂ * L :=
    mul_le_mul_of_nonneg_left (by linarith [hx0.2]) hγ
  have hsinh : |Real.sinh (wgEvanFreq L k n₁ n₂ * (x 0 + L / 2))| ≤
      Real.exp (wgEvanFreq L k n₁ n₂ * L) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg_nn), Real.sinh_eq]
    have h1 : Real.exp (wgEvanFreq L k n₁ n₂ * (x 0 + L / 2)) ≤
        Real.exp (wgEvanFreq L k n₁ n₂ * L) := Real.exp_le_exp.mpr harg_le
    linarith [Real.exp_pos (wgEvanFreq L k n₁ n₂ * L),
      Real.exp_pos (-(wgEvanFreq L k n₁ n₂ * (x 0 + L / 2)))]
  calc _ ≤ Real.exp (wgEvanFreq L k n₁ n₂ * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
        mul_le_mul (mul_le_mul hsinh (abs_dirSine1D_le hL n₁ _) (abs_nonneg _) (by positivity))
          (abs_dirSine1D_le hL n₂ _) (abs_nonneg _) (by positivity)
    _ = (2 / L) * Real.exp (wgEvanFreq L k n₁ n₂ * L) := by
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring

lemma abs_botFaceHelmEvan_le {L k : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ)
    {x : R3} (hx : x ∈ closedBox3 L) :
    |botFaceHelmEvan L k m₁ m₂ x| ≤ (2 / L) * Real.exp (wgEvanFreq L k m₁ m₂ * L) := by
  unfold botFaceHelmEvan
  rw [abs_mul, abs_mul]
  have hx0 := dfh_mem_closedBox3_coord hx 0
  have hγ : 0 ≤ wgEvanFreq L k m₁ m₂ := Real.sqrt_nonneg _
  have harg_nn : 0 ≤ wgEvanFreq L k m₁ m₂ * (L / 2 - x 0) := mul_nonneg hγ (by linarith [hx0.2])
  have harg_le : wgEvanFreq L k m₁ m₂ * (L / 2 - x 0) ≤ wgEvanFreq L k m₁ m₂ * L :=
    mul_le_mul_of_nonneg_left (by linarith [hx0.1]) hγ
  have hsinh : |Real.sinh (wgEvanFreq L k m₁ m₂ * (L / 2 - x 0))| ≤
      Real.exp (wgEvanFreq L k m₁ m₂ * L) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg_nn), Real.sinh_eq]
    have h1 : Real.exp (wgEvanFreq L k m₁ m₂ * (L / 2 - x 0)) ≤
        Real.exp (wgEvanFreq L k m₁ m₂ * L) := Real.exp_le_exp.mpr harg_le
    linarith [Real.exp_pos (wgEvanFreq L k m₁ m₂ * L),
      Real.exp_pos (-(wgEvanFreq L k m₁ m₂ * (L / 2 - x 0)))]
  calc _ ≤ Real.exp (wgEvanFreq L k m₁ m₂ * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
        mul_le_mul (mul_le_mul hsinh (abs_dirSine1D_le hL m₁ _) (abs_nonneg _) (by positivity))
          (abs_dirSine1D_le hL m₂ _) (abs_nonneg _) (by positivity)
    _ = (2 / L) * Real.exp (wgEvanFreq L k m₁ m₂ * L) := by
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring

/-- `H¹(Q_L)` norm bound for evanescent bottom-face mode `botFaceHelmEvan`. -/
lemma norm_embH1_botFaceHelmEvan_le {L k : ℝ} (hL : 0 < L) {m₁ m₂ : ℕ}
    (hevan : k ^ 2 ≤ wgTransFreq L m₁ m₂ ^ 2) :
    ‖embH1 L hL (botFaceHelmEvan L k m₁ m₂)
      ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖ ≤
      (4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) * Real.exp (wgEvanFreq L k m₁ m₂ * L) := by
  have hsq := norm_embH1_sq_eq hL ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))
  set γ := wgEvanFreq L k m₁ m₂
  set μ := wgTransFreq L m₁ m₂
  set α₁ := Real.pi * ((m₁ : ℝ) + 1) / L
  set α₂ := Real.pi * ((m₂ : ℝ) + 1) / L
  have hμ_pos : 0 < μ := wgTransFreq_pos hL m₁ m₂
  have hγ2 : γ ^ 2 = μ ^ 2 - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hevan)
  have hμ2 := wgTransFreq_sq L m₁ m₂
  have hd0 : ∀ t, HasDerivAt (fun s => Real.sinh (γ * (L / 2 - s)))
      (-γ * Real.cosh (γ * (L / 2 - t))) t := fun t => by
    have h1 : HasDerivAt (fun s => γ * (L / 2 - s)) (-γ) t := by
      simpa using ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).const_mul γ
    exact h1.sinh.congr_deriv (by ring)
  have hpt : ∀ x ∈ boxSetND b3 L,
      botFaceHelmEvan L k m₁ m₂ x ^ 2 +
        ∑ j : Fin 3, dirDerivR b3 j (botFaceHelmEvan L k m₁ m₂) x ^ 2 ≤
        (2 / L) ^ 2 * (1 + 2 * μ ^ 2) * Real.exp (γ * L) ^ 2 := fun x hx => by
    have hxcl := dfh_boxSetND_subset_closedBox3 hx
    have hx0 := dfh_mem_closedBox3_coord hxcl 0
    have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
    have harg_nn : 0 ≤ γ * (L / 2 - x 0) := mul_nonneg hγ_nn (by linarith [hx0.2])
    have harg_le : γ * (L / 2 - x 0) ≤ γ * L :=
      mul_le_mul_of_nonneg_left (by linarith [hx0.1]) hγ_nn
    have hcosh : |Real.cosh (γ * (L / 2 - x 0))| ≤ Real.exp (γ * L) := by
      rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      have h1 := Real.exp_le_exp.mpr harg_le
      have h2 := Real.exp_le_exp.mpr (show -(γ * (L / 2 - x 0)) ≤ γ * L by linarith)
      linarith
    have hsinh : |Real.sinh (γ * (L / 2 - x 0))| ≤ Real.exp (γ * L) := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg_nn), Real.sinh_eq]
      have h1 := Real.exp_le_exp.mpr harg_le
      linarith [Real.exp_pos (γ * L), Real.exp_pos (-(γ * (L / 2 - x 0)))]
    rw [Fin.sum_univ_three]
    have hd_val := fun j => dirDerivR_sep3 hd0 (dirSine1D_hasDerivAt_pair L m₁).1
      (dirSine1D_hasDerivAt_pair L m₂).1 j x
    change botFaceHelmEvan L k m₁ m₂ x ^ 2 +
      (dirDerivR b3 0 (fun y => Real.sinh (γ * (L / 2 - y 0)) * dirSine1D L m₁ (y 1) *
          dirSine1D L m₂ (y 2)) x ^ 2 +
       dirDerivR b3 1 (fun y => Real.sinh (γ * (L / 2 - y 0)) * dirSine1D L m₁ (y 1) *
          dirSine1D L m₂ (y 2)) x ^ 2 +
       dirDerivR b3 2 (fun y => Real.sinh (γ * (L / 2 - y 0)) * dirSine1D L m₁ (y 1) *
          dirSine1D L m₂ (y 2)) x ^ 2) ≤ _
    rw [hd_val 0, hd_val 1, hd_val 2]
    have hb0 : botFaceHelmEvan L k m₁ m₂ x ^ 2 ≤ ((2 / L) * Real.exp (γ * L)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_botFaceHelmEvan_le hL m₁ m₂ hxcl) 2
    have h1_le : (-γ * Real.cosh (γ * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) *
        dirSine1D L m₂ (x 2)) ^ 2 ≤ ((2 / L) * Real.exp (γ * L)) ^ 2 * γ ^ 2 := by
      have ha : |-γ * Real.cosh (γ * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) *
          dirSine1D L m₂ (x 2)| ≤ (2 / L) * Real.exp (γ * L) * γ := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hγ_nn]
        calc γ * |Real.cosh _| * |dirSine1D L m₁ (x 1)| * |dirSine1D L m₂ (x 2)|
            ≤ γ * Real.exp (γ * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcosh hγ_nn)
                (abs_dirSine1D_le hL m₁ _) (abs_nonneg _) (by positivity))
                (abs_dirSine1D_le hL m₂ _) (abs_nonneg _) (by positivity)
          _ = (2 / L) * Real.exp (γ * L) * γ := by
              rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * Real.exp (γ * L) * γ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = _ := by ring
    have h2_le : (Real.sinh (γ * (L / 2 - x 0)) * (Real.sqrt (2 / L) * α₁ *
        Real.cos (Real.pi * ((m₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L m₂ (x 2)) ^ 2 ≤
        ((2 / L) * Real.exp (γ * L)) ^ 2 * α₁ ^ 2 := by
      have ha : |Real.sinh (γ * (L / 2 - x 0)) * (Real.sqrt (2 / L) * α₁ *
          Real.cos (Real.pi * ((m₁ : ℝ) + 1) * (x 1 + L / 2) / L)) * dirSine1D L m₂ (x 2)| ≤
          (2 / L) * Real.exp (γ * L) * α₁ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ α₁)]
        calc _ ≤ Real.exp (γ * L) * (Real.sqrt (2 / L) * α₁ * 1) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul hsinh
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                (by positivity) (by positivity))
                (abs_dirSine1D_le hL m₂ _) (abs_nonneg _) (by positivity)
          _ = (2 / L) * Real.exp (γ * L) * α₁ := by
              rw [mul_one, mul_comm (Real.sqrt (2 / L)) α₁, mul_assoc, mul_assoc,
                Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * Real.exp (γ * L) * α₁) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = _ := by ring
    have h3_le : (Real.sinh (γ * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) * (Real.sqrt (2 / L) * α₂ *
        Real.cos (Real.pi * ((m₂ : ℝ) + 1) * (x 2 + L / 2) / L))) ^ 2 ≤
        ((2 / L) * Real.exp (γ * L)) ^ 2 * α₂ ^ 2 := by
      have ha : |Real.sinh (γ * (L / 2 - x 0)) * dirSine1D L m₁ (x 1) *
          (Real.sqrt (2 / L) * α₂ *
          Real.cos (Real.pi * ((m₂ : ℝ) + 1) * (x 2 + L / 2) / L))| ≤
          (2 / L) * Real.exp (γ * L) * α₂ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ α₂)]
        calc _ ≤ Real.exp (γ * L) * Real.sqrt (2 / L) * (Real.sqrt (2 / L) * α₂ * 1) :=
              mul_le_mul (mul_le_mul hsinh (abs_dirSine1D_le hL m₁ _)
                (abs_nonneg _) (by positivity))
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                (by positivity) (by positivity)
          _ = (2 / L) * Real.exp (γ * L) * α₂ := by
              rw [mul_one, mul_assoc, ← mul_assoc (Real.sqrt (2 / L)),
                Real.mul_self_sqrt (by positivity)]; ring
      rw [← sq_abs]
      calc _ ≤ ((2 / L) * Real.exp (γ * L) * α₂) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = _ := by ring
    have hsum_le : γ ^ 2 + α₁ ^ 2 + α₂ ^ 2 ≤ 2 * μ ^ 2 := by nlinarith [sq_nonneg k]
    have hpos : 0 ≤ ((2 / L) * Real.exp (γ * L)) ^ 2 := by positivity
    nlinarith
  have hi_f := integrableOn_boxSetND_of_continuousR b3 L
    (f := fun x => botFaceHelmEvan L k m₁ m₂ x ^ 2)
    ((contDiff_botFaceHelmEvan L k m₁ m₂).continuous.pow 2)
  have hi_d : ∀ j : Fin 3, IntegrableOn (fun x => dirDerivR b3 j (botFaceHelmEvan L k m₁ m₂) x ^ 2)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuousR b3 L
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (((contDiff_botFaceHelmEvan L k m₁ m₂).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero)).pow 2)
  have htot : ‖embH1 L hL (botFaceHelmEvan L k m₁ m₂)
      ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖ ^ 2 ≤
      ((4 * Real.sqrt L) * (1 + μ) * Real.exp (γ * L)) ^ 2 := by
    rw [hsq, ← sl_integral_finset_sum Finset.univ (fun j _ => hi_d j),
      ← integral_add hi_f (sl_integrable_finset_sum Finset.univ (fun j _ => hi_d j))]
    have hi_sum : IntegrableOn (fun x => botFaceHelmEvan L k m₁ m₂ x ^ 2 +
        ∑ j : Fin 3, dirDerivR b3 j (botFaceHelmEvan L k m₁ m₂) x ^ 2) (boxSetND b3 L) volume :=
      hi_f.add (sl_integrable_finset_sum Finset.univ (fun j _ => hi_d j))
    refine (MeasureTheory.setIntegral_mono_on hi_sum
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun _ => (2 / L) ^ 2 * (1 + 2 * μ ^ 2) * Real.exp (γ * L) ^ 2) continuous_const)
      (measurableSet_boxSetND b3 L) hpt).trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    have h1 : L ^ 3 * ((2 / L) ^ 2 * (1 + 2 * μ ^ 2) * Real.exp (γ * L) ^ 2) =
        4 * L * (1 + 2 * μ ^ 2) * Real.exp (γ * L) ^ 2 := by field_simp [hL.ne']; ring
    rw [h1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL.le]
    have hexp_nn : 0 ≤ Real.exp (γ * L) ^ 2 := by positivity
    have hbase : 4 * (1 + 2 * μ ^ 2) ≤ 4 ^ 2 * (1 + μ) ^ 2 := by nlinarith [hμ_pos]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbase hL.le) hexp_nn
    linarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (by positivity)))

/-! ### Section 3: Universal Analytic Toolkit (Discrete IVT, Euler `n`-Sine Expansion, 1D/3D IBP,
and Disjoint-Face Multilinear DtN Linearization) -/

/-- **5-Line Discrete Intermediate Value Theorem (no monotonicity required!):** -/
lemma exists_near_of_discrete_ivt (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) {y δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : f a ≤ y) (hhi : y ≤ f b)
    (hstep : ∀ i, a ≤ i → i < b → |f (i + 1) - f i| ≤ δ) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ |f i - y| ≤ δ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
  subst hk; clear hab
  induction k generalizing a with
  | zero =>
    refine ⟨a, le_rfl, le_rfl, ?_⟩
    have : f a = y := le_antisymm hlo (by simpa using hhi)
    rw [this, sub_self, abs_zero]; exact hδ
  | succ k ih =>
    by_cases h1 : y ≤ f (a + 1)
    · refine ⟨a, le_rfl, by omega, ?_⟩
      have hst := hstep a le_rfl (by omega)
      rw [abs_le] at hst ⊢
      constructor <;> linarith
    · push Not at h1
      have hhi' : y ≤ f ((a + 1) + k) := by rwa [show a + 1 + k = a + (k + 1) by omega]
      obtain ⟨i, hi1, hi2, hi3⟩ := ih h1.le hhi' (fun j hj1 hj2 =>
        hstep j (by omega) (by omega))
      exact ⟨i, by omega, by omega, hi3⟩

/-- Decreasing version of `exists_near_of_discrete_ivt`. -/
lemma exists_near_of_discrete_ivt_rev (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) {y δ : ℝ} (hδ : 0 ≤ δ)
    (hhi : y ≤ f a) (hlo : f b ≤ y)
    (hstep : ∀ i, a ≤ i → i < b → |f (i + 1) - f i| ≤ δ) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ |f i - y| ≤ δ := by
  obtain ⟨i, hi1, hi2, hi3⟩ := exists_near_of_discrete_ivt (fun n => -f n) hab hδ
    (neg_le_neg hhi) (neg_le_neg hlo) (fun j hj1 hj2 => by
      have h := hstep j hj1 hj2
      rwa [show -f (j + 1) - -f j = -(f (j + 1) - f j) by ring, abs_neg])
  refine ⟨i, hi1, hi2, ?_⟩
  rwa [show -f i - -y = -(f i - y) by ring, abs_neg] at hi3

/-- Sign `±1` associated to a boolean (`true ↦ 1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> simp [boolSign]

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

private lemma prod_two_I_sin_eq_sum_exp (n : ℕ) (θ : Fin n → ℝ) :
    ∏ j : Fin n, ((2 : ℂ) * Complex.I * (Real.sin (θ j) : ℂ)) =
      ∑ σ : Fin n → Bool,
        ((∏ j : Fin n, boolSign (σ j) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ j : Fin n, boolSign (σ j) * θ j : ℝ) : ℂ)) := by
  let g : Fin n → Bool → ℂ := fun j b =>
    (boolSign b : ℂ) * Complex.exp (Complex.I * ((boolSign b * θ j : ℝ) : ℂ))
  have hlhs : ∀ j : Fin n, (2 : ℂ) * Complex.I * (Real.sin (θ j) : ℂ) = ∑ b : Bool, g j b := by
    intro j
    rw [Fintype.sum_bool]
    dsimp only [g, boolSign]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.I * -(θ j : ℂ) = -(θ j : ℂ) * Complex.I := by ring
    have h2 : Complex.I * (θ j : ℂ) = (θ j : ℂ) * Complex.I := by ring
    rw [h1, h2]; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hlhs]
  rw [Fintype.prod_sum g]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only [g]
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum]
  congr 1; congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum]

/-- **Universal Odd-Length Sine Product Expansion:** -/
lemma prod_sin_odd_eq (d : ℕ) (θ : Fin (2 * d + 1) → ℝ) :
    ∏ j : Fin (2 * d + 1), Real.sin (θ j) =
      ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) *
        ∑ σ : Fin (2 * d + 1) → Bool,
          (∏ j : Fin (2 * d + 1), boolSign (σ j)) *
            Real.sin (∑ j : Fin (2 * d + 1), boolSign (σ j) * θ j) := by
  have h := congrArg Complex.im (prod_two_I_sin_eq_sum_exp (2 * d + 1) θ)
  have hlhs : (∏ j : Fin (2 * d + 1), ((2 : ℂ) * Complex.I * (Real.sin (θ j) : ℂ))).im =
      (2 : ℝ) ^ (2 * d + 1) * (-1 : ℝ) ^ d * ∏ j : Fin (2 * d + 1), Real.sin (θ j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_prod]
    have hIpow : Complex.I ^ (2 * d + 1) = (((-1 : ℝ) ^ d : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; rfl
    have h2pow : (2 : ℂ) ^ (2 * d + 1) = (((2 : ℝ) ^ (2 * d + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hIpow, h2pow]
    have heq : (((2 : ℝ) ^ (2 * d + 1) : ℝ) : ℂ) * ((((-1 : ℝ) ^ d : ℝ) : ℂ) * Complex.I) *
        ((∏ j : Fin (2 * d + 1), Real.sin (θ j) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (2 * d + 1) * (-1 : ℝ) ^ d *
          ∏ j : Fin (2 * d + 1), Real.sin (θ j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.mul_I_im, Complex.ofReal_re]
  have hrhs : (∑ σ : Fin (2 * d + 1) → Bool,
      ((∏ j : Fin (2 * d + 1), boolSign (σ j) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ j : Fin (2 * d + 1), boolSign (σ j) * θ j : ℝ) : ℂ))).im =
      ∑ σ : Fin (2 * d + 1) → Bool,
        (∏ j : Fin (2 * d + 1), boolSign (σ j)) *
          Real.sin (∑ j : Fin (2 * d + 1), boolSign (σ j) * θ j) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs, hrhs] at h
  have h2ne : (2 : ℝ) ^ (2 * d + 1) ≠ 0 := by positivity
  have h1sq : ((-1 : ℝ) ^ d) ^ 2 = 1 := by rw [sq, ← mul_pow]; norm_num
  calc ∏ j : Fin (2 * d + 1), Real.sin (θ j)
      = ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) *
          ((2 : ℝ) ^ (2 * d + 1) * (-1 : ℝ) ^ d * ∏ j : Fin (2 * d + 1), Real.sin (θ j)) := by
        have hstep : ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) *
            ((2 : ℝ) ^ (2 * d + 1) * (-1 : ℝ) ^ d) = 1 := by
          field_simp [h2ne]; exact h1sq
        linear_combination (∏ j : Fin (2 * d + 1), Real.sin (θ j)) * hstep.symm
    _ = _ := by rw [h]

/-- **Universal Even-Length Sine Product Expansion:** -/
lemma prod_sin_even_eq (d : ℕ) (θ : Fin (2 * d) → ℝ) :
    ∏ j : Fin (2 * d), Real.sin (θ j) =
      ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d)) *
        ∑ σ : Fin (2 * d) → Bool,
          (∏ j : Fin (2 * d), boolSign (σ j)) *
            Real.cos (∑ j : Fin (2 * d), boolSign (σ j) * θ j) := by
  have h := congrArg Complex.re (prod_two_I_sin_eq_sum_exp (2 * d) θ)
  have hlhs : (∏ j : Fin (2 * d), ((2 : ℂ) * Complex.I * (Real.sin (θ j) : ℂ))).re =
      (2 : ℝ) ^ (2 * d) * (-1 : ℝ) ^ d * ∏ j : Fin (2 * d), Real.sin (θ j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_prod]
    have hIpow : Complex.I ^ (2 * d) = (((-1 : ℝ) ^ d : ℝ) : ℂ) := by
      rw [pow_mul, Complex.I_sq]; push_cast; rfl
    have h2pow : (2 : ℂ) ^ (2 * d) = (((2 : ℝ) ^ (2 * d) : ℝ) : ℂ) := by push_cast; rfl
    rw [hIpow, h2pow]
    have heq : (((2 : ℝ) ^ (2 * d) : ℝ) : ℂ) * (((-1 : ℝ) ^ d : ℝ) : ℂ) *
        ((∏ j : Fin (2 * d), Real.sin (θ j) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (2 * d) * (-1 : ℝ) ^ d * ∏ j : Fin (2 * d), Real.sin (θ j) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.ofReal_re]
  have hrhs : (∑ σ : Fin (2 * d) → Bool,
      ((∏ j : Fin (2 * d), boolSign (σ j) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ j : Fin (2 * d), boolSign (σ j) * θ j : ℝ) : ℂ))).re =
      ∑ σ : Fin (2 * d) → Bool,
        (∏ j : Fin (2 * d), boolSign (σ j)) *
          Real.cos (∑ j : Fin (2 * d), boolSign (σ j) * θ j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs, hrhs] at h
  have h2ne : (2 : ℝ) ^ (2 * d) ≠ 0 := by positivity
  have h1sq : ((-1 : ℝ) ^ d) ^ 2 = 1 := by rw [sq, ← mul_pow]; norm_num
  calc ∏ j : Fin (2 * d), Real.sin (θ j)
      = ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d)) *
          ((2 : ℝ) ^ (2 * d) * (-1 : ℝ) ^ d * ∏ j : Fin (2 * d), Real.sin (θ j)) := by
        have hstep : ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d)) *
            ((2 : ℝ) ^ (2 * d) * (-1 : ℝ) ^ d) = 1 := by
          field_simp [h2ne]; exact h1sq
        linear_combination (∏ j : Fin (2 * d), Real.sin (θ j)) * hstep.symm
    _ = _ := by rw [h]

/-- Even-power filler DC coefficient `c_r = (2r choose r) / 4^r ∈ [1 / 4^r, 1]`. -/
noncomputable def fillerDC (r : ℕ) : ℝ :=
  ((Finset.univ.filter (fun σ : Fin (2 * r) → Bool =>
    (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = 0)).card : ℝ) / (4 : ℝ) ^ r

lemma fillerDC_ge (r : ℕ) : (1 : ℝ) / (4 : ℝ) ^ r ≤ fillerDC r := by
  unfold fillerDC
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hmem : (fun i : Fin (2 * r) => decide (i.1 < r)) ∈
      Finset.univ.filter (fun σ : Fin (2 * r) → Bool =>
        (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = 0) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsplit : (∑ i : Fin (2 * r), if decide (i.1 < r) then (1 : ℤ) else -1) =
        ∑ i ∈ Finset.range (2 * r), if i < r then (1 : ℤ) else -1 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if i < r then (1 : ℤ) else -1)]
      exact Finset.sum_congr rfl fun i _ => by simp
    rw [hsplit, show 2 * r = r + r by omega, Finset.sum_range_add]
    have h1 : (∑ x ∈ Finset.range r, if x < r then (1 : ℤ) else -1) = (r : ℤ) := by
      have hc : ∀ x ∈ Finset.range r, (if x < r then (1 : ℤ) else -1) = 1 := fun x hx =>
        by simp [Finset.mem_range.mp hx]
      rw [Finset.sum_congr rfl hc]; simp
    have h2 : (∑ x ∈ Finset.range r, if r + x < r then (1 : ℤ) else -1) = -(r : ℤ) := by
      have hc : ∀ x ∈ Finset.range r, (if r + x < r then (1 : ℤ) else -1) = -1 := fun x _ =>
        by simp [show ¬(r + x < r) by omega]
      rw [Finset.sum_congr rfl hc]; simp
    rw [h1, h2]; ring
  have hpos : 1 ≤ (Finset.univ.filter (fun σ : Fin (2 * r) → Bool =>
      (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = 0)).card :=
    Finset.one_le_card.mpr ⟨_, hmem⟩
  exact_mod_cast hpos

lemma fillerDC_pos (r : ℕ) : 0 < fillerDC r :=
  lt_of_lt_of_le (by positivity) (fillerDC_ge r)

lemma fillerDC_zero : fillerDC 0 = 1 := by
  unfold fillerDC; simp

/-- Decomposition of `sin(θ)^(2*r)` into positive DC constant `fillerDC r` plus even-multiple
oscillating harmonics `cos((2 * j) * θ)` (`|∑ ±1| ≥ 2`). -/
lemma sin_pow_two_mul_decomp (r : ℕ) (θ : ℝ) :
    Real.sin θ ^ (2 * r) =
      fillerDC r +
        ((-1 : ℝ) ^ r / (4 : ℝ) ^ r) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin (2 * r) → Bool =>
              (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) ≠ 0),
            (∏ i : Fin (2 * r), boolSign (σ i)) *
              Real.cos (((∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * θ) := by
  have h := prod_sin_even_eq r (fun _ : Fin (2 * r) => θ)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num]
  set bal : Finset (Fin (2 * r) → Bool) :=
    Finset.univ.filter (fun σ => (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = 0)
  set osc : Finset (Fin (2 * r) → Bool) :=
    Finset.univ.filter (fun σ => (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) ≠ 0)
  have hpart : ∀ f : (Fin (2 * r) → Bool) → ℝ,
      ∑ σ : Fin (2 * r) → Bool, f σ = (∑ σ ∈ bal, f σ) + ∑ σ ∈ osc, f σ := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
  rw [hpart, mul_add]
  have hsum_cast : ∀ σ : Fin (2 * r) → Bool,
      (∑ j : Fin (2 * r), boolSign (σ j) * θ) =
        ((∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * θ := fun σ => by
    rw [← Finset.sum_mul]; congr 1; push_cast
    exact Finset.sum_congr rfl fun i _ => by cases σ i <;> simp [boolSign]
  have hbal_term : ∀ σ ∈ bal,
      (∏ j : Fin (2 * r), boolSign (σ j)) *
        Real.cos (∑ j : Fin (2 * r), boolSign (σ j) * θ) = (-1 : ℝ) ^ r := fun σ hσ => by
    have hz : (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = 0 := (Finset.mem_filter.mp hσ).2
    rw [hsum_cast σ, hz, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    set nt := (Finset.univ.filter (fun i : Fin (2 * r) => σ i = true)).card
    set nf := (Finset.univ.filter (fun i : Fin (2 * r) => ¬ σ i = true)).card
    have htf : nt + nf = 2 * r := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * r)))
        (fun i => σ i = true) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hdiff : (nt : ℤ) - (nf : ℤ) = 0 := by
      have h1 : (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = (nt : ℤ) - (nf : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => σ i = true)]
        have ha : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => σ i = true),
            if σ i then (1 : ℤ) else -1) = (nt : ℤ) := by
          have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => σ i = true),
              (if σ i then (1 : ℤ) else -1) = 1 := fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hc]; simp [nt]
        have hb : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => ¬ σ i = true),
            if σ i then (1 : ℤ) else -1) = -(nf : ℤ) := by
          have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => ¬ σ i = true),
              (if σ i then (1 : ℤ) else -1) = -1 := fun i hi => by
            have hnt := (Finset.mem_filter.mp hi).2
            cases hsi : σ i <;> simp [hsi] at hnt ⊢
          rw [Finset.sum_congr rfl hc]; simp [nf]
        rw [ha, hb]; ring
      linarith
    have hnf : nf = r := by omega
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => σ i = true)]
    have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => σ i = true), boolSign (σ i) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2, boolSign]
    have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => ¬ σ i = true), boolSign (σ i) =
        (-1 : ℝ) ^ r := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => ¬ σ i = true),
          boolSign (σ i) = -1 := fun i hi => by
        have hnt := (Finset.mem_filter.mp hi).2
        cases hsi : σ i <;> simp [hsi, boolSign] at hnt ⊢
      rw [Finset.prod_congr rfl hc, Finset.prod_const, show (Finset.univ.filter
        (fun i : Fin (2 * r) => ¬ σ i = true)).card = r from hnf]
    rw [hp1, hp2, one_mul]
  congr 1
  · rw [Finset.sum_congr rfl hbal_term, Finset.sum_const, nsmul_eq_mul]
    have h1sq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    unfold fillerDC
    calc (-1 : ℝ) ^ r / (4 : ℝ) ^ r * ((bal.card : ℝ) * (-1 : ℝ) ^ r)
        = ((bal.card : ℝ) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r)) / (4 : ℝ) ^ r := by ring
      _ = (bal.card : ℝ) / (4 : ℝ) ^ r := by rw [h1sq, mul_one]
  · congr 1
    exact Finset.sum_congr rfl fun σ _ => by rw [hsum_cast σ]

/-- Every nonzero sum of `2*r` `±1` signs has integer absolute value `≥ 2`. -/
lemma abs_sum_pm_one_ge_two_of_ne_zero (r : ℕ) (σ : Fin (2 * r) → Bool)
    (hne : (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) ≠ 0) :
    (2 : ℝ) ≤ |((∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1 : ℤ) : ℝ)| := by
  have heven : Even (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) := by
    have h1 : (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) =
        2 * (Finset.univ.filter (fun i : Fin (2 * r) => σ i = true)).card - (2 * r : ℤ) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * r)))
        (fun i => σ i = true) (fun i => if σ i then (1 : ℤ) else -1)).symm
      rw [hsplit]
      have ha : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => σ i = true),
          if σ i then (1 : ℤ) else -1) =
          ((Finset.univ.filter (fun i : Fin (2 * r) => σ i = true)).card : ℤ) := by
        have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => σ i = true),
            (if σ i then (1 : ℤ) else -1) = 1 := fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hc]; simp
      have hb : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => ¬ σ i = true),
          if σ i then (1 : ℤ) else -1) =
          -((Finset.univ.filter (fun i : Fin (2 * r) => ¬ σ i = true)).card : ℤ) := by
        have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r) => ¬ σ i = true),
            (if σ i then (1 : ℤ) else -1) = -1 := fun i hi => by
          have hnt := (Finset.mem_filter.mp hi).2
          cases hsi : σ i <;> simp [hsi] at hnt ⊢
        rw [Finset.sum_congr rfl hc]; simp
      have hc := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * r)))
        (fun i => σ i = true) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hc
      rw [ha, hb]; omega
    rw [h1]
    exact ⟨(Finset.univ.filter (fun i : Fin (2 * r) => σ i = true)).card - (r : ℤ), by ring⟩
  rcases heven with ⟨k, hk⟩
  rw [hk] at hne ⊢
  have hk_ne : k ≠ 0 := by omega
  have habs : (2 : ℤ) ≤ |k + k| := by
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have habs_r : ((2 : ℤ) : ℝ) ≤ ((|k + k| : ℤ) : ℝ) := by exact_mod_cast habs
  simpa [Int.cast_abs] using habs_r

/-- **1D Trigonometric Integration by Parts for Arbitrary Real Frequency `Ω ≠ 0` (`cos`):** -/
lemma abs_intervalIntegral_mul_cos_le {L M_f M_f' Ω φ : ℝ} (hL : 0 < L)
    (hMf : 0 ≤ M_f) (hMf' : 0 ≤ M_f') (hΩ : Ω ≠ 0)
    {f f' : ℝ → ℝ} (hder : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt f (f' t) t)
    (hf'_c : ContinuousOn f' (Set.uIcc (-L / 2) (L / 2)))
    (hf_b : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |f t| ≤ M_f)
    (hf'_b : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |f' t| ≤ M_f') :
    |∫ t in (-L / 2)..(L / 2), f t * Real.cos (Ω * (t + L / 2) + φ)| ≤
      (2 * M_f + L * M_f') / |Ω| := by
  have hf_c : ContinuousOn f (Set.uIcc (-L / 2) (L / 2)) := fun t ht =>
    (hder t ht).continuousAt.continuousWithinAt
  have hprod_der : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun s => f s * Real.sin (Ω * (s + L / 2) + φ) / Ω)
        (f' t * Real.sin (Ω * (t + L / 2) + φ) / Ω +
          f t * Real.cos (Ω * (t + L / 2) + φ)) t := fun t ht => by
    have hs : HasDerivAt (fun s => Real.sin (Ω * (s + L / 2) + φ))
        (Ω * Real.cos (Ω * (t + L / 2) + φ)) t := by
      have ha : HasDerivAt (fun s => Ω * (s + L / 2) + φ) Ω t := by
        simpa using (((hasDerivAt_id t).add_const (L / 2)).const_mul Ω).add_const φ
      exact ha.sin.congr_deriv (by ring)
    have hmul := ((hder t ht).mul hs).div_const Ω
    convert hmul using 1; field_simp [hΩ]
  have hiA : IntervalIntegrable (fun t => f' t * Real.sin (Ω * (t + L / 2) + φ) / Ω)
      volume (-L / 2) (L / 2) :=
    ((hf'_c.mul (Real.continuous_sin.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).add continuous_const)
      |>.continuousOn)).div_const Ω).intervalIntegrable
  have hiB : IntervalIntegrable (fun t => f t * Real.cos (Ω * (t + L / 2) + φ))
      volume (-L / 2) (L / 2) :=
    (hf_c.mul (Real.continuous_cos.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).add continuous_const)
      |>.continuousOn)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_der (hiA.add hiB)
  rw [intervalIntegral.integral_add hiA hiB] at hftc
  have hI_eq : ∫ t in (-L / 2)..(L / 2), f t * Real.cos (Ω * (t + L / 2) + φ) =
      (f (L / 2) * Real.sin (Ω * (L / 2 + L / 2) + φ) / Ω -
        f (-L / 2) * Real.sin (Ω * (-L / 2 + L / 2) + φ) / Ω) -
      ∫ t in (-L / 2)..(L / 2), f' t * Real.sin (Ω * (t + L / 2) + φ) / Ω := by linarith
  rw [hI_eq]
  have hbd_hi : |f (L / 2) * Real.sin (Ω * (L / 2 + L / 2) + φ) / Ω| ≤ M_f / |Ω| := by
    rw [abs_div, abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (hf_b (L / 2) ⟨by linarith, le_rfl⟩) (Real.abs_sin_le_one _)
        (abs_nonneg _) hMf).trans_eq (mul_one _)) (abs_nonneg Ω)
  have hbd_lo : |f (-L / 2) * Real.sin (Ω * (-L / 2 + L / 2) + φ) / Ω| ≤ M_f / |Ω| := by
    rw [abs_div, abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (hf_b (-L / 2) ⟨le_rfl, by linarith⟩) (Real.abs_sin_le_one _)
        (abs_nonneg _) hMf).trans_eq (mul_one _)) (abs_nonneg Ω)
  have hint_le : |∫ t in (-L / 2)..(L / 2), f' t * Real.sin (Ω * (t + L / 2) + φ) / Ω| ≤
      (M_f' / |Ω|) * L := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (a := -L / 2) (b := L / 2)
      (μ := volume) (f := fun t => f' t * Real.sin (Ω * (t + L / 2) + φ) / Ω) (by linarith)
    have h2 : ∫ t in (-L / 2)..(L / 2), |f' t * Real.sin (Ω * (t + L / 2) + φ) / Ω| ≤
        ∫ _t in (-L / 2)..(L / 2), (M_f' / |Ω|) := by
      refine intervalIntegral.integral_mono_on (by linarith) hiA.abs
        intervalIntegrable_const fun t ht => ?_
      rw [abs_div, abs_mul]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul (hf'_b t ht) (Real.abs_sin_le_one _) (abs_nonneg _) hMf').trans_eq
          (mul_one _)) (abs_nonneg Ω)
    rw [intervalIntegral.integral_const, smul_eq_mul, show L / 2 - -L / 2 = L by ring] at h2
    linarith [h1.trans h2]
  have htri1 := abs_sub (f (L / 2) * Real.sin (Ω * (L / 2 + L / 2) + φ) / Ω -
      f (-L / 2) * Real.sin (Ω * (-L / 2 + L / 2) + φ) / Ω)
      (∫ t in (-L / 2)..(L / 2), f' t * Real.sin (Ω * (t + L / 2) + φ) / Ω)
  have htri2 := abs_sub (f (L / 2) * Real.sin (Ω * (L / 2 + L / 2) + φ) / Ω)
      (f (-L / 2) * Real.sin (Ω * (-L / 2 + L / 2) + φ) / Ω)
  calc _ ≤ M_f / |Ω| + M_f / |Ω| + (M_f' / |Ω|) * L := by linarith
    _ = (2 * M_f + L * M_f') / |Ω| := by ring

/-- **1D Trigonometric Integration by Parts for Arbitrary Real Frequency `Ω ≠ 0` (`sin`):** -/
lemma abs_intervalIntegral_mul_sin_le {L M_f M_f' Ω φ : ℝ} (hL : 0 < L)
    (hMf : 0 ≤ M_f) (hMf' : 0 ≤ M_f') (hΩ : Ω ≠ 0)
    {f f' : ℝ → ℝ} (hder : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt f (f' t) t)
    (hf'_c : ContinuousOn f' (Set.uIcc (-L / 2) (L / 2)))
    (hf_b : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |f t| ≤ M_f)
    (hf'_b : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |f' t| ≤ M_f') :
    |∫ t in (-L / 2)..(L / 2), f t * Real.sin (Ω * (t + L / 2) + φ)| ≤
      (2 * M_f + L * M_f') / |Ω| := by
  have hsin : ∀ t : ℝ, Real.sin (Ω * (t + L / 2) + φ) =
      Real.cos (Ω * (t + L / 2) + (φ - Real.pi / 2)) := fun t => by
    rw [show Ω * (t + L / 2) + (φ - Real.pi / 2) = (Ω * (t + L / 2) + φ) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  simp_rw [hsin]
  exact abs_intervalIntegral_mul_cos_le hL hMf hMf' hΩ hder hf'_c hf_b hf'_b

/-- **3D Box Integral Trigonometric IBP Decay in Any Coordinate `j : Fin 3` (`cos`):**
Uniformly via `boxPoint b3 j`, allowing any continuous factor `H` independent of `x j`
with `|H| ≤ M_H`. -/
lemma abs_boxIntegral_mul_cos_coord_le {L M_G M_dG M_H Ω φ : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hMH : 0 ≤ M_H) (hΩ : Ω ≠ 0)
    (j : Fin 3) {G H : R3 → ℝ} (hG : ContDiff ℝ 1 G) (hH : Continuous H)
    (hH_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 j t y) = H (boxPoint b3 j 0 y))
    (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG) :
    |∫ x in boxSetND b3 L, G x * H x * Real.cos (Ω * (x j + L / 2) + φ)| ≤
      L ^ 2 * M_H * (2 * M_G + L * M_dG) / |Ω| := by
  have htrig_c : Continuous (fun x : R3 => Real.cos (Ω * (x j + L / 2) + φ)) :=
    Real.continuous_cos.comp
      ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const)).add
        continuous_const)
  have hGH_c : Continuous (fun x : R3 => G x * H x * Real.cos (Ω * (x j + L / 2) + φ)) :=
    (hG.continuous.mul hH).mul htrig_c
  rw [dfh_integral_boxSetND_eq_iterated_real hL j hGH_c]
  have hslice_eq : ∀ y : Fin 2 → ℝ,
      (∫ t in (-L / 2)..(L / 2), G (boxPoint b3 j t y) * H (boxPoint b3 j t y) *
          Real.cos (Ω * ((boxPoint b3 j t y) j + L / 2) + φ)) =
      H (boxPoint b3 j 0 y) *
        ∫ t in (-L / 2)..(L / 2), G (boxPoint b3 j t y) * Real.cos (Ω * (t + L / 2) + φ) := by
    intro y
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hjt : (boxPoint b3 j t y) j = t := by rw [← sl_inner_b3, boxPoint_inner_same b3 j t y]
    rw [hjt, hH_indep y t]; ring
  simp_rw [hslice_eq]
  have hdG_c : Continuous (dirDerivR b3 j G) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hG.continuous_fderiv (by norm_num))
  have hslice_bd : ∀ y ∈ boxCube 2 L,
      |H (boxPoint b3 j 0 y) *
        ∫ t in (-L / 2)..(L / 2), G (boxPoint b3 j t y) * Real.cos (Ω * (t + L / 2) + φ)| ≤
      M_H * ((2 * M_G + L * M_dG) / |Ω|) := fun y hy => by
    rw [abs_mul]
    have hHb : |H (boxPoint b3 j 0 y)| ≤ M_H :=
      hH_b _ (dfh_boxPoint_mem_closedBox3 j ⟨by linarith, by linarith⟩ hy)
    have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => G (boxPoint b3 j s y)) (dirDerivR b3 j G (boxPoint b3 j t y)) t := by
      intro t _
      have hline : HasDerivAt (fun s : ℝ => boxPoint b3 j s y) (b3 j) t := by
        have heq : (fun s : ℝ => boxPoint b3 j s y) = fun s => boxPoint b3 j 0 y + s • b3 j :=
          funext fun s => boxPoint_eq_add_smul b3 j s y
        rw [heq]; simpa using ((hasDerivAt_id t).smul_const (b3 j)).const_add (boxPoint b3 j 0 y)
      exact (hG.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline
    have hibp := abs_intervalIntegral_mul_cos_le (φ := φ) hL hMG hMdG hΩ hderiv
      (hdG_c.comp (dfh_continuous_boxPoint_coord j y)).continuousOn
      (fun t ht => hG_b _ (dfh_boxPoint_mem_closedBox3 j ht hy))
      (fun t ht => hdG_b _ (dfh_boxPoint_mem_closedBox3 j ht hy))
    exact mul_le_mul hHb hibp (abs_nonneg _) hMH
  have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
    unfold boxCube; rw [volume_pi_pi]
    have hL2 : L / 2 - -L / 2 = L := by ring
    simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
  have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
  have hint_c : Continuous (fun y : Fin 2 → ℝ =>
      ∫ t in (-L / 2)..(L / 2), G (boxPoint b3 j t y) * Real.cos (Ω * (t + L / 2) + φ)) := by
    refine continuous_iff_continuousAt.mpr fun y₀ => ?_
    have hPhi_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        G (boxPoint b3 j p.2 p.1) * Real.cos (Ω * (p.2 + L / 2) + φ)) :=
      (hG.continuous.comp (dfh_continuous_boxPoint_pair j)).mul
        (Real.continuous_cos.comp
          ((continuous_const.mul (continuous_snd.add continuous_const)).add continuous_const))
    obtain ⟨B, hB⟩ := ((isCompact_closedBall y₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hPhi_c.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
      (Eventually.of_forall fun y =>
        (hPhi_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
        filter_upwards with u hu
        rw [Set.uIoc_of_le (by linarith : -L / 2 ≤ L / 2)] at hu
        exact hB (y, u) ⟨hy, ⟨hu.1.le, hu.2⟩⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun u _ =>
        (hPhi_c.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hH0_c : Continuous (fun y : Fin 2 → ℝ => H (boxPoint b3 j 0 y)) :=
    hH.comp ((dfh_continuous_boxPoint_pair j).comp (continuous_id.prodMk continuous_const))
  have hL_int : IntegrableOn (fun y : Fin 2 → ℝ =>
      |H (boxPoint b3 j 0 y) *
        ∫ t in (-L / 2)..(L / 2), G (boxPoint b3 j t y) * Real.cos (Ω * (t + L / 2) + φ)|)
      (boxCube 2 L) volume :=
    (((hH0_c.mul hint_c).abs.continuousOn).integrableOn_compact hK2).mono_set hsub2
  have hconst_i : IntegrableOn (fun _ : Fin 2 → ℝ => M_H * ((2 * M_G + L * M_dG) / |Ω|))
      (boxCube 2 L) volume :=
    integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  refine (abs_integral_le_integral_abs).trans ?_
  refine (setIntegral_mono_on hL_int hconst_i (measurableSet_boxCube 2 L) hslice_bd).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol2, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **3D Box Integral Trigonometric IBP Decay in Any Coordinate `j : Fin 3` (`sin`):** -/
lemma abs_boxIntegral_mul_sin_coord_le {L M_G M_dG M_H Ω φ : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hMH : 0 ≤ M_H) (hΩ : Ω ≠ 0)
    (j : Fin 3) {G H : R3 → ℝ} (hG : ContDiff ℝ 1 G) (hH : Continuous H)
    (hH_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 j t y) = H (boxPoint b3 j 0 y))
    (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG) :
    |∫ x in boxSetND b3 L, G x * H x * Real.sin (Ω * (x j + L / 2) + φ)| ≤
      L ^ 2 * M_H * (2 * M_G + L * M_dG) / |Ω| := by
  have hsin : ∀ x : R3, Real.sin (Ω * (x j + L / 2) + φ) =
      Real.cos (Ω * (x j + L / 2) + (φ - Real.pi / 2)) := fun x => by
    rw [show Ω * (x j + L / 2) + (φ - Real.pi / 2) = (Ω * (x j + L / 2) + φ) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  simp_rw [hsin]
  exact abs_boxIntegral_mul_cos_coord_le hL hMG hMdG hMH hΩ j hG hH hH_indep hH_b hG_b hdG_b

/-- **Disjoint-Face (`F_+ × F_-`) Multilinear DtN Linearization Bound (Optimized `ε`):** -/
lemma dfHelm_multilinear_bound_of_DtN
    {L M_a k δ B H₀ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hB_pos : 0 < B) (_hH0 : 0 ≤ H₀)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {f : Fin m → R3 → ℝ} {f₀ : R3 → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ 2 (f i)) (hf₀_cd : ContDiff ℝ 2 f₀)
    (hf_top : ∀ i, VanishesOffTopFace L (f i)) (hf₀_bot : VanishesOffBotFace L f₀)
    (hf_helm : ∀ i, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0)
    (hf₀_helm : ∀ x ∈ closedBox3 L, helmOpR k f₀ x = 0)
    (hf_b : ∀ i, ∀ x ∈ closedBox3 L, |f i x| ≤ B)
    (hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B)
    (hf₀_H1 : ‖embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))‖ ≤ H₀) :
    |∫ x in boxSetND b3 L, (a m x - b m x) * f₀ x * ∏ i : Fin m, f i x| ≤
      ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
        ((1 + (m : ℝ) * B / helmPolyRadius L M_a N k) ^ m * H₀ +
          L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) *
        δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR_pos : 0 < helmPolyRadius L M_a N k := helmPolyRadius_pos hMa hk.1.le N
  set D : ℝ := 1 + (m : ℝ) * B / helmPolyRadius L M_a N k
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]; linarith [div_nonneg (mul_nonneg hm_pos.le hB_pos.le) hR_pos.le]
  have hD_pos : 0 < D := by linarith
  set ε : ℝ := δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) / D
  have hδr_pos : 0 < δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := Real.rpow_pos_of_pos hδ_pos _
  have hδr_le1 : δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) ≤ 1 :=
    Real.rpow_le_one hδ_pos.le hδ_le1 (by positivity)
  have hε_pos : 0 < ε := div_pos hδr_pos hD_pos
  have hsmall : ε * (m : ℝ) * B ≤ helmPolyRadius L M_a N k := by
    dsimp only [ε, D]
    have h1 : (m : ℝ) * B / (1 + (m : ℝ) * B / helmPolyRadius L M_a N k) ≤
        helmPolyRadius L M_a N k := by
      rw [div_le_iff₀ hD_pos]
      have hmul : helmPolyRadius L M_a N k * (1 + (m : ℝ) * B / helmPolyRadius L M_a N k) =
          helmPolyRadius L M_a N k + (m : ℝ) * B := by field_simp [hR_pos.ne']
      linarith
    calc δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) / (1 + (m : ℝ) * B / helmPolyRadius L M_a N k) *
            (m : ℝ) * B
        = δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) *
            ((m : ℝ) * B / (1 + (m : ℝ) * B / helmPolyRadius L M_a N k)) := by ring
      _ ≤ 1 * helmPolyRadius L M_a N k := mul_le_mul hδr_le1 h1 (by positivity) zero_le_one
      _ = helmPolyRadius L M_a N k := one_mul _
  have hlin := helm_poly_higher_order_linearization_bound hL hk hMa hB_pos.le hε_pos
    (mul_nonneg hδ_pos.le
      ((norm_nonneg (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))).trans hf₀_H1))
    hm2 hmN ha_c hb_c ha_b hb_b hagree hf₀_cd hf₀_helm hf₀_b hf_cd hf_helm hf_b hsmall
    (fun S => by
      have hgS_top : VanishesOffTopFace L (fun x => ε * ∑ i ∈ S, f i x) := fun x hx => by
        dsimp only
        rw [Finset.sum_eq_zero fun i _ => hf_top i x hx, mul_zero]
      exact (hDtN _ f₀ _ hf₀_cd hgS_top hf₀_bot _).trans
        (mul_le_mul_of_nonneg_left hf₀_H1 hδ_pos.le))
  have hpow_eq : δ / ε ^ m = D ^ m * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
    dsimp only [ε]
    rw [div_pow, div_div_eq_mul_div, ← Real.rpow_natCast (δ ^ ((1 : ℝ) / ((m : ℝ) + 1))) m,
      ← Real.rpow_mul hδ_pos.le]
    have hexp : (1 : ℝ) / ((m : ℝ) + 1) * (m : ℝ) = 1 - 1 / ((m : ℝ) + 1) := by
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hexp, Real.rpow_sub hδ_pos, Real.rpow_one]
    have hne : δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) ≠ 0 := hδr_pos.ne'
    have hδne : δ ≠ 0 := hδ_pos.ne'
    field_simp [hne, hδne]
  have hε_le : ε ≤ δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := div_le_self hδr_pos.le hD_ge1
  have hterm1 : (2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m) * (δ * H₀) =
      ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (D ^ m * H₀) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
    have h1 : (2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m) * (δ * H₀) =
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) * H₀ * (δ / ε ^ m) := by ring
    rw [h1, hpow_eq]; ring
  have hterm2 : (2 : ℝ) ^ m / (m.factorial : ℝ) *
        (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε ≤
      (2 : ℝ) ^ m / (m.factorial : ℝ) *
        (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) *
        δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hε_le
      (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB_pos.le)
          (helmErrConst_nonneg hMa hk.1.le N)) (by positivity)))
  linarith

/-! ### Section 4: Propagating Waveguide Resonance (`F_+ × F_-`) & Unweighted Mode Recovery -/

/-! #### Section 4.0: Filler Weight, Propagating Multilinear Bound, & Shared Resonance Helpers -/

/-- Transverse fundamental filler weight `(dirSine1D L 0 (x 1) * dirSine1D L 0 (x 2)) ^ (2 * r)`.
Equals `1` identically when `r = 0` (`m = 2` quadratic and `m = 3` cubic Kerr are 100% unweighted).
-/
noncomputable def dfhFillerWeight (L : ℝ) (r : ℕ) (x : R3) : ℝ :=
  (dirSine1D L 0 (x 1) * dirSine1D L 0 (x 2)) ^ (2 * r)

/-- Canonical propagating recovery weight for nonlinearity order `m ≥ 2`:
`dfhPropWeight L 2 = 1` (quadratic) and `dfhPropWeight L 3 = 1` (cubic Kerr). -/
noncomputable def dfhPropWeight (L : ℝ) (m : ℕ) (x : R3) : ℝ :=
  dfhFillerWeight L ((m - 2) / 2) x

lemma dfhFillerWeight_zero (L : ℝ) (x : R3) : dfhFillerWeight L 0 x = 1 := by
  simp [dfhFillerWeight]

lemma dfhPropWeight_two (L : ℝ) (x : R3) : dfhPropWeight L 2 x = 1 := by
  simp [dfhPropWeight, dfhFillerWeight]

lemma dfhPropWeight_three (L : ℝ) (x : R3) : dfhPropWeight L 3 x = 1 := by
  simp [dfhPropWeight, dfhFillerWeight]

lemma dfhFillerWeight_contDiff (L : ℝ) (r : ℕ) : ContDiff ℝ 2 (dfhFillerWeight L r) := by
  unfold dfhFillerWeight
  have h1 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L 0 (x 1)) :=
    ((dirSine1D_contDiff L 0).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L 0 (x 2)) :=
    ((dirSine1D_contDiff L 0).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h1.mul h2).pow (2 * r)

lemma dfhFillerWeight_indep0 (L : ℝ) (r : ℕ) (y : Fin 2 → ℝ) (t : ℝ) :
    dfhFillerWeight L r (boxPoint b3 0 t y) = dfhFillerWeight L r (boxPoint b3 0 0 y) := by
  unfold dfhFillerWeight
  have h1 : ∀ s : ℝ, (boxPoint b3 0 s y) (1 : Fin 3) = y 0 := fun s => by
    have h01 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
    rw [← sl_inner_b3, ← h01, boxPoint_inner_succAbove]
  have h2 : ∀ s : ℝ, (boxPoint b3 0 s y) (2 : Fin 3) = y 1 := fun s => by
    have h02 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    rw [← sl_inner_b3, ← h02, boxPoint_inner_succAbove]
  rw [h1 t, h1 0, h2 t, h2 0]

lemma abs_dfhFillerWeight_le {L : ℝ} (hL : 0 < L) (r : ℕ) (x : R3) :
    |dfhFillerWeight L r x| ≤ (2 / L) ^ (2 * r) := by
  unfold dfhFillerWeight
  rw [abs_pow, abs_mul]
  have h12 : |dirSine1D L 0 (x 1)| * |dirSine1D L 0 (x 2)| ≤ 2 / L := by
    calc |dirSine1D L 0 (x 1)| * |dirSine1D L 0 (x 2)|
        ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul (abs_dirSine1D_le hL 0 _) (abs_dirSine1D_le hL 0 _)
            (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 / L := Real.mul_self_sqrt (by positivity)
  exact pow_le_pow_left₀ (by positivity) h12 (2 * r)

lemma dirDerivR_dfhFillerWeight_zero (L : ℝ) (r : ℕ) (x : R3) :
    dirDerivR b3 0 (dfhFillerWeight L r) x = 0 := by
  have hsep : dfhFillerWeight L r = fun y : R3 =>
      (1 : ℝ) * (dirSine1D L 0 (y 1) ^ (2 * r)) * (dirSine1D L 0 (y 2) ^ (2 * r)) :=
    funext fun y => by unfold dfhFillerWeight; rw [one_mul, mul_pow]
  rw [hsep]
  have hd0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := fun t => hasDerivAt_const t (1 : ℝ)
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s => dirSine1D L 0 s ^ (2 * r))
      ((2 * r : ℝ) * dirSine1D L 0 t ^ (2 * r - 1) *
        (Real.sqrt (2 / L) * (Real.pi * ((0 : ℕ) + 1) / L) *
          Real.cos (Real.pi * ((0 : ℕ) + 1) * (t + L / 2) / L))) t := fun t =>
    (((dirSine1D_hasDerivAt_pair L 0).1 t).pow (2 * r)).congr_deriv (by push_cast; ring)
  have h := dirDerivR_sep3 hd0 hd1 hd1 0 x
  simpa using h

lemma abs_dirDerivR_dfhFillerWeight_le {L : ℝ} (hL : 0 < L) (r : ℕ) (j : Fin 3) (x : R3) :
    |dirDerivR b3 j (dfhFillerWeight L r) x| ≤
      (2 * (r : ℝ)) * (Real.pi / L) * (2 / L) ^ (2 * r) := by
  rcases r with _ | r
  · have hconst : dfhFillerWeight L 0 = fun _ => (1 : ℝ) := funext fun y => dfhFillerWeight_zero L y
    rw [hconst]
    have hd : dirDerivR b3 j (fun _ : R3 => (1 : ℝ)) x = 0 := by
      unfold dirDerivR; simp
    rw [hd, abs_zero]; positivity
  · have hsep : dfhFillerWeight L (r + 1) = fun y : R3 =>
        (1 : ℝ) * (dirSine1D L 0 (y 1) ^ (2 * (r + 1))) * (dirSine1D L 0 (y 2) ^ (2 * (r + 1))) :=
      funext fun y => by unfold dfhFillerWeight; rw [one_mul, mul_pow]
    rw [hsep]
    set m : ℕ := 2 * (r + 1)
    have hd0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := fun t => hasDerivAt_const t (1 : ℝ)
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s => dirSine1D L 0 s ^ m)
        ((m : ℝ) * dirSine1D L 0 t ^ (m - 1) *
          (Real.sqrt (2 / L) * (Real.pi / L) *
            Real.cos (Real.pi * (t + L / 2) / L))) t := fun t => by
      have h0 := ((dirSine1D_hasDerivAt_pair L 0).1 t).pow m
      refine h0.congr_deriv ?_
      simp only [Nat.cast_zero, zero_add, mul_one]
    have hpow_le : ∀ t : ℝ, |dirSine1D L 0 t ^ m| ≤ Real.sqrt (2 / L) ^ m := fun t => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dirSine1D_le hL 0 t) m
    have hd1_le : ∀ t : ℝ,
        |(m : ℝ) * dirSine1D L 0 t ^ (m - 1) *
          (Real.sqrt (2 / L) * (Real.pi / L) * Real.cos (Real.pi * (t + L / 2) / L))| ≤
        (m : ℝ) * (Real.pi / L) * Real.sqrt (2 / L) ^ m := fun t => by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg m),
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity : 0 ≤ Real.pi / L)]
      have h1 : |dirSine1D L 0 t| ^ (m - 1) ≤ Real.sqrt (2 / L) ^ (m - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_dirSine1D_le hL 0 t) (m - 1)
      have h2 : Real.sqrt (2 / L) ^ (m - 1) * Real.sqrt (2 / L) = Real.sqrt (2 / L) ^ m := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      calc (m : ℝ) * |dirSine1D L 0 t| ^ (m - 1) *
              (Real.sqrt (2 / L) * (Real.pi / L) * |Real.cos (Real.pi * (t + L / 2) / L)|)
          ≤ (m : ℝ) * Real.sqrt (2 / L) ^ (m - 1) *
              (Real.sqrt (2 / L) * (Real.pi / L) * 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m))
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
              (by positivity) (by positivity)
        _ = (m : ℝ) * (Real.pi / L) * (Real.sqrt (2 / L) ^ (m - 1) * Real.sqrt (2 / L)) := by ring
        _ = (m : ℝ) * (Real.pi / L) * Real.sqrt (2 / L) ^ m := by rw [h2]
    have hsq : Real.sqrt (2 / L) ^ m * Real.sqrt (2 / L) ^ m = (2 / L) ^ m := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    have hm_cast : (m : ℝ) = 2 * ((r + 1 : ℕ) : ℝ) := by dsimp only [m]; push_cast; ring
    have hdir := dirDerivR_sep3 hd0 hd1 hd1 j x
    rw [hdir]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · simp only [zero_mul, abs_zero]; positivity
    · rw [one_mul, abs_mul]
      calc _ ≤ ((m : ℝ) * (Real.pi / L) * Real.sqrt (2 / L) ^ m) * Real.sqrt (2 / L) ^ m :=
            mul_le_mul (hd1_le (x 1)) (hpow_le (x 2)) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) * (Real.pi / L) * (Real.sqrt (2 / L) ^ m * Real.sqrt (2 / L) ^ m) := by ring
        _ = 2 * ((r + 1 : ℕ) : ℝ) * (Real.pi / L) * (2 / L) ^ (2 * (r + 1)) := by
            rw [hsq, hm_cast]
    · simp only [one_mul]; rw [abs_mul]
      calc _ ≤ Real.sqrt (2 / L) ^ m * ((m : ℝ) * (Real.pi / L) * Real.sqrt (2 / L) ^ m) :=
            mul_le_mul (hpow_le (x 1)) (hd1_le (x 2)) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) * (Real.pi / L) * (Real.sqrt (2 / L) ^ m * Real.sqrt (2 / L) ^ m) := by ring
        _ = 2 * ((r + 1 : ℕ) : ℝ) * (Real.pi / L) * (2 / L) ^ (2 * (r + 1)) := by
            rw [hsq, hm_cast]

lemma vanishesBoxBdryR_mul_dfhFillerWeight {L : ℝ} (r : ℕ) {φ : R3 → ℝ}
    (hφ : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (fun x => dfhFillerWeight L r x * φ x) := by
  intro j y hy
  constructor
  · dsimp only; rw [(hφ j y hy).1, mul_zero]
  · dsimp only; rw [(hφ j y hy).2, mul_zero]

lemma dirDerivR_mul_real {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y => f y * g y) x =
      dirDerivR b3 j f x * g x + f x * dirDerivR b3 j g x := by
  unfold dirDerivR
  have hfd : HasFDerivAt (fun y => f y * g y)
      ((f x) • fderiv ℝ g x + (g x) • fderiv ℝ f x) x :=
    (hf.differentiable (by norm_num) x).hasFDerivAt.fun_mul
      (hg.differentiable (by norm_num) x).hasFDerivAt
  rw [hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- `H¹(Q_L)` multiplier bound for `dfhFillerWeight L r` (used in the uniform hybrid theorem). -/
lemma norm_embH1_mul_dfhFillerWeight_le {L : ℝ} (hL : 0 < L) (r : ℕ)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ‖embH1 L hL (fun x => dfhFillerWeight L r x * φ x)
        (((dfhFillerWeight_contDiff L r).of_le (by norm_num)).mul hφ)‖ ≤
      (2 / L) ^ (2 * r) * (2 + 6 * (r : ℝ) * (Real.pi / L)) * ‖embH1 L hL φ hφ‖ := by
  set W : R3 → ℝ := dfhFillerWeight L r
  have hW1 : ContDiff ℝ 1 W := (dfhFillerWeight_contDiff L r).of_le (by norm_num)
  have hWφ : ContDiff ℝ 1 (fun x => W x * φ x) := hW1.mul hφ
  set M_W : ℝ := (2 / L) ^ (2 * r)
  set M_dW : ℝ := (2 * (r : ℝ)) * (Real.pi / L) * (2 / L) ^ (2 * r)
  set C : ℝ := (2 / L) ^ (2 * r) * (2 + 6 * (r : ℝ) * (Real.pi / L))
  have hC_eq : C = 2 * M_W + 3 * M_dW := by dsimp only [C, M_W, M_dW]; ring
  have hMW_nn : 0 ≤ M_W := by positivity
  have hMdW_nn : 0 ≤ M_dW := by positivity
  have hC_nn : 0 ≤ C := by positivity
  have hpt : ∀ x : R3, (W x * φ x) ^ 2 + ∑ j : Fin 3, dirDerivR b3 j (fun y => W y * φ y) x ^ 2 ≤
      C ^ 2 * (φ x ^ 2 + ∑ j : Fin 3, dirDerivR b3 j φ x ^ 2) := fun x => by
    have hWb : W x ^ 2 ≤ M_W ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dfhFillerWeight_le hL r x) 2
    have h0 : (W x * φ x) ^ 2 ≤ M_W ^ 2 * φ x ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hWb (sq_nonneg _)
    have hj_le : ∀ j : Fin 3, dirDerivR b3 j (fun y => W y * φ y) x ^ 2 ≤
        2 * M_dW ^ 2 * φ x ^ 2 + 2 * M_W ^ 2 * dirDerivR b3 j φ x ^ 2 := fun j => by
      rw [dirDerivR_mul_real hW1 hφ j x]
      have hdWb : dirDerivR b3 j W x ^ 2 ≤ M_dW ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_dirDerivR_dfhFillerWeight_le hL r j x) 2
      have htri : (dirDerivR b3 j W x * φ x + W x * dirDerivR b3 j φ x) ^ 2 ≤
          2 * (dirDerivR b3 j W x * φ x) ^ 2 + 2 * (W x * dirDerivR b3 j φ x) ^ 2 := by
        nlinarith [sq_nonneg (dirDerivR b3 j W x * φ x - W x * dirDerivR b3 j φ x)]
      have h1 : (dirDerivR b3 j W x * φ x) ^ 2 ≤ M_dW ^ 2 * φ x ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hdWb (sq_nonneg _)
      have h2 : (W x * dirDerivR b3 j φ x) ^ 2 ≤ M_W ^ 2 * dirDerivR b3 j φ x ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hWb (sq_nonneg _)
      linarith
    have hsum : ∑ j : Fin 3, dirDerivR b3 j (fun y => W y * φ y) x ^ 2 ≤
        6 * M_dW ^ 2 * φ x ^ 2 + 2 * M_W ^ 2 * ∑ j : Fin 3, dirDerivR b3 j φ x ^ 2 := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj_le j
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at h1
      push_cast at h1; linarith
    have hC1 : M_W ^ 2 + 6 * M_dW ^ 2 ≤ C ^ 2 := by
      rw [hC_eq]; nlinarith [sq_nonneg M_W, sq_nonneg M_dW, mul_nonneg hMW_nn hMdW_nn]
    have hC2 : 2 * M_W ^ 2 ≤ C ^ 2 := by
      rw [hC_eq]; nlinarith [sq_nonneg M_W, sq_nonneg M_dW, mul_nonneg hMW_nn hMdW_nn]
    have hS_nn : 0 ≤ ∑ j : Fin 3, dirDerivR b3 j φ x ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (φ x)]
  have hi_l0 := integrableOn_boxSetND_of_continuousR b3 L (f := fun x => (W x * φ x) ^ 2)
    (hWφ.continuous.pow 2)
  have hi_ld : ∀ j : Fin 3, IntegrableOn (fun x => dirDerivR b3 j (fun y => W y * φ y) x ^ 2)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuousR b3 L
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hWφ.continuous_fderiv one_ne_zero)).pow 2)
  have hi_r0 := integrableOn_boxSetND_of_continuousR b3 L (f := fun x => φ x ^ 2)
    (hφ.continuous.pow 2)
  have hi_rd : ∀ j : Fin 3, IntegrableOn (fun x => dirDerivR b3 j φ x ^ 2)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuousR b3 L
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hφ.continuous_fderiv one_ne_zero)).pow 2)
  have hsq : ‖embH1 L hL (fun x => W x * φ x) hWφ‖ ^ 2 ≤ C ^ 2 * ‖embH1 L hL φ hφ‖ ^ 2 := by
    rw [norm_embH1_sq_eq hL hWφ, norm_embH1_sq_eq hL hφ,
      ← sl_integral_finset_sum Finset.univ (fun j _ => hi_ld j),
      ← integral_add hi_l0 (sl_integrable_finset_sum Finset.univ (fun j _ => hi_ld j)),
      ← sl_integral_finset_sum Finset.univ (fun j _ => hi_rd j),
      ← integral_add hi_r0 (sl_integrable_finset_sum Finset.univ (fun j _ => hi_rd j)),
      ← integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (hi_l0.add (sl_integrable_finset_sum Finset.univ (fun j _ => hi_ld j)))
      ((hi_r0.add (sl_integrable_finset_sum Finset.univ (fun j _ => hi_rd j))).const_mul (C ^ 2))
      (measurableSet_boxSetND b3 L) fun x _ => hpt x
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg C),
    Real.sqrt_sq hC_nn, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

/-- Explicit polynomial-in-`(1 + k)` prefactor for propagating disjoint-face linearization. -/
noncomputable def dfhPropLinConst (L M_a : ℝ) (N m : ℕ) : ℝ :=
  ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
    ((1 + (m : ℝ) * (2 / L) * (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1))) ^ m *
      (2 * Real.sqrt L) +
      L ^ 3 * (2 / L) * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * (2 / L)) ^ (m + 1))

lemma dfhPropLinConst_nonneg {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N m : ℕ) :
    0 ≤ dfhPropLinConst L M_a N m := by
  unfold dfhPropLinConst
  have h1 := helmGreenPolyCoeff_nonneg L
  have h2 := helmErrPolyCoeff_nonneg (L := L) hMa N
  positivity

/-- **Propagating Disjoint-Face Multilinear DtN Bound (Polynomial in `1 + k`):**
For any `m` propagating top-face modes `topFaceHelmProp L k (a₁ i) (a₂ i)` and 1 propagating
bottom-face mode `botFaceHelmProp L k b₁ b₂`, the multilinear volume integral is bounded by
`dfhPropLinConst L M_a N m * (1 + k) ^ (2 * m + 1) * δ ^ (1 / (m + 1))`. -/
lemma dfHelm_multilinear_prop_bound
    {L M_a k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {n₁ n₂ : Fin m → ℕ} {m₁ m₂ : ℕ}
    (hprop_f : ∀ i : Fin m, wgTransFreq L (n₁ i) (n₂ i) ^ 2 ≤ k ^ 2)
    (hprop_0 : wgTransFreq L m₁ m₂ ^ 2 ≤ k ^ 2) :
    |∫ x in boxSetND b3 L, (a m x - b m x) * botFaceHelmProp L k m₁ m₂ x *
        ∏ i : Fin m, topFaceHelmProp L k (n₁ i) (n₂ i) x| ≤
      dfhPropLinConst L M_a N m * (1 + k) ^ (2 * m + 1) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
  have hk_nn : 0 ≤ k := hk.1.le
  have h1k : (1 : ℝ) ≤ 1 + k := by linarith
  have h1k2 : (1 : ℝ) ≤ (1 + k) ^ 2 := by nlinarith
  have hB_pos : (0 : ℝ) < 2 / L := by positivity
  have hH0_nn : (0 : ℝ) ≤ 2 * Real.sqrt L * (1 + k) := by positivity
  have hbase := dfHelm_multilinear_bound_of_DtN hL hk hMa hδ_pos hδ_le1 hB_pos hH0_nn
    hm2 hmN ha_c hb_c ha_b hb_b hagree hDtN
    (f := fun i => topFaceHelmProp L k (n₁ i) (n₂ i))
    (f₀ := botFaceHelmProp L k m₁ m₂)
    (fun i => contDiff_topFaceHelmProp L k (n₁ i) (n₂ i))
    (contDiff_botFaceHelmProp L k m₁ m₂)
    (fun i => topFaceHelmProp_vanishesOffTopFace hL (n₁ i) (n₂ i))
    (botFaceHelmProp_vanishesOffBotFace hL m₁ m₂)
    (fun i x _ => helmOpR_topFaceHelmProp_eq_zero (hprop_f i) x)
    (fun x _ => helmOpR_botFaceHelmProp_eq_zero hprop_0 x)
    (fun i x _ => abs_topFaceHelmProp_le hL (n₁ i) (n₂ i) x)
    (fun x _ => abs_botFaceHelmProp_le hL m₁ m₂ x)
    (norm_embH1_botFaceHelmProp_le hL hk_nn hprop_0)
  refine hbase.trans ?_
  have hinv := helmPolyRadius_inv_le_poly hL hMa hk_nn N
  have herr := helmErrConst_le_poly hL hMa hk_nn N
  set P_R : ℝ := 4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1)
  have hPR_nn : 0 ≤ P_R := by have := helmGreenPolyCoeff_nonneg L; positivity
  have hD_le : 1 + (m : ℝ) * (2 / L) / helmPolyRadius L M_a N k ≤
      (1 + (m : ℝ) * (2 / L) * P_R) * (1 + k) ^ 2 := by
    rw [div_eq_mul_inv]
    have hmul := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ (m : ℝ) * (2 / L) by positivity)
    nlinarith
  have hD_pow : (1 + (m : ℝ) * (2 / L) / helmPolyRadius L M_a N k) ^ m *
      (2 * Real.sqrt L * (1 + k)) ≤
      (1 + (m : ℝ) * (2 / L) * P_R) ^ m * (2 * Real.sqrt L) * (1 + k) ^ (2 * m + 1) := by
    have hp := pow_le_pow_left₀
      (by have := helmPolyRadius_pos (L := L) hMa hk_nn N; positivity) hD_le m
    rw [mul_pow, ← pow_mul] at hp
    calc _ ≤ ((1 + (m : ℝ) * (2 / L) * P_R) ^ m * (1 + k) ^ (2 * m)) *
              (2 * Real.sqrt L * (1 + k)) :=
            mul_le_mul_of_nonneg_right hp hH0_nn
      _ = (1 + (m : ℝ) * (2 / L) * P_R) ^ m * (2 * Real.sqrt L) * (1 + k) ^ (2 * m + 1) := by
            rw [pow_succ]; ring
  have hpow_mono : (1 + k) ^ 2 ≤ (1 + k) ^ (2 * m + 1) :=
    pow_le_pow_right₀ h1k (by omega)
  have hE_le : L ^ 3 * (2 / L) * helmErrConst L M_a N k * (2 * (m : ℝ) * (2 / L)) ^ (m + 1) ≤
      L ^ 3 * (2 / L) * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * (2 / L)) ^ (m + 1) *
        (1 + k) ^ (2 * m + 1) := by
    have hcoeff_nn : 0 ≤ L ^ 3 * (2 / L) * (2 * (m : ℝ) * (2 / L)) ^ (m + 1) := by positivity
    have h1 : helmErrConst L M_a N k ≤ helmErrPolyCoeff L M_a N * (1 + k) ^ (2 * m + 1) :=
      herr.trans (mul_le_mul_of_nonneg_left hpow_mono (helmErrPolyCoeff_nonneg hMa N))
    have h2 := mul_le_mul_of_nonneg_left h1 hcoeff_nn
    linarith
  have hsum_le := add_le_add hD_pow hE_le
  have hpref_nn : 0 ≤ ((2 : ℝ) ^ m / (m.factorial : ℝ)) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
    have := Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / ((m : ℝ) + 1)); positivity
  unfold dfhPropLinConst
  have hfinal := mul_le_mul_of_nonneg_left hsum_le hpref_nn
  linarith

/-- Scaled dimensionless propagating frequency identity for 1-based mode numbers `A, B ≥ 1`. -/
lemma wgPropFreq_eq_scaled {L k : ℝ} (hL : 0 < L) {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    wgPropFreq L k (A - 1) (B - 1) =
      (Real.pi / L) * Real.sqrt ((k * L / Real.pi) ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2) := by
  unfold wgPropFreq
  rw [wgTransFreq_sq]
  have hAc : ((A - 1 : ℕ) : ℝ) + 1 = (A : ℝ) := by
    have : A - 1 + 1 = A := by omega
    exact_mod_cast this
  have hBc : ((B - 1 : ℕ) : ℝ) + 1 = (B : ℝ) := by
    have : B - 1 + 1 = B := by omega
    exact_mod_cast this
  rw [hAc, hBc]
  have hrad : k ^ 2 - ((Real.pi * (A : ℝ) / L) ^ 2 + (Real.pi * (B : ℝ) / L) ^ 2) =
      (Real.pi / L) ^ 2 * ((k * L / Real.pi) ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2) := by
    field_simp [hL.ne', Real.pi_ne_zero]; ring
  rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma wgTransFreq_sq_le_of_scaled {L k : ℝ} (hL : 0 < L) {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : (A : ℝ) ^ 2 + (B : ℝ) ^ 2 ≤ (k * L / Real.pi) ^ 2) :
    wgTransFreq L (A - 1) (B - 1) ^ 2 ≤ k ^ 2 := by
  rw [wgTransFreq_sq]
  have hAc : ((A - 1 : ℕ) : ℝ) + 1 = (A : ℝ) := by exact_mod_cast (by omega : A - 1 + 1 = A)
  have hBc : ((B - 1 : ℕ) : ℝ) + 1 = (B : ℝ) := by exact_mod_cast (by omega : B - 1 + 1 = B)
  rw [hAc, hBc]
  have h1 : (Real.pi * (A : ℝ) / L) ^ 2 + (Real.pi * (B : ℝ) / L) ^ 2 =
      (Real.pi / L) ^ 2 * ((A : ℝ) ^ 2 + (B : ℝ) ^ 2) := by ring
  have h2 : (Real.pi / L) ^ 2 * (k * L / Real.pi) ^ 2 = k ^ 2 := by
    field_simp [hL.ne', Real.pi_ne_zero]
  rw [h1, ← h2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Crossing finder for decreasing discrete functions: if `y ≤ f a` and `f b < y` (`a < b`),
there exists `i ∈ [a, b)` with `y ≤ f i` and `f (i + 1) < y`. -/
lemma exists_crossing_ge_lt (f : ℕ → ℝ) {a b : ℕ} (hab : a < b) {y : ℝ}
    (hhi : y ≤ f a) (hlo : f b < y) :
    ∃ i, a ≤ i ∧ i < b ∧ y ≤ f i ∧ f (i + 1) < y := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  subst hd; clear hab
  induction d generalizing a with
  | zero => exact ⟨a, le_rfl, by omega, hhi, hlo⟩
  | succ d ih =>
    by_cases h1 : f (a + 1) < y
    · exact ⟨a, le_rfl, by omega, hhi, h1⟩
    · push Not at h1
      have hlo' : f ((a + 1) + d + 1) < y := by
        rwa [show a + 1 + d + 1 = a + (d + 1) + 1 by omega]
      obtain ⟨i, hi1, hi2, hi3, hi4⟩ := ih h1 hlo'
      exact ⟨i, by omega, by omega, hi3, hi4⟩

/-- Elementary lower bound `1 / 2 ≤ sin (π * Δ)` for `Δ ∈ [1 / 4, 3 / 4]`. -/
lemma half_le_sin_pi_mul {Δ : ℝ} (h1 : (1 : ℝ) / 4 ≤ Δ) (h2 : Δ ≤ 3 / 4) :
    (1 : ℝ) / 2 ≤ Real.sin (Real.pi * Δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hm : Δ ≤ 1 / 2
  · rw [← Real.sin_pi_div_six]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  · push Not at hm
    rw [← Real.sin_pi_sub (Real.pi * Δ), ← Real.sin_pi_div_six]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)

/-- 2×2 phase elimination isolating `S` from `S * cos a + C * sin a` and `S * cos b + C * sin b`. -/
lemma abs_le_of_phase_sin_pair {a b S C E : ℝ} (_hE : 0 ≤ E)
    (hdet : (1 : ℝ) / 2 ≤ |Real.sin (b - a)|)
    (h0 : |S * Real.cos a + C * Real.sin a| ≤ E)
    (h1 : |S * Real.cos b + C * Real.sin b| ≤ E) :
    |S| ≤ 4 * E := by
  have hid : S * Real.sin (b - a) =
      Real.sin b * (S * Real.cos a + C * Real.sin a) -
        Real.sin a * (S * Real.cos b + C * Real.sin b) := by
    rw [Real.sin_sub]; ring
  have hprod : |S| * |Real.sin (b - a)| ≤ 2 * E := by
    rw [← abs_mul, hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have ha : |Real.sin b| * |S * Real.cos a + C * Real.sin a| ≤ 1 * E :=
      mul_le_mul (Real.abs_sin_le_one b) h0 (abs_nonneg _) zero_le_one
    have hb : |Real.sin a| * |S * Real.cos b + C * Real.sin b| ≤ 1 * E :=
      mul_le_mul (Real.abs_sin_le_one a) h1 (abs_nonneg _) zero_le_one
    linarith
  have hlo : (1 / 2 : ℝ) * |S| ≤ |S| * |Real.sin (b - a)| := by
    have := mul_le_mul_of_nonneg_left hdet (abs_nonneg S); linarith
  linarith

/-- 2×2 phase elimination isolating `C` from `C * cos a - S * sin a` and `C * cos b - S * sin b`. -/
lemma abs_le_of_phase_cos_pair {a b S C E : ℝ} (hE : 0 ≤ E)
    (hdet : (1 : ℝ) / 2 ≤ |Real.sin (b - a)|)
    (h0 : |C * Real.cos a - S * Real.sin a| ≤ E)
    (h1 : |C * Real.cos b - S * Real.sin b| ≤ E) :
    |C| ≤ 4 * E := by
  refine abs_le_of_phase_sin_pair (a := a) (b := b) (S := C) (C := -S) hE hdet ?_ ?_
  · simpa [sub_eq_add_neg, neg_mul] using h0
  · simpa [sub_eq_add_neg, neg_mul] using h1

lemma sqrt_sub_sqrt_eq_div {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpos : 0 < Real.sqrt u + Real.sqrt v) :
    Real.sqrt u - Real.sqrt v = (u - v) / (Real.sqrt u + Real.sqrt v) := by
  rw [eq_div_iff hpos.ne']
  calc (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v)
      = Real.sqrt u ^ 2 - Real.sqrt v ^ 2 := by ring
    _ = u - v := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Elementary 3-sine product-to-sum identity (used for even-`m` propagating resonance). -/
lemma sin_mul_three_eq (a b c : ℝ) :
    Real.sin a * Real.sin b * Real.sin c =
      (1 / 4 : ℝ) * (Real.sin (a + b - c) + Real.sin (a - b + c) -
        Real.sin (a + b + c) - Real.sin (a - b - c)) := by
  rw [Real.sin_sub (a + b) c, Real.sin_add (a - b) c, Real.sin_add (a + b) c,
    Real.sin_sub (a - b) c, Real.sin_add a b, Real.sin_sub a b,
    Real.cos_add a b, Real.cos_sub a b]
  ring

/-- Elementary 4-sine product-to-sum identity (used for odd-`m` propagating resonance). -/
lemma sin_mul_four_eq (a b c d : ℝ) :
    Real.sin a * Real.sin b * Real.sin c * Real.sin d =
      (1 / 8 : ℝ) * (Real.cos (a + b + c + d) - Real.cos (a + b + c - d) -
        Real.cos (a + b - c + d) + Real.cos (a + b - c - d) -
        Real.cos (a - b + c + d) + Real.cos (a - b + c - d) +
        Real.cos (a - b - c + d) - Real.cos (a - b - c - d)) := by
  rw [Real.cos_add (a + b + c) d, Real.cos_sub (a + b + c) d,
    Real.cos_add (a + b - c) d, Real.cos_sub (a + b - c) d,
    Real.cos_add (a - b + c) d, Real.cos_sub (a - b + c) d,
    Real.cos_add (a - b - c) d, Real.cos_sub (a - b - c) d,
    Real.cos_add (a + b) c, Real.cos_sub (a + b) c,
    Real.cos_add (a - b) c, Real.cos_sub (a - b) c,
    Real.sin_add (a + b) c, Real.sin_sub (a + b) c,
    Real.sin_add (a - b) c, Real.sin_sub (a - b) c,
    Real.cos_add a b, Real.cos_sub a b, Real.sin_add a b, Real.sin_sub a b]
  ring

/-- Uniform single-line elimination of ALL `j ≥ 1` filler harmonics `sin(ω₀ s)^(2r) - fillerDC r`
when multiplied by any axial `sin(Ω s + φ)` with `|Ω| ≤ 1.92 (π R_k / L)` and
`ω₀ ≥ 0.99 (π R_k / L)`! -/
lemma abs_boxIntegral_mul_filler_osc_sin_le
    {L M_G M_dG M_H R_k ω₀ Ω φ : ℝ} (hL : 0 < L) (hRk : 0 < R_k)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hMH : 0 ≤ M_H)
    (hω₀ : (99 / 100 : ℝ) * (Real.pi * R_k / L) ≤ ω₀)
    (hΩ : |Ω| ≤ (192 / 100 : ℝ) * (Real.pi * R_k / L))
    (r : ℕ) {G H : R3 → ℝ} (hG : ContDiff ℝ 1 G) (hH : Continuous H)
    (hH_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 0 t y) = H (boxPoint b3 0 0 y))
    (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 G x| ≤ M_dG) :
    |∫ x in boxSetND b3 L, G x * H x *
        (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ)| ≤
      L ^ 2 * M_H * (2 * M_G + L * M_dG) / ((6 / 100 : ℝ) * (Real.pi * R_k / L)) := by
  set osc : Finset (Fin (2 * r) → Bool) :=
    Finset.univ.filter (fun σ => (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) ≠ 0)
  have hdecomp : ∀ x : R3,
      G x * H x * (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ) =
      ((-1 : ℝ) ^ r / (4 : ℝ) ^ r) *
        ∑ σ ∈ osc, (∏ i : Fin (2 * r), boolSign (σ i)) * (1 / 2 : ℝ) *
          (G x * H x * Real.sin ((Ω + ((∑ i : Fin (2 * r),
              if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ) +
           G x * H x * Real.sin ((Ω - ((∑ i : Fin (2 * r),
              if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ)) := fun x => by
    have hs := sin_pow_two_mul_decomp r (ω₀ * (x 0 + L / 2))
    have hsub : Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r =
        ((-1 : ℝ) ^ r / (4 : ℝ) ^ r) *
          ∑ σ ∈ osc, (∏ i : Fin (2 * r), boolSign (σ i)) *
            Real.cos (((∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) *
              (ω₀ * (x 0 + L / 2))) := by linarith
    rw [hsub]
    have hmul : G x * H x * (((-1 : ℝ) ^ r / (4 : ℝ) ^ r) *
        ∑ σ ∈ osc, (∏ i : Fin (2 * r), boolSign (σ i)) *
          Real.cos (((∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) *
            (ω₀ * (x 0 + L / 2)))) * Real.sin (Ω * (x 0 + L / 2) + φ) =
        ((-1 : ℝ) ^ r / (4 : ℝ) ^ r) *
          ∑ σ ∈ osc, (∏ i : Fin (2 * r), boolSign (σ i)) * (G x * H x) *
            (Real.cos (((∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) *
              (ω₀ * (x 0 + L / 2))) * Real.sin (Ω * (x 0 + L / 2) + φ)) := by
      have hpull : ∀ a b S d : ℝ, a * (b * S) * d = b * (a * S * d) := fun _ _ _ _ => by ring
      rw [hpull, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    set c : ℝ := ((∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1 : ℤ) : ℝ)
    have htrig : Real.cos (c * (ω₀ * (x 0 + L / 2))) * Real.sin (Ω * (x 0 + L / 2) + φ) =
        (1 / 2 : ℝ) * (Real.sin ((Ω + c * ω₀) * (x 0 + L / 2) + φ) +
          Real.sin ((Ω - c * ω₀) * (x 0 + L / 2) + φ)) := by
      have ha : (Ω + c * ω₀) * (x 0 + L / 2) + φ =
          (Ω * (x 0 + L / 2) + φ) + c * (ω₀ * (x 0 + L / 2)) := by ring
      have hb : (Ω - c * ω₀) * (x 0 + L / 2) + φ =
          (Ω * (x 0 + L / 2) + φ) - c * (ω₀ * (x 0 + L / 2)) := by ring
      rw [ha, hb, Real.sin_add (Ω * (x 0 + L / 2) + φ),
        Real.sin_sub (Ω * (x 0 + L / 2) + φ)]; ring
    rw [htrig]; ring
  have hrew : (∫ x in boxSetND b3 L, G x * H x *
      (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
      Real.sin (Ω * (x 0 + L / 2) + φ)) =
      ((-1 : ℝ) ^ r / (4 : ℝ) ^ r) *
        ∑ σ ∈ osc, (∏ i : Fin (2 * r), boolSign (σ i)) * (1 / 2 : ℝ) *
          ((∫ x in boxSetND b3 L, G x * H x * Real.sin ((Ω + ((∑ i : Fin (2 * r),
              if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ)) +
           (∫ x in boxSetND b3 L, G x * H x * Real.sin ((Ω - ((∑ i : Fin (2 * r),
              if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ))) := by
    have hcont_sin : ∀ ω : ℝ, Continuous (fun x : R3 =>
        G x * H x * Real.sin (ω * (x 0 + L / 2) + φ)) := fun ω =>
      (hG.continuous.mul hH).mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
          continuous_const)).add continuous_const))
    have h1 : (fun x : R3 => G x * H x *
        (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ)) = _ := funext hdecomp
    rw [h1, integral_const_mul]
    congr 1
    rw [sl_integral_finset_sum osc
      (f := fun σ x => (∏ i : Fin (2 * r), boolSign (σ i)) * (1 / 2 : ℝ) *
        (G x * H x * Real.sin ((Ω + ((∑ i : Fin (2 * r),
            if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ) +
         G x * H x * Real.sin ((Ω - ((∑ i : Fin (2 * r),
            if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ)))
      fun σ _ =>
        ((integrableOn_boxSetND_of_continuousR b3 L (hcont_sin _)).add
          (integrableOn_boxSetND_of_continuousR b3 L (hcont_sin _))).const_mul _]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, integral_add
      (integrableOn_boxSetND_of_continuousR b3 L (hcont_sin _))
      (integrableOn_boxSetND_of_continuousR b3 L (hcont_sin _))]
  rw [hrew, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ r)]
  set B_err : ℝ := L ^ 2 * M_H * (2 * M_G + L * M_dG) / ((6 / 100 : ℝ) * (Real.pi * R_k / L))
  have hB_nn : 0 ≤ B_err := by positivity
  have hterm_le : ∀ σ ∈ osc,
      |(∏ i : Fin (2 * r), boolSign (σ i)) * (1 / 2 : ℝ) *
        ((∫ x in boxSetND b3 L, G x * H x * Real.sin ((Ω + ((∑ i : Fin (2 * r),
            if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ)) +
         (∫ x in boxSetND b3 L, G x * H x * Real.sin ((Ω - ((∑ i : Fin (2 * r),
            if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ)))| ≤ B_err := by
    intro σ hσ
    have hne := (Finset.mem_filter.mp hσ).2
    have hc_ge := abs_sum_pm_one_ge_two_of_ne_zero r σ hne
    set c : ℝ := ((∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1 : ℤ) : ℝ)
    have hω₀_pos : 0 < ω₀ := lt_of_lt_of_le (by positivity) hω₀
    have hcω_ge : (198 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |c * ω₀| := by
      rw [abs_mul, abs_of_pos hω₀_pos]
      calc (198 / 100 : ℝ) * (Real.pi * R_k / L)
          = 2 * ((99 / 100 : ℝ) * (Real.pi * R_k / L)) := by ring
        _ ≤ |c| * ω₀ := mul_le_mul hc_ge hω₀ (by positivity) (by positivity)
    have hgap_p : (6 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω + c * ω₀| := by
      have htri : |c * ω₀| - |Ω| ≤ |Ω + c * ω₀| := by
        have := abs_add_le (Ω + c * ω₀) (-Ω)
        simp only [add_neg_cancel_comm, abs_neg] at this; linarith
      linarith
    have hgap_m : (6 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω - c * ω₀| := by
      have htri : |c * ω₀| - |Ω| ≤ |Ω - c * ω₀| := by
        have := abs_sub_le (c * ω₀) Ω 0
        simp only [sub_zero] at this
        have h1 : |c * ω₀ - Ω| = |Ω - c * ω₀| := abs_sub_comm _ _
        linarith
      linarith
    have hp_ne : Ω + c * ω₀ ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hgap_p
      have : (0 : ℝ) < (6 / 100 : ℝ) * (Real.pi * R_k / L) := by positivity
      linarith
    have hm_ne : Ω - c * ω₀ ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hgap_m
      have : (0 : ℝ) < (6 / 100 : ℝ) * (Real.pi * R_k / L) := by positivity
      linarith
    have hibp_p := (abs_boxIntegral_mul_sin_coord_le hL hMG hMdG hMH hp_ne 0 hG hH hH_indep
      hH_b hG_b hdG_b (φ := φ)).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hgap_p)
    have hibp_m := (abs_boxIntegral_mul_sin_coord_le hL hMG hMdG hMH hm_ne 0 hG hH hH_indep
      hH_b hG_b hdG_b (φ := φ)).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hgap_m)
    have hprod_abs : |∏ i : Fin (2 * r), boolSign (σ i)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ => abs_boolSign (σ i)
    rw [abs_mul, abs_mul, hprod_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    change (1 / 2 : ℝ) * |(∫ x in boxSetND b3 L, G x * H x * Real.sin ((Ω + c * ω₀) *
        (x 0 + L / 2) + φ)) +
      (∫ x in boxSetND b3 L, G x * H x * Real.sin ((Ω - c * ω₀) * (x 0 + L / 2) + φ))| ≤ B_err
    have hadd := (abs_add_le _ _).trans (add_le_add hibp_p hibp_m)
    dsimp only [B_err]; linarith
  have hsum_le : |∑ σ ∈ osc, (∏ i : Fin (2 * r), boolSign (σ i)) * (1 / 2 : ℝ) *
      ((∫ x in boxSetND b3 L, G x * H x * Real.sin ((Ω + ((∑ i : Fin (2 * r),
          if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ)) +
       (∫ x in boxSetND b3 L, G x * H x * Real.sin ((Ω - ((∑ i : Fin (2 * r),
          if σ i then (1 : ℤ) else -1 : ℤ) : ℝ) * ω₀) * (x 0 + L / 2) + φ)))| ≤
      (osc.card : ℝ) * B_err := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (osc.card : ℝ) ≤ (4 : ℝ) ^ r := by
    have h1 : osc.card ≤ Fintype.card (Fin (2 * r) → Bool) := Finset.card_le_univ osc
    have h2 : Fintype.card (Fin (2 * r) → Bool) = 4 ^ r := by
      simp [pow_mul]
    rw [h2] at h1
    exact_mod_cast h1
  calc (1 / (4 : ℝ) ^ r) * _
      ≤ (1 / (4 : ℝ) ^ r) * ((osc.card : ℝ) * B_err) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (1 / (4 : ℝ) ^ r) * ((4 : ℝ) ^ r * B_err) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hB_nn) (by positivity)
    _ = B_err := by field_simp

/-- Cosine version of `abs_boxIntegral_mul_filler_osc_sin_le` (for odd-`m` resonance). -/
lemma abs_boxIntegral_mul_filler_osc_cos_le
    {L M_G M_dG M_H R_k ω₀ Ω φ : ℝ} (hL : 0 < L) (hRk : 0 < R_k)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hMH : 0 ≤ M_H)
    (hω₀ : (99 / 100 : ℝ) * (Real.pi * R_k / L) ≤ ω₀)
    (hΩ : |Ω| ≤ (192 / 100 : ℝ) * (Real.pi * R_k / L))
    (r : ℕ) {G H : R3 → ℝ} (hG : ContDiff ℝ 1 G) (hH : Continuous H)
    (hH_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 0 t y) = H (boxPoint b3 0 0 y))
    (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 G x| ≤ M_dG) :
    |∫ x in boxSetND b3 L, G x * H x *
        (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.cos (Ω * (x 0 + L / 2) + φ)| ≤
      L ^ 2 * M_H * (2 * M_G + L * M_dG) / ((6 / 100 : ℝ) * (Real.pi * R_k / L)) := by
  have hcos : ∀ x : R3, Real.cos (Ω * (x 0 + L / 2) + φ) =
      Real.sin (Ω * (x 0 + L / 2) + (φ + Real.pi / 2)) := fun x => by
    rw [show Ω * (x 0 + L / 2) + (φ + Real.pi / 2) = (Ω * (x 0 + L / 2) + φ) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  simp_rw [hcos]
  exact abs_boxIntegral_mul_filler_osc_sin_le hL hRk hMG hMdG hMH hω₀ hΩ r hG hH hH_indep
    hH_b hG_b hdG_b

/-- Frequency-perturbation bound for `sin(Ω (x 0 + L/2) + φ)` on `Q_L`. -/
lemma abs_boxIntegral_trig_freq_shift_sin_le
    {L M_G M_H Ω Ω₀ φ : ℝ} (hL : 0 < L) (hMG : 0 ≤ M_G) (hMH : 0 ≤ M_H)
    {G H : R3 → ℝ} (hG : Continuous G) (hH : Continuous H)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G) (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H) :
    |(∫ x in boxSetND b3 L, G x * H x * Real.sin (Ω * (x 0 + L / 2) + φ)) -
     (∫ x in boxSetND b3 L, G x * H x * Real.sin (Ω₀ * (x 0 + L / 2) + φ))| ≤
      L ^ 4 * M_G * M_H * |Ω - Ω₀| := by
  have hc : ∀ ω : ℝ, Continuous (fun x : R3 => G x * H x * Real.sin (ω * (x 0 + L / 2) + φ)) :=
    fun ω => (hG.mul hH).mul (Real.continuous_sin.comp
      ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
        continuous_const)).add continuous_const))
  rw [← integral_sub (integrableOn_boxSetND_of_continuousR b3 L (hc Ω))
    (integrableOn_boxSetND_of_continuousR b3 L (hc Ω₀))]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi_l := ((integrableOn_boxSetND_of_continuousR b3 L (hc Ω)).sub
    (integrableOn_boxSetND_of_continuousR b3 L (hc Ω₀))).abs
  have hi_r := integrableOn_boxSetND_of_continuousR b3 L
    (f := fun _ => L * M_G * M_H * |Ω - Ω₀|) continuous_const
  refine (MeasureTheory.setIntegral_mono_on hi_l hi_r (measurableSet_boxSetND b3 L)
    fun x hx => ?_).trans_eq ?_
  · have hxcl := dfh_boxSetND_subset_closedBox3 hx
    have hx0 := dfh_mem_closedBox3_coord hxcl 0
    dsimp only [Pi.sub_apply]
    have hfac : G x * H x * Real.sin (Ω * (x 0 + L / 2) + φ) -
        G x * H x * Real.sin (Ω₀ * (x 0 + L / 2) + φ) =
        G x * H x * (Real.sin (Ω * (x 0 + L / 2) + φ) -
          Real.sin (Ω₀ * (x 0 + L / 2) + φ)) := by ring
    rw [hfac, abs_mul, abs_mul]
    have hlip : |Real.sin (Ω * (x 0 + L / 2) + φ) - Real.sin (Ω₀ * (x 0 + L / 2) + φ)| ≤
        L * |Ω - Ω₀| := by
      refine (Real.abs_sin_sub_sin_le _ _).trans ?_
      rw [show (Ω * (x 0 + L / 2) + φ) - (Ω₀ * (x 0 + L / 2) + φ) =
          (x 0 + L / 2) * (Ω - Ω₀) by ring, abs_mul, abs_of_nonneg (by linarith [hx0.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hx0.2]) (abs_nonneg _)
    calc |G x| * |H x| * |Real.sin (Ω * (x 0 + L / 2) + φ) - Real.sin (Ω₀ * (x 0 + L / 2) + φ)|
        ≤ M_G * M_H * (L * |Ω - Ω₀|) :=
          mul_le_mul (mul_le_mul (hG_b x hxcl) (hH_b x hxcl) (abs_nonneg _) hMG) hlip
            (abs_nonneg _) (by positivity)
      _ = L * M_G * M_H * |Ω - Ω₀| := by ring
  · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    ring

/-- Frequency-perturbation bound for `cos(Ω (x 0 + L/2) + φ)` on `Q_L`. -/
lemma abs_boxIntegral_trig_freq_shift_cos_le
    {L M_G M_H Ω Ω₀ φ : ℝ} (hL : 0 < L) (hMG : 0 ≤ M_G) (hMH : 0 ≤ M_H)
    {G H : R3 → ℝ} (hG : Continuous G) (hH : Continuous H)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G) (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H) :
    |(∫ x in boxSetND b3 L, G x * H x * Real.cos (Ω * (x 0 + L / 2) + φ)) -
     (∫ x in boxSetND b3 L, G x * H x * Real.cos (Ω₀ * (x 0 + L / 2) + φ))| ≤
      L ^ 4 * M_G * M_H * |Ω - Ω₀| := by
  have hcos : ∀ ω (x : R3), Real.cos (ω * (x 0 + L / 2) + φ) =
      Real.sin (ω * (x 0 + L / 2) + (φ + Real.pi / 2)) := fun ω x => by
    rw [show ω * (x 0 + L / 2) + (φ + Real.pi / 2) = (ω * (x 0 + L / 2) + φ) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  simp_rw [hcos]
  exact abs_boxIntegral_trig_freq_shift_sin_le hL hMG hMH hG hH hG_b hH_b

/-- Helper power bounds for the large-wavenumber propagating regime `R_k ≥ 200000`. -/
lemma dfh_Rk_basic_bounds {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k) :
    (447 : ℝ) ≤ Real.sqrt R_k ∧
      Real.sqrt R_k ≤ R_k / 400 ∧
      R_k ^ ((1 : ℝ) / 5) ≤ Real.sqrt R_k / 20 ∧
      R_k ^ ((1 : ℝ) / 5) ≤ R_k / 8000 := by
  have hRk_pos : 0 < R_k := by linarith
  have hsq_pos : 0 < Real.sqrt R_k := Real.sqrt_pos.mpr hRk_pos
  have h1 : (447 : ℝ) ≤ Real.sqrt R_k := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 447)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt R_k ≤ R_k / 400 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ R_k / 400)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  have h3 : R_k ^ ((1 : ℝ) / 5) ≤ Real.sqrt R_k / 20 := by
    have hpow : (R_k ^ ((1 : ℝ) / 5)) ^ 10 ≤ (Real.sqrt R_k / 20) ^ 10 := by
      have hl : (R_k ^ ((1 : ℝ) / 5)) ^ 10 = R_k ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRk_pos.le]
        norm_num
      have hr : (Real.sqrt R_k / 20) ^ 10 = R_k ^ 5 / (20 : ℝ) ^ 10 := by
        rw [div_pow, show (Real.sqrt R_k) ^ 10 = ((Real.sqrt R_k) ^ 2) ^ 5 by ring,
          Real.sq_sqrt hRk_pos.le]
      rw [hl, hr, le_div_iff₀ (by norm_num : (0 : ℝ) < (20 : ℝ) ^ 10)]
      have hcube : (20 : ℝ) ^ 10 ≤ R_k ^ 3 := by nlinarith
      have hsq_nn : 0 ≤ R_k ^ 2 := by positivity
      calc R_k ^ 2 * (20 : ℝ) ^ 10 ≤ R_k ^ 2 * R_k ^ 3 := mul_le_mul_of_nonneg_left hcube hsq_nn
        _ = R_k ^ 5 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) hpow
  have h4 : R_k ^ ((1 : ℝ) / 5) ≤ R_k / 8000 := by
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-! #### Section 4A: Even `m = 2 + 2r` Propagating 3-Mode Resonance (`dirSineCoeff`) -/

/-- Helper box bounds for all `(B1, t)` in the even-`m` coarse/fine search box. -/
private lemma even_prop_box_bounds {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {P Q M A₃ B₃ B1_lo B1_hi B1 t : ℕ}
    (hM_R : (M : ℝ) ≤ R_k / 800)
    (hP_lt_M : P < M) (hQ1 : 1 ≤ Q) (hQ_R : (Q : ℝ) ≤ R_k / 8000)
    (hA3_c : (A₃ : ℝ) = 18 * (M : ℝ) - (P : ℝ))
    (hB3_ge : (34 / 100 : ℝ) * R_k - 1 ≤ (B₃ : ℝ))
    (hB3_le : (B₃ : ℝ) ≤ (34 / 100 : ℝ) * R_k + 1)
    (hB1lo_ge : (97 / 100 : ℝ) * R_k - 1 < (B1_lo : ℝ))
    (hB1hi_le : (B1_hi : ℝ) ≤ (99 / 100 : ℝ) * R_k)
    (hBl : B1_lo ≤ B1) (hBh : B1 ≤ B1_hi) (ht : t ≤ 4 * M) :
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    let A1 := 6 * M + t
    let A2 := 12 * M - t
    let B2 := B1 - B₃ + Q
    1 ≤ A1 ∧ 1 ≤ A2 ∧ 1 ≤ B1 ∧ 1 ≤ B2 ∧
    (A1 : ℝ) + (A2 : ℝ) - (A₃ : ℝ) = (P : ℝ) ∧
    (B1 : ℝ) - (B2 : ℝ) - (B₃ : ℝ) = -(Q : ℝ) ∧
    (A1 : ℝ) ^ 2 + (B1 : ℝ) ^ 2 ≤ R_k ^ 2 ∧
    (A2 : ℝ) ^ 2 + (B2 : ℝ) ^ 2 ≤ R_k ^ 2 ∧
    (12 / 100 : ℝ) * R_k ≤ w A1 B1 ∧ w A1 B1 ≤ (25 / 100 : ℝ) * R_k ∧
    (74 / 100 : ℝ) * R_k ≤ w A2 B2 ∧ w A2 B2 ≤ (79 / 100 : ℝ) * R_k := by
  intro w A1 A2 B2
  have hBl_r : (B1_lo : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast hBl
  have hBh_r : (B1 : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hBh
  have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht
  have hB1_lo_b : (97 / 100 : ℝ) * R_k - 1 < (B1 : ℝ) := by linarith only [hB1lo_ge, hBl_r]
  have hB1_hi_b : (B1 : ℝ) ≤ (99 / 100 : ℝ) * R_k := by linarith only [hB1hi_le, hBh_r]
  have hB3_le_B1 : B₃ ≤ B1 := by
    have : (B₃ : ℝ) ≤ (B1 : ℝ) := by linarith only [hB3_le, hB1_lo_b, hRk]
    exact_mod_cast this
  have hA1_ge1 : 1 ≤ A1 := by dsimp only [A1]; omega
  have hA2_ge1 : 1 ≤ A2 := by dsimp only [A2]; omega
  have hB1_ge1 : 1 ≤ B1 := by
    have : (1 : ℝ) ≤ (B1 : ℝ) := by linarith only [hB1_lo_b, hRk]
    exact_mod_cast this
  have hB2_ge1 : 1 ≤ B2 := by dsimp only [B2]; omega
  have hA1_c : (A1 : ℝ) = 6 * (M : ℝ) + (t : ℝ) := by dsimp only [A1]; push_cast; ring
  have hA2_c : (A2 : ℝ) = 12 * (M : ℝ) - (t : ℝ) := by
    dsimp only [A2]; rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast; ring
  have hB2_c : (B2 : ℝ) = (B1 : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
    dsimp only [B2]; rw [Nat.cast_add, Nat.cast_sub hB3_le_B1]
  have hQ1_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hA1_le : (A1 : ℝ) ≤ (15 / 1000 : ℝ) * R_k := by linarith only [hA1_c, ht_r, hM_R]
  have hA2_le : (A2 : ℝ) ≤ (16 / 1000 : ℝ) * R_k := by
    linarith only [hA2_c, hM_R, Nat.cast_nonneg (α := ℝ) t]
  have hB2_lo : (625 / 1000 : ℝ) * R_k ≤ (B2 : ℝ) := by
    linarith only [hB2_c, hB1_lo_b, hB3_le, hQ1_r, hRk]
  have hB2_hi : (B2 : ℝ) ≤ (655 / 1000 : ℝ) * R_k := by
    linarith only [hB2_c, hB1_hi_b, hB3_ge, hQ_R, hRk]
  have hA1_nn : (0 : ℝ) ≤ (A1 : ℝ) := Nat.cast_nonneg _
  have hA2_nn : (0 : ℝ) ≤ (A2 : ℝ) := Nat.cast_nonneg _
  have h1_sq : (A1 : ℝ) ^ 2 + (B1 : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA1_nn, hA1_le, hB1_lo_b, hB1_hi_b, hRk]
  have h2_sq : (A2 : ℝ) ^ 2 + (B2 : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA2_nn, hA2_le, hB2_lo, hB2_hi, hRk]
  have hw1_lo : (12 / 100 : ℝ) * R_k ≤ w A1 B1 := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (12 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA1_nn, hA1_le, hB1_lo_b, hB1_hi_b, hRk])
  have hw1_hi : w A1 B1 ≤ (25 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (25 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA1_nn, hB1_lo_b, hRk])
  have hw2_lo : (74 / 100 : ℝ) * R_k ≤ w A2 B2 := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (74 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA2_nn, hA2_le, hB2_lo, hB2_hi, hRk])
  have hw2_hi : w A2 B2 ≤ (79 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (79 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA2_nn, hB2_lo, hRk])
  exact ⟨hA1_ge1, hA2_ge1, hB1_ge1, hB2_ge1,
    by linarith only [hA1_c, hA2_c, hA3_c], by linarith only [hB2_c],
    h1_sq, h2_sq, hw1_lo, hw1_hi, hw2_lo, hw2_hi⟩

/-- Helper fine search for even `m`: given coarse crossing `B₁`, finds `t ≤ 4 * M` achieving
`|w (6*M + t) B₁ + w (12*M - t) B₂ - w A₃ B₃ - N₀| ≤ 80 / √R_k`. -/
private lemma even_prop_fine_search {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ M A₃ B₃ B₁ B₂ : ℕ}
    (hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k)
    (hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ))
    (hbox_t : ∀ t : ℕ, t ≤ 4 * M →
      let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
      (6 * M + t : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      ((12 * M - t : ℕ) : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (12 / 100 : ℝ) * R_k ≤ w (6 * M + t) B₁ ∧ w (6 * M + t) B₁ ≤ (25 / 100 : ℝ) * R_k ∧
      (74 / 100 : ℝ) * R_k ≤ w (12 * M - t) B₂)
    (hf0_ge : (N₀ : ℝ) ≤
      Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
      Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hf0_le :
      Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
      Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) ≤ (N₀ : ℝ) + 10) :
    ∃ t : ℕ, t ≤ 4 * M ∧
      |Real.sqrt (R_k ^ 2 - ((6 * M + t : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
       Real.sqrt (R_k ^ 2 - ((12 * M - t : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)| ≤
        80 / Real.sqrt R_k := by
  have ⟨hsq_ge, _, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hsq2 : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hRk_pos.le
  let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
  let fF : ℕ → ℝ := fun t => w (6 * M + t) B₁ + w (12 * M - t) B₂ - w A₃ B₃
  have hfF_0 : (N₀ : ℝ) ≤ fF 0 := by simpa [fF, w] using hf0_ge
  have hfF_end : fF (4 * M) ≤ (N₀ : ℝ) := by
    have hb0 := hbox_t 0 (Nat.zero_le _)
    have hbE := hbox_t (4 * M) le_rfl
    have hd1 : (30 : ℝ) ≤ w (6 * M) B₁ - w (6 * M + 4 * M) B₁ := by
      have h1 := hb0.2.2.1; have h2 := hbE.2.2.1
      have h1h := hb0.2.2.2.1; have h2h := hbE.2.2.2.1
      simp only [add_zero] at h1 h1h
      have hpos : 0 < w (6 * M) B₁ + w (6 * M + 4 * M) B₁ := by linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1h h2h ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.1; push_cast at this ⊢; linarith only [this])
        (by have := hbE.1; push_cast at this ⊢; linarith only [this]) hpos, le_div_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
          (R_k ^ 2 - ((6 * M + 4 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) = 64 * (M : ℝ) ^ 2 := by
        push_cast; ring
      rw [hnum]
      have hM2 : (24 / 100 : ℝ) * R_k ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_lo, hsq_pos, hsq2]
      nlinarith only [hM2, h1h, h2h, hRk]
    have hd2 : w (12 * M - 4 * M) B₂ - w (12 * M) B₂ ≤ 15 := by
      have h1 := hb0.2.2.2.2; have h2 := hbE.2.2.2.2
      simp only [Nat.sub_zero] at h1
      have hpos : 0 < w (12 * M - 4 * M) B₂ + w (12 * M) B₂ := by linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by linarith only [hbE.2.1])
        (by have := hb0.2.1; simp only [Nat.sub_zero] at this; linarith only [this]) hpos,
        div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((12 * M - 4 * M : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
          (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) = 80 * (M : ℝ) ^ 2 := by
        rw [Nat.cast_sub (by omega : 4 * M ≤ 12 * M)]; push_cast; ring
      rw [hnum]
      have hM2 : (M : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * R_k := by
        nlinarith only [hM_le, hsq_pos, hsq2, Nat.cast_nonneg (α := ℝ) M]
      nlinarith only [hM2, h1, h2, hRk]
    have hdrop : 15 ≤ fF 0 - fF (4 * M) := by
      dsimp only [fF]; simp only [add_zero, Nat.sub_zero]; linarith only [hd1, hd2]
    have hf0_le' : fF 0 ≤ (N₀ : ℝ) + 10 := by simpa [fF, w] using hf0_le
    linarith only [hdrop, hf0_le']
  have hfstep : ∀ t, 0 ≤ t → t < 4 * M → |fF (t + 1) - fF t| ≤ 80 / Real.sqrt R_k := by
    intro t _ ht
    have hbt := hbox_t t (le_of_lt ht)
    have hbt1 := hbox_t (t + 1) (Nat.succ_le_of_lt ht)
    have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (le_of_lt ht)
    have h1 : |w (6 * M + (t + 1)) B₁ - w (6 * M + t) B₁| ≤ 60 / Real.sqrt R_k := by
      rw [abs_sub_comm]
      have ha := hbt.2.2.1; have hb := hbt1.2.2.1
      have hpos : 0 < w (6 * M + t) B₁ + w (6 * M + (t + 1)) B₁ := by linarith only [ha, hb, hRk]
      dsimp only [w] at hpos ha hb ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hbt.1; push_cast at this ⊢; linarith only [this])
        (by have := hbt1.1; push_cast at this ⊢; linarith only [this]) hpos]
      have hnum : (R_k ^ 2 - ((6 * M + t : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
          (R_k ^ 2 - ((6 * M + (t + 1) : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) =
          2 * (6 * (M : ℝ) + (t : ℝ)) + 1 := by push_cast; ring
      rw [hnum, abs_of_pos (div_pos (by positivity) hpos), div_le_div_iff₀ hpos hsq_pos]
      nlinarith only [ha, hb, hM_le, ht_r, hsq_ge, hsq2]
    have h2 : |w (12 * M - (t + 1)) B₂ - w (12 * M - t) B₂| ≤ 20 / Real.sqrt R_k := by
      have ha := hbt.2.2.2.2; have hb := hbt1.2.2.2.2
      have hpos : 0 < w (12 * M - (t + 1)) B₂ + w (12 * M - t) B₂ := by linarith only [ha, hb, hRk]
      dsimp only [w] at hpos ha hb ⊢
      rw [sqrt_sub_sqrt_eq_div (by linarith only [hbt1.2.1]) (by linarith only [hbt.2.1]) hpos]
      have hnum : (R_k ^ 2 - ((12 * M - (t + 1) : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
          (R_k ^ 2 - ((12 * M - t : ℕ) : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) =
          2 * (12 * (M : ℝ) - (t : ℝ)) - 1 := by
        rw [Nat.cast_sub (by omega : t + 1 ≤ 12 * M), Nat.cast_sub (by omega : t ≤ 12 * M)]
        push_cast; ring
      have hnum_pos : 0 < 2 * (12 * (M : ℝ) - (t : ℝ)) - 1 := by
        linarith only [ht_r, hM_lo, hsq_ge]
      rw [hnum, abs_of_pos (div_pos hnum_pos hpos), div_le_div_iff₀ hpos hsq_pos]
      nlinarith only [ha, hb, hM_le, hsq_ge, hsq2, Nat.cast_nonneg (α := ℝ) t]
    have hdiff : fF (t + 1) - fF t =
        (w (6 * M + (t + 1)) B₁ - w (6 * M + t) B₁) +
        (w (12 * M - (t + 1)) B₂ - w (12 * M - t) B₂) := by dsimp only [fF]; ring
    rw [hdiff]
    have hsum : 60 / Real.sqrt R_k + 20 / Real.sqrt R_k = 80 / Real.sqrt R_k := by ring
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, hsum])
  obtain ⟨t, _, ht_le, hres⟩ := exists_near_of_discrete_ivt_rev fF (Nat.zero_le (4 * M))
    (by positivity) hfF_0 hfF_end hfstep
  exact ⟨t, ht_le, hres⟩

/-- Exact integer 3-mode propagating waveguide triple for even `m = 2 + 2r` with frozen `(A₃, B₃)`.
Achieves `|ω₁ + ω₂ - ω₃ - N₀| ≤ 80 / √R_k`, `A₁ + A₂ - A₃ = P`, `B₁ - B₂ - B₃ = -Q`, and large
spurious gaps in all 3 coordinates! -/
lemma even_prop_exists_triple {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ P Q : ℕ} (hN1 : 1 ≤ N₀) (hP1 : 1 ≤ P) (hQ1 : 1 ≤ Q)
    (hN_le : (N₀ : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hQ_le : (Q : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (phase : Fin 2) :
    let M : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
    let A₃ : ℕ := 18 * M - P
    let B₃ : ℕ := Nat.floor ((34 / 100 : ℝ) * R_k) + phase.1
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    ∃ A₁ A₂ B₁ B₂ : ℕ,
      1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ A₃ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧
      (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) = (P : ℝ) ∧
      (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ) ∧
      (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (12 / 100 : ℝ) * R_k ≤ w A₁ B₁ ∧
      (74 / 100 : ℝ) * R_k ≤ w A₂ B₂ ∧
      (93 / 100 : ℝ) * R_k ≤ w A₃ B₃ ∧ w A₃ B₃ ≤ (95 / 100 : ℝ) * R_k ∧
      |w A₁ B₁ + w A₂ B₂ - w A₃ B₃ - (N₀ : ℝ)| ≤ 80 / Real.sqrt R_k ∧
      w A₁ B₁ + w A₂ B₂ + w A₃ B₃ ≤ (192 / 100 : ℝ) * R_k ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ - w A₃ B₃| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ + w A₃ B₃| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)| ∧
      4 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)| ∧
      (50 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)| ∧
      (50 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)| ∧
      (50 / 100 : ℝ) * R_k ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)| := by
  intro M A₃ B₃ w
  have ⟨hsq_ge, hsq_le, hcut_sq, hcut_R⟩ := dfh_Rk_basic_bounds hRk
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k := Nat.floor_le (by positivity)
  have hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ) := by
    dsimp only [M]; have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt R_k)
    linarith only [this, hsq_ge]
  have hM_R : (M : ℝ) ≤ R_k / 800 := by linarith only [hM_le, hsq_le]
  have hN_R : (N₀ : ℝ) ≤ R_k / 8000 := by linarith only [hN_le, hcut_R]
  have hQ_R : (Q : ℝ) ≤ R_k / 8000 := by linarith only [hQ_le, hcut_R]
  have hP_lt_M : P < M := by
    have : (P : ℝ) < (M : ℝ) := by linarith only [hP_le, hcut_sq, hM_lo, hsq_ge]
    exact_mod_cast this
  have hA3_ge1 : 1 ≤ A₃ := by dsimp only [A₃]; omega
  have hA3_cast : (A₃ : ℝ) = 18 * (M : ℝ) - (P : ℝ) := by
    dsimp only [A₃]; rw [Nat.cast_sub (by omega : P ≤ 18 * M)]; push_cast; ring
  have hA3_le : (A₃ : ℝ) ≤ (25 / 1000 : ℝ) * R_k := by
    linarith only [hA3_cast, hM_R, Nat.cast_nonneg (α := ℝ) P]
  have hA3_ge : 8 * Real.sqrt R_k ≤ (A₃ : ℝ) := by
    linarith only [hA3_cast, hM_lo, hP_le, hcut_sq]
  have hph_le : (phase.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : phase.1 ≤ 1)
  have hph_nn : (0 : ℝ) ≤ (phase.1 : ℝ) := Nat.cast_nonneg _
  have hB3_le : (B₃ : ℝ) ≤ (34 / 100 : ℝ) * R_k + 1 := by
    dsimp only [B₃]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (34 / 100 : ℝ) * R_k)
    linarith only [this, hph_le]
  have hB3_ge : (34 / 100 : ℝ) * R_k - 1 ≤ (B₃ : ℝ) := by
    dsimp only [B₃]; push_cast
    have := Nat.lt_floor_add_one ((34 / 100 : ℝ) * R_k)
    linarith only [this, hph_nn]
  have hB3_ge1 : 1 ≤ B₃ := by
    have : (1 : ℝ) ≤ (B₃ : ℝ) := by linarith only [hB3_ge, hRk]
    exact_mod_cast this
  have hA3_nn : (0 : ℝ) ≤ (A₃ : ℝ) := Nat.cast_nonneg _
  have hB3_nn : (0 : ℝ) ≤ (B₃ : ℝ) := Nat.cast_nonneg _
  have h3_sq : (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA3_nn, hA3_le, hB3_nn, hB3_le, hRk]
  have hw3_lo : (93 / 100 : ℝ) * R_k ≤ w A₃ B₃ := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (93 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hA3_le, hB3_nn, hB3_le, hRk])
  have hw3_hi : w A₃ B₃ ≤ (95 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (95 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hB3_ge, hRk])
  obtain ⟨B1_lo, hB1lo_def⟩ : ∃ b : ℕ, b = Nat.floor ((97 / 100 : ℝ) * R_k) := ⟨_, rfl⟩
  obtain ⟨B1_hi, hB1hi_def⟩ : ∃ b : ℕ, b = Nat.floor ((99 / 100 : ℝ) * R_k) := ⟨_, rfl⟩
  have hB1lo_le : (B1_lo : ℝ) ≤ (97 / 100 : ℝ) * R_k := by
    rw [hB1lo_def]; exact Nat.floor_le (by positivity)
  have hB1lo_ge : (97 / 100 : ℝ) * R_k - 1 < (B1_lo : ℝ) := by
    rw [hB1lo_def]; have := Nat.lt_floor_add_one ((97 / 100 : ℝ) * R_k); linarith only [this]
  have hB1hi_le : (B1_hi : ℝ) ≤ (99 / 100 : ℝ) * R_k := by
    rw [hB1hi_def]; exact Nat.floor_le (by positivity)
  have hB1hi_ge : (99 / 100 : ℝ) * R_k - 1 < (B1_hi : ℝ) := by
    rw [hB1hi_def]; have := Nat.lt_floor_add_one ((99 / 100 : ℝ) * R_k); linarith only [this]
  have hB1_lt : B1_lo < B1_hi := by
    have : (B1_lo : ℝ) < (B1_hi : ℝ) := by linarith only [hB1lo_le, hB1hi_ge, hRk]
    exact_mod_cast this
  have hbox := fun (B1 t : ℕ) (hBl : B1_lo ≤ B1) (hBh : B1 ≤ B1_hi) (ht : t ≤ 4 * M) =>
    even_prop_box_bounds hRk hM_R hP_lt_M hQ1 hQ_R hA3_cast hB3_ge hB3_le
      hB1lo_ge hB1hi_le hBl hBh ht
  let fC : ℕ → ℝ := fun B1 => w (6 * M) B1 + w (12 * M) (B1 - B₃ + Q) - w A₃ B₃
  have hfC_lo : (N₀ : ℝ) ≤ fC B1_lo := by
    dsimp only [fC, w]
    have hB3_le_lo : B₃ ≤ B1_lo := by
      have : (B₃ : ℝ) ≤ (B1_lo : ℝ) := by linarith only [hB3_le, hB1lo_ge, hRk]
      exact_mod_cast this
    have hB2_c : ((B1_lo - B₃ + Q : ℕ) : ℝ) = (B1_lo : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_lo]
    have h1 : (23 / 100 : ℝ) * R_k ≤
        Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B1_lo : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (23 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have h6M : ((6 * M : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * R_k := by push_cast; linarith only [hM_R]
      nlinarith only [h6M, Nat.cast_nonneg (α := ℝ) (6 * M), hB1lo_le,
        Nat.cast_nonneg (α := ℝ) B1_lo, hRk]
    have h2 : (76 / 100 : ℝ) * R_k ≤
        Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((B1_lo - B₃ + Q : ℕ) : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (76 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have h12M : ((12 * M : ℕ) : ℝ) ≤ (2 / 100 : ℝ) * R_k := by push_cast; linarith only [hM_R]
      have hB2_hi : ((B1_lo - B₃ + Q : ℕ) : ℝ) ≤ (635 / 1000 : ℝ) * R_k := by
        rw [hB2_c]; linarith only [hB1lo_le, hB3_ge, hQ_R, hRk]
      nlinarith only [h12M, Nat.cast_nonneg (α := ℝ) (12 * M), hB2_hi,
        Nat.cast_nonneg (α := ℝ) (B1_lo - B₃ + Q), hRk]
    linarith only [h1, h2, hw3_hi, hN_R, hRk]
  have hfC_hi : fC B1_hi < (N₀ : ℝ) := by
    dsimp only [fC, w]
    have hB3_le_hi : B₃ ≤ B1_hi := by
      have : (B₃ : ℝ) ≤ (B1_hi : ℝ) := by linarith only [hB3_le, hB1hi_ge, hRk]
      exact_mod_cast this
    have hB2_c : ((B1_hi - B₃ + Q : ℕ) : ℝ) = (B1_hi : ℝ) - (B₃ : ℝ) + (Q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_hi]
    have hQ1_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    have hN1_r : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN1
    have h1 : Real.sqrt (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B1_hi : ℝ) ^ 2) ≤
        (15 / 100 : ℝ) * R_k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (15 / 100 : ℝ) * R_k)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hB1hi_ge, hRk, sq_nonneg ((6 * M : ℕ) : ℝ)])
    have h2 : Real.sqrt (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((B1_hi - B₃ + Q : ℕ) : ℝ) ^ 2) ≤
        (765 / 1000 : ℝ) * R_k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (765 / 1000 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have hB2_lo : (648 / 1000 : ℝ) * R_k ≤ ((B1_hi - B₃ + Q : ℕ) : ℝ) := by
        rw [hB2_c]; linarith only [hB1hi_ge, hB3_le, hQ1_r, hRk]
      nlinarith only [hB2_lo, hRk, sq_nonneg ((12 * M : ℕ) : ℝ)]
    linarith only [h1, h2, hw3_lo, hN1_r, hRk]
  obtain ⟨B₁, hB1_lo, hB1_lt_hi, hfC_ge, hfC_next⟩ :=
    exists_crossing_ge_lt fC hB1_lt hfC_lo hfC_hi
  have hB1_le : B₁ ≤ B1_hi := le_of_lt hB1_lt_hi
  have hB1_succ_le : B₁ + 1 ≤ B1_hi := Nat.succ_le_of_lt hB1_lt_hi
  have hcstep : fC B₁ - fC (B₁ + 1) ≤ 10 := by
    have hb0 := hbox B₁ 0 hB1_lo hB1_le (Nat.zero_le _)
    have hb1 := hbox (B₁ + 1) 0 (by omega) hB1_succ_le (Nat.zero_le _)
    have hB1_r : (B₁ : ℝ) ≤ (99 / 100 : ℝ) * R_k := by
      have : (B₁ : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hB1_le
      linarith only [this, hB1hi_le]
    have hB3_le_B1 : B₃ ≤ B₁ := by
      have : (B1_lo : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB1_lo
      have : (B₃ : ℝ) ≤ (B₁ : ℝ) := by linarith only [this, hB1lo_ge, hB3_le, hRk]
      exact_mod_cast this
    have hB2_succ : (B₁ + 1) - B₃ + Q = (B₁ - B₃ + Q) + 1 := by omega
    have hB2_r : ((B₁ - B₃ + Q : ℕ) : ℝ) ≤ (655 / 1000 : ℝ) * R_k := by
      rw [Nat.cast_add, Nat.cast_sub hB3_le_B1]; linarith only [hB1_r, hB3_ge, hQ_R, hRk]
    have hd1 : w (6 * M) B₁ - w (6 * M) (B₁ + 1) ≤ 9 := by
      have h1 := hb0.2.2.2.2.2.2.2.2.1; have h2 := hb1.2.2.2.2.2.2.2.2.1
      simp only [add_zero] at h1 h2
      have hpos : 0 < w (6 * M) B₁ + w (6 * M) (B₁ + 1) := by linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.2.2.2.2.2.2.1; simp only [add_zero] at this; linarith only [this])
        (by have := hb1.2.2.2.2.2.2.1; simp only [add_zero] at this; linarith only [this]) hpos,
        div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
          (R_k ^ 2 - ((6 * M : ℕ) : ℝ) ^ 2 - ((B₁ + 1 : ℕ) : ℝ) ^ 2) = 2 * (B₁ : ℝ) + 1 := by
        push_cast; ring
      rw [hnum]; nlinarith only [h1, h2, hB1_r, hRk]
    have hd2 : w (12 * M) (B₁ - B₃ + Q) - w (12 * M) ((B₁ + 1) - B₃ + Q) ≤ 1 := by
      rw [hB2_succ]
      set b2 := B₁ - B₃ + Q
      have h1 := hb0.2.2.2.2.2.2.2.2.2.2.1; have h2 := hb1.2.2.2.2.2.2.2.2.2.2.1
      simp only [Nat.sub_zero, hB2_succ] at h1 h2
      have hpos : 0 < w (12 * M) b2 + w (12 * M) (b2 + 1) := by linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.2.2.2.2.2.2.2.1; simp only [Nat.sub_zero] at this; linarith only [this])
        (by have := hb1.2.2.2.2.2.2.2.1; simp only [Nat.sub_zero, hB2_succ] at this
            linarith only [this]) hpos, div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - (b2 : ℝ) ^ 2) -
          (R_k ^ 2 - ((12 * M : ℕ) : ℝ) ^ 2 - ((b2 + 1 : ℕ) : ℝ) ^ 2) = 2 * (b2 : ℝ) + 1 := by
        push_cast; ring
      rw [hnum]; nlinarith only [h1, h2, hB2_r, hRk]
    dsimp only [fC]; linarith only [hd1, hd2]
  set B₂ : ℕ := B₁ - B₃ + Q
  have hbox_t : ∀ t : ℕ, t ≤ 4 * M →
      (6 * M + t : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      ((12 * M - t : ℕ) : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (12 / 100 : ℝ) * R_k ≤ w (6 * M + t) B₁ ∧ w (6 * M + t) B₁ ≤ (25 / 100 : ℝ) * R_k ∧
      (74 / 100 : ℝ) * R_k ≤ w (12 * M - t) B₂ := fun t ht => by
    have hb := hbox B₁ t hB1_lo hB1_le ht
    exact ⟨by have := hb.2.2.2.2.2.2.1; push_cast at this; exact this,
      hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨t, ht_le, hres⟩ := even_prop_fine_search hRk hM_le hM_lo hbox_t hfC_ge
    (by linarith only [hfC_next, hcstep])
  have hbt := hbox B₁ t hB1_lo hB1_le ht_le
  set A₁ : ℕ := 6 * M + t
  set A₂ : ℕ := 12 * M - t
  have hres_le1 : |w A₁ B₁ + w A₂ B₂ - w A₃ B₃ - (N₀ : ℝ)| ≤ 1 :=
    hres.trans ((div_le_one hsq_pos).mpr (by linarith only [hsq_ge]))
  have hΩ_lo : (0 : ℝ) ≤ w A₁ B₁ + w A₂ B₂ - w A₃ B₃ := by
    have hN1_r : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN1
    linarith only [(abs_le.mp hres_le1).1, hN1_r]
  have hΩ_hi : w A₁ B₁ + w A₂ B₂ - w A₃ B₃ ≤ R_k / 8000 + 1 := by
    linarith only [(abs_le.mp hres_le1).2, hN_R]
  have hA1_c : (A₁ : ℝ) = 6 * (M : ℝ) + (t : ℝ) := by dsimp only [A₁]; push_cast; ring
  have hA2_c : (A₂ : ℝ) = 12 * (M : ℝ) - (t : ℝ) := by
    dsimp only [A₂]; rw [Nat.cast_sub (by omega : t ≤ 12 * M)]; push_cast; ring
  have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht_le
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have hB1_lo_r : (97 / 100 : ℝ) * R_k - 1 < (B₁ : ℝ) := by
    have : (B1_lo : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB1_lo
    linarith only [this, hB1lo_ge]
  have hB1_hi_r : (B₁ : ℝ) ≤ (99 / 100 : ℝ) * R_k := by
    have : (B₁ : ℝ) ≤ (B1_hi : ℝ) := by exact_mod_cast hB1_le
    linarith only [this, hB1hi_le]
  have hB2_lo_r : (625 / 1000 : ℝ) * R_k ≤ (B₂ : ℝ) := by
    have hQ1_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    linarith only [hbt.2.2.2.2.2.1, hB1_lo_r, hB3_le, hQ1_r, hRk]
  have hB2_hi_r : (B₂ : ℝ) ≤ (655 / 1000 : ℝ) * R_k := by
    linarith only [hbt.2.2.2.2.2.1, hB1_hi_r, hB3_ge, hQ_R, hRk]
  have hw1_lo := hbt.2.2.2.2.2.2.2.2.1
  have hw1_hi := hbt.2.2.2.2.2.2.2.2.2.1
  have hw2_lo := hbt.2.2.2.2.2.2.2.2.2.2.1
  have hw2_hi := hbt.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨A₁, A₂, B₁, B₂, hbt.1, hbt.2.1, hA3_ge1, hbt.2.2.1, hbt.2.2.2.1, hB3_ge1,
    hbt.2.2.2.2.1, hbt.2.2.2.2.2.1, hbt.2.2.2.2.2.2.1, hbt.2.2.2.2.2.2.2.1, h3_sq,
    hw1_lo, hw2_lo, hw3_lo, hw3_hi, hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hΩ_hi, hw3_hi, hRk]
  · rw [abs_of_neg (by linarith only [hw1_hi, hw2_lo, hw3_lo, hRk])]
    linarith only [hw1_hi, hw2_lo, hw3_lo, hRk]
  · rw [abs_of_pos (by linarith only [hw1_lo, hw2_hi, hw3_lo, hRk])]
    linarith only [hw1_lo, hw2_hi, hw3_lo, hRk]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_ge, hM_lo, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_lo, hsq_ge]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_nn, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_nn, hsq_ge]
  · rw [abs_of_neg (by linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_r, hsq_ge])]
    linarith only [hA1_c, hA2_c, hA3_ge, hM_le, ht_r, hsq_ge]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_lo_r, hB3_ge, hRk])]
    linarith only [hB1_lo_r, hB2_lo_r, hB3_ge, hRk]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_lo_r, hB3_le, hRk])]
    linarith only [hB1_lo_r, hB2_lo_r, hB3_le, hRk]
  · rw [abs_of_pos (by linarith only [hB1_lo_r, hB2_hi_r, hB3_ge, hRk])]
    linarith only [hB1_lo_r, hB2_hi_r, hB3_ge, hRk]

/-- Zero-phase-search determinant lower bound for even `m`:
shifting `B₃` by `+1` moves `ω₃` by `Δω₃ ∈ [1/4, 3/4]`, so `|sin(π Δω₃)| ≥ 1/2`. -/
lemma even_prop_phase_det {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {P : ℕ} (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5)) :
    let M : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
    let A₃ : ℕ := 18 * M - P
    let B₃0 : ℕ := Nat.floor ((34 / 100 : ℝ) * R_k)
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    (1 : ℝ) / 2 ≤ |Real.sin (Real.pi * (w A₃ B₃0 - w A₃ (B₃0 + 1)))| := by
  intro M A₃ B₃0 w
  have ⟨hsq_ge, hsq_le, hcut_sq, _⟩ := dfh_Rk_basic_bounds hRk
  have hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k := Nat.floor_le (by positivity)
  have hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ) := by
    dsimp only [M]; have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt R_k)
    linarith only [this, hsq_ge]
  have hP_le_18M : P ≤ 18 * M := by
    have : (P : ℝ) ≤ 18 * (M : ℝ) := by linarith only [hP_le, hcut_sq, hM_lo, hsq_ge]
    exact_mod_cast this
  have hA3_le : (A₃ : ℝ) ≤ (25 / 1000 : ℝ) * R_k := by
    dsimp only [A₃]; rw [Nat.cast_sub hP_le_18M]; push_cast
    linarith only [hM_le, hsq_le, Nat.cast_nonneg (α := ℝ) P]
  have hB0_le : (B₃0 : ℝ) ≤ (34 / 100 : ℝ) * R_k := Nat.floor_le (by positivity)
  have hB0_ge : (34 / 100 : ℝ) * R_k - 1 < (B₃0 : ℝ) := by
    dsimp only [B₃0]; have := Nat.lt_floor_add_one ((34 / 100 : ℝ) * R_k); linarith only [this]
  have hA3_nn : (0 : ℝ) ≤ (A₃ : ℝ) := Nat.cast_nonneg _
  have hB0_nn : (0 : ℝ) ≤ (B₃0 : ℝ) := Nat.cast_nonneg _
  have hw0_lo : (93 / 100 : ℝ) * R_k ≤ w A₃ B₃0 := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (93 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
  have hw0_hi : w A₃ B₃0 ≤ (95 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (95 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_nn, hB0_ge, hRk])
  have hw1_lo : (93 / 100 : ℝ) * R_k ≤ w A₃ (B₃0 + 1) := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (93 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
  have hw1_hi : w A₃ (B₃0 + 1) ≤ (95 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (95 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hA3_nn, hB0_ge, hRk])
  have hpos : 0 < w A₃ B₃0 + w A₃ (B₃0 + 1) := by linarith only [hw0_lo, hw1_lo, hRk]
  have hdiff : w A₃ B₃0 - w A₃ (B₃0 + 1) = (2 * (B₃0 : ℝ) + 1) / (w A₃ B₃0 + w A₃ (B₃0 + 1)) := by
    dsimp only [w]
    rw [sqrt_sub_sqrt_eq_div (by nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk])
      (by push_cast; nlinarith only [hA3_nn, hA3_le, hB0_nn, hB0_le, hRk]) hpos]
    congr 1; push_cast; ring
  have hlo : (1 / 4 : ℝ) ≤ w A₃ B₃0 - w A₃ (B₃0 + 1) := by
    rw [hdiff, le_div_iff₀ hpos]; linarith only [hB0_ge, hw0_hi, hw1_hi, hRk]
  have hhi : w A₃ B₃0 - w A₃ (B₃0 + 1) ≤ 3 / 4 := by
    rw [hdiff, div_le_iff₀ hpos]; linarith only [hB0_le, hw0_lo, hw1_lo, hRk]
  exact (half_le_sin_pi_mul hlo hhi).trans (le_abs_self _)

/-- Step 1 (axial isolation) for even-`m` propagating resonance (pure `ℕ` mode indices). -/
private lemma even_prop_axial_step {L k M_G M_dG E_lin : ℝ} (hL : 0 < L)
    (hMG_nn : 0 ≤ M_G) (hMdG_nn : 0 ≤ M_dG)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi) {r : ℕ}
    {G : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_0 : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 G x| ≤ M_dG)
    {A₁ A₂ A₃ B₁ B₂ B₃ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃)
    (hω₀_ge : (99 / 100 : ℝ) * (Real.pi * (k * L / Real.pi) / L) ≤ wgPropFreq L k 0 0)
    (hw1_lo : (12 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2))
    (hw2_lo : (74 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2))
    (hw3_lo : (93 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hwsum_le :
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) ≤
      (192 / 100 : ℝ) * (k * L / Real.pi))
    (hax2 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hax3 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)|)
    (hI_raw :
      let H_A : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
      let H_B : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)
      |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
        Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
         Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
         Real.sin (wgPropFreq L k (A₃ - 1) (B₃ - 1) * (L / 2 - x 0)))| ≤
      (L / 2) ^ 3 * E_lin) :
    let R_k := k * L / Real.pi
    let ω₁ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
    let ω₂ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
    let ω₃ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
    let H_A : R3 → ℝ := fun x =>
      Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
    let H_B : R3 → ℝ := fun x =>
      Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)
    let E_ibp := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
    |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
      Real.sin ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + ω₃ * L)| ≤
      (4 : ℝ) ^ r * (4 * (L / 2) ^ 3 * E_lin + 95 * E_ibp) := by
  intro R_k ω₁ ω₂ ω₃ H_A H_B E_ibp
  have ⟨_, hsq_le, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := Real.sqrt_pos.mpr hRk_pos
  set ω₀ : ℝ := wgPropFreq L k 0 0
  set w1 : ℝ := Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2)
  set w2 : ℝ := Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2)
  set w3 : ℝ := Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)
  have hω1_eq : ω₁ = (Real.pi / L) * w1 := wgPropFreq_eq_scaled hL hA1 hB1
  have hω2_eq : ω₂ = (Real.pi / L) * w2 := wgPropFreq_eq_scaled hL hA2 hB2
  have hω3_eq : ω₃ = (Real.pi / L) * w3 := wgPropFreq_eq_scaled hL hA3 hB3
  set H_AB : R3 → ℝ := fun x => H_A x * H_B x
  have hHA_c : Continuous H_A := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 1 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact ((hc _).mul (hc _)).mul (hc _)
  have hHB_c : Continuous H_B := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 2 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact ((hc _).mul (hc _)).mul (hc _)
  have hHAB_c : Continuous H_AB := hHA_c.mul hHB_c
  have hHAB_b : ∀ x : R3, |H_AB x| ≤ 1 := fun x => by
    dsimp only [H_AB, H_A, H_B]
    have h3 : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |a * b * c| ≤ 1 := fun a b c ha hb hc => by
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_one)
            hc (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    rw [abs_mul]
    exact (mul_le_mul (h3 _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _)) (h3 _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hHAB_indep0 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      H_AB (boxPoint b3 0 t y) = H_AB (boxPoint b3 0 0 y) := fun y t => by
    have h1 : ∀ s : ℝ, (boxPoint b3 0 s y) (1 : Fin 3) = y 0 := fun s => by
      have h01 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
      rw [← sl_inner_b3, ← h01, boxPoint_inner_succAbove]
    have h2 : ∀ s : ℝ, (boxPoint b3 0 s y) (2 : Fin 3) = y 1 := fun s => by
      have h02 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
      rw [← sl_inner_b3, ← h02, boxPoint_inner_succAbove]
    dsimp only [H_AB, H_A, H_B]; rw [h1 t, h1 0, h2 t, h2 0]
  set Ω_res : ℝ := ω₁ + ω₂ - ω₃
  set Ω_1 : ℝ := ω₁ + ω₂ + ω₃
  set Ω_2 : ℝ := ω₁ - ω₂ - ω₃
  set Ω_3 : ℝ := ω₁ - ω₂ + ω₃
  have hfill_bd : ∀ (Ω φ₀ : ℝ), |Ω| ≤ (192 / 100 : ℝ) * (Real.pi * R_k / L) →
      |∫ x in boxSetND b3 L, G x * H_AB x *
        (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ₀)| ≤ 20 * E_ibp := fun Ω φ₀ hΩ => by
    have h1 := abs_boxIntegral_mul_filler_osc_sin_le hL hRk_pos hMG_nn hMdG_nn zero_le_one
      hω₀_ge hΩ r hG_cd1 hHAB_c hHAB_indep0 (fun x _ => hHAB_b x) hG_b hdG_0 (φ := φ₀)
    refine h1.trans ?_
    have hle : (1 / 20 : ℝ) * (Real.pi * Real.sqrt R_k / L) ≤
        (6 / 100 : ℝ) * (Real.pi * R_k / L) := by
      have hsq_R : Real.sqrt R_k ≤ R_k := by linarith only [hsq_le, hRk]
      have hmul : Real.pi * Real.sqrt R_k / L ≤ Real.pi * R_k / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_R Real.pi_pos.le) hL.le
      have hpos_r : 0 ≤ Real.pi * R_k / L := by positivity
      linarith only [hmul, hpos_r]
    calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((6 / 100 : ℝ) * (Real.pi * R_k / L))
        ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((1 / 20 : ℝ) * (Real.pi * Real.sqrt R_k / L)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hle
      _ = 20 * E_ibp := by
          dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
  have hspur_ax : ∀ (Ω φ₀ : ℝ), (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω| →
      |∫ x in boxSetND b3 L, G x * H_AB x * Real.sin (Ω * (x 0 + L / 2) + φ₀)| ≤ 5 * E_ibp := by
    intro Ω φ₀ hgap
    have hΩne : Ω ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hgap
      have : (0 : ℝ) < (20 / 100 : ℝ) * (Real.pi * R_k / L) := by positivity
      linarith only [this, hgap]
    have h1 := abs_boxIntegral_mul_sin_coord_le hL hMG_nn hMdG_nn zero_le_one hΩne 0
      hG_cd1 hHAB_c hHAB_indep0 (fun x _ => hHAB_b x) hG_b hdG_0 (φ := φ₀)
    refine h1.trans ?_
    have hgap2 : (1 / 5 : ℝ) * (Real.pi * Real.sqrt R_k / L) ≤ |Ω| := by
      have hsq_R : Real.sqrt R_k ≤ R_k := by linarith only [hsq_le, hRk]
      have hmul : Real.pi * Real.sqrt R_k / L ≤ Real.pi * R_k / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_R Real.pi_pos.le) hL.le
      linarith only [hmul, hgap]
    calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Ω|
        ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((1 / 5 : ℝ) * (Real.pi * Real.sqrt R_k / L)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hgap2
      _ = 5 * E_ibp := by
          dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
  have hΩ1_gap : (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω_1| := by
    rw [show Ω_1 = (Real.pi / L) * (w1 + w2 + w3) by
      dsimp only [Ω_1]; rw [hω1_eq, hω2_eq, hω3_eq]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L),
      abs_of_pos (by linarith only [hw1_lo, hw2_lo, hw3_lo, hRk])]
    calc (20 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((20 / 100 : ℝ) * R_k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [hw1_lo, hw2_lo, hw3_lo, hRk]) (by positivity)
  have hΩ2_gap : (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω_2| := by
    rw [show Ω_2 = (Real.pi / L) * (w1 - w2 - w3) by
      dsimp only [Ω_2]; rw [hω1_eq, hω2_eq, hω3_eq]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
    calc (20 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((20 / 100 : ℝ) * R_k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hax2 (by positivity)
  have hΩ3_gap : (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω_3| := by
    rw [show Ω_3 = (Real.pi / L) * (w1 - w2 + w3) by
      dsimp only [Ω_3]; rw [hω1_eq, hω2_eq, hω3_eq]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
    calc (20 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((20 / 100 : ℝ) * R_k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hax3 (by positivity)
  have hfillDC_le1 : fillerDC r ≤ 1 := by
    unfold fillerDC; rw [div_le_one (by positivity)]
    have h1 : (Finset.univ.filter (fun σ : Fin (2 * r) → Bool =>
        (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = 0)).card ≤
        Fintype.card (Fin (2 * r) → Bool) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin (2 * r) → Bool) = 4 ^ r := by simp [pow_mul]
    rw [h2] at h1; exact_mod_cast h1
  let Jf : ℝ → ℝ → ℝ := fun Ω φ₀ => ∫ x in boxSetND b3 L, G x * H_AB x *
    (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) * Real.sin (Ω * (x 0 + L / 2) + φ₀)
  let Jc : ℝ → ℝ → ℝ := fun Ω φ₀ => ∫ x in boxSetND b3 L, G x * H_AB x *
    Real.sin (Ω * (x 0 + L / 2) + φ₀)
  have hsplit : (∫ x in boxSetND b3 L, G x * H_AB x *
      Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
      (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
        Real.sin (ω₃ * (L / 2 - x 0)))) =
      (1 / 4 : ℝ) *
        ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
         (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
         (Jf Ω_res (ω₃ * L) + fillerDC r * Jc Ω_res (ω₃ * L)) -
         (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L))) := by
    have hc_f : ∀ Ω φ₀ : ℝ, Continuous (fun x : R3 => G x * H_AB x *
        (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ₀)) := fun Ω φ₀ =>
      (((hG_cd1.continuous.mul hHAB_c).mul
        (((Real.continuous_sin.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).pow
          (2 * r)).sub continuous_const)).mul
        (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)).add
          continuous_const)))
    have hc_c : ∀ Ω φ₀ : ℝ, Continuous (fun x : R3 => G x * H_AB x *
        Real.sin (Ω * (x 0 + L / 2) + φ₀)) := fun Ω φ₀ =>
      (hG_cd1.continuous.mul hHAB_c).mul
        (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)).add
          continuous_const))
    let T : ℝ → ℝ → R3 → ℝ := fun Ω φ₀ x =>
      G x * H_AB x * (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.sin (Ω * (x 0 + L / 2) + φ₀) +
      fillerDC r * (G x * H_AB x * Real.sin (Ω * (x 0 + L / 2) + φ₀))
    have hiT : ∀ Ω φ₀, IntegrableOn (T Ω φ₀) (boxSetND b3 L) volume := fun Ω φ₀ =>
      (integrableOn_boxSetND_of_continuousR b3 L (hc_f Ω φ₀)).add
        ((integrableOn_boxSetND_of_continuousR b3 L (hc_c Ω φ₀)).const_mul _)
    have hpt : ∀ x : R3, G x * H_AB x * Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
          Real.sin (ω₃ * (L / 2 - x 0))) =
        (1 / 4 : ℝ) * (((T Ω_1 (-ω₃ * L) x + T Ω_2 (ω₃ * L) x) - T Ω_res (ω₃ * L) x) -
          T Ω_3 (-ω₃ * L) x) := fun x => by
      dsimp only [T]
      rw [sin_mul_three_eq]
      have ha : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) - ω₃ * (L / 2 - x 0) =
          Ω_1 * (x 0 + L / 2) + (-ω₃ * L) := by dsimp only [Ω_1]; ring
      have hb : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) + ω₃ * (L / 2 - x 0) =
          Ω_2 * (x 0 + L / 2) + ω₃ * L := by dsimp only [Ω_2]; ring
      have hc : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) + ω₃ * (L / 2 - x 0) =
          Ω_res * (x 0 + L / 2) + ω₃ * L := by dsimp only [Ω_res]; ring
      have hd : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) - ω₃ * (L / 2 - x 0) =
          Ω_3 * (x 0 + L / 2) + (-ω₃ * L) := by dsimp only [Ω_3]; ring
      rw [ha, hb, hc, hd]; ring
    have hi12 : IntegrableOn (fun x => T Ω_1 (-ω₃ * L) x + T Ω_2 (ω₃ * L) x)
        (boxSetND b3 L) volume := (hiT _ _).add (hiT _ _)
    have hi123 : IntegrableOn (fun x => T Ω_1 (-ω₃ * L) x + T Ω_2 (ω₃ * L) x -
        T Ω_res (ω₃ * L) x) (boxSetND b3 L) volume := hi12.sub (hiT _ _)
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      integral_sub hi123 (hiT _ _), integral_sub hi12 (hiT _ _),
      integral_add (hiT _ _) (hiT _ _)]
    have hT_int : ∀ Ω φ₀, (∫ x in boxSetND b3 L, T Ω φ₀ x) = Jf Ω φ₀ + fillerDC r * Jc Ω φ₀ :=
      fun Ω φ₀ => by
        dsimp only [T, Jf, Jc]
        rw [integral_add (integrableOn_boxSetND_of_continuousR b3 L (hc_f Ω φ₀))
          ((integrableOn_boxSetND_of_continuousR b3 L (hc_c Ω φ₀)).const_mul _),
          integral_const_mul]
    rw [hT_int, hT_int, hT_int, hT_int]
  have hω_le_aux : ∀ (s₁ s₂ : ℝ), |s₁| = 1 → |s₂| = 1 →
      |ω₁ + s₁ * ω₂ + s₂ * ω₃| ≤ (192 / 100 : ℝ) * (Real.pi * R_k / L) := by
    intro s₁ s₂ hs₁ hs₂
    have hpiL : 0 < Real.pi / L := by positivity
    have heq : ω₁ + s₁ * ω₂ + s₂ * ω₃ = (Real.pi / L) * (w1 + s₁ * w2 + s₂ * w3) := by
      rw [hω1_eq, hω2_eq, hω3_eq]; ring
    rw [heq, abs_mul, abs_of_pos hpiL]
    have htri : |w1 + s₁ * w2 + s₂ * w3| ≤ w1 + w2 + w3 := by
      have h1 := abs_add_le (w1 + s₁ * w2) (s₂ * w3)
      have h2 := abs_add_le w1 (s₁ * w2)
      rw [abs_mul, hs₁, one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)] at h2
      rw [abs_mul, hs₂, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      linarith only [h1, h2]
    calc (Real.pi / L) * |w1 + s₁ * w2 + s₂ * w3|
        ≤ (Real.pi / L) * ((192 / 100 : ℝ) * R_k) :=
          mul_le_mul_of_nonneg_left (htri.trans hwsum_le) hpiL.le
      _ = _ := by ring
  have hf1 := hfill_bd Ω_1 (-ω₃ * L) (by
    simpa [Ω_1] using hω_le_aux 1 1 (by norm_num) (by norm_num))
  have hf2 := hfill_bd Ω_2 (ω₃ * L) (by
    have h := hω_le_aux (-1) (-1) (by norm_num) (by norm_num)
    convert h using 2; dsimp only [Ω_2]; ring)
  have hfr := hfill_bd Ω_res (ω₃ * L) (by
    have h := hω_le_aux 1 (-1) (by norm_num) (by norm_num)
    convert h using 2; dsimp only [Ω_res]; ring)
  have hf3 := hfill_bd Ω_3 (-ω₃ * L) (by
    have h := hω_le_aux (-1) 1 (by norm_num) (by norm_num)
    convert h using 2; dsimp only [Ω_3]; ring)
  have hJc1 : |fillerDC r * Jc Ω_1 (-ω₃ * L)| ≤ 5 * E_ibp := by
    rw [abs_mul, abs_of_pos (fillerDC_pos r)]
    exact (mul_le_mul hfillDC_le1 (hspur_ax Ω_1 (-ω₃ * L) hΩ1_gap)
      (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hJc2 : |fillerDC r * Jc Ω_2 (ω₃ * L)| ≤ 5 * E_ibp := by
    rw [abs_mul, abs_of_pos (fillerDC_pos r)]
    exact (mul_le_mul hfillDC_le1 (hspur_ax Ω_2 (ω₃ * L) hΩ2_gap)
      (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hJc3 : |fillerDC r * Jc Ω_3 (-ω₃ * L)| ≤ 5 * E_ibp := by
    rw [abs_mul, abs_of_pos (fillerDC_pos r)]
    exact (mul_le_mul hfillDC_le1 (hspur_ax Ω_3 (-ω₃ * L) hΩ3_gap)
      (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hI_raw' : |∫ x in boxSetND b3 L, G x * H_AB x *
      Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
          Real.sin (ω₃ * (L / 2 - x 0)))| ≤ (L / 2) ^ 3 * E_lin := by
    simpa only [H_AB] using hI_raw
  rw [hsplit] at hI_raw'
  have h4 : |((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
      (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
      (Jf Ω_res (ω₃ * L) + fillerDC r * Jc Ω_res (ω₃ * L)) -
      (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L)))| ≤ 4 * (L / 2) ^ 3 * E_lin := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hI_raw'; linarith only [hI_raw']
  set I_res_AB : ℝ := Jc Ω_res (ω₃ * L)
  have hI_res_AB_bd : |fillerDC r * I_res_AB| ≤ 4 * (L / 2) ^ 3 * E_lin + 95 * E_ibp := by
    have hrew_r : fillerDC r * I_res_AB =
        ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
         (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
         Jf Ω_res (ω₃ * L) -
         (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L))) -
        ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
         (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
         (Jf Ω_res (ω₃ * L) + fillerDC r * Jc Ω_res (ω₃ * L)) -
         (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L))) := by
      dsimp only [I_res_AB]; ring
    rw [hrew_r]
    have htri := abs_sub
      ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
       (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
       Jf Ω_res (ω₃ * L) -
       (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L)))
      ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
       (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) -
       (Jf Ω_res (ω₃ * L) + fillerDC r * Jc Ω_res (ω₃ * L)) -
       (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L)))
    have htri2 := abs_sub ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
      (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L)) - Jf Ω_res (ω₃ * L))
      (Jf Ω_3 (-ω₃ * L) + fillerDC r * Jc Ω_3 (-ω₃ * L))
    have htri3 := abs_sub ((Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L)) +
      (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L))) (Jf Ω_res (ω₃ * L))
    have htri4 := abs_add_le (Jf Ω_1 (-ω₃ * L) + fillerDC r * Jc Ω_1 (-ω₃ * L))
      (Jf Ω_2 (ω₃ * L) + fillerDC r * Jc Ω_2 (ω₃ * L))
    have htri5 := abs_add_le (Jf Ω_1 (-ω₃ * L)) (fillerDC r * Jc Ω_1 (-ω₃ * L))
    have htri6 := abs_add_le (Jf Ω_2 (ω₃ * L)) (fillerDC r * Jc Ω_2 (ω₃ * L))
    have htri7 := abs_add_le (Jf Ω_3 (-ω₃ * L)) (fillerDC r * Jc Ω_3 (-ω₃ * L))
    linarith only [htri, htri2, htri3, htri4, htri5, htri6, htri7,
      hf1, hf2, hfr, hf3, hJc1, hJc2, hJc3, h4]
  rw [abs_mul, abs_of_pos (fillerDC_pos r)] at hI_res_AB_bd
  have h1 : (1 / (4 : ℝ) ^ r) * |I_res_AB| ≤ fillerDC r * |I_res_AB| :=
    mul_le_mul_of_nonneg_right (fillerDC_ge r) (abs_nonneg _)
  have h4r : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
  calc |I_res_AB| = (4 : ℝ) ^ r * ((1 / (4 : ℝ) ^ r) * |I_res_AB|) := by field_simp [h4r.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans hI_res_AB_bd) h4r.le

/-- Steps 2–4 (transverse `j = 2, 1` isolation + axial frequency shift) for even-`m` resonance. -/
private lemma even_prop_transverse_shift_step {L k M_G M_dG E_lin : ℝ} (hL : 0 < L)
    (hMG_nn : 0 ≤ M_G) (hMdG_nn : 0 ≤ M_dG)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi) {r N₀ P Q A₁ A₂ A₃ B₁ B₂ B₃ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃)
    (hAP : (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) = (P : ℝ))
    (hBQ : (B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) = -(Q : ℝ))
    (hres :
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)| ≤
      80 / Real.sqrt (k * L / Real.pi))
    (hA_g1 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)|)
    (hA_g2 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)|)
    (hA_g3 : 4 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)|)
    (hB_g1 : (50 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)|)
    (hB_g2 : (50 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)|)
    (hB_g3 : (50 / 100 : ℝ) * (k * L / Real.pi) ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)|)
    {G : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG)
    (hI_res_bd :
      let R_k := k * L / Real.pi
      let ω₁ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
      let ω₂ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
      let ω₃ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
      let H_A : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
      let H_B : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)
      let E_ibp := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
      |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
        Real.sin ((ω₁ + ω₂ - ω₃) * (x 0 + L / 2) + ω₃ * L)| ≤
        (4 : ℝ) ^ r * (4 * (L / 2) ^ 3 * E_lin + 95 * E_ibp)) :
    let R_k := k * L / Real.pi
    let w3 := Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)
    let S_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
      Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)
    let C_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
      Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) *
      Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)
    let E_freq : ℝ := (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
      80 * Real.pi * L ^ 3 * M_G) / Real.sqrt R_k
    |S_tgt * Real.cos (Real.pi * w3) + C_tgt * Real.sin (Real.pi * w3)| ≤
      (64 * (4 : ℝ) ^ r * (L / 2) ^ 3) * E_lin + (64 * (4 : ℝ) ^ r) * E_freq := by
  intro R_k w3 S_tgt C_tgt E_freq
  have ⟨_, hsq_le, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := Real.sqrt_pos.mpr hRk_pos
  set ω₁ : ℝ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
  set ω₂ : ℝ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
  set ω₃ : ℝ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
  set Ω_res : ℝ := ω₁ + ω₂ - ω₃
  have hω1_eq := wgPropFreq_eq_scaled hL (k := k) hA1 hB1
  have hω2_eq := wgPropFreq_eq_scaled hL (k := k) hA2 hB2
  have hω3_eq := wgPropFreq_eq_scaled hL (k := k) hA3 hB3
  have hω3L : ω₃ * L = Real.pi * w3 := by
    dsimp only [ω₃, w3]; rw [hω3_eq]; field_simp [hL.ne']; congr 1
    dsimp only [R_k]; field_simp [Real.pi_ne_zero]
  set H_A : R3 → ℝ := fun x =>
    Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
  set H_B : R3 → ℝ := fun x =>
    Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L)
  set H_ax : R3 → ℝ := fun x => Real.sin (Ω_res * (x 0 + L / 2) + ω₃ * L)
  have hHA_c : Continuous H_A := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 1 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact ((hc _).mul (hc _)).mul (hc _)
  have hHA_b : ∀ x : R3, |H_A x| ≤ 1 := fun x => by
    dsimp only [H_A]; rw [abs_mul, abs_mul]
    calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (Real.abs_sin_le_one _)
            (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
            (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hHax_c : Continuous H_ax := Real.continuous_sin.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
      continuous_const)).add continuous_const)
  have hHax_b : ∀ x : R3, |H_ax x| ≤ 1 := fun x => Real.abs_sin_le_one _
  set E_ibp : ℝ := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
  have hEibp_nn : 0 ≤ E_ibp := by positivity
  set I_res_AB : ℝ := ∫ x in boxSetND b3 L, G x * (H_A x * H_B x) * H_ax x
  -- Step 2: Expand H_B (j = 2)
  set I_res_AQ : ℝ := ∫ x in boxSetND b3 L, G x * H_A x * H_ax x *
    Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have hI_AQ : |I_res_AQ| ≤ 4 * |I_res_AB| + 6 * E_ibp := by
    have hB_exp : ∀ x : R3,
        H_B x = (1 / 4 : ℝ) * (Real.sin (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) *
            (x 2 + L / 2) / L) +
          Real.sin (Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) * (x 2 + L / 2) / L) -
          Real.sin (Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) * (x 2 + L / 2) / L) +
          Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) := fun x => by
      dsimp only [H_B]; rw [sin_mul_three_eq]
      have h1 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L -
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h2 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L +
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h3 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L +
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h4 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L -
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L = -(Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
        linear_combination (Real.pi * (x 2 + L / 2) / L) * hBQ
      rw [h1, h2, h3, h4, Real.sin_neg]; ring
    have hH2_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (H_A (boxPoint b3 2 t y) * H_ax (boxPoint b3 2 t y)) =
        (H_A (boxPoint b3 2 0 y) * H_ax (boxPoint b3 2 0 y)) := fun y t => by
      have h0 : ∀ s : ℝ, (boxPoint b3 2 s y) (0 : Fin 3) = y 0 := fun s => by
        have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
        rw [← sl_inner_b3, ← h20, boxPoint_inner_succAbove]
      have h1 : ∀ s : ℝ, (boxPoint b3 2 s y) (1 : Fin 3) = y 1 := fun s => by
        have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
        rw [← sl_inner_b3, ← h21, boxPoint_inner_succAbove]
      dsimp only [H_A, H_ax]; rw [h0 t, h0 0, h1 t, h1 0]
    let JB : ℝ → ℝ := fun c => ∫ x in boxSetND b3 L, G x * (H_A x * H_ax x) *
      Real.sin (Real.pi * c * (x 2 + L / 2) / L)
    have hspur_B : ∀ c : ℝ, (50 / 100 : ℝ) * R_k ≤ |c| → |JB c| ≤ 2 * E_ibp := fun c hc => by
      dsimp only [JB]
      have hΩ_eq : ∀ x : R3, Real.pi * c * (x 2 + L / 2) / L =
          (Real.pi * c / L) * (x 2 + L / 2) + 0 := fun x => by ring
      simp_rw [hΩ_eq]
      have hgap : (1 / 2 : ℝ) * (Real.pi * Real.sqrt R_k / L) ≤ |Real.pi * c / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
        have : (50 / 100 : ℝ) * Real.sqrt R_k ≤ |c| := by linarith only [hc, hsq_le, hRk]
        calc (1 / 2 : ℝ) * (Real.pi * Real.sqrt R_k / L)
            = Real.pi * ((50 / 100 : ℝ) * Real.sqrt R_k) / L := by ring
          _ ≤ Real.pi * |c| / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this Real.pi_pos.le) hL.le
      have hne : Real.pi * c / L ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hgap
        have : (0 : ℝ) < (1 / 2 : ℝ) * (Real.pi * Real.sqrt R_k / L) := by positivity
        linarith only [this, hgap]
      have h1 := abs_boxIntegral_mul_sin_coord_le hL hMG_nn hMdG_nn zero_le_one hne 2
        hG_cd1 (hHA_c.mul hHax_c) hH2_indep
        (fun x _ => by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact (mul_le_mul (hHA_b x) (hHax_b x) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1))
        hG_b (hdG_b 2) (φ := 0)
      refine h1.trans ?_
      calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Real.pi * c / L|
          ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((1 / 2 : ℝ) * (Real.pi * Real.sqrt R_k / L)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hgap
        _ = 2 * E_ibp := by
            dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hB_split : I_res_AB = (1 / 4 : ℝ) *
        (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) + JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) -
         JB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) + I_res_AQ) := by
      let fB : ℝ → R3 → ℝ := fun c x => G x * (H_A x * H_ax x) *
        Real.sin (Real.pi * c * (x 2 + L / 2) / L)
      have hi : ∀ c : ℝ, IntegrableOn (fB c) (boxSetND b3 L) volume := fun c =>
        integrableOn_boxSetND_of_continuousR b3 L ((hG_cd1.continuous.mul (hHA_c.mul hHax_c)).mul
          (Real.continuous_sin.comp ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
              continuous_const)).div_const L)))
      have hpt : ∀ x : R3, G x * (H_A x * H_B x) * H_ax x =
          (1 / 4 : ℝ) * (((fB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) x +
            fB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) x) - fB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) x) +
            fB (Q : ℝ) x) := fun x => by
        dsimp only [fB]; rw [hB_exp x]; ring
      have hi12 : IntegrableOn (fun x => fB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) x +
          fB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) x) (boxSetND b3 L) volume := (hi _).add (hi _)
      have hi123 : IntegrableOn (fun x => fB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) x +
          fB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) x - fB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)) x)
          (boxSetND b3 L) volume := hi12.sub (hi _)
      dsimp only [I_res_AB]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_add hi123 (hi _), integral_sub hi12 (hi _), integral_add (hi _) (hi _)]
      have hQeq : (∫ x in boxSetND b3 L, fB (Q : ℝ) x) = I_res_AQ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [fB]; ring)
      rw [hQeq]
    have hb1 := hspur_B _ hB_g2; have hb2 := hspur_B _ hB_g3; have hb3 := hspur_B _ hB_g1
    have hrew : I_res_AQ = 4 * I_res_AB -
        (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) + JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) -
         JB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ))) := by linarith only [hB_split]
    rw [hrew]
    have h1 := abs_sub (4 * I_res_AB)
      (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) + JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)) -
       JB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have h2 := abs_sub (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)) + JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)))
      (JB ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ)))
    have h3 := abs_add_le (JB ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ)))
      (JB ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ)))
    linarith only [h1, h2, h3, hb1, hb2, hb3]
  -- Step 3: Expand H_A (j = 1)
  set H_Q : R3 → ℝ := fun x => Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have hHQ_c : Continuous H_Q := Real.continuous_sin.comp ((continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)
  have hHQ_b : ∀ x : R3, |H_Q x| ≤ 1 := fun x => Real.abs_sin_le_one _
  set I_res_PQ : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) * H_Q x * H_ax x
  have hI_PQ : |I_res_PQ| ≤ 4 * |I_res_AQ| + E_ibp := by
    have hA_exp : ∀ x : R3,
        H_A x = (1 / 4 : ℝ) * (Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) +
          Real.sin (Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) * (x 1 + L / 2) / L) -
          Real.sin (Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) * (x 1 + L / 2) / L) -
          Real.sin (Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)) * (x 1 + L / 2) / L)) := fun x => by
      dsimp only [H_A]; rw [sin_mul_three_eq]
      have h1 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L -
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L = Real.pi * (P : ℝ) * (x 1 + L / 2) / L := by
        linear_combination (Real.pi * (x 1 + L / 2) / L) * hAP
      have h2 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L +
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h3 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L +
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h4 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L -
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)) * (x 1 + L / 2) / L := by ring
      rw [h1, h2, h3, h4]
    have hH1_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (H_Q (boxPoint b3 1 t y) * H_ax (boxPoint b3 1 t y)) =
        (H_Q (boxPoint b3 1 0 y) * H_ax (boxPoint b3 1 0 y)) := fun y t => by
      have h0 : ∀ s : ℝ, (boxPoint b3 1 s y) (0 : Fin 3) = y 0 := fun s => by
        have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
        rw [← sl_inner_b3, ← h10, boxPoint_inner_succAbove]
      have h2 : ∀ s : ℝ, (boxPoint b3 1 s y) (2 : Fin 3) = y 1 := fun s => by
        have h12 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
        rw [← sl_inner_b3, ← h12, boxPoint_inner_succAbove]
      dsimp only [H_Q, H_ax]; rw [h0 t, h0 0, h2 t, h2 0]
    let JA : ℝ → ℝ := fun c => ∫ x in boxSetND b3 L, G x * (H_Q x * H_ax x) *
      Real.sin (Real.pi * c * (x 1 + L / 2) / L)
    have hspur_A : ∀ c : ℝ, 4 * Real.sqrt R_k ≤ |c| → |JA c| ≤ (1 / 4 : ℝ) * E_ibp :=
      fun c hc => by
        dsimp only [JA]
        have hΩ_eq : ∀ x : R3, Real.pi * c * (x 1 + L / 2) / L =
            (Real.pi * c / L) * (x 1 + L / 2) + 0 := fun x => by ring
        simp_rw [hΩ_eq]
        have hgap : 4 * (Real.pi * Real.sqrt R_k / L) ≤ |Real.pi * c / L| := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
          calc 4 * (Real.pi * Real.sqrt R_k / L) = Real.pi * (4 * Real.sqrt R_k) / L := by ring
            _ ≤ Real.pi * |c| / L :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc Real.pi_pos.le) hL.le
        have hne : Real.pi * c / L ≠ 0 := by
          intro hz; rw [hz, abs_zero] at hgap
          have : (0 : ℝ) < 4 * (Real.pi * Real.sqrt R_k / L) := by positivity
          linarith only [this, hgap]
        have h1 := abs_boxIntegral_mul_sin_coord_le hL hMG_nn hMdG_nn zero_le_one hne 1
          hG_cd1 (hHQ_c.mul hHax_c) hH1_indep
          (fun x _ => by
            dsimp only [Pi.mul_apply]; rw [abs_mul]
            exact (mul_le_mul (hHQ_b x) (hHax_b x) (abs_nonneg _)
              zero_le_one).trans_eq (one_mul 1))
          hG_b (hdG_b 1) (φ := 0)
        refine h1.trans ?_
        calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Real.pi * c / L|
            ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / (4 * (Real.pi * Real.sqrt R_k / L)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hgap
          _ = (1 / 4 : ℝ) * E_ibp := by
              dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hA_split : I_res_AQ = (1 / 4 : ℝ) *
        (I_res_PQ + JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) -
         JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) - JA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ))) := by
      let fA : ℝ → R3 → ℝ := fun c x => G x * (H_Q x * H_ax x) *
        Real.sin (Real.pi * c * (x 1 + L / 2) / L)
      have hi : ∀ c : ℝ, IntegrableOn (fA c) (boxSetND b3 L) volume := fun c =>
        integrableOn_boxSetND_of_continuousR b3 L ((hG_cd1.continuous.mul (hHQ_c.mul hHax_c)).mul
          (Real.continuous_sin.comp ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
              continuous_const)).div_const L)))
      have hpt : ∀ x : R3, G x * H_A x * H_ax x * H_Q x =
          (1 / 4 : ℝ) * (((fA (P : ℝ) x + fA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) x) -
            fA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) x) - fA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)) x) :=
        fun x => by dsimp only [fA]; rw [hA_exp x]; ring
      have hi12 : IntegrableOn (fun x => fA (P : ℝ) x + fA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) x)
          (boxSetND b3 L) volume := (hi _).add (hi _)
      have hi123 : IntegrableOn (fun x => fA (P : ℝ) x + fA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) x -
          fA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) x) (boxSetND b3 L) volume := hi12.sub (hi _)
      dsimp only [I_res_AQ]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_sub hi123 (hi _), integral_sub hi12 (hi _), integral_add (hi _) (hi _)]
      have hPeq : (∫ x in boxSetND b3 L, fA (P : ℝ) x) = I_res_PQ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [fA]; ring)
      rw [hPeq]
    have ha1 := hspur_A _ hA_g2; have ha2 := hspur_A _ hA_g1; have ha3 := hspur_A _ hA_g3
    have hrew : I_res_PQ = 4 * I_res_AQ -
        (JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) - JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) -
         JA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ))) := by linarith only [hA_split]
    rw [hrew]
    have h1 := abs_sub (4 * I_res_AQ)
      (JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) - JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)) -
       JA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have h2 := abs_sub (JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)) - JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)))
      (JA ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ)))
    have h3 := abs_sub (JA ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ)))
      (JA ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ)))
    linarith only [h1, h2, h3, ha1, ha2, ha3, hEibp_nn]
  -- Step 4: Frequency perturbation Ω_res -> π N₀ / L
  set H_PQ : R3 → ℝ := fun x =>
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) * H_Q x
  have hHPQ_c : Continuous H_PQ :=
    (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      hHQ_c
  have hHPQ_b : ∀ x : R3, |H_PQ x| ≤ 1 := fun x => by
    dsimp only [H_PQ]; rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (hHQ_b x) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hshift := abs_boxIntegral_trig_freq_shift_sin_le hL hMG_nn zero_le_one
    hG_cd1.continuous hHPQ_c hG_b (fun x _ => hHPQ_b x)
    (Ω := Ω_res) (Ω₀ := Real.pi * (N₀ : ℝ) / L) (φ := ω₃ * L)
  have hΩ_diff : |Ω_res - Real.pi * (N₀ : ℝ) / L| ≤ 80 * Real.pi / (L * Real.sqrt R_k) := by
    have heq : Ω_res - Real.pi * (N₀ : ℝ) / L =
        (Real.pi / L) * (Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
          Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
          Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) - (N₀ : ℝ)) := by
      dsimp only [Ω_res, ω₁, ω₂, ω₃]; rw [hω1_eq, hω2_eq, hω3_eq]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
    calc (Real.pi / L) * _ ≤ (Real.pi / L) * (80 / Real.sqrt R_k) :=
          mul_le_mul_of_nonneg_left hres (by positivity)
      _ = 80 * Real.pi / (L * Real.sqrt R_k) := by ring
  have hshift_bd : |I_res_PQ - (S_tgt * Real.cos (Real.pi * w3) +
      C_tgt * Real.sin (Real.pi * w3))| ≤ 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by
    have hI_eq : (∫ x in boxSetND b3 L, G x * H_PQ x *
        Real.sin (Ω_res * (x 0 + L / 2) + ω₃ * L)) = I_res_PQ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [H_PQ, H_ax]; ring)
    have hT_eq : (∫ x in boxSetND b3 L, G x * H_PQ x *
        Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + ω₃ * L)) =
        S_tgt * Real.cos (Real.pi * w3) + C_tgt * Real.sin (Real.pi * w3) := by
      have hcS : Continuous (fun x : R3 => G x * H_PQ x *
          Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) :=
        (hG_cd1.continuous.mul hHPQ_c).mul (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
            continuous_const)).div_const L))
      have hcC : Continuous (fun x : R3 => G x * H_PQ x *
          Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) :=
        (hG_cd1.continuous.mul hHPQ_c).mul (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
            continuous_const)).div_const L))
      have hpt : ∀ x : R3, G x * H_PQ x *
          Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + ω₃ * L) =
          (G x * H_PQ x * Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
            Real.cos (Real.pi * w3) +
          (G x * H_PQ x * Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) *
            Real.sin (Real.pi * w3) := fun x => by
        rw [hω3L, Real.sin_add]
        have harg : (Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) =
            Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L := by ring
        rw [harg]; ring
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
        integral_add ((integrableOn_boxSetND_of_continuousR b3 L hcS).mul_const _)
          ((integrableOn_boxSetND_of_continuousR b3 L hcC).mul_const _),
        integral_mul_const, integral_mul_const]
      have hSe : (∫ x in boxSetND b3 L, G x * H_PQ x *
          Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) = S_tgt :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [H_PQ, H_Q]; ring)
      have hCe : (∫ x in boxSetND b3 L, G x * H_PQ x *
          Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)) = C_tgt :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [H_PQ, H_Q]; ring)
      rw [hSe, hCe]
    rw [hI_eq, hT_eq] at hshift
    refine hshift.trans ?_
    calc L ^ 4 * M_G * 1 * |Ω_res - Real.pi * (N₀ : ℝ) / L|
        ≤ L ^ 4 * M_G * 1 * (80 * Real.pi / (L * Real.sqrt R_k)) :=
          mul_le_mul_of_nonneg_left hΩ_diff (by positivity)
      _ = 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by field_simp [hL.ne']
  have h4r_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have htri := abs_sub I_res_PQ (I_res_PQ - (S_tgt * Real.cos (Real.pi * w3) +
    C_tgt * Real.sin (Real.pi * w3)))
  rw [sub_sub_cancel] at htri
  have hEfreq_eq : E_freq = 200 * E_ibp + 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by
    dsimp only [E_freq, E_ibp]; field_simp [Real.pi_ne_zero, hsq_pos.ne']
  rw [hEfreq_eq]
  have hE_ibp_comb : 16 * ((4 : ℝ) ^ r * (95 * E_ibp)) + 25 * E_ibp ≤
      64 * (4 : ℝ) ^ r * (200 * E_ibp) := by nlinarith only [h4r_ge1, hEibp_nn]
  have hshift_comb : 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k ≤
      64 * (4 : ℝ) ^ r * (80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k) := by
    have : 0 ≤ 80 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by positivity
    nlinarith only [h4r_ge1, this]
  linarith only [htri, hI_PQ, hI_AQ, hI_res_bd, hshift_bd, hE_ibp_comb, hshift_comb]

/-- **Even-`m` (`m = 2 + 2r`) Propagating Low-Mode `dirSineCoeff` Stability Bound:**
Recovers `|dirSineCoeff L (dfhFillerWeight L r * (a_m - b_m)) ![n₀, p, q]|` up to
`O((1 + k)^{2m + 1} δ^{1/(m+1)}) + O(1 / √R_k)` for all `n₀, p, q < ⌊R_k^{1/5}⌋`!
When `m = 2` (`r = 0`), `dfhFillerWeight L 0 = 1` (**100% unweighted!**). -/
lemma dirSineCoeff_even_prop_bound
    {L M_a M_d k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {N r : ℕ} (hmN : 2 + 2 * r ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (ha_cd1 : ContDiff ℝ 1 (a (2 + 2 * r))) (hb_cd1 : ContDiff ℝ 1 (b (2 + 2 * r)))
    (ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a (2 + 2 * r)) x| ≤ M_d)
    (hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b (2 + 2 * r)) x| ≤ M_d)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < 2 + 2 * r → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {n₀ p q : ℕ}
    (hn₀ : ((n₀ : ℝ) + 1) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hp : ((p : ℝ) + 1) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hq : ((q : ℝ) + 1) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5)) :
    let m := 2 + 2 * r
    let R_k := k * L / Real.pi
    let G : R3 → ℝ := fun x => (a m x - b m x) * dfhFillerWeight L r x
    let M_G : ℝ := 2 * M_a * (2 / L) ^ (2 * r)
    let M_dG : ℝ := (2 * M_d + 4 * (r : ℝ) * (Real.pi / L) * M_a) * (2 / L) ^ (2 * r)
    |dirSineCoeff L G ![n₀, p, q]| ≤
      (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ)) *
        dfhPropLinConst L M_a N m * (1 + k) ^ (2 * m + 1) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) +
      (256 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
        ((200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
          80 * Real.pi * L ^ 3 * M_G)) / Real.sqrt R_k := by
  intro m R_k G M_G M_dG
  have hG_cd1 : ContDiff ℝ 1 G :=
    (ha_cd1.sub hb_cd1).mul ((dfhFillerWeight_contDiff L r).of_le (by norm_num))
  have hMG_nn : 0 ≤ M_G := by positivity
  have hMdG_nn : 0 ≤ M_dG := by positivity
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G := fun x hx => by
    dsimp only [G, M_G]; rw [abs_mul]
    have hab : |a m x - b m x| ≤ 2 * M_a := by
      have h1 := ha_b m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩) x hx
      have h2 := hb_b m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩) x hx
      exact (abs_sub _ _).trans (by linarith)
    exact mul_le_mul hab (abs_dfhFillerWeight_le hL r x) (abs_nonneg _) (by positivity)
  have hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG := fun j x hx => by
    dsimp only [G, M_dG]
    rw [dirDerivR_mul_real (ha_cd1.sub hb_cd1)
      ((dfhFillerWeight_contDiff L r).of_le (by norm_num))]
    have hab : |a m x - b m x| ≤ 2 * M_a := by
      have h1 := ha_b m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩) x hx
      have h2 := hb_b m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩) x hx
      exact (abs_sub _ _).trans (by linarith)
    have hdab : |dirDerivR b3 j (fun y => a m y - b m y) x| ≤ 2 * M_d := by
      have hsub : dirDerivR b3 j (fun y => a m y - b m y) x =
          dirDerivR b3 j (a m) x - dirDerivR b3 j (b m) x := by
        unfold dirDerivR
        have hfd := (ha_cd1.differentiable (by norm_num) x).hasFDerivAt.fun_sub
          (hb_cd1.differentiable (by norm_num) x).hasFDerivAt
        rw [hfd.fderiv]; rfl
      rw [hsub]; exact (abs_sub _ _).trans (by linarith [ha_db j x hx, hb_db j x hx])
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hdab (abs_dfhFillerWeight_le hL r x) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hab (abs_dirDerivR_dfhFillerWeight_le hL r j x)
      (abs_nonneg _) (by positivity)
    linarith only [h1, h2]
  have hprop00 : wgTransFreq L 0 0 ^ 2 ≤ k ^ 2 := by
    refine wgTransFreq_sq_le_of_scaled hL (A := 1) (B := 1) le_rfl le_rfl ?_
    norm_num; nlinarith only [hRk]
  have hω₀_ge : (99 / 100 : ℝ) * (Real.pi * R_k / L) ≤ wgPropFreq L k 0 0 := by
    have heq := wgPropFreq_eq_scaled hL (k := k) (A := 1) (B := 1) le_rfl le_rfl
    simp only [Nat.sub_self, Nat.cast_one, one_pow] at heq
    rw [heq]
    have h1 : (99 / 100 : ℝ) * R_k ≤ Real.sqrt (R_k ^ 2 - 1 - 1) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (99 / 100 : ℝ) * R_k)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hRk])
    calc (99 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((99 / 100 : ℝ) * R_k) := by ring
      _ ≤ (Real.pi / L) * Real.sqrt (R_k ^ 2 - 1 - 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  set N₀ : ℕ := n₀ + 1
  set P : ℕ := p + 1
  set Q : ℕ := q + 1
  set S_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)
  set C_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) *
    Real.cos (Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L)
  set M_f : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
  set A₃ : ℕ := 18 * M_f - P
  let B₃ : Fin 2 → ℕ := fun ph => Nat.floor ((34 / 100 : ℝ) * R_k) + ph.1
  let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
  set E_lin : ℝ := dfhPropLinConst L M_a N m * (1 + k) ^ (2 * m + 1) *
    δ ^ ((1 : ℝ) / ((m : ℝ) + 1))
  set E_freq : ℝ := (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
    80 * Real.pi * L ^ 3 * M_G) / Real.sqrt R_k
  have hphase : ∀ ph : Fin 2,
      |S_tgt * Real.cos (Real.pi * w A₃ (B₃ ph)) +
       C_tgt * Real.sin (Real.pi * w A₃ (B₃ ph))| ≤
      (64 * (4 : ℝ) ^ r * (L / 2) ^ 3) * E_lin + (64 * (4 : ℝ) ^ r) * E_freq := fun ph => by
    obtain ⟨A₁, A₂, B₁, B₂, hA1, hA2, hA3, hB1, hB2, hB3,
      hAP, hBQ, hsq1, hsq2, hsq3, hw1_lo, hw2_lo, hw3_lo, _,
      hres, hwsum_le, hax2, hax3, hA_g1, hA_g2, hA_g3, hB_g1, hB_g2, hB_g3⟩ :=
      even_prop_exists_triple hRk (N₀ := N₀) (P := P) (Q := Q)
        (by omega) (by omega) (by omega)
        (by exact_mod_cast hn₀) (by exact_mod_cast hp) (by exact_mod_cast hq) ph
    let n₁ : Fin m → ℕ := fun i => if i.1 = 0 then A₁ - 1 else if i.1 = 1 then A₂ - 1 else 0
    let n₂ : Fin m → ℕ := fun i => if i.1 = 0 then B₁ - 1 else if i.1 = 1 then B₂ - 1 else 0
    have hprop_f : ∀ i : Fin m, wgTransFreq L (n₁ i) (n₂ i) ^ 2 ≤ k ^ 2 := fun i => by
      dsimp only [n₁, n₂]; split_ifs
      · exact wgTransFreq_sq_le_of_scaled hL hA1 hB1 hsq1
      · exact wgTransFreq_sq_le_of_scaled hL hA2 hB2 hsq2
      · exact hprop00
    have hDtN_bd := dfHelm_multilinear_prop_bound hL hk hMa hδ_pos hδ_le1 (by omega : 2 ≤ m)
      hmN ha_c hb_c ha_b hb_b hagree hDtN hprop_f
      (wgTransFreq_sq_le_of_scaled hL hA3 hB3 hsq3)
    have hI_raw :
        let H_A : R3 → ℝ := fun x =>
          Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)
        let H_B : R3 → ℝ := fun x =>
          Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₃ ph : ℝ) * (x 2 + L / 2) / L)
        |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
          Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
          (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
           Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
           Real.sin (wgPropFreq L k (A₃ - 1) (B₃ ph - 1) * (L / 2 - x 0)))| ≤
        (L / 2) ^ 3 * E_lin := by
      intro H_A H_B
      have hprod_eq : ∀ x : R3,
          (a m x - b m x) * botFaceHelmProp L k (A₃ - 1) (B₃ ph - 1) x *
            ∏ i : Fin m, topFaceHelmProp L k (n₁ i) (n₂ i) x =
          (2 / L) ^ 3 * (G x * (H_A x * H_B x) *
            Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
            (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₃ - 1) (B₃ ph - 1) * (L / 2 - x 0)))) := fun x => by
        have hfin_prod : ∏ i : Fin m, topFaceHelmProp L k (n₁ i) (n₂ i) x =
            topFaceHelmProp L k (A₁ - 1) (B₁ - 1) x * topFaceHelmProp L k (A₂ - 1) (B₂ - 1) x *
            topFaceHelmProp L k 0 0 x ^ (2 * r) := by
          let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
          have h01 : i0 ≠ i1 := fun h => absurd (congrArg Fin.val h) (by norm_num)
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
          have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
            Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _ hi1_mem]
          have h0v : topFaceHelmProp L k (n₁ i0) (n₂ i0) x =
              topFaceHelmProp L k (A₁ - 1) (B₁ - 1) x := by simp [n₁, n₂, i0]
          have h1v : topFaceHelmProp L k (n₁ i1) (n₂ i1) x =
              topFaceHelmProp L k (A₂ - 1) (B₂ - 1) x := by simp [n₁, n₂, i1]
          have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1,
              topFaceHelmProp L k (n₁ i) (n₂ i) x = topFaceHelmProp L k 0 0 x ^ (2 * r) := by
            have hpc : ∏ i ∈ (Finset.univ.erase i0).erase i1,
                topFaceHelmProp L k (n₁ i) (n₂ i) x =
                ∏ _i ∈ (Finset.univ.erase i0).erase i1, topFaceHelmProp L k 0 0 x :=
              Finset.prod_congr rfl fun i hi => by
                have hv1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                have hv0 : i.1 ≠ 0 :=
                  fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
                simp only [n₁, n₂, hv0, hv1, ↓reduceIte]
            rw [hpc, Finset.prod_const]
            have hcard : ((Finset.univ.erase i0).erase i1).card = 2 * r := by
              rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
                Finset.card_univ, Fintype.card_fin]; omega
            rw [hcard]
          rw [h0v, h1v, hrest]; ring
        rw [hfin_prod]; unfold topFaceHelmProp botFaceHelmProp
        have h00_pow : (Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) * dirSine1D L 0 (x 1) *
            dirSine1D L 0 (x 2)) ^ (2 * r) =
            Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) * dfhFillerWeight L r x := by
          unfold dfhFillerWeight; rw [mul_assoc, mul_pow]
        rw [h00_pow]
        have hds : ∀ (A : ℕ), 1 ≤ A → ∀ t : ℝ, dirSine1D L (A - 1) t =
            Real.sqrt (2 / L) * Real.sin (Real.pi * (A : ℝ) * (t + L / 2) / L) := fun A hA t => by
          unfold dirSine1D
          have : ((A - 1 : ℕ) : ℝ) + 1 = (A : ℝ) := by exact_mod_cast (by omega : A - 1 + 1 = A)
          rw [this]
        rw [hds A₁ hA1, hds A₂ hA2, hds A₃ hA3, hds B₁ hB1, hds B₂ hB2, hds (B₃ ph) hB3]
        have hsq6 : Real.sqrt (2 / L) ^ 6 = (2 / L) ^ 3 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
        dsimp only [G, H_A, H_B]
        calc _ = Real.sqrt (2 / L) ^ 6 * (((a m x - b m x) * dfhFillerWeight L r x) *
                ((Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
                  Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
                  Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L)) *
                 (Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
                  Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
                  Real.sin (Real.pi * (B₃ ph : ℝ) * (x 2 + L / 2) / L))) *
                Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
                (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
                 Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
                 Real.sin (wgPropFreq L k (A₃ - 1) (B₃ ph - 1) * (L / 2 - x 0)))) := by ring
          _ = _ := by rw [hsq6]
      have hrew : (∫ x in boxSetND b3 L, (a m x - b m x) *
            botFaceHelmProp L k (A₃ - 1) (B₃ ph - 1) x *
            ∏ i : Fin m, topFaceHelmProp L k (n₁ i) (n₂ i) x) =
          (2 / L) ^ 3 * ∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
            Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
            (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₃ - 1) (B₃ ph - 1) * (L / 2 - x 0))) := by
        rw [← integral_const_mul]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hprod_eq)
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / L) ^ 3)] at hDtN_bd
      have hinv : (L / 2) ^ 3 * (2 / L) ^ 3 = 1 := by field_simp [hL.ne']
      calc _ = (L / 2) ^ 3 * ((2 / L) ^ 3 * _) := by rw [← mul_assoc, hinv, one_mul]
        _ ≤ (L / 2) ^ 3 * E_lin := mul_le_mul_of_nonneg_left hDtN_bd (by positivity)
    have hax := even_prop_axial_step hL hMG_nn hMdG_nn hRk hG_cd1 hG_b (hdG_b 0)
      hA1 hA2 hA3 hB1 hB2 hB3 hω₀_ge hw1_lo hw2_lo hw3_lo hwsum_le hax2 hax3 hI_raw
    exact even_prop_transverse_shift_step hL hMG_nn hMdG_nn hRk
      hA1 hA2 hA3 hB1 hB2 hB3 hAP hBQ hres hA_g1 hA_g2 hA_g3 hB_g1 hB_g2 hB_g3
      hG_cd1 hG_b hdG_b hax
  have hdet := even_prop_phase_det hRk (P := P) (by exact_mod_cast hp)
  have hdet' : (1 : ℝ) / 2 ≤
      |Real.sin (Real.pi * w A₃ (B₃ 1) - Real.pi * w A₃ (B₃ 0))| := by
    have hB1 : B₃ 1 = B₃ 0 + 1 := by simp [B₃]
    have hneg : Real.pi * w A₃ (B₃ 1) - Real.pi * w A₃ (B₃ 0) =
        -(Real.pi * (w A₃ (B₃ 0) - w A₃ (B₃ 0 + 1))) := by rw [hB1]; ring
    rw [hneg, Real.sin_neg, abs_neg]; exact hdet
  have hS_bd := abs_le_of_phase_sin_pair
    (by have := dfhPropLinConst_nonneg hL hMa N m
        have := hk.1.le
        have := Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / ((m : ℝ) + 1))
        positivity)
    hdet' (hphase 0) (hphase 1)
  have hcoeff_eq : dirSineCoeff L G ![n₀, p, q] = (2 / L) ^ (3 / 2 : ℝ) * S_tgt := by
    unfold dirSineCoeff dirSine3D dirSine1D; dsimp only [S_tgt]
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hsq3 : Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) =
        (2 / L) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 / L),
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2 / L)]; norm_num
    have hN0c : (N₀ : ℝ) = (n₀ : ℝ) + 1 := by dsimp only [N₀]; push_cast; ring
    have hPc : (P : ℝ) = (p : ℝ) + 1 := by dsimp only [P]; push_cast; ring
    have hQc : (Q : ℝ) = (q : ℝ) + 1 := by dsimp only [Q]; push_cast; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hN0c, hPc, hQc, ← hsq3]; ring
  rw [hcoeff_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 / L) _)]
  have hpow_cancel : (2 / L) ^ (3 / 2 : ℝ) * (L / 2) ^ 3 = (L / 2) ^ (3 / 2 : ℝ) := by
    have hinv : (2 / L) = (L / 2)⁻¹ := by field_simp [hL.ne']
    rw [hinv, Real.inv_rpow (by positivity : (0 : ℝ) ≤ L / 2),
      ← Real.rpow_natCast (L / 2) 3, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ L / 2),
      ← Real.rpow_add (by positivity : (0 : ℝ) < L / 2)]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hS_bd
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / L) (3 / 2 : ℝ))
  refine hmul.trans_eq ?_
  calc (2 / L) ^ (3 / 2 : ℝ) * (4 * ((64 * (4 : ℝ) ^ r * (L / 2) ^ 3) * E_lin +
          (64 * (4 : ℝ) ^ r) * E_freq))
      = 256 * (4 : ℝ) ^ r * ((2 / L) ^ (3 / 2 : ℝ) * (L / 2) ^ 3) * E_lin +
        256 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ) * E_freq := by ring
    _ = _ := by rw [hpow_cancel]; dsimp only [E_lin, E_freq]; ring

/-! #### Section 4B: Odd `m = 3 + 2r` Propagating Resonance (`neuCosCoeff`, Cubic Kerr) -/

/-- Fast definitional 8-tuple lookup on `Fin 8` (avoids `Matrix.cons_val_*` expansion). -/
private def fin8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : Fin 8 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6
  | ⟨7, _⟩ => a7

/-- Helper box bounds for all `(B0, t)` in the odd-`m` coarse/fine search box. -/
private lemma odd_prop_box_bounds {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {P Q M A₀ A₃ A₄ B₃ B₄ B0_lo B0_hi B0 t : ℕ}
    (hM_R : (M : ℝ) ≤ R_k / 800)
    (hA0_ge : (25 / 100 : ℝ) * R_k - 1 < (A₀ : ℝ))
    (hA0_le : (A₀ : ℝ) ≤ (25 / 100 : ℝ) * R_k)
    (hA3_c : (A₃ : ℝ) = 2 * (A₀ : ℝ) + 14 * (M : ℝ) + (A₄ : ℝ) - (P : ℝ))
    (hB3_c : (B₃ : ℝ) = (B₄ : ℝ) + 4 * (M : ℝ) + (Q : ℝ))
    (hB0lo_ge : (90 / 100 : ℝ) * R_k - 1 < (B0_lo : ℝ))
    (hB0hi_le : (B0_hi : ℝ) ≤ (945 / 1000 : ℝ) * R_k)
    (hBl : B0_lo ≤ B0) (hBh : B0 ≤ B0_hi) (ht : t ≤ 4 * M) :
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    let A1 := A₀ + 2 * M + t
    let A2 := A₀ + 12 * M - t
    let B1 := B0 + 2 * M
    let B2 := B0 + 6 * M
    1 ≤ A1 ∧ 1 ≤ A2 ∧ 1 ≤ B1 ∧ 1 ≤ B2 ∧
    (A1 : ℝ) + (A2 : ℝ) - (A₃ : ℝ) + (A₄ : ℝ) = (P : ℝ) ∧
    (B1 : ℝ) - (B2 : ℝ) + (B₃ : ℝ) - (B₄ : ℝ) = (Q : ℝ) ∧
    (A1 : ℝ) ^ 2 + (B1 : ℝ) ^ 2 ≤ R_k ^ 2 ∧
    (A2 : ℝ) ^ 2 + (B2 : ℝ) ^ 2 ≤ R_k ^ 2 ∧
    (17 / 100 : ℝ) * R_k ≤ w A1 B1 ∧ w A1 B1 ≤ (37 / 100 : ℝ) * R_k ∧
    (14 / 100 : ℝ) * R_k ≤ w A2 B2 ∧ w A2 B2 ≤ (37 / 100 : ℝ) * R_k := by
  intro w A1 A2 B1 B2
  have hBl_r : (B0_lo : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast hBl
  have hBh_r : (B0 : ℝ) ≤ (B0_hi : ℝ) := by exact_mod_cast hBh
  have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hA1_c : (A1 : ℝ) = (A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ) := by dsimp only [A1]; push_cast; ring
  have hA2_c : (A2 : ℝ) = (A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ) := by
    dsimp only [A2]; rw [Nat.cast_sub (by omega : t ≤ A₀ + 12 * M)]; push_cast; ring
  have hB1_c : (B1 : ℝ) = (B0 : ℝ) + 2 * (M : ℝ) := by dsimp only [B1]; push_cast; ring
  have hB2_c : (B2 : ℝ) = (B0 : ℝ) + 6 * (M : ℝ) := by dsimp only [B2]; push_cast; ring
  have hA1_lo : (249 / 1000 : ℝ) * R_k ≤ (A1 : ℝ) := by
    linarith only [hA1_c, hA0_ge, hM_nn, ht_nn, hRk]
  have hA1_hi : (A1 : ℝ) ≤ (260 / 1000 : ℝ) * R_k := by linarith only [hA1_c, hA0_le, ht_r, hM_R]
  have hA2_lo : (249 / 1000 : ℝ) * R_k ≤ (A2 : ℝ) := by
    linarith only [hA2_c, hA0_ge, ht_r, hM_nn, hRk]
  have hA2_hi : (A2 : ℝ) ≤ (266 / 1000 : ℝ) * R_k := by
    linarith only [hA2_c, hA0_le, hM_R, ht_nn]
  have hB1_lo : (899 / 1000 : ℝ) * R_k ≤ (B1 : ℝ) := by
    linarith only [hB1_c, hBl_r, hB0lo_ge, hM_nn, hRk]
  have hB1_hi : (B1 : ℝ) ≤ (948 / 1000 : ℝ) * R_k := by linarith only [hB1_c, hBh_r, hB0hi_le, hM_R]
  have hB2_lo : (899 / 1000 : ℝ) * R_k ≤ (B2 : ℝ) := by
    linarith only [hB2_c, hBl_r, hB0lo_ge, hM_nn, hRk]
  have hB2_hi : (B2 : ℝ) ≤ (953 / 1000 : ℝ) * R_k := by linarith only [hB2_c, hBh_r, hB0hi_le, hM_R]
  have hA1_ge1 : 1 ≤ A1 := by
    have : (1 : ℝ) ≤ (A1 : ℝ) := by linarith only [hA1_lo, hRk]
    exact_mod_cast this
  have hA2_ge1 : 1 ≤ A2 := by
    have : (1 : ℝ) ≤ (A2 : ℝ) := by linarith only [hA2_lo, hRk]
    exact_mod_cast this
  have hB1_ge1 : 1 ≤ B1 := by
    have : (1 : ℝ) ≤ (B1 : ℝ) := by linarith only [hB1_lo, hRk]
    exact_mod_cast this
  have hB2_ge1 : 1 ≤ B2 := by
    have : (1 : ℝ) ≤ (B2 : ℝ) := by linarith only [hB2_lo, hRk]
    exact_mod_cast this
  have h1_sq : (A1 : ℝ) ^ 2 + (B1 : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA1_lo, hA1_hi, hB1_lo, hB1_hi, hRk]
  have h2_sq : (A2 : ℝ) ^ 2 + (B2 : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA2_lo, hA2_hi, hB2_lo, hB2_hi, hRk]
  have hw1_lo : (17 / 100 : ℝ) * R_k ≤ w A1 B1 := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (17 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA1_lo, hA1_hi, hB1_lo, hB1_hi, hRk])
  have hw1_hi : w A1 B1 ≤ (37 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (37 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA1_lo, hB1_lo, hRk])
  have hw2_lo : (14 / 100 : ℝ) * R_k ≤ w A2 B2 := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (14 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA2_lo, hA2_hi, hB2_lo, hB2_hi, hRk])
  have hw2_hi : w A2 B2 ≤ (37 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (37 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA2_lo, hB2_lo, hRk])
  exact ⟨hA1_ge1, hA2_ge1, hB1_ge1, hB2_ge1,
    by linarith only [hA1_c, hA2_c, hA3_c], by linarith only [hB1_c, hB2_c, hB3_c],
    h1_sq, h2_sq, hw1_lo, hw1_hi, hw2_lo, hw2_hi⟩

/-- Helper fine search with exact 2-term cancellation for odd `m`: finds `t ≤ 4 * M` achieving
`|w (A₀ + 2M + t) B₁ + w (A₀ + 12M - t) B₂ + w A₃ B₃ - w A₄ B₄ - N₀| ≤ 400 / √R_k`. -/
private lemma odd_prop_fine_search {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ M A₀ A₃ A₄ B₀ B₃ B₄ : ℕ}
    (hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k)
    (hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ))
    (hM_R : (M : ℝ) ≤ R_k / 800)
    (hA0_le : (A₀ : ℝ) ≤ (25 / 100 : ℝ) * R_k)
    (hB0_le : (B₀ : ℝ) ≤ (945 / 1000 : ℝ) * R_k)
    (hbox_t : ∀ t : ℕ, t ≤ 4 * M →
      let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
      ((A₀ + 2 * M + t : ℕ) : ℝ) ^ 2 + ((B₀ + 2 * M : ℕ) : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      ((A₀ + 12 * M - t : ℕ) : ℝ) ^ 2 + ((B₀ + 6 * M : ℕ) : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (17 / 100 : ℝ) * R_k ≤ w (A₀ + 2 * M + t) (B₀ + 2 * M) ∧
      w (A₀ + 2 * M + t) (B₀ + 2 * M) ≤ (37 / 100 : ℝ) * R_k ∧
      (14 / 100 : ℝ) * R_k ≤ w (A₀ + 12 * M - t) (B₀ + 6 * M))
    (hf0_le :
      Real.sqrt (R_k ^ 2 - ((A₀ + 2 * M : ℕ) : ℝ) ^ 2 - ((B₀ + 2 * M : ℕ) : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - ((A₀ + 12 * M : ℕ) : ℝ) ^ 2 - ((B₀ + 6 * M : ℕ) : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
      Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) ≤ (N₀ : ℝ))
    (hf0_ge : (N₀ : ℝ) - 13 ≤
      Real.sqrt (R_k ^ 2 - ((A₀ + 2 * M : ℕ) : ℝ) ^ 2 - ((B₀ + 2 * M : ℕ) : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - ((A₀ + 12 * M : ℕ) : ℝ) ^ 2 - ((B₀ + 6 * M : ℕ) : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
      Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)) :
    ∃ t : ℕ, t ≤ 4 * M ∧
      |Real.sqrt (R_k ^ 2 - ((A₀ + 2 * M + t : ℕ) : ℝ) ^ 2 - ((B₀ + 2 * M : ℕ) : ℝ) ^ 2) +
       Real.sqrt (R_k ^ 2 - ((A₀ + 12 * M - t : ℕ) : ℝ) ^ 2 - ((B₀ + 6 * M : ℕ) : ℝ) ^ 2) +
       Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
       Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) - (N₀ : ℝ)| ≤
        400 / Real.sqrt R_k := by
  have ⟨hsq_ge, _, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hsq2 : Real.sqrt R_k ^ 2 = R_k := Real.sq_sqrt hRk_pos.le
  set B₁ : ℕ := B₀ + 2 * M
  set B₂ : ℕ := B₀ + 6 * M
  have hB1_hi : (B₁ : ℝ) ≤ (948 / 1000 : ℝ) * R_k := by
    dsimp only [B₁]; push_cast; linarith only [hB0_le, hM_R]
  have hB2_hi : (B₂ : ℝ) ≤ (953 / 1000 : ℝ) * R_k := by
    dsimp only [B₂]; push_cast; linarith only [hB0_le, hM_R]
  have hBdiff : (B₂ : ℝ) - (B₁ : ℝ) = 4 * (M : ℝ) := by dsimp only [B₁, B₂]; push_cast; ring
  let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
  let fF : ℕ → ℝ := fun t => w (A₀ + 2 * M + t) B₁ + w (A₀ + 12 * M - t) B₂ + w A₃ B₃ - w A₄ B₄
  have hfF_0_le : fF 0 ≤ (N₀ : ℝ) := by simpa [fF, w, B₁, B₂] using hf0_le
  have hfF_0_ge : (N₀ : ℝ) - 13 ≤ fF 0 := by simpa [fF, w, B₁, B₂] using hf0_ge
  have hfF_end : (N₀ : ℝ) ≤ fF (4 * M) := by
    have hb0 := hbox_t 0 (Nat.zero_le _)
    have hbE := hbox_t (4 * M) le_rfl
    have hw2E_le : w (A₀ + 12 * M - 4 * M) B₂ ≤ w (A₀ + 2 * M) B₁ := by
      dsimp only [w, B₁, B₂]; refine Real.sqrt_le_sqrt ?_
      have hA : ((A₀ + 2 * M : ℕ) : ℝ) ≤ ((A₀ + 12 * M - 4 * M : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 4 * M ≤ A₀ + 12 * M)]; push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) M]
      have hB : ((B₀ + 2 * M : ℕ) : ℝ) ≤ ((B₀ + 6 * M : ℕ) : ℝ) := by
        push_cast; linarith only [Nat.cast_nonneg (α := ℝ) M]
      nlinarith only [hA, hB, Nat.cast_nonneg (α := ℝ) (A₀ + 2 * M),
        Nat.cast_nonneg (α := ℝ) (B₀ + 2 * M)]
    have hw20_le : w (A₀ + 12 * M) B₂ ≤ w (A₀ + 2 * M + 4 * M) B₁ := by
      dsimp only [w, B₁, B₂]; refine Real.sqrt_le_sqrt ?_
      have hA : ((A₀ + 2 * M + 4 * M : ℕ) : ℝ) ≤ ((A₀ + 12 * M : ℕ) : ℝ) := by
        push_cast; linarith only [Nat.cast_nonneg (α := ℝ) M]
      have hB : ((B₀ + 2 * M : ℕ) : ℝ) ≤ ((B₀ + 6 * M : ℕ) : ℝ) := by
        push_cast; linarith only [Nat.cast_nonneg (α := ℝ) M]
      nlinarith only [hA, hB, Nat.cast_nonneg (α := ℝ) (A₀ + 2 * M + 4 * M),
        Nat.cast_nonneg (α := ℝ) (B₀ + 2 * M)]
    have hW1_lo : 0 < w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁ := by
      have h1 := hb0.2.2.1; have h2 := hbE.2.2.1
      simp only [add_zero] at h1; linarith only [h1, h2, hRk]
    have hW1_hi : w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁ ≤ (74 / 100 : ℝ) * R_k := by
      have h1 := hb0.2.2.2.1; have h2 := hbE.2.2.2.1
      simp only [add_zero] at h1; linarith only [h1, h2]
    have hW2_pos : 0 < w (A₀ + 12 * M - 4 * M) B₂ + w (A₀ + 12 * M) B₂ := by
      have h1 := hb0.2.2.2.2; have h2 := hbE.2.2.2.2
      simp only [Nat.sub_zero] at h1; linarith only [h1, h2, hRk]
    have hd1 : w (A₀ + 2 * M) B₁ - w (A₀ + 2 * M + 4 * M) B₁ =
        8 * (M : ℝ) * ((A₀ : ℝ) + 4 * (M : ℝ)) /
          (w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁) := by
      dsimp only [w]
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.1; simp only [add_zero] at this; linarith only [this])
        (by linarith only [hbE.1]) hW1_lo]
      congr 1; push_cast; ring
    have hd2 : w (A₀ + 12 * M - 4 * M) B₂ - w (A₀ + 12 * M) B₂ =
        8 * (M : ℝ) * ((A₀ : ℝ) + 10 * (M : ℝ)) /
          (w (A₀ + 12 * M - 4 * M) B₂ + w (A₀ + 12 * M) B₂) := by
      dsimp only [w]
      rw [sqrt_sub_sqrt_eq_div (by linarith only [hbE.2.1])
        (by have := hb0.2.1; simp only [Nat.sub_zero] at this; linarith only [this]) hW2_pos]
      congr 1; rw [Nat.cast_sub (by omega : 4 * M ≤ A₀ + 12 * M)]; push_cast; ring
    have hd2_ge : 8 * (M : ℝ) * ((A₀ : ℝ) + 10 * (M : ℝ)) /
          (w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁) ≤
        w (A₀ + 12 * M - 4 * M) B₂ - w (A₀ + 12 * M) B₂ := by
      rw [hd2]
      exact div_le_div_of_nonneg_left (by positivity) hW2_pos (by linarith only [hw2E_le, hw20_le])
    have hgain_ge : 48 * (M : ℝ) ^ 2 / (w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁) ≤
        fF (4 * M) - fF 0 := by
      have hdiff_eq : fF (4 * M) - fF 0 =
          (w (A₀ + 12 * M - 4 * M) B₂ - w (A₀ + 12 * M) B₂) -
          (w (A₀ + 2 * M) B₁ - w (A₀ + 2 * M + 4 * M) B₁) := by
        dsimp only [fF]; simp only [add_zero, Nat.sub_zero]; ring
      rw [hdiff_eq, hd1]
      have hsub_eq : 8 * (M : ℝ) * ((A₀ : ℝ) + 10 * (M : ℝ)) /
            (w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁) -
          8 * (M : ℝ) * ((A₀ : ℝ) + 4 * (M : ℝ)) /
            (w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁) =
          48 * (M : ℝ) ^ 2 / (w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁) := by ring
      linarith only [hd2_ge, hsub_eq]
    have h15 : (15 : ℝ) ≤ 48 * (M : ℝ) ^ 2 / (w (A₀ + 2 * M) B₁ + w (A₀ + 2 * M + 4 * M) B₁) := by
      rw [le_div_iff₀ hW1_lo]
      have hM2 : (24 / 100 : ℝ) * R_k ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_lo, hsq_pos, hsq2]
      nlinarith only [hM2, hW1_hi, hRk]
    linarith only [h15, hgain_ge, hfF_0_ge]
  have hfstep : ∀ t, 0 ≤ t → t < 4 * M → |fF (t + 1) - fF t| ≤ 400 / Real.sqrt R_k := by
    intro t _ ht
    have hbt := hbox_t t (le_of_lt ht)
    have hbt1 := hbox_t (t + 1) (Nat.succ_le_of_lt ht)
    have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (le_of_lt ht)
    set w1a := w (A₀ + 2 * M + t) B₁
    set w1b := w (A₀ + 2 * M + (t + 1)) B₁
    set w2a := w (A₀ + 12 * M - t) B₂
    set w2b := w (A₀ + 12 * M - (t + 1)) B₂
    have hw1a_lo : (17 / 100 : ℝ) * R_k ≤ w1a := hbt.2.2.1
    have hw1a_hi : w1a ≤ (37 / 100 : ℝ) * R_k := hbt.2.2.2.1
    have hw1b_lo : (17 / 100 : ℝ) * R_k ≤ w1b := hbt1.2.2.1
    have hw1b_hi : w1b ≤ (37 / 100 : ℝ) * R_k := hbt1.2.2.2.1
    have hw2a_lo : (14 / 100 : ℝ) * R_k ≤ w2a := hbt.2.2.2.2
    have hw2b_lo : (14 / 100 : ℝ) * R_k ≤ w2b := hbt1.2.2.2.2
    have hW1_pos : 0 < w1a + w1b := by linarith only [hw1a_lo, hw1b_lo, hRk]
    have hW2_pos : 0 < w2b + w2a := by linarith only [hw2a_lo, hw2b_lo, hRk]
    have hA1t : ((A₀ + 2 * M + t : ℕ) : ℝ) = (A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ) := by push_cast; ring
    have hA2t : ((A₀ + 12 * M - t : ℕ) : ℝ) = (A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ) := by
      rw [Nat.cast_sub (by omega : t ≤ A₀ + 12 * M)]; push_cast; ring
    have hA2t1 : ((A₀ + 12 * M - (t + 1) : ℕ) : ℝ) = (A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : t + 1 ≤ A₀ + 12 * M)]; push_cast; ring
    have hd1 : w1a - w1b = (2 * ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ)) + 1) / (w1a + w1b) := by
      dsimp only [w1a, w1b, w]
      rw [sqrt_sub_sqrt_eq_div (by linarith only [hbt.1]) (by linarith only [hbt1.1]) hW1_pos]
      congr 1; push_cast; ring
    have hd2 : w2b - w2a = (2 * ((A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ)) - 1) / (w2b + w2a) := by
      dsimp only [w2b, w2a, w]
      rw [sqrt_sub_sqrt_eq_div (by linarith only [hbt1.2.1]) (by linarith only [hbt.2.1]) hW2_pos]
      congr 1; rw [hA2t1, hA2t]; ring
    have hgap_a : |w1a - w2a| ≤ 25 * Real.sqrt R_k := by
      have hp : 0 < w1a + w2a := by linarith only [hw1a_lo, hw2a_lo, hRk]
      have heq : w1a - w2a =
          ((((A₀ + 12 * M - t : ℕ) : ℝ) ^ 2 - ((A₀ + 2 * M + t : ℕ) : ℝ) ^ 2) +
            ((B₂ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2)) / (w1a + w2a) := by
        dsimp only [w1a, w2a, w]
        rw [sqrt_sub_sqrt_eq_div (by linarith only [hbt.1]) (by linarith only [hbt.2.1]) hp]
        congr 1; ring
      rw [heq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have hnum_nn : 0 ≤ (((A₀ + 12 * M - t : ℕ) : ℝ) ^ 2 - ((A₀ + 2 * M + t : ℕ) : ℝ) ^ 2) +
          ((B₂ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) := by
        rw [hA2t, hA1t]
        have h1 : 0 ≤ ((A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ)) ^ 2 -
            ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ)) ^ 2 := by
          nlinarith only [hM_lo, hsq_pos, ht_r,
            Nat.cast_nonneg (α := ℝ) A₀, Nat.cast_nonneg (α := ℝ) t]
        have h2 : 0 ≤ (B₂ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2 := by
          nlinarith only [hBdiff, Nat.cast_nonneg (α := ℝ) B₁, Nat.cast_nonneg (α := ℝ) M]
        linarith only [h1, h2]
      rw [abs_of_nonneg hnum_nn, hA2t, hA1t]
      have hfac1 : ((A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ)) ^ 2 -
          ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ)) ^ 2 =
          (2 * (A₀ : ℝ) + 14 * (M : ℝ)) * (10 * (M : ℝ) - 2 * (t : ℝ)) := by ring
      have hfac2 : (B₂ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2 = ((B₂ : ℝ) + (B₁ : ℝ)) * (4 * (M : ℝ)) := by
        linear_combination ((B₂ : ℝ) + (B₁ : ℝ)) * hBdiff
      rw [hfac1, hfac2]
      nlinarith only [hA0_le, hM_le, hM_R, hB1_hi, hB2_hi, hw1a_lo, hw2a_lo,
        hsq_pos, hRk, Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) A₀,
        Nat.cast_nonneg (α := ℝ) B₁, Nat.cast_nonneg (α := ℝ) B₂,
        Nat.cast_nonneg (α := ℝ) M]
    have hgap_b : |w1b - w2b| ≤ 25 * Real.sqrt R_k := by
      have hp : 0 < w1b + w2b := by linarith only [hw1b_lo, hw2b_lo, hRk]
      have heq : w1b - w2b =
          ((((A₀ + 12 * M - (t + 1) : ℕ) : ℝ) ^ 2 - ((A₀ + 2 * M + (t + 1) : ℕ) : ℝ) ^ 2) +
            ((B₂ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2)) / (w1b + w2b) := by
        dsimp only [w1b, w2b, w]
        rw [sqrt_sub_sqrt_eq_div (by linarith only [hbt1.1]) (by linarith only [hbt1.2.1]) hp]
        congr 1; ring
      rw [heq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have hA1t1 : ((A₀ + 2 * M + (t + 1) : ℕ) : ℝ) = (A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ) + 1 := by
        push_cast; ring
      have hnum_nn : 0 ≤ (((A₀ + 12 * M - (t + 1) : ℕ) : ℝ) ^ 2 -
            ((A₀ + 2 * M + (t + 1) : ℕ) : ℝ) ^ 2) + ((B₂ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) := by
        rw [hA2t1, hA1t1]
        have h1 : 0 ≤ ((A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ) - 1) ^ 2 -
            ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ) + 1) ^ 2 := by
          nlinarith only [hM_lo, hsq_ge, ht_r,
            Nat.cast_nonneg (α := ℝ) A₀, Nat.cast_nonneg (α := ℝ) t]
        have h2 : 0 ≤ (B₂ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2 := by
          nlinarith only [hBdiff, Nat.cast_nonneg (α := ℝ) B₁, Nat.cast_nonneg (α := ℝ) M]
        linarith only [h1, h2]
      rw [abs_of_nonneg hnum_nn, hA2t1, hA1t1]
      have hfac1 : ((A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ) - 1) ^ 2 -
          ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ) + 1) ^ 2 =
          (2 * (A₀ : ℝ) + 14 * (M : ℝ)) * (10 * (M : ℝ) - 2 * (t : ℝ) - 2) := by ring
      have hfac2 : (B₂ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2 = ((B₂ : ℝ) + (B₁ : ℝ)) * (4 * (M : ℝ)) := by
        linear_combination ((B₂ : ℝ) + (B₁ : ℝ)) * hBdiff
      rw [hfac1, hfac2]
      nlinarith only [hA0_le, hM_le, hM_R, hB1_hi, hB2_hi, hw1b_lo, hw2b_lo,
        hsq_pos, hRk, Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) A₀,
        Nat.cast_nonneg (α := ℝ) B₁, Nat.cast_nonneg (α := ℝ) B₂,
        Nat.cast_nonneg (α := ℝ) M]
    have hdiff_eq : fF (t + 1) - fF t =
        ((20 * (M : ℝ) - 4 * (t : ℝ) - 2) * (w1a + w1b) +
         (2 * ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ)) + 1) * ((w1a - w2a) + (w1b - w2b))) /
        ((w2b + w2a) * (w1a + w1b)) := by
      have h1 : fF (t + 1) - fF t = (w2b - w2a) - (w1a - w1b) := by
        dsimp only [fF, w1a, w1b, w2a, w2b]; ring
      rw [h1, hd2, hd1]; field_simp [hW2_pos.ne', hW1_pos.ne']; ring
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hW2_pos hW1_pos),
      div_le_div_iff₀ (mul_pos hW2_pos hW1_pos) hsq_pos]
    have hnum_le : |(20 * (M : ℝ) - 4 * (t : ℝ) - 2) * (w1a + w1b) +
        (2 * ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ)) + 1) * ((w1a - w2a) + (w1b - w2b))| ≤
        36 * R_k * Real.sqrt R_k := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1a : |20 * (M : ℝ) - 4 * (t : ℝ) - 2| ≤ 10 * Real.sqrt R_k := by
        rw [abs_of_nonneg (by linarith only [ht_r, hM_lo, hsq_ge])]
        linarith only [hM_le, Nat.cast_nonneg (α := ℝ) t]
      have h1 : |20 * (M : ℝ) - 4 * (t : ℝ) - 2| * |w1a + w1b| ≤
          (10 * Real.sqrt R_k) * ((74 / 100 : ℝ) * R_k) :=
        mul_le_mul h1a (by rw [abs_of_pos hW1_pos]; linarith only [hw1a_hi, hw1b_hi])
          (abs_nonneg _) (by positivity)
      have h2a : |2 * ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ)) + 1| ≤ (55 / 100 : ℝ) * R_k := by
        rw [abs_of_pos (by positivity)]
        linarith only [hA0_le, ht_r, hM_R, hRk]
      have h2b : |(w1a - w2a) + (w1b - w2b)| ≤ 50 * Real.sqrt R_k :=
        (abs_add_le _ _).trans (by linarith only [hgap_a, hgap_b])
      have h2 : |2 * ((A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ)) + 1| * |(w1a - w2a) + (w1b - w2b)| ≤
          ((55 / 100 : ℝ) * R_k) * (50 * Real.sqrt R_k) :=
        mul_le_mul h2a h2b (abs_nonneg _) (by positivity)
      have h1' : (10 * Real.sqrt R_k) * ((74 / 100 : ℝ) * R_k) =
          (74 / 10 : ℝ) * (R_k * Real.sqrt R_k) := by ring
      have h2' : ((55 / 100 : ℝ) * R_k) * (50 * Real.sqrt R_k) =
          (275 / 10 : ℝ) * (R_k * Real.sqrt R_k) := by ring
      have h0 : 0 ≤ R_k * Real.sqrt R_k := by positivity
      linarith only [h1, h2, h1', h2', h0]
    have hden_lo : (95 / 1000 : ℝ) * R_k ^ 2 ≤ (w2b + w2a) * (w1a + w1b) := by
      nlinarith only [hw1a_lo, hw1b_lo, hw2a_lo, hw2b_lo, hRk]
    calc _ ≤ (36 * R_k * Real.sqrt R_k) * Real.sqrt R_k :=
          mul_le_mul_of_nonneg_right hnum_le hsq_pos.le
      _ = 36 * R_k * (Real.sqrt R_k ^ 2) := by ring
      _ = 36 * R_k ^ 2 := by rw [hsq2]; ring
      _ ≤ 400 * ((w2b + w2a) * (w1a + w1b)) := by nlinarith only [hden_lo, hRk]
  obtain ⟨t, _, ht_le, hres⟩ := exists_near_of_discrete_ivt fF (Nat.zero_le (4 * M))
    (by positivity) hfF_0_le hfF_end hfstep
  exact ⟨t, ht_le, hres⟩

/-- Pure real arithmetic spurious-mode separation bounds for the odd-`m` propagating quadruple. -/
private lemma odd_prop_quad_spurious_bounds
    {R_k sqR M t A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ Q w₁ w₂ w₃ w₄ : ℝ}
    (hRk : (200000 : ℝ) ≤ R_k) (hsq_ge : 447 ≤ sqR) (hsq_le : sqR ≤ R_k / 400)
    (hM_lo : (49 / 100 : ℝ) * sqR ≤ M) (hM_R : M ≤ R_k / 800)
    (hA0_le : A₀ ≤ (25 / 100 : ℝ) * R_k) (hA0_ge : (25 / 100 : ℝ) * R_k - 1 < A₀)
    (hB0_lo_r : (90 / 100 : ℝ) * R_k - 1 < B₀)
    (hA1_c : A₁ = A₀ + 2 * M + t) (hA2_c : A₂ = A₀ + 12 * M - t)
    (hA3_lo : (848 / 1000 : ℝ) * R_k ≤ A₃)
    (hA4_ge : (35 / 100 : ℝ) * R_k - 1 < A₄) (hA4_le : A₄ ≤ (35 / 100 : ℝ) * R_k + 1)
    (hB1_c : B₁ = B₀ + 2 * M) (hB2_c : B₂ = B₀ + 6 * M)
    (hB3_c : B₃ = B₄ + 4 * M + Q)
    (hB3_lo : (399 / 1000 : ℝ) * R_k ≤ B₃) (hB3_hi : B₃ ≤ (406 / 1000 : ℝ) * R_k)
    (hB4_ge : (40 / 100 : ℝ) * R_k - 1 < B₄) (hB4_le : B₄ ≤ (40 / 100 : ℝ) * R_k)
    (ht_nn : 0 ≤ t) (ht_r : t ≤ 4 * M) (hQ_nn : 0 ≤ Q)
    (hw1_lo : (17 / 100 : ℝ) * R_k ≤ w₁) (hw1_hi : w₁ ≤ (37 / 100 : ℝ) * R_k)
    (hw2_lo : (14 / 100 : ℝ) * R_k ≤ w₂) (hw2_hi : w₂ ≤ (37 / 100 : ℝ) * R_k)
    (hw3_lo : (28 / 100 : ℝ) * R_k ≤ w₃) (hw3_hi : w₃ ≤ (36 / 100 : ℝ) * R_k)
    (hw4_lo : (83 / 100 : ℝ) * R_k ≤ w₄) (hw4_hi : w₄ ≤ (86 / 100 : ℝ) * R_k)
    (hΩ_hi : w₁ + w₂ + w₃ - w₄ ≤ R_k / 8000 + 1) :
    w₁ + w₂ + w₃ + w₄ ≤ (175 / 100 : ℝ) * R_k ∧
    (20 / 100 : ℝ) * R_k ≤ |w₁ + w₂ - w₃ - w₄| ∧
    (20 / 100 : ℝ) * R_k ≤ |w₁ + w₂ - w₃ + w₄| ∧
    (20 / 100 : ℝ) * R_k ≤ |w₁ - w₂ + w₃ - w₄| ∧
    (20 / 100 : ℝ) * R_k ≤ |w₁ - w₂ + w₃ + w₄| ∧
    (20 / 100 : ℝ) * R_k ≤ |w₁ - w₂ - w₃ - w₄| ∧
    (20 / 100 : ℝ) * R_k ≤ |w₁ - w₂ - w₃ + w₄| ∧
    3 * sqR ≤ |A₁ + A₂ + A₃ + A₄| ∧
    3 * sqR ≤ |A₁ + A₂ + A₃ - A₄| ∧
    3 * sqR ≤ |A₁ + A₂ - A₃ - A₄| ∧
    3 * sqR ≤ |A₁ - A₂ + A₃ + A₄| ∧
    3 * sqR ≤ |A₁ - A₂ + A₃ - A₄| ∧
    3 * sqR ≤ |A₁ - A₂ - A₃ + A₄| ∧
    3 * sqR ≤ |A₁ - A₂ - A₃ - A₄| ∧
    3 * sqR ≤ |B₁ + B₂ + B₃ + B₄| ∧
    3 * sqR ≤ |B₁ + B₂ + B₃ - B₄| ∧
    3 * sqR ≤ |B₁ + B₂ - B₃ + B₄| ∧
    3 * sqR ≤ |B₁ + B₂ - B₃ - B₄| ∧
    3 * sqR ≤ |B₁ - B₂ + B₃ + B₄| ∧
    3 * sqR ≤ |B₁ - B₂ - B₃ + B₄| ∧
    3 * sqR ≤ |B₁ - B₂ - B₃ - B₄| := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hΩ_hi, hw4_hi, hRk]
  · rw [abs_of_neg (by linarith only [hΩ_hi, hw3_lo, hRk])]; linarith only [hΩ_hi, hw3_lo, hRk]
  · rw [abs_of_pos (by linarith only [hw1_lo, hw2_lo, hw3_hi, hw4_lo, hRk])]
    linarith only [hw1_lo, hw2_lo, hw3_hi, hw4_lo, hRk]
  · rw [abs_of_neg (by linarith only [hΩ_hi, hw2_lo, hRk])]; linarith only [hΩ_hi, hw2_lo, hRk]
  · rw [abs_of_pos (by linarith only [hw1_lo, hw2_hi, hw3_lo, hw4_lo, hRk])]
    linarith only [hw1_lo, hw2_hi, hw3_lo, hw4_lo, hRk]
  · rw [abs_of_neg (by linarith only [hw1_hi, hw2_lo, hw3_lo, hw4_lo, hRk])]
    linarith only [hw1_hi, hw2_lo, hw3_lo, hw4_lo, hRk]
  · rw [abs_of_pos (by linarith only [hw1_lo, hw2_hi, hw3_hi, hw4_lo, hRk])]
    linarith only [hw1_lo, hw2_hi, hw3_hi, hw4_lo, hRk]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_lo, hA4_ge, hA0_ge, hM_lo, hsq_ge, hRk])]
    linarith only [hA1_c, hA2_c, hA3_lo, hA4_ge, hA0_ge, hM_lo, hsq_ge, hsq_le, hRk]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_lo, hA4_le, hA0_ge, hM_lo, hsq_ge, hRk])]
    linarith only [hA1_c, hA2_c, hA3_lo, hA4_le, hA0_ge, hM_lo, hsq_ge, hsq_le, hRk]
  · rw [abs_of_neg (by linarith only [hA1_c, hA2_c, hA3_lo, hA4_ge, hA0_le, hM_R, hRk])]
    linarith only [hA1_c, hA2_c, hA3_lo, hA4_ge, hA0_le, hM_R, hsq_le, hRk]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_lo, hA4_ge, hM_R, ht_nn, hRk])]
    linarith only [hA1_c, hA2_c, hA3_lo, hA4_ge, hM_R, ht_nn, hsq_le, hRk]
  · rw [abs_of_pos (by linarith only [hA1_c, hA2_c, hA3_lo, hA4_le, hM_R, ht_nn, hRk])]
    linarith only [hA1_c, hA2_c, hA3_lo, hA4_le, hM_R, ht_nn, hsq_le, hRk]
  · rw [abs_of_neg (by linarith only [hA1_c, hA2_c, hA3_lo, hA4_le, ht_r, hM_lo, hsq_ge, hRk])]
    linarith only [hA1_c, hA2_c, hA3_lo, hA4_le, ht_r, hM_lo, hsq_ge, hsq_le, hRk]
  · rw [abs_of_neg (by linarith only [hA1_c, hA2_c, hA3_lo, hA4_ge, ht_r, hM_lo, hsq_ge, hRk])]
    linarith only [hA1_c, hA2_c, hA3_lo, hA4_ge, ht_r, hM_lo, hsq_ge, hsq_le, hRk]
  · rw [abs_of_pos (by linarith only [hB1_c, hB2_c, hB3_lo, hB4_ge, hB0_lo_r, hM_lo, hsq_ge, hRk])]
    linarith only [hB1_c, hB2_c, hB3_lo, hB4_ge, hB0_lo_r, hM_lo, hsq_ge, hsq_le, hRk]
  · rw [abs_of_pos (by linarith only [hB1_c, hB2_c, hB3_lo, hB4_le, hB0_lo_r, hM_lo, hsq_ge, hRk])]
    linarith only [hB1_c, hB2_c, hB3_lo, hB4_le, hB0_lo_r, hM_lo, hsq_ge, hsq_le, hRk]
  · rw [abs_of_pos (by linarith only [hB1_c, hB2_c, hB3_hi, hB4_ge, hB0_lo_r, hM_lo, hsq_ge, hRk])]
    linarith only [hB1_c, hB2_c, hB3_hi, hB4_ge, hB0_lo_r, hM_lo, hsq_ge, hsq_le, hRk]
  · rw [abs_of_pos (by linarith only [hB1_c, hB2_c, hB3_hi, hB4_le, hB0_lo_r, hM_lo, hsq_ge, hRk])]
    linarith only [hB1_c, hB2_c, hB3_hi, hB4_le, hB0_lo_r, hM_lo, hsq_ge, hsq_le, hRk]
  · rw [abs_of_pos (by linarith only [hB1_c, hB2_c, hB3_lo, hB4_ge, hM_R, hRk])]
    linarith only [hB1_c, hB2_c, hB3_lo, hB4_ge, hM_R, hsq_le, hRk]
  · rw [abs_of_neg (by linarith only [hB1_c, hB2_c, hB3_c, hM_lo, hsq_ge, hQ_nn])]
    linarith only [hB1_c, hB2_c, hB3_c, hM_lo, hsq_ge, hQ_nn]
  · rw [abs_of_neg (by linarith only [hB1_c, hB2_c, hB3_lo, hB4_ge, hM_lo, hsq_ge, hRk])]
    linarith only [hB1_c, hB2_c, hB3_lo, hB4_ge, hM_lo, hsq_ge, hsq_le, hRk]

/-- Exact integer 4-mode propagating waveguide quadruple for odd `m = 3 + 2r` with frozen
`(A₃, B₃, A₄, B₄)`! Achieves `|ω₁ + ω₂ + ω₃ - ω₄ - N₀| ≤ 400 / √R_k`, `A₁ + A₂ - A₃ + A₄ = P`,
`B₁ - B₂ + B₃ - B₄ = Q` (valid for ALL `N₀, P, Q ≥ 0`, including `0`!), and large spurious gaps
in all 3 coordinates. When `m = 3` (`r = 0`, cubic Kerr), uses ZERO filler modes (`W₃ ≡ 1`)! -/
lemma odd_prop_exists_quad {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ P Q : ℕ}
    (hN_le : (N₀ : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hQ_le : (Q : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (phase : Fin 2) :
    let M : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
    let A₀ : ℕ := Nat.floor ((25 / 100 : ℝ) * R_k)
    let B₄ : ℕ := Nat.floor ((40 / 100 : ℝ) * R_k)
    let A₄ : ℕ := Nat.floor ((35 / 100 : ℝ) * R_k) + phase.1
    let A₃ : ℕ := 2 * A₀ + 14 * M + A₄ - P
    let B₃ : ℕ := B₄ + 4 * M + Q
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    ∃ A₁ A₂ B₁ B₂ : ℕ,
      1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ A₃ ∧ 1 ≤ A₄ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧ 1 ≤ B₄ ∧
      (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ) = (P : ℝ) ∧
      (B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ) - (B₄ : ℝ) = (Q : ℝ) ∧
      (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (A₄ : ℝ) ^ 2 + (B₄ : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (17 / 100 : ℝ) * R_k ≤ w A₁ B₁ ∧
      (14 / 100 : ℝ) * R_k ≤ w A₂ B₂ ∧
      (28 / 100 : ℝ) * R_k ≤ w A₃ B₃ ∧
      (83 / 100 : ℝ) * R_k ≤ w A₄ B₄ ∧ w A₄ B₄ ≤ (86 / 100 : ℝ) * R_k ∧
      |w A₁ B₁ + w A₂ B₂ + w A₃ B₃ - w A₄ B₄ - (N₀ : ℝ)| ≤ 400 / Real.sqrt R_k ∧
      w A₁ B₁ + w A₂ B₂ + w A₃ B₃ + w A₄ B₄ ≤ (175 / 100 : ℝ) * R_k ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ + w A₂ B₂ - w A₃ B₃ - w A₄ B₄| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ + w A₂ B₂ - w A₃ B₃ + w A₄ B₄| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ + w A₃ B₃ - w A₄ B₄| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ + w A₃ B₃ + w A₄ B₄| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ - w A₃ B₃ - w A₄ B₄| ∧
      (20 / 100 : ℝ) * R_k ≤ |w A₁ B₁ - w A₂ B₂ - w A₃ B₃ + w A₄ B₄| ∧
      3 * Real.sqrt R_k ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) - (B₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)| ∧
      3 * Real.sqrt R_k ≤ |(B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ)| := by
  intro M A₀ B₄ A₄ A₃ B₃ w
  have ⟨hsq_ge, hsq_le, hcut_sq, hcut_R⟩ := dfh_Rk_basic_bounds hRk
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hM_le : (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_k := Nat.floor_le (by positivity)
  have hM_lo : (49 / 100 : ℝ) * Real.sqrt R_k ≤ (M : ℝ) := by
    dsimp only [M]; have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt R_k)
    linarith only [this, hsq_ge]
  have hM_R : (M : ℝ) ≤ R_k / 800 := by linarith only [hM_le, hsq_le]
  have hN_R : (N₀ : ℝ) ≤ R_k / 8000 := by linarith only [hN_le, hcut_R]
  have hP_R : (P : ℝ) ≤ R_k / 8000 := by linarith only [hP_le, hcut_R]
  have hQ_R : (Q : ℝ) ≤ R_k / 8000 := by linarith only [hQ_le, hcut_R]
  have hA0_le : (A₀ : ℝ) ≤ (25 / 100 : ℝ) * R_k := Nat.floor_le (by positivity)
  have hA0_ge : (25 / 100 : ℝ) * R_k - 1 < (A₀ : ℝ) := by
    dsimp only [A₀]; have := Nat.lt_floor_add_one ((25 / 100 : ℝ) * R_k); linarith only [this]
  have hB4_le : (B₄ : ℝ) ≤ (40 / 100 : ℝ) * R_k := Nat.floor_le (by positivity)
  have hB4_ge : (40 / 100 : ℝ) * R_k - 1 < (B₄ : ℝ) := by
    dsimp only [B₄]; have := Nat.lt_floor_add_one ((40 / 100 : ℝ) * R_k); linarith only [this]
  have hph_le : (phase.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : phase.1 ≤ 1)
  have hph_nn : (0 : ℝ) ≤ (phase.1 : ℝ) := Nat.cast_nonneg _
  have hA4_le : (A₄ : ℝ) ≤ (35 / 100 : ℝ) * R_k + 1 := by
    dsimp only [A₄]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (35 / 100 : ℝ) * R_k)
    linarith only [this, hph_le]
  have hA4_ge : (35 / 100 : ℝ) * R_k - 1 < (A₄ : ℝ) := by
    dsimp only [A₄]; push_cast
    have := Nat.lt_floor_add_one ((35 / 100 : ℝ) * R_k); linarith only [this, hph_nn]
  have hP_le_14M : P ≤ 14 * M := by
    have : (P : ℝ) ≤ 14 * (M : ℝ) := by linarith only [hP_le, hcut_sq, hM_lo, hsq_ge]
    exact_mod_cast this
  have hA3_c : (A₃ : ℝ) = 2 * (A₀ : ℝ) + 14 * (M : ℝ) + (A₄ : ℝ) - (P : ℝ) := by
    dsimp only [A₃]; rw [Nat.cast_sub (by omega : P ≤ 2 * A₀ + 14 * M + A₄)]; push_cast; ring
  have hB3_c : (B₃ : ℝ) = (B₄ : ℝ) + 4 * (M : ℝ) + (Q : ℝ) := by dsimp only [B₃]; push_cast; ring
  have hA3_lo : (848 / 1000 : ℝ) * R_k ≤ (A₃ : ℝ) := by
    linarith only [hA3_c, hA0_ge, hM_lo, hsq_ge, hA4_ge, hP_R, hRk]
  have hA3_hi : (A₃ : ℝ) ≤ (868 / 1000 : ℝ) * R_k := by
    linarith only [hA3_c, hA0_le, hM_R, hA4_le, Nat.cast_nonneg (α := ℝ) P, hRk]
  have hB3_lo : (399 / 1000 : ℝ) * R_k ≤ (B₃ : ℝ) := by
    linarith only [hB3_c, hB4_ge, Nat.cast_nonneg (α := ℝ) M,
      Nat.cast_nonneg (α := ℝ) Q, hRk]
  have hB3_hi : (B₃ : ℝ) ≤ (406 / 1000 : ℝ) * R_k := by linarith only [hB3_c, hB4_le, hM_R, hQ_R]
  have hA3_ge1 : 1 ≤ A₃ := by
    have : (1 : ℝ) ≤ (A₃ : ℝ) := by linarith only [hA3_lo, hRk]
    exact_mod_cast this
  have hA4_ge1 : 1 ≤ A₄ := by
    have : (1 : ℝ) ≤ (A₄ : ℝ) := by linarith only [hA4_ge, hRk]
    exact_mod_cast this
  have hB3_ge1 : 1 ≤ B₃ := by
    have : (1 : ℝ) ≤ (B₃ : ℝ) := by linarith only [hB3_lo, hRk]
    exact_mod_cast this
  have hB4_ge1 : 1 ≤ B₄ := by
    have : (1 : ℝ) ≤ (B₄ : ℝ) := by linarith only [hB4_ge, hRk]
    exact_mod_cast this
  have hA4_nn : (0 : ℝ) ≤ (A₄ : ℝ) := Nat.cast_nonneg _
  have hB4_nn : (0 : ℝ) ≤ (B₄ : ℝ) := Nat.cast_nonneg _
  have h3_sq : (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA3_lo, hA3_hi, hB3_lo, hB3_hi, hRk]
  have h4_sq : (A₄ : ℝ) ^ 2 + (B₄ : ℝ) ^ 2 ≤ R_k ^ 2 := by
    nlinarith only [hA4_nn, hA4_le, hB4_nn, hB4_le, hRk]
  have hw3_lo : (28 / 100 : ℝ) * R_k ≤ w A₃ B₃ := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (28 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_lo, hA3_hi, hB3_lo, hB3_hi, hRk])
  have hw3_hi : w A₃ B₃ ≤ (36 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (36 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA3_lo, hB3_lo, hRk])
  have hw4_lo : (83 / 100 : ℝ) * R_k ≤ w A₄ B₄ := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (83 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA4_nn, hA4_le, hB4_nn, hB4_le, hRk])
  have hw4_hi : w A₄ B₄ ≤ (86 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (86 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA4_ge, hB4_ge, hRk])
  obtain ⟨B0_lo, hB0lo_def⟩ : ∃ b : ℕ, b = Nat.floor ((90 / 100 : ℝ) * R_k) := ⟨_, rfl⟩
  obtain ⟨B0_hi, hB0hi_def⟩ : ∃ b : ℕ, b = Nat.floor ((945 / 1000 : ℝ) * R_k) := ⟨_, rfl⟩
  have hB0lo_le : (B0_lo : ℝ) ≤ (90 / 100 : ℝ) * R_k := by
    rw [hB0lo_def]; exact Nat.floor_le (by positivity)
  have hB0lo_ge : (90 / 100 : ℝ) * R_k - 1 < (B0_lo : ℝ) := by
    rw [hB0lo_def]; have := Nat.lt_floor_add_one ((90 / 100 : ℝ) * R_k); linarith only [this]
  have hB0hi_le : (B0_hi : ℝ) ≤ (945 / 1000 : ℝ) * R_k := by
    rw [hB0hi_def]; exact Nat.floor_le (by positivity)
  have hB0hi_ge : (945 / 1000 : ℝ) * R_k - 1 < (B0_hi : ℝ) := by
    rw [hB0hi_def]; have := Nat.lt_floor_add_one ((945 / 1000 : ℝ) * R_k); linarith only [this]
  have hB0_lt : B0_lo < B0_hi := by
    have : (B0_lo : ℝ) < (B0_hi : ℝ) := by linarith only [hB0lo_le, hB0hi_ge, hRk]
    exact_mod_cast this
  have hbox := fun (B0 t : ℕ) (hBl : B0_lo ≤ B0) (hBh : B0 ≤ B0_hi) (ht : t ≤ 4 * M) =>
    odd_prop_box_bounds hRk hM_R hA0_ge hA0_le hA3_c hB3_c hB0lo_ge hB0hi_le hBl hBh ht
  let fC : ℕ → ℝ := fun B0 =>
    w (A₀ + 2 * M) (B0 + 2 * M) + w (A₀ + 12 * M) (B0 + 6 * M) + w A₃ B₃ - w A₄ B₄
  have hfC_lo : (N₀ : ℝ) ≤ fC B0_lo := by
    dsimp only [fC, w]
    have h1 : (33 / 100 : ℝ) * R_k ≤
        Real.sqrt (R_k ^ 2 - ((A₀ + 2 * M : ℕ) : ℝ) ^ 2 - ((B0_lo + 2 * M : ℕ) : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (33 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have hA : ((A₀ + 2 * M : ℕ) : ℝ) ≤ (255 / 1000 : ℝ) * R_k := by
        push_cast; linarith only [hA0_le, hM_R]
      have hB : ((B0_lo + 2 * M : ℕ) : ℝ) ≤ (903 / 1000 : ℝ) * R_k := by
        push_cast; linarith only [hB0lo_le, hM_R]
      nlinarith only [hA, hB, Nat.cast_nonneg (α := ℝ) (A₀ + 2 * M),
        Nat.cast_nonneg (α := ℝ) (B0_lo + 2 * M), hRk]
    have h2 : (31 / 100 : ℝ) * R_k ≤
        Real.sqrt (R_k ^ 2 - ((A₀ + 12 * M : ℕ) : ℝ) ^ 2 - ((B0_lo + 6 * M : ℕ) : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (31 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have hA : ((A₀ + 12 * M : ℕ) : ℝ) ≤ (266 / 1000 : ℝ) * R_k := by
        push_cast; linarith only [hA0_le, hM_R]
      have hB : ((B0_lo + 6 * M : ℕ) : ℝ) ≤ (908 / 1000 : ℝ) * R_k := by
        push_cast; linarith only [hB0lo_le, hM_R]
      nlinarith only [hA, hB, Nat.cast_nonneg (α := ℝ) (A₀ + 12 * M),
        Nat.cast_nonneg (α := ℝ) (B0_lo + 6 * M), hRk]
    linarith only [h1, h2, hw3_lo, hw4_hi, hN_R, hRk]
  have hfC_hi : fC B0_hi < (N₀ : ℝ) := by
    dsimp only [fC, w]
    have h1 : Real.sqrt (R_k ^ 2 - ((A₀ + 2 * M : ℕ) : ℝ) ^ 2 - ((B0_hi + 2 * M : ℕ) : ℝ) ^ 2) ≤
        (23 / 100 : ℝ) * R_k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (23 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have hA : (249 / 1000 : ℝ) * R_k ≤ ((A₀ + 2 * M : ℕ) : ℝ) := by
        push_cast; linarith only [hA0_ge, Nat.cast_nonneg (α := ℝ) M, hRk]
      have hB : (944 / 1000 : ℝ) * R_k ≤ ((B0_hi + 2 * M : ℕ) : ℝ) := by
        push_cast; linarith only [hB0hi_ge, Nat.cast_nonneg (α := ℝ) M, hRk]
      nlinarith only [hA, hB, hRk]
    have h2 : Real.sqrt (R_k ^ 2 - ((A₀ + 12 * M : ℕ) : ℝ) ^ 2 - ((B0_hi + 6 * M : ℕ) : ℝ) ^ 2) ≤
        (23 / 100 : ℝ) * R_k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (23 / 100 : ℝ) * R_k)]
      refine Real.sqrt_le_sqrt ?_
      have hA : (249 / 1000 : ℝ) * R_k ≤ ((A₀ + 12 * M : ℕ) : ℝ) := by
        push_cast; linarith only [hA0_ge, Nat.cast_nonneg (α := ℝ) M, hRk]
      have hB : (944 / 1000 : ℝ) * R_k ≤ ((B0_hi + 6 * M : ℕ) : ℝ) := by
        push_cast; linarith only [hB0hi_ge, Nat.cast_nonneg (α := ℝ) M, hRk]
      nlinarith only [hA, hB, hRk]
    linarith only [h1, h2, hw3_hi, hw4_lo, Nat.cast_nonneg (α := ℝ) N₀, hRk]
  obtain ⟨B₀_prev, hBp_lo, hBp_lt_hi, hfC_prev, hfC_cur⟩ :=
    exists_crossing_ge_lt fC hB0_lt hfC_lo hfC_hi
  set B₀ : ℕ := B₀_prev + 1
  have hB0_lo : B0_lo ≤ B₀ := by omega
  have hB0_le : B₀ ≤ B0_hi := Nat.succ_le_of_lt hBp_lt_hi
  have hBp_le : B₀_prev ≤ B0_hi := le_of_lt hBp_lt_hi
  have hcstep : fC B₀_prev - fC B₀ ≤ 13 := by
    have hb0 := hbox B₀_prev 0 hBp_lo hBp_le (Nat.zero_le _)
    have hb1 := hbox B₀ 0 hB0_lo hB0_le (Nat.zero_le _)
    have hB1_r : ((B₀_prev + 2 * M : ℕ) : ℝ) ≤ (948 / 1000 : ℝ) * R_k := by
      have : (B₀_prev : ℝ) ≤ (B0_hi : ℝ) := by exact_mod_cast hBp_le
      push_cast; linarith only [this, hB0hi_le, hM_R]
    have hB2_r : ((B₀_prev + 6 * M : ℕ) : ℝ) ≤ (953 / 1000 : ℝ) * R_k := by
      have : (B₀_prev : ℝ) ≤ (B0_hi : ℝ) := by exact_mod_cast hBp_le
      push_cast; linarith only [this, hB0hi_le, hM_R]
    have hd1 : w (A₀ + 2 * M) (B₀_prev + 2 * M) - w (A₀ + 2 * M) (B₀ + 2 * M) ≤ 6 := by
      have h1 := hb0.2.2.2.2.2.2.2.2.1; have h2 := hb1.2.2.2.2.2.2.2.2.1
      simp only [add_zero] at h1 h2
      have hpos : 0 < w (A₀ + 2 * M) (B₀_prev + 2 * M) + w (A₀ + 2 * M) (B₀ + 2 * M) := by
        linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.2.2.2.2.2.2.1; simp only [add_zero] at this; linarith only [this])
        (by have := hb1.2.2.2.2.2.2.1; simp only [add_zero] at this; linarith only [this]) hpos,
        div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((A₀ + 2 * M : ℕ) : ℝ) ^ 2 - ((B₀_prev + 2 * M : ℕ) : ℝ) ^ 2) -
          (R_k ^ 2 - ((A₀ + 2 * M : ℕ) : ℝ) ^ 2 - ((B₀ + 2 * M : ℕ) : ℝ) ^ 2) =
          2 * ((B₀_prev + 2 * M : ℕ) : ℝ) + 1 := by
        dsimp only [B₀]; push_cast; ring
      rw [hnum]; nlinarith only [h1, h2, hB1_r, hRk]
    have hd2 : w (A₀ + 12 * M) (B₀_prev + 6 * M) - w (A₀ + 12 * M) (B₀ + 6 * M) ≤ 7 := by
      have h1 := hb0.2.2.2.2.2.2.2.2.2.2.1; have h2 := hb1.2.2.2.2.2.2.2.2.2.2.1
      simp only [Nat.sub_zero] at h1 h2
      have hpos : 0 < w (A₀ + 12 * M) (B₀_prev + 6 * M) + w (A₀ + 12 * M) (B₀ + 6 * M) := by
        linarith only [h1, h2, hRk]
      dsimp only [w] at hpos h1 h2 ⊢
      rw [sqrt_sub_sqrt_eq_div
        (by have := hb0.2.2.2.2.2.2.2.1; simp only [Nat.sub_zero] at this; linarith only [this])
        (by have := hb1.2.2.2.2.2.2.2.1; simp only [Nat.sub_zero] at this; linarith only [this])
        hpos, div_le_iff₀ hpos]
      have hnum : (R_k ^ 2 - ((A₀ + 12 * M : ℕ) : ℝ) ^ 2 - ((B₀_prev + 6 * M : ℕ) : ℝ) ^ 2) -
          (R_k ^ 2 - ((A₀ + 12 * M : ℕ) : ℝ) ^ 2 - ((B₀ + 6 * M : ℕ) : ℝ) ^ 2) =
          2 * ((B₀_prev + 6 * M : ℕ) : ℝ) + 1 := by
        dsimp only [B₀]; push_cast; ring
      rw [hnum]; nlinarith only [h1, h2, hB2_r, hRk]
    dsimp only [fC]; linarith only [hd1, hd2]
  have hB0_le_r : (B₀ : ℝ) ≤ (945 / 1000 : ℝ) * R_k := by
    have : (B₀ : ℝ) ≤ (B0_hi : ℝ) := by exact_mod_cast hB0_le
    linarith only [this, hB0hi_le]
  have hbox_t : ∀ t : ℕ, t ≤ 4 * M →
      ((A₀ + 2 * M + t : ℕ) : ℝ) ^ 2 + ((B₀ + 2 * M : ℕ) : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      ((A₀ + 12 * M - t : ℕ) : ℝ) ^ 2 + ((B₀ + 6 * M : ℕ) : ℝ) ^ 2 ≤ R_k ^ 2 ∧
      (17 / 100 : ℝ) * R_k ≤ w (A₀ + 2 * M + t) (B₀ + 2 * M) ∧
      w (A₀ + 2 * M + t) (B₀ + 2 * M) ≤ (37 / 100 : ℝ) * R_k ∧
      (14 / 100 : ℝ) * R_k ≤ w (A₀ + 12 * M - t) (B₀ + 6 * M) := fun t ht => by
    have hb := hbox B₀ t hB0_lo hB0_le ht
    exact ⟨hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨t, ht_le, hres⟩ := odd_prop_fine_search hRk hM_le hM_lo hM_R hA0_le hB0_le_r hbox_t
    (le_of_lt hfC_cur) (by linarith only [hfC_prev, hcstep])
  have hbt := hbox B₀ t hB0_lo hB0_le ht_le
  set A₁ : ℕ := A₀ + 2 * M + t
  set A₂ : ℕ := A₀ + 12 * M - t
  set B₁ : ℕ := B₀ + 2 * M
  set B₂ : ℕ := B₀ + 6 * M
  have hres_le1 : |w A₁ B₁ + w A₂ B₂ + w A₃ B₃ - w A₄ B₄ - (N₀ : ℝ)| ≤ 1 :=
    hres.trans ((div_le_one hsq_pos).mpr (by linarith only [hsq_ge]))
  have hΩ_lo : -(1 : ℝ) ≤ w A₁ B₁ + w A₂ B₂ + w A₃ B₃ - w A₄ B₄ := by
    linarith only [(abs_le.mp hres_le1).1, Nat.cast_nonneg (α := ℝ) N₀]
  have hΩ_hi : w A₁ B₁ + w A₂ B₂ + w A₃ B₃ - w A₄ B₄ ≤ R_k / 8000 + 1 := by
    linarith only [(abs_le.mp hres_le1).2, hN_R]
  have hA1_c : (A₁ : ℝ) = (A₀ : ℝ) + 2 * (M : ℝ) + (t : ℝ) := by dsimp only [A₁]; push_cast; ring
  have hA2_c : (A₂ : ℝ) = (A₀ : ℝ) + 12 * (M : ℝ) - (t : ℝ) := by
    dsimp only [A₂]; rw [Nat.cast_sub (by omega : t ≤ A₀ + 12 * M)]; push_cast; ring
  have hB1_c : (B₁ : ℝ) = (B₀ : ℝ) + 2 * (M : ℝ) := by dsimp only [B₁]; push_cast; ring
  have hB2_c : (B₂ : ℝ) = (B₀ : ℝ) + 6 * (M : ℝ) := by dsimp only [B₂]; push_cast; ring
  have ht_r : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht_le
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have hB0_lo_r : (90 / 100 : ℝ) * R_k - 1 < (B₀ : ℝ) := by
    have : (B0_lo : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB0_lo
    linarith only [this, hB0lo_ge]
  have hw1_lo := hbt.2.2.2.2.2.2.2.2.1; have hw1_hi := hbt.2.2.2.2.2.2.2.2.2.1
  have hw2_lo := hbt.2.2.2.2.2.2.2.2.2.2.1; have hw2_hi := hbt.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨A₁, A₂, B₁, B₂, hbt.1, hbt.2.1, hA3_ge1, hA4_ge1, hbt.2.2.1, hbt.2.2.2.1,
    hB3_ge1, hB4_ge1, hbt.2.2.2.2.1, hbt.2.2.2.2.2.1, hbt.2.2.2.2.2.2.1,
    hbt.2.2.2.2.2.2.2.1, h3_sq, h4_sq, hw1_lo, hw2_lo, hw3_lo, hw4_lo, hw4_hi, hres,
    odd_prop_quad_spurious_bounds hRk hsq_ge hsq_le hM_lo hM_R hA0_le hA0_ge hB0_lo_r
      hA1_c hA2_c hA3_lo hA4_ge hA4_le hB1_c hB2_c hB3_c hB3_lo hB3_hi hB4_ge hB4_le
      ht_nn ht_r (Nat.cast_nonneg Q) hw1_lo hw1_hi hw2_lo hw2_hi hw3_lo hw3_hi hw4_lo
      hw4_hi hΩ_hi⟩

/-- Zero-phase-search determinant lower bound for odd `m`:
shifting `A₄` by `+1` moves `ω₄` by `Δω₄ ∈ [1/4, 3/4]`, so `|sin(π Δω₄)| ≥ 1/2`. -/
lemma odd_prop_phase_det {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k) :
    let B₄ : ℕ := Nat.floor ((40 / 100 : ℝ) * R_k)
    let A₄0 : ℕ := Nat.floor ((35 / 100 : ℝ) * R_k)
    let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
    (1 : ℝ) / 2 ≤ |Real.sin (Real.pi * (w A₄0 B₄ - w (A₄0 + 1) B₄))| := by
  intro B₄ A₄0 w
  have hB4_le : (B₄ : ℝ) ≤ (40 / 100 : ℝ) * R_k := Nat.floor_le (by positivity)
  have hB4_ge : (40 / 100 : ℝ) * R_k - 1 < (B₄ : ℝ) := by
    dsimp only [B₄]; have := Nat.lt_floor_add_one ((40 / 100 : ℝ) * R_k); linarith only [this]
  have hA0_le : (A₄0 : ℝ) ≤ (35 / 100 : ℝ) * R_k := Nat.floor_le (by positivity)
  have hA0_ge : (35 / 100 : ℝ) * R_k - 1 < (A₄0 : ℝ) := by
    dsimp only [A₄0]; have := Nat.lt_floor_add_one ((35 / 100 : ℝ) * R_k); linarith only [this]
  have hB4_nn : (0 : ℝ) ≤ (B₄ : ℝ) := Nat.cast_nonneg _
  have hA0_nn : (0 : ℝ) ≤ (A₄0 : ℝ) := Nat.cast_nonneg _
  have hw0_lo : (83 / 100 : ℝ) * R_k ≤ w A₄0 B₄ := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (83 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA0_nn, hA0_le, hB4_nn, hB4_le, hRk])
  have hw0_hi : w A₄0 B₄ ≤ (86 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (86 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hA0_ge, hB4_ge, hRk])
  have hw1_lo : (83 / 100 : ℝ) * R_k ≤ w (A₄0 + 1) B₄ := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (83 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hA0_nn, hA0_le, hB4_nn, hB4_le, hRk])
  have hw1_hi : w (A₄0 + 1) B₄ ≤ (86 / 100 : ℝ) * R_k := by
    dsimp only [w]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (86 / 100 : ℝ) * R_k)]
    exact Real.sqrt_le_sqrt (by push_cast; nlinarith only [hA0_ge, hB4_ge, hRk])
  have hpos : 0 < w A₄0 B₄ + w (A₄0 + 1) B₄ := by linarith only [hw0_lo, hw1_lo, hRk]
  have hdiff : w A₄0 B₄ - w (A₄0 + 1) B₄ = (2 * (A₄0 : ℝ) + 1) / (w A₄0 B₄ + w (A₄0 + 1) B₄) := by
    dsimp only [w]
    rw [sqrt_sub_sqrt_eq_div (by nlinarith only [hA0_nn, hA0_le, hB4_nn, hB4_le, hRk])
      (by push_cast; nlinarith only [hA0_nn, hA0_le, hB4_nn, hB4_le, hRk]) hpos]
    congr 1; push_cast; ring
  have hlo : (1 / 4 : ℝ) ≤ w A₄0 B₄ - w (A₄0 + 1) B₄ := by
    rw [hdiff, le_div_iff₀ hpos]; linarith only [hA0_ge, hw0_hi, hw1_hi, hRk]
  have hhi : w A₄0 B₄ - w (A₄0 + 1) B₄ ≤ 3 / 4 := by
    rw [hdiff, div_le_iff₀ hpos]; linarith only [hA0_le, hw0_lo, hw1_lo, hRk]
  exact (half_le_sin_pi_mul hlo hhi).trans (le_abs_self _)

/-- Step 1 (axial isolation) for odd-`m` propagating resonance (pure `ℕ` mode indices + `fin8`). -/
private lemma odd_prop_axial_step {L k M_G M_dG E_lin : ℝ} (hL : 0 < L)
    (hMG_nn : 0 ≤ M_G) (hMdG_nn : 0 ≤ M_dG)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi) {r : ℕ}
    {G : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_0 : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 G x| ≤ M_dG)
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃) (hA4 : 1 ≤ A₄)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃) (hB4 : 1 ≤ B₄)
    (hω₀_ge : (99 / 100 : ℝ) * (Real.pi * (k * L / Real.pi) / L) ≤ wgPropFreq L k 0 0)
    (hw1_lo : (17 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2))
    (hw2_lo : (14 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2))
    (hw3_lo : (28 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hw4_lo : (83 / 100 : ℝ) * (k * L / Real.pi) ≤
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2))
    (hwsum_le :
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) +
      Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) ≤
      (175 / 100 : ℝ) * (k * L / Real.pi))
    (hax2 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)|)
    (hax3 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)|)
    (hax4 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)|)
    (hax5 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)|)
    (hax6 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)|)
    (hax7 : (20 / 100 : ℝ) * (k * L / Real.pi) ≤
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)|)
    (hI_raw :
      let H_A : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L)
      let H_B : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L)
      |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
        Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
         Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
         Real.sin (wgPropFreq L k (A₃ - 1) (B₃ - 1) * (x 0 + L / 2)) *
         Real.sin (wgPropFreq L k (A₄ - 1) (B₄ - 1) * (L / 2 - x 0)))| ≤
      (L / 2) ^ 4 * E_lin) :
    let R_k := k * L / Real.pi
    let ω₁ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
    let ω₂ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
    let ω₃ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
    let ω₄ := wgPropFreq L k (A₄ - 1) (B₄ - 1)
    let H_A : R3 → ℝ := fun x =>
      Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L)
    let H_B : R3 → ℝ := fun x =>
      Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L)
    let E_ibp := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
    |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
      Real.cos ((ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L)| ≤
      (4 : ℝ) ^ r * (8 * (L / 2) ^ 4 * E_lin + 195 * E_ibp) := by
  intro R_k ω₁ ω₂ ω₃ ω₄ H_A H_B E_ibp
  have ⟨_, hsq_le, _, _⟩ := dfh_Rk_basic_bounds hRk
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := Real.sqrt_pos.mpr hRk_pos
  set ω₀ : ℝ := wgPropFreq L k 0 0
  set w1 : ℝ := Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2)
  set w2 : ℝ := Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2)
  set w3 : ℝ := Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2)
  set w4 : ℝ := Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)
  have hω1_eq : ω₁ = (Real.pi / L) * w1 := wgPropFreq_eq_scaled hL hA1 hB1
  have hω2_eq : ω₂ = (Real.pi / L) * w2 := wgPropFreq_eq_scaled hL hA2 hB2
  have hω3_eq : ω₃ = (Real.pi / L) * w3 := wgPropFreq_eq_scaled hL hA3 hB3
  have hω4_eq : ω₄ = (Real.pi / L) * w4 := wgPropFreq_eq_scaled hL hA4 hB4
  set H_AB : R3 → ℝ := fun x => H_A x * H_B x
  have hHA_c : Continuous H_A := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 1 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact (((hc _).mul (hc _)).mul (hc _)).mul (hc _)
  have hHB_c : Continuous H_B := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 2 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact (((hc _).mul (hc _)).mul (hc _)).mul (hc _)
  have hHAB_c : Continuous H_AB := hHA_c.mul hHB_c
  have hHAB_b : ∀ x : R3, |H_AB x| ≤ 1 := fun x => by
    dsimp only [H_AB, H_A, H_B]
    have h4 : ∀ a b c d : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 → |a * b * c * d| ≤ 1 :=
      fun a b c d ha hb hc hd => by
        rw [abs_mul, abs_mul, abs_mul]
        calc _ ≤ 1 * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul ha hb (abs_nonneg _)
              zero_le_one) hc (abs_nonneg _) (by norm_num)) hd (abs_nonneg _) (by norm_num)
          _ = 1 := by ring
    rw [abs_mul]
    exact (mul_le_mul (h4 _ _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
      (h4 _ _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (Real.abs_sin_le_one _)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hHAB_indep0 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      H_AB (boxPoint b3 0 t y) = H_AB (boxPoint b3 0 0 y) := fun y t => by
    have h1 : ∀ s : ℝ, (boxPoint b3 0 s y) (1 : Fin 3) = y 0 := fun s => by
      have h01 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
      rw [← sl_inner_b3, ← h01, boxPoint_inner_succAbove]
    have h2 : ∀ s : ℝ, (boxPoint b3 0 s y) (2 : Fin 3) = y 1 := fun s => by
      have h02 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
      rw [← sl_inner_b3, ← h02, boxPoint_inner_succAbove]
    dsimp only [H_AB, H_A, H_B]; rw [h1 t, h1 0, h2 t, h2 0]
  let Ω_vec : Fin 8 → ℝ := fin8
    (ω₁ + ω₂ + ω₃ - ω₄) (ω₁ + ω₂ + ω₃ + ω₄) (ω₁ + ω₂ - ω₃ - ω₄) (ω₁ + ω₂ - ω₃ + ω₄)
    (ω₁ - ω₂ + ω₃ - ω₄) (ω₁ - ω₂ + ω₃ + ω₄) (ω₁ - ω₂ - ω₃ - ω₄) (ω₁ - ω₂ - ω₃ + ω₄)
  let φ_vec : Fin 8 → ℝ := fin8
    (ω₄ * L) (-ω₄ * L) (ω₄ * L) (-ω₄ * L) (ω₄ * L) (-ω₄ * L) (ω₄ * L) (-ω₄ * L)
  let sgn8 : Fin 8 → ℝ := fin8 1 (-1) (-1) 1 (-1) 1 1 (-1)
  have hax_id : ∀ x : R3,
      Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
        Real.sin (ω₃ * (x 0 + L / 2)) * Real.sin (ω₄ * (L / 2 - x 0)) =
      (1 / 8 : ℝ) * ∑ j : Fin 8, sgn8 j * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j) :=
    fun x => by
      rw [sin_mul_four_eq, Fin.sum_univ_eight]
      dsimp only [sgn8, Ω_vec, φ_vec, fin8]
      have h0 : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) + ω₃ * (x 0 + L / 2) +
          ω₄ * (L / 2 - x 0) = (ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L := by ring
      have h1 : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) + ω₃ * (x 0 + L / 2) -
          ω₄ * (L / 2 - x 0) = (ω₁ + ω₂ + ω₃ + ω₄) * (x 0 + L / 2) + -ω₄ * L := by ring
      have h2 : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) - ω₃ * (x 0 + L / 2) +
          ω₄ * (L / 2 - x 0) = (ω₁ + ω₂ - ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L := by ring
      have h3 : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) - ω₃ * (x 0 + L / 2) -
          ω₄ * (L / 2 - x 0) = (ω₁ + ω₂ - ω₃ + ω₄) * (x 0 + L / 2) + -ω₄ * L := by ring
      have h4 : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) + ω₃ * (x 0 + L / 2) +
          ω₄ * (L / 2 - x 0) = (ω₁ - ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L := by ring
      have h5 : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) + ω₃ * (x 0 + L / 2) -
          ω₄ * (L / 2 - x 0) = (ω₁ - ω₂ + ω₃ + ω₄) * (x 0 + L / 2) + -ω₄ * L := by ring
      have h6 : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) - ω₃ * (x 0 + L / 2) +
          ω₄ * (L / 2 - x 0) = (ω₁ - ω₂ - ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L := by ring
      have h7 : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) - ω₃ * (x 0 + L / 2) -
          ω₄ * (L / 2 - x 0) = (ω₁ - ω₂ - ω₃ + ω₄) * (x 0 + L / 2) + -ω₄ * L := by ring
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; ring
  have hΩ_le : ∀ j : Fin 8, |Ω_vec j| ≤ (192 / 100 : ℝ) * (Real.pi * R_k / L) := fun j => by
    have hpiL : 0 < Real.pi / L := by positivity
    have htot : w1 + w2 + w3 + w4 ≤ (192 / 100 : ℝ) * R_k := by linarith only [hwsum_le, hRk]
    have hbd : ∀ s2 s3 s4 : ℝ, |s2| = 1 → |s3| = 1 → |s4| = 1 →
        |ω₁ + s2 * ω₂ + s3 * ω₃ + s4 * ω₄| ≤ (192 / 100 : ℝ) * (Real.pi * R_k / L) := by
      intro s2 s3 s4 hs2 hs3 hs4
      rw [show ω₁ + s2 * ω₂ + s3 * ω₃ + s4 * ω₄ = (Real.pi / L) * (w1 + s2 * w2 + s3 * w3 + s4 * w4)
        by rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring, abs_mul, abs_of_pos hpiL]
      have h1 := abs_add_le (w1 + s2 * w2 + s3 * w3) (s4 * w4)
      have h2 := abs_add_le (w1 + s2 * w2) (s3 * w3)
      have h3 := abs_add_le w1 (s2 * w2)
      rw [abs_mul, hs4, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      rw [abs_mul, hs3, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
      rw [abs_mul, hs2, one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)] at h3
      calc (Real.pi / L) * |w1 + s2 * w2 + s3 * w3 + s4 * w4|
          ≤ (Real.pi / L) * ((192 / 100 : ℝ) * R_k) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3, htot]) hpiL.le
        _ = _ := by ring
    fin_cases j
    · convert hbd 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) using 2
      dsimp [Ω_vec, fin8]; ring
    · convert hbd 1 1 1 (by norm_num) (by norm_num) (by norm_num) using 2; dsimp [Ω_vec, fin8]; ring
    · convert hbd 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) using 2
      dsimp [Ω_vec, fin8]; ring
    · convert hbd 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) using 2
      dsimp [Ω_vec, fin8]; ring
    · convert hbd (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) using 2
      dsimp [Ω_vec, fin8]; ring
    · convert hbd (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) using 2
      dsimp [Ω_vec, fin8]; ring
    · convert hbd (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) using 2
      dsimp [Ω_vec, fin8]; ring
    · convert hbd (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) using 2
      dsimp [Ω_vec, fin8]; ring
  have hΩ_gap : ∀ j : Fin 8, j ≠ 0 → (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |Ω_vec j| := by
    intro j hj
    have hpiL : 0 < Real.pi / L := by positivity
    have hstep : ∀ v : ℝ, (20 / 100 : ℝ) * R_k ≤ |v| →
        (20 / 100 : ℝ) * (Real.pi * R_k / L) ≤ |(Real.pi / L) * v| := fun v hv => by
      rw [abs_mul, abs_of_pos hpiL]
      calc (20 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((20 / 100 : ℝ) * R_k) := by ring
        _ ≤ (Real.pi / L) * |v| := mul_le_mul_of_nonneg_left hv hpiL.le
    fin_cases j
    · exact absurd rfl hj
    · change _ ≤ |ω₁ + ω₂ + ω₃ + ω₄|
      rw [show ω₁ + ω₂ + ω₃ + ω₄ = (Real.pi / L) * (w1 + w2 + w3 + w4) by
        rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring]
      exact hstep _ (by rw [abs_of_pos (by linarith only [hw1_lo, hw2_lo, hw3_lo, hw4_lo, hRk])]
                        linarith only [hw1_lo, hw2_lo, hw3_lo, hw4_lo, hRk])
    · change _ ≤ |ω₁ + ω₂ - ω₃ - ω₄|
      rw [show ω₁ + ω₂ - ω₃ - ω₄ = (Real.pi / L) * (w1 + w2 - w3 - w4) by
        rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring]
      exact hstep _ hax2
    · change _ ≤ |ω₁ + ω₂ - ω₃ + ω₄|
      rw [show ω₁ + ω₂ - ω₃ + ω₄ = (Real.pi / L) * (w1 + w2 - w3 + w4) by
        rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring]
      exact hstep _ hax3
    · change _ ≤ |ω₁ - ω₂ + ω₃ - ω₄|
      rw [show ω₁ - ω₂ + ω₃ - ω₄ = (Real.pi / L) * (w1 - w2 + w3 - w4) by
        rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring]
      exact hstep _ hax4
    · change _ ≤ |ω₁ - ω₂ + ω₃ + ω₄|
      rw [show ω₁ - ω₂ + ω₃ + ω₄ = (Real.pi / L) * (w1 - w2 + w3 + w4) by
        rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring]
      exact hstep _ hax5
    · change _ ≤ |ω₁ - ω₂ - ω₃ - ω₄|
      rw [show ω₁ - ω₂ - ω₃ - ω₄ = (Real.pi / L) * (w1 - w2 - w3 - w4) by
        rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring]
      exact hstep _ hax6
    · change _ ≤ |ω₁ - ω₂ - ω₃ + ω₄|
      rw [show ω₁ - ω₂ - ω₃ + ω₄ = (Real.pi / L) * (w1 - w2 - w3 + w4) by
        rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring]
      exact hstep _ hax7
  have hfillDC_le1 : fillerDC r ≤ 1 := by
    unfold fillerDC; rw [div_le_one (by positivity)]
    have h1 : (Finset.univ.filter (fun σ : Fin (2 * r) → Bool =>
        (∑ i : Fin (2 * r), if σ i then (1 : ℤ) else -1) = 0)).card ≤
        Fintype.card (Fin (2 * r) → Bool) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin (2 * r) → Bool) = 4 ^ r := by simp [pow_mul]
    rw [h2] at h1; exact_mod_cast h1
  let Jf : Fin 8 → ℝ := fun j => ∫ x in boxSetND b3 L, G x * H_AB x *
    (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
    Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)
  let Jc : Fin 8 → ℝ := fun j => ∫ x in boxSetND b3 L, G x * H_AB x *
    Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)
  have hsplit : (∫ x in boxSetND b3 L, G x * H_AB x *
      Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
      (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
       Real.sin (ω₃ * (x 0 + L / 2)) * Real.sin (ω₄ * (L / 2 - x 0)))) =
      (1 / 8 : ℝ) * ∑ j : Fin 8, sgn8 j * (Jf j + fillerDC r * Jc j) := by
    have hc_f : ∀ j : Fin 8, Continuous (fun x : R3 => G x * H_AB x *
        (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
        Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)) := fun j =>
      (((hG_cd1.continuous.mul hHAB_c).mul
        (((Real.continuous_sin.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).pow
          (2 * r)).sub continuous_const)).mul
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)).add
          continuous_const)))
    have hc_c : ∀ j : Fin 8, Continuous (fun x : R3 => G x * H_AB x *
        Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)) := fun j =>
      (hG_cd1.continuous.mul hHAB_c).mul
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)).add
          continuous_const))
    let T : Fin 8 → R3 → ℝ := fun j x => sgn8 j * (G x * H_AB x *
      (Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) - fillerDC r) *
      Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j) +
      fillerDC r * (G x * H_AB x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)))
    have hiT : ∀ j ∈ (Finset.univ : Finset (Fin 8)), IntegrableOn (T j) (boxSetND b3 L) volume :=
      fun j _ => ((integrableOn_boxSetND_of_continuousR b3 L (hc_f j)).add
        ((integrableOn_boxSetND_of_continuousR b3 L (hc_c j)).const_mul _)).const_mul _
    have hpt : ∀ x : R3, G x * H_AB x * Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
         Real.sin (ω₃ * (x 0 + L / 2)) * Real.sin (ω₄ * (L / 2 - x 0))) =
        (1 / 8 : ℝ) * ∑ j : Fin 8, T j x := fun x => by
      rw [hax_id x, mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => by dsimp only [T]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      sl_integral_finset_sum Finset.univ (f := T) hiT]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [T, Jf, Jc]
    rw [integral_const_mul, integral_add (integrableOn_boxSetND_of_continuousR b3 L (hc_f j))
      ((integrableOn_boxSetND_of_continuousR b3 L (hc_c j)).const_mul _), integral_const_mul]
  have hI_raw' : |∫ x in boxSetND b3 L, G x * H_AB x *
      Real.sin (ω₀ * (x 0 + L / 2)) ^ (2 * r) *
        (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
          Real.sin (ω₃ * (x 0 + L / 2)) * Real.sin (ω₄ * (L / 2 - x 0)))| ≤
      (L / 2) ^ 4 * E_lin := by
    simpa only [H_AB] using hI_raw
  rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hI_raw'
  have h8raw : |∑ j : Fin 8, sgn8 j * (Jf j + fillerDC r * Jc j)| ≤ 8 * (L / 2) ^ 4 * E_lin := by
    linarith only [hI_raw']
  have hJf_bd : ∀ j : Fin 8, |Jf j| ≤ 20 * E_ibp := fun j => by
    have h1 := abs_boxIntegral_mul_filler_osc_cos_le hL hRk_pos hMG_nn hMdG_nn zero_le_one
      hω₀_ge (hΩ_le j) r hG_cd1 hHAB_c hHAB_indep0 (fun x _ => hHAB_b x) hG_b hdG_0 (φ := φ_vec j)
    refine h1.trans ?_
    have hle : (1 / 20 : ℝ) * (Real.pi * Real.sqrt R_k / L) ≤
        (6 / 100 : ℝ) * (Real.pi * R_k / L) := by
      have hsq_R : Real.sqrt R_k ≤ R_k := by linarith only [hsq_le, hRk]
      have hmul : Real.pi * Real.sqrt R_k / L ≤ Real.pi * R_k / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_R Real.pi_pos.le) hL.le
      have hpos_r : 0 ≤ Real.pi * R_k / L := by positivity
      linarith only [hmul, hpos_r]
    calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((6 / 100 : ℝ) * (Real.pi * R_k / L))
        ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((1 / 20 : ℝ) * (Real.pi * Real.sqrt R_k / L)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hle
      _ = 20 * E_ibp := by
          dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
  have hJc_bd : ∀ j : Fin 8, j ≠ 0 → |Jc j| ≤ 5 * E_ibp := fun j hj => by
    have hgap := hΩ_gap j hj
    have hne : Ω_vec j ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hgap
      have : (0 : ℝ) < (20 / 100 : ℝ) * (Real.pi * R_k / L) := by positivity
      linarith only [this, hgap]
    have h1 := abs_boxIntegral_mul_cos_coord_le hL hMG_nn hMdG_nn zero_le_one hne 0
      hG_cd1 hHAB_c hHAB_indep0 (fun x _ => hHAB_b x) hG_b hdG_0 (φ := φ_vec j)
    refine h1.trans ?_
    have hgap2 : (1 / 5 : ℝ) * (Real.pi * Real.sqrt R_k / L) ≤ |Ω_vec j| := by
      have hsq_R : Real.sqrt R_k ≤ R_k := by linarith only [hsq_le, hRk]
      have hmul : Real.pi * Real.sqrt R_k / L ≤ Real.pi * R_k / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_R Real.pi_pos.le) hL.le
      linarith only [hmul, hgap]
    calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Ω_vec j|
        ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / ((1 / 5 : ℝ) * (Real.pi * Real.sqrt R_k / L)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hgap2
      _ = 5 * E_ibp := by
          dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
  have hsgn_abs : ∀ j : Fin 8, |sgn8 j| = 1 := fun j => by fin_cases j <;> norm_num [sgn8, fin8]
  set I_res_AB : ℝ := Jc 0
  have hsum_split : ∑ j : Fin 8, sgn8 j * (Jf j + fillerDC r * Jc j) =
      fillerDC r * I_res_AB + (∑ j : Fin 8, sgn8 j * Jf j) +
      ∑ j ∈ Finset.univ.erase (0 : Fin 8), sgn8 j * (fillerDC r * Jc j) := by
    have h1 : ∀ j : Fin 8, sgn8 j * (Jf j + fillerDC r * Jc j) =
        sgn8 j * Jf j + sgn8 j * (fillerDC r * Jc j) := fun j => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib,
      ← Finset.add_sum_erase Finset.univ (fun j => sgn8 j * (fillerDC r * Jc j))
        (Finset.mem_univ (0 : Fin 8))]
    have h0 : sgn8 0 * (fillerDC r * Jc 0) = fillerDC r * I_res_AB := by
      dsimp only [sgn8, fin8, I_res_AB]; ring
    rw [h0]; ring
  have hsum_Jf : |∑ j : Fin 8, sgn8 j * Jf j| ≤ 160 * E_ibp := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 8)), |sgn8 j * Jf j| ≤ 20 * E_ibp :=
      fun j _ => by rw [abs_mul, hsgn_abs j, one_mul]; exact hJf_bd j
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring_nf; rfl
  have hsum_Jc : |∑ j ∈ Finset.univ.erase (0 : Fin 8), sgn8 j * (fillerDC r * Jc j)| ≤
      35 * E_ibp := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.univ.erase (0 : Fin 8),
        |sgn8 j * (fillerDC r * Jc j)| ≤ 5 * E_ibp := fun j hj => by
      rw [abs_mul, hsgn_abs j, one_mul, abs_mul, abs_of_pos (fillerDC_pos r)]
      exact (mul_le_mul hfillDC_le1 (hJc_bd j (Finset.mem_erase.mp hj).1)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    norm_num; ring_nf; rfl
  have hfill_res : |fillerDC r * I_res_AB| ≤ 8 * (L / 2) ^ 4 * E_lin + 195 * E_ibp := by
    have hrew : fillerDC r * I_res_AB = (∑ j : Fin 8, sgn8 j * (Jf j + fillerDC r * Jc j)) -
        ((∑ j : Fin 8, sgn8 j * Jf j) +
         ∑ j ∈ Finset.univ.erase (0 : Fin 8), sgn8 j * (fillerDC r * Jc j)) := by
      linarith only [hsum_split]
    rw [hrew]
    have h1 := abs_sub (∑ j : Fin 8, sgn8 j * (Jf j + fillerDC r * Jc j))
      ((∑ j : Fin 8, sgn8 j * Jf j) +
       ∑ j ∈ Finset.univ.erase (0 : Fin 8), sgn8 j * (fillerDC r * Jc j))
    have h2 := abs_add_le (∑ j : Fin 8, sgn8 j * Jf j)
      (∑ j ∈ Finset.univ.erase (0 : Fin 8), sgn8 j * (fillerDC r * Jc j))
    linarith only [h1, h2, h8raw, hsum_Jf, hsum_Jc]
  rw [abs_mul, abs_of_pos (fillerDC_pos r)] at hfill_res
  have h1 : (1 / (4 : ℝ) ^ r) * |I_res_AB| ≤ 8 * (L / 2) ^ 4 * E_lin + 195 * E_ibp :=
    (mul_le_mul_of_nonneg_right (fillerDC_ge r) (abs_nonneg _)).trans hfill_res
  have h4r : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
  calc |I_res_AB| = (4 : ℝ) ^ r * ((1 / (4 : ℝ) ^ r) * |I_res_AB|) := by field_simp [h4r.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h4r.le

/-- Steps 2–4 (transverse `j = 2, 1` isolation + axial frequency shift) for odd-`m` resonance. -/
private lemma odd_prop_transverse_shift_step {L k M_G M_dG E_lin : ℝ} (hL : 0 < L)
    (hMG_nn : 0 ≤ M_G) (hMdG_nn : 0 ≤ M_dG)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi) {r n₀ p q A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : ℕ}
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hA3 : 1 ≤ A₃) (hA4 : 1 ≤ A₄)
    (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂) (hB3 : 1 ≤ B₃) (hB4 : 1 ≤ B₄)
    (hAP : (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ) = (p : ℝ))
    (hBQ : (B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ) - (B₄ : ℝ) = (q : ℝ))
    (hres :
      |Real.sqrt ((k * L / Real.pi) ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
       Real.sqrt ((k * L / Real.pi) ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) - (n₀ : ℝ)| ≤
      400 / Real.sqrt (k * L / Real.pi))
    (hAg1 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)|)
    (hAg2 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ)|)
    (hAg3 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ)|)
    (hAg4 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)|)
    (hAg5 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ)|)
    (hAg6 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ)|)
    (hAg7 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ)|)
    (hBg1 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)|)
    (hBg2 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) - (B₄ : ℝ)|)
    (hBg3 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)|)
    (hBg4 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ)|)
    (hBg5 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)|)
    (hBg6 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)|)
    (hBg7 : 3 * Real.sqrt (k * L / Real.pi) ≤ |(B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ)|)
    {G : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG)
    (hI_res_bd :
      let R_k := k * L / Real.pi
      let ω₁ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
      let ω₂ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
      let ω₃ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
      let ω₄ := wgPropFreq L k (A₄ - 1) (B₄ - 1)
      let H_A : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L)
      let H_B : R3 → ℝ := fun x =>
        Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L) *
        Real.sin (Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L)
      let E_ibp := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
      |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
        Real.cos ((ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L)| ≤
        (4 : ℝ) ^ r * (8 * (L / 2) ^ 4 * E_lin + 195 * E_ibp)) :
    let R_k := k * L / Real.pi
    let w4 := Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2)
    let C_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
      Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L) *
      Real.cos (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)
    let S_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
      Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L) *
      Real.sin (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)
    let E_freq : ℝ := (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
      400 * Real.pi * L ^ 3 * M_G) / Real.sqrt R_k
    |C_tgt * Real.cos (Real.pi * w4) - S_tgt * Real.sin (Real.pi * w4)| ≤
      (512 * (4 : ℝ) ^ r * (L / 2) ^ 4) * E_lin + (512 * (4 : ℝ) ^ r) * E_freq := by
  intro R_k w4 C_tgt S_tgt E_freq
  have hRk_pos : 0 < R_k := by linarith only [hRk]
  have hsq_pos : 0 < Real.sqrt R_k := Real.sqrt_pos.mpr hRk_pos
  set ω₁ : ℝ := wgPropFreq L k (A₁ - 1) (B₁ - 1)
  set ω₂ : ℝ := wgPropFreq L k (A₂ - 1) (B₂ - 1)
  set ω₃ : ℝ := wgPropFreq L k (A₃ - 1) (B₃ - 1)
  set ω₄ : ℝ := wgPropFreq L k (A₄ - 1) (B₄ - 1)
  set Ω_res : ℝ := ω₁ + ω₂ + ω₃ - ω₄
  have hω1_eq := wgPropFreq_eq_scaled hL (k := k) hA1 hB1
  have hω2_eq := wgPropFreq_eq_scaled hL (k := k) hA2 hB2
  have hω3_eq := wgPropFreq_eq_scaled hL (k := k) hA3 hB3
  have hω4_eq := wgPropFreq_eq_scaled hL (k := k) hA4 hB4
  have hω4L : ω₄ * L = Real.pi * w4 := by
    dsimp only [ω₄, w4]; rw [hω4_eq]; field_simp [hL.ne']; congr 1
    dsimp only [R_k]; field_simp [Real.pi_ne_zero]
  set H_A : R3 → ℝ := fun x =>
    Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L)
  set H_B : R3 → ℝ := fun x =>
    Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L)
  set H_ax : R3 → ℝ := fun x => Real.cos (Ω_res * (x 0 + L / 2) + ω₄ * L)
  have hHA_c : Continuous H_A := by
    have hc : ∀ c : ℝ, Continuous (fun x : R3 => Real.sin (Real.pi * c * (x 1 + L / 2) / L)) :=
      fun c => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L)
    exact (((hc _).mul (hc _)).mul (hc _)).mul (hc _)
  have hHA_b : ∀ x : R3, |H_A x| ≤ 1 := fun x => by
    dsimp only [H_A]; rw [abs_mul, abs_mul, abs_mul]
    calc _ ≤ 1 * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul (Real.abs_sin_le_one _)
          (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one) (Real.abs_sin_le_one _)
          (abs_nonneg _) (by norm_num)) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hHax_c : Continuous H_ax := Real.continuous_cos.comp
    ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
      continuous_const)).add continuous_const)
  have hHax_b : ∀ x : R3, |H_ax x| ≤ 1 := fun x => Real.abs_cos_le_one _
  set E_ibp : ℝ := L ^ 3 * (2 * M_G + L * M_dG) / (Real.pi * Real.sqrt R_k)
  have hEibp_nn : 0 ≤ E_ibp := by positivity
  let sgn8 : Fin 8 → ℝ := fin8 1 (-1) (-1) 1 (-1) 1 1 (-1)
  have hsgn_abs : ∀ j : Fin 8, |sgn8 j| = 1 := fun j => by fin_cases j <;> norm_num [sgn8, fin8]
  set I_res_AB : ℝ := ∫ x in boxSetND b3 L, G x * (H_A x * H_B x) * H_ax x
  -- Step 2: Expand H_B (j = 2)
  set I_res_Aq : ℝ := ∫ x in boxSetND b3 L, G x * H_A x * H_ax x *
    Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)
  have hI_Aq_bd : |I_res_Aq| ≤ 8 * |I_res_AB| + 3 * E_ibp := by
    let cB : Fin 8 → ℝ := fin8
      ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)) ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) - (B₄ : ℝ))
      ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)) ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ))
      ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)) (q : ℝ)
      ((B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)) ((B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ))
    have hB_exp : ∀ x : R3, H_B x = (1 / 8 : ℝ) * ∑ j : Fin 8, sgn8 j *
        Real.cos (Real.pi * cB j * (x 2 + L / 2) / L) := fun x => by
      dsimp only [H_B]; rw [sin_mul_four_eq, Fin.sum_univ_eight]; dsimp only [sgn8, cB, fin8]
      have h5 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L +
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * (q : ℝ) * (x 2 + L / 2) / L := by
        linear_combination (Real.pi * (x 2 + L / 2) / L) * hBQ
      have h0 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L +
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h1 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L +
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) - (B₄ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h2 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L -
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h3 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L -
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h4 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L +
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h6 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L -
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L + Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)) * (x 2 + L / 2) / L := by ring
      have h7 : Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L -
          Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L - Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L =
          Real.pi * ((B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ)) * (x 2 + L / 2) / L := by ring
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; ring
    have hH2_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (H_A (boxPoint b3 2 t y) * H_ax (boxPoint b3 2 t y)) =
        (H_A (boxPoint b3 2 0 y) * H_ax (boxPoint b3 2 0 y)) := fun y t => by
      have h0 : ∀ s : ℝ, (boxPoint b3 2 s y) (0 : Fin 3) = y 0 := fun s => by
        have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
        rw [← sl_inner_b3, ← h20, boxPoint_inner_succAbove]
      have h1 : ∀ s : ℝ, (boxPoint b3 2 s y) (1 : Fin 3) = y 1 := fun s => by
        have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
        rw [← sl_inner_b3, ← h21, boxPoint_inner_succAbove]
      dsimp only [H_A, H_ax]; rw [h0 t, h0 0, h1 t, h1 0]
    let JB : Fin 8 → ℝ := fun j => ∫ x in boxSetND b3 L, G x * (H_A x * H_ax x) *
      Real.cos (Real.pi * cB j * (x 2 + L / 2) / L)
    have hB_split : I_res_AB = (1 / 8 : ℝ) * ∑ j : Fin 8, sgn8 j * JB j := by
      let fB : Fin 8 → R3 → ℝ := fun j x => sgn8 j * (G x * (H_A x * H_ax x) *
        Real.cos (Real.pi * cB j * (x 2 + L / 2) / L))
      have hi : ∀ j ∈ (Finset.univ : Finset (Fin 8)), IntegrableOn (fB j) (boxSetND b3 L) volume :=
        fun j _ => (integrableOn_boxSetND_of_continuousR b3 L
          ((hG_cd1.continuous.mul (hHA_c.mul hHax_c)).mul (Real.continuous_cos.comp
            ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
              continuous_const)).div_const L)))).const_mul _
      have hpt : ∀ x : R3, G x * (H_A x * H_B x) * H_ax x =
          (1 / 8 : ℝ) * ∑ j : Fin 8, fB j x := fun x => by
        rw [hB_exp x]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [fB]; ring
      dsimp only [I_res_AB]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        sl_integral_finset_sum Finset.univ (f := fB) hi]
      congr 1; exact Finset.sum_congr rfl fun j _ => by dsimp only [fB, JB]; rw [integral_const_mul]
    have hJB_bd : ∀ j : Fin 8, j ≠ 5 → |JB j| ≤ (1 / 3 : ℝ) * E_ibp := fun j hj => by
      have hc_ge : 3 * Real.sqrt R_k ≤ |cB j| := by
        fin_cases j
        · exact hBg1
        · exact hBg2
        · exact hBg3
        · exact hBg4
        · exact hBg5
        · exact absurd rfl hj
        · exact hBg6
        · exact hBg7
      have hΩ_eq : ∀ x : R3, Real.pi * cB j * (x 2 + L / 2) / L =
          (Real.pi * cB j / L) * (x 2 + L / 2) + 0 := fun x => by ring
      dsimp only [JB]; simp_rw [hΩ_eq]
      have hgap : 3 * (Real.pi * Real.sqrt R_k / L) ≤ |Real.pi * cB j / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
        calc 3 * (Real.pi * Real.sqrt R_k / L) = Real.pi * (3 * Real.sqrt R_k) / L := by ring
          _ ≤ Real.pi * |cB j| / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge Real.pi_pos.le) hL.le
      have hne : Real.pi * cB j / L ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hgap
        have : (0 : ℝ) < 3 * (Real.pi * Real.sqrt R_k / L) := by positivity
        linarith only [this, hgap]
      have h1 := abs_boxIntegral_mul_cos_coord_le hL hMG_nn hMdG_nn zero_le_one hne 2
        hG_cd1 (hHA_c.mul hHax_c) hH2_indep
        (fun x _ => by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact (mul_le_mul (hHA_b x) (hHax_b x) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1))
        hG_b (hdG_b 2) (φ := 0)
      refine h1.trans ?_
      calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Real.pi * cB j / L|
          ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / (3 * (Real.pi * Real.sqrt R_k / L)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hgap
        _ = (1 / 3 : ℝ) * E_ibp := by
            dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hJB5 : sgn8 5 * JB 5 = I_res_Aq := by
      dsimp only [JB, I_res_Aq, sgn8, cB, fin8]; rw [one_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hrew : I_res_Aq = 8 * I_res_AB -
        ∑ j ∈ Finset.univ.erase (5 : Fin 8), sgn8 j * JB j := by
      rw [hB_split, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (5 : Fin 8)), hJB5]; ring
    rw [hrew]
    have hsum_sp : |∑ j ∈ Finset.univ.erase (5 : Fin 8), sgn8 j * JB j| ≤ 3 * E_ibp := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (1 / 3 : ℝ) * E_ibp) fun j hj => by
        rw [abs_mul, hsgn_abs j, one_mul]; exact hJB_bd j (Finset.mem_erase.mp hj).1).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      norm_num; linarith only [hEibp_nn]
    have htri := abs_sub (8 * I_res_AB) (∑ j ∈ Finset.univ.erase (5 : Fin 8), sgn8 j * JB j)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at htri
    linarith only [htri, hsum_sp]
  -- Step 3: Expand H_A (j = 1)
  set H_q : R3 → ℝ := fun x => Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)
  have hHq_c : Continuous H_q := Real.continuous_cos.comp ((continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)
  have hHq_b : ∀ x : R3, |H_q x| ≤ 1 := fun x => Real.abs_cos_le_one _
  set I_res_pq : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) * H_q x * H_ax x
  have hI_pq_bd : |I_res_pq| ≤ 8 * |I_res_Aq| + 3 * E_ibp := by
    let cA : Fin 8 → ℝ := fin8
      ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)) ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ))
      (p : ℝ) ((A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ))
      ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)) ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ))
      ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ)) ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ))
    have hA_exp : ∀ x : R3, H_A x = (1 / 8 : ℝ) * ∑ j : Fin 8, sgn8 j *
        Real.cos (Real.pi * cA j * (x 1 + L / 2) / L) := fun x => by
      dsimp only [H_A]; rw [sin_mul_four_eq, Fin.sum_univ_eight]; dsimp only [sgn8, cA, fin8]
      have h2 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L -
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * (p : ℝ) * (x 1 + L / 2) / L := by
        linear_combination (Real.pi * (x 1 + L / 2) / L) * hAP
      have h0 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L +
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h1 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L +
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h3 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L -
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h4 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L +
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h5 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L +
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h6 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L -
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L + Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ)) * (x 1 + L / 2) / L := by ring
      have h7 : Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L -
          Real.pi * (A₃ : ℝ) * (x 1 + L / 2) / L - Real.pi * (A₄ : ℝ) * (x 1 + L / 2) / L =
          Real.pi * ((A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ)) * (x 1 + L / 2) / L := by ring
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; ring
    have hH1_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        (H_q (boxPoint b3 1 t y) * H_ax (boxPoint b3 1 t y)) =
        (H_q (boxPoint b3 1 0 y) * H_ax (boxPoint b3 1 0 y)) := fun y t => by
      have h0 : ∀ s : ℝ, (boxPoint b3 1 s y) (0 : Fin 3) = y 0 := fun s => by
        have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
        rw [← sl_inner_b3, ← h10, boxPoint_inner_succAbove]
      have h2 : ∀ s : ℝ, (boxPoint b3 1 s y) (2 : Fin 3) = y 1 := fun s => by
        have h12 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
        rw [← sl_inner_b3, ← h12, boxPoint_inner_succAbove]
      dsimp only [H_q, H_ax]; rw [h0 t, h0 0, h2 t, h2 0]
    let JA : Fin 8 → ℝ := fun j => ∫ x in boxSetND b3 L, G x * (H_q x * H_ax x) *
      Real.cos (Real.pi * cA j * (x 1 + L / 2) / L)
    have hA_split : I_res_Aq = (1 / 8 : ℝ) * ∑ j : Fin 8, sgn8 j * JA j := by
      let fA : Fin 8 → R3 → ℝ := fun j x => sgn8 j * (G x * (H_q x * H_ax x) *
        Real.cos (Real.pi * cA j * (x 1 + L / 2) / L))
      have hi : ∀ j ∈ (Finset.univ : Finset (Fin 8)), IntegrableOn (fA j) (boxSetND b3 L) volume :=
        fun j _ => (integrableOn_boxSetND_of_continuousR b3 L
          ((hG_cd1.continuous.mul (hHq_c.mul hHax_c)).mul (Real.continuous_cos.comp
            ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
              continuous_const)).div_const L)))).const_mul _
      have hpt : ∀ x : R3, G x * H_A x * H_ax x * H_q x =
          (1 / 8 : ℝ) * ∑ j : Fin 8, fA j x := fun x => by
        rw [hA_exp x]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [fA]; ring
      dsimp only [I_res_Aq]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        sl_integral_finset_sum Finset.univ (f := fA) hi]
      congr 1; exact Finset.sum_congr rfl fun j _ => by dsimp only [fA, JA]; rw [integral_const_mul]
    have hJA_bd : ∀ j : Fin 8, j ≠ 2 → |JA j| ≤ (1 / 3 : ℝ) * E_ibp := fun j hj => by
      have hc_ge : 3 * Real.sqrt R_k ≤ |cA j| := by
        fin_cases j
        · exact hAg1
        · exact hAg2
        · exact absurd rfl hj
        · exact hAg3
        · exact hAg4
        · exact hAg5
        · exact hAg6
        · exact hAg7
      have hΩ_eq : ∀ x : R3, Real.pi * cA j * (x 1 + L / 2) / L =
          (Real.pi * cA j / L) * (x 1 + L / 2) + 0 := fun x => by ring
      dsimp only [JA]; simp_rw [hΩ_eq]
      have hgap : 3 * (Real.pi * Real.sqrt R_k / L) ≤ |Real.pi * cA j / L| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
        calc 3 * (Real.pi * Real.sqrt R_k / L) = Real.pi * (3 * Real.sqrt R_k) / L := by ring
          _ ≤ Real.pi * |cA j| / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge Real.pi_pos.le) hL.le
      have hne : Real.pi * cA j / L ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hgap
        have : (0 : ℝ) < 3 * (Real.pi * Real.sqrt R_k / L) := by positivity
        linarith only [this, hgap]
      have h1 := abs_boxIntegral_mul_cos_coord_le hL hMG_nn hMdG_nn zero_le_one hne 1
        hG_cd1 (hHq_c.mul hHax_c) hH1_indep
        (fun x _ => by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact (mul_le_mul (hHq_b x) (hHax_b x) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1))
        hG_b (hdG_b 1) (φ := 0)
      refine h1.trans ?_
      calc L ^ 2 * 1 * (2 * M_G + L * M_dG) / |Real.pi * cA j / L|
          ≤ L ^ 2 * 1 * (2 * M_G + L * M_dG) / (3 * (Real.pi * Real.sqrt R_k / L)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hgap
        _ = (1 / 3 : ℝ) * E_ibp := by
            dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hsq_pos.ne']
    have hJA2 : sgn8 2 * JA 2 = -I_res_pq := by
      dsimp only [JA, I_res_pq, sgn8, cA, fin8]
      rw [neg_one_mul]
      exact congrArg Neg.neg
        (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring))
    have hrew : I_res_pq = (∑ j ∈ Finset.univ.erase (2 : Fin 8), sgn8 j * JA j) - 8 * I_res_Aq := by
      rw [hA_split, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (2 : Fin 8)), hJA2]; ring
    rw [hrew]
    have hsum_sp : |∑ j ∈ Finset.univ.erase (2 : Fin 8), sgn8 j * JA j| ≤ 3 * E_ibp := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (1 / 3 : ℝ) * E_ibp) fun j hj => by
        rw [abs_mul, hsgn_abs j, one_mul]; exact hJA_bd j (Finset.mem_erase.mp hj).1).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      norm_num; linarith only [hEibp_nn]
    have htri := abs_sub (∑ j ∈ Finset.univ.erase (2 : Fin 8), sgn8 j * JA j) (8 * I_res_Aq)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at htri
    linarith only [htri, hsum_sp]
  -- Step 4: Frequency shift Ω_res -> π n₀ / L
  set H_pq : R3 → ℝ := fun x => Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) * H_q x
  have hHpq_c : Continuous H_pq :=
    (Real.continuous_cos.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      hHq_c
  have hHpq_b : ∀ x : R3, |H_pq x| ≤ 1 := fun x => by
    dsimp only [H_pq]; rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (hHq_b x) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hshift := abs_boxIntegral_trig_freq_shift_cos_le hL hMG_nn zero_le_one
    hG_cd1.continuous hHpq_c hG_b (fun x _ => hHpq_b x)
    (Ω := Ω_res) (Ω₀ := Real.pi * (n₀ : ℝ) / L) (φ := ω₄ * L)
  have hΩ_diff : |Ω_res - Real.pi * (n₀ : ℝ) / L| ≤ 400 * Real.pi / (L * Real.sqrt R_k) := by
    have heq : Ω_res - Real.pi * (n₀ : ℝ) / L =
        (Real.pi / L) * (Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
          Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
          Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
          Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) - (n₀ : ℝ)) := by
      dsimp only [Ω_res, ω₁, ω₂, ω₃, ω₄]; rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
    calc (Real.pi / L) * _ ≤ (Real.pi / L) * (400 / Real.sqrt R_k) :=
          mul_le_mul_of_nonneg_left hres (by positivity)
      _ = 400 * Real.pi / (L * Real.sqrt R_k) := by ring
  have hshift_bd : |I_res_pq - (C_tgt * Real.cos (Real.pi * w4) -
      S_tgt * Real.sin (Real.pi * w4))| ≤ 400 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by
    have hI_eq : (∫ x in boxSetND b3 L, G x * H_pq x *
        Real.cos (Ω_res * (x 0 + L / 2) + ω₄ * L)) = I_res_pq :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [H_pq, H_ax]; ring)
    have hT_eq : (∫ x in boxSetND b3 L, G x * H_pq x *
        Real.cos ((Real.pi * (n₀ : ℝ) / L) * (x 0 + L / 2) + ω₄ * L)) =
        C_tgt * Real.cos (Real.pi * w4) - S_tgt * Real.sin (Real.pi * w4) := by
      have hcC : Continuous (fun x : R3 => G x * H_pq x *
          Real.cos (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)) :=
        (hG_cd1.continuous.mul hHpq_c).mul (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
            continuous_const)).div_const L))
      have hcS : Continuous (fun x : R3 => G x * H_pq x *
          Real.sin (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)) :=
        (hG_cd1.continuous.mul hHpq_c).mul (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
            continuous_const)).div_const L))
      have hpt : ∀ x : R3, G x * H_pq x *
          Real.cos ((Real.pi * (n₀ : ℝ) / L) * (x 0 + L / 2) + ω₄ * L) =
          (G x * H_pq x * Real.cos (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)) *
            Real.cos (Real.pi * w4) -
          (G x * H_pq x * Real.sin (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)) *
            Real.sin (Real.pi * w4) := fun x => by
        rw [hω4L, Real.cos_add]
        have harg : (Real.pi * (n₀ : ℝ) / L) * (x 0 + L / 2) =
            Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L := by ring
        rw [harg]; ring
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
        integral_sub ((integrableOn_boxSetND_of_continuousR b3 L hcC).mul_const _)
          ((integrableOn_boxSetND_of_continuousR b3 L hcS).mul_const _),
        integral_mul_const, integral_mul_const]
      have hCe : (∫ x in boxSetND b3 L, G x * H_pq x *
          Real.cos (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)) = C_tgt :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [H_pq, H_q]; ring)
      have hSe : (∫ x in boxSetND b3 L, G x * H_pq x *
          Real.sin (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)) = S_tgt :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [H_pq, H_q]; ring)
      rw [hCe, hSe]
    rw [hI_eq, hT_eq] at hshift
    refine hshift.trans ?_
    calc L ^ 4 * M_G * 1 * |Ω_res - Real.pi * (n₀ : ℝ) / L|
        ≤ L ^ 4 * M_G * 1 * (400 * Real.pi / (L * Real.sqrt R_k)) :=
          mul_le_mul_of_nonneg_left hΩ_diff (by positivity)
      _ = 400 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by field_simp [hL.ne']
  have h4r_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have htri := abs_sub I_res_pq (I_res_pq - (C_tgt * Real.cos (Real.pi * w4) -
    S_tgt * Real.sin (Real.pi * w4)))
  rw [sub_sub_cancel] at htri
  have hEfreq_eq : E_freq = 400 * E_ibp + 400 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by
    dsimp only [E_freq, E_ibp]; field_simp [Real.pi_ne_zero, hsq_pos.ne']
  rw [hEfreq_eq]
  have hE_ibp_comb : 64 * ((4 : ℝ) ^ r * (195 * E_ibp)) + 27 * E_ibp ≤
      512 * (4 : ℝ) ^ r * (400 * E_ibp) := by nlinarith only [h4r_ge1, hEibp_nn]
  have hshift_comb : 400 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k ≤
      512 * (4 : ℝ) ^ r * (400 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k) := by
    have : 0 ≤ 400 * Real.pi * L ^ 3 * M_G / Real.sqrt R_k := by positivity
    nlinarith only [h4r_ge1, this]
  linarith only [htri, hI_pq_bd, hI_Aq_bd, hI_res_bd, hshift_bd, hE_ibp_comb, hshift_comb]

/-- **Odd-`m` (`m = 3 + 2r`) Propagating Low-Mode `neuCosCoeff` Stability Bound (Cubic Kerr!):**
Recovers `|neuCosCoeff L (dfhFillerWeight L r * (a_m - b_m)) ![n₀, p, q]|` for ALL `0 ≤ n₀, p, q`
up to `⌊R_k^{1/5}⌋`! For **cubic Kerr `m = 3` (`r = 0`)**, `dfhFillerWeight L 0 = 1`
(**100% UNWEIGHTED!**). -/
lemma neuCosCoeff_odd_prop_bound
    {L M_a M_d k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hRk : (200000 : ℝ) ≤ k * L / Real.pi)
    {N r : ℕ} (hmN : 3 + 2 * r ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (ha_cd1 : ContDiff ℝ 1 (a (3 + 2 * r))) (hb_cd1 : ContDiff ℝ 1 (b (3 + 2 * r)))
    (ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a (3 + 2 * r)) x| ≤ M_d)
    (hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b (3 + 2 * r)) x| ≤ M_d)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < 3 + 2 * r → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {n₀ p q : ℕ}
    (hn₀ : (n₀ : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hp : (p : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hq : (q : ℝ) ≤ (k * L / Real.pi) ^ ((1 : ℝ) / 5)) :
    let m := 3 + 2 * r
    let R_k := k * L / Real.pi
    let G : R3 → ℝ := fun x => (a m x - b m x) * dfhFillerWeight L r x
    let M_G : ℝ := 2 * M_a * (2 / L) ^ (2 * r)
    let M_dG : ℝ := (2 * M_d + 4 * (r : ℝ) * (Real.pi / L) * M_a) * (2 / L) ^ (2 * r)
    |neuCosCoeff L G ![n₀, p, q]| ≤
      (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) *
        dfhPropLinConst L M_a N m * (1 + k) ^ (2 * m + 1) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) +
      (2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
        ((400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
          400 * Real.pi * L ^ 3 * M_G)) / Real.sqrt R_k := by
  intro m R_k G M_G M_dG
  have hG_cd1 : ContDiff ℝ 1 G :=
    (ha_cd1.sub hb_cd1).mul ((dfhFillerWeight_contDiff L r).of_le (by norm_num))
  have hMG_nn : 0 ≤ M_G := by positivity
  have hMdG_nn : 0 ≤ M_dG := by positivity
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G := fun x hx => by
    dsimp only [G, M_G]; rw [abs_mul]
    have hab : |a m x - b m x| ≤ 2 * M_a := by
      have h1 := ha_b m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩) x hx
      have h2 := hb_b m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩) x hx
      exact (abs_sub _ _).trans (by linarith)
    exact mul_le_mul hab (abs_dfhFillerWeight_le hL r x) (abs_nonneg _) (by positivity)
  have hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG := fun j x hx => by
    dsimp only [G, M_dG]
    rw [dirDerivR_mul_real (ha_cd1.sub hb_cd1)
      ((dfhFillerWeight_contDiff L r).of_le (by norm_num))]
    have hab : |a m x - b m x| ≤ 2 * M_a := by
      have h1 := ha_b m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩) x hx
      have h2 := hb_b m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩) x hx
      exact (abs_sub _ _).trans (by linarith)
    have hdab : |dirDerivR b3 j (fun y => a m y - b m y) x| ≤ 2 * M_d := by
      have hsub : dirDerivR b3 j (fun y => a m y - b m y) x =
          dirDerivR b3 j (a m) x - dirDerivR b3 j (b m) x := by
        unfold dirDerivR
        have hfd := (ha_cd1.differentiable (by norm_num) x).hasFDerivAt.fun_sub
          (hb_cd1.differentiable (by norm_num) x).hasFDerivAt
        rw [hfd.fderiv]; rfl
      rw [hsub]; exact (abs_sub _ _).trans (by linarith [ha_db j x hx, hb_db j x hx])
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hdab (abs_dfhFillerWeight_le hL r x) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hab (abs_dirDerivR_dfhFillerWeight_le hL r j x)
      (abs_nonneg _) (by positivity)
    linarith only [h1, h2]
  have hprop00 : wgTransFreq L 0 0 ^ 2 ≤ k ^ 2 := by
    refine wgTransFreq_sq_le_of_scaled hL (A := 1) (B := 1) le_rfl le_rfl ?_
    norm_num; nlinarith only [hRk]
  have hω₀_ge : (99 / 100 : ℝ) * (Real.pi * R_k / L) ≤ wgPropFreq L k 0 0 := by
    have heq := wgPropFreq_eq_scaled hL (k := k) (A := 1) (B := 1) le_rfl le_rfl
    simp only [Nat.sub_self, Nat.cast_one, one_pow] at heq
    rw [heq]
    have h1 : (99 / 100 : ℝ) * R_k ≤ Real.sqrt (R_k ^ 2 - 1 - 1) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (99 / 100 : ℝ) * R_k)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hRk])
    calc (99 / 100 : ℝ) * (Real.pi * R_k / L) = (Real.pi / L) * ((99 / 100 : ℝ) * R_k) := by ring
      _ ≤ (Real.pi / L) * Real.sqrt (R_k ^ 2 - 1 - 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  set C_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) *
    Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L) *
    Real.cos (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)
  set S_tgt : ℝ := ∫ x in boxSetND b3 L, G x *
    Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) *
    Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L) *
    Real.sin (Real.pi * (n₀ : ℝ) * (x 0 + L / 2) / L)
  set M_f : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_k)
  set A₀ : ℕ := Nat.floor ((25 / 100 : ℝ) * R_k)
  set B₄ : ℕ := Nat.floor ((40 / 100 : ℝ) * R_k)
  let A₄ : Fin 2 → ℕ := fun ph => Nat.floor ((35 / 100 : ℝ) * R_k) + ph.1
  let A₃ : Fin 2 → ℕ := fun ph => 2 * A₀ + 14 * M_f + A₄ ph - p
  set B₃ : ℕ := B₄ + 4 * M_f + q
  let w : ℕ → ℕ → ℝ := fun A B => Real.sqrt (R_k ^ 2 - (A : ℝ) ^ 2 - (B : ℝ) ^ 2)
  set E_lin : ℝ := dfhPropLinConst L M_a N m * (1 + k) ^ (2 * m + 1) *
    δ ^ ((1 : ℝ) / ((m : ℝ) + 1))
  set E_freq : ℝ := (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
    400 * Real.pi * L ^ 3 * M_G) / Real.sqrt R_k
  have hphase : ∀ ph : Fin 2,
      |C_tgt * Real.cos (Real.pi * w (A₄ ph) B₄) -
       S_tgt * Real.sin (Real.pi * w (A₄ ph) B₄)| ≤
      (512 * (4 : ℝ) ^ r * (L / 2) ^ 4) * E_lin + (512 * (4 : ℝ) ^ r) * E_freq := fun ph => by
    obtain ⟨A₁, A₂, B₁, B₂, hA1, hA2, hA3, hA4, hB1, hB2, hB3, hB4,
      hAP, hBQ, hsq1, hsq2, hsq3, hsq4, hw1_lo, hw2_lo, hw3_lo, hw4_lo, _,
      hres, hwsum_le, hax2, hax3, hax4, hax5, hax6, hax7,
      hAg1, hAg2, hAg3, hAg4, hAg5, hAg6, hAg7,
      hBg1, hBg2, hBg3, hBg4, hBg5, hBg6, hBg7⟩ :=
      odd_prop_exists_quad hRk hn₀ hp hq ph
    let n₁ : Fin m → ℕ := fun i =>
      if i.1 = 0 then A₁ - 1 else if i.1 = 1 then A₂ - 1 else if i.1 = 2 then A₃ ph - 1 else 0
    let n₂ : Fin m → ℕ := fun i =>
      if i.1 = 0 then B₁ - 1 else if i.1 = 1 then B₂ - 1 else if i.1 = 2 then B₃ - 1 else 0
    have hprop_f : ∀ i : Fin m, wgTransFreq L (n₁ i) (n₂ i) ^ 2 ≤ k ^ 2 := fun i => by
      dsimp only [n₁, n₂]; split_ifs
      · exact wgTransFreq_sq_le_of_scaled hL hA1 hB1 hsq1
      · exact wgTransFreq_sq_le_of_scaled hL hA2 hB2 hsq2
      · exact wgTransFreq_sq_le_of_scaled hL hA3 hB3 hsq3
      · exact hprop00
    have hDtN_bd := dfHelm_multilinear_prop_bound hL hk hMa hδ_pos hδ_le1 (by omega : 2 ≤ m)
      hmN ha_c hb_c ha_b hb_b hagree hDtN hprop_f
      (wgTransFreq_sq_le_of_scaled hL hA4 hB4 hsq4)
    have hI_raw :
        let H_A : R3 → ℝ := fun x =>
          Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (A₃ ph : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (A₄ ph : ℝ) * (x 1 + L / 2) / L)
        let H_B : R3 → ℝ := fun x =>
          Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L) *
          Real.sin (Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L)
        |∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
          Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
          (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
           Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
           Real.sin (wgPropFreq L k (A₃ ph - 1) (B₃ - 1) * (x 0 + L / 2)) *
           Real.sin (wgPropFreq L k (A₄ ph - 1) (B₄ - 1) * (L / 2 - x 0)))| ≤
        (L / 2) ^ 4 * E_lin := by
      intro H_A H_B
      have hprod_eq : ∀ x : R3,
          (a m x - b m x) * botFaceHelmProp L k (A₄ ph - 1) (B₄ - 1) x *
            ∏ i : Fin m, topFaceHelmProp L k (n₁ i) (n₂ i) x =
          (2 / L) ^ 4 * (G x * (H_A x * H_B x) *
            Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
            (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₃ ph - 1) (B₃ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₄ ph - 1) (B₄ - 1) * (L / 2 - x 0)))) := fun x => by
        have hfin_prod : ∏ i : Fin m, topFaceHelmProp L k (n₁ i) (n₂ i) x =
            topFaceHelmProp L k (A₁ - 1) (B₁ - 1) x * topFaceHelmProp L k (A₂ - 1) (B₂ - 1) x *
            topFaceHelmProp L k (A₃ ph - 1) (B₃ - 1) x * topFaceHelmProp L k 0 0 x ^ (2 * r) := by
          let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
          let i2 : Fin m := ⟨2, by omega⟩
          have h01 : i0 ≠ i1 := fun h => absurd (congrArg Fin.val h) (by norm_num)
          have h02 : i0 ≠ i2 := fun h => absurd (congrArg Fin.val h) (by norm_num)
          have h12 : i1 ≠ i2 := fun h => absurd (congrArg Fin.val h) (by norm_num)
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
          have hi1_m : i1 ∈ Finset.univ.erase i0 :=
            Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _ hi1_m]
          have hi2_m : i2 ∈ (Finset.univ.erase i0).erase i1 :=
            Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩
          rw [← Finset.mul_prod_erase ((Finset.univ.erase i0).erase i1) _ hi2_m]
          have h0v : topFaceHelmProp L k (n₁ i0) (n₂ i0) x =
              topFaceHelmProp L k (A₁ - 1) (B₁ - 1) x := by simp [n₁, n₂, i0]
          have h1v : topFaceHelmProp L k (n₁ i1) (n₂ i1) x =
              topFaceHelmProp L k (A₂ - 1) (B₂ - 1) x := by simp [n₁, n₂, i1]
          have h2v : topFaceHelmProp L k (n₁ i2) (n₂ i2) x =
              topFaceHelmProp L k (A₃ ph - 1) (B₃ - 1) x := by simp [n₁, n₂, i2]
          have hrest : ∏ i ∈ ((Finset.univ.erase i0).erase i1).erase i2,
              topFaceHelmProp L k (n₁ i) (n₂ i) x = topFaceHelmProp L k 0 0 x ^ (2 * r) := by
            have hpc : ∏ i ∈ ((Finset.univ.erase i0).erase i1).erase i2,
                topFaceHelmProp L k (n₁ i) (n₂ i) x =
                ∏ _i ∈ ((Finset.univ.erase i0).erase i1).erase i2,
                  topFaceHelmProp L k 0 0 x :=
              Finset.prod_congr rfl fun i hi => by
                have hv2 : i.1 ≠ 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                have hv1 : i.1 ≠ 1 :=
                  fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
                have hv0 : i.1 ≠ 0 := fun h =>
                  (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
                    (Fin.ext h)
                simp only [n₁, n₂, hv0, hv1, hv2, ↓reduceIte]
            rw [hpc, Finset.prod_const]
            have hcard : (((Finset.univ.erase i0).erase i1).erase i2).card = 2 * r := by
              rw [Finset.card_erase_of_mem hi2_m, Finset.card_erase_of_mem hi1_m,
                Finset.card_erase_of_mem (Finset.mem_univ i0),
                Finset.card_univ, Fintype.card_fin]; omega
            rw [hcard]
          rw [h0v, h1v, h2v, hrest]; ring
        rw [hfin_prod]; unfold topFaceHelmProp botFaceHelmProp
        have h00_pow : (Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) * dirSine1D L 0 (x 1) *
            dirSine1D L 0 (x 2)) ^ (2 * r) =
            Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) * dfhFillerWeight L r x := by
          unfold dfhFillerWeight; rw [mul_assoc, mul_pow]
        rw [h00_pow]
        have hds : ∀ (A : ℕ), 1 ≤ A → ∀ t : ℝ, dirSine1D L (A - 1) t =
            Real.sqrt (2 / L) * Real.sin (Real.pi * (A : ℝ) * (t + L / 2) / L) := fun A hA t => by
          unfold dirSine1D
          have : ((A - 1 : ℕ) : ℝ) + 1 = (A : ℝ) := by exact_mod_cast (by omega : A - 1 + 1 = A)
          rw [this]
        rw [hds A₁ hA1, hds A₂ hA2, hds (A₃ ph) hA3, hds (A₄ ph) hA4,
          hds B₁ hB1, hds B₂ hB2, hds B₃ hB3, hds B₄ hB4]
        have hsq8 : Real.sqrt (2 / L) ^ 8 = (2 / L) ^ 4 := by
          rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
        dsimp only [G, H_A, H_B]
        calc _ = Real.sqrt (2 / L) ^ 8 * (((a m x - b m x) * dfhFillerWeight L r x) *
                ((Real.sin (Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L) *
                  Real.sin (Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L) *
                  Real.sin (Real.pi * (A₃ ph : ℝ) * (x 1 + L / 2) / L) *
                  Real.sin (Real.pi * (A₄ ph : ℝ) * (x 1 + L / 2) / L)) *
                 (Real.sin (Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L) *
                  Real.sin (Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L) *
                  Real.sin (Real.pi * (B₃ : ℝ) * (x 2 + L / 2) / L) *
                  Real.sin (Real.pi * (B₄ : ℝ) * (x 2 + L / 2) / L))) *
                Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
                (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
                 Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
                 Real.sin (wgPropFreq L k (A₃ ph - 1) (B₃ - 1) * (x 0 + L / 2)) *
                 Real.sin (wgPropFreq L k (A₄ ph - 1) (B₄ - 1) * (L / 2 - x 0)))) := by ring
          _ = _ := by rw [hsq8]
      have hrew : (∫ x in boxSetND b3 L, (a m x - b m x) *
            botFaceHelmProp L k (A₄ ph - 1) (B₄ - 1) x *
            ∏ i : Fin m, topFaceHelmProp L k (n₁ i) (n₂ i) x) =
          (2 / L) ^ 4 * ∫ x in boxSetND b3 L, G x * (H_A x * H_B x) *
            Real.sin (wgPropFreq L k 0 0 * (x 0 + L / 2)) ^ (2 * r) *
            (Real.sin (wgPropFreq L k (A₁ - 1) (B₁ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₂ - 1) (B₂ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₃ ph - 1) (B₃ - 1) * (x 0 + L / 2)) *
             Real.sin (wgPropFreq L k (A₄ ph - 1) (B₄ - 1) * (L / 2 - x 0))) := by
        rw [← integral_const_mul]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hprod_eq)
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / L) ^ 4)] at hDtN_bd
      have hinv : (L / 2) ^ 4 * (2 / L) ^ 4 = 1 := by field_simp [hL.ne']
      calc _ = (L / 2) ^ 4 * ((2 / L) ^ 4 * _) := by rw [← mul_assoc, hinv, one_mul]
        _ ≤ (L / 2) ^ 4 * E_lin := mul_le_mul_of_nonneg_left hDtN_bd (by positivity)
    have hax := odd_prop_axial_step hL hMG_nn hMdG_nn hRk hG_cd1 hG_b (hdG_b 0)
      hA1 hA2 hA3 hA4 hB1 hB2 hB3 hB4 hω₀_ge hw1_lo hw2_lo hw3_lo hw4_lo hwsum_le
      hax2 hax3 hax4 hax5 hax6 hax7 hI_raw
    exact odd_prop_transverse_shift_step hL hMG_nn hMdG_nn hRk
      hA1 hA2 hA3 hA4 hB1 hB2 hB3 hB4 hAP hBQ hres
      hAg1 hAg2 hAg3 hAg4 hAg5 hAg6 hAg7 hBg1 hBg2 hBg3 hBg4 hBg5 hBg6 hBg7
      hG_cd1 hG_b hdG_b hax
  have hdet := odd_prop_phase_det hRk
  have hdet' : (1 : ℝ) / 2 ≤
      |Real.sin (Real.pi * w (A₄ 1) B₄ - Real.pi * w (A₄ 0) B₄)| := by
    have hA1 : A₄ 1 = A₄ 0 + 1 := by simp [A₄]
    have hneg : Real.pi * w (A₄ 1) B₄ - Real.pi * w (A₄ 0) B₄ =
        -(Real.pi * (w (A₄ 0) B₄ - w (A₄ 0 + 1) B₄)) := by rw [hA1]; ring
    rw [hneg, Real.sin_neg, abs_neg]; exact hdet
  have hC_bd := abs_le_of_phase_cos_pair
    (by have := dfhPropLinConst_nonneg hL hMa N m
        have := hk.1.le
        have := Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / ((m : ℝ) + 1))
        positivity)
    hdet' (hphase 0) (hphase 1)
  have hcoeff_eq : neuCosCoeff L G ![n₀, p, q] =
      (Real.sqrt (neuWeight n₀ / L) * Real.sqrt (neuWeight p / L) *
        Real.sqrt (neuWeight q / L)) * C_tgt := by
    unfold neuCosCoeff neuCos3D neuCos1D; dsimp only [C_tgt]
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  have hwt_le : Real.sqrt (neuWeight n₀ / L) * Real.sqrt (neuWeight p / L) *
      Real.sqrt (neuWeight q / L) ≤ (2 / L) ^ (3 / 2 : ℝ) := by
    have h1 : ∀ u : ℕ, Real.sqrt (neuWeight u / L) ≤ Real.sqrt (2 / L) := fun u =>
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two u) hL.le)
    have hsq3 : Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) =
        (2 / L) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 / L),
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2 / L)]; norm_num
    rw [← hsq3]
    exact mul_le_mul (mul_le_mul (h1 n₀) (h1 p) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (h1 q) (Real.sqrt_nonneg _) (by positivity)
  rw [hcoeff_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hpow_cancel : (2 / L) ^ (3 / 2 : ℝ) * (L / 2) ^ 4 = (L / 2) ^ (5 / 2 : ℝ) := by
    have hinv : (2 / L) = (L / 2)⁻¹ := by field_simp [hL.ne']
    rw [hinv, Real.inv_rpow (by positivity : (0 : ℝ) ≤ L / 2),
      ← Real.rpow_natCast (L / 2) 4, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ L / 2),
      ← Real.rpow_add (by positivity : (0 : ℝ) < L / 2)]; norm_num
  have hmul := mul_le_mul hwt_le hC_bd (abs_nonneg C_tgt)
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / L) (3 / 2 : ℝ))
  refine hmul.trans_eq ?_
  calc (2 / L) ^ (3 / 2 : ℝ) * (4 * ((512 * (4 : ℝ) ^ r * (L / 2) ^ 4) * E_lin +
          (512 * (4 : ℝ) ^ r) * E_freq))
      = 2048 * (4 : ℝ) ^ r * ((2 / L) ^ (3 / 2 : ℝ) * (L / 2) ^ 4) * E_lin +
        2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ) * E_freq := by ring
    _ = _ := by rw [hpow_cancel]; dsimp only [E_lin, E_freq]; ring

/-! ### Section 5: Headline Theorem 1 — Propagating Increasing Stability (`O(k^{-1/5})`) -/

/-- **Headline Theorem 1 — Disjoint-Face (`F_+ × F_-`) Propagating Increasing Stability for 3D
Polynomial Nonlinear Helmholtz:**
From noisy nonlinear DtN measurements restricted exclusively to the disjoint opposite faces
`F_+` (input, `x 0 = L / 2`) and `F_-` (output, `x 0 = -L / 2`, `F_+ ∩ F_- = ∅`,
`dist(F_+, F_-) = L > 0`) at any spectral-gap wavenumber `k ≥ π / L`, the weighted difference
`dfhPropWeight L m * (a_m - b_m)` satisfies explicit polynomial-in-`k` Hölder plus algebraic
`O(k^{-1/5})` high-frequency increasing stability in `H⁻¹(Q_L)` with constants independent of
both `k` and `δ`:
* For **quadratic (`m = 2`)** and **cubic Kerr (`m = 3`)** nonlinearities,
  `dfhPropWeight L 2 = dfhPropWeight L 3 = 1` (**100% UNWEIGHTED!**). -/
theorem disjointFace_nonlinear_helmholtz_propagating_increasing_stability_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (_hk_lo : Real.pi / L ≤ k)
        (_hδ_pos : 0 < δ) (_hδ_le1 : δ ≤ 1)
        {a b : ℕ → R3 → ℝ}
        (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
        (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
        (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
        (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
        (_ha_cd1 : ContDiff ℝ 1 (a m)) (_hb_cd1 : ContDiff ℝ 1 (b m))
        (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a m) x| ≤ M_d)
        (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b m) x| ≤ M_d)
        (_hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
          |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
            weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, dfhPropWeight L m x * (a m x - b m x) * φ x| ≤
          (C₁ * (1 + k) ^ (2 * m + 2) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) +
            C₃ / k ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = (m - 2) / 2 := ⟨(m - 2) / 2, rfl⟩
  set M_G : ℝ := 2 * M_a * (2 / L) ^ (2 * r)
  set M_dG : ℝ := (2 * M_d + 4 * (r : ℝ) * (Real.pi / L) * M_a) * (2 / L) ^ (2 * r)
  set K_lin : ℝ := max (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ))
    (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) *
    dfhPropLinConst L M_a N m * (1 + L / Real.pi)
  set C₁ : ℝ := K_lin + 1
  set K_hi : ℝ := (2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
      (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G) +
    (2 * L / Real.pi) * M_G * Real.sqrt (L ^ 3)
  set C₃ : ℝ := K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) +
    M_G * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) + 1
  have hMG_nn : 0 ≤ M_G := by positivity
  have hMdG_nn : 0 ≤ M_dG := by positivity
  have hKlin_nn : 0 ≤ K_lin := by
    have := dfhPropLinConst_nonneg hL hMa N m
    have h1 : 0 ≤ max (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ))
        (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) := le_trans (by positivity) (le_max_left _ _)
    positivity
  have hKhi_nn : 0 ≤ K_hi := by positivity
  refine ⟨C₁, C₃, by linarith, by positivity, ?_⟩
  intro k δ hk hk_lo hδ_pos hδ_le1 a b ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    hagree hDtN φ hφ hφ_bdry
  set G : R3 → ℝ := fun x => (a m x - b m x) * dfhFillerWeight L r x
  have hG_eq : (fun x : R3 => dfhPropWeight L m x * (a m x - b m x) * φ x) =
      fun x => G x * φ x := funext fun x => by
    unfold dfhPropWeight; rw [← hr_def]; dsimp only [G]; ring
  rw [hG_eq]
  have hG_c : Continuous G :=
    (ha_cd1.continuous.sub hb_cd1.continuous).mul (dfhFillerWeight_contDiff L r).continuous
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G := fun x hx => by
    dsimp only [G, M_G]; rw [abs_mul]
    have hab : |a m x - b m x| ≤ 2 * M_a := by
      have h1 := ha_b m (Finset.mem_Icc.mpr ⟨hm2, hmN⟩) x hx
      have h2 := hb_b m (Finset.mem_Icc.mpr ⟨hm2, hmN⟩) x hx
      exact (abs_sub _ _).trans (by linarith)
    exact mul_le_mul hab (abs_dfhFillerWeight_le hL r x) (abs_nonneg _) (by positivity)
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk_lo
  set R_k : ℝ := k * L / Real.pi
  have hRk_ge1 : (1 : ℝ) ≤ R_k := by
    dsimp only [R_k]; rw [one_le_div Real.pi_pos]
    have := mul_le_mul_of_nonneg_right hk_lo hL.le
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  have hRk_pos : 0 < R_k := by linarith
  by_cases hRk_big : (200000 : ℝ) ≤ R_k
  · set M_cut : ℕ := Nat.floor (R_k ^ ((1 : ℝ) / 5))
    have hRk15_ge : (11 : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) := by
      have hpow : (11 : ℝ) ^ 5 ≤ (R_k ^ ((1 : ℝ) / 5)) ^ 5 := by
        rw [← Real.rpow_natCast (R_k ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul hRk_pos.le]
        norm_num; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow
    have hMcut_le : (M_cut : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
    have hMcut_gt : R_k ^ ((1 : ℝ) / 5) - 1 < (M_cut : ℝ) := by
      dsimp only [M_cut]; have := Nat.lt_floor_add_one (R_k ^ ((1 : ℝ) / 5)); linarith
    have hMcut_ge_half : (1 / 2 : ℝ) * R_k ^ ((1 : ℝ) / 5) ≤ (M_cut : ℝ) := by linarith
    have hMcut_ge1 : 1 ≤ M_cut := by
      have : (1 : ℝ) ≤ (M_cut : ℝ) := by linarith
      exact_mod_cast this
    have hMcut_pos : (0 : ℝ) < (M_cut : ℝ) := by exact_mod_cast (by omega : 0 < M_cut)
    have hM32_le : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ R_k ^ ((3 : ℝ) / 10) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (M_cut : ℝ) 3, ← Real.rpow_mul hMcut_pos.le]
      calc (M_cut : ℝ) ^ ((3 : ℝ) * (1 / 2))
          ≤ (R_k ^ ((1 : ℝ) / 5)) ^ ((3 : ℝ) * (1 / 2)) :=
            Real.rpow_le_rpow hMcut_pos.le hMcut_le (by norm_num)
        _ = R_k ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_mul hRk_pos.le]; congr 1; norm_num
    have hR310_le_1k : R_k ^ ((3 : ℝ) / 10) ≤ (1 + L / Real.pi) * (1 + k) := by
      have h1 : R_k ^ ((3 : ℝ) / 10) ≤ R_k ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hRk_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      have h2 : R_k = (L / Real.pi) * k := by dsimp only [R_k]; ring
      nlinarith only [h1, h2, hk_pos, div_pos hL Real.pi_pos]
    have hR310_div_sq : R_k ^ ((3 : ℝ) / 10) / Real.sqrt R_k = (1 : ℝ) / R_k ^ ((1 : ℝ) / 5) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hRk_pos]
      have heq : (3 : ℝ) / 10 - (1 : ℝ) / 2 = -((1 : ℝ) / 5) := by norm_num
      rw [heq, Real.rpow_neg hRk_pos.le, ← one_div]
    have hRk_to_k : (1 : ℝ) / R_k ^ ((1 : ℝ) / 5) =
        (Real.pi / L) ^ ((1 : ℝ) / 5) / k ^ ((1 : ℝ) / 5) := by
      have h1 : R_k = k * (L / Real.pi) := by dsimp only [R_k]; ring
      rw [h1, Real.mul_rpow hk_pos.le (by positivity),
        show (L / Real.pi) = (Real.pi / L)⁻¹ by field_simp [hL.ne', Real.pi_ne_zero],
        Real.inv_rpow (by positivity)]
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne',
        (Real.rpow_pos_of_pos (div_pos Real.pi_pos hL) _).ne']
    have htail_le : (L / (Real.pi * (M_cut : ℝ))) * M_G * Real.sqrt (L ^ 3) ≤
        ((2 * L / Real.pi) * M_G * Real.sqrt (L ^ 3)) * ((1 : ℝ) / R_k ^ ((1 : ℝ) / 5)) := by
      have hinv : (1 : ℝ) / (M_cut : ℝ) ≤ 2 / R_k ^ ((1 : ℝ) / 5) := by
        rw [div_le_div_iff₀ hMcut_pos (Real.rpow_pos_of_pos hRk_pos _)]; linarith
      calc (L / (Real.pi * (M_cut : ℝ))) * M_G * Real.sqrt (L ^ 3)
          = (L / Real.pi * M_G * Real.sqrt (L ^ 3)) * ((1 : ℝ) / (M_cut : ℝ)) := by ring
        _ ≤ (L / Real.pi * M_G * Real.sqrt (L ^ 3)) * (2 / R_k ^ ((1 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = _ := by ring
    rcases Nat.even_or_odd' m with ⟨q_m, hmq | hmq⟩
    · have hr_eq : m = 2 + 2 * r := by omega
      subst hr_eq
      set E_low : ℝ :=
        (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ)) *
          dfhPropLinConst L M_a N (2 + 2 * r) * (1 + k) ^ (2 * (2 + 2 * r) + 1) *
          δ ^ ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1)) +
        (256 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
          (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
            80 * Real.pi * L ^ 3 * M_G) / Real.sqrt R_k
      have hElow_nn : 0 ≤ E_low := by
        have := dfhPropLinConst_nonneg hL hMa N (2 + 2 * r)
        have := Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1))
        positivity
      have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M_cut) → |dirSineCoeff L G n| ≤ E_low := by
        intro n hn
        have hn_eq : n = ![n 0, n 1, n 2] := funext fun j => by fin_cases j <;> simp
        rw [hn_eq]
        have hlt : ∀ j : Fin 3, ((n j : ℝ) + 1) ≤ R_k ^ ((1 : ℝ) / 5) := fun j => by
          have : n j + 1 ≤ M_cut := hn j
          have hcast : ((n j : ℝ) + 1) ≤ (M_cut : ℝ) := by exact_mod_cast this
          linarith
        exact dirSineCoeff_even_prop_bound hL hk hMa hMd hδ_pos hδ_le1 hRk_big hmN
          ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db hagree hDtN (hlt 0) (hlt 1) (hlt 2)
      have hbd := abs_boxIntegral_le_of_dirSineCoeff_bound hL hMG_nn hElow_nn hG_c hG_b
        M_cut hMcut_ge1 hlow hφ hφ_bdry
      refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hterm1 : (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ)) *
            dfhPropLinConst L M_a N (2 + 2 * r) * (1 + k) ^ (2 * (2 + 2 * r) + 1) *
            δ ^ ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1)) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
          C₁ * (1 + k) ^ (2 * (2 + 2 * r) + 2) *
            δ ^ ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1)) := by
        have hpref : 256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ) ≤
            max (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ))
              (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) := le_max_left _ _
        have hM_1k : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ (1 + L / Real.pi) * (1 + k) :=
          hM32_le.trans hR310_le_1k
        have hlin_nn : 0 ≤ dfhPropLinConst L M_a N (2 + 2 * r) :=
          dfhPropLinConst_nonneg hL hMa N (2 + 2 * r)
        have hδr_nn : 0 ≤ δ ^ ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1)) := by positivity
        have h1k_pow : (1 + k) ^ (2 * (2 + 2 * r) + 1) * (1 + k) =
            (1 + k) ^ (2 * (2 + 2 * r) + 2) := by rw [← pow_succ]
        calc _ ≤ (max (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ))
                  (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) *
                dfhPropLinConst L M_a N (2 + 2 * r) * (1 + k) ^ (2 * (2 + 2 * r) + 1) *
                δ ^ ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1))) *
                ((1 + L / Real.pi) * (1 + k)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpref hlin_nn) (by positivity)) hδr_nn)
                hM_1k (Real.sqrt_nonneg _) (by positivity)
          _ = K_lin * (1 + k) ^ (2 * (2 + 2 * r) + 2) *
                δ ^ ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1)) := by
              dsimp only [K_lin]; rw [← h1k_pow]; ring
          _ ≤ C₁ * (1 + k) ^ (2 * (2 + 2 * r) + 2) *
                δ ^ ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1)) := by
              dsimp only [C₁]
              have : 0 ≤ (1 + k) ^ (2 * (2 + 2 * r) + 2) *
                  δ ^ ((1 : ℝ) / (((2 + 2 * r : ℕ) : ℝ) + 1)) := by positivity
              nlinarith only [this]
      have hterm2 : (256 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
            (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) /
            Real.sqrt R_k * Real.sqrt ((M_cut : ℝ) ^ 3) +
          (L / (Real.pi * (M_cut : ℝ))) * M_G * Real.sqrt (L ^ 3) ≤
          C₃ / k ^ ((1 : ℝ) / 5) := by
        have hcoef : (256 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) ≤
            (2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G) := by
          have h1 : (0 : ℝ) ≤ (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ) := by positivity
          have h2 : 0 ≤ L ^ 3 * (2 * M_G + L * M_dG) / Real.pi := by positivity
          have h3 : 0 ≤ Real.pi * L ^ 3 * M_G := by positivity
          have h12 := mul_nonneg h1 h2; have h13 := mul_nonneg h1 h3
          have hL_eq : (256 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) =
              51200 * (((4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
                (L ^ 3 * (2 * M_G + L * M_dG) / Real.pi)) +
              20480 * (((4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) * (Real.pi * L ^ 3 * M_G)) := by ring
          have hR_eq : (2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G) =
              819200 * (((4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
                (L ^ 3 * (2 * M_G + L * M_dG) / Real.pi)) +
              819200 * (((4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) * (Real.pi * L ^ 3 * M_G)) := by ring
          linarith only [h12, h13, hL_eq, hR_eq]
        have hpart1 : (256 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (200 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 80 * Real.pi * L ^ 3 * M_G) /
              Real.sqrt R_k * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
            ((2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G)) *
              ((1 : ℝ) / R_k ^ ((1 : ℝ) / 5)) := by
          rw [← hR310_div_sq, div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul hcoef (div_le_div_of_nonneg_right hM32_le (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
        have hcomb : ((2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G)) *
              ((1 : ℝ) / R_k ^ ((1 : ℝ) / 5)) +
            ((2 * L / Real.pi) * M_G * Real.sqrt (L ^ 3)) * ((1 : ℝ) / R_k ^ ((1 : ℝ) / 5)) =
            K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) / k ^ ((1 : ℝ) / 5) := by
          rw [← add_mul, hRk_to_k]; dsimp only [K_hi]; ring
        have hC3_ge : K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) / k ^ ((1 : ℝ) / 5) ≤
            C₃ / k ^ ((1 : ℝ) / 5) :=
          div_le_div_of_nonneg_right
            (by dsimp only [C₃]
                have hterm_nn : (0 : ℝ) ≤
                    M_G * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) := by
                  positivity
                linarith only [hterm_nn])
            (Real.rpow_nonneg hk_pos.le _)
        linarith only [hpart1, htail_le, hcomb, hC3_ge]
      dsimp only [E_low] at hterm1 hterm2 ⊢
      linarith only [hterm1, hterm2]
    · have hr_eq : m = 3 + 2 * r := by omega
      subst hr_eq
      set E_low : ℝ :=
        (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) *
          dfhPropLinConst L M_a N (3 + 2 * r) * (1 + k) ^ (2 * (3 + 2 * r) + 1) *
          δ ^ ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1)) +
        (2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
          (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi +
            400 * Real.pi * L ^ 3 * M_G) / Real.sqrt R_k
      have hElow_nn : 0 ≤ E_low := by
        have := dfhPropLinConst_nonneg hL hMa N (3 + 2 * r)
        have := Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1))
        positivity
      have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M_cut) → |neuCosCoeff L G n| ≤ E_low := by
        intro n hn
        have hn_eq : n = ![n 0, n 1, n 2] := funext fun j => by fin_cases j <;> simp
        rw [hn_eq]
        have hlt : ∀ j : Fin 3, (n j : ℝ) ≤ R_k ^ ((1 : ℝ) / 5) := fun j => by
          have hcast : (n j : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast (le_of_lt (hn j))
          linarith
        exact neuCosCoeff_odd_prop_bound hL hk hMa hMd hδ_pos hδ_le1 hRk_big hmN
          ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db hagree hDtN (hlt 0) (hlt 1) (hlt 2)
      have hbd := abs_boxIntegral_le_of_neuCosCoeff_bound hL hMG_nn hElow_nn hG_c hG_b
        M_cut hMcut_ge1 hlow hφ hφ_bdry
      refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hterm1 : (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) *
            dfhPropLinConst L M_a N (3 + 2 * r) * (1 + k) ^ (2 * (3 + 2 * r) + 1) *
            δ ^ ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1)) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
          C₁ * (1 + k) ^ (2 * (3 + 2 * r) + 2) *
            δ ^ ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1)) := by
        have hpref : 2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ) ≤
            max (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ))
              (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) := le_max_right _ _
        have hM_1k : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ (1 + L / Real.pi) * (1 + k) :=
          hM32_le.trans hR310_le_1k
        have hlin_nn : 0 ≤ dfhPropLinConst L M_a N (3 + 2 * r) :=
          dfhPropLinConst_nonneg hL hMa N (3 + 2 * r)
        have hδr_nn : 0 ≤ δ ^ ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1)) := by positivity
        have h1k_pow : (1 + k) ^ (2 * (3 + 2 * r) + 1) * (1 + k) =
            (1 + k) ^ (2 * (3 + 2 * r) + 2) := by rw [← pow_succ]
        calc _ ≤ (max (256 * (4 : ℝ) ^ r * (L / 2) ^ (3 / 2 : ℝ))
                  (2048 * (4 : ℝ) ^ r * (L / 2) ^ (5 / 2 : ℝ)) *
                dfhPropLinConst L M_a N (3 + 2 * r) * (1 + k) ^ (2 * (3 + 2 * r) + 1) *
                δ ^ ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1))) *
                ((1 + L / Real.pi) * (1 + k)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpref hlin_nn) (by positivity)) hδr_nn)
                hM_1k (Real.sqrt_nonneg _) (by positivity)
          _ = K_lin * (1 + k) ^ (2 * (3 + 2 * r) + 2) *
                δ ^ ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1)) := by
              dsimp only [K_lin]; rw [← h1k_pow]; ring
          _ ≤ C₁ * (1 + k) ^ (2 * (3 + 2 * r) + 2) *
                δ ^ ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1)) := by
              dsimp only [C₁]
              have : 0 ≤ (1 + k) ^ (2 * (3 + 2 * r) + 2) *
                  δ ^ ((1 : ℝ) / (((3 + 2 * r : ℕ) : ℝ) + 1)) := by positivity
              nlinarith only [this]
      have hterm2 : (2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
            (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G) /
            Real.sqrt R_k * Real.sqrt ((M_cut : ℝ) ^ 3) +
          (L / (Real.pi * (M_cut : ℝ))) * M_G * Real.sqrt (L ^ 3) ≤
          C₃ / k ^ ((1 : ℝ) / 5) := by
        have hpart1 : (2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G) /
              Real.sqrt R_k * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
            ((2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G)) *
              ((1 : ℝ) / R_k ^ ((1 : ℝ) / 5)) := by
          rw [← hR310_div_sq, div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hM32_le (Real.sqrt_nonneg _)) (by positivity)
        have hcomb : ((2048 * (4 : ℝ) ^ r * (2 / L) ^ (3 / 2 : ℝ)) *
              (400 * L ^ 3 * (2 * M_G + L * M_dG) / Real.pi + 400 * Real.pi * L ^ 3 * M_G)) *
              ((1 : ℝ) / R_k ^ ((1 : ℝ) / 5)) +
            ((2 * L / Real.pi) * M_G * Real.sqrt (L ^ 3)) * ((1 : ℝ) / R_k ^ ((1 : ℝ) / 5)) =
            K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) / k ^ ((1 : ℝ) / 5) := by
          rw [← add_mul, hRk_to_k]; dsimp only [K_hi]; ring
        have hC3_ge : K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) / k ^ ((1 : ℝ) / 5) ≤
            C₃ / k ^ ((1 : ℝ) / 5) :=
          div_le_div_of_nonneg_right
            (by dsimp only [C₃]
                have hterm_nn : (0 : ℝ) ≤
                    M_G * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) := by
                  positivity
                linarith only [hterm_nn])
            (Real.rpow_nonneg hk_pos.le _)
        linarith only [hpart1, htail_le, hcomb, hC3_ge]
      dsimp only [E_low] at hterm1 hterm2 ⊢
      linarith only [hterm1, hterm2]
  · push Not at hRk_big
    have hk_le : k ≤ 200000 * Real.pi / L := by
      dsimp only [R_k] at hRk_big
      rw [div_lt_iff₀ Real.pi_pos] at hRk_big
      rw [le_div_iff₀ hL]; linarith
    have hk15_le : k ^ ((1 : ℝ) / 5) ≤ (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hk_pos.le hk_le (by norm_num)
    have hL2 := abs_boxIntegral_le_L2_embH1 hL hMG_nn hG_c hG_b hφ hφ_bdry
    refine hL2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hterm_nn : 0 ≤ C₁ * (1 + k) ^ (2 * m + 2) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
      have : 0 < C₁ := by linarith
      positivity
    have hdiv : M_G * Real.sqrt (L ^ 3) ≤ C₃ / k ^ ((1 : ℝ) / 5) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)]
      calc M_G * Real.sqrt (L ^ 3) * k ^ ((1 : ℝ) / 5)
          ≤ M_G * Real.sqrt (L ^ 3) * (200000 * Real.pi / L) ^ ((1 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left hk15_le (by positivity)
        _ ≤ C₃ := by
            dsimp only [C₃]
            have hnn : 0 ≤ K_hi * (Real.pi / L) ^ ((1 : ℝ) / 5) := by positivity
            linarith
    linarith

/-- **100% Unweighted Cubic Kerr (`m = 3`) Specialization of Headline Theorem 1:**
Direct `H⁻¹(Q_L)` increasing stability for `a 3 - b 3` with NO boundary weight (`W_3 ≡ 1`),
from disjoint opposite faces `F_+ × F_-`! -/
theorem disjointFace_kerr_propagating_increasing_stability_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    {N : ℕ} (h3N : 3 ≤ N) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (_hk_lo : Real.pi / L ≤ k)
        (_hδ_pos : 0 < δ) (_hδ_le1 : δ ≤ 1)
        {a b : ℕ → R3 → ℝ}
        (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
        (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
        (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
        (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
        (_ha_cd1 : ContDiff ℝ 1 (a 3)) (_hb_cd1 : ContDiff ℝ 1 (b 3))
        (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a 3) x| ≤ M_d)
        (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b 3) x| ≤ M_d)
        (_hagree : ∀ x ∈ closedBox3 L, a 2 x = b 2 x)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
          |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
            weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (a 3 x - b 3 x) * φ x| ≤
          (C₁ * (1 + k) ^ 8 * δ ^ ((1 : ℝ) / 4) +
            C₃ / k ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
  obtain ⟨C₁, C₃, hC1, hC3, hmain⟩ :=
    disjointFace_nonlinear_helmholtz_propagating_increasing_stability_3D
      (m := 3) hL hMa hMd (by omega) h3N
  refine ⟨C₁, C₃, hC1, hC3, ?_⟩
  intro k δ hk hk_lo hδ_pos hδ_le1 a b ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    hagree hDtN φ hφ hφ_bdry
  have hspec := hmain hk hk_lo hδ_pos hδ_le1 ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    (fun j hj2 hj3 x hx => by
      have hj : j = 2 := by omega
      rw [hj]; exact hagree x hx)
    hDtN hφ hφ_bdry
  have h31 : (3 : ℝ) + 1 = 4 := by norm_num
  simpa [dfhPropWeight_three, h31] using hspec

end MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D
