/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionHelmholtzProp3D
public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D

/-!
# Track I Rung 3 (Part 2): Unweighted Gauge-Free Disjoint Opposite-Face (`F_+ × F_-`)
# 3D Nonlinear Convection-Reaction Helmholtz Evanescent, Hybrid, Uniqueness & Witness

This file completes Track I Rung 3 on top of
`DisjointFaceNonlinearConvectionHelmholtzProp3D` (Headline Theorem 1), establishing
Headline Theorems 2A, 2B, 3, 4, and 5 for the 3D polynomial nonlinear convection-reaction
Helmholtz equation on `Q_L = (-L/2, L/2)³`:
$$-\Delta u - k^2 u + \sum_{j=1}^N \Bigl(u^j \langle A_j(x), \nabla u \rangle
  + q_{j+1}(x)\, u^{j+1}\Bigr) = 0 \quad \text{in } Q_L, \qquad u|_{\partial Q_L} = g,$$
from **disjoint opposite single-face (`F_+ × F_-`)** weak-`H¹` Dirichlet-to-Neumann data:

- **Headline Theorem 2A
  (`disjointFace_nonlinear_convection_helmholtz_evanescent_convection_stability_3D`):**
  100% unweighted, 100% gauge-free uniform-in-`k` `O((1 + k)^{1/5} / (log log(1/δ))^{1/5})`
  `H⁻¹(Q_L)` stability for all 3 components `(A_m - B_m)_d` (`d : Fin 3`) for **every**
  `m ∈ Finset.Icc 1 N` and **all** `k > 0`, `0 < δ ≤ 1/27` (zero `k_min` cutoff), via a
  zero-filler rotated-pair 3-angle evanescent probe family `(α, β) ∈ {(1, 1), (2, 1), (1, 2)}`
  with exact norm equality `A₁² + B₁² = A₂² + B₂²` and `3×3` determinant `3√2 - 2√5 ≠ 0`.
- **Headline Theorem 2B
  (`disjointFace_nonlinear_convection_helmholtz_evanescent_reaction_stability_3D`):**
  Smooth polynomial-cutoff `H⁻¹ → L²` interpolation (`χ_n(x) = ∏ (1 - (2 x_j / L)^{2n})`) +
  Stage-2 evanescent subtraction yielding 100% unweighted uniform-in-`k`
  `O((1 + k)^{1/5} / (log log log(1/δ))^{1/5})` `H⁻¹(Q_L)` stability for `q_{m+1} - p_{m+1}` for
  **every** `m ∈ Finset.Icc 1 N` and **all** `k > 0`, `0 < δ ≤ 1/27`.
- **Headline Theorem 3
  (`disjointFace_nonlinear_convection_helmholtz_hybrid_increasing_stability_3D`):**
  100% unweighted uniform low-to-high frequency hybrid increasing stability
  `C₁ (1 + k)⁷ δ^{1/3} + C₃ / (k^{1/5} + (log log(1/δ))^{1/5})` for all 3 components
  `(A₁ - B₁)_d` across all `k ≥ π / L`, `0 < δ ≤ 1/27`.
- **Headline Theorem 4 (`disjointFace_nonlinear_convection_helmholtz_simultaneous_uniqueness_3D`):**
  **Zero-`C¹`** (`Continuous` coefficients only) simultaneous inductive gauge-free uniqueness of
  every `A_j` and every `q_{j+1}` (`j ∈ Finset.Icc 1 N`) from identical `F_+ × F_-` weak-`H¹`
  DtN maps at any single spectral-gap wavenumber `k > 0`.
- **Headline Theorem 5 (`concrete_disjointFace_nonlinear_convection_helmholtz_witness_3D`):**
  Concrete non-vacuous gauge-breaking witness (`A₁ = gaugeWitnessVec = ∇(gaugeWitnessPot)` vs `0`,
  `q₂ = p₂ = 0`) on `Q_1` for every `M ≥ 1` (`k_M = halfIntWavenumber 1 M ≥ π √M`) with realizable
  top-face weak-`H¹` solution and strictly nonzero `F_+ × F_-` DtN separation.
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
open MathlibExt.Analysis.Scattering.NonlinearConvectionHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering
namespace DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D

private abbrev R3 := Rd 3

private lemma dfc_continuous_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma dfc_hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι]
    (u : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ u, f i t)
      (∑ i ∈ u, (∏ j ∈ u.erase i, f j x) * f' i) x := by
  induction u using Finset.induction with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have ha_d := hf a (Finset.mem_insert_self a s)
    have hs_d := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := ha_d.mul hs_d
    have hfn : (fun t => ∏ i ∈ insert a s, f i t) =
        fun t => f a t * ∏ i ∈ s, f i t := funext fun t => Finset.prod_insert ha
    rw [hfn]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring

/-! ### Section 5.1: Axial `cosh·sinh^m` Kernel Replacement, All-`m` Derivative Sine-Product
Identities, and Unified Mixed-Basis Bernstein-Laplace Inversion -/

private lemma dfc_one_sub_one_sub_pow_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ) :
    1 - (1 - a) ^ m ≤ (m : ℝ) * a := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1a0 : 0 ≤ 1 - a := by linarith only [ha1]
    have h1a1 : 1 - a ≤ 1 := by linarith only [ha0]
    have hpk1 : (1 - a) ^ k ≤ 1 := pow_le_one₀ h1a0 h1a1
    have hstep : 1 - (1 - a) ^ (k + 1) = (1 - (1 - a) ^ k) + (1 - a) ^ k * a := by
      rw [pow_succ]; ring
    have hmul : (1 - a) ^ k * a ≤ a := mul_le_of_le_one_left ha0 hpk1
    push_cast; linarith only [hstep, ih, hmul]

private lemma dfc_abs_exp_sub_exp_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have h1 : ∀ a b : ℝ, a ≤ b → b ≤ M → Real.exp b - Real.exp a ≤ Real.exp M * (b - a) := by
    intro a b hab hbM
    have hsub : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring
    rw [hsub]
    have hlin : 1 - Real.exp (-(b - a)) ≤ b - a := by
      have := Real.add_one_le_exp (-(b - a)); linarith only [this]
    have hnn : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hab])
      linarith only [this]
    exact (mul_le_mul_of_nonneg_left hlin (Real.exp_pos b).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbM) (by linarith only [hab]))
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact h1 u v huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact h1 v u hvu hu

/-- **Axial `cosh·sinh^m` Kernel Replacement (`L¹` Error, Zero `C¹` Needed):**
For `m ≥ 1`, `2^{m+2} e^{-\gamma_s L} \cosh(\gamma_1 t) \sinh^m(\gamma_1 t) \sinh(\gamma_s(L-t))`
approximates `e^{r t}` in `L¹([0, L])` with the exact same `O(1/γ₁ + 1/γ_s + |Δr|)` bound as
`sinh^{m+1}` because `(1 + a)(1 - a)^m = (1 - a²)(1 - a)^{m-1} ∈ [(1 - a)^m, 1]`! -/
lemma integral_abs_evan_cosh_sinh_kernel_sub_exp_le {L γ₁ γs r R : ℝ} {m : ℕ}
    (hL : 0 < L) (hm : 1 ≤ m) (hγ1 : 0 < γ₁) (hγs : 0 < γs)
    (hr_nn : 0 ≤ r) (hR : max (((m : ℝ) + 1) * γ₁ - γs) r ≤ R) :
    (∫ t in (-L / 2)..(L / 2),
      |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
            Real.sinh (γs * (L / 2 - t))) -
        Real.exp (r * (t + L / 2))|) ≤
      Real.exp (R * L) *
        (((m : ℝ) / (2 * γ₁)) + (1 / (2 * γs)) +
          L ^ 2 * |((m : ℝ) + 1) * γ₁ - γs - r|) := by
  set r₀ : ℝ := ((m : ℝ) + 1) * γ₁ - γs
  have hR_nn : 0 ≤ R := hr_nn.trans ((le_max_right _ _).trans hR)
  have hpoint : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
      |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
            Real.sinh (γs * (L / 2 - t))) -
        Real.exp (r * (t + L / 2))| ≤
      Real.exp (R * L) *
        ((m : ℝ) * Real.exp (-2 * γ₁ * (t + L / 2)) +
         Real.exp (-2 * γs * (L / 2 - t)) + L * |r₀ - r|) := by
    intro t ht
    set u : ℝ := t + L / 2
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [ht.1]
    have huL : u ≤ L := by dsimp only [u]; linarith only [ht.2]
    have hLu0 : 0 ≤ L / 2 - t := by linarith only [ht.2]
    set a : ℝ := Real.exp (-2 * γ₁ * u)
    set b : ℝ := Real.exp (-2 * γs * (L / 2 - t))
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hγ1, hu0])
    have hb0 : 0 ≤ b := (Real.exp_pos _).le
    have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hγs, hLu0])
    have hch : 2 * Real.cosh (γ₁ * u) = Real.exp (γ₁ * u) * (1 + a) := by
      rw [Real.cosh_eq]; dsimp only [a]
      have h1 : Real.exp (γ₁ * u) * Real.exp (-2 * γ₁ * u) = Real.exp (-(γ₁ * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith only [h1, show Real.exp (γ₁ * u) * (1 + Real.exp (-2 * γ₁ * u)) =
        Real.exp (γ₁ * u) + Real.exp (γ₁ * u) * Real.exp (-2 * γ₁ * u) by ring]
    have hsh : 2 * Real.sinh (γ₁ * u) = Real.exp (γ₁ * u) * (1 - a) := by
      rw [Real.sinh_eq]; dsimp only [a]
      have h1 : Real.exp (γ₁ * u) * Real.exp (-2 * γ₁ * u) = Real.exp (-(γ₁ * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith only [h1, show Real.exp (γ₁ * u) * (1 - Real.exp (-2 * γ₁ * u)) =
        Real.exp (γ₁ * u) - Real.exp (γ₁ * u) * Real.exp (-2 * γ₁ * u) by ring]
    have hshs : 2 * Real.sinh (γs * (L / 2 - t)) = Real.exp (γs * (L / 2 - t)) * (1 - b) := by
      rw [Real.sinh_eq]; dsimp only [b]
      have h1 : Real.exp (γs * (L / 2 - t)) * Real.exp (-2 * γs * (L / 2 - t)) =
          Real.exp (-(γs * (L / 2 - t))) := by rw [← Real.exp_add]; congr 1; ring
      linarith only [h1, show Real.exp (γs * (L / 2 - t)) * (1 - Real.exp (-2 * γs * (L / 2 - t))) =
        Real.exp (γs * (L / 2 - t)) - Real.exp (γs * (L / 2 - t)) * Real.exp (-2 * γs * (L / 2 -
          t)) by
        ring]
    have hker : (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
        (Real.cosh (γ₁ * u) * Real.sinh (γ₁ * u) ^ m * Real.sinh (γs * (L / 2 - t))) =
        Real.exp (r₀ * u) * ((1 + a) * (1 - a) ^ m * (1 - b)) := by
      have h2m : (2 : ℝ) ^ (m + 2) * (Real.cosh (γ₁ * u) * Real.sinh (γ₁ * u) ^ m *
          Real.sinh (γs * (L / 2 - t))) =
          (2 * Real.cosh (γ₁ * u)) * (2 * Real.sinh (γ₁ * u)) ^ m *
            (2 * Real.sinh (γs * (L / 2 - t))) := by
        rw [mul_pow, pow_add, pow_two]; ring
      have hprod : (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.cosh (γ₁ * u) * Real.sinh (γ₁ * u) ^ m * Real.sinh (γs * (L / 2 - t))) =
          Real.exp (-γs * L) * ((2 * Real.cosh (γ₁ * u)) * (2 * Real.sinh (γ₁ * u)) ^ m *
            (2 * Real.sinh (γs * (L / 2 - t)))) := by
        calc _ = Real.exp (-γs * L) * ((2 : ℝ) ^ (m + 2) *
              (Real.cosh (γ₁ * u) * Real.sinh (γ₁ * u) ^ m * Real.sinh (γs * (L / 2 - t)))) := by
              ring
          _ = _ := by rw [h2m]
      rw [hprod, hch, hsh, hshs, mul_pow, ← Real.exp_nat_mul]
      have hexp : Real.exp (-γs * L) *
          (Real.exp (γ₁ * u) * Real.exp ((m : ℝ) * (γ₁ * u)) * Real.exp (γs * (L / 2 - t))) =
          Real.exp (r₀ * u) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [r₀, u]; ring
      calc Real.exp (-γs * L) *
            (Real.exp (γ₁ * u) * (1 + a) * (Real.exp ((m : ℝ) * (γ₁ * u)) * (1 - a) ^ m) *
              (Real.exp (γs * (L / 2 - t)) * (1 - b)))
          = (Real.exp (-γs * L) *
              (Real.exp (γ₁ * u) * Real.exp ((m : ℝ) * (γ₁ * u)) * Real.exp (γs * (L / 2 - t)))) *
              ((1 + a) * (1 - a) ^ m * (1 - b)) := by ring
        _ = _ := by rw [hexp]
    rw [hker]
    have htri := abs_sub_le (Real.exp (r₀ * u) * ((1 + a) * (1 - a) ^ m * (1 - b)))
      (Real.exp (r₀ * u)) (Real.exp (r * u))
    have h1 : |Real.exp (r₀ * u) * ((1 + a) * (1 - a) ^ m * (1 - b)) - Real.exp (r₀ * u)| ≤
        Real.exp (R * L) * ((m : ℝ) * a + b) := by
      have hfac : Real.exp (r₀ * u) * ((1 + a) * (1 - a) ^ m * (1 - b)) - Real.exp (r₀ * u) =
          -(Real.exp (r₀ * u) * (1 - (1 + a) * (1 - a) ^ m * (1 - b))) := by ring
      rw [hfac, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hprod_le1 : (1 + a) * (1 - a) ^ m ≤ 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ', show (1 + a) * ((1 - a) * (1 - a) ^ k) = (1 - a ^ 2) * (1 - a) ^ k by ring]
        have h1a2 : 1 - a ^ 2 ≤ 1 := by nlinarith only [sq_nonneg a]
        have h1ak : (1 - a) ^ k ≤ 1 := pow_le_one₀ (by linarith only [ha1]) (by linarith only [ha0])
        have h1ak_nn : 0 ≤ (1 - a) ^ k := pow_nonneg (by linarith only [ha1]) k
        nlinarith only [h1a2, h1ak, h1ak_nn, sq_nonneg a]
      have hprod_ge : (1 - a) ^ m ≤ (1 + a) * (1 - a) ^ m := by
        have hnn : 0 ≤ (1 - a) ^ m := pow_nonneg (by linarith only [ha1]) m
        nlinarith only [ha0, hnn]
      have hsub_nn : 0 ≤ 1 - (1 + a) * (1 - a) ^ m * (1 - b) := by
        have h1b : 1 - b ≤ 1 := by linarith only [hb0]
        have hnn : 0 ≤ (1 + a) * (1 - a) ^ m := mul_nonneg (by linarith only [ha0])
          (pow_nonneg (by linarith only [ha1]) m)
        nlinarith only [hprod_le1, h1b, hnn, hb1]
      rw [abs_of_nonneg hsub_nn]
      have hsub_le : 1 - (1 + a) * (1 - a) ^ m * (1 - b) ≤ (m : ℝ) * a + b := by
        have h1m : 1 - (1 - a) ^ m ≤ (m : ℝ) * a := dfc_one_sub_one_sub_pow_le ha0 ha1 m
        have h1mb : (1 - a) ^ m * (1 - b) ≤ (1 + a) * (1 - a) ^ m * (1 - b) :=
          mul_le_mul_of_nonneg_right hprod_ge (by linarith only [hb1])
        have hpk : (1 - a) ^ m ≤ 1 := pow_le_one₀ (by linarith only [ha1]) (by linarith only [ha0])
        nlinarith only [h1m, h1mb, hpk, hb0]
      have hexp_le : Real.exp (r₀ * u) ≤ Real.exp (R * L) := by
        refine Real.exp_le_exp.mpr ?_
        have hr0R : r₀ ≤ R := (le_max_left _ _).trans hR
        nlinarith only [hr0R, hR_nn, hu0, huL]
      exact mul_le_mul hexp_le hsub_le hsub_nn (Real.exp_pos _).le
    have h2 : |Real.exp (r₀ * u) - Real.exp (r * u)| ≤ Real.exp (R * L) * (L * |r₀ - r|) := by
      have hr0u : r₀ * u ≤ R * L := by
        have hr0R : r₀ ≤ R := (le_max_left _ _).trans hR
        nlinarith only [hr0R, hR_nn, hu0, huL]
      have hru : r * u ≤ R * L := by
        have hrR : r ≤ R := (le_max_right _ _).trans hR
        nlinarith only [hrR, hR_nn, hu0, huL]
      refine (dfc_abs_exp_sub_exp_le hr0u hru).trans ?_
      rw [show r₀ * u - r * u = (r₀ - r) * u by ring, abs_mul, abs_of_nonneg hu0]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left huL (abs_nonneg _)).trans_eq (mul_comm _ _))
        (Real.exp_pos _).le
    linarith only [htri, h1, h2]
  have hle_ab : -L / 2 ≤ L / 2 := by linarith only [hL]
  have hc_lhs : Continuous (fun t : ℝ =>
      |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
            Real.sinh (γs * (L / 2 - t))) -
        Real.exp (r * (t + L / 2))|) :=
    ((continuous_const.mul
      (((Real.continuous_cosh.comp (continuous_const.mul (continuous_id.add continuous_const))).mul
        ((Real.continuous_sinh.comp
          (continuous_const.mul (continuous_id.add continuous_const))).pow m)).mul
        (Real.continuous_sinh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))))).sub
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const)))).abs
  have hc_rhs : Continuous (fun t : ℝ => Real.exp (R * L) *
      ((m : ℝ) * Real.exp (-2 * γ₁ * (t + L / 2)) +
       Real.exp (-2 * γs * (L / 2 - t)) + L * |r₀ - r|)) :=
    continuous_const.mul
      (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.add continuous_const)))).add
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).add continuous_const)
  have hmono : (∫ t in (-L / 2)..(L / 2),
      |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
            Real.sinh (γs * (L / 2 - t))) -
        Real.exp (r * (t + L / 2))|) ≤
      ∫ t in (-L / 2)..(L / 2), Real.exp (R * L) *
        ((m : ℝ) * Real.exp (-2 * γ₁ * (t + L / 2)) +
         Real.exp (-2 * γs * (L / 2 - t)) + L * |r₀ - r|) :=
    intervalIntegral.integral_mono_on hle_ab
      (hc_lhs.intervalIntegrable (-L / 2) (L / 2))
      (hc_rhs.intervalIntegrable (-L / 2) (L / 2)) hpoint
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have he1 : ∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γ₁ * (t + L / 2)) ≤ 1 / (2 * γ₁) := by
    have hF : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => -Real.exp (-2 * γ₁ * (s + L / 2)) / (2 * γ₁))
          (Real.exp (-2 * γ₁ * (t + L / 2))) t := fun t _ => by
      have h1 : HasDerivAt (fun s => -2 * γ₁ * (s + L / 2)) (-2 * γ₁) t := by
        simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul (-2 * γ₁)
      exact (h1.exp.neg.div_const (2 * γ₁)).congr_deriv (by field_simp [hγ1.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.add continuous_const))).intervalIntegrable _ _)]
    have h0 : -L / 2 + L / 2 = 0 := by ring
    have hL' : L / 2 + L / 2 = L := by ring
    rw [h0, hL', mul_zero, Real.exp_zero]
    have hpos : 0 ≤ Real.exp (-2 * γ₁ * L) / (2 * γ₁) := by positivity
    linarith only [hpos, show -Real.exp (-2 * γ₁ * L) / (2 * γ₁) - -(1 : ℝ) / (2 * γ₁) =
      1 / (2 * γ₁) - Real.exp (-2 * γ₁ * L) / (2 * γ₁) by ring]
  have he2 : ∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γs * (L / 2 - t)) ≤ 1 / (2 * γs) := by
    have hF : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => Real.exp (-2 * γs * (L / 2 - s)) / (2 * γs))
          (Real.exp (-2 * γs * (L / 2 - t))) t := fun t _ => by
      have h1 : HasDerivAt (fun s => -2 * γs * (L / 2 - s)) (2 * γs) t := by
        have := ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).const_mul (-2 * γs)
        exact this.congr_deriv (by ring)
      exact (h1.exp.div_const (2 * γs)).congr_deriv (by field_simp [hγs.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
    have h0 : L / 2 - L / 2 = 0 := by ring
    have hL' : L / 2 - -L / 2 = L := by ring
    rw [h0, hL', mul_zero, Real.exp_zero]
    have hpos : 0 ≤ Real.exp (-2 * γs * L) / (2 * γs) := by positivity
    linarith only [hpos]
  have hi1 : IntervalIntegrable
      (fun t : ℝ => (m : ℝ) * Real.exp (-2 * γ₁ * (t + L / 2))) volume (-L / 2) (L / 2) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.add continuous_const)))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t : ℝ => Real.exp (-2 * γs * (L / 2 - t))) volume (-L / 2) (L / 2) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hi12 : IntervalIntegrable
      (fun t : ℝ => (m : ℝ) * Real.exp (-2 * γ₁ * (t + L / 2)) +
        Real.exp (-2 * γs * (L / 2 - t))) volume (-L / 2) (L / 2) := hi1.add hi2
  have hi3 : IntervalIntegrable (fun _ : ℝ => L * |r₀ - r|) volume (-L / 2) (L / 2) :=
    (continuous_const (y := L * |r₀ - r|)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have h1m := mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg (α := ℝ) m)
  have hstep : (m : ℝ) * (∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γ₁ * (t + L / 2))) +
      (∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γs * (L / 2 - t))) +
      (L / 2 - -L / 2) * (L * |r₀ - r|) ≤
      (m : ℝ) / (2 * γ₁) + 1 / (2 * γs) + L ^ 2 * |r₀ - r| := by
    have hL2 : (L / 2 - -L / 2) * (L * |r₀ - r|) = L ^ 2 * |r₀ - r| := by ring
    have hm1 : (m : ℝ) * (1 / (2 * γ₁)) = (m : ℝ) / (2 * γ₁) := by ring
    linarith only [h1m, he2, hL2, hm1]
  exact mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le

/-- **Sharp Max-Rate Axial Kernel Bound for `sinh^{m+1} * sinh`:**
Identical `max(((m+1)γ₁ - γs), r) ≤ R` form with exact `exp(R * L)` prefactor. -/
lemma integral_abs_evan_sinh_kernel_sub_exp_le_maxR {L γ₁ γs r R : ℝ} {m : ℕ}
    (hL : 0 < L) (hγ1 : 0 < γ₁) (hγs : 0 < γs)
    (hr_nn : 0 ≤ r) (hR : max (((m : ℝ) + 1) * γ₁ - γs) r ≤ R) :
    (∫ t in (-L / 2)..(L / 2),
      |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t))) -
        Real.exp (r * (t + L / 2))|) ≤
      Real.exp (R * L) *
        ((((m : ℝ) + 1) / (2 * γ₁)) + (1 / (2 * γs)) +
          L ^ 2 * |((m : ℝ) + 1) * γ₁ - γs - r|) := by
  set r₀ : ℝ := ((m : ℝ) + 1) * γ₁ - γs
  have hR_nn : 0 ≤ R := hr_nn.trans ((le_max_right _ _).trans hR)
  have hpoint : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
      |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t))) -
        Real.exp (r * (t + L / 2))| ≤
      Real.exp (R * L) *
        (((m : ℝ) + 1) * Real.exp (-2 * γ₁ * (t + L / 2)) +
         Real.exp (-2 * γs * (L / 2 - t)) + L * |r₀ - r|) := by
    intro t ht
    set u : ℝ := t + L / 2
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [ht.1]
    have huL : u ≤ L := by dsimp only [u]; linarith only [ht.2]
    have hLu0 : 0 ≤ L / 2 - t := by linarith only [ht.2]
    set a : ℝ := Real.exp (-2 * γ₁ * u)
    set b : ℝ := Real.exp (-2 * γs * (L / 2 - t))
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hγ1, hu0])
    have hb0 : 0 ≤ b := (Real.exp_pos _).le
    have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hγs, hLu0])
    have hsh : 2 * Real.sinh (γ₁ * u) = Real.exp (γ₁ * u) * (1 - a) := by
      rw [Real.sinh_eq]; dsimp only [a]
      have h1 : Real.exp (γ₁ * u) * Real.exp (-2 * γ₁ * u) = Real.exp (-(γ₁ * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith only [h1, show Real.exp (γ₁ * u) * (1 - Real.exp (-2 * γ₁ * u)) =
        Real.exp (γ₁ * u) - Real.exp (γ₁ * u) * Real.exp (-2 * γ₁ * u) by ring]
    have hshs : 2 * Real.sinh (γs * (L / 2 - t)) = Real.exp (γs * (L / 2 - t)) * (1 - b) := by
      rw [Real.sinh_eq]; dsimp only [b]
      have h1 : Real.exp (γs * (L / 2 - t)) * Real.exp (-2 * γs * (L / 2 - t)) =
          Real.exp (-(γs * (L / 2 - t))) := by rw [← Real.exp_add]; congr 1; ring
      linarith only [h1, show Real.exp (γs * (L / 2 - t)) * (1 - Real.exp (-2 * γs * (L / 2 - t))) =
        Real.exp (γs * (L / 2 - t)) - Real.exp (γs * (L / 2 - t)) * Real.exp (-2 * γs * (L / 2 -
          t)) by
        ring]
    have hker : (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
        (Real.sinh (γ₁ * u) ^ (m + 1) * Real.sinh (γs * (L / 2 - t))) =
        Real.exp (r₀ * u) * ((1 - a) ^ (m + 1) * (1 - b)) := by
      have h2m : (2 : ℝ) ^ (m + 2) * (Real.sinh (γ₁ * u) ^ (m + 1) *
          Real.sinh (γs * (L / 2 - t))) =
          (2 * Real.sinh (γ₁ * u)) ^ (m + 1) * (2 * Real.sinh (γs * (L / 2 - t))) := by
        rw [mul_pow, pow_succ (2 : ℝ) (m + 1)]; ring
      have hexp : Real.exp (-γs * L) *
          (Real.exp (γ₁ * u) ^ (m + 1) * Real.exp (γs * (L / 2 - t))) =
          Real.exp (r₀ * u) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [r₀, u]; push_cast; ring
      calc (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
            (Real.sinh (γ₁ * u) ^ (m + 1) * Real.sinh (γs * (L / 2 - t)))
          = Real.exp (-γs * L) * ((2 : ℝ) ^ (m + 2) *
            (Real.sinh (γ₁ * u) ^ (m + 1) * Real.sinh (γs * (L / 2 - t)))) := by ring
        _ = Real.exp (-γs * L) * ((2 * Real.sinh (γ₁ * u)) ^ (m + 1) *
            (2 * Real.sinh (γs * (L / 2 - t)))) := by rw [h2m]
        _ = Real.exp (-γs * L) * ((Real.exp (γ₁ * u) * (1 - a)) ^ (m + 1) *
            (Real.exp (γs * (L / 2 - t)) * (1 - b))) := by rw [hsh, hshs]
        _ = (Real.exp (-γs * L) * (Real.exp (γ₁ * u) ^ (m + 1) * Real.exp (γs * (L / 2 - t)))) *
            ((1 - a) ^ (m + 1) * (1 - b)) := by rw [mul_pow]; ring
        _ = _ := by rw [hexp]
    rw [hker]
    have htri := abs_sub_le (Real.exp (r₀ * u) * ((1 - a) ^ (m + 1) * (1 - b)))
      (Real.exp (r₀ * u)) (Real.exp (r * u))
    have h1 : |Real.exp (r₀ * u) * ((1 - a) ^ (m + 1) * (1 - b)) - Real.exp (r₀ * u)| ≤
        Real.exp (R * L) * (((m : ℝ) + 1) * a + b) := by
      have hfac : Real.exp (r₀ * u) * ((1 - a) ^ (m + 1) * (1 - b)) - Real.exp (r₀ * u) =
          -(Real.exp (r₀ * u) * (1 - (1 - a) ^ (m + 1) * (1 - b))) := by ring
      rw [hfac, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hpk : (1 - a) ^ (m + 1) ≤ 1 := pow_le_one₀ (by linarith only [ha1]) (by linarith only
                                                            [ha0])
      have hpk_nn : 0 ≤ (1 - a) ^ (m + 1) := pow_nonneg (by linarith only [ha1]) _
      have hsub_nn : 0 ≤ 1 - (1 - a) ^ (m + 1) * (1 - b) := by
        nlinarith only [hpk, hpk_nn, hb0, hb1]
      rw [abs_of_nonneg hsub_nn]
      have hsub_le : 1 - (1 - a) ^ (m + 1) * (1 - b) ≤ ((m : ℝ) + 1) * a + b := by
        have h1m : 1 - (1 - a) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * a :=
          dfc_one_sub_one_sub_pow_le ha0 ha1 (m + 1)
        push_cast at h1m
        nlinarith only [h1m, hpk, hb0]
      have hexp_le : Real.exp (r₀ * u) ≤ Real.exp (R * L) := by
        refine Real.exp_le_exp.mpr ?_
        have hr0R : r₀ ≤ R := (le_max_left _ _).trans hR
        nlinarith only [hr0R, hR_nn, hu0, huL]
      exact mul_le_mul hexp_le hsub_le hsub_nn (Real.exp_pos _).le
    have h2 : |Real.exp (r₀ * u) - Real.exp (r * u)| ≤ Real.exp (R * L) * (L * |r₀ - r|) := by
      have hr0u : r₀ * u ≤ R * L := by
        have hr0R : r₀ ≤ R := (le_max_left _ _).trans hR
        nlinarith only [hr0R, hR_nn, hu0, huL]
      have hru : r * u ≤ R * L := by
        have hrR : r ≤ R := (le_max_right _ _).trans hR
        nlinarith only [hrR, hR_nn, hu0, huL]
      refine (dfc_abs_exp_sub_exp_le hr0u hru).trans ?_
      rw [show r₀ * u - r * u = (r₀ - r) * u by ring, abs_mul, abs_of_nonneg hu0]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left huL (abs_nonneg _)).trans_eq (mul_comm _ _))
        (Real.exp_pos _).le
    linarith only [htri, h1, h2]
  have hle_ab : -L / 2 ≤ L / 2 := by linarith only [hL]
  have hc_lhs : Continuous (fun t : ℝ =>
      |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t))) -
        Real.exp (r * (t + L / 2))|) :=
    ((continuous_const.mul
      (((Real.continuous_sinh.comp
        (continuous_const.mul (continuous_id.add continuous_const))).pow (m + 1)).mul
        (Real.continuous_sinh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))))).sub
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const)))).abs
  have hc_rhs : Continuous (fun t : ℝ => Real.exp (R * L) *
      (((m : ℝ) + 1) * Real.exp (-2 * γ₁ * (t + L / 2)) +
       Real.exp (-2 * γs * (L / 2 - t)) + L * |r₀ - r|)) :=
    continuous_const.mul
      (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.add continuous_const)))).add
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).add continuous_const)
  have hmono : (∫ t in (-L / 2)..(L / 2),
      |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
          (Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t))) -
        Real.exp (r * (t + L / 2))|) ≤
      ∫ t in (-L / 2)..(L / 2), Real.exp (R * L) *
        (((m : ℝ) + 1) * Real.exp (-2 * γ₁ * (t + L / 2)) +
         Real.exp (-2 * γs * (L / 2 - t)) + L * |r₀ - r|) :=
    intervalIntegral.integral_mono_on hle_ab
      (hc_lhs.intervalIntegrable (-L / 2) (L / 2))
      (hc_rhs.intervalIntegrable (-L / 2) (L / 2)) hpoint
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have he1 : ∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γ₁ * (t + L / 2)) ≤ 1 / (2 * γ₁) := by
    have hF : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => -Real.exp (-2 * γ₁ * (s + L / 2)) / (2 * γ₁))
          (Real.exp (-2 * γ₁ * (t + L / 2))) t := fun t _ => by
      have h1 : HasDerivAt (fun s => -2 * γ₁ * (s + L / 2)) (-2 * γ₁) t := by
        simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul (-2 * γ₁)
      exact (h1.exp.neg.div_const (2 * γ₁)).congr_deriv (by field_simp [hγ1.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.add continuous_const))).intervalIntegrable _ _)]
    have h0 : -L / 2 + L / 2 = 0 := by ring
    have hL' : L / 2 + L / 2 = L := by ring
    rw [h0, hL', mul_zero, Real.exp_zero]
    have hpos : 0 ≤ Real.exp (-2 * γ₁ * L) / (2 * γ₁) := by positivity
    linarith only [hpos, show -Real.exp (-2 * γ₁ * L) / (2 * γ₁) - -(1 : ℝ) / (2 * γ₁) =
      1 / (2 * γ₁) - Real.exp (-2 * γ₁ * L) / (2 * γ₁) by ring]
  have he2 : ∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γs * (L / 2 - t)) ≤ 1 / (2 * γs) := by
    have hF : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => Real.exp (-2 * γs * (L / 2 - s)) / (2 * γs))
          (Real.exp (-2 * γs * (L / 2 - t))) t := fun t _ => by
      have h1 : HasDerivAt (fun s => -2 * γs * (L / 2 - s)) (2 * γs) t := by
        have := ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).const_mul (-2 * γs)
        exact this.congr_deriv (by ring)
      exact (h1.exp.div_const (2 * γs)).congr_deriv (by field_simp [hγs.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
    have h0 : L / 2 - L / 2 = 0 := by ring
    have hL' : L / 2 - -L / 2 = L := by ring
    rw [h0, hL', mul_zero, Real.exp_zero]
    have hpos : 0 ≤ Real.exp (-2 * γs * L) / (2 * γs) := by positivity
    linarith only [hpos]
  have hi1 : IntervalIntegrable
      (fun t : ℝ => ((m : ℝ) + 1) * Real.exp (-2 * γ₁ * (t + L / 2))) volume (-L / 2) (L / 2) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.add continuous_const)))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t : ℝ => Real.exp (-2 * γs * (L / 2 - t))) volume (-L / 2) (L / 2) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hi12 : IntervalIntegrable
      (fun t : ℝ => ((m : ℝ) + 1) * Real.exp (-2 * γ₁ * (t + L / 2)) +
        Real.exp (-2 * γs * (L / 2 - t))) volume (-L / 2) (L / 2) := hi1.add hi2
  have hi3 : IntervalIntegrable (fun _ : ℝ => L * |r₀ - r|) volume (-L / 2) (L / 2) :=
    (continuous_const (y := L * |r₀ - r|)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have h1m := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
  have hstep : ((m : ℝ) + 1) * (∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γ₁ * (t + L / 2))) +
      (∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γs * (L / 2 - t))) +
      (L / 2 - -L / 2) * (L * |r₀ - r|) ≤
      ((m : ℝ) + 1) / (2 * γ₁) + 1 / (2 * γs) + L ^ 2 * |r₀ - r| := by
    have hL2 : (L / 2 - -L / 2) * (L * |r₀ - r|) = L ^ 2 * |r₀ - r| := by ring
    have hm1 : ((m : ℝ) + 1) * (1 / (2 * γ₁)) = ((m : ℝ) + 1) / (2 * γ₁) := by ring
    linarith only [h1m, he2, hL2, hm1]
  exact mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le

/-- **Universal Even-Length Derivative Sine-Product Expansion:**
Differentiating `prod_sin_even_eq` in `u` gives the exact product-to-sum expansion of
`∑ i, a i * cos(a i * u) * ∏_{j ≠ i} sin(a j * u)`. -/
lemma prod_sin_deriv_even_eq (d : ℕ) (a : Fin (2 * d) → ℝ) (u : ℝ) :
    (∑ i : Fin (2 * d), a i * Real.cos (a i * u) *
      ∏ j ∈ Finset.univ.erase i, Real.sin (a j * u)) =
      -((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d)) *
        ∑ σ : Fin (2 * d) → Bool,
          (∏ j : Fin (2 * d), boolSign (σ j)) *
            (∑ j : Fin (2 * d), boolSign (σ j) * a j) *
            Real.sin ((∑ j : Fin (2 * d), boolSign (σ j) * a j) * u) := by
  let f : ℝ → ℝ := fun t => ∏ j : Fin (2 * d), Real.sin (a j * t)
  have hdf1 : HasDerivAt f
      (∑ i : Fin (2 * d), a i * Real.cos (a i * u) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (a j * u)) u := by
    have h1 := dfc_hasDerivAt_finset_prod Finset.univ
      (f := fun j (t : ℝ) => Real.sin (a j * t))
      (f' := fun j => a j * Real.cos (a j * u)) (x := u) fun j _ => by
        have hlin : HasDerivAt (fun t : ℝ => a j * t) (a j) u := by
          simpa using (hasDerivAt_id u).const_mul (a j)
        exact hlin.sin.congr_deriv (by ring)
    exact h1.congr_deriv (Finset.sum_congr rfl fun i _ => by ring)
  have hf_eq : f = fun t => ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d)) *
      ∑ σ : Fin (2 * d) → Bool, (∏ j : Fin (2 * d), boolSign (σ j)) *
        Real.cos ((∑ j : Fin (2 * d), boolSign (σ j) * a j) * t) := by
    funext t; dsimp only [f]
    rw [prod_sin_even_eq d (fun j => a j * t)]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  have hdf2 : HasDerivAt f
      (-((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d)) *
        ∑ σ : Fin (2 * d) → Bool,
          (∏ j : Fin (2 * d), boolSign (σ j)) *
            (∑ j : Fin (2 * d), boolSign (σ j) * a j) *
            Real.sin ((∑ j : Fin (2 * d), boolSign (σ j) * a j) * u)) u := by
    rw [hf_eq]
    have hsum := HasDerivAt.sum (u := Finset.univ)
      (A := fun (σ : Fin (2 * d) → Bool) (t : ℝ) =>
        (∏ j : Fin (2 * d), boolSign (σ j)) *
          Real.cos ((∑ j : Fin (2 * d), boolSign (σ j) * a j) * t))
      (A' := fun (σ : Fin (2 * d) → Bool) =>
        -((∏ j : Fin (2 * d), boolSign (σ j)) *
          (∑ j : Fin (2 * d), boolSign (σ j) * a j) *
          Real.sin ((∑ j : Fin (2 * d), boolSign (σ j) * a j) * u)))
      (x := u) fun σ _ => by
        have hlin : HasDerivAt (fun t : ℝ => (∑ j : Fin (2 * d), boolSign (σ j) * a j) * t)
            (∑ j : Fin (2 * d), boolSign (σ j) * a j) u := by
          simpa using (hasDerivAt_id u).const_mul (∑ j : Fin (2 * d), boolSign (σ j) * a j)
        exact (hlin.cos.const_mul _).congr_deriv (by ring)
    have hsum' : HasDerivAt
        (fun t : ℝ => ∑ σ : Fin (2 * d) → Bool,
          (∏ j : Fin (2 * d), boolSign (σ j)) *
            Real.cos ((∑ j : Fin (2 * d), boolSign (σ j) * a j) * t)) _ u :=
      hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only
        [Finset.sum_apply])
    exact (hsum'.const_mul _).congr_deriv (by rw [Finset.sum_neg_distrib]; ring)
  exact hdf1.unique hdf2

/-- **Universal Odd-Length Derivative Sine-Product Expansion:**
Differentiating `prod_sin_odd_eq` in `u` gives the exact product-to-sum expansion of
`∑ i, a i * cos(a i * u) * ∏_{j ≠ i} sin(a j * u)`. -/
lemma prod_sin_deriv_odd_eq (d : ℕ) (a : Fin (2 * d + 1) → ℝ) (u : ℝ) :
    (∑ i : Fin (2 * d + 1), a i * Real.cos (a i * u) *
      ∏ j ∈ Finset.univ.erase i, Real.sin (a j * u)) =
      ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) *
        ∑ σ : Fin (2 * d + 1) → Bool,
          (∏ j : Fin (2 * d + 1), boolSign (σ j)) *
            (∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) *
            Real.cos ((∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) * u) := by
  let f : ℝ → ℝ := fun t => ∏ j : Fin (2 * d + 1), Real.sin (a j * t)
  have hdf1 : HasDerivAt f
      (∑ i : Fin (2 * d + 1), a i * Real.cos (a i * u) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (a j * u)) u := by
    have h1 := dfc_hasDerivAt_finset_prod Finset.univ
      (f := fun j (t : ℝ) => Real.sin (a j * t))
      (f' := fun j => a j * Real.cos (a j * u)) (x := u) fun j _ => by
        have hlin : HasDerivAt (fun t : ℝ => a j * t) (a j) u := by
          simpa using (hasDerivAt_id u).const_mul (a j)
        exact hlin.sin.congr_deriv (by ring)
    exact h1.congr_deriv (Finset.sum_congr rfl fun i _ => by ring)
  have hf_eq : f = fun t => ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) *
      ∑ σ : Fin (2 * d + 1) → Bool, (∏ j : Fin (2 * d + 1), boolSign (σ j)) *
        Real.sin ((∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) * t) := by
    funext t; dsimp only [f]
    rw [prod_sin_odd_eq d (fun j => a j * t)]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  have hdf2 : HasDerivAt f
      (((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) *
        ∑ σ : Fin (2 * d + 1) → Bool,
          (∏ j : Fin (2 * d + 1), boolSign (σ j)) *
            (∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) *
            Real.cos ((∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) * u)) u := by
    rw [hf_eq]
    have hsum := HasDerivAt.sum (u := Finset.univ)
      (A := fun (σ : Fin (2 * d + 1) → Bool) (t : ℝ) =>
        (∏ j : Fin (2 * d + 1), boolSign (σ j)) *
          Real.sin ((∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) * t))
      (A' := fun (σ : Fin (2 * d + 1) → Bool) =>
        (∏ j : Fin (2 * d + 1), boolSign (σ j)) *
          (∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) *
          Real.cos ((∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) * u))
      (x := u) fun σ _ => by
        have hlin : HasDerivAt (fun t : ℝ => (∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) * t)
            (∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) u := by
          simpa using (hasDerivAt_id u).const_mul (∑ j : Fin (2 * d + 1), boolSign (σ j) * a j)
        exact (hlin.sin.const_mul _).congr_deriv (by ring)
    have hsum' : HasDerivAt
        (fun t : ℝ => ∑ σ : Fin (2 * d + 1) → Bool,
          (∏ j : Fin (2 * d + 1), boolSign (σ j)) *
            Real.sin ((∑ j : Fin (2 * d + 1), boolSign (σ j) * a j) * t)) _ u :=
      hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only
        [Finset.sum_apply])
    exact hsum'.const_mul _
  exact hdf1.unique hdf2

/-- **Unified Mixed-Basis Bernstein-Laplace Inversion (`useCos 0 = false`, ANY `c₁, c₂ : Bool`):**
Given Laplace moment bounds `|∫ W(x) e^{(1 + n)(x₀ + L/2)} mix₁(x₁) mix₂(x₂)| ≤ η e^{(n + 2) L}`
for `0 ≤ n ≤ K` (`K ≥ 2`), recovers an explicit upper bound on
`|mixBasisCoeff L ![false, c₁, c₂] W ![m₀, p, q]|` covering ALL 4 transverse parities at once! -/
lemma abs_mixBasisCoeff_le_of_laplace_moments
    {L M_W η : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hη : 0 ≤ η)
    (c₁ c₂ : Bool) {W : R3 → ℝ} (hW : Continuous W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (m₀ p q K : ℕ) (hK : 2 ≤ K)
    (hmom : ∀ n : ℕ, n ≤ K →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)| ≤
        η * Real.exp (((n : ℝ) + 2) * L)) :
    |mixBasisCoeff L ![false, c₁, c₂] W ![m₀, p, q]| ≤
      (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
        ((Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2)) /
        (8 * (K : ℝ)) +
      η * Real.exp (2 * L) * Real.sqrt (2 / L) *
        ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K := by
  set ω : ℝ := Real.pi * ((m₀ : ℝ) + 1) / L
  set h : ℝ → ℝ := fun u => dirSine1D L m₀ (Real.log u - L / 2) / u
  have ⟨hh_b, hd1, hd2, hh2_b⟩ := dirSine1D_log_div_deriv_bounds hL m₀
  set P : ℝ[X] := bernsteinPoly L K h
  set M_2 : ℝ := Real.sqrt (2 / L) * (ω ^ 2 + 3 * ω + 2)
  have hM2_nn : 0 ≤ M_2 := by dsimp only [M_2, ω]; positivity
  have hdeg : P.natDegree ≤ K := natDegree_bernsteinPoly_le L K h
  have hh_exp : ∀ x : R3, Real.exp (x 0 + L / 2) * h (Real.exp (x 0 + L / 2)) =
      dirSine1D L m₀ (x 0) := fun x => by
    dsimp only [h]
    rw [Real.log_exp, add_sub_cancel_right, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hS_cont : Continuous (fun x : R3 => mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)) :=
    ((mixBasis1D_contDiff L c₁ p).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
      ((mixBasis1D_contDiff L c₂ q).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hexp0_c : Continuous (fun x : R3 => Real.exp (x 0 + L / 2)) :=
    Real.continuous_exp.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)
  have hP_c : Continuous (fun x : R3 => P.eval (Real.exp (x 0 + L / 2))) :=
    P.continuous.comp hexp0_c
  have hmix_eq : ∀ x : R3, mixBasis3D L ![false, c₁, c₂] ![m₀, p, q] x =
      dirSine1D L m₀ (x 0) * mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2) := fun x => by
    unfold mixBasis3D; rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have h0 : mixBasis1D L false m₀ (x 0) = dirSine1D L m₀ (x 0) := rfl
    rw [h0]
  have hsplit : mixBasisCoeff L ![false, c₁, c₂] W ![m₀, p, q] =
      (∫ x in boxSetND b3 L, W x *
          (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)) +
      (∫ x in boxSetND b3 L, W x *
          (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)) := by
    unfold mixBasisCoeff
    have hpt : ∀ x : R3, W x * mixBasis3D L ![false, c₁, c₂] ![m₀, p, q] x =
        W x * (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2) +
        W x * (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2) := fun x => by
      rw [hmix_eq]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hc1 : Continuous (fun x : R3 => W x *
        (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)) := by
      have hc0 : Continuous (fun x : R3 => dirSine1D L m₀ (x 0) -
          Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) :=
        ((dirSine1D_contDiff L m₀).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub (hexp0_c.mul hP_c)
      have := (hW.mul hc0).mul hS_cont
      exact this.congr fun x => by simp only [Pi.mul_apply]; ring
    have hc2 : Continuous (fun x : R3 => W x *
        (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)) :=
      ((hW.mul (hexp0_c.mul hP_c)).mul hS_cont).congr fun x => by simp only [Pi.mul_apply]; ring
    exact integral_add (integrableOn_boxSetND_of_continuousR b3 L hc1)
      (integrableOn_boxSetND_of_continuousR b3 L hc2)
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hc1 : Continuous (fun x : R3 => W x *
        (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)) := by
      have hc0 : Continuous (fun x : R3 => dirSine1D L m₀ (x 0) -
          Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) :=
        ((dirSine1D_contDiff L m₀).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub (hexp0_c.mul hP_c)
      exact ((hW.mul hc0).mul hS_cont).congr fun x => by simp only [Pi.mul_apply]; ring
    refine abs_integral_le_integral_abs.trans ?_
    set B_pt : ℝ := M_W * (Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ)))) * (2 / L)
    refine (MeasureTheory.setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L hc1).abs
      (integrableOn_boxSetND_of_continuousR b3 L (f := fun _ => B_pt) continuous_const)
      (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
    · have hxcl := dfh_boxSetND_subset_closedBox3 hx
      have hx0 := dfh_mem_closedBox3_coord hxcl 0
      set u : ℝ := Real.exp (x 0 + L / 2)
      have hu1 : 1 ≤ u := Real.one_le_exp (by linarith only [hx0.1])
      have huL : u ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith only [hx0.2])
      have hbern := abs_eval_bernsteinPoly_sub_le hL hM2_nn hK hd1 hd2 hh2_b ⟨hu1, huL⟩
      have hdiff : |dirSine1D L m₀ (x 0) - u * P.eval u| ≤
          Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ))) := by
        rw [← hh_exp x, show u * h u - u * P.eval u = -(u * (P.eval u - h u)) by ring,
          abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul huL hbern (abs_nonneg _) (Real.exp_pos L).le
      have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
        Real.mul_self_sqrt (by positivity)
      have hS_b : |mixBasis1D L c₁ p (x 1)| * |mixBasis1D L c₂ q (x 2)| ≤ 2 / L :=
        (mul_le_mul (abs_mixBasis1D_le hL c₁ p (x 1)) (abs_mixBasis1D_le hL c₂ q (x 2))
          (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq hsq2L
      rw [abs_mul, abs_mul, abs_mul]
      calc |W x| * |dirSine1D L m₀ (x 0) - u * P.eval u| * |mixBasis1D L c₁ p (x 1)| *
            |mixBasis1D L c₂ q (x 2)|
          = (|W x| * |dirSine1D L m₀ (x 0) - u * P.eval u|) *
            (|mixBasis1D L c₁ p (x 1)| * |mixBasis1D L c₂ q (x 2)|) := by ring
        _ ≤ (M_W * (Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ))))) * (2 / L) :=
            mul_le_mul (mul_le_mul (hW_b x hxcl) hdiff (abs_nonneg _) hMW)
              hS_b (by positivity) (by positivity)
        _ = B_pt := rfl
    · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
        volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
      dsimp only [B_pt, M_2, ω]; field_simp [hL.ne']
  · have hP_eval : ∀ x : R3,
        W x * (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2) =
        ∑ n ∈ Finset.range (K + 1), P.coeff n *
          (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)) := fun x => by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Real.exp_nat_mul, show Real.exp (x 0 + L / 2) *
          (P.coeff n * Real.exp ((n : ℝ) * (x 0 + L / 2))) =
          P.coeff n * (Real.exp (x 0 + L / 2) * Real.exp ((n : ℝ) * (x 0 + L / 2))) by ring,
        ← Real.exp_add, show (x 0 + L / 2) + (n : ℝ) * (x 0 + L / 2) =
          (1 + (n : ℝ)) * (x 0 + L / 2) by ring]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hP_eval),
      sl_integral_finset_sum]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ n ∈ Finset.range (K + 1),
          |∫ x in boxSetND b3 L, P.coeff n *
              (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
                mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2))| ≤
            η * Real.exp (2 * L) * (|P.coeff n| * (Real.exp L) ^ n) := fun n hn => by
        rw [integral_const_mul, abs_mul]
        have hm := hmom n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        have hexp_n : Real.exp (((n : ℝ) + 2) * L) = Real.exp (2 * L) * (Real.exp L) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [hexp_n] at hm
        exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by ring)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hmaj_eq : ∑ n ∈ Finset.range (K + 1), |P.coeff n| * (Real.exp L) ^ n =
          polyMajorantNorm P (Real.exp L) :=
        (polyMajorantNorm_eq_sum_range P (Real.exp L) (Nat.lt_succ_of_le hdeg)).symm
      rw [hmaj_eq]
      have hmaj_le :=
        polyMajorantNorm_bernsteinPoly_le hL (Real.sqrt_nonneg (2 / L)) (by omega : 1 ≤ K) hh_b
      exact (mul_le_mul_of_nonneg_left hmaj_le (by positivity)).trans_eq (by ring)
    · intro n _
      have hc_n : Continuous (fun x : R3 => P.coeff n *
          (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2))) := by
        have hx0 : Continuous (fun x : R3 => x 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
        exact (continuous_const.mul ((hW.mul (Real.continuous_exp.comp
          (continuous_const.mul (hx0.add continuous_const)))).mul hS_cont)).congr fun x => by
          dsimp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply]; ring
      exact integrableOn_boxSetND_of_continuousR b3 L hc_n
/-! ### Section 5.2: Zero-Filler Rotated-Pair 3-Angle Evanescent Probes (ALL `m ≥ 1`,
  ALL `k > 0`) -/

/-- Three linearly independent rotation directions `(α, β) ∈ {(1, 1), (2, 1), (1, 2)}`
yielding the `3×3` matrix determinant `3√2 - 2√5 ≠ 0`. -/
def evanRotAlpha (dir : Fin 3) : ℕ :=
  match dir with | 0 => 1 | 1 => 2 | 2 => 1

def evanRotBeta (dir : Fin 3) : ℕ :=
  match dir with | 0 => 1 | 1 => 1 | 2 => 2

lemma evanRot_ab_bounds (dir : Fin 3) :
    1 ≤ evanRotAlpha dir ∧ evanRotAlpha dir ≤ 2 ∧
    1 ≤ evanRotBeta dir ∧ evanRotBeta dir ≤ 2 := by
  fin_cases dir <;> decide

noncomputable def evanRotRadius (dir : Fin 3) : ℝ :=
  Real.sqrt (((evanRotAlpha dir : ℝ)) ^ 2 + ((evanRotBeta dir : ℝ)) ^ 2)

lemma evanRotRadius_val (dir : Fin 3) :
    match dir with
    | 0 => evanRotRadius 0 = Real.sqrt 2
    | 1 => evanRotRadius 1 = Real.sqrt 5
    | 2 => evanRotRadius 2 = Real.sqrt 5 := by
  fin_cases dir <;> (unfold evanRotRadius evanRotAlpha evanRotBeta; norm_num)

lemma evanRotRadius_bounds (dir : Fin 3) :
    (1 : ℝ) ≤ evanRotRadius dir ∧ evanRotRadius dir ≤ 3 := by
  fin_cases dir
  · change (1 : ℝ) ≤ evanRotRadius 0 ∧ evanRotRadius 0 ≤ 3
    rw [evanRotRadius_val 0]
    exact ⟨Real.one_le_sqrt.mpr (by norm_num),
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 9)).trans_eq (by norm_num)⟩
  · change (1 : ℝ) ≤ evanRotRadius 1 ∧ evanRotRadius 1 ≤ 3
    rw [evanRotRadius_val 1]
    exact ⟨Real.one_le_sqrt.mpr (by norm_num),
      (Real.sqrt_le_sqrt (by norm_num : (5 : ℝ) ≤ 9)).trans_eq (by norm_num)⟩
  · change (1 : ℝ) ≤ evanRotRadius 2 ∧ evanRotRadius 2 ≤ 3
    rw [evanRotRadius_val 2]
    exact ⟨Real.one_le_sqrt.mpr (by norm_num),
      (Real.sqrt_le_sqrt (by norm_num : (5 : ℝ) ≤ 9)).trans_eq (by norm_num)⟩

lemma evanRotRadius_sq (dir : Fin 3) :
    evanRotRadius dir ^ 2 = ((evanRotAlpha dir : ℝ)) ^ 2 + ((evanRotBeta dir : ℝ)) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Balanced split `p = ⌈(m+1)/2⌉ = m / 2 + 1`, `q = ⌊(m+1)/2⌉ = (m + 1) / 2` with `p + q = m + 1`
and `p - q ∈ {0, 1}`, valid for EVERY `m ≥ 1`. -/
def evanRotP (m : ℕ) : ℕ := m / 2 + 1
def evanRotQ (m : ℕ) : ℕ := (m + 1) / 2

lemma evanRotPQ_props {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ evanRotP m ∧ 1 ≤ evanRotQ m ∧
    evanRotP m + evanRotQ m = m + 1 ∧
    evanRotQ m ≤ evanRotP m ∧ evanRotP m - evanRotQ m ≤ 1 ∧
    (2 : ℝ) * (evanRotP m : ℝ) * (evanRotQ m : ℝ) / ((m : ℝ) + 1) ≥ (1 : ℝ) / 2 := by
  unfold evanRotP evanRotQ
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  have h1 : (m + 1) ≤ 4 * (m / 2 + 1) * ((m + 1) / 2) := by
    have hq : 1 ≤ (m + 1) / 2 := by omega
    have hp : m + 1 ≤ 2 * (m / 2 + 1) := by omega
    nlinarith
  have h1r : ((m : ℝ) + 1) ≤ 4 * ((m / 2 + 1 : ℕ) : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [h1r]

/-- Exact zero-offset target constant `c_target(dir, m, L, P, Q, n_lap)` so that
`D = ⌊√(c_target * N)⌋` tunes `(m + 1) γ₁ - γ_s = (1 + n_lap) + O(1 / √N)` uniformly across
ALL three directions `(α, β) ∈ {(1, 1), (2, 1), (1, 2)}`! -/
noncomputable def evanRotTargetC (dir : Fin 3) (m : ℕ) (L : ℝ) (P Q n_lap : ℕ) : ℝ :=
  (((m : ℝ) + 1) / (2 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) * evanRotRadius dir)) *
    ((L / Real.pi) * (1 + (n_lap : ℝ)) +
      ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) / evanRotRadius dir)

lemma evanRotTargetC_pos (dir : Fin 3) {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L)
    (P Q n_lap : ℕ) : 0 < evanRotTargetC dir m L P Q n_lap := by
  have ⟨hp, hq, _, _, _, _⟩ := evanRotPQ_props hm
  have hr := (evanRotRadius_bounds dir).1
  unfold evanRotTargetC
  have hp_r : (0 : ℝ) < (evanRotP m : ℝ) := by exact_mod_cast hp
  have hq_r : (0 : ℝ) < (evanRotQ m : ℝ) := by exact_mod_cast hq
  positivity

lemma evanRotTargetC_le (dir : Fin 3) {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L)
    (P Q n_lap : ℕ) :
    evanRotTargetC dir m L P Q n_lap ≤
      2 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ))) := by
  have ⟨hp, hq, _, _, _, hfac⟩ := evanRotPQ_props hm
  have ⟨hr_lo, _⟩ := evanRotRadius_bounds dir
  have ⟨_, hα_hi, _, hβ_hi⟩ := evanRot_ab_bounds dir
  have hp_r : (0 : ℝ) < (evanRotP m : ℝ) := by exact_mod_cast hp
  have hq_r : (0 : ℝ) < (evanRotQ m : ℝ) := by exact_mod_cast hq
  have hpre : ((m : ℝ) + 1) / (2 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) * evanRotRadius dir) ≤
      2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_div_iff₀ (by norm_num) (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hfac
    have h2 : (m : ℝ) + 1 ≤ 2 * (2 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) := by linarith only [h1]
    nlinarith only [h2, hr_lo, show (0 : ℝ) ≤ 2 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) by positivity]
  have hPQ : ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) /
      evanRotRadius dir ≤ 2 * ((P : ℝ) + (Q : ℝ)) := by
    rw [div_le_iff₀ (by linarith only [hr_lo])]
    have hαr : (evanRotAlpha dir : ℝ) ≤ 2 := by exact_mod_cast hα_hi
    have hβr : (evanRotBeta dir : ℝ) ≤ 2 := by exact_mod_cast hβ_hi
    have hnum : (evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ) ≤
        2 * ((P : ℝ) + (Q : ℝ)) := by
      nlinarith only [hαr, hβr, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
    nlinarith only [hnum, hr_lo, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  unfold evanRotTargetC
  have hinner_nn : 0 ≤ (L / Real.pi) * (1 + (n_lap : ℝ)) +
      ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) / evanRotRadius dir := by
    positivity
  have hsum : (L / Real.pi) * (1 + (n_lap : ℝ)) +
      ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) / evanRotRadius dir ≤
      (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) := by linarith only [hPQ]
  exact mul_le_mul hpre hsum hinner_nn (by norm_num)

/-- Rotated-pair probe mode indices for `i : Fin (m + 1)`:
first `p` modes use `(α N + β D, β N - α D)`, remaining `q` modes use `(α N - β D, β N + α D)`. -/
def evanRotA (dir : Fin 3) (m N D : ℕ) (i : Fin (m + 1)) : ℕ :=
  if i.1 < evanRotP m then evanRotAlpha dir * N + evanRotBeta dir * D
  else evanRotAlpha dir * N - evanRotBeta dir * D

def evanRotB (dir : Fin 3) (m N D : ℕ) (i : Fin (m + 1)) : ℕ :=
  if i.1 < evanRotP m then evanRotBeta dir * N - evanRotAlpha dir * D
  else evanRotBeta dir * N + evanRotAlpha dir * D

def evanRotAs (dir : Fin 3) (m N D P : ℕ) : ℕ :=
  (∑ i : Fin (m + 1), evanRotA dir m N D i) + P

def evanRotBs (dir : Fin 3) (m N D Q : ℕ) : ℕ :=
  (∑ i : Fin (m + 1), evanRotB dir m N D i) + Q

lemma evanRot_card_lt_P {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun i : Fin (m + 1) => i.1 < evanRotP m).card = evanRotP m ∧
    (Finset.univ.filter fun i : Fin (m + 1) => ¬ (i.1 < evanRotP m)).card = evanRotQ m := by
  have ⟨_, _, hsum, _, _, _⟩ := evanRotPQ_props hm
  have h1 : (Finset.univ.filter fun i : Fin (m + 1) => i.1 < evanRotP m).card = evanRotP m := by
    have hbij : (Finset.univ.filter fun i : Fin (m + 1) => i.1 < evanRotP m).card =
        (Finset.univ : Finset (Fin (evanRotP m))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa using hbij
  have h2 : (Finset.univ.filter fun i : Fin (m + 1) => ¬ (i.1 < evanRotP m)).card = evanRotQ m := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m + 1)))) (p := fun i : Fin (m + 1) => i.1 < evanRotP m)
    simp only [Finset.card_univ, Fintype.card_fin, h1] at htot
    omega
  exact ⟨h1, h2⟩

private lemma evanRotTargetC_le_sharp (dir : Fin 3) {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L)
    (P Q n_lap : ℕ) :
    evanRotTargetC dir m L P Q n_lap ≤
      (3 / 2 : ℝ) * ((L / Real.pi) * (1 + (n_lap : ℝ)) + ((P : ℝ) + (Q : ℝ))) := by
  have ⟨hp, hq, _, _, _, hfac⟩ := evanRotPQ_props hm
  have hp_r : (0 : ℝ) < (evanRotP m : ℝ) := by exact_mod_cast hp
  have hq_r : (0 : ℝ) < (evanRotQ m : ℝ) := by exact_mod_cast hq
  have hr_ge : (7 / 5 : ℝ) ≤ evanRotRadius dir := by
    fin_cases dir
    · change (7 / 5 : ℝ) ≤ evanRotRadius 0
      rw [evanRotRadius_val 0, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    · change (7 / 5 : ℝ) ≤ evanRotRadius 1
      rw [evanRotRadius_val 1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    · change (7 / 5 : ℝ) ≤ evanRotRadius 2
      rw [evanRotRadius_val 2, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
  have hpre : ((m : ℝ) + 1) / (2 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) * evanRotRadius dir) ≤
      3 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_div_iff₀ (by norm_num) (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hfac
    have h2 : (m : ℝ) + 1 ≤ 2 * (2 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) := by linarith only [h1]
    nlinarith only [h2, hr_ge, show (0 : ℝ) ≤ 2 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) by positivity]
  have hPQ : ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) /
      evanRotRadius dir ≤ (P : ℝ) + (Q : ℝ) := by
    rw [div_le_iff₀ (by linarith only [hr_ge])]
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
    have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
    fin_cases dir
    · change (evanRotAlpha 0 : ℝ) * (P : ℝ) + (evanRotBeta 0 : ℝ) * (Q : ℝ) ≤
        ((P : ℝ) + (Q : ℝ)) * evanRotRadius 0
      rw [evanRotRadius_val 0]; unfold evanRotAlpha evanRotBeta
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      norm_num; nlinarith only [this, hP0, hQ0]
    · change (evanRotAlpha 1 : ℝ) * (P : ℝ) + (evanRotBeta 1 : ℝ) * (Q : ℝ) ≤
        ((P : ℝ) + (Q : ℝ)) * evanRotRadius 1
      rw [evanRotRadius_val 1]; unfold evanRotAlpha evanRotBeta
      have : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      norm_num; nlinarith only [this, hP0, hQ0]
    · change (evanRotAlpha 2 : ℝ) * (P : ℝ) + (evanRotBeta 2 : ℝ) * (Q : ℝ) ≤
        ((P : ℝ) + (Q : ℝ)) * evanRotRadius 2
      rw [evanRotRadius_val 2]; unfold evanRotAlpha evanRotBeta
      have : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      norm_num; nlinarith only [this, hP0, hQ0]
  unfold evanRotTargetC
  have hinner_nn : 0 ≤ (L / Real.pi) * (1 + (n_lap : ℝ)) +
      ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) / evanRotRadius dir := by
    have : 0 < evanRotRadius dir := by linarith only [hr_ge]
    positivity
  exact mul_le_mul hpre (by linarith only [hPQ]) hinner_nn (by norm_num)

/-- Auxiliary direction-0 rate bound `|γ₁ / ((π/L) N) - r| ≤ 2 (D² + k_sc²) / N²`. -/
private lemma evanRot_dir0_bound (dir : Fin 3) {L k_sc γ₁ : ℝ} {N D : ℕ}
    (hL : 0 < L) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hγ1_scaled : γ₁ = (Real.pi / L) *
      Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2))
    (hrad1_pos : (1 / 2 : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
      evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2) :
    |(γ₁ / ((Real.pi / L) * (N : ℝ))) - evanRotRadius dir| ≤
      2 * ((D : ℝ) ^ 2 + k_sc ^ 2) / (N : ℝ) ^ 2 := by
  have hr_lo : (1 : ℝ) ≤ evanRotRadius dir := (evanRotRadius_bounds dir).1
  rw [hγ1_scaled, show (Real.pi / L) *
      Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2) /
      ((Real.pi / L) * (N : ℝ)) - evanRotRadius dir =
      (Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2) -
        Real.sqrt ((evanRotRadius dir * (N : ℝ)) ^ 2)) / (N : ℝ) by
    rw [Real.sqrt_sq (by positivity)]; field_simp [hL.ne', Real.pi_ne_zero, hN_pos.ne']]
  set S1 := Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2)
  have hS1_nn : 0 ≤ S1 := Real.sqrt_nonneg _
  have hden_pos : 0 < S1 + Real.sqrt ((evanRotRadius dir * (N : ℝ)) ^ 2) := by
    rw [Real.sqrt_sq (by positivity)]; nlinarith only [hS1_nn, hr_lo, hN_pos]
  rw [sqrt_sub_sqrt_eq_div (by nlinarith only [hrad1_pos, hN_pos]) (sq_nonneg _) hden_pos,
    abs_div, abs_div, abs_of_pos hN_pos, abs_of_pos hden_pos]
  have hS1_lo : (1 / 2 : ℝ) * (N : ℝ) ≤ S1 := by
    dsimp only [S1]; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ))]
    exact Real.sqrt_le_sqrt (by nlinarith only [hrad1_pos])
  have hden2 : (evanRotRadius dir + 1 / 2) * (N : ℝ) ≤
      S1 + Real.sqrt ((evanRotRadius dir * (N : ℝ)) ^ 2) := by
    rw [Real.sqrt_sq (by positivity)]; linarith only [hS1_lo]
  have hnum5 : |evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2 -
      (evanRotRadius dir * (N : ℝ)) ^ 2| ≤ evanRotRadius dir ^ 2 * (D : ℝ) ^ 2 + k_sc ^ 2 := by
    rw [show evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2 -
        (evanRotRadius dir * (N : ℝ)) ^ 2 = evanRotRadius dir ^ 2 * (D : ℝ) ^ 2 - k_sc ^ 2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
  have hratio : evanRotRadius dir ^ 2 ≤ 2 * (evanRotRadius dir + 1 / 2) := by
    fin_cases dir
    · change evanRotRadius 0 ^ 2 ≤ 2 * (evanRotRadius 0 + 1 / 2)
      rw [evanRotRadius_sq, evanRotRadius_val 0]; unfold evanRotAlpha evanRotBeta
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      norm_num; linarith only [this]
    · change evanRotRadius 1 ^ 2 ≤ 2 * (evanRotRadius 1 + 1 / 2)
      rw [evanRotRadius_sq, evanRotRadius_val 1]; unfold evanRotAlpha evanRotBeta
      have : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      norm_num; linarith only [this]
    · change evanRotRadius 2 ^ 2 ≤ 2 * (evanRotRadius 2 + 1 / 2)
      rw [evanRotRadius_sq, evanRotRadius_val 2]; unfold evanRotAlpha evanRotBeta
      have : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      norm_num; linarith only [this]
  have hstep1 : |evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2 -
      (evanRotRadius dir * (N : ℝ)) ^ 2| / (S1 + Real.sqrt ((evanRotRadius dir * (N : ℝ)) ^ 2)) ≤
      2 * ((D : ℝ) ^ 2 + k_sc ^ 2) / (N : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hN_pos]
    have h1 : (evanRotRadius dir ^ 2 * (D : ℝ) ^ 2 + k_sc ^ 2) * (N : ℝ) ≤
        2 * ((D : ℝ) ^ 2 + k_sc ^ 2) * ((evanRotRadius dir + 1 / 2) * (N : ℝ)) := by
      have h1a : evanRotRadius dir ^ 2 * (D : ℝ) ^ 2 + k_sc ^ 2 ≤
          2 * ((D : ℝ) ^ 2 + k_sc ^ 2) * (evanRotRadius dir + 1 / 2) := by
        nlinarith only [hratio, hr_lo, sq_nonneg (D : ℝ), sq_nonneg k_sc]
      exact (mul_le_mul_of_nonneg_right h1a hN_pos.le).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left hden2 (by positivity : 0 ≤ 2 * ((D : ℝ) ^ 2 + k_sc ^ 2))
    have h3 := mul_le_mul_of_nonneg_right hnum5 hN_pos.le
    linarith only [h1, h2, h3]
  exact (div_le_div_of_nonneg_right hstep1 hN_pos.le).trans_eq (by ring)

/-- Exact norm equality `A_i² + B_i² = (α² + β²)(N² + D²)` for ALL `i : Fin (m + 1)`, plus exact
mode sums, evanescence, upper transverse bounds, and Laplace rate error `O((1 + C² + k_sc² + P² +
  Q²)/√N)`. -/
private lemma evanRot_mode_bounds_part1 (dir : Fin 3) {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k)
    {m N P Q n_lap : ℕ} (hm : 1 ≤ m)
    (hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ))
    (hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ)) :
    let c_t := evanRotTargetC dir m L P Q n_lap
    let D := Nat.floor (Real.sqrt (c_t * (N : ℝ)))
    let A := evanRotA dir m N D
    let B := evanRotB dir m N D
    let As := evanRotAs dir m N D P
    let Bs := evanRotBs dir m N D Q
    let γ₁ := wgEvanFreq L k (A ⟨0, Nat.succ_pos m⟩ - 1) (B ⟨0, Nat.succ_pos m⟩ - 1)
    let γs := wgEvanFreq L k (As - 1) (Bs - 1)
    (D : ℝ) ≤ (N : ℝ) / 3 ∧
    (∀ i : Fin (m + 1), 1 ≤ A i ∧ 1 ≤ B i ∧
      (A i : ℝ) ^ 2 + (B i : ℝ) ^ 2 = evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) ∧
      k ^ 2 ≤ wgTransFreq L (A i - 1) (B i - 1) ^ 2 ∧
      wgTransFreq L (A i - 1) (B i - 1) ≤ 4 * (N : ℝ) * (Real.pi / L) ∧
      wgEvanFreq L k (A i - 1) (B i - 1) = γ₁) ∧
    1 ≤ As ∧ 1 ≤ Bs ∧
    k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 ∧
    wgTransFreq L (As - 1) (Bs - 1) ≤ 4 * ((m : ℝ) + 1) * (N : ℝ) * (Real.pi / L) ∧
    γ₁ ≤ 4 * (N : ℝ) * (Real.pi / L) ∧
    (Real.pi / (2 * L)) * (N : ℝ) ≤ γ₁ ∧
    (Real.pi / (2 * L)) * ((m : ℝ) + 1) * (N : ℝ) ≤ γs ∧
    |((∑ i : Fin (m + 1), (A i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))) - (evanRotAlpha dir : ℝ)| ≤
      2 * (D : ℝ) / (N : ℝ) ∧
    |((∑ i : Fin (m + 1), (B i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))) - (evanRotBeta dir : ℝ)| ≤
      2 * (D : ℝ) / (N : ℝ) ∧
    |(γ₁ / ((Real.pi / L) * (N : ℝ))) - evanRotRadius dir| ≤
      2 * ((D : ℝ) ^ 2 + (k * L / Real.pi) ^ 2) / (N : ℝ) ^ 2 ∧
    (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 =
      evanRotRadius dir ^ 2 * ((((m : ℝ) + 1) * (N : ℝ)) ^ 2 +
        (((evanRotP m : ℝ) - (evanRotQ m : ℝ)) * (D : ℝ)) ^ 2) +
      2 * ((m : ℝ) + 1) *
        ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) * (N : ℝ) +
      2 * ((evanRotP m : ℝ) - (evanRotQ m : ℝ)) *
        ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) +
      ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) ∧
    ((1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) ^ 2 + (k * L / Real.pi) ^ 2 ≤
      (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 ∧
    (1 / 2 : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
      evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - (k * L / Real.pi) ^ 2 ∧
    γ₁ = (Real.pi / L) *
      Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - (k * L / Real.pi) ^ 2) ∧
    γs = (Real.pi / L) * Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - (k * L / Real.pi) ^ 2) := by
  intro c_t D A B As Bs γ₁ γs
  have ⟨hp, hq, hpq_sum, hq_le_p, hpq_diff, hfac⟩ := evanRotPQ_props hm
  have ⟨hα_lo, hα_hi, hβ_lo, hβ_hi⟩ := evanRot_ab_bounds dir
  have ⟨hr_lo, hr_hi⟩ := evanRotRadius_bounds dir
  have hr_sq := evanRotRadius_sq dir
  have hct_pos : 0 < c_t := evanRotTargetC_pos dir hm hL P Q n_lap
  have hct_le := evanRotTargetC_le dir hm hL P Q n_lap
  have hk_sc_nn0 : (0 : ℝ) ≤ k * L / Real.pi := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    linarith only [hN_k, hk_sc_nn0, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by
    linarith only [hN_k, hk_sc_nn0, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  have hct_sharp := evanRotTargetC_le_sharp dir hm hL P Q n_lap
  have hct_N : c_t ≤ (N : ℝ) / 9 := by
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
    have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
    have hLp : 0 ≤ (L / Real.pi) * (1 + (n_lap : ℝ)) := by positivity
    dsimp only [c_t]; linarith only [hct_sharp, hN_lo, hP0, hQ0, hLp]
  have hD_le_sq : (D : ℝ) ≤ Real.sqrt (c_t * (N : ℝ)) := Nat.floor_le (by positivity)
  have hD_gt_sq : Real.sqrt (c_t * (N : ℝ)) - 1 < (D : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt (c_t * (N : ℝ))); linarith only [this]
  have hD_le_N3 : (D : ℝ) ≤ (N : ℝ) / 3 := by
    have h1 : c_t * (N : ℝ) ≤ ((N : ℝ) / 3) ^ 2 := by nlinarith only [hct_N, hN_pos]
    exact hD_le_sq.trans ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity)))
  have hαr_lo : (1 : ℝ) ≤ (evanRotAlpha dir : ℝ) := by exact_mod_cast hα_lo
  have hαr_hi : (evanRotAlpha dir : ℝ) ≤ 2 := by exact_mod_cast hα_hi
  have hβr_lo : (1 : ℝ) ≤ (evanRotBeta dir : ℝ) := by exact_mod_cast hβ_lo
  have hβr_hi : (evanRotBeta dir : ℝ) ≤ 2 := by exact_mod_cast hβ_hi
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hβD_lt : evanRotBeta dir * D < evanRotAlpha dir * N := by
    have : (evanRotBeta dir : ℝ) * (D : ℝ) < (evanRotAlpha dir : ℝ) * (N : ℝ) := by
      nlinarith only [hβr_hi, hαr_lo, hD_le_N3, hD_nn, hN_pos]
    exact_mod_cast this
  have hαD_lt : evanRotAlpha dir * D < evanRotBeta dir * N := by
    have : (evanRotAlpha dir : ℝ) * (D : ℝ) < (evanRotBeta dir : ℝ) * (N : ℝ) := by
      nlinarith only [hαr_hi, hβr_lo, hD_le_N3, hD_nn, hN_pos]
    exact_mod_cast this
  set k_sc : ℝ := k * L / Real.pi
  have hksc_nn : 0 ≤ k_sc := by dsimp only [k_sc]; positivity
  have hk_eq : k = (Real.pi / L) * k_sc := by
    dsimp only [k_sc]; field_simp [hL.ne', Real.pi_ne_zero]
  have hA_ge1 : ∀ i : Fin (m + 1), 1 ≤ A i := fun i => by
    dsimp only [A, evanRotA]; split_ifs <;> omega
  have hB_ge1 : ∀ i : Fin (m + 1), 1 ≤ B i := fun i => by
    dsimp only [B, evanRotB]; split_ifs <;> omega
  have hsq_eq : ∀ i : Fin (m + 1),
      (A i : ℝ) ^ 2 + (B i : ℝ) ^ 2 = evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) := by
    intro i; dsimp only [A, B, evanRotA, evanRotB]; rw [hr_sq]
    split_ifs
    · rw [Nat.cast_add, Nat.cast_sub (le_of_lt hαD_lt)]; push_cast; ring
    · rw [Nat.cast_sub (le_of_lt hβD_lt), Nat.cast_add]; push_cast; ring
  have hμ_eq : ∀ i : Fin (m + 1), wgTransFreq L (A i - 1) (B i - 1) =
      (Real.pi / L) * (evanRotRadius dir * Real.sqrt ((N : ℝ) ^ 2 + (D : ℝ) ^ 2)) := fun i => by
    unfold wgTransFreq
    have hAi' : ((A i - 1 : ℕ) : ℝ) + 1 = (A i : ℝ) := by
      rw [Nat.cast_sub (hA_ge1 i)]; push_cast; ring
    have hBi' : ((B i - 1 : ℕ) : ℝ) + 1 = (B i : ℝ) := by
      rw [Nat.cast_sub (hB_ge1 i)]; push_cast; ring
    rw [hAi', hBi', hsq_eq i, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith only [hr_lo])]
  have hγ_eq : ∀ i : Fin (m + 1), wgEvanFreq L k (A i - 1) (B i - 1) = γ₁ := fun i => by
    dsimp only [γ₁]; unfold wgEvanFreq; rw [hμ_eq i, hμ_eq ⟨0, Nat.succ_pos m⟩]
  have hγ1_scaled : γ₁ = (Real.pi / L) *
      Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2) := by
    dsimp only [γ₁]; unfold wgEvanFreq; rw [hμ_eq ⟨0, Nat.succ_pos m⟩, hk_eq]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_sub,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos Real.pi_pos hL).le]
  have hrad1_pos : (1 / 2 : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
      evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2 := by
    have hk_N : k_sc ≤ (N : ℝ) / 4 := by
      linarith only [hN_k, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
    have hr1 : (1 : ℝ) ≤ evanRotRadius dir ^ 2 := by nlinarith only [hr_lo]
    nlinarith only [hr1, hk_N, hksc_nn, sq_nonneg (D : ℝ), hN_pos]
  have hμ1_ge_k : ∀ i : Fin (m + 1), k ^ 2 ≤ wgTransFreq L (A i - 1) (B i - 1) ^ 2 := fun i => by
    rw [hμ_eq i, hk_eq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hrad1_pos, hN_pos]) (sq_nonneg _)
  have hμ1_hi : ∀ i : Fin (m + 1),
      wgTransFreq L (A i - 1) (B i - 1) ≤ 4 * (N : ℝ) * (Real.pi / L) := fun i => by
    rw [hμ_eq i]
    have hsq : Real.sqrt ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) ≤ (4 / 3 : ℝ) * (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 / 3 : ℝ) * (N : ℝ))]
      exact Real.sqrt_le_sqrt (by nlinarith only [hD_le_N3, hD_nn, hN_pos])
    have hprod : evanRotRadius dir * Real.sqrt ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) ≤ 4 * (N : ℝ) := by
      nlinarith only [hr_hi, hsq, Real.sqrt_nonneg ((N : ℝ) ^ 2 + (D : ℝ) ^ 2), hN_pos]
    have := mul_le_mul_of_nonneg_left hprod (div_pos Real.pi_pos hL).le
    linarith only [this]
  have hγ1_hi : γ₁ ≤ 4 * (N : ℝ) * (Real.pi / L) := by
    dsimp only [γ₁]; unfold wgEvanFreq
    set μ₀ : ℝ := wgTransFreq L (A ⟨0, Nat.succ_pos m⟩ - 1) (B ⟨0, Nat.succ_pos m⟩ - 1)
    have hμ₀_nn : 0 ≤ μ₀ := (wgTransFreq_pos hL _ _).le
    have h1 : Real.sqrt (μ₀ ^ 2 - k ^ 2) ≤ μ₀ := by
      conv_rhs => rw [← Real.sqrt_sq hμ₀_nn]
      exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg k])
    exact h1.trans (hμ1_hi ⟨0, Nat.succ_pos m⟩)
  have hγ1_lo : (Real.pi / (2 * L)) * (N : ℝ) ≤ γ₁ := by
    rw [hγ1_scaled]
    have h1 : (1 / 2 : ℝ) * (N : ℝ) ≤
        Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ))]
      exact Real.sqrt_le_sqrt (by nlinarith only [hrad1_pos])
    have := mul_le_mul_of_nonneg_left h1 (div_pos Real.pi_pos hL).le
    linarith only [this, show (Real.pi / L) * ((1 / 2 : ℝ) * (N : ℝ)) =
      (Real.pi / (2 * L)) * (N : ℝ) by ring]
  -- Exact sum formulas for `∑ A_i` and `∑ B_i`
  have ⟨hcardP, hcardQ⟩ := evanRot_card_lt_P hm
  have hsumA : (∑ i : Fin (m + 1), (A i : ℝ)) =
      ((m : ℝ) + 1) * (evanRotAlpha dir : ℝ) * (N : ℝ) +
      ((evanRotP m : ℝ) - (evanRotQ m : ℝ)) * (evanRotBeta dir : ℝ) * (D : ℝ) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1)))
      (fun i : Fin (m + 1) => i.1 < evanRotP m) (fun i => (A i : ℝ))).symm
    rw [hsp]
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < evanRotP m), (A i : ℝ) =
        (evanRotP m : ℝ) * ((evanRotAlpha dir : ℝ) * (N : ℝ) + (evanRotBeta dir : ℝ) * (D : ℝ)) :=
          by
      have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < evanRotP m),
          (A i : ℝ) = (evanRotAlpha dir : ℝ) * (N : ℝ) + (evanRotBeta dir : ℝ) * (D : ℝ) := by
        intro i hi; dsimp only [A, evanRotA]
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]; push_cast; ring
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcardP, nsmul_eq_mul]
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ (i.1 < evanRotP m)), (A i : ℝ) =
        (evanRotQ m : ℝ) * ((evanRotAlpha dir : ℝ) * (N : ℝ) - (evanRotBeta dir : ℝ) * (D : ℝ)) :=
          by
      have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ (i.1 < evanRotP m)),
          (A i : ℝ) = (evanRotAlpha dir : ℝ) * (N : ℝ) - (evanRotBeta dir : ℝ) * (D : ℝ) := by
        intro i hi; dsimp only [A, evanRotA]
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
        rw [Nat.cast_sub (le_of_lt hβD_lt)]; push_cast; ring
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcardQ, nsmul_eq_mul]
    rw [hs1, hs2]
    have hpqr : (evanRotP m : ℝ) + (evanRotQ m : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hpq_sum
    rw [← hpqr]; ring
  have hsumB : (∑ i : Fin (m + 1), (B i : ℝ)) =
      ((m : ℝ) + 1) * (evanRotBeta dir : ℝ) * (N : ℝ) -
      ((evanRotP m : ℝ) - (evanRotQ m : ℝ)) * (evanRotAlpha dir : ℝ) * (D : ℝ) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1)))
      (fun i : Fin (m + 1) => i.1 < evanRotP m) (fun i => (B i : ℝ))).symm
    rw [hsp]
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < evanRotP m), (B i : ℝ) =
        (evanRotP m : ℝ) * ((evanRotBeta dir : ℝ) * (N : ℝ) - (evanRotAlpha dir : ℝ) * (D : ℝ)) :=
          by
      have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < evanRotP m),
          (B i : ℝ) = (evanRotBeta dir : ℝ) * (N : ℝ) - (evanRotAlpha dir : ℝ) * (D : ℝ) := by
        intro i hi; dsimp only [B, evanRotB]
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
        rw [Nat.cast_sub (le_of_lt hαD_lt)]; push_cast; ring
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcardP, nsmul_eq_mul]
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ (i.1 < evanRotP m)), (B i : ℝ) =
        (evanRotQ m : ℝ) * ((evanRotBeta dir : ℝ) * (N : ℝ) + (evanRotAlpha dir : ℝ) * (D : ℝ)) :=
          by
      have hcon : ∀ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ¬ (i.1 < evanRotP m)),
          (B i : ℝ) = (evanRotBeta dir : ℝ) * (N : ℝ) + (evanRotAlpha dir : ℝ) * (D : ℝ) := by
        intro i hi; dsimp only [B, evanRotB]
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]; push_cast; ring
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcardQ, nsmul_eq_mul]
    rw [hs1, hs2]
    have hpqr : (evanRotP m : ℝ) + (evanRotQ m : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hpq_sum
    rw [← hpqr]; ring
  have hAs_c : (As : ℝ) = (∑ i : Fin (m + 1), (A i : ℝ)) + (P : ℝ) := by
    dsimp only [As, evanRotAs]; push_cast; rfl
  have hBs_c : (Bs : ℝ) = (∑ i : Fin (m + 1), (B i : ℝ)) + (Q : ℝ) := by
    dsimp only [Bs, evanRotBs]; push_cast; rfl
  have hAs_ge1 : 1 ≤ As := by
    have h0 := hA_ge1 ⟨0, Nat.succ_pos m⟩
    have hle : A ⟨0, Nat.succ_pos m⟩ ≤ ∑ i : Fin (m + 1), A i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    dsimp only [As, evanRotAs, A] at h0 hle ⊢; omega
  have hBs_ge1 : 1 ≤ Bs := by
    have h0 := hB_ge1 ⟨0, Nat.succ_pos m⟩
    have hle : B ⟨0, Nat.succ_pos m⟩ ≤ ∑ i : Fin (m + 1), B i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    dsimp only [Bs, evanRotBs, B] at h0 hle ⊢; omega
  -- Exact identity for `As² + Bs²` (the `N D` cross-term cancels identically!)
  set δ_pq : ℝ := (evanRotP m : ℝ) - (evanRotQ m : ℝ)
  have hδ_nn : 0 ≤ δ_pq := by
    dsimp only [δ_pq]; have : (evanRotQ m : ℝ) ≤ (evanRotP m : ℝ) := by exact_mod_cast hq_le_p
    linarith only [this]
  have hδ_le1 : δ_pq ≤ 1 := by
    dsimp only [δ_pq]
    have : ((evanRotP m - evanRotQ m : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hpq_diff
    rw [Nat.cast_sub hq_le_p] at this; exact this
  have hAsBs_sq : (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 =
      evanRotRadius dir ^ 2 * ((((m : ℝ) + 1) * (N : ℝ)) ^ 2 + (δ_pq * (D : ℝ)) ^ 2) +
      2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
        (N : ℝ) +
      2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) +
      ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) := by
    rw [hAs_c, hBs_c, hsumA, hsumB, hr_sq]; dsimp only [δ_pq]; ring
  have hAsBs_lo : ((1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) ^ 2 + k_sc ^ 2 ≤
      (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 := by
    rw [hAsBs_sq]
    have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
    have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
    have hPQ_N : (P : ℝ) + (Q : ℝ) ≤ (N : ℝ) / 4 := by linarith only [hN_k, hksc_nn]
    have hk_N : k_sc ≤ (N : ℝ) / 4 := by linarith only [hN_k, hP_nn, hQ_nn]
    have hr1 : (1 : ℝ) ≤ evanRotRadius dir ^ 2 := by nlinarith only [hr_lo]
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
    have hcross : -(2 * ((P : ℝ) + (Q : ℝ)) * (D : ℝ)) ≤
        δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) := by
      have h1 : -(2 * ((P : ℝ) + (Q : ℝ))) ≤
          (evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ) := by
        nlinarith only [hβr_lo, hαr_hi, hP_nn, hQ_nn]
      have h2 : -(2 * ((P : ℝ) + (Q : ℝ))) ≤
          δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) := by
        nlinarith only [h1, hδ_nn, hδ_le1, hP_nn, hQ_nn]
      nlinarith only [h2, hD_nn]
    have hcross_N : 2 * ((P : ℝ) + (Q : ℝ)) * (D : ℝ) ≤ (1 / 6 : ℝ) * (N : ℝ) ^ 2 := by
      nlinarith only [hPQ_N, hD_le_N3, hD_nn, hP_nn, hQ_nn, hN_pos]
    have hmN2 : ((1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) ^ 2 =
        (1 / 4 : ℝ) * (((m : ℝ) + 1) * (N : ℝ)) ^ 2 := by ring
    have hr_mN : (((m : ℝ) + 1) * (N : ℝ)) ^ 2 ≤
        evanRotRadius dir ^ 2 * (((m : ℝ) + 1) * (N : ℝ)) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hr1
    have hN2_le : (N : ℝ) ^ 2 ≤ (((m : ℝ) + 1) * (N : ℝ)) ^ 2 := by
      have h1 : (N : ℝ) ≤ ((m : ℝ) + 1) * (N : ℝ) := le_mul_of_one_le_left hN_pos.le hm1_r
      exact pow_le_pow_left₀ hN_pos.le h1 2
    have hk2 : k_sc ^ 2 ≤ (1 / 16 : ℝ) * (N : ℝ) ^ 2 := by nlinarith only [hk_N, hksc_nn, hN_pos]
    have hlin_nn : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) *
        ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) * (N : ℝ) := by
      positivity
    have hδD2_nn : 0 ≤ evanRotRadius dir ^ 2 * (δ_pq * (D : ℝ)) ^ 2 := by positivity
    linarith only [hmN2, hr_mN, hN2_le, hk2, hcross, hcross_N, hlin_nn, hδD2_nn,
      sq_nonneg (N : ℝ), sq_nonneg (P : ℝ), sq_nonneg (Q : ℝ),
      show evanRotRadius dir ^ 2 * ((((m : ℝ) + 1) * (N : ℝ)) ^ 2 + (δ_pq * (D : ℝ)) ^ 2) =
        evanRotRadius dir ^ 2 * (((m : ℝ) + 1) * (N : ℝ)) ^ 2 +
        evanRotRadius dir ^ 2 * (δ_pq * (D : ℝ)) ^ 2 by ring,
      show 2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) -
        (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) =
        2 * (δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) -
          (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ)) by ring]
  have hμs_eq : wgTransFreq L (As - 1) (Bs - 1) =
      (Real.pi / L) * Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) := by
    unfold wgTransFreq
    rw [show ((As - 1 : ℕ) : ℝ) + 1 = (As : ℝ) by rw [Nat.cast_sub hAs_ge1]; push_cast; ring,
      show ((Bs - 1 : ℕ) : ℝ) + 1 = (Bs : ℝ) by rw [Nat.cast_sub hBs_ge1]; push_cast; ring]
  have hμs_ge_k : k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 := by
    rw [hμs_eq, hk_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hAsBs_lo, sq_nonneg ((1 / 2 : ℝ) *
      ((m : ℝ) + 1) * (N : ℝ))]) (sq_nonneg _)
  have hμs_hi : wgTransFreq L (As - 1) (Bs - 1) ≤ 4 * ((m : ℝ) + 1) * (N : ℝ) * (Real.pi / L) := by
    rw [hμs_eq]
    have hsq : Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) ≤ 4 * ((m : ℝ) + 1) * (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) + 1) * (N : ℝ))]
      refine Real.sqrt_le_sqrt ?_
      have hAs_nn : (0 : ℝ) ≤ (As : ℝ) := Nat.cast_nonneg _
      have hBs_nn : (0 : ℝ) ≤ (Bs : ℝ) := Nat.cast_nonneg _
      have hPQ_N : (P : ℝ) + (Q : ℝ) ≤ (N : ℝ) / 4 := by linarith only [hN_k, hksc_nn]
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ m + 1)
      have hAs2 : (As : ℝ) ≤ (275 / 100 : ℝ) * ((m : ℝ) + 1) * (N : ℝ) := by
        rw [hAs_c, hsumA]
        have hβD : (evanRotBeta dir : ℝ) * (D : ℝ) ≤ (2 / 3 : ℝ) * (N : ℝ) := by
          nlinarith only [hβr_hi, hD_le_N3, hD_nn]
        have hδD : δ_pq * (evanRotBeta dir : ℝ) * (D : ℝ) ≤ (2 / 3 : ℝ) * (N : ℝ) := by
          have : δ_pq * ((evanRotBeta dir : ℝ) * (D : ℝ)) ≤ (2 / 3 : ℝ) * (N : ℝ) := by
            nlinarith only [hβD, hδ_nn, hδ_le1, hN_pos]
          linarith only [this, show δ_pq * (evanRotBeta dir : ℝ) * (D : ℝ) =
            δ_pq * ((evanRotBeta dir : ℝ) * (D : ℝ)) by ring]
        have hαmN : ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (N : ℝ)) ≤
            2 * ((m : ℝ) + 1) * (N : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hαr_hi (by positivity : 0 ≤ ((m : ℝ) + 1) * (N : ℝ))
          linarith only [h, show ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (N : ℝ)) =
            (((m : ℝ) + 1) * (N : ℝ)) * (evanRotAlpha dir : ℝ) by ring,
            show 2 * ((m : ℝ) + 1) * (N : ℝ) = (((m : ℝ) + 1) * (N : ℝ)) * 2 by ring]
        have h1 : (2 / 3 : ℝ) * (N : ℝ) + (P : ℝ) ≤ (3 / 4 : ℝ) * ((m : ℝ) + 1) * (N : ℝ) := by
          nlinarith only [hPQ_N, Nat.cast_nonneg (α := ℝ) Q, hm2, hN_pos]
        linarith only [hαmN, hδD, h1]
      have hBs2 : (Bs : ℝ) ≤ (25 / 10 : ℝ) * ((m : ℝ) + 1) * (N : ℝ) := by
        rw [hBs_c, hsumB]
        have hδD : 0 ≤ δ_pq * (evanRotAlpha dir : ℝ) * (D : ℝ) := by positivity
        have hβmN : ((m : ℝ) + 1) * ((evanRotBeta dir : ℝ) * (N : ℝ)) ≤
            2 * ((m : ℝ) + 1) * (N : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hβr_hi (by positivity : 0 ≤ ((m : ℝ) + 1) * (N : ℝ))
          linarith only [h, show ((m : ℝ) + 1) * ((evanRotBeta dir : ℝ) * (N : ℝ)) =
            (((m : ℝ) + 1) * (N : ℝ)) * (evanRotBeta dir : ℝ) by ring,
            show 2 * ((m : ℝ) + 1) * (N : ℝ) = (((m : ℝ) + 1) * (N : ℝ)) * 2 by ring]
        have hQN : (Q : ℝ) ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ) := by
          nlinarith only [hPQ_N, Nat.cast_nonneg (α := ℝ) P, hm1_r, hN_pos]
        linarith only [hβmN, hδD, hQN]
      nlinarith only [hAs_nn, hBs_nn, hAs2, hBs2]
    have := mul_le_mul_of_nonneg_left hsq (div_pos Real.pi_pos hL).le
    linarith only [this]
  have hγs_scaled : γs = (Real.pi / L) * Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - k_sc ^ 2) := by
    dsimp only [γs]; unfold wgEvanFreq; rw [hμs_eq, hk_eq, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), ← mul_sub, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_pos Real.pi_pos hL).le]
  have hγs_lo : (Real.pi / (2 * L)) * ((m : ℝ) + 1) * (N : ℝ) ≤ γs := by
    rw [hγs_scaled]
    have h1 : (1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ) ≤
        Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - k_sc ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ))]
      exact Real.sqrt_le_sqrt (by linarith only [hAsBs_lo])
    have := mul_le_mul_of_nonneg_left h1 (div_pos Real.pi_pos hL).le
    linarith only [this, show (Real.pi / L) * ((1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) =
      (Real.pi / (2 * L)) * ((m : ℝ) + 1) * (N : ℝ) by ring]
  -- Direction-vector convergence bounds for `(∑ A_i)/((m+1)N)`, `(∑ B_i)/((m+1)N)`, `γ₁/((π/L)N)`
  have hdirA : |((∑ i : Fin (m + 1), (A i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))) -
      (evanRotAlpha dir : ℝ)| ≤ 2 * (D : ℝ) / (N : ℝ) := by
    rw [hsumA]
    have hdiff : (((m : ℝ) + 1) * (evanRotAlpha dir : ℝ) * (N : ℝ) +
        δ_pq * (evanRotBeta dir : ℝ) * (D : ℝ)) / (((m : ℝ) + 1) * (N : ℝ)) -
        (evanRotAlpha dir : ℝ) =
        (δ_pq * (evanRotBeta dir : ℝ) / ((m : ℝ) + 1)) * ((D : ℝ) / (N : ℝ)) := by
      field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity, hN_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ_pq * (evanRotBeta dir : ℝ) /
      ((m : ℝ) + 1)), abs_of_nonneg (by positivity : 0 ≤ (D : ℝ) / (N : ℝ))]
    have h1 : δ_pq * (evanRotBeta dir : ℝ) / ((m : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
      nlinarith only [hδ_nn, hδ_le1, hβr_hi, hm1]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have hdirB : |((∑ i : Fin (m + 1), (B i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))) -
      (evanRotBeta dir : ℝ)| ≤ 2 * (D : ℝ) / (N : ℝ) := by
    rw [hsumB]
    have hdiff : (((m : ℝ) + 1) * (evanRotBeta dir : ℝ) * (N : ℝ) -
        δ_pq * (evanRotAlpha dir : ℝ) * (D : ℝ)) / (((m : ℝ) + 1) * (N : ℝ)) -
        (evanRotBeta dir : ℝ) =
        -(δ_pq * (evanRotAlpha dir : ℝ) / ((m : ℝ) + 1)) * ((D : ℝ) / (N : ℝ)) := by
      field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity, hN_pos.ne']; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ_pq * (evanRotAlpha dir : ℝ) /
      ((m : ℝ) + 1)), abs_of_nonneg (by positivity : 0 ≤ (D : ℝ) / (N : ℝ))]
    have h1 : δ_pq * (evanRotAlpha dir : ℝ) / ((m : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
      nlinarith only [hδ_nn, hδ_le1, hαr_hi, hm1]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have hdir0 := evanRot_dir0_bound dir hL hN_pos hγ1_scaled hrad1_pos
  exact ⟨hD_le_N3, fun i => ⟨hA_ge1 i, hB_ge1 i, hsq_eq i, hμ1_ge_k i, hμ1_hi i, hγ_eq i⟩,
    hAs_ge1, hBs_ge1, hμs_ge_k, hμs_hi, hγ1_hi, hγ1_lo, hγs_lo, hdirA, hdirB, hdir0,
    hAsBs_sq, hAsBs_lo, hrad1_pos, hγ1_scaled, hγs_scaled⟩

private lemma evanRot_R2_err (dir : Fin 3) {k_sc : ℝ}
    {m N D P Q : ℕ} (hm : 1 ≤ m) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hAsBs_sq :
      let As := evanRotAs dir m N D P
      let Bs := evanRotBs dir m N D Q
      let δ_pq : ℝ := (evanRotP m : ℝ) - (evanRotQ m : ℝ)
      (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 =
        evanRotRadius dir ^ 2 * ((((m : ℝ) + 1) * (N : ℝ)) ^ 2 + (δ_pq * (D : ℝ)) ^ 2) +
        2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
          (N : ℝ) +
        2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) +
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2))
    (hAsBs_lo :
      ((1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) ^ 2 ≤
        (evanRotAs dir m N D P : ℝ) ^ 2 + (evanRotBs dir m N D Q : ℝ) ^ 2 - k_sc ^ 2) :
    |Real.sqrt ((evanRotAs dir m N D P : ℝ) ^ 2 + (evanRotBs dir m N D Q : ℝ) ^ 2 - k_sc ^ 2) -
        ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)| ≤
      ((m : ℝ) + 1) * (2 * (D : ℝ) ^ 2 / (N : ℝ) + k_sc ^ 2 / (N : ℝ) +
        4 * ((P : ℝ) + (Q : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ)) := by
  set As : ℕ := evanRotAs dir m N D P
  set Bs : ℕ := evanRotBs dir m N D Q
  set δ_pq : ℝ := (evanRotP m : ℝ) - (evanRotQ m : ℝ)
  set R2 : ℝ := Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - k_sc ^ 2)
  have ⟨_, _, _, hq_le_p, hpq_diff, _⟩ := evanRotPQ_props hm
  have ⟨_, hα_hi, _, hβ_hi⟩ := evanRot_ab_bounds dir
  have ⟨hr_lo, _⟩ := evanRotRadius_bounds dir
  have hr_sq := evanRotRadius_sq dir
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hαr_hi : (evanRotAlpha dir : ℝ) ≤ 2 := by exact_mod_cast hα_hi
  have hβr_hi : (evanRotBeta dir : ℝ) ≤ 2 := by exact_mod_cast hβ_hi
  have hδ_nn : 0 ≤ δ_pq := by
    have : (evanRotQ m : ℝ) ≤ (evanRotP m : ℝ) := by exact_mod_cast hq_le_p
    dsimp only [δ_pq]; linarith only [this]
  have hδ_le1 : δ_pq ≤ 1 := by
    have : (evanRotP m : ℝ) ≤ (evanRotQ m : ℝ) + 1 := by
      exact_mod_cast (by omega : evanRotP m ≤ evanRotQ m + 1)
    dsimp only [δ_pq]; linarith only [this]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hr2_le5 : evanRotRadius dir ^ 2 ≤ 5 := by
    rw [hr_sq]; fin_cases dir <;> (unfold evanRotAlpha evanRotBeta; norm_num)
  set M0 := ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)
  have hden2_pos : 0 < R2 + M0 := by
    have hM0_pos : 0 < M0 := by dsimp only [M0]; positivity
    have hR2_nn : 0 ≤ R2 := Real.sqrt_nonneg _
    linarith only [hM0_pos, hR2_nn]
  have hden2_lo : ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ) ≤ R2 + M0 := by
    have hR2_nn : 0 ≤ R2 := Real.sqrt_nonneg _
    dsimp only [M0]; linarith only [hR2_nn]
  have hR2_diff : R2 - M0 = (((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - k_sc ^ 2) - M0 ^ 2) / (R2 + M0) := by
    dsimp only [R2]
    have hM0_sq : M0 = Real.sqrt (M0 ^ 2) := (Real.sqrt_sq (by dsimp only [M0]; positivity)).symm
    conv_lhs => rw [hM0_sq]
    rw [sqrt_sub_sqrt_eq_div
      (by linarith only [hAsBs_lo, sq_nonneg ((1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ))])
      (sq_nonneg M0) (by rw [← hM0_sq]; exact hden2_pos), ← hM0_sq]
  change |R2 - M0| ≤ _
  rw [hR2_diff, abs_div, abs_of_pos hden2_pos]
  have hnum_eq : ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - k_sc ^ 2) - M0 ^ 2 =
      evanRotRadius dir ^ 2 * δ_pq ^ 2 * (D : ℝ) ^ 2 +
      2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
        (N : ℝ) +
      2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) +
      ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) - k_sc ^ 2 := by
    rw [hAsBs_sq]; dsimp only [M0]; ring
  have hnum_b : |((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - k_sc ^ 2) - M0 ^ 2| ≤
      ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ) *
        (((m : ℝ) + 1) * (2 * (D : ℝ) ^ 2 / (N : ℝ) + k_sc ^ 2 / (N : ℝ) +
          4 * ((P : ℝ) + (Q : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ))) := by
    rw [hnum_eq]
    have t1 : |evanRotRadius dir ^ 2 * δ_pq ^ 2 * (D : ℝ) ^ 2| ≤ 5 * (D : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hδ2 : δ_pq ^ 2 ≤ 1 := by nlinarith only [hδ_nn, hδ_le1]
      have hrδ : evanRotRadius dir ^ 2 * δ_pq ^ 2 ≤ 5 := by
        nlinarith only [hr2_le5, hδ2, sq_nonneg (evanRotRadius dir), sq_nonneg δ_pq]
      nlinarith only [hrδ, sq_nonneg (D : ℝ)]
    have t2 : |2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) +
          (evanRotBeta dir : ℝ) * (Q : ℝ)) * (N : ℝ)| ≤
        4 * ((m : ℝ) + 1) * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : (evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ) ≤
          2 * ((P : ℝ) + (Q : ℝ)) := by nlinarith only [hαr_hi, hβr_hi, hP_nn, hQ_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ((m : ℝ) + 1) * (N : ℝ))
      linarith only [h2, show 2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) +
        (evanRotBeta dir : ℝ) * (Q : ℝ)) * (N : ℝ) =
        (2 * ((m : ℝ) + 1) * (N : ℝ)) * ((evanRotAlpha dir : ℝ) * (P : ℝ) +
          (evanRotBeta dir : ℝ) * (Q : ℝ)) by ring,
        show 4 * ((m : ℝ) + 1) * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) =
        (2 * ((m : ℝ) + 1) * (N : ℝ)) * (2 * ((P : ℝ) + (Q : ℝ))) by ring]
    have t3 : |2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) -
          (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ)| ≤
        4 * ((P : ℝ) + (Q : ℝ)) * (D : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * δ_pq), abs_of_nonneg hD_nn]
      have h1 : |(evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)| ≤
          2 * ((P : ℝ) + (Q : ℝ)) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        nlinarith only [hαr_hi, hβr_hi, hP_nn, hQ_nn]
      have h2 : 2 * δ_pq * |(evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)| ≤
          4 * ((P : ℝ) + (Q : ℝ)) := by
        nlinarith only [h1, hδ_nn, hδ_le1, hP_nn, hQ_nn]
      exact mul_le_mul_of_nonneg_right h2 hD_nn
    have t4 : |(P : ℝ) ^ 2 + (Q : ℝ) ^ 2| ≤ ((P : ℝ) + (Q : ℝ)) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith only [hP_nn, hQ_nn]
    have t5 : |k_sc ^ 2| = k_sc ^ 2 := abs_of_nonneg (sq_nonneg _)
    have htri : |evanRotRadius dir ^ 2 * δ_pq ^ 2 * (D : ℝ) ^ 2 +
        2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
          (N : ℝ) +
        2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) *
          (D : ℝ) +
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) - k_sc ^ 2| ≤
        5 * (D : ℝ) ^ 2 + 4 * ((m : ℝ) + 1) * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) +
        4 * ((P : ℝ) + (Q : ℝ)) * (D : ℝ) + ((P : ℝ) + (Q : ℝ)) ^ 2 + k_sc ^ 2 := by
      have s1 := abs_sub
        (evanRotRadius dir ^ 2 * δ_pq ^ 2 * (D : ℝ) ^ 2 +
          2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
            (N : ℝ) +
          2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) *
            (D : ℝ) +
          ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)) (k_sc ^ 2)
      have s2 := abs_add_le
        (evanRotRadius dir ^ 2 * δ_pq ^ 2 * (D : ℝ) ^ 2 +
          2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
            (N : ℝ) +
          2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) *
            (D : ℝ))
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)
      have s3 := abs_add_le
        (evanRotRadius dir ^ 2 * δ_pq ^ 2 * (D : ℝ) ^ 2 +
          2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
            (N : ℝ))
        (2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ))
      have s4 := abs_add_le
        (evanRotRadius dir ^ 2 * δ_pq ^ 2 * (D : ℝ) ^ 2)
        (2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
          (N : ℝ))
      linarith only [s1, s2, s3, s4, t1, t2, t3, t4, t5]
    refine htri.trans ?_
    have hm2_ge : (2 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ m + 1)
    have hm_sq4 : (4 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith only [hm2_ge]
    have hm_le_sq : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith only [hm1]
    have hcross_am : 4 * ((P : ℝ) + (Q : ℝ)) * (D : ℝ) ≤
        2 * (D : ℝ) ^ 2 + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2 := by
      have := sq_nonneg ((D : ℝ) - ((P : ℝ) + (Q : ℝ)))
      nlinarith only [this]
    have hrhs_eq : ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ) *
        (((m : ℝ) + 1) * (2 * (D : ℝ) ^ 2 / (N : ℝ) + k_sc ^ 2 / (N : ℝ) +
          4 * ((P : ℝ) + (Q : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ))) =
        evanRotRadius dir * (((m : ℝ) + 1) ^ 2 * (2 * (D : ℝ) ^ 2 + k_sc ^ 2 +
          4 * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2)) := by
      field_simp [hN_pos.ne']
    rw [hrhs_eq]
    have hstep_r : (1 : ℝ) * (((m : ℝ) + 1) ^ 2 * (2 * (D : ℝ) ^ 2 + k_sc ^ 2 +
        4 * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2)) ≤
        evanRotRadius dir * (((m : ℝ) + 1) ^ 2 * (2 * (D : ℝ) ^ 2 + k_sc ^ 2 +
          4 * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2)) :=
      mul_le_mul_of_nonneg_right hr_lo (by positivity)
    have hstep_m : 5 * (D : ℝ) ^ 2 + 4 * ((m : ℝ) + 1) * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) +
        4 * ((P : ℝ) + (Q : ℝ)) * (D : ℝ) + ((P : ℝ) + (Q : ℝ)) ^ 2 + k_sc ^ 2 ≤
        ((m : ℝ) + 1) ^ 2 * (2 * (D : ℝ) ^ 2 + k_sc ^ 2 +
          4 * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2) := by
      have hPQN_nn : 0 ≤ 4 * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) := by positivity
      have hA := mul_le_mul_of_nonneg_right hm_sq4 (by positivity : 0 ≤ 2 * (D : ℝ) ^ 2 + k_sc ^ 2 +
        2 * ((P : ℝ) + (Q : ℝ)) ^ 2)
      have hB := mul_le_mul_of_nonneg_right hm_le_sq hPQN_nn
      linarith only [hcross_am, hA, hB, sq_nonneg (D : ℝ), sq_nonneg k_sc,
        sq_nonneg ((P : ℝ) + (Q : ℝ)),
        show ((m : ℝ) + 1) ^ 2 * (2 * (D : ℝ) ^ 2 + k_sc ^ 2 +
            4 * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2) =
          ((m : ℝ) + 1) ^ 2 * (2 * (D : ℝ) ^ 2 + k_sc ^ 2 + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2) +
          ((m : ℝ) + 1) ^ 2 * (4 * ((P : ℝ) + (Q : ℝ)) * (N : ℝ)) by ring,
        show 4 * ((m : ℝ) + 1) * ((P : ℝ) + (Q : ℝ)) * (N : ℝ) =
          ((m : ℝ) + 1) * (4 * ((P : ℝ) + (Q : ℝ)) * (N : ℝ)) by ring]
    linarith only [hstep_r, hstep_m]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden2_lo).trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [hnum_b]))

private lemma evanRot_rate_num_bound (dir : Fin 3) {k_sc c_t U S_tgt D0 R1 R2 : ℝ}
    {m N D P Q : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ))
    (hksc_nn : 0 ≤ k_sc) (hU_ge1 : (1 : ℝ) ≤ U) (hStgt_nn : 0 ≤ S_tgt)
    (hD_le_sq : (D : ℝ) ≤ Real.sqrt (c_t * (N : ℝ)))
    (hsq_ct_le : Real.sqrt (c_t * (N : ℝ)) ≤ U * Real.sqrt (N : ℝ))
    (hD2_diff : |(D : ℝ) ^ 2 - c_t * (N : ℝ)| ≤ 2 * Real.sqrt (c_t * (N : ℝ)))
    (hk_le_U : k_sc ≤ U) (hPQ_le_U : (P : ℝ) + (Q : ℝ) ≤ U)
    (hStgt_le : S_tgt ≤ (3 / 2 : ℝ) * ((m : ℝ) + 1) * U)
    (hD0_diff : |D0 - (R1 + R2)| ≤ 13 * ((m : ℝ) + 1) * U)
    (hsqN1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ)) :
    let δ_pq : ℝ := (evanRotP m : ℝ) - (evanRotQ m : ℝ)
    |(evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
          ((D : ℝ) ^ 2 - c_t * (N : ℝ)) -
        (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
        2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) -
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)) +
        S_tgt * (D0 - (R1 + R2))| ≤
      40 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
  intro δ_pq
  have hαr_hi : (evanRotAlpha dir : ℝ) ≤ 2 := by fin_cases dir <;> unfold evanRotAlpha <;> norm_num
  have hβr_hi : (evanRotBeta dir : ℝ) ≤ 2 := by fin_cases dir <;> unfold evanRotBeta <;> norm_num
  have hr2_le5 : evanRotRadius dir ^ 2 ≤ 5 := by
    rw [evanRotRadius_sq]; fin_cases dir <;> unfold evanRotAlpha evanRotBeta <;> norm_num
  have hpq_sum : (evanRotP m : ℝ) + (evanRotQ m : ℝ) = (m : ℝ) + 1 := by
    exact_mod_cast (by unfold evanRotP evanRotQ; omega : evanRotP m + evanRotQ m = m + 1)
  have hq_le_p : evanRotQ m ≤ evanRotP m := by unfold evanRotP evanRotQ; omega
  have h4pq_le : 4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith only [hpq_sum, sq_nonneg ((evanRotP m : ℝ) - (evanRotQ m : ℝ))]
  have hδ_nn : 0 ≤ δ_pq := by
    dsimp only [δ_pq]; have : (evanRotQ m : ℝ) ≤ (evanRotP m : ℝ) := by exact_mod_cast hq_le_p
    linarith only [this]
  have hδ_le1 : δ_pq ≤ 1 := by
    dsimp only [δ_pq]
    have h1 : (evanRotP m : ℝ) ≤ (evanRotQ m : ℝ) + 1 := by
      exact_mod_cast (by unfold evanRotP evanRotQ; omega : evanRotP m ≤ evanRotQ m + 1)
    linarith only [h1]
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have b1 : |evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
        ((D : ℝ) ^ 2 - c_t * (N : ℝ))| ≤
      10 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    have h1 : evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) ≤
        5 * ((m : ℝ) + 1) ^ 2 := mul_le_mul hr2_le5 h4pq_le (by positivity) (by norm_num)
    have h2 : |(D : ℝ) ^ 2 - c_t * (N : ℝ)| ≤ 2 * U * Real.sqrt (N : ℝ) :=
      hD2_diff.trans (by linarith only [hsq_ct_le])
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hU2 : U ≤ U ^ 2 := by nlinarith only [hU_ge1]
    have h4 : (5 * ((m : ℝ) + 1) ^ 2) * (2 * U * Real.sqrt (N : ℝ)) ≤
        10 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
      have : (5 * ((m : ℝ) + 1) ^ 2) * (2 * U * Real.sqrt (N : ℝ)) =
          10 * ((m : ℝ) + 1) ^ 2 * Real.sqrt (N : ℝ) * U := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left hU2 (by positivity)).trans_eq (by ring)
    exact h3.trans h4
  have b2 : |(((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2| ≤
      ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
    have hnn : 0 ≤ ((m : ℝ) + 1) ^ 2 - 1 := by nlinarith only [Nat.cast_nonneg (α := ℝ) m]
    rw [abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
    have hk2 : k_sc ^ 2 ≤ U ^ 2 := by nlinarith only [hk_le_U, hksc_nn, hU_ge1]
    have h1 : (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * U ^ 2 :=
      mul_le_mul (sub_le_self _ zero_le_one) hk2 (sq_nonneg _) (sq_nonneg _)
    exact h1.trans (le_mul_of_one_le_right (by positivity) hsqN1)
  have b3 : |2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) *
        (D : ℝ)| ≤ 4 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * δ_pq), abs_of_nonneg hD_nn]
    have h1 : |(evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)| ≤ 2 * U := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith only [hαr_hi, hβr_hi, hP_nn, hQ_nn, hPQ_le_U]
    have h2 : 2 * δ_pq * |(evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)| ≤
        4 * U := by nlinarith only [h1, hδ_nn, hδ_le1, hU_ge1]
    have hD_le_U : (D : ℝ) ≤ U * Real.sqrt (N : ℝ) := hD_le_sq.trans hsq_ct_le
    have h3 : 2 * δ_pq * |(evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)| *
        (D : ℝ) ≤ 4 * U ^ 2 * Real.sqrt (N : ℝ) :=
      (mul_le_mul h2 hD_le_U hD_nn (by positivity)).trans_eq (by ring)
    have hm2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) m]
    exact h3.trans ((le_mul_of_one_le_left (by positivity) hm2).trans_eq (by ring))
  have b4 : |(P : ℝ) ^ 2 + (Q : ℝ) ^ 2| ≤ ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : (P : ℝ) ^ 2 + (Q : ℝ) ^ 2 ≤ U ^ 2 := by nlinarith only [hPQ_le_U, hP_nn, hQ_nn,
                                                        hU_ge1]
    have hm2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) m]
    have h2 : U ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * U ^ 2 := le_mul_of_one_le_left (sq_nonneg U) hm2
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) hsqN1)
  have b5 : |S_tgt * (D0 - (R1 + R2))| ≤ 20 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hStgt_nn]
    have h1 : S_tgt * |D0 - (R1 + R2)| ≤ (39 / 2 : ℝ) * ((m : ℝ) + 1) ^ 2 * U ^ 2 :=
      (mul_le_mul hStgt_le hD0_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : (39 / 2 : ℝ) * ((m : ℝ) + 1) ^ 2 * U ^ 2 ≤ 20 * ((m : ℝ) + 1) ^ 2 * U ^ 2 := by
      have hnn : 0 ≤ ((m : ℝ) + 1) ^ 2 * U ^ 2 := by positivity
      linarith only [hnn]
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) hsqN1)
  have s0 := abs_add_le
    (evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
        ((D : ℝ) ^ 2 - c_t * (N : ℝ)) -
      (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
      2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) -
      ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2))
    (S_tgt * (D0 - (R1 + R2)))
  have s1 := abs_sub
    (evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
        ((D : ℝ) ^ 2 - c_t * (N : ℝ)) -
      (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
      2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ))
    ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)
  have s2 := abs_sub
    (evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
        ((D : ℝ) ^ 2 - c_t * (N : ℝ)) -
      (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2)
    (2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ))
  have s3 := abs_sub
    (evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
        ((D : ℝ) ^ 2 - c_t * (N : ℝ)))
    ((((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2)
  have hnn_rhs : 0 ≤ ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by positivity
  linarith only [s0, s1, s2, s3, b1, b2, b3, b4, b5, hnn_rhs]

private lemma evanRot_rate_only (dir : Fin 3) {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k)
    {m N P Q n_lap : ℕ} (hm : 1 ≤ m)
    (_hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ))
    (hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ))
    (hD_le_sq : (Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ))) : ℝ) ≤
      Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
    (hD_gt_sq : Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)) - 1 <
      (Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ))) : ℝ))
    (hAsBs_sq :
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      let As := evanRotAs dir m N D P
      let Bs := evanRotBs dir m N D Q
      let δ_pq : ℝ := (evanRotP m : ℝ) - (evanRotQ m : ℝ)
      (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 =
        evanRotRadius dir ^ 2 * ((((m : ℝ) + 1) * (N : ℝ)) ^ 2 + (δ_pq * (D : ℝ)) ^ 2) +
        2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
          (N : ℝ) +
        2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) +
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2))
    (hAsBs_lo :
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      ((1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) ^ 2 ≤
        (evanRotAs dir m N D P : ℝ) ^ 2 + (evanRotBs dir m N D Q : ℝ) ^ 2 -
          (k * L / Real.pi) ^ 2)
    (hrad1_pos :
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      ((1 / 2 : ℝ) * (N : ℝ)) ^ 2 ≤
        evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - (k * L / Real.pi) ^ 2)
    (hγ1_scaled :
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      wgEvanFreq L k (evanRotA dir m N D ⟨0, Nat.succ_pos m⟩ - 1)
        (evanRotB dir m N D ⟨0, Nat.succ_pos m⟩ - 1) =
        (Real.pi / L) * Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) -
          (k * L / Real.pi) ^ 2))
    (hγs_scaled :
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      wgEvanFreq L k (evanRotAs dir m N D P - 1) (evanRotBs dir m N D Q - 1) =
        (Real.pi / L) * Real.sqrt ((evanRotAs dir m N D P : ℝ) ^ 2 +
          (evanRotBs dir m N D Q : ℝ) ^ 2 - (k * L / Real.pi) ^ 2))
    (hdir0 :
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      |wgEvanFreq L k (evanRotA dir m N D ⟨0, Nat.succ_pos m⟩ - 1)
          (evanRotB dir m N D ⟨0, Nat.succ_pos m⟩ - 1) / ((Real.pi / L) * (N : ℝ)) -
        evanRotRadius dir| ≤
        2 * ((D : ℝ) ^ 2 + (k * L / Real.pi) ^ 2) / (N : ℝ) ^ 2) :
    let c_t := evanRotTargetC dir m L P Q n_lap
    let D := Nat.floor (Real.sqrt (c_t * (N : ℝ)))
    let γ₁ := wgEvanFreq L k (evanRotA dir m N D ⟨0, Nat.succ_pos m⟩ - 1)
      (evanRotB dir m N D ⟨0, Nat.succ_pos m⟩ - 1)
    let γs := wgEvanFreq L k (evanRotAs dir m N D P - 1) (evanRotBs dir m N D Q - 1)
    |((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      (40 * Real.pi / L) * ((m : ℝ) + 1) *
        (c_t + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 / Real.sqrt (N : ℝ) := by
  intro c_t D γ₁ γs
  change (D : ℝ) ≤ Real.sqrt (c_t * (N : ℝ)) at hD_le_sq
  change Real.sqrt (c_t * (N : ℝ)) - 1 < (D : ℝ) at hD_gt_sq
  change ((1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) ^ 2 ≤
    (evanRotAs dir m N D P : ℝ) ^ 2 +
      (evanRotBs dir m N D Q : ℝ) ^ 2 - (k * L / Real.pi) ^ 2 at hAsBs_lo
  change ((1 / 2 : ℝ) * (N : ℝ)) ^ 2 ≤
    evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - (k * L / Real.pi) ^ 2 at hrad1_pos
  change γ₁ = (Real.pi / L) *
    Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 +
      (D : ℝ) ^ 2) - (k * L / Real.pi) ^ 2) at hγ1_scaled
  change γs = (Real.pi / L) *
    Real.sqrt ((evanRotAs dir m N D P : ℝ) ^ 2 + (evanRotBs dir m N D Q : ℝ) ^ 2 -
      (k * L / Real.pi) ^ 2) at hγs_scaled
  change |γ₁ / ((Real.pi / L) * (N : ℝ)) - evanRotRadius dir| ≤
    2 * ((D : ℝ) ^ 2 + (k * L / Real.pi) ^ 2) / (N : ℝ) ^ 2 at hdir0
  set As : ℕ := evanRotAs dir m N D P
  set Bs : ℕ := evanRotBs dir m N D Q
  set k_sc : ℝ := k * L / Real.pi
  set δ_pq : ℝ := (evanRotP m : ℝ) - (evanRotQ m : ℝ)
  have ⟨hp, hq, hpq_sum, hq_le_p, hpq_diff, _⟩ := evanRotPQ_props hm
  have ⟨hα_lo, hα_hi, hβ_lo, hβ_hi⟩ := evanRot_ab_bounds dir
  have ⟨hr_lo, hr_hi⟩ := evanRotRadius_bounds dir
  have hr_sq := evanRotRadius_sq dir
  have hct_pos : 0 < c_t := evanRotTargetC_pos dir hm hL P Q n_lap
  have hksc_nn : 0 ≤ k_sc := by dsimp only [k_sc]; positivity
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN_k, hksc_nn, hP_nn, hQ_nn]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge4]
  have hαr_hi : (evanRotAlpha dir : ℝ) ≤ 2 := by exact_mod_cast hα_hi
  have hβr_hi : (evanRotBeta dir : ℝ) ≤ 2 := by exact_mod_cast hβ_hi
  have hδ_nn : 0 ≤ δ_pq := by
    have : (evanRotQ m : ℝ) ≤ (evanRotP m : ℝ) := by exact_mod_cast hq_le_p
    dsimp only [δ_pq]; linarith only [this]
  have hδ_le1 : δ_pq ≤ 1 := by
    have : (evanRotP m : ℝ) ≤ (evanRotQ m : ℝ) + 1 := by
      exact_mod_cast (by omega : evanRotP m ≤ evanRotQ m + 1)
    dsimp only [δ_pq]; linarith only [this]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hr2_le5 : evanRotRadius dir ^ 2 ≤ 5 := by
    rw [hr_sq]; fin_cases dir <;> (unfold evanRotAlpha evanRotBeta; norm_num)
  set U : ℝ := c_t + k_sc + (P : ℝ) + (Q : ℝ) + 1
  set R1 : ℝ :=
    ((m : ℝ) + 1) * Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2)
  set R2 : ℝ := Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - k_sc ^ 2)
  set S_tgt : ℝ := (L / Real.pi) * (1 + (n_lap : ℝ))
  have hR1_lo : (1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ) ≤ R1 := by
    have h1 : (1 / 2 : ℝ) * (N : ℝ) ≤
        Real.sqrt (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ))]
      exact Real.sqrt_le_sqrt hrad1_pos
    dsimp only [R1]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) m]
  have hR2_lo : (1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ) ≤ R2 := by
    dsimp only [R2]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1) * (N : ℝ))]
    exact Real.sqrt_le_sqrt hAsBs_lo
  have hden_pos : 0 < R1 + R2 := by nlinarith only [hR1_lo, hR2_lo, hN_pos]
  have hR_sub : R1 - R2 = (R1 ^ 2 - R2 ^ 2) / (R1 + R2) := by
    field_simp [hden_pos.ne']; ring
  have hR1_sq : R1 ^ 2 = ((m : ℝ) + 1) ^ 2 *
      (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2) := by
    dsimp only [R1]
    rw [mul_pow, Real.sq_sqrt (by linarith only [hrad1_pos, sq_nonneg ((1 / 2 : ℝ) * (N : ℝ))])]
  have hR2_sq : R2 ^ 2 = (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - k_sc ^ 2 := by
    dsimp only [R2]
    exact Real.sq_sqrt (by linarith only [hAsBs_lo, sq_nonneg ((1 / 2 : ℝ) * ((m : ℝ) +
                             1) * (N : ℝ))])
  have h4pq : ((m : ℝ) + 1) ^ 2 - δ_pq ^ 2 = 4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) := by
    have hpqr : (evanRotP m : ℝ) + (evanRotQ m : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hpq_sum
    dsimp only [δ_pq]; rw [← hpqr]; ring
  have hStgt_eq : 4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) * evanRotRadius dir ^ 2 * (c_t *
    (N : ℝ)) -
        2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
          (N : ℝ) =
      2 * ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ) * S_tgt := by
    dsimp only [c_t, evanRotTargetC, S_tgt]
    have hp_ne : (evanRotP m : ℝ) ≠ 0 := by exact_mod_cast (by omega : evanRotP m ≠ 0)
    have hq_ne : (evanRotQ m : ℝ) ≠ 0 := by exact_mod_cast (by omega : evanRotQ m ≠ 0)
    have hr_ne : evanRotRadius dir ≠ 0 := by linarith only [hr_lo]
    field_simp [hp_ne, hq_ne, hr_ne]; ring
  have hLHS_eq : ((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ)) =
      (Real.pi / L) * ((R1 - R2) - S_tgt) := by
    rw [hγ1_scaled, hγs_scaled]; dsimp only [R1, R2, S_tgt, k_sc, As, Bs]
    field_simp [hL.ne', Real.pi_ne_zero]
  rw [hLHS_eq, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
  have hgoal_eq : (40 * Real.pi / L) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ) =
      (Real.pi / L) * (40 * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)) := by ring
  rw [hgoal_eq]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos Real.pi_pos hL).le
  set D0 : ℝ := 2 * ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)
  have hden_ge : ((m : ℝ) + 1) * (N : ℝ) ≤ R1 + R2 := by linarith only [hR1_lo, hR2_lo]
  have hR1_err : |R1 - ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)| ≤
      ((m : ℝ) + 1) * (2 * ((D : ℝ) ^ 2 + k_sc ^ 2) / (N : ℝ)) := by
    have h1 : R1 - ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ) =
        (((m : ℝ) + 1) * (N : ℝ)) * ((γ₁ / ((Real.pi / L) * (N : ℝ))) - evanRotRadius dir) := by
      rw [hγ1_scaled]; dsimp only [R1, k_sc]
      field_simp [hL.ne', Real.pi_ne_zero, hN_pos.ne']
    rw [h1, abs_mul, abs_of_pos (by positivity : 0 < ((m : ℝ) + 1) * (N : ℝ))]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left hdir0 (by positivity)).trans_eq
      (by dsimp only [k_sc]; field_simp [hN_pos.ne', hm1_ne])
  have hR2_err : |R2 - ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)| ≤
      ((m : ℝ) + 1) * (2 * (D : ℝ) ^ 2 / (N : ℝ) + k_sc ^ 2 / (N : ℝ) +
        4 * ((P : ℝ) + (Q : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ)) :=
    evanRot_R2_err dir hm hN_pos hAsBs_sq hAsBs_lo
  have hAsBs_sq' : (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 =
      evanRotRadius dir ^ 2 * ((((m : ℝ) + 1) * (N : ℝ)) ^ 2 + (δ_pq * (D : ℝ)) ^ 2) +
      2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
        (N : ℝ) +
      2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) +
      ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) := hAsBs_sq
  have hsplit_rate : (R1 - R2) - S_tgt =
      ((evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
          ((D : ℝ) ^ 2 - c_t * (N : ℝ)) -
        (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
        2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) -
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)) +
        S_tgt * (D0 - (R1 + R2))) / (R1 + R2) := by
    rw [hR_sub, hR1_sq, hR2_sq, hAsBs_sq']
    field_simp [hden_pos.ne']
    dsimp only [D0]
    have h4 : evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) * (D : ℝ) ^ 2 =
        evanRotRadius dir ^ 2 * (((m : ℝ) + 1) ^ 2 - δ_pq ^ 2) * (D : ℝ) ^ 2 := by rw [← h4pq]
    linarith only [hStgt_eq, h4,
      show (((m : ℝ) + 1) ^ 2 * (evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) - k_sc ^ 2) -
          (evanRotRadius dir ^ 2 * ((((m : ℝ) + 1) * (N : ℝ)) ^ 2 + (δ_pq * (D : ℝ)) ^ 2) +
            2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) +
              (evanRotBeta dir : ℝ) * (Q : ℝ)) *
              (N : ℝ) +
            2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) -
              (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) +
            ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) - k_sc ^ 2)) - S_tgt * (R1 + R2) =
        evanRotRadius dir ^ 2 * (((m : ℝ) + 1) ^ 2 - δ_pq ^ 2) * (D : ℝ) ^ 2 -
          2 * ((m : ℝ) + 1) * ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) *
            (N : ℝ) -
          (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
          2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) -
            (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) -
          ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) - S_tgt * (R1 + R2) by ring,
      show (evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
          ((D : ℝ) ^ 2 - c_t * (N : ℝ)) -
          (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
          2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) -
            (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) -
          ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)) +
          S_tgt * (2 * ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ) - (R1 + R2)) =
        evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) * (D : ℝ) ^ 2 -
          4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) * evanRotRadius dir ^ 2 * (c_t * (N : ℝ)) +
          2 * ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ) * S_tgt -
          (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
          2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) -
            (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) -
          ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) - S_tgt * (R1 + R2) by ring]
  rw [hsplit_rate, abs_div, abs_of_pos hden_pos]
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hN_ge4])
  have hsqN2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hD2_le : (D : ℝ) ^ 2 ≤ c_t * (N : ℝ) := by
    have hsq_sq : Real.sqrt (c_t * (N : ℝ)) ^ 2 = c_t * (N : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith only [hD_le_sq, hD_nn, hsq_sq]
  have hD2_diff : |(D : ℝ) ^ 2 - c_t * (N : ℝ)| ≤ 2 * Real.sqrt (c_t * (N : ℝ)) := by
    have hsq_sq : Real.sqrt (c_t * (N : ℝ)) ^ 2 = c_t * (N : ℝ) := Real.sq_sqrt (by positivity)
    rw [abs_of_nonpos (by linarith only [hD2_le])]
    have h1 : Real.sqrt (c_t * (N : ℝ)) - (D : ℝ) ≤ 1 := by linarith only [hD_gt_sq]
    have h2 : Real.sqrt (c_t * (N : ℝ)) + (D : ℝ) ≤ 2 * Real.sqrt (c_t * (N : ℝ)) := by
      linarith only [hD_le_sq]
    nlinarith only [h1, h2, hsq_sq, Real.sqrt_nonneg (c_t * (N : ℝ)), hD_nn]
  have h4pq_le : 4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    rw [← h4pq]; linarith only [sq_nonneg δ_pq]
  have hU_ge1 : (1 : ℝ) ≤ U := by dsimp only [U]; linarith only [hct_pos, hksc_nn, hP_nn, hQ_nn]
  have hct_le_U : c_t ≤ U := by dsimp only [U]; linarith only [hksc_nn, hP_nn, hQ_nn]
  have hk_le_U : k_sc ≤ U := by dsimp only [U]; linarith only [hct_pos, hP_nn, hQ_nn]
  have hPQ_le_U : (P : ℝ) + (Q : ℝ) ≤ U := by dsimp only [U]; linarith only [hct_pos, hksc_nn]
  have hsq_ct_le : Real.sqrt (c_t * (N : ℝ)) ≤ U * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul hct_pos.le]
    have hsqc : Real.sqrt c_t ≤ U := by
      have h1 : c_t ≤ U ^ 2 := by nlinarith only [hct_le_U, hU_ge1]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith only [hU_ge1]))
    exact mul_le_mul_of_nonneg_right hsqc hsqN_pos.le
  have hStgt_le : S_tgt ≤ (3 / 2 : ℝ) * ((m : ℝ) + 1) * U := by
    have h1 : 2 * ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ) * S_tgt ≤
        4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) * evanRotRadius dir ^ 2 * (c_t * (N : ℝ)) := by
      linarith only [hStgt_eq, show (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) *
        ((evanRotAlpha dir : ℝ) * (P : ℝ) + (evanRotBeta dir : ℝ) * (Q : ℝ)) * (N : ℝ) by
        positivity]
    have h2 : 4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) * evanRotRadius dir ^ 2 * (c_t * (N : ℝ)) ≤
        ((m : ℝ) + 1) ^ 2 * (3 * evanRotRadius dir) * (U * (N : ℝ)) := by
      have hr_le3r : evanRotRadius dir ^ 2 ≤ 3 * evanRotRadius dir := by
        nlinarith only [hr_lo, hr_hi]
      have h4r : 4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ) * evanRotRadius dir ^ 2 ≤
          ((m : ℝ) + 1) ^ 2 * (3 * evanRotRadius dir) :=
        mul_le_mul h4pq_le hr_le3r (sq_nonneg _) (sq_nonneg _)
      exact mul_le_mul h4r (mul_le_mul_of_nonneg_right hct_le_U hN_pos.le)
        (by positivity) (by positivity)
    have h3 : (2 * ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)) * S_tgt ≤
        (2 * ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)) *
          ((3 / 2 : ℝ) * ((m : ℝ) + 1) * U) := by
      linarith only [h1, h2, show ((m : ℝ) + 1) ^ 2 * (3 * evanRotRadius dir) * (U * (N : ℝ)) =
        (2 * ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)) *
          ((3 / 2 : ℝ) * ((m : ℝ) + 1) * U) by ring]
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hD0_diff : |D0 - (R1 + R2)| ≤ 13 * ((m : ℝ) + 1) * U := by
    have hrew : D0 - (R1 + R2) =
        -(R1 - ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)) -
        (R2 - ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ)) := by dsimp only [D0]; ring
    rw [hrew]
    have hR1_neg : |-(R1 - ((m : ℝ) + 1) * evanRotRadius dir * (N : ℝ))| ≤
        ((m : ℝ) + 1) * (2 * ((D : ℝ) ^ 2 + k_sc ^ 2) / (N : ℝ)) := by
      rw [abs_neg]; exact hR1_err
    have htri := (abs_sub _ _).trans (add_le_add hR1_neg hR2_err)
    have hDN : (D : ℝ) ^ 2 / (N : ℝ) ≤ U := by
      rw [div_le_iff₀ hN_pos]; nlinarith only [hD2_le, hct_le_U, hN_pos]
    have hkN : k_sc ^ 2 / (N : ℝ) ≤ U := by
      have hk_N : k_sc ≤ (N : ℝ) / 4 := by linarith only [hN_k, hP_nn, hQ_nn]
      rw [div_le_iff₀ hN_pos]; nlinarith only [hk_N, hk_le_U, hksc_nn, hN_pos]
    have hPQN : ((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ) ≤ U := by
      have hPQ_N : (P : ℝ) + (Q : ℝ) ≤ (N : ℝ) / 4 := by linarith only [hN_k, hksc_nn]
      rw [div_le_iff₀ hN_pos]; nlinarith only [hPQ_N, hPQ_le_U, hP_nn, hQ_nn, hN_pos]
    have h1 : 2 * ((D : ℝ) ^ 2 + k_sc ^ 2) / (N : ℝ) ≤ 4 * U := by
      rw [show 2 * ((D : ℝ) ^ 2 + k_sc ^ 2) / (N : ℝ) =
        2 * ((D : ℝ) ^ 2 / (N : ℝ)) + 2 * (k_sc ^ 2 / (N : ℝ)) by ring]
      linarith only [hDN, hkN]
    have h2 : 2 * (D : ℝ) ^ 2 / (N : ℝ) + k_sc ^ 2 / (N : ℝ) + 4 * ((P : ℝ) + (Q : ℝ)) +
        2 * ((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ) ≤ 9 * U := by
      rw [show 2 * (D : ℝ) ^ 2 / (N : ℝ) + k_sc ^ 2 / (N : ℝ) + 4 * ((P : ℝ) + (Q : ℝ)) +
          2 * ((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ) =
        2 * ((D : ℝ) ^ 2 / (N : ℝ)) + (k_sc ^ 2 / (N : ℝ)) + 4 * ((P : ℝ) + (Q : ℝ)) +
          2 * (((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ)) by ring]
      linarith only [hDN, hkN, hPQ_le_U, hPQN]
    have hsum : ((m : ℝ) + 1) * (2 * ((D : ℝ) ^ 2 + k_sc ^ 2) / (N : ℝ)) +
        ((m : ℝ) + 1) * (2 * (D : ℝ) ^ 2 / (N : ℝ) + k_sc ^ 2 / (N : ℝ) +
          4 * ((P : ℝ) + (Q : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) ^ 2 / (N : ℝ)) ≤
        13 * ((m : ℝ) + 1) * U := by
      nlinarith only [h1, h2, hm1]
    linarith only [htri, hsum]
  have hnum_tot : |(evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
          ((D : ℝ) ^ 2 - c_t * (N : ℝ)) -
        (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
        2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) -
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)) +
        S_tgt * (D0 - (R1 + R2))| ≤
      40 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) :=
    evanRot_rate_num_bound dir hN_pos hksc_nn hU_ge1 (by dsimp only [S_tgt]; positivity)
      hD_le_sq hsq_ct_le hD2_diff hk_le_U hPQ_le_U hStgt_le hD0_diff hsqN1
  have hdiv1 : |((evanRotRadius dir ^ 2 * (4 * (evanRotP m : ℝ) * (evanRotQ m : ℝ)) *
          ((D : ℝ) ^ 2 - c_t * (N : ℝ)) -
        (((m : ℝ) + 1) ^ 2 - 1) * k_sc ^ 2 -
        2 * δ_pq * ((evanRotBeta dir : ℝ) * (P : ℝ) - (evanRotAlpha dir : ℝ) * (Q : ℝ)) * (D : ℝ) -
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)) +
        S_tgt * (D0 - (R1 + R2)))| / (R1 + R2) ≤
      (40 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ)) / (((m : ℝ) + 1) * (N : ℝ)) :=
    div_le_div₀ (by positivity) hnum_tot (by positivity) hden_ge
  refine hdiv1.trans_eq ?_
  rw [div_eq_div_iff (by positivity) hsqN_pos.ne']
  calc 40 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)
      = 40 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * (Real.sqrt (N : ℝ) ^ 2) := by ring
    _ = 40 * ((m : ℝ) + 1) ^ 2 * U ^ 2 * (N : ℝ) := by rw [hsqN2]
    _ = 40 * ((m : ℝ) + 1) * U ^ 2 * (((m : ℝ) + 1) * (N : ℝ)) := by ring

lemma evanRot_rate_and_mode_bounds (dir : Fin 3) {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k)
    {m N P Q n_lap : ℕ} (hm : 1 ≤ m)
    (hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ))
    (hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ)) :
    let c_t := evanRotTargetC dir m L P Q n_lap
    let D := Nat.floor (Real.sqrt (c_t * (N : ℝ)))
    let A := evanRotA dir m N D
    let B := evanRotB dir m N D
    let As := evanRotAs dir m N D P
    let Bs := evanRotBs dir m N D Q
    let γ₁ := wgEvanFreq L k (A ⟨0, Nat.succ_pos m⟩ - 1) (B ⟨0, Nat.succ_pos m⟩ - 1)
    let γs := wgEvanFreq L k (As - 1) (Bs - 1)
    (D : ℝ) ≤ (N : ℝ) / 3 ∧
    (∀ i : Fin (m + 1), 1 ≤ A i ∧ 1 ≤ B i ∧
      (A i : ℝ) ^ 2 + (B i : ℝ) ^ 2 = evanRotRadius dir ^ 2 * ((N : ℝ) ^ 2 + (D : ℝ) ^ 2) ∧
      k ^ 2 ≤ wgTransFreq L (A i - 1) (B i - 1) ^ 2 ∧
      wgTransFreq L (A i - 1) (B i - 1) ≤ 4 * (N : ℝ) * (Real.pi / L) ∧
      wgEvanFreq L k (A i - 1) (B i - 1) = γ₁) ∧
    1 ≤ As ∧ 1 ≤ Bs ∧
    k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 ∧
    wgTransFreq L (As - 1) (Bs - 1) ≤ 4 * ((m : ℝ) + 1) * (N : ℝ) * (Real.pi / L) ∧
    γ₁ ≤ 4 * (N : ℝ) * (Real.pi / L) ∧
    (Real.pi / (2 * L)) * (N : ℝ) ≤ γ₁ ∧
    (Real.pi / (2 * L)) * ((m : ℝ) + 1) * (N : ℝ) ≤ γs ∧
    |((∑ i : Fin (m + 1), (A i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))) - (evanRotAlpha dir : ℝ)| ≤
      2 * (D : ℝ) / (N : ℝ) ∧
    |((∑ i : Fin (m + 1), (B i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))) - (evanRotBeta dir : ℝ)| ≤
      2 * (D : ℝ) / (N : ℝ) ∧
    |(γ₁ / ((Real.pi / L) * (N : ℝ))) - evanRotRadius dir| ≤
      2 * ((D : ℝ) ^ 2 + (k * L / Real.pi) ^ 2) / (N : ℝ) ^ 2 ∧
    |((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      (40 * Real.pi / L) * ((m : ℝ) + 1) *
        (c_t + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 / Real.sqrt (N : ℝ) := by
  intro c_t D A B As Bs γ₁ γs
  obtain ⟨hD_le_N3, hI, hAs_ge1, hBs_ge1, hμs_ge_k, hμs_hi, hγ1_hi, hγ1_lo, hγs_lo,
    hdirA, hdirB, hdir0, hAsBs_sq, hAsBs_lo, hrad1_pos, hγ1_scaled, hγs_scaled⟩ :=
    evanRot_mode_bounds_part1 dir hL hk hm hN_lo hN_k
  have ⟨hp, hq, hpq_sum, hq_le_p, hpq_diff, hfac⟩ := evanRotPQ_props hm
  have ⟨hα_lo, hα_hi, hβ_lo, hβ_hi⟩ := evanRot_ab_bounds dir
  have ⟨hr_lo, hr_hi⟩ := evanRotRadius_bounds dir
  have hr_sq := evanRotRadius_sq dir
  have hct_pos : 0 < c_t := evanRotTargetC_pos dir hm hL P Q n_lap
  have hct_le := evanRotTargetC_le dir hm hL P Q n_lap
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    linarith only [hN_k, show (0 : ℝ) ≤ k * L / Real.pi by positivity,
      Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  have hD_le_sq : (D : ℝ) ≤ Real.sqrt (c_t * (N : ℝ)) := Nat.floor_le (by positivity)
  have hD_gt_sq : Real.sqrt (c_t * (N : ℝ)) - 1 < (D : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt (c_t * (N : ℝ))); linarith only [this]
  have hαr_lo : (1 : ℝ) ≤ (evanRotAlpha dir : ℝ) := by exact_mod_cast hα_lo
  have hαr_hi : (evanRotAlpha dir : ℝ) ≤ 2 := by exact_mod_cast hα_hi
  have hβr_lo : (1 : ℝ) ≤ (evanRotBeta dir : ℝ) := by exact_mod_cast hβ_lo
  have hβr_hi : (evanRotBeta dir : ℝ) ≤ 2 := by exact_mod_cast hβ_hi
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  set k_sc : ℝ := k * L / Real.pi
  have hksc_nn : 0 ≤ k_sc := by dsimp only [k_sc]; positivity
  set δ_pq : ℝ := (evanRotP m : ℝ) - (evanRotQ m : ℝ)
  have hδ_nn : 0 ≤ δ_pq := by
    dsimp only [δ_pq]; have : (evanRotQ m : ℝ) ≤ (evanRotP m : ℝ) := by exact_mod_cast hq_le_p
    linarith only [this]
  have hδ_le1 : δ_pq ≤ 1 := by
    dsimp only [δ_pq]
    have h1 : (evanRotP m : ℝ) ≤ (evanRotQ m : ℝ) + 1 := by exact_mod_cast (by omega : evanRotP m
                                                              ≤ evanRotQ m + 1)
    linarith only [h1]
  -- Exact Laplace rate convergence `|(m+1) γ₁ - γ_s - (1 + n_lap)| ≤ (40 π/L)(m+1) U² / √N`
  exact ⟨hD_le_N3, hI, hAs_ge1, hBs_ge1, hμs_ge_k, hμs_hi, hγ1_hi, hγ1_lo, hγs_lo,
    hdirA, hdirB, hdir0,
    evanRot_rate_only dir hL hk hm hN_lo hN_k hD_le_sq hD_gt_sq hAsBs_sq
      (by dsimp only [k_sc] at hAsBs_lo; linarith only [hAsBs_lo])
      (by dsimp only [k_sc] at hrad1_pos; linarith only [hrad1_pos,
        show ((1 / 2 : ℝ) * (N : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2 * (N : ℝ) ^ 2 by ring])
      hγ1_scaled hγs_scaled hdir0⟩

/-- Universal transverse spurious frequency gap `≥ (1/2) N` for ALL non-resonant sign vectors
`ε : Fin (m + 1) →
  Bool` (`∃ i, ε i = εs`) in BOTH `x₁` and `x₂`, for ALL `m ≥ 1` and `dir : Fin 3`. -/
lemma evanRot_transverse_sign_gap (dir : Fin 3) {m N D P Q : ℕ}
    (hD : (D : ℝ) ≤ (N : ℝ) / 3) (ε : Fin (m + 1) → Bool) (εs : Bool)
    (hnonres : ∃ i : Fin (m + 1), ε i = εs) :
    (1 / 2 : ℝ) * (N : ℝ) ≤
      |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * (evanRotA dir m N D i : ℝ) +
        (if εs then (1 : ℝ) else -1) * (evanRotAs dir m N D P : ℝ)| ∧
    (1 / 2 : ℝ) * (N : ℝ) ≤
      |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * (evanRotB dir m N D i : ℝ) +
        (if εs then (1 : ℝ) else -1) * (evanRotBs dir m N D Q : ℝ)| := by
  have ⟨hα_lo, hα_hi, hβ_lo, hβ_hi⟩ := evanRot_ab_bounds dir
  have hαr_lo : (1 : ℝ) ≤ (evanRotAlpha dir : ℝ) := by exact_mod_cast hα_lo
  have hαr_hi : (evanRotAlpha dir : ℝ) ≤ 2 := by exact_mod_cast hα_hi
  have hβr_lo : (1 : ℝ) ≤ (evanRotBeta dir : ℝ) := by exact_mod_cast hβ_lo
  have hβr_hi : (evanRotBeta dir : ℝ) ≤ 2 := by exact_mod_cast hβ_hi
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have haux : ∀ (f : Fin (m + 1) → ℕ) (R : ℕ),
      (∀ i, (1 / 4 : ℝ) * (N : ℝ) ≤ (f i : ℝ)) →
      (1 / 2 : ℝ) * (N : ℝ) ≤
        |∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * (f i : ℝ) +
          (if εs then (1 : ℝ) else -1) * (((∑ i : Fin (m + 1), f i) + R : ℕ) : ℝ)| := by
    intro f R hf_lo
    obtain ⟨i₀, hi₀⟩ := hnonres
    set s : ℝ := if εs then 1 else -1
    have hs_abs : |s| = 1 := by dsimp only [s]; cases εs <;> norm_num
    have hfactor : ∑ i : Fin (m + 1), (if ε i then (1 : ℝ) else -1) * (f i : ℝ) +
        s * (((∑ i : Fin (m + 1), f i) + R : ℕ) : ℝ) =
        s * ((∑ i : Fin (m + 1), (if ε i = εs then (2 : ℝ) else 0) * (f i : ℝ)) + (R : ℝ)) := by
      push_cast; rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, ← add_assoc,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [s]; cases ε i <;> cases εs <;> simp <;> ring
    rw [hfactor, abs_mul, hs_abs, one_mul]
    have hsum_nn : 0 ≤ (∑ i : Fin (m + 1), (if ε i = εs then (2 : ℝ) else 0) * (f i : ℝ)) +
        (R : ℝ) := add_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
      (Nat.cast_nonneg _)
    rw [abs_of_nonneg hsum_nn]
    have hsingle : (if ε i₀ = εs then (2 : ℝ) else 0) * (f i₀ : ℝ) ≤
        ∑ i : Fin (m + 1), (if ε i = εs then (2 : ℝ) else 0) * (f i : ℝ) :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) =>
        (if ε i = εs then (2 : ℝ) else 0) * (f i : ℝ))
        (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀)
    simp only [hi₀, ↓reduceIte] at hsingle
    linarith only [hsingle, hf_lo i₀, Nat.cast_nonneg (α := ℝ) R]
  have hβD_le : evanRotBeta dir * D ≤ evanRotAlpha dir * N := by
    have : (evanRotBeta dir : ℝ) * (D : ℝ) ≤ (evanRotAlpha dir : ℝ) * (N : ℝ) := by
      nlinarith only [hβr_hi, hαr_lo, hD, hD_nn, hN_nn]
    exact_mod_cast this
  have hαD_le : evanRotAlpha dir * D ≤ evanRotBeta dir * N := by
    have : (evanRotAlpha dir : ℝ) * (D : ℝ) ≤ (evanRotBeta dir : ℝ) * (N : ℝ) := by
      nlinarith only [hαr_hi, hβr_lo, hD, hD_nn, hN_nn]
    exact_mod_cast this
  refine ⟨haux (evanRotA dir m N D) P fun i => ?_, haux (evanRotB dir m N D) Q fun i => ?_⟩
  · unfold evanRotA; split_ifs
    · push_cast; nlinarith only [hαr_lo, hβr_lo, hD_nn, hN_nn]
    · rw [Nat.cast_sub hβD_le]; push_cast; nlinarith only [hαr_lo, hβr_hi, hD, hD_nn, hN_nn]
  · unfold evanRotB; split_ifs
    · rw [Nat.cast_sub hαD_le]; push_cast; nlinarith only [hβr_lo, hαr_hi, hD, hD_nn, hN_nn]
    · push_cast; nlinarith only [hβr_lo, hαr_lo, hD_nn, hN_nn]

/-- Closed-form `3×3` matrix inversion for the rotated-pair system
`|r_dir x₀ + s α_dir x₁ + s β_dir x₂| ≤ E` (`dir ∈ {0, 1, 2}`, `|s| = 1`, `det = 3√2 - 2√5 ≠ 0`):
simultaneously bounds `|x₀|, |x₁|, |x₂| ≤ 25 * E` with zero matrix imports. -/
lemma evanRot_invert_3x3 {s x₀ x₁ x₂ E : ℝ} (hs : |s| = 1)
    (h : ∀ dir : Fin 3,
      |evanRotRadius dir * x₀ + s * (evanRotAlpha dir : ℝ) * x₁ +
        s * (evanRotBeta dir : ℝ) * x₂| ≤ E) :
    |x₀| ≤ 25 * E ∧ |x₁| ≤ 25 * E ∧ |x₂| ≤ 25 * E := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [evanRotRadius_val 0] at h0; rw [evanRotRadius_val 1] at h1; rw [evanRotRadius_val 2] at h2
  simp only [evanRotAlpha, evanRotBeta, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  set e0 := Real.sqrt 2 * x₀ + s * 1 * x₁ + s * 1 * x₂
  set e1 := Real.sqrt 5 * x₀ + s * 2 * x₁ + s * 1 * x₂
  set e2 := Real.sqrt 5 * x₀ + s * 1 * x₁ + s * 2 * x₂
  have hE : 0 ≤ E := (abs_nonneg _).trans h0
  have hdiff : |x₁ - x₂| ≤ 2 * E := by
    have heq : s * (x₁ - x₂) = e1 - e2 := by dsimp only [e1, e2]; ring
    have h12 : |s * (x₁ - x₂)| ≤ 2 * E := by
      rw [heq]; exact (abs_sub _ _).trans (by linarith only [h1, h2])
    rwa [abs_mul, hs, one_mul] at h12
  have hdet_lo : (2 / 9 : ℝ) ≤ 2 * Real.sqrt 5 - 3 * Real.sqrt 2 := by
    have hsq5_hi : Real.sqrt 5 ≤ 9 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hsq2_hi : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hpos : 0 < 2 * Real.sqrt 5 + 3 * Real.sqrt 2 := by positivity
    have hid : (2 * Real.sqrt 5 - 3 * Real.sqrt 2) * (2 * Real.sqrt 5 + 3 * Real.sqrt 2) = 2 := by
      have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [s5, s2]
    have hsum_le : 2 * Real.sqrt 5 + 3 * Real.sqrt 2 ≤ 9 := by linarith only [hsq5_hi, hsq2_hi]
    nlinarith only [hid, hsum_le, hpos]
  have hx0 : |x₀| ≤ 25 * E := by
    have heq : (2 * Real.sqrt 5 - 3 * Real.sqrt 2) * x₀ = e1 + e2 - 3 * e0 := by
      dsimp only [e0, e1, e2]; ring
    have hcomb : |(2 * Real.sqrt 5 - 3 * Real.sqrt 2) * x₀| ≤ 5 * E := by
      rw [heq]
      have h12 : |e1 + e2| ≤ 2 * E := (abs_add_le _ _).trans (by linarith only [h1, h2])
      have h30 : |3 * e0| ≤ 3 * E := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [h0]
      exact (abs_sub _ _).trans ((add_le_add h12 h30).trans (by linarith only [hE]))
    rw [abs_mul, abs_of_pos (by linarith only [hdet_lo])] at hcomb
    nlinarith only [hcomb, hdet_lo, abs_nonneg x₀, hE]
  have hsum12 : |x₁ + x₂| ≤ 39 * E := by
    have heq : 3 * (s * (x₁ + x₂)) = e1 + e2 - 2 * Real.sqrt 5 * x₀ := by
      dsimp only [e1, e2]; ring
    have hsq5_hi : Real.sqrt 5 ≤ 9 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : 3 * |x₁ + x₂| ≤ 117 * E := by
      have hlhs : 3 * |x₁ + x₂| = |3 * (s * (x₁ + x₂))| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), hs, one_mul]
      rw [hlhs, heq]
      have h12 : |e1 + e2| ≤ 2 * E := (abs_add_le _ _).trans (by linarith only [h1, h2])
      have h25 : |2 * Real.sqrt 5 * x₀| ≤ 115 * E := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (Real.sqrt_nonneg 5)]
        nlinarith only [hsq5_hi, hx0, abs_nonneg x₀, hE]
      exact (abs_sub _ _).trans ((add_le_add h12 h25).trans (by linarith only [hE]))
    linarith only [h3]
  have hx1 : |x₁| ≤ 25 * E := by
    have h2x : 2 * |x₁| ≤ 41 * E := by
      have : |2 * x₁| = |(x₁ + x₂) + (x₁ - x₂)| := by congr 1; ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      rw [this]; exact (abs_add_le _ _).trans (by linarith only [hsum12, hdiff])
    linarith only [h2x, hE]
  have hx2 : |x₂| ≤ 25 * E := by
    have h2x : 2 * |x₂| ≤ 41 * E := by
      have : |2 * x₂| = |(x₁ + x₂) - (x₁ - x₂)| := by congr 1; ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      rw [this]; exact (abs_sub _ _).trans (by linarith only [hsum12, hdiff])
    linarith only [h2x, hE]
  exact ⟨hx0, hx1, hx2⟩

/-- **Zero-`C¹` Uniform Riemann–Lebesgue Decay on `Q_L` from `mixBasis3D_parseval`:**
For ANY continuous `F : R3 → ℝ` and ANY `ε > 0`, there exists `N₀ : ℕ` such that every
transverse trigonometric integral `∫ F(x) trig₁(π P' (x 1 + L/2)/L) trig₂(π Q' (x 2 + L/2)/L)`
with `P' ≥ N₀` or `Q' ≥ N₀` has absolute value `≤ ε`. Used in Headline Theorem 4 for
100% zero-`C¹` simultaneous uniqueness! -/
lemma evanRot_riemann_lebesgue_bound {L : ℝ} (hL : 0 < L) {F : R3 → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (c₁ c₂ : Bool) (P' Q' : ℕ), N₀ ≤ P' ∨ N₀ ≤ Q' →
      |∫ x in boxSetND b3 L, F x *
        (if c₁ then Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
         else Real.sin (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)) *
        (if c₂ then Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
         else Real.sin (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L))| ≤ ε := by
  -- For each of the 4 `(c₁, c₂) : Bool × Bool`, `∑_n mixBasisCoeff L ![true, c₁, c₂] F n ^ 2`
  -- is summable, hence its coefficients vanish outside a finite box!
  have h4 : ∀ (c₁ c₂ : Bool), ∃ N_c : ℕ, ∀ (n : Fin 3 → ℕ),
      N_c ≤ n 1 ∨ N_c ≤ n 2 →
      |mixBasisCoeff L ![true, c₁, c₂] F n| ≤ ε / Real.sqrt (L ^ 3) := by
    intro c₁ c₂
    have hp := (mixBasis3D_parseval hL ![true, c₁, c₂] hF hF).summable
    have htend := hp.tendsto_cofinite_zero
    have hδ_pos : 0 < (ε / Real.sqrt (L ^ 3)) ^ 2 := by positivity
    have hev := (Metric.tendsto_nhds.mp htend) ((ε / Real.sqrt (L ^ 3)) ^ 2) hδ_pos
    rw [Filter.eventually_cofinite] at hev
    set S : Finset (Fin 3 → ℕ) := hev.toFinset
    refine ⟨S.sup (fun n => n 1 + n 2) + 1, fun n hn => ?_⟩
    have hnS : n ∉ S := by
      intro hmem
      have hle : n 1 + n 2 ≤ S.sup (fun m => m 1 + m 2) := Finset.le_sup (f :=
        fun m : Fin 3 → ℕ => m 1 + m 2) hmem
      omega
    have hnot : ¬ (¬ dist (mixBasisCoeff L ![true, c₁, c₂] F n *
        mixBasisCoeff L ![true, c₁, c₂] F n) 0 < (ε / Real.sqrt (L ^ 3)) ^ 2) := by
      simpa [S] using hnS
    push Not at hnot
    set c_val : ℝ := mixBasisCoeff L ![true, c₁, c₂] F n
    rw [Real.dist_eq, sub_zero, ← sq, abs_of_nonneg (sq_nonneg _)] at hnot
    have hle : |c_val| ≤ ε / Real.sqrt (L ^ 3) := by
      have hsq : c_val ^ 2 ≤ (ε / Real.sqrt (L ^ 3)) ^ 2 := le_of_lt hnot
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    exact hle
  choose Nc hNc using h4
  set N_max : ℕ := max (max (Nc false false) (Nc false true)) (max (Nc true false) (Nc true true))
  refine ⟨N_max + 2, fun c₁ c₂ P' Q' hPQ => ?_⟩
  -- Handle `P' = 0` when `c₁ = false` or `Q' = 0` when `c₂ = false` (integrand = 0!)
  by_cases hzero : (c₁ = false ∧ P' = 0) ∨ (c₂ = false ∧ Q' = 0)
  · have h0 : (fun x : R3 => F x *
        (if c₁ then Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
         else Real.sin (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)) *
        (if c₂ then Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
         else Real.sin (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L))) = fun _ => 0 := by
      funext x
      rcases hzero with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rw [h0, MeasureTheory.integral_zero, abs_zero]; exact hε.le
  · push Not at hzero
    set n1 : ℕ := if c₁ then P' else P' - 1
    set n2 : ℕ := if c₂ then Q' else Q' - 1
    have hn_ge : Nc c₁ c₂ ≤ n1 ∨ Nc c₁ c₂ ≤ n2 := by
      have hNc_le : Nc c₁ c₂ ≤ N_max := by
        cases c₁ <;> cases c₂ <;> dsimp only [N_max] <;> omega
      dsimp only [n1, n2]
      rcases hPQ with hP | hQ
      · left; cases c₁ <;> simp <;> omega
      · right; cases c₂ <;> simp <;> omega
    have hcoeff := hNc c₁ c₂ ![0, n1, n2] (by simpa using hn_ge)
    -- Express the raw integral in terms of `mixBasisCoeff L ![true, c₁, c₂] F ![0, n1, n2]`:
    set w1 : ℝ := if c₁ then neuWeight n1 else 2
    set w2 : ℝ := if c₂ then neuWeight n2 else 2
    have hw1_ge1 : (1 : ℝ) ≤ w1 := by
      dsimp only [w1]; cases c₁
      · simp
      · simp [neuWeight]; split_ifs <;> norm_num
    have hw2_ge1 : (1 : ℝ) ≤ w2 := by
      dsimp only [w2]; cases c₂
      · simp
      · simp [neuWeight]; split_ifs <;> norm_num
    have hsc_pos : 0 < Real.sqrt (1 / L) * Real.sqrt (w1 / L) * Real.sqrt (w2 / L) := by positivity
    have hmatch : mixBasisCoeff L ![true, c₁, c₂] F ![0, n1, n2] =
        (Real.sqrt (1 / L) * Real.sqrt (w1 / L) * Real.sqrt (w2 / L)) *
          ∫ x in boxSetND b3 L, F x *
            (if c₁ then Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
             else Real.sin (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)) *
            (if c₂ then Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
             else Real.sin (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)) := by
      unfold mixBasisCoeff; rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; unfold mixBasis3D; rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hb0 : mixBasis1D L true 0 (x 0) = Real.sqrt (1 / L) := by
        simp [mixBasis1D, neuCos1D, neuWeight]
      have hb1 : mixBasis1D L c₁ n1 (x 1) = Real.sqrt (w1 / L) *
          (if c₁ then Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
           else Real.sin (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)) := by
        dsimp only [w1, n1]; cases hc1 : c₁
        · have hP1 : 1 ≤ P' := Nat.pos_of_ne_zero (hzero.1 hc1)
          simp only [Bool.false_eq_true, ↓reduceIte, mixBasis1D, dirSine1D]
          rw [show ((P' - 1 : ℕ) : ℝ) + 1 = (P' : ℝ) by rw [Nat.cast_sub hP1]; push_cast; ring]
        · simp only [↓reduceIte, mixBasis1D, neuCos1D]
      have hb2 : mixBasis1D L c₂ n2 (x 2) = Real.sqrt (w2 / L) *
          (if c₂ then Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
           else Real.sin (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)) := by
        dsimp only [w2, n2]; cases hc2 : c₂
        · have hQ1 : 1 ≤ Q' := Nat.pos_of_ne_zero (hzero.2 hc2)
          simp only [Bool.false_eq_true, ↓reduceIte, mixBasis1D, dirSine1D]
          rw [show ((Q' - 1 : ℕ) : ℝ) + 1 = (Q' : ℝ) by rw [Nat.cast_sub hQ1]; push_cast; ring]
        · simp only [↓reduceIte, mixBasis1D, neuCos1D]
      rw [hb0, hb1, hb2]; ring
    rw [hmatch, abs_mul, abs_of_pos hsc_pos] at hcoeff
    have hsc_ge : 1 / Real.sqrt (L ^ 3) ≤
        Real.sqrt (1 / L) * Real.sqrt (w1 / L) * Real.sqrt (w2 / L) := by
      have h1 : Real.sqrt (1 / L) * Real.sqrt (1 / L) * Real.sqrt (1 / L) =
          1 / Real.sqrt (L ^ 3) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
          show (1 / L) * (1 / L) * (1 / L) = 1 / L ^ 3 by ring, Real.sqrt_div zero_le_one,
          Real.sqrt_one]
      rw [← h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hw1_ge1 hL.le)) (Real.sqrt_nonneg _))
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hw2_ge1 hL.le))
        (Real.sqrt_nonneg _) (by positivity)
    have hmul : (1 / Real.sqrt (L ^ 3)) * |∫ x in boxSetND b3 L, F x *
          (if c₁ then Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
           else Real.sin (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)) *
          (if c₂ then Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
           else Real.sin (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L))| ≤
        ε / Real.sqrt (L ^ 3) :=
      (mul_le_mul_of_nonneg_right hsc_ge (abs_nonneg _)).trans hcoeff
    have hsqL3_pos : 0 < Real.sqrt (L ^ 3) := Real.sqrt_pos.mpr (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul hsqL3_pos.le
    simpa [div_eq_mul_inv, mul_left_comm, mul_assoc, hsqL3_pos.ne'] using hmul2
/-! ### Section 5.3: Parity-Uniform Sine/Derivative Decomposition & Evanescent Moment Isolation -/

/-- Unified 1D trigonometric kernel: `cos` when `c = true`, `sin` when `c = false`. -/
noncomputable def evanTrig (c : Bool) (θ : ℝ) : ℝ :=
  if c then Real.cos θ else Real.sin θ

lemma abs_evanTrig_le_one (c : Bool) (θ : ℝ) : |evanTrig c θ| ≤ 1 := by
  unfold evanTrig; cases c
  · simp [Real.abs_sin_le_one]
  · simp [Real.abs_cos_le_one]

lemma continuous_evanTrig (c : Bool) : Continuous (evanTrig c) := by
  unfold evanTrig; cases c
  · simpa using Real.continuous_sin
  · simpa using Real.continuous_cos

/-- Exact sign of the resonant term in `(∏_{i : Fin (m+1)} sin(f_i u)) * sin((∑ f + R) u)`. -/
def evanProdSign (m : ℕ) : ℝ :=
  if m % 2 = 0 then (-1 : ℝ) ^ (m / 2) else (-1 : ℝ) ^ ((m + 1) / 2)

lemma evanProdSign_sq (m : ℕ) : evanProdSign m ^ 2 = 1 := by
  unfold evanProdSign; split_ifs <;> rw [← pow_mul, mul_comm, pow_mul] <;> norm_num

lemma abs_evanProdSign (m : ℕ) : |evanProdSign m| = 1 := by
  unfold evanProdSign; split_ifs <;> simp

/-- Non-resonant sign vector predicate for `(ε : Fin (m+1) → Bool, ε_s : Bool)`:
holds iff `∃ i, ε i = ε_s` (the exact complement of the two resonant vectors `(all false, true)`
and `(all true, false)`). -/
def evanIsNonRes (m : ℕ) (σ : (Fin (m + 1) → Bool) × Bool) : Prop :=
  ∃ i : Fin (m + 1), σ.1 i = σ.2

instance (m : ℕ) : DecidablePred (evanIsNonRes m) := fun σ => by
  unfold evanIsNonRes; infer_instance

/-- Signed frequency combination `∑ i, boolSign (σ.1 i) * f i + boolSign σ.2 * fs`. -/
def evanFreqSum {m : ℕ} (f : Fin (m + 1) → ℝ) (fs : ℝ)
    (σ : (Fin (m + 1) → Bool) × Bool) : ℝ :=
  (∑ i : Fin (m + 1), boolSign (σ.1 i) * f i) + boolSign σ.2 * fs

private lemma evan_not_nonRes_iff (m : ℕ) (σ : (Fin (m + 1) → Bool) × Bool) :
    ¬ evanIsNonRes m σ ↔
      σ = (fun _ => false, true) ∨ σ = (fun _ => true, false) := by
  unfold evanIsNonRes; push Not
  constructor
  · intro h
    cases h2 : σ.2
    · right; refine Prod.ext (funext fun i => ?_) h2
      have hi := h i; rw [h2] at hi; cases h1 : σ.1 i <;> simp_all
    · left; refine Prod.ext (funext fun i => ?_) h2
      have hi := h i; rw [h2] at hi; cases h1 : σ.1 i <;> simp_all
  · rintro (rfl | rfl) i <;> simp

private lemma evan_sum_split_res {m : ℕ} (g : ((Fin (m + 1) → Bool) × Bool) → ℝ) :
    (∑ σ : (Fin (m + 1) → Bool) × Bool, g σ) =
      g (fun _ => false, true) + g (fun _ => true, false) +
      ∑ σ ∈ Finset.univ.filter (evanIsNonRes m), g σ := by
  have hsp := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset ((Fin (m + 1) → Bool) × Bool)) (evanIsNonRes m) g).symm
  rw [hsp]
  have hres : Finset.univ.filter (fun σ => ¬ evanIsNonRes m σ) =
      {(fun _ => false, true), (fun _ => true, false)} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, evan_not_nonRes_iff]
  rw [hres, Finset.sum_pair (by
    intro h; have := congrArg Prod.snd h; simp at this)]
  ring

/-- Parity-uniform product coefficient for `evanRot_prod_sin_decomp`. -/
noncomputable def evanProdCoeff (m : ℕ) (σ : (Fin (m + 1) → Bool) × Bool) : ℝ :=
  (evanProdSign m / (2 : ℝ) ^ (m + 2)) * (if m % 2 = 0 then (-1 : ℝ) else 1) *
    (∏ i : Fin (m + 1), boolSign (σ.1 i)) * boolSign σ.2

lemma abs_evanProdCoeff (m : ℕ) (σ : (Fin (m + 1) → Bool) × Bool) :
    |evanProdCoeff m σ| = 1 / (2 : ℝ) ^ (m + 2) := by
  unfold evanProdCoeff
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_evanProdSign, abs_of_pos (by positivity),
    Finset.abs_prod]
  have h1 : |if m % 2 = 0 then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
  have h2 : (∏ i : Fin (m + 1), |boolSign (σ.1 i)|) = 1 :=
    Finset.prod_eq_one fun i _ => by cases σ.1 i <;> simp [boolSign]
  have h3 : |boolSign σ.2| = 1 := by cases σ.2 <;> simp [boolSign]
  rw [h1, h2, h3]; ring

/-- Parity-uniform derivative-product coefficient for `evanRot_deriv_sin_decomp`. -/
noncomputable def evanDerivCoeff {m : ℕ} (f : Fin (m + 1) → ℝ)
    (σ : (Fin (m + 1) → Bool) × Bool) : ℝ :=
  (evanProdSign m / (2 : ℝ) ^ (m + 2)) *
    (∏ i : Fin (m + 1), boolSign (σ.1 i)) * boolSign σ.2 *
    (∑ i : Fin (m + 1), boolSign (σ.1 i) * f i)

lemma abs_evanDerivCoeff_le {m : ℕ} (f : Fin (m + 1) → ℝ)
    (σ : (Fin (m + 1) → Bool) × Bool) :
    |evanDerivCoeff f σ| ≤ (1 / (2 : ℝ) ^ (m + 2)) * ∑ i : Fin (m + 1), |f i| := by
  unfold evanDerivCoeff
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_evanProdSign, abs_of_pos (by positivity),
    Finset.abs_prod]
  have h2 : (∏ i : Fin (m + 1), |boolSign (σ.1 i)|) = 1 :=
    Finset.prod_eq_one fun i _ => by cases σ.1 i <;> simp [boolSign]
  have h3 : |boolSign σ.2| = 1 := by cases σ.2 <;> simp [boolSign]
  rw [h2, h3, mul_one, mul_one]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]; have hb : |boolSign (σ.1 i)| = 1 := by cases σ.1 i <;> simp [boolSign]
  rw [hb, one_mul]

/-- **Parity-Uniform Sine-Product Decomposition (`m ≥ 1`):**
Decomposes `(∏_{i : Fin (m+1)} sin(f_i u)) * sin((∑ f + R) u)` into its exact resonant term
`(evanProdSign m / 2^(m+1)) * evanTrig (decide (m % 2 = 0)) (R * u)` plus the non-resonant sum. -/
lemma evanRot_prod_sin_decomp (m : ℕ) (f : Fin (m + 1) → ℝ) (R u : ℝ) :
    (∏ i : Fin (m + 1), Real.sin (f i * u)) * Real.sin (((∑ i : Fin (m + 1), f i) + R) * u) =
      (evanProdSign m / (2 : ℝ) ^ (m + 1)) * evanTrig (decide (m % 2 = 0)) (R * u) +
      ∑ σ ∈ Finset.univ.filter (evanIsNonRes m),
        evanProdCoeff m σ *
          evanTrig (decide (m % 2 = 0)) (evanFreqSum f ((∑ i : Fin (m + 1), f i) + R) σ * u) := by
  set fs : ℝ := (∑ i : Fin (m + 1), f i) + R
  let Fext : Fin (m + 2) → ℝ := Fin.snoc f fs
  have hprod_lhs : (∏ i : Fin (m + 1), Real.sin (f i * u)) * Real.sin (fs * u) =
      ∏ j : Fin (m + 2), Real.sin (Fext j * u) := by
    symm; rw [Fin.prod_univ_castSucc]; simp only [Fext, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hprod_lhs]
  -- Equivalence `(Fin (m + 2) → Bool) ≃ (Fin (m + 1) → Bool) × Bool`
  let eσ : (Fin (m + 2) → Bool) ≃ (Fin (m + 1) → Bool) × Bool :=
    { toFun := fun τ => (fun i => τ i.castSucc, τ (Fin.last (m + 1)))
      invFun := fun σ => Fin.snoc σ.1 σ.2
      left_inv := fun τ => funext fun j => Fin.lastCases (by simp) (fun i => by simp) j
      right_inv := fun σ => Prod.ext (funext fun i => by simp) (by simp) }
  have hprod_sign : ∀ τ : Fin (m + 2) → Bool,
      (∏ j : Fin (m + 2), boolSign (τ j)) =
        (∏ i : Fin (m + 1), boolSign ((eσ τ).1 i)) * boolSign (eσ τ).2 := fun τ => by
    rw [Fin.prod_univ_castSucc]; rfl
  have hsum_freq : ∀ τ : Fin (m + 2) → Bool,
      (∑ j : Fin (m + 2), boolSign (τ j) * (Fext j * u)) =
        evanFreqSum f fs (eσ τ) * u := fun τ => by
    dsimp only [evanFreqSum, eσ, Fext, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    conv_rhs => rw [add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.snoc_castSucc]; ring
    · ring
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · -- `m = 2 * k`: `m + 2 = 2 * (k + 1)`
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    have h2k : 2 * k + 2 = 2 * (k + 1) := by omega
    have hcast : (∏ j : Fin (2 * k + 2), Real.sin (Fext j * u)) =
        ∏ j : Fin (2 * (k + 1)), Real.sin (Fext (Fin.cast h2k.symm j) * u) :=
      Fintype.prod_equiv (finCongr h2k) _ _ fun j => by simp
    rw [hcast, prod_sin_even_eq (k + 1) (fun j => Fext (Fin.cast h2k.symm j) * u)]
    have hreidx : (∑ τ : Fin (2 * (k + 1)) → Bool,
          (∏ j : Fin (2 * (k + 1)), boolSign (τ j)) *
            Real.cos (∑ j : Fin (2 * (k + 1)), boolSign (τ j) * (Fext (Fin.cast h2k.symm j) * u))) =
        ∑ σ : (Fin (2 * k + 1) → Bool) × Bool,
          ((∏ i : Fin (2 * k + 1), boolSign (σ.1 i)) * boolSign σ.2) *
            Real.cos (evanFreqSum f fs σ * u) := by
      let eAll : (Fin (2 * (k + 1)) → Bool) ≃ (Fin (2 * k + 1) → Bool) × Bool :=
        (Equiv.arrowCongr (finCongr h2k.symm) (Equiv.refl Bool)).trans eσ
      refine Fintype.sum_equiv eAll _ _ fun τ => ?_
      have hp : (∏ j : Fin (2 * (k + 1)), boolSign (τ j)) =
          (∏ i : Fin (2 * k + 1), boolSign ((eAll τ).1 i)) * boolSign (eAll τ).2 := by
        dsimp only [eAll, Equiv.trans_apply]; rw [← hprod_sign]
        exact Fintype.prod_equiv (finCongr h2k.symm) _ _ fun j => rfl
      have hs : (∑ j : Fin (2 * (k + 1)), boolSign (τ j) * (Fext (Fin.cast h2k.symm j) * u)) =
          evanFreqSum f fs (eAll τ) * u := by
        dsimp only [eAll, Equiv.trans_apply]; rw [← hsum_freq]
        exact Fintype.sum_equiv (finCongr h2k.symm) _ _ fun j => rfl
      rw [hp, hs]
    rw [hreidx, Finset.mul_sum, evan_sum_split_res]
    have hcoeff_eq : ∀ σ : (Fin (2 * k + 1) → Bool) × Bool,
        ((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * (k + 1))) *
          ((∏ i : Fin (2 * k + 1), boolSign (σ.1 i)) * boolSign σ.2) =
        evanProdCoeff (2 * k) σ := fun σ => by
      unfold evanProdCoeff evanProdSign
      simp only [hmod, ↓reduceIte]; rw [hdiv, ← h2k, pow_succ]; ring
    have hr1 : evanFreqSum f fs (fun _ => false, true) = R := by
      unfold evanFreqSum; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        one_mul, Finset.sum_neg_distrib]; dsimp only [fs]; ring
    have hr2 : evanFreqSum f fs (fun _ => true, false) = -R := by
      unfold evanFreqSum; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        one_mul]; dsimp only [fs]; ring
    have hs1 : (∏ i : Fin (2 * k + 1), boolSign false) * boolSign true = -1 := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_one, pow_succ, pow_mul]; norm_num
    have hs2 : (∏ i : Fin (2 * k + 1), boolSign true) * boolSign false = -1 := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]
    simp only [decide_eq_true_eq.mpr hmod, evanTrig, ↓reduceIte]
    have hsum_congr : (∑ σ ∈ Finset.univ.filter (evanIsNonRes (2 * k)),
          ((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * (k + 1))) *
            (((∏ i : Fin (2 * k + 1), boolSign (σ.1 i)) * boolSign σ.2) *
              Real.cos (evanFreqSum f fs σ * u))) =
        ∑ σ ∈ Finset.univ.filter (evanIsNonRes (2 * k)),
          evanProdCoeff (2 * k) σ * Real.cos (evanFreqSum f fs σ * u) :=
      Finset.sum_congr rfl fun σ _ => by rw [← mul_assoc, hcoeff_eq σ]
    rw [hsum_congr, hr1, hr2, hs1, hs2, neg_mul R u, Real.cos_neg]
    congr 1; unfold evanProdSign; simp only [hmod, ↓reduceIte]; rw [hdiv, ← h2k,
      pow_succ (-1 : ℝ) k,
      pow_succ (2 : ℝ) (2 * k + 1)]; ring
  · -- `m = 2 * k + 1`: `m + 2 = 2 * (k + 1) + 1`
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2k : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    have hcast : (∏ j : Fin (2 * k + 1 + 2), Real.sin (Fext j * u)) =
        ∏ j : Fin (2 * (k + 1) + 1), Real.sin (Fext (Fin.cast h2k.symm j) * u) :=
      Fintype.prod_equiv (finCongr h2k) _ _ fun j => by simp
    rw [hcast, prod_sin_odd_eq (k + 1) (fun j => Fext (Fin.cast h2k.symm j) * u)]
    have hreidx : (∑ τ : Fin (2 * (k + 1) + 1) → Bool,
          (∏ j : Fin (2 * (k + 1) + 1), boolSign (τ j)) *
            Real.sin (∑ j : Fin (2 * (k + 1) + 1), boolSign (τ j) *
              (Fext (Fin.cast h2k.symm j) * u))) =
        ∑ σ : (Fin (2 * k + 1 + 1) → Bool) × Bool,
          ((∏ i : Fin (2 * k + 1 + 1), boolSign (σ.1 i)) * boolSign σ.2) *
            Real.sin (evanFreqSum f fs σ * u) := by
      let eAll : (Fin (2 * (k + 1) + 1) → Bool) ≃ (Fin (2 * k + 1 + 1) → Bool) × Bool :=
        (Equiv.arrowCongr (finCongr h2k.symm) (Equiv.refl Bool)).trans eσ
      refine Fintype.sum_equiv eAll _ _ fun τ => ?_
      have hp : (∏ j : Fin (2 * (k + 1) + 1), boolSign (τ j)) =
          (∏ i : Fin (2 * k + 1 + 1), boolSign ((eAll τ).1 i)) * boolSign (eAll τ).2 := by
        dsimp only [eAll, Equiv.trans_apply]; rw [← hprod_sign]
        exact Fintype.prod_equiv (finCongr h2k.symm) _ _ fun j => rfl
      have hs : (∑ j : Fin (2 * (k + 1) + 1), boolSign (τ j) * (Fext (Fin.cast h2k.symm j) * u)) =
          evanFreqSum f fs (eAll τ) * u := by
        dsimp only [eAll, Equiv.trans_apply]; rw [← hsum_freq]
        exact Fintype.sum_equiv (finCongr h2k.symm) _ _ fun j => rfl
      rw [hp, hs]
    rw [hreidx, Finset.mul_sum, evan_sum_split_res]
    have hcoeff_eq : ∀ σ : (Fin (2 * k + 1 + 1) → Bool) × Bool,
        ((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * (k + 1) + 1)) *
          ((∏ i : Fin (2 * k + 1 + 1), boolSign (σ.1 i)) * boolSign σ.2) =
        evanProdCoeff (2 * k + 1) σ := fun σ => by
      unfold evanProdCoeff evanProdSign
      simp only [hmod, ↓reduceIte]; rw [hdiv, ← h2k]; ring
    have hr1 : evanFreqSum f fs (fun _ => false, true) = R := by
      unfold evanFreqSum; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        one_mul, Finset.sum_neg_distrib]; dsimp only [fs]; ring
    have hr2 : evanFreqSum f fs (fun _ => true, false) = -R := by
      unfold evanFreqSum; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        one_mul]; dsimp only [fs]; ring
    have hs1 : (∏ i : Fin (2 * k + 1 + 1), boolSign false) * boolSign true = 1 := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_one]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
    have hs2 : (∏ i : Fin (2 * k + 1 + 1), boolSign true) * boolSign false = -1 := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]
    simp only [decide_eq_false hmod, evanTrig, Bool.false_eq_true, ↓reduceIte]
    have hsum_congr : (∑ σ ∈ Finset.univ.filter (evanIsNonRes (2 * k + 1)),
          ((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * (k + 1) + 1)) *
            (((∏ i : Fin (2 * k + 1 + 1), boolSign (σ.1 i)) * boolSign σ.2) *
              Real.sin (evanFreqSum f fs σ * u))) =
        ∑ σ ∈ Finset.univ.filter (evanIsNonRes (2 * k + 1)),
          evanProdCoeff (2 * k + 1) σ * Real.sin (evanFreqSum f fs σ * u) :=
      Finset.sum_congr rfl fun σ _ => by rw [← mul_assoc, hcoeff_eq σ]
    rw [hsum_congr, hr1, hr2, hs1, hs2, neg_mul R u, Real.sin_neg]
    congr 1; unfold evanProdSign; simp only [hmod, ↓reduceIte]; rw [hdiv, ← h2k,
      pow_succ (2 : ℝ) (2 * k + 1 + 1)]; ring

/-- **Parity-Uniform Derivative Sine-Product Decomposition (`m ≥ 1`):**
Decomposes `(∑ i, f_i cos(f_i u) ∏_{j ≠ i} sin(f_j u)) * sin((∑ f + R) u)` into its exact
resonant term `((-1)^m * evanProdSign m / 2^(m+1)) * (∑ f) * evanTrig (!decide(m%2=0)) (R * u)`
plus the non-resonant sum over `evanIsNonRes m`! -/
lemma evanRot_deriv_sin_decomp (m : ℕ) (f : Fin (m + 1) → ℝ) (R u : ℝ) :
    (∑ i : Fin (m + 1), f i * Real.cos (f i * u) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (f j * u)) *
      Real.sin (((∑ i : Fin (m + 1), f i) + R) * u) =
      ((-1 : ℝ) ^ m * evanProdSign m / (2 : ℝ) ^ (m + 1)) * (∑ i : Fin (m + 1), f i) *
        evanTrig (!(decide (m % 2 = 0))) (R * u) +
      ∑ σ ∈ Finset.univ.filter (evanIsNonRes m),
        evanDerivCoeff f σ *
          evanTrig (!(decide (m % 2 = 0)))
            (evanFreqSum f ((∑ i : Fin (m + 1), f i) + R) σ * u) := by
  set fs : ℝ := (∑ i : Fin (m + 1), f i) + R
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · -- `m = 2 * k`: `m + 1 = 2 * k + 1` (odd derivative -> cos * sin -> sin)
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    rw [prod_sin_deriv_odd_eq k f u, mul_assoc, Finset.sum_mul]
    have hcos_sin : ∀ a : ℝ, Real.cos (a * u) * Real.sin (fs * u) =
        (1 / 2 : ℝ) * ∑ b : Bool, boolSign b * Real.sin ((a + boolSign b * fs) * u) := fun a => by
      rw [Fintype.sum_bool]
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      rw [show (a + fs) * u = a * u + fs * u by ring,
        show (a + -fs) * u = a * u - fs * u by ring,
        Real.sin_add, Real.sin_sub]; ring
    have hrew : (∑ ε : Fin (2 * k + 1) → Bool,
          (∏ j : Fin (2 * k + 1), boolSign (ε j)) *
            (∑ j : Fin (2 * k + 1), boolSign (ε j) * f j) *
            Real.cos ((∑ j : Fin (2 * k + 1), boolSign (ε j) * f j) * u) *
            Real.sin (fs * u)) =
        (1 / 2 : ℝ) * ∑ σ : (Fin (2 * k + 1) → Bool) × Bool,
          (∏ j : Fin (2 * k + 1), boolSign (σ.1 j)) * boolSign σ.2 *
            (∑ j : Fin (2 * k + 1), boolSign (σ.1 j) * f j) *
            Real.sin (evanFreqSum f fs σ * u) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [mul_assoc, hcos_sin, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [evanFreqSum]; ring
    rw [hrew, ← mul_assoc, Finset.mul_sum, evan_sum_split_res]
    have hcoeff : ∀ σ : (Fin (2 * k + 1) → Bool) × Bool,
        ((-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k + 1) * (1 / 2 : ℝ)) *
          ((∏ j : Fin (2 * k + 1), boolSign (σ.1 j)) * boolSign σ.2 *
            (∑ j : Fin (2 * k + 1), boolSign (σ.1 j) * f j)) =
        evanDerivCoeff f σ := fun σ => by
      unfold evanDerivCoeff evanProdSign
      simp only [hmod, ↓reduceIte]; rw [hdiv, pow_succ (2 : ℝ) (2 * k + 1)]; ring
    have hr1 : evanFreqSum f fs (fun _ => false, true) = R := by
      unfold evanFreqSum; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        one_mul, Finset.sum_neg_distrib]; dsimp only [fs]; ring
    have hr2 : evanFreqSum f fs (fun _ => true, false) = -R := by
      unfold evanFreqSum; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        one_mul]; dsimp only [fs]; ring
    have hs1 : (∏ j : Fin (2 * k + 1), boolSign false) * boolSign true *
        (∑ j : Fin (2 * k + 1), boolSign false * f j) = ∑ j : Fin (2 * k + 1), f j := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_one, neg_one_mul, Finset.sum_neg_distrib]
      rw [pow_succ, pow_mul]; norm_num
    have hs2 : (∏ j : Fin (2 * k + 1), boolSign true) * boolSign false *
        (∑ j : Fin (2 * k + 1), boolSign true * f j) = -(∑ j : Fin (2 * k + 1), f j) := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul,
        neg_one_mul]
    simp only [decide_eq_true_eq.mpr hmod, Bool.not_true, evanTrig, Bool.false_eq_true, ↓reduceIte]
    have hsum_congr : (∑ σ ∈ Finset.univ.filter (evanIsNonRes (2 * k)),
          ((-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k + 1) * (1 / 2 : ℝ)) *
            ((∏ j : Fin (2 * k + 1), boolSign (σ.1 j)) * boolSign σ.2 *
              (∑ j : Fin (2 * k + 1), boolSign (σ.1 j) * f j) *
              Real.sin (evanFreqSum f fs σ * u))) =
        ∑ σ ∈ Finset.univ.filter (evanIsNonRes (2 * k)),
          evanDerivCoeff f σ * Real.sin (evanFreqSum f fs σ * u) :=
      Finset.sum_congr rfl fun σ _ => by rw [← mul_assoc, hcoeff σ]
    rw [hsum_congr, hr1, hr2, hs1, hs2, neg_mul R u, Real.sin_neg]
    congr 1; unfold evanProdSign; simp only [hmod, ↓reduceIte]; rw [hdiv,
      pow_mul (-1 : ℝ) 2 k]; norm_num; ring
  · -- `m = 2 * k + 1`: `m + 1 = 2 * (k + 1)` (even derivative -> -sin * sin -> +cos)
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have hcast : (∑ i : Fin (2 * k + 1 + 1), f i * Real.cos (f i * u) *
          ∏ j ∈ Finset.univ.erase i, Real.sin (f j * u)) =
        ∑ i : Fin (2 * (k + 1)), f (Fin.cast h2k.symm i) *
          Real.cos (f (Fin.cast h2k.symm i) * u) *
          ∏ j ∈ Finset.univ.erase i, Real.sin (f (Fin.cast h2k.symm j) * u) := by
      refine Fintype.sum_equiv (finCongr h2k) _ _ fun i => ?_
      have hi : Fin.cast h2k.symm (finCongr h2k i) = i := by simp
      rw [hi]; congr 1
    rw [hcast, prod_sin_deriv_even_eq (k + 1) (fun j => f (Fin.cast h2k.symm j)) u,
      mul_assoc, Finset.sum_mul]
    have hsin_sin : ∀ a : ℝ, Real.sin (a * u) * Real.sin (fs * u) =
        -(1 / 2 : ℝ) * ∑ b : Bool, boolSign b * Real.cos ((a + boolSign b * fs) * u) := fun a => by
      rw [Fintype.sum_bool]
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      rw [show (a + fs) * u = a * u + fs * u by ring,
        show (a + -fs) * u = a * u - fs * u by ring,
        Real.cos_add, Real.cos_sub]; ring
    have hreidx : (∑ ε : Fin (2 * (k + 1)) → Bool,
          (∏ j : Fin (2 * (k + 1)), boolSign (ε j)) *
            (∑ j : Fin (2 * (k + 1)), boolSign (ε j) * f (Fin.cast h2k.symm j)) *
            Real.sin ((∑ j : Fin (2 * (k + 1)), boolSign (ε j) * f (Fin.cast h2k.symm j)) * u) *
            Real.sin (fs * u)) =
        -(1 / 2 : ℝ) * ∑ σ : (Fin (2 * k + 1 + 1) → Bool) × Bool,
          (∏ j : Fin (2 * k + 1 + 1), boolSign (σ.1 j)) * boolSign σ.2 *
            (∑ j : Fin (2 * k + 1 + 1), boolSign (σ.1 j) * f j) *
            Real.cos (evanFreqSum f fs σ * u) := by
      let eε : (Fin (2 * (k + 1)) → Bool) ≃ (Fin (2 * k + 1 + 1) → Bool) :=
        Equiv.arrowCongr (finCongr h2k.symm) (Equiv.refl Bool)
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Fintype.sum_equiv eε _ _ fun ε => ?_
      have hp : (∏ j : Fin (2 * (k + 1)), boolSign (ε j)) =
          ∏ j : Fin (2 * k + 1 + 1), boolSign (eε ε j) :=
        Fintype.prod_equiv (finCongr h2k.symm) _ _ fun _ => rfl
      have hs : (∑ j : Fin (2 * (k + 1)), boolSign (ε j) * f (Fin.cast h2k.symm j)) =
          ∑ j : Fin (2 * k + 1 + 1), boolSign (eε ε j) * f j :=
        Fintype.sum_equiv (finCongr h2k.symm) _ _ fun _ => rfl
      rw [hp, hs, mul_assoc, hsin_sin, ← mul_assoc, mul_comm _ (-(1 / 2 : ℝ)), mul_assoc,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [evanFreqSum]; ring
    rw [hreidx, ← mul_assoc, Finset.mul_sum, evan_sum_split_res]
    have hcoeff : ∀ σ : (Fin (2 * k + 1 + 1) → Bool) × Bool,
        (-((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * (k + 1))) * -(1 / 2 : ℝ)) *
          ((∏ j : Fin (2 * k + 1 + 1), boolSign (σ.1 j)) * boolSign σ.2 *
            (∑ j : Fin (2 * k + 1 + 1), boolSign (σ.1 j) * f j)) =
        evanDerivCoeff f σ := fun σ => by
      unfold evanDerivCoeff evanProdSign
      simp only [hmod, ↓reduceIte]; rw [hdiv, ← h2k, pow_succ (2 : ℝ) (2 * k + 1 + 1)]; ring
    have hr1 : evanFreqSum f fs (fun _ => false, true) = R := by
      unfold evanFreqSum; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        one_mul, Finset.sum_neg_distrib]; dsimp only [fs]; ring
    have hr2 : evanFreqSum f fs (fun _ => true, false) = -R := by
      unfold evanFreqSum; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        one_mul]; dsimp only [fs]; ring
    have hs1 : (∏ j : Fin (2 * k + 1 + 1), boolSign false) * boolSign true *
        (∑ j : Fin (2 * k + 1 + 1), boolSign false * f j) = -(∑ j : Fin (2 * k + 1 + 1), f j) := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_one, neg_one_mul, Finset.sum_neg_distrib]
      rw [show (-1 : ℝ) ^ (2 * k + 1 + 1) =
        ((-1 : ℝ) ^ 2) ^ (k + 1) by rw [← pow_mul, ← h2k]]; norm_num
    have hs2 : (∏ j : Fin (2 * k + 1 + 1), boolSign true) * boolSign false *
        (∑ j : Fin (2 * k + 1 + 1), boolSign true * f j) = -(∑ j : Fin (2 * k + 1 + 1), f j) := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul,
        neg_one_mul]
    simp only [decide_eq_false hmod, Bool.not_false, evanTrig, ↓reduceIte]
    have hsum_congr : (∑ σ ∈ Finset.univ.filter (evanIsNonRes (2 * k + 1)),
          (-((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * (k + 1))) * -(1 / 2 : ℝ)) *
            ((∏ j : Fin (2 * k + 1 + 1), boolSign (σ.1 j)) * boolSign σ.2 *
              (∑ j : Fin (2 * k + 1 + 1), boolSign (σ.1 j) * f j) *
              Real.cos (evanFreqSum f fs σ * u))) =
        ∑ σ ∈ Finset.univ.filter (evanIsNonRes (2 * k + 1)),
          evanDerivCoeff f σ * Real.cos (evanFreqSum f fs σ * u) :=
      Finset.sum_congr rfl fun σ _ => by rw [← mul_assoc, hcoeff σ]
    rw [hsum_congr, hr1, hr2, hs1, hs2, neg_mul R u, Real.cos_neg]
    congr 1; unfold evanProdSign; simp only [hmod, ↓reduceIte]; rw [hdiv, ← h2k,
      pow_succ (-1 : ℝ) (2 * k),
      pow_mul (-1 : ℝ) 2 k]; norm_num; ring

/-- Raw Laplace–trigonometric moment on `Q_L` for any transverse parities `(c₁, c₂) : Bool × Bool`
and frequencies `(P, Q, n_lap) : ℕ × ℕ × ℕ` (including `P = 0` or `Q = 0`). -/
noncomputable def evanRawMom (L : ℝ) (W : R3 → ℝ) (c₁ c₂ : Bool) (P Q n_lap : ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
    evanTrig c₁ (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    evanTrig c₂ (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)

/-- Bridge from `evanRawMom` bounds to `mixBasisCoeff L ![false, c₁, c₂] W ![m₀, p, q]`
for ALL 4 transverse parities `(c₁, c₂)` and ALL modes `(m₀, p, q)` (including `p = 0` or `q =
  0`)! -/
lemma abs_mixBasisCoeff_le_of_evanRawMom {L M_W η : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hη : 0 ≤ η)
    (c₁ c₂ : Bool) {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    {m₀ p q K : ℕ} (hK : 2 ≤ K)
    (hmom : ∀ n : ℕ, n ≤ K →
      |evanRawMom L W c₁ c₂ (if c₁ then p else p + 1) (if c₂ then q else q + 1) n| ≤
        η * Real.exp (((n : ℝ) + 2) * L)) :
    |mixBasisCoeff L ![false, c₁, c₂] W ![m₀, p, q]| ≤
      M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
        (2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + (Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2) / (K : ℝ) +
      (2 / L) * η * Real.sqrt (2 / L) * Real.exp (2 * L) *
        ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K := by
  have hlap := abs_mixBasisCoeff_le_of_laplace_moments hL hMW (by positivity : 0 ≤ (2 / L) * η)
    c₁ c₂ hW hW_b m₀ p q K hK fun n hn => by
    set P : ℕ := if c₁ then p else p + 1
    set Q : ℕ := if c₂ then q else q + 1
    set w1 : ℝ := if c₁ then neuWeight p else 2
    set w2 : ℝ := if c₂ then neuWeight q else 2
    have hw1_le : w1 ≤ 2 := by dsimp only [w1]; cases c₁ <;> simp [neuWeight_le_two]
    have hw2_le : w2 ≤ 2 := by dsimp only [w2]; cases c₂ <;> simp [neuWeight_le_two]
    have hw1_nn : 0 ≤ w1 := by dsimp only [w1]; cases c₁ <;> simp [(neuWeight_pos p).le]
    have hw2_nn : 0 ≤ w2 := by dsimp only [w2]; cases c₂ <;> simp [(neuWeight_pos q).le]
    have heq : (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          mixBasis1D L c₁ p (x 1) * mixBasis1D L c₂ q (x 2)) =
        (Real.sqrt (w1 / L) * Real.sqrt (w2 / L)) * evanRawMom L W c₁ c₂ P Q n := by
      unfold evanRawMom; rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have h1 : mixBasis1D L c₁ p (x 1) =
          Real.sqrt (w1 / L) * evanTrig c₁ (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) := by
        dsimp only [w1, P]; cases c₁ <;>
          simp [mixBasis1D, dirSine1D, neuCos1D, evanTrig]
      have h2 : mixBasis1D L c₂ q (x 2) =
          Real.sqrt (w2 / L) * evanTrig c₂ (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
        dsimp only [w2, Q]; cases c₂ <;>
          simp [mixBasis1D, dirSine1D, neuCos1D, evanTrig]
      dsimp only; rw [h1, h2]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have hsc_le : Real.sqrt (w1 / L) * Real.sqrt (w2 / L) ≤ 2 / L := by
      calc Real.sqrt (w1 / L) * Real.sqrt (w2 / L)
          ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hw1_le hL.le))
              (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hw2_le hL.le))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 / L := Real.mul_self_sqrt (by positivity)
    exact (mul_le_mul hsc_le (hmom n hn) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact hlap.trans_eq (by ring)

/-- Quantitative `C¹` bound on any single transverse trigonometric integral
`|∫ W(x) e^{r (x₀ + L/2)} evanTrig c₁ (Ω₁ (x₁ + L/2)) evanTrig c₂ (Ω₂ (x₂ + L/2))|`
when `|Ω₁| ≥ Ω_min > 0` or `|Ω₂| ≥ Ω_min > 0` (via 1D IBP in the fast coordinate). -/
private lemma abs_evan_spurious_trig_le_C1 {L M_W M_dW r Ω₁ Ω₂ Ω_min : ℝ}
    (hL : 0 < L) (hMW : 0 ≤ M_W) (hMdW : 0 ≤ M_dW) (hr : 0 ≤ r) (hΩm : 0 < Ω_min)
    {W : R3 → ℝ} (hW : ContDiff ℝ 1 W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hdW_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j W x| ≤ M_dW)
    (c₁ c₂ : Bool) (hfast : Ω_min ≤ |Ω₁| ∨ Ω_min ≤ |Ω₂|) :
    |∫ x in boxSetND b3 L, W x * Real.exp (r * (x 0 + L / 2)) *
        evanTrig c₁ (Ω₁ * (x 1 + L / 2)) * evanTrig c₂ (Ω₂ * (x 2 + L / 2))| ≤
      L ^ 2 * Real.exp (r * L) * (2 * M_W + L * M_dW) / Ω_min := by
  have hexp_b : ∀ x ∈ closedBox3 L, |Real.exp (r * (x 0 + L / 2))| ≤ Real.exp (r * L) :=
    fun x hx => by
    rw [abs_of_pos (Real.exp_pos _)]
    have hx0 := dfh_mem_closedBox3_coord hx 0
    exact Real.exp_le_exp.mpr (by nlinarith only [hr, hx0.2])
  have haux : ∀ (j : Fin 3) (c_fast : Bool) (Ω_fast : ℝ) (H : R3 → ℝ),
      Ω_min ≤ |Ω_fast| → Continuous H →
      (∀ x ∈ closedBox3 L, |H x| ≤ Real.exp (r * L)) →
      (∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 j t y) = H (boxPoint b3 j 0 y)) →
      |∫ x in boxSetND b3 L, W x * H x * evanTrig c_fast (Ω_fast * (x j + L / 2))| ≤
        L ^ 2 * Real.exp (r * L) * (2 * M_W + L * M_dW) / Ω_min := by
    intro j c_fast Ω_fast H hΩf hH_c hH_b hH_ind
    have hΩf_pos : 0 < |Ω_fast| := lt_of_lt_of_le hΩm hΩf
    have hraw : |∫ x in boxSetND b3 L, W x * H x * evanTrig c_fast (Ω_fast * (x j + L / 2))| ≤
        L ^ 2 * Real.exp (r * L) * (2 * M_W + L * M_dW) / |Ω_fast| := by
      cases c_fast
      · simpa only [evanTrig, Bool.false_eq_true, ↓reduceIte, add_zero] using
          abs_boxIntegral_mul_sin_coord_le (G := W) (H := H) (M_G := M_W) (M_dG := M_dW)
            (M_H := Real.exp (r * L)) (Ω := Ω_fast) (φ := 0) hL hMW hMdW (Real.exp_pos _).le
            (abs_pos.mp hΩf_pos) j hW hH_c hH_ind hH_b hW_b (hdW_b j)
      · simpa only [evanTrig, ↓reduceIte, add_zero] using
          abs_boxIntegral_mul_cos_coord_le (G := W) (H := H) (M_G := M_W) (M_dG := M_dW)
            (M_H := Real.exp (r * L)) (Ω := Ω_fast) (φ := 0) hL hMW hMdW (Real.exp_pos _).le
            (abs_pos.mp hΩf_pos) j hW hH_c hH_ind hH_b hW_b (hdW_b j)
    exact hraw.trans (div_le_div_of_nonneg_left (by positivity) hΩm hΩf)
  rcases hfast with h1 | h2
  · let H : R3 → ℝ := fun x => Real.exp (r * (x 0 + L / 2)) * evanTrig c₂ (Ω₂ * (x 2 + L / 2))
    have hpt : ∀ x : R3, W x * Real.exp (r * (x 0 + L / 2)) *
        evanTrig c₁ (Ω₁ * (x 1 + L / 2)) * evanTrig c₂ (Ω₂ * (x 2 + L / 2)) =
        W x * H x * evanTrig c₁ (Ω₁ * (x 1 + L / 2)) := fun x => by dsimp only [H]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    refine haux 1 c₁ Ω₁ H h1 ?_ ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
        ((continuous_evanTrig c₂).comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)))
    · intro x hx; dsimp only [H]; rw [abs_mul]
      exact (mul_le_mul (hexp_b x hx) (abs_evanTrig_le_one c₂ _) (abs_nonneg _)
        (Real.exp_pos _).le).trans_eq (mul_one _)
    · intro y t; dsimp only [H]
      have h0 : boxPoint b3 1 t y 0 = boxPoint b3 1 0 y 0 := by
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (by decide : (0 : Fin 3) ≠ 1)
        rw [← hk, ← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove, boxPoint_inner_succAbove]
      have h2' : boxPoint b3 1 t y 2 = boxPoint b3 1 0 y 2 := by
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (by decide : (2 : Fin 3) ≠ 1)
        rw [← hk, ← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove, boxPoint_inner_succAbove]
      rw [h0, h2']
  · let H : R3 → ℝ := fun x => Real.exp (r * (x 0 + L / 2)) * evanTrig c₁ (Ω₁ * (x 1 + L / 2))
    have hpt : ∀ x : R3, W x * Real.exp (r * (x 0 + L / 2)) *
        evanTrig c₁ (Ω₁ * (x 1 + L / 2)) * evanTrig c₂ (Ω₂ * (x 2 + L / 2)) =
        W x * H x * evanTrig c₂ (Ω₂ * (x 2 + L / 2)) := fun x => by dsimp only [H]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    refine haux 2 c₂ Ω₂ H h2 ?_ ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
        ((continuous_evanTrig c₁).comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)))
    · intro x hx; dsimp only [H]; rw [abs_mul]
      exact (mul_le_mul (hexp_b x hx) (abs_evanTrig_le_one c₁ _) (abs_nonneg _)
        (Real.exp_pos _).le).trans_eq (mul_one _)
    · intro y t; dsimp only [H]
      have h0 : boxPoint b3 2 t y 0 = boxPoint b3 2 0 y 0 := by
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (by decide : (0 : Fin 3) ≠ 2)
        rw [← hk, ← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove, boxPoint_inner_succAbove]
      have h1' : boxPoint b3 2 t y 1 = boxPoint b3 2 0 y 1 := by
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (by decide : (1 : Fin 3) ≠ 2)
        rw [← hk, ← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove, boxPoint_inner_succAbove]
      rw [h0, h1']

/-- Helper: raw integral bound `|∫ W(x) * evanTrig c₁ (...) * evanTrig c₂ (...) * K(x₀)| ≤
  M_W * L² * ∫ |K|`
for replacing the axial evanescent kernel by `exp((1 + n_lap) * (x 0 + L / 2))`. -/
private lemma abs_boxIntegral_axial_kernel_diff_le {L M_W E_ax : ℝ}
    (hL : 0 < L) (hMW : 0 ≤ M_W)
    {W H_tr : R3 → ℝ} {K : ℝ → ℝ}
    (hW_c : Continuous W) (hH_c : Continuous H_tr) (hK_c : Continuous K)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hH_b : ∀ x ∈ closedBox3 L, |H_tr x| ≤ 1)
    (hK_int : ∫ t in (-L / 2)..(L / 2), |K t| ≤ E_ax) :
    |∫ x in boxSetND b3 L, W x * K (x 0) * H_tr x| ≤ M_W * L ^ 2 * E_ax := by
  have hc : Continuous (fun x : R3 => W x * K (x 0) * H_tr x) :=
    (hW_c.mul (hK_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul hH_c
  refine abs_integral_le_integral_abs.trans ?_
  have hc_maj : Continuous (fun x : R3 => M_W * |K (x 0)| * 1 * 1) :=
    ((continuous_const.mul (hK_c.abs.comp (EuclideanSpace.proj (𝕜 :=
      ℝ) (0 : Fin 3)).continuous)).mul
      continuous_const).mul continuous_const
  have hmono := MeasureTheory.setIntegral_mono_on
    (integrableOn_boxSetND_of_continuousR b3 L hc).abs
    (integrableOn_boxSetND_of_continuousR b3 L hc_maj)
    (measurableSet_boxSetND b3 L) fun x hx => by
      have hxcl := dfh_boxSetND_subset_closedBox3 hx
      rw [abs_mul, abs_mul, mul_one, mul_one]
      have h1 : |W x| * |K (x 0)| * |H_tr x| ≤ (M_W * |K (x 0)|) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hW_b x hxcl) (abs_nonneg _))
          (hH_b x hxcl) (abs_nonneg _) (by positivity)
      linarith only [h1]
  refine hmono.trans ?_
  have hsep : (∫ x in boxSetND b3 L, M_W * |K (x 0)| * 1 * 1) =
      (∫ t in (-L / 2)..(L / 2), M_W * |K t|) *
      (∫ _t in (-L / 2)..(L / 2), (1 : ℝ)) *
      (∫ _t in (-L / 2)..(L / 2), (1 : ℝ)) := by
    have hpt : ∀ x : R3, M_W * |K (x 0)| * 1 * 1 = (M_W * |K (x 0)|) * 1 * 1 := fun _ => by ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    exact boxIntegral_sep3 hL (f0 := fun t => M_W * |K t|) (f1 := fun _ => 1) (f2 := fun _ => 1)
  rw [hsep, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hLlen : (L / 2 - -L / 2) * (1 : ℝ) = L := by ring
  rw [hLlen]
  have h2 := mul_le_mul_of_nonneg_left hK_int (by positivity : 0 ≤ M_W * L ^ 2)
  linarith only [h2, show M_W * (∫ t in (-L / 2)..(L / 2), |K t|) * L * L =
    M_W * L ^ 2 * (∫ t in (-L / 2)..(L / 2), |K t|) by ring]

/-- **Universal Single-Direction Normalized Multilinear Evanescent Decomposition:**
For ANY `dir : Fin 3`, ANY `m ≥ 1`, ANY `V : Fin 3 → R3 → ℝ` (`Continuous`) and `Q_r : R3 → ℝ`
(`Continuous`), writes the normalized rotated-pair multilinear evanescent integral
`2^{m+2} * (L/2)^{m+2} * 2^{2m+2} * e^{-γs L} * I_evan`
as the sum of:
- `(m+1) γ₁ * I_0` (`V₀` with axial `cosh·sinh^m·sinh` kernel and `prod_x1 * prod_x2`),
- `(π / L) * I_1` (`V₁` with axial `sinh^{m+1}·sinh` kernel and `deriv_x1 * prod_x2`),
- `(π / L) * I_2` (`V₂` with axial `sinh^{m+1}·sinh` kernel and `prod_x1 * deriv_x2`),
- `I_Q` (`Q_r` with axial `sinh^{m+1}·sinh` kernel and `prod_x1 * prod_x2`). -/
private lemma evanRot_multilinear_exact_split (dir : Fin 3) {L k : ℝ} (hL : 0 < L)
    {m N D P Q : ℕ}
    (hA_ge1 : ∀ i : Fin (m + 1), 1 ≤ evanRotA dir m N D i)
    (hB_ge1 : ∀ i : Fin (m + 1), 1 ≤ evanRotB dir m N D i)
    (hAs_ge1 : 1 ≤ evanRotAs dir m N D P) (hBs_ge1 : 1 ≤ evanRotBs dir m N D Q)
    (hγ_eq : ∀ i : Fin (m + 1),
      wgEvanFreq L k (evanRotA dir m N D i - 1) (evanRotB dir m N D i - 1) =
        wgEvanFreq L k (evanRotA dir m N D ⟨0, Nat.succ_pos m⟩ - 1)
          (evanRotB dir m N D ⟨0, Nat.succ_pos m⟩ - 1))
    {V : Fin 3 → R3 → ℝ} {Q_r : R3 → ℝ}
    (hV_c : ∀ d : Fin 3, Continuous (V d)) (hQ_c : Continuous Q_r) :
    let A := evanRotA dir m N D
    let B := evanRotB dir m N D
    let As := evanRotAs dir m N D P
    let Bs := evanRotBs dir m N D Q
    let γ₁ := wgEvanFreq L k (A ⟨0, Nat.succ_pos m⟩ - 1) (B ⟨0, Nat.succ_pos m⟩ - 1)
    let γs := wgEvanFreq L k (As - 1) (Bs - 1)
    let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A i - 1) (B i - 1)
    let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
    let P1 : R3 → ℝ := fun x =>
      (∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
        Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)
    let P2 : R3 → ℝ := fun x =>
      (∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)
    let D1 : R3 → ℝ := fun x =>
      (∑ i : Fin (m + 1), (A i : ℝ) * Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
        Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)
    let D2 : R3 → ℝ := fun x =>
      (∑ i : Fin (m + 1), (B i : ℝ) * Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)
    let Kc : ℝ → ℝ := fun t => (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
      (Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
        Real.sinh (γs * (L / 2 - t)))
    let Ks : ℝ → ℝ := fun t => (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
      (Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t)))
    ((2 : ℝ) ^ (m + 2) * (L / 2) ^ (m + 2) * Real.exp (-γs * L)) *
      (∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1),
          (∏ j ∈ Finset.univ.erase i, gs j x) *
            (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
              V 2 x * gradR3 (gs i) x 2)) +
          Q_r x * ∏ j : Fin (m + 1), gs j x)) =
      (((m : ℝ) + 1) * γ₁) * (∫ x in boxSetND b3 L, V 0 x * Kc (x 0) * (P1 x * P2 x)) +
      (Real.pi / L) * (∫ x in boxSetND b3 L, V 1 x * Ks (x 0) * (D1 x * P2 x)) +
      (Real.pi / L) * (∫ x in boxSetND b3 L, V 2 x * Ks (x 0) * (P1 x * D2 x)) +
      (∫ x in boxSetND b3 L, Q_r x * Ks (x 0) * (P1 x * P2 x)) := by
  intro A B As Bs γ₁ γs gs h P1 P2 D1 D2 Kc Ks
  -- First rewrite `gs i x` and `gradR3 (gs i) x d` cleanly in terms of `A i`, `B i`, `γ₁`!
  have hAi_c : ∀ i : Fin (m + 1), ((A i - 1 : ℕ) : ℝ) + 1 = (A i : ℝ) := fun i => by
    rw [Nat.cast_sub (hA_ge1 i)]; push_cast; ring
  have hBi_c : ∀ i : Fin (m + 1), ((B i - 1 : ℕ) : ℝ) + 1 = (B i : ℝ) := fun i => by
    rw [Nat.cast_sub (hB_ge1 i)]; push_cast; ring
  have hAs_c : ((As - 1 : ℕ) : ℝ) + 1 = (As : ℝ) := by
    rw [Nat.cast_sub hAs_ge1]; push_cast; ring
  have hBs_c : ((Bs - 1 : ℕ) : ℝ) + 1 = (Bs : ℝ) := by
    rw [Nat.cast_sub hBs_ge1]; push_cast; ring
  have hsc_prod : (L / 2) ^ (m + 2) * (Real.sqrt (2 / L) ^ (2 * (m + 2))) = 1 := by
    rw [pow_mul, Real.sq_sqrt (by positivity), ← mul_pow,
      show (L / 2) * (2 / L) = 1 by field_simp [hL.ne'], one_pow]
  have hpt : ∀ x : R3,
      ((2 : ℝ) ^ (m + 2) * (L / 2) ^ (m + 2) * Real.exp (-γs * L)) *
        (h x *
          ((∑ i : Fin (m + 1),
            (∏ j ∈ Finset.univ.erase i, gs j x) *
              (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
                V 2 x * gradR3 (gs i) x 2)) +
            Q_r x * ∏ j : Fin (m + 1), gs j x)) =
      ((((m : ℝ) + 1) * γ₁) * (V 0 x * Kc (x 0) * (P1 x * P2 x)) +
       (Real.pi / L) * (V 1 x * Ks (x 0) * (D1 x * P2 x)) +
       (Real.pi / L) * (V 2 x * Ks (x 0) * (P1 x * D2 x))) +
       (Q_r x * Ks (x 0) * (P1 x * P2 x)) := by
    intro x
    have hg_val : ∀ i : Fin (m + 1), gs i x =
        Real.sqrt (2 / L) ^ 2 * Real.sinh (γ₁ * (x 0 + L / 2)) *
          Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) := fun i => by
      dsimp only [gs]; unfold topFaceHelmEvan dirSine1D
      rw [hγ_eq i, hAi_c i, hBi_c i]; ring
    have hh_val : h x =
        Real.sqrt (2 / L) ^ 2 * Real.sinh (γs * (L / 2 - x 0)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) := by
      dsimp only [h]; unfold botFaceHelmEvan dirSine1D; rw [hAs_c, hBs_c]; ring
    have hg0 : ∀ i : Fin (m + 1), gradR3 (gs i) x 0 =
        Real.sqrt (2 / L) ^ 2 * (γ₁ * Real.cosh (γ₁ * (x 0 + L / 2))) *
          Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) := fun i => by
      dsimp only [gs]; rw [gradR3_topFaceHelmEvan_apply L k (A i - 1) (B i - 1) x 0]
      unfold dirSine1D; rw [hγ_eq i, hAi_c i, hBi_c i]; ring
    have hg1 : ∀ i : Fin (m + 1), gradR3 (gs i) x 1 =
        Real.sqrt (2 / L) ^ 2 * Real.sinh (γ₁ * (x 0 + L / 2)) *
          ((Real.pi * (A i : ℝ) / L) * Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) := fun i => by
      dsimp only [gs]; rw [gradR3_topFaceHelmEvan_apply L k (A i - 1) (B i - 1) x 1]
      unfold dirSine1D; rw [hγ_eq i, hAi_c i, hBi_c i]; ring
    have hg2 : ∀ i : Fin (m + 1), gradR3 (gs i) x 2 =
        Real.sqrt (2 / L) ^ 2 * Real.sinh (γ₁ * (x 0 + L / 2)) *
          Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
          ((Real.pi * (B i : ℝ) / L) * Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) :=
            fun i => by
      dsimp only [gs]; rw [gradR3_topFaceHelmEvan_apply L k (A i - 1) (B i - 1) x 2]
      unfold dirSine1D; rw [hγ_eq i, hAi_c i, hBi_c i]; ring
    have hprod_g : (∏ j : Fin (m + 1), gs j x) =
        Real.sqrt (2 / L) ^ (2 * (m + 1)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ (m + 1) *
          (∏ j : Fin (m + 1), Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
          (∏ j : Fin (m + 1), Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) := by
      simp_rw [hg_val, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul]
    have hprod_er : ∀ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) =
        Real.sqrt (2 / L) ^ (2 * m) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m *
          (∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
          (∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) :=
            fun i => by
      have hcard : (Finset.univ.erase i : Finset (Fin (m + 1))).card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
      simp_rw [hg_val, Finset.prod_mul_distrib, Finset.prod_const, hcard, ← pow_mul]
    have hmul_er_A : ∀ i : Fin (m + 1),
        (∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) =
        ∏ j : Fin (m + 1), Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L) := fun i => by
      rw [mul_comm]
      exact Finset.mul_prod_erase Finset.univ
        (fun j => Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) (Finset.mem_univ i)
    have hmul_er_B : ∀ i : Fin (m + 1),
        (∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) =
        ∏ j : Fin (m + 1), Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L) := fun i => by
      rw [mul_comm]
      exact Finset.mul_prod_erase Finset.univ
        (fun j => Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) (Finset.mem_univ i)
    have hsum_d0 : (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) * gradR3 (gs i) x 0) =
        ((m : ℝ) + 1) * γ₁ * Real.sqrt (2 / L) ^ (2 * (m + 1)) *
          (Real.cosh (γ₁ * (x 0 + L / 2)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) *
          (∏ j : Fin (m + 1), Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
          (∏ j : Fin (m + 1), Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) := by
      have hterm : ∀ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) * gradR3 (gs i) x 0 =
          γ₁ * Real.sqrt (2 / L) ^ (2 * (m + 1)) *
            (Real.cosh (γ₁ * (x 0 + L / 2)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) *
            (∏ j : Fin (m + 1), Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
            (∏ j : Fin (m + 1), Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) := fun i => by
        rw [hprod_er i, hg0 i, ← hmul_er_A i, ← hmul_er_B i]
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hsum_d1 : (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) * gradR3 (gs i) x 1) =
        (Real.pi / L) * Real.sqrt (2 / L) ^ (2 * (m + 1)) *
          Real.sinh (γ₁ * (x 0 + L / 2)) ^ (m + 1) *
          (∑ i : Fin (m + 1), (A i : ℝ) * Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
            ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
          (∏ j : Fin (m + 1), Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hprod_er i, hg1 i, ← hmul_er_B i]
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_succ]; ring
    have hsum_d2 : (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) * gradR3 (gs i) x 2) =
        (Real.pi / L) * Real.sqrt (2 / L) ^ (2 * (m + 1)) *
          Real.sinh (γ₁ * (x 0 + L / 2)) ^ (m + 1) *
          (∏ j : Fin (m + 1), Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
          (∑ i : Fin (m + 1), (B i : ℝ) * Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
            ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hprod_er i, hg2 i, ← hmul_er_A i]
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_succ]; ring
    have hsum_split : (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
          (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
            V 2 x * gradR3 (gs i) x 2)) =
        V 0 x * (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) * gradR3 (gs i) x 0) +
        V 1 x * (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) * gradR3 (gs i) x 1) +
        V 2 x * (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) * gradR3 (gs i) x 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_split, hsum_d0, hsum_d1, hsum_d2, hprod_g, hh_val]
    have hpow : Real.sqrt (2 / L) ^ 2 * Real.sqrt (2 / L) ^ (2 * (m + 1)) =
        Real.sqrt (2 / L) ^ (2 * (m + 2)) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [Kc, Ks, P1, P2, D1, D2]
    have hfactor : ∀ c : ℝ, (L / 2) ^ (m + 2) * (Real.sqrt (2 / L) ^ 2 *
        Real.sqrt (2 / L) ^ (2 * (m + 1))) * c = c := fun c => by
      rw [hpow, hsc_prod, one_mul]
    calc _ = (L / 2) ^ (m + 2) * (Real.sqrt (2 / L) ^ 2 * Real.sqrt (2 / L) ^ (2 * (m + 1))) *
          ((((m : ℝ) + 1) * γ₁) * (V 0 x * ((2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
              (Real.cosh (γ₁ * (x 0 + L / 2)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m *
                Real.sinh (γs * (L / 2 - x 0)))) *
            ((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
              Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
             ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
              Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) +
           (Real.pi / L) * (V 1 x * ((2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
              (Real.sinh (γ₁ * (x 0 + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - x 0)))) *
            (((∑ i : Fin (m + 1), (A i : ℝ) * Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
                ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
              Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
             ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
              Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) +
           (Real.pi / L) * (V 2 x * ((2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
              (Real.sinh (γ₁ * (x 0 + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - x 0)))) *
            (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
              Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
             ((∑ i : Fin (m + 1), (B i : ℝ) * Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
                ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) *
              Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) +
           Q_r x * ((2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
              (Real.sinh (γ₁ * (x 0 + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - x 0)))) *
            (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
              Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
             ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
              Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) := by ring
      _ = _ := hfactor _
  have hKc_c : Continuous (fun x : R3 => Kc (x 0)) :=
    continuous_const.mul
      (((Real.continuous_cosh.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
        ((Real.continuous_sinh.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).pow m)).mul
        (Real.continuous_sinh.comp (continuous_const.mul
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
  have hKs_c : Continuous (fun x : R3 => Ks (x 0)) :=
    continuous_const.mul
      (((Real.continuous_sinh.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).pow
            (m + 1)).mul
        (Real.continuous_sinh.comp (continuous_const.mul
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
  have hP1_c : Continuous P1 :=
    (continuous_finsetProd Finset.univ fun i _ => Real.continuous_sin.comp
      ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
    (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hP2_c : Continuous P2 :=
    (continuous_finsetProd Finset.univ fun i _ => Real.continuous_sin.comp
      ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
    (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hD1_c : Continuous D1 :=
    (dfc_continuous_finset_sum Finset.univ fun i _ =>
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul
      (continuous_finsetProd _ fun j _ => Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul
    (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hD2_c : Continuous D2 :=
    (dfc_continuous_finset_sum Finset.univ fun i _ =>
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul
      (continuous_finsetProd _ fun j _ => Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul
    (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hi0 : IntegrableOn
      (fun x : R3 => (((m : ℝ) + 1) * γ₁) * (V 0 x * Kc (x 0) * (P1 x * P2 x)))
      (boxSetND b3 L) volume :=
    (integrableOn_boxSetND_of_continuousR b3 L
      (((hV_c 0).mul hKc_c).mul (hP1_c.mul hP2_c))).const_mul (((m : ℝ) + 1) * γ₁)
  have hi1 : IntegrableOn
      (fun x : R3 => (Real.pi / L) * (V 1 x * Ks (x 0) * (D1 x * P2 x)))
      (boxSetND b3 L) volume :=
    (integrableOn_boxSetND_of_continuousR b3 L
      (((hV_c 1).mul hKs_c).mul (hD1_c.mul hP2_c))).const_mul (Real.pi / L)
  have hi2 : IntegrableOn
      (fun x : R3 => (Real.pi / L) * (V 2 x * Ks (x 0) * (P1 x * D2 x)))
      (boxSetND b3 L) volume :=
    (integrableOn_boxSetND_of_continuousR b3 L
      (((hV_c 2).mul hKs_c).mul (hP1_c.mul hD2_c))).const_mul (Real.pi / L)
  have hiQ : IntegrableOn (fun x : R3 => Q_r x * Ks (x 0) * (P1 x * P2 x))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L ((hQ_c.mul hKs_c).mul (hP1_c.mul hP2_c))
  have h12 : IntegrableOn (fun x => (((m : ℝ) + 1) * γ₁) * (V 0 x * Kc (x 0) * (P1 x * P2 x)) +
      (Real.pi / L) * (V 1 x * Ks (x 0) * (D1 x * P2 x))) (boxSetND b3 L) volume := hi0.add hi1
  have h123 : IntegrableOn (fun x => (((m : ℝ) + 1) * γ₁) * (V 0 x * Kc (x 0) * (P1 x * P2 x)) +
      (Real.pi / L) * (V 1 x * Ks (x 0) * (D1 x * P2 x)) +
      (Real.pi / L) * (V 2 x * Ks (x 0) * (P1 x * D2 x))) (boxSetND b3 L) volume := h12.add hi2
  rw [← integral_const_mul, MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add h123 hiQ, integral_add h12 hi2, integral_add hi0 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul]
/-- Unified helper: expands a double trigonometric product `(res1 + ∑ spur1) * (res2 + ∑ spur2)`
integrated against `W x * exp((1 + n_lap) * (x 0 + L / 2))` and bounds the total spurious sum!
Handles BOTH `C¹` quantitative IBP decay (`O(1/N)`) AND `C⁰` Riemann–Lebesgue decay (`≤ ε`)
by taking a single uniform bound `E_sp` on every spurious `(σ₁, σ₂)` integral! -/
private lemma evanRot_double_decomp_integral_err {L : ℝ} (_hL : 0 < L)
    {m : ℕ} {c₁ c₂ : Bool} {r₁ r₂ : ℝ} {f₁ f₂ : Fin (m + 1) → ℝ} {R₁ R₂ : ℝ}
    {cS₁ cS₂ : ((Fin (m + 1) → Bool) × Bool) → ℝ} {M₁ M₂ E_sp : ℝ}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hEsp : 0 ≤ E_sp)
    {W : R3 → ℝ} (hW_c : Continuous W) (n_lap : ℕ)
    {T₁ T₂ : ℝ → ℝ}
    (hT1_c : Continuous T₁) (hT2_c : Continuous T₂)
    (hT1_eq : ∀ u : ℝ, T₁ u = r₁ * evanTrig c₁ (R₁ * u) +
      ∑ σ ∈ Finset.univ.filter (evanIsNonRes m),
        cS₁ σ * evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ * u))
    (hT2_eq : ∀ u : ℝ, T₂ u = r₂ * evanTrig c₂ (R₂ * u) +
      ∑ σ ∈ Finset.univ.filter (evanIsNonRes m),
        cS₂ σ * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ * u))
    (hr1_b : |r₁| ≤ M₁) (hr2_b : |r₂| ≤ M₂)
    (hcS1_b : ∀ σ ∈ Finset.univ.filter (evanIsNonRes m), |cS₁ σ| ≤ M₁)
    (hcS2_b : ∀ σ ∈ Finset.univ.filter (evanIsNonRes m), |cS₂ σ| ≤ M₂)
    (hsp1 : ∀ σ ∈ Finset.univ.filter (evanIsNonRes m),
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig c₂ (R₂ * (Real.pi * (x 2 + L / 2) / L))| ≤ E_sp)
    (hsp2 : ∀ σ ∈ Finset.univ.filter (evanIsNonRes m),
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig c₁ (R₁ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ * (Real.pi * (x 2 + L / 2) / L))| ≤ E_sp)
    (hsp12 : ∀ σ₁ ∈ Finset.univ.filter (evanIsNonRes m),
      ∀ σ₂ ∈ Finset.univ.filter (evanIsNonRes m),
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * (Real.pi * (x 2 + L / 2) / L))| ≤
        E_sp) :
    |(∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (T₁ (Real.pi * (x 1 + L / 2) / L) * T₂ (Real.pi * (x 2 + L / 2) / L))) -
      (r₁ * r₂) * (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig c₁ (R₁ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig c₂ (R₂ * (Real.pi * (x 2 + L / 2) / L)))| ≤
      (4 : ℝ) ^ (m + 2) * M₁ * M₂ * E_sp := by
  set S_nr := Finset.univ.filter (evanIsNonRes m)
  set F : R3 → ℝ := fun x => W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2))
  have hF_c : Continuous F := hW_c.mul (Real.continuous_exp.comp
    (continuous_const.mul ((EuclideanSpace.proj (𝕜 :=
      ℝ) (0 : Fin 3)).continuous.add continuous_const)))
  have htr1_c : ∀ ω : ℝ, Continuous (fun x : R3 => evanTrig c₁ (ω * (Real.pi * (x 1 +
    L / 2) / L))) :=
    fun ω => (continuous_evanTrig c₁).comp (continuous_const.mul ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))
  have htr2_c : ∀ ω : ℝ, Continuous (fun x : R3 => evanTrig c₂ (ω * (Real.pi * (x 2 +
    L / 2) / L))) :=
    fun ω => (continuous_evanTrig c₂).comp (continuous_const.mul ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hint_tr : ∀ ω₁ ω₂ : ℝ, IntegrableOn (fun x : R3 => F x *
      evanTrig c₁ (ω₁ * (Real.pi * (x 1 + L / 2) / L)) *
      evanTrig c₂ (ω₂ * (Real.pi * (x 2 + L / 2) / L))) (boxSetND b3 L) volume := fun ω₁ ω₂ =>
    integrableOn_boxSetND_of_continuousR b3 L ((hF_c.mul (htr1_c ω₁)).mul (htr2_c ω₂))
  have hmain_int : IntegrableOn (fun x : R3 => (r₁ * r₂) * (F x *
      evanTrig c₁ (R₁ * (Real.pi * (x 1 + L / 2) / L)) *
      evanTrig c₂ (R₂ * (Real.pi * (x 2 + L / 2) / L)))) (boxSetND b3 L) volume :=
    (hint_tr R₁ R₂).const_mul (r₁ * r₂)
  have hfull_int : IntegrableOn (fun x : R3 => F x *
      (T₁ (Real.pi * (x 1 + L / 2) / L) * T₂ (Real.pi * (x 2 + L / 2) / L)))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L (hF_c.mul
      ((hT1_c.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 :=
            ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L)).mul
       (hT2_c.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 :=
            ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))))
  -- Pointwise difference equals the 3 spurious sums:
  set u1 : R3 → ℝ := fun x => Real.pi * (x 1 + L / 2) / L
  set u2 : R3 → ℝ := fun x => Real.pi * (x 2 + L / 2) / L
  have hdiff_pt : ∀ x : R3,
      F x * (T₁ (u1 x) * T₂ (u2 x)) -
        (r₁ * r₂) * (F x * evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (R₂ * u2 x)) =
      (∑ σ₁ ∈ S_nr, (cS₁ σ₁ * r₂) * (F x *
          evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) * evanTrig c₂ (R₂ * u2 x))) +
      (∑ σ₂ ∈ S_nr, (r₁ * cS₂ σ₂) * (F x *
          evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x))) +
      (∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr, (cS₁ σ₁ * cS₂ σ₂) * (F x *
          evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
          evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x))) := fun x => by
    rw [hT1_eq (u1 x), hT2_eq (u2 x)]
    have hmul : (r₁ * evanTrig c₁ (R₁ * u1 x) +
          ∑ σ₁ ∈ S_nr, cS₁ σ₁ * evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x)) *
        (r₂ * evanTrig c₂ (R₂ * u2 x) +
          ∑ σ₂ ∈ S_nr, cS₂ σ₂ * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)) =
        (r₁ * r₂) * (evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (R₂ * u2 x)) +
        (∑ σ₁ ∈ S_nr, (cS₁ σ₁ * r₂) * (evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
          evanTrig c₂ (R₂ * u2 x))) +
        (∑ σ₂ ∈ S_nr, (r₁ * cS₂ σ₂) * (evanTrig c₁ (R₁ * u1 x) *
          evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x))) +
        (∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr, (cS₁ σ₁ * cS₂ σ₂) *
          (evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
           evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x))) := by
      rw [add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have s1 : (∑ σ₁ ∈ S_nr, cS₁ σ₁ * evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
            (r₂ * evanTrig c₂ (R₂ * u2 x))) =
          ∑ σ₁ ∈ S_nr, (cS₁ σ₁ * r₂) *
            (evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) * evanTrig c₂ (R₂ * u2 x)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have s2 : (∑ σ₂ ∈ S_nr, r₁ * evanTrig c₁ (R₁ * u1 x) *
            (cS₂ σ₂ * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x))) =
          ∑ σ₂ ∈ S_nr, (r₁ * cS₂ σ₂) *
            (evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have s3 : (∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr,
            cS₁ σ₁ * evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
            (cS₂ σ₂ * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x))) =
          ∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr, (cS₁ σ₁ * cS₂ σ₂) *
            (evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
             evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [s1, s2, s3]; ring
    rw [hmul, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have e1 : (∑ σ₁ ∈ S_nr, F x * ((cS₁ σ₁ * r₂) *
          (evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) * evanTrig c₂ (R₂ * u2 x)))) =
        ∑ σ₁ ∈ S_nr, (cS₁ σ₁ * r₂) *
          (F x * evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
            evanTrig c₂ (R₂ * u2 x)) := Finset.sum_congr rfl fun _ _ => by ring
    have e2 : (∑ σ₂ ∈ S_nr, F x * ((r₁ * cS₂ σ₂) *
          (evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)))) =
        ∑ σ₂ ∈ S_nr, (r₁ * cS₂ σ₂) *
          (F x * evanTrig c₁ (R₁ * u1 x) *
            evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have e3 : (∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr, F x * ((cS₁ σ₁ * cS₂ σ₂) *
          (evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
           evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)))) =
        ∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr, (cS₁ σ₁ * cS₂ σ₂) *
          (F x * evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
           evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2, e3]; ring
  have hiS1 : IntegrableOn (fun x : R3 => ∑ σ₁ ∈ S_nr, (cS₁ σ₁ * r₂) * (F x *
      evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) * evanTrig c₂ (R₂ * u2 x)))
      (boxSetND b3 L) volume :=
    sl_integrable_finset_sum S_nr fun σ₁ _ => (hint_tr _ R₂).const_mul _
  have hiS2 : IntegrableOn (fun x : R3 => ∑ σ₂ ∈ S_nr, (r₁ * cS₂ σ₂) * (F x *
      evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)))
      (boxSetND b3 L) volume :=
    sl_integrable_finset_sum S_nr fun σ₂ _ => (hint_tr R₁ _).const_mul _
  have hiS12 : IntegrableOn (fun x : R3 => ∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr, (cS₁ σ₁ * cS₂ σ₂) * (F x *
      evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
      evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x))) (boxSetND b3 L) volume :=
    sl_integrable_finset_sum S_nr fun σ₁ _ =>
      sl_integrable_finset_sum S_nr fun σ₂ _ => (hint_tr _ _).const_mul _
  have hiS12_add : IntegrableOn (fun x : R3 =>
      (∑ σ₁ ∈ S_nr, (cS₁ σ₁ * r₂) * (F x *
          evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) * evanTrig c₂ (R₂ * u2 x))) +
      (∑ σ₂ ∈ S_nr, (r₁ * cS₂ σ₂) * (F x *
          evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x))))
      (boxSetND b3 L) volume := hiS1.add hiS2
  have hsub_eq : (∫ x in boxSetND b3 L, F x * (T₁ (u1 x) * T₂ (u2 x))) -
      (r₁ * r₂) * (∫ x in boxSetND b3 L, F x * evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (R₂ * u2 x)) =
      (∑ σ₁ ∈ S_nr, (cS₁ σ₁ * r₂) * ∫ x in boxSetND b3 L, F x *
        evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) * evanTrig c₂ (R₂ * u2 x)) +
      (∑ σ₂ ∈ S_nr, (r₁ * cS₂ σ₂) * ∫ x in boxSetND b3 L, F x *
        evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)) +
      (∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr, (cS₁ σ₁ * cS₂ σ₂) * ∫ x in boxSetND b3 L, F x *
        evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
        evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)) := by
    rw [← integral_const_mul (r₁ * r₂), ← integral_sub hfull_int hmain_int,
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hdiff_pt),
      integral_add hiS12_add hiS12, integral_add hiS1 hiS2,
      sl_integral_finset_sum S_nr (fun σ₁ _ => (hint_tr _ R₂).const_mul _),
      sl_integral_finset_sum S_nr (fun σ₂ _ => (hint_tr R₁ _).const_mul _),
      sl_integral_finset_sum S_nr (fun σ₁ _ =>
        sl_integrable_finset_sum S_nr fun σ₂ _ => (hint_tr _ _).const_mul _)]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun σ₁ _ => integral_const_mul _ _
      · refine Finset.sum_congr rfl fun σ₂ _ => integral_const_mul _ _
    · refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [sl_integral_finset_sum S_nr fun σ₂ _ => (hint_tr _ _).const_mul _]
      refine Finset.sum_congr rfl fun σ₂ _ => integral_const_mul _ _
  rw [hsub_eq]
  have hcard : (S_nr.card : ℝ) ≤ (2 : ℝ) ^ (m + 2) - 1 := by
    have hlt : S_nr.card < Fintype.card ((Fin (m + 1) → Bool) × Bool) := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
        fun h => ?_⟩)
      have hmem : (fun _ : Fin (m + 1) => false, true) ∈ S_nr := by rw [h]; exact Finset.mem_univ _
      have := (Finset.mem_filter.mp hmem).2
      rcases this with ⟨_, hi⟩; exact Bool.false_ne_true hi
    have htot : Fintype.card ((Fin (m + 1) → Bool) × Bool) = 2 ^ (m + 2) := by
      simp [Fintype.card_prod, Fintype.card_bool, pow_succ]
    have hle : S_nr.card + 1 ≤ 2 ^ (m + 2) := by omega
    have hr : (S_nr.card : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 2) := by exact_mod_cast hle
    linarith only [hr]
  have hb1 : |∑ σ₁ ∈ S_nr, (cS₁ σ₁ * r₂) * ∫ x in boxSetND b3 L, F x *
        evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) * evanTrig c₂ (R₂ * u2 x)| ≤
      (S_nr.card : ℝ) * (M₁ * M₂ * E_sp) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun σ₁ hσ₁ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hcS1_b σ₁ hσ₁) hr2_b (abs_nonneg _) hM1)
      (hsp1 σ₁ hσ₁) (abs_nonneg _) (by positivity)
  have hb2 : |∑ σ₂ ∈ S_nr, (r₁ * cS₂ σ₂) * ∫ x in boxSetND b3 L, F x *
        evanTrig c₁ (R₁ * u1 x) * evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)| ≤
      (S_nr.card : ℝ) * (M₁ * M₂ * E_sp) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun σ₂ hσ₂ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hr1_b (hcS2_b σ₂ hσ₂) (abs_nonneg _) hM1)
      (hsp2 σ₂ hσ₂) (abs_nonneg _) (by positivity)
  have hb12 : |∑ σ₁ ∈ S_nr, ∑ σ₂ ∈ S_nr, (cS₁ σ₁ * cS₂ σ₂) * ∫ x in boxSetND b3 L, F x *
        evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
        evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)| ≤
      (S_nr.card : ℝ) ^ 2 * (M₁ * M₂ * E_sp) := by
    have hinner : ∀ σ₁ ∈ S_nr, |∑ σ₂ ∈ S_nr, (cS₁ σ₁ * cS₂ σ₂) * ∫ x in boxSetND b3 L, F x *
          evanTrig c₁ (evanFreqSum f₁ ((∑ i, f₁ i) + R₁) σ₁ * u1 x) *
          evanTrig c₂ (evanFreqSum f₂ ((∑ i, f₂ i) + R₂) σ₂ * u2 x)| ≤
        (S_nr.card : ℝ) * (M₁ * M₂ * E_sp) := fun σ₁ hσ₁ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun σ₂ hσ₂ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hcS1_b σ₁ hσ₁) (hcS2_b σ₂ hσ₂) (abs_nonneg _) hM1)
        (hsp12 σ₁ hσ₁ σ₂ hσ₂) (abs_nonneg _) (by positivity)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hinner).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring))
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hsum_c : (S_nr.card : ℝ) + (S_nr.card : ℝ) + (S_nr.card : ℝ) ^ 2 ≤ (4 : ℝ) ^ (m + 2) := by
    have h4 : (4 : ℝ) ^ (m + 2) = ((2 : ℝ) ^ (m + 2)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    have hcard_nn : (0 : ℝ) ≤ (S_nr.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hcard, hcard_nn]
  have htot : (S_nr.card : ℝ) * (M₁ * M₂ * E_sp) + (S_nr.card : ℝ) * (M₁ * M₂ * E_sp) +
      (S_nr.card : ℝ) ^ 2 * (M₁ * M₂ * E_sp) =
      ((S_nr.card : ℝ) + (S_nr.card : ℝ) + (S_nr.card : ℝ) ^ 2) * (M₁ * M₂ * E_sp) := by ring
  have hmul := mul_le_mul_of_nonneg_right hsum_c (by positivity : 0 ≤ M₁ * M₂ * E_sp)
  linarith only [hb1, hb2, hb12, htot, hmul]

/-! ### Section 5.4: Smooth Polynomial-Cutoff `χ_n` `H⁻¹ →
  L²` Interpolation (Zero Piecewise Splits!) -/

/-- Infinitely smooth polynomial cutoff on `Q_L`:
`polyCutoff3D L n x = ∏_{j : Fin 3} (1 - (2 * x j / L) ^ (2 * n))`.
Satisfies `ContDiff ℝ ⊤`, `0 ≤ χ_n ≤ 1` on `closedBox3 L`, `χ_n = 0` on `∂Q_L`,
`∫ (1 - χ_n) ≤ 3 L³ / (2 n + 1)`, and `|∂_j χ_n| ≤ 4 n / L`! -/
noncomputable def polyCutoff3D (L : ℝ) (n : ℕ) (x : R3) : ℝ :=
  ∏ j : Fin 3, (1 - (2 * x j / L) ^ (2 * n))

lemma polyCutoff3D_contDiff (L : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (polyCutoff3D L n) := by
  have h1 : ∀ j : Fin 3, ContDiff ℝ ⊤ (fun x : R3 => 1 - (2 * x j / L) ^ (2 * n)) := fun j =>
    contDiff_const.sub (((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.of_le le_top)).div_const L).pow (2 * n))
  have heq : polyCutoff3D L n = fun x : R3 =>
      (1 - (2 * x 0 / L) ^ (2 * n)) * (1 - (2 * x 1 / L) ^ (2 * n)) *
        (1 - (2 * x 2 / L) ^ (2 * n)) := funext fun x => by
    unfold polyCutoff3D; rw [Fin.prod_univ_three]
  rw [heq]; exact ((h1 0).mul (h1 1)).mul (h1 2)

lemma polyCutoff3D_bounds {L : ℝ} (hL : 0 < L) (n : ℕ) {x : R3} (hx : x ∈ closedBox3 L) :
    0 ≤ polyCutoff3D L n x ∧ polyCutoff3D L n x ≤ 1 := by
  have hf : ∀ j : Fin 3, 0 ≤ 1 - (2 * x j / L) ^ (2 * n) ∧ 1 - (2 * x j / L) ^ (2 * n) ≤ 1 := by
    intro j
    have hxj := dfh_mem_closedBox3_coord hx j
    have habs : |2 * x j / L| ≤ 1 := by
      rw [abs_div, abs_of_pos hL, div_le_one hL, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |x j| ≤ L / 2 := abs_le.mpr ⟨by linarith only [hxj.1], hxj.2⟩
      linarith only [h1]
    have hpow_le : (2 * x j / L) ^ (2 * n) ≤ 1 := by
      rw [pow_mul]
      have hsq : (2 * x j / L) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith only [habs, abs_nonneg (2 * x j / L)]
      exact pow_le_one₀ (sq_nonneg _) hsq
    have hpow_nn : 0 ≤ (2 * x j / L) ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    exact ⟨by linarith only [hpow_le], by linarith only [hpow_nn]⟩
  unfold polyCutoff3D
  refine ⟨Finset.prod_nonneg fun j _ => (hf j).1, ?_⟩
  rw [Fin.prod_univ_three]
  have h01 : (1 - (2 * x 0 / L) ^ (2 * n)) * (1 - (2 * x 1 / L) ^ (2 * n)) ≤ 1 := by
    nlinarith only [(hf 0).1, (hf 0).2, (hf 1).1, (hf 1).2]
  have h01_nn : 0 ≤ (1 - (2 * x 0 / L) ^ (2 * n)) * (1 - (2 * x 1 / L) ^ (2 * n)) :=
    mul_nonneg (hf 0).1 (hf 1).1
  nlinarith only [h01, h01_nn, (hf 2).1, (hf 2).2]

lemma polyCutoff3D_vanishesBoxBdryR {L : ℝ} (hL : 0 < L) {n : ℕ} (_hn : 1 ≤ n) :
    VanishesBoxBdryR L (polyCutoff3D L n) := by
  intro j y _
  have h1 : ∀ s : ℝ, |s| = L / 2 → polyCutoff3D L n (boxPoint b3 j s y) = 0 := fun s hs => by
    unfold polyCutoff3D
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hcoord : boxPoint b3 j s y j = s := by rw [← sl_inner_b3 j, boxPoint_inner_same]
    rw [hcoord, pow_mul]
    have hsq : (2 * s / L) ^ 2 = 1 := by
      rw [← sq_abs, abs_div, abs_of_pos hL, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hs]
      field_simp [hL.ne']
    rw [hsq, one_pow, sub_self]
  exact ⟨h1 (L / 2) (abs_of_pos (by positivity)),
    h1 (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by positivity)])⟩

lemma abs_dirDerivR_polyCutoff3D_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) (j : Fin 3)
    {x : R3} (hx : x ∈ closedBox3 L) :
    |dirDerivR b3 j (polyCutoff3D L n) x| ≤ 4 * (n : ℝ) / L := by
  let f : ℝ → ℝ := fun t => 1 - (2 * t / L) ^ (2 * n)
  let f' : ℝ → ℝ := fun t => -(4 * (n : ℝ) / L) * (2 * t / L) ^ (2 * n - 1)
  have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s / L) (2 / L) t := by
      have := ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const L
      simpa using this
    have hpow := hlin.pow (2 * n)
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hpow
    refine hsub.congr_deriv ?_
    dsimp only [f']; push_cast; ring
  have hfeq : polyCutoff3D L n = fun y : R3 => f (y 0) * f (y 1) * f (y 2) := funext fun y => by
    unfold polyCutoff3D; rw [Fin.prod_univ_three]
  have hderiv : dirDerivR b3 j (polyCutoff3D L n) x =
      match j with
      | 0 => f' (x 0) * f (x 1) * f (x 2)
      | 1 => f (x 0) * f' (x 1) * f (x 2)
      | 2 => f (x 0) * f (x 1) * f' (x 2) := by
    rw [hfeq]
    have hb3_coord : ∀ (i k : Fin 3), (b3 k) i = if i = k then 1 else 0 := fun i k => by
      rw [← sl_inner_b3 i]
      by_cases h : i = k
      · subst h; rw [b3.inner_eq_one]; simp
      · rw [b3.inner_eq_zero h]; simp [h]
    have h0 := (hdf (x 0)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have h1 := (hdf (x 1)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
    have h2 := (hdf (x 2)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    have hprod := (h0.fun_mul h1).fun_mul h2
    have hfd : fderiv ℝ (fun y : R3 => f (y 0) * f (y 1) * f (y 2)) x = _ := hprod.fderiv
    unfold dirDerivR; rw [hfd]; simp only [add_apply, smul_apply, smul_eq_mul]
    change f (x 0) * f (x 1) * (f' (x 2) * (b3 j) 2) +
        f (x 2) * (f (x 0) * (f' (x 1) * (b3 j) 1) + f (x 1) * (f' (x 0) * (b3 j) 0)) = _
    simp only [hb3_coord]; fin_cases j <;> simp <;> ring
  have hf_b : ∀ i : Fin 3, |f (x i)| ≤ 1 := fun i => by
    have hxi := dfh_mem_closedBox3_coord hx i
    have habs : |2 * x i / L| ≤ 1 := by
      rw [abs_div, abs_of_pos hL, div_le_one hL, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |x i| ≤ L / 2 := abs_le.mpr ⟨by linarith only [hxi.1], hxi.2⟩
      linarith only [h1]
    have hpow_le : (2 * x i / L) ^ (2 * n) ≤ 1 := by
      have hsq1 : (2 * x i / L) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith only [habs, abs_nonneg (2 * x i / L)]
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) hsq1
    have hpow_nn : 0 ≤ (2 * x i / L) ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    dsimp only [f]; rw [abs_of_nonneg (by linarith only [hpow_le])]; linarith only [hpow_nn]
  have hf'_b : ∀ i : Fin 3, |f' (x i)| ≤ 4 * (n : ℝ) / L := fun i => by
    have hxi := dfh_mem_closedBox3_coord hx i
    have habs : |2 * x i / L| ≤ 1 := by
      rw [abs_div, abs_of_pos hL, div_le_one hL, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |x i| ≤ L / 2 := abs_le.mpr ⟨by linarith only [hxi.1], hxi.2⟩
      linarith only [h1]
    dsimp only [f']; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) habs)
  rw [hderiv]
  fin_cases j
  · dsimp only; rw [abs_mul, abs_mul]
    calc |f' (x 0)| * |f (x 1)| * |f (x 2)| ≤ (4 * (n : ℝ) / L) * 1 * 1 :=
          mul_le_mul (mul_le_mul (hf'_b 0) (hf_b 1) (abs_nonneg _) (by positivity))
            (hf_b 2) (abs_nonneg _) (by positivity)
      _ = 4 * (n : ℝ) / L := by ring
  · dsimp only; rw [abs_mul, abs_mul]
    calc |f (x 0)| * |f' (x 1)| * |f (x 2)| ≤ 1 * (4 * (n : ℝ) / L) * 1 :=
          mul_le_mul (mul_le_mul (hf_b 0) (hf'_b 1) (abs_nonneg _) zero_le_one)
            (hf_b 2) (abs_nonneg _) (by positivity)
      _ = 4 * (n : ℝ) / L := by ring
  · dsimp only; rw [abs_mul, abs_mul]
    calc |f (x 0)| * |f (x 1)| * |f' (x 2)| ≤ 1 * 1 * (4 * (n : ℝ) / L) :=
          mul_le_mul (mul_le_mul (hf_b 0) (hf_b 1) (abs_nonneg _) zero_le_one)
            (hf'_b 2) (abs_nonneg _) (by positivity)
      _ = 4 * (n : ℝ) / L := by ring

lemma integral_one_sub_polyCutoff3D_le {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∫ x in boxSetND b3 L, (1 - polyCutoff3D L n x) ≤ 3 * L ^ 3 / (2 * (n : ℝ) + 1) := by
  have h1d : ∫ t in (-L / 2)..(L / 2), (2 * t / L) ^ (2 * n) = L / (2 * (n : ℝ) + 1) := by
    have hF : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s : ℝ => (L / (2 * (2 * (n : ℝ) + 1))) * (2 * s / L) ^ (2 * n + 1))
          ((2 * t / L) ^ (2 * n)) t := fun t _ => by
      have hlin : HasDerivAt (fun s : ℝ => 2 * s / L) (2 / L) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const L
      have hpow := hlin.pow (2 * n + 1)
      refine (hpow.const_mul _).congr_deriv ?_
      have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hL.ne', hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((((continuous_const.mul continuous_id).div_const L).pow (2 *
        n)).intervalIntegrable (-L / 2) (L / 2))]
    have hp : 2 * (L / 2) / L = 1 := by field_simp [hL.ne']
    have hm : 2 * (-L / 2) / L = -1 := by field_simp [hL.ne']
    rw [hp, hm, one_pow, show (-1 : ℝ) ^ (2 * n + 1) = -1 by
      rw [pow_succ, pow_mul]; norm_num]
    have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hpt_le : ∀ x ∈ boxSetND b3 L,
      1 - polyCutoff3D L n x ≤
        (2 * x 0 / L) ^ (2 * n) + (2 * x 1 / L) ^ (2 * n) + (2 * x 2 / L) ^ (2 * n) :=
          fun x hx => by
    have hxcl := dfh_boxSetND_subset_closedBox3 hx
    have ha : ∀ j : Fin 3, 0 ≤ (2 * x j / L) ^ (2 * n) ∧ (2 * x j / L) ^ (2 * n) ≤ 1 := fun j => by
      have hxj := dfh_mem_closedBox3_coord hxcl j
      have habs : |2 * x j / L| ≤ 1 := by
        rw [abs_div, abs_of_pos hL, div_le_one hL, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |x j| ≤ L / 2 := abs_le.mpr ⟨by linarith only [hxj.1], hxj.2⟩
        linarith only [h1]
      have hsq1 : (2 * x j / L) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith only [habs, abs_nonneg (2 * x j / L)]
      exact ⟨by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n,
        by rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) hsq1⟩
    unfold polyCutoff3D; rw [Fin.prod_univ_three]
    set a0 := (2 * x 0 / L) ^ (2 * n); set a1 := (2 * x 1 / L) ^ (2 * n)
    set a2 := (2 * x 2 / L) ^ (2 * n)
    have h01 : 1 - (a0 + a1) ≤ (1 - a0) * (1 - a1) := by nlinarith only [(ha 0).1, (ha 1).1]
    have h12 : (1 - a0) * (1 - a1) ≤ 1 := by nlinarith only [(ha 0).1, (ha 0).2, (ha 1).1, (ha 1).2]
    nlinarith only [h01, h12, (ha 2).1, (ha 2).2]
  have hc_l : Continuous (fun x : R3 => 1 - polyCutoff3D L n x) :=
    continuous_const.sub (polyCutoff3D_contDiff L n).continuous
  have hc_j : ∀ j : Fin 3, Continuous (fun x : R3 => (2 * x j / L) ^ (2 * n)) := fun j =>
    ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).div_const L).pow (2 * n)
  have hi_j : ∀ j : Fin 3, IntegrableOn (fun x : R3 => (2 * x j / L) ^ (2 * n))
      (boxSetND b3 L) volume := fun j => integrableOn_boxSetND_of_continuousR b3 L (hc_j j)
  have hi01 : IntegrableOn (fun x : R3 => (2 * x 0 / L) ^ (2 * n) + (2 * x 1 / L) ^ (2 * n))
      (boxSetND b3 L) volume := (hi_j 0).add (hi_j 1)
  have hi012 : IntegrableOn
      (fun x : R3 => (2 * x 0 / L) ^ (2 * n) + (2 * x 1 / L) ^ (2 * n) + (2 * x 2 / L) ^ (2 * n))
      (boxSetND b3 L) volume := hi01.add (hi_j 2)
  have hmono := MeasureTheory.setIntegral_mono_on
    (integrableOn_boxSetND_of_continuousR b3 L hc_l) hi012
    (measurableSet_boxSetND b3 L) hpt_le
  refine hmono.trans_eq ?_
  rw [integral_add hi01 (hi_j 2), integral_add (hi_j 0) (hi_j 1)]
  have h0 : ∫ x in boxSetND b3 L, (2 * x 0 / L) ^ (2 * n) = L ^ 3 / (2 * (n : ℝ) + 1) := by
    have hpt : ∀ x : R3, (2 * x 0 / L) ^ (2 * n) = ((2 * x 0 / L) ^ (2 * n)) * 1 * 1 :=
      fun _ => by ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      boxIntegral_sep3 hL (f0 := fun t => (2 * t / L) ^ (2 * n)) (f1 := fun _ => 1) (f2 :=
        fun _ => 1),
      h1d, intervalIntegral.integral_const, smul_eq_mul]; ring
  have h1 : ∫ x in boxSetND b3 L, (2 * x 1 / L) ^ (2 * n) = L ^ 3 / (2 * (n : ℝ) + 1) := by
    have hpt : ∀ x : R3, (2 * x 1 / L) ^ (2 * n) = 1 * ((2 * x 1 / L) ^ (2 * n)) * 1 :=
      fun _ => by ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      boxIntegral_sep3 hL (f0 := fun _ => 1) (f1 := fun t => (2 * t / L) ^ (2 * n)) (f2 :=
        fun _ => 1),
      h1d, intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2 : ∫ x in boxSetND b3 L, (2 * x 2 / L) ^ (2 * n) = L ^ 3 / (2 * (n : ℝ) + 1) := by
    have hpt : ∀ x : R3, (2 * x 2 / L) ^ (2 * n) = 1 * 1 * ((2 * x 2 / L) ^ (2 * n)) :=
      fun _ => by ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      boxIntegral_sep3 hL (f0 := fun _ => 1) (f1 := fun _ => 1) (f2 :=
        fun t => (2 * t / L) ^ (2 * n)),
      h1d, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [h0, h1, h2]; ring

/-- **`H⁻¹(Q_L) → L²(Q_L)` Quantitative Interpolation via Smooth Polynomial Cutoffs `χ_n`:**
For any `W ∈ C¹(Q_L)` with `|W| ≤ M_W`, `|∂_j W| ≤ M_dW`, if `|∫ W φ| ≤ ε ‖φ‖_{H¹}` for every
`φ ∈ C¹₀(Q_L)` (`0 < ε ≤ 1`), then
`Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2) ≤ C_int * ε ^ (1/4)`
with explicit constant `C_int` depending only on `(L, M_W, M_dW)`! -/
lemma l2_norm_le_of_h1_dual_bound {L M_W M_dW ε : ℝ} (hL : 0 < L)
    (hMW : 0 ≤ M_W) (hMdW : 0 ≤ M_dW) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    {W : R3 → ℝ} (hW : ContDiff ℝ 1 W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hdW_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j W x| ≤ M_dW)
    (hdual : ∀ {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ), VanishesBoxBdryR L φ →
      |∫ x in boxSetND b3 L, W x * φ x| ≤ ε * ‖embH1 L hL φ hφ‖) :
    Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2) ≤
      Real.sqrt (3 * L ^ 3 * M_W ^ 2 +
        Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * 2) * ε ^ ((1 : ℝ) / 4) := by
  set n : ℕ := Nat.floor (1 / Real.sqrt ε)
  have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsqε_le1 : Real.sqrt ε ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε_le1
  have hn_ge1 : 1 ≤ n := by
    dsimp only [n]
    have h1 : (1 : ℝ) ≤ 1 / Real.sqrt ε := (one_le_div hsqε_pos).mpr hsqε_le1
    exact Nat.le_floor (by simpa using h1)
  have hn_le : (n : ℝ) ≤ 1 / Real.sqrt ε := Nat.floor_le (by positivity)
  have hn_gt : 1 / Real.sqrt ε < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  let φ : R3 → ℝ := fun x => polyCutoff3D L n x * W x
  have hφ_cd : ContDiff ℝ 1 φ := ((polyCutoff3D_contDiff L n).of_le le_top).mul hW
  have hφ_bdry : VanishesBoxBdryR L φ := fun j y hy => by
    have h0 := polyCutoff3D_vanishesBoxBdryR hL hn_ge1 j y hy
    dsimp only [φ]; exact ⟨by rw [h0.1, zero_mul], by rw [h0.2, zero_mul]⟩
  -- Bound `‖embH1 L hL φ hφ_cd‖ ≤ √(L³) * (M_W + 3 M_dW + 12 M_W / L) * n`
  have hφ_H1 : ‖embH1 L hL φ hφ_cd‖ ≤
      Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * (n : ℝ) := by
    have hsq := norm_embH1_sq_eq hL hφ_cd
    have hφ_b : ∀ x ∈ closedBox3 L, |φ x| ≤ M_W := fun x hx => by
      dsimp only [φ]; rw [abs_mul]
      have ⟨h0, h1⟩ := polyCutoff3D_bounds hL n hx
      rw [abs_of_nonneg h0]
      exact (mul_le_mul h1 (hW_b x hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdφ_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L,
        |dirDerivR b3 j φ x| ≤ M_dW + 4 * M_W * (n : ℝ) / L := fun j x hx => by
      have hprod : dirDerivR b3 j φ x =
          dirDerivR b3 j (polyCutoff3D L n) x * W x + polyCutoff3D L n x * dirDerivR b3 j W x := by
        unfold dirDerivR; dsimp only [φ]
        have hf1 := ((polyCutoff3D_contDiff L n).differentiable (by simp) x).hasFDerivAt
        have hf2 := (hW.differentiable (by norm_num) x).hasFDerivAt
        have hm := hf1.fun_mul hf2
        rw [hm.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      rw [hprod]
      have ⟨h0, h1⟩ := polyCutoff3D_bounds hL n hx
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0]
      have t1 := mul_le_mul (abs_dirDerivR_polyCutoff3D_le hL hn_ge1 j hx) (hW_b x hx)
        (abs_nonneg _) (by positivity)
      have t2 := mul_le_mul h1 (hdW_b j x hx) (abs_nonneg _) zero_le_one
      linarith only [t1, t2, show (4 * (n : ℝ) / L) * M_W = 4 * M_W * (n : ℝ) / L by ring]
    have hL2_φ : ∫ x in boxSetND b3 L, φ x ^ 2 ≤ L ^ 3 * M_W ^ 2 := by
      have hi1 : IntegrableOn (fun x : R3 => φ x ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L (hφ_cd.continuous.pow 2)
      have hi2 : IntegrableOn (fun _ : R3 => M_W ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L continuous_const
      refine (MeasureTheory.setIntegral_mono_on hi1 hi2
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_b x
        (dfh_boxSetND_subset_closedBox3 hx)) 2
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    have hL2_dφ : ∀ j : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 j φ x ^ 2 ≤
        L ^ 3 * (M_dW + 4 * M_W * (n : ℝ) / L) ^ 2 := fun j => by
      have hd_c : Continuous (dirDerivR b3 j φ) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hφ_cd.continuous_fderiv (by
          norm_num))
      have hi1 : IntegrableOn (fun x : R3 => dirDerivR b3 j φ x ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L (hd_c.pow 2)
      have hi2 : IntegrableOn (fun _ : R3 => (M_dW + 4 * M_W * (n : ℝ) / L) ^ 2)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L continuous_const
      refine (MeasureTheory.setIntegral_mono_on hi1 hi2
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdφ_b j x (dfh_boxSetND_subset_closedBox3 hx)) 2
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    have hsum_sq : ‖embH1 L hL φ hφ_cd‖ ^ 2 ≤
        (Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * (n : ℝ)) ^ 2 := by
      rw [hsq]
      have h3 : (∑ j : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 j φ x ^ 2) ≤
          3 * (L ^ 3 * (M_dW + 4 * M_W * (n : ℝ) / L) ^ 2) := by
        rw [Fin.sum_univ_three]; linarith only [hL2_dφ 0, hL2_dφ 1, hL2_dφ 2]
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
      have hM_le : M_W ≤ M_W * (n : ℝ) := le_mul_of_one_le_right hMW hn1_r
      have hd_le : M_dW + 4 * M_W * (n : ℝ) / L ≤ (M_dW + 4 * M_W / L) * (n : ℝ) := by
        have : M_dW ≤ M_dW * (n : ℝ) := le_mul_of_one_le_right hMdW hn1_r
        linarith only [this, show (M_dW + 4 * M_W / L) * (n : ℝ) =
          M_dW * (n : ℝ) + 4 * M_W * (n : ℝ) / L by ring]
      have hsqL3 : Real.sqrt (L ^ 3) ^ 2 = L ^ 3 := Real.sq_sqrt (by positivity)
      have hcomb : L ^ 3 * M_W ^ 2 + 3 * (L ^ 3 * (M_dW + 4 * M_W * (n : ℝ) / L) ^ 2) ≤
          L ^ 3 * ((M_W + 3 * M_dW + 12 * M_W / L) * (n : ℝ)) ^ 2 := by
        refine (add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hMW hM_le 2) (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hd_le 2) (by positivity)) (by norm_num))).trans ?_
        have h1 : M_W ^ 2 + 3 * (M_dW + 4 * M_W / L) ^ 2 ≤
            (M_W + 3 * M_dW + 12 * M_W / L) ^ 2 := by
          have hnn1 : 0 ≤ M_dW + 4 * M_W / L := by positivity
          have hsq3 : (M_W + 3 * M_dW + 12 * M_W / L) ^ 2 =
              M_W ^ 2 + 6 * M_W * (M_dW + 4 * M_W / L) + 9 * (M_dW + 4 * M_W / L) ^ 2 := by ring
          rw [hsq3]; nlinarith only [hMW, hnn1, sq_nonneg (M_dW + 4 * M_W / L)]
        have h2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))) (by positivity : 0 ≤ L ^ 3)
        linarith only [h2,
          show L ^ 3 * (M_W * (n : ℝ)) ^ 2 + 3 * (L ^ 3 * ((M_dW + 4 * M_W / L) * (n : ℝ)) ^ 2) =
            L ^ 3 * ((M_W ^ 2 + 3 * (M_dW + 4 * M_W / L) ^ 2) * (n : ℝ) ^ 2) by ring,
          show L ^ 3 * ((M_W + 3 * M_dW + 12 * M_W / L) * (n : ℝ)) ^ 2 =
            L ^ 3 * ((M_W + 3 * M_dW + 12 * M_W / L) ^ 2 * (n : ℝ) ^ 2) by ring]
      have hrhs : (Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * (n : ℝ)) ^ 2 =
          L ^ 3 * ((M_W + 3 * M_dW + 12 * M_W / L) * (n : ℝ)) ^ 2 := by
        rw [mul_assoc, mul_pow, hsqL3]
      rw [hrhs]; linarith only [hL2_φ, h3, hcomb]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq (by positivity)))
  -- Split `∫ W² = ∫ (1 - χ_n) W² + ∫ W φ`
  have hsplit : (∫ x in boxSetND b3 L, W x ^ 2) =
      (∫ x in boxSetND b3 L, (1 - polyCutoff3D L n x) * W x ^ 2) +
      (∫ x in boxSetND b3 L, W x * φ x) := by
    have hpt : ∀ x : R3, W x ^ 2 = (1 - polyCutoff3D L n x) * W x ^ 2 + W x * φ x := fun x => by
      dsimp only [φ]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    exact integral_add
      (integrableOn_boxSetND_of_continuousR b3 L
        ((continuous_const.sub (polyCutoff3D_contDiff L n).continuous).mul (hW.continuous.pow 2)))
      (integrableOn_boxSetND_of_continuousR b3 L (hW.continuous.mul hφ_cd.continuous))
  have hpart1 : (∫ x in boxSetND b3 L, (1 - polyCutoff3D L n x) * W x ^ 2) ≤
      3 * L ^ 3 * M_W ^ 2 * Real.sqrt ε := by
    have hiL : IntegrableOn (fun x : R3 => (1 - polyCutoff3D L n x) * W x ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((continuous_const.sub (polyCutoff3D_contDiff L n).continuous).mul (hW.continuous.pow 2))
    have hiR : IntegrableOn (fun x : R3 => (1 - polyCutoff3D L n x) * M_W ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((continuous_const.sub (polyCutoff3D_contDiff L n).continuous).mul continuous_const)
    have hmono := MeasureTheory.setIntegral_mono_on hiL hiR
      (measurableSet_boxSetND b3 L) fun x hx => by
        have hxcl := dfh_boxSetND_subset_closedBox3 hx
        have h1c : 0 ≤ 1 - polyCutoff3D L n x := by linarith only [(polyCutoff3D_bounds hL n
                                                      hxcl).2]
        have hW2 : W x ^ 2 ≤ M_W ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW_b x hxcl) 2
        exact mul_le_mul_of_nonneg_left hW2 h1c
    rw [integral_mul_const] at hmono
    have hcut := integral_one_sub_polyCutoff3D_le hL n
    have h2n1 : 1 / (2 * (n : ℝ) + 1) ≤ Real.sqrt ε := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * Real.sqrt ε := by
        have := (div_lt_iff₀ hsqε_pos).mp hn_gt; linarith only [this]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, hn_nn, hsqε_pos]
    calc (∫ x in boxSetND b3 L, (1 - polyCutoff3D L n x) * W x ^ 2)
        ≤ (3 * L ^ 3 / (2 * (n : ℝ) + 1)) * M_W ^ 2 :=
          hmono.trans (mul_le_mul_of_nonneg_right hcut (sq_nonneg _))
      _ = (3 * L ^ 3 * M_W ^ 2) * (1 / (2 * (n : ℝ) + 1)) := by ring
      _ ≤ (3 * L ^ 3 * M_W ^ 2) * Real.sqrt ε :=
          mul_le_mul_of_nonneg_left h2n1 (by positivity)
  have hpart2 : (∫ x in boxSetND b3 L, W x * φ x) ≤
      Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * 2 * Real.sqrt ε := by
    have hd := (le_abs_self _).trans (hdual hφ_cd hφ_bdry)
    have hεn : ε * (n : ℝ) ≤ Real.sqrt ε := by
      have h1 := mul_le_mul_of_nonneg_left hn_le hε_pos.le
      refine h1.trans_eq ?_
      rw [mul_one_div, div_eq_iff hsqε_pos.ne', Real.mul_self_sqrt hε_pos.le]
    have hmul : ε * ‖embH1 L hL φ hφ_cd‖ ≤
        Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * (ε * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left hφ_H1 hε_pos.le).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left hεn
      (by positivity : 0 ≤ Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L))
    linarith only [hd, hmul, h2,
      show (0 : ℝ) ≤
        Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * Real.sqrt ε by positivity]
  have htot : (∫ x in boxSetND b3 L, W x ^ 2) ≤
      (3 * L ^ 3 * M_W ^ 2 + Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * 2) *
        Real.sqrt ε := by
    rw [hsplit]; linarith only [hpart1, hpart2]
  have hsq_rpow : Real.sqrt (Real.sqrt ε) = ε ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hε_pos.le]; norm_num
  calc Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2)
      ≤ Real.sqrt ((3 * L ^ 3 * M_W ^ 2 +
          Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * 2) * Real.sqrt ε) :=
        Real.sqrt_le_sqrt htot
    _ = Real.sqrt (3 * L ^ 3 * M_W ^ 2 +
          Real.sqrt (L ^ 3) * (M_W + 3 * M_dW + 12 * M_W / L) * 2) * Real.sqrt (Real.sqrt ε) :=
        Real.sqrt_mul (by positivity) _
    _ = _ := by rw [hsq_rpow]
/-! ### Section 5.5: Quantitative `C¹` & Zero-`C¹` Evanescent Moment Isolation (Convection &
  Reaction) -/

/-- Helper: Cauchy–Schwarz bound `|∫ W x * F x| ≤ √(∫ W²) * √(L³) * M_F` on `Q_L`. -/
private lemma dfc_abs_sub4 (a b c d e : ℝ) :
    |a - b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 : |a - b - c - d - e| ≤ |a - b - c - d| + |e| := by
    simpa using abs_sub_le (a - b - c - d) 0 e
  have h2 : |a - b - c - d| ≤ |a - b - c| + |d| := by simpa using abs_sub_le (a - b - c) 0 d
  have h3 : |a - b - c| ≤ |a - b| + |c| := by simpa using abs_sub_le (a - b) 0 c
  have h4 : |a - b| ≤ |a| + |b| := by simpa using abs_sub_le a 0 b
  linarith only [h1, h2, h3, h4]

lemma abs_boxIntegral_mul_le_l2_sup {L M_F : ℝ} (hL : 0 < L) (hMF : 0 ≤ M_F)
    {W F : R3 → ℝ} (hW : Continuous W) (hF : Continuous F)
    (hF_b : ∀ x ∈ closedBox3 L, |F x| ≤ M_F) :
    |∫ x in boxSetND b3 L, W x * F x| ≤
      Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2) * (Real.sqrt (L ^ 3) * M_F) := by
  have h1 : |∫ x in boxSetND b3 L, W x * F x| ≤ M_F * ∫ x in boxSetND b3 L, |W x| := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L (hW.mul hF)).abs
      ((integrableOn_boxSetND_of_continuousR b3 L hW.abs).const_mul M_F)
      (measurableSet_boxSetND b3 L) fun x hx => ?_
    rw [abs_mul, mul_comm M_F]
    exact mul_le_mul_of_nonneg_left (hF_b x (dfh_boxSetND_subset_closedBox3 hx)) (abs_nonneg _)
  have hcs : (∫ x in boxSetND b3 L, |W x|) ^ 2 ≤ (∫ x in boxSetND b3 L, W x ^ 2) * L ^ 3 := by
    have h0 : ∀ t : ℝ, 0 ≤ ∫ x in boxSetND b3 L, (|W x| - t) ^ 2 := fun t =>
      MeasureTheory.setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
    set A := ∫ x in boxSetND b3 L, W x ^ 2
    set B := ∫ x in boxSetND b3 L, |W x|
    have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * L ^ 3 := fun t => by
      have hpt : ∀ x : R3, (|W x| - t) ^ 2 = W x ^ 2 + (-(2 * t)) * |W x| + t ^ 2 := fun x => by
        rw [sub_sq, sq_abs]; ring
      have hi1 : IntegrableOn (fun x : R3 => W x ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2)
      have hi2 : IntegrableOn (fun x : R3 => -(2 * t) * |W x|) (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_of_continuousR b3 L hW.abs).const_mul (-(2 * t))
      have hi12 : IntegrableOn (fun x : R3 => W x ^ 2 + -(2 * t) * |W x|) (boxSetND b3 L) volume :=
        hi1.add hi2
      have hi3 : IntegrableOn (fun _ : R3 => t ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L continuous_const
      have heq : ∫ x in boxSetND b3 L, (|W x| - t) ^ 2 = A - 2 * t * B + t ^ 2 * L ^ 3 := by
        rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
          integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
          MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
        dsimp only [A, B]; ring
      linarith only [h0 t, heq]
    have hq := hquad (B / L ^ 3)
    have hL3_pos : 0 < L ^ 3 := by positivity
    rw [show A - 2 * (B / L ^ 3) * B + (B / L ^ 3) ^ 2 * L ^ 3 = (A * L ^ 3 - B ^ 2) / L ^ 3 by
      field_simp [hL3_pos.ne']; ring] at hq
    have hnum := (div_nonneg_iff.mp hq).resolve_right (fun h => by linarith only [h.2, hL3_pos])
    linarith only [hnum.1]
  have hB_nn : 0 ≤ ∫ x in boxSetND b3 L, |W x| :=
    MeasureTheory.setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => abs_nonneg _
  have hA_nn : 0 ≤ ∫ x in boxSetND b3 L, W x ^ 2 :=
    MeasureTheory.setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hB_le : ∫ x in boxSetND b3 L, |W x| ≤
      Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2) * Real.sqrt (L ^ 3) := by
    rw [← Real.sqrt_mul hA_nn, ← Real.sqrt_sq hB_nn]; exact Real.sqrt_le_sqrt hcs
  exact h1.trans ((mul_le_mul_of_nonneg_left hB_le hMF).trans_eq (by ring))

/-- Elementary bound `|evanRawMom L W c₁ c₂ P Q n_lap| ≤ M_W * L³ * exp((n_lap + 2) * L)`. -/
private lemma abs_evanRawMom_le {L M_W : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (c₁ c₂ : Bool) (P Q n_lap : ℕ) :
    |evanRawMom L W c₁ c₂ P Q n_lap| ≤ M_W * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) := by
  unfold evanRawMom
  have hc : Continuous (fun x : R3 => W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      evanTrig c₁ (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
      evanTrig c₂ (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) :=
    ((hW.mul (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))).mul
      ((continuous_evanTrig c₁).comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 :=
          ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))).mul
      ((continuous_evanTrig c₂).comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))
  refine abs_integral_le_integral_abs.trans ?_
  refine (MeasureTheory.setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hc).abs
    (integrableOn_boxSetND_of_continuousR b3 L
      (f := fun _ => M_W * Real.exp (((n_lap : ℝ) + 2) * L)) continuous_const)
    (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
  · have hxcl := dfh_boxSetND_subset_closedBox3 hx
    have hx0 := dfh_mem_closedBox3_coord hxcl 0
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) ≤ Real.exp (((n_lap : ℝ) + 2) * L) :=
      Real.exp_le_exp.mpr (by nlinarith only [hx0.2, hL, Nat.cast_nonneg (α := ℝ) n_lap])
    exact (mul_le_mul (mul_le_mul (mul_le_mul (hW_b x hxcl) hexp (Real.exp_pos _).le hMW)
      (abs_evanTrig_le_one c₁ _) (abs_nonneg _) (by positivity))
      (abs_evanTrig_le_one c₂ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]; ring

/-- Pointwise zero-blowup bounds on the normalized axial kernels `Ks` and `Kc` on `[-L/2, L/2]`. -/
private lemma abs_evan_axial_kernels_le {L γ₁ γs R_ax : ℝ}
    (_hL : 0 < L) (hγ1 : 0 < γ₁) (hγs : 0 < γs) (hR_nn : 0 ≤ R_ax)
    {m : ℕ} (hR_ge : ((m : ℝ) + 1) * γ₁ - γs ≤ R_ax)
    {t : ℝ} (ht_lo : -L / 2 ≤ t) (ht_hi : t ≤ L / 2) :
    |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
      (Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t)))| ≤
      Real.exp (R_ax * L) ∧
    |(2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
      (Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
        Real.sinh (γs * (L / 2 - t)))| ≤
      2 * Real.exp (R_ax * L) := by
  have hs_nn : 0 ≤ t + L / 2 := by linarith only [ht_lo]
  have hs_le : t + L / 2 ≤ L := by linarith only [ht_hi]
  have hr_nn : 0 ≤ L / 2 - t := by linarith only [ht_hi]
  have hsinh_le : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.sinh u ∧ Real.sinh u ≤ Real.exp u / 2 := fun u hu =>
    ⟨Real.sinh_nonneg_iff.mpr hu, by rw [Real.sinh_eq]; linarith only [Real.exp_pos (-u)]⟩
  have hcosh_le : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cosh u ∧ Real.cosh u ≤ Real.exp u := fun u hu =>
    ⟨(Real.cosh_pos u).le, by
      rw [Real.cosh_eq]; linarith only [Real.exp_le_exp.mpr (show -u ≤ u by linarith only [hu])]⟩
  have h1 := hsinh_le (γ₁ * (t + L / 2)) (mul_nonneg hγ1.le hs_nn)
  have h2 := hsinh_le (γs * (L / 2 - t)) (mul_nonneg hγs.le hr_nn)
  have h3 := hcosh_le (γ₁ * (t + L / 2)) (mul_nonneg hγ1.le hs_nn)
  have hexp_eq : Real.exp (-γs * L) * Real.exp (γ₁ * (t + L / 2)) ^ (m + 1) *
      Real.exp (γs * (L / 2 - t)) =
      Real.exp ((((m : ℝ) + 1) * γ₁ - γs) * (t + L / 2)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hexp_le : Real.exp ((((m : ℝ) + 1) * γ₁ - γs) * (t + L / 2)) ≤ Real.exp (R_ax * L) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hR_ge hs_nn).trans
      (mul_le_mul_of_nonneg_left hs_le hR_nn))
  constructor
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg h1.1 _) h2.1))]
    have hp := mul_le_mul (pow_le_pow_left₀ h1.1 h1.2 (m + 1)) h2.2 h2.1 (by positivity)
    exact ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by
      rw [div_pow, pow_succ (2 : ℝ) (m + 1)]; field_simp)).trans (hexp_eq.trans_le hexp_le)
  · rw [abs_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg h3.1 (pow_nonneg h1.1 _)) h2.1))]
    have hp := mul_le_mul (mul_le_mul h3.2 (pow_le_pow_left₀ h1.1 h1.2 m) (pow_nonneg h1.1 _)
      (Real.exp_pos _).le) h2.2 h2.1 (by positivity)
    exact ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by
      rw [div_pow, pow_succ (Real.exp (γ₁ * (t + L / 2))) m, pow_succ (2 : ℝ) (m + 1),
        pow_succ (2 : ℝ) m]; field_simp)).trans
      (mul_le_mul_of_nonneg_left (hexp_eq.trans_le hexp_le) zero_le_two)

/-- Helper: axial kernel replacement bound via `abs_boxIntegral_axial_kernel_diff_le`. -/
private lemma evanRot_axial_replace_bound {L M_W γ₁ γs R_ax : ℝ}
    (hL : 0 < L) (hMW : 0 ≤ M_W) (hγ1 : 0 < γ₁) (hγs : 0 < γs)
    {m n_lap : ℕ} (hm : 1 ≤ m)
    (hR_ge : max (((m : ℝ) + 1) * γ₁ - γs) (1 + (n_lap : ℝ)) ≤ R_ax) (isCosh : Bool)
    {W H_tr : R3 → ℝ} (hW_c : Continuous W) (hH_c : Continuous H_tr)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W) (hH_b : ∀ x ∈ closedBox3 L, |H_tr x| ≤ 1) :
    let K_ax : ℝ → ℝ := fun t => (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
      (if isCosh
       then Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
         Real.sinh (γs * (L / 2 - t))
       else Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t)))
    |(∫ x in boxSetND b3 L, W x * K_ax (x 0) * H_tr x) -
      (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * H_tr x)| ≤
      M_W * L ^ 2 * (Real.exp (R_ax * L) *
        (((m : ℝ) + 1) / (2 * γ₁) + 1 / (2 * γs) +
          L ^ 2 * |((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))|)) := by
  intro K_ax
  have hK_c : Continuous K_ax := by
    dsimp only [K_ax]; cases isCosh
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact continuous_const.mul
        (((Real.continuous_sinh.comp (continuous_const.mul (continuous_id.add
          continuous_const))).pow
          (m + 1)).mul (Real.continuous_sinh.comp (continuous_const.mul
            (continuous_const.sub continuous_id))))
    · simp only [↓reduceIte]
      exact continuous_const.mul
        (((Real.continuous_cosh.comp (continuous_const.mul (continuous_id.add
          continuous_const))).mul
          ((Real.continuous_sinh.comp (continuous_const.mul (continuous_id.add
            continuous_const))).pow
            m)).mul (Real.continuous_sinh.comp (continuous_const.mul
            (continuous_const.sub continuous_id))))
  have hE_c : Continuous (fun t : ℝ => Real.exp ((1 + (n_lap : ℝ)) * (t + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))
  have hiK : IntegrableOn (fun x : R3 => W x * K_ax (x 0) * H_tr x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L
      ((hW_c.mul (hK_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul hH_c)
  have hiE : IntegrableOn (fun x : R3 => W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
    L / 2)) * H_tr x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L
      ((hW_c.mul (hE_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul hH_c)
  have hsub_int : (∫ x in boxSetND b3 L, W x * K_ax (x 0) * H_tr x) -
      (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * H_tr x) =
      ∫ x in boxSetND b3 L, W x * (K_ax (x 0) - Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2))) *
        H_tr x := by
    rw [← integral_sub hiK hiE]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hsub_int]
  refine abs_boxIntegral_axial_kernel_diff_le hL hMW hW_c hH_c (hK_c.sub hE_c) hW_b hH_b ?_
  have hr_nn : (0 : ℝ) ≤ 1 + (n_lap : ℝ) := by positivity
  cases isCosh
  · simp only [K_ax, Bool.false_eq_true, ↓reduceIte]
    exact integral_abs_evan_sinh_kernel_sub_exp_le_maxR hL hγ1 hγs hr_nn hR_ge
  · simp only [K_ax, ↓reduceIte]
    have h := integral_abs_evan_cosh_sinh_kernel_sub_exp_le hL hm hγ1 hγs hr_nn hR_ge
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    linarith only [div_le_div_of_nonneg_right (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith)
      (by positivity : 0 ≤ 2 * γ₁)]

/-- Helper: `evanTrig c (-θ) = (if c then 1 else -1) * evanTrig c θ`. -/
private lemma evanTrig_neg (c : Bool) (θ : ℝ) :
    evanTrig c (-θ) = (if c then (1 : ℝ) else -1) * evanTrig c θ := by
  cases c <;> simp [evanTrig, Real.cos_neg, Real.sin_neg]

/-- Helper: integer-frequency Riemann–Lebesgue bridge for signed `evanFreqSum`. -/
private lemma abs_integral_evanTrig_int_le_of_RL {L ε : ℝ} {F : R3 → ℝ} {N₀ : ℕ}
    (hRL : ∀ (c₁ c₂ : Bool) (P' Q' : ℕ), N₀ ≤ P' ∨ N₀ ≤ Q' →
      |∫ x in boxSetND b3 L, F x *
        (if c₁ then Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
         else Real.sin (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)) *
        (if c₂ then Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
         else Real.sin (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L))| ≤ ε)
    (c₁ c₂ : Bool) (z₁ z₂ : ℤ) (hbig : (N₀ : ℝ) ≤ |(z₁ : ℝ)| ∨ (N₀ : ℝ) ≤ |(z₂ : ℝ)|) :
    |∫ x in boxSetND b3 L, F x *
      evanTrig c₁ ((z₁ : ℝ) * (Real.pi * (x 1 + L / 2) / L)) *
      evanTrig c₂ ((z₂ : ℝ) * (Real.pi * (x 2 + L / 2) / L))| ≤ ε := by
  have habs_z : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hbig_nat : N₀ ≤ z₁.natAbs ∨ N₀ ≤ z₂.natAbs := by
    rcases hbig with h1 | h2
    · left; rw [habs_z] at h1; exact_mod_cast h1
    · right; rw [habs_z] at h2; exact_mod_cast h2
  have hsign : ∀ (c : Bool) (z : ℤ) (u : ℝ),
      evanTrig c ((z : ℝ) * u) =
        (if 0 ≤ z then (1 : ℝ) else if c then 1 else -1) *
          evanTrig c ((z.natAbs : ℝ) * u) := fun c z u => by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte, one_mul]
      rw [show (z : ℝ) = (z.natAbs : ℝ) by rw [← habs_z, abs_of_nonneg (by exact_mod_cast hz)]]
    · simp only [hz, ↓reduceIte]
      rw [show (z : ℝ) = -(z.natAbs : ℝ) by
        rw [← habs_z, abs_of_neg (by exact_mod_cast lt_of_not_ge hz), neg_neg],
        neg_mul, evanTrig_neg]
  set s₁ : ℝ := if 0 ≤ z₁ then 1 else if c₁ then 1 else -1
  set s₂ : ℝ := if 0 ≤ z₂ then 1 else if c₂ then 1 else -1
  have hs1 : |s₁| = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hs2 : |s₂| = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
  have hpt : ∀ x : R3, F x *
      evanTrig c₁ ((z₁ : ℝ) * (Real.pi * (x 1 + L / 2) / L)) *
      evanTrig c₂ ((z₂ : ℝ) * (Real.pi * (x 2 + L / 2) / L)) =
      (s₁ * s₂) * (F x *
        (if c₁ then Real.cos (Real.pi * (z₁.natAbs : ℝ) * (x 1 + L / 2) / L)
         else Real.sin (Real.pi * (z₁.natAbs : ℝ) * (x 1 + L / 2) / L)) *
        (if c₂ then Real.cos (Real.pi * (z₂.natAbs : ℝ) * (x 2 + L / 2) / L)
         else Real.sin (Real.pi * (z₂.natAbs : ℝ) * (x 2 + L / 2) / L))) := fun x => by
    rw [hsign c₁ z₁, hsign c₂ z₂,
      show (z₁.natAbs : ℝ) * (Real.pi * (x 1 + L / 2) / L) =
        Real.pi * (z₁.natAbs : ℝ) * (x 1 + L / 2) / L by ring,
      show (z₂.natAbs : ℝ) * (Real.pi * (x 2 + L / 2) / L) =
        Real.pi * (z₂.natAbs : ℝ) * (x 2 + L / 2) / L by ring]
    unfold evanTrig; dsimp only [s₁, s₂]; ring
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    abs_mul, abs_mul, hs1, hs2, mul_one, one_mul]
  exact hRL c₁ c₂ z₁.natAbs z₂.natAbs hbig_nat

/-- Helper: `evanFreqSum` of `ℕ`-valued modes is a cast of an integer `ℤ`. -/
private lemma evanFreqSum_nat_eq_int {m : ℕ} (f : Fin (m + 1) → ℕ) (fs : ℕ)
    (σ : (Fin (m + 1) → Bool) × Bool) :
    ∃ z : ℤ, evanFreqSum (fun i => (f i : ℝ)) (fs : ℝ) σ = (z : ℝ) := by
  refine ⟨(∑ i : Fin (m + 1), (if σ.1 i then (1 : ℤ) else -1) * (f i : ℤ)) +
      (if σ.2 then (1 : ℤ) else -1) * (fs : ℤ), ?_⟩
  unfold evanFreqSum boolSign; push_cast
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => by cases σ.1 i <;> simp)
    (by cases σ.2 <;> simp)

/-- Helper: non-resonant sign gap for `evanFreqSum` of `evanRotA`/`evanRotAs` and
  `evanRotB`/`evanRotBs`. -/
private lemma evanRot_freqSum_gap (dir : Fin 3) {m N D P Q : ℕ}
    (hD : (D : ℝ) ≤ (N : ℝ) / 3) {σ : (Fin (m + 1) → Bool) × Bool} (hσ : evanIsNonRes m σ) :
    (1 / 2 : ℝ) * (N : ℝ) ≤
      |evanFreqSum (fun i => (evanRotA dir m N D i : ℝ))
        ((∑ i : Fin (m + 1), (evanRotA dir m N D i : ℝ)) + (P : ℝ)) σ| ∧
    (1 / 2 : ℝ) * (N : ℝ) ≤
      |evanFreqSum (fun i => (evanRotB dir m N D i : ℝ))
        ((∑ i : Fin (m + 1), (evanRotB dir m N D i : ℝ)) + (Q : ℝ)) σ| := by
  have hAs : ((∑ i : Fin (m + 1), (evanRotA dir m N D i : ℝ)) + (P : ℝ)) =
      (evanRotAs dir m N D P : ℝ) := by unfold evanRotAs; push_cast; rfl
  have hBs : ((∑ i : Fin (m + 1), (evanRotB dir m N D i : ℝ)) + (Q : ℝ)) =
      (evanRotBs dir m N D Q : ℝ) := by unfold evanRotBs; push_cast; rfl
  rw [hAs, hBs]; unfold evanFreqSum boolSign
  exact evanRot_transverse_sign_gap dir hD σ.1 σ.2 hσ

/-- Shared helper: converts `evanRot_rate_and_mode_bounds` into `R_ax`, `exp(R_ax * L) ≤
  3 exp((n+2)L)`,
and the unified axial error bound `E_ax ≤ exp((n+2)L) * (500 L (1 + 1/π) (m+1) U² / √N)`. -/
private lemma evanRot_axial_err_summary {L γ₁ γs U : ℝ} {m N n_lap : ℕ}
    (hL : 0 < L) (hN4 : (4 : ℝ) ≤ (N : ℝ)) (hU1 : (1 : ℝ) ≤ U)
    (hγ1_lo : (Real.pi / (2 * L)) * (N : ℝ) ≤ γ₁)
    (hγs_lo : (Real.pi / (2 * L)) * ((m : ℝ) + 1) * (N : ℝ) ≤ γs)
    (hrate : |((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      (40 * Real.pi / L) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ))
    (hN_rate : (40 * Real.pi) * ((m : ℝ) + 1) * U ^ 2 ≤ Real.sqrt (N : ℝ)) :
    let R_ax : ℝ := 1 + (n_lap : ℝ) + 1 / L
    max (((m : ℝ) + 1) * γ₁ - γs) (1 + (n_lap : ℝ)) ≤ R_ax ∧
    Real.exp (R_ax * L) ≤ 3 * Real.exp (((n_lap : ℝ) + 2) * L) ∧
    Real.exp (R_ax * L) * (((m : ℝ) + 1) / (2 * γ₁) + 1 / (2 * γs) +
        L ^ 2 * |((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))|) ≤
      Real.exp (((n_lap : ℝ) + 2) * L) *
        (500 * L * (1 + 1 / Real.pi) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)) := by
  intro R_ax
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN4]
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hN4])).trans_eq (Real.sqrt_sq hN_pos.le)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hU2_ge1 : (1 : ℝ) ≤ U ^ 2 := by nlinarith only [hU1]
  have hrate_L_le1 : L * |((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))| ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hrate hL.le
    rw [show L * ((40 * Real.pi / L) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)) =
      (40 * Real.pi * ((m : ℝ) + 1) * U ^ 2) / Real.sqrt (N : ℝ) by field_simp [hL.ne']] at h1
    exact h1.trans ((div_le_one hsqN_pos).mpr hN_rate)
  have hRax_ge : max (((m : ℝ) + 1) * γ₁ - γs) (1 + (n_lap : ℝ)) ≤ R_ax := by
    refine max_le ?_ (by dsimp only [R_ax]; linarith [one_div_pos.mpr hL])
    have h1 : ((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ)) ≤ 1 / L := by
      rw [le_div_iff₀ hL]
      linarith only [mul_le_mul_of_nonneg_left
        (le_abs_self (((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ)))) hL.le, hrate_L_le1]
    dsimp only [R_ax]; linarith only [h1]
  have hexp_Rax : Real.exp (R_ax * L) ≤ 3 * Real.exp (((n_lap : ℝ) + 2) * L) := by
    rw [show R_ax * L = 1 + (1 + (n_lap : ℝ)) * L by dsimp only [R_ax]; field_simp [hL.ne']; ring,
      Real.exp_add]
    exact mul_le_mul (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num)))
      (Real.exp_le_exp.mpr (by nlinarith only [hL])) (Real.exp_pos _).le (by norm_num)
  refine ⟨hRax_ge, hexp_Rax, ?_⟩
  have h2γ1 : (Real.pi / L) * (N : ℝ) ≤ 2 * γ₁ := by
    have h := mul_le_mul_of_nonneg_left hγ1_lo zero_le_two
    linarith only [h, show 2 * (Real.pi / (2 * L) * (N : ℝ)) = (Real.pi / L) * (N : ℝ) by ring]
  have h2γs : (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) ≤ 2 * γs := by
    have h := mul_le_mul_of_nonneg_left hγs_lo zero_le_two
    linarith only [h, show 2 * (Real.pi / (2 * L) * ((m : ℝ) + 1) * (N : ℝ)) =
      (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) by ring]
  have hγ1_pos : 0 < γ₁ := by
    have h0 : 0 < (Real.pi / L) * (N : ℝ) := by positivity
    linarith only [h0, h2γ1]
  have hγs_pos : 0 < γs := by
    have h0 : 0 < (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) := by positivity
    linarith only [h0, h2γs]
  have h1 : ((m : ℝ) + 1) / (2 * γ₁) ≤ (L / Real.pi) * ((m : ℝ) + 1) / Real.sqrt (N : ℝ) := by
    have hge : (Real.pi / L) * Real.sqrt (N : ℝ) ≤ 2 * γ₁ :=
      (mul_le_mul_of_nonneg_left hsqN_le (div_pos Real.pi_pos hL).le).trans h2γ1
    exact (div_le_div_of_nonneg_left hm1_pos.le (by positivity) hge).trans_eq
      (by field_simp [hL.ne', Real.pi_ne_zero, hsqN_pos.ne'])
  have h2 : 1 / (2 * γs) ≤ (L / Real.pi) / Real.sqrt (N : ℝ) := by
    have hN_le_mN : Real.sqrt (N : ℝ) ≤ ((m : ℝ) + 1) * (N : ℝ) := by
      nlinarith only [hsqN_le, hm1_ge1, hN_pos]
    have hge : (Real.pi / L) * Real.sqrt (N : ℝ) ≤ 2 * γs :=
      (mul_le_mul_of_nonneg_left hN_le_mN (div_pos Real.pi_pos hL).le).trans
        (by linarith only [h2γs, show (Real.pi / L) * (((m : ℝ) + 1) * (N : ℝ)) =
          (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) by ring])
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hge).trans_eq
      (by field_simp [hL.ne', Real.pi_ne_zero, hsqN_pos.ne'])
  have h3 : L ^ 2 * |((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      40 * Real.pi * L * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hrate (sq_nonneg L)).trans_eq (by
      field_simp [hL.ne', hsqN_pos.ne'])
  have hsum_le : ((m : ℝ) + 1) / (2 * γ₁) + 1 / (2 * γs) +
      L ^ 2 * |((m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      (2 * (L / Real.pi) + 40 * Real.pi * L) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ) := by
    have ha := div_le_div_of_nonneg_right (le_mul_of_one_le_right
      (by positivity : 0 ≤ (L / Real.pi) * ((m : ℝ) + 1)) hU2_ge1) hsqN_pos.le
    have hmU2 : (1 : ℝ) ≤ ((m : ℝ) + 1) * U ^ 2 := by nlinarith only [hm1_ge1, hU2_ge1]
    have hb : (L / Real.pi) / Real.sqrt (N : ℝ) ≤
        (L / Real.pi) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ) :=
      (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity : 0 ≤ L / Real.pi) hmU2)
        hsqN_pos.le).trans_eq (by ring)
    linarith only [h1, h2, h3, ha, hb, show (L / Real.pi) * ((m : ℝ) +
      1) * U ^ 2 / Real.sqrt (N : ℝ) +
      (L / Real.pi) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ) +
      40 * Real.pi * L * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ) =
      (2 * (L / Real.pi) + 40 * Real.pi * L) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ) by ring]
  have hconst : 3 * (2 * (L / Real.pi) + 40 * Real.pi * L) ≤ 500 * L * (1 + 1 / Real.pi) := by
    have h1' : 6 * (L / Real.pi) ≤ 500 * L * (1 / Real.pi) := by
      have : 0 ≤ L / Real.pi := by positivity
      linarith only [this, show 500 * L * (1 / Real.pi) = 500 * (L / Real.pi) by ring]
    have h2' : 120 * Real.pi * L ≤ 500 * L := by nlinarith only [Real.pi_lt_four, hL]
    linarith only [h1', h2', show 3 * (2 * (L / Real.pi) + 40 * Real.pi * L) =
      6 * (L / Real.pi) + 120 * Real.pi * L by ring,
      show 500 * L * (1 + 1 / Real.pi) = 500 * L + 500 * L * (1 / Real.pi) by ring]
  refine (mul_le_mul hexp_Rax hsum_le (by positivity) (by positivity)).trans ?_
  calc _ = (3 * (2 * (L / Real.pi) + 40 * Real.pi * L)) *
          (Real.exp (((n_lap : ℝ) + 2) * L) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hconst (by positivity)).trans_eq (by ring)

/-- Shared helper: `A_i, B_i ≤ 3 N`, continuity, and sup bounds on the 4 transverse trig products
`P1, P2, D1, D2`. -/
private lemma evanRot_trig_factors_props (dir : Fin 3) {L : ℝ} (_hL : 0 < L)
    {m N D P Q : ℕ} (hD : (D : ℝ) ≤ (N : ℝ) / 3) :
    let A := evanRotA dir m N D
    let B := evanRotB dir m N D
    let As := evanRotAs dir m N D P
    let Bs := evanRotBs dir m N D Q
    let P1 : R3 → ℝ :=
      fun x => (∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
      Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)
    let P2 : R3 → ℝ :=
      fun x => (∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
      Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)
    let D1 : R3 → ℝ := fun x => (∑ i : Fin (m + 1), (A i : ℝ) *
      Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
      ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
      Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)
    let D2 : R3 → ℝ := fun x => (∑ i : Fin (m + 1), (B i : ℝ) *
      Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
      ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) *
      Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)
    (∑ i : Fin (m + 1), |(A i : ℝ)| ≤ 3 * ((m : ℝ) + 1) * (N : ℝ)) ∧
    (∑ i : Fin (m + 1), |(B i : ℝ)| ≤ 3 * ((m : ℝ) + 1) * (N : ℝ)) ∧
    Continuous P1 ∧ Continuous P2 ∧ Continuous D1 ∧ Continuous D2 ∧
    (∀ x, |P1 x| ≤ 1) ∧ (∀ x, |P2 x| ≤ 1) ∧
    (∀ x, |D1 x| ≤ 3 * ((m : ℝ) + 1) * (N : ℝ)) ∧
    (∀ x, |D2 x| ≤ 3 * ((m : ℝ) + 1) * (N : ℝ)) := by
  intro A B As Bs P1 P2 D1 D2
  have ⟨_, hα_hi, _, hβ_hi⟩ := evanRot_ab_bounds dir
  have hαr : (evanRotAlpha dir : ℝ) ≤ 2 := by exact_mod_cast hα_hi
  have hβr : (evanRotBeta dir : ℝ) ≤ 2 := by exact_mod_cast hβ_hi
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hA_hi : ∀ i : Fin (m + 1), (A i : ℝ) ≤ 3 * (N : ℝ) := fun i => by
    dsimp only [A, evanRotA]; split_ifs
    · push_cast; nlinarith only [hαr, hβr, hD, Nat.cast_nonneg (α := ℝ) D, hN_nn]
    · have hr : ((evanRotAlpha dir * N - evanRotBeta dir * D : ℕ) : ℝ) ≤
          (evanRotAlpha dir : ℝ) * (N : ℝ) := by exact_mod_cast Nat.sub_le _ _
      nlinarith only [hr, hαr, hN_nn]
  have hB_hi : ∀ i : Fin (m + 1), (B i : ℝ) ≤ 3 * (N : ℝ) := fun i => by
    dsimp only [B, evanRotB]; split_ifs
    · have hr : ((evanRotBeta dir * N - evanRotAlpha dir * D : ℕ) : ℝ) ≤
          (evanRotBeta dir : ℝ) * (N : ℝ) := by exact_mod_cast Nat.sub_le _ _
      nlinarith only [hr, hβr, hN_nn]
    · push_cast; nlinarith only [hαr, hβr, hD, Nat.cast_nonneg (α := ℝ) D, hN_nn]
  have hsA : ∑ i : Fin (m + 1), |(A i : ℝ)| ≤ 3 * ((m : ℝ) + 1) * (N : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ => 3 * (N : ℝ)) fun i _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hA_hi i
  have hsB : ∑ i : Fin (m + 1), |(B i : ℝ)| ≤ 3 * ((m : ℝ) + 1) * (N : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ => 3 * (N : ℝ)) fun i _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hB_hi i
  have hx1_c : Continuous (fun x : R3 => x 1 + L / 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const
  have hx2_c : Continuous (fun x : R3 => x 2 + L / 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const
  have hP1_c : Continuous P1 :=
    (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp
      ((continuous_const.mul hx1_c).div_const L)).mul
      (Real.continuous_sin.comp ((continuous_const.mul hx1_c).div_const L))
  have hP2_c : Continuous P2 :=
    (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp
      ((continuous_const.mul hx2_c).div_const L)).mul
      (Real.continuous_sin.comp ((continuous_const.mul hx2_c).div_const L))
  have hD1_c : Continuous D1 :=
    (dfc_continuous_finset_sum _ fun i _ =>
      (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul hx1_c).div_const
        L))).mul
        (continuous_finsetProd _ fun j _ =>
          Real.continuous_sin.comp ((continuous_const.mul hx1_c).div_const L))).mul
      (Real.continuous_sin.comp ((continuous_const.mul hx1_c).div_const L))
  have hD2_c : Continuous D2 :=
    (dfc_continuous_finset_sum _ fun i _ =>
      (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul hx2_c).div_const
        L))).mul
        (continuous_finsetProd _ fun j _ =>
          Real.continuous_sin.comp ((continuous_const.mul hx2_c).div_const L))).mul
      (Real.continuous_sin.comp ((continuous_const.mul hx2_c).div_const L))
  refine ⟨hsA, hsB, hP1_c, hP2_c, hD1_c, hD2_c, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · dsimp only [P1]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => Real.abs_sin_le_one _)) (Real.abs_sin_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq
      (mul_one _)
  · dsimp only [P2]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => Real.abs_sin_le_one _)) (Real.abs_sin_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq
      (mul_one _)
  · dsimp only [D1]; rw [abs_mul]
    have hs : |∑ i : Fin (m + 1), (A i : ℝ) * Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)| ≤
        3 * ((m : ℝ) + 1) * (N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ => 3 * (N : ℝ)) fun i _ => ?_).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring))
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Finset.abs_prod]
      have h1 : (A i : ℝ) * |Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)| ≤ 3 * (N : ℝ) :=
        (mul_le_mul (hA_hi i) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      exact (mul_le_mul h1
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_sin_le_one _))
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul hs (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one
                                                                      _)
  · dsimp only [D2]; rw [abs_mul]
    have hs : |∑ i : Fin (m + 1), (B i : ℝ) * Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)| ≤
        3 * ((m : ℝ) + 1) * (N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ => 3 * (N : ℝ)) fun i _ => ?_).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring))
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Finset.abs_prod]
      have h1 : (B i : ℝ) * |Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)| ≤ 3 * (N : ℝ) :=
        (mul_le_mul (hB_hi i) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      exact (mul_le_mul h1
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_sin_le_one _))
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul hs (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one
                                                                      _)

/-- Shared helper: transverse double decomposition for `P1 * P2` (`prod × prod`) against `W *
  exp`. -/
private lemma evanRot_prod_prod_decomp_err (dir : Fin 3) {L E_sp : ℝ} (hL : 0 < L) (hEsp : 0 ≤ E_sp)
    {m N D P Q n_lap : ℕ} {W : R3 → ℝ} (hW_c : Continuous W)
    (hsp : ∀ (Ω₁ Ω₂ : ℝ),
      ((∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
          Ω₁ = evanFreqSum (fun i => (evanRotA dir m N D i : ℝ)) (evanRotAs dir m N D P : ℝ) σ) ∨
        (∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
          Ω₂ = evanFreqSum (fun i => (evanRotB dir m N D i : ℝ)) (evanRotBs dir m N D Q : ℝ) σ)) →
      (Ω₁ = (P : ℝ) ∨ ∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
        Ω₁ = evanFreqSum (fun i => (evanRotA dir m N D i : ℝ)) (evanRotAs dir m N D P : ℝ) σ) →
      (Ω₂ = (Q : ℝ) ∨ ∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
        Ω₂ = evanFreqSum (fun i => (evanRotB dir m N D i : ℝ)) (evanRotBs dir m N D Q : ℝ) σ) →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig (decide (m % 2 = 0)) (Ω₁ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig (decide (m % 2 = 0)) (Ω₂ * (Real.pi * (x 2 + L / 2) / L))| ≤ E_sp) :
    let A := evanRotA dir m N D
    let B := evanRotB dir m N D
    let As := evanRotAs dir m N D P
    let Bs := evanRotBs dir m N D Q
    let c_m := decide (m % 2 = 0)
    |(∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
         ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) -
      (1 / (2 : ℝ) ^ (2 * m + 2)) * evanRawMom L W c_m c_m P Q n_lap| ≤ 4 * E_sp := by
  intro A B As Bs c_m
  set T₁ : ℝ → ℝ := fun u => (∏ i : Fin (m + 1), Real.sin ((A i : ℝ) * u)) * Real.sin ((As : ℝ) * u)
  set T₂ : ℝ → ℝ := fun u => (∏ i : Fin (m + 1), Real.sin ((B i : ℝ) * u)) * Real.sin ((Bs : ℝ) * u)
  have hAs : ((∑ i : Fin (m + 1), (A i : ℝ)) + (P : ℝ)) = (As : ℝ) := by
    dsimp only [As, evanRotAs]; push_cast; rfl
  have hBs : ((∑ i : Fin (m + 1), (B i : ℝ)) + (Q : ℝ)) = (Bs : ℝ) := by
    dsimp only [Bs, evanRotBs]; push_cast; rfl
  have hT1_c : Continuous T₁ :=
    (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp (continuous_const.mul
      continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hT2_c : Continuous T₂ :=
    (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp (continuous_const.mul
      continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hdecomp := evanRot_double_decomp_integral_err hL (m := m) (c₁ := c_m) (c₂ := c_m)
    (r₁ := evanProdSign m / (2 : ℝ) ^ (m + 1)) (r₂ := evanProdSign m / (2 : ℝ) ^ (m + 1))
    (f₁ := fun i => (A i : ℝ)) (f₂ := fun i => (B i : ℝ)) (R₁ := (P : ℝ)) (R₂ := (Q : ℝ))
    (cS₁ := evanProdCoeff m) (cS₂ := evanProdCoeff m)
    (M₁ := 1 / (2 : ℝ) ^ (m + 1)) (M₂ := 1 / (2 : ℝ) ^ (m + 1)) (E_sp := E_sp)
    (by positivity) (by positivity) hEsp hW_c n_lap hT1_c hT2_c
    (fun u => by dsimp only [T₁]; rw [← hAs]; exact evanRot_prod_sin_decomp m _ _ u)
    (fun u => by dsimp only [T₂]; rw [← hBs]; exact evanRot_prod_sin_decomp m _ _ u)
    (by rw [abs_div, abs_evanProdSign, abs_of_pos (by positivity)])
    (by rw [abs_div, abs_evanProdSign, abs_of_pos (by positivity)])
    (fun σ _ => by
      rw [abs_evanProdCoeff]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    (fun σ _ => by
      rw [abs_evanProdCoeff]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    (fun σ hσ => by rw [hAs]; exact hsp _ _ (Or.inl ⟨σ, hσ, rfl⟩) (Or.inr ⟨σ, hσ,
                      rfl⟩) (Or.inl rfl))
    (fun σ hσ => by rw [hBs]; exact hsp _ _ (Or.inr ⟨σ, hσ, rfl⟩) (Or.inl rfl) (Or.inr ⟨σ, hσ,
                      rfl⟩))
    (fun σ₁ hσ₁ σ₂ hσ₂ => by
      rw [hAs, hBs]; exact hsp _ _ (Or.inl ⟨σ₁, hσ₁, rfl⟩) (Or.inr ⟨σ₁, hσ₁, rfl⟩) (Or.inr ⟨σ₂,
        hσ₂, rfl⟩))
  have hlhs : (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      (T₁ (Real.pi * (x 1 + L / 2) / L) * T₂ (Real.pi * (x 2 + L / 2) / L))) =
      ∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
         ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L))) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only [T₁, T₂]; congr 1; congr 1
      · congr 1
        · exact Finset.prod_congr rfl fun i _ => by congr 1; ring
        · congr 1; ring
      · congr 1
        · exact Finset.prod_congr rfl fun i _ => by congr 1; ring
        · congr 1; ring)
  have hr : (evanProdSign m / (2 : ℝ) ^ (m + 1)) * (evanProdSign m / (2 : ℝ) ^ (m + 1)) =
      1 / (2 : ℝ) ^ (2 * m + 2) := by
    rw [div_mul_div_comm, ← sq, evanProdSign_sq, ← pow_add, show (m + 1) + (m + 1) =
      2 * m + 2 by omega]
  have hmom : (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      evanTrig c_m ((P : ℝ) * (Real.pi * (x 1 + L / 2) / L)) *
      evanTrig c_m ((Q : ℝ) * (Real.pi * (x 2 + L / 2) / L))) =
      evanRawMom L W c_m c_m P Q n_lap := by
    unfold evanRawMom
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show (P : ℝ) * (Real.pi * (x 1 + L / 2) / L) =
      Real.pi * (P : ℝ) * (x 1 + L / 2) / L by ring,
      show (Q : ℝ) * (Real.pi * (x 2 + L / 2) / L) = Real.pi * (Q : ℝ) * (x 2 + L / 2) / L by ring]
  have h4 : (4 : ℝ) ^ (m + 2) * (1 / (2 : ℝ) ^ (m + 1)) * (1 / (2 : ℝ) ^ (m + 1)) * E_sp =
    4 * E_sp := by
    rw [show (4 : ℝ) ^ (m + 2) = (2 : ℝ) ^ (2 * m + 4) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, show 2 * (m + 2) = 2 * m + 4 by omega],
      show 2 * m + 4 = (m + 1) + (m + 1) + 2 by omega, pow_add, pow_add]
    field_simp; ring
  rwa [hlhs, hr, hmom, h4] at hdecomp

/-- Shared helper: transverse double decomposition for `D1 * P2` (`deriv × prod`) and `P1 *
  D2` (`prod × deriv`). -/
private lemma evanRot_deriv_prod_decomp_err (dir : Fin 3) {L E_sp : ℝ} (hL : 0 < L) (hEsp : 0 ≤
  E_sp)
    {m N D P Q n_lap : ℕ} (hD : (D : ℝ) ≤ (N : ℝ) / 3)
    {W₁ W₂ : R3 → ℝ} (hW1_c : Continuous W₁) (hW2_c : Continuous W₂)
    (hsp1 : ∀ (Ω₁ Ω₂ : ℝ),
      ((∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
          Ω₁ = evanFreqSum (fun i => (evanRotA dir m N D i : ℝ)) (evanRotAs dir m N D P : ℝ) σ) ∨
        (∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
          Ω₂ = evanFreqSum (fun i => (evanRotB dir m N D i : ℝ)) (evanRotBs dir m N D Q : ℝ) σ)) →
      (Ω₁ = (P : ℝ) ∨ ∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
        Ω₁ = evanFreqSum (fun i => (evanRotA dir m N D i : ℝ)) (evanRotAs dir m N D P : ℝ) σ) →
      (Ω₂ = (Q : ℝ) ∨ ∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
        Ω₂ = evanFreqSum (fun i => (evanRotB dir m N D i : ℝ)) (evanRotBs dir m N D Q : ℝ) σ) →
      |∫ x in boxSetND b3 L, W₁ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig (!(decide (m % 2 = 0))) (Ω₁ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig (decide (m % 2 = 0)) (Ω₂ * (Real.pi * (x 2 + L / 2) / L))| ≤ E_sp)
    (hsp2 : ∀ (Ω₁ Ω₂ : ℝ),
      ((∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
          Ω₁ = evanFreqSum (fun i => (evanRotA dir m N D i : ℝ)) (evanRotAs dir m N D P : ℝ) σ) ∨
        (∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
          Ω₂ = evanFreqSum (fun i => (evanRotB dir m N D i : ℝ)) (evanRotBs dir m N D Q : ℝ) σ)) →
      (Ω₁ = (P : ℝ) ∨ ∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
        Ω₁ = evanFreqSum (fun i => (evanRotA dir m N D i : ℝ)) (evanRotAs dir m N D P : ℝ) σ) →
      (Ω₂ = (Q : ℝ) ∨ ∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
        Ω₂ = evanFreqSum (fun i => (evanRotB dir m N D i : ℝ)) (evanRotBs dir m N D Q : ℝ) σ) →
      |∫ x in boxSetND b3 L, W₂ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig (decide (m % 2 = 0)) (Ω₁ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig (!(decide (m % 2 = 0))) (Ω₂ * (Real.pi * (x 2 + L / 2) / L))| ≤ E_sp) :
    let A := evanRotA dir m N D
    let B := evanRotB dir m N D
    let As := evanRotAs dir m N D P
    let Bs := evanRotBs dir m N D Q
    let c_m := decide (m % 2 = 0)
    let M_D : ℝ := 3 * ((m : ℝ) + 1) * (N : ℝ)
    |(∫ x in boxSetND b3 L, W₁ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (((∑ i : Fin (m + 1), (A i : ℝ) * Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
            ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
         ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) -
      ((-1 : ℝ) ^ m * (∑ i : Fin (m + 1), (A i : ℝ)) / (2 : ℝ) ^ (2 * m + 2)) *
        evanRawMom L W₁ (!c_m) c_m P Q n_lap| ≤ 4 * M_D * E_sp ∧
    |(∫ x in boxSetND b3 L, W₂ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
         ((∑ i : Fin (m + 1), (B i : ℝ) * Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
            ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) -
      ((-1 : ℝ) ^ m * (∑ i : Fin (m + 1), (B i : ℝ)) / (2 : ℝ) ^ (2 * m + 2)) *
        evanRawMom L W₂ c_m (!c_m) P Q n_lap| ≤ 4 * M_D * E_sp := by
  intro A B As Bs c_m M_D
  have ⟨hsA, hsB, _, _, _, _, _, _, _, _⟩ := evanRot_trig_factors_props dir hL (m := m) (P :=
    P) (Q := Q) hD
  have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
  set T_P1 : ℝ → ℝ :=
    fun u => (∏ i : Fin (m + 1), Real.sin ((A i : ℝ) * u)) * Real.sin ((As : ℝ) * u)
  set T_P2 : ℝ → ℝ :=
    fun u => (∏ i : Fin (m + 1), Real.sin ((B i : ℝ) * u)) * Real.sin ((Bs : ℝ) * u)
  set T_D1 : ℝ → ℝ := fun u => (∑ i : Fin (m + 1), (A i : ℝ) * Real.cos ((A i : ℝ) * u) *
      ∏ j ∈ Finset.univ.erase i, Real.sin ((A j : ℝ) * u)) * Real.sin ((As : ℝ) * u)
  set T_D2 : ℝ → ℝ := fun u => (∑ i : Fin (m + 1), (B i : ℝ) * Real.cos ((B i : ℝ) * u) *
      ∏ j ∈ Finset.univ.erase i, Real.sin ((B j : ℝ) * u)) * Real.sin ((Bs : ℝ) * u)
  have hAs : ((∑ i : Fin (m + 1), (A i : ℝ)) + (P : ℝ)) = (As : ℝ) := by
    dsimp only [As, evanRotAs]; push_cast; rfl
  have hBs : ((∑ i : Fin (m + 1), (B i : ℝ)) + (Q : ℝ)) = (Bs : ℝ) := by
    dsimp only [Bs, evanRotBs]; push_cast; rfl
  have hTP1_c : Continuous T_P1 :=
    (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp (continuous_const.mul
      continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hTP2_c : Continuous T_P2 :=
    (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp (continuous_const.mul
      continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hTD1_c : Continuous T_D1 :=
    (dfc_continuous_finset_sum _ fun i _ => (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (continuous_finsetProd _ fun j _ => Real.continuous_sin.comp (continuous_const.mul
        continuous_id))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hTD2_c : Continuous T_D2 :=
    (dfc_continuous_finset_sum _ fun i _ => (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (continuous_finsetProd _ fun j _ => Real.continuous_sin.comp (continuous_const.mul
        continuous_id))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have h4eq : (4 : ℝ) ^ (m + 2) * (M_D / (2 : ℝ) ^ (m + 1)) * (1 / (2 : ℝ) ^ (m + 1)) * E_sp =
      4 * M_D * E_sp := by
    rw [show (4 : ℝ) ^ (m + 2) = (2 : ℝ) ^ (2 * m + 4) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, show 2 * (m + 2) = 2 * m + 4 by omega],
      show 2 * m + 4 = (m + 1) + (m + 1) + 2 by omega, pow_add, pow_add]
    field_simp; ring
  constructor
  · have hdecomp := evanRot_double_decomp_integral_err hL (m := m) (c₁ := !c_m) (c₂ := c_m)
      (r₁ := ((-1 : ℝ) ^ m * evanProdSign m / (2 : ℝ) ^ (m + 1)) * ∑ i : Fin (m + 1), (A i : ℝ))
      (r₂ := evanProdSign m / (2 : ℝ) ^ (m + 1))
      (f₁ := fun i => (A i : ℝ)) (f₂ := fun i => (B i : ℝ)) (R₁ := (P : ℝ)) (R₂ := (Q : ℝ))
      (cS₁ := evanDerivCoeff (fun i => (A i : ℝ))) (cS₂ := evanProdCoeff m)
      (M₁ := M_D / (2 : ℝ) ^ (m + 1)) (M₂ := 1 / (2 : ℝ) ^ (m + 1)) (E_sp := E_sp)
      (by positivity) (by positivity) hEsp hW1_c n_lap hTD1_c hTP2_c
      (fun u => by dsimp only [T_D1]; rw [← hAs]; exact evanRot_deriv_sin_decomp m _ _ u)
      (fun u => by dsimp only [T_P2]; rw [← hBs]; exact evanRot_prod_sin_decomp m _ _ u)
      (by
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_evanProdSign,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)),
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right ((Finset.sum_le_sum fun i _ => le_abs_self _).trans hsA)
          (by positivity))
      (by rw [abs_div, abs_evanProdSign, abs_of_pos (by positivity)])
      (fun σ _ => (abs_evanDerivCoeff_le _ σ).trans (by
        rw [one_div_mul_eq_div]
        exact (div_le_div_of_nonneg_right hsA (by positivity)).trans
          (div_le_div_of_nonneg_left hMD_nn (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega)))))
      (fun σ _ => by
        rw [abs_evanProdCoeff]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega)))
      (fun σ hσ => by rw [hAs]; exact hsp1 _ _ (Or.inl ⟨σ, hσ, rfl⟩) (Or.inr ⟨σ, hσ,
                        rfl⟩) (Or.inl rfl))
      (fun σ hσ => by rw [hBs]; exact hsp1 _ _ (Or.inr ⟨σ, hσ, rfl⟩) (Or.inl rfl) (Or.inr ⟨σ, hσ,
                        rfl⟩))
      (fun σ₁ hσ₁ σ₂ hσ₂ => by
        rw [hAs, hBs]; exact hsp1 _ _ (Or.inl ⟨σ₁, hσ₁, rfl⟩) (Or.inr ⟨σ₁, hσ₁, rfl⟩) (Or.inr ⟨σ₂,
          hσ₂, rfl⟩))
    have hlhs : (∫ x in boxSetND b3 L, W₁ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (T_D1 (Real.pi * (x 1 + L / 2) / L) * T_P2 (Real.pi * (x 2 + L / 2) / L))) =
        ∫ x in boxSetND b3 L, W₁ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
          (((∑ i : Fin (m + 1), (A i : ℝ) * Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
              ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
            Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
           ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
            Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L))) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [T_D1, T_P2]; congr 1; congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; · congr 2; ring
            · exact Finset.prod_congr rfl fun j _ => by congr 1; ring
          · congr 1; ring
        · congr 1
          · exact Finset.prod_congr rfl fun i _ => by congr 1; ring
          · congr 1; ring)
    have hr : ((-1 : ℝ) ^ m * evanProdSign m / (2 : ℝ) ^ (m + 1)) * (∑ i : Fin (m + 1), (A i : ℝ)) *
        (evanProdSign m / (2 : ℝ) ^ (m + 1)) =
        (-1 : ℝ) ^ m * (∑ i : Fin (m + 1), (A i : ℝ)) / (2 : ℝ) ^ (2 * m + 2) := by
      have hsq : evanProdSign m * evanProdSign m = 1 := by rw [← sq, evanProdSign_sq]
      have h2 : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 2) := by
        rw [← pow_add, show (m + 1) + (m + 1) = 2 * m + 2 by omega]
      calc _ = (-1 : ℝ) ^ m * (evanProdSign m * evanProdSign m) * (∑ i : Fin (m + 1), (A i : ℝ)) /
            ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) := by ring
        _ = _ := by rw [hsq, h2, mul_one]
    have hmom : (∫ x in boxSetND b3 L, W₁ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig (!c_m) ((P : ℝ) * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig c_m ((Q : ℝ) * (Real.pi * (x 2 + L / 2) / L))) =
        evanRawMom L W₁ (!c_m) c_m P Q n_lap := by
      unfold evanRawMom
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [show (P : ℝ) * (Real.pi * (x 1 + L / 2) / L) =
        Real.pi * (P : ℝ) * (x 1 + L / 2) / L by ring,
        show (Q : ℝ) * (Real.pi * (x 2 + L / 2) / L) =
          Real.pi * (Q : ℝ) * (x 2 + L / 2) / L by ring]
    rwa [hlhs, hr, hmom, h4eq] at hdecomp
  · have hdecomp := evanRot_double_decomp_integral_err hL (m := m) (c₁ := c_m) (c₂ := !c_m)
      (r₁ := evanProdSign m / (2 : ℝ) ^ (m + 1))
      (r₂ := ((-1 : ℝ) ^ m * evanProdSign m / (2 : ℝ) ^ (m + 1)) * ∑ i : Fin (m + 1), (B i : ℝ))
      (f₁ := fun i => (A i : ℝ)) (f₂ := fun i => (B i : ℝ)) (R₁ := (P : ℝ)) (R₂ := (Q : ℝ))
      (cS₁ := evanProdCoeff m) (cS₂ := evanDerivCoeff (fun i => (B i : ℝ)))
      (M₁ := 1 / (2 : ℝ) ^ (m + 1)) (M₂ := M_D / (2 : ℝ) ^ (m + 1)) (E_sp := E_sp)
      (by positivity) (by positivity) hEsp hW2_c n_lap hTP1_c hTD2_c
      (fun u => by dsimp only [T_P1]; rw [← hAs]; exact evanRot_prod_sin_decomp m _ _ u)
      (fun u => by dsimp only [T_D2]; rw [← hBs]; exact evanRot_deriv_sin_decomp m _ _ u)
      (by rw [abs_div, abs_evanProdSign, abs_of_pos (by positivity)])
      (by
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_evanProdSign,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)),
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right ((Finset.sum_le_sum fun i _ => le_abs_self _).trans hsB)
          (by positivity))
      (fun σ _ => by
        rw [abs_evanProdCoeff]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega)))
      (fun σ _ => (abs_evanDerivCoeff_le _ σ).trans (by
        rw [one_div_mul_eq_div]
        exact (div_le_div_of_nonneg_right hsB (by positivity)).trans
          (div_le_div_of_nonneg_left hMD_nn (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega)))))
      (fun σ hσ => by rw [hAs]; exact hsp2 _ _ (Or.inl ⟨σ, hσ, rfl⟩) (Or.inr ⟨σ, hσ,
                        rfl⟩) (Or.inl rfl))
      (fun σ hσ => by rw [hBs]; exact hsp2 _ _ (Or.inr ⟨σ, hσ, rfl⟩) (Or.inl rfl) (Or.inr ⟨σ, hσ,
                        rfl⟩))
      (fun σ₁ hσ₁ σ₂ hσ₂ => by
        rw [hAs, hBs]; exact hsp2 _ _ (Or.inl ⟨σ₁, hσ₁, rfl⟩) (Or.inr ⟨σ₁, hσ₁, rfl⟩) (Or.inr ⟨σ₂,
          hσ₂, rfl⟩))
    have hlhs : (∫ x in boxSetND b3 L, W₂ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (T_P1 (Real.pi * (x 1 + L / 2) / L) * T_D2 (Real.pi * (x 2 + L / 2) / L))) =
        ∫ x in boxSetND b3 L, W₂ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
          (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
            Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
           ((∑ i : Fin (m + 1), (B i : ℝ) * Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
              ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) *
            Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L))) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [T_P1, T_D2]; congr 1; congr 1
        · congr 1
          · exact Finset.prod_congr rfl fun i _ => by congr 1; ring
          · congr 1; ring
        · congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; · congr 2; ring
            · exact Finset.prod_congr rfl fun j _ => by congr 1; ring
          · congr 1; ring)
    have hr : (evanProdSign m / (2 : ℝ) ^ (m + 1)) *
        (((-1 : ℝ) ^ m * evanProdSign m / (2 : ℝ) ^ (m + 1)) * ∑ i : Fin (m + 1), (B i : ℝ)) =
        (-1 : ℝ) ^ m * (∑ i : Fin (m + 1), (B i : ℝ)) / (2 : ℝ) ^ (2 * m + 2) := by
      have hsq : evanProdSign m * evanProdSign m = 1 := by rw [← sq, evanProdSign_sq]
      have h2 : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 2) := by
        rw [← pow_add, show (m + 1) + (m + 1) = 2 * m + 2 by omega]
      calc _ = (-1 : ℝ) ^ m * (evanProdSign m * evanProdSign m) * (∑ i : Fin (m + 1), (B i : ℝ)) /
            ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) := by ring
        _ = _ := by rw [hsq, h2, mul_one]
    have hmom : (∫ x in boxSetND b3 L, W₂ x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig c_m ((P : ℝ) * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig (!c_m) ((Q : ℝ) * (Real.pi * (x 2 + L / 2) / L))) =
        evanRawMom L W₂ c_m (!c_m) P Q n_lap := by
      unfold evanRawMom
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [show (P : ℝ) * (Real.pi * (x 1 + L / 2) / L) =
        Real.pi * (P : ℝ) * (x 1 + L / 2) / L by ring,
        show (Q : ℝ) * (Real.pi * (x 2 + L / 2) / L) =
          Real.pi * (Q : ℝ) * (x 2 + L / 2) / L by ring]
    have h4' : (4 : ℝ) ^ (m + 2) * (1 / (2 : ℝ) ^ (m + 1)) * (M_D / (2 : ℝ) ^ (m + 1)) * E_sp =
        4 * M_D * E_sp := by linarith only [h4eq, show (4 : ℝ) ^ (m + 2) * (1 / (2 : ℝ) ^ (m + 1)) *
      (M_D / (2 : ℝ) ^ (m + 1)) * E_sp = (4 : ℝ) ^ (m + 2) * (M_D / (2 : ℝ) ^ (m + 1)) *
      (1 / (2 : ℝ) ^ (m + 1)) * E_sp by ring]
    rwa [hlhs, hr, hmom, h4'] at hdecomp

/-- **Unified Single-Direction Evanescent Convection Moment Isolation (Abstract Spurious Bound
  `E_sp`):**
Works identically for BOTH quantitative `C¹` stability (`E_sp = O(1/√N)` via IBP) AND zero-`C¹`
uniqueness (`E_sp = ε_sp` via Riemann–Lebesgue)! -/
private lemma evanRot_conv_dir_iso_consolidate {L M_V M_Q E_dtn E_sp U E_ax_val
    target T0 T1 T2 TQ t0 t1 t2 : ℝ} {m N n_lap : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMQ : 0 ≤ M_Q)
    (hN_pos : (0 : ℝ) < (N : ℝ))
    (hU_ge1 : (1 : ℝ) ≤ U)
    (hEax_def : E_ax_val = Real.exp (((n_lap : ℝ) + 2) * L) *
      (500 * L * (1 + 1 / Real.pi) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)))
    (htgt_eq : target = t0 + t1 + t2)
    (hI_scaled : |T0 + T1 + T2 + TQ| ≤ ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn)
    (hT0_err : |T0 - t0| ≤ 2 ^ (2 * m + 4) * M_V * L ^ 2 * E_ax_val + 2 ^ (2 * m + 6) * E_sp +
      4 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ))
    (hT1_err : |T1 - t1| ≤
      3 * 2 ^ (2 * m + 2) * M_V * L ^ 2 * E_ax_val + 12 * 2 ^ (2 * m + 2) * E_sp +
      2 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ))
    (hT2_err : |T2 - t2| ≤
      3 * 2 ^ (2 * m + 2) * M_V * L ^ 2 * E_ax_val + 12 * 2 ^ (2 * m + 2) * E_sp +
      2 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ))
    (hTQ_err : |TQ| ≤ 3 * 2 ^ (2 * m + 2) * (L ^ 4 / Real.pi) * M_Q *
      Real.exp (((n_lap : ℝ) + 2) * L) / Real.sqrt (N : ℝ)) :
    |target| ≤ ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn +
      40 * (2 : ℝ) ^ (2 * m + 2) * E_sp +
      Real.exp (((n_lap : ℝ) + 2) * L) *
        (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
          (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U ^ 2 / Real.sqrt (N : ℝ)) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hU2_ge1 : (1 : ℝ) ≤ U ^ 2 := by nlinarith only [hU_ge1]
  have htri : |target| ≤ |T0 + T1 + T2 + TQ| + |T0 - t0| + |T1 - t1| + |T2 - t2| + |TQ| := by
    have heq : target = (T0 + T1 + T2 + TQ) - (T0 - t0) - (T1 - t1) - (T2 - t2) - TQ := by
      rw [htgt_eq]; ring
    rw [heq]; exact dfc_abs_sub4 _ _ _ _ _
  set Bu := Real.exp (((n_lap : ℝ) + 2) * L) *
    ((2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
      (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U ^ 2 / Real.sqrt (N : ℝ))
  have hBu_nn : 0 ≤ Bu := by dsimp only [Bu]; positivity
  have hL_le : L ≤ 1 + L := by linarith only
  have h1pi_ge : (1 : ℝ) ≤ 1 + 1 / Real.pi := by linarith only [one_div_pos.mpr Real.pi_pos]
  have h1pi_inv : 1 / Real.pi ≤ 1 + 1 / Real.pi := by linarith only
  have hm1_sq : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have hax_tot : (2 ^ (2 * m + 4) + 3 * 2 ^ (2 * m + 2) + 3 * 2 ^ (2 * m + 2)) *
      (M_V * L ^ 2 * E_ax_val) ≤ 5000 * Bu := by
    rw [show (2 : ℝ) ^ (2 * m + 4) + 3 * (2 : ℝ) ^ (2 * m + 2) + 3 * (2 : ℝ) ^ (2 * m + 2) =
      10 * (2 : ℝ) ^ (2 * m + 2) by rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega, pow_add]; ring]
    rw [hEax_def]; dsimp only [Bu]
    have hm' : M_V * L * ((m : ℝ) + 1) ≤ (1 + L) * (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 := by
      have ha := mul_le_mul (show M_V ≤ M_V + L * M_Q by nlinarith only [hL, hMQ])
        hL_le hL.le (by positivity)
      linarith only [mul_le_mul ha hm1_sq hm1_pos.le (by positivity),
        show (M_V + L * M_Q) * (1 + L) * ((m : ℝ) + 1) ^ 2 =
          (1 + L) * (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 by ring]
    calc _ = (M_V * L * ((m : ℝ) + 1)) * (5000 * Real.exp (((n_lap : ℝ) + 2) * L) *
          ((2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + 1 / Real.pi) * U ^ 2 / Real.sqrt (N : ℝ))) := by
            ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by ring)
  have hdir_tot : 8 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ) ≤
      8 * Bu := by
    dsimp only [Bu]
    have hm' : M_V * L ≤ (2 : ℝ) ^ (2 * m + 2) * (1 + L) * (1 + 1 / Real.pi) *
        (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 := by
      have ha := mul_le_mul (one_le_pow₀ (n := 2 * m + 2) (by norm_num : (1 : ℝ) ≤
                                                                2)) hL_le hL.le (by positivity)
      have hb := mul_le_mul ha h1pi_ge zero_le_one (by positivity)
      have hc := mul_le_mul hb (show M_V ≤ M_V + L * M_Q by nlinarith only [hL,
                                                              hMQ]) hMV (by positivity)
      linarith only [mul_le_mul hc (show (1 : ℝ) ≤
        ((m : ℝ) + 1) ^ 2 by nlinarith only [Nat.cast_nonneg (α := ℝ) m])
        zero_le_one (by positivity), show 1 * L * 1 * M_V * 1 = M_V * L by ring]
    calc _ = (M_V * L) * (8 * Real.exp (((n_lap : ℝ) +
      2) * L) * (L ^ 2 * U ^ 2 / Real.sqrt (N : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by ring)
  have hQ_tot : 3 * 2 ^ (2 * m + 2) * (L ^ 4 / Real.pi) * M_Q *
      Real.exp (((n_lap : ℝ) + 2) * L) / Real.sqrt (N : ℝ) ≤ 3 * Bu := by
    dsimp only [Bu]
    have hm' : L * (1 / Real.pi) * (L * M_Q) * 1 ≤ (1 + L) * (1 + 1 / Real.pi) * (M_V + L * M_Q) *
        (((m : ℝ) + 1) ^ 2 * U ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul hL_le h1pi_inv (by positivity) (by positivity))
        (show L * M_Q ≤ M_V + L * M_Q by linarith only [hMV]) (by positivity) (by positivity))
        (one_le_mul_of_one_le_of_one_le (by nlinarith only [Nat.cast_nonneg (α := ℝ) m]) hU2_ge1)
        zero_le_one (by positivity)
    calc _ = (L * (1 / Real.pi) * (L * M_Q) * 1) * (3 * Real.exp (((n_lap : ℝ) + 2) * L) *
          ((2 : ℝ) ^ (2 * m + 2) * L ^ 2 / Real.sqrt (N : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by ring)
  have hsp40 : (2 : ℝ) ^ (2 * m + 6) + 12 * (2 : ℝ) ^ (2 * m + 2) + 12 * (2 : ℝ) ^ (2 * m + 2) =
      40 * (2 : ℝ) ^ (2 * m + 2) := by
    rw [show 2 * m + 6 = (2 * m + 2) + 4 by omega, pow_add]; ring
  have hcomb : (2 ^ (2 * m + 4) * M_V * L ^ 2 * E_ax_val + 2 ^ (2 * m + 6) * E_sp +
        4 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ)) +
      (3 * 2 ^ (2 * m + 2) * M_V * L ^ 2 * E_ax_val + 12 * 2 ^ (2 * m + 2) * E_sp +
        2 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ)) +
      (3 * 2 ^ (2 * m + 2) * M_V * L ^ 2 * E_ax_val + 12 * 2 ^ (2 * m + 2) * E_sp +
        2 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ)) +
      3 * 2 ^ (2 * m + 2) * (L ^ 4 / Real.pi) * M_Q * Real.exp (((n_lap : ℝ) + 2) * L) /
        Real.sqrt (N : ℝ) =
      (2 ^ (2 * m + 4) + 3 * 2 ^ (2 * m + 2) + 3 * 2 ^ (2 * m + 2)) * (M_V * L ^ 2 * E_ax_val) +
      (2 ^ (2 * m + 6) + 12 * 2 ^ (2 * m + 2) + 12 * 2 ^ (2 * m + 2)) * E_sp +
      8 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ) +
      3 * 2 ^ (2 * m + 2) * (L ^ 4 / Real.pi) * M_Q * Real.exp (((n_lap : ℝ) + 2) * L) /
        Real.sqrt (N : ℝ) := by ring
  have h6000 : 6000 * Bu = Real.exp (((n_lap : ℝ) + 2) * L) *
      (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
        (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U ^ 2 / Real.sqrt (N : ℝ)) := by
    dsimp only [Bu]; ring
  have hsp_eq : (2 ^ (2 * m + 6) + 12 * 2 ^ (2 * m + 2) + 12 * 2 ^ (2 * m + 2)) * E_sp =
      40 * (2 : ℝ) ^ (2 * m + 2) * E_sp := by rw [hsp40]
  linarith only [htri, hI_scaled, hT0_err, hT1_err, hT2_err, hTQ_err,
    hcomb, hax_tot, hdir_tot, hQ_tot, hsp_eq, h6000, hBu_nn]

/-- Auxiliary `T0` error bound split out of `evanRot_conv_dir_iso_abstract`. -/
private lemma evanRot_conv_dir_iso_T0 (dir : Fin 3)
    {L k M_V E_sp U E_ax_val γ₁ T0 sc : ℝ} {m N P Q n_lap D : ℕ} {c_m : Bool}
    {V0 : R3 → ℝ} {Kc : ℝ → ℝ} {P1 P2 : R3 → ℝ}
    (hL : 0 < L) (hk : 0 ≤ k) (hMV : 0 ≤ M_V)
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hN_ge4 : (4 : ℝ) ≤ (N : ℝ))
    (hγ1_nn : 0 ≤ γ₁) (hγ1_hi : γ₁ ≤ 4 * (N : ℝ) * (Real.pi / L))
    (hct_pos : 0 < evanRotTargetC dir m L P Q n_lap)
    (hU_def : U = evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1)
    (hD2_le : (D : ℝ) ^ 2 ≤ U ^ 2 * (N : ℝ))
    (hdir0 : |(γ₁ / ((Real.pi / L) * (N : ℝ))) - evanRotRadius dir| ≤
      2 * ((D : ℝ) ^ 2 + (k * L / Real.pi) ^ 2) / (N : ℝ) ^ 2)
    (hsc_def : sc = (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (Real.pi / L) * (N : ℝ)))
    (hT0_def : T0 = sc * (((m : ℝ) + 1) * γ₁) *
      ∫ x in boxSetND b3 L, V0 x * Kc (x 0) * (P1 x * P2 x))
    (hV0_c : Continuous V0) (hV0_b : ∀ x ∈ closedBox3 L, |V0 x| ≤ M_V)
    (h0a : |(∫ x in boxSetND b3 L, V0 x * Kc (x 0) * (P1 x * P2 x)) -
      (∫ x in boxSetND b3 L, V0 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * (P1 x * P2 x))| ≤
      M_V * L ^ 2 * E_ax_val)
    (h0b : |(∫ x in boxSetND b3 L, V0 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (P1 x * P2 x)) -
      (1 / (2 : ℝ) ^ (2 * m + 2)) * evanRawMom L V0 c_m c_m P Q n_lap| ≤ 4 * E_sp) :
    |T0 - evanRotRadius dir * evanRawMom L V0 c_m c_m P Q n_lap| ≤
      2 ^ (2 * m + 4) * M_V * L ^ 2 * E_ax_val + 2 ^ (2 * m + 6) * E_sp +
      4 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ) := by
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hN_ge4])).trans_eq (Real.sqrt_sq hN_pos.le)
  set ρ₀ := γ₁ / ((Real.pi / L) * (N : ℝ))
  have hρ0_nn : 0 ≤ ρ₀ := by dsimp only [ρ₀]; positivity
  have hρ0_le4 : ρ₀ ≤ 4 := by
    dsimp only [ρ₀]; rw [div_le_iff₀ (by positivity)]; linarith only [hγ1_hi]
  have hsc0 : sc * (((m : ℝ) + 1) * γ₁) = (2 : ℝ) ^ (2 * m + 2) * ρ₀ := by
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [hsc_def]; dsimp only [ρ₀]; field_simp [hL.ne', Real.pi_ne_zero, hm1_ne, hN_pos.ne']
  have h0c : |ρ₀ - evanRotRadius dir| * |evanRawMom L V0 c_m c_m P Q n_lap| ≤
      4 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ) := by
    have hkU : k * L / Real.pi ≤ U := by
      rw [hU_def]
      linarith only [hct_pos, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
    have hρ_err : |ρ₀ - evanRotRadius dir| ≤ 4 * U ^ 2 / Real.sqrt (N : ℝ) := by
      refine hdir0.trans ?_
      have h1 : 2 * ((D : ℝ) ^ 2 + (k * L / Real.pi) ^ 2) / (N : ℝ) ^ 2 ≤
          4 * U ^ 2 * (N : ℝ) / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (by nlinarith only [hD2_le, pow_le_pow_left₀ (by positivity) hkU 2, hN_ge4])
          (sq_nonneg _)
      rw [show 4 * U ^ 2 * (N : ℝ) / (N : ℝ) ^ 2 =
        4 * U ^ 2 / (N : ℝ) by field_simp [hN_pos.ne']] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le)
    exact (mul_le_mul hρ_err (abs_evanRawMom_le hL hMV hV0_c hV0_b c_m c_m P Q n_lap)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsp0 : T0 - evanRotRadius dir * evanRawMom L V0 c_m c_m P Q n_lap =
      ((2 : ℝ) ^ (2 * m + 2) * ρ₀) * ((∫ x in boxSetND b3 L, V0 x * Kc (x 0) * (P1 x * P2 x)) -
        ∫ x in boxSetND b3 L, V0 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
          (P1 x * P2 x)) +
      ((2 : ℝ) ^ (2 * m + 2) * ρ₀) * ((∫ x in boxSetND b3 L, V0 x *
          Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * (P1 x * P2 x)) -
        (1 / (2 : ℝ) ^ (2 * m + 2)) * evanRawMom L V0 c_m c_m P Q n_lap) +
      (ρ₀ - evanRotRadius dir) * evanRawMom L V0 c_m c_m P Q n_lap := by
    have h2ne : (2 : ℝ) ^ (2 * m + 2) ≠ 0 := by positivity
    rw [hT0_def, hsc0, mul_sub, mul_sub]
    have hcan : (2 : ℝ) ^ (2 * m + 2) * ρ₀ *
        (1 / (2 : ℝ) ^ (2 * m + 2) * evanRawMom L V0 c_m c_m P Q n_lap) =
        ρ₀ * evanRawMom L V0 c_m c_m P Q n_lap := by
      rw [show (2 : ℝ) ^ (2 * m + 2) * ρ₀ *
          (1 / (2 : ℝ) ^ (2 * m + 2) * evanRawMom L V0 c_m c_m P Q n_lap) =
          ((2 : ℝ) ^ (2 * m + 2) * (1 / (2 : ℝ) ^ (2 * m + 2))) *
            (ρ₀ * evanRawMom L V0 c_m c_m P Q n_lap) by ring,
        mul_one_div_cancel h2ne, one_mul]
    rw [hcan]; ring
  rw [hsp0]; refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul ((2 : ℝ) ^ (2 * m + 2) * ρ₀), abs_mul ((2 : ℝ) ^ (2 * m + 2) * ρ₀),
    abs_mul (ρ₀ - evanRotRadius dir),
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (2 * m + 2) * ρ₀)]
  have h24 : (2 : ℝ) ^ (2 * m + 4) = (2 : ℝ) ^ (2 * m + 2) * 4 := by
    rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega, pow_add]; ring
  have hpre4 : (2 : ℝ) ^ (2 * m + 2) * ρ₀ ≤ (2 : ℝ) ^ (2 * m + 4) := by
    rw [h24]; exact mul_le_mul_of_nonneg_left hρ0_le4 (by positivity)
  have hta := mul_le_mul hpre4 h0a (abs_nonneg _) (by positivity)
  have htb : (2 : ℝ) ^ (2 * m + 2) * ρ₀ *
      |(∫ x in boxSetND b3 L, V0 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
          (P1 x * P2 x)) -
        (1 / (2 : ℝ) ^ (2 * m + 2)) * evanRawMom L V0 c_m c_m P Q n_lap| ≤
      (2 : ℝ) ^ (2 * m + 6) * E_sp :=
    (mul_le_mul hpre4 h0b (abs_nonneg _) (by positivity)).trans_eq (by
      rw [show 2 * m + 6 = (2 * m + 4) + 2 by omega, pow_add]; ring)
  linarith only [hta, htb, h0c,
    show (2 : ℝ) ^ (2 * m + 4) * (M_V * L ^ 2 * E_ax_val) =
      2 ^ (2 * m + 4) * M_V * L ^ 2 * E_ax_val by ring]

/-- Auxiliary `TQ` suppression bound split out of `evanRot_conv_dir_iso_abstract`. -/
private lemma evanRot_conv_dir_iso_TQ {L M_Q sc TQ : ℝ} {m N n_lap : ℕ}
    {Q_r P1 P2 : R3 → ℝ} {Ks : ℝ → ℝ}
    (hL : 0 < L) (hMQ : 0 ≤ M_Q)
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hN_ge4 : (4 : ℝ) ≤ (N : ℝ))
    (hsc_def : sc = (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (Real.pi / L) * (N : ℝ)))
    (hTQ_def : TQ = sc * ∫ x in boxSetND b3 L, Q_r x * Ks (x 0) * (P1 x * P2 x))
    (hQ_c : Continuous Q_r) (hKs_c : Continuous Ks) (hP1_c : Continuous P1) (hP2_c : Continuous P2)
    (hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    (hKs_b : ∀ x ∈ closedBox3 L, |Ks (x 0)| ≤ 3 * Real.exp (((n_lap : ℝ) + 2) * L))
    (hP1_b : ∀ x, |P1 x| ≤ 1) (hP2_b : ∀ x, |P2 x| ≤ 1) :
    |TQ| ≤ 3 * 2 ^ (2 * m + 2) * (L ^ 4 / Real.pi) * M_Q *
      Real.exp (((n_lap : ℝ) + 2) * L) / Real.sqrt (N : ℝ) := by
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hN_ge4])).trans_eq (Real.sqrt_sq hN_pos.le)
  have hsc_pos : 0 < sc := by rw [hsc_def]; positivity
  rw [hTQ_def, abs_mul, abs_of_pos hsc_pos]
  have hIQ_b : |∫ x in boxSetND b3 L, Q_r x * Ks (x 0) * (P1 x * P2 x)| ≤
      3 * M_Q * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (MeasureTheory.setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L
        ((hQ_c.mul (hKs_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul
          (hP1_c.mul hP2_c))).abs
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun _ => 3 * M_Q * Real.exp (((n_lap : ℝ) + 2) * L)) continuous_const)
      (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
    · have hxcl := dfh_boxSetND_subset_closedBox3 hx
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [abs_mul, abs_mul (Q_r x), abs_mul (P1 x)]
      refine (mul_le_mul (mul_le_mul (hQ_b x hxcl) (hKs_b x hxcl) (abs_nonneg _) hMQ)
        (mul_le_mul (hP1_b x) (hP2_b x) (abs_nonneg _) zero_le_one)
        (by positivity) (by positivity)).trans_eq ?_
      ring
    · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
        volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]; ring
  have hsc_le : sc ≤ (2 : ℝ) ^ (2 * m + 2) * L / (Real.pi * Real.sqrt (N : ℝ)) := by
    rw [hsc_def]
    have h1 : Real.sqrt (N : ℝ) ≤ ((m : ℝ) + 1) * (N : ℝ) := by
      nlinarith only [hsqN_le, Nat.cast_nonneg (α := ℝ) m, hN_pos]
    have hden : Real.pi / L * Real.sqrt (N : ℝ) ≤ ((m : ℝ) + 1) * (Real.pi / L) * (N : ℝ) :=
      (mul_le_mul_of_nonneg_left h1 (div_pos Real.pi_pos hL).le).trans_eq (by ring)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
      (by field_simp [hL.ne', Real.pi_ne_zero, hsqN_pos.ne'])
  exact (mul_le_mul hsc_le hIQ_b (abs_nonneg _) (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, hsqN_pos.ne'])

private lemma evanRot_conv_dir_iso_abstract (dir : Fin 3) {L k M_V M_Q E_dtn E_sp : ℝ}
    (hL : 0 < L) (hk : 0 ≤ k) (hMV : 0 ≤ M_V) (hMQ : 0 ≤ M_Q) (hEdtn : 0 ≤ E_dtn) (hEsp : 0 ≤ E_sp)
    {m N P Q n_lap : ℕ} (hm : 1 ≤ m)
    (hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ))
    (hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ))
    (hN_rate : (40 * Real.pi) * ((m : ℝ) + 1) *
      (evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
      Real.sqrt (N : ℝ))
    {V : Fin 3 → R3 → ℝ} {Q_r : R3 → ℝ}
    (hV_c : ∀ d : Fin 3, Continuous (V d)) (hQ_c : Continuous Q_r)
    (hV_b : ∀ d : Fin 3, ∀ x ∈ closedBox3 L, |V d x| ≤ M_V)
    (hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    (hsp_all : let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      ∀ (d : Fin 3) (c₁ c₂ : Bool) (Ω₁ Ω₂ : ℝ),
        ((∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
            Ω₁ = evanFreqSum (fun i => (evanRotA dir m N D i : ℝ)) (evanRotAs dir m N D P : ℝ) σ) ∨
          (∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
            Ω₂ = evanFreqSum (fun i => (evanRotB dir m N D i : ℝ)) (evanRotBs dir m N D Q : ℝ) σ)) →
        (Ω₁ = (P : ℝ) ∨ ∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
          Ω₁ = evanFreqSum (fun i => (evanRotA dir m N D i : ℝ)) (evanRotAs dir m N D P : ℝ) σ) →
        (Ω₂ = (Q : ℝ) ∨ ∃ σ ∈ Finset.univ.filter (evanIsNonRes m),
          Ω₂ = evanFreqSum (fun i => (evanRotB dir m N D i : ℝ)) (evanRotBs dir m N D Q : ℝ) σ) →
        |∫ x in boxSetND b3 L, V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
          evanTrig c₁ (Ω₁ * (Real.pi * (x 1 + L / 2) / L)) *
          evanTrig c₂ (Ω₂ * (Real.pi * (x 2 + L / 2) / L))| ≤ E_sp)
    (hI_b : let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      let A := evanRotA dir m N D
      let B := evanRotB dir m N D
      let As := evanRotAs dir m N D P
      let Bs := evanRotBs dir m N D Q
      let γs := wgEvanFreq L k (As - 1) (Bs - 1)
      let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A i - 1) (B i - 1)
      let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
      Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
              V 2 x * gradR3 (gs i) x 2)) +
          Q_r x * ∏ j : Fin (m + 1), gs j x)| ≤ E_dtn) :
    let c_m : Bool := decide (m % 2 = 0)
    let U : ℝ := evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1
    |evanRotRadius dir * evanRawMom L (V 0) c_m c_m P Q n_lap +
     (-1 : ℝ) ^ m * (evanRotAlpha dir : ℝ) * evanRawMom L (V 1) (!c_m) c_m P Q n_lap +
     (-1 : ℝ) ^ m * (evanRotBeta dir : ℝ) * evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤
      ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn +
      40 * (2 : ℝ) ^ (2 * m + 2) * E_sp +
      Real.exp (((n_lap : ℝ) + 2) * L) *
        (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
          (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U ^ 2 / Real.sqrt (N : ℝ)) := by
  intro c_m U
  set c_t := evanRotTargetC dir m L P Q n_lap
  set D := Nat.floor (Real.sqrt (c_t * (N : ℝ)))
  set A := evanRotA dir m N D
  set B := evanRotB dir m N D
  set As := evanRotAs dir m N D P
  set Bs := evanRotBs dir m N D Q
  set γ₁ := wgEvanFreq L k (A ⟨0, Nat.succ_pos m⟩ - 1) (B ⟨0, Nat.succ_pos m⟩ - 1)
  set γs := wgEvanFreq L k (As - 1) (Bs - 1)
  have ⟨hD_N3, hmodes, hAs_ge1, hBs_ge1, _, _, hγ1_hi, hγ1_lo, hγs_lo,
    hdirA, hdirB, hdir0, hrate⟩ := evanRot_rate_and_mode_bounds dir hL hk hm hN_lo hN_k
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by
    linarith only [hN_k, show (0 : ℝ) ≤ k * L / Real.pi by positivity,
      Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge4]
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hN_ge4])).trans_eq (Real.sqrt_sq hN_pos.le)
  have hct_pos : 0 < c_t := evanRotTargetC_pos dir hm hL P Q n_lap
  have hU_ge1 : (1 : ℝ) ≤ U := by
    dsimp only [U]; linarith only [hct_pos, show (0 : ℝ) ≤ k * L / Real.pi by positivity,
      Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  have hU2_ge1 : (1 : ℝ) ≤ U ^ 2 := by nlinarith only [hU_ge1]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hγ1_pos : 0 < γ₁ := lt_of_lt_of_le (by positivity) hγ1_lo
  have hγs_pos : 0 < γs := lt_of_lt_of_le (by positivity) hγs_lo
  have ⟨hRax_ge, hexp_Rax, hEax_le⟩ :=
    evanRot_axial_err_summary hL hN_ge4 hU_ge1 hγ1_lo hγs_lo hrate hN_rate
  set R_ax : ℝ := 1 + (n_lap : ℝ) + 1 / L
  set E_ax_val : ℝ := Real.exp (((n_lap : ℝ) + 2) * L) *
    (500 * L * (1 + 1 / Real.pi) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ))
  have ⟨_, _, hP1_c, hP2_c, hD1_c, hD2_c, hP1_b, hP2_b, hD1_b, hD2_b⟩ :=
    evanRot_trig_factors_props dir hL (m := m) (P := P) (Q := Q) hD_N3
  set P1 : R3 → ℝ :=
    fun x => (∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
    Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)
  set P2 : R3 → ℝ :=
    fun x => (∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
    Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)
  set D1 : R3 → ℝ := fun x => (∑ i : Fin (m + 1), (A i : ℝ) *
    Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
    ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
    Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)
  set D2 : R3 → ℝ := fun x => (∑ i : Fin (m + 1), (B i : ℝ) *
    Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
    ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) *
    Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)
  set Kc : ℝ → ℝ := fun t => (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
    (Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t)))
  set Ks : ℝ → ℝ := fun t => (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
    (Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t)))
  set S_den : ℝ := ((m : ℝ) + 1) * (Real.pi / L) * (N : ℝ)
  set sc : ℝ := (2 : ℝ) ^ (2 * m + 2) / S_den
  have hsc_pos : 0 < sc := by dsimp only [sc, S_den]; positivity
  set T0 := sc * (((m : ℝ) + 1) * γ₁) * ∫ x in boxSetND b3 L, V 0 x * Kc (x 0) * (P1 x * P2 x)
  set T1 := sc * (Real.pi / L) * ∫ x in boxSetND b3 L, V 1 x * Ks (x 0) * (D1 x * P2 x)
  set T2 := sc * (Real.pi / L) * ∫ x in boxSetND b3 L, V 2 x * Ks (x 0) * (P1 x * D2 x)
  set TQ := sc * ∫ x in boxSetND b3 L, Q_r x * Ks (x 0) * (P1 x * P2 x)
  -- LHS bound from `hsplit` + `hI_b`:
  have hLHS_b : |T0 + T1 + T2 + TQ| ≤ ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn := by
    have hsplit := evanRot_multilinear_exact_split dir hL (fun i => (hmodes i).1)
      (fun i => (hmodes i).2.1) hAs_ge1 hBs_ge1 (fun i => (hmodes i).2.2.2.2.2) hV_c hQ_c
    dsimp only at hsplit
    have heq : T0 + T1 + T2 + TQ =
      sc * (((2 : ℝ) ^ (m + 2) * (L / 2) ^ (m + 2) * Real.exp (-γs * L)) *
        (∫ x in boxSetND b3 L, botFaceHelmEvan L k (As - 1) (Bs - 1) x *
          ((∑ i : Fin (m + 1),
            (∏ j ∈ Finset.univ.erase i, topFaceHelmEvan L k (A j - 1) (B j - 1) x) *
              (V 0 x * gradR3 (topFaceHelmEvan L k (A i - 1) (B i - 1)) x 0 +
               V 1 x * gradR3 (topFaceHelmEvan L k (A i - 1) (B i - 1)) x 1 +
               V 2 x * gradR3 (topFaceHelmEvan L k (A i - 1) (B i - 1)) x 2)) +
            Q_r x * ∏ j : Fin (m + 1), topFaceHelmEvan L k (A j - 1) (B j - 1) x))) := by
      rw [hsplit]; dsimp only [T0, T1, T2, TQ]; ring
    rw [heq]
    have h2L : (2 : ℝ) ^ (m + 2) * (L / 2) ^ (m + 2) = L ^ (m + 2) := by
      rw [← mul_pow, mul_div_cancel₀ L (by norm_num : (2 : ℝ) ≠ 0)]
    rw [abs_mul, abs_of_pos hsc_pos, abs_mul, abs_mul, h2L,
      abs_of_pos (by positivity : 0 < L ^ (m + 2)), abs_of_pos (Real.exp_pos _)]
    have hcoeff : sc * L ^ (m + 2) ≤ (2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi := by
      dsimp only [sc, S_den]
      rw [show (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (Real.pi / L) * (N : ℝ)) * L ^ (m + 2) =
        ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) / (((m : ℝ) + 1) * (N : ℝ)) by
          rw [pow_succ L (m + 2)]; field_simp [hL.ne', Real.pi_ne_zero, hm1_pos.ne', hN_pos.ne']]
      exact div_le_self (by positivity) (by nlinarith only [hm1_ge1, hN_ge4])
    calc sc * (L ^ (m + 2) * Real.exp (-γs * L) * |∫ x in boxSetND b3 L, _|)
        = (sc * L ^ (m + 2)) * (Real.exp (-γs * L) * |∫ x in boxSetND b3 L, _|) := by ring
      _ ≤ (sc * L ^ (m + 2)) * E_dtn := mul_le_mul_of_nonneg_left hI_b (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hEdtn
  -- Direction parameter bounds: `D ≤ U √N`, `D² ≤ U² N`:
  have hD_le_UN : (D : ℝ) ≤ U * Real.sqrt (N : ℝ) := by
    have h1 : (D : ℝ) ≤ Real.sqrt (c_t * (N : ℝ)) := Nat.floor_le (by positivity)
    have hct_U2 : c_t ≤ U ^ 2 := by
      have hct_U : c_t ≤ U := by
        have hk_nn0 : (0 : ℝ) ≤ k * L / Real.pi := by positivity
        dsimp only [U]
        linarith only [hk_nn0, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
      nlinarith only [hct_U, hU_ge1, hct_pos]
    have h2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hct_U2 hN_pos.le)
    rw [Real.sqrt_mul (sq_nonneg U), Real.sqrt_sq (by linarith only [hU_ge1])] at h2
    exact h1.trans h2
  have hD2_le : (D : ℝ) ^ 2 ≤ U ^ 2 * (N : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_UN 2
    rwa [mul_pow, Real.sq_sqrt hN_pos.le] at h1
  -- Transverse double-decomp errors via the 2 shared helpers:
  have h0b := evanRot_prod_prod_decomp_err dir hL hEsp (P := P) (Q := Q) (n_lap := n_lap) (hV_c 0)
    (hsp_all 0 c_m c_m)
  have ⟨h1b, h2b⟩ := evanRot_deriv_prod_decomp_err dir hL hEsp (P := P) (Q := Q) (n_lap := n_lap)
    hD_N3 (hV_c 1) (hV_c 2) (hsp_all 1 (!c_m) c_m) (hsp_all 2 c_m (!c_m))
  -- Axial replacement errors:
  set M_D : ℝ := 3 * ((m : ℝ) + 1) * (N : ℝ)
  have hMD_pos : 0 < M_D := by dsimp only [M_D]; positivity
  have h0a : |(∫ x in boxSetND b3 L, V 0 x * Kc (x 0) * (P1 x * P2 x)) -
      (∫ x in boxSetND b3 L, V 0 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
        L / 2)) * (P1 x * P2 x))| ≤
      M_V * L ^ 2 * E_ax_val := by
    have hb := evanRot_axial_replace_bound hL hMV hγ1_pos hγs_pos hm hRax_ge true
      (hV_c 0) (hP1_c.mul hP2_c) (hV_b 0) fun x _ => by
        rw [Pi.mul_apply, abs_mul]
        exact (mul_le_mul (hP1_b x) (hP2_b x) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    dsimp only [↓reduceIte] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hEax_le (by positivity))
  have hax_D : ∀ (d : Fin 3) (H : R3 → ℝ), Continuous H → (∀ x, |H x| ≤ M_D) →
      |(∫ x in boxSetND b3 L, V d x * Ks (x 0) * H x) -
        (∫ x in boxSetND b3 L, V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * H x)| ≤
        M_D * (M_V * L ^ 2 * E_ax_val) := fun d H hHc hHb => by
    have hb := evanRot_axial_replace_bound hL hMV hγ1_pos hγs_pos hm hRax_ge false
      (H_tr := fun x => (1 / M_D) * H x) (hV_c d) (continuous_const.mul hHc) (hV_b d) fun x _ => by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hMD_pos), one_div_mul_eq_div, div_le_one hMD_pos]
        exact hHb x
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hsc_eq : (∫ x in boxSetND b3 L, V d x * Ks (x 0) * H x) -
        (∫ x in boxSetND b3 L, V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * H x) =
        M_D * ((∫ x in boxSetND b3 L, V d x * Ks (x 0) * ((1 / M_D) * H x)) -
          (∫ x in boxSetND b3 L, V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
            ((1 / M_D) * H x))) := by
      rw [mul_sub, ← integral_const_mul, ← integral_const_mul]; congr 1
      · exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by field_simp
        [hMD_pos.ne'])
      · exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by field_simp
        [hMD_pos.ne'])
    rw [hsc_eq, abs_mul, abs_of_pos hMD_pos]
    exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hEax_le (by positivity)))
      hMD_pos.le
  have h1a := hax_D 1 (fun x => D1 x * P2 x) (hD1_c.mul hP2_c) fun x => by
    rw [abs_mul]; exact (mul_le_mul (hD1_b x) (hP2_b x) (abs_nonneg _) hMD_pos.le).trans_eq
      (mul_one _)
  have h2a := hax_D 2 (fun x => P1 x * D2 x) (hP1_c.mul hD2_c) fun x => by
    rw [abs_mul]; exact (mul_le_mul (hP1_b x) (hD2_b x) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  -- Combine `T0, T1, T2` errors:
  have hT0_err := evanRot_conv_dir_iso_T0 dir hL hk hMV hN_pos hN_ge4
    hγ1_pos.le hγ1_hi hct_pos rfl hD2_le hdir0 rfl rfl (hV_c 0) (hV_b 0) h0a h0b
  have hsc1 : sc * (Real.pi / L) = (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)) := by
    dsimp only [sc, S_den]; field_simp [hL.ne', Real.pi_ne_zero, hm1_pos.ne', hN_pos.ne']
  have hcancel : (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)) * M_D =
    3 * (2 : ℝ) ^ (2 * m + 2) := by
    dsimp only [M_D]; field_simp [hm1_pos.ne', hN_pos.ne']
  have h2D_err : 2 * (D : ℝ) / (N : ℝ) ≤ 2 * U ^ 2 / Real.sqrt (N : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le_UN zero_le_two) hN_pos.le
    rw [show 2 * (U * Real.sqrt (N : ℝ)) / (N : ℝ) = 2 * U / Real.sqrt (N : ℝ) by
      rw [div_eq_div_iff hN_pos.ne' hsqN_pos.ne']
      calc 2 * (U * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)
          = 2 * U * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = 2 * U * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith only [hU_ge1]) zero_le_two) hsqN_pos.le)
  have hT1_err : |T1 - (-1 : ℝ) ^ m * (evanRotAlpha dir : ℝ) *
        evanRawMom L (V 1) (!c_m) c_m P Q n_lap| ≤
      3 * 2 ^ (2 * m + 2) * M_V * L ^ 2 * E_ax_val + 12 * 2 ^ (2 * m + 2) * E_sp +
      2 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ) := by
    set ρ₁ := (∑ i : Fin (m + 1), (A i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))
    have h1c : |(-1 : ℝ) ^ m * (ρ₁ - (evanRotAlpha dir : ℝ)) *
        evanRawMom L (V 1) (!c_m) c_m P Q n_lap| ≤
        2 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (mul_le_mul (hdirA.trans h2D_err)
        (abs_evanRawMom_le hL hMV (hV_c 1) (hV_b 1) (!c_m) c_m P Q n_lap)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsp1 : T1 -
      (-1 : ℝ) ^ m * (evanRotAlpha dir : ℝ) * evanRawMom L (V 1) (!c_m) c_m P Q n_lap =
        ((2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ))) *
          ((∫ x in boxSetND b3 L, V 1 x * Ks (x 0) * (D1 x * P2 x)) -
            ∫ x in boxSetND b3 L, V 1 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
              L / 2)) * (D1 x * P2 x)) +
        ((2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ))) *
          ((∫ x in boxSetND b3 L, V 1 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
            L / 2)) * (D1 x * P2 x)) -
            ((-1 : ℝ) ^ m * (∑ i : Fin (m + 1), (A i : ℝ)) / (2 : ℝ) ^ (2 * m + 2)) *
              evanRawMom L (V 1) (!c_m) c_m P Q n_lap) +
        (-1 : ℝ) ^ m * (ρ₁ - (evanRotAlpha dir : ℝ)) * evanRawMom L (V 1) (!c_m) c_m P Q n_lap := by
      have h2ne : (2 : ℝ) ^ (2 * m + 2) ≠ 0 := by positivity
      dsimp only [T1, ρ₁]; rw [hsc1, mul_sub, mul_sub]
      have hcan : (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)) *
          ((-1 : ℝ) ^ m * (∑ i : Fin (m + 1), (A i : ℝ)) / (2 : ℝ) ^ (2 * m + 2) *
            evanRawMom L (V 1) (!c_m) c_m P Q n_lap) =
          (-1 : ℝ) ^ m * ((∑ i : Fin (m + 1), (A i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))) *
            evanRawMom L (V 1) (!c_m) c_m P Q n_lap := by
        field_simp [h2ne, hm1_pos.ne', hN_pos.ne']
      rw [hcan]; ring
    rw [hsp1]; refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity :
      0 < (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)))]
    have hta : (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)) *
        |(∫ x in boxSetND b3 L, V 1 x * Ks (x 0) * (D1 x * P2 x)) -
          ∫ x in boxSetND b3 L, V 1 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
            L / 2)) * (D1 x * P2 x)| ≤
        3 * (2 : ℝ) ^ (2 * m + 2) * M_V * L ^ 2 * E_ax_val :=
      (mul_le_mul_of_nonneg_left h1a (by positivity :
        0 ≤ (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)))).trans_eq
        (by rw [← mul_assoc, hcancel]; ring)
    have htb := (mul_le_mul_of_nonneg_left h1b (by positivity :
      0 ≤ (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)))).trans_eq (by
        calc _ = 4 * ((2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)) * M_D) * E_sp := by ring
          _ = 12 * 2 ^ (2 * m + 2) * E_sp := by rw [hcancel]; ring)
    linarith only [hta, htb, h1c]
  have hT2_err : |T2 - (-1 : ℝ) ^ m * (evanRotBeta dir : ℝ) *
        evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤
      3 * 2 ^ (2 * m + 2) * M_V * L ^ 2 * E_ax_val + 12 * 2 ^ (2 * m + 2) * E_sp +
      2 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ) := by
    set ρ₂ := (∑ i : Fin (m + 1), (B i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))
    have h2c : |(-1 : ℝ) ^ m * (ρ₂ - (evanRotBeta dir : ℝ)) *
        evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤
        2 * M_V * L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N : ℝ) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (mul_le_mul (hdirB.trans h2D_err)
        (abs_evanRawMom_le hL hMV (hV_c 2) (hV_b 2) c_m (!c_m) P Q n_lap)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsp2 : T2 -
      (-1 : ℝ) ^ m * (evanRotBeta dir : ℝ) * evanRawMom L (V 2) c_m (!c_m) P Q n_lap =
        ((2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ))) *
          ((∫ x in boxSetND b3 L, V 2 x * Ks (x 0) * (P1 x * D2 x)) -
            ∫ x in boxSetND b3 L, V 2 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
              L / 2)) * (P1 x * D2 x)) +
        ((2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ))) *
          ((∫ x in boxSetND b3 L, V 2 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
            L / 2)) * (P1 x * D2 x)) -
            ((-1 : ℝ) ^ m * (∑ i : Fin (m + 1), (B i : ℝ)) / (2 : ℝ) ^ (2 * m + 2)) *
              evanRawMom L (V 2) c_m (!c_m) P Q n_lap) +
        (-1 : ℝ) ^ m * (ρ₂ - (evanRotBeta dir : ℝ)) * evanRawMom L (V 2) c_m (!c_m) P Q n_lap := by
      have h2ne : (2 : ℝ) ^ (2 * m + 2) ≠ 0 := by positivity
      dsimp only [T2, ρ₂]; rw [hsc1, mul_sub, mul_sub]
      have hcan : (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)) *
          ((-1 : ℝ) ^ m * (∑ i : Fin (m + 1), (B i : ℝ)) / (2 : ℝ) ^ (2 * m + 2) *
            evanRawMom L (V 2) c_m (!c_m) P Q n_lap) =
          (-1 : ℝ) ^ m * ((∑ i : Fin (m + 1), (B i : ℝ)) / (((m : ℝ) + 1) * (N : ℝ))) *
            evanRawMom L (V 2) c_m (!c_m) P Q n_lap := by
        field_simp [h2ne, hm1_pos.ne', hN_pos.ne']
      rw [hcan]; ring
    rw [hsp2]; refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity :
      0 < (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)))]
    have hta : (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)) *
        |(∫ x in boxSetND b3 L, V 2 x * Ks (x 0) * (P1 x * D2 x)) -
          ∫ x in boxSetND b3 L, V 2 x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
            L / 2)) * (P1 x * D2 x)| ≤
        3 * (2 : ℝ) ^ (2 * m + 2) * M_V * L ^ 2 * E_ax_val :=
      (mul_le_mul_of_nonneg_left h2a (by positivity :
        0 ≤ (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)))).trans_eq
        (by rw [← mul_assoc, hcancel]; ring)
    have htb := (mul_le_mul_of_nonneg_left h2b (by positivity :
      0 ≤ (2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)))).trans_eq (by
        calc _ = 4 * ((2 : ℝ) ^ (2 * m + 2) / (((m : ℝ) + 1) * (N : ℝ)) * M_D) * E_sp := by ring
          _ = 12 * 2 ^ (2 * m + 2) * E_sp := by rw [hcancel]; ring)
    linarith only [hta, htb, h2c]
  -- Pointwise suppression of `TQ`:
  have hTQ_err : |TQ| ≤ 3 * 2 ^ (2 * m + 2) * (L ^ 4 / Real.pi) * M_Q *
      Real.exp (((n_lap : ℝ) + 2) * L) / Real.sqrt (N : ℝ) := by
    have hKs_c : Continuous Ks := continuous_const.mul
      (((Real.continuous_sinh.comp (continuous_const.mul (continuous_id.add continuous_const))).pow
        (m + 1)).mul (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub
          continuous_id))))
    exact evanRot_conv_dir_iso_TQ hL hMQ hN_pos hN_ge4 rfl rfl hQ_c hKs_c hP1_c hP2_c
      hQ_b (fun x hxcl => (abs_evan_axial_kernels_le hL hγ1_pos hγs_pos
        (by dsimp only [R_ax]; positivity) (le_trans (le_max_left _ _) hRax_ge)
        (dfh_mem_closedBox3_coord hxcl 0).1 (dfh_mem_closedBox3_coord hxcl 0).2).1.trans hexp_Rax)
      hP1_b hP2_b
  -- Final triangle inequality + clean consolidation via helper:
  exact evanRot_conv_dir_iso_consolidate hL hMV hMQ hN_pos hU_ge1 rfl rfl
    hLHS_b hT0_err hT1_err hT2_err hTQ_err

/-- Algebraic consolidation helper split out of `evanRot_conv_all_moments_C1`. -/
private lemma evanRot_conv_C1_consolidate {L M_V M_dV M_Q E_dtn U_d U_univ lhs : ℝ}
    {m N n_lap : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hMQ : 0 ≤ M_Q)
    (hN_pos : (0 : ℝ) < (N : ℝ))
    (hU_ge1 : (1 : ℝ) ≤ U_univ) (hU2 : U_d ^ 2 ≤ U_univ ^ 2)
    (hb : lhs ≤ ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn +
      40 * (2 : ℝ) ^ (2 * m + 2) *
        ((2 * L ^ 3 / Real.pi) * Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_V + L * M_dV) /
          Real.sqrt (N : ℝ)) +
      Real.exp (((n_lap : ℝ) + 2) * L) *
        (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
          (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U_d ^ 2 / Real.sqrt (N : ℝ))) :
    lhs ≤ ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn +
      Real.exp (((n_lap : ℝ) + 2) * L) *
        ((2 : ℝ) ^ (2 * m + 16) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
          (M_V + L * M_dV + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U_univ ^ 2 / Real.sqrt (N : ℝ)) := by
  set E_sp : ℝ :=
    (2 * L ^ 3 / Real.pi) * Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_V + L * M_dV) /
      Real.sqrt (N : ℝ)
  set B : ℝ := Real.exp (((n_lap : ℝ) + 2) * L) *
    ((2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
      (M_V + L * M_dV + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U_univ ^ 2 / Real.sqrt (N : ℝ))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have h1 : 40 * (2 : ℝ) ^ (2 * m + 2) * E_sp ≤ 160 * B := by
    have hm' : L * (1 / Real.pi) * (2 * M_V + L * M_dV) * 1 ≤
        (1 + L) * (1 + 1 / Real.pi) * (2 * (M_V + L * M_dV + L * M_Q)) *
          (((m : ℝ) + 1) ^ 2 * U_univ ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul (show L ≤ 1 + L by linarith only)
        (show 1 / Real.pi ≤ 1 + 1 / Real.pi by linarith only) (by positivity) (by positivity))
        (show 2 * M_V + L * M_dV ≤ 2 * (M_V + L * M_dV + L * M_Q) by
          nlinarith only [hL, hMdV, hMQ])
        (by positivity) (by positivity))
        (one_le_mul_of_one_le_of_one_le (by nlinarith only [Nat.cast_nonneg (α :=
                                              ℝ) m]) (by nlinarith only [hU_ge1]))
        zero_le_one (by positivity)
    have heq1 : 40 * (2 : ℝ) ^ (2 * m + 2) * E_sp =
        (L * (1 / Real.pi) * (2 * M_V + L * M_dV) * 1) *
          (80 * Real.exp (((n_lap : ℝ) + 2) * L) *
            ((2 : ℝ) ^ (2 * m + 2) * L ^ 2 / Real.sqrt (N : ℝ))) := by dsimp only [E_sp]; ring
    rw [heq1]
    exact (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by dsimp only [B]; ring)
  have h2 : Real.exp (((n_lap : ℝ) + 2) * L) *
      (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
        (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U_d ^ 2 / Real.sqrt (N : ℝ)) ≤ 6000 * B := by
    have hm' : (M_V + L * M_Q) * U_d ^ 2 ≤ (M_V + L * M_dV + L * M_Q) * U_univ ^ 2 :=
      mul_le_mul (by nlinarith only [hL, hMdV]) hU2 (sq_nonneg _) (by positivity)
    calc _ = ((M_V + L * M_Q) * U_d ^ 2) *
          (6000 * Real.exp (((n_lap : ℝ) + 2) * L) * ((2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) *
            (1 + 1 / Real.pi) * ((m : ℝ) + 1) ^ 2 / Real.sqrt (N : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by dsimp only [B]; ring)
  have h16384 : 16384 * B = Real.exp (((n_lap : ℝ) + 2) * L) *
      ((2 : ℝ) ^ (2 * m + 16) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
        (M_V + L * M_dV + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U_univ ^ 2 / Real.sqrt (N : ℝ)) := by
    have h216 : (2 : ℝ) ^ (2 * m + 16) = 16384 * (2 : ℝ) ^ (2 * m + 2) := by
      rw [show 2 * m + 16 = (2 * m + 2) + 14 by omega, pow_add]; norm_num; ring
    dsimp only [B]; rw [h216]; ring
  linarith only [hb, h1, h2, h16384, hB_nn]

/-- **All-3-Components Quantitative `C¹` Evanescent Convection Moment Bound
  (`evanRot_invert_3x3`):** -/
lemma evanRot_conv_all_moments_C1 {L k M_V M_dV M_Q E_dtn : ℝ}
    (hL : 0 < L) (hk : 0 ≤ k) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hMQ : 0 ≤ M_Q) (hEdtn : 0 ≤ E_dtn)
    {m N P Q n_lap : ℕ} (hm : 1 ≤ m)
    (hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ))
    (hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ))
    (hN_rate : (40 * Real.pi) * ((m : ℝ) + 1) *
      (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) + k * L / Real.pi + 1) ^ 2 ≤
      Real.sqrt (N : ℝ))
    {V : Fin 3 → R3 → ℝ} {Q_r : R3 → ℝ}
    (hV_cd : ∀ d : Fin 3, ContDiff ℝ 1 (V d)) (hQ_c : Continuous Q_r)
    (hV_b : ∀ d : Fin 3, ∀ x ∈ closedBox3 L, |V d x| ≤ M_V)
    (hdV_b : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (V d) x| ≤ M_dV)
    (hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    (hI_b : ∀ dir : Fin 3,
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      let A := evanRotA dir m N D
      let B := evanRotB dir m N D
      let As := evanRotAs dir m N D P
      let Bs := evanRotBs dir m N D Q
      let γs := wgEvanFreq L k (As - 1) (Bs - 1)
      let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A i - 1) (B i - 1)
      let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
      Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
              V 2 x * gradR3 (gs i) x 2)) +
          Q_r x * ∏ j : Fin (m + 1), gs j x)| ≤ E_dtn) :
    let c_m : Bool := decide (m % 2 = 0)
    let U_univ : ℝ :=
      2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) + k * L / Real.pi + 1
    let E_mom : ℝ :=
      25 * (((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn +
        Real.exp (((n_lap : ℝ) + 2) * L) *
          ((2 : ℝ) ^ (2 * m + 16) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
            (M_V + L * M_dV + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U_univ ^ 2 / Real.sqrt (N : ℝ)))
    |evanRawMom L (V 0) c_m c_m P Q n_lap| ≤ E_mom ∧
    |evanRawMom L (V 1) (!c_m) c_m P Q n_lap| ≤ E_mom ∧
    |evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤ E_mom := by
  intro c_m U_univ E_mom
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by
    linarith only [hN_k, show (0 : ℝ) ≤ k * L / Real.pi by positivity,
      Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge4]
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hN_ge4])).trans_eq (Real.sqrt_sq hN_pos.le)
  set E_sp : ℝ :=
    (2 * L ^ 3 / Real.pi) * Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_V +
      L * M_dV) / Real.sqrt (N : ℝ)
  have hsp_C1 : ∀ (d : Fin 3) (c₁ c₂ : Bool) (Ω₁ Ω₂ : ℝ),
      (1 / 2 : ℝ) * (N : ℝ) ≤ |Ω₁| ∨ (1 / 2 : ℝ) * (N : ℝ) ≤ |Ω₂| →
      |∫ x in boxSetND b3 L, V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig c₁ (Ω₁ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig c₂ (Ω₂ * (Real.pi * (x 2 + L / 2) / L))| ≤ E_sp := fun d c₁ c₂ Ω₁ Ω₂ hfast => by
    have hpt : ∀ x : R3, V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig c₁ (Ω₁ * (Real.pi * (x 1 + L / 2) / L)) *
        evanTrig c₂ (Ω₂ * (Real.pi * (x 2 + L / 2) / L)) =
        V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        evanTrig c₁ ((Ω₁ * Real.pi / L) * (x 1 + L / 2)) *
        evanTrig c₂ ((Ω₂ * Real.pi / L) * (x 2 + L / 2)) := fun x => by
      congr 1; · congr 1; congr 1; ring
      · congr 1; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hscale : ∀ Ω : ℝ, (1 / 2 : ℝ) * (N : ℝ) ≤ |Ω| →
      (Real.pi / (2 * L)) * (N : ℝ) ≤ |Ω * Real.pi / L| :=
      fun Ω h => by rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
                    exact (mul_le_mul_of_nonneg_right h (div_pos Real.pi_pos hL).le).trans_eq' (by
                      ring)
    have hb := abs_evan_spurious_trig_le_C1 (r := 1 + (n_lap : ℝ)) hL hMV hMdV (by positivity)
      (by positivity : 0 < (Real.pi / (2 * L)) * (N : ℝ)) (hV_cd d) (hV_b d) (hdV_b d) c₁ c₂
      (hfast.imp (hscale Ω₁) (hscale Ω₂))
    refine hb.trans ((div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < (Real.pi / (2 * L)) * Real.sqrt (N : ℝ))
      (mul_le_mul_of_nonneg_left hsqN_le (by positivity))).trans ?_)
    have hexp := Real.exp_le_exp.mpr (show (1 + (n_lap : ℝ)) * L ≤
      ((n_lap : ℝ) + 2) * L by nlinarith only [hL])
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (sq_nonneg L)) (by positivity)) (by positivity)).trans_eq (by
      dsimp only [E_sp]; field_simp [hL.ne', Real.pi_ne_zero, hsqN_pos.ne'])
  have hdir_b : ∀ dir : Fin 3,
      |evanRotRadius dir * evanRawMom L (V 0) c_m c_m P Q n_lap +
       (-1 : ℝ) ^ m * (evanRotAlpha dir : ℝ) * evanRawMom L (V 1) (!c_m) c_m P Q n_lap +
       (-1 : ℝ) ^ m * (evanRotBeta dir : ℝ) * evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤
      ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn +
      Real.exp (((n_lap : ℝ) + 2) * L) *
        ((2 : ℝ) ^ (2 * m + 16) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
          (M_V + L * M_dV + L * M_Q) * ((m : ℝ) + 1) ^ 2 * U_univ ^ 2 / Real.sqrt (N : ℝ)) := by
    intro dir
    set D : ℕ := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
    have hD_N3 := (evanRot_rate_and_mode_bounds dir hL hk hm hN_lo hN_k).1
    have hU_le : evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1 ≤
      U_univ := by
      have hct := evanRotTargetC_le dir hm hL P Q n_lap; dsimp only [U_univ]; linarith only [hct]
    have hU_nn : 0 ≤ evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1 :=
      by
      have hct0 := evanRotTargetC_pos dir hm hL P Q n_lap
      positivity
    have hU2 : (evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
        U_univ ^ 2 := pow_le_pow_left₀ hU_nn hU_le 2
    have hrate_d := (mul_le_mul_of_nonneg_left hU2 (by positivity : 0 ≤
                                                         (40 * Real.pi) * ((m : ℝ) +
                                                           1))).trans hN_rate
    have hEsp_nn : 0 ≤ E_sp := by dsimp only [E_sp]; positivity
    have hb := evanRot_conv_dir_iso_abstract dir hL hk hMV hMQ hEdtn hEsp_nn
      hm hN_lo hN_k hrate_d (fun d => (hV_cd d).continuous) hQ_c hV_b hQ_b (fun d c₁ c₂ Ω₁ Ω₂ hnr
        _ _ => by
        refine hsp_C1 d c₁ c₂ Ω₁ Ω₂ ?_
        rcases hnr with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
        · left; have hAs : (evanRotAs dir m N D P : ℝ) =
          (∑ i, (evanRotA dir m N D i : ℝ)) + (P : ℝ) := by
            unfold evanRotAs; push_cast; rfl
          rw [hAs]; exact (evanRot_freqSum_gap dir (P := P) (Q :=
            Q) hD_N3 (Finset.mem_filter.mp hσ).2).1
        · right; have hBs : (evanRotBs dir m N D Q : ℝ) =
          (∑ i, (evanRotB dir m N D i : ℝ)) + (Q : ℝ) := by
            unfold evanRotBs; push_cast; rfl
          rw [hBs]; exact (evanRot_freqSum_gap dir (P := P) (Q :=
            Q) hD_N3 (Finset.mem_filter.mp hσ).2).2)
      (hI_b dir)
    dsimp only at hb
    have hU_ge1 : (1 : ℝ) ≤ U_univ := by
      have h1 : (0 : ℝ) ≤ 2 * (L / Real.pi) * (1 + (n_lap : ℝ)) := by positivity
      have h2 : (0 : ℝ) ≤ k * L / Real.pi := by positivity
      dsimp only [U_univ]
      linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
    exact evanRot_conv_C1_consolidate hL hMV hMdV hMQ hN_pos hU_ge1 hU2 hb
  exact evanRot_invert_3x3 (by rw [abs_pow, abs_neg, abs_one, one_pow]) hdir_b

/-- **Zero-`C¹` Evanescent Convection Moment Vanishing (Merely `Continuous` `V, Q_r`!):**
Reuses `evanRot_conv_dir_iso_abstract` with `E_dtn = 0` and `E_sp = ε_sp` from
`evanRot_riemann_lebesgue_bound` — 65 lines, ZERO derivative hypotheses! -/
private lemma evanRot_conv_zero_dir_eps (dir : Fin 3) {L k M_V M_Q ε U_univ C_rem ε_sp : ℝ}
    {m N P Q n_lap N_RL_max : ℕ} {N_RL : Fin 3 → ℕ}
    {V : Fin 3 → R3 → ℝ} {Q_r : R3 → ℝ}
    (hL : 0 < L) (hk : 0 ≤ k) (hMV : 0 ≤ M_V) (hMQ : 0 ≤ M_Q)
    (hεsp_pos : 0 < ε_sp) (hm : 1 ≤ m)
    (hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ))
    (hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ))
    (hN_RL_le : 2 * (N_RL_max : ℝ) ≤ (N : ℝ))
    (hN_rate_u : (40 * Real.pi) * ((m : ℝ) + 1) * U_univ ^ 2 ≤ Real.sqrt (N : ℝ))
    (hCrem_le : C_rem / Real.sqrt (N : ℝ) ≤ ε / 50)
    (hU_def : U_univ = 2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
      k * L / Real.pi + 1)
    (hεsp_def : ε_sp = ε / (50 * (40 * (2 : ℝ) ^ (2 * m + 2))))
    (hCrem_def : C_rem = Real.exp (((n_lap : ℝ) + 2) * L) *
      (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
        (M_V + L * M_Q + 1) * ((m : ℝ) + 1) ^ 2 * U_univ ^ 2))
    (hNRL_max : ∀ d : Fin 3, N_RL d ≤ N_RL_max)
    (hV_c : ∀ d : Fin 3, Continuous (V d)) (hQ_c : Continuous Q_r)
    (hV_b : ∀ d : Fin 3, ∀ x ∈ closedBox3 L, |V d x| ≤ M_V)
    (hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    (hRL_b : ∀ d : Fin 3, ∀ (c₁ c₂ : Bool) (P' Q' : ℕ), N_RL d ≤ P' ∨ N_RL d ≤ Q' →
      |∫ x in boxSetND b3 L, (V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2))) *
        (if c₁ then Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
         else Real.sin (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)) *
        (if c₂ then Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
         else Real.sin (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L))| ≤ ε_sp)
    (hI_zero :
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      let A := evanRotA dir m N D
      let B := evanRotB dir m N D
      let As := evanRotAs dir m N D P
      let Bs := evanRotBs dir m N D Q
      (∀ i : Fin (m + 1), k ^ 2 ≤ wgTransFreq L (A i - 1) (B i - 1) ^ 2) →
      k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 →
      let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A i - 1) (B i - 1)
      let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
      (∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
              V 2 x * gradR3 (gs i) x 2)) +
          Q_r x * ∏ j : Fin (m + 1), gs j x)) = 0) :
    let c_m : Bool := decide (m % 2 = 0)
    |evanRotRadius dir * evanRawMom L (V 0) c_m c_m P Q n_lap +
     (-1 : ℝ) ^ m * (evanRotAlpha dir : ℝ) * evanRawMom L (V 1) (!c_m) c_m P Q n_lap +
     (-1 : ℝ) ^ m * (evanRotBeta dir : ℝ) * evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤ ε / 25 := by
  intro c_m
  set D : ℕ := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
  have ⟨hD_N3, hmodes, _, _, hAs_ev, _, _, _, _, _, _, _, _⟩ :=
    evanRot_rate_and_mode_bounds dir hL hk hm hN_lo hN_k
  have hU_le : evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1 ≤
    U_univ := by
    have hct := evanRotTargetC_le dir hm hL P Q n_lap; rw [hU_def]; linarith only [hct]
  have hU_nn : 0 ≤ evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1 := by
    have hct0 := evanRotTargetC_pos dir hm hL P Q n_lap
    positivity
  have hU2 : (evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
      U_univ ^ 2 := pow_le_pow_left₀ hU_nn hU_le 2
  have hrate_d := (mul_le_mul_of_nonneg_left hU2 (by positivity :
    0 ≤ (40 * Real.pi) * ((m : ℝ) + 1))).trans hN_rate_u
  have hb := evanRot_conv_dir_iso_abstract dir hL hk hMV hMQ le_rfl hεsp_pos.le hm hN_lo hN_k
    hrate_d
    hV_c hQ_c hV_b hQ_b (fun d c₁ c₂ Ω₁ Ω₂ hnr hΩ1 hΩ2 => by
      have hNd_le : (N_RL d : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) :=
        by linarith only [show (N_RL d : ℝ) ≤ (N_RL_max : ℝ) by exact_mod_cast hNRL_max d, hN_RL_le]
      have hz1 : ∃ z₁ : ℤ, Ω₁ = (z₁ : ℝ) := by
        rcases hΩ1 with rfl | ⟨σ, _, rfl⟩
        · exact ⟨P, by simp⟩
        · exact let ⟨z, hz⟩ :=
          evanFreqSum_nat_eq_int (evanRotA dir m N D) (evanRotAs dir m N D P) σ; ⟨z, hz⟩
      have hz2 : ∃ z₂ : ℤ, Ω₂ = (z₂ : ℝ) := by
        rcases hΩ2 with rfl | ⟨σ, _, rfl⟩
        · exact ⟨Q, by simp⟩
        · exact let ⟨z, hz⟩ :=
          evanFreqSum_nat_eq_int (evanRotB dir m N D) (evanRotBs dir m N D Q) σ; ⟨z, hz⟩
      obtain ⟨z₁, rfl⟩ := hz1; obtain ⟨z₂, rfl⟩ := hz2
      have hbig : (N_RL d : ℝ) ≤ |(z₁ : ℝ)| ∨ (N_RL d : ℝ) ≤ |(z₂ : ℝ)| := by
        rcases hnr with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h2⟩
        · left; have hAs : (evanRotAs dir m N D P : ℝ) =
          (∑ i, (evanRotA dir m N D i : ℝ)) + (P : ℝ) := by
            unfold evanRotAs; push_cast; rfl
          rw [h1, hAs]; exact hNd_le.trans (evanRot_freqSum_gap dir (P := P) (Q :=
            Q) hD_N3 (Finset.mem_filter.mp hσ).2).1
        · right; have hBs : (evanRotBs dir m N D Q : ℝ) =
          (∑ i, (evanRotB dir m N D i : ℝ)) + (Q : ℝ) := by
            unfold evanRotBs; push_cast; rfl
          rw [h2, hBs]; exact hNd_le.trans (evanRot_freqSum_gap dir (P := P) (Q :=
            Q) hD_N3 (Finset.mem_filter.mp hσ).2).2
      exact abs_integral_evanTrig_int_le_of_RL (hRL_b d) c₁ c₂ z₁ z₂ hbig)
    (by dsimp only; rw [hI_zero (fun i => (hmodes i).2.2.2.1) hAs_ev, abs_zero, mul_zero])
  dsimp only at hb
  have hsp50 : 40 * (2 : ℝ) ^ (2 * m + 2) * ε_sp = ε / 50 := by
    rw [hεsp_def, mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
  have hrem : Real.exp (((n_lap : ℝ) + 2) * L) *
      (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
        (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 *
        (evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 /
        Real.sqrt (N : ℝ)) ≤ C_rem / Real.sqrt (N : ℝ) := by
    rw [hCrem_def]
    have hm' : (M_V + L * M_Q) * (evanRotTargetC dir m L P Q n_lap + k * L / Real.pi +
        (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤ (M_V + L * M_Q + 1) * U_univ ^ 2 :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hU2 (sq_nonneg _) (by positivity)
    have heq1 : Real.exp (((n_lap : ℝ) + 2) * L) *
        (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
          (M_V + L * M_Q) * ((m : ℝ) + 1) ^ 2 *
          (evanRotTargetC dir m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 /
          Real.sqrt (N : ℝ)) =
        ((M_V + L * M_Q) * (evanRotTargetC dir m L P Q n_lap + k * L / Real.pi +
            (P : ℝ) + (Q : ℝ) + 1) ^ 2) *
          (Real.exp (((n_lap : ℝ) + 2) * L) * (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) *
            (1 + 1 / Real.pi) * ((m : ℝ) + 1) ^ 2 / Real.sqrt (N : ℝ))) := by ring
    rw [heq1]
    exact (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by ring)
  linarith only [hb, hsp50, hrem, hCrem_le,
    show ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * 0 = 0 by ring]

lemma evanRot_conv_moments_zero_C0 {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k)
    {m P Q n_lap : ℕ} (hm : 1 ≤ m)
    {V : Fin 3 → R3 → ℝ} {Q_r : R3 → ℝ}
    (hV_c : ∀ d : Fin 3, Continuous (V d)) (hQ_c : Continuous Q_r)
    (hI_zero : ∀ (dir : Fin 3) (N : ℕ),
      let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N : ℝ)))
      let A := evanRotA dir m N D
      let B := evanRotB dir m N D
      let As := evanRotAs dir m N D P
      let Bs := evanRotBs dir m N D Q
      let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A i - 1) (B i - 1)
      let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
      (∀ i : Fin (m + 1), k ^ 2 ≤ wgTransFreq L (A i - 1) (B i - 1) ^ 2) →
      k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 →
      ∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
              V 2 x * gradR3 (gs i) x 2)) +
          Q_r x * ∏ j : Fin (m + 1), gs j x) = 0) :
    let c_m : Bool := decide (m % 2 = 0)
    evanRawMom L (V 0) c_m c_m P Q n_lap = 0 ∧
    evanRawMom L (V 1) (!c_m) c_m P Q n_lap = 0 ∧
    evanRawMom L (V 2) c_m (!c_m) P Q n_lap = 0 := by
  intro c_m
  have hcb : IsCompact (closedBox3 L) := isCompact_closedBox3 L
  have hMV_ex : ∀ d : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBox3 L, |V d x| ≤ M := fun d => by
    obtain ⟨M, hM⟩ := hcb.exists_bound_of_continuousOn (hV_c d).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  choose M_Vd hMVd_nn hMVd_b using hMV_ex
  set M_V : ℝ := max (M_Vd 0) (max (M_Vd 1) (M_Vd 2))
  have hMV : 0 ≤ M_V := (hMVd_nn 0).trans (le_max_left _ _)
  have hV_b : ∀ d : Fin 3, ∀ x ∈ closedBox3 L, |V d x| ≤ M_V := fun d x hx => by
    fin_cases d
    · exact (hMVd_b 0 x hx).trans (le_max_left _ _)
    · exact (hMVd_b 1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hMVd_b 2 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨M_Qr0, hMQr0⟩ := hcb.exists_bound_of_continuousOn hQ_c.continuousOn
  set M_Q : ℝ := max M_Qr0 0
  have hMQ : 0 ≤ M_Q := le_max_right _ _
  have hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q := fun x hx => (hMQr0 x hx).trans (le_max_left _ _)
  suffices hε_all : ∀ ε : ℝ, 0 < ε →
      |evanRawMom L (V 0) c_m c_m P Q n_lap| ≤ ε ∧
      |evanRawMom L (V 1) (!c_m) c_m P Q n_lap| ≤ ε ∧
      |evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤ ε by
    refine ⟨?_, ?_, ?_⟩ <;>
    · by_contra hne
      have hpos : 0 < |evanRawMom L _ _ _ P Q n_lap| := abs_pos.mpr hne
      have hle := hε_all (|evanRawMom L _ _ _ P Q n_lap| / 2) (half_pos hpos)
      linarith only [hle.1, hle.2.1, hle.2.2, hpos]
  intro ε hε
  set ε_sp : ℝ := ε / (50 * (40 * (2 : ℝ) ^ (2 * m + 2)))
  have hεsp_pos : 0 < ε_sp := by dsimp only [ε_sp]; positivity
  have hRL_ex : ∀ d : Fin 3, ∃ N_d : ℕ, ∀ (c₁ c₂ : Bool) (P' Q' : ℕ), N_d ≤ P' ∨ N_d ≤ Q' →
      |∫ x in boxSetND b3 L, (V d x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2))) *
        (if c₁ then Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
         else Real.sin (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)) *
        (if c₂ then Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
         else Real.sin (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L))| ≤ ε_sp := fun d =>
    evanRot_riemann_lebesgue_bound hL ((hV_c d).mul (Real.continuous_exp.comp
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 :=
        ℝ) (0 : Fin 3)).continuous.add continuous_const))))
      hεsp_pos
  choose N_RL hRL_b using hRL_ex
  set N_RL_max : ℕ := max (N_RL 0) (max (N_RL 1) (N_RL 2))
  set U_univ : ℝ :=
    2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) + k * L / Real.pi + 1
  set C_rem : ℝ := Real.exp (((n_lap : ℝ) + 2) * L) *
    (6000 * (2 : ℝ) ^ (2 * m + 2) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
      (M_V + L * M_Q + 1) * ((m : ℝ) + 1) ^ 2 * U_univ ^ 2)
  set R_req : ℝ := max (16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1))
    (max (4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4)
      (max (2 * (N_RL_max : ℝ))
        (max ((40 * Real.pi * ((m : ℝ) + 1) * U_univ ^ 2) ^ 2) ((50 * C_rem / ε) ^ 2))))
  set N : ℕ := Nat.ceil (max R_req 4)
  have hN_ge_req : R_req ≤ (N : ℝ) := (le_max_left R_req 4).trans (Nat.le_ceil _)
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := (le_max_right R_req 4).trans (Nat.le_ceil _)
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith only [hN_ge4])
  have hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ) :=
    (le_max_left _ _).trans hN_ge_req
  have hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge_req
  have hN_RL_le : 2 * (N_RL_max : ℝ) ≤ (N : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_req
  have hN_rate_u : (40 * Real.pi) * ((m : ℝ) + 1) * U_univ ^ 2 ≤ Real.sqrt (N : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt
      (((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge_req))
  have hCrem_le : C_rem / Real.sqrt (N : ℝ) ≤ ε / 50 := by
    have h2 : 50 * C_rem / ε ≤ Real.sqrt (N : ℝ) := (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt (((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge_req))
    rw [div_le_iff₀ hsqN_pos, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 50)]
    linarith only [(div_le_iff₀ hε).mp h2]
  have hdir_b : ∀ dir : Fin 3,
      |evanRotRadius dir * evanRawMom L (V 0) c_m c_m P Q n_lap +
       (-1 : ℝ) ^ m * (evanRotAlpha dir : ℝ) * evanRawMom L (V 1) (!c_m) c_m P Q n_lap +
       (-1 : ℝ) ^ m * (evanRotBeta dir : ℝ) * evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤ ε / 25 :=
    fun dir => evanRot_conv_zero_dir_eps dir hL hk hMV hMQ hεsp_pos hm hN_lo hN_k hN_RL_le
      hN_rate_u hCrem_le rfl rfl rfl (fun d => by fin_cases d <;> simp [N_RL_max])
      hV_c hQ_c hV_b hQ_b hRL_b (hI_zero dir N)
  have ⟨h0, h1, h2⟩ := evanRot_invert_3x3 (by rw [abs_pow, abs_neg, abs_one, one_pow]) hdir_b
  rw [show 25 * (ε / 25) = ε by ring] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **Stage-2 Quantitative `C¹` Evanescent Reaction Moment Isolation (`dir =
  0`, ZERO `e^{cN}` Blowup!):** -/
lemma evanRot_reaction_moment_C1 {L k M_Q M_dQ E_dtn : ℝ}
    (hL : 0 < L) (hk : 0 ≤ k) (hMQ : 0 ≤ M_Q) (hMdQ : 0 ≤ M_dQ) (_hEdtn : 0 ≤ E_dtn)
    {m N P Q n_lap : ℕ} (hm : 1 ≤ m)
    (hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ))
    (hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ))
    (hN_rate : (40 * Real.pi) * ((m : ℝ) + 1) *
      (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
      Real.sqrt (N : ℝ))
    {V : Fin 3 → R3 → ℝ} {Q_r : R3 → ℝ}
    (hV_c : ∀ d : Fin 3, Continuous (V d)) (hQ_cd : ContDiff ℝ 1 Q_r)
    (hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q)
    (hdQ_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j Q_r x| ≤ M_dQ)
    (hI_b : let D := Nat.floor (Real.sqrt (evanRotTargetC 0 m L P Q n_lap * (N : ℝ)))
      let A := evanRotA 0 m N D
      let B := evanRotB 0 m N D
      let As := evanRotAs 0 m N D P
      let Bs := evanRotBs 0 m N D Q
      let γs := wgEvanFreq L k (As - 1) (Bs - 1)
      let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A i - 1) (B i - 1)
      let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
      Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
              V 2 x * gradR3 (gs i) x 2)) +
          Q_r x * ∏ j : Fin (m + 1), gs j x)| ≤ E_dtn) :
    let c_m : Bool := decide (m % 2 = 0)
    let U : ℝ := evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1
    let L2_V : ℝ := ∑ d : Fin 3, Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2)
    |evanRawMom L Q_r c_m c_m P Q n_lap| ≤
      ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 2)) * E_dtn +
      Real.exp (((n_lap : ℝ) + 2) * L) *
        (24 * (2 : ℝ) ^ (2 * m + 2) * (Real.pi / L) * Real.sqrt (L ^ 3) *
          ((m : ℝ) + 1) * (N : ℝ) * L2_V +
         (2 : ℝ) ^ (2 * m + 12) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
          (M_Q + L * M_dQ) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)) := by
  intro c_m U L2_V
  set c_t := evanRotTargetC 0 m L P Q n_lap
  set D := Nat.floor (Real.sqrt (c_t * (N : ℝ)))
  set A := evanRotA 0 m N D
  set B := evanRotB 0 m N D
  set As := evanRotAs 0 m N D P
  set Bs := evanRotBs 0 m N D Q
  set γ₁ := wgEvanFreq L k (A ⟨0, Nat.succ_pos m⟩ - 1) (B ⟨0, Nat.succ_pos m⟩ - 1)
  set γs := wgEvanFreq L k (As - 1) (Bs - 1)
  have ⟨hD_N3, hmodes, hAs_ge1, hBs_ge1, _, _, hγ1_hi, hγ1_lo, hγs_lo, _, _, _, hrate⟩ :=
    evanRot_rate_and_mode_bounds 0 hL hk hm hN_lo hN_k
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by
    have hk_nn0 : (0 : ℝ) ≤ k * L / Real.pi := by positivity
    linarith only [hN_k, hk_nn0, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith only [hN_ge4])
  have hsqN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hN_ge4])).trans_eq (Real.sqrt_sq (by linarith only
                             [hN_ge4]))
  have hU_ge1 : (1 : ℝ) ≤ U := by
    have hk_nn0 : (0 : ℝ) ≤ k * L / Real.pi := by positivity
    dsimp only [U]
    linarith only [evanRotTargetC_pos 0 hm hL P Q n_lap, hk_nn0,
      Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hγ1_pos : 0 < γ₁ := lt_of_lt_of_le (by positivity) hγ1_lo
  have hγs_pos : 0 < γs := lt_of_lt_of_le (by positivity) hγs_lo
  have ⟨hRax_ge, hexp_Rax, hEax_le⟩ :=
    evanRot_axial_err_summary hL hN_ge4 hU_ge1 hγ1_lo hγs_lo hrate hN_rate
  set R_ax : ℝ := 1 + (n_lap : ℝ) + 1 / L
  set E_ax_val : ℝ := Real.exp (((n_lap : ℝ) + 2) * L) *
    (500 * L * (1 + 1 / Real.pi) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ))
  have ⟨_, _, hP1_c, hP2_c, hD1_c, hD2_c, hP1_b, hP2_b, hD1_b, hD2_b⟩ :=
    evanRot_trig_factors_props 0 hL (m := m) (P := P) (Q := Q) hD_N3
  set P1 : R3 → ℝ :=
    fun x => (∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
    Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)
  set P2 : R3 → ℝ :=
    fun x => (∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
    Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)
  set D1 : R3 → ℝ := fun x => (∑ i : Fin (m + 1), (A i : ℝ) *
    Real.cos (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L) *
    ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (A j : ℝ) * (x 1 + L / 2) / L)) *
    Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)
  set D2 : R3 → ℝ := fun x => (∑ i : Fin (m + 1), (B i : ℝ) *
    Real.cos (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L) *
    ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (B j : ℝ) * (x 2 + L / 2) / L)) *
    Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)
  set Kc : ℝ → ℝ := fun t => (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
    (Real.cosh (γ₁ * (t + L / 2)) * Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t)))
  set Ks : ℝ → ℝ := fun t => (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
    (Real.sinh (γ₁ * (t + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - t)))
  have hKc_c : Continuous Kc := continuous_const.mul
    (((Real.continuous_cosh.comp (continuous_const.mul (continuous_id.add continuous_const))).mul
      ((Real.continuous_sinh.comp (continuous_const.mul (continuous_id.add continuous_const))).pow
        m)).mul
      (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  have hKs_c : Continuous Ks := continuous_const.mul
    (((Real.continuous_sinh.comp (continuous_const.mul (continuous_id.add continuous_const))).pow
      (m + 1)).mul
      (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  set c2 : ℝ := (2 : ℝ) ^ (2 * m + 2)
  set TV0 := c2 * (((m : ℝ) + 1) * γ₁) * ∫ x in boxSetND b3 L, V 0 x * Kc (x 0) * (P1 x * P2 x)
  set TV1 := c2 * (Real.pi / L) * ∫ x in boxSetND b3 L, V 1 x * Ks (x 0) * (D1 x * P2 x)
  set TV2 := c2 * (Real.pi / L) * ∫ x in boxSetND b3 L, V 2 x * Ks (x 0) * (P1 x * D2 x)
  set TQ := c2 * ∫ x in boxSetND b3 L, Q_r x * Ks (x 0) * (P1 x * P2 x)
  have hLHS_b : |TV0 + TV1 + TV2 + TQ| ≤ (c2 * L ^ (m + 2)) * E_dtn := by
    have hsplit := evanRot_multilinear_exact_split 0 hL (fun i => (hmodes i).1)
      (fun i => (hmodes i).2.1) hAs_ge1 hBs_ge1 (fun i => (hmodes i).2.2.2.2.2) hV_c
        hQ_cd.continuous
    dsimp only at hsplit
    have heq : TV0 + TV1 + TV2 + TQ =
      c2 * (((2 : ℝ) ^ (m + 2) * (L / 2) ^ (m + 2) * Real.exp (-γs * L)) *
        (∫ x in boxSetND b3 L, botFaceHelmEvan L k (As - 1) (Bs - 1) x *
          ((∑ i : Fin (m + 1),
            (∏ j ∈ Finset.univ.erase i, topFaceHelmEvan L k (A j - 1) (B j - 1) x) *
              (V 0 x * gradR3 (topFaceHelmEvan L k (A i - 1) (B i - 1)) x 0 +
               V 1 x * gradR3 (topFaceHelmEvan L k (A i - 1) (B i - 1)) x 1 +
               V 2 x * gradR3 (topFaceHelmEvan L k (A i - 1) (B i - 1)) x 2)) +
            Q_r x * ∏ j : Fin (m + 1), topFaceHelmEvan L k (A j - 1) (B j - 1) x))) := by
      rw [hsplit]; dsimp only [TV0, TV1, TV2, TQ]; ring
    rw [heq, show (2 : ℝ) ^ (m + 2) * (L / 2) ^ (m + 2) = L ^ (m + 2) by
      rw [← mul_pow, mul_div_cancel₀ L (by norm_num : (2 : ℝ) ≠ 0)],
      abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c2),
      abs_of_pos (by positivity : 0 < L ^ (m + 2)), abs_of_pos (Real.exp_pos _)]
    calc _ = (c2 * L ^ (m + 2)) * (Real.exp (-γs * L) * |∫ x in boxSetND b3 L, _|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hI_b (by positivity)
  have hTV_b : ∀ (d : Fin 3) (coeff M_H : ℝ) (Kax : ℝ → ℝ) (H : R3 → ℝ),
      0 ≤ coeff → 0 ≤ M_H → Continuous Kax → Continuous H →
      (∀ x ∈ closedBox3 L, |Kax (x 0) * H x| ≤ M_H) →
      coeff * M_H ≤
        24 * c2 * (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) * Real.exp (((n_lap : ℝ) + 2) * L) →
      |coeff * ∫ x in boxSetND b3 L, V d x * Kax (x 0) * H x| ≤
        24 * c2 * (Real.pi / L) * Real.sqrt (L ^ 3) * ((m : ℝ) + 1) * (N : ℝ) *
          Real.exp (((n_lap : ℝ) + 2) * L) * Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2) := by
    intro d coeff M_H Kax H hc_nn hMH hKc hHc hHb hprod
    rw [abs_mul, abs_of_nonneg hc_nn, show (∫ x in boxSetND b3 L, V d x * Kax (x 0) * H x) =
      ∫ x in boxSetND b3 L, V d x * (Kax (x 0) * H x) from
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)]
    have hcs := abs_boxIntegral_mul_le_l2_sup hL hMH (hV_c d)
      ((hKc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul hHc) hHb
    calc coeff * |∫ x in boxSetND b3 L, V d x * (Kax (x 0) * H x)|
        ≤ coeff * (Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2) * (Real.sqrt (L ^ 3) * M_H)) :=
          mul_le_mul_of_nonneg_left hcs hc_nn
      _ = (coeff * M_H) * (Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2)) := by
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hprod (by positivity)).trans_eq (by ring)
  have hTV0_b := hTV_b 0 (c2 * (((m : ℝ) + 1) * γ₁)) (6 * Real.exp (((n_lap : ℝ) + 2) * L))
    Kc (fun x => P1 x * P2 x) (by positivity) (by positivity) hKc_c (hP1_c.mul hP2_c)
    (fun x hx => by
      have hx0 := dfh_mem_closedBox3_coord hx 0
      have hKb : |Kc (x 0)| ≤ 6 * Real.exp (((n_lap : ℝ) + 2) * L) :=
        ((abs_evan_axial_kernels_le hL hγ1_pos hγs_pos (by dsimp only [R_ax]; positivity)
          (le_trans (le_max_left _ _) hRax_ge) hx0.1 hx0.2).2.trans
          (mul_le_mul_of_nonneg_left hexp_Rax zero_le_two)).trans_eq (by ring)
      dsimp only
      rw [abs_mul, abs_mul (P1 x) (P2 x)]
      refine (mul_le_mul hKb (mul_le_mul (hP1_b x) (hP2_b x) (abs_nonneg _) zero_le_one)
        (by positivity) (by positivity)).trans_eq ?_
      ring)
    (by
      have h1 := mul_le_mul_of_nonneg_left hγ1_hi (by positivity :
        0 ≤ c2 * ((m : ℝ) + 1) * (6 * Real.exp (((n_lap : ℝ) + 2) * L)))
      linarith only [h1, show c2 * (((m : ℝ) + 1) * γ₁) * (6 * Real.exp (((n_lap : ℝ) + 2) * L)) =
        c2 * ((m : ℝ) + 1) * (6 * Real.exp (((n_lap : ℝ) + 2) * L)) * γ₁ by ring,
        show c2 * ((m : ℝ) + 1) * (6 * Real.exp (((n_lap : ℝ) +
          2) * L)) * (4 * (N : ℝ) * (Real.pi / L)) =
        24 * c2 * (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) * Real.exp (((n_lap : ℝ) +
          2) * L) by ring])
  have hTV1_b := hTV_b 1 (c2 * (Real.pi / L))
    (9 * ((m : ℝ) + 1) * (N : ℝ) * Real.exp (((n_lap : ℝ) + 2) * L)) Ks (fun x => D1 x * P2 x)
    (by positivity) (by positivity) hKs_c (hD1_c.mul hP2_c)
    (fun x hx => by
      have hx0 := dfh_mem_closedBox3_coord hx 0
      have hKb := (abs_evan_axial_kernels_le hL hγ1_pos hγs_pos (by dsimp only [R_ax]; positivity)
        (le_trans (le_max_left _ _) hRax_ge) hx0.1 hx0.2).1.trans hexp_Rax
      dsimp only
      rw [abs_mul, abs_mul (D1 x) (P2 x)]
      refine (mul_le_mul hKb (mul_le_mul (hD1_b x) (hP2_b x) (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans_eq ?_
      ring)
    (by
      have hnn : 0 ≤
        c2 * (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) * Real.exp (((n_lap : ℝ) + 2) * L) := by
        positivity
      linarith only [hnn, show c2 * (Real.pi / L) * (9 * ((m : ℝ) + 1) * (N : ℝ) *
        Real.exp (((n_lap : ℝ) + 2) * L)) = 9 * (c2 * (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) *
        Real.exp (((n_lap : ℝ) + 2) * L)) by ring])
  have hTV2_b := hTV_b 2 (c2 * (Real.pi / L))
    (9 * ((m : ℝ) + 1) * (N : ℝ) * Real.exp (((n_lap : ℝ) + 2) * L)) Ks (fun x => P1 x * D2 x)
    (by positivity) (by positivity) hKs_c (hP1_c.mul hD2_c)
    (fun x hx => by
      have hx0 := dfh_mem_closedBox3_coord hx 0
      have hKb := (abs_evan_axial_kernels_le hL hγ1_pos hγs_pos (by dsimp only [R_ax]; positivity)
        (le_trans (le_max_left _ _) hRax_ge) hx0.1 hx0.2).1.trans hexp_Rax
      dsimp only
      rw [abs_mul, abs_mul (P1 x) (D2 x)]
      refine (mul_le_mul hKb (mul_le_mul (hP1_b x) (hD2_b x) (abs_nonneg _) zero_le_one)
        (by positivity) (by positivity)).trans_eq ?_
      ring)
    (by
      have hnn : 0 ≤
        c2 * (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) * Real.exp (((n_lap : ℝ) + 2) * L) := by
        positivity
      linarith only [hnn, show c2 * (Real.pi / L) * (9 * ((m : ℝ) + 1) * (N : ℝ) *
        Real.exp (((n_lap : ℝ) + 2) * L)) = 9 * (c2 * (Real.pi / L) * ((m : ℝ) + 1) * (N : ℝ) *
        Real.exp (((n_lap : ℝ) + 2) * L)) by ring])
  -- Isolate `evanRawMom L Q_r` from `TQ`:
  set E_sp_Q : ℝ :=
    (2 * L ^ 3 / Real.pi) * Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_Q +
      L * M_dQ) / Real.sqrt (N : ℝ)
  have hQa : |(∫ x in boxSetND b3 L, Q_r x * Ks (x 0) * (P1 x * P2 x)) -
      (∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
        L / 2)) * (P1 x * P2 x))| ≤
      M_Q * L ^ 2 * E_ax_val := by
    have hb := evanRot_axial_replace_bound hL hMQ hγ1_pos hγs_pos hm hRax_ge false
      hQ_cd.continuous (hP1_c.mul hP2_c) hQ_b fun x _ => by
        rw [Pi.mul_apply, abs_mul]
        exact (mul_le_mul (hP1_b x) (hP2_b x) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hEax_le (by positivity))
  have hEspQ_nn : 0 ≤ E_sp_Q := by dsimp only [E_sp_Q]; positivity
  have hQb := evanRot_prod_prod_decomp_err 0 hL hEspQ_nn
    (P := P) (Q := Q) (n_lap := n_lap) hQ_cd.continuous (fun Ω₁ Ω₂ hnr _ _ => by
      have hfast : (1 / 2 : ℝ) * (N : ℝ) ≤ |Ω₁| ∨ (1 / 2 : ℝ) * (N : ℝ) ≤ |Ω₂| := by
        rcases hnr with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
        · left; have hAs' : (evanRotAs 0 m N D P : ℝ) =
          (∑ i, (evanRotA 0 m N D i : ℝ)) + (P : ℝ) := by
            unfold evanRotAs; push_cast; rfl
          rw [hAs']; exact (evanRot_freqSum_gap 0 (P := P) (Q :=
            Q) hD_N3 (Finset.mem_filter.mp hσ).2).1
        · right; have hBs' : (evanRotBs 0 m N D Q : ℝ) =
          (∑ i, (evanRotB 0 m N D i : ℝ)) + (Q : ℝ) := by
            unfold evanRotBs; push_cast; rfl
          rw [hBs']; exact (evanRot_freqSum_gap 0 (P := P) (Q :=
            Q) hD_N3 (Finset.mem_filter.mp hσ).2).2
      have hpt : ∀ x : R3, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
          evanTrig c_m (Ω₁ * (Real.pi * (x 1 + L / 2) / L)) *
          evanTrig c_m (Ω₂ * (Real.pi * (x 2 + L / 2) / L)) =
          Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
          evanTrig c_m ((Ω₁ * Real.pi / L) * (x 1 + L / 2)) *
          evanTrig c_m ((Ω₂ * Real.pi / L) * (x 2 + L / 2)) := fun x => by
        congr 1; · congr 1; congr 1; ring
        · congr 1; ring
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      have hscale : ∀ Ω : ℝ, (1 / 2 : ℝ) * (N : ℝ) ≤ |Ω| →
        (Real.pi / (2 * L)) * (N : ℝ) ≤ |Ω * Real.pi / L| :=
        fun Ω h => by rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
                      exact (mul_le_mul_of_nonneg_right h (div_pos Real.pi_pos hL).le).trans_eq'
                        (by ring)
      have hb := abs_evan_spurious_trig_le_C1 (r := 1 + (n_lap : ℝ)) hL hMQ hMdQ (by positivity)
        (by positivity : 0 < (Real.pi / (2 * L)) * (N : ℝ)) hQ_cd hQ_b hdQ_b c_m c_m
        (hfast.imp (hscale Ω₁) (hscale Ω₂))
      refine hb.trans ((div_le_div_of_nonneg_left (by positivity)
        (by positivity : 0 < (Real.pi / (2 * L)) * Real.sqrt (N : ℝ))
        (mul_le_mul_of_nonneg_left hsqN_le (by positivity))).trans ?_)
      have hexp := Real.exp_le_exp.mpr (show (1 + (n_lap : ℝ)) * L ≤
        ((n_lap : ℝ) + 2) * L by nlinarith only [hL])
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (sq_nonneg L)) (by positivity)) (by positivity)).trans_eq
                                                             (by
        dsimp only [E_sp_Q]; field_simp [hL.ne', Real.pi_ne_zero, hsqN_pos.ne']))
  have hTQ_diff : |TQ - evanRawMom L Q_r c_m c_m P Q n_lap| ≤
    c2 * M_Q * L ^ 2 * E_ax_val + 4 * c2 * E_sp_Q := by
    have hc2_ne : c2 ≠ 0 := by dsimp only [c2]; positivity
    have heq : TQ - evanRawMom L Q_r c_m c_m P Q n_lap =
        c2 * ((∫ x in boxSetND b3 L, Q_r x * Ks (x 0) * (P1 x * P2 x)) -
          ∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
            L / 2)) * (P1 x * P2 x)) +
        c2 * ((∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 +
          L / 2)) * (P1 x * P2 x)) -
          (1 / c2) * evanRawMom L Q_r c_m c_m P Q n_lap) := by
      dsimp only [TQ]
      rw [mul_sub, mul_sub, ← mul_assoc, mul_one_div_cancel hc2_ne, one_mul]
      ring
    rw [heq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c2)]
    linarith only [mul_le_mul_of_nonneg_left hQa (by positivity : 0 ≤ c2),
      mul_le_mul_of_nonneg_left hQb (by positivity : 0 ≤ c2),
      show c2 * (4 * E_sp_Q) = 4 * c2 * E_sp_Q by ring,
      show c2 * (M_Q * L ^ 2 * E_ax_val) = c2 * M_Q * L ^ 2 * E_ax_val by ring]
  have htri : |evanRawMom L Q_r c_m c_m P Q n_lap| ≤
      |TV0 + TV1 + TV2 + TQ| + |TV0| + |TV1| + |TV2| +
        |TQ - evanRawMom L Q_r c_m c_m P Q n_lap| := by
    conv_lhs => rw [show evanRawMom L Q_r c_m c_m P Q n_lap =
      (TV0 + TV1 + TV2 + TQ) - TV0 - TV1 - TV2 - (TQ - evanRawMom L Q_r c_m c_m P Q n_lap) by ring]
    exact dfc_abs_sub4 _ _ _ _ _
  set Bq := Real.exp (((n_lap : ℝ) + 2) * L) *
    (c2 * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) * (M_Q + L * M_dQ) * ((m : ℝ) +
      1) * U ^ 2 / Real.sqrt (N : ℝ))
  have hBq_nn : 0 ≤ Bq := by dsimp only [Bq]; positivity
  have h1 : c2 * M_Q * L ^ 2 * E_ax_val ≤ 500 * Bq := by
    dsimp only [E_ax_val, Bq]
    have hm' : M_Q * L ≤ (1 + L) * (M_Q + L * M_dQ) :=
      (mul_le_mul (show M_Q ≤ M_Q + L * M_dQ by nlinarith only [hL, hMdQ])
        (show L ≤ 1 + L by linarith only) hL.le (by positivity)).trans_eq (by ring)
    calc _ = (M_Q * L) * (500 * Real.exp (((n_lap : ℝ) + 2) * L) *
          (c2 * L ^ 2 * (1 + 1 / Real.pi) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by ring)
  have h2 : 4 * c2 * E_sp_Q ≤ 16 * Bq := by
    dsimp only [E_sp_Q, Bq]
    have hm' : L * (1 / Real.pi) * (2 * M_Q + L * M_dQ) * 1 ≤
        (1 + L) * (1 + 1 / Real.pi) * (2 * (M_Q + L * M_dQ)) * (((m : ℝ) + 1) * U ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul (show L ≤ 1 + L by linarith only) (show 1 / Real.pi ≤
                                                              1 + 1 / Real.pi by linarith only)
        (by positivity) (by positivity))
        (show 2 * M_Q + L * M_dQ ≤ 2 * (M_Q + L * M_dQ) by nlinarith only [hL, hMdQ])
        (by positivity) (by positivity))
        (by nlinarith only [hm1_ge1, hU_ge1]) zero_le_one (by positivity)
    calc _ = (L * (1 / Real.pi) * (2 * M_Q + L * M_dQ) * 1) *
          (8 * Real.exp (((n_lap : ℝ) + 2) * L) * (c2 * L ^ 2 / Real.sqrt (N : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq (by ring)
  have h1024 : 1024 * Bq = Real.exp (((n_lap : ℝ) + 2) * L) *
      ((2 : ℝ) ^ (2 * m + 12) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
        (M_Q + L * M_dQ) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)) := by
    have hpow : (2 : ℝ) ^ (2 * m + 12) = 1024 * (2 : ℝ) ^ (2 * m + 2) := by
      rw [show 2 * m + 12 = 10 + (2 * m + 2) by omega, pow_add]; norm_num
    dsimp only [Bq, c2]; rw [hpow]; ring
  have hL2_sum : 24 * c2 * (Real.pi / L) * Real.sqrt (L ^ 3) * ((m : ℝ) + 1) * (N : ℝ) *
      Real.exp (((n_lap : ℝ) + 2) * L) * Real.sqrt (∫ x in boxSetND b3 L, V 0 x ^ 2) +
      24 * c2 * (Real.pi / L) * Real.sqrt (L ^ 3) * ((m : ℝ) + 1) * (N : ℝ) *
        Real.exp (((n_lap : ℝ) + 2) * L) * Real.sqrt (∫ x in boxSetND b3 L, V 1 x ^ 2) +
      24 * c2 * (Real.pi / L) * Real.sqrt (L ^ 3) * ((m : ℝ) + 1) * (N : ℝ) *
        Real.exp (((n_lap : ℝ) + 2) * L) * Real.sqrt (∫ x in boxSetND b3 L, V 2 x ^ 2) =
      Real.exp (((n_lap : ℝ) + 2) * L) * (24 * c2 * (Real.pi / L) * Real.sqrt (L ^ 3) *
        ((m : ℝ) + 1) * (N : ℝ) * L2_V) := by dsimp only [L2_V]; rw [Fin.sum_univ_three]; ring
  linarith only [htri, hLHS_b, hTV0_b, hTV1_b, hTV2_b, hTQ_diff, hL2_sum, h1, h2, h1024, hBq_nn,
    show Real.exp (((n_lap : ℝ) + 2) * L) * (24 * c2 * (Real.pi / L) * Real.sqrt (L ^ 3) *
        ((m : ℝ) + 1) * (N : ℝ) * L2_V + (2 : ℝ) ^ (2 * m + 12) * L ^ 2 * (1 + L) * (1 +
          1 / Real.pi) *
        (M_Q + L * M_dQ) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)) =
      Real.exp (((n_lap : ℝ) + 2) * L) * (24 * c2 * (Real.pi / L) * Real.sqrt (L ^ 3) *
        ((m : ℝ) + 1) * (N : ℝ) * L2_V) +
      Real.exp (((n_lap : ℝ) + 2) * L) * ((2 : ℝ) ^ (2 * m + 12) * L ^ 2 * (1 + L) * (1 +
        1 / Real.pi) *
        (M_Q + L * M_dQ) * ((m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ)) by ring]

/-- **Stage-2 Zero-`C¹` Evanescent Reaction Moment Vanishing (Merely `Continuous` `Q_r`!):** -/
lemma evanRot_reaction_moment_zero_C0 {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k)
    {m P Q n_lap : ℕ} (hm : 1 ≤ m)
    {Q_r : R3 → ℝ} (hQ_c : Continuous Q_r)
    (hI_zero : ∀ N : ℕ,
      let D := Nat.floor (Real.sqrt (evanRotTargetC 0 m L P Q n_lap * (N : ℝ)))
      let A := evanRotA 0 m N D
      let B := evanRotB 0 m N D
      let As := evanRotAs 0 m N D P
      let Bs := evanRotBs 0 m N D Q
      let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A i - 1) (B i - 1)
      let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
      (∀ i : Fin (m + 1), k ^ 2 ≤ wgTransFreq L (A i - 1) (B i - 1) ^ 2) →
      k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 →
      ∫ x in boxSetND b3 L, h x * (Q_r x * ∏ j : Fin (m + 1), gs j x) = 0) :
    let c_m : Bool := decide (m % 2 = 0)
    evanRawMom L Q_r c_m c_m P Q n_lap = 0 := by
  intro c_m
  obtain ⟨M_Q0, hMQ0⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hQ_c.continuousOn
  set M_Q : ℝ := max M_Q0 0
  have hMQ : 0 ≤ M_Q := le_max_right _ _
  have hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q := fun x hx => (hMQ0 x hx).trans (le_max_left _ _)
  suffices hε_all : ∀ ε : ℝ, 0 < ε → |evanRawMom L Q_r c_m c_m P Q n_lap| ≤ ε by
    by_contra hne
    have hpos : 0 < |evanRawMom L Q_r c_m c_m P Q n_lap| := abs_pos.mpr hne
    linarith only [hε_all (|evanRawMom L Q_r c_m c_m P Q n_lap| / 2) (half_pos hpos), hpos]
  intro ε hε
  set c2 : ℝ := (2 : ℝ) ^ (2 * m + 2)
  set ε_sp : ℝ := ε / (8 * c2)
  have hεsp_pos : 0 < ε_sp := by dsimp only [ε_sp, c2]; positivity
  obtain ⟨N_RL, hRL_b⟩ := evanRot_riemann_lebesgue_bound hL
    (hQ_c.mul (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))) hεsp_pos
  set c_t := evanRotTargetC 0 m L P Q n_lap
  set U : ℝ := c_t + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1
  have hU_ge1 : (1 : ℝ) ≤ U := by
    have hk_nn0 : (0 : ℝ) ≤ k * L / Real.pi := by positivity
    dsimp only [U]
    linarith only [evanRotTargetC_pos 0 hm hL P Q n_lap, hk_nn0,
      Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  set C_ax : ℝ := c2 * M_Q * L ^ 2 * Real.exp (((n_lap : ℝ) + 2) * L) *
    (500 * L * (1 + 1 / Real.pi) * ((m : ℝ) + 1) * U ^ 2)
  set R_req : ℝ := max (16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1))
    (max (4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4)
      (max (2 * (N_RL : ℝ)) (max ((40 * Real.pi * ((m : ℝ) + 1) * U ^ 2) ^ 2) ((2 * (C_ax +
        1) / ε) ^ 2))))
  set N : ℕ := Nat.ceil (max R_req 4)
  have hN_ge_req : R_req ≤ (N : ℝ) := (le_max_left R_req 4).trans (Nat.le_ceil _)
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := (le_max_right R_req 4).trans (Nat.le_ceil _)
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith only [hN_ge4])
  have hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N : ℝ) :=
    (le_max_left _ _).trans hN_ge_req
  have hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge_req
  have hN_RL_le : 2 * (N_RL : ℝ) ≤ (N : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_req
  have hN_rate : (40 * Real.pi) * ((m : ℝ) + 1) * U ^ 2 ≤ Real.sqrt (N : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt
      (((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge_req))
  have hCax_le : C_ax / Real.sqrt (N : ℝ) ≤ ε / 2 := by
    have h2 : 2 * (C_ax + 1) / ε ≤ Real.sqrt (N : ℝ) := (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt (((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge_req))
    rw [div_le_iff₀ hsqN_pos, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [(div_le_iff₀ hε).mp h2]
  set D := Nat.floor (Real.sqrt (c_t * (N : ℝ)))
  set A := evanRotA 0 m N D
  set B := evanRotB 0 m N D
  set As := evanRotAs 0 m N D P
  set Bs := evanRotBs 0 m N D Q
  set γ₁ := wgEvanFreq L k (A ⟨0, Nat.succ_pos m⟩ - 1) (B ⟨0, Nat.succ_pos m⟩ - 1)
  set γs := wgEvanFreq L k (As - 1) (Bs - 1)
  have ⟨hD_N3, hmodes, hAs_ge1, hBs_ge1, hAs_ev, _, _, hγ1_lo, hγs_lo, _, _, _, hrate⟩ :=
    evanRot_rate_and_mode_bounds 0 hL hk hm hN_lo hN_k
  have ⟨hRax_ge, _, hEax_le⟩ :=
    evanRot_axial_err_summary hL hN_ge4 hU_ge1 hγ1_lo hγs_lo hrate hN_rate
  have ⟨_, _, hP1_c, hP2_c, _, _, hP1_b, hP2_b, _, _⟩ :=
    evanRot_trig_factors_props 0 hL (m := m) (P := P) (Q := Q) hD_N3
  have hsplit := evanRot_multilinear_exact_split 0 hL (fun i => (hmodes i).1)
    (fun i => (hmodes i).2.1) hAs_ge1 hBs_ge1 (fun i => (hmodes i).2.2.2.2.2)
    (V := fun _ _ => 0) (fun _ => continuous_const) hQ_c
  dsimp only at hsplit
  simp only [zero_mul, add_zero, zero_add, mul_zero, Finset.sum_const_zero, integral_zero] at hsplit
  have hzero := hI_zero N (fun i => (hmodes i).2.2.2.1) hAs_ev
  dsimp only at hzero
  rw [hzero, mul_zero] at hsplit
  have hQa : |∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
        Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
       ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))| ≤ (C_ax / c2) / Real.sqrt (N : ℝ) := by
    have hb := evanRot_axial_replace_bound hL hMQ (lt_of_lt_of_le (by positivity) hγ1_lo)
      (lt_of_lt_of_le (by positivity) hγs_lo) hm hRax_ge false hQ_c (hP1_c.mul hP2_c) hQ_b
      fun x _ => by
        rw [Pi.mul_apply, abs_mul]
        exact (mul_le_mul (hP1_b x) (hP2_b x) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hzero_int : (∫ x in boxSetND b3 L, Q_r x * ((2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) *
        (Real.sinh (γ₁ * (x 0 + L / 2)) ^ (m + 1) * Real.sinh (γs * (L / 2 - x 0)))) *
        ((fun x : R3 => (∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
            Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
          (fun x : R3 => (∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
            Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L))) x) = 0 :=
      (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [Pi.mul_apply, A, B, As, Bs, γ₁, γs])).trans hsplit.symm
    rw [hzero_int, zero_sub, abs_neg] at hb
    refine (hb.trans (mul_le_mul_of_nonneg_left hEax_le (by positivity))).trans_eq ?_
    dsimp only [C_ax, c2]; field_simp
  have hQb := evanRot_prod_prod_decomp_err 0 hL hεsp_pos.le (P := P) (Q := Q) (n_lap := n_lap) hQ_c
    (fun Ω₁ Ω₂ hnr hΩ1 hΩ2 => by
      have hz1 : ∃ z₁ : ℤ, Ω₁ = (z₁ : ℝ) := by
        rcases hΩ1 with rfl | ⟨σ, _, rfl⟩
        · exact ⟨P, by simp⟩
        · exact let ⟨z, hz⟩ := evanFreqSum_nat_eq_int A As σ; ⟨z, hz⟩
      have hz2 : ∃ z₂ : ℤ, Ω₂ = (z₂ : ℝ) := by
        rcases hΩ2 with rfl | ⟨σ, _, rfl⟩
        · exact ⟨Q, by simp⟩
        · exact let ⟨z, hz⟩ := evanFreqSum_nat_eq_int B Bs σ; ⟨z, hz⟩
      obtain ⟨z₁, rfl⟩ := hz1; obtain ⟨z₂, rfl⟩ := hz2
      have hbig : (N_RL : ℝ) ≤ |(z₁ : ℝ)| ∨ (N_RL : ℝ) ≤ |(z₂ : ℝ)| := by
        rcases hnr with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h2⟩
        · left
          have hAs' : (As : ℝ) = (∑ i, (A i : ℝ)) + (P : ℝ) := by
            dsimp only [As]; unfold evanRotAs; push_cast; rfl
          rw [h1, hAs']
          exact (by linarith only [hN_RL_le] : (N_RL : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ)).trans
            (evanRot_freqSum_gap 0 (P := P) (Q := Q) hD_N3 (Finset.mem_filter.mp hσ).2).1
        · right
          have hBs' : (Bs : ℝ) = (∑ i, (B i : ℝ)) + (Q : ℝ) := by
            dsimp only [Bs]; unfold evanRotBs; push_cast; rfl
          rw [h2, hBs']
          exact (by linarith only [hN_RL_le] : (N_RL : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ)).trans
            (evanRot_freqSum_gap 0 (P := P) (Q := Q) hD_N3 (Finset.mem_filter.mp hσ).2).2
      exact abs_integral_evanTrig_int_le_of_RL hRL_b c_m c_m z₁ z₂ hbig)
  have hc2_ne : c2 ≠ 0 := by dsimp only [c2]; positivity
  have hfinal : |evanRawMom L Q_r c_m c_m P Q n_lap| ≤
      c2 * |∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
         ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))| +
      c2 * |(∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
         ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) -
        (1 / c2) * evanRawMom L Q_r c_m c_m P Q n_lap| := by
    conv_lhs => rw [show evanRawMom L Q_r c_m c_m P Q n_lap =
      c2 * (∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
         ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) -
      c2 * ((∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
         ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) -
        (1 / c2) * evanRawMom L Q_r c_m c_m P Q n_lap) by
      rw [mul_sub, ← mul_assoc, mul_one_div_cancel hc2_ne, one_mul, sub_sub_cancel]]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c2)]
  have hc2a : c2 * |∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
        Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
       ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))| ≤ C_ax / Real.sqrt (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hQa (by positivity : 0 ≤ c2)).trans_eq
      (by rw [← mul_div_assoc, mul_div_cancel₀ _ hc2_ne])
  have hc2b : c2 * |(∫ x in boxSetND b3 L, Q_r x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      (((∏ i : Fin (m + 1), Real.sin (Real.pi * (A i : ℝ) * (x 1 + L / 2) / L)) *
        Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
       ((∏ i : Fin (m + 1), Real.sin (Real.pi * (B i : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L)))) -
      (1 / c2) * evanRawMom L Q_r c_m c_m P Q n_lap| ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hQb (by positivity : 0 ≤ c2)).trans_eq
      (by dsimp only [ε_sp, c2]; field_simp; norm_num)
  refine hfinal.trans ?_
  have hsum := add_le_add hc2a hc2b
  linarith only [hsum, hCax_le]
end DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D
end MathlibExt.Analysis.Scattering
