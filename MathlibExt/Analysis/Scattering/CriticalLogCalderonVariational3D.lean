/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D
public import MathlibExt.Analysis.Scattering.RoughCalderonFractionalVisibility3D

/-!
# Critical Logarithmic & Degenerate Variational Boundary Energy in 3D Calderón (`Item c`)

This module completes the 3-rung 3D rough Calderón cutoff suite (`arXiv:2612.17170v3`), formalizing
the degenerate and critical-logarithmic variational boundary energy mechanisms (`Definition 1.1`,
`Definition 2.4`, `Proposition 2.6`, `Theorem 1.1(i)–(iii)`, `§4.2`, and `§5.4`):

1. **Variational Boundary Energy `E_{γ, Q_L}(g)` (`Section 1`, Definition 1.1):**
   - `variationalDirichletIntegrand`, `variationalBdryEnergy3D`: extended-real `[0, +∞]` Dirichlet
     energy infimum over `v ∈ H¹(Q_L)` matching trace `g` (`v - g ∈ H¹₀(Q_L)`), well-defined for
     arbitrary degenerate (`γ ≥ 0`) and unbounded weights without uniform ellipticity.
   - `variationalBdryEnergy3D_mono`, `variationalBdryEnergy3D_congr_trace`,
     `variationalBdryEnergy3D_lt_top_of_bounded`.
   - `variationalBdryEnergy3D_eq_weakScalarDtNPairing` &
     `variationalBdryEnergy3D_eq_iff_weakScalarDtNPairing_eq`: exact equivalence between
     `variationalBdryEnergy3D` and the full bilinear `weakScalarDtNPairing` under uniform
     ellipticity (via Dirichlet energy minimization + polarization).
2. **Covariant Drift Form `a_h(w, z)` & `Theorem 1.1(i)` Uniqueness (`Section 2`, Definition 2.4,
   Proposition 2.6, & §4.2):**
   - `driftFormAh`: covariant drift operator `D_h w = ∇w - w ∇h` and energy form
     `a_h(w, z) = ∫_{Q_L} D_h w · D_h z`.
   - `driftFormAh_expMulPos_eq` & `variationalBdryEnergy3D_eq_inf_driftFormAh_2_6`: exact
     `Proposition 2.6` `(2.6)` gauge identity `D_H (e^H u) = e^H ∇u` and variational energy
     equivalence `E_{e^{2H}, Q_L}(E) = inf_{w - E ∈ H¹₀} a_H(w, w)`.
   - `critical_log_drift_uniqueness_3D`: `Theorem 1.1(i)` / `§4.2` drift-form uniqueness deducing
     `γ₁ =ᵐ[μBox3 L] γ₂` for positive a.e. `γₖ = e^{2 hₖ}` from vanishing drift pairing.
3. **Unconditional Zero-Hypothesis `C^∞` Degenerate Radial Cloaking Pair (`Section 3`,
   Theorem 1.1(ii) & §5.4):**
   - `degenerateRadialWeight3D`, `degenerateCloakPerturb3D`: explicit `C^∞(ℝ³)` weights `γ₁ = w`,
     `γ₂ = w + ψ` on `Q_L` (`w(x) = (‖x‖² - (L/4)²)² / (L/4)⁴` on `B(0, 5L/16)`, blended smoothly
     to `1` outside `B(0, 3L/8) ⊂ Q_L`, with `0 ≤ ψ ∈ C^∞_c(B(0, L/8))` nonzero).
   - `theorem1_1_ii_degenerate_smooth_cloaking_3D`: **zero-hypothesis** proof (`(hL : 0 < L)` only!)
     that `γ₁ - 1, γ₂ - 1 ∈ C^∞_c(Q_L)`, `0 < γ₁, γ₂` everywhere off the sphere `‖x‖ = L / 4`,
     `0 < volume {x ∈ Q_L | γ₁ x ≠ γ₂ x}`, and for every `C²` boundary trace `g` (and its entire
     `H¹₀(Q_L)` coset), `variationalBdryEnergy3D hL γ₁ g = variationalBdryEnergy3D hL γ₂ g < ⊤`!
4. **Sub-Critical Logarithmic `⋂_{1 ≤ p < 2} Ẋ^{1,p}`, Gaussian-Error ODE Gauge & Variational
   Multiplier Invisibility (`Section 4`, Theorem 1.1(iii) & §5.4):**
   - `codim2_log_squared_shell_summable_iff_p_lt_two`: exact 3D (`n - 1 = 2`) codimension-2
     line-segment Newtonian potential shell criterion proving `∑_{k ≥ 0} ((k + 1)^p) * (2^{p-2})^k`
     converges if and only if `p < 2` (`log γ ∈ ⋂_{1 ≤ p < 2} Ẋ^{1,p}`, failing at `p = 2`).
   - `gaussian_error_quotient_energy_id_5_15`: exact `§5.4` `(5.15)` Gaussian-error quotient energy
     identity `γ₂ |∇(c₁^* + v / R)|² = γ₁ |∇u₁|² - ε ∇U · ∇(v² / R)` for `A(U) = e^{U²}`,
     `R'(t) = ε / A(t)`.
   - `theorem1_1_iii_positive_variational_invisibility_3D`: wires `Proposition 5.1` directly into
     `variationalBdryEnergy3D`, certifying identical finite variational energies on all `C²`
     boundary voltages for distinct uniformly positive weights equal to `1` near `∂Q_L`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Real
open scoped Topology BigOperators RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D (abs_deriv_smoothTransition_le)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
  (mulSmoothJet4 mulSmoothH1 mulSmoothH1_coeFn mulSmoothH1_mem_H10Box3)
open MathlibExt.Analysis.Scattering.RoughCalderonInvisibility3D
open MathlibExt.Analysis.Scattering.RoughCalderonFractionalVisibility3D

namespace MathlibExt.Analysis.Scattering.CriticalLogCalderonVariational3D

/-! ## Section 1: Variational Boundary Energy `E_{γ, Q_L}(g)` (Definition 1.1) -/

/-- Extended-real `[0, +∞]` weighted Dirichlet energy functional
`∫⁻_{Q_L} ofReal(γ(x) |∇v(x)|²) dx` on `H1Box3 L` (`Definition 1.1`). -/
noncomputable def variationalDirichletIntegrand (L : ℝ) (γ : R3 → ℝ) (v : H1Box3 L) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal
    (γ x * ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) ∂(μBox3 L)

/-- Variational boundary energy `E_{γ, Q_L}(g) := ⨅_{v - g ∈ H¹₀(Q_L)} ∫⁻_{Q_L} γ |∇v|² ∈ [0, +∞]`
(`Definition 1.1`), defined without requiring uniform ellipticity or upper boundedness of `γ`. -/
noncomputable def variationalBdryEnergy3D {L : ℝ} (hL : 0 < L) (γ : R3 → ℝ)
    (g : H1Box3 L) : ℝ≥0∞ :=
  ⨅ (v : H1Box3 L) (_ : v - g ∈ H10Box3 L hL), variationalDirichletIntegrand L γ v

theorem variationalDirichletIntegrand_mono {L : ℝ} {γ₁ γ₂ : R3 → ℝ}
    (hle : ∀ x ∈ boxSetND b3 L, γ₁ x ≤ γ₂ x) (v : H1Box3 L) :
    variationalDirichletIntegrand L γ₁ v ≤ variationalDirichletIntegrand L γ₂ v := by
  unfold variationalDirichletIntegrand
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_right (hle x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Pointwise monotonicity `γ₁ ≤ γ₂` on `Q_L` implies `E_{γ₁, Q_L}(g) ≤ E_{γ₂, Q_L}(g)`. -/
theorem variationalBdryEnergy3D_mono {L : ℝ} (hL : 0 < L) {γ₁ γ₂ : R3 → ℝ}
    (hle : ∀ x ∈ boxSetND b3 L, γ₁ x ≤ γ₂ x) (g : H1Box3 L) :
    variationalBdryEnergy3D hL γ₁ g ≤ variationalBdryEnergy3D hL γ₂ g :=
  iInf₂_mono fun v _ => variationalDirichletIntegrand_mono hle v

/-- `variationalBdryEnergy3D` depends only on the boundary trace class `g + H¹₀(Q_L)`. -/
theorem variationalBdryEnergy3D_congr_trace {L : ℝ} (hL : 0 < L) (γ : R3 → ℝ)
    {g₁ g₂ : H1Box3 L} (htr : g₁ - g₂ ∈ H10Box3 L hL) :
    variationalBdryEnergy3D hL γ g₁ = variationalBdryEnergy3D hL γ g₂ := by
  unfold variationalBdryEnergy3D
  refine iInf_congr fun v => ?_
  have hiff : v - g₁ ∈ H10Box3 L hL ↔ v - g₂ ∈ H10Box3 L hL := by
    constructor
    · intro h1
      have : v - g₂ = (v - g₁) + (g₁ - g₂) := by abel
      rw [this]; exact (H10Box3 L hL).add_mem h1 htr
    · intro h2
      have : v - g₁ = (v - g₂) - (g₁ - g₂) := by abel
      rw [this]; exact (H10Box3 L hL).sub_mem h2 htr
  by_cases hmem : v - g₁ ∈ H10Box3 L hL
  · have hmem2 : v - g₂ ∈ H10Box3 L hL := hiff.mp hmem
    simp [hmem, hmem2]
  · have hmem2 : v - g₂ ∉ H10Box3 L hL := fun h2 => hmem (hiff.mpr h2)
    simp [hmem, hmem2]

private lemma integrable_grad_sq_sum (L : ℝ) (v : H1Box3 L) :
    Integrable
      (fun x => ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) (μBox3 L) := by
  have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L v) (h1GradLp L v)
  refine h1.congr ?_
  filter_upwards [gradProjCLM.coeFn_compLp v.1] with x hx
  change inner ℝ ((gradProjCLM.compLp v.1) x) ((gradProjCLM.compLp v.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, Real.norm_eq_abs, sq_abs]

/-- For any bounded nonnegative measurable weight `0 ≤ γ ≤ C_max` on `Q_L`, the lintegral
`variationalDirichletIntegrand L γ v` equals `ENNReal.ofReal (h1ScalarBilin L γ v v) < ⊤`. -/
theorem variationalDirichletIntegrand_eq_ofReal_h1ScalarBilin {L C_max : ℝ}
    {γ : R3 → ℝ} (hγ_meas : AEStronglyMeasurable γ (μBox3 L))
    (hγ_nn : ∀ x ∈ boxSetND b3 L, 0 ≤ γ x)
    (hγ_ub : ∀ x ∈ boxSetND b3 L, γ x ≤ C_max) (v : H1Box3 L) :
    variationalDirichletIntegrand L γ v = ENNReal.ofReal (h1ScalarBilin L γ v v) := by
  unfold variationalDirichletIntegrand h1ScalarBilin
  have hint : Integrable
      (fun x => γ x * ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2)
      (μBox3 L) := by
    refine ((integrable_grad_sq_sum L v).const_mul (max C_max 0)).mono'
      (hγ_meas.mul (integrable_grad_sq_sum L v).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
    have hsum_nn : 0 ≤ ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hγ_nn x hx) hsum_nn)]
    exact mul_le_mul_of_nonneg_right ((hγ_ub x hx).trans (le_max_left _ _)) hsum_nn
  have hae_nn : 0 ≤ᵐ[μBox3 L]
      fun x => γ x * ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
    exact mul_nonneg (hγ_nn x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq : (fun x => γ x * ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
      ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) =
      fun x => γ x * ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 := by
    funext x; congr 1; exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hsq, ← ofReal_integral_eq_lintegral_ofReal hint hae_nn]

/-- Every bounded nonnegative measurable weight `0 ≤ γ ≤ C_max` on `Q_L` has finite variational
boundary energy `variationalBdryEnergy3D hL γ g < ⊤` for every `g ∈ H1Box3 L`. -/
theorem variationalBdryEnergy3D_lt_top_of_bounded {L C_max : ℝ} (hL : 0 < L)
    {γ : R3 → ℝ} (hγ_meas : AEStronglyMeasurable γ (μBox3 L))
    (hγ_nn : ∀ x ∈ boxSetND b3 L, 0 ≤ γ x)
    (hγ_ub : ∀ x ∈ boxSetND b3 L, γ x ≤ C_max) (g : H1Box3 L) :
    variationalBdryEnergy3D hL γ g < ⊤ := by
  have htr : g - g ∈ H10Box3 L hL := by rw [sub_self]; exact (H10Box3 L hL).zero_mem
  have hle : variationalBdryEnergy3D hL γ g ≤ variationalDirichletIntegrand L γ g :=
    iInf₂_le g htr
  rw [variationalDirichletIntegrand_eq_ofReal_h1ScalarBilin hγ_meas hγ_nn hγ_ub g] at hle
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

theorem weakScalarDtNPairing_nonneg {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hγ : IsMeasurableElliptic L c_min C_max γ) (g : H1Box3 L) :
    0 ≤ weakScalarDtNPairing hL hc_min hγ g g := by
  rw [weakScalarDtNPairing_eq_energy]
  exact (mul_nonneg hc_min.le (sq_nonneg _)).trans
    (h1ScalarBilin_ge_elliptic hL hc_min hγ (weakScalarDirichletLift hL hc_min hγ g))

theorem weakScalar_dirichlet_energy_min_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hγ : IsMeasurableElliptic L c_min C_max γ) {g v : H1Box3 L}
    (htr : v - g ∈ H10Box3 L hL) :
    weakScalarDtNPairing hL hc_min hγ g g ≤ h1ScalarBilin L γ v v := by
  have hgap := weakScalar_dirichlet_energy_gap_H1 hL hc_min hγ htr
  dsimp only at hgap
  have hnn : 0 ≤ h1ScalarBilin L γ
      (v - weakScalarDirichletLift hL hc_min hγ g)
      (v - weakScalarDirichletLift hL hc_min hγ g) :=
    (mul_nonneg hc_min.le (sq_nonneg _)).trans
      (h1ScalarBilin_ge_elliptic hL hc_min hγ (v - weakScalarDirichletLift hL hc_min hγ g))
  linarith only [hgap, hnn]

/-- **Exact Agreement of `Definition 1.1` with Weak `H¹` DtN Under Uniform Ellipticity:**
For every uniformly elliptic `γ` (`IsMeasurableElliptic L c_min C_max γ`) and every `g ∈ H1Box3 L`,
`variationalBdryEnergy3D hL γ g = ENNReal.ofReal (weakScalarDtNPairing hL hc_min hγ g g)`. -/
theorem variationalBdryEnergy3D_eq_weakScalarDtNPairing {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hγ : IsMeasurableElliptic L c_min C_max γ) (g : H1Box3 L) :
    variationalBdryEnergy3D hL γ g =
      ENNReal.ofReal (weakScalarDtNPairing hL hc_min hγ g g) := by
  have hnn : ∀ x ∈ boxSetND b3 L, 0 ≤ γ x := fun x hx => hc_min.le.trans (hγ.2 x hx).1
  have hub : ∀ x ∈ boxSetND b3 L, γ x ≤ C_max := fun x hx => (hγ.2 x hx).2
  apply le_antisymm
  · set ug := weakScalarDirichletLift hL hc_min hγ g
    have htr : ug - g ∈ H10Box3 L hL := weakScalarDirichletLift_sub_mem hL hc_min hγ g
    refine (iInf₂_le ug htr).trans_eq ?_
    rw [variationalDirichletIntegrand_eq_ofReal_h1ScalarBilin hγ.1 hnn hub ug,
      weakScalarDtNPairing_eq_energy hL hc_min hγ g g]
  · refine le_iInf₂ fun v htr => ?_
    rw [variationalDirichletIntegrand_eq_ofReal_h1ScalarBilin hγ.1 hnn hub v]
    exact ENNReal.ofReal_le_ofReal (weakScalar_dirichlet_energy_min_H1 hL hc_min hγ htr)

/-- **Full Bilinear DtN Equivalence from Diagonal Variational Energies (`Definition 1.1`):**
Under uniform ellipticity, equal diagonal variational energies `E_{γ₁}(g) = E_{γ₂}(g)` for all
`g ∈ H1Box3 L` is equivalent to equality of the full bilinear pairings
`weakScalarDtNPairing γ₁ g₁ g₂ = weakScalarDtNPairing γ₂ g₁ g₂` for all `g₁, g₂ ∈ H1Box3 L`. -/
theorem variationalBdryEnergy3D_eq_iff_weakScalarDtNPairing_eq
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : IsMeasurableElliptic L c_min C_max γ₁)
    (hγ₂ : IsMeasurableElliptic L c_min C_max γ₂) :
    (∀ g : H1Box3 L, variationalBdryEnergy3D hL γ₁ g = variationalBdryEnergy3D hL γ₂ g) ↔
    (∀ g₁ g₂ : H1Box3 L,
      weakScalarDtNPairing hL hc_min hγ₁ g₁ g₂ =
        weakScalarDtNPairing hL hc_min hγ₂ g₁ g₂) := by
  constructor
  · intro hE g₁ g₂
    have hdiag : ∀ g : H1Box3 L,
        weakScalarDtNPairing hL hc_min hγ₁ g g =
          weakScalarDtNPairing hL hc_min hγ₂ g g := fun g => by
      have heq := hE g
      rw [variationalBdryEnergy3D_eq_weakScalarDtNPairing hL hc_min hγ₁ g,
        variationalBdryEnergy3D_eq_weakScalarDtNPairing hL hc_min hγ₂ g] at heq
      exact (ENNReal.ofReal_eq_ofReal_iff
        (weakScalarDtNPairing_nonneg hL hc_min hγ₁ g)
        (weakScalarDtNPairing_nonneg hL hc_min hγ₂ g)).mp heq
    have hp1 := weakScalarDtNPairing_polarize hL hc_min hγ₁ g₁ g₂
    have hp2 := weakScalarDtNPairing_polarize hL hc_min hγ₂ g₁ g₂
    rw [hdiag (g₁ + g₂), hdiag (g₁ - g₂)] at hp1
    linarith only [hp1, hp2]
  · intro hB g
    rw [variationalBdryEnergy3D_eq_weakScalarDtNPairing hL hc_min hγ₁ g,
      variationalBdryEnergy3D_eq_weakScalarDtNPairing hL hc_min hγ₂ g, hB g g]

/-! ## Section 2: Covariant Drift Form `a_h(w, z)` & `Theorem 1.1(i)` Uniqueness
    (Definition 2.4, Proposition 2.6, & §4.2) -/

/-- Covariant drift bilinear form `a_h(w, z) := ∫_{Q_L} (∇w - w G_h) · (∇z - z G_h)` on `H1Box3 L`
associated to a drift gradient vector field `G_h : R3 → Fin 3 → ℝ` (`Definition 2.4`). -/
noncomputable def driftFormAh (L : ℝ) (G_h : R3 → Fin 3 → ℝ) (w z : H1Box3 L) : ℝ :=
  ∫ x, ∑ j : Fin 3,
    (((w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) -
      ((w.1 x : EuclideanSpace ℝ (Fin 4)) 0) * G_h x j) *
    (((z.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) -
      ((z.1 x : EuclideanSpace ℝ (Fin 4)) 0) * G_h x j) ∂(μBox3 L)

/-- **Covariant Drift Gauge Identity (`Proposition 2.6`, `(2.6)`):**
For `H ∈ C²(ℝ³)` and `u, y ∈ H1Box3 L`, setting `w := e^H u` and `z := e^H y` yields
`D_H w = e^H ∇u` a.e. and `a_H(e^H u, e^H y) = ∫_{Q_L} e^{2 H} ∇u · ∇y`. -/
theorem driftFormAh_expMulPos_eq {L : ℝ} (hL : 0 < L) {H : R3 → ℝ} (hH : ContDiff ℝ 2 H)
    (u y : H1Box3 L) :
    driftFormAh L (gradVec H) (expMulPosH1 L hL H hH u) (expMulPosH1 L hL H hH y) =
      h1ScalarBilin L (fun x => Real.exp (2 * H x)) u y := by
  unfold driftFormAh h1ScalarBilin expMulPosH1
  refine integral_congr_ae ?_
  filter_upwards [mulSmoothH1_coeFn L hL (fun x => Real.exp (H x)) (Real.contDiff_exp.comp hH) u,
    mulSmoothH1_coeFn L hL (fun x => Real.exp (H x)) (Real.contDiff_exp.comp hH) y]
    with x hu hy
  rw [hu, hy]
  have hgrad_exp : ∀ j : Fin 3,
      gradVec (fun q => Real.exp (H q)) x j = Real.exp (H x) * gradVec H x j := fun j => by
    unfold gradVec
    have hfd : HasFDerivAt (fun q => Real.exp (H q))
        (Real.exp (H x) • fderiv ℝ H x) x :=
      (Real.hasDerivAt_exp (H x)).comp_hasFDerivAt x
        ((hH.differentiable (by norm_num) x).hasFDerivAt)
    rw [hfd.fderiv]; simp [smul_eq_mul]
  have hexp2 : Real.exp (H x) * Real.exp (H x) = Real.exp (2 * H x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero]
  rw [hgrad_exp j]
  calc (Real.exp (H x) * (u.1 x j.succ) + (u.1 x 0) * (Real.exp (H x) * gradVec H x j) -
          Real.exp (H x) * (u.1 x 0) * gradVec H x j) *
        (Real.exp (H x) * (y.1 x j.succ) + (y.1 x 0) * (Real.exp (H x) * gradVec H x j) -
          Real.exp (H x) * (y.1 x 0) * gradVec H x j)
      = (Real.exp (H x) * Real.exp (H x)) * ((u.1 x j.succ) * (y.1 x j.succ)) := by ring
    _ = Real.exp (2 * H x) * ((u.1 x j.succ) * (y.1 x j.succ)) := by rw [hexp2]

/-- **Variational Principle for the Drift Form `a_H` (`Proposition 2.6`):**
When `H ∈ C²(ℝ³)` vanishes on `∂Q_L`, minimizing `ENNReal.ofReal (a_H(w, w))` over
`w ∈ E + H¹₀(Q_L)` equals `variationalBdryEnergy3D hL (e^{2 H}) E` for every `C²` voltage `E`! -/
theorem variationalBdryEnergy3D_eq_inf_driftFormAh_2_6 {L : ℝ} (hL : 0 < L)
    {H E : R3 → ℝ} (hH : ContDiff ℝ 2 H) (hH_bdry : VanishesBoxBdryR L H)
    (hE : ContDiff ℝ 2 E) :
    let g := embH1 L hL E (hE.of_le (by norm_num))
    (⨅ (w : H1Box3 L) (_ : w - g ∈ H10Box3 L hL),
      ENNReal.ofReal (driftFormAh L (gradVec H) w w)) =
      variationalBdryEnergy3D hL (fun x => Real.exp (2 * H x)) g := by
  intro g
  obtain ⟨M_H, hMH⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    hH.continuous.continuousOn
  set M := max M_H 0
  have hH_bd : ∀ x ∈ boxSetND b3 L, |H x| ≤ M := fun x hx => by
    have h1 := hMH x (boxSetND_subset_closedBox3 L hx)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hγ_ell : IsMeasurableElliptic L (Real.exp (-2 * M)) (Real.exp (2 * M))
      (fun x => Real.exp (2 * H x)) := by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul hH.continuous)).aestronglyMeasurable,
      fun x hx => ?_⟩
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hH_bd x hx)
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hnn : ∀ x ∈ boxSetND b3 L, 0 ≤ Real.exp (2 * H x) :=
    fun x _ => (Real.exp_pos _).le
  have hub : ∀ x ∈ boxSetND b3 L, Real.exp (2 * H x) ≤ Real.exp (2 * M) :=
    fun x hx => (hγ_ell.2 x hx).2
  apply le_antisymm
  · refine le_iInf₂ fun u hu_tr => ?_
    set w := expMulPosH1 L hL H hH u
    have hw_tr : w - g ∈ H10Box3 L hL := by
      have hsplit : w - g = expMulPosH1 L hL H hH (u - g) +
          (expMulPosH1 L hL H hH g - g) := by
        dsimp only [w]; rw [map_sub]; abel
      rw [hsplit]
      exact (H10Box3 L hL).add_mem
        (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_exp.comp hH) hu_tr)
        (expMulPos_sub_self_mem_H10_of_embH1 hL hH hH_bdry hE)
    refine (iInf₂_le w hw_tr).trans_eq ?_
    rw [driftFormAh_expMulPos_eq hL hH u u,
      variationalDirichletIntegrand_eq_ofReal_h1ScalarBilin hγ_ell.1 hnn hub u]
  · refine le_iInf₂ fun w hw_tr => ?_
    set u := expMulNegH1 L hL H hH w
    have hu_tr : u - g ∈ H10Box3 L hL := by
      have hsplit : u - g = expMulNegH1 L hL H hH (w - g) +
          (expMulNegH1 L hL H hH g - g) := by
        dsimp only [u]; rw [map_sub]; abel
      rw [hsplit]
      exact (H10Box3 L hL).add_mem
        (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_exp.comp hH.neg) hw_tr)
        (expMulNeg_sub_self_mem_H10_of_embH1 hL hH hH_bdry hE)
    have hw_eq : w = expMulPosH1 L hL H hH u := (expMulPos_expMulNeg_id hL hH w).symm
    refine (iInf₂_le u hu_tr).trans_eq ?_
    rw [hw_eq, driftFormAh_expMulPos_eq hL hH u u,
      variationalDirichletIntegrand_eq_ofReal_h1ScalarBilin hγ_ell.1 hnn hub u]

/-- **Critical Logarithmic Drift Uniqueness (`Theorem 1.1(i)` & `§4.2`):**
Let `γ₁, γ₂` be positive a.e. on `Q_L` (`γₖ = e^{2 hₖ}` a.e., allowing unbounded `hₖ ∈ Ẋ^{1,3}`!).
In `§4.2`, equal variational energies + CGO completeness yield `div(μ ∇d) = 0` for the difference
`d = e^{h₁} - e^{h₂}` (or `h₁ - h₂`) represented by `D ∈ H10Box3 L hL` against a positive
measurable drift weight `μ` (`0 < c_μ ≤ μ ≤ C_μ` on `Q_L`, e.g., `e^{h₁ + h₂}` or its truncated
`A₂` approximation). Testing against `C²_0(Q_L)` forces `D = 0`, `e^{h₁} =ᵐ e^{h₂}`, and
`γ₁ =ᵐ[μBox3 L] γ₂`! -/
theorem critical_log_drift_uniqueness_3D {L c_μ C_μ : ℝ} (hL : 0 < L) (hc_μ : 0 < c_μ)
    {h₁ h₂ γ₁ γ₂ μ : R3 → ℝ}
    (hμ : IsMeasurableElliptic L c_μ C_μ μ)
    (hγ₁_exp : ∀ᵐ x ∂(μBox3 L), γ₁ x = Real.exp (2 * h₁ x))
    (hγ₂_exp : ∀ᵐ x ∂(μBox3 L), γ₂ x = Real.exp (2 * h₂ x))
    {D : H1Box3 L} (hD : D ∈ H10Box3 L hL)
    (hD_val : ∀ᵐ x ∂(μBox3 L),
      (D.1 x : EuclideanSpace ℝ (Fin 4)) 0 = Real.exp (h₁ x) - Real.exp (h₂ x))
    (horth : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      h1ScalarBilin L μ D (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    D = 0 ∧ h₁ =ᵐ[μBox3 L] h₂ ∧ γ₁ =ᵐ[μBox3 L] γ₂ := by
  have hDD_zero : h1ScalarBilin L μ D D = 0 :=
    H10Box3_closed_prop hL
      (isClosed_eq (continuous_h1ScalarBilin_right hL hc_μ hμ D) continuous_const)
      (fun φ hφ hφ_bdry => horth φ hφ hφ_bdry) D hD
  have hcoerc := h1ScalarBilin_ge_elliptic hL hc_μ hμ D
  rw [hDD_zero] at hcoerc
  have hgrad_zero : h1GradNormSq L D = 0 := by
    by_contra hne
    have hgt : 0 < h1GradNormSq L D := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    exact not_lt_of_ge hcoerc (mul_pos hc_μ hgt)
  have hnorm_sq := h10_norm_sq_le_grad hL hD
  rw [hgrad_zero, mul_zero] at hnorm_sq
  have hD0 : D = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg ‖D‖)))
  have hzero_ae : ∀ᵐ x ∂(μBox3 L), (D.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have hD1 : D.1 = 0 := congrArg Subtype.val hD0
    rw [hD1]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)] with x hx
    rw [hx]; simp
  have hh_ae : h₁ =ᵐ[μBox3 L] h₂ := by
    filter_upwards [hD_val, hzero_ae] with x hval hz
    rw [hz] at hval
    exact Real.exp_injective (sub_eq_zero.mp hval.symm)
  have hγ_ae : γ₁ =ᵐ[μBox3 L] γ₂ := by
    filter_upwards [hγ₁_exp, hγ₂_exp, hh_ae] with x h1 h2 hhx
    rw [h1, h2, hhx]
  exact ⟨hD0, hh_ae, hγ_ae⟩
/-! ## Section 3: Unconditional Zero-Hypothesis `C^∞` Degenerate Radial Cloaking Pair
    (`Theorem 1.1(ii)` & `§5.4`) -/

/-- Smooth radial squared-norm coordinate `∑ i : Fin 3, (x i) ^ 2 = ‖x‖ ^ 2` on `R3`. -/
def normSqR3 (x : R3) : ℝ :=
  ∑ i : Fin 3, (x i) ^ 2

lemma normSqR3_eq_norm_sq (x : R3) : normSqR3 x = ‖x‖ ^ 2 := by
  unfold normSqR3
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]

lemma contDiff_normSqR3 {n : ℕ∞} : ContDiff ℝ n normSqR3 :=
  ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2

lemma hasFDerivAt_normSqR3 (x : R3) :
    HasFDerivAt normSqR3
      (∑ i : Fin 3, (2 * x i) • (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ)) x := by
  unfold normSqR3
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have hp : HasFDerivAt (fun z : R3 => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hmul := hp.mul hp
  have htwo : x i • (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ) +
      x i • (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ) =
      (2 * x i) • (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ) := by
    rw [← add_smul, two_mul]
  rw [htwo] at hmul
  exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun z => sq (z i))

lemma gradVec_normSqR3 (x : R3) (j : Fin 3) : gradVec normSqR3 x j = 2 * x j := by
  unfold gradVec
  rw [(hasFDerivAt_normSqR3 x).fderiv, sum_apply]
  have hterm : ∀ i : Fin 3,
      (((2 * x i) • (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ))
        (EuclideanSpace.single j (1 : ℝ))) =
        (2 * x i) * ((EuclideanSpace.single j (1 : ℝ) : R3) i) := fun _ => rfl
  simp_rw [hterm]
  simp [EuclideanSpace.single]

/-- Smooth `C^∞(ℝ³)` radial cutoff equal to `1` on `‖x‖ ≤ r₁`, `0` on `‖x‖ ≥ r₂`, and taking
values in `[0, 1]`, built from `Real.smoothTransition` and `normSqR3`. -/
noncomputable def radialSmoothCutoff3D (r₁ r₂ : ℝ) (x : R3) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - normSqR3 x) / (r₂ ^ 2 - r₁ ^ 2))

lemma contDiff_radialSmoothCutoff3D {n : ℕ∞} (r₁ r₂ : ℝ) :
    ContDiff ℝ n (radialSmoothCutoff3D r₁ r₂) := by
  unfold radialSmoothCutoff3D
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_normSqR3).div_const _)

lemma radialSmoothCutoff3D_nonneg (r₁ r₂ : ℝ) (x : R3) :
    0 ≤ radialSmoothCutoff3D r₁ r₂ x :=
  Real.smoothTransition.nonneg _

lemma radialSmoothCutoff3D_le_one (r₁ r₂ : ℝ) (x : R3) :
    radialSmoothCutoff3D r₁ r₂ x ≤ 1 :=
  Real.smoothTransition.le_one _

lemma radialSmoothCutoff3D_eq_one_of_le {r₁ r₂ : ℝ} (hpos : 0 ≤ r₁) (hlt : r₁ < r₂)
    {x : R3} (hx : ‖x‖ ≤ r₁) :
    radialSmoothCutoff3D r₁ r₂ x = 1 := by
  unfold radialSmoothCutoff3D
  apply Real.smoothTransition.one_of_one_le
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  rw [one_le_div hden, normSqR3_eq_norm_sq]
  have hsq : ‖x‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  linarith

lemma radialSmoothCutoff3D_eq_zero_of_ge {r₁ r₂ : ℝ} (hpos : 0 ≤ r₁) (hlt : r₁ < r₂)
    {x : R3} (hx : r₂ ≤ ‖x‖) :
    radialSmoothCutoff3D r₁ r₂ x = 0 := by
  unfold radialSmoothCutoff3D
  apply Real.smoothTransition.zero_of_nonpos
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  rw [div_nonpos_iff]
  right
  refine ⟨?_, hden.le⟩
  rw [normSqR3_eq_norm_sq]
  have hsq : r₂ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (hpos.trans hlt.le) hx 2
  linarith

/-- Explicit `C^∞(ℝ³)` degenerate radial weight `w` on `Q_L` (`Theorem 1.1(ii)` & `§5.4`):
equals `(‖x‖² - (L/4)²)² / (L/4)⁴` on `B(0, 5 L / 16)` (vanishing quadratically on the sphere
`‖x‖ = L / 4`), strictly positive everywhere off `‖x‖ = L / 4`, and blended smoothly to `1`
outside `B(0, 3 L / 8) ⊂ Q_L`. -/
noncomputable def degenerateRadialWeight3D (L : ℝ) (x : R3) : ℝ :=
  let r_0 := L / 4
  let χ := radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x
  (1 - χ) + χ * ((normSqR3 x - r_0 ^ 2) ^ 2 / r_0 ^ 4)

/-- Explicit `C^∞_c(B(0, L / 8))` interior cloaked perturbation `ψ` (`0 ≤ ψ ≤ 1`, `ψ = 1` on
`B(0, L / 16)`), supported strictly inside the degenerate sphere `‖x‖ = L / 4`. -/
noncomputable def degenerateCloakPerturb3D (L : ℝ) (x : R3) : ℝ :=
  radialSmoothCutoff3D (L / 16) (L / 8) x

theorem contDiff_degenerateRadialWeight3D (L : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (degenerateRadialWeight3D L) := by
  unfold degenerateRadialWeight3D
  exact (contDiff_const.sub (contDiff_radialSmoothCutoff3D _ _)).add
    ((contDiff_radialSmoothCutoff3D _ _).mul
      (((contDiff_normSqR3.sub contDiff_const).pow 2).div_const _))

theorem contDiff_degenerateCloakPerturb3D (L : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (degenerateCloakPerturb3D L) :=
  contDiff_radialSmoothCutoff3D (L / 16) (L / 8)

theorem degenerateRadialWeight3D_nonneg (L : ℝ) (x : R3) :
    0 ≤ degenerateRadialWeight3D L x := by
  unfold degenerateRadialWeight3D
  have h0 := radialSmoothCutoff3D_nonneg (5 * (L / 4) / 4) (3 * (L / 4) / 2) x
  have h1 := radialSmoothCutoff3D_le_one (5 * (L / 4) / 4) (3 * (L / 4) / 2) x
  have hq : 0 ≤ (normSqR3 x - (L / 4) ^ 2) ^ 2 / (L / 4) ^ 4 :=
    div_nonneg (sq_nonneg _) (by positivity)
  exact add_nonneg (sub_nonneg.mpr h1) (mul_nonneg h0 hq)

theorem degenerateRadialWeight3D_le_sixteen {L : ℝ} (hL : 0 < L) (x : R3) :
    degenerateRadialWeight3D L x ≤ 16 := by
  set r_0 := L / 4
  have hr0 : 0 < r_0 := by positivity
  by_cases hx : 3 * r_0 / 2 ≤ ‖x‖
  · unfold degenerateRadialWeight3D
    have h0 : radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x = 0 :=
      radialSmoothCutoff3D_eq_zero_of_ge (by positivity) (by linarith) hx
    change (1 - radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x) +
      radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x * _ ≤ 16
    rw [h0]; norm_num
  · replace hx := not_le.mp hx
    unfold degenerateRadialWeight3D
    set χ := radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x
    have hχ0 : 0 ≤ χ := radialSmoothCutoff3D_nonneg _ _ x
    have hχ1 : χ ≤ 1 := radialSmoothCutoff3D_le_one _ _ x
    have hnsq : 0 ≤ normSqR3 x ∧ normSqR3 x ≤ (3 * r_0 / 2) ^ 2 := by
      rw [normSqR3_eq_norm_sq]
      exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg x) hx.le 2⟩
    have hq_le : (normSqR3 x - r_0 ^ 2) ^ 2 / r_0 ^ 4 ≤ 16 := by
      rw [div_le_iff₀ (pow_pos hr0 4)]
      nlinarith [hnsq.1, hnsq.2, sq_nonneg r_0]
    calc (1 - χ) + χ * ((normSqR3 x - r_0 ^ 2) ^ 2 / r_0 ^ 4)
        ≤ (1 - χ) * 16 + χ * 16 :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_left hq_le hχ0)
      _ = 16 := by ring

theorem degenerateRadialWeight3D_pos_of_norm_ne {L : ℝ} (hL : 0 < L) {x : R3}
    (hne : ‖x‖ ≠ L / 4) :
    0 < degenerateRadialWeight3D L x := by
  dsimp only [degenerateRadialWeight3D]
  set r_0 := L / 4
  have hr0 : 0 < r_0 := by positivity
  set χ := radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x
  have hχ0 : 0 ≤ χ := radialSmoothCutoff3D_nonneg _ _ x
  have hχ1 : χ ≤ 1 := radialSmoothCutoff3D_le_one _ _ x
  have hsq_ne : normSqR3 x - r_0 ^ 2 ≠ 0 := by
    rw [normSqR3_eq_norm_sq]
    intro h0
    have heq : ‖x‖ = r_0 := by nlinarith [norm_nonneg x, hr0]
    exact hne heq
  have hq_pos : 0 < (normSqR3 x - r_0 ^ 2) ^ 2 / r_0 ^ 4 :=
    div_pos (sq_pos_of_ne_zero hsq_ne) (pow_pos hr0 4)
  by_cases hlt1 : χ < 1
  · have h1 : 0 < 1 - χ := sub_pos.mpr hlt1
    exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hχ0 hq_pos.le)
  · have hχ_eq1 : χ = 1 := le_antisymm hχ1 (not_lt.mp hlt1)
    rw [hχ_eq1]; linarith

theorem degenerateRadialWeight3D_eq_one_of_norm_ge {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : 3 * L / 8 ≤ ‖x‖) :
    degenerateRadialWeight3D L x = 1 := by
  dsimp only [degenerateRadialWeight3D]
  have hge : 3 * (L / 4) / 2 ≤ ‖x‖ := by linarith
  have h0 : radialSmoothCutoff3D (5 * (L / 4) / 4) (3 * (L / 4) / 2) x = 0 :=
    radialSmoothCutoff3D_eq_zero_of_ge (by positivity) (by linarith) hge
  rw [h0]; ring

theorem degenerateCloakPerturb3D_eq_zero_of_norm_ge {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : L / 8 ≤ ‖x‖) :
    degenerateCloakPerturb3D L x = 0 :=
  radialSmoothCutoff3D_eq_zero_of_ge (by positivity) (by linarith) hx

/-- Smooth `C^∞(ℝ³)` outer radial step `η_ε(x) := 1 - radialSmoothCutoff3D (r_0 + ε) (r_0 + 2 ε) x`:
vanishes on `‖x‖ ≤ r_0 + ε` (shielding the entire interior `B(0, r_0)` where `ψ` lives!) and equals
`1` on `‖x‖ ≥ r_0 + 2 ε` (preserving the boundary trace on `∂Q_L` whenever `r_0 + 2 ε < L / 2`). -/
noncomputable def outerShellStep3D (r_0 ε : ℝ) (x : R3) : ℝ :=
  1 - radialSmoothCutoff3D (r_0 + ε) (r_0 + 2 * ε) x

private lemma contDiff_outerShellStep3D {n : ℕ∞} (r_0 ε : ℝ) :
    ContDiff ℝ n (outerShellStep3D r_0 ε) :=
  contDiff_const.sub (contDiff_radialSmoothCutoff3D _ _)

private lemma outerShellStep3D_bounds (r_0 ε : ℝ) (x : R3) :
    0 ≤ outerShellStep3D r_0 ε x ∧ outerShellStep3D r_0 ε x ≤ 1 := by
  unfold outerShellStep3D
  have h0 := radialSmoothCutoff3D_nonneg (r_0 + ε) (r_0 + 2 * ε) x
  have h1 := radialSmoothCutoff3D_le_one (r_0 + ε) (r_0 + 2 * ε) x
  exact ⟨by linarith, by linarith⟩

private lemma gradVec_outerShellStep3D_eq_zero_of_lt {r_0 ε : ℝ} (hr0 : 0 < r_0) (hε : 0 < ε)
    {x : R3} (hx : ‖x‖ < r_0 + ε) (j : Fin 3) :
    gradVec (outerShellStep3D r_0 ε) x j = 0 := by
  have hev : outerShellStep3D r_0 ε =ᶠ[𝓝 x] fun _ : R3 => (0 : ℝ) := by
    have hopen : IsOpen {z : R3 | ‖z‖ < r_0 + ε} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hx] with z hz
    unfold outerShellStep3D
    rw [radialSmoothCutoff3D_eq_one_of_le (by positivity) (by linarith) (le_of_lt hz), sub_self]
  have hfd : HasFDerivAt (outerShellStep3D r_0 ε) (0 : R3 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  unfold gradVec; rw [hfd.fderiv]; simp

private lemma gradVec_outerShellStep3D_eq_zero_of_gt {r_0 ε : ℝ} (hr0 : 0 < r_0) (hε : 0 < ε)
    {x : R3} (hx : r_0 + 2 * ε < ‖x‖) (j : Fin 3) :
    gradVec (outerShellStep3D r_0 ε) x j = 0 := by
  have hev : outerShellStep3D r_0 ε =ᶠ[𝓝 x] fun _ : R3 => (1 : ℝ) := by
    have hopen : IsOpen {z : R3 | r_0 + 2 * ε < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx] with z hz
    unfold outerShellStep3D
    rw [radialSmoothCutoff3D_eq_zero_of_ge (by positivity) (by linarith) (le_of_lt hz), sub_zero]
  have hfd : HasFDerivAt (outerShellStep3D r_0 ε) (0 : R3 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hev
  unfold gradVec; rw [hfd.fderiv]; simp

private lemma gradVec_outerShellStep3D_formula (r_0 ε : ℝ) (x : R3) (j : Fin 3) :
    let den := (r_0 + 2 * ε) ^ 2 - (r_0 + ε) ^ 2
    let arg := ((r_0 + 2 * ε) ^ 2 - normSqR3 x) / den
    gradVec (outerShellStep3D r_0 ε) x j =
      deriv Real.smoothTransition arg * (2 * x j / den) := by
  intro den arg
  have hnsq_fd : HasFDerivAt normSqR3 (fderiv ℝ normSqR3 x) x :=
    ((contDiff_normSqR3 (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  have hsub := (hasFDerivAt_const ((r_0 + 2 * ε) ^ 2) x).fun_sub hnsq_fd
  have harg_fd : HasFDerivAt (fun z : R3 => ((r_0 + 2 * ε) ^ 2 - normSqR3 z) / den)
      (den⁻¹ • (0 - fderiv ℝ normSqR3 x)) x :=
    (hsub.const_mul den⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun _ => by ring)
  have hst_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition arg) arg :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero arg).hasDerivAt
  have hcut_fd := HasDerivAt.comp_hasFDerivAt x hst_d harg_fd
  have hout_fd := (hasFDerivAt_const (1 : ℝ) x).fun_sub hcut_fd
  unfold gradVec outerShellStep3D radialSmoothCutoff3D
  change fderiv ℝ (fun z => 1 - (Real.smoothTransition ∘
      fun w => ((r_0 + 2 * ε) ^ 2 - normSqR3 w) / den) z) x
    (EuclideanSpace.single j 1) = _
  rw [hout_fd.fderiv]
  change 0 - deriv Real.smoothTransition arg * (den⁻¹ * (0 - gradVec normSqR3 x j)) = _
  rw [gradVec_normSqR3 x j]
  ring

/-- **Crucial Uniform Weighted Shell Cancellation (`w(x) |∇η_ε(x)|² ≤ C / L²`):**
For `0 < ε ≤ (L / 4) / 8`, `w(x) = O(ε²)` on the transition shell
`S_ε = {r_0 + ε ≤ ‖x‖ ≤ r_0 + 2 ε}` cancels `|∇η_ε(x)|² = O(ε⁻²)` identically, yielding a uniform
pointwise bound independent of `ε` across all of `ℝ³` (and vanishing outside `S_ε`)! -/
private lemma degenerateWeight_mul_grad_outerShell_le {L ε : ℝ} (hL : 0 < L)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (L / 4) / 8) (x : R3) :
    degenerateRadialWeight3D L x *
      (∑ j : Fin 3, (gradVec (outerShellStep3D (L / 4) ε) x j) ^ 2) ≤
      57600 * Real.exp 8 / L ^ 2 := by
  set r_0 := L / 4
  have hr0 : 0 < r_0 := by positivity
  have hbound_nn : 0 ≤ 57600 * Real.exp 8 / L ^ 2 := by positivity
  by_cases hlt : ‖x‖ < r_0 + ε
  · have h0 : (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 ε) x j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [gradVec_outerShellStep3D_eq_zero_of_lt hr0 hε_pos hlt j, sq, mul_zero]
    rw [h0, mul_zero]; exact hbound_nn
  · by_cases hgt : r_0 + 2 * ε < ‖x‖
    · have h0 : (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 ε) x j) ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [gradVec_outerShellStep3D_eq_zero_of_gt hr0 hε_pos hgt j, sq, mul_zero]
      rw [h0, mul_zero]; exact hbound_nn
    · have hlo : r_0 + ε ≤ ‖x‖ := not_lt.mp hlt
      have hhi : ‖x‖ ≤ r_0 + 2 * ε := not_lt.mp hgt
      have h54 : ‖x‖ ≤ 5 * r_0 / 4 := by linarith
      have hw_eq : degenerateRadialWeight3D L x =
          (normSqR3 x - r_0 ^ 2) ^ 2 / r_0 ^ 4 := by
        unfold degenerateRadialWeight3D
        have h1 : radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x = 1 :=
          radialSmoothCutoff3D_eq_one_of_le (by positivity) (by linarith) h54
        change (1 - radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x) +
          radialSmoothCutoff3D (5 * r_0 / 4) (3 * r_0 / 2) x * _ = _
        rw [h1]; ring
      have hw_le : degenerateRadialWeight3D L x ≤ 25 * ε ^ 2 / r_0 ^ 2 := by
        rw [hw_eq, normSqR3_eq_norm_sq]
        have hsq_lo : r_0 ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ hr0.le (by linarith) 2
        have hsq_hi : ‖x‖ ^ 2 ≤ (r_0 + 2 * ε) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg x) hhi 2
        have hdiff_le : ‖x‖ ^ 2 - r_0 ^ 2 ≤ 5 * r_0 * ε := by nlinarith
        have hdiff_nn : 0 ≤ ‖x‖ ^ 2 - r_0 ^ 2 := by linarith
        have hnum : (‖x‖ ^ 2 - r_0 ^ 2) ^ 2 ≤ (5 * r_0 * ε) ^ 2 :=
          pow_le_pow_left₀ hdiff_nn hdiff_le 2
        calc (‖x‖ ^ 2 - r_0 ^ 2) ^ 2 / r_0 ^ 4
            ≤ (5 * r_0 * ε) ^ 2 / r_0 ^ 4 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 25 * ε ^ 2 / r_0 ^ 2 := by field_simp [hr0.ne']; ring
      set den := (r_0 + 2 * ε) ^ 2 - (r_0 + ε) ^ 2
      have hden_ge : 2 * r_0 * ε ≤ den := by dsimp only [den]; nlinarith
      have hgrad_le : (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 ε) x j) ^ 2) ≤
          144 * Real.exp 8 / ε ^ 2 := by
        have hsum_eq : (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 ε) x j) ^ 2) =
            (deriv Real.smoothTransition (((r_0 + 2 * ε) ^ 2 - normSqR3 x) / den)) ^ 2 *
              (4 * ‖x‖ ^ 2 / den ^ 2) := by
          trans ∑ j : Fin 3,
            (deriv Real.smoothTransition (((r_0 + 2 * ε) ^ 2 - normSqR3 x) / den)) ^ 2 *
              ((2 * x j / den) ^ 2)
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [gradVec_outerShellStep3D_formula r_0 ε x j]; ring
          · rw [← Finset.mul_sum]
            congr 1
            have hnsq := (normSqR3_eq_norm_sq x).symm
            rw [hnsq]; unfold normSqR3
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_eq]
        have hst_sq : (deriv Real.smoothTransition
            (((r_0 + 2 * ε) ^ 2 - normSqR3 x) / den)) ^ 2 ≤ 64 * Real.exp 8 := by
          have habs := abs_deriv_smoothTransition_le (((r_0 + 2 * ε) ^ 2 - normSqR3 x) / den)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at hsq
          refine hsq.trans_eq ?_
          have hexp : (Real.exp 4) ^ 2 = Real.exp 8 := by rw [sq, ← Real.exp_add]; norm_num
          calc (8 * Real.exp 4) ^ 2 = 64 * (Real.exp 4) ^ 2 := by ring
            _ = 64 * Real.exp 8 := by rw [hexp]
        have hrat_le : 4 * ‖x‖ ^ 2 / den ^ 2 ≤ (9 / 4 : ℝ) / ε ^ 2 := by
          have hx_sq : 4 * ‖x‖ ^ 2 ≤ 9 * r_0 ^ 2 := by
            have h32 : ‖x‖ ≤ 3 * r_0 / 2 := by linarith
            have hp := pow_le_pow_left₀ (norm_nonneg x) h32 2
            linarith
          have hden_sq : 4 * r_0 ^ 2 * ε ^ 2 ≤ den ^ 2 := by
            have hp := pow_le_pow_left₀ (by positivity) hden_ge 2
            linarith
          calc 4 * ‖x‖ ^ 2 / den ^ 2
              ≤ (9 * r_0 ^ 2) / (4 * r_0 ^ 2 * ε ^ 2) :=
                div_le_div₀ (by positivity) hx_sq (by positivity) hden_sq
            _ = (9 / 4 : ℝ) / ε ^ 2 := by field_simp [hr0.ne', hε_pos.ne']
        calc (deriv Real.smoothTransition (((r_0 + 2 * ε) ^ 2 - normSqR3 x) / den)) ^ 2 *
              (4 * ‖x‖ ^ 2 / den ^ 2)
            ≤ (64 * Real.exp 8) * ((9 / 4 : ℝ) / ε ^ 2) :=
              mul_le_mul hst_sq hrat_le (by positivity) (by positivity)
          _ = 144 * Real.exp 8 / ε ^ 2 := by ring
      calc degenerateRadialWeight3D L x *
            (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 ε) x j) ^ 2)
          ≤ (25 * ε ^ 2 / r_0 ^ 2) * (144 * Real.exp 8 / ε ^ 2) :=
            mul_le_mul hw_le hgrad_le
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 57600 * Real.exp 8 / L ^ 2 := by
            dsimp only [r_0]; field_simp [hL.ne', hε_pos.ne']; ring

private lemma young_sq_add_le {a b δ : ℝ} (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 := by
  have hsq : 0 ≤ (δ * a - b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg hsq hδ.le
  have hexp : ((1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2) - (a + b) ^ 2 =
      (δ * a - b) ^ 2 / δ := by field_simp [hδ.ne']; ring
  linarith

private lemma integrable_val_sq (L : ℝ) (v : H1Box3 L) :
    Integrable (fun x => ((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2) (μBox3 L) := by
  have h1 := L2.integrable_inner (𝕜 := ℝ) (h1ValLp L v) (h1ValLp L v)
  refine h1.congr ?_
  filter_upwards [valProjCLM.coeFn_compLp v.1] with x hx
  change inner ℝ ((valProjCLM.compLp v.1) x) ((valProjCLM.compLp v.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq]
  simp [valProjCLM, Real.norm_eq_abs, sq_abs]

private lemma mulSmoothH1_outerShell_sub_mem_H10 {L ε : ℝ} (hL : 0 < L)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (L / 4) / 8)
    {E : R3 → ℝ} (hE : ContDiff ℝ 2 E) {g v : H1Box3 L}
    (hg_tr : g - embH1 L hL E (hE.of_le (by norm_num)) ∈ H10Box3 L hL)
    (hv_tr : v - g ∈ H10Box3 L hL) :
    mulSmoothH1 L hL (outerShellStep3D (L / 4) ε) (contDiff_outerShellStep3D (L / 4) ε) v - g ∈
      H10Box3 L hL := by
  set r_0 := L / 4
  set η := outerShellStep3D r_0 ε
  set χ := radialSmoothCutoff3D (r_0 + ε) (r_0 + 2 * ε)
  have hη : ContDiff ℝ 2 η := contDiff_outerShellStep3D r_0 ε
  have hχ : ContDiff ℝ 2 χ := contDiff_radialSmoothCutoff3D _ _
  set gE := embH1 L hL E (hE.of_le (by norm_num))
  have hvE : v - gE ∈ H10Box3 L hL := by
    have : v - gE = (v - g) + (g - gE) := by abel
    rw [this]; exact (H10Box3 L hL).add_mem hv_tr hg_tr
  have hmul_sum : mulSmoothH1 L hL η hη v + mulSmoothH1 L hL χ hχ v = v := by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [Lp.coeFn_add (mulSmoothH1 L hL η hη v).1 (mulSmoothH1 L hL χ hχ v).1,
      mulSmoothH1_coeFn L hL η hη v, mulSmoothH1_coeFn L hL χ hχ v] with x hadd h1 h2
    change ((mulSmoothH1 L hL η hη v).1 + (mulSmoothH1 L hL χ hχ v).1) x = v.1 x
    rw [hadd, Pi.add_apply, h1, h2]
    ext k
    change (mulSmoothJet4 η x (v.1 x)) k + (mulSmoothJet4 χ x (v.1 x)) k = (v.1 x) k
    refine Fin.cases ?_ (fun j => ?_) k
    · dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_zero, η, outerShellStep3D, χ]
      ring
    · dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ]
      have hsum1 : η x + χ x = 1 := by dsimp only [η, outerShellStep3D, χ]; ring
      have hg_sum : gradVec η x j + gradVec χ x j = 0 := by
        unfold gradVec
        have hd1 := (hη.differentiable (by norm_num) x).hasFDerivAt
        have hd2 := (hχ.differentiable (by norm_num) x).hasFDerivAt
        have hconst : fderiv ℝ (fun z : R3 => η z + χ z) x = 0 := by
          have heq : (fun z : R3 => η z + χ z) = fun _ => (1 : ℝ) :=
            funext fun z => by dsimp only [η, outerShellStep3D, χ]; ring
          rw [heq]; exact (hasFDerivAt_const (1 : ℝ) x).fderiv
        have hadd_fd := (hd1.fun_add hd2).fderiv
        change (fderiv ℝ η x) _ + (fderiv ℝ χ x) _ = 0
        rw [← add_apply, ← hadd_fd, hconst]; simp
      calc η x * (v.1 x j.succ) + (v.1 x 0) * gradVec η x j +
            (χ x * (v.1 x j.succ) + (v.1 x 0) * gradVec χ x j)
          = (η x + χ x) * (v.1 x j.succ) + (v.1 x 0) * (gradVec η x j + gradVec χ x j) := by ring
        _ = (v.1 x j.succ) := by rw [hsum1, hg_sum]; ring
  have hχv_mem : mulSmoothH1 L hL χ hχ v ∈ H10Box3 L hL := by
    have hv_split : v = (v - gE) + gE := by abel
    rw [hv_split, map_add]
    refine (H10Box3 L hL).add_mem (mulSmoothH1_mem_H10Box3 hL hχ hvE) ?_
    have hmul_emb : mulSmoothH1 L hL χ hχ gE =
        embH1 L hL (fun x => χ x * E x) ((hχ.mul hE).of_le (by norm_num)) := by
      apply Subtype.ext; apply Lp.ext
      filter_upwards [mulSmoothH1_coeFn L hL χ hχ gE,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 (hE.of_le (by norm_num)))).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hχ.mul hE).of_le (by norm_num)))).coeFn_toLp]
        with x hm he hme
      rw [hm]
      dsimp only [gE, embH1] at he ⊢
      rw [he, hme]
      ext k
      refine Fin.cases (by simp [mulSmoothJet4, jet4]) (fun j => ?_) k
      dsimp only [mulSmoothJet4, jet4, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero]
      unfold gradVec
      have hd1 := (hχ.differentiable (by norm_num) x).hasFDerivAt
      have hd2 := (hE.differentiable (by norm_num) x).hasFDerivAt
      rw [(hd1.fun_mul hd2).fderiv]
      simp [smul_eq_mul]
    rw [hmul_emb]
    refine embH1_mem_H10Box3 hL (hχ.mul hE) fun j y _ => ?_
    have hzero : ∀ t : ℝ, |t| = L / 2 → χ (boxPoint b3 j t y) * E (boxPoint b3 j t y) = 0 := by
      intro t ht
      have hge : r_0 + 2 * ε ≤ ‖boxPoint b3 j t y‖ := by
        have h1 : L / 2 ≤ ‖boxPoint b3 j t y‖ := ht.symm.le.trans (norm_boxPoint_ge_abs j t y)
        dsimp only [r_0] at hε_le ⊢; linarith
      have hr0_nn : 0 ≤ r_0 + ε := add_nonneg (div_nonneg hL.le (by norm_num)) hε_pos.le
      have hχ0 : χ (boxPoint b3 j t y) = 0 :=
        radialSmoothCutoff3D_eq_zero_of_ge hr0_nn (by linarith only [hε_pos]) hge
      rw [hχ0, zero_mul]
    exact ⟨hzero (L / 2) (abs_of_pos (half_pos hL)),
      hzero (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)])⟩
  have hrew : mulSmoothH1 L hL η hη v - g = (v - g) - mulSmoothH1 L hL χ hχ v := by
    have hv_eq : mulSmoothH1 L hL η hη v = v - mulSmoothH1 L hL χ hχ v :=
      eq_sub_of_add_eq hmul_sum
    rw [hv_eq]; abel
  rw [hrew]
  exact (H10Box3 L hL).sub_mem hv_tr hχv_mem

/-- **Unconditional Zero-Hypothesis `C^∞` Degenerate Smooth Cloaking (`Theorem 1.1(ii)` & `§5.4`):**
For every box side length `L > 0` (**zero other hypotheses!**), the explicit `C^∞(ℝ³)` weights
`γ₁ := degenerateRadialWeight3D L` and `γ₂ := γ₁ + degenerateCloakPerturb3D L` satisfy:
1. `ContDiff ℝ (⊤ : ℕ∞) γ₁` and `ContDiff ℝ (⊤ : ℕ∞) γ₂`;
2. `γ₁ = γ₂ = 1` outside `B(0, 3 L / 8) ⊂ Q_L`, so `γ₁ - 1` and `γ₂ - 1` vanish on `∂Q_L`;
3. `0 ≤ γ₁ ≤ 16`, `0 ≤ γ₂ ≤ 17`, and `0 < γ₁ x ∧ 0 < γ₂ x` at every point off `{‖x‖ = L / 4}`;
4. `0 < volume {x ∈ Q_L | γ₁ x ≠ γ₂ x}` (`γ₂ - γ₁ = 1` on `B(0, L / 16) ⊂ Q_L`);
5. For **EVERY** `C²` boundary voltage `E : R3 → ℝ` and every `g ∈ H1Box3 L` sharing its trace
   (`g - embH1 E ∈ H10Box3 L hL`),
   `variationalBdryEnergy3D hL γ₁ g = variationalBdryEnergy3D hL γ₂ g` AND both energies are `< ⊤`!
-/
theorem theorem1_1_ii_degenerate_smooth_cloaking_3D {L : ℝ} (hL : 0 < L) :
    let γ₁ : R3 → ℝ := degenerateRadialWeight3D L
    let γ₂ : R3 → ℝ := fun x => degenerateRadialWeight3D L x + degenerateCloakPerturb3D L x
    ContDiff ℝ (⊤ : ℕ∞) γ₁ ∧
    ContDiff ℝ (⊤ : ℕ∞) γ₂ ∧
    (∀ x : R3, 3 * L / 8 ≤ ‖x‖ → γ₁ x = 1 ∧ γ₂ x = 1) ∧
    VanishesBoxBdryR L (fun x => γ₁ x - 1) ∧
    VanishesBoxBdryR L (fun x => γ₂ x - 1) ∧
    (∀ x : R3, 0 ≤ γ₁ x ∧ 0 ≤ γ₂ x) ∧
    (∀ x : R3, ‖x‖ ≠ L / 4 → 0 < γ₁ x ∧ 0 < γ₂ x) ∧
    0 < volume {x ∈ boxSetND b3 L | γ₁ x ≠ γ₂ x} ∧
    ∀ (E : R3 → ℝ) (hE : ContDiff ℝ 2 E) (g : H1Box3 L),
      g - embH1 L hL E (hE.of_le (by norm_num)) ∈ H10Box3 L hL →
      variationalBdryEnergy3D hL γ₁ g = variationalBdryEnergy3D hL γ₂ g ∧
        variationalBdryEnergy3D hL γ₁ g < ⊤ := by
  intro γ₁ γ₂
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) γ₁ := contDiff_degenerateRadialWeight3D L
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
    (contDiff_degenerateRadialWeight3D L).add (contDiff_degenerateCloakPerturb3D L)
  have hcol : ∀ x : R3, 3 * L / 8 ≤ ‖x‖ → γ₁ x = 1 ∧ γ₂ x = 1 := fun x hx => by
    have hw1 := degenerateRadialWeight3D_eq_one_of_norm_ge hL hx
    have hψ0 := degenerateCloakPerturb3D_eq_zero_of_norm_ge (x := x) hL (by linarith [hL, hx])
    exact ⟨hw1, by dsimp only [γ₂]; rw [hw1, hψ0, add_zero]⟩
  have hbdry1 : VanishesBoxBdryR L (fun x => γ₁ x - 1) := fun j y _ => by
    have hz : ∀ t : ℝ, |t| = L / 2 → γ₁ (boxPoint b3 j t y) - 1 = 0 := fun t ht => by
      have hge : 3 * L / 8 ≤ ‖boxPoint b3 j t y‖ := by
        have h1 : L / 2 ≤ ‖boxPoint b3 j t y‖ := ht.symm.le.trans (norm_boxPoint_ge_abs j t y)
        linarith
      rw [(hcol _ hge).1, sub_self]
    exact ⟨hz (L / 2) (abs_of_pos (half_pos hL)),
      hz (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)])⟩
  have hbdry2 : VanishesBoxBdryR L (fun x => γ₂ x - 1) := fun j y _ => by
    have hz : ∀ t : ℝ, |t| = L / 2 → γ₂ (boxPoint b3 j t y) - 1 = 0 := fun t ht => by
      have hge : 3 * L / 8 ≤ ‖boxPoint b3 j t y‖ := by
        have h1 : L / 2 ≤ ‖boxPoint b3 j t y‖ := ht.symm.le.trans (norm_boxPoint_ge_abs j t y)
        linarith
      rw [(hcol _ hge).2, sub_self]
    exact ⟨hz (L / 2) (abs_of_pos (half_pos hL)),
      hz (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)])⟩
  have hnn : ∀ x : R3, 0 ≤ γ₁ x ∧ 0 ≤ γ₂ x := fun x => by
    have h1 := degenerateRadialWeight3D_nonneg L x
    have h2 : 0 ≤ degenerateCloakPerturb3D L x := radialSmoothCutoff3D_nonneg _ _ x
    exact ⟨h1, add_nonneg h1 h2⟩
  have hpos_off : ∀ x : R3, ‖x‖ ≠ L / 4 → 0 < γ₁ x ∧ 0 < γ₂ x := fun x hne => by
    have h1 := degenerateRadialWeight3D_pos_of_norm_ne hL hne
    have h2 : 0 ≤ degenerateCloakPerturb3D L x := radialSmoothCutoff3D_nonneg _ _ x
    exact ⟨h1, add_pos_of_pos_of_nonneg h1 h2⟩
  have hvol : 0 < volume {x ∈ boxSetND b3 L | γ₁ x ≠ γ₂ x} := by
    have hr16 : 0 < L / 16 := by positivity
    have hsub : Metric.ball (0 : R3) (L / 16) ⊆ {x ∈ boxSetND b3 L | γ₁ x ≠ γ₂ x} := by
      intro x hx
      have hnorm : ‖x‖ < L / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      refine ⟨fun j => ?_, ?_⟩
      · have hij : |inner ℝ (b3 j) x| ≤ ‖x‖ := by
          have h1 := abs_real_inner_le_norm (b3 j) x
          rwa [b3.norm_eq_one j, one_mul] at h1
        rw [abs_le] at hij
        exact ⟨by linarith, by linarith⟩
      · dsimp only [γ₁, γ₂]
        have hψ1 : degenerateCloakPerturb3D L x = 1 :=
          radialSmoothCutoff3D_eq_one_of_le (by positivity) (by linarith) hnorm.le
        rw [hψ1]; linarith
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R3) hr16) (measure_mono hsub)
  refine ⟨hcd1, hcd2, hcol, hbdry1, hbdry2, hnn, hpos_off, hvol, fun E hE g hg_tr => ?_⟩
  have hγ₁_meas : AEStronglyMeasurable γ₁ (μBox3 L) := hcd1.continuous.aestronglyMeasurable
  have hγ₂_meas : AEStronglyMeasurable γ₂ (μBox3 L) := hcd2.continuous.aestronglyMeasurable
  have hγ₁_ub : ∀ x ∈ boxSetND b3 L, γ₁ x ≤ 16 :=
    fun x _ => degenerateRadialWeight3D_le_sixteen hL x
  have hγ₂_ub : ∀ x ∈ boxSetND b3 L, γ₂ x ≤ 17 := fun x _ => by
    have h1 := degenerateRadialWeight3D_le_sixteen hL x
    have h2 : degenerateCloakPerturb3D L x ≤ 1 := radialSmoothCutoff3D_le_one _ _ x
    dsimp only [γ₂]; linarith
  have hfin : variationalBdryEnergy3D hL γ₁ g < ⊤ :=
    variationalBdryEnergy3D_lt_top_of_bounded hL hγ₁_meas (fun x _ => (hnn x).1) hγ₁_ub g
  refine ⟨le_antisymm ?_ ?_, hfin⟩
  · exact variationalBdryEnergy3D_mono hL
      (fun x _ => le_add_of_nonneg_right (radialSmoothCutoff3D_nonneg _ _ x)) g
  · refine le_iInf₂ fun v hv_tr => ?_
    rw [variationalDirichletIntegrand_eq_ofReal_h1ScalarBilin hγ₁_meas
      (fun x _ => (hnn x).1) hγ₁_ub v]
    set r_0 := L / 4
    have hr0 : 0 < r_0 := by positivity
    let ε_seq : ℕ → ℝ := fun k => r_0 / (8 * ((k : ℝ) + 1))
    have hε_pos : ∀ k : ℕ, 0 < ε_seq k := fun k => by dsimp only [ε_seq]; positivity
    have hε_le : ∀ k : ℕ, ε_seq k ≤ r_0 / 8 := fun k => by
      dsimp only [ε_seq]
      refine div_le_div_of_nonneg_left hr0.le (by positivity) ?_
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    let f_seq : ℕ → R3 → ℝ := fun k x =>
      γ₁ x * ((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 *
        (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 (ε_seq k)) x j) ^ 2)
    have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f_seq k) (μBox3 L) := fun k => by
      refine (hγ₁_meas.mul (integrable_val_sq L v).aestronglyMeasurable).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
        ((continuous_gradVec_coord_h1
          (contDiff_outerShellStep3D (n := 1) r_0 (ε_seq k)) j).pow 2).aestronglyMeasurable
    have hf_bound : ∀ k : ℕ, ∀ᵐ x ∂(μBox3 L),
        ‖f_seq k x‖ ≤ (57600 * Real.exp 8 / L ^ 2) *
          ((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 := fun k => by
      refine Eventually.of_forall fun x => ?_
      have hfn_nn : 0 ≤ f_seq k x :=
        mul_nonneg (mul_nonneg (hnn x).1 (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hfn_nn]
      have hshell := degenerateWeight_mul_grad_outerShell_le hL (hε_pos k) (hε_le k) x
      calc γ₁ x * ((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 *
            (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 (ε_seq k)) x j) ^ 2)
          = (γ₁ x * ∑ j : Fin 3, (gradVec (outerShellStep3D r_0 (ε_seq k)) x j) ^ 2) *
              ((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 := by ring
        _ ≤ (57600 * Real.exp 8 / L ^ 2) * ((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 :=
            mul_le_mul_of_nonneg_right hshell (sq_nonneg _)
    have hf_pt_zero : ∀ x : R3, Tendsto (fun k => f_seq k x) atTop (𝓝 0) := fun x => by
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, eventually_atTop]
      by_cases hx_le : ‖x‖ ≤ r_0
      · refine ⟨0, fun k _ => ?_⟩
        have hlt : ‖x‖ < r_0 + ε_seq k := by linarith [hε_pos k]
        dsimp only [f_seq]
        have hs0 : (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 (ε_seq k)) x j) ^ 2) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [gradVec_outerShellStep3D_eq_zero_of_lt hr0 (hε_pos k) hlt j, sq, mul_zero]
        rw [hs0, mul_zero]
      · replace hx_le := not_le.mp hx_le
        obtain ⟨N, hN⟩ := exists_nat_gt (r_0 / (4 * (‖x‖ - r_0)))
        refine ⟨N, fun k hk => ?_⟩
        have hk_gt : r_0 / (4 * (‖x‖ - r_0)) < (k : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
        have hdiff_pos : 0 < ‖x‖ - r_0 := sub_pos.mpr hx_le
        have h2eps : 2 * ε_seq k < ‖x‖ - r_0 := by
          dsimp only [ε_seq]
          rw [div_lt_iff₀ (mul_pos (by norm_num) hdiff_pos)] at hk_gt
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith
        have hgt : r_0 + 2 * ε_seq k < ‖x‖ := by linarith
        dsimp only [f_seq]
        have hs0 : (∑ j : Fin 3, (gradVec (outerShellStep3D r_0 (ε_seq k)) x j) ^ 2) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [gradVec_outerShellStep3D_eq_zero_of_gt hr0 (hε_pos k) hgt j, sq, mul_zero]
        rw [hs0, mul_zero]
    have hf_int_tendsto : Tendsto (fun k => ∫ x, f_seq k x ∂(μBox3 L)) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence
        (fun x => (57600 * Real.exp 8 / L ^ 2) * ((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2)
        hf_meas ((integrable_val_sq L v).const_mul _) hf_bound
        (Eventually.of_forall hf_pt_zero)
    have hfor_delta : ∀ δ_Y : ℝ, 0 < δ_Y →
        variationalBdryEnergy3D hL γ₂ g ≤
          ENNReal.ofReal ((1 + δ_Y) * h1ScalarBilin L γ₁ v v) := by
      intro δ_Y hδ_Y
      have hfor_k : ∀ k : ℕ,
          variationalBdryEnergy3D hL γ₂ g ≤
            ENNReal.ofReal ((1 + δ_Y) * h1ScalarBilin L γ₁ v v +
              (1 + 1 / δ_Y) * ∫ x, f_seq k x ∂(μBox3 L)) := fun k => by
        set ηk := outerShellStep3D r_0 (ε_seq k)
        have hηk : ContDiff ℝ 2 ηk := contDiff_outerShellStep3D r_0 (ε_seq k)
        set vk := mulSmoothH1 L hL ηk hηk v
        have hvk_tr : vk - g ∈ H10Box3 L hL :=
          mulSmoothH1_outerShell_sub_mem_H10 hL (hε_pos k) (hε_le k) hE hg_tr hv_tr
        have hle_vk : variationalBdryEnergy3D hL γ₂ g ≤ variationalDirichletIntegrand L γ₂ vk :=
          iInf₂_le vk hvk_tr
        rw [variationalDirichletIntegrand_eq_ofReal_h1ScalarBilin hγ₂_meas
          (fun x _ => (hnn x).2) hγ₂_ub vk] at hle_vk
        refine hle_vk.trans (ENNReal.ofReal_le_ofReal ?_)
        have hγ₂_eq_γ₁_on_vk : h1ScalarBilin L γ₂ vk vk = h1ScalarBilin L γ₁ vk vk := by
          unfold h1ScalarBilin
          refine integral_congr_ae ?_
          filter_upwards [mulSmoothH1_coeFn L hL ηk hηk v] with x hcoe
          by_cases hx_in : ‖x‖ < r_0 + ε_seq k
          · have hη0 : ηk x = 0 := by
              dsimp only [ηk, outerShellStep3D]
              rw [radialSmoothCutoff3D_eq_one_of_le (by positivity)
                (by linarith [hε_pos k]) hx_in.le, sub_self]
            have hsum0 : (∑ i : Fin 3, ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
                ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [hcoe]
              dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ]
              rw [hη0, gradVec_outerShellStep3D_eq_zero_of_lt hr0 (hε_pos k) hx_in i]
              ring
            rw [hsum0, mul_zero, mul_zero]
          · replace hx_in := not_lt.mp hx_in
            have hψ0 : degenerateCloakPerturb3D L x = 0 :=
              degenerateCloakPerturb3D_eq_zero_of_norm_ge (x := x) hL
                (by dsimp only [r_0] at hx_in; linarith [hL, hε_pos k, hx_in])
            dsimp only [γ₂]; rw [hψ0, add_zero]
        rw [hγ₂_eq_γ₁_on_vk]
        have hint_v : Integrable
            (fun x => γ₁ x * ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2)
            (μBox3 L) := by
          refine ((integrable_grad_sq_sum L v).const_mul 16).mono'
            (hγ₁_meas.mul (integrable_grad_sq_sum L v).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
          have hs_nn : 0 ≤ ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn x).1 hs_nn)]
          exact mul_le_mul_of_nonneg_right (hγ₁_ub x hx) hs_nn
        have hint_fk : Integrable (f_seq k) (μBox3 L) :=
          ((integrable_val_sq L v).const_mul (57600 * Real.exp 8 / L ^ 2)).mono'
            (hf_meas k) (hf_bound k)
        have hint_vk : Integrable
            (fun x => γ₁ x * ∑ i : Fin 3,
              ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
                ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ))
            (μBox3 L) := by
          have hsq_fun : (fun x => γ₁ x * ∑ i : Fin 3,
              ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
                ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) =
              fun x => γ₁ x * ∑ i : Fin 3, ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 := by
            funext x; congr 1; exact Finset.sum_congr rfl fun i _ => (sq _).symm
          rw [hsq_fun]
          refine ((integrable_grad_sq_sum L vk).const_mul 16).mono'
            (hγ₁_meas.mul (integrable_grad_sq_sum L vk).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
          have hs_nn : 0 ≤ ∑ i : Fin 3, ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn x).1 hs_nn)]
          exact mul_le_mul_of_nonneg_right (hγ₁_ub x hx) hs_nn
        have hvv_eq : h1ScalarBilin L γ₁ v v =
            ∫ x, γ₁ x * ∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2
              ∂(μBox3 L) := by
          unfold h1ScalarBilin
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only; congr 1; exact Finset.sum_congr rfl fun i _ => (sq _).symm
        rw [hvv_eq, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hint_v.const_mul _) (hint_fk.const_mul _)]
        unfold h1ScalarBilin
        refine integral_mono_ae hint_vk ((hint_v.const_mul _).add (hint_fk.const_mul _)) ?_
        filter_upwards [mulSmoothH1_coeFn L hL ηk hηk v] with x hcoe
        have hη_b := outerShellStep3D_bounds r_0 (ε_seq k) x
        have hη_sq_le : (ηk x) ^ 2 ≤ 1 := by nlinarith [hη_b.1, hη_b.2]
        have hsum_le : (∑ i : Fin 3, ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
            ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) ≤
            (1 + δ_Y) * (∑ i : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) +
              (1 + 1 / δ_Y) * (((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 *
                ∑ i : Fin 3, (gradVec ηk x i) ^ 2) := by
          have h1 : (∑ i : Fin 3, ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
              ((vk.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) ≤
              ∑ i : Fin 3, ((1 + δ_Y) * ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 +
                (1 + 1 / δ_Y) * (((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) * gradVec ηk x i) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hcoe, ← sq]
            dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ]
            refine (young_sq_add_le hδ_Y).trans ?_
            refine add_le_add ?_ le_rfl
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            calc (ηk x * (v.1 x i.succ)) ^ 2 = (ηk x) ^ 2 * (v.1 x i.succ) ^ 2 := by ring
              _ ≤ 1 * (v.1 x i.succ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hη_sq_le (sq_nonneg _)
              _ = (v.1 x i.succ) ^ 2 := one_mul _
          refine h1.trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hmul := mul_le_mul_of_nonneg_left hsum_le (hnn x).1
        refine hmul.trans_eq ?_
        dsimp only [f_seq, ηk]; ring
      have htend_rhs : Tendsto
          (fun k => ENNReal.ofReal ((1 + δ_Y) * h1ScalarBilin L γ₁ v v +
            (1 + 1 / δ_Y) * ∫ x, f_seq k x ∂(μBox3 L)))
          atTop (𝓝 (ENNReal.ofReal ((1 + δ_Y) * h1ScalarBilin L γ₁ v v))) := by
        have hreal : Tendsto
            (fun k => (1 + δ_Y) * h1ScalarBilin L γ₁ v v +
              (1 + 1 / δ_Y) * ∫ x, f_seq k x ∂(μBox3 L))
            atTop (𝓝 ((1 + δ_Y) * h1ScalarBilin L γ₁ v v + (1 + 1 / δ_Y) * 0)) :=
          tendsto_const_nhds.add (hf_int_tendsto.const_mul _)
        rw [mul_zero, add_zero] at hreal
        exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
      exact ge_of_tendsto' htend_rhs hfor_k
    have htend_delta : Tendsto
        (fun m : ℕ => ENNReal.ofReal ((1 + 1 / ((m : ℝ) + 1)) * h1ScalarBilin L γ₁ v v))
        atTop (𝓝 (ENNReal.ofReal (h1ScalarBilin L γ₁ v v))) := by
      have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hreal : Tendsto
          (fun m : ℕ => (1 + 1 / ((m : ℝ) + 1)) * h1ScalarBilin L γ₁ v v)
          atTop (𝓝 ((1 + 0) * h1ScalarBilin L γ₁ v v)) :=
        (tendsto_const_nhds.add hinv).mul tendsto_const_nhds
      rw [add_zero, one_mul] at hreal
      exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
    exact ge_of_tendsto' htend_delta fun m =>
      hfor_delta (1 / ((m : ℝ) + 1)) (by positivity)

/-! ## Section 4: Sub-Critical Logarithmic `⋂_{1 ≤ p < 2} Ẋ^{1,p}`, Gaussian-Error ODE Gauge &
    Variational Multiplier Invisibility (`Theorem 1.1(iii)` & `§5.4`) -/

/-- **Exact 3D Codimension-2 Line-Segment Logarithmic Gradient Shell Threshold (`§5.4`):**
Around a 1D line segment in `ℝ³` (`m = n - 1 = 2`), the Newtonian segment potential `U` grows like
`log(1 / r)` at transverse radius `r`, so `γ = exp(U²)` has `|∂_r log γ| ≍ r⁻¹ log(1 / r)`.
Integrating `|∇ log γ|^p` over dyadic cylindrical shells `r ∈ [2^{-(k+1)}, 2^{-k}]` (area weight
`r dr ≍ 2^{-2 k}`) produces the series `∑_{k ≥ 0} (k + 1)^p (2^{p - 2})^k`, which converges
**if and only if `p < 2`** (`log γ ∈ ⋂_{1 ≤ p < 2} Ẋ^{1,p}`, failing at the open endpoint `p = 2`)!
-/
theorem codim2_log_squared_shell_summable_iff_p_lt_two {p : ℝ} (_hp : 1 ≤ p) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p * ((2 : ℝ) ^ (p - 2)) ^ k) ↔ p < 2 := by
  constructor
  · intro hsum
    by_contra hge
    replace hge := not_lt.mp hge
    have hge1 : ∀ k : ℕ, 1 ≤ ((k : ℝ) + 1) ^ p * ((2 : ℝ) ^ (p - 2)) ^ k := fun k => by
      have hk1 : 1 ≤ (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have h1 : 1 ≤ ((k : ℝ) + 1) ^ p := Real.one_le_rpow hk1 (by linarith)
      have h2_base : 1 ≤ (2 : ℝ) ^ (p - 2) := Real.one_le_rpow (by norm_num) (by linarith)
      have h2 : 1 ≤ ((2 : ℝ) ^ (p - 2)) ^ k := one_le_pow₀ h2_base
      nlinarith
    have h0 := hsum.tendsto_atTop_zero
    have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' h0 hge1
    linarith
  · intro hplt2
    set δ := (2 - p) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set q := (2 : ℝ) ^ (-δ)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos (-δ)
    have hq_lt1 : q < 1 := by
      have hgt1 : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
      dsimp only [q]
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ hgt1
    have hbase_split : (2 : ℝ) ^ (p - 2) = q * q := by
      dsimp only [q, δ]
      rw [← Real.rpow_add two_pos]
      congr 1; ring
    set c := δ * Real.log 2
    have hc_pos : 0 < c := mul_pos hδ (Real.log_pos one_lt_two)
    have hqk_eq : ∀ k : ℕ, q ^ k = Real.exp (-(c * (k : ℝ))) := fun k => by
      rw [← Real.rpow_natCast q k]
      dsimp only [q, c]
      rw [← Real.rpow_mul zero_le_two, Real.rpow_def_of_pos two_pos]
      congr 1; ring
    have hpoly_bd : ∀ k : ℕ, ((k : ℝ) + 1) ^ p * q ^ k ≤
        (2 * Real.exp c / c ^ 2) * 1 := fun k => by
      rw [mul_one]
      have hk1 : 1 ≤ (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hrp_le : ((k : ℝ) + 1) ^ p ≤ ((k : ℝ) + 1) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((k : ℝ) + 1) 2]
        exact Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; exact hplt2.le)
      have hfac := Real.pow_div_factorial_le_exp (c * ((k : ℝ) + 1)) (by positivity) 2
      have hfac2 : (c * ((k : ℝ) + 1)) ^ 2 / 2 ≤ Real.exp (c * ((k : ℝ) + 1)) := by
        simpa [Nat.factorial] using hfac
      have hexp_pos : 0 < Real.exp (c * ((k : ℝ) + 1)) := Real.exp_pos _
      have hsq_exp : ((k : ℝ) + 1) ^ 2 * Real.exp (-(c * ((k : ℝ) + 1))) ≤ 2 / c ^ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
        have h1 : c ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ 2 * Real.exp (c * ((k : ℝ) + 1)) := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc_pos 2)]
        linarith
      have hqk_split : q ^ k = Real.exp c * Real.exp (-(c * ((k : ℝ) + 1))) := by
        rw [hqk_eq k, ← Real.exp_add]; congr 1; ring
      calc ((k : ℝ) + 1) ^ p * q ^ k
          ≤ ((k : ℝ) + 1) ^ 2 * q ^ k :=
            mul_le_mul_of_nonneg_right hrp_le (pow_nonneg hq_pos.le k)
        _ = Real.exp c * (((k : ℝ) + 1) ^ 2 * Real.exp (-(c * ((k : ℝ) + 1)))) := by
            rw [hqk_split]; ring
        _ ≤ Real.exp c * (2 / c ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_exp (Real.exp_pos c).le
        _ = 2 * Real.exp c / c ^ 2 := by ring
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (Real.rpow_nonneg (by positivity) p) (by positivity))
      (fun k => ?_)
      ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left (2 * Real.exp c / c ^ 2))
    rw [hbase_split, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using hpoly_bd k) (pow_nonneg hq_pos.le k)

/-- **Exact `§5.4` `(5.15)` 3D Gaussian-Error ODE Quotient Energy Identity:**
In `Theorem 1.1(iii)` (`m = n - 1 = 2`), `γ₁ = A(U) = e^{U²}` and `γ₂ = A(U) R(U)²` with
`R'(U) = ε / A(U)` (`∇R = (ε / A) ∇U`) satisfy the exact pointwise identity
`γ₂ |∇(c₁^* + v / R)|² = γ₁ |∇v|² - ε ∇U · ∇(v² / R)`! -/
theorem gaussian_error_quotient_energy_id_5_15 {A R ε v : ℝ} (hA : A ≠ 0) (hR : R ≠ 0)
    (gv gU : Fin 3 → ℝ) :
    let gR : Fin 3 → ℝ := fun j => (ε / A) * gU j
    (A * R ^ 2) * (∑ j : Fin 3, ((R * gv j - v * gR j) / R ^ 2) ^ 2) =
      A * (∑ j : Fin 3, (gv j) ^ 2) -
        ε * (∑ j : Fin 3, gU j * ((2 * v * R * gv j - v ^ 2 * gR j) / R ^ 2)) := by
  intro gR
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [gR]
  field_simp [hA, hR]
  ring

/-- **Uniformly Positive Variational Energy Invisibility (`Theorem 1.1(iii)` Variational Bridge):**
Wires `Proposition 5.1` (`liouville_multiplier_dtn_invisibility_3D`) directly into
`variationalBdryEnergy3D`: for any measurable uniformly elliptic `γ₀` equal to `1` outside
`closedBall 0 r_0` (`0 < r_0 < L / 2`), positive-support `P : InteriorBoundedH10 L hL r_0 M_w`,
and `δ ≠ 0` (`|δ| * M_w < 1 / 2`) satisfying `(5.1)`, the pair `γ₁ = γ₀` and
`γ₂ = γ₀ (1 + δ w)²` is uniformly bounded below by `c_min / 4 > 0`, equals `1` near `∂Q_L`,
differs on a set of positive 3D Lebesgue measure, and has **identical finite variational boundary
energies** `variationalBdryEnergy3D hL γ₁ g = variationalBdryEnergy3D hL γ₂ g < ⊤` for all `C²`
boundary traces! -/
theorem theorem1_1_iii_positive_variational_invisibility_3D
    {L c_min C_max r_0 M_w δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hr0_pos : 0 < r_0) (hr0_lt : r_0 < L / 2)
    (hδ_ne : δ ≠ 0) (hδ_small : |δ| * M_w < 1 / 2)
    {γ₀ : R3 → ℝ} (hγ₀ : IsMeasurableElliptic L c_min C_max γ₀)
    (hγ₀_collar : ∀ x ∈ boxSetND b3 L, r_0 < ‖x‖ → γ₀ x = 1)
    (P : InteriorBoundedH10 L hL r_0 M_w)
    (hP_supp_pos : 0 < volume {x ∈ boxSetND b3 L | P.w x ≠ 0})
    (horth : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      let U := weakScalarDirichletLift hL hc_min hγ₀ (embH1 L hL g (hg.of_le (by norm_num)))
      (∃ M_u : ℝ, 0 ≤ M_u ∧
        ∀ᵐ x ∂(μBox3 L), |(U.1 x : EuclideanSpace ℝ (Fin 4)) 0| ≤ M_u) ∧
      ∃ c_u : ℝ, ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
        h1ScalarBilin L γ₀ P.W
          (mulSmoothH1 L hL φ hφ (U - embH1 L hL (fun _ => c_u) contDiff_const)) = 0) :
    let γ₁ : R3 → ℝ := γ₀
    let γ₂ : R3 → ℝ := fun x => γ₀ x * (1 + δ * P.w x) ^ 2
    IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max) γ₁ ∧
    IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max) γ₂ ∧
    (∀ x ∈ boxSetND b3 L, r_0 < ‖x‖ → γ₁ x = 1 ∧ γ₂ x = 1) ∧
    0 < volume {x ∈ boxSetND b3 L | γ₁ x ≠ γ₂ x} ∧
    ∀ (E : R3 → ℝ) (hE : ContDiff ℝ 2 E),
      let g := embH1 L hL E (hE.of_le (by norm_num))
      variationalBdryEnergy3D hL γ₁ g = variationalBdryEnergy3D hL γ₂ g ∧
        variationalBdryEnergy3D hL γ₁ g < ⊤ := by
  intro γ₁ γ₂
  obtain ⟨hγ₁, hγ₂, hcol, hvol, hdtn⟩ :=
    liouville_multiplier_dtn_invisibility_3D hL hc_min hr0_pos hr0_lt hδ_ne hδ_small
      hγ₀ hγ₀_collar P hP_supp_pos horth
  refine ⟨hγ₁, hγ₂, hcol, hvol, fun E hE => ?_⟩
  set g := embH1 L hL E (hE.of_le (by norm_num))
  have h1 := variationalBdryEnergy3D_eq_weakScalarDtNPairing hL
    (by positivity : 0 < c_min / 4) hγ₁ g
  have h2 := variationalBdryEnergy3D_eq_weakScalarDtNPairing hL
    (by positivity : 0 < c_min / 4) hγ₂ g
  refine ⟨?_, ?_⟩
  · rw [h1, h2, hdtn E E hE hE]
  · rw [h1]; exact ENNReal.ofReal_lt_top

end MathlibExt.Analysis.Scattering.CriticalLogCalderonVariational3D
