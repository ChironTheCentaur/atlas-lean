/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

/-!
# Monotonicity inequalities and localized potentials on the 3D cube

Tools for monotonicity-based shape reconstruction in electrical impedance tomography, for weak
`H¹(Q_L)` Dirichlet-to-Neumann (DtN) forms of bounded measurable conductivities on the cube
`Q_L = boxSetND b3 L` (the `AH64` framework of `BoxSobolevH1DtNMeasurable3D`).

## Contents

1. **Weighted energies.** `h1Grad u x` is the weak gradient of `u ∈ H¹(Q_L)`, and
   `h1AnisoBilin_isoMat3` writes the energy of an isotropic weight `w` as
   `∫ w · ∇u · ∇v`. `regionEnergy L S u = ∫_S |∇u|²` is the energy of `u` in a set `S`.
2. **Two-sided monotonicity inequality.** For the Dirichlet lift `u₀` of the boundary datum `g`
   for the background `A₀`:
   * `weakAnisoDtNPairingMeas_sub_le_bilin` (any measurable elliptic matrices):
     `⟨Λ₁ g, g⟩ - ⟨Λ₀ g, g⟩ ≤ ∫ (A₁ - A₀) ∇u₀ · ∇u₀`;
   * `weakAnisoDtNPairingMeas_iso_sub_ge` (isotropic measurable conductivities):
     `∫ (σ₀ - σ₀² / σ₁) |∇u₀|² ≤ ⟨Λ₁ g, g⟩ - ⟨Λ₀ g, g⟩`.
   No smoothness of either conductivity is used.
3. **Exponential harmonic functions.** `expHarm t m ξ η x = exp (t (⟪ξ, x⟫ - m)) cos (t ⟪η, x⟫)`
   is harmonic when `‖η‖ = ‖ξ‖` and `⟪ξ, η⟫ = 0` (`divAnisoOpR_one_expHarm`). It is its own
   weak Dirichlet lift for the background `1` (`weakAnisoDirichletLiftMeas_one_expHarm`), and
   `|∇ expHarm|² = t² ‖ξ‖² exp (2 t (⟪ξ, x⟫ - m))`.
4. **Localized potentials.** `localized_potentials_halfspace_3D_H1`: if a measurable set `M` has
   positive measure inside the half-space `{⟪ξ, x⟫ > b}` and `N ⊆ {⟪ξ, x⟫ ≤ a}` with `a < b`,
   there are smooth boundary data `g n`, each its own background solution, whose energy in `M`
   tends to `∞` while their energy in `N` tends to `0`.

## Attribution and scope

The monotonicity inequality is classical (Ikehata 1998; Kang, Seo and Sheen 1997) and is the
basis of the monotonicity method of Tamburrino and Rubinacci (2002) and Harrach and Ullrich
(2013, SIAM J. Math. Anal. 45). Localized potentials are due to Gebauer (2008). Harrach and Ullrich
construct them for sets reachable from the boundary through the complement of the inclusion, using
unique continuation; here they are constructed explicitly from exponential harmonic functions,
which needs only a separating half-space. So the shape results built on this file detect the
convex hull of an inclusion, not its outer support.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LocalizedPotentials3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

/-! ## Section 1: Weighted energies -/

section WeightedEnergy

/-- Weak gradient `∇u(x) ∈ ℝ³` of `u ∈ H¹(Q_L)`: components `1, 2, 3` of the stored jet. -/
noncomputable def h1Grad {L : ℝ} (u : H1Box3 L) (x : R3) : Fin 3 → ℝ :=
  fun i => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ

/-- Pointwise product `∇u(x) · ∇v(x)` of weak gradients. -/
noncomputable def gradDot {L : ℝ} (u v : H1Box3 L) (x : R3) : ℝ :=
  ∑ i : Fin 3, h1Grad u x i * h1Grad v x i

lemma dotProduct_smul_one_mulVec' (c : ℝ) (v w : Fin 3 → ℝ) :
    dotProduct v ((c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec w) = c * ∑ i : Fin 3, v i * w i := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct]

/-- Energy of an isotropic weight: `h1AnisoBilin L (isoMat3 w) u v = ∫ w · ∇u · ∇v`. -/
theorem h1AnisoBilin_isoMat3 (L : ℝ) (w : R3 → ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L (isoMat3 w) u v = ∫ x, w x * gradDot u v x ∂(μBox3 L) := by
  unfold h1AnisoBilin
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact dotProduct_smul_one_mulVec' (w x) _ _

/-- The constant isotropic background `1` is measurably uniformly elliptic with constants
`c_min ≤ 1 ≤ C_max`. -/
theorem isMeasurableAnisoElliptic_one {L c_min C_max : ℝ} (hc : c_min ≤ 1) (hC : 1 ≤ C_max) :
    IsMeasurableAnisoElliptic L c_min C_max (isoMat3 fun _ => 1) :=
  isMeasurableAnisoElliptic_isoMat3 aestronglyMeasurable_const
    (Eventually.of_forall fun _ => ⟨hc, hC⟩)

/-- `∇u · ∇v` is integrable on the cube for all `u, v ∈ H¹(Q_L)`. -/
theorem integrable_gradDot {L : ℝ} (hL : 0 < L) (u v : H1Box3 L) :
    Integrable (gradDot u v) (μBox3 L) := by
  have hE : IsMeasurableAnisoElliptic L 1 1 (isoMat3 fun _ => 1) :=
    isMeasurableAnisoElliptic_one le_rfl le_rfl
  refine (integrable_h1AnisoBilin_integrand_meas hL one_pos hE u v).congr
    (Eventually.of_forall fun x => ?_)
  change dotProduct (h1Grad u x) (((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec
    (h1Grad v x)) = gradDot u v x
  rw [dotProduct_smul_one_mulVec', one_mul]
  rfl

/-- A bounded measurable weight times `∇u · ∇v` is integrable on the cube. -/
theorem integrable_weight_gradDot {L K : ℝ} (hL : 0 < L) {w : R3 → ℝ}
    (hw : AEStronglyMeasurable w (μBox3 L)) (hK : ∀ᵐ x ∂(μBox3 L), |w x| ≤ K)
    (u v : H1Box3 L) :
    Integrable (fun x => w x * gradDot u v x) (μBox3 L) :=
  (integrable_gradDot hL u v).bdd_mul hw (hK.mono fun x hx => by rwa [Real.norm_eq_abs])

/-- `|∇u|² ≥ 0` pointwise. -/
lemma gradDot_self_nonneg {L : ℝ} (u : H1Box3 L) (x : R3) : 0 ≤ gradDot u u x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Indicator weight `χ_S` of a set. -/
noncomputable def indWeight (S : Set R3) : R3 → ℝ := S.indicator fun _ => 1

/-- Energy `∫_S |∇u|²` of `u ∈ H¹(Q_L)` in a set `S`. -/
noncomputable def regionEnergy (L : ℝ) (S : Set R3) (u : H1Box3 L) : ℝ :=
  h1AnisoBilin L (isoMat3 (indWeight S)) u u

theorem regionEnergy_eq (L : ℝ) (S : Set R3) (u : H1Box3 L) :
    regionEnergy L S u = ∫ x, indWeight S x * gradDot u u x ∂(μBox3 L) :=
  h1AnisoBilin_isoMat3 L _ u u

theorem regionEnergy_nonneg (L : ℝ) (S : Set R3) (u : H1Box3 L) : 0 ≤ regionEnergy L S u := by
  rw [regionEnergy_eq]
  refine integral_nonneg fun x => mul_nonneg ?_ (gradDot_self_nonneg u x)
  unfold indWeight; by_cases hx : x ∈ S <;> simp [hx]

end WeightedEnergy

/-! ## Section 2: Two-sided monotonicity inequality -/

section Monotonicity

/-- **Upper monotonicity inequality.** For measurable uniformly elliptic `A₀, A₁` and the
`A₀`-Dirichlet lift `u₀` of `g`:
`⟨Λ_{A₁} g, g⟩ - ⟨Λ_{A₀} g, g⟩ ≤ ∫ (A₁ - A₀) ∇u₀ · ∇u₀`. -/
theorem weakAnisoDtNPairingMeas_sub_le_bilin {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₀ A₁ : AnisoMatR 3}
    (hE₀ : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁) (g : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min hE₁ g g - weakAnisoDtNPairingMeas hL hc_min hE₀ g g ≤
      h1AnisoBilin L (fun x => A₁ x - A₀ x) (weakAnisoDirichletLiftMeas hL hc_min hE₀ g)
        (weakAnisoDirichletLiftMeas hL hc_min hE₀ g) := by
  set u₀ := weakAnisoDirichletLiftMeas hL hc_min hE₀ g with hu₀
  set u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ g with hu₁
  have htr : u₀ - g ∈ H10Box3 L hL := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₀ g
  have hgap := (weak_aniso_dirichlet_energy_gap_H1_meas hL hc_min hE₁ htr).1
  have hnn : 0 ≤ h1AnisoBilin L A₁ (u₀ - u₁) (u₀ - u₁) :=
    le_trans (mul_nonneg hc_min.le (by unfold h1GradNormSq; positivity))
      (h1AnisoBilin_ge_elliptic_meas hL hc_min hE₁ _)
  have hΛ₀ : weakAnisoDtNPairingMeas hL hc_min hE₀ g g = h1AnisoBilin L A₀ u₀ u₀ :=
    weakAnisoDtNPairingMeas_eq_energy hL hc_min hE₀ g g
  rw [h1AnisoBilin_sub_mat_meas hL hc_min hE₁ hE₀]
  linarith

/-- **Lower monotonicity inequality (isotropic).** For measurable isotropic conductivities
`σ₀, σ₁` with values in `[c_min, C_max]` and the `σ₀`-Dirichlet lift `u₀` of `g`:
`∫ (σ₀ - σ₀² / σ₁) |∇u₀|² ≤ ⟨Λ_{σ₁} g, g⟩ - ⟨Λ_{σ₀} g, g⟩`. -/
theorem weakAnisoDtNPairingMeas_iso_sub_ge {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {σ₀ σ₁ : R3 → ℝ}
    (hσ₀ : AEStronglyMeasurable σ₀ (μBox3 L)) (hσ₁ : AEStronglyMeasurable σ₁ (μBox3 L))
    (hb₀ : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ₀ x ∧ σ₀ x ≤ C_max)
    (hb₁ : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ₁ x ∧ σ₁ x ≤ C_max)
    (hE₀ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ₀))
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ₁)) (g : H1Box3 L) :
    ∫ x, (σ₀ x - σ₀ x ^ 2 / σ₁ x) *
        gradDot (weakAnisoDirichletLiftMeas hL hc_min hE₀ g)
          (weakAnisoDirichletLiftMeas hL hc_min hE₀ g) x ∂(μBox3 L) ≤
      weakAnisoDtNPairingMeas hL hc_min hE₁ g g - weakAnisoDtNPairingMeas hL hc_min hE₀ g g := by
  set u₀ := weakAnisoDirichletLiftMeas hL hc_min hE₀ g with hu₀
  set u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ g with hu₁
  have hCnn : 0 ≤ C_max := le_trans hc_min.le (c_min_le_C_max_of_measurable hL hE₀)
  -- `B₀(u₀, u₁ - u₀) = 0`, so `Λ₀ = B₀(u₀, u₀) = B₀(u₀, u₁)`.
  have hdiff : u₁ - u₀ ∈ H10Box3 L hL := by
    have hsp : u₁ - u₀ = (u₁ - g) - (u₀ - g) := by abel
    rw [hsp]
    exact (H10Box3 L hL).sub_mem (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ g)
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₀ g)
  have hharm := weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₀ g (u₁ - u₀) hdiff
  rw [h1AnisoBilin_sub_right_meas hL hc_min hE₀] at hharm
  have hΛ₀ : weakAnisoDtNPairingMeas hL hc_min hE₀ g g = h1AnisoBilin L (isoMat3 σ₀) u₀ u₀ :=
    weakAnisoDtNPairingMeas_eq_energy hL hc_min hE₀ g g
  have hΛ₁ : weakAnisoDtNPairingMeas hL hc_min hE₁ g g = h1AnisoBilin L (isoMat3 σ₁) u₁ u₁ :=
    weakAnisoDtNPairingMeas_eq_energy hL hc_min hE₁ g g
  have hsplit : weakAnisoDtNPairingMeas hL hc_min hE₁ g g -
      weakAnisoDtNPairingMeas hL hc_min hE₀ g g =
      h1AnisoBilin L (isoMat3 σ₁) u₁ u₁ - 2 * h1AnisoBilin L (isoMat3 σ₀) u₀ u₁ +
        h1AnisoBilin L (isoMat3 σ₀) u₀ u₀ := by
    rw [hΛ₀, hΛ₁]; linarith
  rw [hsplit, h1AnisoBilin_isoMat3, h1AnisoBilin_isoMat3, h1AnisoBilin_isoMat3]
  have hK₀ : ∀ᵐ x ∂(μBox3 L), |σ₀ x| ≤ C_max := hb₀.mono fun x hx =>
    abs_le.mpr ⟨by linarith [hx.1, hc_min], hx.2⟩
  have hK₁ : ∀ᵐ x ∂(μBox3 L), |σ₁ x| ≤ C_max := hb₁.mono fun x hx =>
    abs_le.mpr ⟨by linarith [hx.1, hc_min], hx.2⟩
  have hi₁ := integrable_weight_gradDot hL hσ₁ hK₁ u₁ u₁
  have hi₀₁ := integrable_weight_gradDot hL hσ₀ hK₀ u₀ u₁
  have hi₀ := integrable_weight_gradDot hL hσ₀ hK₀ u₀ u₀
  have hwmeas : AEStronglyMeasurable (fun x => σ₀ x - σ₀ x ^ 2 / σ₁ x) (μBox3 L) :=
    (hσ₀.aemeasurable.sub ((hσ₀.aemeasurable.pow_const 2).div hσ₁.aemeasurable))
      |>.aestronglyMeasurable
  have hwK : ∀ᵐ x ∂(μBox3 L), |σ₀ x - σ₀ x ^ 2 / σ₁ x| ≤ C_max + C_max ^ 2 / c_min := by
    filter_upwards [hb₀, hb₁] with x h₀ h₁
    have hs₁ : 0 < σ₁ x := lt_of_lt_of_le hc_min h₁.1
    have hq0 : 0 ≤ σ₀ x ^ 2 / σ₁ x := div_nonneg (sq_nonneg _) hs₁.le
    have hq : σ₀ x ^ 2 / σ₁ x ≤ C_max ^ 2 / c_min := by
      have hs₀ : 0 ≤ σ₀ x := le_trans hc_min.le h₀.1
      calc σ₀ x ^ 2 / σ₁ x ≤ C_max ^ 2 / σ₁ x :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hs₀ h₀.2 2) hs₁.le
        _ ≤ C_max ^ 2 / c_min := div_le_div_of_nonneg_left (sq_nonneg _) hc_min h₁.1
    rw [abs_le]; constructor <;> nlinarith [h₀.1, h₀.2]
  have hiw := integrable_weight_gradDot hL hwmeas hwK u₀ u₀
  have hsub : Integrable (fun x => σ₁ x * gradDot u₁ u₁ x - 2 * (σ₀ x * gradDot u₀ u₁ x))
      (μBox3 L) := hi₁.sub (hi₀₁.const_mul 2)
  have hsum : Integrable (fun x => σ₁ x * gradDot u₁ u₁ x - 2 * (σ₀ x * gradDot u₀ u₁ x) +
      σ₀ x * gradDot u₀ u₀ x) (μBox3 L) := hsub.add hi₀
  rw [← integral_const_mul, ← integral_sub hi₁ (hi₀₁.const_mul 2), ← integral_add hsub hi₀]
  refine integral_mono_ae hiw hsum ?_
  filter_upwards [hb₁] with x h₁
  have hs₁ : 0 < σ₁ x := lt_of_lt_of_le hc_min h₁.1
  simp only [gradDot, Fin.sum_univ_three]
  set a0 := h1Grad u₁ x 0; set a1 := h1Grad u₁ x 1; set a2 := h1Grad u₁ x 2
  set b0 := h1Grad u₀ x 0; set b1 := h1Grad u₀ x 1; set b2 := h1Grad u₀ x 2
  have hkey : σ₁ x * (a0 * a0 + a1 * a1 + a2 * a2) -
      2 * (σ₀ x * (b0 * a0 + b1 * a1 + b2 * a2)) + σ₀ x * (b0 * b0 + b1 * b1 + b2 * b2) -
      (σ₀ x - σ₀ x ^ 2 / σ₁ x) * (b0 * b0 + b1 * b1 + b2 * b2) =
      ((σ₁ x * a0 - σ₀ x * b0) ^ 2 + (σ₁ x * a1 - σ₀ x * b1) ^ 2 +
        (σ₁ x * a2 - σ₀ x * b2) ^ 2) / σ₁ x := by
    field_simp; ring
  have hnn : 0 ≤ ((σ₁ x * a0 - σ₀ x * b0) ^ 2 + (σ₁ x * a1 - σ₀ x * b1) ^ 2 +
      (σ₁ x * a2 - σ₀ x * b2) ^ 2) / σ₁ x := by positivity
  linarith

end Monotonicity

/-! ## Section 3: Exponential harmonic functions -/

section ExpHarmonic

/-- `exp (t (⟪ξ, x⟫ - m)) (p cos (t ⟪η, x⟫) + q sin (t ⟪η, x⟫))`: a family closed under
partial derivatives. -/
noncomputable def expTrig (t m : ℝ) (ξ η : R3) (p q : ℝ) (x : R3) : ℝ :=
  Real.exp (t * (⟪ξ, x⟫ - m)) * (p * Real.cos (t * ⟪η, x⟫) + q * Real.sin (t * ⟪η, x⟫))

/-- Exponential harmonic function `exp (t (⟪ξ, x⟫ - m)) cos (t ⟪η, x⟫)`. -/
noncomputable def expHarm (t m : ℝ) (ξ η : R3) (x : R3) : ℝ :=
  Real.exp (t * (⟪ξ, x⟫ - m)) * Real.cos (t * ⟪η, x⟫)

lemma expHarm_eq_expTrig (t m : ℝ) (ξ η : R3) : expHarm t m ξ η = expTrig t m ξ η 1 0 := by
  funext x; simp [expHarm, expTrig]

lemma contDiff_inner_left (v : R3) : ContDiff ℝ 2 (fun x : R3 => ⟪v, x⟫) :=
  (innerSL ℝ v).contDiff

theorem contDiff_expTrig (t m : ℝ) (ξ η : R3) (p q : ℝ) : ContDiff ℝ 2 (expTrig t m ξ η p q) :=
  (Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_inner_left ξ).sub contDiff_const))).mul
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_inner_left η)))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_inner_left η)))))

theorem contDiff_expHarm (t m : ℝ) (ξ η : R3) : ContDiff ℝ 2 (expHarm t m ξ η) := by
  rw [expHarm_eq_expTrig]; exact contDiff_expTrig t m ξ η 1 0

/-- Coordinate derivatives of `expTrig` stay in the family. -/
theorem fderiv_expTrig_single (t m : ℝ) (ξ η : R3) (p q : ℝ) (x : R3) (j : Fin 3) :
    fderiv ℝ (expTrig t m ξ η p q) x (EuclideanSpace.single j 1) =
      expTrig t m ξ η (t * (ξ j * p + η j * q)) (t * (ξ j * q - η j * p)) x := by
  have hξ : HasFDerivAt (fun y : R3 => t * (⟪ξ, y⟫ - m)) (t • innerSL ℝ ξ) x :=
    ((innerSL ℝ ξ).hasFDerivAt.sub_const m).const_mul t
  have hη : HasFDerivAt (fun y : R3 => t * ⟪η, y⟫) (t • innerSL ℝ η) x :=
    (innerSL ℝ η).hasFDerivAt.const_mul t
  have h := hξ.exp.mul ((hη.cos.const_mul p).add (hη.sin.const_mul q))
  have hfun : expTrig t m ξ η p q = (fun y : R3 => Real.exp (t * (⟪ξ, y⟫ - m))) *
      ((fun y : R3 => p * Real.cos (t * ⟪η, y⟫)) + fun y : R3 => q * Real.sin (t * ⟪η, y⟫)) :=
    rfl
  rw [hfun, h.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul, one_mul,
    expTrig, conj_trivial]
  ring

theorem gradVec_expTrig (t m : ℝ) (ξ η : R3) (p q : ℝ) (x : R3) (j : Fin 3) :
    gradVec (expTrig t m ξ η p q) x j =
      expTrig t m ξ η (t * (ξ j * p + η j * q)) (t * (ξ j * q - η j * p)) x :=
  fderiv_expTrig_single t m ξ η p q x j

/-- The divergence for the background `1` is the sum of pure second derivatives. -/
theorem divAnisoOpR_one (v : R3 → ℝ) (x : R3) :
    divAnisoOpR (isoMat3 fun _ => 1) v x =
      ∑ i : Fin 3, fderiv ℝ (fun z => gradVec v z i) x (EuclideanSpace.single i 1) := by
  unfold divAnisoOpR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [isoMat3_apply, Ne.symm hji])
    (by simp)]
  simp [isoMat3_apply]

lemma sum_sq_coord_eq_norm_sq (ξ : R3) : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma inner_eq_coord_sum (ξ η : R3) : ⟪ξ, η⟫ = ξ 0 * η 0 + ξ 1 * η 1 + ξ 2 * η 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [inner_apply]

/-- `expHarm t m ξ η` is harmonic when `‖η‖ = ‖ξ‖` and `⟪ξ, η⟫ = 0`. -/
theorem divAnisoOpR_one_expHarm (t m : ℝ) {ξ η : R3} (hn : ‖η‖ = ‖ξ‖) (ho : ⟪ξ, η⟫ = 0)
    (x : R3) : divAnisoOpR (isoMat3 fun _ => 1) (expHarm t m ξ η) x = 0 := by
  rw [divAnisoOpR_one, expHarm_eq_expTrig]
  have hfun : ∀ i : Fin 3, (fun z => gradVec (expTrig t m ξ η 1 0) z i) =
      expTrig t m ξ η (t * (ξ i * 1 + η i * 0)) (t * (ξ i * 0 - η i * 1)) :=
    fun i => funext fun z => gradVec_expTrig t m ξ η 1 0 z i
  simp_rw [hfun, fderiv_expTrig_single]
  have hn2 : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 = η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 := by
    rw [sum_sq_coord_eq_norm_sq, sum_sq_coord_eq_norm_sq, hn]
  have ho2 : ξ 0 * η 0 + ξ 1 * η 1 + ξ 2 * η 2 = 0 := by rw [← inner_eq_coord_sum]; exact ho
  simp only [expTrig, Fin.sum_univ_three]
  linear_combination (Real.exp (t * (⟪ξ, x⟫ - m)) * Real.cos (t * ⟪η, x⟫) * t ^ 2) * hn2 +
    (-2 * Real.exp (t * (⟪ξ, x⟫ - m)) * Real.sin (t * ⟪η, x⟫) * t ^ 2) * ho2

/-- `|∇ expHarm|² = t² ‖ξ‖² exp (t (⟪ξ, x⟫ - m))²` when `‖η‖ = ‖ξ‖` and `⟪ξ, η⟫ = 0`. -/
theorem gradSq_expHarm (t m : ℝ) {ξ η : R3} (hn : ‖η‖ = ‖ξ‖) (ho : ⟪ξ, η⟫ = 0) (x : R3) :
    ∑ i : Fin 3, gradVec (expHarm t m ξ η) x i ^ 2 =
      t ^ 2 * ‖ξ‖ ^ 2 * Real.exp (t * (⟪ξ, x⟫ - m)) ^ 2 := by
  rw [expHarm_eq_expTrig]
  simp_rw [gradVec_expTrig]
  have h1 := sum_sq_coord_eq_norm_sq ξ
  have h2 := sum_sq_coord_eq_norm_sq η
  rw [hn] at h2
  have ho2 : ξ 0 * η 0 + ξ 1 * η 1 + ξ 2 * η 2 = 0 := by rw [← inner_eq_coord_sum]; exact ho
  have hp := Real.sin_sq_add_cos_sq (t * ⟪η, x⟫)
  simp only [expTrig, Fin.sum_univ_three]
  set e := Real.exp (t * (⟪ξ, x⟫ - m))
  set c := Real.cos (t * ⟪η, x⟫)
  set s := Real.sin (t * ⟪η, x⟫)
  linear_combination (e ^ 2 * t ^ 2 * c ^ 2) * h1 + (e ^ 2 * t ^ 2 * s ^ 2) * h2 -
    (2 * e ^ 2 * t ^ 2 * c * s) * ho2 + (e ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * hp

/-- The isotropic background `1` is uniformly elliptic for `c_min ≤ 1 ≤ C_max`. -/
theorem isAnisoElliptic_one {c_min C_max : ℝ} (hc : c_min ≤ 1) (hC : 1 ≤ C_max) :
    IsAnisoElliptic c_min C_max (isoMat3 fun _ : R3 => (1 : ℝ)) := by
  intro x
  refine ⟨?_, fun v => ?_⟩
  · unfold isoMat3; ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · have hd : dotProduct v ((isoMat3 (fun _ : R3 => (1 : ℝ)) x).mulVec v) =
        ∑ i : Fin 3, v i ^ 2 := by
      rw [show isoMat3 (fun _ : R3 => (1 : ℝ)) x = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        from rfl, dotProduct_smul_one_mulVec', one_mul]
      simp [sq]
    rw [hd]
    have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor <;> nlinarith

/-- A classically harmonic `C²` function is its own weak Dirichlet lift for the background `1`. -/
theorem weakAnisoDirichletLiftMeas_one_of_harmonic {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hc : c_min ≤ 1) (hC : 1 ≤ C_max)
    (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 fun _ => 1)) {u : R3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hΔ : ∀ x, divAnisoOpR (isoMat3 fun _ => 1) u x = 0) :
    weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL u (hu.of_le (by norm_num))) =
      embH1 L hL u (hu.of_le (by norm_num)) := by
  have hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => isoMat3 (fun _ : R3 => (1 : ℝ)) x i j) :=
    fun _ _ => contDiff_const
  symm
  refine weakAnisoDirichletLiftMeas_unique hL hc_min hE ?_ ?_
  · rw [sub_self]; exact (H10Box3 L hL).zero_mem
  · intro e he
    rw [h1AnisoBilin_embH1_eq_neg_div hL hc_min hA (isAnisoElliptic_one hc hC) hu he]
    simp [hΔ]

/-- Energy of an embedded `C¹` function for an isotropic weight. -/
theorem h1AnisoBilin_isoMat3_embH1 {L : ℝ} (hL : 0 < L) (w : R3 → ℝ) {u : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) :
    h1AnisoBilin L (isoMat3 w) (embH1 L hL u hu) (embH1 L hL u hu) =
      ∫ x, w x * ∑ i : Fin 3, gradVec u x i ^ 2 ∂(μBox3 L) := by
  rw [h1AnisoBilin_embH1]
  unfold anisoWeakBilin anisoWeakEnergy
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [show isoMat3 w x = w x • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
    dotProduct_smul_one_mulVec']
  simp [sq]

/-- Energy of `expHarm` in a set `S`. -/
theorem regionEnergy_expHarm {L : ℝ} (hL : 0 < L) (S : Set R3) (t m : ℝ) {ξ η : R3}
    (hn : ‖η‖ = ‖ξ‖) (ho : ⟪ξ, η⟫ = 0) :
    regionEnergy L S (embH1 L hL (expHarm t m ξ η) ((contDiff_expHarm t m ξ η).of_le
        (by norm_num))) =
      ∫ x, indWeight S x * (t ^ 2 * ‖ξ‖ ^ 2 * Real.exp (t * (⟪ξ, x⟫ - m)) ^ 2) ∂(μBox3 L) := by
  unfold regionEnergy
  rw [h1AnisoBilin_isoMat3_embH1]
  simp_rw [gradSq_expHarm t m hn ho]

end ExpHarmonic

/-! ## Section 4: Localized potentials -/

section Localized

/-- Every vector of `ℝ³` has an orthogonal vector of the same norm. -/
theorem exists_orth_same_norm (ξ : R3) : ∃ η : R3, ‖η‖ = ‖ξ‖ ∧ ⟪ξ, η⟫ = 0 := by
  by_cases hξ : ξ = 0
  · exact ⟨0, by simp [hξ], by simp⟩
  have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨by simp⟩
  have hfr := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := R3) (n := 2) hξ
  have hne : (ℝ ∙ ξ)ᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hfr; norm_num at hfr
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwo : ⟪ξ, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨(‖ξ‖ / ‖w‖) • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hwn.le),
      div_mul_cancel₀ _ hwn.ne']
  · rw [inner_smul_right, hwo, mul_zero]

lemma continuous_expHarmDensity (t m : ℝ) (ξ : R3) :
    Continuous (fun x : R3 => t ^ 2 * ‖ξ‖ ^ 2 * Real.exp (t * (⟪ξ, x⟫ - m)) ^ 2) :=
  continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
    ((contDiff_inner_left ξ).continuous.sub continuous_const))).pow 2)

lemma integrable_of_continuous_μBox3 {L : ℝ} {f : R3 → ℝ} (hf : Continuous f) :
    Integrable f (μBox3 L) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
    (boxSetND_subset_closedBox3 L)

lemma indWeight_nonneg (S : Set R3) (x : R3) : 0 ≤ indWeight S x := by
  unfold indWeight; by_cases hx : x ∈ S <;> simp [hx]

lemma indWeight_le_one (S : Set R3) (x : R3) : indWeight S x ≤ 1 := by
  unfold indWeight; by_cases hx : x ∈ S <;> simp [hx]

lemma measurable_indWeight {S : Set R3} (hS : MeasurableSet S) : Measurable (indWeight S) :=
  measurable_const.indicator hS

/-- **Localized potentials from a separating half-space.** Let `ξ ≠ 0` and `a < b`. If the
measurable set `M` has positive measure in `{⟪ξ, x⟫ > b}` and `N ⊆ {⟪ξ, x⟫ ≤ a}`, there are
`C²` harmonic boundary data `g n` (each its own weak Dirichlet lift for the background `1`) with
`∫_M |∇g n|² → ∞` and `∫_N |∇g n|² → 0`. -/
theorem localized_potentials_halfspace_3D_H1 {L a b : ℝ} (hL : 0 < L) {ξ : R3} (hξ : ξ ≠ 0)
    (hab : a < b) {M N : Set R3} (hM : MeasurableSet M)
    (hMpos : 0 < μBox3 L (M ∩ {x | b < ⟪ξ, x⟫})) (hN : N ⊆ {x | ⟪ξ, x⟫ ≤ a}) :
    ∃ g : ℕ → R3 → ℝ, ∃ hg : ∀ n, ContDiff ℝ 2 (g n),
      (∀ n x, divAnisoOpR (isoMat3 fun _ => 1) (g n) x = 0) ∧
      Tendsto (fun n => regionEnergy L M (embH1 L hL (g n) ((hg n).of_le (by norm_num))))
        atTop atTop ∧
      Tendsto (fun n => regionEnergy L N (embH1 L hL (g n) ((hg n).of_le (by norm_num))))
        atTop (𝓝 0) := by
  obtain ⟨η, hn, ho⟩ := exists_orth_same_norm ξ
  set m : ℝ := (a + b) / 2 with hm
  set δ : ℝ := (b - a) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT1 : ∀ n, 1 ≤ T n := fun n => by simp [T]
  have hT0 : ∀ n, 0 < T n := fun n => by linarith [hT1 n]
  refine ⟨fun n => expHarm (T n) m ξ η, fun n => contDiff_expHarm _ _ _ _,
    fun n x => divAnisoOpR_one_expHarm _ _ hn ho x, ?_, ?_⟩
  · -- energy in `M` blows up
    set H : Set R3 := {x | b < ⟪ξ, x⟫} with hH
    have hHm : MeasurableSet H :=
      measurableSet_lt measurable_const (contDiff_inner_left ξ).continuous.measurable
    set c : ℝ := ‖ξ‖ ^ 2 * (μBox3 L).real (M ∩ H) with hc
    have hcpos : 0 < c := by
      refine mul_pos (pow_pos hξn 2) ?_
      rw [measureReal_def]
      exact ENNReal.toReal_pos hMpos.ne' (measure_ne_top _ _)
    have hlow : ∀ n, c * Real.exp (T n * δ) ≤
        regionEnergy L M (embH1 L hL (expHarm (T n) m ξ η)
          ((contDiff_expHarm (T n) m ξ η).of_le (by norm_num))) := by
      intro n
      rw [regionEnergy_expHarm hL M (T n) m hn ho]
      have hK : (μBox3 L).real (M ∩ H) * (T n ^ 2 * ‖ξ‖ ^ 2 * Real.exp (T n * δ) ^ 2) =
          ∫ x, (M ∩ H).indicator (fun _ => T n ^ 2 * ‖ξ‖ ^ 2 * Real.exp (T n * δ) ^ 2) x
            ∂(μBox3 L) := by
        rw [integral_indicator_const _ (hM.inter hHm), smul_eq_mul]
      have he1 : 1 ≤ Real.exp (T n * δ) := Real.one_le_exp (mul_nonneg (hT0 n).le hδpos.le)
      have hstep : c * Real.exp (T n * δ) ≤
          (μBox3 L).real (M ∩ H) * (T n ^ 2 * ‖ξ‖ ^ 2 * Real.exp (T n * δ) ^ 2) := by
        have hmr : 0 ≤ (μBox3 L).real (M ∩ H) := measureReal_nonneg
        have hT2 : 1 ≤ T n ^ 2 := one_le_pow₀ (hT1 n)
        have hee : Real.exp (T n * δ) ≤ T n ^ 2 * Real.exp (T n * δ) ^ 2 := by
          nlinarith [Real.exp_pos (T n * δ)]
        rw [hc]
        have := mul_le_mul_of_nonneg_left hee (mul_nonneg hmr (sq_nonneg ‖ξ‖))
        nlinarith [this]
      refine hstep.trans (hK ▸ integral_mono ?_ ?_ ?_)
      · exact (integrable_const _).indicator (hM.inter hHm)
      · exact (integrable_of_continuous_μBox3 (continuous_expHarmDensity (T n) m ξ)).bdd_mul
          (measurable_indWeight hM).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (indWeight_nonneg M x)]
            exact indWeight_le_one M x)
      · intro x
        by_cases hx : x ∈ M ∩ H
        · dsimp only
          rw [Set.indicator_of_mem hx]
          have hxM : indWeight M x = 1 := by simp [indWeight, hx.1]
          rw [hxM, one_mul]
          have hxb : b < ⟪ξ, x⟫ := hx.2
          have hexp : Real.exp (T n * δ) ≤ Real.exp (T n * (⟪ξ, x⟫ - m)) := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (hT0 n).le)
            rw [hm, hδ]; linarith
          have hsq : Real.exp (T n * δ) ^ 2 ≤ Real.exp (T n * (⟪ξ, x⟫ - m)) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
          have hpos : 0 ≤ T n ^ 2 * ‖ξ‖ ^ 2 := by positivity
          nlinarith
        · rw [Set.indicator_of_notMem hx]
          exact mul_nonneg (indWeight_nonneg M x) (by positivity)
    have hexp_tend : Tendsto (fun n => Real.exp (T n * δ)) atTop atTop := by
      refine Real.tendsto_exp_atTop.comp (Tendsto.atTop_mul_const hδpos ?_)
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono hlow (hexp_tend.const_mul_atTop hcpos)
  · -- energy in `N` vanishes
    set V : ℝ := (μBox3 L).real Set.univ
    have hup : ∀ n, regionEnergy L N (embH1 L hL (expHarm (T n) m ξ η)
          ((contDiff_expHarm (T n) m ξ η).of_le (by norm_num))) ≤
        V * (T n ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(T n * δ)) ^ 2) := by
      intro n
      rw [regionEnergy_expHarm hL N (T n) m hn ho]
      have hconst : ∫ _x : R3, T n ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(T n * δ)) ^ 2 ∂(μBox3 L) =
          V * (T n ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(T n * δ)) ^ 2) := by
        rw [integral_const, smul_eq_mul]
      rw [← hconst]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
        mul_nonneg (indWeight_nonneg N x) (by positivity)) (integrable_const _)
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ N
      · have hxN : indWeight N x = 1 := by simp [indWeight, hx]
        simp only [hxN, one_mul]
        have hxa : ⟪ξ, x⟫ ≤ a := hN hx
        have hexp : Real.exp (T n * (⟪ξ, x⟫ - m)) ≤ Real.exp (-(T n * δ)) := by
          refine Real.exp_le_exp.mpr ?_
          have : T n * (⟪ξ, x⟫ - m) ≤ T n * (-δ) :=
            mul_le_mul_of_nonneg_left (by rw [hm, hδ]; linarith) (hT0 n).le
          linarith
        have hsq : Real.exp (T n * (⟪ξ, x⟫ - m)) ^ 2 ≤ Real.exp (-(T n * δ)) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
        have hpos : 0 ≤ T n ^ 2 * ‖ξ‖ ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left hsq hpos
      · have hxN : indWeight N x = 0 := by simp [indWeight, hx]
        simp only [hxN, zero_mul]
        positivity
    have hlim : Tendsto (fun n => V * (T n ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(T n * δ)) ^ 2))
        atTop (𝓝 0) := by
      have hs : Tendsto (fun n => 2 * δ * T n) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds)
      have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hs
      have h1 := (h0.const_mul (V * ‖ξ‖ ^ 2 / (2 * δ) ^ 2))
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply]
      have hexp2 : Real.exp (-(T n * δ)) ^ 2 = Real.exp (-(2 * δ * T n)) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [hexp2]
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => regionEnergy_nonneg L N _) hup

end Localized

end MathlibExt.Analysis.Scattering.LocalizedPotentials3D
