/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
public import MathlibExt.Analysis.Scattering.RoughCalderonInvisibility3D
public import MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D

/-!
# Below-One-Derivative 3D Rough Calderón Fractional Visibility & Exact Phase-Diagram Cutoff

This module formalizes the positive visibility half (`Item a`) of the 3D rough Calderón cutoff
architecture (`arXiv:2612.17170v3`), complementing `RoughCalderonInvisibility3D` (`Item b`):

1. **Mollified Pre-Liouville Substitution (`Section 1`, Definition 2.2 & Proposition 2.3):**
   - `preLiouvilleA`, `preLiouvilleR`, `preLiouvilleG`, `preLiouvilleV`: exact pre-Liouville
     coefficients `a = γ e^{-2 H} = e^{2(h - H)}`, `G = a ∇H`, `V = a |∇H|²`.
   - `expMulPosH1`, `expMulNegH1`: mutually inverse `H¹(Q_L)` multiplication operators `e^{±H}`
     preserving `H¹₀(Q_L)` and preserving smooth boundary traces whenever `VanishesBoxBdryR L H`.
   - `preLiouvilleBilin_eq_h1ScalarBilin_2_3` & `preLiouville_transformed_pde_2_3`: exact weak
     `H¹(Q_L)` identity `B_H(v, w) = ∫_{Q_L} γ ∇(e^{-H} v) · ∇(e^{-H} w)` (`(2.3)`).
   - `preLiouville_dtn_cross_orthogonality_2_4`: exact trace-level cross-orthogonality
     `(B_{γ₁, H₁} - B_{γ₂, H₂})(v₁, v₂) = (Λ_{γ₁} - Λ_{γ₂})(g₁, g₂)` (`(2.4)`), vanishing whenever
     `weakScalarDtNPairing` of `γ₁` and `γ₂` agree.
   - `laplacianR3_mul_of_harmonic` & `preLiouvilleBilin_diff_harmonic_2_5`: exact harmonic product
     identity `2 ∇E₁ · ∇E₂ = Δ(E₁ E₂)` and weak distributional pairing `(2.5)` for arbitrary
     bounded measurable conductivities `γ₁, γ₂` with zero differentiability assumptions.
2. **Weighted Drift Limit & Uniqueness (`Section 2`, §4.1):**
   - `weighted_drift_test_limit_4_1`: dominated-convergence + `H¹` limit
     `∫ e^{S_k} ∇D_k · ∇φ → ∫ e^S ∇D · ∇φ` (`(4.1)`).
   - `weighted_drift_uniqueness_H10_4_1` & `conductivities_ae_eq_of_half_log_weighted_drift_4_1`:
     testing `D = h₁ - h₂ ∈ H¹₀(Q_L)` against `C²_0(Q_L)`, density (`H10Box3_closed_prop`),
     uniform ellipticity of `e^{h₁ + h₂}`, and Poincaré coercivity force `D = 0` and `γ₁ =ᵐ γ₂`.
3. **Below-One-Derivative 3D Fractional Visibility & `C^{0,α}` Mollified Rates (`Section 3`,
   Theorem 1.3 & Proposition 3.5):**
   - Non-vacuous below-first-order parameter regime `0 < s < 1`, `2 < p`, `s - 3 / p > √3 - 1`
     with concrete rational witness `(s, p) = (9 / 10, 30)` and intermediate Hölder exponent
     `α ∈ (√3 - 1, 1)`.
   - Quantitative `mollify3D` approximation rates `O(ε^α)`, `O(ε^{α - 1})`, `O(ε^{α - 2})` on the
     `C^{0,α}` half-logarithms `h₁, h₂` and `e^{2 r_ε} - 1 = O(ε^α)` residual decay, plus
     end-to-end below-first-order uniqueness wiring `Proposition 3.5` into `§4.1`.
4. **Exact 3D `(1/p, s)` Phase-Diagram Cutoff Audit (`Section 4`, Appendix B.3–B.5):**
   - `theorem1_3_below_first_order_nonempty_iff_p_gt_225_div_82`: exact rational cutoff
     `p > 225 / 82` (`1 / p < 82 / 225`) for non-emptiness of `s < 1` in `(1.7) ∪ (1.8)`.
   - `holder_endpoint_tendsto_half`: `C^{0, 1/2}` endpoint limit as `1 / p → 0⁺`.
   - `undecided_gap_strict_across_all_p`: strict separation `2 / p < S_B3(1 / p) < 1` across every
     `2 < p < ∞` (`0 < 1 / p < 1 / 2`), certifying that `s p = 2` (`0 < s < 1`) and `s = 1 / 2`
     (`4 ≤ p < ∞`) lie strictly inside the undecided strip `2 / p ≤ s ≤ S(1 / p)`.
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
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D
  (contDiff_mollify3D_two abs_fderiv_mollify3D_le_holder abs_fderiv2_mollify3D_diag_le_holder)
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
  (h1GradLp_norm_le mulSmoothJet4 mulSmoothH1 mulSmoothH1_coeFn mulSmoothH1_mem_H10Box3)
open MathlibExt.Analysis.Scattering.RoughCalderonInvisibility3D

namespace MathlibExt.Analysis.Scattering.RoughCalderonFractionalVisibility3D

/-! ## Section 1: Mollified Pre-Liouville Substitution (Definition 2.2 & Proposition 2.3) -/

/-- Pre-Liouville principal weight `a(x) := γ(x) e^{-2 H(x)}` (`Definition 2.2`). -/
noncomputable def preLiouvilleA (γ H : R3 → ℝ) (x : R3) : ℝ :=
  γ x * Real.exp (-2 * H x)

/-- Pre-Liouville half-logarithm residual `r(x) := h(x) - H(x)` (`Definition 2.2`). -/
def preLiouvilleR (h H : R3 → ℝ) (x : R3) : ℝ :=
  h x - H x

/-- When `γ(x) = e^{2 h(x)}`, `preLiouvilleA γ H x = e^{2 (h(x) - H(x))}`. -/
theorem preLiouvilleA_eq_exp_two_R {γ h H : R3 → ℝ} {x : R3}
    (hγ : γ x = Real.exp (2 * h x)) :
    preLiouvilleA γ H x = Real.exp (2 * preLiouvilleR h H x) := by
  unfold preLiouvilleA preLiouvilleR
  rw [hγ, ← Real.exp_add]
  congr 1; ring

/-- Pre-Liouville drift vector `G_j(x) := a(x) ∂_j H(x)` (`Definition 2.2`). -/
noncomputable def preLiouvilleG (γ H : R3 → ℝ) (x : R3) (j : Fin 3) : ℝ :=
  preLiouvilleA γ H x * gradVec H x j

/-- Pre-Liouville effective zero-order weight `V(x) := a(x) |∇H(x)|²` (`Definition 2.2`). -/
noncomputable def preLiouvilleV (γ H : R3 → ℝ) (x : R3) : ℝ :=
  preLiouvilleA γ H x * ∑ j : Fin 3, (gradVec H x j) ^ 2

/-- Pointwise algebraic identity underlying `(2.3)`: expanding
`γ ∇(e^{-H} v) · ∇(e^{-H} w) = a (∇v · ∇w) - G · (v ∇w + w ∇v) + V (v w)`. -/
theorem preLiouville_pointwise_chain_id (γ_x H_x v_val w_val : ℝ)
    (gv gw gH : Fin 3 → ℝ) :
    γ_x * (∑ j : Fin 3,
      (Real.exp (-H_x) * gv j + v_val * (-Real.exp (-H_x) * gH j)) *
        (Real.exp (-H_x) * gw j + w_val * (-Real.exp (-H_x) * gH j))) =
    (γ_x * Real.exp (-2 * H_x)) * (∑ j : Fin 3, gv j * gw j) -
      (∑ j : Fin 3, ((γ_x * Real.exp (-2 * H_x)) * gH j) *
        (v_val * gw j + w_val * gv j)) +
      ((γ_x * Real.exp (-2 * H_x)) * ∑ j : Fin 3, (gH j) ^ 2) * (v_val * w_val) := by
  have hexp : Real.exp (-H_x) * Real.exp (-H_x) = Real.exp (-2 * H_x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hterm : ∀ j : Fin 3,
      γ_x * ((Real.exp (-H_x) * gv j + v_val * (-Real.exp (-H_x) * gH j)) *
        (Real.exp (-H_x) * gw j + w_val * (-Real.exp (-H_x) * gH j))) =
      (γ_x * Real.exp (-2 * H_x)) * (gv j * gw j) -
        ((γ_x * Real.exp (-2 * H_x)) * gH j) * (v_val * gw j + w_val * gv j) +
        ((γ_x * Real.exp (-2 * H_x)) * (gH j) ^ 2) * (v_val * w_val) := fun j => by
    calc γ_x * ((Real.exp (-H_x) * gv j + v_val * (-Real.exp (-H_x) * gH j)) *
            (Real.exp (-H_x) * gw j + w_val * (-Real.exp (-H_x) * gH j)))
        = γ_x * (Real.exp (-H_x) * Real.exp (-H_x)) *
            ((gv j - v_val * gH j) * (gw j - w_val * gH j)) := by ring
      _ = (γ_x * Real.exp (-2 * H_x)) *
            ((gv j - v_val * gH j) * (gw j - w_val * gH j)) := by rw [hexp, mul_assoc]
      _ = (γ_x * Real.exp (-2 * H_x)) * (gv j * gw j) -
            ((γ_x * Real.exp (-2 * H_x)) * gH j) * (v_val * gw j + w_val * gv j) +
            ((γ_x * Real.exp (-2 * H_x)) * (gH j) ^ 2) * (v_val * w_val) := by ring
  simp only [Fin.sum_univ_three]
  have h0 := hterm 0
  have h1 := hterm 1
  have h2 := hterm 2
  linarith only [h0, h1, h2]

/-- Weak `H¹(Q_L)` pre-Liouville bilinear form `B_{γ, H}(v, w)` (`Proposition 2.3`, `(2.3)`). -/
noncomputable def preLiouvilleBilin (L : ℝ) (γ H : R3 → ℝ) (v w : H1Box3 L) : ℝ :=
  ∫ x, (preLiouvilleA γ H x *
      (∑ j : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) *
        ((w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) -
    (∑ j : Fin 3, preLiouvilleG γ H x j *
      (((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
          ((w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) +
        ((w.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
          ((v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) +
    preLiouvilleV γ H x *
      (((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
        ((w.1 x : EuclideanSpace ℝ (Fin 4)) 0))) ∂(μBox3 L)

theorem preLiouvilleBilin_symm (L : ℝ) (γ H : R3 → ℝ) (v w : H1Box3 L) :
    preLiouvilleBilin L γ H v w = preLiouvilleBilin L γ H w v := by
  unfold preLiouvilleBilin
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hs1 : (∑ j : Fin 3, ((v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) *
      ((w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) =
      ∑ j : Fin 3, ((w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) *
        ((v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hs2 : (∑ j : Fin 3, preLiouvilleG γ H x j *
      (((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
          ((w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) +
        ((w.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
          ((v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) =
      ∑ j : Fin 3, preLiouvilleG γ H x j *
        (((w.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
            ((v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) +
          ((v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
            ((w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hs1, hs2]; ring

/-- Bounded `H¹(Q_L)` multiplication operator `u ↦ e^H u` for `H ∈ C²(ℝ³)`. -/
noncomputable def expMulPosH1 (L : ℝ) (hL : 0 < L) (H : R3 → ℝ) (hH : ContDiff ℝ 2 H) :
    H1Box3 L →L[ℝ] H1Box3 L :=
  mulSmoothH1 L hL (fun x => Real.exp (H x)) (Real.contDiff_exp.comp hH)

/-- Bounded `H¹(Q_L)` multiplication operator `v ↦ e^{-H} v` for `H ∈ C²(ℝ³)`. -/
noncomputable def expMulNegH1 (L : ℝ) (hL : 0 < L) (H : R3 → ℝ) (hH : ContDiff ℝ 2 H) :
    H1Box3 L →L[ℝ] H1Box3 L :=
  mulSmoothH1 L hL (fun x => Real.exp (-H x)) (Real.contDiff_exp.comp hH.neg)

private lemma gradVec_exp_pos {H : R3 → ℝ} (hH : ContDiff ℝ 2 H) (x : R3) (j : Fin 3) :
    gradVec (fun z => Real.exp (H z)) x j = Real.exp (H x) * gradVec H x j := by
  unfold gradVec
  have hfd : HasFDerivAt (fun z => Real.exp (H z))
      (Real.exp (H x) • fderiv ℝ H x) x :=
    (Real.hasDerivAt_exp (H x)).comp_hasFDerivAt x ((hH.differentiable (by norm_num) x).hasFDerivAt)
  rw [hfd.fderiv]
  simp [smul_eq_mul]

private lemma gradVec_exp_neg {H : R3 → ℝ} (hH : ContDiff ℝ 2 H) (x : R3) (j : Fin 3) :
    gradVec (fun z => Real.exp (-H z)) x j = -Real.exp (-H x) * gradVec H x j := by
  unfold gradVec
  have hneg : HasFDerivAt (fun z => -H z) (-fderiv ℝ H x) x :=
    ((hH.differentiable (by norm_num) x).hasFDerivAt).neg
  have hfd := HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (-H x)) hneg
  change (fderiv ℝ (Real.exp ∘ fun z => -H z) x) (EuclideanSpace.single j 1) = _
  rw [hfd.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul]
  ring

/-- `e^{-H}` is the left inverse of `e^H` on `H1Box3 L`. -/
theorem expMulNeg_expMulPos_id {L : ℝ} (hL : 0 < L) {H : R3 → ℝ} (hH : ContDiff ℝ 2 H)
    (u : H1Box3 L) :
    expMulNegH1 L hL H hH (expMulPosH1 L hL H hH u) = u := by
  unfold expMulNegH1 expMulPosH1
  apply Subtype.ext; apply Lp.ext
  filter_upwards [mulSmoothH1_coeFn L hL (fun x => Real.exp (-H x))
      (Real.contDiff_exp.comp hH.neg)
      (mulSmoothH1 L hL (fun x => Real.exp (H x)) (Real.contDiff_exp.comp hH) u),
    mulSmoothH1_coeFn L hL (fun x => Real.exp (H x)) (Real.contDiff_exp.comp hH) u]
    with x h1 h2
  rw [h1, h2]
  have hexp_inv : Real.exp (-H x) * Real.exp (H x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  ext idx; refine Fin.cases ?_ (fun j => ?_) idx
  · dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_zero]
    rw [← mul_assoc, hexp_inv, one_mul]
  · dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero]
    rw [gradVec_exp_pos hH x j, gradVec_exp_neg hH x j]
    calc Real.exp (-H x) *
            (Real.exp (H x) * (u.1 x j.succ) + (u.1 x 0) * (Real.exp (H x) * gradVec H x j)) +
          (Real.exp (H x) * (u.1 x 0)) * (-Real.exp (-H x) * gradVec H x j)
        = (Real.exp (-H x) * Real.exp (H x)) * (u.1 x j.succ) := by ring
      _ = u.1 x j.succ := by rw [hexp_inv, one_mul]

/-- `e^H` is the left inverse of `e^{-H}` on `H1Box3 L`. -/
theorem expMulPos_expMulNeg_id {L : ℝ} (hL : 0 < L) {H : R3 → ℝ} (hH : ContDiff ℝ 2 H)
    (v : H1Box3 L) :
    expMulPosH1 L hL H hH (expMulNegH1 L hL H hH v) = v := by
  unfold expMulPosH1 expMulNegH1
  apply Subtype.ext; apply Lp.ext
  filter_upwards [mulSmoothH1_coeFn L hL (fun x => Real.exp (H x)) (Real.contDiff_exp.comp hH)
      (mulSmoothH1 L hL (fun x => Real.exp (-H x)) (Real.contDiff_exp.comp hH.neg) v),
    mulSmoothH1_coeFn L hL (fun x => Real.exp (-H x)) (Real.contDiff_exp.comp hH.neg) v]
    with x h1 h2
  rw [h1, h2]
  have hexp_inv : Real.exp (H x) * Real.exp (-H x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ext idx; refine Fin.cases ?_ (fun j => ?_) idx
  · dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_zero]
    rw [← mul_assoc, hexp_inv, one_mul]
  · dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero]
    rw [gradVec_exp_pos hH x j, gradVec_exp_neg hH x j]
    calc Real.exp (H x) *
            (Real.exp (-H x) * (v.1 x j.succ) + (v.1 x 0) * (-Real.exp (-H x) * gradVec H x j)) +
          (Real.exp (-H x) * (v.1 x 0)) * (Real.exp (H x) * gradVec H x j)
        = (Real.exp (H x) * Real.exp (-H x)) * (v.1 x j.succ) := by ring
      _ = v.1 x j.succ := by rw [hexp_inv, one_mul]

private lemma mulSmoothH1_embH1_local {L : ℝ} (hL : 0 < L) {ψ E : R3 → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hE : ContDiff ℝ 2 E) :
    mulSmoothH1 L hL ψ hψ (embH1 L hL E (hE.of_le (by norm_num))) =
      embH1 L hL (fun x => ψ x * E x) ((hψ.mul hE).of_le (by norm_num)) := by
  have hψE1 : ContDiff ℝ 1 (fun x => ψ x * E x) := (hψ.mul hE).of_le (by norm_num)
  have hE1 : ContDiff ℝ 1 E := hE.of_le (by norm_num)
  apply Subtype.ext; apply Lp.ext
  filter_upwards [mulSmoothH1_coeFn L hL ψ hψ (embH1 L hL E hE1),
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hE1)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hψE1)).coeFn_toLp] with x h1 h2 h3
  rw [h1]
  change mulSmoothJet4 ψ x
    (((memLp_two_μBox3_of_continuous L (continuous_jet4 hE1)).toLp (jet4 E)) x) =
    ((memLp_two_μBox3_of_continuous L (continuous_jet4 hψE1)).toLp
      (jet4 (fun z => ψ z * E z))) x
  rw [h2, h3]
  ext idx; refine Fin.cases (by simp [mulSmoothJet4, jet4]) (fun j => ?_) idx
  have hpg : gradVec (fun z => ψ z * E z) x j = ψ x * gradVec E x j + E x * gradVec ψ x j := by
    unfold gradVec
    have hfd := ((hψ.differentiable (by norm_num) x).hasFDerivAt.mul
      (hE.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have hfun : (fun z => ψ z * E z) = ψ * E := rfl
    rw [hfun, hfd]; simp [smul_eq_mul]
  simp only [mulSmoothJet4, jet4, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ, hpg]

/-- When `H` vanishes on `∂Q_L`, `e^H` preserves the boundary trace of every `C²` voltage `E`. -/
theorem expMulPos_sub_self_mem_H10_of_embH1 {L : ℝ} (hL : 0 < L)
    {H E : R3 → ℝ} (hH : ContDiff ℝ 2 H) (hH_bdry : VanishesBoxBdryR L H)
    (hE : ContDiff ℝ 2 E) :
    expMulPosH1 L hL H hH (embH1 L hL E (hE.of_le (by norm_num))) -
      embH1 L hL E (hE.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold expMulPosH1
  have hexp : ContDiff ℝ 2 (fun x => Real.exp (H x)) := Real.contDiff_exp.comp hH
  rw [mulSmoothH1_embH1_local hL hexp hE,
    ← embH1_sub hL ((hexp.mul hE).of_le (by norm_num)) (hE.of_le (by norm_num))]
  refine embH1_mem_H10Box3 hL ((hexp.mul hE).sub hE) fun j y hy => ?_
  obtain ⟨hp, hn⟩ := hH_bdry j y hy
  exact ⟨by dsimp only; rw [hp, Real.exp_zero, one_mul, sub_self],
    by dsimp only; rw [hn, Real.exp_zero, one_mul, sub_self]⟩

/-- When `H` vanishes on `∂Q_L`, `e^{-H}` preserves the boundary trace of every `C²` voltage `E`. -/
theorem expMulNeg_sub_self_mem_H10_of_embH1 {L : ℝ} (hL : 0 < L)
    {H E : R3 → ℝ} (hH : ContDiff ℝ 2 H) (hH_bdry : VanishesBoxBdryR L H)
    (hE : ContDiff ℝ 2 E) :
    expMulNegH1 L hL H hH (embH1 L hL E (hE.of_le (by norm_num))) -
      embH1 L hL E (hE.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold expMulNegH1
  have hexp : ContDiff ℝ 2 (fun x => Real.exp (-H x)) := Real.contDiff_exp.comp hH.neg
  rw [mulSmoothH1_embH1_local hL hexp hE,
    ← embH1_sub hL ((hexp.mul hE).of_le (by norm_num)) (hE.of_le (by norm_num))]
  refine embH1_mem_H10Box3 hL ((hexp.mul hE).sub hE) fun j y hy => ?_
  obtain ⟨hp, hn⟩ := hH_bdry j y hy
  exact ⟨by dsimp only; rw [hp, neg_zero, Real.exp_zero, one_mul, sub_self],
    by dsimp only; rw [hn, neg_zero, Real.exp_zero, one_mul, sub_self]⟩

/-- **Exact Weak `H¹(Q_L)` Pre-Liouville Bilinear Identity (`Proposition 2.3`, `(2.3)`):**
For ANY scalar weight `γ : R3 → ℝ`, ANY `H ∈ C²(ℝ³)`, and ANY `v, w ∈ H1Box3 L`,
`h1ScalarBilin L γ (e^{-H} v) (e^{-H} w) = preLiouvilleBilin L γ H v w`. -/
theorem preLiouvilleBilin_eq_h1ScalarBilin_2_3 {L : ℝ} (hL : 0 < L) (γ : R3 → ℝ)
    {H : R3 → ℝ} (hH : ContDiff ℝ 2 H) (v w : H1Box3 L) :
    h1ScalarBilin L γ (expMulNegH1 L hL H hH v) (expMulNegH1 L hL H hH w) =
      preLiouvilleBilin L γ H v w := by
  unfold h1ScalarBilin preLiouvilleBilin expMulNegH1
  refine integral_congr_ae ?_
  filter_upwards [mulSmoothH1_coeFn L hL (fun x => Real.exp (-H x))
      (Real.contDiff_exp.comp hH.neg) v,
    mulSmoothH1_coeFn L hL (fun x => Real.exp (-H x))
      (Real.contDiff_exp.comp hH.neg) w] with x hv hw
  dsimp only [preLiouvilleA, preLiouvilleG, preLiouvilleV]
  rw [hv, hw]
  have hsum : (∑ i : Fin 3,
      (mulSmoothJet4 (fun z => Real.exp (-H z)) x (v.1 x) i.succ) *
        (mulSmoothJet4 (fun z => Real.exp (-H z)) x (w.1 x) i.succ)) =
      ∑ j : Fin 3,
        (Real.exp (-H x) * (v.1 x j.succ) + (v.1 x 0) * (-Real.exp (-H x) * gradVec H x j)) *
          (Real.exp (-H x) * (w.1 x j.succ) +
            (w.1 x 0) * (-Real.exp (-H x) * gradVec H x j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ]
    rw [gradVec_exp_neg hH x j]
  rw [hsum]
  exact preLiouville_pointwise_chain_id (γ x) (H x) (v.1 x 0) (w.1 x 0)
    (fun j => v.1 x j.succ) (fun j => w.1 x j.succ) (gradVec H x)

/-- **Transformed Pre-Liouville Weak Equation (`Proposition 2.3`):**
If `u = weakScalarDirichletLift hL hc_min hγ g`, then `v := e^H u` satisfies
`preLiouvilleBilin L γ H v φ = 0` for EVERY `φ ∈ H10Box3 L hL`. -/
theorem preLiouville_transformed_pde_2_3 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    {H : R3 → ℝ} (hH : ContDiff ℝ 2 H) (g : H1Box3 L)
    {φ : H1Box3 L} (hφ : φ ∈ H10Box3 L hL) :
    preLiouvilleBilin L γ H
      (expMulPosH1 L hL H hH (weakScalarDirichletLift hL hc_min hγ g)) φ = 0 := by
  rw [← preLiouvilleBilin_eq_h1ScalarBilin_2_3 hL γ hH,
    expMulNeg_expMulPos_id hL hH]
  exact weakScalarDirichletLift_harmonic hL hc_min hγ g _
    (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_exp.comp hH.neg) hφ)

/-- **Exact Pre-Liouville DtN Cross-Difference & Cross-Orthogonality (`Proposition 2.3`, `(2.4)`):**
For ANY two measurable elliptic conductivities `γ₁, γ₂`, ANY `H₁, H₂ ∈ C²(ℝ³)` vanishing on `∂Q_L`,
and ANY `C²` boundary traces `E₁, E₂`, let `uₖ = weakScalarDirichletLift γₖ Eₖ` and
`vₖ = e^{Hₖ} uₖ`. Then:
`B_{γ₁, H₁}(v₁, v₂) - B_{γ₂, H₂}(v₁, v₂) = Λ_{γ₁}(E₁, E₂) - Λ_{γ₂}(E₁, E₂)`.
In particular, equal DtN pairings force `(B_{γ₁, H₁} - B_{γ₂, H₂})(v₁, v₂) = 0` (`(2.4)`)! -/
theorem preLiouville_dtn_cross_diff_2_4 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : IsMeasurableElliptic L c_min C_max γ₁)
    (hγ₂ : IsMeasurableElliptic L c_min C_max γ₂)
    {H₁ H₂ E₁ E₂ : R3 → ℝ}
    (hH₁ : ContDiff ℝ 2 H₁) (hH₁_bdry : VanishesBoxBdryR L H₁)
    (hH₂ : ContDiff ℝ 2 H₂) (hH₂_bdry : VanishesBoxBdryR L H₂)
    (hE₁ : ContDiff ℝ 2 E₁) (hE₂ : ContDiff ℝ 2 E₂) :
    let g₁ := embH1 L hL E₁ (hE₁.of_le (by norm_num))
    let g₂ := embH1 L hL E₂ (hE₂.of_le (by norm_num))
    let v₁ := expMulPosH1 L hL H₁ hH₁ (weakScalarDirichletLift hL hc_min hγ₁ g₁)
    let v₂ := expMulPosH1 L hL H₂ hH₂ (weakScalarDirichletLift hL hc_min hγ₂ g₂)
    preLiouvilleBilin L γ₁ H₁ v₁ v₂ - preLiouvilleBilin L γ₂ H₂ v₁ v₂ =
      weakScalarDtNPairing hL hc_min hγ₁ g₁ g₂ -
        weakScalarDtNPairing hL hc_min hγ₂ g₁ g₂ := by
  intro g₁ g₂ v₁ v₂
  set u₁ := weakScalarDirichletLift hL hc_min hγ₁ g₁
  set u₂ := weakScalarDirichletLift hL hc_min hγ₂ g₂
  have hv₁_tr : v₁ - g₁ ∈ H10Box3 L hL := by
    have hsplit : v₁ - g₁ = expMulPosH1 L hL H₁ hH₁ (u₁ - g₁) +
        (expMulPosH1 L hL H₁ hH₁ g₁ - g₁) := by
      dsimp only [v₁]; rw [map_sub]; abel
    rw [hsplit]
    exact (H10Box3 L hL).add_mem
      (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_exp.comp hH₁)
        (weakScalarDirichletLift_sub_mem hL hc_min hγ₁ g₁))
      (expMulPos_sub_self_mem_H10_of_embH1 hL hH₁ hH₁_bdry hE₁)
  have hv₂_tr : v₂ - g₂ ∈ H10Box3 L hL := by
    have hsplit : v₂ - g₂ = expMulPosH1 L hL H₂ hH₂ (u₂ - g₂) +
        (expMulPosH1 L hL H₂ hH₂ g₂ - g₂) := by
      dsimp only [v₂]; rw [map_sub]; abel
    rw [hsplit]
    exact (H10Box3 L hL).add_mem
      (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_exp.comp hH₂)
        (weakScalarDirichletLift_sub_mem hL hc_min hγ₂ g₂))
      (expMulPos_sub_self_mem_H10_of_embH1 hL hH₂ hH₂_bdry hE₂)
  have hB1 : preLiouvilleBilin L γ₁ H₁ v₁ v₂ =
      weakScalarDtNPairing hL hc_min hγ₁ g₁ g₂ := by
    rw [← preLiouvilleBilin_eq_h1ScalarBilin_2_3 hL γ₁ hH₁,
      expMulNeg_expMulPos_id hL hH₁]
    have htr2 : expMulNegH1 L hL H₁ hH₁ v₂ - g₂ ∈ H10Box3 L hL := by
      have hsplit : expMulNegH1 L hL H₁ hH₁ v₂ - g₂ =
          expMulNegH1 L hL H₁ hH₁ (v₂ - g₂) +
            (expMulNegH1 L hL H₁ hH₁ g₂ - g₂) := by
        rw [map_sub]; abel
      rw [hsplit]
      exact (H10Box3 L hL).add_mem
        (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_exp.comp hH₁.neg) hv₂_tr)
        (expMulNeg_sub_self_mem_H10_of_embH1 hL hH₁ hH₁_bdry hE₂)
    have hadd : expMulNegH1 L hL H₁ hH₁ v₂ =
        g₂ + (expMulNegH1 L hL H₁ hH₁ v₂ - g₂) := by abel
    rw [hadd, h1ScalarBilin_add_right hL hc_min hγ₁,
      weakScalarDirichletLift_harmonic hL hc_min hγ₁ g₁ _ htr2, add_zero]
    rfl
  have hB2 : preLiouvilleBilin L γ₂ H₂ v₁ v₂ =
      weakScalarDtNPairing hL hc_min hγ₂ g₁ g₂ := by
    rw [preLiouvilleBilin_symm, ← preLiouvilleBilin_eq_h1ScalarBilin_2_3 hL γ₂ hH₂,
      expMulNeg_expMulPos_id hL hH₂]
    have htr1 : expMulNegH1 L hL H₂ hH₂ v₁ - g₁ ∈ H10Box3 L hL := by
      have hsplit : expMulNegH1 L hL H₂ hH₂ v₁ - g₁ =
          expMulNegH1 L hL H₂ hH₂ (v₁ - g₁) +
            (expMulNegH1 L hL H₂ hH₂ g₁ - g₁) := by
        rw [map_sub]; abel
      rw [hsplit]
      exact (H10Box3 L hL).add_mem
        (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_exp.comp hH₂.neg) hv₁_tr)
        (expMulNeg_sub_self_mem_H10_of_embH1 hL hH₂ hH₂_bdry hE₁)
    have hadd : expMulNegH1 L hL H₂ hH₂ v₁ =
        g₁ + (expMulNegH1 L hL H₂ hH₂ v₁ - g₁) := by abel
    rw [hadd, h1ScalarBilin_add_right hL hc_min hγ₂,
      weakScalarDirichletLift_harmonic hL hc_min hγ₂ g₂ _ htr1, add_zero]
    exact weakScalarDtNPairing_symm hL hc_min hγ₂ g₂ g₁
  rw [hB1, hB2]

theorem preLiouville_dtn_cross_orthogonality_2_4 {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : IsMeasurableElliptic L c_min C_max γ₁)
    (hγ₂ : IsMeasurableElliptic L c_min C_max γ₂)
    {H₁ H₂ E₁ E₂ : R3 → ℝ}
    (hH₁ : ContDiff ℝ 2 H₁) (hH₁_bdry : VanishesBoxBdryR L H₁)
    (hH₂ : ContDiff ℝ 2 H₂) (hH₂_bdry : VanishesBoxBdryR L H₂)
    (hE₁ : ContDiff ℝ 2 E₁) (hE₂ : ContDiff ℝ 2 E₂)
    (hdtn_eq : weakScalarDtNPairing hL hc_min hγ₁
        (embH1 L hL E₁ (hE₁.of_le (by norm_num)))
        (embH1 L hL E₂ (hE₂.of_le (by norm_num))) =
      weakScalarDtNPairing hL hc_min hγ₂
        (embH1 L hL E₁ (hE₁.of_le (by norm_num)))
        (embH1 L hL E₂ (hE₂.of_le (by norm_num)))) :
    let g₁ := embH1 L hL E₁ (hE₁.of_le (by norm_num))
    let g₂ := embH1 L hL E₂ (hE₂.of_le (by norm_num))
    let v₁ := expMulPosH1 L hL H₁ hH₁ (weakScalarDirichletLift hL hc_min hγ₁ g₁)
    let v₂ := expMulPosH1 L hL H₂ hH₂ (weakScalarDirichletLift hL hc_min hγ₂ g₂)
    preLiouvilleBilin L γ₁ H₁ v₁ v₂ = preLiouvilleBilin L γ₂ H₂ v₁ v₂ := by
  intro g₁ g₂ v₁ v₂
  have hdiff := preLiouville_dtn_cross_diff_2_4 hL hc_min hγ₁ hγ₂
    hH₁ hH₁_bdry hH₂ hH₂_bdry hE₁ hE₂
  dsimp only at hdiff
  rw [hdtn_eq, sub_self] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Classical 3D Euclidean coordinate Laplacian `ΔF(x) = ∑_{j=0}^2 ∂_j (∂_j F)(x)`. -/
noncomputable def laplacianR3 (F : R3 → ℝ) (x : R3) : ℝ :=
  ∑ j : Fin 3, fderiv ℝ (fun u => gradVec F u j) x (EuclideanSpace.single j (1 : ℝ))

/-- Exact product rule for `gradVec`: `∂_j (E₁ E₂) = E₁ ∂_j E₂ + E₂ ∂_j E₁`. -/
lemma gradVec_mul_R3 {E₁ E₂ : R3 → ℝ} (hE₁ : ContDiff ℝ 1 E₁) (hE₂ : ContDiff ℝ 1 E₂)
    (x : R3) (j : Fin 3) :
    gradVec (fun z => E₁ z * E₂ z) x j =
      E₁ x * gradVec E₂ x j + E₂ x * gradVec E₁ x j := by
  unfold gradVec
  have hfd : HasFDerivAt (fun z => E₁ z * E₂ z)
      (E₁ x • fderiv ℝ E₂ x + E₂ x • fderiv ℝ E₁ x) x :=
    ((hE₁.differentiable one_ne_zero x).hasFDerivAt).mul
      ((hE₂.differentiable one_ne_zero x).hasFDerivAt)
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- Exact product rule for `laplacianR3`:
`Δ(E₁ E₂) = E₁ ΔE₂ + E₂ ΔE₁ + 2 (∇E₁ · ∇E₂)`. -/
theorem laplacianR3_mul {E₁ E₂ : R3 → ℝ} (hE₁ : ContDiff ℝ 2 E₁) (hE₂ : ContDiff ℝ 2 E₂)
    (x : R3) :
    laplacianR3 (fun z => E₁ z * E₂ z) x =
      E₁ x * laplacianR3 E₂ x + E₂ x * laplacianR3 E₁ x +
        2 * ∑ j : Fin 3, gradVec E₁ x j * gradVec E₂ x j := by
  unfold laplacianR3
  have hE₁_1 : ContDiff ℝ 1 E₁ := hE₁.of_le (by norm_num)
  have hE₂_1 : ContDiff ℝ 1 E₂ := hE₂.of_le (by norm_num)
  have hg1_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun u => gradVec E₁ u j) x := fun j => by
    unfold gradVec
    have hc1 : ContDiff ℝ 1 (fun u => fderiv ℝ E₁ u (EuclideanSpace.single j (1 : ℝ))) :=
      ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
        (show ContDiff ℝ (1 + 1) E₁ from hE₁)).2.2 (EuclideanSpace.single j (1 : ℝ))
    exact hc1.differentiable one_ne_zero x
  have hg2_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun u => gradVec E₂ u j) x := fun j => by
    unfold gradVec
    have hc1 : ContDiff ℝ 1 (fun u => fderiv ℝ E₂ u (EuclideanSpace.single j (1 : ℝ))) :=
      ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
        (show ContDiff ℝ (1 + 1) E₂ from hE₂)).2.2 (EuclideanSpace.single j (1 : ℝ))
    exact hc1.differentiable one_ne_zero x
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun u => gradVec (fun z => E₁ z * E₂ z) u j) x
        (EuclideanSpace.single j (1 : ℝ)) =
      E₁ x * fderiv ℝ (fun u => gradVec E₂ u j) x (EuclideanSpace.single j (1 : ℝ)) +
        E₂ x * fderiv ℝ (fun u => gradVec E₁ u j) x (EuclideanSpace.single j (1 : ℝ)) +
        2 * (gradVec E₁ x j * gradVec E₂ x j) := fun j => by
    have hrew : (fun u => gradVec (fun z => E₁ z * E₂ z) u j) =
        fun u => E₁ u * gradVec E₂ u j + E₂ u * gradVec E₁ u j :=
      funext fun u => gradVec_mul_R3 hE₁_1 hE₂_1 u j
    rw [hrew]
    have hp1 : HasFDerivAt (fun u => E₁ u * gradVec E₂ u j)
        (E₁ x • fderiv ℝ (fun u => gradVec E₂ u j) x +
          gradVec E₂ x j • fderiv ℝ E₁ x) x :=
      ((hE₁_1.differentiable one_ne_zero x).hasFDerivAt).mul (hg2_diff j).hasFDerivAt
    have hp2 : HasFDerivAt (fun u => E₂ u * gradVec E₁ u j)
        (E₂ x • fderiv ℝ (fun u => gradVec E₁ u j) x +
          gradVec E₁ x j • fderiv ℝ E₂ x) x :=
      ((hE₂_1.differentiable one_ne_zero x).hasFDerivAt).mul (hg1_diff j).hasFDerivAt
    rw [(hp1.fun_add hp2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change E₁ x * _ + gradVec E₂ x j * gradVec E₁ x j +
      (E₂ x * _ + gradVec E₁ x j * gradVec E₂ x j) = _
    ring
  simp only [Fin.sum_univ_three]
  have h0 := hterm 0
  have h1 := hterm 1
  have h2 := hterm 2
  linarith only [h0, h1, h2]

/-- Harmonic product identity `∇E₁ · ∇E₂ = (1 / 2) Δ(E₁ E₂)` whenever `ΔE₁ = ΔE₂ = 0`. -/
theorem laplacianR3_mul_of_harmonic {E₁ E₂ : R3 → ℝ}
    (hE₁ : ContDiff ℝ 2 E₁) (hE₂ : ContDiff ℝ 2 E₂) {x : R3}
    (hΔ₁ : laplacianR3 E₁ x = 0) (hΔ₂ : laplacianR3 E₂ x = 0) :
    (∑ j : Fin 3, gradVec E₁ x j * gradVec E₂ x j) =
      (1 / 2 : ℝ) * laplacianR3 (fun z => E₁ z * E₂ z) x := by
  have hmul := laplacianR3_mul hE₁ hE₂ x
  rw [hΔ₁, hΔ₂, mul_zero, mul_zero, add_zero, zero_add] at hmul
  linarith only [hmul]

/-- **Harmonic Product Distributional Pairing (`Proposition 2.3`, `(2.5)`):**
Evaluated on `C²` harmonic profiles `E₁, E₂` (`ΔE₁ = ΔE₂ = 0` on `Q_L`),
`(B_{γ₁, H₁} - B_{γ₂, H₂})(E₁, E₂)` equals the weak distributional pairing
`∫_{Q_L} ((1/2)(a₁ - a₂) Δ(E₁ E₂) - (G₁ - G₂) · ∇(E₁ E₂) + (V₁ - V₂)(E₁ E₂))` —
requiring **ZERO** differentiability on `γ₁, γ₂`! -/
theorem preLiouvilleBilin_diff_harmonic_2_5 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ H₁ H₂ E₁ E₂ : R3 → ℝ}
    (hγ₁ : IsMeasurableElliptic L c_min C_max γ₁)
    (hγ₂ : IsMeasurableElliptic L c_min C_max γ₂)
    (hH₁ : ContDiff ℝ 2 H₁) (hH₂ : ContDiff ℝ 2 H₂)
    (hE₁ : ContDiff ℝ 2 E₁) (hE₂ : ContDiff ℝ 2 E₂)
    (hΔ₁ : ∀ x ∈ boxSetND b3 L, laplacianR3 E₁ x = 0)
    (hΔ₂ : ∀ x ∈ boxSetND b3 L, laplacianR3 E₂ x = 0) :
    let e₁ := embH1 L hL E₁ (hE₁.of_le (by norm_num))
    let e₂ := embH1 L hL E₂ (hE₂.of_le (by norm_num))
    preLiouvilleBilin L γ₁ H₁ e₁ e₂ - preLiouvilleBilin L γ₂ H₂ e₁ e₂ =
      ∫ x in boxSetND b3 L,
        ((1 / 2 : ℝ) * (preLiouvilleA γ₁ H₁ x - preLiouvilleA γ₂ H₂ x) *
            laplacianR3 (fun z => E₁ z * E₂ z) x -
          (∑ j : Fin 3, (preLiouvilleG γ₁ H₁ x j - preLiouvilleG γ₂ H₂ x j) *
            gradVec (fun z => E₁ z * E₂ z) x j) +
          (preLiouvilleV γ₁ H₁ x - preLiouvilleV γ₂ H₂ x) * (E₁ x * E₂ x)) := by
  intro e₁ e₂
  have hE₁_1 : ContDiff ℝ 1 E₁ := hE₁.of_le (by norm_num)
  have hE₂_1 : ContDiff ℝ 1 E₂ := hE₂.of_le (by norm_num)
  have hint_pl : ∀ (γ H : R3 → ℝ),
      IsMeasurableElliptic L c_min C_max γ → ContDiff ℝ 2 H →
      Integrable (fun x => preLiouvilleA γ H x *
          (∑ j : Fin 3, ((e₁.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) *
            ((e₂.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) -
        (∑ j : Fin 3, preLiouvilleG γ H x j *
          (((e₁.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
              ((e₂.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) +
            ((e₂.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
              ((e₁.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) +
        preLiouvilleV γ H x *
          (((e₁.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
            ((e₂.1 x : EuclideanSpace ℝ (Fin 4)) 0))) (μBox3 L) := by
    intro γ H hγ hH
    set v_neg := expMulNegH1 L hL H hH e₁
    set w_neg := expMulNegH1 L hL H hH e₂
    have hC_pos : 0 < C_max := hc_min.trans_le (isMeasurableElliptic_c_le_C hL hγ)
    have hint_v : Integrable (fun x => ‖v_neg.1 x‖ ^ 2) (μBox3 L) := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v_neg.1 v_neg.1
    have hint_w : Integrable (fun x => ‖w_neg.1 x‖ ^ 2) (μBox3 L) := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) w_neg.1 w_neg.1
    have hdot_meas : AEStronglyMeasurable
        (fun x => ∑ i : Fin 3,
          ((v_neg.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
            ((w_neg.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) (μBox3 L) := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v_neg.1)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable w_neg.1))
    have h1 : Integrable
        (fun x => γ x * ∑ i : Fin 3,
          ((v_neg.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
            ((w_neg.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) (μBox3 L) := by
      refine (((hint_v.add hint_w).const_mul (3 / 2 : ℝ)).const_mul C_max).mono'
        (hγ.1.mul hdot_meas) ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc_min.trans_le (hγ.2 x hx).1)]
      have hcoord : ∀ (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 3), (u i.succ) ^ 2 ≤ ‖u‖ ^ 2 := by
        intro u i; rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun k _ => sq_nonneg ‖u k‖) (Finset.mem_univ i.succ)
      have hdot_le : |∑ i : Fin 3, (v_neg.1 x i.succ) * (w_neg.1 x i.succ)| ≤
          (3 / 2 : ℝ) * (‖v_neg.1 x‖ ^ 2 + ‖w_neg.1 x‖ ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ i : Fin 3, |(v_neg.1 x i.succ) * (w_neg.1 x i.succ)|)
            ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) * (‖v_neg.1 x‖ ^ 2 + ‖w_neg.1 x‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have hv_i : |v_neg.1 x i.succ| ^ 2 ≤ ‖v_neg.1 x‖ ^ 2 := by
                rw [sq_abs]; exact hcoord _ i
              have hw_i : |w_neg.1 x i.succ| ^ 2 ≤ ‖w_neg.1 x‖ ^ 2 := by
                rw [sq_abs]; exact hcoord _ i
              nlinarith [sq_nonneg (|v_neg.1 x i.succ| - |w_neg.1 x i.succ|)]
          _ = (3 / 2 : ℝ) * (‖v_neg.1 x‖ ^ 2 + ‖w_neg.1 x‖ ^ 2) := by simp; ring
      exact mul_le_mul (hγ.2 x hx).2 hdot_le (abs_nonneg _) hC_pos.le
    refine h1.congr ?_
    filter_upwards [mulSmoothH1_coeFn L hL (fun x => Real.exp (-H x))
        (Real.contDiff_exp.comp hH.neg) e₁,
      mulSmoothH1_coeFn L hL (fun x => Real.exp (-H x))
        (Real.contDiff_exp.comp hH.neg) e₂] with x hv hw
    have hsum : (∑ i : Fin 3, (v_neg.1 x i.succ) * (w_neg.1 x i.succ)) =
        ∑ j : Fin 3,
          (Real.exp (-H x) * (e₁.1 x j.succ) +
            (e₁.1 x 0) * (-Real.exp (-H x) * gradVec H x j)) *
            (Real.exp (-H x) * (e₂.1 x j.succ) +
              (e₂.1 x 0) * (-Real.exp (-H x) * gradVec H x j)) := by
      dsimp only [v_neg, w_neg, expMulNegH1]
      rw [hv, hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ]
      rw [gradVec_exp_neg hH x j]
    rw [hsum]
    dsimp only [preLiouvilleA, preLiouvilleG, preLiouvilleV]
    exact preLiouville_pointwise_chain_id (γ x) (H x) (e₁.1 x 0) (e₂.1 x 0)
      (fun j => e₁.1 x j.succ) (fun j => e₂.1 x j.succ) (gradVec H x)
  unfold preLiouvilleBilin
  rw [← integral_sub (hint_pl γ₁ H₁ hγ₁ hH₁) (hint_pl γ₂ H₂ hγ₂ hH₂)]
  change ∫ x, _ ∂(μBox3 L) = ∫ x, _ ∂(μBox3 L)
  refine integral_congr_ae ?_
  have hmem_box : ∀ᵐ x ∂(μBox3 L), x ∈ boxSetND b3 L :=
    ae_restrict_mem (measurableSet_boxSetND b3 L)
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hE₁_1)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hE₂_1)).coeFn_toLp,
    hmem_box] with x hc1 hc2 hx_box
  dsimp only [e₁, e₂, embH1]
  rw [hc1, hc2]
  have h0_1 : jet4 E₁ x 0 = E₁ x := by simp [jet4]
  have h0_2 : jet4 E₂ x 0 = E₂ x := by simp [jet4]
  have hg_1 : ∀ j : Fin 3, jet4 E₁ x j.succ = gradVec E₁ x j := fun j => by simp [jet4]
  have hg_2 : ∀ j : Fin 3, jet4 E₂ x j.succ = gradVec E₂ x j := fun j => by simp [jet4]
  have hs_grad : (∑ j : Fin 3, jet4 E₁ x j.succ * jet4 E₂ x j.succ) =
      (1 / 2 : ℝ) * laplacianR3 (fun z => E₁ z * E₂ z) x := by
    have h1 : (∑ j : Fin 3, jet4 E₁ x j.succ * jet4 E₂ x j.succ) =
        ∑ j : Fin 3, gradVec E₁ x j * gradVec E₂ x j :=
      Finset.sum_congr rfl fun j _ => by rw [hg_1 j, hg_2 j]
    rw [h1]
    exact laplacianR3_mul_of_harmonic hE₁ hE₂ (hΔ₁ x hx_box) (hΔ₂ x hx_box)
  have hs_G1 : (∑ j : Fin 3, preLiouvilleG γ₁ H₁ x j *
      (jet4 E₁ x 0 * jet4 E₂ x j.succ + jet4 E₂ x 0 * jet4 E₁ x j.succ)) =
      ∑ j : Fin 3, preLiouvilleG γ₁ H₁ x j * gradVec (fun z => E₁ z * E₂ z) x j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h0_1, h0_2, hg_1 j, hg_2 j, gradVec_mul_R3 hE₁_1 hE₂_1 x j]
  have hs_G2 : (∑ j : Fin 3, preLiouvilleG γ₂ H₂ x j *
      (jet4 E₁ x 0 * jet4 E₂ x j.succ + jet4 E₂ x 0 * jet4 E₁ x j.succ)) =
      ∑ j : Fin 3, preLiouvilleG γ₂ H₂ x j * gradVec (fun z => E₁ z * E₂ z) x j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h0_1, h0_2, hg_1 j, hg_2 j, gradVec_mul_R3 hE₁_1 hE₂_1 x j]
  have hs_Gdiff : (∑ j : Fin 3, preLiouvilleG γ₁ H₁ x j *
        gradVec (fun z => E₁ z * E₂ z) x j) -
      (∑ j : Fin 3, preLiouvilleG γ₂ H₂ x j *
        gradVec (fun z => E₁ z * E₂ z) x j) =
      ∑ j : Fin 3, (preLiouvilleG γ₁ H₁ x j - preLiouvilleG γ₂ H₂ x j) *
        gradVec (fun z => E₁ z * E₂ z) x j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm
  rw [hs_grad, hs_G1, hs_G2, h0_1, h0_2, ← hs_Gdiff]
  ring

/-! ## Section 2: §4.1 Weighted Drift Test Convergence & Uniqueness (`div(e^S ∇D) = 0`) -/

/-- Bounded measurable `S` (`|S| ≤ M_S` on `Q_L`) yields a uniformly elliptic weight `e^S`. -/
theorem isMeasurableElliptic_exp_of_abs_le {L M_S : ℝ}
    {S : R3 → ℝ} (hS_meas : AEStronglyMeasurable S (μBox3 L))
    (hS_bd : ∀ x ∈ boxSetND b3 L, |S x| ≤ M_S) :
    IsMeasurableElliptic L (Real.exp (-M_S)) (Real.exp M_S)
      (fun x => Real.exp (S x)) := by
  refine ⟨Real.continuous_exp.comp_aestronglyMeasurable hS_meas, fun x hx => ?_⟩
  have habs := abs_le.mp (hS_bd x hx)
  exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩

private lemma euclid4_grad_dot_abs_le (u v : EuclideanSpace ℝ (Fin 4)) :
    |∑ i : Fin 3, (u i.succ) * (v i.succ)| ≤ (3 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hcoord : ∀ (w : EuclideanSpace ℝ (Fin 4)) (i : Fin 3), (w i.succ) ^ 2 ≤ ‖w‖ ^ 2 := by
    intro w i
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ‖w i.succ‖ ^ 2 ≤ ∑ k : Fin 4, ‖w k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖w k‖) (Finset.mem_univ i.succ)
    simpa [Real.norm_eq_abs] using h1
  have hterm : ∀ i : Fin 3, |(u i.succ) * (v i.succ)| ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    intro i
    rw [abs_mul]
    have h1 : |u i.succ| ^ 2 ≤ ‖u‖ ^ 2 := by rw [sq_abs]; exact hcoord u i
    have h2 : |v i.succ| ^ 2 ≤ ‖v‖ ^ 2 := by rw [sq_abs]; exact hcoord v i
    nlinarith [sq_nonneg (|u i.succ| - |v i.succ|)]
  calc |∑ i : Fin 3, (u i.succ) * (v i.succ)|
      ≤ ∑ i : Fin 3, |(u i.succ) * (v i.succ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (3 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by simp; ring

/-- **Weighted Drift Test Convergence (`arXiv:2612.17170v3` §4.1, `(4.1)`):**
If `S_seq k → S` a.e. on `Q_L` with uniform bound `|S_seq k|, |S| ≤ M_S` and `D_seq k → D` in
`H1Box3 L`, then for every test `φ ∈ H1Box3 L`:
`h1ScalarBilin L (e^{S_seq k}) (D_seq k) φ → h1ScalarBilin L (e^S) D φ`. -/
theorem weighted_drift_test_limit_4_1 {L M_S : ℝ} (hL : 0 < L) (hMS : 0 ≤ M_S)
    {S_seq : ℕ → R3 → ℝ} {S : R3 → ℝ}
    (hSk_meas : ∀ k : ℕ, AEStronglyMeasurable (S_seq k) (μBox3 L))
    (_hS_meas : AEStronglyMeasurable S (μBox3 L))
    (hSk_bd : ∀ (k : ℕ), ∀ x ∈ boxSetND b3 L, |S_seq k x| ≤ M_S)
    (_hS_bd : ∀ x ∈ boxSetND b3 L, |S x| ≤ M_S)
    (hS_ae : ∀ᵐ x ∂(μBox3 L), Tendsto (fun k : ℕ => S_seq k x) atTop (𝓝 (S x)))
    {D_seq : ℕ → H1Box3 L} {D : H1Box3 L}
    (hD_lim : Tendsto D_seq atTop (𝓝 D)) (φ : H1Box3 L) :
    Tendsto (fun k : ℕ => h1ScalarBilin L (fun x => Real.exp (S_seq k x)) (D_seq k) φ)
      atTop (𝓝 (h1ScalarBilin L (fun x => Real.exp (S x)) D φ)) := by
  have _ := hMS
  have hc_pos : 0 < Real.exp (-M_S) := Real.exp_pos (-M_S)
  have hSk_ell : ∀ k : ℕ,
      IsMeasurableElliptic L (Real.exp (-M_S)) (Real.exp M_S)
        (fun x => Real.exp (S_seq k x)) :=
    fun k => isMeasurableElliptic_exp_of_abs_le (hSk_meas k) (hSk_bd k)
  have hsplit : ∀ k : ℕ,
      h1ScalarBilin L (fun x => Real.exp (S_seq k x)) (D_seq k) φ =
      h1ScalarBilin L (fun x => Real.exp (S_seq k x)) (D_seq k - D) φ +
        h1ScalarBilin L (fun x => Real.exp (S_seq k x)) D φ := fun k => by
    have h1 := h1ScalarBilin_sub_left hL hc_pos (hSk_ell k) (D_seq k) D φ
    linarith only [h1]
  simp_rw [hsplit]
  suffices h12 :
      Tendsto (fun k : ℕ => h1ScalarBilin L (fun x => Real.exp (S_seq k x)) (D_seq k - D) φ)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => h1ScalarBilin L (fun x => Real.exp (S_seq k x)) D φ)
        atTop (𝓝 (h1ScalarBilin L (fun x => Real.exp (S x)) D φ)) by
    simpa only [zero_add] using h12.1.add h12.2
  refine ⟨?_, ?_⟩
  · have hg0 : Tendsto (fun k : ℕ => Real.exp M_S * ‖D_seq k - D‖ * ‖φ‖) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hD_lim).const_mul (Real.exp M_S)).mul_const ‖φ‖
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_) hg0
    rw [Real.norm_eq_abs]
    have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
      unfold h1GradNormSq
      rw [Real.sqrt_sq (norm_nonneg _)]
      exact h1GradLp_norm_le L u
    refine (abs_h1ScalarBilin_le hL hc_pos (hSk_ell k) (D_seq k - D) φ).trans ?_
    have h1 : Real.exp M_S * Real.sqrt (h1GradNormSq L (D_seq k - D)) ≤
        Real.exp M_S * ‖D_seq k - D‖ :=
      mul_le_mul_of_nonneg_left (hgrad_le _) (Real.exp_pos M_S).le
    exact mul_le_mul h1 (hgrad_le φ) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.exp_pos M_S).le (norm_nonneg _))
  · unfold h1ScalarBilin
    let bound : R3 → ℝ := fun x =>
      Real.exp M_S * ((3 / 2 : ℝ) * (‖D.1 x‖ ^ 2 + ‖φ.1 x‖ ^ 2))
    have hint_D : Integrable (fun x => ‖D.1 x‖ ^ 2) (μBox3 L) := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) D.1 D.1
    have hint_φ : Integrable (fun x => ‖φ.1 x‖ ^ 2) (μBox3 L) := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) φ.1 φ.1
    have hbound_int : Integrable bound (μBox3 L) :=
      ((hint_D.add hint_φ).const_mul (3 / 2 : ℝ)).const_mul (Real.exp M_S)
    have hdot_meas : AEStronglyMeasurable
        (fun x => ∑ i : Fin 3,
          ((D.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
            ((φ.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) (μBox3 L) := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable D.1)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable φ.1))
    refine tendsto_integral_of_dominated_convergence bound
      (fun k => ((Real.continuous_exp.comp_aestronglyMeasurable (hSk_meas k)).mul hdot_meas))
      hbound_int (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr ((abs_le.mp (hSk_bd k x hx)).2))
        (euclid4_grad_dot_abs_le (D.1 x) (φ.1 x)) (abs_nonneg _) (Real.exp_pos M_S).le
    · filter_upwards [hS_ae] with x hx
      exact ((Real.continuous_exp.tendsto (S x)).comp hx).mul_const _

/-- **Weighted Drift Equation Uniqueness on `H¹₀(Q_L)` (`arXiv:2612.17170v3` §4.1):**
If `S` is bounded measurable on `Q_L` (`|S| ≤ M_S`), `D ∈ H10Box3 L hL`, and
`∫_{Q_L} e^S ∇D · ∇φ = 0` for EVERY `C²` test function `φ` vanishing on `∂Q_L`, then `D = 0`. -/
theorem weighted_drift_uniqueness_H10_4_1 {L M_S : ℝ} (hL : 0 < L)
    {S : R3 → ℝ} (hS_meas : AEStronglyMeasurable S (μBox3 L))
    (hS_bd : ∀ x ∈ boxSetND b3 L, |S x| ≤ M_S)
    {D : H1Box3 L} (hD : D ∈ H10Box3 L hL)
    (horth : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      h1ScalarBilin L (fun x => Real.exp (S x)) D
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    D = 0 := by
  have hc_pos : 0 < Real.exp (-M_S) := Real.exp_pos (-M_S)
  have hS_ell := isMeasurableElliptic_exp_of_abs_le hS_meas hS_bd
  have hDD_zero : h1ScalarBilin L (fun x => Real.exp (S x)) D D = 0 :=
    H10Box3_closed_prop hL
      (isClosed_eq (continuous_h1ScalarBilin_right hL hc_pos hS_ell D) continuous_const)
      (fun φ hφ hφ_bdry => horth φ hφ hφ_bdry) D hD
  have hcoerc := h1ScalarBilin_ge_elliptic hL hc_pos hS_ell D
  rw [hDD_zero] at hcoerc
  have hgrad_nn : 0 ≤ h1GradNormSq L D := sq_nonneg _
  have hgrad_zero : h1GradNormSq L D = 0 := by
    by_contra hne
    have hgt : 0 < h1GradNormSq L D := lt_of_le_of_ne hgrad_nn (Ne.symm hne)
    exact not_lt_of_ge hcoerc (mul_pos hc_pos hgt)
  have hnorm_sq := h10_norm_sq_le_grad hL hD
  rw [hgrad_zero, mul_zero] at hnorm_sq
  have hnorm_zero : ‖D‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg ‖D‖))
  exact norm_eq_zero.mp hnorm_zero

/-- **Half-Logarithm Weighted Drift → Almost-Everywhere Conductivity Uniqueness (§4.1):**
If `γ₁ = e^{2 h₁}` and `γ₂ = e^{2 h₂}` on `Q_L` with bounded measurable `h₁, h₂` (`|hₖ| ≤ M_h`),
`h₁ - h₂` is the `L²` value component of `D ∈ H10Box3 L hL`, and
`∫_{Q_L} e^{h₁ + h₂} ∇D · ∇φ = 0` for all `φ ∈ C²_0(Q_L)`, then `D = 0`, `h₁ =ᵐ[μBox3 L] h₂`,
and `γ₁ =ᵐ[μBox3 L] γ₂`! -/
theorem conductivities_ae_eq_of_half_log_weighted_drift_4_1 {L M_h : ℝ} (hL : 0 < L)
    {h₁ h₂ γ₁ γ₂ : R3 → ℝ}
    (hh₁_meas : AEStronglyMeasurable h₁ (μBox3 L))
    (hh₂_meas : AEStronglyMeasurable h₂ (μBox3 L))
    (hh_bd : ∀ x ∈ boxSetND b3 L, |h₁ x| ≤ M_h ∧ |h₂ x| ≤ M_h)
    (hγ₁_exp : ∀ x ∈ boxSetND b3 L, γ₁ x = Real.exp (2 * h₁ x))
    (hγ₂_exp : ∀ x ∈ boxSetND b3 L, γ₂ x = Real.exp (2 * h₂ x))
    {D : H1Box3 L} (hD : D ∈ H10Box3 L hL)
    (hD_val : ∀ᵐ x ∂(μBox3 L), (D.1 x : EuclideanSpace ℝ (Fin 4)) 0 = h₁ x - h₂ x)
    (horth : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      h1ScalarBilin L (fun x => Real.exp (h₁ x + h₂ x)) D
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    D = 0 ∧ h₁ =ᵐ[μBox3 L] h₂ ∧ γ₁ =ᵐ[μBox3 L] γ₂ := by
  have hS_bd : ∀ x ∈ boxSetND b3 L, |h₁ x + h₂ x| ≤ 2 * M_h := fun x hx => by
    obtain ⟨hb1, hb2⟩ := hh_bd x hx
    exact (abs_add_le _ _).trans (by linarith only [hb1, hb2])
  have hD0 : D = 0 :=
    weighted_drift_uniqueness_H10_4_1 hL (hh₁_meas.add hh₂_meas) hS_bd hD horth
  have hzero_ae : ∀ᵐ x ∂(μBox3 L), (D.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have hD1 : D.1 = 0 := congrArg Subtype.val hD0
    rw [hD1]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)] with x hx
    rw [hx]; simp
  have hh_ae : h₁ =ᵐ[μBox3 L] h₂ := by
    filter_upwards [hD_val, hzero_ae] with x hval hz
    rw [hz] at hval
    exact sub_eq_zero.mp hval.symm
  have hγ_ae : γ₁ =ᵐ[μBox3 L] γ₂ := by
    filter_upwards [hh_ae, ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hhx hx_box
    rw [hγ₁_exp x hx_box, hγ₂_exp x hx_box, hhx]
  exact ⟨hD0, hh_ae, hγ_ae⟩
/-! ## Section 3: Theorem 1.3 Below-First-Order 3D Visibility & `C^{0,α}` Mollifier Rates -/

/-- Intermediate Hölder exponent `α(s, p) := ((√3 - 1) + (s - 3 / p)) / 2` lying strictly in
`(√3 - 1, 1)` whenever `0 < s < 1`, `0 < p`, and `s - 3 / p > √3 - 1`. -/
noncomputable def intermediateHolderExp3D (s p : ℝ) : ℝ :=
  ((Real.sqrt 3 - 1) + (s - 3 / p)) / 2

theorem intermediateHolderExp3D_bounds {s p : ℝ}
    (_hs_pos : 0 < s) (hs_lt1 : s < 1) (hp_pos : 0 < p)
    (hvis : Real.sqrt 3 - 1 < s - 3 / p) :
    Real.sqrt 3 - 1 < intermediateHolderExp3D s p ∧
    intermediateHolderExp3D s p < s - 3 / p ∧
    intermediateHolderExp3D s p < 1 ∧
    0 < intermediateHolderExp3D s p := by
  unfold intermediateHolderExp3D
  have h3p_pos : 0 < 3 / p := div_pos (by norm_num) hp_pos
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : Real.sqrt 3 - 1 < ((Real.sqrt 3 - 1) + (s - 3 / p)) / 2 := by linarith
  have h2 : ((Real.sqrt 3 - 1) + (s - 3 / p)) / 2 < s - 3 / p := by linarith
  have h3 : s - 3 / p < 1 := by linarith
  exact ⟨h1, h2, h2.trans h3, by linarith⟩

/-- **Concrete Below-One-Derivative Visibility Parameter Witness (`(s, p) = (9 / 10, 30)`):**
Certifies that the `Theorem 1.3` / `Proposition 3.5` regime `0 < s < 1`, `2 < p`,
`s - 3 / p > √3 - 1` is non-empty strictly below one derivative (`s = 9 / 10 < 1`). -/
theorem concrete_below_first_order_visibility_witness_3D :
    (0 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) < 1 ∧ (2 : ℝ) < 30 ∧
    Real.sqrt 3 - 1 < (9 / 10 : ℝ) - 3 / 30 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hsqrt : Real.sqrt 3 < 9 / 5 := by
    have hsq : (Real.sqrt 3) ^ 2 < (9 / 5 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  linarith

private lemma abs_exp_sub_one_le_of_abs_le {u M : ℝ} (hM : 0 ≤ M) (hu : |u| ≤ M) :
    |Real.exp u - 1| ≤ Real.exp M * |u| := by
  by_cases hu0 : 0 ≤ u
  · have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg hu0]
    have hlin := Real.add_one_le_exp (-u)
    have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos u).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have h2 : Real.exp u - 1 ≤ u * Real.exp u := by linarith
    have hexp_le : Real.exp u ≤ Real.exp M := Real.exp_le_exp.mpr ((le_abs_self u).trans hu)
    calc Real.exp u - 1 ≤ u * Real.exp u := h2
      _ ≤ u * Real.exp M := mul_le_mul_of_nonneg_left hexp_le hu0
      _ = Real.exp M * u := mul_comm _ _
  · replace hu0 := not_le.mp hu0
    have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0.le
    rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_neg hu0]
    have hlin := Real.add_one_le_exp u
    have h2 : -(Real.exp u - 1) ≤ -u := by linarith
    have h1_le_expM : 1 ≤ Real.exp M := Real.one_le_exp hM
    calc -(Real.exp u - 1) ≤ 1 * (-u) := by rw [one_mul]; exact h2
      _ ≤ Real.exp M * (-u) := mul_le_mul_of_nonneg_right h1_le_expM (by linarith)

/-- **Quantitative `C^{0,α}` Pre-Liouville Mollifier Rates (`arXiv:2612.17170v3` §3.1):**
For any `C^{0,α}` half-logarithm `h : R3 → ℝ` (`0 < α < 1`, `|h| ≤ M_h`,
`|h x - h y| ≤ L_h ‖x - y‖^α`) with `γ(x) = e^{2 h(x)}`, setting `H_ε := mollify3D ε h` (`0 < ε`)
produces a `C²` half-logarithm proxy satisfying:
1. `ContDiff ℝ 2 H_ε` and `|H_ε x| ≤ M_h`;
2. `|r_ε(x)| = |h(x) - H_ε(x)| ≤ L_h (√3)^α ε^α`;
3. `|a_ε(x) - 1| = |e^{2 r_ε(x)} - 1| ≤ 2 e^{4 M_h} L_h (√3)^α ε^α`;
4. `|∂_j H_ε(x)| ≤ (35 / 16) L_h (√3)^α ε^{α - 1}`;
5. `|∂_{jj} H_ε(x)| ≤ (105 / 2) L_h (√3)^α ε^{α - 2}`. -/
theorem preLiouville_holder_mollify3D_rates {ε α L_h M_h : ℝ}
    (hε : 0 < ε) (hα_pos : 0 < α) (_hα_lt1 : α < 1)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h)
    {h γ : R3 → ℝ}
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_bd : ∀ z : R3, |h z| ≤ M_h)
    (hh_hol : ∀ x y : R3, |h x - h y| ≤ L_h * ‖x - y‖ ^ α)
    (hγ_exp : ∀ x : R3, γ x = Real.exp (2 * h x)) :
    let H_ε := mollify3D ε h
    ContDiff ℝ 2 H_ε ∧
    (∀ x : R3, |H_ε x| ≤ M_h) ∧
    (∀ x : R3, |preLiouvilleR h H_ε x| ≤ L_h * (Real.sqrt 3) ^ α * ε ^ α) ∧
    (∀ x : R3, |preLiouvilleA γ H_ε x - 1| ≤
      2 * Real.exp (4 * M_h) * L_h * (Real.sqrt 3) ^ α * ε ^ α) ∧
    (∀ (j : Fin 3) (x : R3),
      |fderiv ℝ H_ε x (b3 j)| ≤
        (35 / 16 : ℝ) * L_h * (Real.sqrt 3) ^ α * ε ^ (α - 1)) ∧
    (∀ (j : Fin 3) (x : R3),
      |fderiv ℝ (fun u => fderiv ℝ H_ε u (b3 j)) x (b3 j)| ≤
        (105 / 2 : ℝ) * L_h * (Real.sqrt 3) ^ α * ε ^ (α - 2)) := by
  intro H_ε
  have hc2 := (contDiff_mollify3D_two hε hMh hh_meas hh_bd).1
  have hH_bd : ∀ x : R3, |H_ε x| ≤ M_h := fun x => by
    have hb := mollify3D_bounds hε hh_meas (c_min := -M_h) (C_max := M_h)
      (fun z => abs_le.mp (hh_bd z)) x
    exact abs_le.mpr hb
  have hr_bd : ∀ x : R3, |preLiouvilleR h H_ε x| ≤ L_h * (Real.sqrt 3) ^ α * ε ^ α := fun x => by
    unfold preLiouvilleR
    rw [abs_sub_comm]
    have h1 := abs_mollify3D_sub_le_holder hε hα_pos hLh hh_meas hh_hol x
    rw [Real.mul_rpow (Real.sqrt_nonneg 3) hε.le] at h1
    linarith only [h1]
  have ha_bd : ∀ x : R3, |preLiouvilleA γ H_ε x - 1| ≤
      2 * Real.exp (4 * M_h) * L_h * (Real.sqrt 3) ^ α * ε ^ α := fun x => by
    rw [preLiouvilleA_eq_exp_two_R (hγ_exp x)]
    have h2r_bd : |2 * preLiouvilleR h H_ε x| ≤ 4 * M_h := by
      unfold preLiouvilleR
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsub : |h x - H_ε x| ≤ M_h + M_h :=
        (abs_sub _ _).trans (add_le_add (hh_bd x) (hH_bd x))
      linarith only [hsub]
    have hexp_diff := abs_exp_sub_one_le_of_abs_le (by positivity : 0 ≤ 4 * M_h) h2r_bd
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp_diff
    have hmul := mul_le_mul_of_nonneg_left (hr_bd x)
      (mul_nonneg (Real.exp_pos (4 * M_h)).le (by norm_num : (0 : ℝ) ≤ 2))
    calc |Real.exp (2 * preLiouvilleR h H_ε x) - 1|
        ≤ Real.exp (4 * M_h) * (2 * |preLiouvilleR h H_ε x|) := by
          linarith only [hexp_diff]
      _ = (Real.exp (4 * M_h) * 2) * |preLiouvilleR h H_ε x| := by ring
      _ ≤ (Real.exp (4 * M_h) * 2) * (L_h * (Real.sqrt 3) ^ α * ε ^ α) := hmul
      _ = 2 * Real.exp (4 * M_h) * L_h * (Real.sqrt 3) ^ α * ε ^ α := by ring
  refine ⟨hc2, hH_bd, hr_bd, ha_bd,
    fun j x => abs_fderiv_mollify3D_le_holder hε hα_pos hLh hMh hh_meas hh_bd hh_hol j x,
    fun j x => abs_fderiv2_mollify3D_diag_le_holder hε hα_pos hLh hMh hh_meas hh_bd hh_hol j x⟩

/-- When `h` is supported in `Metric.closedBall 0 r_0` and `r_0 + √3 * ε < L / 2`, `mollify3D ε h`
vanishes on all 6 faces of `∂Q_L` (`VanishesBoxBdryR L (mollify3D ε h)`). -/
theorem vanishesBoxBdryR_mollify3D_of_interior_support {L r_0 ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hr0_eps : r_0 + Real.sqrt 3 * ε < L / 2)
    {h : R3 → ℝ} (hsupp : ∀ z : R3, r_0 < ‖z‖ → h z = 0) :
    VanishesBoxBdryR L (mollify3D ε h) := by
  intro j y _
  have hface_zero : ∀ t : ℝ, |t| = L / 2 → mollify3D ε h (boxPoint b3 j t y) = 0 := by
    intro t ht
    unfold mollify3D
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    change polyMollifier3D ε z * h (boxPoint b3 j t y - z) = 0
    by_cases hgt : Real.sqrt 3 * ε < ‖z‖
    · rw [polyMollifier3D_eq_zero_of_norm_gt hε hgt, zero_mul]
    · replace hgt := not_lt.mp hgt
      have hpt_ge : L / 2 ≤ ‖boxPoint b3 j t y‖ :=
        ht.symm.le.trans (norm_boxPoint_ge_abs j t y)
      have htri : ‖boxPoint b3 j t y‖ ≤ ‖boxPoint b3 j t y - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (boxPoint b3 j t y - z) z
      have hr0_lt : r_0 < ‖boxPoint b3 j t y - z‖ := by
        linarith only [hr0_eps, hgt, hpt_ge, htri]
      rw [hsupp _ hr0_lt, mul_zero]
  exact ⟨hface_zero (L / 2) (abs_of_pos (half_pos hL)),
    hface_zero (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)])⟩

/-- Uniform ellipticity `e^{-2 M_h} ≤ γ ≤ e^{2 M_h}` from bounded measurable half-logarithm `h`. -/
theorem isMeasurableElliptic_of_exp_two_halfLog {L M_h : ℝ}
    {h γ : R3 → ℝ} (hh_meas : AEStronglyMeasurable h volume)
    (hh_bd : ∀ z : R3, |h z| ≤ M_h)
    (hγ_exp : ∀ x : R3, γ x = Real.exp (2 * h x)) :
    IsMeasurableElliptic L (Real.exp (-2 * M_h)) (Real.exp (2 * M_h)) γ := by
  refine ⟨(Real.continuous_exp.comp_aestronglyMeasurable
      (hh_meas.const_mul 2)).restrict.congr
      (Eventually.of_forall fun x => (hγ_exp x).symm),
    fun x _ => ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hh_bd x)
  rw [hγ_exp x]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- **Below-One-Derivative 3D Fractional Visibility Uniqueness (`Theorem 1.3`, `Proposition 3.5`,
and `§4.1` End-to-End Assembly):**
Let `0 < s < 1`, `2 < p`, and `s - 3 / p > √3 - 1`, so `α := intermediateHolderExp3D s p` satisfies
`√3 - 1 < α < 1`. Let `h₁, h₂` be `C^{0,α}` half-logarithms supported in `closedBall 0 r_0`
(`0 < r_0 < L / 2`) with `γ₁ = e^{2 h₁}`, `γ₂ = e^{2 h₂}`, equal `weakScalarDtNPairing` on all `C²`
boundary traces, and difference `D ∈ H10Box3 L hL` (`(D.1 x) 0 = h₁ x - h₂ x` a.e. on `Q_L`)
approximated in `H1Box3 L` by `D_seq k → D` along an interior mollifier sequence `ε_seq k → 0⁺`
(`r_0 + √3 * ε_seq k < L / 2`).
Then:
1. Both `γ₁, γ₂` are uniformly elliptic (`e^{-2 M_h} ≤ γₖ ≤ e^{2 M_h}`);
2. At every scale `k`, `H_{1,k} := mollify3D (ε_seq k) h₁` and `H_{2,k} := mollify3D (ε_seq k) h₂`
   are `C²`, vanish on `∂Q_L`, satisfy exact `(2.4)` DtN cross-orthogonality
   `preLiouvilleBilin L γ₁ H_{1,k} v₁ v₂ = preLiouvilleBilin L γ₂ H_{2,k} v₁ v₂`, and converge
   uniformly to `h₁, h₂` at rate `O((ε_seq k)^α)`;
3. Whenever the `α > √3 - 1` CGO mollified drift transfer (`Proposition 3.5`) sends
   `∫_{Q_L} e^{H_{1,k} + H_{2,k}} ∇(D_seq k) · ∇φ → 0` for every `φ ∈ C²_0(Q_L)`,
   passing `k → ∞` via `(4.1)` forces `D = 0`, `h₁ =ᵐ[μBox3 L] h₂`, and `γ₁ =ᵐ[μBox3 L] γ₂`! -/
theorem fractional_visibility_uniqueness_above_sqrt3_minus_one_3D
    {L s p r_0 M_h L_h : ℝ} (hL : 0 < L)
    (hs_pos : 0 < s) (hs_lt1 : s < 1) (hp_gt2 : 2 < p)
    (hvis : Real.sqrt 3 - 1 < s - 3 / p)
    (_hr0_pos : 0 < r_0) (_hr0_lt : r_0 < L / 2)
    (hMh : 0 ≤ M_h) (hLh : 0 ≤ L_h)
    {h₁ h₂ γ₁ γ₂ : R3 → ℝ}
    (hh₁_meas : AEStronglyMeasurable h₁ volume)
    (hh₂_meas : AEStronglyMeasurable h₂ volume)
    (hh₁_bd : ∀ z : R3, |h₁ z| ≤ M_h)
    (hh₂_bd : ∀ z : R3, |h₂ z| ≤ M_h)
    (hh₁_supp : ∀ z : R3, r_0 < ‖z‖ → h₁ z = 0)
    (hh₂_supp : ∀ z : R3, r_0 < ‖z‖ → h₂ z = 0)
    (hh₁_hol : ∀ x y : R3, |h₁ x - h₁ y| ≤ L_h * ‖x - y‖ ^ intermediateHolderExp3D s p)
    (hh₂_hol : ∀ x y : R3, |h₂ x - h₂ y| ≤ L_h * ‖x - y‖ ^ intermediateHolderExp3D s p)
    (hγ₁_exp : ∀ x : R3, γ₁ x = Real.exp (2 * h₁ x))
    (hγ₂_exp : ∀ x : R3, γ₂ x = Real.exp (2 * h₂ x))
    (hdtn_eq : ∀ (E₁ E₂ : R3 → ℝ) (hE₁ : ContDiff ℝ 2 E₁) (hE₂ : ContDiff ℝ 2 E₂),
      weakScalarDtNPairing hL (Real.exp_pos (-2 * M_h))
        (isMeasurableElliptic_of_exp_two_halfLog hh₁_meas hh₁_bd hγ₁_exp)
        (embH1 L hL E₁ (hE₁.of_le (by norm_num)))
        (embH1 L hL E₂ (hE₂.of_le (by norm_num))) =
      weakScalarDtNPairing hL (Real.exp_pos (-2 * M_h))
        (isMeasurableElliptic_of_exp_two_halfLog hh₂_meas hh₂_bd hγ₂_exp)
        (embH1 L hL E₁ (hE₁.of_le (by norm_num)))
        (embH1 L hL E₂ (hE₂.of_le (by norm_num))))
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ k : ℕ, 0 < ε_seq k)
    (hε_collar : ∀ k : ℕ, r_0 + Real.sqrt 3 * ε_seq k < L / 2)
    (hε_lim : Tendsto ε_seq atTop (𝓝 0))
    {D_seq : ℕ → H1Box3 L} {D : H1Box3 L}
    (hD : D ∈ H10Box3 L hL)
    (hD_val : ∀ᵐ x ∂(μBox3 L), (D.1 x : EuclideanSpace ℝ (Fin 4)) 0 = h₁ x - h₂ x)
    (hD_lim : Tendsto D_seq atTop (𝓝 D))
    (hcgo_drift : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      Tendsto (fun k : ℕ =>
        h1ScalarBilin L
          (fun x => Real.exp (mollify3D (ε_seq k) h₁ x + mollify3D (ε_seq k) h₂ x))
          (D_seq k) (embH1 L hL φ (hφ.of_le (by norm_num)))) atTop (𝓝 0)) :
    (Real.sqrt 3 - 1 < intermediateHolderExp3D s p ∧ intermediateHolderExp3D s p < 1) ∧
    (∀ (k : ℕ) (E₁ E₂ : R3 → ℝ) (hE₁ : ContDiff ℝ 2 E₁) (hE₂ : ContDiff ℝ 2 E₂),
      let H₁k := mollify3D (ε_seq k) h₁
      let H₂k := mollify3D (ε_seq k) h₂
      let hH₁k := (contDiff_mollify3D_two (hε_pos k) hMh hh₁_meas hh₁_bd).1
      let hH₂k := (contDiff_mollify3D_two (hε_pos k) hMh hh₂_meas hh₂_bd).1
      let hγ₁_e := isMeasurableElliptic_of_exp_two_halfLog hh₁_meas hh₁_bd hγ₁_exp
      let hγ₂_e := isMeasurableElliptic_of_exp_two_halfLog hh₂_meas hh₂_bd hγ₂_exp
      let g₁ := embH1 L hL E₁ (hE₁.of_le (by norm_num))
      let g₂ := embH1 L hL E₂ (hE₂.of_le (by norm_num))
      let v₁ := expMulPosH1 L hL H₁k hH₁k
        (weakScalarDirichletLift hL (Real.exp_pos (-2 * M_h)) hγ₁_e g₁)
      let v₂ := expMulPosH1 L hL H₂k hH₂k
        (weakScalarDirichletLift hL (Real.exp_pos (-2 * M_h)) hγ₂_e g₂)
      preLiouvilleBilin L γ₁ H₁k v₁ v₂ = preLiouvilleBilin L γ₂ H₂k v₁ v₂) ∧
    D = 0 ∧ h₁ =ᵐ[μBox3 L] h₂ ∧ γ₁ =ᵐ[μBox3 L] γ₂ := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨hα_gt, _, hα_lt1, hα_pos⟩ := intermediateHolderExp3D_bounds hs_pos hs_lt1 hp_pos hvis
  set α := intermediateHolderExp3D s p
  have hcross := fun (k : ℕ) (E₁ E₂ : R3 → ℝ) (hE₁ : ContDiff ℝ 2 E₁) (hE₂ : ContDiff ℝ 2 E₂) =>
    preLiouville_dtn_cross_orthogonality_2_4 hL (Real.exp_pos (-2 * M_h))
      (isMeasurableElliptic_of_exp_two_halfLog hh₁_meas hh₁_bd hγ₁_exp)
      (isMeasurableElliptic_of_exp_two_halfLog hh₂_meas hh₂_bd hγ₂_exp)
      (contDiff_mollify3D_two (hε_pos k) hMh hh₁_meas hh₁_bd).1
      (vanishesBoxBdryR_mollify3D_of_interior_support hL (hε_pos k) (hε_collar k) hh₁_supp)
      (contDiff_mollify3D_two (hε_pos k) hMh hh₂_meas hh₂_bd).1
      (vanishesBoxBdryR_mollify3D_of_interior_support hL (hε_pos k) (hε_collar k) hh₂_supp)
      hE₁ hE₂ (hdtn_eq E₁ E₂ hE₁ hE₂)
  have hH1_tendsto : ∀ x : R3,
      Tendsto (fun k : ℕ => mollify3D (ε_seq k) h₁ x) atTop (𝓝 (h₁ x)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrpow0 : Tendsto (fun k : ℕ => (Real.sqrt 3 * ε_seq k) ^ α) atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun k : ℕ => Real.sqrt 3 * ε_seq k) atTop (𝓝 0) := by
        simpa only [mul_zero] using hε_lim.const_mul (Real.sqrt 3)
      have hc := (Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)).tendsto
      rw [Real.zero_rpow hα_pos.ne'] at hc
      exact hc.comp hmul0
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_)
      (by simpa only [mul_zero] using hrpow0.const_mul L_h)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact abs_mollify3D_sub_le_holder (hε_pos k) hα_pos hLh hh₁_meas hh₁_hol x
  have hH2_tendsto : ∀ x : R3,
      Tendsto (fun k : ℕ => mollify3D (ε_seq k) h₂ x) atTop (𝓝 (h₂ x)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrpow0 : Tendsto (fun k : ℕ => (Real.sqrt 3 * ε_seq k) ^ α) atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun k : ℕ => Real.sqrt 3 * ε_seq k) atTop (𝓝 0) := by
        simpa only [mul_zero] using hε_lim.const_mul (Real.sqrt 3)
      have hc := (Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)).tendsto
      rw [Real.zero_rpow hα_pos.ne'] at hc
      exact hc.comp hmul0
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_)
      (by simpa only [mul_zero] using hrpow0.const_mul L_h)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact abs_mollify3D_sub_le_holder (hε_pos k) hα_pos hLh hh₂_meas hh₂_hol x
  have horth_lim : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      h1ScalarBilin L (fun x => Real.exp (h₁ x + h₂ x)) D
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := by
    intro φ hφ hφ_bdry
    have hSk_meas : ∀ k : ℕ,
        AEStronglyMeasurable
          (fun x => mollify3D (ε_seq k) h₁ x + mollify3D (ε_seq k) h₂ x) (μBox3 L) := fun k =>
      ((contDiff_mollify3D_two (hε_pos k) hMh hh₁_meas hh₁_bd).1.continuous.add
        (contDiff_mollify3D_two (hε_pos k) hMh hh₂_meas hh₂_bd).1.continuous).aestronglyMeasurable
    have hSk_bd : ∀ (k : ℕ), ∀ x ∈ boxSetND b3 L,
        |mollify3D (ε_seq k) h₁ x + mollify3D (ε_seq k) h₂ x| ≤ 2 * M_h := fun k x _ => by
      have hb1 := abs_le.mpr (mollify3D_bounds (hε_pos k) hh₁_meas (c_min := -M_h) (C_max := M_h)
        (fun z => abs_le.mp (hh₁_bd z)) x)
      have hb2 := abs_le.mpr (mollify3D_bounds (hε_pos k) hh₂_meas (c_min := -M_h) (C_max := M_h)
        (fun z => abs_le.mp (hh₂_bd z)) x)
      exact (abs_add_le _ _).trans (by linarith only [hb1, hb2])
    have hS_bd : ∀ x ∈ boxSetND b3 L, |h₁ x + h₂ x| ≤ 2 * M_h := fun x _ =>
      (abs_add_le _ _).trans (by linarith only [hh₁_bd x, hh₂_bd x])
    have ht1 := weighted_drift_test_limit_4_1 hL (by positivity : 0 ≤ 2 * M_h)
      hSk_meas (hh₁_meas.restrict.add hh₂_meas.restrict) hSk_bd hS_bd
      (Eventually.of_forall fun x => (hH1_tendsto x).add (hH2_tendsto x))
      hD_lim (embH1 L hL φ (hφ.of_le (by norm_num)))
    exact tendsto_nhds_unique ht1 (hcgo_drift φ hφ hφ_bdry)
  have huniq := conductivities_ae_eq_of_half_log_weighted_drift_4_1 hL
    hh₁_meas.restrict hh₂_meas.restrict
    (fun x _ => ⟨hh₁_bd x, hh₂_bd x⟩)
    (fun x _ => hγ₁_exp x) (fun x _ => hγ₂_exp x)
    hD hD_val horth_lim
  exact ⟨⟨hα_gt, hα_lt1⟩, hcross, huniq.1, huniq.2.1, huniq.2.2⟩

/-! ## Section 4: Exact 3D `(1/p, s)` Phase-Diagram Cutoff Audit (Appendix B.3–B.5) -/

/-- `Theorem 1.3` `(1.7)` 3D (`n = 3`) threshold `min(1/2 + 7/(4p), 127/250 + 27/(20p))`. -/
noncomputable def thm13Threshold17_3D (p : ℝ) : ℝ :=
  min (1 / 2 + 7 / (4 * p)) (127 / 250 + 27 / (20 * p))

/-- `Theorem 1.3` `(1.8)` 3D (`n = 3`) threshold `max(1/2 + 3/(4p), 3/p)`. -/
noncomputable def thm13Threshold18_3D (p : ℝ) : ℝ :=
  max (1 / 2 + 3 / (4 * p)) (3 / p)

/-- **Exact Rational Integrability Cutoff (`p > 225 / 82`) for Below-One-Derivative Uniqueness in
`Theorem 1.3` (`(1.7) ∪ (1.8)` in 3D):**
For every `p > 2`, the union of `(1.7)` and `(1.8)` intersects the below-one-derivative strip
`0 < s < 1` if and only if `p > 225 / 82` (`1 / p < 82 / 225`)! -/
theorem theorem1_3_below_first_order_nonempty_iff_p_gt_225_div_82 {p : ℝ} (hp : 2 < p) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (thm13Threshold17_3D p < s ∨ thm13Threshold18_3D p < s)) ↔
      (225 / 82 : ℝ) < p := by
  have hp_pos : 0 < p := by linarith
  constructor
  · rintro ⟨s, _, hs_lt1, h17 | h18⟩
    · unfold thm13Threshold17_3D at h17
      rcases min_lt_iff.mp h17 with hA | hB
      · have hlt : 1 / 2 + 7 / (4 * p) < 1 := hA.trans hs_lt1
        have h7 : 7 / (4 * p) < 1 / 2 := by linarith
        have h4p : 0 < 4 * p := by positivity
        have hm := (div_lt_iff₀ h4p).mp h7
        linarith
      · have hlt : 127 / 250 + 27 / (20 * p) < 1 := hB.trans hs_lt1
        have h27 : 27 / (20 * p) < 123 / 250 := by linarith
        have h20p : 0 < 20 * p := by positivity
        have hm := (div_lt_iff₀ h20p).mp h27
        linarith
    · unfold thm13Threshold18_3D at h18
      have h3p : 3 / p < 1 := ((le_max_right _ _).trans_lt h18).trans hs_lt1
      have hm := (div_lt_one hp_pos).mp h3p
      linarith
  · intro hp_cut
    set B : ℝ := 127 / 250 + 27 / (20 * p)
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    have hB_lt1 : B < 1 := by
      dsimp only [B]
      suffices hdiv : 27 / (20 * p) < 123 / 250 by linarith
      rw [div_lt_iff₀ (by positivity : 0 < 20 * p)]
      linarith
    refine ⟨(B + 1) / 2, by linarith, by linarith, Or.inl ?_⟩
    unfold thm13Threshold17_3D
    exact (min_le_right _ B).trans_lt (by linarith)

/-- `Remark 1.5` 3D piecewise-linear upper envelope `max((1 + x)/2, (6 + 10x)/13, 3x)`. -/
noncomputable def remark15Boundary3D (x : ℝ) : ℝ :=
  max ((1 + x) / 2) (max ((6 + 10 * x) / 13) (3 * x))

/-- On `[0, 1 / 7]`, `remark15Boundary3D x = (1 + x) / 2`. -/
theorem remark15Boundary3D_eq_on_Icc_zero_seventh {x : ℝ}
    (_hx0 : 0 ≤ x) (hx7 : x ≤ 1 / 7) :
    remark15Boundary3D x = (1 + x) / 2 := by
  unfold remark15Boundary3D
  have h1 : (6 + 10 * x) / 13 ≤ (1 + x) / 2 := by linarith
  have h2 : 3 * x ≤ (1 + x) / 2 := by linarith
  exact max_eq_left (max_le h1 h2)

/-- **`C^{0, 1/2}` Hölder Endpoint Limit (`H = (0, 1 / 2)` as `x = 1 / p → 0⁺`):**
Both the `(B.3)` left branch `(1 + x) / 2` and `remark15Boundary3D` converge to `1 / 2` as
`x → 0⁺`, matching the `C^{0, 1/2}` Hölder endpoint in dimension `n = 3`. -/
theorem holder_endpoint_tendsto_half :
    Tendsto (fun x : ℝ => (1 + x) / 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto remark15Boundary3D (𝓝[Set.Icc (0 : ℝ) (1 / 7)] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hc : Continuous (fun x : ℝ => (1 + x) / 2) := by continuity
  have h0 : Tendsto (fun x : ℝ => (1 + x) / 2) (𝓝 (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have ht := hc.tendsto (0 : ℝ)
    norm_num at ht
    exact ht
  refine ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (remark15Boundary3D_eq_on_Icc_zero_seventh hx.1 hx.2).symm

/-- `Appendix B.5` `(B.5)` 3D nonlinear frequency threshold
`S_{B5}(x) = x + (9 + √(1 + 40 x - 80 x²)) / 20`. -/
noncomputable def phaseBoundaryB5_3D (x : ℝ) : ℝ :=
  x + (9 + Real.sqrt (1 + 40 * x - 80 * x ^ 2)) / 20

/-- Explicit 8-branch 3D fractional boundary `S_3D(x)` on `x = 1 / p ∈ [0, 1 / 2]` combining all
explicit rational/quadratic branches of `(B.3)` (`[0, 1/7]`, `(1/7, 3/17]`, `(3/17, 1/5]`,
`(1/5, 6/29]`, `(6/29, 749/3000]`, `(749/3000, 2678/10000]`, `[4360/10000, 1/2]`) with the `(B.5)`
curved radical branch on `(2678/10000, 4360/10000)`. -/
noncomputable def phaseBoundaryPiecewise3D (x : ℝ) : ℝ :=
  if x ≤ 1 / 7 then (1 + x) / 2
  else if x ≤ 3 / 17 then (6 + 10 * x) / 13
  else if x ≤ 1 / 5 then (18 - 57 * x - 79 * x ^ 2) / (36 - 152 * x)
  else if x ≤ 6 / 29 then (6 + 13 * x) / 14
  else if x ≤ 749 / 3000 then 3 * x
  else if x ≤ 2678 / 10000 then
    let h := max (0 : ℝ) (2 * x - 1 / 2)
    749 / 1000 + 3 * h / 5 - 11 * h ^ 2 / 10
  else if x < 4360 / 10000 then phaseBoundaryB5_3D x
  else
    let a := 1 - 2 * x
    1 - a / 4 - a ^ 2 / 3

private lemma phaseBoundaryB5_3D_strict_gap {x : ℝ} (hx_pos : 0 < x) (hx_half : x < 1 / 2) :
    2 * x < phaseBoundaryB5_3D x ∧ phaseBoundaryB5_3D x < 1 := by
  unfold phaseBoundaryB5_3D
  have hdisc_ge1 : 1 ≤ 1 + 40 * x - 80 * x ^ 2 := by
    have hprod : 0 < x * (1 - 2 * x) := mul_pos hx_pos (by linarith)
    nlinarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + 40 * x - 80 * x ^ 2) := by
    conv_lhs => rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hdisc_ge1
  have hlo : 2 * x < x + (9 + Real.sqrt (1 + 40 * x - 80 * x ^ 2)) / 20 := by
    linarith
  have hhi : x + (9 + Real.sqrt (1 + 40 * x - 80 * x ^ 2)) / 20 < 1 := by
    set a : ℝ := 1 - 2 * x
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hsqrt_lt : Real.sqrt (1 + 40 * x - 80 * x ^ 2) < 1 + 10 * a := by
      have h10a_pos : 0 < 1 + 10 * a := by linarith
      have hsq : (Real.sqrt (1 + 40 * x - 80 * x ^ 2)) ^ 2 < (1 + 10 * a) ^ 2 := by
        rw [Real.sq_sqrt (by linarith : 0 ≤ 1 + 40 * x - 80 * x ^ 2)]
        have hdiff : (1 + 10 * a) ^ 2 - (1 + 40 * x - 80 * x ^ 2) = 120 * a ^ 2 := by
          dsimp only [a]; ring
        have ha2_pos : 0 < 120 * a ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos ha_pos)
        linarith
      nlinarith [Real.sqrt_nonneg (1 + 40 * x - 80 * x ^ 2)]
    have hax : 1 - x = (10 + 10 * a) / 20 := by dsimp only [a]; ring
    linarith
  exact ⟨hlo, hhi⟩

private lemma phaseBoundaryPiecewise3D_strict_gap {x : ℝ}
    (hx_pos : 0 < x) (hx_half : x < 1 / 2) :
    2 * x < phaseBoundaryPiecewise3D x ∧ phaseBoundaryPiecewise3D x < 1 := by
  unfold phaseBoundaryPiecewise3D
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · replace h2 := not_le.mp h2
    have hden_pos : 0 < 36 - 152 * x := by linarith
    constructor
    · rw [lt_div_iff₀ hden_pos]
      have hq : (18 - 57 * x - 79 * x ^ 2) - 2 * x * (36 - 152 * x) =
          18 - 129 * x + 225 * x ^ 2 := by ring
      have hpos_q : 0 < 18 - 129 * x + 225 * x ^ 2 := by
        have hlin_x : x ≤ 1 / 5 := h3
        nlinarith [sq_nonneg (x - 1 / 5)]
      linarith
    · rw [div_lt_one hden_pos]
      nlinarith
  · exact ⟨by linarith, by linarith⟩
  · replace h4 := not_le.mp h4
    exact ⟨by linarith, by linarith⟩
  · replace h5 := not_le.mp h5
    set h : ℝ := max (0 : ℝ) (2 * x - 1 / 2)
    have hh0 : 0 ≤ h := le_max_left 0 _
    have hh_ub : h ≤ 1 / 25 := by
      dsimp only [h]; exact max_le (by norm_num) (by linarith)
    have hquad_pos : 0 ≤ 3 * h / 5 - 11 * h ^ 2 / 10 := by nlinarith
    have hquad_ub : 3 * h / 5 - 11 * h ^ 2 / 10 < 251 / 1000 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · exact phaseBoundaryB5_3D_strict_gap hx_pos hx_half
  · replace h7 := not_lt.mp h7
    set a : ℝ := 1 - 2 * x
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have ha_ub : a ≤ 16 / 125 := by dsimp only [a]; linarith
    have hlo : 2 * x < 1 - a / 4 - a ^ 2 / 3 := by
      have hid : (1 - a / 4 - a ^ 2 / 3) - 2 * x = a * (3 / 4 - a / 3) := by
        dsimp only [a]; ring
      have hfac : 0 < a * (3 / 4 - a / 3) := mul_pos ha_pos (by linarith)
      linarith
    have hhi : 1 - a / 4 - a ^ 2 / 3 < 1 := by
      have hpos_sub : 0 < a / 4 + a ^ 2 / 3 :=
        add_pos (by linarith) (div_pos (sq_pos_of_pos ha_pos) (by norm_num))
      linarith
    exact ⟨hlo, hhi⟩

/-- **Strict Undecided Gap Across Every `2 < p < ∞` (`Appendix B.3–B.5`):**
For EVERY `2 < p`, the `Theorem 1.2` invisibility cutoff `2 / p` lies strictly below BOTH
`phaseBoundaryPiecewise3D (1 / p)` and `phaseBoundaryB5_3D (1 / p)`, and both lie strictly below
one derivative (`< 1`). Consequently, the entire critical segment `s = 2 / p` (`0 < s < 1`) lies
strictly below the fractional visibility boundary! -/
theorem undecided_gap_strict_across_all_p {p : ℝ} (hp : 2 < p) :
    2 / p < phaseBoundaryPiecewise3D (1 / p) ∧
    phaseBoundaryPiecewise3D (1 / p) < 1 ∧
    2 / p < phaseBoundaryB5_3D (1 / p) ∧
    phaseBoundaryB5_3D (1 / p) < 1 := by
  have hp_pos : 0 < p := by linarith
  have hx_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hx_half : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp
  have h2p : 2 * (1 / p) = 2 / p := by ring
  obtain ⟨h1, h2⟩ := phaseBoundaryPiecewise3D_strict_gap hx_pos hx_half
  obtain ⟨h3, h4⟩ := phaseBoundaryB5_3D_strict_gap hx_pos hx_half
  rw [h2p] at h1 h3
  exact ⟨h1, h2, h3, h4⟩

/-- **Critical Half-Derivative Line `s = 1 / 2, 4 ≤ p < ∞` Lies Strictly Inside the Undecided
Strip (`Appendix B.3`):**
For every `p ≥ 4`, `2 / p ≤ 1 / 2 < phaseBoundaryPiecewise3D (1 / p)`. -/
theorem critical_half_derivative_line_undecided_3D {p : ℝ} (hp : 4 ≤ p) :
    2 / p ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < phaseBoundaryPiecewise3D (1 / p) := by
  have hp_pos : 0 < p := by linarith
  set x : ℝ := 1 / p
  have hx_pos : 0 < x := one_div_pos.mpr hp_pos
  have hx_quarter : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hp
  have hlo : 2 / p ≤ 1 / 2 := by
    have : 2 / p = 2 * x := by dsimp only [x]; ring
    linarith
  refine ⟨hlo, ?_⟩
  unfold phaseBoundaryPiecewise3D
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · linarith
  · replace h1 := not_le.mp h1; linarith
  · replace h2 := not_le.mp h2
    have hden_pos : 0 < 36 - 152 * x := by linarith
    rw [lt_div_iff₀ hden_pos]
    have hdiff : (18 - 57 * x - 79 * x ^ 2) - (1 / 2 : ℝ) * (36 - 152 * x) =
        x * (19 - 79 * x) := by ring
    have hpos : 0 < x * (19 - 79 * x) := mul_pos hx_pos (by linarith)
    linarith
  · replace h3 := not_le.mp h3; linarith
  · replace h4 := not_le.mp h4; linarith
  · have hh0 : max (0 : ℝ) (2 * x - 1 / 2) = 0 := max_eq_left (by linarith)
    dsimp only
    rw [hh0]
    norm_num
  · exfalso; linarith
  · exfalso; linarith

end MathlibExt.Analysis.Scattering.RoughCalderonFractionalVisibility3D
