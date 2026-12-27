/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D

/-!
# 3D Uniformly Elliptic DtN Invisibility, Liouville Multiplier Gauge & `sp < 2` Sharpness Audit

Formalizes the 3D uniformly elliptic invisibility / sharpness side of the rough Calderón borderline
(`arXiv:2612.17170v3`, §5.1–§5.3 and Remark 1.4 / Appendix B.2) on the 3D cube
`Q_L = (-L/2, L/2]³`:

1. **Measurable Uniformly Elliptic Weak-`H¹(Q_L)` Dirichlet Solver & Conormal DtN Pairing
   (`Section 1`):**
   - `IsMeasurableElliptic L c_min C_max γ`: bounded `AEStronglyMeasurable` scalar conductivities
     `0 < c_min ≤ γ(x) ≤ C_max` on `Q_L` with **zero continuity or smoothness assumptions**.
   - `exists_unique_weakScalarDirichletLift`, `weakScalarDirichletLift`, and
     `weakScalarDtNPairing`: proved unconditionally via `hilbert_lax_milgram_exists_unique` and
     `h10_poincare_ineq`, including symmetry, trace invariance, variational energy minimization
     `E_{γ, Q_L}(g) = ⟨Λ_γ g, g⟩`, polarization, and discontinuous step-conductivity corner-trace
     solvability (`step_conductivity_corner_trace_solvable`).
2. **Proposition 5.1 — Liouville Multiplier DtN Invisibility Gauge (`Section 2`):**
   - `liouville_quotient_grad_id`: exact pointwise vector quotient identity
     `ρ² ∇(c_u + (u - c_u)/ρ) · ∇φ = ∇u · ∇(ρ φ) - δ ∇w · ∇((u - c_u) φ)`.
   - `liouville_multiplier_dtn_invisibility_3D`: for any measurable uniformly elliptic `γ₀` equal
     to `1` on a boundary collar of `Q_L`, any nonzero interior-supported bounded `w ∈ H¹₀ ∩ L^∞`,
     and `0 < |δ| M_w < 1 / 2`, whenever `(5.1)` `∫_{Q_L} γ₀ ∇w · ∇((u - c_u) φ) = 0` holds, the
     conductivities `γ₁ = γ₀` and `γ₂ = γ₀ (1 + δ w)²` satisfy common uniform ellipticity bounds,
     equal `1` near `∂Q_L`, differ on a set of strictly positive 3D Lebesgue measure, and have
     **identical** weak-`H¹(Q_L)` Dirichlet-to-Neumann pairings!
3. **Corollary 5.2 — Fractional `W^{s,p}` Slobodeckij Preservation up to `s p < 2` (`Section 3`):**
   - `MemSlobodeckij3D` and `liouville_multiplier_memSlobodeckij3D_of_sp_lt_two`:
     for `0 < s < 1`, `1 ≤ p < ∞`, and **`s * p < 2`**, compactly supported `w ∈ H¹₀ ∩ L^∞`
     satisfies `‖τ_y w - w‖_{L^p}^p ≲ ‖y‖^{min(p, 2)}`, preserving `γ_j - 1 ∈ W^{s,p}(ℝ³)` across
     the entire `s p < 2` strip!
4. **Section 5.3 & Appendix B.2 — 3D Self-Similar Binary-Tree Dipole Assembly (`s p < 1`) &
   Formal `s p < 2` (`W^{1,p}`, `1 ≤ p < 2`) Threshold Audit (`Section 4`):**
   - `exists_tree_ratio_iff_sp_lt_two`: proves the exact geometric-tree scaling threshold
     `(∃ r ∈ (1/2, 1), 2 * r ^ (3 - s * p) < 1) ↔ s * p < 2` (with closed-form witness
     `r = (1/2)^{2 / (4 - s p)}`), where `2 r > 1` governs `H¹₀ ∩ L^∞` dipole potential convergence
     (`∑ (2 r)^{-j} < ∞`) and `2 r^{3 - s p} < 1` governs self-similar `W^{s,p}` summability
     (`∑ (2 r^{3 - s p})^j < ∞`).
   - `collarMomentPrimitive_vanish_iff_moments_zero` & `binary_tree_invisibility_assembly_3D`:
     proves the exact 2-moment collar primitive compatibility `F'' = R` (`F(0)=F'(0)=F(T)=F'(T)=0`
     iff `∫_0^T R = ∫_0^T z R = 0`) and reduces the full `0 < s < 2, 1 ≤ p < ∞, s p < 2`
     counterexample unconditionally to the local block hypothesis `(B.2)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RoughCalderonInvisibility3D

open MeasureTheory Filter Topology Real Set Metric
open scoped BigOperators RealInnerProductSpace ENNReal Topology
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR HasSameBdryTraceR)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
  (volume_boxSetND h1ValLp_norm_le h1GradLp_norm_le h1ValLp_embH1_coeFn h1GradLp_embH1_coeFn
    mulSmoothJet4 mulSmoothH1 mulSmoothH1_coeFn mulSmoothH1_mem_H10Box3)

/-! ## Section 1: Measurable Uniformly Elliptic Weak-`H¹(Q_L)` Dirichlet Solver & DtN Map -/

/-- Measurable uniformly elliptic scalar conductivity on `Q_L = boxSetND b3 L`:
`γ` is `μBox3 L`-a.e. strongly measurable and satisfies `c_min ≤ γ(x) ≤ C_max` on `Q_L`
(with zero continuity or smoothness assumptions). -/
def IsMeasurableElliptic (L c_min C_max : ℝ) (γ : R3 → ℝ) : Prop :=
  AEStronglyMeasurable γ (μBox3 L) ∧
    ∀ x ∈ boxSetND b3 L, c_min ≤ γ x ∧ γ x ≤ C_max

lemma zero_mem_boxSetND_b3 {L : ℝ} (hL : 0 < L) : (0 : R3) ∈ boxSetND b3 L := by
  intro j
  have h0 : inner ℝ (b3 j) (0 : R3) = 0 := inner_zero_right (b3 j)
  rw [h0]
  exact ⟨by linarith, by linarith⟩

lemma isMeasurableElliptic_c_le_C {L c_min C_max : ℝ} (hL : 0 < L) {γ : R3 → ℝ}
    (hγ : IsMeasurableElliptic L c_min C_max γ) : c_min ≤ C_max :=
  (hγ.2 0 (zero_mem_boxSetND_b3 hL)).1.trans (hγ.2 0 (zero_mem_boxSetND_b3 hL)).2

private lemma h1ValLp_coeFn_local (L : ℝ) (u : H1Box3 L) :
    (h1ValLp L u) =ᵐ[μBox3 L] fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 :=
  valProjCLM.coeFn_compLp u.1

private lemma h1GradLp_coeFn_local (L : ℝ) (u : H1Box3 L) :
    (h1GradLp L u) =ᵐ[μBox3 L] fun x => gradProjCLM (u.1 x) :=
  gradProjCLM.coeFn_compLp u.1

private lemma h1GradNormSq_eq_integral_local (L : ℝ) (u : H1Box3 L) :
    h1GradNormSq L u =
      ∫ x, ∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 ∂(μBox3 L) := by
  unfold h1GradNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, Real.norm_eq_abs, sq_abs]

/-- Pointwise multiplication of an `L²(Q_L; ℝ³)` vector field by a measurable bounded scalar
conductivity `γ`, as a continuous linear operator on `Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)`. -/
noncomputable def mulScalarMeasurableLp {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) := by
  have hC_pos : 0 < C_max := hc_min.trans_le (isMeasurableElliptic_c_le_C hL hγ)
  have hmeas : ∀ g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L),
      AEStronglyMeasurable (fun x => γ x • g x) (μBox3 L) :=
    fun g => hγ.1.smul (Lp.aestronglyMeasurable g)
  have hae_bd : ∀ g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L),
      ∀ᵐ x ∂(μBox3 L), ‖γ x • g x‖ ≤ C_max * ‖g x‖ := fun g => by
    rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
    exact Eventually.of_forall fun x hx => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_min.trans_le (hγ.2 x hx).1)]
      exact mul_le_mul_of_nonneg_right (hγ.2 x hx).2 (norm_nonneg _)
  have hmem : ∀ g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L),
      MemLp (fun x => γ x • g x) 2 (μBox3 L) :=
    fun g => ((Lp.memLp g).norm.const_mul C_max).mono' (hmeas g) (hae_bd g)
  refine LinearMap.mkContinuous
    { toFun := fun g => (hmem g).toLp _
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(hmem (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem g₁).toLp _) ((hmem g₂).toLp _),
          (hmem g₁).coeFn_toLp, (hmem g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(hmem (c • g)).coeFn_toLp, Lp.coeFn_smul c ((hmem g).toLp _),
          (hmem g).coeFn_toLp, Lp.coeFn_smul c g] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    C_max fun g => by
      have hnorm : ‖(hmem g).toLp _‖ ≤ ‖C_max • g‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have he : eLpNorm ((hmem g).toLp _) 2 (μBox3 L) ≤ eLpNorm (C_max • g) 2 (μBox3 L) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
          filter_upwards [(hmem g).coeFn_toLp, Lp.coeFn_smul C_max g, hae_bd g] with x h1 h2 hb
          rw [h1, h2, Pi.smul_apply, norm_smul C_max (g x), Real.norm_eq_abs, abs_of_pos hC_pos]
          exact hb
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (C_max • g)) he
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hC_pos] using hnorm

private lemma mulScalarMeasurableLp_coeFn {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    (mulScalarMeasurableLp hL hc_min hγ g) =ᵐ[μBox3 L] fun x => γ x • g x := by
  unfold mulScalarMeasurableLp
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private lemma mulScalarMeasurableLp_norm_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    ‖mulScalarMeasurableLp hL hc_min hγ g‖ ≤ C_max * ‖g‖ := by
  have hC_pos : 0 < C_max := hc_min.trans_le (isMeasurableElliptic_c_le_C hL hγ)
  have hae_bd : ∀ᵐ x ∂(μBox3 L), ‖γ x • g x‖ ≤ C_max * ‖g x‖ := by
    rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
    exact Eventually.of_forall fun x hx => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_min.trans_le (hγ.2 x hx).1)]
      exact mul_le_mul_of_nonneg_right (hγ.2 x hx).2 (norm_nonneg _)
  have hnorm : ‖mulScalarMeasurableLp hL hc_min hγ g‖ ≤ ‖C_max • g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have he : eLpNorm (mulScalarMeasurableLp hL hc_min hγ g) 2 (μBox3 L) ≤
        eLpNorm (C_max • g) 2 (μBox3 L) := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [mulScalarMeasurableLp_coeFn hL hc_min hγ g,
        Lp.coeFn_smul C_max g, hae_bd] with x h1 h2 hb
      rw [h1, h2, Pi.smul_apply, norm_smul C_max (g x), Real.norm_eq_abs, abs_of_pos hC_pos]
      exact hb
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (C_max • g)) he
  simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hC_pos] using hnorm

/-- Weak isotropic Dirichlet bilinear form `∫_{Q_L} γ(x) (∇u(x) · ∇v(x)) dx` on `H1Box3 L`
for any measurable conductivity `γ : R3 → ℝ`. -/
noncomputable def h1ScalarBilin (L : ℝ) (γ : R3 → ℝ) (u v : H1Box3 L) : ℝ :=
  ∫ x, γ x * ∑ i : Fin 3,
    ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
      ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ∂(μBox3 L)

private lemma h1ScalarBilin_eq_inner {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (u v : H1Box3 L) :
    h1ScalarBilin L γ u v =
      inner ℝ (h1GradLp L u) (mulScalarMeasurableLp hL hc_min hγ (h1GradLp L v)) := by
  rw [MeasureTheory.L2.inner_def]
  unfold h1ScalarBilin
  refine integral_congr_ae ?_
  filter_upwards [h1GradLp_coeFn_local L u, h1GradLp_coeFn_local L v,
    mulScalarMeasurableLp_coeFn hL hc_min hγ (h1GradLp L v)] with x hu hv hmv
  rw [hmv, hu, hv, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, gradProjCLM]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem h1ScalarBilin_symm (L : ℝ) (γ : R3 → ℝ) (u v : H1Box3 L) :
    h1ScalarBilin L γ u v = h1ScalarBilin L γ v u := by
  unfold h1ScalarBilin
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem h1ScalarBilin_add_left {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (u₁ u₂ v : H1Box3 L) :
    h1ScalarBilin L γ (u₁ + u₂) v = h1ScalarBilin L γ u₁ v + h1ScalarBilin L γ u₂ v := by
  simp only [h1ScalarBilin_eq_inner hL hc_min hγ, map_add, inner_add_left]

theorem h1ScalarBilin_add_right {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (u v₁ v₂ : H1Box3 L) :
    h1ScalarBilin L γ u (v₁ + v₂) = h1ScalarBilin L γ u v₁ + h1ScalarBilin L γ u v₂ := by
  simp only [h1ScalarBilin_eq_inner hL hc_min hγ, map_add, inner_add_right]

theorem h1ScalarBilin_sub_left {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (u₁ u₂ v : H1Box3 L) :
    h1ScalarBilin L γ (u₁ - u₂) v = h1ScalarBilin L γ u₁ v - h1ScalarBilin L γ u₂ v := by
  simp only [h1ScalarBilin_eq_inner hL hc_min hγ, map_sub, inner_sub_left]

theorem h1ScalarBilin_sub_right {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (u v₁ v₂ : H1Box3 L) :
    h1ScalarBilin L γ u (v₁ - v₂) = h1ScalarBilin L γ u v₁ - h1ScalarBilin L γ u v₂ := by
  simp only [h1ScalarBilin_eq_inner hL hc_min hγ, map_sub, inner_sub_right]

theorem h1ScalarBilin_smul_left {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (c : ℝ) (u v : H1Box3 L) :
    h1ScalarBilin L γ (c • u) v = c * h1ScalarBilin L γ u v := by
  simp only [h1ScalarBilin_eq_inner hL hc_min hγ, map_smul, real_inner_smul_left]

theorem h1ScalarBilin_smul_right {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (c : ℝ) (u v : H1Box3 L) :
    h1ScalarBilin L γ u (c • v) = c * h1ScalarBilin L γ u v := by
  simp only [h1ScalarBilin_eq_inner hL hc_min hγ, map_smul, real_inner_smul_right]

theorem abs_h1ScalarBilin_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (u v : H1Box3 L) :
    |h1ScalarBilin L γ u v| ≤
      C_max * Real.sqrt (h1GradNormSq L u) * Real.sqrt (h1GradNormSq L v) := by
  rw [h1ScalarBilin_eq_inner hL hc_min hγ]
  have h1 := abs_real_inner_le_norm (h1GradLp L u)
    (mulScalarMeasurableLp hL hc_min hγ (h1GradLp L v))
  have h2 := mulScalarMeasurableLp_norm_le hL hc_min hγ (h1GradLp L v)
  unfold h1GradNormSq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans_eq (by ring)

theorem h1ScalarBilin_ge_elliptic {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (u : H1Box3 L) :
    c_min * h1GradNormSq L u ≤ h1ScalarBilin L γ u u := by
  rw [h1GradNormSq_eq_integral_local, ← integral_const_mul]
  have hint_l : Integrable
      (fun x => c_min * ∑ i : Fin 3,
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) (μBox3 L) := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u) (h1GradLp L u)
    refine (h1.const_mul c_min).congr ?_
    filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
    change c_min * inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
    rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [gradProjCLM, Real.norm_eq_abs, sq_abs]
  have hint_r : Integrable
      (fun x => γ x * ∑ i : Fin 3,
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
          ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) (μBox3 L) := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u)
      (mulScalarMeasurableLp hL hc_min hγ (h1GradLp L u))
    refine h1.congr ?_
    filter_upwards [h1GradLp_coeFn_local L u,
      mulScalarMeasurableLp_coeFn hL hc_min hγ (h1GradLp L u)] with x hu hm
    rw [hm, hu, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    dsimp only [star_trivial, dotProduct]
    congr 1
  refine integral_mono_ae hint_l hint_r
    ((ae_restrict_iff' (measurableSet_boxSetND b3 L)).mpr (Eventually.of_forall fun x hx => ?_))
  dsimp only
  have hsq : (∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) =
      ∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) :=
    Finset.sum_congr rfl fun i _ => sq _
  rw [← hsq]
  exact mul_le_mul_of_nonneg_right (hγ.2 x hx).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem continuous_h1ScalarBilin_right {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) (u : H1Box3 L) :
    Continuous (fun v : H1Box3 L => h1ScalarBilin L γ u v) := by
  have heq : (fun v : H1Box3 L => h1ScalarBilin L γ u v) =
      fun v => inner ℝ (h1GradLp L u) (mulScalarMeasurableLp hL hc_min hγ (h1GradLp L v)) :=
    funext fun v => h1ScalarBilin_eq_inner hL hc_min hγ u v
  rw [heq]
  exact continuous_const.inner
    ((mulScalarMeasurableLp hL hc_min hγ).continuous.comp (h1GradLp L).continuous)

private noncomputable def h10ScalarBilinCLM {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ) :
    H10Box3 L hL →L[ℝ] H10Box3 L hL →L[ℝ] ℝ := by
  have hC_pos : 0 < C_max := hc_min.trans_le (isMeasurableElliptic_c_le_C hL hγ)
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    unfold h1GradNormSq
    rw [Real.sqrt_sq (norm_nonneg _)]
    exact h1GradLp_norm_le L u
  let B_lin : H10Box3 L hL →ₗ[ℝ] H10Box3 L hL →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => h1ScalarBilin L γ u.1 v.1
          map_add' := fun v₁ v₂ => h1ScalarBilin_add_right hL hc_min hγ u.1 v₁.1 v₂.1
          map_smul' := fun c v => h1ScalarBilin_smul_right hL hc_min hγ c u.1 v.1 }
      map_add' := fun u₁ u₂ => by
        ext v; exact h1ScalarBilin_add_left hL hc_min hγ u₁.1 u₂.1 v.1
      map_smul' := fun c u => by
        ext v; exact h1ScalarBilin_smul_left hL hc_min hγ c u.1 v.1 }
  refine LinearMap.mkContinuous₂ B_lin C_max fun u v => ?_
  change |h1ScalarBilin L γ u.1 v.1| ≤ C_max * ‖u.1‖ * ‖v.1‖
  exact (abs_h1ScalarBilin_le hL hc_min hγ u.1 v.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le u.1) hC_pos.le) (hgrad_le v.1)
      (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg u.1)))

private noncomputable def h10ScalarBdryFuncCLM {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g : H1Box3 L) : StrongDual ℝ (H10Box3 L hL) := by
  have hC_pos : 0 < C_max := hc_min.trans_le (isMeasurableElliptic_c_le_C hL hγ)
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    unfold h1GradNormSq
    rw [Real.sqrt_sq (norm_nonneg _)]
    exact h1GradLp_norm_le L u
  refine LinearMap.mkContinuous
    { toFun := fun v : H10Box3 L hL => h1ScalarBilin L γ g v.1
      map_add' := fun v₁ v₂ => h1ScalarBilin_add_right hL hc_min hγ g v₁.1 v₂.1
      map_smul' := fun c v => h1ScalarBilin_smul_right hL hc_min hγ c g v.1 }
    (C_max * ‖g‖) fun v => ?_
  change |h1ScalarBilin L γ g v.1| ≤ C_max * ‖g‖ * ‖v.1‖
  exact (abs_h1ScalarBilin_le hL hc_min hγ g v.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le g) hC_pos.le) (hgrad_le v.1)
      (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg g)))

/-- **Existence & Uniqueness of the Weak-`H¹(Q_L)` Dirichlet Solution for Measurable `L^∞`
Conductivities:**
For EVERY `L > 0`, EVERY measurable uniformly elliptic scalar conductivity `γ`
(`0 < c_min ≤ γ(x) ≤ C_max`, zero continuity required), and EVERY boundary datum `g ∈ H¹(Q_L)`,
there exists a **UNIQUE** `u ∈ H¹(Q_L)` with `u - g ∈ H¹₀(Q_L)` and
`∀ e ∈ H¹₀(Q_L), ∫_{Q_L} γ ∇u · ∇e dx = 0`. -/
theorem exists_unique_weakScalarDirichletLift {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g : H1Box3 L) :
    ∃! u : H1Box3 L, u - g ∈ H10Box3 L hL ∧
      ∀ e ∈ H10Box3 L hL, h1ScalarBilin L γ u e = 0 := by
  have hC_pos : 0 < C_max := hc_min.trans_le (isMeasurableElliptic_c_le_C hL hγ)
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    unfold h1GradNormSq
    rw [Real.sqrt_sq (norm_nonneg _)]
    exact h1GradLp_norm_le L u
  let α : ℝ := c_min / (1 + L ^ 2 / 12)
  have hα : 0 < α := div_pos hc_min (by positivity)
  have hB_bd : ∀ u v : H10Box3 L hL,
      |h10ScalarBilinCLM hL hc_min hγ u v| ≤ C_max * ‖u‖ * ‖v‖ := fun u v => by
    change |h1ScalarBilin L γ u.1 v.1| ≤ C_max * ‖u.1‖ * ‖v.1‖
    exact (abs_h1ScalarBilin_le hL hc_min hγ u.1 v.1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le u.1) hC_pos.le) (hgrad_le v.1)
        (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg u.1)))
  have hB_coerc : ∀ u : H10Box3 L hL,
      α * ‖u‖ ^ 2 ≤ h10ScalarBilinCLM hL hc_min hγ u u := fun u => by
    change α * ‖u.1‖ ^ 2 ≤ h1ScalarBilin L γ u.1 u.1
    have hp := h10_norm_sq_le_grad hL u.2
    have hell := h1ScalarBilin_ge_elliptic hL hc_min hγ u.1
    have hpos : 0 < 1 + L ^ 2 / 12 := by positivity
    have hstep : α * ‖u.1‖ ^ 2 ≤ c_min * h1GradNormSq L u.1 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    exact hstep.trans hell
  obtain ⟨e₀, he₀, he₀_uniq⟩ := hilbert_lax_milgram_exists_unique hα hC_pos
    (h10ScalarBilinCLM hL hc_min hγ) hB_bd hB_coerc (h10ScalarBdryFuncCLM hL hc_min hγ g)
  refine ⟨g - e₀.1, ⟨?_, ?_⟩, ?_⟩
  · have hsub : (g - e₀.1) - g = -e₀.1 := by abel
    rw [hsub]; exact (H10Box3 L hL).neg_mem e₀.2
  · intro e he
    rw [h1ScalarBilin_sub_left hL hc_min hγ]
    have h1 : h1ScalarBilin L γ e₀.1 e = h1ScalarBilin L γ g e := he₀ ⟨e, he⟩
    linarith
  · intro u ⟨hu_tr, hu_harm⟩
    have hge : g - u ∈ H10Box3 L hL := by
      have : g - u = -(u - g) := by abel
      rw [this]; exact (H10Box3 L hL).neg_mem hu_tr
    have hsol : ∀ v : H10Box3 L hL,
        h10ScalarBilinCLM hL hc_min hγ ⟨g - u, hge⟩ v =
          h10ScalarBdryFuncCLM hL hc_min hγ g v := fun v => by
      change h1ScalarBilin L γ (g - u) v.1 = h1ScalarBilin L γ g v.1
      rw [h1ScalarBilin_sub_left hL hc_min hγ, hu_harm v.1 v.2, sub_zero]
    have heq : (⟨g - u, hge⟩ : H10Box3 L hL) = e₀ := he₀_uniq ⟨g - u, hge⟩ hsol
    have hval : g - u = e₀.1 := congrArg Subtype.val heq
    have : u = g - (g - u) := by abel
    rw [this, hval]

/-- The unique weak `γ`-harmonic `H¹(Q_L)` Dirichlet lift `u_g ∈ g + H¹₀(Q_L)`. -/
noncomputable def weakScalarDirichletLift {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g : H1Box3 L) : H1Box3 L :=
  (exists_unique_weakScalarDirichletLift hL hc_min hγ g).choose

theorem weakScalarDirichletLift_sub_mem {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g : H1Box3 L) :
    weakScalarDirichletLift hL hc_min hγ g - g ∈ H10Box3 L hL :=
  (exists_unique_weakScalarDirichletLift hL hc_min hγ g).choose_spec.1.1

theorem weakScalarDirichletLift_harmonic {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g : H1Box3 L) :
    ∀ e ∈ H10Box3 L hL, h1ScalarBilin L γ (weakScalarDirichletLift hL hc_min hγ g) e = 0 :=
  (exists_unique_weakScalarDirichletLift hL hc_min hγ g).choose_spec.1.2

theorem weakScalarDirichletLift_unique {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    {g u : H1Box3 L} (htr : u - g ∈ H10Box3 L hL)
    (hharm : ∀ e ∈ H10Box3 L hL, h1ScalarBilin L γ u e = 0) :
    u = weakScalarDirichletLift hL hc_min hγ g :=
  (exists_unique_weakScalarDirichletLift hL hc_min hγ g).choose_spec.2 u ⟨htr, hharm⟩

theorem weakScalarDirichletLift_congr_trace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    {g₁ g₂ : H1Box3 L} (htr : g₁ - g₂ ∈ H10Box3 L hL) :
    weakScalarDirichletLift hL hc_min hγ g₁ = weakScalarDirichletLift hL hc_min hγ g₂ := by
  refine weakScalarDirichletLift_unique hL hc_min hγ ?_
    (weakScalarDirichletLift_harmonic hL hc_min hγ g₁)
  have hsplit : weakScalarDirichletLift hL hc_min hγ g₁ - g₂ =
      (weakScalarDirichletLift hL hc_min hγ g₁ - g₁) + (g₁ - g₂) := by abel
  rw [hsplit]
  exact (H10Box3 L hL).add_mem (weakScalarDirichletLift_sub_mem hL hc_min hγ g₁) htr

/-- **Weak Conormal Dirichlet-to-Neumann Pairing on `H¹(Q_L)` for Measurable `L^∞`
Conductivities:** `⟨Λ_γ g, h⟩ := ∫_{Q_L} γ(x) (∇u_g(x) · ∇h(x)) dx`. -/
noncomputable def weakScalarDtNPairing {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g h : H1Box3 L) : ℝ :=
  h1ScalarBilin L γ (weakScalarDirichletLift hL hc_min hγ g) h

theorem weakScalarDtNPairing_eq_energy {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g h : H1Box3 L) :
    weakScalarDtNPairing hL hc_min hγ g h =
      h1ScalarBilin L γ (weakScalarDirichletLift hL hc_min hγ g)
        (weakScalarDirichletLift hL hc_min hγ h) := by
  unfold weakScalarDtNPairing
  set ug := weakScalarDirichletLift hL hc_min hγ g
  set uh := weakScalarDirichletLift hL hc_min hγ h
  have hdiff : h1ScalarBilin L γ ug (uh - h) = 0 :=
    weakScalarDirichletLift_harmonic hL hc_min hγ g (uh - h)
      (weakScalarDirichletLift_sub_mem hL hc_min hγ h)
  rw [h1ScalarBilin_sub_right hL hc_min hγ] at hdiff
  linarith

theorem weakScalarDtNPairing_symm {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g h : H1Box3 L) :
    weakScalarDtNPairing hL hc_min hγ g h = weakScalarDtNPairing hL hc_min hγ h g := by
  rw [weakScalarDtNPairing_eq_energy, weakScalarDtNPairing_eq_energy, h1ScalarBilin_symm]

theorem weakScalarDtNPairing_congr_trace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    {g₁ g₂ h₁ h₂ : H1Box3 L} (hg : g₁ - g₂ ∈ H10Box3 L hL) (hh : h₁ - h₂ ∈ H10Box3 L hL) :
    weakScalarDtNPairing hL hc_min hγ g₁ h₁ = weakScalarDtNPairing hL hc_min hγ g₂ h₂ := by
  rw [weakScalarDtNPairing_eq_energy, weakScalarDtNPairing_eq_energy,
    weakScalarDirichletLift_congr_trace hL hc_min hγ hg,
    weakScalarDirichletLift_congr_trace hL hc_min hγ hh]

theorem weakScalarDirichletLift_add {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g₁ g₂ : H1Box3 L) :
    weakScalarDirichletLift hL hc_min hγ (g₁ + g₂) =
      weakScalarDirichletLift hL hc_min hγ g₁ + weakScalarDirichletLift hL hc_min hγ g₂ := by
  symm
  refine weakScalarDirichletLift_unique hL hc_min hγ ?_ ?_
  · have hsplit : (weakScalarDirichletLift hL hc_min hγ g₁ +
        weakScalarDirichletLift hL hc_min hγ g₂) - (g₁ + g₂) =
        (weakScalarDirichletLift hL hc_min hγ g₁ - g₁) +
          (weakScalarDirichletLift hL hc_min hγ g₂ - g₂) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).add_mem (weakScalarDirichletLift_sub_mem hL hc_min hγ g₁)
      (weakScalarDirichletLift_sub_mem hL hc_min hγ g₂)
  · intro e he
    rw [h1ScalarBilin_add_left hL hc_min hγ,
      weakScalarDirichletLift_harmonic hL hc_min hγ g₁ e he,
      weakScalarDirichletLift_harmonic hL hc_min hγ g₂ e he, add_zero]

theorem weakScalarDirichletLift_sub {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g₁ g₂ : H1Box3 L) :
    weakScalarDirichletLift hL hc_min hγ (g₁ - g₂) =
      weakScalarDirichletLift hL hc_min hγ g₁ - weakScalarDirichletLift hL hc_min hγ g₂ := by
  symm
  refine weakScalarDirichletLift_unique hL hc_min hγ ?_ ?_
  · have hsplit : (weakScalarDirichletLift hL hc_min hγ g₁ -
        weakScalarDirichletLift hL hc_min hγ g₂) - (g₁ - g₂) =
        (weakScalarDirichletLift hL hc_min hγ g₁ - g₁) -
          (weakScalarDirichletLift hL hc_min hγ g₂ - g₂) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).sub_mem (weakScalarDirichletLift_sub_mem hL hc_min hγ g₁)
      (weakScalarDirichletLift_sub_mem hL hc_min hγ g₂)
  · intro e he
    rw [h1ScalarBilin_sub_left hL hc_min hγ,
      weakScalarDirichletLift_harmonic hL hc_min hγ g₁ e he,
      weakScalarDirichletLift_harmonic hL hc_min hγ g₂ e he, sub_zero]

theorem weakScalarDtNPairing_polarize {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    (g h : H1Box3 L) :
    4 * weakScalarDtNPairing hL hc_min hγ g h =
      weakScalarDtNPairing hL hc_min hγ (g + h) (g + h) -
        weakScalarDtNPairing hL hc_min hγ (g - h) (g - h) := by
  unfold weakScalarDtNPairing
  rw [weakScalarDirichletLift_add, weakScalarDirichletLift_sub,
    h1ScalarBilin_add_left hL hc_min hγ, h1ScalarBilin_add_right hL hc_min hγ,
    h1ScalarBilin_add_right hL hc_min hγ, h1ScalarBilin_sub_left hL hc_min hγ,
    h1ScalarBilin_sub_right hL hc_min hγ, h1ScalarBilin_sub_right hL hc_min hγ]
  have hsym := weakScalarDtNPairing_symm hL hc_min hγ g h
  unfold weakScalarDtNPairing at hsym
  linarith

/-- **Variational Dirichlet Energy Minimization Identity (`Definition 1.1` = Diagonal DtN):**
For ANY measurable uniformly elliptic `γ` and ANY competitor `w ∈ g + H¹₀(Q_L)`:
`B_γ(w, w) - ⟨Λ_γ g, g⟩ = B_γ(w - u_g, w - u_g) ≥ 0`. -/
theorem weakScalar_dirichlet_energy_gap_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : IsMeasurableElliptic L c_min C_max γ)
    {g w : H1Box3 L} (htr : w - g ∈ H10Box3 L hL) :
    let ug := weakScalarDirichletLift hL hc_min hγ g
    h1ScalarBilin L γ w w - weakScalarDtNPairing hL hc_min hγ g g =
      h1ScalarBilin L γ (w - ug) (w - ug) := by
  intro ug
  have he_mem : w - ug ∈ H10Box3 L hL := by
    have hsplit : w - ug = (w - g) - (ug - g) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).sub_mem htr (weakScalarDirichletLift_sub_mem hL hc_min hγ g)
  have h0 : h1ScalarBilin L γ ug (w - ug) = 0 :=
    weakScalarDirichletLift_harmonic hL hc_min hγ g (w - ug) he_mem
  have h0' : h1ScalarBilin L γ (w - ug) ug = 0 := by
    rw [h1ScalarBilin_symm]; exact h0
  rw [weakScalarDtNPairing_eq_energy]
  have hw_eq : w = ug + (w - ug) := by abel
  conv_lhs => rw [hw_eq]
  rw [h1ScalarBilin_add_left hL hc_min hγ, h1ScalarBilin_add_right hL hc_min hγ,
    h1ScalarBilin_add_right hL hc_min hγ, h0, h0']
  ring

/-- Discontinuous two-layer `L^∞` step conductivity `γ_step(x) = if x₀ ≤ 0 then 1 else 2`. -/
noncomputable def stepConductivity3D (x : R3) : ℝ :=
  if x 0 ≤ 0 then 1 else 2

/-- Non-vacuity on discontinuous `L^∞` conductivities + non-`C²`-solvable corner trace:
`stepConductivity3D` is measurable uniformly elliptic on `Q_L` (`1 ≤ γ_step ≤ 2`) and admits a
unique weak-`H¹(Q_L)` Dirichlet lift for `cornerSqTrace L`. -/
theorem step_conductivity_corner_trace_solvable {L : ℝ} (hL : 0 < L) :
    IsMeasurableElliptic L 1 2 stepConductivity3D ∧
      ∃! u : H1Box3 L,
        u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
          H10Box3 L hL ∧
        ∀ e ∈ H10Box3 L hL, h1ScalarBilin L stepConductivity3D u e = 0 := by
  have hmeas_set : MeasurableSet {x : R3 | x 0 ≤ 0} :=
    measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).measurable measurable_const
  have hγ : IsMeasurableElliptic L 1 2 stepConductivity3D := by
    refine ⟨?_, fun x _ => ?_⟩
    · unfold stepConductivity3D
      exact (Measurable.ite hmeas_set measurable_const measurable_const).aestronglyMeasurable
    · unfold stepConductivity3D
      split_ifs <;> constructor <;> norm_num
  exact ⟨hγ, exists_unique_weakScalarDirichletLift hL zero_lt_one hγ
    (embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)))⟩

/-! ## Section 2: Proposition 5.1 — Liouville Multiplier DtN Invisibility Gauge -/

/-- **Exact Pointwise Vector Quotient Identity (`Proposition 5.1`):**
For `ρ ≠ 0` and `v = c_u + (u - c_u) / ρ` (`∇v = (ρ ∇u - δ (u - c_u) ∇w) / ρ²`),
`ρ² (∇v · ∇φ) = ∇u · (ρ ∇φ + δ φ ∇w) - δ (∇w · ((u - c_u) ∇φ + φ ∇u))`. -/
theorem liouville_quotient_grad_id {ρ δ u_mc φ_val : ℝ} (hρ : ρ ≠ 0)
    (gu gw gφ : Fin 3 → ℝ) (i : Fin 3) :
    ρ ^ 2 * (((ρ * gu i - δ * u_mc * gw i) / ρ ^ 2) * gφ i) =
      gu i * (ρ * gφ i + δ * φ_val * gw i) -
        δ * (gw i * (u_mc * gφ i + φ_val * gu i)) := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [← mul_assoc (ρ ^ 2), mul_div_cancel₀ _ hρ2]
  ring

lemma norm_boxPoint_ge_abs (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    |t| ≤ ‖boxPoint b3 j t y‖ := by
  have h1 := abs_real_inner_le_norm (b3 j) (boxPoint b3 j t y)
  rw [boxPoint_inner_same b3 j t y, b3.norm_eq_one j, one_mul] at h1
  exact h1

/-- Smooth radial interior bump `1` on `closedBall 0 r_in` and `0` outside `ball 0 r_out`. -/
def boxInnerBump (r_in r_out : ℝ) (hr_pos : 0 < r_in) (hr_lt : r_in < r_out) :
    ContDiffBump (0 : R3) :=
  ⟨r_in, r_out, hr_pos, hr_lt⟩

/-- Smooth boundary-collar cutoff `1 - boxInnerBump`, equal to `0` on `closedBall 0 r_in` and `1`
for `‖x‖ ≥ r_out` (including all 6 faces of `∂Q_L` whenever `r_out < L / 2`). -/
noncomputable def boxCollarCutoff (r_in r_out : ℝ) (hr_pos : 0 < r_in) (hr_lt : r_in < r_out)
    (x : R3) : ℝ :=
  1 - boxInnerBump r_in r_out hr_pos hr_lt x

lemma contDiff_boxCollarCutoff {r_in r_out : ℝ} (hr_pos : 0 < r_in) (hr_lt : r_in < r_out)
    {n : ℕ∞} : ContDiff ℝ n (boxCollarCutoff r_in r_out hr_pos hr_lt) :=
  contDiff_const.sub (boxInnerBump r_in r_out hr_pos hr_lt).contDiff

lemma boxCollarCutoff_eq_zero_of_le {r_in r_out : ℝ} (hr_pos : 0 < r_in) (hr_lt : r_in < r_out)
    {x : R3} (hx : ‖x‖ ≤ r_in) :
    boxCollarCutoff r_in r_out hr_pos hr_lt x = 0 := by
  unfold boxCollarCutoff
  have h1 : boxInnerBump r_in r_out hr_pos hr_lt x = 1 := by
    unfold boxInnerBump
    exact ContDiffBump.one_of_mem_closedBall _
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  rw [h1, sub_self]

lemma boxCollarCutoff_eq_one_of_ge {r_in r_out : ℝ} (hr_pos : 0 < r_in) (hr_lt : r_in < r_out)
    {x : R3} (hx : r_out ≤ ‖x‖) :
    boxCollarCutoff r_in r_out hr_pos hr_lt x = 1 := by
  unfold boxCollarCutoff
  have h0 : boxInnerBump r_in r_out hr_pos hr_lt x = 0 := by
    unfold boxInnerBump
    exact ContDiffBump.zero_of_le_dist _
      (by simpa [dist_zero_right] using hx)
  rw [h0, sub_zero]

lemma vanishesBoxBdryR_sub_collarCutoff_mul {L r_in r_out : ℝ} (hL : 0 < L)
    (hr_pos : 0 < r_in) (hr_lt : r_in < r_out) (hr_out : r_out < L / 2) (h : R3 → ℝ) :
    VanishesBoxBdryR L (fun x => h x - boxCollarCutoff r_in r_out hr_pos hr_lt x * h x) := by
  intro j y _
  dsimp only
  have hp_norm : r_out ≤ ‖boxPoint b3 j (L / 2) y‖ :=
    hr_out.le.trans ((abs_of_pos (half_pos hL)).symm.le.trans
      (norm_boxPoint_ge_abs j (L / 2) y))
  have hn_norm : r_out ≤ ‖boxPoint b3 j (-L / 2) y‖ := by
    have habs : |-L / 2| = L / 2 := by
      rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]
    exact hr_out.le.trans (habs.symm.le.trans (norm_boxPoint_ge_abs j (-L / 2) y))
  rw [boxCollarCutoff_eq_one_of_ge hr_pos hr_lt hp_norm,
    boxCollarCutoff_eq_one_of_ge hr_pos hr_lt hn_norm, one_mul, one_mul, sub_self, sub_self]
  exact ⟨rfl, rfl⟩

lemma gradVec_collarCutoff_mul_eq_zero_of_lt {r_in r_out : ℝ}
    (hr_pos : 0 < r_in) (hr_lt : r_in < r_out) (h : R3 → ℝ)
    {x : R3} (hx : ‖x‖ < r_in) (i : Fin 3) :
    gradVec (fun z => boxCollarCutoff r_in r_out hr_pos hr_lt z * h z) x i = 0 := by
  have hev : (fun z => boxCollarCutoff r_in r_out hr_pos hr_lt z * h z) =ᶠ[𝓝 x]
      (fun _ : R3 => (0 : ℝ)) := by
    have hmem : Metric.ball (0 : R3) r_in ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    filter_upwards [hmem] with z hz
    have hle : ‖z‖ ≤ r_in :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < r_in).le
    rw [boxCollarCutoff_eq_zero_of_le hr_pos hr_lt hle, zero_mul]
  have hfd : HasFDerivAt (fun z => boxCollarCutoff r_in r_out hr_pos hr_lt z * h z)
      (0 : R3 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  unfold gradVec
  rw [hfd.fderiv]
  simp

/-- Bundled interior-supported bounded `H¹₀(Q_L) ∩ L^∞(Q_L)` multiplier `(w, W)` supported in
`Metric.closedBall 0 r_0` (`0 < r_0 < L / 2`), approximated uniformly on `closedBox3 L` and in
`H1Box3 L` by `C²` functions `w_seq k` supported in `Metric.closedBall 0 r_0` (modeling the binary
tree dipole limit `w_N → w` of `arXiv:2612.17170v3` §5.3). -/
structure InteriorBoundedH10 (L : ℝ) (hL : 0 < L) (r_0 M_w : ℝ) where
  w : R3 → ℝ
  W : H1Box3 L
  w_seq : ℕ → R3 → ℝ
  hw_seq_cd2 : ∀ k : ℕ, ContDiff ℝ 2 (w_seq k)
  hw_seq_supp : ∀ (k : ℕ) (x : R3), r_0 < ‖x‖ → w_seq k x = 0
  hw_seq_bd : ∀ (k : ℕ) (x : R3), |w_seq k x| ≤ M_w
  hw_supp : ∀ x : R3, r_0 < ‖x‖ → w x = 0
  hw_bd : ∀ x : R3, |w x| ≤ M_w
  hw_unif : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ x ∈ closedBox3 L, |w_seq k x - w x| ≤ ε
  hW_tendsto : Tendsto
    (fun k : ℕ => embH1 L hL (w_seq k) ((hw_seq_cd2 k).of_le (by norm_num)))
    atTop (𝓝 W)

lemma InteriorBoundedH10.vanishes_seq {L r_0 M_w : ℝ} {hL : 0 < L}
    (P : InteriorBoundedH10 L hL r_0 M_w) (hr0 : r_0 < L / 2) (k : ℕ) :
    VanishesBoxBdryR L (P.w_seq k) := by
  intro j y _
  have hp : r_0 < ‖boxPoint b3 j (L / 2) y‖ :=
    hr0.trans_le ((abs_of_pos (half_pos hL)).symm.le.trans (norm_boxPoint_ge_abs j (L / 2) y))
  have hn : r_0 < ‖boxPoint b3 j (-L / 2) y‖ := by
    have habs : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]
    exact hr0.trans_le (habs.symm.le.trans (norm_boxPoint_ge_abs j (-L / 2) y))
  exact ⟨P.hw_seq_supp k _ hp, P.hw_seq_supp k _ hn⟩

lemma InteriorBoundedH10.W_mem_H10 {L r_0 M_w : ℝ} {hL : 0 < L}
    (P : InteriorBoundedH10 L hL r_0 M_w) (hr0 : r_0 < L / 2) :
    P.W ∈ H10Box3 L hL :=
  (isClosed_H10Box3 L hL).mem_of_tendsto P.hW_tendsto
    (Eventually.of_forall fun k =>
      embH1_mem_H10Box3 hL (P.hw_seq_cd2 k) (P.vanishes_seq hr0 k))

lemma InteriorBoundedH10.tendsto_pointwise {L r_0 M_w : ℝ} {hL : 0 < L}
    (P : InteriorBoundedH10 L hL r_0 M_w) {x : R3} (hx : x ∈ closedBox3 L) :
    Tendsto (fun k : ℕ => P.w_seq k x) atTop (𝓝 (P.w x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := P.hw_unif (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hK k hk x hx) (half_lt_self hε)

lemma InteriorBoundedH10.w_aestronglyMeasurable {L r_0 M_w : ℝ} {hL : 0 < L}
    (P : InteriorBoundedH10 L hL r_0 M_w) :
    AEStronglyMeasurable P.w (μBox3 L) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (P.hw_seq_cd2 k).continuous.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  exact Eventually.of_forall fun x hx =>
    P.tendsto_pointwise (boxSetND_subset_closedBox3 L hx)

private lemma h1Ambient_norm_sq_eq (L : ℝ) (F : H1Ambient L) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂(μBox3 L) := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

private lemma euclid_coord_abs_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (idx : Fin n) :
    |v idx| ≤ ‖v‖ := by
  have hsq : |v idx| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ‖v idx‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ idx)
    simpa [Real.norm_eq_abs] using h1
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hroot

lemma InteriorBoundedH10.val_ae_eq {L r_0 M_w : ℝ} {hL : 0 < L}
    (P : InteriorBoundedH10 L hL r_0 M_w) :
    ∀ᵐ x ∂(μBox3 L), (P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 = P.w x := by
  have hint_diff : Integrable
      (fun x => ((P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 - P.w x) ^ 2) (μBox3 L) := by
    have hW0_m : AEStronglyMeasurable
        (fun x => (P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0) (μBox3 L) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable P.W.1)
    have hmeas := ((hW0_m.sub P.w_aestronglyMeasurable).pow 2)
    have hint_W : Integrable (fun x => ‖P.W.1 x‖ ^ 2) (μBox3 L) := by
      simpa [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) P.W.1 P.W.1
    have hint_c : Integrable (fun _ : R3 => 2 * M_w ^ 2) (μBox3 L) := integrable_const _
    refine ((hint_W.const_mul 2).add hint_c).mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hc0 : |(P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0| ≤ ‖P.W.1 x‖ :=
      euclid_coord_abs_le_norm (P.W.1 x) 0
    have hs1 : ((P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 ≤ ‖P.W.1 x‖ ^ 2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc0 2)
    have hs2 : (P.w x) ^ 2 ≤ M_w ^ 2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (P.hw_bd x) 2)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 + P.w x)]
  have hzero : ∫ x, ((P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 - P.w x) ^ 2 ∂(μBox3 L) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set V_box : ℝ := ((μBox3 L) Set.univ).toReal
    have hVp1 : 0 < V_box + 1 :=
      add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    have h4Vp1 : 0 < 4 * (V_box + 1) := mul_pos (by norm_num) hVp1
    set η : ℝ := Real.sqrt (ε / (4 * (V_box + 1)))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hε h4Vp1)
    obtain ⟨K₁, hK₁⟩ := P.hw_unif η hη_pos
    have hW_m := Metric.tendsto_atTop.mp P.hW_tendsto (Real.sqrt (ε / 4))
      (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨K₂, hK₂⟩ := hW_m
    set k : ℕ := max K₁ K₂
    set W_k : H1Box3 L := embH1 L hL (P.w_seq k) ((P.hw_seq_cd2 k).of_le (by norm_num))
    have hWk_lt : ‖(P.W - W_k).1‖ < Real.sqrt (ε / 4) := by
      simpa [dist_eq_norm, norm_sub_rev] using hK₂ k (le_max_right K₁ K₂)
    have hint_d : Integrable (fun x => ‖(P.W - W_k).1 x‖ ^ 2) (μBox3 L) := by
      simpa [real_inner_self_eq_norm_sq] using
        L2.integrable_inner (𝕜 := ℝ) (P.W - W_k).1 (P.W - W_k).1
    have hpt : ∀ᵐ x ∂(μBox3 L),
        ((P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 - P.w x) ^ 2 ≤
          2 * ‖(P.W - W_k).1 x‖ ^ 2 + 2 * η ^ 2 := by
      have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
        rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
        exact Eventually.of_forall fun x hx => boxSetND_subset_closedBox3 L hx
      filter_upwards [Lp.coeFn_sub P.W.1 W_k.1,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((P.hw_seq_cd2 k).of_le (by norm_num)))).coeFn_toLp,
        hbox] with x hsub hWk_coe hx_box
      have h1 : (P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 - P.w_seq k x =
          ((P.W - W_k).1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
        change _ = (P.W.1 - W_k.1) x 0
        rw [hsub, Pi.sub_apply]
        dsimp only [W_k, embH1]
        rw [hWk_coe]; simp [jet4]
      have hc0 : |((P.W - W_k).1 x : EuclideanSpace ℝ (Fin 4)) 0| ≤ ‖(P.W - W_k).1 x‖ :=
        euclid_coord_abs_le_norm ((P.W - W_k).1 x) 0
      have hs1 : (((P.W - W_k).1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 ≤ ‖(P.W - W_k).1 x‖ ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc0 2)
      have hs2 : (P.w_seq k x - P.w x) ^ 2 ≤ η ^ 2 :=
        (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (hK₁ k (le_max_left K₁ K₂) x hx_box) 2)
      have hsplit : (P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 - P.w x =
          ((P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 - P.w_seq k x) + (P.w_seq k x - P.w x) := by
        ring
      rw [hsplit, h1]
      nlinarith [sq_nonneg (((P.W - W_k).1 x : EuclideanSpace ℝ (Fin 4)) 0 -
        (P.w_seq k x - P.w x))]
    have hm := integral_mono_ae hint_diff ((hint_d.const_mul 2).add (integrable_const _)) hpt
    change ∫ x, ((P.W.1 x : EuclideanSpace ℝ (Fin 4)) 0 - P.w x) ^ 2 ∂(μBox3 L) ≤
      ∫ x, (2 * ‖(P.W - W_k).1 x‖ ^ 2 + 2 * η ^ 2) ∂(μBox3 L) at hm
    rw [integral_add (hint_d.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, ← h1Ambient_norm_sq_eq] at hm
    have hp1 : 2 * ‖(P.W - W_k).1‖ ^ 2 ≤ ε / 2 := by
      have hsq : ‖(P.W - W_k).1‖ ^ 2 ≤ (Real.sqrt (ε / 4)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hWk_lt.le 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hp2 : V_box * (2 * η ^ 2) ≤ ε / 2 := by
      have hη2 : η ^ 2 = ε / (4 * (V_box + 1)) :=
        Real.sq_sqrt (div_pos hε h4Vp1).le
      rw [hη2]
      have hle : V_box ≤ V_box + 1 := by linarith
      have hdiv : V_box / (V_box + 1) ≤ 1 := (div_le_one hVp1).mpr hle
      calc V_box * (2 * (ε / (4 * (V_box + 1))))
          = (ε / 2) * (V_box / (V_box + 1)) := by
              have hne : V_box + 1 ≠ 0 := hVp1.ne'
              field_simp [hne]; ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ε / 2 := mul_one _
    have hVb_def : (μBox3 L).real Set.univ = V_box := rfl
    rw [hVb_def] at hm
    linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hint_diff).mp hzero
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

private lemma mulSmoothH1_embH1_eq {L : ℝ} (hL : 0 < L) {ψ g : R3 → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hg : ContDiff ℝ 2 g) :
    mulSmoothH1 L hL ψ hψ (embH1 L hL g (hg.of_le (by norm_num))) =
      embH1 L hL (fun x => ψ x * g x) ((hψ.mul hg).of_le (by norm_num)) := by
  have hψg1 : ContDiff ℝ 1 (fun x => ψ x * g x) := (hψ.mul hg).of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  apply Subtype.ext; apply Lp.ext
  filter_upwards [mulSmoothH1_coeFn L hL ψ hψ (embH1 L hL g hg1),
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hg1)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hψg1)).coeFn_toLp] with x h1 h2 h3
  rw [h1]
  change mulSmoothJet4 ψ x
    (((memLp_two_μBox3_of_continuous L (continuous_jet4 hg1)).toLp (jet4 g)) x) =
    ((memLp_two_μBox3_of_continuous L (continuous_jet4 hψg1)).toLp
      (jet4 (fun z => ψ z * g z))) x
  rw [h2, h3]
  ext idx; refine Fin.cases (by simp [mulSmoothJet4, jet4]) (fun j => ?_) idx
  have hpg : gradVec (fun z => ψ z * g z) x j = ψ x * gradVec g x j + g x * gradVec ψ x j := by
    unfold gradVec
    have hfd := ((hψ.differentiable (by norm_num) x).hasFDerivAt.mul
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have hfun : (fun z => ψ z * g z) = ψ * g := rfl
    rw [hfun, hfd]; simp [smul_eq_mul]
  simp only [mulSmoothJet4, jet4, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ, hpg]

private lemma mulSmoothH1_mem_H10_of_vanishes_mul {L : ℝ} (hL : 0 < L)
    {ψ g : R3 → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ_bdry : VanishesBoxBdryR L ψ)
    (hg : ContDiff ℝ 2 g) {U : H1Box3 L}
    (hU_tr : U - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL) (c_u : ℝ) :
    mulSmoothH1 L hL ψ hψ (U - embH1 L hL (fun _ => c_u) contDiff_const) ∈ H10Box3 L hL := by
  have hgc2 : ContDiff ℝ 2 (fun x => g x - c_u) := hg.sub contDiff_const
  have hsub_emb : embH1 L hL (fun x => g x - c_u) (hgc2.of_le (by norm_num)) =
      embH1 L hL g (hg.of_le (by norm_num)) -
        embH1 L hL (fun _ => c_u) contDiff_const :=
    embH1_sub hL (hg.of_le (by norm_num)) contDiff_const
  have hsplit : U - embH1 L hL (fun _ => c_u) contDiff_const =
      (U - embH1 L hL g (hg.of_le (by norm_num))) +
        embH1 L hL (fun x => g x - c_u) (hgc2.of_le (by norm_num)) := by
    rw [hsub_emb]; abel
  rw [hsplit, map_add]
  have h1 : mulSmoothH1 L hL ψ hψ (U - embH1 L hL g (hg.of_le (by norm_num))) ∈ H10Box3 L hL :=
    mulSmoothH1_mem_H10Box3 hL hψ hU_tr
  have h2 : mulSmoothH1 L hL ψ hψ
      (embH1 L hL (fun x => g x - c_u) (hgc2.of_le (by norm_num))) ∈ H10Box3 L hL := by
    rw [mulSmoothH1_embH1_eq hL hψ hgc2]
    refine embH1_mem_H10Box3 hL (hψ.mul hgc2) fun j y hy => ?_
    obtain ⟨hp, hn⟩ := hψ_bdry j y hy
    exact ⟨by simp [hp], by simp [hn]⟩
  exact (H10Box3 L hL).add_mem h1 h2

private lemma euclid4_norm_sq_le_four_mul (v : EuclideanSpace ℝ (Fin 4)) {B : ℝ}
    (h0 : |v 0| ≤ B) (h1 : ∀ j : Fin 3, |v j.succ| ≤ B) :
    ‖v‖ ^ 2 ≤ 4 * B ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h0
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs]
  have hs0 : |v 0| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsj : ∀ j : Fin 3, |v j.succ| ^ 2 ≤ B ^ 2 :=
    fun j => pow_le_pow_left₀ (abs_nonneg _) (h1 j) 2
  have hsum3 : (∑ j : Fin 3, |v j.succ| ^ 2) ≤ 3 * B ^ 2 := by
    calc (∑ j : Fin 3, |v j.succ| ^ 2) ≤ ∑ _j : Fin 3, B ^ 2 :=
          Finset.sum_le_sum fun j _ => hsj j
      _ = 3 * B ^ 2 := by simp
  linarith

private lemma rho_sq_inv_abs_le_four {ρ : ℝ} (h : 1 / 2 < ρ) : |(ρ ^ 2)⁻¹| ≤ 4 := by
  have hsq : (1 / 4 : ℝ) ≤ ρ ^ 2 := by nlinarith
  rw [abs_of_pos (inv_pos.mpr (by linarith))]
  have hle := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq
  norm_num at hle ⊢
  exact hle

private lemma psi_inv_diff_le {δ w₁ w₂ η : ℝ} (hw : |w₁ - w₂| ≤ η)
    (h1 : 1 / 2 < 1 + δ * w₁) (h2 : 1 / 2 < 1 + δ * w₂) :
    |((1 + δ * w₁)⁻¹ - 1) - ((1 + δ * w₂)⁻¹ - 1)| ≤ 4 * |δ| * η := by
  have hne1 : 1 + δ * w₁ ≠ 0 := by linarith
  have hne2 : 1 + δ * w₂ ≠ 0 := by linarith
  have hid : ((1 + δ * w₁)⁻¹ - 1) - ((1 + δ * w₂)⁻¹ - 1) =
      -δ * (w₁ - w₂) / ((1 + δ * w₁) * (1 + δ * w₂)) := by
    rw [sub_sub_sub_cancel_right, inv_sub_inv hne1 hne2]
    congr 1; ring
  have hpos : 0 < (1 + δ * w₁) * (1 + δ * w₂) := mul_pos (by linarith) (by linarith)
  have habs : |(1 + δ * w₁) * (1 + δ * w₂)| = (1 + δ * w₁) * (1 + δ * w₂) := abs_of_pos hpos
  rw [hid, abs_div, abs_mul, abs_neg, habs]
  have hden : (1 / 4 : ℝ) ≤ (1 + δ * w₁) * (1 + δ * w₂) := by nlinarith
  have hη : 0 ≤ η := (abs_nonneg _).trans hw
  calc |δ| * |w₁ - w₂| / ((1 + δ * w₁) * (1 + δ * w₂))
      ≤ |δ| * η / (1 / 4) :=
        div_le_div₀ (mul_nonneg (abs_nonneg δ) hη)
          (mul_le_mul_of_nonneg_left hw (abs_nonneg δ)) (by norm_num) hden
    _ = 4 * |δ| * η := by ring

private lemma rho_sq_inv_diff_le {δ w₁ w₂ η : ℝ} (hw : |w₁ - w₂| ≤ η)
    (h1_lo : 1 / 2 < 1 + δ * w₁) (h1_hi : 1 + δ * w₁ < 3 / 2)
    (h2_lo : 1 / 2 < 1 + δ * w₂) (h2_hi : 1 + δ * w₂ < 3 / 2) :
    |((1 + δ * w₁) ^ 2)⁻¹ - ((1 + δ * w₂) ^ 2)⁻¹| ≤ 48 * |δ| * η := by
  set ρ₁ : ℝ := 1 + δ * w₁
  set ρ₂ : ℝ := 1 + δ * w₂
  have hne1 : ρ₁ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hne2 : ρ₂ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hid : (ρ₁ ^ 2)⁻¹ - (ρ₂ ^ 2)⁻¹ = -(ρ₁ + ρ₂) * δ * (w₁ - w₂) / (ρ₁ ^ 2 * ρ₂ ^ 2) := by
    rw [inv_sub_inv hne1 hne2]; congr 1; dsimp only [ρ₁, ρ₂]; ring
  have hp_pos : 0 < ρ₁ ^ 2 * ρ₂ ^ 2 := mul_pos (by nlinarith) (by nlinarith)
  have hs_pos : 0 < ρ₁ + ρ₂ := by linarith
  have habs_p : |ρ₁ ^ 2 * ρ₂ ^ 2| = ρ₁ ^ 2 * ρ₂ ^ 2 := abs_of_pos hp_pos
  have habs_s : |ρ₁ + ρ₂| = ρ₁ + ρ₂ := abs_of_pos hs_pos
  rw [hid, abs_div, abs_mul, abs_mul, abs_neg, habs_p, habs_s]
  have hs1 : (1 / 4 : ℝ) ≤ ρ₁ ^ 2 := by nlinarith
  have hs2 : (1 / 4 : ℝ) ≤ ρ₂ ^ 2 := by nlinarith
  have hden : (1 / 16 : ℝ) ≤ ρ₁ ^ 2 * ρ₂ ^ 2 := by nlinarith
  have hsum3 : ρ₁ + ρ₂ ≤ 3 := by linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans hw
  have hnum : (ρ₁ + ρ₂) * |δ| * |w₁ - w₂| ≤ 3 * |δ| * η := by
    calc (ρ₁ + ρ₂) * |δ| * |w₁ - w₂|
        ≤ 3 * |δ| * |w₁ - w₂| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum3 (abs_nonneg δ))
            (abs_nonneg _)
      _ ≤ 3 * |δ| * η := mul_le_mul_of_nonneg_left hw (by positivity)
  calc (ρ₁ + ρ₂) * |δ| * |w₁ - w₂| / (ρ₁ ^ 2 * ρ₂ ^ 2)
      ≤ (3 * |δ| * η) / (1 / 16) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = 48 * |δ| * η := by ring

private lemma four_avg3_sq_le (a b c : ℝ) :
    4 * (a / 2 + b / 2 + c / 2) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma three_term_abs_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))

private noncomputable def liouvillePsiSeq {L r_0 M_w : ℝ} {hL : 0 < L} (δ : ℝ)
    (P : InteriorBoundedH10 L hL r_0 M_w) (k : ℕ) (x : R3) : ℝ :=
  (1 + δ * P.w_seq k x)⁻¹ - 1

private lemma liouvilleRho_bounds {L r_0 M_w δ : ℝ} {hL : 0 < L}
    (hδ_small : |δ| * M_w < 1 / 2) (P : InteriorBoundedH10 L hL r_0 M_w) (x : R3) :
    1 / 2 < 1 + δ * P.w x ∧ 1 + δ * P.w x < 3 / 2 := by
  have habs : |δ * P.w x| < 1 / 2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (P.hw_bd x) (abs_nonneg δ)) hδ_small
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

private lemma liouvilleRhoSeq_bounds {L r_0 M_w δ : ℝ} {hL : 0 < L}
    (hδ_small : |δ| * M_w < 1 / 2) (P : InteriorBoundedH10 L hL r_0 M_w) (k : ℕ) (x : R3) :
    1 / 2 < 1 + δ * P.w_seq k x ∧ 1 + δ * P.w_seq k x < 3 / 2 := by
  have habs : |δ * P.w_seq k x| < 1 / 2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (P.hw_seq_bd k x) (abs_nonneg δ)) hδ_small
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

private lemma contDiff_liouvillePsiSeq {L r_0 M_w δ : ℝ} {hL : 0 < L}
    (hδ_small : |δ| * M_w < 1 / 2) (P : InteriorBoundedH10 L hL r_0 M_w) (k : ℕ) :
    ContDiff ℝ 2 (liouvillePsiSeq δ P k) :=
  ((contDiff_const.add (contDiff_const.mul (P.hw_seq_cd2 k))).inv fun x => by
    linarith [(liouvilleRhoSeq_bounds hδ_small P k x).1]).sub contDiff_const

private lemma liouvillePsiSeq_supp {L r_0 M_w δ : ℝ} {hL : 0 < L}
    (P : InteriorBoundedH10 L hL r_0 M_w) (k : ℕ) {x : R3} (hx : r_0 < ‖x‖) :
    liouvillePsiSeq δ P k x = 0 := by
  unfold liouvillePsiSeq
  rw [P.hw_seq_supp k x hx, mul_zero, add_zero, inv_one, sub_self]

private lemma vanishesBoxBdryR_liouvillePsiSeq {L r_0 M_w δ : ℝ} {hL : 0 < L}
    (hr0_lt : r_0 < L / 2) (P : InteriorBoundedH10 L hL r_0 M_w) (k : ℕ) :
    VanishesBoxBdryR L (liouvillePsiSeq δ P k) := fun j y _ => by
  have hp : r_0 < ‖boxPoint b3 j (L / 2) y‖ :=
    hr0_lt.trans_le ((abs_of_pos (half_pos hL)).symm.le.trans (norm_boxPoint_ge_abs j (L / 2) y))
  have hn : r_0 < ‖boxPoint b3 j (-L / 2) y‖ := by
    have habs : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]
    exact hr0_lt.trans_le (habs.symm.le.trans (norm_boxPoint_ge_abs j (-L / 2) y))
  exact ⟨liouvillePsiSeq_supp P k hp, liouvillePsiSeq_supp P k hn⟩

private lemma liouvillePsiSeq_grad {L r_0 M_w δ : ℝ} {hL : 0 < L}
    (hδ_small : |δ| * M_w < 1 / 2) (P : InteriorBoundedH10 L hL r_0 M_w)
    (k : ℕ) (x : R3) (j : Fin 3) :
    gradVec (liouvillePsiSeq δ P k) x j =
      -δ * gradVec (P.w_seq k) x j / (1 + δ * P.w_seq k x) ^ 2 := by
  unfold gradVec liouvillePsiSeq
  have hne : 1 + δ * P.w_seq k x ≠ 0 := by
    linarith [(liouvilleRhoSeq_bounds hδ_small P k x).1]
  have h1 : HasFDerivAt (fun z : R3 => 1 + δ * P.w_seq k z)
      (0 + δ • fderiv ℝ (P.w_seq k) x) x :=
    (hasFDerivAt_const (1 : ℝ) x).add
      (((P.hw_seq_cd2 k).differentiable (by norm_num) x).hasFDerivAt.const_mul δ)
  have hinv : HasFDerivAt (fun z : R3 => (1 + δ * P.w_seq k z)⁻¹)
      (-((1 + δ * P.w_seq k x) ^ 2)⁻¹ • (0 + δ • fderiv ℝ (P.w_seq k) x)) x :=
    (hasDerivAt_inv hne).comp_hasFDerivAt x h1
  have hsub : HasFDerivAt (fun z : R3 => (1 + δ * P.w_seq k z)⁻¹ - 1)
      (-((1 + δ * P.w_seq k x) ^ 2)⁻¹ • (0 + δ • fderiv ℝ (P.w_seq k) x) - 0) x :=
    hinv.sub (hasFDerivAt_const (1 : ℝ) x)
  rw [hsub.fderiv]
  simp only [sub_zero, zero_add, smul_apply, smul_eq_mul]
  ring

private noncomputable def liouvilleTargetJet {L r_0 M_w : ℝ} {hL : 0 < L} (δ : ℝ)
    (P : InteriorBoundedH10 L hL r_0 M_w) (U_mc : H1Box3 L) (x : R3) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun idx : Fin 4 =>
    Fin.cases (((1 + δ * P.w x)⁻¹ - 1) * (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0)
      (fun j : Fin 3 =>
        ((1 + δ * P.w x)⁻¹ - 1) * (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) j.succ +
          (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
            (-δ * (P.W.1 x : EuclideanSpace ℝ (Fin 4)) j.succ / (1 + δ * P.w x) ^ 2)) idx)

private lemma exists_liouville_quotient_diff_H10
    {L r_0 M_w δ M_umc c_u : ℝ} (hL : 0 < L) (hr0_lt : r_0 < L / 2)
    (hδ_small : |δ| * M_w < 1 / 2) (hMumc_nn : 0 ≤ M_umc)
    (P : InteriorBoundedH10 L hL r_0 M_w)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) {U : H1Box3 L}
    (hU_tr : U - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL)
    (hUmc_ae_bd : ∀ᵐ x ∂(μBox3 L),
      |((U - embH1 L hL (fun _ => c_u) contDiff_const).1 x :
        EuclideanSpace ℝ (Fin 4)) 0| ≤ M_umc) :
    let U_mc : H1Box3 L := U - embH1 L hL (fun _ => c_u) contDiff_const
    ∃ E_lim : H1Box3 L,
      E_lim ∈ H10Box3 L hL ∧
      (E_lim.1 =ᵐ[μBox3 L] liouvilleTargetJet δ P U_mc) ∧
      Tendsto (fun k : ℕ =>
        mulSmoothH1 L hL (liouvillePsiSeq δ P k)
          (contDiff_liouvillePsiSeq hδ_small P k) U_mc) atTop (𝓝 E_lim) := by
  intro U_mc
  let E_seq : ℕ → H1Box3 L := fun k =>
    mulSmoothH1 L hL (liouvillePsiSeq δ P k) (contDiff_liouvillePsiSeq hδ_small P k) U_mc
  have hE_mem_H10 : ∀ k : ℕ, E_seq k ∈ H10Box3 L hL := fun k =>
    mulSmoothH1_mem_H10_of_vanishes_mul hL (contDiff_liouvillePsiSeq hδ_small P k)
      (vanishesBoxBdryR_liouvillePsiSeq hr0_lt P k) hg hU_tr c_u
  let ρ_fn : R3 → ℝ := fun x => 1 + δ * P.w x
  let ψ_fn : R3 → ℝ := fun x => (ρ_fn x)⁻¹ - 1
  have hψ_abs_le1 : ∀ x : R3, |ψ_fn x| ≤ 1 := fun x => by
    dsimp only [ψ_fn, ρ_fn]
    obtain ⟨h1, h2⟩ := liouvilleRho_bounds hδ_small P x
    rw [abs_le]
    have hinv_lo : (2 / 3 : ℝ) < (1 + δ * P.w x)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
    have hinv_hi : (1 + δ * P.w x)⁻¹ < 2 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    exact ⟨by linarith, by linarith⟩
  have hρ_inv2_le4 : ∀ x : R3, |(ρ_fn x ^ 2)⁻¹| ≤ 4 := fun x =>
    rho_sq_inv_abs_le_four (liouvilleRho_bounds hδ_small P x).1
  have hmeas_target : AEStronglyMeasurable (liouvilleTargetJet δ P U_mc) (μBox3 L) := by
    have hρ_m : AEStronglyMeasurable ρ_fn (μBox3 L) :=
      aestronglyMeasurable_const.add (P.w_aestronglyMeasurable.const_mul δ)
    have hψ_m : AEStronglyMeasurable ψ_fn (μBox3 L) := hρ_m.inv₀.sub aestronglyMeasurable_const
    have hρ2_inv_m : AEStronglyMeasurable (fun x => (ρ_fn x ^ 2)⁻¹) (μBox3 L) :=
      (hρ_m.pow 2).inv₀
    have hU_idx : ∀ idx : Fin 4,
        AEStronglyMeasurable (fun x => (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) idx) (μBox3 L) :=
      fun idx => (EuclideanSpace.proj (𝕜 := ℝ) idx).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable U_mc.1)
    have hW_idx : ∀ idx : Fin 4,
        AEStronglyMeasurable (fun x => (P.W.1 x : EuclideanSpace ℝ (Fin 4)) idx) (μBox3 L) :=
      fun idx => (EuclideanSpace.proj (𝕜 := ℝ) idx).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable P.W.1)
    have hsum_eq : liouvilleTargetJet δ P U_mc = ∑ idx : Fin 4,
        (fun x => (liouvilleTargetJet δ P U_mc x idx) • EuclideanSpace.single idx (1 : ℝ)) := by
      funext x; ext k; simp [Pi.single_apply, Finset.sum_apply]
    rw [hsum_eq]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun idx _ => ?_
    have hcoord : AEStronglyMeasurable
        (fun x => liouvilleTargetJet δ P U_mc x idx) (μBox3 L) := by
      refine Fin.cases ?_ (fun j => ?_) idx
      · dsimp only [liouvilleTargetJet, WithLp.ofLp_toLp, Fin.cases_zero]
        exact hψ_m.mul (hU_idx 0)
      · have hfun_eq :
            (fun x => ((1 + δ * P.w x)⁻¹ - 1) * (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) j.succ +
              (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
                (-δ * (P.W.1 x : EuclideanSpace ℝ (Fin 4)) j.succ / (1 + δ * P.w x) ^ 2)) =
            fun x => ψ_fn x * (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) j.succ +
              (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
                ((-δ * (P.W.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) * (ρ_fn x ^ 2)⁻¹) := by
          funext x; dsimp only [ψ_fn, ρ_fn]; ring
        dsimp only [liouvilleTargetJet, WithLp.ofLp_toLp, Fin.cases_succ]
        rw [hfun_eq]
        exact (hψ_m.mul (hU_idx j.succ)).add
          ((hU_idx 0).mul (((hW_idx j.succ).const_mul (-δ)).mul hρ2_inv_m))
    exact hcoord.smul_const _
  have hδM_nn : 0 ≤ |δ| * M_umc := mul_nonneg (abs_nonneg δ) hMumc_nn
  have hmem_target : MemLp (liouvilleTargetJet δ P U_mc) 2 (μBox3 L) := by
    set C_dom : ℝ := 2 * (1 + 4 * |δ| * M_umc)
    have hCdom_nn : 0 ≤ C_dom := by
      have : C_dom = 2 + 8 * (|δ| * M_umc) := by dsimp only [C_dom]; ring
      linarith only [this, hδM_nn]
    refine (((Lp.memLp U_mc.1).norm.add (Lp.memLp P.W.1).norm).const_mul C_dom).mono'
      hmeas_target ?_
    filter_upwards [hUmc_ae_bd] with x hxU
    dsimp only [Pi.add_apply]
    have hU_nn : 0 ≤ ‖U_mc.1 x‖ := norm_nonneg (U_mc.1 x)
    have hW_nn : 0 ≤ ‖P.W.1 x‖ := norm_nonneg (P.W.1 x)
    have hcross_U : 0 ≤ (4 * (|δ| * M_umc)) * ‖U_mc.1 x‖ :=
      mul_nonneg (mul_nonneg (by norm_num) hδM_nn) hU_nn
    have hcross_W : 0 ≤ (4 * (|δ| * M_umc)) * ‖P.W.1 x‖ :=
      mul_nonneg (mul_nonneg (by norm_num) hδM_nn) hW_nn
    have hle_B : ∀ idx : Fin 4,
        |liouvilleTargetJet δ P U_mc x idx| ≤
          (1 + 4 * |δ| * M_umc) * (‖U_mc.1 x‖ + ‖P.W.1 x‖) := by
      intro idx
      refine Fin.cases ?_ (fun j => ?_) idx
      · dsimp only [liouvilleTargetJet, WithLp.ofLp_toLp, Fin.cases_zero]
        rw [abs_mul]
        have h1 : |ψ_fn x| * |(U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0| ≤ 1 * ‖U_mc.1 x‖ :=
          mul_le_mul (hψ_abs_le1 x) (euclid_coord_abs_le_norm (U_mc.1 x) 0)
            (abs_nonneg _) zero_le_one
        have hrhs : (1 + 4 * |δ| * M_umc) * (‖U_mc.1 x‖ + ‖P.W.1 x‖) =
            1 * ‖U_mc.1 x‖ + (‖P.W.1 x‖ + (4 * (|δ| * M_umc)) * ‖U_mc.1 x‖ +
              (4 * (|δ| * M_umc)) * ‖P.W.1 x‖) := by ring
        rw [hrhs]
        exact le_add_of_le_of_nonneg h1 (add_nonneg (add_nonneg hW_nn hcross_U) hcross_W)
      · dsimp only [liouvilleTargetJet, WithLp.ofLp_toLp, Fin.cases_succ]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, div_eq_mul_inv, abs_mul, abs_mul, abs_neg]
        have h1 : |ψ_fn x| * |(U_mc.1 x : EuclideanSpace ℝ (Fin 4)) j.succ| ≤ 1 * ‖U_mc.1 x‖ :=
          mul_le_mul (hψ_abs_le1 x) (euclid_coord_abs_le_norm (U_mc.1 x) j.succ)
            (abs_nonneg _) zero_le_one
        have h2 : |(U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0| *
            (|δ| * |(P.W.1 x : EuclideanSpace ℝ (Fin 4)) j.succ| * |(ρ_fn x ^ 2)⁻¹|) ≤
            M_umc * (|δ| * ‖P.W.1 x‖ * 4) := by
          refine mul_le_mul hxU ?_ (by positivity) hMumc_nn
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (euclid_coord_abs_le_norm (P.W.1 x) j.succ) (abs_nonneg δ))
            (hρ_inv2_le4 x) (abs_nonneg _) (by positivity)
        have hrhs : (1 + 4 * |δ| * M_umc) * (‖U_mc.1 x‖ + ‖P.W.1 x‖) =
            (1 * ‖U_mc.1 x‖ + M_umc * (|δ| * ‖P.W.1 x‖ * 4)) +
              (‖P.W.1 x‖ + (4 * (|δ| * M_umc)) * ‖U_mc.1 x‖) := by ring
        rw [hrhs]
        exact le_add_of_le_of_nonneg (add_le_add h1 h2) (add_nonneg hW_nn hcross_U)
    have hsq := euclid4_norm_sq_le_four_mul _ (hle_B 0) (fun j => hle_B j.succ)
    have hsq_rhs : 4 * ((1 + 4 * |δ| * M_umc) * (‖U_mc.1 x‖ + ‖P.W.1 x‖)) ^ 2 =
        (C_dom * (‖U_mc.1 x‖ + ‖P.W.1 x‖)) ^ 2 := by dsimp only [C_dom]; ring
    rw [hsq_rhs] at hsq
    have hroot := Real.sqrt_le_sqrt hsq
    have hrhs_nn : 0 ≤ C_dom * (‖U_mc.1 x‖ + ‖P.W.1 x‖) :=
      mul_nonneg hCdom_nn (add_nonneg hU_nn hW_nn)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hroot
  set E_amb : H1Ambient L := hmem_target.toLp (liouvilleTargetJet δ P U_mc)
  have hint_sq_amb : ∀ f : H1Ambient L, Integrable (fun x => ‖f x‖ ^ 2) (μBox3 L) := fun f => by
    have h := L2.integrable_inner (𝕜 := ℝ) f f
    simpa only [real_inner_self_eq_norm_sq] using h
  have hE_tendsto_amb : Tendsto (fun k : ℕ => (E_seq k).1) atTop (𝓝 E_amb) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C_unif : ℝ := 2 * (4 * |δ| + 48 * |δ| ^ 2 * M_umc + 1)
    set C_grad : ℝ := 2 * (4 * |δ| * M_umc + 1)
    have hδ2M_nn : 0 ≤ |δ| ^ 2 * M_umc := mul_nonneg (sq_nonneg |δ|) hMumc_nn
    have hδ_nn : 0 ≤ |δ| := abs_nonneg δ
    have hCu_def : C_unif = 2 * (4 * |δ| + 48 * (|δ| ^ 2 * M_umc) + 1) := by
      dsimp only [C_unif]; ring
    have hCg_def : C_grad = 2 * (4 * (|δ| * M_umc) + 1) := by
      dsimp only [C_grad]; ring
    have hCu_pos : 0 < C_unif := by linarith only [hCu_def, hδ_nn, hδ2M_nn]
    have hCg_pos : 0 < C_grad := by linarith only [hCg_def, hδM_nn]
    have h4δ_le_Cu : 4 * |δ| ≤ C_unif / 2 := by linarith only [hCu_def, hδ_nn, hδ2M_nn]
    have h48_le_Cu : 48 * (|δ| ^ 2 * M_umc) ≤ C_unif / 2 := by
      linarith only [hCu_def, hδ_nn, hδ2M_nn]
    have h4M_le_Cg : 4 * (|δ| * M_umc) ≤ C_grad / 2 := by linarith only [hCg_def, hδM_nn]
    have hsum_pos : 0 < ‖U_mc.1‖ + ‖P.W.1‖ + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_lt_one
    have hden_η : 0 < 4 * C_unif * (‖U_mc.1‖ + ‖P.W.1‖ + 1) :=
      mul_pos (mul_pos (by norm_num) hCu_pos) hsum_pos
    set η : ℝ := ε / (4 * C_unif * (‖U_mc.1‖ + ‖P.W.1‖ + 1))
    have hη_pos : 0 < η := div_pos hε hden_η
    obtain ⟨K₁, hK₁⟩ := P.hw_unif η hη_pos
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp P.hW_tendsto (ε / (4 * C_grad))
      (div_pos hε (mul_pos (by norm_num) hCg_pos))
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hk1 : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
    have hk2 : K₂ ≤ k := (le_max_right K₁ K₂).trans hk
    set W_k : H1Box3 L := embH1 L hL (P.w_seq k) ((P.hw_seq_cd2 k).of_le (by norm_num))
    have hWk_dist : ‖(W_k - P.W).1‖ < ε / (4 * C_grad) := by
      simpa [dist_eq_norm] using hK₂ k hk2
    rw [dist_eq_norm]
    have hpt_sq : ∀ᵐ x ∂(μBox3 L),
        ‖((E_seq k).1 - E_amb) x‖ ^ 2 ≤
          3 * (C_unif * η) ^ 2 * ‖U_mc.1 x‖ ^ 2 +
            3 * (C_unif * η) ^ 2 * ‖P.W.1 x‖ ^ 2 +
              3 * C_grad ^ 2 * ‖(W_k - P.W).1 x‖ ^ 2 := by
      have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
        rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
        exact Eventually.of_forall fun x hx => boxSetND_subset_closedBox3 L hx
      filter_upwards [Lp.coeFn_sub (E_seq k).1 E_amb,
        mulSmoothH1_coeFn L hL (liouvillePsiSeq δ P k)
          (contDiff_liouvillePsiSeq hδ_small P k) U_mc,
        hmem_target.coeFn_toLp, hUmc_ae_bd, hbox,
        Lp.coeFn_sub W_k.1 P.W.1,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((P.hw_seq_cd2 k).of_le (by norm_num)))).coeFn_toLp]
        with x hsub hEk hEt hxU hx_box hWsub hWk_coe
      rw [hsub, Pi.sub_apply, hEk]
      change ‖mulSmoothJet4 (liouvillePsiSeq δ P k) x (U_mc.1 x) -
        (hmem_target.toLp (liouvilleTargetJet δ P U_mc)) x‖ ^ 2 ≤ _
      rw [hEt]
      have hwk_diff : |P.w_seq k x - P.w x| ≤ η := hK₁ k hk1 x hx_box
      have hψ_diff : |liouvillePsiSeq δ P k x - ψ_fn x| ≤ 4 * |δ| * η :=
        psi_inv_diff_le hwk_diff (liouvilleRhoSeq_bounds hδ_small P k x).1
          (liouvilleRho_bounds hδ_small P x).1
      have hρ2_diff : |((1 + δ * P.w_seq k x) ^ 2)⁻¹ - (ρ_fn x ^ 2)⁻¹| ≤ 48 * |δ| * η :=
        rho_sq_inv_diff_le hwk_diff (liouvilleRhoSeq_bounds hδ_small P k x).1
          (liouvilleRhoSeq_bounds hδ_small P k x).2
          (liouvilleRho_bounds hδ_small P x).1 (liouvilleRho_bounds hδ_small P x).2
      have hρk_inv2_le4 : |((1 + δ * P.w_seq k x) ^ 2)⁻¹| ≤ 4 :=
        rho_sq_inv_abs_le_four (liouvilleRhoSeq_bounds hδ_small P k x).1
      set B_pt : ℝ := (C_unif / 2) * η * ‖U_mc.1 x‖ + (C_unif / 2) * η * ‖P.W.1 x‖ +
        (C_grad / 2) * ‖(W_k - P.W).1 x‖
      have hterm_w_nn : 0 ≤ (C_unif / 2) * η * ‖P.W.1 x‖ :=
        mul_nonneg (mul_nonneg (half_pos hCu_pos).le hη_pos.le) (norm_nonneg _)
      have hterm_d_nn : 0 ≤ (C_grad / 2) * ‖(W_k - P.W).1 x‖ :=
        mul_nonneg (half_pos hCg_pos).le (norm_nonneg _)
      have hidx_bd : ∀ idx : Fin 4,
          |(mulSmoothJet4 (liouvillePsiSeq δ P k) x (U_mc.1 x) -
            liouvilleTargetJet δ P U_mc x) idx| ≤ B_pt := by
        intro idx
        refine Fin.cases ?_ (fun j => ?_) idx
        · change |liouvillePsiSeq δ P k x * (U_mc.1 x 0) - ψ_fn x * (U_mc.1 x 0)| ≤ B_pt
          rw [← sub_mul, abs_mul]
          have h1 : |liouvillePsiSeq δ P k x - ψ_fn x| * |U_mc.1 x 0| ≤
              ((4 * |δ|) * η) * ‖U_mc.1 x‖ :=
            mul_le_mul hψ_diff (euclid_coord_abs_le_norm (U_mc.1 x) 0) (abs_nonneg _)
              (mul_nonneg (by positivity) hη_pos.le)
          have h3 : ((4 * |δ|) * η) * ‖U_mc.1 x‖ ≤ (C_unif / 2) * η * ‖U_mc.1 x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4δ_le_Cu hη_pos.le)
              (norm_nonneg _)
          exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (h1.trans h3) hterm_w_nn) hterm_d_nn
        · change |(liouvillePsiSeq δ P k x * (U_mc.1 x j.succ) +
              (U_mc.1 x 0) * gradVec (liouvillePsiSeq δ P k) x j) -
            (ψ_fn x * (U_mc.1 x j.succ) +
              (U_mc.1 x 0) * (-δ * (P.W.1 x j.succ) / (ρ_fn x) ^ 2))| ≤ B_pt
          rw [liouvillePsiSeq_grad hδ_small P k x j]
          have hgw_eq : gradVec (P.w_seq k) x j =
              ((W_k - P.W).1 x j.succ) + (P.W.1 x j.succ) := by
            have h1 : ((W_k - P.W).1 x j.succ) = (W_k.1 x j.succ) - (P.W.1 x j.succ) := by
              change (W_k.1 - P.W.1) x j.succ = _
              rw [hWsub]; rfl
            have h2 : (W_k.1 x j.succ) = gradVec (P.w_seq k) x j := by
              dsimp only [W_k, embH1]
              rw [hWk_coe]; simp [jet4]
            rw [h1, h2, sub_add_cancel]
          have hsplit_j : (liouvillePsiSeq δ P k x * (U_mc.1 x j.succ) +
                (U_mc.1 x 0) * (-δ * gradVec (P.w_seq k) x j / (1 + δ * P.w_seq k x) ^ 2)) -
              (ψ_fn x * (U_mc.1 x j.succ) +
                (U_mc.1 x 0) * (-δ * (P.W.1 x j.succ) / (ρ_fn x) ^ 2)) =
              (liouvillePsiSeq δ P k x - ψ_fn x) * (U_mc.1 x j.succ) +
                (U_mc.1 x 0) * (-δ) * (P.W.1 x j.succ) *
                  (((1 + δ * P.w_seq k x) ^ 2)⁻¹ - (ρ_fn x ^ 2)⁻¹) +
                (U_mc.1 x 0) * (-δ) * ((W_k - P.W).1 x j.succ) *
                  ((1 + δ * P.w_seq k x) ^ 2)⁻¹ := by
            rw [hgw_eq]; ring
          rw [hsplit_j]
          refine (three_term_abs_le _ _ _).trans ?_
          have ht1 : |(liouvillePsiSeq δ P k x - ψ_fn x) * (U_mc.1 x j.succ)| ≤
              (C_unif / 2) * η * ‖U_mc.1 x‖ := by
            rw [abs_mul]
            have h1 : |liouvillePsiSeq δ P k x - ψ_fn x| * |U_mc.1 x j.succ| ≤
                ((4 * |δ|) * η) * ‖U_mc.1 x‖ :=
              mul_le_mul hψ_diff (euclid_coord_abs_le_norm (U_mc.1 x) j.succ) (abs_nonneg _)
                (mul_nonneg (by positivity) hη_pos.le)
            exact h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4δ_le_Cu hη_pos.le) (norm_nonneg _))
          have ht2 : |(U_mc.1 x 0) * (-δ) * (P.W.1 x j.succ) *
              (((1 + δ * P.w_seq k x) ^ 2)⁻¹ - (ρ_fn x ^ 2)⁻¹)| ≤
              (C_unif / 2) * η * ‖P.W.1 x‖ := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg]
            have h1 : |U_mc.1 x 0| * |δ| ≤ M_umc * |δ| :=
              mul_le_mul_of_nonneg_right hxU hδ_nn
            have h2 : M_umc * |δ| * |P.W.1 x j.succ| *
                |((1 + δ * P.w_seq k x) ^ 2)⁻¹ - (ρ_fn x ^ 2)⁻¹| ≤
                (M_umc * |δ| * ‖P.W.1 x‖) * (48 * |δ| * η) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (euclid_coord_abs_le_norm (P.W.1 x) j.succ)
                (mul_nonneg hMumc_nn hδ_nn)) hρ2_diff (abs_nonneg _)
                (mul_nonneg (mul_nonneg hMumc_nn hδ_nn) (norm_nonneg _))
            have h3 := (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)).trans h2
            have hrew : (M_umc * |δ| * ‖P.W.1 x‖) * (48 * |δ| * η) =
                ((48 * (|δ| ^ 2 * M_umc)) * η) * ‖P.W.1 x‖ := by ring
            rw [hrew] at h3
            exact h3.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h48_le_Cu hη_pos.le) (norm_nonneg _))
          have ht3 : |(U_mc.1 x 0) * (-δ) * ((W_k - P.W).1 x j.succ) *
              ((1 + δ * P.w_seq k x) ^ 2)⁻¹| ≤
              (C_grad / 2) * ‖(W_k - P.W).1 x‖ := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg]
            have h1 : |U_mc.1 x 0| * |δ| ≤ M_umc * |δ| :=
              mul_le_mul_of_nonneg_right hxU hδ_nn
            have h2 : M_umc * |δ| * |(W_k - P.W).1 x j.succ| *
                |((1 + δ * P.w_seq k x) ^ 2)⁻¹| ≤
                (M_umc * |δ| * ‖(W_k - P.W).1 x‖) * 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (euclid_coord_abs_le_norm ((W_k - P.W).1 x) j.succ)
                (mul_nonneg hMumc_nn hδ_nn)) hρk_inv2_le4 (abs_nonneg _)
                (mul_nonneg (mul_nonneg hMumc_nn hδ_nn) (norm_nonneg _))
            have h3 := (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)).trans h2
            have hrew : (M_umc * |δ| * ‖(W_k - P.W).1 x‖) * 4 =
                (4 * (|δ| * M_umc)) * ‖(W_k - P.W).1 x‖ := by ring
            rw [hrew] at h3
            exact h3.trans (mul_le_mul_of_nonneg_right h4M_le_Cg (norm_nonneg _))
          exact add_le_add (add_le_add ht1 ht2) ht3
      have hsq4 := euclid4_norm_sq_le_four_mul _ (hidx_bd 0) (fun j => hidx_bd j.succ)
      have h3sq : 4 * B_pt ^ 2 ≤
          3 * (C_unif * η) ^ 2 * ‖U_mc.1 x‖ ^ 2 +
            3 * (C_unif * η) ^ 2 * ‖P.W.1 x‖ ^ 2 +
              3 * C_grad ^ 2 * ‖(W_k - P.W).1 x‖ ^ 2 := by
        have havg := four_avg3_sq_le (C_unif * η * ‖U_mc.1 x‖)
          (C_unif * η * ‖P.W.1 x‖) (C_grad * ‖(W_k - P.W).1 x‖)
        have hB_eq : B_pt = (C_unif * η * ‖U_mc.1 x‖) / 2 +
            (C_unif * η * ‖P.W.1 x‖) / 2 + (C_grad * ‖(W_k - P.W).1 x‖) / 2 := by
          dsimp only [B_pt]; ring
        have hrhs_eq : 3 * (C_unif * η * ‖U_mc.1 x‖) ^ 2 +
            3 * (C_unif * η * ‖P.W.1 x‖) ^ 2 + 3 * (C_grad * ‖(W_k - P.W).1 x‖) ^ 2 =
            3 * (C_unif * η) ^ 2 * ‖U_mc.1 x‖ ^ 2 +
              3 * (C_unif * η) ^ 2 * ‖P.W.1 x‖ ^ 2 +
                3 * C_grad ^ 2 * ‖(W_k - P.W).1 x‖ ^ 2 := by ring
        rw [hB_eq, ← hrhs_eq]
        exact havg
      exact hsq4.trans h3sq
    have hint_lhs := hint_sq_amb ((E_seq k).1 - E_amb)
    have hint_u' : Integrable (fun x => 3 * (C_unif * η) ^ 2 * ‖U_mc.1 x‖ ^ 2) (μBox3 L) :=
      (hint_sq_amb U_mc.1).const_mul (3 * (C_unif * η) ^ 2)
    have hint_w' : Integrable (fun x => 3 * (C_unif * η) ^ 2 * ‖P.W.1 x‖ ^ 2) (μBox3 L) :=
      (hint_sq_amb P.W.1).const_mul (3 * (C_unif * η) ^ 2)
    have hint_d' : Integrable (fun x => 3 * C_grad ^ 2 * ‖(W_k - P.W).1 x‖ ^ 2) (μBox3 L) :=
      (hint_sq_amb (W_k - P.W).1).const_mul (3 * C_grad ^ 2)
    have hint_uw' : Integrable
        (fun x => 3 * (C_unif * η) ^ 2 * ‖U_mc.1 x‖ ^ 2 +
          3 * (C_unif * η) ^ 2 * ‖P.W.1 x‖ ^ 2) (μBox3 L) :=
      hint_u'.add hint_w'
    have hint_rhs : Integrable
        (fun x => 3 * (C_unif * η) ^ 2 * ‖U_mc.1 x‖ ^ 2 +
          3 * (C_unif * η) ^ 2 * ‖P.W.1 x‖ ^ 2 +
            3 * C_grad ^ 2 * ‖(W_k - P.W).1 x‖ ^ 2) (μBox3 L) :=
      hint_uw'.add hint_d'
    have hnorm_sq : ‖(E_seq k).1 - E_amb‖ ^ 2 ≤
        3 * (C_unif * η) ^ 2 * ‖U_mc.1‖ ^ 2 +
          3 * (C_unif * η) ^ 2 * ‖P.W.1‖ ^ 2 +
            3 * C_grad ^ 2 * ‖(W_k - P.W).1‖ ^ 2 := by
      rw [h1Ambient_norm_sq_eq, h1Ambient_norm_sq_eq L U_mc.1,
        h1Ambient_norm_sq_eq L P.W.1, h1Ambient_norm_sq_eq L (W_k - P.W).1]
      have hm := integral_mono_ae hint_lhs hint_rhs hpt_sq
      have hrhs_int : ∫ x, (3 * (C_unif * η) ^ 2 * ‖U_mc.1 x‖ ^ 2 +
          3 * (C_unif * η) ^ 2 * ‖P.W.1 x‖ ^ 2 +
            3 * C_grad ^ 2 * ‖(W_k - P.W).1 x‖ ^ 2) ∂(μBox3 L) =
          3 * (C_unif * η) ^ 2 * ∫ x, ‖U_mc.1 x‖ ^ 2 ∂(μBox3 L) +
            3 * (C_unif * η) ^ 2 * ∫ x, ‖P.W.1 x‖ ^ 2 ∂(μBox3 L) +
              3 * C_grad ^ 2 * ∫ x, ‖(W_k - P.W).1 x‖ ^ 2 ∂(μBox3 L) := by
        rw [integral_add hint_uw' hint_d', integral_add hint_u' hint_w',
          integral_const_mul, integral_const_mul, integral_const_mul]
      exact hm.trans_eq hrhs_int
    have hpart1 : 3 * (C_unif * η) ^ 2 * (‖U_mc.1‖ ^ 2 + ‖P.W.1‖ ^ 2) ≤
        3 * (ε / 4) ^ 2 := by
      have hCuη : C_unif * η * (‖U_mc.1‖ + ‖P.W.1‖ + 1) = ε / 4 := by
        dsimp only [η]
        have hden : (4 * C_unif * (‖U_mc.1‖ + ‖P.W.1‖ + 1)) ≠ 0 := hden_η.ne'
        calc C_unif * (ε / (4 * C_unif * (‖U_mc.1‖ + ‖P.W.1‖ + 1))) *
              (‖U_mc.1‖ + ‖P.W.1‖ + 1)
            = (ε / 4) * ((4 * C_unif * (‖U_mc.1‖ + ‖P.W.1‖ + 1)) /
                (4 * C_unif * (‖U_mc.1‖ + ‖P.W.1‖ + 1))) := by ring
          _ = ε / 4 := by rw [div_self hden, mul_one]
      have hle_sum : ‖U_mc.1‖ ^ 2 + ‖P.W.1‖ ^ 2 ≤ (‖U_mc.1‖ + ‖P.W.1‖ + 1) ^ 2 := by
        have hdiff_nn : 0 ≤ (‖U_mc.1‖ + ‖P.W.1‖ + 1) ^ 2 - (‖U_mc.1‖ ^ 2 + ‖P.W.1‖ ^ 2) := by
          have heq : (‖U_mc.1‖ + ‖P.W.1‖ + 1) ^ 2 - (‖U_mc.1‖ ^ 2 + ‖P.W.1‖ ^ 2) =
              2 * (‖U_mc.1‖ * ‖P.W.1‖) + 2 * ‖U_mc.1‖ + 2 * ‖P.W.1‖ + 1 := by ring
          rw [heq]; positivity
        exact sub_nonneg.mp hdiff_nn
      calc 3 * (C_unif * η) ^ 2 * (‖U_mc.1‖ ^ 2 + ‖P.W.1‖ ^ 2)
          ≤ 3 * (C_unif * η) ^ 2 * (‖U_mc.1‖ + ‖P.W.1‖ + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hle_sum (by positivity)
        _ = 3 * (C_unif * η * (‖U_mc.1‖ + ‖P.W.1‖ + 1)) ^ 2 := by ring
        _ = 3 * (ε / 4) ^ 2 := by rw [hCuη]
    have hpart2 : 3 * C_grad ^ 2 * ‖(W_k - P.W).1‖ ^ 2 < 3 * (ε / 4) ^ 2 := by
      have hlt : C_grad * ‖(W_k - P.W).1‖ < ε / 4 := by
        have h1 := (mul_lt_mul_iff_right₀ hCg_pos).mpr hWk_dist
        have h2 : C_grad * (ε / (4 * C_grad)) = ε / 4 := by
          have hne : 4 * C_grad ≠ 0 := mul_ne_zero (by norm_num) hCg_pos.ne'
          field_simp [hCg_pos.ne', hne]
        rwa [h2] at h1
      have hnn_prod : 0 ≤ C_grad * ‖(W_k - P.W).1‖ :=
        mul_nonneg hCg_pos.le (norm_nonneg (W_k - P.W).1)
      have hsq_lt : (C_grad * ‖(W_k - P.W).1‖) ^ 2 < (ε / 4) ^ 2 :=
        pow_lt_pow_left₀ hlt hnn_prod two_ne_zero
      have hrew : 3 * C_grad ^ 2 * ‖(W_k - P.W).1‖ ^ 2 =
          3 * (C_grad * ‖(W_k - P.W).1‖) ^ 2 := by ring
      rw [hrew]
      exact mul_lt_mul_of_pos_left hsq_lt (by norm_num)
    have htot_lt : ‖(E_seq k).1 - E_amb‖ ^ 2 < ε ^ 2 := by
      have hsplit : 3 * (C_unif * η) ^ 2 * ‖U_mc.1‖ ^ 2 +
          3 * (C_unif * η) ^ 2 * ‖P.W.1‖ ^ 2 =
          3 * (C_unif * η) ^ 2 * (‖U_mc.1‖ ^ 2 + ‖P.W.1‖ ^ 2) := by ring
      have h6 : 3 * (ε / 4) ^ 2 + 3 * (ε / 4) ^ 2 < ε ^ 2 := by
        have hpos_sq : 0 < (5 / 8 : ℝ) * ε ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hε)
        have heq6 : ε ^ 2 - (3 * (ε / 4) ^ 2 + 3 * (ε / 4) ^ 2) = (5 / 8 : ℝ) * ε ^ 2 := by ring
        exact sub_pos.mp (heq6.symm ▸ hpos_sq)
      calc ‖(E_seq k).1 - E_amb‖ ^ 2
          ≤ 3 * (C_unif * η) ^ 2 * ‖U_mc.1‖ ^ 2 +
              3 * (C_unif * η) ^ 2 * ‖P.W.1‖ ^ 2 +
                3 * C_grad ^ 2 * ‖(W_k - P.W).1‖ ^ 2 := hnorm_sq
        _ = 3 * (C_unif * η) ^ 2 * (‖U_mc.1‖ ^ 2 + ‖P.W.1‖ ^ 2) +
              3 * C_grad ^ 2 * ‖(W_k - P.W).1‖ ^ 2 := by rw [hsplit]
        _ < 3 * (ε / 4) ^ 2 + 3 * (ε / 4) ^ 2 := add_lt_add_of_le_of_lt hpart1 hpart2
        _ < ε ^ 2 := h6
    by_contra hge
    replace hge := not_lt.mp hge
    exact not_le_of_gt htot_lt (pow_le_pow_left₀ hε.le hge 2)
  have hE_mem_H1 : E_amb ∈ H1Box3 L :=
    (isClosed_H1Box3 L).mem_of_tendsto hE_tendsto_amb
      (Eventually.of_forall fun k => (E_seq k).2)
  let E_lim : H1Box3 L := ⟨E_amb, hE_mem_H1⟩
  have hE_tendsto : Tendsto E_seq atTop (𝓝 E_lim) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hE_tendsto_amb
  have hElim_H10 : E_lim ∈ H10Box3 L hL :=
    (isClosed_H10Box3 L hL).mem_of_tendsto hE_tendsto (Eventually.of_forall hE_mem_H10)
  exact ⟨E_lim, hElim_H10, hmem_target.coeFn_toLp, hE_tendsto⟩

private lemma embH1_congr_eq {L : ℝ} (hL : 0 < L) {f₁ f₂ : R3 → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (heq : f₁ = f₂) :
    embH1 L hL f₁ hf₁ = embH1 L hL f₂ hf₂ := by
  subst heq; rfl

private lemma integrable_h1ScalarBilin_integrand {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {γ : R3 → ℝ}
    (hγ : IsMeasurableElliptic L c_min C_max γ) (u v : H1Box3 L) :
    Integrable (fun x => γ x * ∑ i : Fin 3,
      ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) *
        ((v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)) (μBox3 L) := by
  have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u)
    (mulScalarMeasurableLp hL hc_min hγ (h1GradLp L v))
  refine h1.congr ?_
  filter_upwards [h1GradLp_coeFn_local L u, h1GradLp_coeFn_local L v,
    mulScalarMeasurableLp_coeFn hL hc_min hγ (h1GradLp L v)] with x h1' h2' h3'
  rw [h3', h1', h2', real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, gradProjCLM]
  congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma quotient_grad_add_id {ρ δ u u0 w : ℝ} (hρ : ρ ≠ 0) :
    u + ((ρ⁻¹ - 1) * u + u0 * (-δ * w / ρ ^ 2)) = (ρ * u - δ * u0 * w) / ρ ^ 2 := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  field_simp [hρ, hρ2]
  ring

private lemma liouville_quotient_weak_harmonic
    {L c_min C_max r_0 M_w δ c_u : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hδ_small : |δ| * M_w < 1 / 2)
    {γ₀ : R3 → ℝ} (hγ₀ : IsMeasurableElliptic L c_min C_max γ₀)
    (P : InteriorBoundedH10 L hL r_0 M_w)
    (hγ₂ : IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max)
      (fun x => γ₀ x * (1 + δ * P.w x) ^ 2))
    {U E_lim : H1Box3 L}
    (hU_harm : ∀ e ∈ H10Box3 L hL, h1ScalarBilin L γ₀ U e = 0)
    (hU_orth : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      h1ScalarBilin L γ₀ P.W
        (mulSmoothH1 L hL φ hφ (U - embH1 L hL (fun _ => c_u) contDiff_const)) = 0)
    (hElim_coe : E_lim.1 =ᵐ[μBox3 L]
      liouvilleTargetJet δ P (U - embH1 L hL (fun _ => c_u) contDiff_const)) :
    ∀ e ∈ H10Box3 L hL,
      h1ScalarBilin L (fun x => γ₀ x * (1 + δ * P.w x) ^ 2) (U + E_lim) e = 0 := by
  have hc4_pos : 0 < c_min / 4 := by positivity
  set γ₂ : R3 → ℝ := fun x => γ₀ x * (1 + δ * P.w x) ^ 2
  set U_mc : H1Box3 L := U - embH1 L hL (fun _ => c_u) contDiff_const
  let ρ_fn : R3 → ℝ := fun x => 1 + δ * P.w x
  have hρ_ne : ∀ x : R3, ρ_fn x ≠ 0 := fun x => by
    linarith [(liouvilleRho_bounds hδ_small P x).1]
  refine H10Box3_closed_prop hL
    (isClosed_eq (continuous_h1ScalarBilin_right hL hc4_pos hγ₂ (U + E_lim)) continuous_const)
    (fun φ hφ hφ_bdry => ?_)
  set φ_h1 : H1Box3 L := embH1 L hL φ (hφ.of_le (by norm_num))
  set ρφ_h1 : H1Box3 L := φ_h1 + δ • mulSmoothH1 L hL φ hφ P.W
  have hρφ_lim : Tendsto (fun k : ℕ =>
      embH1 L hL (fun x => (1 + δ * P.w_seq k x) * φ x)
        (((contDiff_const.add (contDiff_const.mul (P.hw_seq_cd2 k))).mul hφ).of_le
          (by norm_num))) atTop (𝓝 ρφ_h1) := by
    have hrew : ∀ k : ℕ,
        embH1 L hL (fun x => (1 + δ * P.w_seq k x) * φ x)
          (((contDiff_const.add (contDiff_const.mul (P.hw_seq_cd2 k))).mul hφ).of_le
            (by norm_num)) =
        φ_h1 + δ • mulSmoothH1 L hL φ hφ
          (embH1 L hL (P.w_seq k) ((P.hw_seq_cd2 k).of_le (by norm_num))) := fun k => by
      rw [mulSmoothH1_embH1_eq hL hφ (P.hw_seq_cd2 k),
        ← embH1_smul hL δ, ← embH1_add hL]
      refine embH1_congr_eq hL _ _ ?_
      funext z; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hrew]
    exact tendsto_const_nhds.add
      ((((mulSmoothH1 L hL φ hφ).continuous.tendsto P.W).comp P.hW_tendsto).const_smul δ)
  have hU_ρφ_zero : h1ScalarBilin L γ₀ U ρφ_h1 = 0 := by
    have hseq0 : ∀ k : ℕ, h1ScalarBilin L γ₀ U
        (embH1 L hL (fun x => (1 + δ * P.w_seq k x) * φ x)
          (((contDiff_const.add (contDiff_const.mul (P.hw_seq_cd2 k))).mul hφ).of_le
            (by norm_num))) = 0 := fun k => by
      refine hU_harm _ (embH1_mem_H10Box3 hL
        ((contDiff_const.add (contDiff_const.mul (P.hw_seq_cd2 k))).mul hφ)
        fun j y hy => ?_)
      obtain ⟨hp, hn⟩ := hφ_bdry j y hy
      exact ⟨by simp [hp], by simp [hn]⟩
    have htend := ((continuous_h1ScalarBilin_right hL hc_min hγ₀ U).tendsto ρφ_h1).comp hρφ_lim
    have hcomp0 : ((fun Z : H1Box3 L => h1ScalarBilin L γ₀ U Z) ∘
        fun k : ℕ => embH1 L hL (fun x => (1 + δ * P.w_seq k x) * φ x)
          (((contDiff_const.add (contDiff_const.mul (P.hw_seq_cd2 k))).mul hφ).of_le
            (by norm_num))) = fun _ : ℕ => (0 : ℝ) := funext hseq0
    rw [hcomp0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hW_uφ_zero : h1ScalarBilin L γ₀ P.W (mulSmoothH1 L hL φ hφ U_mc) = 0 :=
    hU_orth φ hφ hφ_bdry
  have hbilin_id : h1ScalarBilin L γ₂ (U + E_lim) φ_h1 =
      h1ScalarBilin L γ₀ U ρφ_h1 -
        δ * h1ScalarBilin L γ₀ P.W (mulSmoothH1 L hL φ hφ U_mc) := by
    unfold h1ScalarBilin
    have hint1 := integrable_h1ScalarBilin_integrand hL hc_min hγ₀ U ρφ_h1
    have hint2 := integrable_h1ScalarBilin_integrand hL hc_min hγ₀ P.W (mulSmoothH1 L hL φ hφ U_mc)
    rw [← integral_const_mul δ, ← integral_sub hint1 (hint2.const_mul δ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add U.1 E_lim.1, hElim_coe,
      Lp.coeFn_sub U.1 (embH1 L hL (fun _ => c_u) contDiff_const).1,
      (memLp_two_μBox3_of_continuous L
        (continuous_jet4 (contDiff_const : ContDiff ℝ 1 (fun _ : R3 => c_u)))).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L
        (continuous_jet4 (hφ.of_le (by norm_num)))).coeFn_toLp,
      Lp.coeFn_add φ_h1.1 (δ • mulSmoothH1 L hL φ hφ P.W).1,
      Lp.coeFn_smul δ (mulSmoothH1 L hL φ hφ P.W).1,
      mulSmoothH1_coeFn L hL φ hφ P.W,
      mulSmoothH1_coeFn L hL φ hφ U_mc,
      P.val_ae_eq]
      with x hV_add hElim_x hUmc_sub hcu_coe hφ_coe hρφ_add hρφ_smul hφW_coe hφU_coe hW0_eq
    have hUmc_grad : ∀ i : Fin 3, (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
        (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ := fun i => by
      change (U.1 - (embH1 L hL (fun _ => c_u) contDiff_const).1) x i.succ = _
      rw [hUmc_sub, Pi.sub_apply]
      dsimp only [embH1]
      rw [hcu_coe]
      have hgrad_c : gradVec (fun _ : R3 => c_u) x i = 0 := by
        unfold gradVec; simp
      simp [jet4, hgrad_c]
    have hV_grad : ∀ i : Fin 3, ((U + E_lim).1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
        (ρ_fn x * (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ -
          δ * (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
            (P.W.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) / (ρ_fn x) ^ 2 := fun i => by
      change (U.1 + E_lim.1) x i.succ = _
      rw [hV_add, Pi.add_apply, hElim_x]
      change (U.1 x) i.succ + (liouvilleTargetJet δ P U_mc x) i.succ = _
      dsimp only [liouvilleTargetJet, WithLp.ofLp_toLp, Fin.cases_succ]
      rw [hUmc_grad i]
      exact quotient_grad_add_id (hρ_ne x)
    have hφ_grad : ∀ i : Fin 3, (φ_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
        gradVec φ x i := fun i => by
      dsimp only [φ_h1, embH1]
      rw [hφ_coe]; simp [jet4]
    have hρφ_grad : ∀ i : Fin 3, (ρφ_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
        ρ_fn x * gradVec φ x i +
          δ * φ x * (P.W.1 x : EuclideanSpace ℝ (Fin 4)) i.succ := fun i => by
      change (φ_h1.1 + (δ • mulSmoothH1 L hL φ hφ P.W).1) x i.succ = _
      rw [hρφ_add, Pi.add_apply]
      change (φ_h1.1 x) i.succ + ((δ • (mulSmoothH1 L hL φ hφ P.W).1) x) i.succ = _
      rw [hρφ_smul, Pi.smul_apply]
      change (φ_h1.1 x) i.succ + δ * (((mulSmoothH1 L hL φ hφ P.W).1 x) i.succ) = _
      rw [hφ_grad i, hφW_coe]
      dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ, ρ_fn]
      rw [hW0_eq]; ring
    have huφ_grad : ∀ i : Fin 3,
        ((mulSmoothH1 L hL φ hφ U_mc).1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
          (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x i +
            φ x * (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ := fun i => by
      rw [hφU_coe]
      dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ]
      rw [hUmc_grad i]; ring
    have hsum_id : (ρ_fn x) ^ 2 *
        (∑ i : Fin 3, ((U + E_lim).1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
          (φ_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) =
        (∑ i : Fin 3, (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
          (ρφ_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) -
        δ * (∑ i : Fin 3, (P.W.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
          ((mulSmoothH1 L hL φ hφ U_mc).1 x : EuclideanSpace ℝ (Fin 4)) i.succ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hV_grad i, hφ_grad i, hρφ_grad i, huφ_grad i]
      exact liouville_quotient_grad_id (hρ_ne x)
        (fun j => (U.1 x) j.succ) (fun j => (P.W.1 x) j.succ) (gradVec φ x) i
    change (γ₀ x * (ρ_fn x) ^ 2) * _ = _
    rw [mul_assoc (γ₀ x), hsum_id]
    ring
  rw [hbilin_id, hU_ρφ_zero, hW_uφ_zero]; ring

/-- **Proposition 5.1 (`arXiv:2612.17170v3` §5.1) — Liouville Multiplier DtN Invisibility Gauge:**
Let `γ₀` be ANY measurable uniformly elliptic conductivity on `Q_L` (`0 < c_min ≤ γ₀ ≤ C_max`)
equal to `1` outside `Metric.closedBall 0 r_0` (`0 < r_0 < L / 2`), and let
`P : InteriorBoundedH10 L hL r_0 M_w` (`0 < M_w`) have positive-measure support in `Q_L`.
For every `δ ≠ 0` with `|δ| * M_w < 1 / 2`, define `γ₁ := γ₀` and
`γ₂(x) := γ₀(x) * (1 + δ * P.w(x))²`.
If for every `C²` boundary trace `g`, the `γ₀`-harmonic weak lift `U` is a.e. bounded on `Q_L` and
admits `c_u ∈ ℝ` satisfying `(5.1)`:
`∀ φ ∈ C²(ℝ³), VanishesBoxBdryR L φ → ∫_{Q_L} γ₀ ∇W · ∇((U - c_u) φ) = 0`,
then:
1. Both `γ₁` and `γ₂` satisfy `IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max)`;
2. Both `γ₁` and `γ₂` equal `1` on the boundary collar `{x ∈ Q_L | r_0 < ‖x‖}`;
3. `0 < volume {x ∈ Q_L | γ₁ x ≠ γ₂ x}` (`γ₁` and `γ₂` differ on a set of positive 3D measure);
4. `weakScalarDtNPairing` of `γ₁` and `γ₂` are **IDENTICAL** on all `C²` boundary traces `g, h`! -/
theorem liouville_multiplier_dtn_invisibility_3D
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
    ∃ (hγ₁ : IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max) γ₁)
      (hγ₂ : IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max) γ₂),
      (∀ x ∈ boxSetND b3 L, r_0 < ‖x‖ → γ₁ x = 1 ∧ γ₂ x = 1) ∧
      0 < volume {x ∈ boxSetND b3 L | γ₁ x ≠ γ₂ x} ∧
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        weakScalarDtNPairing hL (by positivity : 0 < c_min / 4) hγ₁
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakScalarDtNPairing hL (by positivity : 0 < c_min / 4) hγ₂
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) := by
  intro γ₁ γ₂
  have hc4_pos : 0 < c_min / 4 := by positivity
  have hC_pos : 0 < C_max := hc_min.trans_le (isMeasurableElliptic_c_le_C hL hγ₀)
  have hγ₁ : IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max) γ₁ := by
    refine ⟨hγ₀.1, fun x hx => ?_⟩
    obtain ⟨hlo, hhi⟩ := hγ₀.2 x hx
    exact ⟨by linarith, by linarith⟩
  have hγ₂ : IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max) γ₂ := by
    refine ⟨hγ₀.1.mul ((aestronglyMeasurable_const.add
        (P.w_aestronglyMeasurable.const_mul δ)).pow 2), fun x hx => ?_⟩
    obtain ⟨hlo, hhi⟩ := hγ₀.2 x hx
    obtain ⟨hρ1, hρ2⟩ := liouvilleRho_bounds hδ_small P x
    have hsq_lo : (1 / 4 : ℝ) ≤ (1 + δ * P.w x) ^ 2 := by nlinarith
    have hsq_hi : (1 + δ * P.w x) ^ 2 ≤ 9 / 4 := by nlinarith
    refine ⟨?_, ?_⟩
    · calc c_min / 4 = c_min * (1 / 4) := by ring
        _ ≤ γ₀ x * (1 + δ * P.w x) ^ 2 :=
            mul_le_mul hlo hsq_lo (by norm_num) (hc_min.le.trans hlo)
    · calc γ₀ x * (1 + δ * P.w x) ^ 2 ≤ C_max * (9 / 4) :=
            mul_le_mul hhi hsq_hi (sq_nonneg _) hC_pos.le
        _ = (9 / 4) * C_max := by ring
  have hcollar : ∀ x ∈ boxSetND b3 L, r_0 < ‖x‖ → γ₁ x = 1 ∧ γ₂ x = 1 := fun x hx hnorm => by
    have h1 := hγ₀_collar x hx hnorm
    have hw0 := P.hw_supp x hnorm
    exact ⟨h1, by dsimp only [γ₂]; rw [h1, hw0]; ring⟩
  have hvol_pos : 0 < volume {x ∈ boxSetND b3 L | γ₁ x ≠ γ₂ x} := by
    refine lt_of_lt_of_le hP_supp_pos (measure_mono fun x hx => ?_)
    rcases hx with ⟨hx_box, hwx_ne⟩
    refine ⟨hx_box, ?_⟩
    dsimp only [γ₁, γ₂]
    intro heq
    have hγx_pos : 0 < γ₀ x := hc_min.trans_le (hγ₀.2 x hx_box).1
    have hsq1 : (1 + δ * P.w x) ^ 2 = 1 := by
      have hmul : γ₀ x * 1 = γ₀ x * (1 + δ * P.w x) ^ 2 := by simpa using heq
      exact (mul_left_cancel₀ hγx_pos.ne' hmul).symm
    have hρ_pos : 0 < 1 + δ * P.w x := by linarith [(liouvilleRho_bounds hδ_small P x).1]
    have hρ1 : 1 + δ * P.w x = 1 := by nlinarith
    have hδw0 : δ * P.w x = 0 := by linarith
    exact (mul_ne_zero hδ_ne hwx_ne) hδw0
  refine ⟨hγ₁, hγ₂, hcollar, hvol_pos, fun g h hg hh => ?_⟩
  set g_h1 : H1Box3 L := embH1 L hL g (hg.of_le (by norm_num))
  set h_h1 : H1Box3 L := embH1 L hL h (hh.of_le (by norm_num))
  set U : H1Box3 L := weakScalarDirichletLift hL hc_min hγ₀ g_h1
  have hU_eq1 : weakScalarDirichletLift hL hc4_pos hγ₁ g_h1 = U :=
    (weakScalarDirichletLift_unique hL hc4_pos hγ₁
      (weakScalarDirichletLift_sub_mem hL hc_min hγ₀ g_h1)
      (weakScalarDirichletLift_harmonic hL hc_min hγ₀ g_h1)).symm
  obtain ⟨⟨M_u, hMu_nn, hU_ae_bd⟩, ⟨c_u, hU_orth⟩⟩ := horth g hg
  set U_mc : H1Box3 L := U - embH1 L hL (fun _ => c_u) contDiff_const
  have hUmc_ae_bd : ∀ᵐ x ∂(μBox3 L),
      |(U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0| ≤ M_u + |c_u| := by
    filter_upwards [hU_ae_bd, Lp.coeFn_sub U.1 (embH1 L hL (fun _ => c_u) contDiff_const).1,
      (memLp_two_μBox3_of_continuous L
        (continuous_jet4 (contDiff_const : ContDiff ℝ 1 (fun _ : R3 => c_u)))).coeFn_toLp]
      with x hxU hsub hconst
    have hval : (U_mc.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 - c_u := by
      change (U.1 - (embH1 L hL (fun _ => c_u) contDiff_const).1) x 0 = _
      rw [hsub, Pi.sub_apply]
      dsimp only [embH1]
      rw [hconst]; simp [jet4]
    rw [hval]
    exact (abs_sub _ _).trans (add_le_add hxU le_rfl)
  obtain ⟨E_lim, hElim_H10, hElim_coe, hE_tendsto⟩ :=
    exists_liouville_quotient_diff_H10 hL hr0_lt hδ_small
      (add_nonneg hMu_nn (abs_nonneg c_u)) P hg
      (weakScalarDirichletLift_sub_mem hL hc_min hγ₀ g_h1) hUmc_ae_bd
  have hV_tr : (U + E_lim) - g_h1 ∈ H10Box3 L hL := by
    have : (U + E_lim) - g_h1 = (U - g_h1) + E_lim := by abel
    rw [this]
    exact (H10Box3 L hL).add_mem (weakScalarDirichletLift_sub_mem hL hc_min hγ₀ g_h1) hElim_H10
  have hV_harm := liouville_quotient_weak_harmonic hL hc_min hδ_small hγ₀ P hγ₂
    (weakScalarDirichletLift_harmonic hL hc_min hγ₀ g_h1) hU_orth hElim_coe
  have hV_eq2 : weakScalarDirichletLift hL hc4_pos hγ₂ g_h1 = U + E_lim :=
    (weakScalarDirichletLift_unique hL hc4_pos hγ₂ hV_tr hV_harm).symm
  set r_in : ℝ := (2 * r_0 + L / 2) / 3
  set r_out : ℝ := (r_0 + 2 * (L / 2)) / 3
  have hrin_pos : 0 < r_in := by dsimp only [r_in]; linarith only [hr0_pos, hL]
  have hr0_lt_rin : r_0 < r_in := by dsimp only [r_in]; linarith only [hr0_lt]
  have hrin_lt_rout : r_in < r_out := by dsimp only [r_in, r_out]; linarith only [hr0_lt]
  have hrout_lt : r_out < L / 2 := by dsimp only [r_out]; linarith only [hr0_lt]
  let h_col : R3 → ℝ := fun x => boxCollarCutoff r_in r_out hrin_pos hrin_lt_rout x * h x
  have hh_col_cd2 : ContDiff ℝ 2 h_col :=
    (contDiff_boxCollarCutoff hrin_pos hrin_lt_rout (n := 2)).mul hh
  set h_col_h1 : H1Box3 L := embH1 L hL h_col (hh_col_cd2.of_le (by norm_num))
  have hh_diff_H10 : h_h1 - h_col_h1 ∈ H10Box3 L hL := by
    have hsub_emb : embH1 L hL (fun x => h x - h_col x)
        ((hh.sub hh_col_cd2).of_le (by norm_num)) = h_h1 - h_col_h1 :=
      embH1_sub hL (hh.of_le (by norm_num)) (hh_col_cd2.of_le (by norm_num))
    rw [← hsub_emb]
    exact embH1_mem_H10Box3 hL (hh.sub hh_col_cd2)
      (vanishesBoxBdryR_sub_collarCutoff_mul hL hrin_pos hrin_lt_rout hrout_lt h)
  have hg_zero_H10 : g_h1 - g_h1 ∈ H10Box3 L hL := by
    rw [sub_self]; exact (H10Box3 L hL).zero_mem
  rw [weakScalarDtNPairing_congr_trace hL hc4_pos hγ₁ hg_zero_H10 hh_diff_H10,
    weakScalarDtNPairing_congr_trace hL hc4_pos hγ₂ hg_zero_H10 hh_diff_H10]
  unfold weakScalarDtNPairing
  rw [hU_eq1, hV_eq2, h1ScalarBilin_add_left hL hc4_pos hγ₂ U E_lim h_col_h1]
  have hU_col_eq : h1ScalarBilin L γ₁ U h_col_h1 = h1ScalarBilin L γ₂ U h_col_h1 := by
    unfold h1ScalarBilin
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_jet4 (hh_col_cd2.of_le (by norm_num)))).coeFn_toLp] with x hcol_coe
    have hhcol_g : ∀ i : Fin 3, (h_col_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
        gradVec h_col x i := fun i => by
      dsimp only [h_col_h1, embH1]
      rw [hcol_coe]; simp [jet4]
    by_cases hxr : ‖x‖ ≤ r_0
    · have hlt : ‖x‖ < r_in := hxr.trans_lt hr0_lt_rin
      have hsum0 : (∑ i : Fin 3, (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
          (h_col_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hhcol_g i, gradVec_collarCutoff_mul_eq_zero_of_lt hrin_pos hrin_lt_rout h hlt i,
          mul_zero]
      rw [hsum0, mul_zero, mul_zero]
    · replace hxr := not_le.mp hxr
      dsimp only [γ₁, γ₂]
      rw [P.hw_supp x hxr, mul_zero, add_zero, one_pow, mul_one]
  let E_seq : ℕ → H1Box3 L := fun k =>
    mulSmoothH1 L hL (liouvillePsiSeq δ P k) (contDiff_liouvillePsiSeq hδ_small P k) U_mc
  have hElim_col_zero : h1ScalarBilin L γ₂ E_lim h_col_h1 = 0 := by
    have hEk_zero : ∀ k : ℕ, h1ScalarBilin L γ₂ (E_seq k) h_col_h1 = 0 := fun k => by
      unfold h1ScalarBilin
      refine integral_eq_zero_of_ae ?_
      filter_upwards [mulSmoothH1_coeFn L hL (liouvillePsiSeq δ P k)
          (contDiff_liouvillePsiSeq hδ_small P k) U_mc,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 (hh_col_cd2.of_le (by norm_num)))).coeFn_toLp]
        with x hEk_coe hcol_coe
      have hhcol_g : ∀ i : Fin 3, (h_col_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
          gradVec h_col x i := fun i => by
        dsimp only [h_col_h1, embH1]
        rw [hcol_coe]; simp [jet4]
      by_cases hxr : ‖x‖ ≤ r_0
      · have hlt : ‖x‖ < r_in := hxr.trans_lt hr0_lt_rin
        have hsum0 : (∑ i : Fin 3, ((E_seq k).1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
            (h_col_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hhcol_g i, gradVec_collarCutoff_mul_eq_zero_of_lt hrin_pos hrin_lt_rout h hlt i,
            mul_zero]
        rw [hsum0, mul_zero, Pi.zero_apply]
      · replace hxr := not_le.mp hxr
        have hsum0 : (∑ i : Fin 3, ((E_seq k).1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
            (h_col_h1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hEk_coe]
          dsimp only [mulSmoothJet4, WithLp.ofLp_toLp, Fin.cases_succ]
          have hgw0 : gradVec (P.w_seq k) x i = 0 := by
            have hev : P.w_seq k =ᶠ[𝓝 x] (fun _ : R3 => (0 : ℝ)) := by
              have hopen : IsOpen {z : R3 | r_0 < ‖z‖} :=
                isOpen_lt continuous_const continuous_norm
              filter_upwards [hopen.mem_nhds hxr] with z hz
              exact P.hw_seq_supp k z hz
            have hfd : HasFDerivAt (P.w_seq k) (0 : R3 →L[ℝ] ℝ) x :=
              (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
            unfold gradVec; rw [hfd.fderiv]; simp
          rw [liouvillePsiSeq_supp P k hxr, liouvillePsiSeq_grad hδ_small P k x i, hgw0]; ring
        rw [hsum0, mul_zero, Pi.zero_apply]
    have hcont_left : Continuous (fun Z : H1Box3 L => h1ScalarBilin L γ₂ Z h_col_h1) := by
      have heq : (fun Z : H1Box3 L => h1ScalarBilin L γ₂ Z h_col_h1) =
          fun Z => h1ScalarBilin L γ₂ h_col_h1 Z :=
        funext fun Z => h1ScalarBilin_symm L γ₂ Z h_col_h1
      rw [heq]
      exact continuous_h1ScalarBilin_right hL hc4_pos hγ₂ h_col_h1
    have htend := (hcont_left.tendsto E_lim).comp hE_tendsto
    have hcomp0 : ((fun Z : H1Box3 L => h1ScalarBilin L γ₂ Z h_col_h1) ∘ E_seq) =
        fun _ : ℕ => (0 : ℝ) := funext hEk_zero
    rw [hcomp0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  rw [hU_col_eq, hElim_col_zero, add_zero]

/-- **Concrete Non-Vacuous Interior Bump Multiplier Witness:**
For every `L > 0`, `r_0 = L / 4` (`0 < r_0 < L / 2`) admits an explicit `C^∞` compactly supported
`P : InteriorBoundedH10 L hL (L / 4) 1` with strictly positive 3D Lebesgue support measure
`0 < volume {x ∈ boxSetND b3 L | P.w x ≠ 0}`. -/
theorem concrete_interior_bump_multiplier_witness_3D {L : ℝ} (hL : 0 < L) :
    ∃ P : InteriorBoundedH10 L hL (L / 4) 1,
      P.W ∈ H10Box3 L hL ∧
      0 < volume {x ∈ boxSetND b3 L | P.w x ≠ 0} := by
  have hr1 : 0 < L / 8 := by positivity
  have hr2 : L / 8 < L / 4 := by linarith
  let f : ContDiffBump (0 : R3) := boxInnerBump (L / 8) (L / 4) hr1 hr2
  have hf_cd2 : ContDiff ℝ 2 f := f.contDiff
  have hf_supp : ∀ x : R3, L / 4 < ‖x‖ → f x = 0 := fun x hx => by
    unfold f boxInnerBump
    exact ContDiffBump.zero_of_le_dist _ (by simpa [dist_zero_right] using hx.le)
  have hf_bd : ∀ x : R3, |f x| ≤ 1 := fun x => by
    rw [abs_of_nonneg f.nonneg]; exact f.le_one
  let P : InteriorBoundedH10 L hL (L / 4) 1 :=
    { w := f
      W := embH1 L hL f (hf_cd2.of_le (by norm_num))
      w_seq := fun _ => f
      hw_seq_cd2 := fun _ => hf_cd2
      hw_seq_supp := fun _ => hf_supp
      hw_seq_bd := fun _ => hf_bd
      hw_supp := hf_supp
      hw_bd := hf_bd
      hw_unif := fun ε hε => ⟨0, fun _ _ _ _ => by rw [sub_self, abs_zero]; exact hε.le⟩
      hW_tendsto := tendsto_const_nhds }
  refine ⟨P, P.W_mem_H10 (by linarith), ?_⟩
  have hball_sub : Metric.ball (0 : R3) (L / 8) ⊆ {x ∈ boxSetND b3 L | P.w x ≠ 0} := by
    intro x hx
    have hnorm : ‖x‖ < L / 8 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    refine ⟨fun j => ?_, ?_⟩
    · have hij : |inner ℝ (b3 j) x| ≤ ‖x‖ := by
        have h1 := abs_real_inner_le_norm (b3 j) x
        rwa [b3.norm_eq_one j, one_mul] at h1
      rw [abs_le] at hij
      exact ⟨by linarith, by linarith⟩
    · dsimp only [P]
      have h1 : f x = 1 := by
        unfold f boxInnerBump
        exact ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hx)
      rw [h1]; exact one_ne_zero
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R3) hr1) (measure_mono hball_sub)

/-! ## Section 3: Corollary 5.2 — Fractional `W^{s,p}(ℝ³)` Slobodeckij Preservation (`s p < 2`) -/

/-- Fractional `W^{s,p}(ℝ³)` Slobodeckij translation-modulus membership (`0 < s < 1`, `1 ≤ p < ∞`):
`f ∈ L^p(ℝ³)` and there exists a Hölder-in-`L^p` translation exponent `θ > s * p` such that
`∫_{ℝ³} |f(x + y) - f(x)|^p dx ≤ C_tr * ‖y‖^θ` for all `‖y‖ ≤ 1` (guaranteeing convergence of the
3D Slobodeckij double integral `∬_{‖y‖ ≤ 1} |f(x + y) - f(x)|^p / ‖y‖^{3 + s p} dx dy < ∞` via the
radial dyadic shell series `∑_{k ≥ 0} (2^{-k})^{θ - s p} < ∞`). -/
def MemSlobodeckij3D (s p : ℝ) (f : R3 → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧
    (∃ C_lp : ℝ, 0 ≤ C_lp ∧ ∫ x : R3, |f x| ^ p ≤ C_lp) ∧
    ∃ (C_tr θ : ℝ), 0 ≤ C_tr ∧ s * p < θ ∧
      (∀ y : R3, ‖y‖ ≤ 1 → Integrable (fun x : R3 => |f (x + y) - f x| ^ p) volume) ∧
      ∀ y : R3, ‖y‖ ≤ 1 → ∫ x : R3, |f (x + y) - f x| ^ p ≤ C_tr * ‖y‖ ^ θ

/-- Dyadic radial shell summability of the 3D Slobodeckij integral whenever `s * p < θ`:
`∑'_{k : ℕ} ((2 : ℝ) ^ (-(k : ℤ))) ^ (θ - s * p)` converges to a finite positive limit. -/
theorem slobodeckij_dyadic_shell_summable {s p θ : ℝ} (hθ : s * p < θ) :
    Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ (θ - s * p)) ^ k) ∧
      ∑' k : ℕ, ((1 / 2 : ℝ) ^ (θ - s * p)) ^ k =
        (1 - (1 / 2 : ℝ) ^ (θ - s * p))⁻¹ := by
  have hdiff : 0 < θ - s * p := sub_pos.mpr hθ
  have hq_nn : 0 ≤ (1 / 2 : ℝ) ^ (θ - s * p) := by positivity
  have hq_lt1 : (1 / 2 : ℝ) ^ (θ - s * p) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hdiff
  exact ⟨summable_geometric_of_lt_one hq_nn hq_lt1,
    tsum_geometric_of_lt_one hq_nn hq_lt1⟩

/-- Pointwise weighted AM-GM interpolation (`1 ≤ p ≤ 2`) turning an `L²` difference-quotient bound
into an `L^p` difference-quotient bound with exponent `p = min(p, 2)` with zero `eLpNorm` overhead:
for any `A ≥ 0`, `r > 0`, and `1 ≤ p ≤ 2`,
`A ^ p ≤ (p / 2) * r ^ (p - 2) * A ^ 2 + (1 - p / 2) * r ^ p`. -/
lemma rpow_le_weighted_sq_of_le_two {p A r : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hA : 0 ≤ A) (hr : 0 < r) :
    A ^ p ≤ (p / 2) * r ^ (p - 2) * A ^ 2 + (1 - p / 2) * r ^ p := by
  have hw1 : 0 ≤ p / 2 := by linarith
  have hw2 : 0 ≤ 1 - p / 2 := by linarith
  have hwsum : p / 2 + (1 - p / 2) = 1 := by ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (sq_nonneg (A / r)) zero_le_one hwsum
  have hlhs : ((A / r) ^ 2) ^ (p / 2) * (1 : ℝ) ^ (1 - p / 2) = (A / r) ^ p := by
    rw [Real.one_rpow, mul_one, ← Real.rpow_natCast (A / r) 2,
      ← Real.rpow_mul (div_nonneg hA hr.le)]
    congr 1; push_cast; ring
  rw [hlhs, mul_one] at hgm
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_pos_of_pos hr p).le
  have h1 : (A / r) ^ p * r ^ p = A ^ p := by
    rw [Real.div_rpow hA hr.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr p).ne']
  have h2 : ((p / 2) * (A / r) ^ 2 + (1 - p / 2)) * r ^ p =
      (p / 2) * r ^ (p - 2) * A ^ 2 + (1 - p / 2) * r ^ p := by
    have hr2_eq : r ^ p / r ^ (2 : ℕ) = r ^ (p - 2) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr]; push_cast; rfl
    calc ((p / 2) * (A / r) ^ 2 + (1 - p / 2)) * r ^ p
        = (p / 2) * (r ^ p / r ^ (2 : ℕ)) * A ^ 2 + (1 - p / 2) * r ^ p := by
          rw [div_pow]; ring
      _ = (p / 2) * r ^ (p - 2) * A ^ 2 + (1 - p / 2) * r ^ p := by rw [hr2_eq]
  rwa [h1, h2] at hmul

/-- **Compactly Supported `H¹ ∩ L^∞` Translation Modulus Lemma (First Step of `Corollary 5.2`):**
If `w : R3 → ℝ` is measurable, bounded (`|w x| ≤ M_w`), vanishes outside `Metric.closedBall 0 R`
(`0 < R`), and satisfies the `H¹` `L²`-translation bound
`∫_{ℝ³} (w(x + y) - w(x))² dx ≤ C_H1² ‖y‖²`, then for EVERY `1 ≤ p < ∞` and EVERY `‖y‖ ≤ 1`:
`∫_{ℝ³} |w(x + y) - w(x)|^p dx ≤ C_w * ‖y‖^{min(p, 2)}`. -/
theorem h1_linfty_compact_translation_lp_bound {R M_w C_H1 p : ℝ}
    (hMw : 0 ≤ M_w) (hp1 : 1 ≤ p)
    {w : R3 → ℝ} (hw_meas : AEStronglyMeasurable w volume)
    (hw_bd : ∀ x : R3, |w x| ≤ M_w)
    (hw_supp : ∀ x : R3, R < ‖x‖ → w x = 0)
    (hw_L2 : ∀ y : R3, Integrable (fun x : R3 => (w (x + y) - w x) ^ 2) volume ∧
      ∫ x : R3, (w (x + y) - w x) ^ 2 ≤ C_H1 ^ 2 * ‖y‖ ^ 2) :
    let V_ball := (volume (Metric.closedBall (0 : R3) (R + 1))).toReal
    let C_w := if p ≤ 2 then (p / 2) * C_H1 ^ 2 + (1 - p / 2) * V_ball
      else (2 * M_w + 1) ^ (p - 2) * C_H1 ^ 2
    0 ≤ C_w ∧
      (∀ y : R3, ‖y‖ ≤ 1 → Integrable (fun x : R3 => |w (x + y) - w x| ^ p) volume) ∧
      ∀ y : R3, ‖y‖ ≤ 1 → ∫ x : R3, |w (x + y) - w x| ^ p ≤ C_w * ‖y‖ ^ (min p 2) := by
  intro V_ball C_w
  have hV_nn : 0 ≤ V_ball := ENNReal.toReal_nonneg
  have hCw_nn : 0 ≤ C_w := by
    dsimp only [C_w]
    split_ifs with hp2
    · exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg C_H1))
        (mul_nonneg (by linarith) hV_nn)
    · exact mul_nonneg (Real.rpow_nonneg (by linarith) (p - 2)) (sq_nonneg C_H1)
  have hS_fin : volume (Metric.closedBall (0 : R3) (R + 1)) < ⊤ :=
    (isCompact_closedBall (0 : R3) (R + 1)).measure_lt_top
  have hdiff_supp : ∀ {y x : R3}, ‖y‖ ≤ 1 → x ∉ Metric.closedBall (0 : R3) (R + 1) →
      w (x + y) - w x = 0 := fun {y x} hy hx => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hx0 : w x = 0 := hw_supp x (by linarith)
    have hxy0 : w (x + y) = 0 := hw_supp (x + y) (by
      have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
        simpa using norm_add_le (x + y) (-y)
      linarith [norm_neg y])
    rw [hxy0, hx0, sub_self]
  have hrpow_cont : Continuous (fun t : ℝ => t ^ p) :=
    continuous_id.rpow_const fun _ => Or.inr (by linarith)
  have hint : ∀ y : R3, ‖y‖ ≤ 1 → Integrable (fun x : R3 => |w (x + y) - w x| ^ p) volume := by
    intro y hy
    have hmeas_d : AEStronglyMeasurable (fun x : R3 => |w (x + y) - w x| ^ p) volume := by
      have h1 : AEStronglyMeasurable (fun x : R3 => w (x + y)) volume :=
        hw_meas.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume y).quasiMeasurePreserving
      exact hrpow_cont.comp_aestronglyMeasurable (h1.sub hw_meas).norm
    have hdom : Integrable
        (Set.indicator (Metric.closedBall (0 : R3) (R + 1))
          (fun _ : R3 => (2 * M_w) ^ p)) volume :=
      (integrableOn_const hS_fin.ne).integrable_indicator measurableSet_closedBall
    refine hdom.mono' hmeas_d (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    by_cases hx : x ∈ Metric.closedBall (0 : R3) (R + 1)
    · rw [Set.indicator_of_mem hx]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
      exact (abs_sub _ _).trans (by linarith [hw_bd (x + y), hw_bd x])
    · rw [Set.indicator_of_notMem hx, hdiff_supp hy hx, abs_zero,
        Real.zero_rpow (by linarith)]
  refine ⟨hCw_nn, hint, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hmin_pos : 0 < min p 2 := lt_min (by linarith) zero_lt_two
    have hp_ne : p ≠ 0 := by linarith
    simp [add_zero, sub_self, abs_zero, Real.zero_rpow hp_ne, Real.zero_rpow hmin_pos.ne']
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    by_cases hp2 : p ≤ 2
    · have hmin : min p 2 = p := min_eq_left hp2
      dsimp only [C_w]
      simp only [hp2, ↓reduceIte, hmin]
      have hind_eq : ∫ x : R3, |w (x + y) - w x| ^ p =
          ∫ x in Metric.closedBall (0 : R3) (R + 1), |w (x + y) - w x| ^ p := by
        rw [← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Metric.closedBall (0 : R3) (R + 1)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          dsimp only
          rw [hdiff_supp hy hx, abs_zero, Real.zero_rpow (by linarith)]
      rw [hind_eq]
      have hdom_rhs : IntegrableOn
          (fun x : R3 => (p / 2) * ‖y‖ ^ (p - 2) * (w (x + y) - w x) ^ 2 +
            (1 - p / 2) * ‖y‖ ^ p)
          (Metric.closedBall (0 : R3) (R + 1)) volume :=
        (((hw_L2 y).1.integrableOn.const_mul _).add (integrableOn_const hS_fin.ne))
      have hmono : ∫ x in Metric.closedBall (0 : R3) (R + 1), |w (x + y) - w x| ^ p ≤
          ∫ x in Metric.closedBall (0 : R3) (R + 1),
            ((p / 2) * ‖y‖ ^ (p - 2) * (w (x + y) - w x) ^ 2 + (1 - p / 2) * ‖y‖ ^ p) := by
        refine setIntegral_mono_on (hint y hy).integrableOn hdom_rhs measurableSet_closedBall
          fun x _ => ?_
        have h1 := rpow_le_weighted_sq_of_le_two hp1 hp2 (abs_nonneg (w (x + y) - w x)) hy_pos
        rwa [sq_abs] at h1
      refine hmono.trans ?_
      rw [integral_add ((hw_L2 y).1.integrableOn.const_mul _) (integrableOn_const hS_fin.ne),
        integral_const_mul, setIntegral_const, smul_eq_mul]
      have hset_le : ∫ x in Metric.closedBall (0 : R3) (R + 1), (w (x + y) - w x) ^ 2 ≤
          ∫ x : R3, (w (x + y) - w x) ^ 2 :=
        setIntegral_le_integral (hw_L2 y).1 (Eventually.of_forall fun _ => sq_nonneg _)
      have hterm1 : (p / 2) * ‖y‖ ^ (p - 2) *
          (∫ x in Metric.closedBall (0 : R3) (R + 1), (w (x + y) - w x) ^ 2) ≤
          (p / 2) * C_H1 ^ 2 * ‖y‖ ^ p := by
        have hle := mul_le_mul_of_nonneg_left (hset_le.trans (hw_L2 y).2)
          (by positivity : 0 ≤ (p / 2) * ‖y‖ ^ (p - 2))
        refine hle.trans_eq ?_
        have hrp : ‖y‖ ^ (p - 2) * ‖y‖ ^ 2 = ‖y‖ ^ p := by
          rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_pos]; push_cast; ring_nf
        calc (p / 2) * ‖y‖ ^ (p - 2) * (C_H1 ^ 2 * ‖y‖ ^ 2)
            = (p / 2) * C_H1 ^ 2 * (‖y‖ ^ (p - 2) * ‖y‖ ^ 2) := by ring
          _ = (p / 2) * C_H1 ^ 2 * ‖y‖ ^ p := by rw [hrp]
      have hV_eq : (volume.real (Metric.closedBall (0 : R3) (R + 1))) = V_ball := rfl
      rw [hV_eq]
      linarith
    · have hp2' : 2 < p := not_le.mp hp2
      have hmin : min p 2 = 2 := min_eq_right hp2'.le
      dsimp only [C_w]
      simp only [hp2, ↓reduceIte, hmin]
      have hpt : ∀ x : R3, |w (x + y) - w x| ^ p ≤
          (2 * M_w + 1) ^ (p - 2) * (w (x + y) - w x) ^ 2 := fun x => by
        by_cases h0 : w (x + y) - w x = 0
        · rw [h0, abs_zero, Real.zero_rpow (by linarith), zero_pow two_ne_zero, mul_zero]
        · have hap : 0 < |w (x + y) - w x| := abs_pos.mpr h0
          have hab : |w (x + y) - w x| ≤ 2 * M_w + 1 := by
            have := abs_sub (w (x + y)) (w x)
            linarith [hw_bd (x + y), hw_bd x]
          have hsp : |w (x + y) - w x| ^ p =
              |w (x + y) - w x| ^ (p - 2) * (w (x + y) - w x) ^ 2 := by
            rw [← sq_abs, ← Real.rpow_natCast |w (x + y) - w x| 2, ← Real.rpow_add hap]
            congr 1; push_cast; ring
          rw [hsp]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hap.le hab (by linarith)) (sq_nonneg _)
      have hmono := integral_mono (hint y hy) ((hw_L2 y).1.const_mul _) hpt
      rw [integral_const_mul] at hmono
      refine hmono.trans ?_
      have hmul := mul_le_mul_of_nonneg_left (hw_L2 y).2
        (Real.rpow_nonneg (by linarith : 0 ≤ 2 * M_w + 1) (p - 2))
      have hy2 : (‖y‖ ^ (2 : ℝ)) = ‖y‖ ^ (2 : ℕ) := by norm_cast
      rw [hy2]
      exact hmul.trans_eq (by ring)

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  by_cases hab : a ≤ b
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = (2 : ℝ) ^ p * b ^ p := Real.mul_rpow zero_le_two hb
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha p))
            (by positivity)
  · replace hab := not_le.mp hab
    calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = (2 : ℝ) ^ p * a ^ p := Real.mul_rpow zero_le_two ha
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb p))
            (by positivity)

/-- **Corollary 5.2 (`arXiv:2612.17170v3` §5.1) — Fractional `W^{s,p}(ℝ³)` Slobodeckij
Preservation Across the Full `s p < 2` Strip:**
For `0 < s < 1`, `1 ≤ p < ∞`, and **`s * p < 2`**, if `γ₀` is bounded (`|γ₀ x| ≤ M_γ`), equals `1`
outside `Metric.closedBall 0 R`, and satisfies `MemSlobodeckij3D s p (γ₀ - 1)`, then for any
bounded compactly supported `H¹` multiplier `w` (`|w x| ≤ M_w`, `w = 0` outside `closedBall 0 R`,
`∫ (w(x+y) - w(x))² ≤ C_H1² ‖y‖²`) and `|δ| * M_w < 1 / 2`, BOTH `γ₁ - 1` and
`γ₂ - 1 = γ₀ (1 + δ w)² - 1` belong to `MemSlobodeckij3D s p`! -/
theorem liouville_multiplier_memSlobodeckij3D_of_sp_lt_two
    {s p R M_γ M_w C_H1 δ : ℝ}
    (hs_pos : 0 < s) (hs_lt1 : s < 1) (hp1 : 1 ≤ p) (hsp_lt2 : s * p < 2)
    (hMγ : 1 ≤ M_γ) (hMw : 0 ≤ M_w)
    (hδ_small : |δ| * M_w < 1 / 2)
    {γ₀ w : R3 → ℝ}
    (hγ₀_bd : ∀ x : R3, |γ₀ x| ≤ M_γ)
    (hγ₀_supp : ∀ x : R3, R < ‖x‖ → γ₀ x = 1)
    (hγ₀_wsp : MemSlobodeckij3D s p (fun x => γ₀ x - 1))
    (hw_meas : AEStronglyMeasurable w volume)
    (hw_bd : ∀ x : R3, |w x| ≤ M_w)
    (hw_supp : ∀ x : R3, R < ‖x‖ → w x = 0)
    (hw_L2 : ∀ y : R3, Integrable (fun x : R3 => (w (x + y) - w x) ^ 2) volume ∧
      ∫ x : R3, (w (x + y) - w x) ^ 2 ≤ C_H1 ^ 2 * ‖y‖ ^ 2) :
    MemSlobodeckij3D s p (fun x => γ₀ x - 1) ∧
      MemSlobodeckij3D s p (fun x => γ₀ x * (1 + δ * w x) ^ 2 - 1) := by
  refine ⟨hγ₀_wsp, ?_⟩
  obtain ⟨hg0_meas, _, ⟨C_tr0, θ_0, hCtr0_nn, hθ0_gt, hg0_int, hg0_tr⟩⟩ := hγ₀_wsp
  obtain ⟨hCw_nn, hw_int, hw_tr⟩ :=
    h1_linfty_compact_translation_lp_bound hMw hp1 hw_meas hw_bd hw_supp hw_L2
  have hγ₀_meas : AEStronglyMeasurable γ₀ volume := by
    have : γ₀ = fun x => (γ₀ x - 1) + 1 := by funext x; ring
    rw [this]; exact hg0_meas.add aestronglyMeasurable_const
  let ρ : R3 → ℝ := fun x => 1 + δ * w x
  let g₂ : R3 → ℝ := fun x => γ₀ x * (ρ x) ^ 2 - 1
  have hρ_abs : ∀ x : R3, |ρ x| ≤ 3 / 2 := fun x => by
    dsimp only [ρ]
    have h1 : |δ * w x| < 1 / 2 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hw_bd x) (abs_nonneg δ)) hδ_small
    rw [abs_lt] at h1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hg2_meas : AEStronglyMeasurable g₂ volume :=
    (hγ₀_meas.mul ((aestronglyMeasurable_const.add (hw_meas.const_mul δ)).pow 2)).sub
      aestronglyMeasurable_const
  -- Step 1: Global `L^p(ℝ³)` bound on `g₂` via compact support in `closedBall 0 R`
  have hBR_fin : volume (Metric.closedBall (0 : R3) R) < ⊤ :=
    (isCompact_closedBall (0 : R3) R).measure_lt_top
  have hg2_supp : ∀ x : R3, R < ‖x‖ → g₂ x = 0 := fun x hx => by
    dsimp only [g₂, ρ]
    rw [hγ₀_supp x hx, hw_supp x hx]; ring
  have hrpow_cont : Continuous (fun t : ℝ => t ^ p) :=
    continuous_id.rpow_const fun _ => Or.inr (by linarith)
  have hg2_lp : ∃ C_lp : ℝ, 0 ≤ C_lp ∧ ∫ x : R3, |g₂ x| ^ p ≤ C_lp := by
    set B_max : ℝ := (9 / 4) * M_γ + 1
    have hBm_nn : 0 ≤ B_max := by dsimp only [B_max]; linarith
    have hdom : Integrable
        (Set.indicator (Metric.closedBall (0 : R3) R) (fun _ : R3 => B_max ^ p)) volume :=
      (integrableOn_const hBR_fin.ne).integrable_indicator measurableSet_closedBall
    have hpt : ∀ x : R3, |g₂ x| ^ p ≤
        Set.indicator (Metric.closedBall (0 : R3) R) (fun _ : R3 => B_max ^ p) x := fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) R
      · rw [Set.indicator_of_mem hx]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
        dsimp only [g₂]
        have hρ2 : (ρ x) ^ 2 ≤ 9 / 4 := by
          have := hρ_abs x; rw [abs_le] at this; nlinarith
        have hprod : |γ₀ x * (ρ x) ^ 2| ≤ (9 / 4) * M_γ := by
          rw [abs_mul, abs_sq]
          calc |γ₀ x| * (ρ x) ^ 2 ≤ M_γ * (9 / 4) :=
                mul_le_mul (hγ₀_bd x) hρ2 (sq_nonneg _) (by linarith)
            _ = (9 / 4) * M_γ := by ring
        rw [abs_le] at hprod ⊢
        exact ⟨by dsimp only [B_max]; linarith, by dsimp only [B_max]; linarith⟩
      · rw [Set.indicator_of_notMem hx]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        rw [hg2_supp x hx, abs_zero, Real.zero_rpow (by linarith)]
    have hint_g2 : Integrable (fun x : R3 => |g₂ x| ^ p) volume := by
      refine hdom.mono' (hrpow_cont.comp_aestronglyMeasurable hg2_meas.norm)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact hpt x
    refine ⟨B_max ^ p * (volume (Metric.closedBall (0 : R3) R)).toReal,
      mul_nonneg (Real.rpow_nonneg hBm_nn p) ENNReal.toReal_nonneg, ?_⟩
    have hm := integral_mono hint_g2 hdom hpt
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
      at hm
    exact hm
  -- Step 2: Slobodeckij translation modulus with exponent `θ := min θ_0 (min p 2) > s * p`
  have hsp_lt_min : s * p < min p 2 :=
    lt_min (by nlinarith [hs_lt1, hp1]) hsp_lt2
  set θ : ℝ := min θ_0 (min p 2)
  have hθ_gt : s * p < θ := lt_min hθ0_gt hsp_lt_min
  have hθ_pos : 0 < θ := (mul_pos hs_pos (by linarith)).trans hθ_gt
  set A₁ : ℝ := (2 : ℝ) ^ p * ((9 / 4 : ℝ) ^ p)
  set A₂ : ℝ := (2 : ℝ) ^ p * ((3 * M_γ * |δ| + 1) ^ p)
  have hA1_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA2_nn : 0 ≤ A₂ :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith [hMγ, abs_nonneg δ]) p)
  have hpt_diff : ∀ y x : R3,
      |g₂ (x + y) - g₂ x| ^ p ≤
        A₁ * |(γ₀ (x + y) - 1) - (γ₀ x - 1)| ^ p +
          A₂ * |w (x + y) - w x| ^ p := fun y x => by
    have hid : g₂ (x + y) - g₂ x =
        (ρ (x + y)) ^ 2 * ((γ₀ (x + y) - 1) - (γ₀ x - 1)) +
          γ₀ x * (ρ (x + y) + ρ x) * δ * (w (x + y) - w x) := by
      dsimp only [g₂, ρ]; ring
    rw [hid]
    have htri := Real.rpow_le_rpow (abs_nonneg _)
      (abs_add_le ((ρ (x + y)) ^ 2 * ((γ₀ (x + y) - 1) - (γ₀ x - 1)))
        (γ₀ x * (ρ (x + y) + ρ x) * δ * (w (x + y) - w x))) (by linarith : 0 ≤ p)
    refine htri.trans
      ((add_rpow_le_two_rpow_mul (by linarith) (abs_nonneg _) (abs_nonneg _)).trans ?_)
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) p)
      dsimp only [A₁]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith))
        (by positivity)
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hρ_abs (x + y); rw [abs_le] at this; nlinarith
    · rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) p)
      dsimp only [A₂]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith))
        (by positivity)
      rw [abs_mul, abs_mul]
      have hρs : |ρ (x + y) + ρ x| ≤ 3 :=
        (abs_add_le _ _).trans (by linarith [hρ_abs (x + y), hρ_abs x])
      have h1 : |γ₀ x| * |ρ (x + y) + ρ x| ≤ M_γ * 3 :=
        mul_le_mul (hγ₀_bd x) hρs (abs_nonneg _) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg δ)
      linarith
  have hg2_diff_int : ∀ y : R3, ‖y‖ ≤ 1 →
      Integrable (fun x : R3 => |g₂ (x + y) - g₂ x| ^ p) volume := fun y hy => by
    have hmeas_d : AEStronglyMeasurable (fun x : R3 => |g₂ (x + y) - g₂ x| ^ p) volume := by
      have h1 : AEStronglyMeasurable (fun x : R3 => g₂ (x + y)) volume :=
        hg2_meas.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume y).quasiMeasurePreserving
      exact hrpow_cont.comp_aestronglyMeasurable (h1.sub hg2_meas).norm
    refine (((hg0_int y hy).const_mul A₁).add ((hw_int y hy).const_mul A₂)).mono' hmeas_d
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hpt_diff y x
  set C_w : ℝ := if p ≤ 2
    then (p / 2) * C_H1 ^ 2 + (1 - p / 2) * (volume (Metric.closedBall (0 : R3) (R + 1))).toReal
    else (2 * M_w + 1) ^ (p - 2) * C_H1 ^ 2
  refine ⟨hg2_meas, hg2_lp, ⟨A₁ * C_tr0 + A₂ * C_w, θ,
    add_nonneg (mul_nonneg hA1_nn hCtr0_nn) (mul_nonneg hA2_nn hCw_nn), hθ_gt, hg2_diff_int,
    fun y hy => ?_⟩⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hp_ne : p ≠ 0 := by linarith
    simp [add_zero, sub_self, abs_zero, Real.zero_rpow hp_ne, Real.zero_rpow hθ_pos.ne']
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hm := integral_mono (hg2_diff_int y hy)
      (((hg0_int y hy).const_mul A₁).add ((hw_int y hy).const_mul A₂)) (hpt_diff y)
    change ∫ x : R3, |g₂ (x + y) - g₂ x| ^ p ≤
      ∫ x : R3, (A₁ * |(γ₀ (x + y) - 1) - (γ₀ x - 1)| ^ p +
        A₂ * |w (x + y) - w x| ^ p) at hm
    rw [integral_add ((hg0_int y hy).const_mul A₁) ((hw_int y hy).const_mul A₂),
      integral_const_mul, integral_const_mul] at hm
    have hr1 : ‖y‖ ^ θ_0 ≤ ‖y‖ ^ θ :=
      Real.rpow_le_rpow_of_exponent_ge hy_pos hy (min_le_left _ _)
    have hr2 : ‖y‖ ^ (min p 2) ≤ ‖y‖ ^ θ :=
      Real.rpow_le_rpow_of_exponent_ge hy_pos hy (min_le_right _ _)
    have hb1 : A₁ * (∫ x : R3, |(γ₀ (x + y) - 1) - (γ₀ x - 1)| ^ p) ≤ A₁ * C_tr0 * ‖y‖ ^ θ := by
      calc A₁ * (∫ x : R3, |(γ₀ (x + y) - 1) - (γ₀ x - 1)| ^ p)
          ≤ A₁ * (C_tr0 * ‖y‖ ^ θ_0) :=
            mul_le_mul_of_nonneg_left (hg0_tr y hy) hA1_nn
        _ = (A₁ * C_tr0) * ‖y‖ ^ θ_0 := by ring
        _ ≤ (A₁ * C_tr0) * ‖y‖ ^ θ :=
            mul_le_mul_of_nonneg_left hr1 (mul_nonneg hA1_nn hCtr0_nn)
    have hb2 : A₂ * (∫ x : R3, |w (x + y) - w x| ^ p) ≤ A₂ * C_w * ‖y‖ ^ θ := by
      calc A₂ * (∫ x : R3, |w (x + y) - w x| ^ p)
          ≤ A₂ * (C_w * ‖y‖ ^ (min p 2)) :=
            mul_le_mul_of_nonneg_left (hw_tr y hy) hA2_nn
        _ = (A₂ * C_w) * ‖y‖ ^ (min p 2) := by ring
        _ ≤ (A₂ * C_w) * ‖y‖ ^ θ :=
            mul_le_mul_of_nonneg_left hr2 (mul_nonneg hA2_nn hCw_nn)
    linarith

/-! ## Section 4: 3D Binary-Tree Scaling Threshold (`s p < 2` vs `s p < 1`) & Collar Moments -/

/-- **Exact 3D Self-Similar Binary-Tree Scaling Threshold (`Appendix B.2` / `Remark 1.4` Audit):**
In dimension `n = 3`, a self-similar binary tree of ratio `r ∈ (0, 1)` simultaneously achieves
`H¹₀ ∩ L^∞` dipole series convergence (`2 * r^{3 - 2} = 2 * r > 1 ⟺ r > 1 / 2`) AND self-similar
`W^{s,p}` coefficient summability (`2 * r^{3 - s * p} < 1`) **if and only if `s * p < 2`**!
Moreover, when `s * p < 2`, the closed-form ratio `r = (1 / 2) ^ (2 / (4 - s * p))` explicitly
witnesses `1 / 2 < r < 1` and `2 * r ^ (3 - s * p) < 1`. -/
theorem exists_tree_ratio_iff_sp_lt_two (s p : ℝ) :
    (∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧ 2 * r ^ (3 - s * p) < 1) ↔ s * p < 2 := by
  constructor
  · rintro ⟨r, hr_lo, hr_hi, hsum⟩
    by_contra hge
    replace hge := not_lt.mp hge
    have hexp_le1 : 3 - s * p ≤ 1 := by linarith
    have hr_pos : 0 < r := by linarith
    have hr_pow_ge : r ≤ r ^ (3 - s * p) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr_hi.le hexp_le1
    linarith
  · intro hsp
    have h4 : 0 < 4 - s * p := by linarith
    set r : ℝ := (1 / 2 : ℝ) ^ (2 / (4 - s * p))
    have hexp_pos : 0 < 2 / (4 - s * p) := div_pos zero_lt_two h4
    have hexp_lt1 : 2 / (4 - s * p) < 1 := (div_lt_one h4).mpr (by linarith)
    have hr_lo : 1 / 2 < r := by
      dsimp only [r]
      conv_lhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hexp_lt1
    have hr_hi : r < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
    have hr_sum : 2 * r ^ (3 - s * p) < 1 := by
      have hrpow : r ^ (3 - s * p) = (1 / 2 : ℝ) ^ (2 * (3 - s * p) / (4 - s * p)) := by
        dsimp only [r]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), div_mul_eq_mul_div]
      have hexp_gt1 : 1 < 2 * (3 - s * p) / (4 - s * p) :=
        (one_lt_div h4).mpr (by linarith)
      have hlt_half : r ^ (3 - s * p) < 1 / 2 := by
        rw [hrpow]
        conv_rhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hexp_gt1
      linarith
    exact ⟨r, hr_lo, hr_hi, hr_sum⟩

/-- **Why Piecewise-Constant Subcube Jumps (`Theorem 1.2`) Stop at `s p < 1`:**
An indicator jump across a flat `2D` subcube face in `ℝ³` has `L^p` translation difference
`‖τ_y 1_Q - 1_Q‖_{L^p}^p ≍ ‖y‖^1`, whose Slobodeckij radial shell series
`∑_{k ≥ 0} ((1 / 2)^{1 - s p})^k` converges **if and only if `s * p < 1`**. -/
theorem cube_indicator_jump_shell_summable_iff_sp_lt_one (s p : ℝ) :
    Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ (1 - s * p)) ^ k) ↔ s * p < 1 := by
  rw [summable_geometric_iff_norm_lt_one]
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  constructor
  · intro hlt
    by_contra hge
    replace hge := not_lt.mp hge
    have hexp : 1 - s * p ≤ 0 := by linarith
    have hge1 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - s * p) := by
      simpa [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hexp
    linarith
  · intro hlt
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hlt)

/-- **Appendix B.2 Collar Flux 2-Moment Primitive (`F(t) = ∫_t^T (z - t) R(z) dz`):**
For any continuous collar residual `R : ℝ → ℝ` on `[0, T]`, `F(T) = 0`, and `F(0)` together with
its right-hand linear Taylor slope `-∫_0^T R(z) dz` vanish at `t = 0` **if and only if** both the
zeroth and first collar moments `∫_0^T R(z) dz = 0` and `∫_0^T z R(z) dz = 0` vanish! -/
noncomputable def collarMomentPrimitive (T : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z in t..T, (z - t) * R z

theorem collarMomentPrimitive_vanish_iff_moments_zero (T : ℝ) (R : ℝ → ℝ) :
    collarMomentPrimitive T R T = 0 ∧
      ((collarMomentPrimitive T R 0 = 0 ∧ -∫ z in (0 : ℝ)..T, R z = 0) ↔
        (∫ z in (0 : ℝ)..T, R z = 0 ∧ ∫ z in (0 : ℝ)..T, z * R z = 0)) := by
  refine ⟨by simp [collarMomentPrimitive], ?_⟩
  have hF0 : collarMomentPrimitive T R 0 = ∫ z in (0 : ℝ)..T, z * R z := by
    unfold collarMomentPrimitive
    simp only [sub_zero]
  rw [hF0, neg_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩

/-- **Simultaneous 3D Binary-Tree Dipole (`H¹₀ ∩ L^∞`) & Coefficient (`W^{s,p}`) Geometric
Convergence Theorem across the Full `s p < 2` Range (incl. `W^{1,p}` for `1 ≤ p < 2`):**
For ANY `s, p, q : ℝ` with `s * p ≤ q` and `q < 2` (in particular `s = 1, 1 ≤ p < 2` with
`q = (p + 2) / 2 < 2`), there exists an explicit similarity ratio `r ∈ (1 / 2, 1)` such that:
1. **Dipole potential `H¹₀ ∩ L^∞` level bounds (`C * (2 r)^{-j}`) are summable:**
   `∑'_{j : ℕ} ((2 * r)⁻¹) ^ j = (1 - (2 * r)⁻¹)⁻¹ > 0`;
2. **Self-similar `W^{s,p}` block norms (`C * (2 r^{3 - s p})^j`) are summable:**
   `∑'_{j : ℕ} (2 * r ^ (3 - s * p)) ^ j = (1 - 2 * r ^ (3 - s * p))⁻¹ > 0`;
3. **Leaf-pairing decay (`C * r^N`) tends to `0` as `N → ∞`:**
   `Tendsto (fun N : ℕ => r ^ N) atTop (𝓝 0)`. -/
theorem binary_tree_h10_and_wsp_simultaneous_convergence_3D {s p q : ℝ}
    (hsp_le_q : s * p ≤ q) (hq_lt2 : q < 2) :
    ∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧
      Summable (fun j : ℕ => ((2 * r)⁻¹) ^ j) ∧
      Summable (fun j : ℕ => (2 * r ^ (3 - s * p)) ^ j) ∧
      Tendsto (fun N : ℕ => r ^ N) atTop (𝓝 0) := by
  obtain ⟨r, hr_lo, hr_hi, hr_q⟩ := (exists_tree_ratio_iff_sp_lt_two q 1).mpr (by linarith)
  rw [mul_one] at hr_q
  have hr_pos : 0 < r := by linarith
  have h2r_gt1 : 1 < 2 * r := by linarith
  have hinv_nn : 0 ≤ (2 * r)⁻¹ := by positivity
  have hinv_lt1 : (2 * r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2r_gt1
  have hr_sp_le : r ^ (3 - s * p) ≤ r ^ (3 - q) :=
    Real.rpow_le_rpow_of_exponent_ge hr_pos hr_hi.le (by linarith)
  have h2rsp_nn : 0 ≤ 2 * r ^ (3 - s * p) := by positivity
  have h2rsp_lt1 : 2 * r ^ (3 - s * p) < 1 := by linarith
  exact ⟨r, hr_lo, hr_hi,
    summable_geometric_of_lt_one hinv_nn hinv_lt1,
    summable_geometric_of_lt_one h2rsp_nn h2rsp_lt1,
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_hi⟩

/-- **End-to-End 3D Binary-Tree DtN Invisibility & `W^{s,p}` Sharpness Assembly (`Theorem 1.2` +
`Remark 1.4` / `Appendix B.2` across `0 < s < 1`, `1 ≤ p < ∞`, `s p < 2`):**
Combines `exists_tree_ratio_iff_sp_lt_two`, `liouville_multiplier_dtn_invisibility_3D`
(`Proposition 5.1`), and `liouville_multiplier_memSlobodeckij3D_of_sp_lt_two` (`Corollary 5.2`):
given any measurable uniformly elliptic background `γ₀` equal to `1` outside `closedBall 0 r_0`
(`0 < r_0 < L / 2`) with `MemSlobodeckij3D s p (γ₀ - 1)` and any tree-limit `H¹₀ ∩ L^∞` dipole
potential `P` satisfying the limiting orthogonality `(5.1)` and `L²` difference-quotient bound,
`γ₁ = γ₀` and `γ₂ = γ₀ (1 + δ P.w)²` simultaneously:
1. Admit an admissible self-similar binary-tree ratio `r ∈ (1/2, 1)` with `2 * r ^ (3 - s * p) < 1`;
2. Are measurable uniformly elliptic on `Q_L` (`c_min / 4 ≤ γ_j ≤ (9 / 4) * C_max`) and equal `1`
   on `{x ∈ Q_L | r_0 < ‖x‖}`;
3. Both satisfy `MemSlobodeckij3D s p (γ_j - 1)`;
4. Differ on a set of strictly positive 3D Lebesgue measure while having **identical**
   `weakScalarDtNPairing` on all `C²` boundary traces! -/
theorem binary_tree_invisibility_assembly_3D
    {L c_min C_max r_0 M_γ M_w C_H1 δ s p : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min)
    (hr0_pos : 0 < r_0) (hr0_lt : r_0 < L / 2)
    (hs_pos : 0 < s) (hs_lt1 : s < 1) (hp1 : 1 ≤ p) (hsp_lt2 : s * p < 2)
    (hMγ : 1 ≤ M_γ) (hMw : 0 ≤ M_w)
    (hδ_ne : δ ≠ 0) (hδ_small : |δ| * M_w < 1 / 2)
    {γ₀ : R3 → ℝ} (hγ₀ : IsMeasurableElliptic L c_min C_max γ₀)
    (hγ₀_bd : ∀ x : R3, |γ₀ x| ≤ M_γ)
    (hγ₀_supp : ∀ x : R3, r_0 < ‖x‖ → γ₀ x = 1)
    (hγ₀_wsp : MemSlobodeckij3D s p (fun x => γ₀ x - 1))
    (P : InteriorBoundedH10 L hL r_0 M_w)
    (hP_supp_pos : 0 < volume {x ∈ boxSetND b3 L | P.w x ≠ 0})
    (hw_meas : AEStronglyMeasurable P.w volume)
    (hw_L2 : ∀ y : R3, Integrable (fun x : R3 => (P.w (x + y) - P.w x) ^ 2) volume ∧
      ∫ x : R3, (P.w (x + y) - P.w x) ^ 2 ≤ C_H1 ^ 2 * ‖y‖ ^ 2)
    (horth : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      let U := weakScalarDirichletLift hL hc_min hγ₀ (embH1 L hL g (hg.of_le (by norm_num)))
      (∃ M_u : ℝ, 0 ≤ M_u ∧
        ∀ᵐ x ∂(μBox3 L), |(U.1 x : EuclideanSpace ℝ (Fin 4)) 0| ≤ M_u) ∧
      ∃ c_u : ℝ, ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
        h1ScalarBilin L γ₀ P.W
          (mulSmoothH1 L hL φ hφ (U - embH1 L hL (fun _ => c_u) contDiff_const)) = 0) :
    let γ₁ : R3 → ℝ := γ₀
    let γ₂ : R3 → ℝ := fun x => γ₀ x * (1 + δ * P.w x) ^ 2
    (∃ r : ℝ, 1 / 2 < r ∧ r < 1 ∧ 2 * r ^ (3 - s * p) < 1) ∧
    MemSlobodeckij3D s p (fun x => γ₁ x - 1) ∧
    MemSlobodeckij3D s p (fun x => γ₂ x - 1) ∧
    ∃ (hγ₁ : IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max) γ₁)
      (hγ₂ : IsMeasurableElliptic L (c_min / 4) ((9 / 4) * C_max) γ₂),
      (∀ x ∈ boxSetND b3 L, r_0 < ‖x‖ → γ₁ x = 1 ∧ γ₂ x = 1) ∧
      0 < volume {x ∈ boxSetND b3 L | γ₁ x ≠ γ₂ x} ∧
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        weakScalarDtNPairing hL (by positivity : 0 < c_min / 4) hγ₁
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakScalarDtNPairing hL (by positivity : 0 < c_min / 4) hγ₂
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) := by
  intro γ₁ γ₂
  have htree := (exists_tree_ratio_iff_sp_lt_two s p).mpr hsp_lt2
  have hwsp := liouville_multiplier_memSlobodeckij3D_of_sp_lt_two
    hs_pos hs_lt1 hp1 hsp_lt2 hMγ hMw hδ_small hγ₀_bd hγ₀_supp hγ₀_wsp
    hw_meas P.hw_bd P.hw_supp hw_L2
  have hdtn := liouville_multiplier_dtn_invisibility_3D
    hL hc_min hr0_pos hr0_lt hδ_ne hδ_small hγ₀ (fun x _ hx => hγ₀_supp x hx)
    P hP_supp_pos horth
  exact ⟨htree, hwsp.1, hwsp.2, hdtn⟩

end MathlibExt.Analysis.Scattering.RoughCalderonInvisibility3D
