/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DisjointPatchStatement3D
public import MathlibExt.Analysis.Scattering.DisjointPatchSphereCrossing3D
public import MathlibExt.Analysis.Scattering.DisjointPatchShellChain3D
public import MathlibExt.Analysis.Scattering.DisjointPatchFormBound3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeInv3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStabilityWitness3D

/-! # Disjoint patches: reduction of the patch stability theorem to Theorem A

Pass 1 (`pass_one`): data measured on a source patch `Γs` and a receiver patch `Γr` control the
data on all receivers. With `z = u₁ - v₂ ∈ H¹₀(B)` and `D(w) = Q₁(u₁, w) - Q₂(v₂, w)`, on the collar
`3/4 < |x| < 1` (where every potential vanishes) `D(w) = ∫_B ∇z · ∇w`; a Dirichlet principle, a
Caccioppoli shell chain and the sphere crossing give a Hölder bound on the collar energy of `z`.

Pass 2 (`transpose_patch`, `pass_two`): the transpose (potentials `negA`) swaps the roles of sources
and receivers, so one more pass gives full data `MagDataErrLe` with a Hölder rate.

Reduction (`patchStabV2_of_thmA`): `UnboundedMagStabThmA → UnboundedMagPatchStabV2`. The patch
theorem assumes the Dirichlet problem is uniformly solvable over the class with bound `K`
(`DirichletSolvLe`); solvability is assumed, not proved. -/
set_option autoImplicit false
@[expose] public noncomputable section
namespace MathlibExt.Analysis.Scattering.DisjointPatchReduction3D

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal ComplexConjugate ContDiff Topology
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.DisjointPatchFormBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

/-! ## Stage 1: the collar form -/

/-- The integrand vanishes where the test function and its gradient vanish. -/
theorem magIntegrand_of_w_zero (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) {w : R3 → ℂ}
    {Gw : Fin 3 → R3 → ℂ} {x : R3} (hw : w x = 0) (hGw : ∀ j, Gw j x = 0) :
    magIntegrand P u G w Gw x = 0 := by
  simp [magIntegrand, hw, hGw]

/-- Where the potentials vanish the integrand is `∇u · ∇w`. -/
theorem magIntegrand_of_pot_zero (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Gw : Fin 3 → R3 → ℂ) {x : R3} (hA : ∀ j, P.A j x = 0) (hg0 : P.g0 x = 0)
    (hg : ∀ j, P.g j x = 0) : magIntegrand P u G w Gw x = ∑ j, G j x * Gw j x := by
  simp [magIntegrand, hA, hg0, hg]

/-- `w` (with its gradient) vanishes on `B̄(3/4)`. -/
def CollarSupp (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) : Prop :=
  ∀ᵐ x ∂μB, x ∈ closedBall (0 : R3) (3 / 4) → w x = 0 ∧ ∀ j, Gw j x = 0

/-- **The collar form.** For `w` supported in the collar, `Q_P(u, w) = ∫_B ∇u · ∇w`. -/
theorem magForm_eq_grad_of_collar {P : MagPot}
    (hP : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) →
      (∀ j, P.A j x = 0) ∧ P.g0 x = 0 ∧ ∀ j, P.g j x = 0)
    (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) {w : R3 → ℂ} {Gw : Fin 3 → R3 → ℂ} (hw : CollarSupp w Gw) :
    magForm P u G w Gw = ∫ x, ∑ j, G j x * Gw j x ∂μB := by
  refine integral_congr_ae ((ae_restrict_of_ae hP).mp (hw.mono fun x hx hPx => ?_))
  by_cases hb : x ∈ closedBall (0 : R3) (3 / 4)
  · obtain ⟨h1, h2⟩ := hx hb
    rw [magIntegrand_of_w_zero P u G h1 h2]; simp [h2]
  · obtain ⟨hA, hg0, hg⟩ := hPx hb
    exact magIntegrand_of_pot_zero P u G w Gw hA hg0 hg

/-- **`D(w) = ∫_B ∇z · ∇w` on the collar**, for `z = u₁ - v₂` (gradients `G₁ - G₂` a.e. on `B`). -/
theorem magForm_sub_eq_grad_of_collar {P₁ P₂ : MagPot}
    (hP₁ : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) →
      (∀ j, P₁.A j x = 0) ∧ P₁.g0 x = 0 ∧ ∀ j, P₁.g j x = 0)
    (hP₂ : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) →
      (∀ j, P₂.A j x = 0) ∧ P₂.g0 x = 0 ∧ ∀ j, P₂.g j x = 0)
    {u₁ v₂ : R3 → ℂ} {G₁ G₂ Gz : Fin 3 → R3 → ℂ} (hG₁ : ∀ j, MemLp (G₁ j) 2 μB)
    (hG₂ : ∀ j, MemLp (G₂ j) 2 μB) (hGz : ∀ j, ∀ᵐ x ∂μB, Gz j x = G₁ j x - G₂ j x)
    {w : R3 → ℂ} {Gw : Fin 3 → R3 → ℂ} (hGw : ∀ j, MemLp (Gw j) 2 μB) (hw : CollarSupp w Gw) :
    magForm P₁ u₁ G₁ w Gw - magForm P₂ v₂ G₂ w Gw = ∫ x, ∑ j, Gz j x * Gw j x ∂μB := by
  rw [magForm_eq_grad_of_collar hP₁ u₁ G₁ hw, magForm_eq_grad_of_collar hP₂ v₂ G₂ hw,
    ← integral_sub (integrable_finsetSum _ fun j _ => integrable_mul_two (hG₁ j) (hGw j))
      (integrable_finsetSum _ fun j _ => integrable_mul_two (hG₂ j) (hGw j))]
  refine integral_congr_ae ?_
  have hall : ∀ᵐ x ∂μB, ∀ j, Gz j x = G₁ j x - G₂ j x := ae_all_iff.2 hGz
  refine hall.mono fun x hx => ?_
  simp only [hx, sub_mul, Finset.sum_sub_distrib]

/-! ## Stage 2: real test functions -/

/-- The complexification of a real function. -/
def cplx (φ : R3 → ℝ) : R3 → ℂ := fun x => (φ x : ℂ)

theorem isTest_cplx {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IsTest (cplx φ) :=
  ⟨Complex.ofRealCLM.contDiff.comp hφ, hc.comp_left Complex.ofReal_zero⟩

theorem tsupport_cplx (φ : R3 → ℝ) : tsupport (cplx φ) ⊆ tsupport φ :=
  tsupport_comp_subset Complex.ofReal_zero _

theorem pd_cplx {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) (x : R3) :
    pd j (cplx φ) x = (gradVec φ x j : ℂ) := by
  have h : HasFDerivAt (cplx φ) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hφ.differentiable (by simp)) x).hasFDerivAt
  simp [pd, h.fderiv, gradVec]

/-- A complex test function is in `H¹(B)`. -/
theorem isH1B_of_isTest {φ : R3 → ℂ} (hφ : IsTest φ) : IsH1B φ (fun j => pd j φ) := by
  obtain ⟨hs, hc⟩ := hφ
  have hcont : Continuous φ := hs.continuous
  have hpdc : ∀ j, Continuous (pd j φ) := fun j =>
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hpds : ∀ j, HasCompactSupport (pd j φ) := fun j => hc.fderiv_apply (𝕜 := ℝ) _
  refine ⟨⟨(hcont.memLp_of_hasCompactSupport hc).restrict _,
    fun j => ((hpdc j).memLp_of_hasCompactSupport (hpds j)).restrict _, fun ψ hψ j => ?_⟩,
    (hcont.memLp_of_hasCompactSupport hc).restrict _⟩
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hs.differentiable (by simp)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := φ) (g := ψ) (v := EuclideanSpace.single j (1 : ℝ))
    (((hpdc j).mul hψ.1.continuous).integrable_of_hasCompactSupport (hpds j).mul_right)
    ((hcont.mul ((hψ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right)
    ((hcont.mul hψ.1.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hφd x) (fun x _ => hψd x)
  simpa [pd] using this

theorem pd_eq_zero_of_notMem_tsupport {φ : R3 → ℂ} {x : R3} (hx : x ∉ tsupport φ) (j : Fin 3) :
    pd j φ x = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (Function.mem_support.2 h))
  simp [pd, this]

/-- A test function whose support avoids the sphere outside `Γ` has trace vanishing off `Γ`. -/
theorem traceVanishOff_of_tsupport {Γ : Set R3} {φ : R3 → ℂ}
    (h : ∀ q ∈ sphere (0 : R3) 1, q ∉ Γ → q ∉ tsupport φ) :
    TraceVanishOff Γ φ (fun j => pd j φ) := by
  intro q hq hqΓ
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl q (h q hq hqΓ)
  refine ⟨r, hr, fun θ _ hθ j => ?_⟩
  have h1 : ∀ x, (ball (0 : R3) 1).indicator φ x * pd j θ x = 0 := fun x => by
    by_cases hx : x ∈ ball q r
    · simp [Set.indicator_apply, image_eq_zero_of_notMem_tsupport (hrs hx)]
    · rw [pd_eq_zero_of_notMem_tsupport (fun h' => hx (hθ h')) j, mul_zero]
  have h2 : ∀ x, (ball (0 : R3) 1).indicator (pd j φ) x * θ x = 0 := fun x => by
    by_cases hx : x ∈ ball q r
    · simp [Set.indicator_apply, pd_eq_zero_of_notMem_tsupport (hrs hx) j]
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hθ h')), mul_zero]
  beta_reduce
  simp only [h1, h2, integral_zero, neg_zero]

/-! ## Stage 3: the facts about `z ∈ H¹₀(B)` that the crossing and the Weyl lemma need -/

open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D in
theorem hasCompactSupport_of_tsupport_ball {φ : R3 → ℝ} {c : R3} {r : ℝ}
    (hs : tsupport φ ⊆ ball c r) : HasCompactSupport φ :=
  (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport φ)
    (hs.trans ball_subset_closedBall)

theorem re_integral_eq {f : R3 → ℂ} {μ : Measure R3} (hf : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := by
  have := integral_re (𝕜 := ℂ) hf
  simpa only [RCLike.re_to_complex] using this

theorem memLp_cplx {φ : R3 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (p : ℝ≥0∞) :
    MemLp (cplx φ) p volume :=
  (Complex.continuous_ofReal.comp hφ).memLp_of_hasCompactSupport
    (hc.comp_left Complex.ofReal_zero)

theorem memLp_gradVec {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 3)
    (p : ℝ≥0∞) : MemLp (cplx fun x => gradVec φ x i) p volume :=
  memLp_cplx (MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.gradVec_contDiff
    hφ i).continuous (hc.fderiv_apply (𝕜 := ℝ) _) p

/-- **Zero trace near the sphere** (the crossing's `hzt`), for the real part of `z ∈ H¹₀(B)`. -/
theorem zeroTrace_re {z : R3 → ℂ} {Gz : Fin 3 → R3 → ℂ} (hz : IsH10B z Gz) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin 3) :
    ∫ x, ((z x).re * gradVec φ x j + (Gz j x).re * φ x) ∂μB = 0 := by
  have hw := hz.2.2.2.1 (cplx φ) (isTest_cplx hφ hc) j
  have hG0 := gradient_zero_off_ball hz.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 j
  have hpd : pd j (cplx φ) = cplx fun x => gradVec φ x j := funext fun x => pd_cplx hφ j x
  rw [hpd] at hw
  have hi1 : Integrable (fun x => z x * cplx (fun x => gradVec φ x j) x) μB :=
    integrable_mul_two (hz.1.restrict _) ((memLp_gradVec hφ hc j 2).restrict _)
  have hi2 : Integrable (fun x => Gz j x * cplx φ x) μB :=
    integrable_mul_two ((hz.2.2.1 j).restrict _) ((memLp_cplx hφ.continuous hc 2).restrict _)
  have e1 : ∫ x, z x * cplx (fun x => gradVec φ x j) x =
      ∫ x, z x * cplx (fun x => gradVec φ x j) x ∂μB :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero (hz.2.2.2.2.mono fun x hx hx' => by
      rw [hx hx', zero_mul])).symm
  have e2 : ∫ x, Gz j x * cplx φ x = ∫ x, Gz j x * cplx φ x ∂μB :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero (hG0.mono fun x hx hx' => by
      rw [hx hx', zero_mul])).symm
  have hsum : ∫ x, (z x * cplx (fun x => gradVec φ x j) x + Gz j x * cplx φ x) ∂μB = 0 := by
    rw [integral_add hi1 hi2, ← e1, ← e2, hw, neg_add_cancel]
  have := re_integral_eq (f := fun x => z x * cplx (fun x => gradVec φ x j) x + Gz j x * cplx φ x)
    (hi1.add hi2)
  rw [hsum, Complex.zero_re] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [cplx, Complex.add_re, Complex.mul_re]

/-- **Flux at receivers** (the crossing's `hD`): a bound on the complex collar functional gives the
Laplacian bound on the real part. -/
theorem flux_re_le {Gz : Fin 3 → R3 → ℂ} (hGz : ∀ j, MemLp (Gz j) 2 μB) {E : ℝ} (hE : 0 ≤ E)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : R3} {s : ℝ} (hs : 0 < s) (hsupp : tsupport φ ⊆ ball c s)
    (hb : ‖∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB‖ ≤ E * h1NormB (cplx φ) (fun j => pd j (cplx φ))) :
    |∫ x, ∑ j : Fin 3, (Gz j x).re * gradVec φ x j ∂μB| ≤
      E * Real.sqrt (16 * s ^ 4 + 4 * s ^ 2) * Real.sqrt (∫ x, Δ φ x ^ 2) := by
  have hc := hasCompactSupport_of_tsupport_ball hsupp
  have hpd : ∀ j, pd j (cplx φ) = cplx fun x => gradVec φ x j := fun j =>
    funext fun x => pd_cplx hφ j x
  have hint : Integrable (fun x => ∑ j, Gz j x * pd j (cplx φ) x) μB :=
    integrable_finsetSum _ fun j _ => by
      rw [hpd j]; exact integrable_mul_two (hGz j) ((memLp_gradVec hφ hc j 2).restrict _)
  have e : ∫ x, ∑ j : Fin 3, (Gz j x).re * gradVec φ x j ∂μB =
      (∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB).re := by
    rw [← re_integral_eq hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [hpd, cplx, Complex.re_sum, Complex.mul_re]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans (hb.trans ?_)
  rw [mul_assoc]
  gcongr
  -- `‖φ‖_{H¹(B)} ≤ √c ‖Δφ‖`
  have hφL := memLp_cplx hφ.continuous hc 2
  have hgL := fun j => memLp_gradVec hφ hc j 2
  unfold h1NormB
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [toReal_eLpNorm_sq_μB (hφL.restrict _)]
  simp_rw [hpd, toReal_eLpNorm_sq_μB ((hgL _).restrict _)]
  refine le_trans ?_ (MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.h1_le_laplacian
    hφ hs hsupp)
  have hsq : ∀ f : R3 → ℝ, Integrable (fun x => f x ^ 2) volume → (∫ x, ‖cplx f x‖ ^ 2 ∂μB) ≤
      ∫ x, f x ^ 2 := fun f hf => by
    have : ∀ x, ‖cplx f x‖ ^ 2 = f x ^ 2 := fun x => by simp [cplx, sq_abs]
    simp_rw [this]
    exact setIntegral_le_integral hf (Eventually.of_forall fun x => sq_nonneg _)
  have hI : ∀ f : R3 → ℝ, Continuous f → HasCompactSupport f → Integrable (fun x => f x ^ 2) :=
    fun f h1 h2 => by
      simp only [sq]; exact (h1.mul h1).integrable_of_hasCompactSupport h2.mul_left
  gcongr with j
  · exact hsq φ (hI φ hφ.continuous hc)
  · exact hsq _ (hI _ (MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.gradVec_contDiff
      hφ j).continuous (hc.fderiv_apply (𝕜 := ℝ) _))

theorem laplacian_eq_zero_of_notMem_tsupport {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ) :
    Δ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const]; rfl

/-- **Very weak harmonicity of `Re z`** from the vanishing of the collar functional on `φ`. -/
theorem integral_re_mul_laplacian_eq_zero {z : R3 → ℂ} {Gz : Fin 3 → R3 → ℂ} (hz : IsH10B z Gz)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h0 : ∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB = 0) : ∫ x, (z x).re * Δ φ x = 0 := by
  have hΔ := MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.laplacian_eq_sum_grad hφ
  set ψ : Fin 3 → R3 → ℝ := fun i y => gradVec φ y i with hψdef
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i =>
    MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D.gradVec_contDiff hφ i
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i => hc.fderiv_apply (𝕜 := ℝ) _
  have hpdφ : ∀ i, pd i (cplx φ) = cplx (ψ i) := fun i => funext fun x => pd_cplx hφ i x
  have hpdψ : ∀ i, pd i (cplx (ψ i)) = cplx (fun x => gradVec (ψ i) x i) := fun i =>
    funext fun x => pd_cplx (hψ i) i x
  have hΔc : ∀ x, ((Δ φ x : ℝ) : ℂ) = ∑ i, pd i (cplx (ψ i)) x := fun x => by
    rw [hΔ x]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [hpdψ i]; rfl
  have hint : ∀ i, Integrable (fun x => z x * pd i (cplx (ψ i)) x) := fun i => by
    rw [hpdψ i]
    exact integrable_mul_two hz.1 (memLp_gradVec (hψ i) (hψc i) i 2)
  have hintG : ∀ i, Integrable (fun x => Gz i x * pd i (cplx φ) x) := fun i => by
    rw [hpdφ i]
    exact integrable_mul_two (hz.2.2.1 i) (memLp_cplx (hψ i).continuous (hψc i) 2)
  have hG0 : ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → ∀ i, Gz i x = 0 := by
    have := ae_all_iff.2 fun i => gradient_zero_off_ball hz.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 i
    exact this.mono fun x hx hx' i => hx i hx'
  have key : ∫ x, z x * ((Δ φ x : ℝ) : ℂ) = 0 := by
    simp_rw [hΔc, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hint i]
    have e : ∀ i, ∫ x, z x * pd i (cplx (ψ i)) x = -∫ x, Gz i x * pd i (cplx φ) x := fun i => by
      rw [hz.2.2.2.1 (cplx (ψ i)) (isTest_cplx (hψ i) (hψc i)) i, hpdφ i]
    simp_rw [e]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hintG i,
      ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ball (0 : R3) 1) (hG0.mono fun x hx hx' => by
        simp [hx hx'])]
    simp [h0]
  have hint2 : Integrable (fun x => z x * ((Δ φ x : ℝ) : ℂ)) := by
    simp_rw [hΔc, Finset.mul_sum]; exact integrable_finsetSum _ fun i _ => hint i
  have := re_integral_eq hint2
  rw [key, Complex.zero_re] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.mul_re]

/-- **Weyl on a ball** for `Re z`: a smooth harmonic representative on the half ball. -/
theorem exists_harmonic_rep_re {z : R3 → ℂ} {Gz : Fin 3 → R3 → ℂ} (hz : IsH10B z Gz) {c : R3}
    {r : ℝ} (hr : 0 < r)
    (hharm : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball c r →
      ∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB = 0) :
    ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ x ∈ ball c (r / 2), Δ U x = 0) ∧
      ∀ᵐ x ∂(volume.restrict (ball c (r / 2))), U x = (z x).re := by
  haveI : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hzi : IntegrableOn z (ball c r) := (hz.1.restrict _).integrable (by norm_num)
  refine MathlibExt.Analysis.PDE.WeylLemmaBall.exists_smooth_harmonic_rep_ball_of_weak hr hzi.re
    fun φ hφ hs => ?_
  have hc := hasCompactSupport_of_tsupport_ball hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]]
  exact integral_re_mul_laplacian_eq_zero hz hφ hc (hharm φ hφ hs)

/-! ## Stage 4: one ball near a receiver point (the crossing D1) -/

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
open MathlibExt.Analysis.Scattering.DisjointPatchShellChain3D

theorem memLp_re {f : R3 → ℂ} {p : ℝ≥0∞} {μ : Measure R3} (hf : MemLp f p μ) :
    MemLp (fun x => (f x).re) p μ := hf.re

/-- **The crossing at a receiver point** `p`, for `Re z`. -/
theorem ball_bound_re {z : R3 → ℂ} {Gz : Fin 3 → R3 → ℂ} (hz : IsH10B z Gz) {p : R3} (hp : ‖p‖ = 1)
    {s : ℝ} (hs : 0 < s) {E : ℝ} (hE : 0 ≤ E)
    (hflux : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s →
      ‖∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB‖ ≤ E * h1NormB (cplx φ) (fun j => pd j (cplx φ)))
    {V : ℝ} (hV : ∫ x, (z x).re ^ 2 ∂μB ≤ V) {τ ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hρτ : ρ < τ)
    (hτs : τ + 4 * ρ ≤ s / 2) (hN : 2 * τ ≤ N * ρ) (hN0 : 0 < N) :
    ∫ x in closedBall ((1 - τ) • p) ρ, (ball (0 : R3) 1).indicator (fun x => (z x).re) x ^ 2 ≤
      2 * ((2 * (E * Real.sqrt (16 * s ^ 4 + 4 * s ^ 2)) ^ 2) ^ (chainExponent ^ N) *
        (2 * V + 2 * (E * Real.sqrt (16 * s ^ 4 + 4 * s ^ 2)) ^ 2) ^ (1 - chainExponent ^ N)) +
        2 * (E * Real.sqrt (16 * s ^ 4 + 4 * s ^ 2)) ^ 2 :=
  MathlibExt.Analysis.Scattering.DisjointPatchSphereCrossing3D.crossing_sphere
    (v := fun x => (z x).re) (G := fun j x => (Gz j x).re) (memLp_re (hz.1.restrict _))
    (fun j => memLp_re ((hz.2.2.1 j).restrict _)) hp hs
    (fun φ hφ hsupp j => zeroTrace_re hz hφ (hasCompactSupport_of_tsupport_ball hsupp) j)
    (by positivity)
    (fun φ hφ hsupp => flux_re_le (fun j => (hz.2.2.1 j).restrict _) hE hφ hs hsupp
      (hflux φ hφ hsupp)) hV hρ hρτ hτs hN hN0

/-! ## Stage 5: the shell (the chain D2) -/

/-- The open collar `3/4 < |x| < 1`. -/
def collarSet : Set R3 := {x | 3 / 4 < ‖x‖ ∧ ‖x‖ < 1}

theorem ball_subset_collarSet {x : R3} {ρ r₁ r₂ : ℝ} (hx : x ∈ shellSet r₁ r₂)
    (hin : 3 / 4 + 8 * ρ ≤ r₁) (hout : r₂ + 8 * ρ ≤ 1) : ball x (8 * ρ) ⊆ collarSet := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have h1 := norm_sub_norm_le y x
  have h2 := norm_sub_norm_le x y
  rw [norm_sub_rev] at h2
  obtain ⟨hx1, hx2⟩ := hx
  exact ⟨by linarith, by linarith⟩

theorem integral_indicator_re_sq {z : R3 → ℂ} :
    ∫ x, (ball (0 : R3) 1).indicator (fun x => (z x).re) x ^ 2 = ∫ x, (z x).re ^ 2 ∂μB := by
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0 : R3) 1 <;> simp [Set.indicator_apply, hx]

/-- **The shell bound** for `Re z`, from the collar harmonicity and one small ball at radius `r₂`. -/
theorem shell_bound_re {z : R3 → ℂ} {Gz : Fin 3 → R3 → ℂ} (hz : IsH10B z Gz) {ρ r₁ r₂ : ℝ}
    {K : ℕ} (hK : 0 < K) (hρ : 0 < ρ) (hr₁ : 0 < r₁) (hlen : 8 * r₂ ≤ K * ρ)
    (hin : 3 / 4 + 8 * ρ ≤ r₁) (hout : r₂ + 8 * ρ ≤ 1)
    (hcollar : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ collarSet →
      ∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB = 0)
    {M : ℝ} (hM : ∫ x, (z x).re ^ 2 ∂μB ≤ M) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) {a : R3} (ha : ‖a‖ = r₂)
    (h0 : ∫ y in closedBall a ρ, (ball (0 : R3) 1).indicator (fun x => (z x).re) y ^ 2 ≤ δ₀) :
    ∫ x in shellSet (r₁ + ρ) (r₂ - ρ), (ball (0 : R3) 1).indicator (fun x => (z x).re) x ^ 2 ≤
      ((gridN (r₂ - ρ) ρ + 1) ^ 3 : ℕ) *
        (δ₀ ^ (chainExponent ^ (3 * K)) * M ^ (1 - chainExponent ^ (3 * K))) := by
  set w : R3 → ℝ := (ball (0 : R3) 1).indicator (fun x => (z x).re) with hw
  have hM0 : 0 ≤ M := (integral_nonneg fun x => sq_nonneg _).trans hM
  have hwL : MemLp w 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 (memLp_re (hz.1.restrict _))
  have hwI : Integrable (fun x => w x ^ 2) := hwL.integrable_sq
  refine setIntegral_shell_sq_le hK hρ hM0 hδ₀ hr₁ hlen (fun x hx => ?_) (fun x _ => ?_) ha h0
  · obtain ⟨U, hU, hΔ, hae⟩ := exists_harmonic_rep_re hz (c := x) (r := 8 * ρ) (by positivity)
      fun φ hφ hs => hcollar φ hφ (hs.trans (ball_subset_collarSet hx hin hout))
    have e : 8 * ρ / 2 = 4 * ρ := by ring
    rw [e] at hΔ hae
    refine ⟨U, hU, hΔ, ?_⟩
    have hsub : ball x (4 * ρ) ⊆ ball (0 : R3) 1 := fun y hy => by
      have := (ball_subset_collarSet hx hin hout (ball_subset_ball (by linarith) hy)).2
      simpa [mem_ball, dist_zero_right] using this
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with y hy hy'
    rw [hy, hw, Set.indicator_of_mem (hsub hy')]
  · calc ∫ y in closedBall x (3 * ρ), w y ^ 2 ≤ ∫ y, w y ^ 2 :=
          setIntegral_le_integral hwI (Eventually.of_forall fun y => sq_nonneg _)
      _ = ∫ x, (z x).re ^ 2 ∂μB := integral_indicator_re_sq
      _ ≤ M := hM

/-! ## Stage 6: the Dirichlet principle near the sphere -/

/-- From the `H¹₀` collar harmonicity to the smooth one (the form `shell_bound_re` uses). -/
theorem collar_smooth {Gz : Fin 3 → R3 → ℂ}
    (hcollarH : ∀ ψ Gψ, IsH10B ψ Gψ → CollarSupp ψ Gψ → ∫ x, ∑ j, Gz j x * Gψ j x ∂μB = 0)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ collarSet) :
    ∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB = 0 := by
  have hsB : tsupport φ ⊆ ball (0 : R3) 1 := fun x hx => by
    simpa [mem_ball, dist_zero_right] using (hs hx).2
  have hc := hasCompactSupport_of_tsupport_ball hsB
  have hT : IsTestIn 1 (cplx φ) :=
    ⟨(isTest_cplx hφ hc).1, (isTest_cplx hφ hc).2, (tsupport_cplx φ).trans hsB⟩
  refine hcollarH _ _ (isH10B_of_isTestIn hT) (Eventually.of_forall fun x hx => ?_)
  have hx' : x ∉ tsupport (cplx φ) := fun h => by
    have := (hs (tsupport_cplx φ h)).1
    rw [mem_closedBall, dist_zero_right] at hx
    linarith
  exact ⟨image_eq_zero_of_notMem_tsupport hx', fun j => pd_eq_zero_of_notMem_tsupport hx' j⟩

theorem integrable_norm_mul {μ : Measure R3} {a b : R3 → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => ‖a x‖ * ‖b x‖) μ :=
  (integrable_mul_two ha hb).norm.congr (Eventually.of_forall fun x => by simp [norm_mul])

theorem integral_mul_le_sqrt {μ : Measure R3} {f g : R3 → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hf0) (Eventually.of_forall hg0) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two] at this
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  convert this using 2 <;> norm_num

/-- **The Dirichlet principle near the sphere.** For `z ∈ H¹₀(B)` harmonic in the collar, the gradient
energy outside radius `r_b` is controlled by the `L²` mass of `z` on the shell `r_a ≤ |x| ≤ r_b`. -/
theorem dirichlet_principle {ra rb : ℝ} (h34 : 3 / 4 < ra) (hab : ra < rb) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (z : R3 → ℂ) (Gz : Fin 3 → R3 → ℂ), IsH10B z Gz →
      (∀ ψ Gψ, IsH10B ψ Gψ → CollarSupp ψ Gψ → ∫ x, ∑ j, Gz j x * Gψ j x ∂μB = 0) →
      ∫ x in {x | rb ≤ ‖x‖}, ∑ j, ‖Gz j x‖ ^ 2 ∂μB ≤
        Cb * ∑ j, Real.sqrt (∫ x, ‖Gz j x‖ ^ 2 ∂μB) *
          Real.sqrt (∫ x in shellSet ra rb, ‖z x‖ ^ 2 ∂μB) := by
  have hra : 0 < ra := by linarith
  set b : ContDiffBump (0 : R3) := ⟨ra, rb, hra, hab⟩ with hbdef
  have hb : ContDiff ℝ ∞ (⇑b) := b.contDiff
  have hbc : HasCompactSupport (⇑b) := b.hasCompactSupport
  obtain ⟨Cb, hCb0, hCb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, ‖pd j (cplx b) x‖ ≤ C := by
    have h := fun j => (continuous_pd (isTest_cplx hb hbc).1 j).bounded_above_of_compact_support
      ((isTest_cplx hb hbc).2.fderiv_apply (𝕜 := ℝ) _)
    choose C hC using h
    exact ⟨∑ j, |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j x => (hC j x).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))⟩
  refine ⟨Cb, hCb0, fun z Gz hz hcollarH => ?_⟩
  set m : R3 → ℂ := fun x => 1 - cplx b x with hmdef
  have hm : ContDiff ℝ ∞ m := contDiff_const.sub (isTest_cplx hb hbc).1
  have hpdm : ∀ j x, pd j m x = -pd j (cplx b) x := fun j x => by
    simp only [pd, hmdef, fderiv_const_sub, ContinuousLinearMap.neg_apply]
  have hb1 : ∀ x : R3, ‖x‖ ≤ ra → b x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hx)
  have hb0 : ∀ x : R3, rb ≤ ‖x‖ → b x = 0 := fun x hx =>
    b.zero_of_le_dist (by simpa [dist_zero_right] using hx)
  have hpd_in : ∀ j (x : R3), ‖x‖ < ra → pd j (cplx b) x = 0 := fun j x hx => by
    have hev : cplx b =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
      have := b.eventuallyEq_one_of_mem_ball (x := x)
        (by simpa [mem_ball, dist_zero_right] using hx)
      exact this.mono fun y hy => by simp [cplx, hy]
    simp [pd, hev.fderiv_eq]
  have hpd_out : ∀ j (x : R3), rb < ‖x‖ → pd j (cplx b) x = 0 := fun j x hx =>
    pd_eq_zero_of_notMem_tsupport (fun h => by
      have := (tsupport_cplx _ h)
      rw [b.tsupport_eq, mem_closedBall, dist_zero_right] at this
      linarith) j
  have hpd_S : ∀ j x, x ∉ shellSet ra rb → pd j m x = 0 := fun j x hx => by
    rw [hpdm]
    simp only [shellSet, mem_setOf_eq, not_and_or, not_le] at hx
    rcases hx with h | h
    · rw [hpd_in j x h, neg_zero]
    · rw [hpd_out j x h, neg_zero]
  have hb01 : ∀ x, 0 ≤ b x ∧ b x ≤ 1 := fun x => ⟨b.nonneg, b.le_one⟩
  have hmn : ∀ x, ‖m x‖ = 1 - b x := fun x => by
    have : m x = ((1 - b x : ℝ) : ℂ) := by simp [hmdef, cplx]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb01 x).2])]
  have hmb : ∀ x, ‖m x‖ ≤ 1 + Cb := fun x => by rw [hmn]; linarith [(hb01 x).1]
  have hdmb : ∀ j x, ‖pd j m x‖ ≤ 1 + Cb := fun j x => by
    rw [hpdm, norm_neg]; linarith [hCb j x]
  -- the test function `ψ = m z̄`
  have hψ := (hz.conj).mul hm hmb hdmb
  have hcol : CollarSupp (fun x => m x * conj (z x))
      (fun j x => m x * conj (Gz j x) + pd j m x * conj (z x)) :=
    Eventually.of_forall fun x hx => by
      rw [mem_closedBall, dist_zero_right] at hx
      have h1 : m x = 0 := by simp [hmdef, cplx, hb1 x (by linarith)]
      have h2 : ∀ j, pd j m x = 0 := fun j => by rw [hpdm, hpd_in j x (by linarith), neg_zero]
      exact ⟨by simp [h1], fun j => by simp [h1, h2]⟩
  have h0 := hcollarH _ _ hψ hcol
  -- expand
  set F : R3 → ℝ := fun x => ∑ j, ‖Gz j x‖ ^ 2 with hF
  set H : R3 → ℂ := fun x => ∑ j, Gz j x * pd j m x * conj (z x) with hH
  have hGL : ∀ j, MemLp (Gz j) 2 μB := fun j => (hz.2.2.1 j).restrict _
  have hzL : MemLp z 2 μB := hz.1.restrict _
  have hFi : Integrable F μB := integrable_finsetSum _ fun j _ => (hGL j).norm.integrable_sq
  have hHi : Integrable H μB := integrable_finsetSum _ fun j _ => by
    have : MemLp (fun x => pd j m x * Gz j x) 2 μB :=
      memLp_mul_bdd (hGL j) (continuous_pd hm j) (hdmb j)
    refine (integrable_mul_two this (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hzL)).congr (Eventually.of_forall fun x => ?_)
    show _ * _ * Complex.conjCLE (z x) = _
    rw [Complex.conjCLE_apply]; ring
  have hmFi : Integrable (fun x => m x * (F x : ℂ)) μB :=
    (hFi.ofReal (𝕜 := ℂ)).bdd_mul (c := 1 + Cb) hm.continuous.aestronglyMeasurable
      (Eventually.of_forall hmb)
  have hpt : ∀ x, ∑ j, Gz j x * (m x * conj (Gz j x) + pd j m x * conj (z x)) =
      m x * (F x : ℂ) + H x := fun x => by
    simp only [hF, hH, mul_add, Finset.sum_add_distrib, Complex.ofReal_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_comm (Gz j x) (m x), mul_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    · exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hpt] at h0
  rw [integral_add hmFi hHi] at h0
  have hmF : ∫ x, m x * (F x : ℂ) ∂μB = ((∫ x, (1 - b x) * F x ∂μB : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [hmdef, cplx]
  have hkey : ∫ x, (1 - b x) * F x ∂μB ≤ ∫ x, ‖H x‖ ∂μB := by
    have e : ((∫ x, (1 - b x) * F x ∂μB : ℝ) : ℂ) = -∫ x, H x ∂μB := by
      rw [← hmF]; exact eq_neg_of_add_eq_zero_left h0
    have := congrArg (fun w : ℂ => ‖w‖) e
    simp only [Complex.norm_real, norm_neg, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.le.trans (norm_integral_le_integral_norm _))
  -- left side
  have hT : ∫ x in {x | rb ≤ ‖x‖}, F x ∂μB ≤ ∫ x, (1 - b x) * F x ∂μB := by
    rw [← integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) ?_
      (Eventually.of_forall fun x => ?_)
    · exact Set.indicator_nonneg (fun y _ => Finset.sum_nonneg fun j _ => sq_nonneg _) x
    · exact (hFi.bdd_mul (c := 1) ((continuous_const.sub hb.continuous).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb01 x).2])]; linarith [(hb01 x).1]))
    · dsimp only
      by_cases hx : rb ≤ ‖x‖
      · rw [Set.indicator_of_mem (by exact hx), hb0 x hx, sub_zero, one_mul]
      · rw [Set.indicator_of_notMem (by exact hx)]
        exact mul_nonneg (by linarith [(hb01 x).2]) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  -- right side
  have hHS : ∫ x, ‖H x‖ ∂μB = ∫ x in shellSet ra rb, ‖H x‖ ∂μB := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    simp [hH, hpd_S _ x hx]
  have hSm : MeasurableSet (shellSet ra rb) :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hHle : ∫ x in shellSet ra rb, ‖H x‖ ∂μB ≤
      ∫ x in shellSet ra rb, ∑ j, Cb * (‖Gz j x‖ * ‖z x‖) ∂μB := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ?_
      (Eventually.of_forall fun x => ?_)
    · exact integrable_finsetSum _ fun j _ =>
        ((integrable_norm_mul (hGL j) hzL).restrict).const_mul Cb
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, hpdm, norm_neg]
      nlinarith [hCb j x, norm_nonneg (Gz j x), norm_nonneg (z x),
        mul_nonneg (norm_nonneg (Gz j x)) (norm_nonneg (z x))]
  have hCS : ∀ j, ∫ x in shellSet ra rb, ‖Gz j x‖ * ‖z x‖ ∂μB ≤
      Real.sqrt (∫ x, ‖Gz j x‖ ^ 2 ∂μB) * Real.sqrt (∫ x in shellSet ra rb, ‖z x‖ ^ 2 ∂μB) :=
    fun j => by
      refine (integral_mul_le_sqrt (fun x => norm_nonneg _) (fun x => norm_nonneg _)
        ((hGL j).norm.restrict (shellSet ra rb)) (hzL.norm.restrict (shellSet ra rb))).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (setIntegral_le_integral
        (hGL j).norm.integrable_sq (Eventually.of_forall fun x => sq_nonneg _))) (Real.sqrt_nonneg _)
  calc ∫ x in {x | rb ≤ ‖x‖}, F x ∂μB ≤ ∫ x, ‖H x‖ ∂μB := hT.trans hkey
    _ ≤ ∫ x in shellSet ra rb, ∑ j, Cb * (‖Gz j x‖ * ‖z x‖) ∂μB := hHS ▸ hHle
    _ = Cb * ∑ j, ∫ x in shellSet ra rb, ‖Gz j x‖ * ‖z x‖ ∂μB := by
        rw [integral_finsetSum _ fun j _ =>
          ((integrable_norm_mul (hGL j) hzL).restrict).const_mul Cb, Finset.mul_sum]
        simp_rw [integral_const_mul]
    _ ≤ Cb * ∑ j, Real.sqrt (∫ x, ‖Gz j x‖ ^ 2 ∂μB) *
          Real.sqrt (∫ x in shellSet ra rb, ‖z x‖ ^ 2 ∂μB) := by
        gcongr with j; exact hCS j

/-! ## Stage 7: all receivers -/

theorem sqrt_setIntegral_le_h1NormB {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) (S : Set R3) :
    Real.sqrt (∫ x in S, ‖u x‖ ^ 2 ∂μB) ≤ h1NormB u G ∧
      ∀ j, Real.sqrt (∫ x in S, ‖G j x‖ ^ 2 ∂μB) ≤ h1NormB u G := by
  have hh : 0 ≤ h1NormB u G := Real.sqrt_nonneg _
  have key : ∀ f : R3 → ℂ, MemLp f 2 μB → eLpNorm f 2 μB ≤ ENNReal.ofReal (h1NormB u G) →
      Real.sqrt (∫ x in S, ‖f x‖ ^ 2 ∂μB) ≤ h1NormB u G := fun f hf hle => by
    refine (Real.sqrt_le_sqrt (setIntegral_le_integral hf.norm.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _))).trans ?_
    rw [← toReal_eLpNorm_sq_μB hf, Real.sqrt_sq ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal hh hle
  exact ⟨key u hu (eLpNorm_le_h1NormB hu hG).1,
    fun j => key (G j) (hG j) ((eLpNorm_le_h1NormB hu hG).2 j)⟩

/-- **All receivers.** A form `D` on `H¹(B)`, additive, zero on `H¹₀(B)`, and equal to `∫ ∇z·∇w` on
collar-supported `w`, is bounded on all of `H¹(B)` by the gradient energy of `z` near the sphere. -/
theorem all_receivers {ra rb : ℝ} (h34 : 3 / 4 < ra) (hab : ra < rb) (hrb : rb < 1) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (D : (R3 → ℂ) → (Fin 3 → R3 → ℂ) → ℂ) (Gz : Fin 3 → R3 → ℂ),
      (∀ j, MemLp (Gz j) 2 μB) →
      (∀ w₁ G₁ w₂ G₂, IsH1B w₁ G₁ → IsH1B w₂ G₂ →
        D (fun x => w₁ x + w₂ x) (fun j x => G₁ j x + G₂ j x) = D w₁ G₁ + D w₂ G₂) →
      (∀ w Gw, IsH10B w Gw → D w Gw = 0) →
      (∀ w Gw, IsH1B w Gw → CollarSupp w Gw → D w Gw = ∫ x, ∑ j, Gz j x * Gw j x ∂μB) →
      ∀ w Gw, IsH1B w Gw →
        ‖D w Gw‖ ≤ Cc * (∑ j, Real.sqrt (∫ x in {x | ra ≤ ‖x‖}, ‖Gz j x‖ ^ 2 ∂μB)) *
          h1NormB w Gw := by
  have hra : 0 < ra := by linarith
  set b : ContDiffBump (0 : R3) := ⟨ra, rb, hra, hab⟩ with hbdef
  have hb : ContDiff ℝ ∞ (⇑b) := b.contDiff
  have hbc : HasCompactSupport (⇑b) := b.hasCompactSupport
  obtain ⟨Cb, hCb0, hCb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, ‖pd j (cplx b) x‖ ≤ C := by
    have h := fun j => (continuous_pd (isTest_cplx hb hbc).1 j).bounded_above_of_compact_support
      ((isTest_cplx hb hbc).2.fderiv_apply (𝕜 := ℝ) _)
    choose C hC using h
    exact ⟨∑ j, |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j x => (hC j x).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))⟩
  refine ⟨1 + Cb, by linarith, fun D Gz hGz hadd hD0 hcol w Gw hw => ?_⟩
  set m : R3 → ℂ := fun x => 1 - cplx b x with hmdef
  have hm : ContDiff ℝ ∞ m := contDiff_const.sub (isTest_cplx hb hbc).1
  have hpdm : ∀ j x, pd j m x = -pd j (cplx b) x := fun j x => by
    simp only [pd, hmdef, fderiv_const_sub, ContinuousLinearMap.neg_apply]
  have hb1 : ∀ x : R3, ‖x‖ ≤ ra → b x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hx)
  have hpd_in : ∀ j (x : R3), ‖x‖ < ra → pd j (cplx b) x = 0 := fun j x hx => by
    have hev : cplx b =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
      have := b.eventuallyEq_one_of_mem_ball (x := x)
        (by simpa [mem_ball, dist_zero_right] using hx)
      exact this.mono fun y hy => by simp [cplx, hy]
    simp [pd, hev.fderiv_eq]
  have hb01 : ∀ x, 0 ≤ b x ∧ b x ≤ 1 := fun x => ⟨b.nonneg, b.le_one⟩
  have hmn : ∀ x, ‖m x‖ ≤ 1 := fun x => by
    have : m x = ((1 - b x : ℝ) : ℂ) := by simp [hmdef, cplx]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb01 x).2])]
    linarith [(hb01 x).1]
  have hmb : ∀ x, ‖m x‖ ≤ 1 + Cb := fun x => by linarith [hmn x]
  have hdmb : ∀ j x, ‖pd j m x‖ ≤ 1 + Cb := fun j x => by
    rw [hpdm, norm_neg]; linarith [hCb j x]
  have hts : tsupport (cplx b) ⊆ ball (0 : R3) 1 := fun x hx => by
    have := tsupport_cplx _ hx
    rw [b.tsupport_eq, mem_closedBall, dist_zero_right] at this
    rw [mem_ball, dist_zero_right]; linarith
  have hw1 := hw.mul_isH10B (isTest_cplx hb hbc).1 (isTest_cplx hb hbc).2 hts
  have hw2 := hw.mul hm hmb hdmb
  set G' : Fin 3 → R3 → ℂ := fun j x => m x * Gw j x + pd j m x * w x with hG'
  have hcol2 : CollarSupp (fun x => m x * w x) G' :=
    Eventually.of_forall fun x hx => by
      rw [mem_closedBall, dist_zero_right] at hx
      have h1 : m x = 0 := by simp [hmdef, cplx, hb1 x (by linarith)]
      have h2 : ∀ j, pd j m x = 0 := fun j => by rw [hpdm, hpd_in j x (by linarith), neg_zero]
      exact ⟨by simp [h1], fun j => by simp [hG', h1, h2]⟩
  have hsplit := hadd _ _ _ _ hw1.isH1B hw2
  have hfw : (fun x => cplx b x * w x + m x * w x) = w := funext fun x => by
    simp only [hmdef]; ring
  have hfG : (fun j x => (cplx b x * Gw j x + pd j (cplx b) x * w x) +
      (m x * Gw j x + pd j m x * w x)) = Gw := funext fun j => funext fun x => by
    rw [hpdm]; simp only [hmdef]; ring
  rw [hfw, hfG, hD0 _ _ hw1, zero_add, hcol _ _ hw2 hcol2] at hsplit
  rw [hsplit]
  -- the estimate
  have hwL : MemLp w 2 μB := hw.1.1
  have hGwL : ∀ j, MemLp (Gw j) 2 μB := hw.1.2.1
  set S : Set R3 := {x | ra ≤ ‖x‖} with hS
  have hG'0 : ∀ j x, x ∉ S → G' j x = 0 := fun j x hx => by
    simp only [hS, mem_setOf_eq, not_le] at hx
    have h1 : m x = 0 := by simp [hmdef, cplx, hb1 x hx.le]
    simp [hG', h1, hpdm, hpd_in j x hx]
  have hG'b : ∀ j x, ‖G' j x‖ ≤ ‖Gw j x‖ + Cb * ‖w x‖ := fun j x => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hpdm, norm_neg]
    gcongr
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hmn x))
    · exact hCb j x
  have hint : ∀ j, Integrable (fun x => ‖Gz j x‖ * ‖Gw j x‖ + Cb * (‖Gz j x‖ * ‖w x‖))
      (μB.restrict S) := fun j =>
    ((integrable_norm_mul (hGz j) (hGwL j)).restrict).add
      (((integrable_norm_mul (hGz j) hwL).restrict).const_mul Cb)
  have hh := sqrt_setIntegral_le_h1NormB hwL hGwL S
  calc ‖∫ x, ∑ j, Gz j x * G' j x ∂μB‖ ≤ ∫ x, ‖∑ j, Gz j x * G' j x‖ ∂μB :=
        norm_integral_le_integral_norm _
    _ = ∫ x in S, ‖∑ j, Gz j x * G' j x‖ ∂μB := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        simp [hG'0 _ x hx]
    _ ≤ ∫ x in S, ∑ j, (‖Gz j x‖ * ‖Gw j x‖ + Cb * (‖Gz j x‖ * ‖w x‖)) ∂μB := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          (integrable_finsetSum _ fun j _ => hint j) (Eventually.of_forall fun x => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        nlinarith [hG'b j x, norm_nonneg (Gz j x)]
    _ = ∑ j, (∫ x in S, ‖Gz j x‖ * ‖Gw j x‖ ∂μB + Cb * ∫ x in S, ‖Gz j x‖ * ‖w x‖ ∂μB) := by
        rw [integral_finsetSum _ fun j _ => hint j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_add ((integrable_norm_mul (hGz j) (hGwL j)).restrict)
          (((integrable_norm_mul (hGz j) hwL).restrict).const_mul Cb), integral_const_mul]
    _ ≤ ∑ j, (Real.sqrt (∫ x in S, ‖Gz j x‖ ^ 2 ∂μB) * h1NormB w Gw +
          Cb * (Real.sqrt (∫ x in S, ‖Gz j x‖ ^ 2 ∂μB) * h1NormB w Gw)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hA := Real.sqrt_nonneg (∫ x in S, ‖Gz j x‖ ^ 2 ∂μB)
        gcongr
        · exact (integral_mul_le_sqrt (fun x => norm_nonneg _) (fun x => norm_nonneg _)
            ((hGz j).norm.restrict S) ((hGwL j).norm.restrict S)).trans
            (mul_le_mul_of_nonneg_left (hh.2 j) hA)
        · exact (integral_mul_le_sqrt (fun x => norm_nonneg _) (fun x => norm_nonneg _)
            ((hGz j).norm.restrict S) (hwL.norm.restrict S)).trans
            (mul_le_mul_of_nonneg_left hh.1 hA)
    _ = (1 + Cb) * (∑ j, Real.sqrt (∫ x in S, ‖Gz j x‖ ^ 2 ∂μB)) * h1NormB w Gw := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring

/-! ## Stage 8: homogeneous arithmetic and the energy bound for `z` -/

theorem ball_arith {q δ L V e : ℝ} (hq : 0 ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 0 ≤ L)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hV0 : 0 ≤ V) (hV : V ≤ L ^ 2) :
    2 * ((2 * (δ * L * Real.sqrt q) ^ 2) ^ e * (2 * V + 2 * (δ * L * Real.sqrt q) ^ 2) ^ (1 - e)) +
        2 * (δ * L * Real.sqrt q) ^ 2 ≤
      (2 * ((2 * q) ^ e * (2 + 2 * q) ^ (1 - e)) + 2 * q) * δ ^ (2 * e) * L ^ 2 := by
  have hX : (δ * L * Real.sqrt q) ^ 2 = q * δ ^ 2 * L ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq]; ring
  rw [hX]
  have hd2 : δ ^ 2 ≤ δ ^ (2 * e) := by
    rw [← Real.rpow_natCast]; push_cast
    exact Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 (by positivity) (by nlinarith)
  have hδ2e : (δ ^ 2) ^ e = δ ^ (2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0]; norm_num
  have h1 : (2 * (q * δ ^ 2 * L ^ 2)) ^ e = (2 * q) ^ e * δ ^ (2 * e) * (L ^ 2) ^ e := by
    rw [show 2 * (q * δ ^ 2 * L ^ 2) = (2 * q) * δ ^ 2 * L ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), hδ2e]
  have h2 : (2 * V + 2 * (q * δ ^ 2 * L ^ 2)) ^ (1 - e) ≤ (2 + 2 * q) ^ (1 - e) * (L ^ 2) ^ (1 - e) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ1
    nlinarith [sq_nonneg L, mul_nonneg hq (sq_nonneg L), mul_nonneg (mul_nonneg hq (sq_nonneg L))
      (sub_nonneg.mpr this)]
  have hL2 : (L ^ 2) ^ e * (L ^ 2) ^ (1 - e) = L ^ 2 := by
    rw [← Real.rpow_add' (by positivity) (by norm_num)]; norm_num
  have hp1 : 0 ≤ (2 * q) ^ e * δ ^ (2 * e) * (L ^ 2) ^ e := by positivity
  calc _ ≤ 2 * ((2 * q) ^ e * δ ^ (2 * e) * (L ^ 2) ^ e * ((2 + 2 * q) ^ (1 - e) * (L ^ 2) ^ (1 - e))) +
        2 * (q * δ ^ (2 * e) * L ^ 2) := by
        rw [h1]
        gcongr
    _ = (2 * ((2 * q) ^ e * (2 + 2 * q) ^ (1 - e)) + 2 * q) * δ ^ (2 * e) * L ^ 2 := by
        have : (2 * q) ^ e * δ ^ (2 * e) * (L ^ 2) ^ e * ((2 + 2 * q) ^ (1 - e) * (L ^ 2) ^ (1 - e)) =
            (2 * q) ^ e * (2 + 2 * q) ^ (1 - e) * δ ^ (2 * e) * ((L ^ 2) ^ e * (L ^ 2) ^ (1 - e)) := by
          ring
        rw [this, hL2]; ring

theorem shell_arith {G C1 Δ1 L e d0 : ℝ} (hG : 0 ≤ G) (hC1 : 0 ≤ C1) (hΔ : 0 ≤ Δ1) (hL : 0 ≤ L)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hd00 : 0 ≤ d0) (hd0 : d0 ≤ C1 * Δ1 * L ^ 2) :
    G * (d0 ^ e * (L ^ 2) ^ (1 - e)) ≤ G * C1 ^ e * Δ1 ^ e * L ^ 2 := by
  have h1 : d0 ^ e ≤ C1 ^ e * Δ1 ^ e * (L ^ 2) ^ e := by
    rw [← Real.mul_rpow hC1 hΔ, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hd00 hd0 he0
  have hL2 : (L ^ 2) ^ e * (L ^ 2) ^ (1 - e) = L ^ 2 := by
    rw [← Real.rpow_add' (by positivity) (by norm_num)]; norm_num
  calc G * (d0 ^ e * (L ^ 2) ^ (1 - e)) ≤ G * (C1 ^ e * Δ1 ^ e * (L ^ 2) ^ e * (L ^ 2) ^ (1 - e)) := by
        gcongr
    _ = G * C1 ^ e * Δ1 ^ e * L ^ 2 := by
        rw [mul_assoc (C1 ^ e * Δ1 ^ e), hL2]; ring

theorem setIntegral_sq_μB_eq_indicator {S : Set R3} (hS : MeasurableSet S)
    (hsub : S ⊆ ball (0 : R3) 1) (f : R3 → ℝ) :
    ∫ x in S, f x ^ 2 ∂μB = ∫ x in S, (ball (0 : R3) 1).indicator f x ^ 2 := by
  show ∫ x in S, f x ^ 2 ∂(volume.restrict (ball (0 : R3) 1)) = _
  rw [Measure.restrict_restrict hS, inter_eq_left.mpr hsub]
  exact setIntegral_congr_fun hS fun x hx => by simp [Set.indicator_of_mem (hsub hx)]

theorem integral_norm_sq_le_h1NormB {z : R3 → ℂ} {Gz : Fin 3 → R3 → ℂ} (hz : MemLp z 2 μB)
    (hGz : ∀ j, MemLp (Gz j) 2 μB) {L : ℝ} (hL : h1NormB z Gz ≤ L) :
    ∫ x, ‖z x‖ ^ 2 ∂μB ≤ L ^ 2 ∧ ∀ j, ∫ x, ‖Gz j x‖ ^ 2 ∂μB ≤ L ^ 2 := by
  have hh : 0 ≤ h1NormB z Gz := Real.sqrt_nonneg _
  have key : ∀ f : R3 → ℂ, MemLp f 2 μB → eLpNorm f 2 μB ≤ ENNReal.ofReal (h1NormB z Gz) →
      ∫ x, ‖f x‖ ^ 2 ∂μB ≤ L ^ 2 := fun f hf hle => by
    rw [← toReal_eLpNorm_sq_μB hf]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((ENNReal.toReal_le_of_le_ofReal hh hle).trans hL) 2
  exact ⟨key z hz (eLpNorm_le_h1NormB hz hGz).1,
    fun j => key (Gz j) (hGz j) ((eLpNorm_le_h1NormB hz hGz).2 j)⟩

theorem integral_re_sq_le {z : R3 → ℂ} (hz : MemLp z 2 μB) :
    ∫ x, (z x).re ^ 2 ∂μB ≤ ∫ x, ‖z x‖ ^ 2 ∂μB :=
  integral_mono (memLp_re hz).integrable_sq hz.norm.integrable_sq fun x => by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (z x)) 2

theorem integral_I_mul_sum (Gz : Fin 3 → R3 → ℂ) (f : Fin 3 → R3 → ℂ) :
    ∫ x, ∑ j, Complex.I * Gz j x * f j x ∂μB = Complex.I * ∫ x, ∑ j, Gz j x * f j x ∂μB := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact integral_const_mul _ _

theorem measurableSet_shellSet (r₁ r₂ : ℝ) : MeasurableSet (shellSet r₁ r₂) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

/-- **The energy bound for `z` near the sphere.** `z ∈ H¹₀(B)`, harmonic in the collar, with small flux
`δ L` through a small ball at a sphere point `p` and `‖z‖_{H¹} ≤ L`, has gradient energy
`≤ C δ^σ L` outside radius `r_b`. -/
theorem z_energy_bound {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 4) :
    ∃ rb C σ : ℝ, 3 / 4 < rb ∧ rb < 1 ∧ 0 ≤ C ∧ 0 < σ ∧ ∀ p : R3, ‖p‖ = 1 →
      ∀ (z : R3 → ℂ) (Gz : Fin 3 → R3 → ℂ), IsH10B z Gz →
      (∀ ψ Gψ, IsH10B ψ Gψ → CollarSupp ψ Gψ → ∫ x, ∑ j, Gz j x * Gψ j x ∂μB = 0) →
      ∀ δ L : ℝ, 0 ≤ δ → δ ≤ 1 → h1NormB z Gz ≤ L →
      (∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s →
        ‖∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB‖ ≤
          (δ * L) * h1NormB (cplx φ) (fun j => pd j (cplx φ))) →
      ∑ j, Real.sqrt (∫ x in {x | rb ≤ ‖x‖}, ‖Gz j x‖ ^ 2 ∂μB) ≤ C * δ ^ σ * L := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = s / 4 := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = s / 36 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; positivity
  obtain ⟨K, hKd⟩ : ∃ K : ℕ, K = ⌈8 / ρ⌉₊ + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by omega
  have hlen : 8 * (1 - τ) ≤ K * ρ := by
    have h1 := Nat.le_ceil (8 / ρ)
    have h2 : 8 / ρ * ρ = 8 := div_mul_cancel₀ _ hρ.ne'
    rw [hKd]; push_cast
    nlinarith
  obtain ⟨Cb, hCb0, hDir⟩ := dirichlet_principle (ra := 3 / 4 + 8 * ρ + ρ) (rb := 1 - τ - ρ)
    (by linarith) (by rw [hτ, hρd] at *; linarith)
  have hχ := chainExponent_mem
  have he0 : 0 < chainExponent ^ 18 := pow_pos hχ.1 _
  have he1 : chainExponent ^ 18 ≤ 1 := pow_le_one₀ hχ.1.le hχ.2.le
  have hf0 : 0 < chainExponent ^ (3 * K) := pow_pos hχ.1 _
  have hf1 : chainExponent ^ (3 * K) ≤ 1 := pow_le_one₀ hχ.1.le hχ.2.le
  have hq : 0 ≤ 16 * s ^ 4 + 4 * s ^ 2 := by positivity
  have hC1 : 0 ≤ 2 * ((2 * (16 * s ^ 4 + 4 * s ^ 2)) ^ chainExponent ^ 18 *
      (2 + 2 * (16 * s ^ 4 + 4 * s ^ 2)) ^ (1 - chainExponent ^ 18)) + 2 * (16 * s ^ 4 + 4 * s ^ 2) := by
    positivity
  obtain ⟨C1, hC1d⟩ : ∃ C1 : ℝ, C1 = 2 * ((2 * (16 * s ^ 4 + 4 * s ^ 2)) ^ chainExponent ^ 18 *
      (2 + 2 * (16 * s ^ 4 + 4 * s ^ 2)) ^ (1 - chainExponent ^ 18)) + 2 * (16 * s ^ 4 + 4 * s ^ 2) :=
    ⟨_, rfl⟩
  rw [← hC1d] at hC1
  obtain ⟨C2, hC2d⟩ : ∃ C2 : ℝ, C2 = (((gridN (1 - τ - ρ) ρ + 1) ^ 3 : ℕ) : ℝ) *
      C1 ^ chainExponent ^ (3 * K) := ⟨_, rfl⟩
  have hC2 : 0 ≤ C2 := by rw [hC2d]; positivity
  refine ⟨1 - τ - ρ, 3 * Real.sqrt (Cb * 3 * Real.sqrt (2 * C2)),
    chainExponent ^ 18 * chainExponent ^ (3 * K) / 2, by rw [hτ, hρd] at *; linarith,
    by linarith, by positivity, by positivity, ?_⟩
  intro p hp z Gz hz hcolH δ L hδ0 hδ1 hzL hflux
  have hL0 : 0 ≤ L := (Real.sqrt_nonneg _).trans hzL
  have hGL : ∀ j, MemLp (Gz j) 2 μB := fun j => (hz.2.2.1 j).restrict _
  have hzB : MemLp z 2 μB := hz.1.restrict _
  have hnorm := integral_norm_sq_le_h1NormB hzB hGL hzL
  -- the real-part shell bound, for `z` and for `I z`
  have hre : ∀ (z' : R3 → ℂ) (Gz' : Fin 3 → R3 → ℂ), IsH10B z' Gz' → ∫ x, ‖z' x‖ ^ 2 ∂μB ≤ L ^ 2 →
      (∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ collarSet →
        ∫ x, ∑ j, Gz' j x * pd j (cplx φ) x ∂μB = 0) →
      (∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s →
        ‖∫ x, ∑ j, Gz' j x * pd j (cplx φ) x ∂μB‖ ≤
          (δ * L) * h1NormB (cplx φ) (fun j => pd j (cplx φ))) →
      ∫ x in shellSet (3 / 4 + 8 * ρ + ρ) (1 - τ - ρ),
          (ball (0 : R3) 1).indicator (fun x => (z' x).re) x ^ 2 ≤
        C2 * δ ^ (2 * chainExponent ^ 18 * chainExponent ^ (3 * K)) * L ^ 2 := by
    intro z' Gz' hz' hn hcol' hfl'
    have hV : ∫ x, (z' x).re ^ 2 ∂μB ≤ L ^ 2 := (integral_re_sq_le (hz'.1.restrict _)).trans hn
    have hball := (ball_bound_re hz' hp hs0 (by positivity) hfl' hV (τ := τ) (ρ := ρ) (N := 18) hρ
      (by rw [hτ, hρd] at *; linarith) (by rw [hτ, hρd] at *; linarith)
      (by push_cast; rw [hτ, hρd] at *; linarith) (by norm_num)).trans
      (ball_arith hq hδ0 hδ1 hL0 he0.le he1 (sq_nonneg L) le_rfl)
    rw [← hC1d] at hball
    have ha : ‖(1 - τ) • p‖ = 1 - τ := by
      rw [norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos (by rw [hτ] at *; linarith)]
    have hsh := shell_bound_re hz' hK hρ (by positivity) hlen le_rfl
      (by rw [hτ, hρd] at *; linarith) hcol' hV (by positivity) ha hball
    refine hsh.trans ((shell_arith (by positivity) hC1 (by positivity) hL0 hf0.le hf1
      (by positivity) le_rfl).trans (le_of_eq ?_))
    rw [hC2d, ← Real.rpow_mul hδ0]
  have hcolz : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ collarSet →
      ∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB = 0 := fun φ hφ hsφ => collar_smooth hcolH hφ hsφ
  have h1 := hre z Gz hz hnorm.1 hcolz hflux
  have h2 := hre (fun x => Complex.I * z x) (fun j x => Complex.I * Gz j x)
    (MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D.IsH10B.mul_I hz)
    (by simpa [norm_mul] using hnorm.1)
    (fun φ hφ hsφ => by rw [integral_I_mul_sum, hcolz φ hφ hsφ, mul_zero])
    (fun φ hφ hsφ => by rw [integral_I_mul_sum, norm_mul, Complex.norm_I, one_mul]; exact hflux φ hφ hsφ)
  -- the shell mass of `|z|²`
  have hShm := measurableSet_shellSet (3 / 4 + 8 * ρ + ρ) (1 - τ - ρ)
  have hShsub : shellSet (3 / 4 + 8 * ρ + ρ) (1 - τ - ρ) ⊆ ball (0 : R3) 1 := fun x hx => by
    rw [mem_ball, dist_zero_right]; have := hx.2; linarith
  have hsh : ∫ x in shellSet (3 / 4 + 8 * ρ + ρ) (1 - τ - ρ), ‖z x‖ ^ 2 ∂μB ≤
      2 * C2 * δ ^ (2 * chainExponent ^ 18 * chainExponent ^ (3 * K)) * L ^ 2 := by
    have hpt : ∀ x, ‖z x‖ ^ 2 = (z x).re ^ 2 + (Complex.I * z x).re ^ 2 := fun x => by
      simp [Complex.sq_norm, Complex.normSq_apply]; ring
    simp_rw [hpt]
    rw [integral_add (memLp_re hzB).integrable_sq.restrict
      (memLp_re (hzB.const_mul Complex.I)).integrable_sq.restrict]
    have e1 := setIntegral_sq_μB_eq_indicator hShm hShsub (fun x => (z x).re)
    have e2 := setIntegral_sq_μB_eq_indicator hShm hShsub (fun x => (Complex.I * z x).re)
    beta_reduce at e1 e2
    rw [e1, e2]
    linarith
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = δ ^ (chainExponent ^ 18 * chainExponent ^ (3 * K)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXd]; positivity
  have hX2 : δ ^ (2 * chainExponent ^ 18 * chainExponent ^ (3 * K)) = X ^ 2 := by
    rw [hXd, ← Real.rpow_mul_natCast hδ0]; congr 1; push_cast; ring
  rw [hX2] at hsh
  have hshX : Real.sqrt (∫ x in shellSet (3 / 4 + 8 * ρ + ρ) (1 - τ - ρ), ‖z x‖ ^ 2 ∂μB) ≤
      Real.sqrt (2 * C2) * X * L := by
    calc _ ≤ Real.sqrt (2 * C2 * X ^ 2 * L ^ 2) := Real.sqrt_le_sqrt hsh
      _ = Real.sqrt (2 * C2) * X * L := by
        rw [show 2 * C2 * X ^ 2 * L ^ 2 = (2 * C2) * (X * L) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hgj : ∀ j, Real.sqrt (∫ x, ‖Gz j x‖ ^ 2 ∂μB) ≤ L := fun j =>
    (Real.sqrt_le_sqrt (hnorm.2 j)).trans (Real.sqrt_sq hL0).le
  have hE : ∫ x in {x | 1 - τ - ρ ≤ ‖x‖}, ∑ j, ‖Gz j x‖ ^ 2 ∂μB ≤
      Cb * 3 * Real.sqrt (2 * C2) * X * L ^ 2 := by
    refine (hDir z Gz hz hcolH).trans ?_
    calc Cb * ∑ j, Real.sqrt (∫ x, ‖Gz j x‖ ^ 2 ∂μB) *
          Real.sqrt (∫ x in shellSet (3 / 4 + 8 * ρ + ρ) (1 - τ - ρ), ‖z x‖ ^ 2 ∂μB) ≤
        Cb * ∑ _j : Fin 3, L * (Real.sqrt (2 * C2) * X * L) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hCb0
          exact mul_le_mul (hgj j) hshX (Real.sqrt_nonneg _) hL0
      _ = Cb * 3 * Real.sqrt (2 * C2) * X * L ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hC3 : 0 ≤ Cb * 3 * Real.sqrt (2 * C2) := by positivity
  have hFi : Integrable (fun x => ∑ j, ‖Gz j x‖ ^ 2) (μB.restrict {x | 1 - τ - ρ ≤ ‖x‖}) :=
    integrable_finsetSum _ fun k _ => (hGL k).norm.integrable_sq.restrict
  calc ∑ j, Real.sqrt (∫ x in {x | 1 - τ - ρ ≤ ‖x‖}, ‖Gz j x‖ ^ 2 ∂μB) ≤
      ∑ _j : Fin 3, Real.sqrt (Cb * 3 * Real.sqrt (2 * C2) * X * L ^ 2) := by
        refine Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt ((integral_mono
          (hGL j).norm.integrable_sq.restrict hFi fun x => ?_).trans hE)
        exact Finset.single_le_sum (f := fun k => ‖Gz k x‖ ^ 2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ j)
    _ = 3 * Real.sqrt (Cb * 3 * Real.sqrt (2 * C2)) * Real.sqrt X * L := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC3, Real.sqrt_sq hL0]; push_cast; ring
    _ = 3 * Real.sqrt (Cb * 3 * Real.sqrt (2 * C2)) *
        δ ^ (chainExponent ^ 18 * chainExponent ^ (3 * K) / 2) * L := by
        rw [hXd, Real.sqrt_eq_rpow (δ ^ (chainExponent ^ 18 * chainExponent ^ (3 * K))),
          ← Real.rpow_mul hδ0, show chainExponent ^ 18 * chainExponent ^ (3 * K) * (1 / 2) =
            chainExponent ^ 18 * chainExponent ^ (3 * K) / 2 by ring]

/-! ## Stage 9: the pass-1 theorem (all receivers from a receiver patch) -/

theorem integrable_magIntegrand_of_potL3Le {P : MagPot} {a : ℝ} (hP : PotL3Le a P)
    {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : IsH1B u G) (hw : IsH1B w Gw) :
    Integrable (magIntegrand P u G w Gw) μB :=
  integrable_magIntegrand P (fun j => (hP.1 j).restrict _) (hP.2.1.restrict _)
    (fun j => (hP.2.2.1 j).restrict _) hu.2 hw.2 hu.1.2.1 hw.1.2.1

theorem magForm_add_right_of {P : MagPot} {a : ℝ} (hP : PotL3Le a P) {u : R3 → ℂ}
    {G : Fin 3 → R3 → ℂ} (hu : IsH1B u G) {w₁ w₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ}
    (h₁ : IsH1B w₁ G₁) (h₂ : IsH1B w₂ G₂) :
    magForm P u G (fun x => w₁ x + w₂ x) (fun j x => G₁ j x + G₂ j x) =
      magForm P u G w₁ G₁ + magForm P u G w₂ G₂ := by
  unfold magForm
  rw [← integral_add (integrable_magIntegrand_of_potL3Le hP hu h₁)
    (integrable_magIntegrand_of_potL3Le hP hu h₂)]
  congr 1; funext x
  simp only [magIntegrand, Fin.sum_univ_three]; ring

theorem magForm_sub_left_ae {P : MagPot} {a : ℝ} (hP : PotL3Le a P) {u₁ v₂ z : R3 → ℂ}
    {G₁ G₂ Gz : Fin 3 → R3 → ℂ} (hu : IsH1B u₁ G₁) (hv : IsH1B v₂ G₂)
    (hze : ∀ᵐ x ∂μB, z x = u₁ x - v₂ x) (hGe : ∀ j, ∀ᵐ x ∂μB, Gz j x = G₁ j x - G₂ j x)
    {w : R3 → ℂ} {Gw : Fin 3 → R3 → ℂ} (hw : IsH1B w Gw) :
    magForm P z Gz w Gw = magForm P u₁ G₁ w Gw - magForm P v₂ G₂ w Gw := by
  unfold magForm
  rw [← integral_sub (integrable_magIntegrand_of_potL3Le hP hu hw)
    (integrable_magIntegrand_of_potL3Le hP hv hw)]
  refine integral_congr_ae ?_
  filter_upwards [hze, hGe 0, hGe 1, hGe 2] with x h0 h1 h2 h3
  simp only [magIntegrand, Fin.sum_univ_three, h0, h1, h2, h3]; ring

theorem integrable_magIntegrand_zeroPotF {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ}
    (hu : IsH1B u G) (hw : IsH1B w Gw) : Integrable (magIntegrand zeroPotF u G w Gw) μB :=
  integrable_magIntegrand zeroPotF
    (fun j => by simpa [zeroPotF] using memLp_const (μ := μB) (p := 3) (0 : ℂ))
    (by simpa [zeroPotF] using memLp_const (μ := μB) (p := 3) (0 : ℂ))
    (fun j => by simpa [zeroPotF] using memLp_const (μ := μB) (p := 3) (0 : ℂ))
    hu.2 hw.2 hu.1.2.1 hw.1.2.1

/-- The form bound (`exists_lintegral_potPart_le`) as a bound on Bochner integrals. -/
theorem norm_magForm_sub_zero_le {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hC : ∀ (P : MagPot) (a : ℝ), 0 ≤ a → PotL3Le a P → ∀ u G, IsH1B u G → ∀ w Gw, IsH10B w Gw →
      ∫⁻ x, ‖magIntegrand P u G w Gw x - magIntegrand zeroPotF u G w Gw x‖ₑ ∂μB ≤
        C * (ENNReal.ofReal a + ENNReal.ofReal a ^ 2) * ENNReal.ofReal (h1NormB u G) *
          ENNReal.ofReal (h1NormB w Gw))
    {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : PotL3Le a P) {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hu : IsH1B u G) {w : R3 → ℂ} {Gw : Fin 3 → R3 → ℂ} (hw : IsH10B w Gw) :
    ‖magForm P u G w Gw - ∫ x, magIntegrand zeroPotF u G w Gw x ∂μB‖ ≤
      C.toReal * (a + a ^ 2) * h1NormB u G * h1NormB w Gw := by
  unfold magForm
  rw [← integral_sub (integrable_magIntegrand_of_potL3Le hP hu hw.isH1B)
    (integrable_magIntegrand_zeroPotF hu hw.isH1B)]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp_rw [ofReal_norm_eq_enorm]
  refine (ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩))
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) (hC P a ha hP u G hu w Gw hw)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_pow, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (show 0 ≤ h1NormB u G from Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (show 0 ≤ h1NormB w Gw from Real.sqrt_nonneg _)]

/-- **Pass 1.** Patch data with receivers in a patch `Γr ⊇ ball p s ∩ S²` give data for ALL receivers,
with error `C₀ (1 + C₁ K (a + a²)) δ^σ`, for potentials with `L³` size `a` vanishing on the collar and a
Dirichlet bound `K` for `P₂`. -/
theorem pass_one {Γs Γr : Set R3} {p : R3} (hp : ‖p‖ = 1) {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 4)
    (hΓr : ∀ q ∈ sphere (0 : R3) 1, q ∈ ball p s → q ∈ Γr) :
    ∃ C₀ C₁ σ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < σ ∧ ∀ (a K : ℝ), 0 ≤ a → 0 ≤ K → ∀ P₁ P₂ : MagPot,
      PotL3Le a P₁ → PotL3Le a P₂ → DirichletBoundLe K P₂ → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      MagPatchDataErrLe Γs Γr P₁ P₂ δ →
      MagPatchDataErrLe Γs univ P₁ P₂ (C₀ * (1 + C₁ * K * (a + a ^ 2)) * δ ^ σ) := by
  obtain ⟨CE, hCEt, hCE⟩ := exists_lintegral_potPart_le
  obtain ⟨rb, Cz, σ, hrb1, hrb2, hCz, hσ, hZ⟩ := z_energy_bound hs0 hs
  obtain ⟨Cc, hCc, hAR⟩ := all_receivers (ra := rb) (rb := (rb + 1) / 2) hrb1 (by linarith)
    (by linarith)
  have hCF : 0 ≤ CE.toReal := ENNReal.toReal_nonneg
  refine ⟨Cc * Cz, 2 * CE.toReal, σ, mul_nonneg hCc hCz, by positivity, hσ, ?_⟩
  intro a K ha hK P₁ P₂ hP₁ hP₂ hD₂ δ hδ0 hδ1 hdat u₁ G₁ hu htr
  obtain ⟨v₂, G₂, hv, hsame, hrec⟩ := hdat u₁ G₁ hu htr
  refine ⟨v₂, G₂, hv, hsame, fun w Gw hw _ => ?_⟩
  obtain ⟨z, Gz, hz, hze, hGze⟩ := hsame
  have hu0 : 0 ≤ h1NormB u₁ G₁ := Real.sqrt_nonneg _
  have hw0 : 0 ≤ h1NormB w Gw := Real.sqrt_nonneg _
  -- the difference form `D`
  have hadd : ∀ w₁ G₁' w₂ G₂', IsH1B w₁ G₁' → IsH1B w₂ G₂' →
      magForm P₁ u₁ G₁ (fun x => w₁ x + w₂ x) (fun j x => G₁' j x + G₂' j x) -
          magForm P₂ v₂ G₂ (fun x => w₁ x + w₂ x) (fun j x => G₁' j x + G₂' j x) =
        (magForm P₁ u₁ G₁ w₁ G₁' - magForm P₂ v₂ G₂ w₁ G₁') +
          (magForm P₁ u₁ G₁ w₂ G₂' - magForm P₂ v₂ G₂ w₂ G₂') := fun w₁ G₁' w₂ G₂' h₁ h₂ => by
    rw [magForm_add_right_of hP₁ hu.1 h₁ h₂, magForm_add_right_of hP₂ hv.1 h₁ h₂]; ring
  have hD0 : ∀ w Gw, IsH10B w Gw → magForm P₁ u₁ G₁ w Gw - magForm P₂ v₂ G₂ w Gw = 0 :=
    fun w Gw hw => by rw [hu.2 w Gw hw, hv.2 w Gw hw, sub_zero]
  have hcol : ∀ w Gw, IsH1B w Gw → CollarSupp w Gw →
      magForm P₁ u₁ G₁ w Gw - magForm P₂ v₂ G₂ w Gw = ∫ x, ∑ j, Gz j x * Gw j x ∂μB :=
    fun w Gw hw hc => magForm_sub_eq_grad_of_collar hP₁.2.2.2.1 hP₂.2.2.2.1 hu.1.1.2.1 hv.1.1.2.1
      hGze hw.1.2.1 hc
  have hcolH : ∀ ψ Gψ, IsH10B ψ Gψ → CollarSupp ψ Gψ → ∫ x, ∑ j, Gz j x * Gψ j x ∂μB = 0 :=
    fun ψ Gψ hψ hc => (hcol ψ Gψ hψ.isH1B hc).symm.trans (hD0 ψ Gψ hψ)
  -- the a priori size of `z`
  have hzb : h1NormB z Gz ≤ K * (2 * CE.toReal * (a + a ^ 2) * h1NormB u₁ G₁) := by
    refine hD₂ z Gz hz _ (by positivity) fun w' Gw' hw' => ?_
    rw [magForm_sub_left_ae hP₂ hu.1 hv.1 hze hGze hw'.isH1B, hv.2 w' Gw' hw', sub_zero]
    have h0 := hu.2 w' Gw' hw'
    rw [show magForm P₂ u₁ G₁ w' Gw' =
        (magForm P₂ u₁ G₁ w' Gw' - ∫ x, magIntegrand zeroPotF u₁ G₁ w' Gw' x ∂μB) -
          (magForm P₁ u₁ G₁ w' Gw' - ∫ x, magIntegrand zeroPotF u₁ G₁ w' Gw' x ∂μB) by
        rw [h0]; ring]
    refine (norm_sub_le _ _).trans ?_
    have e₂ := norm_magForm_sub_zero_le hCEt hCE ha hP₂ hu.1 hw'
    have e₁ := norm_magForm_sub_zero_le hCEt hCE ha hP₁ hu.1 hw'
    linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (1 + 2 * CE.toReal * K * (a + a ^ 2)) * h1NormB u₁ G₁ := ⟨_, rfl⟩
  have huL : h1NormB u₁ G₁ ≤ L := by
    rw [hLd]; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hCF hK) (by positivity : 0 ≤ a + a ^ 2)) hu0]
  have hzL : h1NormB z Gz ≤ L := hzb.trans (by rw [hLd]; nlinarith)
  -- the flux through the receiver ball
  have hflux : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s →
      ‖∫ x, ∑ j, Gz j x * pd j (cplx φ) x ∂μB‖ ≤
        (δ * L) * h1NormB (cplx φ) (fun j => pd j (cplx φ)) := fun φ hφ hsφ => by
    have hT := isTest_cplx hφ (hasCompactSupport_of_tsupport_ball hsφ)
    have hcolφ : CollarSupp (cplx φ) (fun j => pd j (cplx φ)) :=
      Eventually.of_forall fun x hx => by
        have hx' : x ∉ tsupport (cplx φ) := fun h => by
          have h1 := hsφ (tsupport_cplx φ h)
          rw [mem_ball, dist_eq_norm] at h1
          rw [mem_closedBall, dist_zero_right] at hx
          have h2 := norm_sub_norm_le p x
          rw [norm_sub_rev, hp] at h2
          linarith
        exact ⟨image_eq_zero_of_notMem_tsupport hx', fun j => pd_eq_zero_of_notMem_tsupport hx' j⟩
    have htv : TraceVanishOff Γr (cplx φ) (fun j => pd j (cplx φ)) :=
      traceVanishOff_of_tsupport fun q hq hqΓ hqt => hqΓ (hΓr q hq (hsφ (tsupport_cplx φ hqt)))
    have h := hrec (cplx φ) _ (isH1B_of_isTest hT) htv
    rw [hcol _ _ (isH1B_of_isTest hT) hcolφ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huL hδ0)
      (Real.sqrt_nonneg _))
  have hEn := hZ p hp z Gz hz hcolH δ L hδ0 hδ1 hzL hflux
  have hfin := hAR (fun w Gw => magForm P₁ u₁ G₁ w Gw - magForm P₂ v₂ G₂ w Gw) Gz
    (fun j => (hz.2.2.1 j).restrict _) hadd hD0 hcol w Gw hw
  calc ‖magForm P₁ u₁ G₁ w Gw - magForm P₂ v₂ G₂ w Gw‖ ≤
      Cc * (∑ j, Real.sqrt (∫ x in {x | rb ≤ ‖x‖}, ‖Gz j x‖ ^ 2 ∂μB)) * h1NormB w Gw := hfin
    _ ≤ Cc * (Cz * δ ^ σ * L) * h1NormB w Gw := by gcongr
    _ = Cc * Cz * (1 + 2 * CE.toReal * K * (a + a ^ 2)) * δ ^ σ * h1NormB u₁ G₁ *
        h1NormB w Gw := by rw [hLd]; ring

/-! ## Stage 10 (D4): transposes and the sources pass -/

theorem isH1B_sub {u y : R3 → ℂ} {G Gy : Fin 3 → R3 → ℂ} (hu : IsH1B u G) (hy : IsH1B y Gy) :
    IsH1B (fun x => u x - y x) (fun j x => G j x - Gy j x) := by
  refine ⟨⟨hu.1.1.sub hy.1.1, fun j => (hu.1.2.1 j).sub (hy.1.2.1 j), fun φ hφ j => ?_⟩,
    hu.2.sub hy.2⟩
  have hp0 : ∀ x ∉ ball (0 : R3) 1, pd j φ x = 0 := fun x hx =>
    pd_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)) j
  have hb0 : ∀ x ∉ ball (0 : R3) 1, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  have hint : ∀ f g : R3 → ℂ, MemLp f 2 μB → MemLp g 2 volume → (∀ x ∉ ball (0 : R3) 1, g x = 0) →
      Integrable (fun x => f x * g x) := fun f g hf hg hg0 => by
    refine (integrable_mul_two ((memLp_indicator_iff_restrict (s := ball (0 : R3) 1)
      isOpen_ball.measurableSet.nullMeasurableSet).mpr hf) hg).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ ball (0 : R3) 1
    · show (ball (0 : R3) 1).indicator f x * g x = f x * g x
      rw [Set.indicator_of_mem hx]
    · show (ball (0 : R3) 1).indicator f x * g x = f x * g x
      rw [Set.indicator_of_notMem hx, hg0 x hx, zero_mul, mul_zero]
  have hpL : MemLp (pd j φ) 2 volume :=
    (continuous_pd hφ.1 j).memLp_of_hasCompactSupport (hφ.2.1.fderiv_apply (𝕜 := ℝ) _)
  have hφL : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have e1 := hu.1.2.2 φ hφ j
  have e2 := hy.1.2.2 φ hφ j
  simp only [sub_mul]
  rw [integral_sub (hint _ _ hu.1.1 hpL hp0) (hint _ _ hy.1.1 hpL hp0),
    integral_sub (hint _ _ (hu.1.2.1 j) hφL hb0) (hint _ _ (hy.1.2.1 j) hφL hb0), e1, e2]
  ring

theorem traceVanishOff_sub {Γ : Set R3} {u y : R3 → ℂ} {G Gy : Fin 3 → R3 → ℂ} (hu : IsH1B u G)
    (htr : TraceVanishOff Γ u G) (hy : IsH10B y Gy) :
    TraceVanishOff Γ (fun x => u x - y x) (fun j x => G j x - Gy j x) := by
  intro p hp hpΓ
  obtain ⟨r, hr, hu'⟩ := htr p hp hpΓ
  refine ⟨r, hr, fun φ hφ hsφ j => ?_⟩
  have hpL : MemLp (pd j φ) 2 volume :=
    (continuous_pd hφ.1 j).memLp_of_hasCompactSupport (hφ.2.fderiv_apply (𝕜 := ℝ) _)
  have hφL : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hind : ∀ f : R3 → ℂ, MemLp f 2 μB → MemLp ((ball (0 : R3) 1).indicator f) 2 volume :=
    fun f hf => (memLp_indicator_iff_restrict (s := ball (0 : R3) 1)
      isOpen_ball.measurableSet.nullMeasurableSet).mpr hf
  have hyi : ∀ᵐ x ∂volume, (ball (0 : R3) 1).indicator y x = y x := by
    filter_upwards [hy.2.2.2.2] with x hx
    by_cases h : x ∈ ball (0 : R3) 1
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h, hx h]
  have hs : ∀ᵐ x ∂volume, x ∉ sphere (0 : R3) 1 :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : R3) 1)
  have hGi : ∀ᵐ x ∂volume, (ball (0 : R3) 1).indicator (Gy j) x = Gy j x := by
    filter_upwards [hy.grad_eq_zero_off j, hs] with x hx hxs
    by_cases h : x ∈ ball (0 : R3) 1
    · simp [Set.indicator_of_mem h]
    · have hc : x ∈ (closedBall (0 : R3) 1)ᶜ := fun hc => hxs (by
        rw [mem_sphere, dist_zero_right]; rw [mem_closedBall, dist_zero_right] at hc
        rw [mem_ball, dist_zero_right, not_lt] at h; linarith)
      simp [Set.indicator_of_notMem h, hx hc]
  have hsubind : ∀ f g : R3 → ℂ, (ball (0 : R3) 1).indicator (fun x => f x - g x) =
      fun x => (ball (0 : R3) 1).indicator f x - (ball (0 : R3) 1).indicator g x := fun f g =>
    funext fun x => by by_cases h : x ∈ ball (0 : R3) 1 <;> simp [Set.indicator_apply, h]
  have e1 := hu' φ hφ hsφ j
  have e2 := hy.2.2.2.1 φ hφ j
  have e3 : ∫ x, (ball (0 : R3) 1).indicator y x * pd j φ x = ∫ x, y x * pd j φ x :=
    integral_congr_ae (hyi.mono fun x hx => by simp only [hx])
  have e4 : ∫ x, (ball (0 : R3) 1).indicator (Gy j) x * φ x = ∫ x, Gy j x * φ x :=
    integral_congr_ae (hGi.mono fun x hx => by simp only [hx])
  rw [hsubind, hsubind]
  simp only [sub_mul]
  rw [integral_sub (integrable_mul_two (hind u hu.1.1) hpL)
      (integrable_mul_two (hind y (hy.1.restrict _)) hpL),
    integral_sub (integrable_mul_two (hind _ (hu.1.2.1 j)) hφL)
      (integrable_mul_two (hind _ ((hy.2.2.1 j).restrict _)) hφL), e1, e3, e4, e2]
  ring

theorem magForm_swap_negA (P : MagPot) (v : R3 → ℂ) (Gv : Fin 3 → R3 → ℂ) (u : R3 → ℂ)
    (G : Fin 3 → R3 → ℂ) : magForm P v Gv u G = magForm P.negA u G v Gv := by
  unfold magForm; congr 1; funext x; exact magIntegrand_swap P u G v Gv x

theorem magForm_sub_right_of {P : MagPot} {a : ℝ} (hP : PotL3Le a P) {u : R3 → ℂ}
    {G : Fin 3 → R3 → ℂ} (hu : IsH1B u G) {w y : R3 → ℂ} {Gw Gy : Fin 3 → R3 → ℂ}
    (hw : IsH1B w Gw) (hy : IsH1B y Gy) :
    magForm P u G (fun x => w x - y x) (fun j x => Gw j x - Gy j x) =
      magForm P u G w Gw - magForm P u G y Gy := by
  unfold magForm
  rw [← integral_sub (integrable_magIntegrand_of_potL3Le hP hu hw)
    (integrable_magIntegrand_of_potL3Le hP hu hy)]
  congr 1; funext x
  simp only [magIntegrand, Fin.sum_univ_three]; ring

theorem potL3Le_negA {a : ℝ} {P : MagPot} (h : PotL3Le a P) : PotL3Le a P.negA := by
  obtain ⟨hA, hg0, hg, hv, hAb, hg0b, hgb⟩ := h
  refine ⟨fun j => ?_, hg0, hg, ?_, fun j => ?_, hg0b, hgb⟩
  · show MemLp (fun x => (((-P.A j x : ℝ)) : ℂ)) 3 volume
    simp only [Complex.ofReal_neg]
    exact (hA j).neg
  · filter_upwards [hv] with x hx hx3
    obtain ⟨h1, h2, h3⟩ := hx hx3
    exact ⟨fun j => by simp [MagPot.negA, h1 j], h2, h3⟩
  · show eLpNorm (fun x => (((-P.A j x : ℝ)) : ℂ)) 3 volume ≤ _
    simp only [Complex.ofReal_neg]
    exact (eLpNorm_neg (fun x => ((P.A j x : ℝ) : ℂ)) 3 volume).trans_le (hAb j)

theorem negA_negA (P : MagPot) : P.negA.negA = P := by
  cases P; simp [MagPot.negA]

theorem norm_integral_zeroPotF_le {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : IsH1B u G)
    (hw : IsH1B w Gw) :
    ‖∫ x, magIntegrand zeroPotF u G w Gw x ∂μB‖ ≤ 3 * h1NormB u G * h1NormB w Gw := by
  have hpt : ∀ x, magIntegrand zeroPotF u G w Gw x = ∑ j, G j x * Gw j x := fun x => by
    simp [magIntegrand, zeroPotF]
  simp_rw [hpt]
  have hu' := integral_norm_sq_le_h1NormB hu.1.1 hu.1.2.1 le_rfl
  have hw' := integral_norm_sq_le_h1NormB hw.1.1 hw.1.2.1 le_rfl
  have hint : ∀ j, Integrable (fun x => ‖G j x‖ * ‖Gw j x‖) μB := fun j =>
    integrable_norm_mul (hu.1.2.1 j) (hw.1.2.1 j)
  have hsq : ∀ (f : R3 → ℂ) (g : Fin 3 → R3 → ℂ) j, ∫ x, ‖g j x‖ ^ 2 ∂μB ≤ h1NormB f g ^ 2 →
      Real.sqrt (∫ x, ‖g j x‖ ^ 2 ∂μB) ≤ h1NormB f g := fun f g j h =>
    (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq (Real.sqrt_nonneg _)).le
  calc ‖∫ x, ∑ j, G j x * Gw j x ∂μB‖ ≤ ∫ x, ∑ j, ‖G j x‖ * ‖Gw j x‖ ∂μB := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun x => norm_nonneg _) (integrable_finsetSum _ fun j _ => hint j)
          (Eventually.of_forall fun x => ?_))
        refine (norm_sum_le _ _).trans (le_of_eq ?_); simp [norm_mul]
    _ = ∑ j, ∫ x, ‖G j x‖ * ‖Gw j x‖ ∂μB := integral_finsetSum _ fun j _ => hint j
    _ ≤ ∑ _j : Fin 3, h1NormB u G * h1NormB w Gw := Finset.sum_le_sum fun j _ =>
        (integral_mul_le_sqrt (fun x => norm_nonneg _) (fun x => norm_nonneg _) (hu.1.2.1 j).norm
          (hw.1.2.1 j).norm).trans (mul_le_mul (hsq u G j (hu'.2 j)) (hsq w Gw j (hw'.2 j))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 3 * h1NormB u G * h1NormB w Gw := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem toReal_eLpNorm_le_h1NormB {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) :
    (eLpNorm u 2 μB).toReal ≤ h1NormB u G ∧ ∀ j, (eLpNorm (G j) 2 μB).toReal ≤ h1NormB u G :=
  ⟨ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (eLpNorm_le_h1NormB hu hG).1, fun j =>
    ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) ((eLpNorm_le_h1NormB hu hG).2 j)⟩

theorem toReal_eLpNorm_sub_le {f g : R3 → ℂ} (hf : MemLp f 2 μB) (hg : MemLp g 2 μB) :
    (eLpNorm (fun x => f x - g x) 2 μB).toReal ≤
      (eLpNorm f 2 μB).toReal + (eLpNorm g 2 μB).toReal := by
  have h : eLpNorm (fun x => f x - g x) 2 μB ≤ eLpNorm f 2 μB + eLpNorm g 2 μB :=
    eLpNorm_sub_le (by norm_num)
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h

theorem h1NormB_sub_le {u y : R3 → ℂ} {G Gy : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) (hy : MemLp y 2 μB) (hGy : ∀ j, MemLp (Gy j) 2 μB) :
    h1NormB (fun x => u x - y x) (fun j x => G j x - Gy j x) ≤
      4 * h1NormB u G + 4 * h1NormB y Gy := by
  have e0 := toReal_eLpNorm_sub_le hu hy
  have ej := fun j => toReal_eLpNorm_sub_le (hG j) (hGy j)
  have bu := toReal_eLpNorm_le_h1NormB hu hG
  have by' := toReal_eLpNorm_le_h1NormB hy hGy
  have hs : h1NormB (fun x => u x - y x) (fun j x => G j x - Gy j x) ≤
      (eLpNorm (fun x => u x - y x) 2 μB).toReal +
        ∑ j, (eLpNorm (fun x => G j x - Gy j x) 2 μB).toReal := by
    unfold h1NormB
    have n0 := ENNReal.toReal_nonneg (a := eLpNorm (fun x => u x - y x) 2 μB)
    have n := fun j => ENNReal.toReal_nonneg (a := eLpNorm (fun x => G j x - Gy j x) 2 μB)
    calc _ ≤ Real.sqrt (((eLpNorm (fun x => u x - y x) 2 μB).toReal +
          ∑ j, (eLpNorm (fun x => G j x - Gy j x) 2 μB).toReal) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          simp only [Fin.sum_univ_three]
          nlinarith [mul_nonneg n0 (n 0), mul_nonneg n0 (n 1), mul_nonneg n0 (n 2),
            mul_nonneg (n 0) (n 1), mul_nonneg (n 0) (n 2), mul_nonneg (n 1) (n 2)]
      _ = _ := Real.sqrt_sq (by positivity)
  refine hs.trans ?_
  simp only [Fin.sum_univ_three]
  linarith [e0, ej 0, ej 1, ej 2, bu.1, bu.2 0, bu.2 1, bu.2 2, by'.1, by'.2 0, by'.2 1, by'.2 2]

/-- The form-bound hypothesis, as `exists_lintegral_potPart_le` gives it. -/
def FormBoundC (C : ℝ≥0∞) : Prop :=
  C ≠ ⊤ ∧ ∀ (P : MagPot) (a : ℝ), 0 ≤ a → PotL3Le a P → ∀ u G, IsH1B u G → ∀ w Gw, IsH10B w Gw →
    ∫⁻ x, ‖magIntegrand P u G w Gw x - magIntegrand zeroPotF u G w Gw x‖ₑ ∂μB ≤
      C * (ENNReal.ofReal a + ENNReal.ofReal a ^ 2) * ENNReal.ofReal (h1NormB u G) *
        ENNReal.ofReal (h1NormB w Gw)

theorem norm_magForm_le_of {C : ℝ≥0∞} (hC : FormBoundC C) {P : MagPot} {a : ℝ} (ha : 0 ≤ a)
    (hP : PotL3Le a P) {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : IsH1B u G) {w : R3 → ℂ}
    {Gw : Fin 3 → R3 → ℂ} (hw : IsH10B w Gw) :
    ‖magForm P u G w Gw‖ ≤ (C.toReal * (a + a ^ 2) + 3) * h1NormB u G * h1NormB w Gw := by
  have e1 := norm_magForm_sub_zero_le hC.1 hC.2 ha hP hu hw
  have e2 := norm_integral_zeroPotF_le hu hw.isH1B
  calc ‖magForm P u G w Gw‖ = ‖(magForm P u G w Gw - ∫ x, magIntegrand zeroPotF u G w Gw x ∂μB) +
        ∫ x, magIntegrand zeroPotF u G w Gw x ∂μB‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ C.toReal * (a + a ^ 2) * h1NormB u G * h1NormB w Gw + 3 * h1NormB u G * h1NormB w Gw :=
        add_le_add e1 e2
    _ = _ := by ring

/-- The solution with the trace of `u`, and its size: `‖u - y‖ ≤ Cs ‖u‖`. -/
theorem solution_bound {C : ℝ≥0∞} (hC : FormBoundC C) {P : MagPot} {a K : ℝ} (ha : 0 ≤ a)
    (hK : 0 ≤ K) (hP : PotL3Le a P) (hS : DirichletSolvLe K P) {u : R3 → ℂ}
    {Gu : Fin 3 → R3 → ℂ} (hu : IsH1B u Gu) :
    ∃ y Gy, IsH10B y Gy ∧ IsMagSolB P (fun x => u x - y x) (fun j x => Gu j x - Gy j x) ∧
      h1NormB (fun x => u x - y x) (fun j x => Gu j x - Gy j x) ≤
        (4 + 4 * K * (C.toReal * (a + a ^ 2) + 3)) * h1NormB u Gu := by
  obtain ⟨y, Gy, hy, hyQ⟩ := hS.2 u Gu hu
  have hu0 : 0 ≤ h1NormB u Gu := Real.sqrt_nonneg _
  have hCq : 0 ≤ C.toReal * (a + a ^ 2) + 3 := by
    have := ENNReal.toReal_nonneg (a := C); positivity
  have hyb := hS.1 y Gy hy ((C.toReal * (a + a ^ 2) + 3) * h1NormB u Gu) (by positivity)
    fun w Gw hw => by rw [hyQ w Gw hw]; exact norm_magForm_le_of hC ha hP hu hw
  refine ⟨y, Gy, hy, ⟨isH1B_sub hu hy.isH1B, fun w Gw hw => ?_⟩, ?_⟩
  · rw [magForm_sub_left_ae hP hu hy.isH1B (z := fun x => u x - y x)
      (Gz := fun j x => Gu j x - Gy j x) (Eventually.of_forall fun x => rfl)
      (fun j => Eventually.of_forall fun x => rfl) hw.isH1B, hyQ w Gw hw, sub_self]
  · refine (h1NormB_sub_le hu.1.1 hu.1.2.1 (hy.1.restrict _)
      (fun j => (hy.2.2.1 j).restrict _)).trans ?_
    nlinarith [hyb]

/-- **Transposition.** Data with sources in `Γs` and all receivers for `(P₁, P₂)` give data with all
sources and receivers in `Γs` for the transposed pair `(P₁.negA, P₂.negA)`. -/
theorem transpose_patch {C : ℝ≥0∞} (hC : FormBoundC C) {Γs : Set R3} {P₁ P₂ : MagPot}
    {a K δ : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hP₁ : PotL3Le a P₁) (hP₂ : PotL3Le a P₂)
    (hS₁ : DirichletSolvLe K P₁) (hS₂T : DirichletSolvLe K P₂.negA)
    (h : MagPatchDataErrLe Γs univ P₁ P₂ δ) :
    MagPatchDataErrLe univ Γs P₁.negA P₂.negA
      (δ * (4 + 4 * K * (C.toReal * (a + a ^ 2) + 3))) := by
  intro w₁ Gw₁ hw₁ _
  obtain ⟨y, Gy, hy, hsol₂, -⟩ := solution_bound hC ha hK (potL3Le_negA hP₂) hS₂T hw₁.1
  refine ⟨_, _, hsol₂, ⟨y, Gy, hy, Eventually.of_forall fun x => by simp,
    fun j => Eventually.of_forall fun x => by simp⟩, fun u Gu hu htr => ?_⟩
  obtain ⟨y₁, Gy₁, hy₁, hsol₁, hb₁⟩ := solution_bound hC ha hK hP₁ hS₁ hu
  obtain ⟨v₂, G₂, hv₂, ⟨z, Gz, hz, hze, hGze⟩, hrec⟩ :=
    h _ _ hsol₁ (traceVanishOff_sub hu htr hy₁)
  have hrw := hrec w₁ Gw₁ hw₁.1 (fun p _ hp => absurd (mem_univ p) hp)
  have eL : magForm P₁.negA w₁ Gw₁ u Gu =
      magForm P₁ (fun x => u x - y₁ x) (fun j x => Gu j x - Gy₁ j x) w₁ Gw₁ := by
    rw [← magForm_swap_negA, magForm_sub_left_ae hP₁ hu hy₁.isH1B (z := fun x => u x - y₁ x)
      (Gz := fun j x => Gu j x - Gy₁ j x) (Eventually.of_forall fun x => rfl)
      (fun j => Eventually.of_forall fun x => rfl) hw₁.1, magForm_swap_negA P₁ y₁ Gy₁ w₁ Gw₁,
      hw₁.2 y₁ Gy₁ hy₁, sub_zero]
  have eR : magForm P₂.negA (fun x => w₁ x - y x) (fun j x => Gw₁ j x - Gy j x) u Gu =
      magForm P₂ v₂ G₂ w₁ Gw₁ := by
    have s1 := magForm_sub_left_ae hP₂ hu hy₁.isH1B (z := fun x => u x - y₁ x)
      (Gz := fun j x => Gu j x - Gy₁ j x) (Eventually.of_forall fun x => rfl)
      (fun j => Eventually.of_forall fun x => rfl) hsol₂.1
    have s2 := magForm_sub_left_ae hP₂ hsol₁.1 hv₂.1 hze hGze hsol₂.1
    have s3 := magForm_sub_right_of hP₂ hv₂.1 hw₁.1 hy.isH1B
    have z1 : magForm P₂ y₁ Gy₁ (fun x => w₁ x - y x) (fun j x => Gw₁ j x - Gy j x) = 0 := by
      rw [magForm_swap_negA]; exact hsol₂.2 y₁ Gy₁ hy₁
    have z2 : magForm P₂ z Gz (fun x => w₁ x - y x) (fun j x => Gw₁ j x - Gy j x) = 0 := by
      rw [magForm_swap_negA]; exact hsol₂.2 z Gz hz
    have z3 : magForm P₂ v₂ G₂ y Gy = 0 := hv₂.2 y Gy hy
    rw [← magForm_swap_negA]
    rw [z1, sub_zero] at s1
    rw [z2] at s2
    rw [z3, sub_zero] at s3
    rw [← s1, ← s3]
    exact (sub_eq_zero.mp s2.symm)
  rw [eL, eR]
  refine hrw.trans ?_
  have hw0 : 0 ≤ h1NormB w₁ Gw₁ := Real.sqrt_nonneg _
  calc δ * h1NormB (fun x => u x - y₁ x) (fun j x => Gu j x - Gy₁ j x) * h1NormB w₁ Gw₁ ≤
      δ * ((4 + 4 * K * (C.toReal * (a + a ^ 2) + 3)) * h1NormB u Gu) * h1NormB w₁ Gw₁ := by
        gcongr
    _ = _ := by ring

theorem MagPatchDataErrLe.mono {Γs Γr : Set R3} {P₁ P₂ : MagPot} {δ δ' : ℝ}
    (h : MagPatchDataErrLe Γs Γr P₁ P₂ δ) (hle : δ ≤ δ') : MagPatchDataErrLe Γs Γr P₁ P₂ δ' :=
  fun u₁ G₁ hu htr => by
    obtain ⟨v₂, G₂, hv, hs, hb⟩ := h u₁ G₁ hu htr
    refine ⟨v₂, G₂, hv, hs, fun w Gw hw hwt => (hb w Gw hw hwt).trans ?_⟩
    have h1 : 0 ≤ h1NormB u₁ G₁ := Real.sqrt_nonneg _
    have h2 : 0 ≤ h1NormB w Gw := Real.sqrt_nonneg _
    gcongr

theorem MagPatchDataErrLe.univ_univ {P₁ P₂ : MagPot} {δ : ℝ}
    (h : MagPatchDataErrLe univ univ P₁ P₂ δ) : MagDataErrLe P₁ P₂ δ := fun u₁ G₁ hu => by
  obtain ⟨v₂, G₂, hv, hs, hb⟩ := h u₁ G₁ hu (fun p _ hp => absurd (mem_univ p) hp)
  exact ⟨v₂, G₂, hv, hs, fun w Gw hw => hb w Gw hw (fun p _ hp => absurd (mem_univ p) hp)⟩

/-- **Pass 2 (D4).** Patch data (sources `Γs ⊇ ball p_s s_s ∩ S²`, receivers `Γr ⊇ ball p_r s_r ∩ S²`)
give full data `MagDataErrLe P₁ P₂ (B δ^τ)`, for `δ ≤ δs`, under uniform solvability with bound `K`
for `P₁`, `P₂` and their transposes (assumed, not proved). -/
theorem pass_two {Γs Γr : Set R3} {pr ps : R3} (hpr : ‖pr‖ = 1) (hps : ‖ps‖ = 1) {sr ss : ℝ}
    (hsr0 : 0 < sr) (hsr : sr ≤ 1 / 4) (hss0 : 0 < ss) (hss : ss ≤ 1 / 4)
    (hΓr : ∀ q ∈ sphere (0 : R3) 1, q ∈ ball pr sr → q ∈ Γr)
    (hΓs : ∀ q ∈ sphere (0 : R3) 1, q ∈ ball ps ss → q ∈ Γs) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ a K : ℝ, 0 ≤ a → 0 ≤ K → ∃ B δs : ℝ, 0 ≤ B ∧ 0 < δs ∧ δs ≤ 1 ∧
      ∀ P₁ P₂ : MagPot, PotL3Le a P₁ → PotL3Le a P₂ → DirichletSolvLe K P₁ →
      DirichletSolvLe K P₂ → DirichletSolvLe K P₁.negA → DirichletSolvLe K P₂.negA →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δs → MagPatchDataErrLe Γs Γr P₁ P₂ δ →
        MagDataErrLe P₁ P₂ (B * δ ^ τ) := by
  obtain ⟨CE, hCEt, hCE⟩ := exists_lintegral_potPart_le
  have hC : FormBoundC CE := ⟨hCEt, hCE⟩
  obtain ⟨C₀, C₁, σ, hC₀, hC₁, hσ, h1⟩ := pass_one (Γs := Γs) hpr hsr0 hsr hΓr
  obtain ⟨C₀', C₁', σ', hC₀', hC₁', hσ', h2⟩ := pass_one (Γs := univ) hps hss0 hss hΓs
  refine ⟨σ * σ', mul_pos hσ hσ', fun a K ha hK => ?_⟩
  have hCE0 : 0 ≤ CE.toReal := ENNReal.toReal_nonneg
  obtain ⟨Cs, hCsd⟩ : ∃ Cs : ℝ, Cs = 4 + 4 * K * (CE.toReal * (a + a ^ 2) + 3) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁d⟩ : ∃ A : ℝ, A = C₀ * (1 + C₁ * K * (a + a ^ 2)) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂d⟩ : ∃ A : ℝ, A = C₀' * (1 + C₁' * K * (a + a ^ 2)) := ⟨_, rfl⟩
  have hCs : 0 ≤ Cs := by rw [hCsd]; positivity
  have hA₁ : 0 ≤ A₁ := by rw [hA₁d]; positivity
  have hA₂ : 0 ≤ A₂ := by rw [hA₂d]; positivity
  have hpos : 0 < 1 + Cs * A₁ := by positivity
  refine ⟨A₂ * (A₁ * Cs) ^ σ' * Cs, min 1 ((1 / (1 + Cs * A₁)) ^ (1 / σ)), by positivity,
    lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hS₁ hS₂ hS₁T hS₂T δ hδ0 hδs hdat
  have hδ1 : δ ≤ 1 := hδs.trans (min_le_left _ _)
  have d1 := h1 a K ha hK P₁ P₂ hP₁ hP₂ hS₂.1 δ hδ0 hδ1 hdat
  rw [← hA₁d] at d1
  have d1T := transpose_patch hC ha hK (by positivity) hP₁ hP₂ hS₁ hS₂T d1
  rw [← hCsd] at d1T
  have hδσ : δ ^ σ ≤ 1 / (1 + Cs * A₁) := by
    calc δ ^ σ ≤ ((1 / (1 + Cs * A₁)) ^ (1 / σ)) ^ σ :=
          Real.rpow_le_rpow hδ0 (hδs.trans (min_le_right _ _)) hσ.le
      _ = 1 / (1 + Cs * A₁) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ.ne', Real.rpow_one]
  have hsmall : A₁ * δ ^ σ * Cs ≤ 1 := by
    calc A₁ * δ ^ σ * Cs ≤ A₁ * (1 / (1 + Cs * A₁)) * Cs := by gcongr
      _ = Cs * A₁ / (1 + Cs * A₁) := by ring
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
  have d2 := h2 a K ha hK P₁.negA P₂.negA (potL3Le_negA hP₁) (potL3Le_negA hP₂) hS₂T.1 _
    (by positivity) hsmall d1T
  rw [← hA₂d] at d2
  have d3 := transpose_patch hC ha hK (by positivity) (potL3Le_negA hP₁) (potL3Le_negA hP₂) hS₁T
    (by rw [negA_negA]; exact hS₂) d2
  rw [negA_negA, negA_negA, ← hCsd] at d3
  refine MagPatchDataErrLe.univ_univ (MagPatchDataErrLe.mono d3 (le_of_eq ?_))
  rw [show A₁ * δ ^ σ * Cs = (A₁ * Cs) * δ ^ σ by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ0]
  ring

/-! ## Stage 11 (D5): the class has small `L³` size, and the reduction to Theorem A -/

theorem potL3Le_of_habMagClass {ε₀ s t M : ℝ} {P : MagPot} (h : HabMagClass ε₀ s t M P) :
    PotL3Le (max ε₀ M) P := by
  obtain ⟨hA, hAv, hAs, hg0, hg, hg0v, hgv, hgs, -, -⟩ := h
  have hsA : ∀ j, eLpNorm (fun x => (P.A j x : ℂ)) 3 volume ≤ ENNReal.ofReal (max ε₀ M) := fun j =>
    (le_self_add.trans (Finset.single_le_sum (f := fun j => slobNorm s (fun x => (P.A j x : ℂ)))
      (fun _ _ => zero_le) (Finset.mem_univ j))).trans
      (hAs.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hsg0 : eLpNorm P.g0 3 volume ≤ ENNReal.ofReal (max ε₀ M) :=
    (le_self_add.trans le_self_add).trans (hgs.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have hsg : ∀ j, eLpNorm (P.g j) 3 volume ≤ ENNReal.ofReal (max ε₀ M) := fun j =>
    ((le_self_add.trans (Finset.single_le_sum (f := fun j => slobNorm t (P.g j))
      (fun _ _ => zero_le) (Finset.mem_univ j))).trans le_add_self).trans
      (hgs.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  refine ⟨fun j => (hA j).ofReal, hg0, hg, ?_, hsA, hsg0, hsg⟩
  have hAv' : ∀ᵐ x ∂volume, ∀ j, x ∉ closedBall (0 : R3) (1 / 2) → P.A j x = 0 :=
    ae_all_iff.mpr hAv
  have hgv' : ∀ᵐ x ∂volume, ∀ j, x ∉ closedBall (0 : R3) (3 / 4) → P.g j x = 0 :=
    ae_all_iff.mpr hgv
  filter_upwards [hAv', hg0v, hgv'] with x h1 h2 h3 hx
  refine ⟨fun j => h1 j fun hx' => hx (closedBall_subset_closedBall (by norm_num) hx'), h2 hx,
    fun j => h3 j hx⟩

/-- **The reduction.** Theorem A implies the disjoint-patch statement (v2), assuming the
Dirichlet problem is uniformly solvable over the class with bound `K`. -/
theorem patchStabV2_of_thmA (hA : UnboundedMagStabThmA) : UnboundedMagPatchStabV2 := by
  intro s hs1 hs2
  obtain ⟨ε₀, hε₀, hA'⟩ := hA s hs1 hs2
  refine ⟨ε₀, hε₀, ?_⟩
  intro Os Or hOs hOr ⟨ps, hpsO, hpsS⟩ ⟨pr, hprO, hprS⟩ t M K ht0 ht1 hM hK
  obtain ⟨C, δ₀, θ₁, θ₂, hC, hδ₀, hδ₀1, hθ₁, hθ₂, hThm⟩ := hA' t M ht0 ht1 hM
  have hps : ‖ps‖ = 1 := mem_sphere_zero_iff_norm.mp hpsS
  have hpr : ‖pr‖ = 1 := mem_sphere_zero_iff_norm.mp hprS
  obtain ⟨er, her, hber⟩ := Metric.isOpen_iff.mp hOr pr hprO
  obtain ⟨es, hes, hbes⟩ := Metric.isOpen_iff.mp hOs ps hpsO
  obtain ⟨τ, hτ, hP2⟩ := pass_two (Γs := Os ∩ sphere 0 1) (Γr := Or ∩ sphere 0 1) hpr hps
    (sr := min er (1 / 4)) (ss := min es (1 / 4)) (lt_min her (by norm_num)) (min_le_right _ _)
    (lt_min hes (by norm_num)) (min_le_right _ _)
    (fun q hq hqb => ⟨hber (ball_subset_ball (min_le_left _ _) hqb), hq⟩)
    (fun q hq hqb => ⟨hbes (ball_subset_ball (min_le_left _ _) hqb), hq⟩)
  have ha : 0 ≤ max ε₀ M := le_max_of_le_right (by linarith)
  obtain ⟨B, δs, hB, hδs, hδs1, hP⟩ := hP2 (max ε₀ M) K ha hK.le
  -- the new data error `δ' = (B + 1) δ^τ` and the threshold
  obtain ⟨δ₁, hδ₁d⟩ : ∃ d : ℝ, d = min (min δs (1 / 2)) (min ((δ₀ / (B + 1)) ^ (1 / τ))
      ((B + 1) ^ (-(2 / τ)))) := ⟨_, rfl⟩
  have hB1 : 0 < B + 1 := by linarith
  have hδ₁ : 0 < δ₁ := by
    rw [hδ₁d]
    exact lt_min (lt_min hδs (by norm_num)) (lt_min (by positivity) (by positivity))
  have hδ₁1 : δ₁ < 1 := by
    rw [hδ₁d]; exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = max ((τ / 2) ^ (-θ₁)) ((τ / 2) ^ (-θ₂)) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcd]; exact lt_max_of_lt_left (by positivity)
  refine ⟨C * c, δ₁, θ₁, θ₂, mul_pos hC hc, hδ₁, hδ₁1, hθ₁, hθ₂, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hS₁ hS₂ hS₁T hS₂T δ hδ0 hδ hdat
  have hδs' : δ ≤ δs := hδ.trans (by rw [hδ₁d]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hδh : δ ≤ 1 / 2 := hδ.trans (by rw [hδ₁d]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hδa : δ ≤ (δ₀ / (B + 1)) ^ (1 / τ) :=
    hδ.trans (by rw [hδ₁d]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hδb : δ ≤ (B + 1) ^ (-(2 / τ)) :=
    hδ.trans (by rw [hδ₁d]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hdata := MagPatchDataErrLe.univ_univ (MagPatchDataErrLe.mono
    (MagDataErrLe.patch (hP P₁ P₂ (potL3Le_of_habMagClass hP₁) (potL3Le_of_habMagClass hP₂) hS₁ hS₂
      hS₁T hS₂T δ hδ0.le hδs' hdat) univ univ) (δ' := (B + 1) * δ ^ τ)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hδ0.le _)))
  have hδτ : 0 < δ ^ τ := Real.rpow_pos_of_pos hδ0 τ
  have hδ' : 0 < (B + 1) * δ ^ τ := mul_pos hB1 hδτ
  have hδ'₀ : (B + 1) * δ ^ τ ≤ δ₀ := by
    have : δ ^ τ ≤ δ₀ / (B + 1) := by
      calc δ ^ τ ≤ ((δ₀ / (B + 1)) ^ (1 / τ)) ^ τ := Real.rpow_le_rpow hδ0.le hδa hτ.le
        _ = δ₀ / (B + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ.ne', Real.rpow_one]
    calc (B + 1) * δ ^ τ ≤ (B + 1) * (δ₀ / (B + 1)) := by gcongr
      _ = δ₀ := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ δ₀ hB1.ne'
  obtain ⟨h1, h2⟩ := hThm P₁ P₂ hP₁ hP₂ _ hδ' hδ'₀ hdata
  -- the logarithms: `log (1/δ') ≥ (τ/2) log (1/δ) > 0`
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 (by linarith))
  have hlogB : Real.log (B + 1) ≤ τ / 2 * Real.log (1 / δ) := by
    have hle : (B + 1) ≤ δ ^ (-(τ / 2)) := by
      have h3 : δ ^ (-(τ / 2)) ≥ ((B + 1) ^ (-(2 / τ))) ^ (-(τ / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hδb (by linarith)
      rwa [← Real.rpow_mul hB1.le, show -(2 / τ) * -(τ / 2) = 1 by
        rw [neg_mul_neg, div_mul_div_comm, mul_comm 2 τ]; exact div_self (by positivity), Real.rpow_one] at h3
    calc Real.log (B + 1) ≤ Real.log (δ ^ (-(τ / 2))) := Real.log_le_log hB1 hle
      _ = τ / 2 * Real.log (1 / δ) := by
          rw [Real.log_rpow hδ0, one_div, Real.log_inv]; ring
  have hlog' : τ / 2 * Real.log (1 / δ) ≤ Real.log (1 / ((B + 1) * δ ^ τ)) := by
    have e : Real.log (1 / ((B + 1) * δ ^ τ)) = τ * Real.log (1 / δ) - Real.log (B + 1) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hB1.ne' hδτ.ne',
        Real.log_rpow hδ0]; ring
    rw [e]; nlinarith
  have hpos2 : 0 < τ / 2 * Real.log (1 / δ) := by positivity
  have key : ∀ θ : ℝ, 0 < θ → (τ / 2) ^ (-θ) ≤ c →
      C * Real.log (1 / ((B + 1) * δ ^ τ)) ^ (-θ) ≤ C * c * Real.log (1 / δ) ^ (-θ) := by
    intro θ hθ hcθ
    calc C * Real.log (1 / ((B + 1) * δ ^ τ)) ^ (-θ) ≤ C * (τ / 2 * Real.log (1 / δ)) ^ (-θ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos2 hlog' (by linarith)) hC.le
      _ = C * ((τ / 2) ^ (-θ) * Real.log (1 / δ) ^ (-θ)) := by
          rw [Real.mul_rpow (by positivity) hlogδ.le]
      _ ≤ C * (c * Real.log (1 / δ) ^ (-θ)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcθ (Real.rpow_nonneg hlogδ.le _)) hC.le
      _ = C * c * Real.log (1 / δ) ^ (-θ) := by ring
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (key θ₁ hθ₁ (by rw [hcd]; exact le_max_left _ _))),
    h2.trans (ENNReal.ofReal_le_ofReal (key θ₂ hθ₂ (by rw [hcd]; exact le_max_right _ _)))⟩

end MathlibExt.Analysis.Scattering.DisjointPatchReduction3D

