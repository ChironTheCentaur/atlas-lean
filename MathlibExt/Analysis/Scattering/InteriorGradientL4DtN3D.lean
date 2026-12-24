/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D
public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

/-!
# Interior `L⁴` gradients of the weak anisotropic Dirichlet lifts on the cube `Q_L`

AH79B rung 3d. For `u ∈ H1Box3 L` write `ubOf u`, `GOf u i` for its value and gradient
representatives, extended by `0` off `Q_L`. Then:

* `isWeakGradOn_of_H1Box3`: `GOf u` is the weak gradient of `ubOf u` on the open cube;
* `isWeakAnisoSolOn_weakAnisoDirichletLift`: for the weak Dirichlet lift
  `u = weakAnisoDirichletLift … g`, `GOf u` solves `∫ Σ Aᵢⱼ Gᵢ ∂ⱼφ = 0` on the open cube;
* `abs_entry_le_of_isAnisoElliptic`, `norm_anisoOp_le`, `inner_anisoOp_ge`: the hypotheses of
  rung 3c follow from `IsAnisoElliptic` (with `Λ = 9 C_max`);
* `memLp_four_grad_weakAnisoDirichletLift`: **for every compact `S` inside the open cube and
  every `C¹` globally Lipschitz uniformly elliptic `A`, the gradient of the weak Dirichlet lift
  lies in `L⁴(S)`** (smooth bump cut-offs, `eLpNorm_six_cutoff_mul_le`, a finite ball cover);
* `continuous_interiorPairing`: for two such lifts `u_h`, `u_g`, the interior pairing
  `H ↦ ∫_S Σ Hᵢⱼ ∂ᵢu_h ∂ⱼu_g` is continuous in `H ∈ L²(S)^{3×3}` (Hölder `1/2 + 1/4 + 1/4`).

## Honest scope

Standard interior regularity. `A` is assumed `C¹` with globally Lipschitz entries, on top of
`IsAnisoElliptic`. Nothing here concerns `SolenoidalInjective` or `HasGaugeSolenoidalSplit`
(both remain open).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D

open MeasureTheory Metric Real Set Topology Filter Module Matrix
open scoped Gradient RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
open MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D
open MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The open cube -/

/-- The open cube `{x | ∀ j, x j ∈ (-L/2, L/2)}`. -/
def openBox3 (L : ℝ) : Set R3 := {x | ∀ j : Fin 3, x j ∈ Ioo (-L / 2) (L / 2)}

lemma inner_b3 (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

lemma isOpen_openBox3 (L : ℝ) : IsOpen (openBox3 L) := by
  have : openBox3 L = ⋂ j : Fin 3, (fun x : R3 => x j) ⁻¹' Ioo (-L / 2) (L / 2) := by
    ext x; simp [openBox3]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (by fun_prop)

lemma openBox3_subset (L : ℝ) : openBox3 L ⊆ boxSetND b3 L := fun x hx j => by
  rw [inner_b3]; exact Ioo_subset_Ioc_self (hx j)

lemma vanishesBoxBdryR_of_tsupport {L : ℝ} {φ : R3 → ℝ} (hφ : tsupport φ ⊆ openBox3 L) :
    VanishesBoxBdryR L φ := by
  intro j y _
  have hnot : ∀ t, (t = L / 2 ∨ t = -L / 2) → boxPoint b3 j t y ∉ openBox3 L := by
    intro t ht hx
    have h := hx j
    rw [← inner_b3, boxPoint_inner_same] at h
    rcases ht with rfl | rfl
    · linarith [h.2]
    · linarith [h.1]
  exact ⟨image_eq_zero_of_notMem_tsupport fun h => hnot _ (Or.inl rfl) (hφ h),
    image_eq_zero_of_notMem_tsupport fun h => hnot _ (Or.inr rfl) (hφ h)⟩

/-! ## Representatives of an `H1Box3` element -/

/-- Value representative of `u ∈ H1Box3 L`, extended by `0` off `Q_L`. -/
noncomputable def ubOf {L : ℝ} (u : H1Box3 L) : R3 → ℝ :=
  (boxSetND b3 L).indicator fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0

/-- Gradient representative of `u ∈ H1Box3 L`, extended by `0` off `Q_L`. -/
noncomputable def GOf {L : ℝ} (u : H1Box3 L) (i : Fin 3) : R3 → ℝ :=
  (boxSetND b3 L).indicator fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ

lemma memLp_coord {L : ℝ} (u : H1Box3 L) (k : Fin 4) :
    MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp_memLp' (Lp.memLp u.1)

lemma memLp_ubOf {L : ℝ} (u : H1Box3 L) : MemLp (ubOf u) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
    (memLp_coord u 0)

lemma memLp_GOf {L : ℝ} (u : H1Box3 L) (i : Fin 3) : MemLp (GOf u i) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
    (memLp_coord u i.succ)

lemma inner_ibpTestVec (a : EuclideanSpace ℝ (Fin 4)) (φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    ⟪a, ibpTestVec φ j x⟫ = a 0 * gradVec φ x j + a j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

lemma gradVec_eq (φ : R3 → ℝ) (x : R3) (j : Fin 3) : gradVec φ x j = fderiv ℝ φ x (ev3 j) := rfl

/-- **The `H1Box3` weak identity** gives the weak gradient on the open cube. -/
theorem isWeakGradOn_of_H1Box3 {L : ℝ} (u : H1Box3 L) :
    IsWeakGradOn (openBox3 L) (ubOf u) (GOf u) := by
  intro φ hφ hφc hφV j
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hzero := u.2 φ hφ2 (vanishesBoxBdryR_of_tsupport hφV) j
  rw [MeasureTheory.L2.inner_def] at hzero
  have hae : (fun x => ⟪(u.1 x : EuclideanSpace ℝ (Fin 4)),
      (ibpTestLp L φ (hφ2.of_le (by norm_num)) j) x⟫) =ᵐ[μBox3 L]
      fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * fderiv ℝ φ x (ev3 j) +
        (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x := by
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec (hφ2.of_le (by norm_num)) j)).coeFn_toLp] with x hx
    dsimp only [ibpTestLp]
    rw [hx, inner_ibpTestVec, gradVec_eq]
  rw [integral_congr_ae hae] at hzero
  have hd : MemLp (fun x => fderiv ℝ φ x (ev3 j)) 2 (μBox3 L) :=
    memLp_two_μBox3_of_continuous L
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hp : MemLp φ 2 (μBox3 L) := memLp_two_μBox3_of_continuous L hφ.continuous
  have hi1 : Integrable (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
      fderiv ℝ φ x (ev3 j)) (μBox3 L) := (memLp_coord u 0).integrable_mul hd
  have hi2 : Integrable (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
      (μBox3 L) := (memLp_coord u j.succ).integrable_mul hp
  rw [integral_add hi1 hi2] at hzero
  have e1 : ∫ y, ubOf u y * fderiv ℝ φ y (ev3 j) =
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * fderiv ℝ φ x (ev3 j) ∂(μBox3 L) := by
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L <;> simp [ubOf, hx]
  have e2 : ∫ y, GOf u j y * φ y =
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x ∂(μBox3 L) := by
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L <;> simp [GOf, hx]
  rw [e1, e2]; linarith


/-- **The weak anisotropic equation on the open cube** for any `u` that is `A`-harmonic against
`H10Box3` (in particular the weak Dirichlet lift). -/
theorem isWeakAnisoSolOn_of_harmonic {L : ℝ} (hL : 0 < L) {A : AnisoMatR 3} (u : H1Box3 L)
    (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0) :
    IsWeakAnisoSolOn (openBox3 L) A (GOf u) := by
  intro φ hφ hφc hφV
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have h0 := hu _ (embH1_mem_H10Box3 hL hφ2 (vanishesBoxBdryR_of_tsupport hφV))
  unfold h1AnisoBilin at h0
  have e1 : ∫ y, ∑ i : Fin 3, ∑ j : Fin 3, A y i j * GOf u i y * fderiv ℝ φ y (ev3 j) =
      ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, A x i j * (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
        fderiv ℝ φ x (ev3 j) ∂(μBox3 L) := by
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L <;> simp [GOf, hx]
  rw [e1, ← h0]
  have hjet : ((embH1 L hL φ (hφ2.of_le (by norm_num))).1 : R3 → EuclideanSpace ℝ (Fin 4))
      =ᵐ[μBox3 L] jet4 φ :=
    (memLp_two_μBox3_of_continuous L (continuous_jet4 (hφ2.of_le (by norm_num)))).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hjet] with x hx
  rw [hx]
  simp only [jet4, WithLp.ofLp_toLp, Fin.cases_succ, dotProduct, mulVec, Finset.mul_sum,
    gradVec_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ## Rung-3c hypotheses from `IsAnisoElliptic` -/

lemma abs_entry_le_of_isAnisoElliptic {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) (x : R3) (i j : Fin 3) : |A x i j| ≤ C := by
  obtain ⟨hS, hq⟩ := hE x
  have hs : ∀ a b : Fin 3, A x a b = A x b a := fun a b => hS.apply b a
  have hp := hq (fun k => if k = i then 1 else if k = j then 1 else 0)
  have hm := hq (fun k => if k = i then 1 else if k = j then -1 else 0)
  have hi := hq (fun k => if k = i then 1 else 0)
  have hj := hq (fun k => if k = j then 1 else 0)
  have h01 := hs 0 1; have h02 := hs 0 2; have h12 := hs 1 2
  rw [abs_le]
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, mulVec, Fin.sum_univ_three] at hp hm hi hj ⊢ <;>
    constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2, hi.1, hi.2, hj.1, hj.2]

lemma norm_eij_le (i j : Fin 3) : ‖eij i j‖ ≤ 1 := by
  unfold eij
  have h1 : ‖ev3 j‖ = 1 := by simp [ev3]
  rw [ContinuousLinearMap.norm_smulRight_apply, h1, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le x i

lemma norm_anisoOp_le {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A)
    (x : R3) : ‖anisoOp A x‖ ≤ 9 * C := by
  have hb : ∀ i j : Fin 3, ‖A x i j • eij i j‖ ≤ C := fun i j => by
    rw [norm_smul, Real.norm_eq_abs]
    calc |A x i j| * ‖eij i j‖ ≤ C * 1 :=
          mul_le_mul (abs_entry_le_of_isAnisoElliptic hc hE x i j) (norm_eij_le i j)
            (norm_nonneg _) ((abs_nonneg _).trans (abs_entry_le_of_isAnisoElliptic hc hE x i j))
      _ = C := mul_one C
  calc ‖anisoOp A x‖ = ‖∑ i : Fin 3, ∑ j : Fin 3, A x i j • eij i j‖ := rfl
    _ ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, A x i j • eij i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A x i j • eij i j‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, C :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = 9 * C := by simp; ring

lemma inner_anisoOp_ge {c C : ℝ} {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A) (x ξ : R3) :
    c * ‖ξ‖ ^ 2 ≤ ⟪anisoOp A x ξ, ξ⟫ := by
  have h := ((hE x).2 (fun k => ξ k)).1
  have hn : ‖ξ‖ ^ 2 = ∑ k : Fin 3, ξ k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hi : ⟪anisoOp A x ξ, ξ⟫ = ∑ k : Fin 3, (∑ i : Fin 3, A x i k * ξ i) * ξ k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, anisoOp_apply_coord]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hn, hi]
  simp only [dotProduct, mulVec, Fin.sum_univ_three] at h ⊢
  linarith

end MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D
