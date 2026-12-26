/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticitySpectral3D

/-!
# Track J Rung 1 (Part 2): Cauchy-Stress Green's Identity, Weak-`H¹` Nonlinear Solver
# & Exact Betti–Alessandrini Navier-Slip Cauchy Map for 3D Isotropic Navier–Lamé Elasticity

Building on `NonlinearNavierLameElasticitySpectral3D`, this module proves:
- Exact physical Cauchy-stress Green's identity `navierCauchyBilinH1_navierGreenH1_eq`,
- Exact weak-`H¹` Navier–Lamé PDE on all of `H1Nav0Box3` (`navierGreenH1_weak_pde`),
- Weak-`H¹` Navier-slip linear uniqueness (`eq_zero_of_H1Nav0_weak_pde_zero`),
- Realizable Banach fixed-point solver (`weakNavierPolySolCB`/`C`/`H1`) for the polynomial
  cubic-and-higher isotropic nonlinearity `∑_{j=1}^N q_j(x) ‖u(x)‖^{2j} u(x)` on a ball of
  radius `navierPolyRadius ≥ c_R / (1 + ω)`,
- Weak-`H¹` Navier-slip Cauchy boundary map `weakNavierCauchyMap` with boundary-trace invariance,
- Exact zero-residual Betti–Alessandrini identity `weakNavierCauchyMap_sub_eq` and sharp
  matched-lower-order `O(r^{2m+3})` remainder bound `norm_navierPolyNonlin_sub_main_le`.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering
namespace NonlinearNavierLameElasticity3D

private abbrev R3 := Rd 3

/-! ### Section 4c: Cauchy-Stress Green's Identity, Weak-`H¹` PDE & Uniqueness on `H¹_{Nav,0}` -/

/-- Almost-everywhere identification of `h1PartLp L j (embH1 L hL u hu)` with `dirDerivR b3 j u`. -/
lemma h1PartLp_embH1_coeFn {L : ℝ} (hL : 0 < L) (j : Fin 3) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    h1PartLp L j (embH1 L hL u hu) =ᵐ[μBox3 L] dirDerivR b3 j u := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp (h1GradLp L (embH1 L hL u hu)),
    h1GradLp_embH1_coeFn L hL u hu] with x h1 h2
  change ((EuclideanSpace.proj (𝕜 := ℝ) j).compLp (h1GradLp L (embH1 L hL u hu))) x = _
  rw [h1, h2]
  simp [EuclideanSpace.proj, gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]

/-- Linearity and continuity of `h1StrainLp` and `h1DivLp`. -/
lemma h1StrainLp_add (L : ℝ) (u v : H1Box3Vec L) (i j : Fin 3) :
    h1StrainLp L (u + v) i j = h1StrainLp L u i j + h1StrainLp L v i j := by
  simp only [h1StrainLp, Pi.add_apply, map_add, smul_add]; abel

lemma h1StrainLp_smul (L : ℝ) (c : ℝ) (u : H1Box3Vec L) (i j : Fin 3) :
    h1StrainLp L (c • u) i j = c • h1StrainLp L u i j := by
  unfold h1StrainLp
  simp only [Pi.smul_apply, map_smul]
  module

lemma h1StrainLp_sub (L : ℝ) (u v : H1Box3Vec L) (i j : Fin 3) :
    h1StrainLp L (u - v) i j = h1StrainLp L u i j - h1StrainLp L v i j := by
  unfold h1StrainLp
  simp only [Pi.sub_apply, map_sub]
  module

lemma h1StrainLp_zero (L : ℝ) (i j : Fin 3) : h1StrainLp L 0 i j = 0 := by
  simp [h1StrainLp]

lemma continuous_h1StrainLp (L : ℝ) (i j : Fin 3) :
    Continuous (fun u : H1Box3Vec L => h1StrainLp L u i j) := by
  unfold h1StrainLp
  exact (((h1PartLp L i).continuous.comp (continuous_apply j)).add
    ((h1PartLp L j).continuous.comp (continuous_apply i))).const_smul (1 / 2 : ℝ)

lemma h1DivLp_add (L : ℝ) (u v : H1Box3Vec L) :
    h1DivLp L (u + v) = h1DivLp L u + h1DivLp L v := by
  simp only [h1DivLp, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma h1DivLp_smul (L : ℝ) (c : ℝ) (u : H1Box3Vec L) :
    h1DivLp L (c • u) = c • h1DivLp L u := by
  simp only [h1DivLp, Pi.smul_apply, map_smul, Finset.smul_sum]

lemma h1DivLp_sub (L : ℝ) (u v : H1Box3Vec L) :
    h1DivLp L (u - v) = h1DivLp L u - h1DivLp L v := by
  simp only [h1DivLp, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

lemma h1DivLp_zero (L : ℝ) : h1DivLp L 0 = 0 := by
  simp [h1DivLp]

lemma continuous_h1DivLp (L : ℝ) : Continuous (fun u : H1Box3Vec L => h1DivLp L u) := by
  unfold h1DivLp
  exact sl_cont_finset_sum _ fun j _ => (h1PartLp L j).continuous.comp (continuous_apply j)

/-- Symmetry, bilinearity, and continuity of `navierCauchyBilinH1` and `navierL2InnerH1`. -/
lemma navierCauchyBilinH1_symm (L lam mu : ℝ) (u w : H1Box3Vec L) :
    navierCauchyBilinH1 L lam mu u w = navierCauchyBilinH1 L lam mu w u := by
  unfold navierCauchyBilinH1
  have h1 : ∀ i j : Fin 3, ⟪h1StrainLp L u i j, h1StrainLp L w i j⟫_ℝ =
      ⟪h1StrainLp L w i j, h1StrainLp L u i j⟫_ℝ := fun i j => real_inner_comm _ _
  simp_rw [h1, real_inner_comm (h1DivLp L u) (h1DivLp L w)]

lemma navierCauchyBilinH1_add_left (L lam mu : ℝ) (u v w : H1Box3Vec L) :
    navierCauchyBilinH1 L lam mu (u + v) w =
      navierCauchyBilinH1 L lam mu u w + navierCauchyBilinH1 L lam mu v w := by
  unfold navierCauchyBilinH1
  simp only [h1StrainLp_add, h1DivLp_add, inner_add_left, Finset.sum_add_distrib]
  ring

lemma navierCauchyBilinH1_smul_left (L lam mu c : ℝ) (u w : H1Box3Vec L) :
    navierCauchyBilinH1 L lam mu (c • u) w = c * navierCauchyBilinH1 L lam mu u w := by
  unfold navierCauchyBilinH1
  simp only [h1StrainLp_smul, h1DivLp_smul, inner_smul_left, RCLike.conj_to_real,
    ← Finset.mul_sum]
  ring

lemma navierCauchyBilinH1_sub_left (L lam mu : ℝ) (u v w : H1Box3Vec L) :
    navierCauchyBilinH1 L lam mu (u - v) w =
      navierCauchyBilinH1 L lam mu u w - navierCauchyBilinH1 L lam mu v w := by
  unfold navierCauchyBilinH1
  simp only [h1StrainLp_sub, h1DivLp_sub, inner_sub_left, Finset.sum_sub_distrib]
  ring

lemma navierCauchyBilinH1_zero_left (L lam mu : ℝ) (w : H1Box3Vec L) :
    navierCauchyBilinH1 L lam mu 0 w = 0 := by
  simp [navierCauchyBilinH1, h1StrainLp_zero, h1DivLp_zero]

lemma navierCauchyBilinH1_add_right (L lam mu : ℝ) (u v w : H1Box3Vec L) :
    navierCauchyBilinH1 L lam mu u (v + w) =
      navierCauchyBilinH1 L lam mu u v + navierCauchyBilinH1 L lam mu u w := by
  rw [navierCauchyBilinH1_symm, navierCauchyBilinH1_add_left, navierCauchyBilinH1_symm,
    navierCauchyBilinH1_symm L lam mu w u]

lemma navierCauchyBilinH1_smul_right (L lam mu c : ℝ) (u w : H1Box3Vec L) :
    navierCauchyBilinH1 L lam mu u (c • w) = c * navierCauchyBilinH1 L lam mu u w := by
  rw [navierCauchyBilinH1_symm, navierCauchyBilinH1_smul_left, navierCauchyBilinH1_symm]

lemma navierCauchyBilinH1_sub_right (L lam mu : ℝ) (u v w : H1Box3Vec L) :
    navierCauchyBilinH1 L lam mu u (v - w) =
      navierCauchyBilinH1 L lam mu u v - navierCauchyBilinH1 L lam mu u w := by
  rw [navierCauchyBilinH1_symm, navierCauchyBilinH1_sub_left, navierCauchyBilinH1_symm,
    navierCauchyBilinH1_symm L lam mu w u]

lemma continuous_navierCauchyBilinH1_left (L lam mu : ℝ) (w : H1Box3Vec L) :
    Continuous (fun u : H1Box3Vec L => navierCauchyBilinH1 L lam mu u w) := by
  unfold navierCauchyBilinH1
  exact (continuous_const.mul (sl_cont_finset_sum _ fun i _ =>
    sl_cont_finset_sum _ fun j _ =>
      (continuous_h1StrainLp L i j).inner continuous_const)).add
    (continuous_const.mul ((continuous_h1DivLp L).inner continuous_const))

lemma continuous_navierCauchyBilinH1_right (L lam mu : ℝ) (u : H1Box3Vec L) :
    Continuous (fun w : H1Box3Vec L => navierCauchyBilinH1 L lam mu u w) := by
  have h : (fun w => navierCauchyBilinH1 L lam mu u w) =
      fun w => navierCauchyBilinH1 L lam mu w u :=
    funext fun w => navierCauchyBilinH1_symm L lam mu u w
  rw [h]; exact continuous_navierCauchyBilinH1_left L lam mu u

lemma navierL2InnerH1_symm (L : ℝ) (u w : H1Box3Vec L) :
    navierL2InnerH1 L u w = navierL2InnerH1 L w u := by
  unfold navierL2InnerH1
  exact Finset.sum_congr rfl fun d _ => real_inner_comm _ _

lemma navierL2InnerH1_add_left (L : ℝ) (u v w : H1Box3Vec L) :
    navierL2InnerH1 L (u + v) w = navierL2InnerH1 L u w + navierL2InnerH1 L v w := by
  simp only [navierL2InnerH1, Pi.add_apply, map_add, inner_add_left, Finset.sum_add_distrib]

lemma navierL2InnerH1_smul_left (L c : ℝ) (u w : H1Box3Vec L) :
    navierL2InnerH1 L (c • u) w = c * navierL2InnerH1 L u w := by
  simp only [navierL2InnerH1, Pi.smul_apply, map_smul, inner_smul_left, RCLike.conj_to_real,
    Finset.mul_sum]

lemma navierL2InnerH1_sub_left (L : ℝ) (u v w : H1Box3Vec L) :
    navierL2InnerH1 L (u - v) w = navierL2InnerH1 L u w - navierL2InnerH1 L v w := by
  simp only [navierL2InnerH1, Pi.sub_apply, map_sub, inner_sub_left, Finset.sum_sub_distrib]

lemma navierL2InnerH1_zero_left (L : ℝ) (w : H1Box3Vec L) :
    navierL2InnerH1 L 0 w = 0 := by
  simp [navierL2InnerH1]

lemma navierL2InnerH1_add_right (L : ℝ) (u v w : H1Box3Vec L) :
    navierL2InnerH1 L u (v + w) = navierL2InnerH1 L u v + navierL2InnerH1 L u w := by
  rw [navierL2InnerH1_symm, navierL2InnerH1_add_left, navierL2InnerH1_symm,
    navierL2InnerH1_symm L w u]

lemma navierL2InnerH1_smul_right (L c : ℝ) (u w : H1Box3Vec L) :
    navierL2InnerH1 L u (c • w) = c * navierL2InnerH1 L u w := by
  rw [navierL2InnerH1_symm, navierL2InnerH1_smul_left, navierL2InnerH1_symm]

lemma navierL2InnerH1_sub_right (L : ℝ) (u v w : H1Box3Vec L) :
    navierL2InnerH1 L u (v - w) = navierL2InnerH1 L u v - navierL2InnerH1 L u w := by
  rw [navierL2InnerH1_symm, navierL2InnerH1_sub_left, navierL2InnerH1_symm,
    navierL2InnerH1_symm L w u]

lemma continuous_navierL2InnerH1_left (L : ℝ) (w : H1Box3Vec L) :
    Continuous (fun u : H1Box3Vec L => navierL2InnerH1 L u w) := by
  unfold navierL2InnerH1
  exact sl_cont_finset_sum _ fun d _ =>
    ((h1ValLp L).continuous.comp (continuous_apply d)).inner continuous_const

lemma continuous_navierL2InnerH1_right (L : ℝ) (u : H1Box3Vec L) :
    Continuous (fun w : H1Box3Vec L => navierL2InnerH1 L u w) := by
  have h : (fun w => navierL2InnerH1 L u w) = fun w => navierL2InnerH1 L w u :=
    funext fun w => navierL2InnerH1_symm L u w
  rw [h]; exact continuous_navierL2InnerH1_left L u

private lemma integrable_finset_sum_loc {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_comp_boxPointR (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    (t : ℝ) (y : Fin 2 → ℝ) {f : R3 → ℝ} (hf : DifferentiableAt ℝ f (boxPoint b j t y)) :
    HasDerivAt (fun s : ℝ => f (boxPoint b j s y)) (dirDerivR b j f (boxPoint b j t y)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxPoint b j y t)

private lemma continuous_boxPoint_t (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    (y : Fin 2 → ℝ) : Continuous (fun t : ℝ => boxPoint b j t y) := by
  have h : (fun t : ℝ => boxPoint b j t y) = fun t => boxPoint b j 0 y + t • b j :=
    funext fun t => boxPoint_eq_add_smul b j t y
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Explicit box-integral formula for `navierCauchyBilinH1` on two `C¹` vector fields. -/
lemma navierCauchyBilinH1_embH1Vec {L : ℝ} (hL : 0 < L) (lam mu : ℝ)
    {u w : R3 → R3} (hu : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => u x d))
    (hw : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => w x d)) :
    navierCauchyBilinH1 L lam mu (embH1Vec L hL u hu) (embH1Vec L hL w hw) =
      ∫ x in boxSetND b3 L,
        (mu * (∑ i : Fin 3, ∑ j : Fin 3,
            dirDerivR b3 i (fun y => u y j) x * dirDerivR b3 i (fun y => w y j) x) +
         mu * (∑ i : Fin 3, ∑ j : Fin 3,
            dirDerivR b3 i (fun y => u y j) x * dirDerivR b3 j (fun y => w y i) x) +
         lam * (∑ i : Fin 3, dirDerivR b3 i (fun y => u y i) x) *
           (∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x)) := by
  have hdu_c : ∀ i j : Fin 3, Continuous (dirDerivR b3 i (fun y => u y j)) := fun i j =>
    continuous_dirDerivR b3 i (hu j)
  have hdw_c : ∀ i j : Fin 3, Continuous (dirDerivR b3 i (fun y => w y j)) := fun i j =>
    continuous_dirDerivR b3 i (hw j)
  have hstrain : ∀ i j : Fin 3,
      ⟪h1StrainLp L (embH1Vec L hL u hu) i j, h1StrainLp L (embH1Vec L hL w hw) i j⟫_ℝ =
        ∫ x in boxSetND b3 L,
          ((1 / 2 : ℝ) * (dirDerivR b3 i (fun y => u y j) x +
              dirDerivR b3 j (fun y => u y i) x)) *
          ((1 / 2 : ℝ) * (dirDerivR b3 i (fun y => w y j) x +
              dirDerivR b3 j (fun y => w y i) x)) := fun i j => by
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_smul (1 / 2 : ℝ)
        (h1PartLp L i (embH1Vec L hL u hu j) + h1PartLp L j (embH1Vec L hL u hu i)),
      MeasureTheory.Lp.coeFn_add (h1PartLp L i (embH1Vec L hL u hu j))
        (h1PartLp L j (embH1Vec L hL u hu i)),
      h1PartLp_embH1_coeFn hL i (hu j), h1PartLp_embH1_coeFn hL j (hu i),
      MeasureTheory.Lp.coeFn_smul (1 / 2 : ℝ)
        (h1PartLp L i (embH1Vec L hL w hw j) + h1PartLp L j (embH1Vec L hL w hw i)),
      MeasureTheory.Lp.coeFn_add (h1PartLp L i (embH1Vec L hL w hw j))
        (h1PartLp L j (embH1Vec L hL w hw i)),
      h1PartLp_embH1_coeFn hL i (hw j), h1PartLp_embH1_coeFn hL j (hw i)] with
      x hs1 ha1 hp1 hp2 hs3 ha3 hp3 hp4
    simp only [h1StrainLp, embH1Vec] at hs1 ha1 hs3 ha3 ⊢
    rw [hs1, Pi.smul_apply, smul_eq_mul, ha1, Pi.add_apply, hp1, hp2,
      hs3, Pi.smul_apply, smul_eq_mul, ha3, Pi.add_apply, hp3, hp4,
      RCLike.inner_apply, conj_trivial, mul_comm]
  have hdiv_ae : ∀ {v : R3 → R3} (hv : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => v x d)),
      h1DivLp L (embH1Vec L hL v hv) =ᵐ[μBox3 L]
        fun x => ∑ j : Fin 3, dirDerivR b3 j (fun y => v y j) x := by
    intro v hv
    have h0 := h1PartLp_embH1_coeFn hL (0 : Fin 3) (hv 0)
    have h1 := h1PartLp_embH1_coeFn hL (1 : Fin 3) (hv 1)
    have h2 := h1PartLp_embH1_coeFn hL (2 : Fin 3) (hv 2)
    have ha01 := MeasureTheory.Lp.coeFn_add (h1PartLp L 0 (embH1Vec L hL v hv 0))
      (h1PartLp L 1 (embH1Vec L hL v hv 1))
    have ha012 := MeasureTheory.Lp.coeFn_add
      (h1PartLp L 0 (embH1Vec L hL v hv 0) + h1PartLp L 1 (embH1Vec L hL v hv 1))
      (h1PartLp L 2 (embH1Vec L hL v hv 2))
    filter_upwards [h0, h1, h2, ha01, ha012] with x hx0 hx1 hx2 hxa1 hxa2
    have hsum_eq : h1DivLp L (embH1Vec L hL v hv) =
        (h1PartLp L 0 (embH1Vec L hL v hv 0) + h1PartLp L 1 (embH1Vec L hL v hv 1)) +
        h1PartLp L 2 (embH1Vec L hL v hv 2) := by
      unfold h1DivLp; rw [Fin.sum_univ_three]
    rw [hsum_eq, hxa2, Pi.add_apply, hxa1, Pi.add_apply, Fin.sum_univ_three]
    simp only [embH1Vec] at hx0 hx1 hx2 ⊢
    rw [hx0, hx1, hx2]
  have hdiv : ⟪h1DivLp L (embH1Vec L hL u hu), h1DivLp L (embH1Vec L hL w hw)⟫_ℝ =
      ∫ x in boxSetND b3 L,
        (∑ i : Fin 3, dirDerivR b3 i (fun y => u y i) x) *
        (∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x) := by
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hdiv_ae hu, hdiv_ae hw] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  unfold navierCauchyBilinH1
  simp_rw [hstrain, hdiv]
  have hint_s : ∀ i j : Fin 3, IntegrableOn (fun x : R3 =>
      ((1 / 2 : ℝ) * (dirDerivR b3 i (fun y => u y j) x +
          dirDerivR b3 j (fun y => u y i) x)) *
      ((1 / 2 : ℝ) * (dirDerivR b3 i (fun y => w y j) x +
          dirDerivR b3 j (fun y => w y i) x))) (boxSetND b3 L) volume := fun i j =>
    integrableOn_boxSetND_of_continuousR b3 L
      ((continuous_const.mul ((hdu_c i j).add (hdu_c j i))).mul
        (continuous_const.mul ((hdw_c i j).add (hdw_c j i))))
  have hint_d : IntegrableOn (fun x : R3 =>
      (∑ i : Fin 3, dirDerivR b3 i (fun y => u y i) x) *
      (∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L
      ((sl_cont_finset_sum _ fun i _ => hdu_c i i).mul
        (sl_cont_finset_sum _ fun j _ => hdw_c j j))
  have hsum_j : ∀ i : Fin 3,
      ∑ j : Fin 3, ∫ x in boxSetND b3 L,
        ((1 / 2 : ℝ) * (dirDerivR b3 i (fun y => u y j) x +
            dirDerivR b3 j (fun y => u y i) x)) *
        ((1 / 2 : ℝ) * (dirDerivR b3 i (fun y => w y j) x +
            dirDerivR b3 j (fun y => w y i) x)) =
      ∫ x in boxSetND b3 L, ∑ j : Fin 3,
        ((1 / 2 : ℝ) * (dirDerivR b3 i (fun y => u y j) x +
            dirDerivR b3 j (fun y => u y i) x)) *
        ((1 / 2 : ℝ) * (dirDerivR b3 i (fun y => w y j) x +
            dirDerivR b3 j (fun y => w y i) x)) := fun i =>
    (sl_integral_finset_sum _ fun j _ => hint_s i j).symm
  simp_rw [hsum_j]
  rw [← sl_integral_finset_sum _ (fun i _ =>
      integrable_finset_sum_loc _ fun j _ => hint_s i j),
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add
      ((integrable_finset_sum_loc _ fun i _ =>
        integrable_finset_sum_loc _ fun j _ => hint_s i j).const_mul _)
      (hint_d.const_mul _)]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  simp only [Fin.sum_univ_three]
  ring

/-- Explicit box-integral formula for `navierL2InnerH1` on two `C¹` vector fields. -/
lemma navierL2InnerH1_embH1Vec {L : ℝ} (hL : 0 < L)
    {u w : R3 → R3} (hu : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => u x d))
    (hw : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => w x d)) :
    navierL2InnerH1 L (embH1Vec L hL u hu) (embH1Vec L hL w hw) =
      ∫ x in boxSetND b3 L, ⟪u x, w x⟫_ℝ := by
  unfold navierL2InnerH1 embH1Vec
  simp_rw [navier_h1ValLp_embH1_inner hL (hu _) (hw _)]
  rw [← sl_integral_finset_sum _ (fun d _ =>
    integrableOn_boxSetND_of_continuousR b3 L (f := fun x => u x d * w x d)
      ((hu d).continuous.mul (hw d).continuous))]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun d _ => by simp only [star_trivial]; ring

private lemma integral_boxSetND_eq_iteratedR (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (j : Fin 3) {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) := by
  have hC := integral_boxSetND_eq_iterated b hL j (Complex.continuous_ofReal.comp hf)
  have hlhs : ∫ x in boxSetND b L, ((f x : ℝ) : ℂ) = ((∫ x in boxSetND b L, f x : ℝ) : ℂ) :=
    integral_ofReal
  have hrhs : ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), ((f (boxPoint b j t y) : ℝ) : ℂ) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) : ℝ) : ℂ) := by
    have hinner : ∀ y : Fin 2 → ℝ,
        ∫ t in (-L / 2)..(L / 2), ((f (boxPoint b j t y) : ℝ) : ℂ) =
          ((∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) : ℝ) : ℂ) := fun y =>
      intervalIntegral.integral_ofReal
    simp_rw [hinner]
    exact integral_ofReal
  exact Complex.ofReal_injective (hlhs.symm.trans (hC.trans hrhs))

/-- **1D Box Integration by Parts with Exact Face Boundary Term:**
for ANY `C¹` scalar functions `f, g : R3 → ℝ` and ANY axis `j : Fin 3`:
`∫_{Q_L} (∂_j f) g = -∫_{Q_L} f (∂_j g) + ∫_{y ∈ boxCube 2 L} [f(x_j=L/2) g - f(x_j=-L/2) g]`. -/
lemma boxIntegral_dirDerivR_mul_eq_neg_add_face {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ x in boxSetND b3 L, dirDerivR b3 j f x * g x =
      -(∫ x in boxSetND b3 L, f x * dirDerivR b3 j g x) +
      ∫ y in boxCube 2 L,
        (f (boxPoint b3 j (L / 2) y) * g (boxPoint b3 j (L / 2) y) -
         f (boxPoint b3 j (-L / 2) y) * g (boxPoint b3 j (-L / 2) y)) := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdf := continuous_dirDerivR b3 j hf
  have hdg := continuous_dirDerivR b3 j hg
  have hcont : Continuous (fun x : R3 => dirDerivR b3 j f x * g x + f x * dirDerivR b3 j g x) :=
    (hdf.mul hgc).add (hfc.mul hdg)
  have hiter := integral_boxSetND_eq_iteratedR b3 hL j hcont
  have hinner : ∀ y : Fin 2 → ℝ,
      (∫ t in (-L / 2)..(L / 2),
        (dirDerivR b3 j f (boxPoint b3 j t y) * g (boxPoint b3 j t y) +
         f (boxPoint b3 j t y) * dirDerivR b3 j g (boxPoint b3 j t y))) =
      f (boxPoint b3 j (L / 2) y) * g (boxPoint b3 j (L / 2) y) -
      f (boxPoint b3 j (-L / 2) y) * g (boxPoint b3 j (-L / 2) y) := fun y => by
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => f (boxPoint b3 j s y) * g (boxPoint b3 j s y))
        (dirDerivR b3 j f (boxPoint b3 j t y) * g (boxPoint b3 j t y) +
         f (boxPoint b3 j t y) * dirDerivR b3 j g (boxPoint b3 j t y)) t := fun t => by
      have h1 := hasDerivAt_comp_boxPointR b3 j t y (hf.differentiable (by simp) _)
      have h2 := hasDerivAt_comp_boxPointR b3 j t y (hg.differentiable (by simp) _)
      exact h1.mul h2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((hcont.comp (continuous_boxPoint_t b3 j y)).intervalIntegrable (-L / 2) (L / 2))
  have htot : ∫ x in boxSetND b3 L,
      (dirDerivR b3 j f x * g x + f x * dirDerivR b3 j g x) =
      ∫ y in boxCube 2 L,
        (f (boxPoint b3 j (L / 2) y) * g (boxPoint b3 j (L / 2) y) -
         f (boxPoint b3 j (-L / 2) y) * g (boxPoint b3 j (-L / 2) y)) := by
    rw [hiter]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => hinner y
  rw [MeasureTheory.integral_add
    (integrableOn_boxSetND_of_continuousR b3 L (f := fun x => dirDerivR b3 j f x * g x)
      (hdf.mul hgc))
    (integrableOn_boxSetND_of_continuousR b3 L (f := fun x => f x * dirDerivR b3 j g x)
      (hfc.mul hdg))] at htot
  linarith

/-- Schwarz mixed-partial symmetry for `ContDiff ℝ 2` scalar functions on `ℝ³`. -/
lemma dirDerivR_comm_of_contDiff2 {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (i j : Fin 3) (x : R3) :
    dirDerivR b3 i (dirDerivR b3 j h) x = dirDerivR b3 j (dirDerivR b3 i h) x := by
  have heval : ∀ (a b : Fin 3),
      dirDerivR b3 a (dirDerivR b3 b h) x = fderiv ℝ (fderiv ℝ h) x (b3 a) (b3 b) := fun a b => by
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y => fderiv ℝ h y (b3 b))
        ((ContinuousLinearMap.apply ℝ ℝ (b3 b)).comp (fderiv ℝ (fderiv ℝ h) x)) x := by
      have h1 : DifferentiableAt ℝ (fderiv ℝ h) x :=
        (hh.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (b3 b)).hasFDerivAt.comp x h1.hasFDerivAt
    rw [hfd.fderiv]; rfl
  rw [heval i j, heval j i]
  exact hh.contDiffAt.isSymmSndFDerivAt (by norm_num) (b3 i) (b3 j)

/-- A `navierMode L d n` vanishes on all faces normal to axis `i ≠ d` (`x_i = ±L/2`). -/
lemma navierMode_boxPoint_zero_of_ne {L : ℝ} (hL : 0 < L) {d i : Fin 3} (hid : i ≠ d)
    (n : Fin 3 → ℕ) (y : Fin 2 → ℝ) :
    navierMode L d n (boxPoint b3 i (L / 2) y) = 0 ∧
    navierMode L d n (boxPoint b3 i (-L / 2) y) = 0 := by
  have huse : navierUseCos d i = false := by simp [navierUseCos, hid]
  have hcoord : ∀ s : ℝ, boxPoint b3 i s y i = s := fun s => by
    have h1 := boxPoint_inner_same b3 i s y
    rwa [sl_inner_b3] at h1
  constructor <;>
  · unfold navierMode mixBasis3D
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [huse, hcoord]
    simp [mixBasis1D, dirSine1D_endpoints hL]

/-- **Exact Physical Cauchy-Stress Green's Identity for a Single Basis Mode:**
for every `d : Fin 3`, `n : Fin 3 → ℕ`, and EVERY `C²` vector field `w : R3 → R3`,
$$a_{\lambda,\mu}(\psi_{d,n} e_d, w) - \omega^2 \langle \psi_{d,n} e_d, w\rangle
  = \int_{Q_L} \psi_{d,n}(x)\, (L_{\lambda,\mu,\omega} w)_d(x)\, dx
    + \int_{\partial Q_L} \sigma_{\nu\nu}(w)\, (\psi_{d,n} e_d)_\nu\, dS.$$ -/
theorem navierCauchyBilinH1_navierBasisVecH1_eq {L : ℝ} (hL : 0 < L) (lam mu ω : ℝ)
    (d : Fin 3) (n : Fin 3 → ℕ) {w : R3 → R3}
    (hw2 : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => w x j)) :
    navierCauchyBilinH1 L lam mu (navierBasisVecH1 hL d n)
        (embH1Vec L hL w (fun j => (hw2 j).of_le (by norm_num))) -
      ω ^ 2 * navierL2InnerH1 L (navierBasisVecH1 hL d n)
        (embH1Vec L hL w (fun j => (hw2 j).of_le (by norm_num))) =
      (∫ x in boxSetND b3 L, navierMode L d n x * navierLameOp lam mu ω w x d) +
      navierNormalTractionPairing L lam mu w (fun x => navierMode L d n x • b3 d) := by
  set φ : R3 → ℝ := navierMode L d n
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := mixBasis3D_contDiff L (navierUseCos d) n
  have hφ1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
  have hw1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => w x j) := fun j => (hw2 j).of_le (by norm_num)
  let u : R3 → R3 := fun x => φ x • b3 d
  have hu_coord : ∀ j : Fin 3, (fun x => u x j) = if j = d then φ else 0 := fun j => by
    ext x
    by_cases hjd : j = d
    · subst hjd; simp [u, b3]
    · simp [u, b3, hjd]
  have hu1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => u x j) := fun j => by
    rw [hu_coord j]; split_ifs
    · exact hφ1
    · exact contDiff_const
  have hemb_congr : ∀ {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g),
      f = g → embH1 L hL f hf = embH1 L hL g hg := fun {f g} hf hg h => by subst h; rfl
  have hemb_eq : navierBasisVecH1 hL d n = embH1Vec L hL u hu1 := by
    funext j
    change (if j = d then navierModeH1 hL d n else 0) = embH1 L hL (fun x => u x j) (hu1 j)
    by_cases hjd : j = d
    · subst hjd
      simp only [↓reduceIte, navierModeH1]
      have hfun : navierMode L j n = fun x => u x j := by
        rw [hu_coord j]; simp [φ]
      exact hemb_congr _ (hu1 j) hfun
    · simp only [hjd, ↓reduceIte]
      have hz : (0 : R3 → ℝ) = fun x => u x j := ((hu_coord j).trans (by simp [hjd])).symm
      calc (0 : H1Box3 L) = embH1 L hL 0 contDiff_const := (embH1_zero L hL).symm
        _ = embH1 L hL (fun x => u x j) (hu1 j) :=
            hemb_congr contDiff_const (hu1 j) hz
  rw [hemb_eq, navierCauchyBilinH1_embH1Vec hL lam mu hu1 hw1,
    navierL2InnerH1_embH1Vec hL hu1 hw1]
  -- Simplify `dirDerivR b3 i (fun y => u y j)` using `hu_coord`:
  have hdu : ∀ (i j : Fin 3) (x : R3),
      dirDerivR b3 i (fun y => u y j) x = if j = d then dirDerivR b3 i φ x else 0 := fun i j x => by
    rw [hu_coord j]
    split_ifs
    · rfl
    · simp [dirDerivR]
  have hbilin_simp :
      ∫ x in boxSetND b3 L,
        (mu * (∑ i : Fin 3, ∑ j : Fin 3,
            dirDerivR b3 i (fun y => u y j) x * dirDerivR b3 i (fun y => w y j) x) +
         mu * (∑ i : Fin 3, ∑ j : Fin 3,
            dirDerivR b3 i (fun y => u y j) x * dirDerivR b3 j (fun y => w y i) x) +
         lam * (∑ i : Fin 3, dirDerivR b3 i (fun y => u y i) x) *
           (∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x)) =
      mu * (∑ i : Fin 3, ∫ x in boxSetND b3 L,
          dirDerivR b3 i φ x * dirDerivR b3 i (fun y => w y d) x) +
      mu * (∑ i : Fin 3, ∫ x in boxSetND b3 L,
          dirDerivR b3 i φ x * dirDerivR b3 d (fun y => w y i) x) +
      lam * (∫ x in boxSetND b3 L,
          dirDerivR b3 d φ x * (∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x)) := by
    have hpt : ∀ x : R3,
        (mu * (∑ i : Fin 3, ∑ j : Fin 3,
            dirDerivR b3 i (fun y => u y j) x * dirDerivR b3 i (fun y => w y j) x) +
         mu * (∑ i : Fin 3, ∑ j : Fin 3,
            dirDerivR b3 i (fun y => u y j) x * dirDerivR b3 j (fun y => w y i) x) +
         lam * (∑ i : Fin 3, dirDerivR b3 i (fun y => u y i) x) *
           (∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x)) =
        mu * (∑ i : Fin 3, dirDerivR b3 i φ x * dirDerivR b3 i (fun y => w y d) x) +
        mu * (∑ i : Fin 3, dirDerivR b3 i φ x * dirDerivR b3 d (fun y => w y i) x) +
        lam * (dirDerivR b3 d φ x * (∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x)) := fun x => by
      simp_rw [hdu]
      simp [Finset.sum_ite_eq', mul_assoc]
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x]
    have hc1 : ∀ i : Fin 3, Continuous (fun x =>
        dirDerivR b3 i φ x * dirDerivR b3 i (fun y => w y d) x) := fun i =>
      (continuous_dirDerivR b3 i hφ1).mul (continuous_dirDerivR b3 i (hw1 d))
    have hc2 : ∀ i : Fin 3, Continuous (fun x =>
        dirDerivR b3 i φ x * dirDerivR b3 d (fun y => w y i) x) := fun i =>
      (continuous_dirDerivR b3 i hφ1).mul (continuous_dirDerivR b3 d (hw1 i))
    have hc3 : Continuous (fun x =>
        dirDerivR b3 d φ x * (∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x)) :=
      (continuous_dirDerivR b3 d hφ1).mul
        (sl_cont_finset_sum _ fun j _ => continuous_dirDerivR b3 j (hw1 j))
    have hint1 : IntegrableOn (fun x =>
        mu * ∑ i : Fin 3, dirDerivR b3 i φ x * dirDerivR b3 i (fun y => w y d) x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul (sl_cont_finset_sum _ fun i _ => hc1 i))
    have hint2 : IntegrableOn (fun x =>
        mu * ∑ i : Fin 3, dirDerivR b3 i φ x * dirDerivR b3 d (fun y => w y i) x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul (sl_cont_finset_sum _ fun i _ => hc2 i))
    have hint12 : IntegrableOn (fun x =>
        mu * (∑ i : Fin 3, dirDerivR b3 i φ x * dirDerivR b3 i (fun y => w y d) x) +
        mu * (∑ i : Fin 3, dirDerivR b3 i φ x * dirDerivR b3 d (fun y => w y i) x))
        (boxSetND b3 L) volume := hint1.add hint2
    have hint3 : IntegrableOn (fun x =>
        lam * (dirDerivR b3 d φ x * ∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (continuous_const.mul hc3)
    rw [MeasureTheory.integral_add hint12 hint3,
      MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      sl_integral_finset_sum _ (fun i _ => integrableOn_boxSetND_of_continuousR b3 L (hc1 i)),
      sl_integral_finset_sum _ (fun i _ => integrableOn_boxSetND_of_continuousR b3 L (hc2 i))]
  rw [hbilin_simp]
  -- Apply 1D box IBP to each term!
  have hdw_cd1 : ∀ i j : Fin 3, ContDiff ℝ 1 (dirDerivR b3 i (fun y => w y j)) := fun i j => by
    unfold dirDerivR
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 i)).contDiff.comp ((hw2 j).fderiv_right (by norm_num))
  have hibp1 : ∀ i : Fin 3,
      ∫ x in boxSetND b3 L, dirDerivR b3 i φ x * dirDerivR b3 i (fun y => w y d) x =
      -(∫ x in boxSetND b3 L, φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x) +
      if i = d then
        ∫ y in boxCube 2 L,
          (φ (boxPoint b3 d (L / 2) y) * dirDerivR b3 d (fun z => w z d) (boxPoint b3 d (L / 2) y) -
           φ (boxPoint b3 d (-L / 2) y) *
             dirDerivR b3 d (fun z => w z d) (boxPoint b3 d (-L / 2) y))
      else 0 := fun i => by
    rw [boxIntegral_dirDerivR_mul_eq_neg_add_face hL i hφ1 (hdw_cd1 i d)]
    by_cases hid : i = d
    · subst hid; simp
    · simp only [hid, ↓reduceIte]
      have hz : ∫ y in boxCube 2 L,
          (φ (boxPoint b3 i (L / 2) y) * dirDerivR b3 i (fun z => w z d) (boxPoint b3 i (L / 2) y) -
           φ (boxPoint b3 i (-L / 2) y) *
             dirDerivR b3 i (fun z => w z d) (boxPoint b3 i (-L / 2) y)) =
          0 := by
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
        have h0 := navierMode_boxPoint_zero_of_ne hL hid n y
        change φ (boxPoint b3 i (L / 2) y) = 0 ∧ φ (boxPoint b3 i (-L / 2) y) = 0 at h0
        rw [h0.1, h0.2]; ring
      rw [hz]
  have hibp2 : ∀ i : Fin 3,
      ∫ x in boxSetND b3 L, dirDerivR b3 i φ x * dirDerivR b3 d (fun y => w y i) x =
      -(∫ x in boxSetND b3 L, φ x * dirDerivR b3 d (dirDerivR b3 i (fun y => w y i)) x) +
      if i = d then
        ∫ y in boxCube 2 L,
          (φ (boxPoint b3 d (L / 2) y) * dirDerivR b3 d (fun z => w z d) (boxPoint b3 d (L / 2) y) -
           φ (boxPoint b3 d (-L / 2) y) *
             dirDerivR b3 d (fun z => w z d) (boxPoint b3 d (-L / 2) y))
      else 0 := fun i => by
    rw [boxIntegral_dirDerivR_mul_eq_neg_add_face hL i hφ1 (hdw_cd1 d i)]
    have hcomm : (∫ x in boxSetND b3 L, φ x * dirDerivR b3 i (dirDerivR b3 d (fun y => w y i)) x) =
        ∫ x in boxSetND b3 L, φ x * dirDerivR b3 d (dirDerivR b3 i (fun y => w y i)) x :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [dirDerivR_comm_of_contDiff2 (hw2 i) i d x]
    rw [hcomm]
    by_cases hid : i = d
    · subst hid; simp
    · simp only [hid, ↓reduceIte]
      have hz : ∫ y in boxCube 2 L,
          (φ (boxPoint b3 i (L / 2) y) * dirDerivR b3 d (fun z => w z i) (boxPoint b3 i (L / 2) y) -
           φ (boxPoint b3 i (-L / 2) y) *
             dirDerivR b3 d (fun z => w z i) (boxPoint b3 i (-L / 2) y)) =
          0 := by
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
        have h0 := navierMode_boxPoint_zero_of_ne hL hid n y
        change φ (boxPoint b3 i (L / 2) y) = 0 ∧ φ (boxPoint b3 i (-L / 2) y) = 0 at h0
        rw [h0.1, h0.2]; ring
      rw [hz]
  have hdiv_w_cd1 : ContDiff ℝ 1 (fun x => ∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x) :=
    ContDiff.sum fun j _ => hdw_cd1 j j
  have hibp3 := boxIntegral_dirDerivR_mul_eq_neg_add_face hL d hφ1 hdiv_w_cd1
  have hderiv_div : ∀ x : R3,
      dirDerivR b3 d (fun z => ∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) z) x =
      ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x := fun x => by
    change (fderiv ℝ (fun z => ∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) z) x) (b3 d) = _
    rw [fderiv_fun_sum fun j _ => (hdw_cd1 j j).differentiable (by simp) x]
    simp [dirDerivR]
  have hdiv_int :
      (∫ x in boxSetND b3 L,
        φ x * dirDerivR b3 d (fun z => ∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) z) x) =
      ∫ x in boxSetND b3 L,
        φ x * ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x :=
    MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      rw [hderiv_div x]
  rw [hdiv_int] at hibp3
  simp_rw [hibp1, hibp2, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [hibp3]
  -- Evaluate the boundary pairing `navierNormalTractionPairing` on `u = φ • b3 d`:
  have hbdry_eq : navierNormalTractionPairing L lam mu w u =
      2 * mu * (∫ y in boxCube 2 L,
        (φ (boxPoint b3 d (L / 2) y) * dirDerivR b3 d (fun z => w z d) (boxPoint b3 d (L / 2) y) -
         φ (boxPoint b3 d (-L / 2) y) *
           dirDerivR b3 d (fun z => w z d) (boxPoint b3 d (-L / 2) y))) +
      lam * (∫ y in boxCube 2 L,
        (φ (boxPoint b3 d (L / 2) y) *
            (∑ j : Fin 3, dirDerivR b3 j (fun z => w z j) (boxPoint b3 d (L / 2) y)) -
         φ (boxPoint b3 d (-L / 2) y) *
            (∑ j : Fin 3, dirDerivR b3 j (fun z => w z j) (boxPoint b3 d (-L / 2) y)))) := by
    unfold navierNormalTractionPairing
    have hsingle : ∀ d' : Fin 3, d' ≠ d →
        ∫ y in boxCube 2 L,
          (navierNormalStress lam mu w d' (boxPoint b3 d' (L / 2) y) *
              u (boxPoint b3 d' (L / 2) y) d' -
           navierNormalStress lam mu w d' (boxPoint b3 d' (-L / 2) y) *
              u (boxPoint b3 d' (-L / 2) y) d') = 0 := by
      intro d' hd'
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      have h1 : u (boxPoint b3 d' (L / 2) y) d' = 0 := by simp [u, b3, hd']
      have h2 : u (boxPoint b3 d' (-L / 2) y) d' = 0 := by simp [u, b3, hd']
      rw [h1, h2]; ring
    rw [Finset.sum_eq_single d (fun d' _ hd' => hsingle d' hd')
      (fun h => absurd (Finset.mem_univ d) h)]
    have hu_d : ∀ x : R3, u x d = φ x := fun x => by simp [u, b3]
    simp_rw [hu_d, navierNormalStress]
    have hc_face1 : Continuous (fun y : Fin 2 → ℝ =>
        φ (boxPoint b3 d (L / 2) y) * dirDerivR b3 d (fun z => w z d) (boxPoint b3 d (L / 2) y) -
        φ (boxPoint b3 d (-L / 2) y) *
          dirDerivR b3 d (fun z => w z d) (boxPoint b3 d (-L / 2) y)) :=
      ((hφ_cd.continuous.comp (continuous_boxPoint b3 d (L / 2))).mul
        ((continuous_dirDerivR b3 d (hw1 d)).comp (continuous_boxPoint b3 d (L / 2)))).sub
      ((hφ_cd.continuous.comp (continuous_boxPoint b3 d (-L / 2))).mul
        ((continuous_dirDerivR b3 d (hw1 d)).comp (continuous_boxPoint b3 d (-L / 2))))
    have hc_face2 : Continuous (fun y : Fin 2 → ℝ =>
        φ (boxPoint b3 d (L / 2) y) *
          (∑ j : Fin 3, dirDerivR b3 j (fun z => w z j) (boxPoint b3 d (L / 2) y)) -
        φ (boxPoint b3 d (-L / 2) y) *
          (∑ j : Fin 3, dirDerivR b3 j (fun z => w z j) (boxPoint b3 d (-L / 2) y))) :=
      ((hφ_cd.continuous.comp (continuous_boxPoint b3 d (L / 2))).mul
        ((hdiv_w_cd1.continuous).comp (continuous_boxPoint b3 d (L / 2)))).sub
      ((hφ_cd.continuous.comp (continuous_boxPoint b3 d (-L / 2))).mul
        ((hdiv_w_cd1.continuous).comp (continuous_boxPoint b3 d (-L / 2))))
    have hint_c : ∀ {g : (Fin 2 → ℝ) → ℝ}, Continuous g →
        IntegrableOn g (boxCube 2 L) volume := fun {g} hg => by
      have hcb : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      exact (hg.continuousOn.integrableOn_compact hcb).mono_set fun y hy i hi =>
        Set.Ioc_subset_Icc_self (hy i hi)
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add ((hint_c hc_face1).const_mul _) ((hint_c hc_face2).const_mul _)]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => by ring
  -- Combine bulk integrals into `∫ φ * navierLameOp lam mu ω w x d`:
  have hbulk_eq :
      -(mu * ∑ i : Fin 3, (∫ x in boxSetND b3 L,
          φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x)) -
      (lam + mu) * (∑ j : Fin 3, (∫ x in boxSetND b3 L,
          φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x)) -
      ω ^ 2 * (∫ x in boxSetND b3 L, ⟪u x, w x⟫_ℝ) =
      ∫ x in boxSetND b3 L, φ x * navierLameOp lam mu ω w x d := by
    have huw : ∀ x : R3, ⟪u x, w x⟫_ℝ = φ x * w x d := fun x => by
      dsimp only [u]; rw [real_inner_smul_left, sl_inner_b3]
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => huw x]
    have hci1 : ∀ i : Fin 3, IntegrableOn (fun x =>
        φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x) (boxSetND b3 L) volume := fun i =>
      integrableOn_boxSetND_of_continuousR b3 L
        (hφ_cd.continuous.mul (continuous_dirDerivR b3 i (hdw_cd1 i d)))
    have hci2 : ∀ j : Fin 3, IntegrableOn (fun x =>
        φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x) (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuousR b3 L
        (hφ_cd.continuous.mul (continuous_dirDerivR b3 d (hdw_cd1 j j)))
    have hci3 : IntegrableOn (fun x => φ x * w x d) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (hφ_cd.continuous.mul (hw1 d).continuous)
    have hintA : IntegrableOn (fun x =>
        -(mu * ∑ i : Fin 3, φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x))
        (boxSetND b3 L) volume :=
      ((integrable_finset_sum_loc _ fun i _ => hci1 i).const_mul mu).neg
    have hintB : IntegrableOn (fun x =>
        (lam + mu) * ∑ j : Fin 3, φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x)
        (boxSetND b3 L) volume :=
      (integrable_finset_sum_loc _ fun j _ => hci2 j).const_mul (lam + mu)
    have hintAB : IntegrableOn (fun x =>
        -(mu * ∑ i : Fin 3, φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x) -
        (lam + mu) * ∑ j : Fin 3, φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x)
        (boxSetND b3 L) volume := hintA.sub hintB
    have hintC : IntegrableOn (fun x => ω ^ 2 * (φ x * w x d)) (boxSetND b3 L) volume :=
      hci3.const_mul (ω ^ 2)
    symm
    calc ∫ x in boxSetND b3 L, φ x * navierLameOp lam mu ω w x d
        = ∫ x in boxSetND b3 L,
            ((-(mu * ∑ i : Fin 3, φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x) -
              (lam + mu) * ∑ j : Fin 3,
                φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x) -
              ω ^ 2 * (φ x * w x d)) :=
          MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
            simp only [navierLameOp, PiLp.toLp_apply, ← Finset.mul_sum]
            ring
      _ = (∫ x in boxSetND b3 L,
            (-(mu * ∑ i : Fin 3, φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x) -
              (lam + mu) * ∑ j : Fin 3,
                φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x)) -
          (∫ x in boxSetND b3 L, ω ^ 2 * (φ x * w x d)) :=
          MeasureTheory.integral_sub hintAB hintC
      _ = ((∫ x in boxSetND b3 L,
              -(mu * ∑ i : Fin 3, φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x)) -
            (∫ x in boxSetND b3 L,
              (lam + mu) * ∑ j : Fin 3,
                φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x)) -
          (∫ x in boxSetND b3 L, ω ^ 2 * (φ x * w x d)) := by
          rw [MeasureTheory.integral_sub hintA hintB]
      _ = -(mu * ∑ i : Fin 3, (∫ x in boxSetND b3 L,
              φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x)) -
          (lam + mu) * (∑ j : Fin 3, (∫ x in boxSetND b3 L,
              φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x)) -
          ω ^ 2 * (∫ x in boxSetND b3 L, φ x * w x d) := by
          rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            sl_integral_finset_sum _ (fun i _ => hci1 i),
            sl_integral_finset_sum _ (fun j _ => hci2 j)]
  rw [hbdry_eq]
  have hsum_neg1 : ∑ i : Fin 3, -(∫ x in boxSetND b3 L,
      φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x) =
      -(∑ i : Fin 3, ∫ x in boxSetND b3 L,
        φ x * dirDerivR b3 i (dirDerivR b3 i (fun y => w y d)) x) := by
    rw [Finset.sum_neg_distrib]
  have hsum_neg2 : ∑ i : Fin 3, -(∫ x in boxSetND b3 L,
      φ x * dirDerivR b3 d (dirDerivR b3 i (fun y => w y i)) x) =
      -(∑ i : Fin 3, ∫ x in boxSetND b3 L,
        φ x * dirDerivR b3 d (dirDerivR b3 i (fun y => w y i)) x) := by
    rw [Finset.sum_neg_distrib]
  have hsum_div : ∫ x in boxSetND b3 L,
      φ x * ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x =
      ∑ j : Fin 3, ∫ x in boxSetND b3 L,
        φ x * dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x := by
    simp_rw [Finset.mul_sum]
    exact sl_integral_finset_sum _ fun j _ =>
      integrableOn_boxSetND_of_continuousR b3 L
        (hφ_cd.continuous.mul (continuous_dirDerivR b3 d (hdw_cd1 j j)))
  rw [hsum_neg1, hsum_neg2, hsum_div]
  linarith [hbulk_eq]

/-- Vanishing of the derivative of `neuCos1D L k` at the endpoints `±L/2`. -/
lemma deriv_neuCos1D_endpoints {L : ℝ} (hL : 0 < L) (k : ℕ) :
    deriv (neuCos1D L k) (L / 2) = 0 ∧ deriv (neuCos1D L k) (-L / 2) = 0 := by
  cases k with
  | zero => simp [deriv_neuCos1D_zero]
  | succ m =>
    rw [deriv_neuCos1D_succ, deriv_neuCos1D_succ]
    have h1 := dirSine1D_endpoints hL m
    rw [h1.1, h1.2]; simp

/-- Every basis mode `navierMode L d' n' • b3 d'` has identically zero physical normal Cauchy stress
`σ_{dd}` on ALL 6 faces of `∂Q_L`! -/
lemma navierNormalStress_navierBasis_zero {L : ℝ} (hL : 0 < L) (lam mu : ℝ)
    (d d' : Fin 3) (n' : Fin 3 → ℕ) (y : Fin 2 → ℝ) :
    navierNormalStress lam mu (fun x => navierMode L d' n' x • b3 d') d
        (boxPoint b3 d (L / 2) y) = 0 ∧
    navierNormalStress lam mu (fun x => navierMode L d' n' x • b3 d') d
        (boxPoint b3 d (-L / 2) y) = 0 := by
  let w : R3 → R3 := fun x => navierMode L d' n' x • b3 d'
  have hw_coord : ∀ j : Fin 3, (fun x => w x j) = if j = d' then navierMode L d' n' else 0 :=
    fun j => by
      ext x; by_cases h : j = d'
      · subst h; simp [w, b3]
      · simp [w, b3, h]
  have hdw : ∀ (j : Fin 3) (x : R3),
      dirDerivR b3 j (fun z => w z j) x =
        if j = d' then dirDerivR b3 d' (navierMode L d' n') x else 0 :=
    fun j x => by
      rw [hw_coord j]
      by_cases h : j = d'
      · subst h; simp
      · simp [h, dirDerivR]
  have hstress : ∀ x : R3,
      navierNormalStress lam mu w d x =
        (if d = d' then 2 * mu + lam else lam) *
          dirDerivR b3 d' (navierMode L d' n') x := fun x => by
    unfold navierNormalStress
    simp_rw [hdw, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  have hcoord_same : ∀ s : ℝ, boxPoint b3 d s y d = s := fun s => by
    have h1 := boxPoint_inner_same b3 d s y
    rwa [sl_inner_b3] at h1
  have hdz : ∀ s : ℝ, (s = L / 2 ∨ s = -L / 2) →
      dirDerivR b3 d' (navierMode L d' n') (boxPoint b3 d s y) = 0 := fun s hs => by
    unfold navierMode
    rw [dirDerivR_mixBasis3D]
    by_cases hdd : d = d'
    · subst hdd
      have huc : navierUseCos d d = true := by simp [navierUseCos]
      rw [huc, hcoord_same]
      have hm : mixBasis1D L true (n' d) = neuCos1D L (n' d) := funext fun _ => rfl
      rw [hm]
      have hde := deriv_neuCos1D_endpoints hL (n' d)
      rcases hs with rfl | rfl
      · rw [hde.1, zero_mul]
      · rw [hde.2, zero_mul]
    · refine mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hdd, Finset.mem_univ d⟩) ?_)
      have hfalse : navierUseCos d' d = false := by simp [navierUseCos, hdd]
      rw [hfalse, hcoord_same]
      have hm : mixBasis1D L false (n' d) = dirSine1D L (n' d) := funext fun _ => rfl
      rw [hm]
      have hse := dirSine1D_endpoints hL (n' d)
      rcases hs with rfl | rfl
      · exact hse.2
      · exact hse.1
  constructor
  · rw [hstress, hdz (L / 2) (Or.inl rfl), mul_zero]
  · rw [hstress, hdz (-L / 2) (Or.inr rfl), mul_zero]

/-- Bulk index helper: shifts coordinate `d` of `m : Fin 3 → ℕ` up by 1 (`m d + 1`). -/
def bulkIdx (d : Fin 3) (m : Fin 3 → ℕ) : Fin 3 → ℕ :=
  Function.update m d (m d + 1)

/-- Second derivative identity for `mixBasis1D L isCos k`. -/
lemma deriv_deriv_mixBasis1D {L : ℝ} (_hL : 0 < L) (isCos : Bool) (k : ℕ) (t : ℝ) :
    deriv (deriv (mixBasis1D L isCos k)) t =
      -(Real.pi * (if isCos then (k : ℝ) else (k : ℝ) + 1) / L) ^ 2 * mixBasis1D L isCos k t := by
  cases isCos with
  | false =>
    have h0 : mixBasis1D L false k = dirSine1D L k := funext fun _ => rfl
    have h1 : deriv (mixBasis1D L false k) =
        fun s => (Real.pi * ((k : ℝ) + 1) / L) * neuCos1D L (k + 1) s := funext fun s => by
      rw [h0, deriv_dirSine1D]
    rw [h1, deriv_const_mul _ ((neuCos1D_contDiff L (k + 1)).differentiable (by simp) t),
      deriv_neuCos1D_succ]
    simp only [Bool.false_eq_true, ↓reduceIte, mixBasis1D]; ring
  | true =>
    cases k with
    | zero =>
      have h0 : mixBasis1D L true 0 = neuCos1D L 0 := funext fun _ => rfl
      have h1 : deriv (mixBasis1D L true 0) = fun _ => 0 := funext fun s => by
        rw [h0, deriv_neuCos1D_zero]
      rw [h1]; simp
    | succ m =>
      have h0 : mixBasis1D L true (m + 1) = neuCos1D L (m + 1) := funext fun _ => rfl
      have h1 : deriv (mixBasis1D L true (m + 1)) =
          fun s => -(Real.pi * ((m : ℝ) + 1) / L) * dirSine1D L m s := funext fun s => by
        rw [h0, deriv_neuCos1D_succ]
      rw [h1, deriv_const_mul _ ((dirSine1D_contDiff L m).differentiable (by simp) t),
        deriv_dirSine1D]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, mixBasis1D]; ring

/-- Laplacian eigenvalue identity for `mixBasis3D`. -/
lemma laplacian_mixBasis3D {L : ℝ} (hL : 0 < L) (useCos : Fin 3 → Bool) (n : Fin 3 → ℕ) (x : R3) :
    ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (mixBasis3D L useCos n)) x =
      -mixBasisEig3D L useCos n * mixBasis3D L useCos n x := by
  have hj : ∀ j : Fin 3,
      dirDerivR b3 j (dirDerivR b3 j (mixBasis3D L useCos n)) x =
        -(Real.pi * (if useCos j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2 *
          mixBasis3D L useCos n x := fun j => by
    have hfn : dirDerivR b3 j (mixBasis3D L useCos n) =
        fun y => deriv (mixBasis1D L (useCos j) (n j)) (y j) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (y i) :=
      funext fun y => dirDerivR_mixBasis3D L useCos n j y
    rw [hfn]
    -- Compute `dirDerivR b3 j` along `t ↦ x + t • b3 j`:
    have hd1 : HasDerivAt (fun t : ℝ =>
        deriv (mixBasis1D L (useCos j) (n j)) (x j + t) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (x i))
        (deriv (deriv (mixBasis1D L (useCos j) (n j))) (x j) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (x i)) 0 := by
      have hcd1 : DifferentiableAt ℝ (deriv (mixBasis1D L (useCos j) (n j))) (x j) := by
        cases huc : useCos j with
        | false =>
          have h0 : mixBasis1D L false (n j) = dirSine1D L (n j) := funext fun _ => rfl
          have h1 : deriv (mixBasis1D L false (n j)) =
              fun s => (Real.pi * ((n j : ℝ) + 1) / L) * neuCos1D L (n j + 1) s :=
            funext fun s => by rw [h0, deriv_dirSine1D]
          rw [h1]
          exact ((neuCos1D_contDiff L (n j + 1)).differentiable (by simp) _).const_mul _
        | true =>
          cases hk : n j with
          | zero =>
            have h0 : mixBasis1D L true 0 = neuCos1D L 0 := funext fun _ => rfl
            have h1 : deriv (mixBasis1D L true 0) = fun _ => 0 :=
              funext fun s => by rw [h0, deriv_neuCos1D_zero]
            rw [h1]; exact differentiableAt_const _
          | succ m =>
            have h0 : mixBasis1D L true (m + 1) = neuCos1D L (m + 1) := funext fun _ => rfl
            have h1 : deriv (mixBasis1D L true (m + 1)) =
                fun s => -(Real.pi * ((m : ℝ) + 1) / L) * dirSine1D L m s :=
              funext fun s => by rw [h0, deriv_neuCos1D_succ]
            rw [h1]
            exact ((dirSine1D_contDiff L m).differentiable (by simp) _).const_mul _
      have ha : HasDerivAt (fun t : ℝ => x j + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
      have hcd1' : HasDerivAt (deriv (mixBasis1D L (useCos j) (n j)))
          (deriv (deriv (mixBasis1D L (useCos j) (n j))) (x j)) (x j + 0) := by
        simpa using hcd1.hasDerivAt
      simpa using (hcd1'.comp (0 : ℝ) ha).mul_const _
    have hcurve : (fun t : ℝ =>
        deriv (mixBasis1D L (useCos j) (n j)) ((x + t • b3 j) j) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) ((x + t • b3 j) i)) =
        fun t : ℝ => deriv (mixBasis1D L (useCos j) (n j)) (x j + t) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (x i) := by
      ext t
      have hjj : (x + t • b3 j) j = x j + t := by simp [b3]
      rw [hjj]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hii : (x + t • b3 j) i = x i := by simp [b3, hij]
      rw [hii]
    have hdiff_at : DifferentiableAt ℝ (fun y : R3 =>
        deriv (mixBasis1D L (useCos j) (n j)) (y j) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (y i)) x := by
      rw [← hfn]
      unfold dirDerivR
      exact ((ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
        ((mixBasis3D_contDiff L useCos n).fderiv_right (m := 1) (by simp))).differentiable
        (by simp) x
    have hlin : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) (0 : ℝ) := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
      simpa using h1
    have hdiff_at0 : HasFDerivAt (fun y : R3 =>
        deriv (mixBasis1D L (useCos j) (n j)) (y j) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (y i))
        (fderiv ℝ (fun y : R3 =>
          deriv (mixBasis1D L (useCos j) (n j)) (y j) *
            ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (y i)) x)
        (x + (0 : ℝ) • b3 j) := by
      simpa using hdiff_at.hasFDerivAt
    have hdir := hdiff_at0.comp_hasDerivAt (0 : ℝ) hlin
    change HasDerivAt (fun t : ℝ =>
        deriv (mixBasis1D L (useCos j) (n j)) ((x + t • b3 j) j) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) ((x + t • b3 j) i)) _ 0 at hdir
    rw [hcurve] at hdir
    have heq := hdir.unique hd1
    have hdir_val : (fderiv ℝ (fun y : R3 =>
        deriv (mixBasis1D L (useCos j) (n j)) (y j) *
          ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (y i)) x) (b3 j) =
        dirDerivR b3 j (fun y : R3 =>
          deriv (mixBasis1D L (useCos j) (n j)) (y j) *
            ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (y i)) x := rfl
    rw [← hdir_val]
    -- `heq` already has `(fderiv ...) (b3 j) = ...`
    rw [heq, deriv_deriv_mixBasis1D hL]
    unfold mixBasis3D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; ring
  simp_rw [hj, ← Finset.sum_mul, Finset.sum_neg_distrib]
  unfold mixBasisEig3D; ring

/-- Classical Navier–Lamé action on a face mode (`n' d' = 0`): pure divergence-free S-wave! -/
lemma navierLameOp_navierBasis_face {L : ℝ} (hL : 0 < L) (lam mu ω : ℝ)
    (d' : Fin 3) (n' : Fin 3 → ℕ) (h0 : n' d' = 0) (x : R3) :
    navierLameOp lam mu ω (fun y => navierMode L d' n' y • b3 d') x =
      (mu * mixBasisEig3D L (navierUseCos d') n' - ω ^ 2) • (navierMode L d' n' x • b3 d') := by
  let w : R3 → R3 := fun y => navierMode L d' n' y • b3 d'
  have hw_coord : ∀ j : Fin 3, (fun y => w y j) = if j = d' then navierMode L d' n' else 0 :=
    fun j => by ext y; by_cases h : j = d' <;> simp [w, b3, h]
  have hdiv_zero : ∀ j : Fin 3, dirDerivR b3 j (fun y => w y j) = 0 := fun j => by
    ext y
    rw [hw_coord j]
    by_cases h : j = d'
    · subst h; simp only [↓reduceIte]
      unfold navierMode
      rw [dirDerivR_mixBasis3D]
      have huc : navierUseCos j j = true := by simp [navierUseCos]
      rw [huc, h0]
      have hm0 : mixBasis1D L true 0 = neuCos1D L 0 := funext fun _ => rfl
      rw [hm0, deriv_neuCos1D_zero, zero_mul]; rfl
    · simp [h, dirDerivR]
  ext d
  have hdiv2 : ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hdiv_zero j]; simp [dirDerivR]
  change -mu * (∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => w y d)) x) -
      (lam + mu) * (∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x) -
      ω ^ 2 * w x d =
      (mu * mixBasisEig3D L (navierUseCos d') n' - ω ^ 2) * w x d
  have hwx : w x d = if d = d' then navierMode L d' n' x else 0 := by
    have h1 := congrFun (hw_coord d) x
    by_cases h : d = d'
    · simp only [h, ↓reduceIte] at h1 ⊢; exact h1
    · simp only [h, ↓reduceIte, Pi.zero_apply] at h1 ⊢; exact h1
  rw [hdiv2, mul_zero, sub_zero, hw_coord d, hwx]
  by_cases hdd : d = d'
  · subst hdd
    simp only [↓reduceIte]
    change -mu * (∑ j : Fin 3,
        dirDerivR b3 j (dirDerivR b3 j (mixBasis3D L (navierUseCos d) n')) x) -
        ω ^ 2 * navierMode L d n' x = _
    rw [laplacian_mixBasis3D hL]; unfold navierMode; ring
  · simp only [hdd, ↓reduceIte, mul_zero, sub_zero]
    have hz : ∀ j : Fin 3, dirDerivR b3 j (0 : R3 → ℝ) = 0 := fun j =>
      funext fun _ => by simp [dirDerivR]
    simp [hz, dirDerivR]

/-- Classical Navier–Lamé action on a bulk mode `bulkIdx d' m`: exact `3×3` `navierMat3` block! -/
lemma navierLameOp_navierBasis_bulk {L : ℝ} (hL : 0 < L) (lam mu ω : ℝ)
    (d' d : Fin 3) (m : Fin 3 → ℕ) (x : R3) :
    navierLameOp lam mu ω (fun y => navierMode L d' (bulkIdx d' m) y • b3 d') x d =
      (navierMat3 L lam mu ω m (b3 d')) d * navierMode L d (bulkIdx d m) x := by
  let w : R3 → R3 := fun y => navierMode L d' (bulkIdx d' m) y • b3 d'
  have hw_coord : ∀ j : Fin 3, (fun y => w y j) =
      if j = d' then navierMode L d' (bulkIdx d' m) else 0 := fun j => by
    ext y; by_cases h : j = d' <;> simp [w, b3, h]
  -- Divergence of `w` is `-navierWaveVec L m d' * dirSine3D L m`:
  have hdiv_w : dirDerivR b3 d' (navierMode L d' (bulkIdx d' m)) =
      fun y => -navierWaveVec L m d' * dirSine3D L m y := funext fun y => by
    unfold navierMode
    rw [dirDerivR_mixBasis3D]
    have hrest : ∏ i ∈ Finset.univ.erase d',
        mixBasis1D L (navierUseCos d' i) (bulkIdx d' m i) (y i) =
        ∏ i ∈ Finset.univ.erase d', dirSine1D L (m i) (y i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ d' := (Finset.mem_erase.mp hi).1
      simp [navierUseCos, bulkIdx, hne, mixBasis1D]
    rw [hrest]
    have hself : navierUseCos d' d' = true := by simp [navierUseCos]
    have hidx : bulkIdx d' m d' = m d' + 1 := by simp [bulkIdx]
    rw [hself, hidx]
    have hm1 : mixBasis1D L true (m d' + 1) = neuCos1D L (m d' + 1) := funext fun _ => rfl
    rw [hm1, deriv_neuCos1D_succ]
    have hprod : dirSine1D L (m d') (y d') *
        ∏ i ∈ Finset.univ.erase d', dirSine1D L (m i) (y i) = dirSine3D L m y := by
      rw [Finset.mul_prod_erase Finset.univ (fun i => dirSine1D L (m i) (y i))
        (Finset.mem_univ d'), Fin.prod_univ_three]
      rfl
    have hmul : -(Real.pi * ((m d' : ℝ) + 1) / L) * dirSine1D L (m d') (y d') *
        ∏ i ∈ Finset.univ.erase d', dirSine1D L (m i) (y i) =
        -(Real.pi * ((m d' : ℝ) + 1) / L) *
          (dirSine1D L (m d') (y d') * ∏ i ∈ Finset.univ.erase d', dirSine1D L (m i) (y i)) := by
      ring
    rw [hmul, hprod]; rfl
  -- `dirDerivR b3 d (dirSine3D L m) y = navierWaveVec L m d * navierMode L d (bulkIdx d m) y`:
  have hdsine : dirDerivR b3 d (dirSine3D L m) x =
      navierWaveVec L m d * navierMode L d (bulkIdx d m) x := by
    have hds_eq : dirSine3D L m = mixBasis3D L (fun _ => false) m :=
      funext fun y => by unfold dirSine3D mixBasis3D; rw [Fin.prod_univ_three]; rfl
    rw [hds_eq, dirDerivR_mixBasis3D]
    have hms : mixBasis1D L false (m d) = dirSine1D L (m d) := funext fun _ => rfl
    rw [hms, deriv_dirSine1D]
    have hrest0 : ∏ i ∈ Finset.univ.erase d, mixBasis1D L false (m i) (x i) =
        ∏ i ∈ Finset.univ.erase d, dirSine1D L (m i) (x i) :=
      Finset.prod_congr rfl fun i _ => rfl
    rw [hrest0]
    unfold navierMode mixBasis3D navierWaveVec
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
    have hself : mixBasis1D L (navierUseCos d d) (bulkIdx d m d) (x d) =
        neuCos1D L (m d + 1) (x d) := by simp [navierUseCos, bulkIdx, mixBasis1D]
    have hrest : ∏ i ∈ Finset.univ.erase d,
        mixBasis1D L (navierUseCos d i) (bulkIdx d m i) (x i) =
        ∏ i ∈ Finset.univ.erase d, dirSine1D L (m i) (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ d := (Finset.mem_erase.mp hi).1
      simp [navierUseCos, bulkIdx, hne, mixBasis1D]
    rw [hself, hrest]; change _ = (Real.pi * ((m d : ℝ) + 1) / L) * _; ring
  -- Now evaluate `navierLameOp` at coordinate `d`:
  have hdiv_sum : ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x =
      -(navierWaveVec L m d' * navierWaveVec L m d) * navierMode L d (bulkIdx d m) x := by
    have hterm : ∀ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x =
        if j = d' then -(navierWaveVec L m d' * navierWaveVec L m d) *
          navierMode L d (bulkIdx d m) x else 0 := fun j => by
      rw [hw_coord j]
      by_cases hjd : j = d'
      · subst hjd
        simp only [↓reduceIte, hdiv_w]
        have hconst : dirDerivR b3 d (fun y => -navierWaveVec L m j * dirSine3D L m y) x =
            -navierWaveVec L m j * dirDerivR b3 d (dirSine3D L m) x := by
          unfold dirDerivR
          rw [fderiv_const_mul ((dirSine3D_contDiff L m).differentiable (by simp) x)]
          simp
        rw [hconst, hdsine]; ring
      · simp only [hjd, ↓reduceIte]
        have hz : dirDerivR b3 j (0 : R3 → ℝ) = 0 := funext fun _ => by simp [dirDerivR]
        rw [hz]; simp [dirDerivR]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have heig : mixBasisEig3D L (navierUseCos d) (bulkIdx d m) = ‖navierWaveVec L m‖ ^ 2 := by
    rw [navierWaveVec_norm_sq]
    unfold mixBasisEig3D dirEig3D
    rw [Fin.sum_univ_three]
    match d with
    | 0 => simp [navierUseCos, bulkIdx]; ring
    | 1 => simp [navierUseCos, bulkIdx]; ring
    | 2 => simp [navierUseCos, bulkIdx]; ring
  have hmat_d : (navierMat3 L lam mu ω m (b3 d')) d =
      (if d = d' then mu * ‖navierWaveVec L m‖ ^ 2 - ω ^ 2 else 0) +
      (lam + mu) * navierWaveVec L m d' * navierWaveVec L m d := by
    unfold navierMat3
    have hkv : ⟪navierWaveVec L m, b3 d'⟫_ℝ = navierWaveVec L m d' := by
      rw [real_inner_comm, sl_inner_b3]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hkv]
    by_cases hdd : d = d'
    · subst hdd
      have hb : b3 d d = 1 := by simp [b3]
      simp only [↓reduceIte, hb, navierWaveVec_norm_sq]; ring
    · have hb : b3 d' d = 0 := by simp [b3, hdd]
      simp only [hdd, ↓reduceIte, hb]; ring
  have hwx : w x d = if d = d' then navierMode L d' (bulkIdx d' m) x else 0 := by
    have h1 := congrFun (hw_coord d) x
    by_cases h : d = d'
    · simp only [h, ↓reduceIte] at h1 ⊢; exact h1
    · simp only [h, ↓reduceIte, Pi.zero_apply] at h1 ⊢; exact h1
  change -mu * (∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => w y d)) x) -
      (lam + mu) * (∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x) -
      ω ^ 2 * w x d = _
  rw [hdiv_sum, hmat_d, hw_coord d, hwx]
  by_cases hdd : d = d'
  · subst hdd
    simp only [↓reduceIte]
    unfold navierMode
    rw [laplacian_mixBasis3D hL, heig]; ring
  · simp only [hdd, ↓reduceIte, mul_zero, sub_zero, zero_add]
    have hz : ∀ j : Fin 3, dirDerivR b3 j (0 : R3 → ℝ) = 0 := fun j =>
      funext fun _ => by simp [dirDerivR]
    have hsum0 : ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (0 : R3 → ℝ)) x = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hz j, hz j]; rfl
    rw [hsum0]; ring

/-- **Exact Physical Cauchy-Stress Green's Identity for `navierGreenH1`:**
for every continuous `f : R3 → R3` and every `C²` vector field `w : R3 → R3`,
$$a_{\lambda,\mu}(G_{\lambda,\mu,\omega} f, w) - \omega^2 \langle G_{\lambda,\mu,\omega} f, w\rangle
  = \int_{Q_L} \langle G_{\lambda,\mu,\omega} f(x), L_{\lambda,\mu,\omega} w(x)\rangle\, dx
    + \int_{\partial Q_L} \sigma_{\nu\nu}(w)\, (G_{\lambda,\mu,\omega} f)_\nu\, dS.$$ -/
theorem navierCauchyBilinH1_navierGreenH1_eq {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f : R3 → R3} (hf : Continuous f)
    {w : R3 → R3} (hw2 : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => w x j)) :
    navierCauchyBilinH1 L lam mu (navierGreenH1 hL lam mu ω f)
        (embH1Vec L hL w (fun j => (hw2 j).of_le (by norm_num))) -
      ω ^ 2 * navierL2InnerH1 L (navierGreenH1 hL lam mu ω f)
        (embH1Vec L hL w (fun j => (hw2 j).of_le (by norm_num))) =
      (∫ x in boxSetND b3 L, ⟪navierGreenC L lam mu ω f x, navierLameOp lam mu ω w x⟫_ℝ) +
      navierNormalTractionPairing L lam mu w (navierGreenC L lam mu ω f) := by
  have hw1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => w x j) := fun j => (hw2 j).of_le (by norm_num)
  let wH1 : H1Box3Vec L := embH1Vec L hL w hw1
  -- Decompose `navierGreenH1` as sum over `d : Fin 3` of its `d`-th component series:
  let compVec (d : Fin 3) : H1Box3Vec L :=
    fun j => if j = d then navierGreenH1 hL lam mu ω f d else 0
  have hsum_comp : navierGreenH1 hL lam mu ω f = ∑ d : Fin 3, compVec d := by
    ext d; simp [compVec]
  -- Continuity of `navierLameOp` and `navierNormalStress` for uniform-limit passage:
  have hdw_cd1 : ∀ i j : Fin 3, ContDiff ℝ 1 (dirDerivR b3 i (fun y => w y j)) := fun i j => by
    unfold dirDerivR
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 i)).contDiff.comp ((hw2 j).fderiv_right (by norm_num))
  have hlame_cont : ∀ d : Fin 3, Continuous (fun x => navierLameOp lam mu ω w x d) := fun d => by
    simp only [navierLameOp, PiLp.toLp_apply]
    exact ((continuous_const.mul (sl_cont_finset_sum _ fun j _ =>
        continuous_dirDerivR b3 j (hdw_cd1 j d))).sub
      (continuous_const.mul (sl_cont_finset_sum _ fun j _ =>
        continuous_dirDerivR b3 d (hdw_cd1 j j)))).sub
      (continuous_const.mul (hw1 d).continuous)
  have hstress_cont : ∀ d : Fin 3, Continuous (navierNormalStress lam mu w d) := fun d =>
    (continuous_const.mul (continuous_dirDerivR b3 d (hw1 d))).add
      (continuous_const.mul (sl_cont_finset_sum _ fun j _ => continuous_dirDerivR b3 j (hw1 j)))
  -- Prove the componentwise Green identity for each `d : Fin 3` by passing finite sums to limit:
  have hcomp_eq : ∀ d : Fin 3,
      navierCauchyBilinH1 L lam mu (compVec d) wH1 - ω ^ 2 * navierL2InnerH1 L (compVec d) wH1 =
      (∫ x in boxSetND b3 L, navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d) +
      ∫ y in boxCube 2 L,
        (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
            navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d -
         navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
            navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d) := fun d => by
    let embD : H1Box3 L →L[ℝ] H1Box3Vec L :=
      ContinuousLinearMap.pi fun j =>
        if h : j = d then ContinuousLinearMap.id ℝ (H1Box3 L) else 0
    have hembD_apply : ∀ u : H1Box3 L, embD u = fun j => if j = d then u else 0 := fun u => by
      ext j; by_cases h : j = d <;> simp [embD, h]
    have hhs_vec : HasSum (fun n : Fin 3 → ℕ =>
        navierGreenCoeff L lam mu ω f d n • navierBasisVecH1 hL d n) (compVec d) := by
      have h1 := (hasSum_navierGreenH1 hL hg hf d).map embD embD.continuous
      have hterm : ∀ n : Fin 3 → ℕ,
          (embD ∘ fun n => navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n) n =
            navierGreenCoeff L lam mu ω f d n • navierBasisVecH1 hL d n := fun n => by
        change embD (navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n) = _
        rw [hembD_apply]; funext j; by_cases h : j = d <;> simp [navierBasisVecH1, h]
      have h2 := h1.congr_fun fun n => (hterm n).symm
      simpa [hembD_apply, compVec] using h2
    -- LHS converges along finite partial sums `s : Finset (Fin 3 → ℕ)`:
    let lhsFn : H1Box3Vec L → ℝ := fun u =>
      navierCauchyBilinH1 L lam mu u wH1 - ω ^ 2 * navierL2InnerH1 L u wH1
    have hlhs_cont : Continuous lhsFn :=
      (continuous_navierCauchyBilinH1_left L lam mu wH1).sub
        (continuous_const.mul (continuous_navierL2InnerH1_left L wH1))
    have ht_lhs : Tendsto (fun s : Finset (Fin 3 → ℕ) =>
        lhsFn (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n • navierBasisVecH1 hL d n))
        atTop (𝓝 (lhsFn (compVec d))) :=
      (hlhs_cont.tendsto _).comp hhs_vec
    -- Finite partial sum identity via `navierCauchyBilinH1_navierBasisVecH1_eq`:
    have hpart_id : ∀ s : Finset (Fin 3 → ℕ),
        lhsFn (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n • navierBasisVecH1 hL d n) =
        (∫ x in boxSetND b3 L,
          (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
            navierLameOp lam mu ω w x d) +
        ∫ y in boxCube 2 L,
          (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
              (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                navierMode L d n (boxPoint b3 d (L / 2) y)) -
           navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
              (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                navierMode L d n (boxPoint b3 d (-L / 2) y))) := fun s => by
      have hlin_sum : ∀ t : Finset (Fin 3 → ℕ),
          lhsFn (∑ n ∈ t, navierGreenCoeff L lam mu ω f d n • navierBasisVecH1 hL d n) =
          ∑ n ∈ t, navierGreenCoeff L lam mu ω f d n * lhsFn (navierBasisVecH1 hL d n) :=
        fun t => by
        induction t using Finset.induction with
        | empty => simp [lhsFn, navierCauchyBilinH1_zero_left, navierL2InnerH1_zero_left]
        | insert a t' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          simp only [lhsFn, navierCauchyBilinH1_add_left, navierCauchyBilinH1_smul_left,
            navierL2InnerH1_add_left, navierL2InnerH1_smul_left]; ring
      rw [hlin_sum s]
      have hterm_id : ∀ n : Fin 3 → ℕ,
          navierGreenCoeff L lam mu ω f d n * lhsFn (navierBasisVecH1 hL d n) =
          (∫ x in boxSetND b3 L,
            (navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
              navierLameOp lam mu ω w x d) +
          (∫ y in boxCube 2 L,
            (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                (navierGreenCoeff L lam mu ω f d n * navierMode L d n (boxPoint b3 d (L / 2) y)) -
             navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                (navierGreenCoeff L lam mu ω f d n *
                  navierMode L d n (boxPoint b3 d (-L / 2) y)))) :=
        fun n => by
          dsimp only [lhsFn, wH1]
          rw [navierCauchyBilinH1_navierBasisVecH1_eq hL lam mu ω d n hw2]
          have hpair : navierNormalTractionPairing L lam mu w (fun x => navierMode L d n x • b3 d) =
              ∫ y in boxCube 2 L,
                (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                    navierMode L d n (boxPoint b3 d (L / 2) y) -
                 navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                    navierMode L d n (boxPoint b3 d (-L / 2) y)) := by
            unfold navierNormalTractionPairing
            rw [Finset.sum_eq_single d (fun d' _ hd' =>
              MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => by simp [b3, hd'])
              (fun h => absurd (Finset.mem_univ d) h)]
            refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => by
              simp [b3]
          rw [hpair, mul_add,
            ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
          congr 1
          · refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
              ring
          · refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => by
              ring
      simp_rw [hterm_id, Finset.sum_add_distrib]
      have hint_b : ∀ n : Fin 3 → ℕ, IntegrableOn (fun x =>
          (navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
            navierLameOp lam mu ω w x d) (boxSetND b3 L) volume := fun n =>
        integrableOn_boxSetND_of_continuousR b3 L
          ((continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous).mul
            (hlame_cont d))
      have hint_f : ∀ n : Fin 3 → ℕ, IntegrableOn (fun y : Fin 2 → ℝ =>
          navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
            (navierGreenCoeff L lam mu ω f d n * navierMode L d n (boxPoint b3 d (L / 2) y)) -
          navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
            (navierGreenCoeff L lam mu ω f d n * navierMode L d n (boxPoint b3 d (-L / 2) y)))
          (boxCube 2 L) volume := fun n => by
        have hcb : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hct : Continuous (fun y : Fin 2 → ℝ =>
            navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
              (navierGreenCoeff L lam mu ω f d n * navierMode L d n (boxPoint b3 d (L / 2) y)) -
            navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
              (navierGreenCoeff L lam mu ω f d n * navierMode L d n (boxPoint b3 d (-L / 2) y))) :=
          (((hstress_cont d).comp (continuous_boxPoint b3 d (L / 2))).mul
            (continuous_const.mul ((mixBasis3D_contDiff L (navierUseCos d) n).continuous.comp
              (continuous_boxPoint b3 d (L / 2))))).sub
          (((hstress_cont d).comp (continuous_boxPoint b3 d (-L / 2))).mul
            (continuous_const.mul ((mixBasis3D_contDiff L (navierUseCos d) n).continuous.comp
              (continuous_boxPoint b3 d (-L / 2)))))
        exact (hct.continuousOn.integrableOn_compact hcb).mono_set fun y hy i hi =>
          Set.Ioc_subset_Icc_self (hy i hi)
      rw [← sl_integral_finset_sum _ (fun n _ => hint_b n),
        ← sl_integral_finset_sum _ (fun n _ => hint_f n)]
      congr 1
      · refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          rw [Finset.sum_mul]
      · refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    -- RHS converges along finite partial sums via uniform convergence of `navierGreenC`:
    have ht_rhs : Tendsto (fun s : Finset (Fin 3 → ℕ) =>
        lhsFn (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n • navierBasisVecH1 hL d n))
        atTop (𝓝 (
          (∫ x in boxSetND b3 L, navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d) +
          ∫ y in boxCube 2 L,
            (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d -
             navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d))) := by
      simp_rw [hpart_id]
      -- Get compact sup bounds on `navierLameOp` and `navierNormalStress` on `closedBox3 L`:
      have hne_cb : (closedBox3 L).Nonempty := ⟨clampBox3 L 0, clampBox3_mem hL 0⟩
      obtain ⟨x₁, _, hx₁⟩ := (isCompact_closedBox3 L).exists_isMaxOn hne_cb
        (hlame_cont d).abs.continuousOn
      obtain ⟨x₂, _, hx₂⟩ := (isCompact_closedBox3 L).exists_isMaxOn hne_cb
        (hstress_cont d).abs.continuousOn
      set M_L : ℝ := |navierLameOp lam mu ω w x₁ d| + 1
      set M_S : ℝ := |navierNormalStress lam mu w d x₂| + 1
      have hML_pos : 0 < M_L := by positivity
      have hMS_pos : 0 < M_S := by positivity
      have hMsum :=
        (summable_and_tsum_abs_navierGreenCoeff hL hg hf d).1.mul_right (Real.sqrt (2 / L) ^ 3)
      rw [Metric.tendsto_atTop]
      intro ε hε
      set K : ℝ := M_L * L ^ 3 + 2 * M_S * L ^ 2
      have hK_pos : 0 < K := by positivity
      obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hMsum) (ε / (2 * K)) (by positivity)
      refine ⟨s₀, fun s hs => ?_⟩
      -- Uniform tail bound on `|S_s(x) - G(x)_d| ≤ ε / (2 * K)` for ALL `x : R3`:
      have htail : ∀ x : R3,
          |(∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) -
            navierGreenC L lam mu ω f x d| ≤ ε / (2 * K) := fun x => by
        have hsum_x : Summable (fun n : Fin 3 → ℕ =>
            navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun n => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_navierMode_le hL d n x) (abs_nonneg _))
            hMsum)
        have hsub : (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) -
            navierGreenC L lam mu ω f x d =
            -(∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
              navierGreenCoeff L lam mu ω f d n.1 * navierMode L d n.1 x) := by
          have htot := hsum_x.sum_add_tsum_compl (s := s)
          change (∑ n ∈ s, _) - (∑' n, _) = _
          linarith only [htot]
        rw [hsub, abs_neg]
        have hs1 := hMsum.subtype (· ∈ ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)))
        have hpt1 : ∀ n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            ‖navierGreenCoeff L lam mu ω f d n.1 * navierMode L d n.1 x‖ ≤
              |navierGreenCoeff L lam mu ω f d n.1| * Real.sqrt (2 / L) ^ 3 := fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_navierMode_le hL d n.1 x) (abs_nonneg _)
        have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt1 hs1
        have hnt : |∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
              navierGreenCoeff L lam mu ω f d n.1 * navierMode L d n.1 x| ≤
            ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
              |navierGreenCoeff L lam mu ω f d n.1| * Real.sqrt (2 / L) ^ 3 := by
          have h1 := norm_tsum_le_tsum_norm hsm
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (Summable.tsum_le_tsum hpt1 hsm hs1)
        refine hnt.trans ?_
        refine hs1.tsum_le_of_sum_le fun t => ?_
        have hdisj : Disjoint (t.map ⟨Subtype.val, Subtype.val_injective⟩) s₀ := by
          rw [Finset.disjoint_left]
          intro y hy hy0
          rcases Finset.mem_map.mp hy with ⟨⟨z, hz⟩, _, rfl⟩
          exact hz (Finset.mem_coe.mpr (hs hy0))
        have hlt := hs₀ (t.map ⟨Subtype.val, Subtype.val_injective⟩) hdisj
        rw [Finset.sum_map, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hlt
        exact hlt.le
      -- Bound bulk difference:
      have hbulk_diff :
          |(∫ x in boxSetND b3 L,
              (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
                navierLameOp lam mu ω w x d) -
           (∫ x in boxSetND b3 L,
              navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d)| ≤
          (ε / (2 * K)) * (M_L * L ^ 3) := by
        have hcs : Continuous (fun x : R3 =>
            ∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
          sl_cont_finset_sum s fun n _ =>
            continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous
        have hcg :=
          (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (continuous_navierGreenC hL hg hf)
        rw [← MeasureTheory.integral_sub
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun x => (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
              navierLameOp lam mu ω w x d) (hcs.mul (hlame_cont d)))
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun x => navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d)
            (hcg.mul (hlame_cont d)))]
        refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
        refine (MeasureTheory.setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun x => |(∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
              navierLameOp lam mu ω w x d -
              navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d|)
            (((hcs.mul (hlame_cont d)).sub (hcg.mul (hlame_cont d))).abs))
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun _ => (ε / (2 * K)) * M_L) continuous_const)
          (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
        · have hsub : (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
              navierLameOp lam mu ω w x d -
              navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d =
              ((∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) -
                navierGreenC L lam mu ω f x d) * navierLameOp lam mu ω w x d := by ring
          rw [hsub, abs_mul]
          have hxm : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
          have hlb : |navierLameOp lam mu ω w x d| ≤ M_L := by
            have h1 : |navierLameOp lam mu ω w x d| ≤ |navierLameOp lam mu ω w x₁ d| := hx₁ hxm
            dsimp only [M_L]; linarith
          exact mul_le_mul (htail x) hlb (abs_nonneg _) (by positivity)
        · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
            volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]; ring
      -- Bound boundary difference:
      have hbp_mem : ∀ (sval : ℝ), sval ∈ Set.Icc (-L / 2) (L / 2) →
          ∀ y ∈ boxCube 2 L, boxPoint b3 d sval y ∈ closedBox3 L := fun sval hsval y hy => by
        refine ⟨fun j => ⟪b3 j, boxPoint b3 d sval y⟫_ℝ, fun j _ => ?_, ?_⟩
        · dsimp only
          by_cases hjd : j = d
          · subst hjd; rwa [boxPoint_inner_same b3 j sval y]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjd
            rw [boxPoint_inner_succAbove b3 d sval y k]
            exact Set.Ioc_subset_Icc_self (hy k (Set.mem_univ k))
        · rw [boxCoordEquiv_apply]
          have hrepr : WithLp.toLp 2 (fun j => ⟪b3 j, boxPoint b3 d sval y⟫_ℝ) =
              b3.repr (boxPoint b3 d sval y) := by
            ext j; rw [b3.repr_apply_apply]
          rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
      have hbdry_diff :
          |(∫ y in boxCube 2 L,
              (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                  (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (L / 2) y)) -
               navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                  (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (-L / 2) y)))) -
           (∫ y in boxCube 2 L,
              (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                  navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d -
               navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                  navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d))| ≤
          (ε / (2 * K)) * (2 * M_S * L ^ 2) := by
        have hint_cb : ∀ {g : (Fin 2 → ℝ) → ℝ}, Continuous g →
            IntegrableOn g (boxCube 2 L) volume := fun {g} hg => by
          have hcb : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
            isCompact_univ_pi fun _ => isCompact_Icc
          exact (hg.continuousOn.integrableOn_compact hcb).mono_set fun y hy i hi =>
            Set.Ioc_subset_Icc_self (hy i hi)
        have hcs : Continuous (fun x : R3 =>
            ∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
          sl_cont_finset_sum s fun n _ =>
            continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous
        have hcg :=
          (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (continuous_navierGreenC hL hg hf)
        have hcA : Continuous (fun y : Fin 2 → ℝ =>
            navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
              (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                navierMode L d n (boxPoint b3 d (L / 2) y)) -
            navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
              (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                navierMode L d n (boxPoint b3 d (-L / 2) y))) :=
          (((hstress_cont d).comp (continuous_boxPoint b3 d (L / 2))).mul
            (hcs.comp (continuous_boxPoint b3 d (L / 2)))).sub
          (((hstress_cont d).comp (continuous_boxPoint b3 d (-L / 2))).mul
            (hcs.comp (continuous_boxPoint b3 d (-L / 2))))
        have hcB : Continuous (fun y : Fin 2 → ℝ =>
            navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
              navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d -
            navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
              navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d) :=
          (((hstress_cont d).comp (continuous_boxPoint b3 d (L / 2))).mul
            (hcg.comp (continuous_boxPoint b3 d (L / 2)))).sub
          (((hstress_cont d).comp (continuous_boxPoint b3 d (-L / 2))).mul
            (hcg.comp (continuous_boxPoint b3 d (-L / 2))))
        rw [← MeasureTheory.integral_sub (hint_cb hcA) (hint_cb hcB)]
        refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
        refine (MeasureTheory.setIntegral_mono_on (hint_cb (hcA.sub hcB).abs)
          (hint_cb (g := fun _ => (ε / (2 * K)) * (2 * M_S)) continuous_const)
          (measurableSet_boxCube 2 L) fun y hy => ?_).trans_eq ?_
        · have hsp : |navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y)| ≤ M_S := by
            have h1 : |navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y)| ≤
                |navierNormalStress lam mu w d x₂| :=
              hx₂ (hbp_mem (L / 2) ⟨by linarith, le_rfl⟩ y hy)
            dsimp only [M_S]; linarith
          have hsm : |navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y)| ≤ M_S := by
            have h1 : |navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y)| ≤
                |navierNormalStress lam mu w d x₂| :=
              hx₂ (hbp_mem (-L / 2) ⟨le_rfl, by linarith⟩ y hy)
            dsimp only [M_S]; linarith
          have hrew :
              (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                  (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (L / 2) y)) -
               navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                  (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (-L / 2) y))) -
              (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                  navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d -
               navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                  navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d) =
              navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                ((∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (L / 2) y)) -
                 navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d) -
              navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                ((∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (-L / 2) y)) -
                 navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d) := by ring
          simp only [Pi.sub_apply]
          rw [hrew]
          have h1 := abs_sub
            (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
              ((∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                  navierMode L d n (boxPoint b3 d (L / 2) y)) -
               navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d))
            (navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
              ((∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                  navierMode L d n (boxPoint b3 d (-L / 2) y)) -
               navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d))
          rw [abs_mul, abs_mul] at h1
          have hb1 := mul_le_mul hsp (htail (boxPoint b3 d (L / 2) y)) (abs_nonneg _) hMS_pos.le
          have hb2 := mul_le_mul hsm (htail (boxPoint b3 d (-L / 2) y)) (abs_nonneg _) hMS_pos.le
          linarith
        · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
            volume_boxCube 2 hL.le, ENNReal.toReal_ofReal (by positivity)]; ring
      rw [Real.dist_eq]
      have htot_diff :
          |((∫ x in boxSetND b3 L,
              (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
                navierLameOp lam mu ω w x d) +
            (∫ y in boxCube 2 L,
              (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                  (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (L / 2) y)) -
               navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                  (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (-L / 2) y))))) -
           ((∫ x in boxSetND b3 L,
              navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d) +
            (∫ y in boxCube 2 L,
              (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                  navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d -
               navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                  navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d)))| ≤ ε / 2 := by
        have htri := abs_add_le
          ((∫ x in boxSetND b3 L,
              (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) *
                navierLameOp lam mu ω w x d) -
           (∫ x in boxSetND b3 L,
              navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d))
          ((∫ y in boxCube 2 L,
              (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                  (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (L / 2) y)) -
               navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                  (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n *
                    navierMode L d n (boxPoint b3 d (-L / 2) y)))) -
           (∫ y in boxCube 2 L,
              (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
                  navierGreenC L lam mu ω f (boxPoint b3 d (L / 2) y) d -
               navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
                  navierGreenC L lam mu ω f (boxPoint b3 d (-L / 2) y) d)))
        have hsum_bd : (ε / (2 * K)) * (M_L * L ^ 3) +
            (ε / (2 * K)) * (2 * M_S * L ^ 2) = ε / 2 := by
          have : M_L * L ^ 3 + 2 * M_S * L ^ 2 = K := rfl
          field_simp [hK_pos.ne']; linarith
        calc _ ≤ _ := by convert htri using 2; ring
          _ ≤ (ε / (2 * K)) * (M_L * L ^ 3) + (ε / (2 * K)) * (2 * M_S * L ^ 2) :=
              add_le_add hbulk_diff hbdry_diff
          _ = ε / 2 := hsum_bd
      linarith
    exact tendsto_nhds_unique ht_lhs ht_rhs
  -- Sum `hcomp_eq` over `d : Fin 3`:
  have hsum_lhs : navierCauchyBilinH1 L lam mu (navierGreenH1 hL lam mu ω f) wH1 -
      ω ^ 2 * navierL2InnerH1 L (navierGreenH1 hL lam mu ω f) wH1 =
      ∑ d : Fin 3, (navierCauchyBilinH1 L lam mu (compVec d) wH1 -
        ω ^ 2 * navierL2InnerH1 L (compVec d) wH1) := by
    rw [hsum_comp, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [navierCauchyBilinH1_add_left, navierL2InnerH1_add_left]; ring
  rw [hsum_lhs]
  simp_rw [hcomp_eq, Finset.sum_add_distrib]
  congr 1
  rw [← sl_integral_finset_sum _ (fun d _ =>
    integrableOn_boxSetND_of_continuousR b3 L
      (f := fun x => navierGreenC L lam mu ω f x d * navierLameOp lam mu ω w x d)
      (((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
        (continuous_navierGreenC hL hg hf)).mul (hlame_cont d)))]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun d _ => by simp only [star_trivial]; ring

/-- Coefficient extraction from `navierGreenC`:
`∫ navierGreenC f · d * navierMode L d n = navierGreenCoeff f d n`. -/
lemma mixBasisCoeff_navierGreenC {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f : R3 → R3} (hf : Continuous f)
    (d : Fin 3) (n : Fin 3 → ℕ) :
    mixBasisCoeff L (navierUseCos d) (fun x => navierGreenC L lam mu ω f x d) n =
      navierGreenCoeff L lam mu ω f d n := by
  have hL2 := h1ValLp_navierGreenH1_eq hL hg hf d
  have hhs := (hasSum_navierGreenH1 hL hg hf d).map
    ((innerSL ℝ (h1ValLp L (navierModeH1 hL d n))).comp (h1ValLp L))
    ((innerSL ℝ (h1ValLp L (navierModeH1 hL d n))).comp (h1ValLp L)).continuous
  have hlhs : ((innerSL ℝ (h1ValLp L (navierModeH1 hL d n))).comp (h1ValLp L))
      (navierGreenH1 hL lam mu ω f d) =
      mixBasisCoeff L (navierUseCos d) (fun x => navierGreenC L lam mu ω f x d) n := by
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hL2]
    rw [MeasureTheory.L2.inner_def]
    unfold mixBasisCoeff
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [h1ValLp_embH1_coeFn L hL (navierMode L d n)
        ((mixBasis3D_contDiff L (navierUseCos d) n).of_le (by simp)),
      (memLp_two_μBox3_of_continuous L (f := fun x => navierGreenC L lam mu ω f x d)
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierGreenC hL hg hf))).coeFn_toLp] with x h1 h2
    change inner ℝ (h1ValLp L (navierModeH1 hL d n) x) _ = _
    unfold navierModeH1
    rw [h1, h2, RCLike.inner_apply, conj_trivial]; rfl
  have hterm : ∀ k : Fin 3 → ℕ,
      ((innerSL ℝ (h1ValLp L (navierModeH1 hL d n))).comp (h1ValLp L))
        (navierGreenCoeff L lam mu ω f d k • navierModeH1 hL d k) =
      if k = n then navierGreenCoeff L lam mu ω f d n else 0 := fun k => by
    simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply, smul_eq_mul]
    unfold navierModeH1 navierMode
    rw [navier_h1ValLp_embH1_inner hL
      ((mixBasis3D_contDiff L (navierUseCos d) n).of_le (by simp))
      ((mixBasis3D_contDiff L (navierUseCos d) k).of_le (by simp)),
      mixBasis3D_orthonormal hL (navierUseCos d) n k]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, Ne.symm hkn]
  rw [← hlhs]
  have hhs' := hhs.congr_fun fun k => (hterm k).symm
  exact (hasSum_ite_eq n (navierGreenCoeff L lam mu ω f d n)).unique hhs' |>.symm

/-- **Exact Weak-`H¹` Navier–Lamé PDE on ALL of `H1Nav0Box3 L hL`:**
for every continuous `f : R3 → R3` and every `v ∈ H1Nav0Box3 L hL`,
$$a_{\lambda,\mu}(G_{\lambda,\mu,\omega} f, v) - \omega^2 \langle G_{\lambda,\mu,\omega} f, v\rangle
  = \sum_{d=0}^2 \langle f_d, v_d\rangle_{L^2(Q_L)}.$$ -/
theorem navierGreenH1_weak_pde {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f : R3 → R3} (hf : Continuous f)
    {v : H1Box3Vec L} (hv : v ∈ H1Nav0Box3 L hL) :
    navierCauchyBilinH1 L lam mu (navierGreenH1 hL lam mu ω f) v -
      ω ^ 2 * navierL2InnerH1 L (navierGreenH1 hL lam mu ω f) v =
      ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf)).toLp (fun x => f x d),
        h1ValLp L (v d)⟫_ℝ := by
  let S : Set (H1Box3Vec L) := {u : H1Box3Vec L |
    navierCauchyBilinH1 L lam mu (navierGreenH1 hL lam mu ω f) u -
      ω ^ 2 * navierL2InnerH1 L (navierGreenH1 hL lam mu ω f) u =
    ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
      ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf)).toLp (fun x => f x d),
      h1ValLp L (u d)⟫_ℝ}
  have hS_closed : IsClosed S := isClosed_eq
    ((continuous_navierCauchyBilinH1_right L lam mu _).sub
      (continuous_const.mul (continuous_navierL2InnerH1_right L _)))
    (sl_cont_finset_sum _ fun d _ =>
      continuous_const.inner ((h1ValLp L).continuous.comp (continuous_apply d)))
  have hS_gen : ∀ (d' : Fin 3) (n' : Fin 3 → ℕ), navierBasisVecH1 hL d' n' ∈ S := fun d' n' => by
    change navierCauchyBilinH1 L lam mu (navierGreenH1 hL lam mu ω f) (navierBasisVecH1 hL d' n') -
      ω ^ 2 * navierL2InnerH1 L (navierGreenH1 hL lam mu ω f) (navierBasisVecH1 hL d' n') = _
    let w : R3 → R3 := fun x => navierMode L d' n' x • b3 d'
    have hw_coord : ∀ j : Fin 3, (fun x => w x j) = if j = d' then navierMode L d' n' else 0 :=
      fun j => by ext x; by_cases h : j = d' <;> simp [w, b3, h]
    have hw2 : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => w x j) := fun j => by
      rw [hw_coord j]; split_ifs
      · exact (mixBasis3D_contDiff L (navierUseCos d') n').of_le (by simp)
      · exact contDiff_const
    have hbasis_emb : navierBasisVecH1 hL d' n' =
        embH1Vec L hL w (fun j => (hw2 j).of_le (by norm_num)) := by
      funext j
      change (if j = d' then navierModeH1 hL d' n' else 0) = _
      by_cases h : j = d'
      · subst h; simp only [↓reduceIte, navierModeH1, embH1Vec]
        have hfun : (fun x => w x j) = navierMode L j n' := (hw_coord j).trans (by simp)
        simp_rw [hfun]
      · simp only [h, ↓reduceIte, embH1Vec]
        have hz : (fun x => w x j) = (0 : R3 → ℝ) := (hw_coord j).trans (by simp [h])
        simp_rw [hz]; exact (embH1_zero L hL).symm
    rw [hbasis_emb, navierCauchyBilinH1_navierGreenH1_eq hL hg hf hw2]
    have hbdry0 : navierNormalTractionPairing L lam mu w (navierGreenC L lam mu ω f) = 0 := by
      unfold navierNormalTractionPairing
      refine Finset.sum_eq_zero fun d _ =>
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      have hz := navierNormalStress_navierBasis_zero hL lam mu d d' n' y
      rw [hz.1, hz.2]; ring
    rw [hbdry0, add_zero]
    -- Evaluate RHS on `navierBasisVecH1 hL d' n'`:
    have hrhs : ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
          ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf)).toLp (fun x => f x d),
          h1ValLp L (embH1Vec L hL w (fun j => (hw2 j).of_le (by norm_num)) d)⟫_ℝ =
        mixBasisCoeff L (navierUseCos d') (fun x => f x d') n' := by
      rw [← hbasis_emb]
      rw [Finset.sum_eq_single d' (fun d _ hd => by simp [navierBasisVecH1, hd])
        (fun h => absurd (Finset.mem_univ d') h)]
      simp only [navierBasisVecH1, ↓reduceIte]
      rw [MeasureTheory.L2.inner_def]
      unfold mixBasisCoeff
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L (f := fun x => f x d')
          ((EuclideanSpace.proj (𝕜 := ℝ) d').continuous.comp hf)).coeFn_toLp,
        h1ValLp_embH1_coeFn L hL (navierMode L d' n')
          ((mixBasis3D_contDiff L (navierUseCos d') n').of_le (by simp))] with x h1 h2
      change inner ℝ _ (h1ValLp L (navierModeH1 hL d' n') x) = _
      unfold navierModeH1
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [hrhs]
    -- Split face mode (`n' d' = 0`) vs bulk mode (`n' d' = k + 1`):
    cases hnd : n' d' with
    | zero =>
      have hlame : ∀ x : R3, ⟪navierGreenC L lam mu ω f x, navierLameOp lam mu ω w x⟫_ℝ =
          (mu * mixBasisEig3D L (navierUseCos d') n' - ω ^ 2) *
            (navierGreenC L lam mu ω f x d' * navierMode L d' n' x) := fun x => by
        rw [navierLameOp_navierBasis_face hL lam mu ω d' n' hnd x,
          real_inner_smul_right, real_inner_smul_right, real_inner_comm, sl_inner_b3]; ring
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hlame x,
        MeasureTheory.integral_const_mul]
      change (mu * mixBasisEig3D L (navierUseCos d') n' - ω ^ 2) *
          mixBasisCoeff L (navierUseCos d') (fun x => navierGreenC L lam mu ω f x d') n' = _
      rw [mixBasisCoeff_navierGreenC hL hg hf d' n']
      unfold navierGreenCoeff
      simp only [hnd, ↓reduceDIte]
      have hne : mu * mixBasisEig3D L (navierUseCos d') n' - ω ^ 2 ≠ 0 := by
        rw [mixBasisEig3D_navierUseCos_eq]
        exact navier_eig_diff_ne_zero hL hg.2.1 hg.2.2.2.1
      field_simp [hne]
    | succ k =>
      let m : Fin 3 → ℕ := Function.update n' d' k
      have hn'_eq : n' = bulkIdx d' m := by
        ext j; by_cases h : j = d'
        · subst h; simp [bulkIdx, m, hnd]
        · simp [bulkIdx, m, h]
      have hw_eq : w = fun x => navierMode L d' (bulkIdx d' m) x • b3 d' := by
        dsimp only [w]; rw [hn'_eq]
      rw [hw_eq, hn'_eq]
      have hinner_eq : ∀ x : R3,
          ⟪navierGreenC L lam mu ω f x,
            navierLameOp lam mu ω (fun z => navierMode L d' (bulkIdx d' m) z • b3 d') x⟫_ℝ =
          ∑ d : Fin 3, (navierMat3 L lam mu ω m (b3 d')) d *
            (navierGreenC L lam mu ω f x d * navierMode L d (bulkIdx d m) x) := fun x => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [star_trivial]
        rw [navierLameOp_navierBasis_bulk hL lam mu ω d' d m x]; ring
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hinner_eq x,
        sl_integral_finset_sum _ fun d _ =>
          integrableOn_boxSetND_of_continuousR b3 L
            (f := fun x => (navierMat3 L lam mu ω m (b3 d')) d *
              (navierGreenC L lam mu ω f x d * navierMode L d (bulkIdx d m) x))
            (continuous_const.mul
              (((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
                (continuous_navierGreenC hL hg hf)).mul
                (mixBasis3D_contDiff L (navierUseCos d) (bulkIdx d m)).continuous))]
      simp_rw [MeasureTheory.integral_const_mul]
      let a : R3 := WithLp.toLp 2 (fun d : Fin 3 =>
        mixBasisCoeff L (navierUseCos d) (fun x => f x d) (bulkIdx d m))
      have hcoeff_m : ∀ d : Fin 3,
          mixBasisCoeff L (navierUseCos d) (fun x => navierGreenC L lam mu ω f x d) (bulkIdx d m) =
          navierRes3 L lam mu ω m a d := fun d => by
        rw [mixBasisCoeff_navierGreenC hL hg hf d (bulkIdx d m)]
        unfold navierGreenCoeff
        have hbd : bulkIdx d m d = m d + 1 := by simp [bulkIdx]
        rw [hbd]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        have hm_eq : Function.update (bulkIdx d m) d (m d + 1 - 1) = m := by
          ext i; by_cases hid : i = d
          · subst hid; simp [bulkIdx]
          · simp [bulkIdx, hid]
        rw [hm_eq]
        refine congrArg (fun v : R3 => navierRes3 L lam mu ω m v d) ?_
        ext j; rfl
      have hterm_mat : ∀ d : Fin 3,
          (navierMat3 L lam mu ω m (b3 d')) d *
            (∫ x in boxSetND b3 L,
              navierGreenC L lam mu ω f x d * navierMode L d (bulkIdx d m) x) =
          (navierMat3 L lam mu ω m (b3 d')) d * navierRes3 L lam mu ω m a d := fun d => by
        congr 1; exact hcoeff_m d
      simp_rw [hterm_mat]
      have hsymm : ∑ d : Fin 3, (navierMat3 L lam mu ω m (b3 d')) d * navierRes3 L lam mu ω m a d =
          ⟪navierMat3 L lam mu ω m (navierRes3 L lam mu ω m a), b3 d'⟫_ℝ := by
        rw [real_inner_comm, sl_inner_b3]
        unfold navierMat3
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
          b3, EuclideanSpace.basisFun_apply]
        fin_cases d' <;> simp [Fin.sum_univ_three] <;> ring
      rw [hsymm, navierMat3_navierRes3 hL hg m a, real_inner_comm, sl_inner_b3]
  -- Extend from generators to `span` and `topologicalClosure` (= `H1Nav0Box3`):
  have hS_sub : (Submodule.span ℝ {u : H1Box3Vec L |
      ∃ (d : Fin 3) (n : Fin 3 → ℕ), u = navierBasisVecH1 hL d n} : Set (H1Box3Vec L)) ⊆ S := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨d', n', rfl⟩; exact hS_gen d' n'
    | zero =>
      change navierCauchyBilinH1 L lam mu (navierGreenH1 hL lam mu ω f) 0 -
        ω ^ 2 * navierL2InnerH1 L (navierGreenH1 hL lam mu ω f) 0 = _
      rw [navierCauchyBilinH1_symm, navierCauchyBilinH1_zero_left,
        navierL2InnerH1_symm, navierL2InnerH1_zero_left]
      simp
    | add x y _ _ hx hy =>
      simp only [S, Set.mem_ofPred_eq] at hx hy
      change navierCauchyBilinH1 _ _ _ _ (x + y) - _ = _
      rw [navierCauchyBilinH1_add_right, navierL2InnerH1_add_right]
      have h1 : ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
            ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf)).toLp (fun z => f z d),
            h1ValLp L ((x + y) d)⟫_ℝ =
          (∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
            ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf)).toLp (fun z => f z d),
            h1ValLp L (x d)⟫_ℝ) +
          (∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
            ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf)).toLp (fun z => f z d),
            h1ValLp L (y d)⟫_ℝ) := by
        simp only [Pi.add_apply, map_add, inner_add_right, Finset.sum_add_distrib]
      rw [h1]; linarith [hx, hy]
    | smul c x _ hx =>
      simp only [S, Set.mem_ofPred_eq] at hx
      change navierCauchyBilinH1 _ _ _ _ (c • x) - _ = _
      rw [navierCauchyBilinH1_smul_right, navierL2InnerH1_smul_right]
      have h1 : ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
            ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf)).toLp (fun z => f z d),
            h1ValLp L ((c • x) d)⟫_ℝ =
          c * ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
            ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf)).toLp (fun z => f z d),
            h1ValLp L (x d)⟫_ℝ := by
        simp only [Pi.smul_apply, map_smul, inner_smul_right, Finset.mul_sum]
      have hcx := congrArg (c * ·) hx
      rw [h1]; linarith [hcx]
  exact hS_closed.closure_subset_iff.mpr hS_sub hv

/-- **Weak-`H¹` Navier-Slip Linear Uniqueness on `H1Nav0Box3 L hL`:**
under `IsNavierLameSpectralGap L lam mu ω`, the only `v ∈ H1Nav0Box3 L hL` satisfying the
homogeneous weak-`H¹` Navier–Lamé PDE is `v = 0`! -/
theorem eq_zero_of_H1Nav0_weak_pde_zero {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {v : H1Box3Vec L} (hv : v ∈ H1Nav0Box3 L hL)
    (hpde : ∀ φ ∈ H1Nav0Box3 L hL,
      navierCauchyBilinH1 L lam mu v φ - ω ^ 2 * navierL2InnerH1 L v φ = 0) :
    v = 0 := by
  have hgen_mem : ∀ (d : Fin 3) (n : Fin 3 → ℕ), navierBasisVecH1 hL d n ∈ H1Nav0Box3 L hL :=
    fun d n => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨d, n, rfl⟩)
  -- Step 1: On `H1Nav0Box3`, `⟪u d, navierModeH1 d n⟫_{H¹} = (1 + eig) * ⟪val(u d), val(mode)⟫`:
  have hh1_vs_l2 : ∀ (u : H1Box3Vec L), u ∈ H1Nav0Box3 L hL → ∀ (d : Fin 3) (n : Fin 3 → ℕ),
      ⟪u d, navierModeH1 hL d n⟫_ℝ =
        (1 + mixBasisEig3D L (navierUseCos d) n) *
          ⟪h1ValLp L (u d), h1ValLp L (navierModeH1 hL d n)⟫_ℝ := by
    intro u hu d n
    let Tset : Set (H1Box3Vec L) := {w : H1Box3Vec L |
      ⟪w d, navierModeH1 hL d n⟫_ℝ =
        (1 + mixBasisEig3D L (navierUseCos d) n) *
          ⟪h1ValLp L (w d), h1ValLp L (navierModeH1 hL d n)⟫_ℝ}
    have hcl : IsClosed Tset := isClosed_eq
      ((continuous_apply d).inner continuous_const)
      (continuous_const.mul
        (((h1ValLp L).continuous.comp (continuous_apply d)).inner continuous_const))
    have hsub : (Submodule.span ℝ {w : H1Box3Vec L |
        ∃ (d₀ : Fin 3) (n₀ : Fin 3 → ℕ), w = navierBasisVecH1 hL d₀ n₀} : Set (H1Box3Vec L)) ⊆
        Tset := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨d₀, n₀, rfl⟩
        change ⟪navierBasisVecH1 hL d₀ n₀ d, navierModeH1 hL d n⟫_ℝ = _
        by_cases hdd : d = d₀
        · subst hdd
          simp only [navierBasisVecH1, ↓reduceIte, inner_navierModeH1 hL d n₀ n]
          unfold navierModeH1 navierMode
          rw [navier_h1ValLp_embH1_inner hL
            ((mixBasis3D_contDiff L (navierUseCos d) n₀).of_le (by simp))
            ((mixBasis3D_contDiff L (navierUseCos d) n).of_le (by simp)),
            mixBasis3D_orthonormal hL (navierUseCos d) n₀ n]
          by_cases h : n₀ = n
          · subst h; simp
          · simp [h]
        · simp [navierBasisVecH1, hdd]
      | zero => simp [Tset]
      | add x y _ _ hx hy =>
        simp only [Tset, Set.mem_ofPred_eq] at hx hy
        change ⟪(x + y) d, _⟫_ℝ = _
        simp only [Pi.add_apply, map_add, inner_add_left] at hx hy ⊢; linarith
      | smul c x _ hx =>
        simp only [Tset, Set.mem_ofPred_eq] at hx
        change ⟪(c • x) d, _⟫_ℝ = _
        simp only [Pi.smul_apply, map_smul, inner_smul_left, RCLike.conj_to_real] at hx ⊢
        have hcx := congrArg (c * ·) hx
        linarith [hcx]
    exact hcl.closure_subset_iff.mpr hsub hu
  -- Step 2: Mode action of `a(u, φ_{d',n'}) - ω² ⟨u, φ_{d',n'}⟩` for ALL `u ∈ H1Nav0Box3`:
  -- Case A (face mode `n' d' = 0`):
  have hface_id : ∀ (d' : Fin 3) (n' : Fin 3 → ℕ), n' d' = 0 →
      ∀ u ∈ H1Nav0Box3 L hL,
        navierCauchyBilinH1 L lam mu u (navierBasisVecH1 hL d' n') -
          ω ^ 2 * navierL2InnerH1 L u (navierBasisVecH1 hL d' n') =
        (mu * mixBasisEig3D L (navierUseCos d') n' - ω ^ 2) *
          ⟪h1ValLp L (u d'), h1ValLp L (navierModeH1 hL d' n')⟫_ℝ := fun d' n' h0 u hu => by
    let Fset : Set (H1Box3Vec L) := {w : H1Box3Vec L |
      navierCauchyBilinH1 L lam mu w (navierBasisVecH1 hL d' n') -
        ω ^ 2 * navierL2InnerH1 L w (navierBasisVecH1 hL d' n') =
      (mu * mixBasisEig3D L (navierUseCos d') n' - ω ^ 2) *
        ⟪h1ValLp L (w d'), h1ValLp L (navierModeH1 hL d' n')⟫_ℝ}
    have hcl : IsClosed Fset := isClosed_eq
      ((continuous_navierCauchyBilinH1_left L lam mu _).sub
        (continuous_const.mul (continuous_navierL2InnerH1_left L _)))
      (continuous_const.mul
        (((h1ValLp L).continuous.comp (continuous_apply d')).inner continuous_const))
    have hsub : (Submodule.span ℝ {w : H1Box3Vec L |
        ∃ (d₀ : Fin 3) (n₀ : Fin 3 → ℕ), w = navierBasisVecH1 hL d₀ n₀} : Set (H1Box3Vec L)) ⊆
        Fset := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨d₀, n₀, rfl⟩
        change navierCauchyBilinH1 L lam mu
            (navierBasisVecH1 hL d₀ n₀) (navierBasisVecH1 hL d' n') -
          ω ^ 2 * navierL2InnerH1 L (navierBasisVecH1 hL d₀ n₀) (navierBasisVecH1 hL d' n') = _
        let w' : R3 → R3 := fun z => navierMode L d' n' z • b3 d'
        have hw'_coord : ∀ j : Fin 3, (fun z => w' z j) =
            if j = d' then navierMode L d' n' else 0 := fun j => by
          ext z; by_cases h : j = d' <;> simp [w', b3, h]
        have hw'2 : ∀ j : Fin 3, ContDiff ℝ 2 (fun z => w' z j) := fun j => by
          rw [hw'_coord j]; split_ifs
          · exact (mixBasis3D_contDiff L (navierUseCos d') n').of_le (by simp)
          · exact contDiff_const
        have hbe : navierBasisVecH1 hL d' n' =
            embH1Vec L hL w' (fun j => (hw'2 j).of_le (by norm_num)) := by
          funext j; change (if j = d' then navierModeH1 hL d' n' else 0) = _
          by_cases h : j = d'
          · subst h; simp only [↓reduceIte, navierModeH1, embH1Vec]
            have hfun : (fun z => w' z j) = navierMode L j n' := (hw'_coord j).trans (by simp)
            simp_rw [hfun]
          · simp only [h, ↓reduceIte, embH1Vec]
            have hz : (fun z => w' z j) = (0 : R3 → ℝ) := (hw'_coord j).trans (by simp [h])
            simp_rw [hz]; exact (embH1_zero L hL).symm
        rw [hbe, navierCauchyBilinH1_navierBasisVecH1_eq hL lam mu ω d₀ n₀ hw'2]
        have hbd0 : navierNormalTractionPairing L lam mu w'
            (fun z => navierMode L d₀ n₀ z • b3 d₀) = 0 := by
          unfold navierNormalTractionPairing
          refine Finset.sum_eq_zero fun d _ =>
            MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
          have hz := navierNormalStress_navierBasis_zero hL lam mu d d' n' y
          rw [hz.1, hz.2]; ring
        rw [hbd0, add_zero]
        have hlame : ∀ z : R3, navierMode L d₀ n₀ z * navierLameOp lam mu ω w' z d₀ =
            (mu * mixBasisEig3D L (navierUseCos d') n' - ω ^ 2) *
              (if d₀ = d' then navierMode L d₀ n₀ z * navierMode L d' n' z else 0) := fun z => by
          rw [navierLameOp_navierBasis_face hL lam mu ω d' n' h0 z]
          simp only [PiLp.smul_apply, smul_eq_mul, b3, EuclideanSpace.basisFun_apply]
          by_cases h : d₀ = d'
          · subst h; simp; ring
          · simp [h]
        rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun z _ => hlame z,
          MeasureTheory.integral_const_mul]
        by_cases h : d' = d₀
        · subst h
          simp only [↓reduceIte, navierBasisVecH1]
          unfold navierModeH1 navierMode
          rw [navier_h1ValLp_embH1_inner hL
            ((mixBasis3D_contDiff L (navierUseCos d') n₀).of_le (by simp))
            ((mixBasis3D_contDiff L (navierUseCos d') n').of_le (by simp))]
        · simp [navierBasisVecH1, h, Ne.symm h]
      | zero => simp [Fset, navierCauchyBilinH1_zero_left, navierL2InnerH1_zero_left]
      | add x y _ _ hx hy =>
        simp only [Fset, Set.mem_ofPred_eq] at hx hy
        change navierCauchyBilinH1 _ _ _ (x + y) _ - _ = _
        rw [navierCauchyBilinH1_add_left, navierL2InnerH1_add_left]
        simp only [Pi.add_apply, map_add, inner_add_left] at hx hy ⊢; linarith
      | smul c x _ hx =>
        simp only [Fset, Set.mem_ofPred_eq] at hx
        change navierCauchyBilinH1 _ _ _ (c • x) _ - _ = _
        rw [navierCauchyBilinH1_smul_left, navierL2InnerH1_smul_left]
        simp only [Pi.smul_apply, map_smul, inner_smul_left, RCLike.conj_to_real] at hx ⊢
        have hcx := congrArg (c * ·) hx
        linarith [hcx]
    exact hcl.closure_subset_iff.mpr hsub hu
  -- Case B (bulk mode `bulkIdx d' m`):
  have hbulk_id : ∀ (m : Fin 3 → ℕ) (d' : Fin 3) (u : H1Box3Vec L), u ∈ H1Nav0Box3 L hL →
      navierCauchyBilinH1 L lam mu u (navierBasisVecH1 hL d' (bulkIdx d' m)) -
        ω ^ 2 * navierL2InnerH1 L u (navierBasisVecH1 hL d' (bulkIdx d' m)) =
      (navierMat3 L lam mu ω m (WithLp.toLp 2 (fun d : Fin 3 =>
        ⟪h1ValLp L (u d), h1ValLp L (navierModeH1 hL d (bulkIdx d m))⟫_ℝ))) d' :=
    fun m d' u hu => by
    let Bset : Set (H1Box3Vec L) := {w : H1Box3Vec L |
      navierCauchyBilinH1 L lam mu w (navierBasisVecH1 hL d' (bulkIdx d' m)) -
        ω ^ 2 * navierL2InnerH1 L w (navierBasisVecH1 hL d' (bulkIdx d' m)) =
      ∑ d : Fin 3, (navierMat3 L lam mu ω m (b3 d')) d *
        ⟪h1ValLp L (w d), h1ValLp L (navierModeH1 hL d (bulkIdx d m))⟫_ℝ}
    have hcl : IsClosed Bset := isClosed_eq
      ((continuous_navierCauchyBilinH1_left L lam mu _).sub
        (continuous_const.mul (continuous_navierL2InnerH1_left L _)))
      (sl_cont_finset_sum _ fun d _ => continuous_const.mul
        (((h1ValLp L).continuous.comp (continuous_apply d)).inner continuous_const))
    have hsub : (Submodule.span ℝ {w : H1Box3Vec L |
        ∃ (d₀ : Fin 3) (n₀ : Fin 3 → ℕ), w = navierBasisVecH1 hL d₀ n₀} : Set (H1Box3Vec L)) ⊆
        Bset := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨d₀, n₀, rfl⟩
        change navierCauchyBilinH1 L lam mu (navierBasisVecH1 hL d₀ n₀)
            (navierBasisVecH1 hL d' (bulkIdx d' m)) - _ = _
        let w' : R3 → R3 := fun z => navierMode L d' (bulkIdx d' m) z • b3 d'
        have hw'_coord : ∀ j : Fin 3, (fun z => w' z j) =
            if j = d' then navierMode L d' (bulkIdx d' m) else 0 := fun j => by
          ext z; by_cases h : j = d' <;> simp [w', b3, h]
        have hw'2 : ∀ j : Fin 3, ContDiff ℝ 2 (fun z => w' z j) := fun j => by
          rw [hw'_coord j]; split_ifs
          · exact (mixBasis3D_contDiff L (navierUseCos d') (bulkIdx d' m)).of_le (by simp)
          · exact contDiff_const
        have hbe : navierBasisVecH1 hL d' (bulkIdx d' m) =
            embH1Vec L hL w' (fun j => (hw'2 j).of_le (by norm_num)) := by
          funext j; change (if j = d' then navierModeH1 hL d' (bulkIdx d' m) else 0) = _
          by_cases h : j = d'
          · subst h; simp only [↓reduceIte, navierModeH1, embH1Vec]
            have hfun : (fun z => w' z j) = navierMode L j (bulkIdx j m) :=
              (hw'_coord j).trans (by simp)
            simp_rw [hfun]
          · simp only [h, ↓reduceIte, embH1Vec]
            have hz : (fun z => w' z j) = (0 : R3 → ℝ) := (hw'_coord j).trans (by simp [h])
            simp_rw [hz]; exact (embH1_zero L hL).symm
        rw [hbe, navierCauchyBilinH1_navierBasisVecH1_eq hL lam mu ω d₀ n₀ hw'2]
        have hbd0 : navierNormalTractionPairing L lam mu w'
            (fun z => navierMode L d₀ n₀ z • b3 d₀) = 0 := by
          unfold navierNormalTractionPairing
          refine Finset.sum_eq_zero fun d _ =>
            MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
          have hz := navierNormalStress_navierBasis_zero hL lam mu d d' (bulkIdx d' m) y
          rw [hz.1, hz.2]; ring
        rw [hbd0, add_zero]
        have hlame : ∀ z : R3, navierMode L d₀ n₀ z * navierLameOp lam mu ω w' z d₀ =
            (navierMat3 L lam mu ω m (b3 d')) d₀ *
              (navierMode L d₀ n₀ z * navierMode L d₀ (bulkIdx d₀ m) z) := fun z => by
          rw [navierLameOp_navierBasis_bulk hL lam mu ω d' d₀ m z]; ring
        rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun z _ => hlame z,
          MeasureTheory.integral_const_mul,
          Finset.sum_eq_single d₀ (fun d _ hd => by simp [navierBasisVecH1, hd])
            (fun h => absurd (Finset.mem_univ d₀) h)]
        simp only [navierBasisVecH1, ↓reduceIte]
        unfold navierModeH1 navierMode
        rw [navier_h1ValLp_embH1_inner hL
          ((mixBasis3D_contDiff L (navierUseCos d₀) n₀).of_le (by simp))
          ((mixBasis3D_contDiff L (navierUseCos d₀) (bulkIdx d₀ m)).of_le (by simp))]
      | zero => simp [Bset, navierCauchyBilinH1_zero_left, navierL2InnerH1_zero_left]
      | add x y _ _ hx hy =>
        simp only [Bset, Set.mem_ofPred_eq] at hx hy
        change navierCauchyBilinH1 _ _ _ (x + y) _ - _ = _
        rw [navierCauchyBilinH1_add_left, navierL2InnerH1_add_left]
        simp only [Pi.add_apply, map_add, inner_add_left, mul_add,
          Finset.sum_add_distrib] at hx hy ⊢
        linarith
      | smul c x _ hx =>
        simp only [Bset, Set.mem_ofPred_eq] at hx
        change navierCauchyBilinH1 _ _ _ (c • x) _ - _ = _
        rw [navierCauchyBilinH1_smul_left, navierL2InnerH1_smul_left]
        simp only [Pi.smul_apply, map_smul, inner_smul_left, RCLike.conj_to_real] at hx ⊢
        have hsc : ∑ d : Fin 3, (navierMat3 L lam mu ω m (b3 d')) d *
            (c * ⟪h1ValLp L (x d), h1ValLp L (navierModeH1 hL d (bulkIdx d m))⟫_ℝ) =
            c * ∑ d : Fin 3, (navierMat3 L lam mu ω m (b3 d')) d *
              ⟪h1ValLp L (x d), h1ValLp L (navierModeH1 hL d (bulkIdx d m))⟫_ℝ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        have hcx := congrArg (c * ·) hx
        rw [hsc]; linarith [hcx]
    have hmem : u ∈ Bset := hcl.closure_subset_iff.mpr hsub hu
    rw [hmem]
    let c : R3 := WithLp.toLp 2 (fun d : Fin 3 =>
      ⟪h1ValLp L (u d), h1ValLp L (navierModeH1 hL d (bulkIdx d m))⟫_ℝ)
    have hsymm : ∑ d : Fin 3, (navierMat3 L lam mu ω m (b3 d')) d * c d =
        (navierMat3 L lam mu ω m c) d' := by
      unfold navierMat3
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        b3, EuclideanSpace.basisFun_apply]
      fin_cases d' <;> simp [Fin.sum_univ_three] <;> ring
    exact hsymm
  -- Step 3: Deduce `⟪h1ValLp (v d), h1ValLp (navierModeH1 d n)⟫ = 0` for ALL `d, n`:
  have hl2_zero : ∀ (d : Fin 3) (n : Fin 3 → ℕ),
      ⟪h1ValLp L (v d), h1ValLp L (navierModeH1 hL d n)⟫_ℝ = 0 := fun d n => by
    cases hnd : n d with
    | zero =>
      have h1 := hface_id d n hnd v hv
      rw [hpde _ (hgen_mem d n)] at h1
      have hne : mu * mixBasisEig3D L (navierUseCos d) n - ω ^ 2 ≠ 0 := by
        rw [mixBasisEig3D_navierUseCos_eq]
        exact navier_eig_diff_ne_zero hL hg.2.1 hg.2.2.2.1
      exact (mul_eq_zero.mp h1.symm).resolve_left hne
    | succ k =>
      let m : Fin 3 → ℕ := Function.update n d k
      have hn_eq : n = bulkIdx d m := by
        ext j; by_cases h : j = d
        · subst h; simp [bulkIdx, m, hnd]
        · simp [bulkIdx, m, h]
      let c : R3 := WithLp.toLp 2 (fun j : Fin 3 =>
        ⟪h1ValLp L (v j), h1ValLp L (navierModeH1 hL j (bulkIdx j m))⟫_ℝ)
      have hmat0 : navierMat3 L lam mu ω m c = 0 := by
        ext d'
        have h1 := hbulk_id m d' v hv
        rw [hpde _ (hgen_mem d' (bulkIdx d' m))] at h1
        simpa [c] using h1.symm
      have hc0 : c = 0 := by
        have hinv := navierRes3_navierMat3 hL hg m c
        rw [hmat0] at hinv
        have hr0 : navierRes3 L lam mu ω m 0 = 0 := by simp [navierRes3]
        rw [hr0] at hinv
        exact hinv.symm
      rw [hn_eq]
      have hd0 : c d = 0 := by rw [hc0]; rfl
      exact hd0
  -- Step 4: Therefore `∑ d, ⟪v d, u d⟫_{H¹} = 0` for ALL `u ∈ H1Nav0Box3`, hence `v = 0`!
  have horth_all : ∀ u ∈ H1Nav0Box3 L hL, ∑ d : Fin 3, ⟪v d, u d⟫_ℝ = 0 := fun u hu => by
    let Oset : Set (H1Box3Vec L) := {w : H1Box3Vec L | ∑ d : Fin 3, ⟪v d, w d⟫_ℝ = 0}
    have hcl : IsClosed Oset := isClosed_eq
      (sl_cont_finset_sum _ fun d _ => continuous_const.inner (continuous_apply d))
      continuous_const
    have hsub : (Submodule.span ℝ {w : H1Box3Vec L |
        ∃ (d₀ : Fin 3) (n₀ : Fin 3 → ℕ), w = navierBasisVecH1 hL d₀ n₀} : Set (H1Box3Vec L)) ⊆
        Oset := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨d₀, n₀, rfl⟩
        change ∑ d : Fin 3, ⟪v d, navierBasisVecH1 hL d₀ n₀ d⟫_ℝ = 0
        rw [Finset.sum_eq_single d₀ (fun d _ hd => by simp [navierBasisVecH1, hd])
          (fun h => absurd (Finset.mem_univ d₀) h)]
        simp only [navierBasisVecH1, ↓reduceIte]
        rw [hh1_vs_l2 v hv d₀ n₀, hl2_zero d₀ n₀, mul_zero]
      | zero => simp [Oset]
      | add x y _ _ hx hy =>
        simp only [Oset, Set.mem_ofPred_eq] at hx hy
        change ∑ d : Fin 3, ⟪v d, (x + y) d⟫_ℝ = 0
        simp only [Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
        linarith [hx, hy]
      | smul c x _ hx =>
        change ∑ d : Fin 3, ⟪v d, (c • x) d⟫_ℝ = 0
        simp only [Pi.smul_apply, inner_smul_right, ← Finset.mul_sum]
        rw [hx, mul_zero]
    exact hcl.closure_subset_iff.mpr hsub hu
  have hsum_sq : ∑ d : Fin 3, ‖v d‖ ^ 2 = 0 := by
    have h1 := horth_all v hv
    simpa [real_inner_self_eq_norm_sq] using h1
  funext d
  have hle : ‖v d‖ ^ 2 ≤ ∑ j : Fin 3, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (‖v j‖)) (Finset.mem_univ d)
  have h0 : ‖v d‖ = 0 := by nlinarith [norm_nonneg (v d)]
  exact norm_eq_zero.mp h0

/-! ### Section 5: Polynomial Nonlinearity, Weak-`H¹` Solver & Navier-Slip Cauchy Map -/

/-- Continuous vector extension from `closedBox3 L` to `ℝ³` via `clampBox3 L`. -/
noncomputable def extBox3Vec {L : ℝ} (hL : 0 < L) (v : C(closedBox3 L, R3)) (x : R3) : R3 :=
  v ⟨clampBox3 L x, clampBox3_mem hL x⟩

lemma continuous_extBox3Vec {L : ℝ} (hL : 0 < L) (v : C(closedBox3 L, R3)) :
    Continuous (extBox3Vec hL v) :=
  v.continuous.comp ((continuous_clampBox3 L).subtype_mk (clampBox3_mem hL))

lemma extBox3Vec_eq_on {L : ℝ} (hL : 0 < L) (v : C(closedBox3 L, R3)) {x : R3}
    (hx : x ∈ closedBox3 L) : extBox3Vec hL v x = v ⟨x, hx⟩ := by
  unfold extBox3Vec
  congr 1; apply Subtype.ext; exact clampBox3_eq_self hx

lemma norm_extBox3Vec_le_norm {L : ℝ} (hL : 0 < L) (v : C(closedBox3 L, R3)) (x : R3) :
    ‖extBox3Vec hL v x‖ ≤ ‖v‖ :=
  ContinuousMap.norm_coe_le_norm v ⟨clampBox3 L x, clampBox3_mem hL x⟩

lemma norm_extBox3Vec_sub_le {L : ℝ} (hL : 0 < L) (v₁ v₂ : C(closedBox3 L, R3)) (x : R3) :
    ‖extBox3Vec hL v₁ x - extBox3Vec hL v₂ x‖ ≤ ‖v₁ - v₂‖ :=
  ContinuousMap.norm_coe_le_norm (v₁ - v₂) ⟨clampBox3 L x, clampBox3_mem hL x⟩

/-- Restrict a continuous `R3 → R3` field to `C(closedBox3 L, R3)`. -/
noncomputable def restrictBox3Vec (L : ℝ) (g : R3 → R3) (hg : Continuous g) :
    C(closedBox3 L, R3) :=
  ⟨fun x => g x.1, hg.comp continuous_subtype_val⟩

/-- Polynomial isotropic cubic-and-higher elastic nonlinearity
`∑_{j=1}^N q_j(x) ‖u(x)‖^{2j} u(x)`. -/
noncomputable def navierPolyNonlin (N : ℕ) (q : ℕ → R3 → ℝ) (u : R3 → R3) (x : R3) : R3 :=
  ∑ j ∈ Finset.Icc 1 N, q j x • (‖u x‖ ^ (2 * j) • u x)

lemma continuous_navierPolyNonlin {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq : ∀ j ∈ Finset.Icc 1 N, Continuous (q j)) {u : R3 → R3} (hu : Continuous u) :
    Continuous (navierPolyNonlin N q u) :=
  sl_cont_finset_sum _ fun j hj =>
    (hq j hj).smul ((hu.norm.pow (2 * j)).smul hu)

/-- Elementary Lipschitz bound for `a ↦ ‖a‖^{2j} • a` on a ball of radius `R ≥ 0`. -/
lemma norm_pow_smul_sub_le {j : ℕ} (hj : 1 ≤ j) {R : ℝ} (hR : 0 ≤ R) {a b : R3}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖‖a‖ ^ (2 * j) • a - ‖b‖ ^ (2 * j) • b‖ ≤ (2 * (j : ℝ) + 1) * R ^ (2 * j) * ‖a - b‖ := by
  have hsplit : ‖a‖ ^ (2 * j) • a - ‖b‖ ^ (2 * j) • b =
      ‖a‖ ^ (2 * j) • (a - b) + (‖a‖ ^ (2 * j) - ‖b‖ ^ (2 * j)) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hpow_diff : |‖a‖ ^ (2 * j) - ‖b‖ ^ (2 * j)| ≤
      (2 * (j : ℝ)) * R ^ (2 * j - 1) * ‖a - b‖ := by
    have hgeom : ‖a‖ ^ (2 * j) - ‖b‖ ^ (2 * j) =
        (‖a‖ - ‖b‖) * ∑ r ∈ Finset.range (2 * j), ‖a‖ ^ r * ‖b‖ ^ (2 * j - 1 - r) := by
      have h1 := geom_sum₂_mul ‖a‖ ‖b‖ (2 * j)
      linarith
    rw [hgeom, abs_mul]
    have hsum_le : |∑ r ∈ Finset.range (2 * j), ‖a‖ ^ r * ‖b‖ ^ (2 * j - 1 - r)| ≤
        (2 * (j : ℝ)) * R ^ (2 * j - 1) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun r _ => by positivity)]
      calc ∑ r ∈ Finset.range (2 * j), ‖a‖ ^ r * ‖b‖ ^ (2 * j - 1 - r)
          ≤ ∑ r ∈ Finset.range (2 * j), R ^ r * R ^ (2 * j - 1 - r) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha r)
                (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)
        _ = ∑ r ∈ Finset.range (2 * j), R ^ (2 * j - 1) :=
            Finset.sum_congr rfl fun r hr => by
              rw [← pow_add]
              congr 1
              have hlt : r < 2 * j := Finset.mem_range.mp hr
              omega
        _ = (2 * (j : ℝ)) * R ^ (2 * j - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h1 := mul_le_mul (abs_norm_sub_norm_le a b) hsum_le (abs_nonneg _) (norm_nonneg _)
    linarith
  have h1 : ‖a‖ ^ (2 * j) * ‖a - b‖ ≤ R ^ (2 * j) * ‖a - b‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha _) (norm_nonneg _)
  have h2 : |‖a‖ ^ (2 * j) - ‖b‖ ^ (2 * j)| * ‖b‖ ≤
      (2 * (j : ℝ)) * R ^ (2 * j) * ‖a - b‖ := by
    calc |‖a‖ ^ (2 * j) - ‖b‖ ^ (2 * j)| * ‖b‖
        ≤ ((2 * (j : ℝ)) * R ^ (2 * j - 1) * ‖a - b‖) * R :=
          mul_le_mul hpow_diff hb (norm_nonneg _) (by positivity)
      _ = (2 * (j : ℝ)) * (R ^ (2 * j - 1) * R) * ‖a - b‖ := by ring
      _ = (2 * (j : ℝ)) * R ^ (2 * j) * ‖a - b‖ := by
          have hexp : 2 * j - 1 + 1 = 2 * j := by omega
          rw [← pow_succ, hexp]
  linarith

/-- Pointwise bound on `‖navierPolyNonlin N q u x‖` for `‖u x‖ ≤ r ≤ 1`. -/
lemma norm_navierPolyNonlin_le {N : ℕ} {M_q r : ℝ} (hMq : 0 ≤ M_q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {q : ℕ → R3 → ℝ} {u : R3 → R3} {x : R3}
    (hq : ∀ j ∈ Finset.Icc 1 N, |q j x| ≤ M_q) (hu : ‖u x‖ ≤ r) :
    ‖navierPolyNonlin N q u x‖ ≤ (N : ℝ) * M_q * r ^ 3 := by
  unfold navierPolyNonlin
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.Icc 1 N, ‖q j x • (‖u x‖ ^ (2 * j) • u x)‖
      ≤ ∑ _j ∈ Finset.Icc 1 N, M_q * r ^ 3 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        have hpow : ‖u x‖ ^ (2 * j) * ‖u x‖ ≤ r ^ 3 := by
          calc ‖u x‖ ^ (2 * j) * ‖u x‖ = ‖u x‖ ^ (2 * j + 1) := by rw [pow_succ]
            _ ≤ r ^ (2 * j + 1) := pow_le_pow_left₀ (norm_nonneg _) hu _
            _ ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by omega)
        exact mul_le_mul (hq j hj) hpow (by positivity) hMq
    _ = (N : ℝ) * M_q * r ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [mul_assoc]

/-- Pointwise Lipschitz bound on `navierPolyNonlin N q` for `‖u x‖, ‖v x‖ ≤ r ≤ 1`. -/
lemma norm_navierPolyNonlin_sub_le {N : ℕ} {M_q r : ℝ} (hMq : 0 ≤ M_q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {q : ℕ → R3 → ℝ} {u v : R3 → R3} {x : R3}
    (hq : ∀ j ∈ Finset.Icc 1 N, |q j x| ≤ M_q) (hu : ‖u x‖ ≤ r) (hv : ‖v x‖ ≤ r) :
    ‖navierPolyNonlin N q u x - navierPolyNonlin N q v x‖ ≤
      (N : ℝ) * (2 * (N : ℝ) + 1) * M_q * r ^ 2 * ‖u x - v x‖ := by
  unfold navierPolyNonlin
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.Icc 1 N,
        ‖q j x • (‖u x‖ ^ (2 * j) • u x) - q j x • (‖v x‖ ^ (2 * j) • v x)‖
      ≤ ∑ _j ∈ Finset.Icc 1 N, (2 * (N : ℝ) + 1) * M_q * r ^ 2 * ‖u x - v x‖ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        have hlip := norm_pow_smul_sub_le hj1 hr0 hu hv
        have hrpow : r ^ (2 * j) ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 (by omega)
        have hstep : (2 * (j : ℝ) + 1) * r ^ (2 * j) ≤ (2 * (N : ℝ) + 1) * r ^ 2 :=
          mul_le_mul (by linarith) hrpow (by positivity) (by positivity)
        have hstep2 : ‖‖u x‖ ^ (2 * j) • u x - ‖v x‖ ^ (2 * j) • v x‖ ≤
            (2 * (N : ℝ) + 1) * r ^ 2 * ‖u x - v x‖ :=
          hlip.trans (mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
        calc |q j x| * ‖‖u x‖ ^ (2 * j) • u x - ‖v x‖ ^ (2 * j) • v x‖
            ≤ M_q * ((2 * (N : ℝ) + 1) * r ^ 2 * ‖u x - v x‖) :=
              mul_le_mul (hq j hj) hstep2 (norm_nonneg _) hMq
          _ = (2 * (N : ℝ) + 1) * M_q * r ^ 2 * ‖u x - v x‖ := by ring
    _ = (N : ℝ) * (2 * (N : ℝ) + 1) * M_q * r ^ 2 * ‖u x - v x‖ := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring

/-- Small-data Banach-ball radius `navierPolyRadius L lam mu M_q N ω > 0` (decaying only
linearly as `(1 + ω)⁻¹` across all spectral-gap frequencies!). -/
noncomputable def navierPolyRadius (L lam mu M_q : ℝ) (N : ℕ) (ω : ℝ) : ℝ :=
  min (1 / 2) (1 / (2 * Real.sqrt (4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) *
    (navierGreenBoundConst L lam mu ω + 1))))

lemma navierPolyRadius_pos {L lam mu M_q ω : ℝ} (hL : 0 < L) (hmu : 0 < mu)
    (hl2m : 0 < lam + 2 * mu) (hMq : 0 ≤ M_q) (N : ℕ) (hω : 0 ≤ ω) :
    0 < navierPolyRadius L lam mu M_q N ω := by
  unfold navierPolyRadius
  have hG := navierGreenBoundConst_nonneg hL hmu hl2m hω
  exact lt_min (by norm_num) (by positivity)

lemma two_mul_navierPolyRadius_le_one (L lam mu M_q : ℝ) (N : ℕ) (ω : ℝ) :
    2 * navierPolyRadius L lam mu M_q N ω ≤ 1 := by
  have h1 : navierPolyRadius L lam mu M_q N ω ≤ 1 / 2 := min_le_left _ _
  linarith

lemma navierPolyRadius_contraction_sq {L lam mu M_q ω : ℝ} (hL : 0 < L) (hmu : 0 < mu)
    (hl2m : 0 < lam + 2 * mu) (hMq : 0 ≤ M_q) (N : ℕ) (hω : 0 ≤ ω) :
    navierGreenBoundConst L lam mu ω * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) *
      (2 * navierPolyRadius L lam mu M_q N ω) ^ 2 ≤ 1 / 4 := by
  have hG := navierGreenBoundConst_nonneg hL hmu hl2m hω
  set D : ℝ := 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) * (navierGreenBoundConst L lam mu ω + 1)
  have hD_pos : 0 < D := by positivity
  have hR_le : 2 * navierPolyRadius L lam mu M_q N ω ≤ 1 / Real.sqrt D := by
    have h1 : navierPolyRadius L lam mu M_q N ω ≤ 1 / (2 * Real.sqrt D) := min_le_right _ _
    have hsq_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have h2 : 2 * (1 / (2 * Real.sqrt D)) = 1 / Real.sqrt D := by field_simp [hsq_pos.ne']
    linarith
  have hR_nn : 0 ≤ 2 * navierPolyRadius L lam mu M_q N ω := by
    linarith [navierPolyRadius_pos hL hmu hl2m hMq N hω]
  have hsq_le : (2 * navierPolyRadius L lam mu M_q N ω) ^ 2 ≤ 1 / D := by
    calc (2 * navierPolyRadius L lam mu M_q N ω) ^ 2
        ≤ (1 / Real.sqrt D) ^ 2 := pow_le_pow_left₀ hR_nn hR_le 2
      _ = 1 / D := by rw [div_pow, one_pow, Real.sq_sqrt hD_pos.le]
  have hnum_le :
      navierGreenBoundConst L lam mu ω * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) ≤ D / 4 := by
    dsimp only [D]
    have h1 : navierGreenBoundConst L lam mu ω ≤ navierGreenBoundConst L lam mu ω + 1 := by linarith
    have h2 : (N : ℝ) * (2 * (N : ℝ) + 1) * M_q ≤ (N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1 := by
      linarith
    have h3 := mul_le_mul h2 h1 hG (by positivity)
    linarith
  calc navierGreenBoundConst L lam mu ω * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) *
        (2 * navierPolyRadius L lam mu M_q N ω) ^ 2
      ≤ (D / 4) * (1 / D) := mul_le_mul hnum_le hsq_le (sq_nonneg _) (by positivity)
    _ = 1 / 4 := by field_simp [hD_pos.ne']

/-- Polynomial `(1 + ω)⁻¹` lower bound on `navierPolyRadius L lam mu M_q N ω`! -/
lemma exists_navierPolyRadius_poly_lower {L lam mu M_q : ℝ} (hL : 0 < L) (hmu : 0 < mu)
    (hl2m : 0 < lam + 2 * mu) (hMq : 0 ≤ M_q) (N : ℕ) :
    ∃ c_R : ℝ, 0 < c_R ∧ ∀ ω : ℝ, 0 ≤ ω →
      c_R / (1 + ω) ≤ navierPolyRadius L lam mu M_q N ω := by
  obtain ⟨C_G, hCG_pos, hCG⟩ := exists_navierGreenBoundConst_poly hL hmu hl2m
  set A : ℝ := 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) * (C_G + 1)
  have hA_pos : 0 < A := by positivity
  refine ⟨min (1 / 2) (1 / (2 * Real.sqrt A)), by positivity, fun ω hω => ?_⟩
  have h1ω : 1 ≤ 1 + ω := by linarith
  have h1ω_pos : 0 < 1 + ω := by linarith
  unfold navierPolyRadius
  refine le_min ?_ ?_
  · calc min (1 / 2) (1 / (2 * Real.sqrt A)) / (1 + ω)
        ≤ (1 / 2) / (1 + ω) := div_le_div_of_nonneg_right (min_le_left _ _) h1ω_pos.le
      _ ≤ (1 / 2) / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1ω
      _ = 1 / 2 := by ring
  · have hD_le : 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) *
        (navierGreenBoundConst L lam mu ω + 1) ≤ A * (1 + ω) ^ 2 := by
      have hG := hCG ω hω
      have h1sq : (1 : ℝ) ≤ (1 + ω) ^ 2 := by nlinarith
      have hG1 : navierGreenBoundConst L lam mu ω + 1 ≤ (C_G + 1) * (1 + ω) ^ 2 := by nlinarith
      calc 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) *
            (navierGreenBoundConst L lam mu ω + 1)
          ≤ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) * ((C_G + 1) * (1 + ω) ^ 2) :=
            mul_le_mul_of_nonneg_left hG1 (by positivity)
        _ = A * (1 + ω) ^ 2 := by dsimp only [A]; ring
    have hsqrt_le : Real.sqrt (4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) *
        (navierGreenBoundConst L lam mu ω + 1)) ≤ Real.sqrt A * (1 + ω) := by
      calc Real.sqrt _ ≤ Real.sqrt (A * (1 + ω) ^ 2) := Real.sqrt_le_sqrt hD_le
        _ = Real.sqrt A * Real.sqrt ((1 + ω) ^ 2) := Real.sqrt_mul hA_pos.le _
        _ = Real.sqrt A * (1 + ω) := by rw [Real.sqrt_sq h1ω_pos.le]
    have hsq_pos : 0 < Real.sqrt (4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) *
        (navierGreenBoundConst L lam mu ω + 1)) := by
      have hG := navierGreenBoundConst_nonneg hL hmu hl2m hω
      positivity
    calc min (1 / 2) (1 / (2 * Real.sqrt A)) / (1 + ω)
        ≤ (1 / (2 * Real.sqrt A)) / (1 + ω) :=
          div_le_div_of_nonneg_right (min_le_right _ _) h1ω_pos.le
      _ = 1 / (2 * (Real.sqrt A * (1 + ω))) := by rw [div_div]; ring
      _ ≤ 1 / (2 * Real.sqrt (4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) *
            (navierGreenBoundConst L lam mu ω + 1))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- **Realizable Banach Fixed-Point Solver in `C(closedBox3 L, ℝ³)`** for the 3D polynomial
nonlinear Navier–Lamé equation: for every `u₀ ∈ C(closedBox3 L, ℝ³)` with
`‖u₀‖ ≤ navierPolyRadius L lam mu M_q N ω`, there is a UNIQUE `u ∈ closedBall 0 (2 * R)`
solving `u(x) = u₀(x) - G(navierPolyNonlin N q (ext u))(x)` on `closedBox3 L`, and moreover
`‖u‖ ≤ 2 * ‖u₀‖`! -/
theorem exists_unique_navierPoly_fixedPoint_CB
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (u₀ : C(closedBox3 L, R3)) (hu₀ : ‖u₀‖ ≤ navierPolyRadius L lam mu M_q N ω) :
    ∃! u : C(closedBox3 L, R3),
      ‖u‖ ≤ 2 * navierPolyRadius L lam mu M_q N ω ∧
      ∀ x : closedBox3 L,
        u x = u₀ x - navierGreenC L lam mu ω (navierPolyNonlin N q (extBox3Vec hL u)) x.1 := by
  set R : ℝ := navierPolyRadius L lam mu M_q N ω
  have hR_pos : 0 < R := navierPolyRadius_pos hL hg.2.1 hg.2.2.1 hMq N hg.1.le
  have h2R_le1 : 2 * R ≤ 1 := two_mul_navierPolyRadius_le_one L lam mu M_q N ω
  have hG_nn : 0 ≤ navierGreenBoundConst L lam mu ω :=
    navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hg.1.le
  have hcontr_sq := navierPolyRadius_contraction_sq hL hg.2.1 hg.2.2.1 hMq N hg.1.le
  let B : Set (C(closedBox3 L, R3)) := Metric.closedBall 0 (2 * R)
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace B := hB_closed.completeSpace_coe
  let Traw : C(closedBox3 L, R3) → C(closedBox3 L, R3) := fun v =>
    u₀ - navierGreenCB hL hg (navierPolyNonlin N q (extBox3Vec hL v))
      (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v))
  have hT_mem : ∀ v ∈ B, Traw v ∈ B := fun v hv => by
    have hv_norm : ‖v‖ ≤ 2 * R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hv
    have hnonlin_bd : ∀ y ∈ closedBox3 L,
        ‖navierPolyNonlin N q (extBox3Vec hL v) y‖ ≤ (N : ℝ) * M_q * (2 * R) ^ 3 := fun y hy =>
      norm_navierPolyNonlin_le hMq (by positivity) h2R_le1 (fun j hj => hq_b j hj y hy)
        ((norm_extBox3Vec_le_norm hL v y).trans hv_norm)
    have hG_bd : ‖navierGreenCB hL hg (navierPolyNonlin N q (extBox3Vec hL v))
        (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v))‖ ≤
        navierGreenBoundConst L lam mu ω * ((N : ℝ) * M_q * (2 * R) ^ 3) :=
      norm_navierGreenCB_le hL hg (by positivity) _ hnonlin_bd
    have hG_le_R : navierGreenBoundConst L lam mu ω * ((N : ℝ) * M_q * (2 * R) ^ 3) ≤ R := by
      have h1 : (N : ℝ) * M_q ≤ (N : ℝ) * (2 * (N : ℝ) + 1) * M_q := by
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith [mul_nonneg hN hMq]
      calc navierGreenBoundConst L lam mu ω * ((N : ℝ) * M_q * (2 * R) ^ 3)
          = (navierGreenBoundConst L lam mu ω * ((N : ℝ) * M_q) * (2 * R) ^ 2) * (2 * R) := by ring
        _ ≤ (navierGreenBoundConst L lam mu ω * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) *
              (2 * R) ^ 2) * (2 * R) := by gcongr
        _ ≤ (1 / 4) * (2 * R) := mul_le_mul_of_nonneg_right hcontr_sq (by positivity)
        _ ≤ R := by linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖Traw v‖ ≤ ‖u₀‖ + ‖navierGreenCB hL hg (navierPolyNonlin N q (extBox3Vec hL v))
            (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v))‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hu₀ (hG_bd.trans hG_le_R)
      _ = 2 * R := by ring
  let T : B → B := fun v => ⟨Traw v.1, hT_mem v.1 v.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
    change dist (Traw v₁.1) (Traw v₂.1) ≤ (1 / 2 : ℝ) * dist v₁.1 v₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have hv₁ : ‖v₁.1‖ ≤ 2 * R := by
      have h := v₁.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hv₂ : ‖v₂.1‖ ≤ 2 * R := by
      have h := v₂.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hdiff_eq : Traw v₁.1 - Traw v₂.1 =
        -(navierGreenCB hL hg
          (fun y => navierPolyNonlin N q (extBox3Vec hL v₁.1) y -
            navierPolyNonlin N q (extBox3Vec hL v₂.1) y)
          ((continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v₁.1)).sub
            (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v₂.1)))) := by
      refine ContinuousMap.ext fun x => ?_
      simp only [Traw, ContinuousMap.coe_sub, ContinuousMap.coe_neg, Pi.sub_apply, Pi.neg_apply,
        navierGreenCB, ContinuousMap.coe_mk]
      rw [navierGreenC_sub hL hg
        (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v₁.1))
        (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v₂.1))]
      abel
    rw [hdiff_eq, norm_neg]
    have hbd_diff : ∀ y ∈ closedBox3 L,
        ‖navierPolyNonlin N q (extBox3Vec hL v₁.1) y -
          navierPolyNonlin N q (extBox3Vec hL v₂.1) y‖ ≤
        (N : ℝ) * (2 * (N : ℝ) + 1) * M_q * (2 * R) ^ 2 * ‖v₁.1 - v₂.1‖ := fun y hy =>
      (norm_navierPolyNonlin_sub_le hMq (by positivity) h2R_le1 (fun j hj => hq_b j hj y hy)
        ((norm_extBox3Vec_le_norm hL v₁.1 y).trans hv₁)
        ((norm_extBox3Vec_le_norm hL v₂.1 y).trans hv₂)).trans
        (mul_le_mul_of_nonneg_left (norm_extBox3Vec_sub_le hL v₁.1 v₂.1 y) (by positivity))
    have hG_bd := norm_navierGreenCB_le hL hg (by positivity)
      ((continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v₁.1)).sub
        (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v₂.1))) hbd_diff
    calc ‖navierGreenCB hL hg _ _‖
        ≤ navierGreenBoundConst L lam mu ω *
            ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q * (2 * R) ^ 2 * ‖v₁.1 - v₂.1‖) := hG_bd
      _ = (navierGreenBoundConst L lam mu ω * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) *
            (2 * R) ^ 2) * ‖v₁.1 - v₂.1‖ := by ring
      _ ≤ (1 / 2) * ‖v₁.1 - v₂.1‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h0_mem : (0 : C(closedBox3 L, R3)) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
  let uB : B := hcontr.fixedPoint T
  have hfp : T uB = uB := hcontr.fixedPoint_isFixedPt
  have huB_norm : ‖uB.1‖ ≤ 2 * R := by
    have h := uB.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
  refine ⟨uB.1, ⟨huB_norm, fun x => ?_⟩, ?_⟩
  · have hx := congrArg (fun (w : B) => w.1 x) hfp.symm
    simpa [T, Traw, navierGreenCB] using hx
  · intro w ⟨hw_bd, hw_eq⟩
    have hw_mem : w ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw_bd
    have hTw : T ⟨w, hw_mem⟩ = ⟨w, hw_mem⟩ := by
      apply Subtype.ext
      refine ContinuousMap.ext fun x => ?_
      simpa [T, Traw, navierGreenCB] using (hw_eq x).symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hTw)

/-- Unique continuous Banach-ball solution `weakNavierPolySolCB` on `closedBox3 L`. -/
noncomputable def weakNavierPolySolCB
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) :
    C(closedBox3 L, R3) :=
  (exists_unique_navierPoly_fixedPoint_CB hL hg hMq hq_c hq_b
    (restrictBox3Vec L g hg_c) hsmall).choose

lemma weakNavierPolySolCB_spec
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) :
    ‖weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall‖ ≤
        2 * navierPolyRadius L lam mu M_q N ω ∧
    ∀ x : closedBox3 L,
      weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall x =
        g x.1 - navierGreenC L lam mu ω
          (navierPolyNonlin N q (extBox3Vec hL
            (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall))) x.1 :=
  (exists_unique_navierPoly_fixedPoint_CB hL hg hMq hq_c hq_b
    (restrictBox3Vec L g hg_c) hsmall).choose_spec.1

/-- Tight proportional norm bound: `‖weakNavierPolySolCB ...‖ ≤ 2 * ‖g|_{closedBox3}‖`! -/
lemma norm_weakNavierPolySolCB_le_two_mul
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) :
    ‖weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall‖ ≤
      2 * ‖restrictBox3Vec L g hg_c‖ := by
  set u := weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall
  have hspec := weakNavierPolySolCB_spec hL hg hMq hq_c hq_b g hg_c hsmall
  have h2R_le1 := two_mul_navierPolyRadius_le_one L lam mu M_q N ω
  have hcontr_sq := navierPolyRadius_contraction_sq hL hg.2.1 hg.2.2.1 hMq N hg.1.le
  have hu_le : ‖u‖ ≤ ‖restrictBox3Vec L g hg_c‖ + (1 / 2) * ‖u‖ := by
    have hdiff : u = restrictBox3Vec L g hg_c -
        navierGreenCB hL hg (navierPolyNonlin N q (extBox3Vec hL u))
          (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL u)) := by
      exact ContinuousMap.ext fun x => hspec.2 x
    have hu_eq : ‖u‖ = ‖restrictBox3Vec L g hg_c -
        navierGreenCB hL hg (navierPolyNonlin N q (extBox3Vec hL u))
          (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL u))‖ :=
      congrArg norm hdiff
    refine hu_eq.le.trans ((norm_sub_le _ _).trans (add_le_add le_rfl ?_))
    have hnonlin_bd : ∀ y ∈ closedBox3 L,
        ‖navierPolyNonlin N q (extBox3Vec hL u) y‖ ≤
          (N : ℝ) * (2 * (N : ℝ) + 1) * M_q * (2 * navierPolyRadius L lam mu M_q N ω) ^ 2 * ‖u‖ :=
      fun y hy => by
        have h0 : navierPolyNonlin N q (fun _ => 0) y = 0 := by simp [navierPolyNonlin]
        have hsub := norm_navierPolyNonlin_sub_le (v := fun _ => (0 : R3)) hMq
          (by linarith [navierPolyRadius_pos hL hg.2.1 hg.2.2.1 hMq N hg.1.le]) h2R_le1
          (fun j hj => hq_b j hj y hy)
          ((norm_extBox3Vec_le_norm hL u y).trans hspec.1)
          (by rw [norm_zero]; linarith [navierPolyRadius_pos hL hg.2.1 hg.2.2.1 hMq N hg.1.le])
        rw [h0, sub_zero, sub_zero] at hsub
        exact hsub.trans
          (mul_le_mul_of_nonneg_left (norm_extBox3Vec_le_norm hL u y) (by positivity))
    have hG := norm_navierGreenCB_le hL hg (by positivity)
      (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL u)) hnonlin_bd
    calc ‖navierGreenCB hL hg _ _‖
        ≤ (navierGreenBoundConst L lam mu ω * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) *
            (2 * navierPolyRadius L lam mu M_q N ω) ^ 2) * ‖u‖ := by linarith
      _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

/-- Global continuous nonlinear solution `weakNavierPolySolC : R3 → R3` matching
`weakNavierPolySolCB` on `closedBox3 L`. -/
noncomputable def weakNavierPolySolC
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) (x : R3) : R3 :=
  g x - navierGreenC L lam mu ω
    (navierPolyNonlin N q (extBox3Vec hL (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall))) x

lemma continuous_weakNavierPolySolC
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) :
    Continuous (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) :=
  hg_c.sub (continuous_navierGreenC hL hg
    (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL _)))

lemma weakNavierPolySolC_eq_on_closedBox3
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    {x : R3} (hx : x ∈ closedBox3 L) :
    weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall x =
      weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall ⟨x, hx⟩ :=
  ((weakNavierPolySolCB_spec hL hg hMq hq_c hq_b g hg_c hsmall).2 ⟨x, hx⟩).symm

/-- Tight `O(‖g‖^3)` remainder bound between `weakNavierPolySolC` and `g` on `closedBox3 L`! -/
lemma norm_weakNavierPolySolC_sub_g_le
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) (x : R3) :
    ‖weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall x - g x‖ ≤
      navierGreenBoundConst L lam mu ω *
        ((N : ℝ) * M_q * (2 * ‖restrictBox3Vec L g hg_c‖) ^ 3) := by
  have hsub : weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall x - g x =
      -(navierGreenC L lam mu ω
        (navierPolyNonlin N q (extBox3Vec hL
          (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall))) x) := by
    unfold weakNavierPolySolC; abel
  rw [hsub, norm_neg]
  have h2g_le1 : 2 * ‖restrictBox3Vec L g hg_c‖ ≤ 1 := by
    linarith [hsmall, two_mul_navierPolyRadius_le_one L lam mu M_q N ω]
  have hu_bd := norm_weakNavierPolySolCB_le_two_mul hL hg hMq hq_c hq_b g hg_c hsmall
  exact norm_navierGreenC_le hL hg (by positivity)
    (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL _))
    (fun y hy => norm_navierPolyNonlin_le hMq (by positivity) h2g_le1 (fun j hj => hq_b j hj y hy)
      ((norm_extBox3Vec_le_norm hL _ y).trans hu_bd)) x

/-- **Realizable Weak-`H¹(Q_L; ℝ³)` Nonlinear Navier–Lamé Solution**
`u_q(g) = embH1Vec g - navierGreenH1 (navierPolyNonlin N q u_q)`. -/
noncomputable def weakNavierPolySolH1
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) : H1Box3Vec L :=
  embH1Vec L hL g hg1 -
    navierGreenH1 hL lam mu ω
      (navierPolyNonlin N q (extBox3Vec hL (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall)))

/-- Exact Navier-slip boundary condition: `weakNavierPolySolH1 - embH1Vec g ∈ H1Nav0Box3 L hL`. -/
theorem weakNavierPolySolH1_sub_mem_H1Nav0
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) :
    weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall - embH1Vec L hL g hg1 ∈
      H1Nav0Box3 L hL := by
  have hrew : weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall - embH1Vec L hL g hg1 =
      -(navierGreenH1 hL lam mu ω
        (navierPolyNonlin N q (extBox3Vec hL
          (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall)))) := by
    unfold weakNavierPolySolH1; abel
  rw [hrew]
  exact Submodule.neg_mem _ (navierGreenH1_mem_H1Nav0 hL hg
    (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL _)))

/-- Exact a.e. `L²` value consistency between `weakNavierPolySolH1` and `weakNavierPolySolC`. -/
theorem h1ValLp_weakNavierPolySolH1_eq
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω) (d : Fin 3) :
    h1ValLp L (weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall d) =
      (memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall))).toLp
        (fun x => weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall x d) := by
  unfold weakNavierPolySolH1
  simp only [Pi.sub_apply, map_sub, embH1Vec]
  rw [navier_h1ValLp_embH1 L hL (hg1 d),
    h1ValLp_navierGreenH1_eq hL hg
      (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL _)) d]
  ext1
  have hc1 : Continuous (fun x => g x d) := (hg1 d).continuous
  have hc2 : Continuous (fun x => navierGreenC L lam mu ω
      (navierPolyNonlin N q (extBox3Vec hL
        (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall))) x d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
      (continuous_navierGreenC hL hg
        (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL _)))
  have hc3 : Continuous (fun x => weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall x d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
      (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)
  filter_upwards [MeasureTheory.Lp.coeFn_sub
      ((memLp_two_μBox3_of_continuous L hc1).toLp (fun x => g x d))
      ((memLp_two_μBox3_of_continuous L hc2).toLp _),
    (memLp_two_μBox3_of_continuous L hc1).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L hc2).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L hc3).coeFn_toLp] with x hs h1 h2 h3
  rw [hs, Pi.sub_apply, h1, h2, h3]
  rfl

/-- **Exact Weak-`H¹` Nonlinear Navier–Lamé PDE on ALL of `H1Nav0Box3 L hL`:**
for any `C²` background solution `g` (`navierLameOp lam mu ω g = 0` on `boxSetND b3 L`) and
any test field `v ∈ H1Nav0Box3 L hL`:
$$a_{\lambda,\mu}(u_q, v) - \omega^2 \langle u_q, v\rangle
  + \sum_{d=0}^2 \langle (\mathcal{N}_q(u_q))_d, v_d\rangle_{L^2(Q_L)} = 0$$
provided `v` has vanishing normal-traction pairing against `g` — in particular for ALL
`v ∈ H1Nav0Box3` whenever `navierNormalStress lam mu g d = 0` on face `d`, and in full
generality `a(u_q - g, v) - ω² ⟨u_q - g, v⟩ + ⟨N_q(u_q), v⟩ = 0` for EVERY `v ∈ H1Nav0Box3`! -/
theorem weakNavierPolySolH1_sub_g_weak_pde
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    {v : H1Box3Vec L} (hv : v ∈ H1Nav0Box3 L hL) :
    navierCauchyBilinH1 L lam mu
        (weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall - embH1Vec L hL g hg1) v -
      ω ^ 2 * navierL2InnerH1 L
        (weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall - embH1Vec L hL g hg1) v +
      ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierPolyNonlin hq_c
            (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)))).toLp
        (fun x => navierPolyNonlin N q
          (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d),
        h1ValLp L (v d)⟫_ℝ = 0 := by
  set F_ext : R3 → R3 :=
    navierPolyNonlin N q (extBox3Vec hL (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall))
  set F_sol : R3 → R3 :=
    navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)
  have hF_ext_c : Continuous F_ext :=
    continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL _)
  have hF_sol_c : Continuous F_sol :=
    continuous_navierPolyNonlin hq_c
      (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)
  have hF_eq : ∀ d : Fin 3,
      (memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hF_sol_c)).toLp (fun x => F_sol x d) =
      (memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hF_ext_c)).toLp (fun x => F_ext x d) :=
    fun d => by
      ext1
      filter_upwards [(memLp_two_μBox3_of_continuous L (f := fun x => F_sol x d)
            ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hF_sol_c)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L (f := fun x => F_ext x d)
            ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hF_ext_c)).coeFn_toLp,
        MeasureTheory.ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 hx
      rw [h1, h2]
      have hxcb : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
      have heq_u : weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall x =
          extBox3Vec hL (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall) x := by
        rw [weakNavierPolySolC_eq_on_closedBox3 hL hg hMq hq_c hq_b g hg_c hsmall hxcb,
          extBox3Vec_eq_on hL _ hxcb]
      simp [F_sol, F_ext, navierPolyNonlin, heq_u]
  change _ + ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hF_sol_c)).toLp (fun x => F_sol x d),
        h1ValLp L (v d)⟫_ℝ = 0
  simp_rw [hF_eq]
  have hrew : weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall - embH1Vec L hL g hg1 =
      -(navierGreenH1 hL lam mu ω F_ext) := by
    unfold weakNavierPolySolH1; abel
  rw [hrew]
  have hneg1 : navierCauchyBilinH1 L lam mu (-(navierGreenH1 hL lam mu ω F_ext)) v =
      -navierCauchyBilinH1 L lam mu (navierGreenH1 hL lam mu ω F_ext) v := by
    have := navierCauchyBilinH1_smul_left L lam mu (-1) (navierGreenH1 hL lam mu ω F_ext) v
    simpa using this
  have hneg2 : navierL2InnerH1 L (-(navierGreenH1 hL lam mu ω F_ext)) v =
      -navierL2InnerH1 L (navierGreenH1 hL lam mu ω F_ext) v := by
    have := navierL2InnerH1_smul_left L (-1) (navierGreenH1 hL lam mu ω F_ext) v
    simpa using this
  rw [hneg1, hneg2]
  have hpde := navierGreenH1_weak_pde hL hg hF_ext_c hv
  linarith

/-- **Weak-`H¹` Nonlinear Uniqueness in the Banach Ball:**
if `v ∈ H1Box3Vec L` has `v - embH1Vec g ∈ H1Nav0Box3`, value `v_C ∈ C(closedBox3, ℝ³)` in
`closedBall 0 (2 * R)`, and satisfies the weak-`H¹` nonlinear Navier–Lamé PDE, then
`v = weakNavierPolySolH1`! -/
theorem weakNavierPolySolH1_unique
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    {v : H1Box3Vec L} {v_C : C(closedBox3 L, R3)}
    (hv_bdry : v - embH1Vec L hL g hg1 ∈ H1Nav0Box3 L hL)
    (hv_norm : ‖v_C‖ ≤ 2 * navierPolyRadius L lam mu M_q N ω)
    (hv_val : ∀ d : Fin 3, h1ValLp L (v d) =
      (memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (continuous_extBox3Vec hL v_C))).toLp
        (fun x => extBox3Vec hL v_C x d))
    (hv_pde : ∀ φ ∈ H1Nav0Box3 L hL,
      navierCauchyBilinH1 L lam mu (v - embH1Vec L hL g hg1) φ -
        ω ^ 2 * navierL2InnerH1 L (v - embH1Vec L hL g hg1) φ +
        ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
          ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
            (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v_C)))).toLp
          (fun x => navierPolyNonlin N q (extBox3Vec hL v_C) x d),
          h1ValLp L (φ d)⟫_ℝ = 0) :
    v = weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall := by
  set F_v : R3 → R3 := navierPolyNonlin N q (extBox3Vec hL v_C)
  have hFv_c : Continuous F_v := continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL v_C)
  let r : H1Box3Vec L := (v - embH1Vec L hL g hg1) + navierGreenH1 hL lam mu ω F_v
  have hr_mem : r ∈ H1Nav0Box3 L hL :=
    Submodule.add_mem _ hv_bdry (navierGreenH1_mem_H1Nav0 hL hg hFv_c)
  have hr_pde : ∀ φ ∈ H1Nav0Box3 L hL,
      navierCauchyBilinH1 L lam mu r φ - ω ^ 2 * navierL2InnerH1 L r φ = 0 := fun φ hφ => by
    dsimp only [r]
    rw [navierCauchyBilinH1_add_left, navierL2InnerH1_add_left]
    have h1 := hv_pde φ hφ
    have h2 := navierGreenH1_weak_pde hL hg hFv_c hφ
    linarith
  have hr_zero : r = 0 := eq_zero_of_H1Nav0_weak_pde_zero hL hg hr_mem hr_pde
  have hv_eq_green : v = embH1Vec L hL g hg1 - navierGreenH1 hL lam mu ω F_v := by
    have h1 : (v - embH1Vec L hL g hg1) + navierGreenH1 hL lam mu ω F_v = 0 := hr_zero
    funext d
    have h2 := congrFun h1 d
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h2
    exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← h2]; abel))
  -- Now deduce `v_C` satisfies the Banach fixed-point equation on `closedBox3 L`!
  have hvC_fp : ∀ x : closedBox3 L,
      v_C x = g x.1 - navierGreenC L lam mu ω F_v x.1 := by
    -- Both sides are continuous on `closedBox3 L` and equal a.e. on `boxSetND b3 L`:
    have hae : ∀ d : Fin 3, (fun x : R3 => extBox3Vec hL v_C x d) =ᵐ[μBox3 L]
        (fun x : R3 => g x d - navierGreenC L lam mu ω F_v x d) := fun d => by
      have hL2 : h1ValLp L (v d) =
          (memLp_two_μBox3_of_continuous L
            ((hg1 d).continuous.sub ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
              (continuous_navierGreenC hL hg hFv_c)))).toLp
            (fun x => g x d - navierGreenC L lam mu ω F_v x d) := by
        rw [hv_eq_green]; simp only [Pi.sub_apply, map_sub, embH1Vec]
        rw [navier_h1ValLp_embH1 L hL (hg1 d), h1ValLp_navierGreenH1_eq hL hg hFv_c d]
        ext1
        have hc1 : Continuous (fun x => g x d) := (hg1 d).continuous
        have hc2 : Continuous (fun x => navierGreenC L lam mu ω F_v x d) :=
          (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (continuous_navierGreenC hL hg hFv_c)
        have hc3 : Continuous (fun x => g x d - navierGreenC L lam mu ω F_v x d) := hc1.sub hc2
        filter_upwards [MeasureTheory.Lp.coeFn_sub
            ((memLp_two_μBox3_of_continuous L hc1).toLp (fun x => g x d))
            ((memLp_two_μBox3_of_continuous L hc2).toLp _),
          (memLp_two_μBox3_of_continuous L hc1).coeFn_toLp,
          (memLp_two_μBox3_of_continuous L hc2).coeFn_toLp,
          (memLp_two_μBox3_of_continuous L hc3).coeFn_toLp] with x hs h1 h2 h3
        rw [hs, Pi.sub_apply, h1, h2, h3]
      have heq_lp := (hv_val d).symm.trans hL2
      have hc_l : Continuous (fun x => extBox3Vec hL v_C x d) :=
        (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (continuous_extBox3Vec hL v_C)
      have hc_r : Continuous (fun x => g x d - navierGreenC L lam mu ω F_v x d) :=
        (hg1 d).continuous.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (continuous_navierGreenC hL hg hFv_c))
      filter_upwards [(memLp_two_μBox3_of_continuous L hc_l).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L hc_r).coeFn_toLp,
        Filter.Eventually.of_forall (fun x =>
          congrFun (congrArg (fun f : MeasureTheory.Lp ℝ 2 (μBox3 L) => (f : R3 → ℝ)) heq_lp) x)]
        with x h1 h2 h3
      linarith
    have hcont_diff : Continuous (fun x : R3 =>
        extBox3Vec hL v_C x - (g x - navierGreenC L lam mu ω F_v x)) :=
      (continuous_extBox3Vec hL v_C).sub (hg_c.sub (continuous_navierGreenC hL hg hFv_c))
    -- Show `extBox3Vec v_C = g - navierGreenC F_v` everywhere on `closedBox3 L` via open interior
    -- + density of `Ioo (-L/2) (L/2)` in `Icc (-L/2) (L/2)`:
    have hzero_open : ∀ x : R3, (∀ j : Fin 3, -L / 2 < x j ∧ x j < L / 2) →
        extBox3Vec hL v_C x = g x - navierGreenC L lam mu ω F_v x := by
      intro x hx
      by_contra hne
      have hpos : 0 < ‖extBox3Vec hL v_C x - (g x - navierGreenC L lam mu ω F_v x)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      -- By continuity, nonzero on an open ball contained in `boxSetND b3 L`, contradicting a.e. 0:
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hcont_diff.continuousAt
        (‖extBox3Vec hL v_C x - (g x - navierGreenC L lam mu ω F_v x)‖ / 2) (by positivity)
      let margin : ℝ := min (min (min (x 0 + L / 2) (L / 2 - x 0))
        (min (x 1 + L / 2) (L / 2 - x 1))) (min (x 2 + L / 2) (L / 2 - x 2))
      have hmargin_pos : 0 < margin := by
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        dsimp only [margin]
        exact lt_min (lt_min (lt_min (by linarith) (by linarith))
          (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by linarith))
      let δ : ℝ := min r₀ (margin / 2)
      have hδ_pos : 0 < δ := lt_min hr₀_pos (by positivity)
      have hball_sub : Metric.ball x δ ⊆ boxSetND b3 L := fun y hy j => by
        have hdist : |y j - x j| < δ := by
          have h1 : ‖y - x‖ < δ := by simpa [dist_eq_norm] using hy
          have h2 : |y j - x j| ≤ ‖y - x‖ := by
            have := PiLp.norm_apply_le (y - x) j; simpa [Real.norm_eq_abs] using this
          linarith
        have hδm : δ ≤ margin / 2 := min_le_right _ _
        have hmj : margin ≤ x j + L / 2 ∧ margin ≤ L / 2 - x j := by
          fin_cases j
          · exact ⟨(min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
              (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))⟩
          · exact ⟨(min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
              (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
          · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
              (min_le_right _ _).trans (min_le_right _ _)⟩
        rw [sl_inner_b3]
        have habs := abs_lt.mp hdist
        exact ⟨by linarith, by linarith⟩
      have hae_vec : (fun y : R3 => extBox3Vec hL v_C y) =ᵐ[μBox3 L]
          (fun y : R3 => g y - navierGreenC L lam mu ω F_v y) := by
        filter_upwards [hae 0, hae 1, hae 2] with y h0 h1 h2
        ext d; fin_cases d
        · exact h0
        · exact h1
        · exact h2
      have hvol_pos : 0 < μBox3 L (Metric.ball x δ) := by
        rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hball_sub]
        exact Metric.measure_ball_pos volume x hδ_pos
      have hbad : Metric.ball x δ ⊆
          {y : R3 | extBox3Vec hL v_C y ≠ g y - navierGreenC L lam mu ω F_v y} := by
        intro y hy heq
        have hlt : dist y x < r₀ := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
        have hd := hr₀ hlt
        rw [heq, sub_self, dist_zero_left] at hd
        linarith
      have hnull :
          μBox3 L {y : R3 | extBox3Vec hL v_C y ≠ g y - navierGreenC L lam mu ω F_v y} = 0 :=
        hae_vec
      exact (ne_of_gt hvol_pos) (measure_mono_null hbad hnull)
    intro x
    -- Approximate `x ∈ closedBox3 L` by interior points `(1 - 1/(k+2)) • x`:
    have htend : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) • x.1) atTop (𝓝 x.1) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using h1.smul (tendsto_const_nhds (x := x.1))
    have hmem_open : ∀ k : ℕ, ∀ j : Fin 3,
        -L / 2 < ((1 - 1 / ((k : ℝ) + 2)) • x.1) j ∧ ((1 - 1 / ((k : ℝ) + 2)) • x.1) j < L / 2 := by
      intro k j
      have hc_pos : 0 < 1 - 1 / ((k : ℝ) + 2) := by
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
        linarith
      have hc_lt1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hxj : -L / 2 ≤ x.1 j ∧ x.1 j ≤ L / 2 := by
        rcases x.2 with ⟨c, hc, hcx⟩
        have hcj : x.1 j = c j := by
          rw [← hcx, ← sl_inner_b3 j, boxCoordEquiv_inner]
        rw [hcj]
        exact hc j (Set.mem_univ j)
      simp only [PiLp.smul_apply, smul_eq_mul]
      constructor <;> nlinarith
    have hseq : ∀ k : ℕ, extBox3Vec hL v_C ((1 - 1 / ((k : ℝ) + 2)) • x.1) =
        g ((1 - 1 / ((k : ℝ) + 2)) • x.1) -
          navierGreenC L lam mu ω F_v ((1 - 1 / ((k : ℝ) + 2)) • x.1) := fun k =>
      hzero_open _ (hmem_open k)
    have hlim := tendsto_nhds_unique
      ((continuous_extBox3Vec hL v_C).continuousAt.tendsto.comp htend)
      (Tendsto.congr (fun k => (hseq k).symm)
        ((hg_c.sub (continuous_navierGreenC hL hg hFv_c)).continuousAt.tendsto.comp htend))
    rw [extBox3Vec_eq_on hL v_C x.2] at hlim
    exact hlim
  -- By uniqueness of the Banach fixed point, `v_C = weakNavierPolySolCB`:
  have hvC_eq : v_C = weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall :=
    (exists_unique_navierPoly_fixedPoint_CB hL hg hMq hq_c hq_b
      (restrictBox3Vec L g hg_c) hsmall).choose_spec.2 v_C ⟨hv_norm, hvC_fp⟩
  rw [hv_eq_green]
  unfold weakNavierPolySolH1
  simp only [F_v, hvC_eq]

/-- **Weak-`H¹` Boundary Traction Functional** `⟨σ(u_q)ν, w⟩_{∂Q_L}` paired with `w ∈ H1Box3Vec L`
for the realizable weak-`H¹` nonlinear solution `u_q(g)`. -/
noncomputable def weakNavierTractionPairing
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    (w : H1Box3Vec L) : ℝ :=
  navierCauchyBilinH1 L lam mu (weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall) w -
  ω ^ 2 * navierL2InnerH1 L (weakNavierPolySolH1 hL hg hMq hq_c hq_b g hg1 hg_c hsmall) w +
  ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
    ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
      (continuous_navierPolyNonlin hq_c
        (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)))).toLp
    (fun x => navierPolyNonlin N q
      (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d),
    h1ValLp L (w d)⟫_ℝ

/-- **Boundary-Trace Invariance of `weakNavierTractionPairing`:**
for any `v ∈ H1Nav0Box3 L hL`, shifting the test field by `v` changes `weakNavierTractionPairing`
only by the background `g`-term (independent of `q`), confirming pure boundary dependence! -/
theorem weakNavierTractionPairing_add_H1Nav0
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    (w : H1Box3Vec L) {v : H1Box3Vec L} (hv : v ∈ H1Nav0Box3 L hL) :
    weakNavierTractionPairing hL hg hMq hq_c hq_b g hg1 hg_c hsmall (w + v) -
      weakNavierTractionPairing hL hg hMq hq_c hq_b g hg1 hg_c hsmall w =
    navierCauchyBilinH1 L lam mu (embH1Vec L hL g hg1) v -
      ω ^ 2 * navierL2InnerH1 L (embH1Vec L hL g hg1) v := by
  unfold weakNavierTractionPairing
  rw [navierCauchyBilinH1_add_right, navierL2InnerH1_add_right]
  have hsum_add : ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierPolyNonlin hq_c
            (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)))).toLp
        (fun x => navierPolyNonlin N q
          (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d),
        h1ValLp L ((w + v) d)⟫_ℝ =
      (∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierPolyNonlin hq_c
            (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)))).toLp
        (fun x => navierPolyNonlin N q
          (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d),
        h1ValLp L (w d)⟫_ℝ) +
      (∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierPolyNonlin hq_c
            (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)))).toLp
        (fun x => navierPolyNonlin N q
          (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d),
        h1ValLp L (v d)⟫_ℝ) := by
    simp only [Pi.add_apply, map_add, inner_add_right, Finset.sum_add_distrib]
  rw [hsum_add]
  have hpde := weakNavierPolySolH1_sub_g_weak_pde hL hg hMq hq_c hq_b g hg1 hg_c hsmall hv
  rw [navierCauchyBilinH1_sub_left, navierL2InnerH1_sub_left] at hpde
  linarith

/-- **Physical Weak-`H¹` Navier-Slip Cauchy Measurement Map `weakNavierCauchyMap`:**
exact Betti-reciprocity boundary Cauchy pairing on `∂Q_L`:
$$\Lambda_q(g, w) := \langle \sigma(u_q)\nu,\, w\rangle_{\partial Q_L}
  - \int_{\partial Q_L} \sigma_{\nu\nu}(w)\, (u_q)_\nu\, dS,$$
combining the measured weak-`H¹` boundary traction `σ(u_q)ν` and the measured boundary normal
displacement `(u_q)_ν` on `∂Q_L`! -/
noncomputable def weakNavierCauchyMap
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    (w : R3 → R3) (hw1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => w x d)) : ℝ :=
  weakNavierTractionPairing hL hg hMq hq_c hq_b g hg1 hg_c hsmall (embH1Vec L hL w hw1) -
  navierNormalTractionPairing L lam mu w (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)

/-- **Exact Betti-Reciprocity Representation of `weakNavierCauchyMap`:**
for any `C²` test wave `w` solving `navierLameOp lam mu ω w = 0` on `boxSetND b3 L`:
$$\Lambda_q(g, w) = \bigl(a_{\lambda,\mu}(g, w) - \omega^2 \langle g, w\rangle
  - \int_{\partial Q_L} \sigma_{\nu\nu}(w) g_\nu\, dS\bigr)
  + \int_{Q_L} \langle \mathcal{N}_q(u_q)(x), w(x)\rangle\, dx.$$ -/
theorem weakNavierCauchyMap_eq
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    {w : R3 → R3} (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
    (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0) :
    weakNavierCauchyMap hL hg hMq hq_c hq_b g hg1 hg_c hsmall w
        (fun d => (hw2 d).of_le (by norm_num)) =
      (navierCauchyBilinH1 L lam mu (embH1Vec L hL g hg1)
          (embH1Vec L hL w (fun d => (hw2 d).of_le (by norm_num))) -
       ω ^ 2 * navierL2InnerH1 L (embH1Vec L hL g hg1)
          (embH1Vec L hL w (fun d => (hw2 d).of_le (by norm_num))) -
       navierNormalTractionPairing L lam mu w g) +
      ∫ x in boxSetND b3 L,
        ⟪navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x, w x⟫_ℝ := by
  set hw1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => w x d) := fun d => (hw2 d).of_le (by norm_num)
  set F_ext : R3 → R3 :=
    navierPolyNonlin N q (extBox3Vec hL (weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall))
  have hF_ext_c : Continuous F_ext :=
    continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL _)
  have hgreen := navierCauchyBilinH1_navierGreenH1_eq hL hg hF_ext_c hw2
  have hlame0 : ∫ x in boxSetND b3 L,
      ⟪navierGreenC L lam mu ω F_ext x, navierLameOp lam mu ω w x⟫_ℝ = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [hw_sol x hx, inner_zero_right]
  rw [hlame0, zero_add] at hgreen
  -- Linearity of `navierNormalTractionPairing` on `u_C = g - navierGreenC F_ext`:
  have hbdry_sub : navierNormalTractionPairing L lam mu w
        (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) =
      navierNormalTractionPairing L lam mu w g -
      navierNormalTractionPairing L lam mu w (navierGreenC L lam mu ω F_ext) := by
    unfold navierNormalTractionPairing
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hint_cb : ∀ {h : (Fin 2 → ℝ) → ℝ}, Continuous h →
        IntegrableOn h (boxCube 2 L) volume := fun {h} hh => by
      have hcb : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      exact (hh.continuousOn.integrableOn_compact hcb).mono_set fun y hy i hi =>
        Set.Ioc_subset_Icc_self (hy i hi)
    have hstress_c : Continuous (navierNormalStress lam mu w d) :=
      (continuous_const.mul (continuous_dirDerivR b3 d (hw1 d))).add
        (continuous_const.mul (sl_cont_finset_sum _ fun j _ => continuous_dirDerivR b3 j (hw1 j)))
    have hcg_d : Continuous (fun x => g x d) := (hw1 d |> fun _ => (hg1 d).continuous)
    have hcG_d : Continuous (fun x => navierGreenC L lam mu ω F_ext x d) :=
      (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (continuous_navierGreenC hL hg hF_ext_c)
    have hint_g : IntegrableOn (fun y : Fin 2 → ℝ =>
        navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) * g (boxPoint b3 d (L / 2) y) d -
        navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) * g (boxPoint b3 d (-L / 2) y) d)
        (boxCube 2 L) volume :=
      hint_cb (((hstress_c.comp (continuous_boxPoint b3 d (L / 2))).mul
          (hcg_d.comp (continuous_boxPoint b3 d (L / 2)))).sub
        ((hstress_c.comp (continuous_boxPoint b3 d (-L / 2))).mul
          (hcg_d.comp (continuous_boxPoint b3 d (-L / 2)))))
    have hint_G : IntegrableOn (fun y : Fin 2 → ℝ =>
        navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) *
          navierGreenC L lam mu ω F_ext (boxPoint b3 d (L / 2) y) d -
        navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) *
          navierGreenC L lam mu ω F_ext (boxPoint b3 d (-L / 2) y) d)
        (boxCube 2 L) volume :=
      hint_cb (((hstress_c.comp (continuous_boxPoint b3 d (L / 2))).mul
          (hcG_d.comp (continuous_boxPoint b3 d (L / 2)))).sub
        ((hstress_c.comp (continuous_boxPoint b3 d (-L / 2))).mul
          (hcG_d.comp (continuous_boxPoint b3 d (-L / 2)))))
    rw [← MeasureTheory.integral_sub hint_g hint_G]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    simp only [weakNavierPolySolC, PiLp.sub_apply]; ring
  -- Evaluate the `L²` nonlinear pairing against `embH1Vec L hL w hw1`:
  have hnonlin_int : ∑ d : Fin 3, ⟪(memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierPolyNonlin hq_c
            (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)))).toLp
        (fun x => navierPolyNonlin N q
          (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d),
        h1ValLp L (embH1Vec L hL w hw1 d)⟫_ℝ =
      ∫ x in boxSetND b3 L,
        ⟪navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x, w x⟫_ℝ := by
    have hcomp : ∀ d : Fin 3,
        ⟪(memLp_two_μBox3_of_continuous L
          ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
            (continuous_navierPolyNonlin hq_c
              (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)))).toLp
          (fun x => navierPolyNonlin N q
            (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d),
          h1ValLp L (embH1Vec L hL w hw1 d)⟫_ℝ =
        ∫ x in boxSetND b3 L,
          navierPolyNonlin N q
            (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d * w x d := fun d => by
      rw [MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      have hcn_d : Continuous (fun x => navierPolyNonlin N q
          (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d) :=
        (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierPolyNonlin hq_c
            (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall))
      filter_upwards [(memLp_two_μBox3_of_continuous L hcn_d).coeFn_toLp,
        h1ValLp_embH1_coeFn L hL (fun x => w x d) (hw1 d)] with x h1 h2
      change inner ℝ _ (h1ValLp L (embH1 L hL (fun y => w y d) (hw1 d)) x) = _
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [hcomp]
    rw [← sl_integral_finset_sum _ fun d _ =>
      integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => navierPolyNonlin N q
          (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x d * w x d)
        (((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierPolyNonlin hq_c
            (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall))).mul
          (hw1 d).continuous)]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun d _ => by simp only [star_trivial]; ring
  unfold weakNavierCauchyMap weakNavierTractionPairing weakNavierPolySolH1
  rw [navierCauchyBilinH1_sub_left, navierL2InnerH1_sub_left, hbdry_sub, hnonlin_int]
  linarith [hgreen]

/-- **Exact Zero-Residual Betti–Alessandrini Identity for `weakNavierCauchyMap`:**
for any two polynomial nonlinearities `q, p`, any small `C¹` Navier-slip background `g`, and
any `C²` solution `w` of `navierLameOp lam mu ω w = 0` on `Q_L`:
$$\Lambda_q(g, w) - \Lambda_p(g, w) =
\int_{Q_L} \langle \mathcal{N}_q(u_q) - \mathcal{N}_p(u_p),\, w\rangle\, dx.$$ -/
theorem weakNavierCauchyMap_sub_eq
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d))
    (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    {w : R3 → R3} (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
    (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0) :
    weakNavierCauchyMap hL hg hMq hq_c hq_b g hg1 hg_c hsmall w
        (fun d => (hw2 d).of_le (by norm_num)) -
    weakNavierCauchyMap hL hg hMq hp_c hp_b g hg1 hg_c hsmall w
        (fun d => (hw2 d).of_le (by norm_num)) =
    ∫ x in boxSetND b3 L,
      ⟪navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x -
        navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsmall) x, w x⟫_ℝ := by
  rw [weakNavierCauchyMap_eq hL hg hMq hq_c hq_b g hg1 hg_c hsmall hw2 hw_sol,
    weakNavierCauchyMap_eq hL hg hMq hp_c hp_b g hg1 hg_c hsmall hw2 hw_sol]
  have hw_c : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hw2 d).continuous
  have h1 := integrableOn_boxSetND_of_continuousR b3 L
    ((continuous_navierPolyNonlin hq_c
      (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)).inner hw_c)
  have h2 := integrableOn_boxSetND_of_continuousR b3 L
    ((continuous_navierPolyNonlin hp_c
      (continuous_weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsmall)).inner hw_c)
  have hsub : (∫ x in boxSetND b3 L,
      ⟪navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x, w x⟫_ℝ) -
    (∫ x in boxSetND b3 L,
      ⟪navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsmall) x, w x⟫_ℝ) =
    ∫ x in boxSetND b3 L,
      ⟪navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x -
        navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsmall) x, w x⟫_ℝ := by
    rw [← MeasureTheory.integral_sub h1 h2]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
      (inner_sub_left _ _ _).symm
  linarith

/-- **Matched-Lower-Order `O(r^{2m+3})` Nonlinearity Approximation Bound:**
if `q_j = p_j` on `closedBox3 L` for all `j ∈ Icc 1 (m - 1)` (`m ∈ Icc 1 N`),
and `‖g|_{closedBox3}‖ ≤ r ≤ R`,
then pointwise on `closedBox3 L`:
$$\|\mathcal{N}_q(u_q) - \mathcal{N}_p(u_p) - (q_m - p_m)\|g\|^{2m} g\|
  \le C_{\text{rem}}(N, M_q, G_{\text{bd}})\, r^{2m + 3}!$$ -/
theorem norm_navierPolyNonlin_sub_main_le
    {L lam mu ω M_q r : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    (g : R3 → R3) (hg_c : Continuous g)
    (hr_le : ‖restrictBox3Vec L g hg_c‖ ≤ r)
    (hr_rad : r ≤ navierPolyRadius L lam mu M_q N ω) :
    let hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω :=
      hr_le.trans hr_rad
    ∀ x ∈ closedBox3 L,
      ‖(navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x -
        navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsmall) x) -
        (q m x - p m x) • (‖g x‖ ^ (2 * m) • g x)‖ ≤
      (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
        (navierGreenBoundConst L lam mu ω + 1)) * r ^ (2 * m + 3) := by
  intro hsmall x hx
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
  have hr_nn : 0 ≤ r := (norm_nonneg _).trans hr_le
  have h2r_le1 : 2 * r ≤ 1 := by
    linarith [hr_rad, two_mul_navierPolyRadius_le_one L lam mu M_q N ω]
  have hG_nn : 0 ≤ navierGreenBoundConst L lam mu ω :=
    navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hg.1.le
  set uq_CB := weakNavierPolySolCB hL hg hMq hq_c hq_b g hg_c hsmall
  set up_CB := weakNavierPolySolCB hL hg hMq hp_c hp_b g hg_c hsmall
  set uq := weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall
  set up := weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsmall
  have huq_bd : ‖uq_CB‖ ≤ 2 * r :=
    (norm_weakNavierPolySolCB_le_two_mul hL hg hMq hq_c hq_b g hg_c hsmall).trans (by linarith)
  have hup_bd : ‖up_CB‖ ≤ 2 * r :=
    (norm_weakNavierPolySolCB_le_two_mul hL hg hMq hp_c hp_b g hg_c hsmall).trans (by linarith)
  have hG_bd_const := navierPolyRadius_contraction_sq hL hg.2.1 hg.2.2.1 hMq N hg.1.le
  -- Step 1: Bound `‖uq_CB - up_CB‖ ≤ 4 * G * N * M_q * (2*r)^{2m+1}` using `hmatch`:
  have hdiff_uq_up : ‖uq_CB - up_CB‖ ≤
      4 * navierGreenBoundConst L lam mu ω * ((N : ℝ) * M_q) * (2 * r) ^ (2 * m + 1) := by
    have heq_cb : uq_CB - up_CB =
        -(navierGreenCB hL hg
          (fun y => navierPolyNonlin N q (extBox3Vec hL uq_CB) y -
            navierPolyNonlin N p (extBox3Vec hL up_CB) y)
          ((continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL uq_CB)).sub
            (continuous_navierPolyNonlin hp_c (continuous_extBox3Vec hL up_CB)))) := by
      refine ContinuousMap.ext fun y => ?_
      have h1 := (weakNavierPolySolCB_spec hL hg hMq hq_c hq_b g hg_c hsmall).2 y
      have h2 := (weakNavierPolySolCB_spec hL hg hMq hp_c hp_b g hg_c hsmall).2 y
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_neg, Pi.sub_apply, Pi.neg_apply,
        navierGreenCB, ContinuousMap.coe_mk]
      rw [h1, h2, navierGreenC_sub hL hg
        (continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL uq_CB))
        (continuous_navierPolyNonlin hp_c (continuous_extBox3Vec hL up_CB))]
      abel
    have hpt_bd : ∀ y ∈ closedBox3 L,
        ‖navierPolyNonlin N q (extBox3Vec hL uq_CB) y -
          navierPolyNonlin N p (extBox3Vec hL up_CB) y‖ ≤
        2 * (N : ℝ) * M_q * (2 * r) ^ (2 * m + 1) +
        (N : ℝ) * (2 * (N : ℝ) + 1) * M_q * (2 * navierPolyRadius L lam mu M_q N ω) ^ 2 *
          ‖uq_CB - up_CB‖ := fun y hy => by
      have htri : navierPolyNonlin N q (extBox3Vec hL uq_CB) y -
            navierPolyNonlin N p (extBox3Vec hL up_CB) y =
          (navierPolyNonlin N q (extBox3Vec hL uq_CB) y -
            navierPolyNonlin N p (extBox3Vec hL uq_CB) y) +
          (navierPolyNonlin N p (extBox3Vec hL uq_CB) y -
            navierPolyNonlin N p (extBox3Vec hL up_CB) y) := by abel
      rw [htri]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · -- First part: `∑_{j=m}^N (q_j - p_j) ‖u_q‖^{2j} u_q` (since `j < m` vanishes by `hmatch`!):
        unfold navierPolyNonlin
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j ∈ Finset.Icc 1 N,
              ‖q j y • (‖extBox3Vec hL uq_CB y‖ ^ (2 * j) • extBox3Vec hL uq_CB y) -
                p j y • (‖extBox3Vec hL uq_CB y‖ ^ (2 * j) • extBox3Vec hL uq_CB y)‖
            ≤ ∑ _j ∈ Finset.Icc 1 N, 2 * M_q * (2 * r) ^ (2 * m + 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              by_cases hjm : j < m
              · have hmem : j ∈ Finset.Icc 1 (m - 1) :=
                  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩
                rw [hmatch j hmem y hy, sub_self, norm_zero]; positivity
              · have hge : m ≤ j := by omega
                rw [← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
                have hqp : |q j y - p j y| ≤ 2 * M_q := by
                  have h1 := hq_b j hj y hy; have h2 := hp_b j hj y hy
                  have := abs_sub (q j y) (p j y); linarith
                have hu_y : ‖extBox3Vec hL uq_CB y‖ ≤ 2 * r :=
                  (norm_extBox3Vec_le_norm hL uq_CB y).trans huq_bd
                have hpow : ‖extBox3Vec hL uq_CB y‖ ^ (2 * j) * ‖extBox3Vec hL uq_CB y‖ ≤
                    (2 * r) ^ (2 * m + 1) := by
                  calc ‖extBox3Vec hL uq_CB y‖ ^ (2 * j) * ‖extBox3Vec hL uq_CB y‖
                      = ‖extBox3Vec hL uq_CB y‖ ^ (2 * j + 1) := by rw [pow_succ]
                    _ ≤ (2 * r) ^ (2 * j + 1) := pow_le_pow_left₀ (norm_nonneg _) hu_y _
                    _ ≤ (2 * r) ^ (2 * m + 1) :=
                      pow_le_pow_of_le_one (by positivity) h2r_le1 (by omega)
                exact mul_le_mul hqp hpow (by positivity) (by positivity)
          _ = 2 * (N : ℝ) * M_q * (2 * r) ^ (2 * m + 1) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring
      · -- Second part: Lipschitz of `navierPolyNonlin N p`:
        exact (norm_navierPolyNonlin_sub_le hMq
          (by linarith [navierPolyRadius_pos hL hg.2.1 hg.2.2.1 hMq N hg.1.le])
          (two_mul_navierPolyRadius_le_one L lam mu M_q N ω)
          (fun j hj => hp_b j hj y hy)
          ((norm_extBox3Vec_le_norm hL uq_CB y).trans (huq_bd.trans (by linarith)))
          ((norm_extBox3Vec_le_norm hL up_CB y).trans (hup_bd.trans (by linarith)))).trans
          (mul_le_mul_of_nonneg_left (norm_extBox3Vec_sub_le hL uq_CB up_CB y) (by positivity))
    have hnorm_le : ‖uq_CB - up_CB‖ ≤
        navierGreenBoundConst L lam mu ω * (2 * (N : ℝ) * M_q * (2 * r) ^ (2 * m + 1)) +
        (1 / 2) * ‖uq_CB - up_CB‖ := by
      have hnorm_eq : ‖uq_CB - up_CB‖ = ‖navierGreenCB hL hg
          (fun y => navierPolyNonlin N q (extBox3Vec hL uq_CB) y -
            navierPolyNonlin N p (extBox3Vec hL up_CB) y)
          ((continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL uq_CB)).sub
            (continuous_navierPolyNonlin hp_c (continuous_extBox3Vec hL up_CB)))‖ := by
        rw [heq_cb, norm_neg]
      have hG := norm_navierGreenCB_le hL hg (by positivity)
        ((continuous_navierPolyNonlin hq_c (continuous_extBox3Vec hL uq_CB)).sub
          (continuous_navierPolyNonlin hp_c (continuous_extBox3Vec hL up_CB))) hpt_bd
      refine hnorm_eq.le.trans (hG.trans ?_)
      rw [mul_add]
      refine add_le_add le_rfl ?_
      calc navierGreenBoundConst L lam mu ω *
            ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q * (2 * navierPolyRadius L lam mu M_q N ω) ^ 2 *
              ‖uq_CB - up_CB‖)
          = (navierGreenBoundConst L lam mu ω * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) *
              (2 * navierPolyRadius L lam mu M_q N ω) ^ 2) * ‖uq_CB - up_CB‖ := by ring
        _ ≤ (1 / 2) * ‖uq_CB - up_CB‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  -- Step 2: Decompose target at `x ∈ closedBox3 L` into 3 clean terms:
  -- (A) `N_p(u_q) - N_p(u_p)` ≤ `N(2N+1) M_q (2r)^2 ‖u_q - u_p‖`
  -- (B) `∑_{j>m} (q_j - p_j) ‖u_q‖^{2j} u_q` ≤ `2 N M_q (2r)^{2m+3}`
  -- (C) `(q_m - p_m) (‖u_q‖^{2m} u_q - ‖g‖^{2m} g)` ≤ `2 M_q (2m+1) (2r)^{2m} ‖u_q - g‖`
  have huq_x : ‖uq x‖ ≤ 2 * r := by
    dsimp only [uq]
    rw [weakNavierPolySolC_eq_on_closedBox3 hL hg hMq hq_c hq_b g hg_c hsmall hx]
    exact (ContinuousMap.norm_coe_le_norm uq_CB ⟨x, hx⟩).trans huq_bd
  have hup_x : ‖up x‖ ≤ 2 * r := by
    dsimp only [up]
    rw [weakNavierPolySolC_eq_on_closedBox3 hL hg hMq hp_c hp_b g hg_c hsmall hx]
    exact (ContinuousMap.norm_coe_le_norm up_CB ⟨x, hx⟩).trans hup_bd
  have hg_x : ‖g x‖ ≤ 2 * r := by
    have h1 : ‖g x‖ ≤ ‖restrictBox3Vec L g hg_c‖ :=
      ContinuousMap.norm_coe_le_norm (restrictBox3Vec L g hg_c) ⟨x, hx⟩
    linarith
  have hsplit : (navierPolyNonlin N q uq x - navierPolyNonlin N p up x) -
        (q m x - p m x) • (‖g x‖ ^ (2 * m) • g x) =
      (navierPolyNonlin N p uq x - navierPolyNonlin N p up x) +
      ((navierPolyNonlin N q uq x - navierPolyNonlin N p uq x) -
        (q m x - p m x) • (‖uq x‖ ^ (2 * m) • uq x)) +
      (q m x - p m x) • (‖uq x‖ ^ (2 * m) • uq x - ‖g x‖ ^ (2 * m) • g x) := by
    rw [smul_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  set K : ℝ := (N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1
  set G1 : ℝ := navierGreenBoundConst L lam mu ω + 1
  have hK_ge1 : 1 ≤ K := by
    dsimp only [K]; linarith [show 0 ≤ (N : ℝ) * (2 * (N : ℝ) + 1) * M_q by positivity]
  have hG1_ge1 : 1 ≤ G1 := by dsimp only [G1]; linarith
  have hpow2 : (2 * r) ^ (2 * m + 3) = 2 ^ (2 * m + 3) * r ^ (2 * m + 3) := mul_pow 2 r _
  -- Term A:
  have hA : ‖navierPolyNonlin N p uq x - navierPolyNonlin N p up x‖ ≤
      4 * K ^ 2 * G1 * (2 * r) ^ (2 * m + 3) := by
    have hux : ‖uq x - up x‖ ≤ ‖uq_CB - up_CB‖ := by
      dsimp only [uq, up]
      rw [weakNavierPolySolC_eq_on_closedBox3 hL hg hMq hq_c hq_b g hg_c hsmall hx,
        weakNavierPolySolC_eq_on_closedBox3 hL hg hMq hp_c hp_b g hg_c hsmall hx]
      exact ContinuousMap.norm_coe_le_norm (uq_CB - up_CB) ⟨x, hx⟩
    have h1 := (norm_navierPolyNonlin_sub_le hMq (by positivity) h2r_le1
      (fun j hj => hp_b j hj x hx) huq_x hup_x).trans
      (mul_le_mul_of_nonneg_left (hux.trans hdiff_uq_up) (by positivity))
    have hNM_le : (N : ℝ) * M_q ≤ K := by
      dsimp only [K]; have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith [mul_nonneg hN hMq]
    have hK0_le : (N : ℝ) * (2 * (N : ℝ) + 1) * M_q ≤ K := by dsimp only [K]; linarith
    calc ‖navierPolyNonlin N p uq x - navierPolyNonlin N p up x‖
        ≤ (N : ℝ) * (2 * (N : ℝ) + 1) * M_q * (2 * r) ^ 2 *
            (4 * navierGreenBoundConst L lam mu ω * ((N : ℝ) * M_q) * (2 * r) ^ (2 * m + 1)) := h1
      _ = 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) * ((N : ℝ) * M_q) *
            navierGreenBoundConst L lam mu ω * ((2 * r) ^ 2 * (2 * r) ^ (2 * m + 1)) := by ring
      _ = 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q) * ((N : ℝ) * M_q) *
            navierGreenBoundConst L lam mu ω * (2 * r) ^ (2 * m + 3) := by
            rw [← pow_add]; congr 2; omega
      _ ≤ 4 * K * K * G1 * (2 * r) ^ (2 * m + 3) := by
            have hG_le : navierGreenBoundConst L lam mu ω ≤ G1 := by dsimp only [G1]; linarith
            gcongr
      _ = 4 * K ^ 2 * G1 * (2 * r) ^ (2 * m + 3) := by ring
  -- Term B (`j > m`):
  have hB : ‖(navierPolyNonlin N q uq x - navierPolyNonlin N p uq x) -
        (q m x - p m x) • (‖uq x‖ ^ (2 * m) • uq x)‖ ≤
      2 * K * (2 * r) ^ (2 * m + 3) := by
    have hsum_eq : (navierPolyNonlin N q uq x - navierPolyNonlin N p uq x) -
          (q m x - p m x) • (‖uq x‖ ^ (2 * m) • uq x) =
        ∑ j ∈ (Finset.Icc 1 N).erase m, (q j x - p j x) • (‖uq x‖ ^ (2 * j) • uq x) := by
      unfold navierPolyNonlin
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hm]
      have hterm : ∀ j ∈ Finset.Icc 1 N,
          q j x • (‖uq x‖ ^ (2 * j) • uq x) - p j x • (‖uq x‖ ^ (2 * j) • uq x) =
          (q j x - p j x) • (‖uq x‖ ^ (2 * j) • uq x) := fun j _ => (sub_smul _ _ _).symm
      rw [Finset.sum_congr rfl fun j hj => hterm j (Finset.mem_of_mem_erase hj), hterm m hm]
      abel
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ (Finset.Icc 1 N).erase m, ‖(q j x - p j x) • (‖uq x‖ ^ (2 * j) • uq x)‖
        ≤ ∑ _j ∈ (Finset.Icc 1 N).erase m, 2 * M_q * (2 * r) ^ (2 * m + 3) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_mem : j ∈ Finset.Icc 1 N := Finset.mem_of_mem_erase hj
          have hj_ne : j ≠ m := Finset.ne_of_mem_erase hj
          by_cases hjm : j < m
          · have h1 : j ∈ Finset.Icc 1 (m - 1) :=
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj_mem).1, by omega⟩
            rw [hmatch j h1 x hx, sub_self, zero_smul, norm_zero]; positivity
          · have hge : m + 1 ≤ j := by omega
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
            have hqp : |q j x - p j x| ≤ 2 * M_q := by
              have h1 := hq_b j hj_mem x hx; have h2 := hp_b j hj_mem x hx
              have := abs_sub (q j x) (p j x); linarith
            have hpow : ‖uq x‖ ^ (2 * j) * ‖uq x‖ ≤ (2 * r) ^ (2 * m + 3) := by
              calc ‖uq x‖ ^ (2 * j) * ‖uq x‖ = ‖uq x‖ ^ (2 * j + 1) := by rw [pow_succ]
                _ ≤ (2 * r) ^ (2 * j + 1) := pow_le_pow_left₀ (norm_nonneg _) huq_x _
                _ ≤ (2 * r) ^ (2 * m + 3) :=
                    pow_le_pow_of_le_one (by positivity) h2r_le1 (by omega)
            exact mul_le_mul hqp hpow (by positivity) (by positivity)
      _ ≤ (N : ℝ) * (2 * M_q * (2 * r) ^ (2 * m + 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.Icc 1 N).erase m).card : ℝ) ≤ (N : ℝ) := by
            have h1 : ((Finset.Icc 1 N).erase m).card ≤ (Finset.Icc 1 N).card :=
              Finset.card_erase_le
            have h2 : (Finset.Icc 1 N).card = N := by simp
            exact_mod_cast h1.trans_eq h2
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 2 * K * (2 * r) ^ (2 * m + 3) := by
          have hNM_le : (N : ℝ) * M_q ≤ K := by
            dsimp only [K]; have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith [mul_nonneg hN hMq]
          have h1 : (N : ℝ) * (2 * M_q) ≤ 2 * K := by linarith
          calc (N : ℝ) * (2 * M_q * (2 * r) ^ (2 * m + 3))
              = ((N : ℝ) * (2 * M_q)) * (2 * r) ^ (2 * m + 3) := by ring
            _ ≤ (2 * K) * (2 * r) ^ (2 * m + 3) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
  -- Term C (`‖uq‖^{2m} uq - ‖g‖^{2m} g`):
  have hC : ‖(q m x - p m x) • (‖uq x‖ ^ (2 * m) • uq x - ‖g x‖ ^ (2 * m) • g x)‖ ≤
      2 * K ^ 2 * G1 * (2 * r) ^ (2 * m + 3) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hqp : |q m x - p m x| ≤ 2 * M_q := by
      have h1 := hq_b m hm x hx; have h2 := hp_b m hm x hx
      have := abs_sub (q m x) (p m x); linarith
    have hlip := norm_pow_smul_sub_le hm1 (by positivity) huq_x hg_x
    have hrem : ‖uq x - g x‖ ≤ navierGreenBoundConst L lam mu ω * ((N : ℝ) * M_q * (2 * r) ^ 3) :=
      (norm_weakNavierPolySolC_sub_g_le hL hg hMq hq_c hq_b g hg_c hsmall x).trans (by gcongr)
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans hm1 hmN)
    have hmN_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    have hfactor1 : (2 * (m : ℝ) + 1) * M_q ≤ K := by
      dsimp only [K]
      have h1 : (2 * (m : ℝ) + 1) * M_q ≤ (2 * (N : ℝ) + 1) * M_q := by gcongr
      have h2 : (2 * (N : ℝ) + 1) * M_q ≤ (N : ℝ) * (2 * (N : ℝ) + 1) * M_q := by
        nlinarith [show 0 ≤ (2 * (N : ℝ) + 1) * M_q by positivity]
      linarith
    have hNM_le : (N : ℝ) * M_q ≤ K := by
      dsimp only [K]; have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith [mul_nonneg hN hMq]
    have hG_le : navierGreenBoundConst L lam mu ω ≤ G1 := by dsimp only [G1]; linarith
    calc |q m x - p m x| * ‖‖uq x‖ ^ (2 * m) • uq x - ‖g x‖ ^ (2 * m) • g x‖
        ≤ (2 * M_q) * ((2 * (m : ℝ) + 1) * (2 * r) ^ (2 * m) *
            (navierGreenBoundConst L lam mu ω * ((N : ℝ) * M_q * (2 * r) ^ 3))) :=
          mul_le_mul hqp (hlip.trans (mul_le_mul_of_nonneg_left hrem (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = 2 * ((2 * (m : ℝ) + 1) * M_q) * ((N : ℝ) * M_q) * navierGreenBoundConst L lam mu ω *
            ((2 * r) ^ (2 * m) * (2 * r) ^ 3) := by ring
      _ = 2 * ((2 * (m : ℝ) + 1) * M_q) * ((N : ℝ) * M_q) * navierGreenBoundConst L lam mu ω *
            (2 * r) ^ (2 * m + 3) := by rw [← pow_add]
      _ ≤ 2 * K * K * G1 * (2 * r) ^ (2 * m + 3) := by gcongr
      _ = 2 * K ^ 2 * G1 * (2 * r) ^ (2 * m + 3) := by ring
  -- Combine A + B + C:
  have hB2 : 2 * K * (2 * r) ^ (2 * m + 3) ≤ 2 * K ^ 2 * G1 * (2 * r) ^ (2 * m + 3) := by
    have hK_le : K ≤ K ^ 2 * G1 := by nlinarith only [hK_ge1, hG1_ge1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hK_le]) (by positivity)
  have hsum_le : 4 * K ^ 2 * G1 * (2 * r) ^ (2 * m + 3) + 2 * K * (2 * r) ^ (2 * m + 3) +
      2 * K ^ 2 * G1 * (2 * r) ^ (2 * m + 3) ≤ 8 * K ^ 2 * G1 * (2 * r) ^ (2 * m + 3) := by
    linarith only [hB2]
  have htot := (add_le_add (add_le_add hA hB) hC).trans hsum_le
  rw [hpow2] at htot
  -- Wait: rewrite `8 * (2^(2m+3))` directly:
  have hcoef : 8 * (2 : ℝ) ^ (2 * m + 3) = 4 ^ (m + 3) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
    congr 1; omega
  calc _ ≤ 8 * K ^ 2 * G1 * (2 ^ (2 * m + 3) * r ^ (2 * m + 3)) := htot
    _ = (4 ^ (m + 3) * K ^ 2 * G1) * r ^ (2 * m + 3) := by
        rw [← hcoef]; ring

end NonlinearNavierLameElasticity3D
end MathlibExt.Analysis.Scattering
