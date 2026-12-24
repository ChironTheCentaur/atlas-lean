/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RungeAcrossJump3D
public import MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D

/-!
# Runge approximation with data on a boundary patch, and two-patch data upgraded near a patch

On the cube `Q_L` let `V` be open and preconnected, reaching outside the closed cube, and meeting
`∂Q_L` only inside an open set `U`. The conductivity is `1` on `Vo ⊆ V` and a constant `k` on
`V \ Vo`.

1. `patchRungeApprox_across`: every `v ∈ H¹₀(Q_L)` that is `A`-harmonic off `V` is an
   `L²(Q_L \ V; ℝ⁴)` limit of jets of `A`-harmonic lifts of `C²` data vanishing on `∂Q_L \ U`.
   Compared with `RungeAcrossJump3D.runge_density_across`: the data live on the patch only, and
   `v` has zero trace (a function with a nonzero trace on a hidden part of `∂Q_L` cannot be
   approximated by such lifts there).
2. `patchData_upgrade`: if the pairings of `A₁, A₂` agree for sources on `UD` and receivers on
   `UN`, and `A₁ = A₂ = 1` on a region that joins the two patches inside the cube, then they agree
   for sources AND receivers on one small ball `B(a, r)` of the source patch.

Neither statement assumes that the conductivities are known near the rest of `∂Q_L`.

## Attribution

Runge approximation by duality is classical (Lax 1956; Malgrange 1955). The proofs follow
`RungeOuterSupport3D` and `RungeAcrossJump3D`; the patch versions and the Lean proofs are ours.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PatchRungeApprox3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

open MeasureTheory Filter Topology Real Matrix Set Metric
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
open MathlibExt.Analysis.Scattering.RungeAcrossJump3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D

/-! ## 1. Cube and patch geometry -/

theorem inner_b3_eq (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.inner_single_left]

theorem mem_openBox3_iff {L : ℝ} {x : R3} : x ∈ openBox3 L ↔ ∀ k : Fin 3, |x k| < L / 2 := by
  simp only [openBox3, Set.mem_ofPred_eq, inner_b3_eq, Set.mem_Ioo, abs_lt, neg_div]

theorem mem_closedBox3_le {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (k : Fin 3) :
    |x k| ≤ L / 2 := by
  obtain ⟨c, hc, rfl⟩ := hx
  have h := hc k trivial
  rw [← inner_b3_eq, boxCoordEquiv_inner, abs_le, ← neg_div]
  exact h

theorem convex_openBox3 (L : ℝ) : Convex ℝ (openBox3 L) := by
  intro x hx y hy a b ha hb hab j
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  exact convex_Ioo _ _ (hx j) (hy j) ha hb hab

theorem not_mem_openBox3_of_bdry {L : ℝ} {x : R3} (hx : x ∈ bdryCube3 L) : x ∉ openBox3 L := by
  obtain ⟨-, j, hj⟩ := hx
  exact fun h => absurd (mem_openBox3_iff.mp h j) (by rw [hj]; exact lt_irrefl _)

/-- Every ball centred on `∂Q_L` reaches outside the closed cube. -/
theorem ball_bdry_diff_closedBox3_nonempty {L : ℝ} (hL : 0 < L) {a : R3} (ha : a ∈ bdryCube3 L)
    {r : ℝ} (hr : 0 < r) : (ball a r \ closedBox3 L).Nonempty := by
  obtain ⟨-, j, hj⟩ := ha
  have hn : 0 < ‖a‖ := 
    lt_of_lt_of_le (show 0 < |a j| by rw [hj]; positivity) (PiLp.norm_apply_le a j)
  set t := r / (2 * ‖a‖) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨(1 + t) • a, ?_, fun h => ?_⟩
  · rw [mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht0, ht]
    have : r / (2 * ‖a‖) * ‖a‖ = r / 2 := by field_simp
    linarith
  · have h1 := mem_closedBox3_le h j
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hj, abs_of_pos (by linarith)] at h1
    nlinarith

/-- A function supported in `V` vanishes on `∂Q_L` outside `U` when `V ∩ ∂Q_L ⊆ U`. -/
theorem vanishesOnBdryOutside3D_of_tsupport {L : ℝ} (hL : 0 < L) {U V : Set R3}
    (hVU : V ∩ bdryCube3 L ⊆ U) {φ : R3 → ℝ} (h : tsupport φ ⊆ V) :
    VanishesOnBdryOutside3D L U φ :=
  vanishesOnBdryOutside3D_of_forall hL fun _ hx hxU =>
    image_eq_zero_of_notMem_tsupport fun hs => hxU (hVU ⟨h hs, hx⟩)

theorem vanishesOnBdryOutside3D_mono {L : ℝ} {U U' : Set R3} (hU : U ⊆ U') {φ : R3 → ℝ}
    (h : VanishesOnBdryOutside3D L U φ) : VanishesOnBdryOutside3D L U' φ := fun i y hy =>
  ⟨fun hn => (h i y hy).1 fun hu => hn (hU hu), fun hn => (h i y hy).2 fun hu => hn (hU hu)⟩

/-! ## 2. Unique continuation from a weak identity on `V` -/

/-- If `w ∈ H¹₀(Q_L)` has `∫ ∇w · ∇φ = 0` for all `C²` tests supported in the open preconnected
`V`, and `V` reaches outside the closed cube, then the value of `w` vanishes a.e. on `V`. -/
theorem val_ae_zero_of_grad_orth {L : ℝ} (hL : 0 < L) {V : Set R3} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (horth : ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ → tsupport φ ⊆ V →
      ∫ x, ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j ∂(μBox3 L) = 0) :
    ∀ᵐ x ∂(μBox3 L), x ∈ V → (w.1 x : E4) 0 = 0 := by
  have hharm : IsWeaklyHarmonicOnReal V (zeroExtVal w) := by
    intro φ hφ _ hsupp
    have hφ2 : ContDiff ℝ 2 φ := contDiff_two_of_top hφ
    have e1 : ∫ y, Δ φ y * zeroExtVal w y =
        ∫ y, (w.1 y : E4) 0 * Δ φ y ∂(μBox3 L) := by
      unfold zeroExtVal
      rw [← integral_indicator (measurableSet_boxSetND b3 L)]
      congr 1; funext y
      by_cases hy : y ∈ boxSetND b3 L <;> simp [hy, mul_comm]
    have e2 := integral_val_laplacian_add_grad_eq_zero hL hφ2 hw
    have hia : Integrable (fun x => (w.1 x : E4) 0 * Δ φ x) (μBox3 L) :=
      integrable_coord_mul w.1 0 (continuous_laplacian hφ2)
    have hib : Integrable (fun x => ∑ j : Fin 3,
        (w.1 x : E4) j.succ * gradVec φ x j) (μBox3 L) :=
      integrable_finsetSum _ fun j _ =>
        integrable_coord_mul w.1 j.succ (continuous_gradVec_coord_h1 (hφ2.of_le (by norm_num)) j)
    rw [integral_add hia hib] at e2
    have e3 := horth φ hφ2 hsupp
    rw [e1]; linarith
  have hWo : IsOpen (V \ closedBox3 L) := hV.sdiff (isCompact_closedBox3 L).isClosed
  have hzero : ∀ᵐ x ∂(volume.restrict (V \ closedBox3 L)), zeroExtVal w x = 0 := by
    rw [ae_restrict_iff' hWo.measurableSet]
    refine Eventually.of_forall fun x hx => ?_
    have : x ∉ boxSetND b3 L := fun h => hx.2 (boxSetND_subset_closedBox3 L h)
    simp [zeroExtVal, this]
  have h := ae_eq_zero_of_weaklyHarmonic hV hVc (memLp_zeroExtVal w) hharm hWo sdiff_subset hVout
    hzero
  rw [ae_restrict_iff' hV.measurableSet] at h
  have h' : ∀ᵐ x ∂(μBox3 L), x ∈ V → zeroExtVal w x = 0 := ae_restrict_of_ae h
  filter_upwards [h', ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx hxQ hxV
  have := hx hxV
  simpa [zeroExtVal, hxQ] using this

/-! ## 3. The dual solution vanishes on `V` when only patch data are tested -/

/-- **The Neumann identity for one test.** If `F` is orthogonal to the jet of the lift of `φ` and
`w ∈ H¹₀` solves `∫ A ∇w · ∇e = ⟪F, e⟫` on `H¹₀`, the identity also holds for `φ`. -/
theorem neumann_identity_single {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {F : H1Ambient L}
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwF : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = ⟪F, e.1⟫)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hF : ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE
      (embH1 L hL φ (hφ.of_le (by norm_num)))).1⟫ = 0) :
    h1AnisoBilin L A w (embH1 L hL φ (hφ.of_le (by norm_num))) =
      ⟪F, (embH1 L hL φ (hφ.of_le (by norm_num))).1⟫ := by
  set p := embH1 L hL φ (hφ.of_le (by norm_num))
  set u := weakAnisoDirichletLiftMeas hL hc_min hE p
  have hpu : p - u ∈ H10Box3 L hL := by
    have h0 := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE p
    have h2 : p - u = -(u - p) := by abel
    rw [h2]; exact (H10Box3 L hL).neg_mem h0
  have h1 : h1AnisoBilin L A w u = 0 := by
    rw [h1AnisoBilin_symm_meas (hE.2.mono fun _ hx => hx.1)]
    exact weakAnisoDirichletLiftMeas_harmonic hL hc_min hE p w hw
  have h2 := hwF (p - u) hpu
  have hsplit : h1AnisoBilin L A w p = h1AnisoBilin L A w u + h1AnisoBilin L A w (p - u) := by
    rw [← h1AnisoBilin_add_right_meas hL hc_min hE]
    congr 1; abel
  rw [hsplit, h1, h2, zero_add, Submodule.coe_sub, inner_sub_right, hF, sub_zero]

/-- **Unique continuation for the dual solution across a constant jump, patch data.** As
`RungeAcrossJump3D.val_ae_zero_across_jump`, with `F` orthogonal only to the lifts of data
vanishing on `∂Q_L \ U`, where `V ∩ ∂Q_L ⊆ U`. -/
theorem val_ae_zero_across_jump_patch {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hk : k ≠ 0) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {U V Vo : Set R3} (hVU : V ∩ bdryCube3 L ⊆ U)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hAVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → A x = 1)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → A x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    {F : H1Ambient L} (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0)
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), VanishesOnBdryOutside3D L U g →
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwF : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = ⟪F, e.1⟫) :
    ∀ᵐ x ∂(μBox3 L), x ∈ V → (w.1 x : E4) 0 = 0 := by
  have hz : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), tsupport φ ⊆ V →
      h1AnisoBilin L A w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := fun φ hφ hsupp => by
    rw [neumann_identity_single hL hc_min hE hw hwF φ hφ
      (hF φ hφ (vanishesOnBdryOutside3D_of_tsupport hL hVU hsupp))]
    exact inner_embH1_eq_zero_of_vanish hL hFV _ hsupp
  have hvo := val_ae_zero_of_grad_orth hL hVo hVoc hVout hw fun φ hφ hsupp => by
    rw [← h1AnisoBilin_embH1_eq_of_one hL hAVo (hφ.of_le (by norm_num)) hsupp w]
    exact hz φ hφ (hsupp.trans hVoV)
  have hjo := jet_ae_zero_of_val_ae_zero hL w hVo hvo
  have hne : (V \ closedBox3 L).Nonempty := hVout.mono (sdiff_subset_sdiff_left hVoV)
  refine val_ae_zero_of_grad_orth hL hV hVc hne hw fun φ hφ hsupp => ?_
  have h := hz φ hφ hsupp
  rw [h1AnisoBilin_embH1_eq_across hL hjo hAV (hφ.of_le (by norm_num)) hsupp] at h
  exact (mul_eq_zero.mp h).resolve_left hk

/-! ## 4. Runge density with patch data -/

/-- **Patch Runge approximation.** Every `v ∈ H¹₀(Q_L)` that is `A`-harmonic off `V` is
approximated in `L²(Q_L \ V; ℝ⁴)` by lifts of `C²` data vanishing on `∂Q_L \ U`. -/
def PatchRungeApprox {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (U V : Set R3) : Prop :=
  ∀ v ∈ H10Box3 L hL, IsHarmonicOffSet hL A V v →
    ∀ ε > 0, ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), VanishesOnBdryOutside3D L U g ∧
      ∫ x in boxSetND b3 L \ V,
        ‖(weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1 x -
          v.1 x‖ ^ 2 < ε

/-- Jets of lifts of `C²` patch data, restricted to `Q_L \ V`. -/
noncomputable def patchLiftRange {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (U V : Set R3) :
    Submodule ℝ (OffOuterL2 L V) :=
  Submodule.span ℝ {y | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
    VanishesOnBdryOutside3D L U g ∧ y = restrictOff L V
      (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1}

/-- The span is already the set: lifts are linear in the datum. -/
lemma exists_of_mem_patchLiftRange {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {U V : Set R3}
    {y : OffOuterL2 L V} (hy : y ∈ patchLiftRange hL hc_min hE U V) :
    ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), VanishesOnBdryOutside3D L U g ∧
      y = restrictOff L V
        (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1 := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, contDiff_const, fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    rw [lift_embH1_zero hL hc_min hE]; simp
  | add x y _ _ hx hy =>
    obtain ⟨g₁, hg₁, hv₁, rfl⟩ := hx
    obtain ⟨g₂, hg₂, hv₂, rfl⟩ := hy
    refine ⟨g₁ + g₂, hg₁.add hg₂, fun i y hy => ⟨fun hn => ?_, fun hn => ?_⟩, ?_⟩
    · simp [(hv₁ i y hy).1 hn, (hv₂ i y hy).1 hn]
    · simp [(hv₁ i y hy).2 hn, (hv₂ i y hy).2 hn]
    rw [← map_add, ← Submodule.coe_add, ← weakAnisoDirichletLiftMeas_add, ← embH1_add]
  | smul c x _ hx =>
    obtain ⟨g, hg, hv, rfl⟩ := hx
    refine ⟨c • g, hg.const_smul c, fun i y hy => ⟨fun hn => ?_, fun hn => ?_⟩, ?_⟩
    · simp [(hv i y hy).1 hn]
    · simp [(hv i y hy).2 hn]
    rw [← map_smul, ← Submodule.coe_smul, ← weakAnisoDirichletLiftMeas_smul, ← embH1_smul]

/-- **Patch Runge approximation across a constant jump.** -/
theorem patchRungeApprox_across {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hk : k ≠ 0) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {U V Vo : Set R3} (hVU : V ∩ bdryCube3 L ⊆ U)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hAVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → A x = 1)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → A x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    PatchRungeApprox hL hc_min hE U V := by
  intro v hv0 hv ε hε
  set S := patchLiftRange hL hc_min hE U V
  have hperp : restrictOff L V v.1 ∈ Sᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro G hG
    have hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), VanishesOnBdryOutside3D L U g →
        ⟪zeroExtendOff hV.measurableSet G,
          (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ =
          0 := by
      intro g hg hgU
      rw [inner_zeroExtendOff, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨g, hg, hgU, rfl⟩)
    have hFV := zeroExtendOff_ae_zero hV.measurableSet G
    obtain ⟨w, hw, hwF⟩ :=
      exists_h10_weak_solution hL hc_min hE (zeroExtendOff hV.measurableSet G)
    have hjet := jet_ae_zero_of_val_ae_zero hL w hV
      (val_ae_zero_across_jump_patch hL hc_min hk hE hVU hV hVc hVo hVoc hVoV hVout hAVo hAV
        hFV hF hw hwF)
    rw [← inner_zeroExtendOff hV.measurableSet, ← hwF v hv0,
      h1AnisoBilin_symm_meas (hE.2.mono fun _ hx => hx.1)]
    exact hv w hw hjet
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hperp
  have hcl : restrictOff L V v.1 ∈ closure (S : Set (OffOuterL2 L V)) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨b, hbS, hb⟩ := Metric.mem_closure_iff.mp hcl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨g, hg, hgU, rfl⟩ := exists_of_mem_patchLiftRange hL hc_min hE hbS
  refine ⟨g, hg, hgU, ?_⟩
  set u := weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))
  have hnorm := norm_restrictOff_sq hV.measurableSet (u.1 - v.1)
  have hae : (fun x => ‖((u.1 - v.1 : H1Ambient L) x : E4)‖ ^ 2)
      =ᵐ[volume.restrict (boxSetND b3 L \ V)]
        fun x => ‖((u.1 x - v.1 x : E4))‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
      (Lp.coeFn_sub (u.1 : H1Ambient L) v.1)] with x hx
    rw [hx]; rfl
  rw [← integral_congr_ae hae, ← hnorm, map_sub]
  have hb' : ‖restrictOff L V u.1 - restrictOff L V v.1‖ < Real.sqrt ε := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hb
  calc _ < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ hb' (norm_nonneg _) two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

/-- **Patch Runge approximation, `A = 1` on `V`.** -/
theorem patchRungeApprox_of_one {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {U V : Set R3} (hVU : V ∩ bdryCube3 L ⊆ U)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → A x = 1) : PatchRungeApprox hL hc_min hE U V :=
  patchRungeApprox_across hL hc_min one_ne_zero hE hVU hV hVc hV hVc subset_rfl hVout hAV
    (Eventually.of_forall fun _ h hn => (hn h).elim)

/-! ## 5. Two-patch data upgraded to one small ball -/

/-- **Two-patch data give one-ball data.** Let the pairings of `A₁, A₂` agree for sources
vanishing on `∂Q_L` off `UD` and receivers vanishing on `∂Q_L` off `UN`. Let `V` be open,
preconnected, reaching outside the closed cube, with `V ∩ ∂Q_L ⊆ UN` and `A₁ = A₂ = 1` a.e. on
`V`. If `B(a, 2r) ⊆ UD` and `B(a, 2r)` meets the open cube only inside `V`, then the pairings agree
for sources and receivers that both vanish on `∂Q_L` off `B(a, r)`. -/
theorem patchData_upgrade {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3} (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) {UD UN V : Set R3}
    (hVU : V ∩ bdryCube3 L ⊆ UN) (hV : IsOpen V) (hVc : IsPreconnected V)
    (hVout : (V \ closedBox3 L).Nonempty)
    (hA₁ : ∀ᵐ x ∂(μBox3 L), x ∈ V → A₁ x = 1) (hA₂ : ∀ᵐ x ∂(μBox3 L), x ∈ V → A₂ x = 1)
    {a : R3} {r : ℝ} (hr : 0 < r) (haU : ball a (2 * r) ⊆ UD)
    (haV : ball a (2 * r) ∩ openBox3 L ⊆ V)
    (hdata : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min (ball a r) (ball a r) hE₁ hE₂ := by
  intro g h hg hh hgU hhU
  set eg := embH1 L hL g (hg.of_le (by norm_num)) with heg
  set u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ eg with hu₁
  set u₂ := weakAnisoDirichletLiftMeas hL hc_min hE₂ eg with hu₂
  have hgD : VanishesOnBdryOutside3D L UD g :=
    vanishesOnBdryOutside3D_mono ((ball_subset_ball (by linarith)).trans haU) hgU
  have hw : u₁ - u₂ ∈ H10Box3 L hL := by
    have h3 := (H10Box3 L hL).sub_mem (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ eg)
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ eg)
    rwa [sub_sub_sub_cancel_right] at h3
  have hone : ∀ᵐ x ∂(μBox3 L), x ∈ V → (fun _ => 1 : AnisoMatR 3) x = 1 :=
    Eventually.of_forall fun _ _ => rfl
  have hval := val_ae_zero_of_grad_orth hL hV hVc hVout hw fun φ hφ hsupp => by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    rw [← h1AnisoBilin_embH1_eq_of_one hL hone hφ1 hsupp,
      h1AnisoBilin_sub_left_meas hL zero_lt_one (isMeasurableAnisoElliptic_id (L := L)),
      h1AnisoBilin_embH1_eq_of_one hL hone hφ1 hsupp,
      h1AnisoBilin_embH1_eq_of_one hL hone hφ1 hsupp,
      ← h1AnisoBilin_embH1_eq_of_one hL hA₁ hφ1 hsupp,
      ← h1AnisoBilin_embH1_eq_of_one hL hA₂ hφ1 hsupp, sub_eq_zero]
    exact hdata g φ hg hφ hgD (vanishesOnBdryOutside3D_of_tsupport hL hVU hsupp)
  have hjet := jet_ae_zero_of_val_ae_zero hL _ hV hval
  -- cut the receiver off near `a`
  let χ : ContDiffBump a := ⟨r, 3 / 2 * r, hr, by linarith⟩
  set h' : R3 → ℝ := fun x => χ x * h x with hh'
  have hh'2 : ContDiff ℝ 2 h' := χ.contDiff.mul hh
  have hsupp' : tsupport h' ⊆ ball a (2 * r) := by
    refine (closure_mono (Function.support_mul_subset_left (f := χ) (g := h))).trans ?_
    change tsupport χ ⊆ _
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (show 3 / 2 * r < 2 * r by linarith)
  have hmem : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h' (hh'2.of_le (by norm_num)) ∈
      H10Box3 L hL := by
    have hpt : ∀ x : R3, (x ∉ ball a r → h x = 0) → h x = h' x := fun x hx => by
      by_cases hxb : x ∈ ball a r
      · have : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hxb)
        simp [hh', this]
      · simp [hh', hx hxb]
    exact embH1_sub_mem_H10Box3_of_sameBdryTrace hL hh hh'2 fun j y hy =>
      ⟨hpt _ (hhU j y hy).2, hpt _ (hhU j y hy).1⟩
  have h0 : eg - eg ∈ H10Box3 L hL := by rw [sub_self]; exact zero_mem _
  rw [weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₁ h0 hmem,
    weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₂ h0 hmem]
  unfold weakAnisoDtNPairingMeas h1AnisoBilin
  refine integral_congr_ae ?_
  dsimp only [embH1]
  filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_jet4 (hh'2.of_le (by norm_num)))).coeFn_toLp, hA₁, hA₂, hjet,
    ae_μBox3_mem_openBox3 hL, Lp.coeFn_sub u₁.1 u₂.1] with x hx h1 h2 hj hxo hsub
  rw [hx]
  by_cases hxs : x ∈ tsupport h'
  · have hxV : x ∈ V := haV ⟨hsupp' hxs, hxo⟩
    have he : (u₁.1 x : E4) = u₂.1 x := by
      have h3 : (u₁.1 - u₂.1 : H1Ambient L) x = 0 := hj hxV
      rw [hsub, Pi.sub_apply] at h3
      exact sub_eq_zero.mp h3
    rw [h1 hxV, h2 hxV]
    change dotProduct (fun i : Fin 3 => (u₁.1 x : E4) i.succ) _ =
      dotProduct (fun i : Fin 3 => (u₂.1 x : E4) i.succ) _
    rw [he]
  · have hg0 := gradVec_eq_zero_of_not_mem_tsupport hxs
    simp [jet4, hg0, dotProduct, Matrix.mulVec]

end MathlibExt.Analysis.Scattering.PatchRungeApprox3D
